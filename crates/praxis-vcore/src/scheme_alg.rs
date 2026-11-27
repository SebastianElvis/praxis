//! Verified scalar algebra of `Enc` and `Dec` (Figures 9 and 10).
//!
//! This module has the grid of cells, the weights `U`, `V`, `xi`, the
//! cancellation polynomials, the sampler `D_g` and the center `c_w`, every
//! scalar that `Enc` multiplies a generator by, and the scalar vectors of
//! `Dec`. Each function has an `ensures` against the Lean spec in `spec/`.
//! Group operations, randomness, parallelism, and I/O stay in `praxis`.
//!
//! The ensures of the `Enc` builders hold for every QAP `dm` and forms `v`
//! that the public inputs match (`EncPub::matches`): `A_j(tau)`, `B_j(tau)`,
//! `z[x]`, `L_rho(tau)`, `Z(tau)`, `Z_0(tau)`, and `rho`.
use crate::ext as vx;
use crate::ext::*;
use crate::field::fr::{self, Fr};
use crate::math::bridge::*;
use crate::math::ext_spec::*;
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::cancel::*;
use crate::spec::enc::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::sampler::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------
// Helpers.
// ------------------------------------------------------------------

/// A bound on all sizes: every size and index fits in 28 bits.
pub open spec fn BND() -> int { 0x1000_0000 }

/// `a^e` for an exponent below `2^64`.
pub fn pow_u64(a: &Fr, e: u64) -> (r: Fr)
    requires a.wf(),
    ensures r.wf(), r.v() == fpow(a.v(), e as nat),
{
    proof {
        assert(lval([e, 0u64, 0u64, 0u64]) == e as int);
    }
    fr::pow(a, &[e, 0, 0, 0])
}

/// The inverse `a^(q-2)`. It is `finv(a)`, so `0` maps to `0`.
pub fn inv(a: &Fr) -> (r: Fr)
    requires a.wf(),
    ensures r.wf(), r.v() == finv(a.v()),
{
    let r = fr::pow(a, &fr::MOD_M2);
    proof {
        assert(lval(fr::MOD_M2) == Q() - 2) by (compute_only);
        lemma_fr_canon(*a);
        lemma_canon_mod(a.v());
    }
    r
}

/// `arr[i] += x`.
fn add_at(arr: &mut Vec<Fr>, i: usize, x: &Fr)
    requires i < old(arr).len(), wfs(old(arr)@), x.wf(),
    ensures
        final(arr).len() == old(arr).len(), wfs(final(arr)@),
        vals(final(arr)@) == vals(old(arr)@).update(i as int, fadd(old(arr)@[i as int].v(), x.v())),
{
    let t = fr::add(&arr[i], x);
    arr.set(i, t);
    assert(vals(arr@) =~= vals(old(arr)@).update(i as int, fadd(old(arr)@[i as int].v(), x.v())));
}

/// `a - b` for two vectors of the same length.
fn psub_vec(a: &Vec<Fr>, b: &Vec<Fr>) -> (r: Vec<Fr>)
    requires a.len() == b.len(), wfs(a@), wfs(b@),
    ensures r.len() == a.len(), wfs(r@), vals(r@) == psub(vals(a@), vals(b@)),
{
    let mut r: Vec<Fr> = Vec::with_capacity(a.len());
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(), a.len() == b.len(), r.len() == i, wfs(a@), wfs(b@), wfs(r@),
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k]).v() == fsub(a@[k].v(), b@[k].v()),
        decreases a.len() - i,
    {
        r.push(fr::sub(&a[i], &b[i]));
        i += 1;
    }
    assert(vals(r@) =~= psub(vals(a@), vals(b@)));
    r
}

/// `-a`.
fn pneg_vec(a: &Vec<Fr>) -> (r: Vec<Fr>)
    requires wfs(a@),
    ensures r.len() == a.len(), wfs(r@), vals(r@) == pneg(vals(a@)),
{
    let mut r: Vec<Fr> = Vec::with_capacity(a.len());
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(), r.len() == i, wfs(a@), wfs(r@),
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k]).v() == fneg(a@[k].v()),
        decreases a.len() - i,
    {
        r.push(fr::neg(&a[i]));
        i += 1;
    }
    assert(vals(r@) =~= pneg(vals(a@)));
    r
}

// ------------------------------------------------------------------
// The grid. Rust: weights.rs (`Grid`). Spec: spec/grid.rs (Rust layout).
// ------------------------------------------------------------------

pub const KIND_E: usize = 0;
pub const KIND_O: usize = 1;
pub const KIND_V: usize = 2;

/// The grid of `K1 x 3 K2` cells. Leg `leg` has kind `leg / K2`; cell
/// `(k1, leg)` has id `leg K1 + k1`.
#[derive(Clone, Copy, Debug)]
pub struct Grid {
    pub k1: usize,
    pub k2: usize,
}

/// Parameters with the grid sizes of `g` (other fields are 0).
pub open spec fn gsp(k1: usize, k2: usize) -> SpecParams {
    SpecParams {
        n_vars: 0, n_c: 0, nu: 0, n: 0, c0: 0, omega: 0, k1: k1 as nat, k2: k2 as nat, d_r: 0, k: 0,
        ell: 0, g: 0, j: 0, delta: 0, j2: 0, delta2: 0,
    }
}

/// `rust_k_c(c) < 2 K1 K2` and the split of a cell is in range.
pub proof fn lemma_cell_bounds(p: SpecParams, c: int)
    requires p.k1 > 0, p.k2 > 0, 0 <= c < n_cells(p),
    ensures
        0 <= rust_split_k1(p, c) < p.k1,
        0 <= rust_split_leg(p, c) < 3 * p.k2,
        0 <= rust_kind(p, rust_split_leg(p, c)) < 3,
        0 <= rust_k_leg(p, rust_split_leg(p, c)) < 2 * p.k1 * p.k2,
        0 <= rust_k_c(p, c) < 2 * p.k1 * p.k2,
{
    let k1 = p.k1 as int;
    let k2 = p.k2 as int;
    let leg = c / k1;
    lemma_mod_pos_bound(c, k1);
    lemma_div_pos_is_pos(c, k1);
    lemma_multiply_divide_lt(c, k1, 3 * k2);
    lemma_mod_pos_bound(leg, k2);
    lemma_div_pos_is_pos(leg, k2);
    lemma_multiply_divide_lt(leg, k2, 3);
    let a = c % k1;
    let b = leg % k2;
    assert(2 * k1 * b + 1 <= 2 * k1 * k2 - 2 * k1 + 1) by (nonlinear_arith) requires 0 <= b < k2, k1 >= 1;
    assert(2 * k1 * b >= 0) by (nonlinear_arith) requires 0 <= b, k1 >= 1;
    assert(2 * a + 2 * k1 * b + 1 < 2 * k1 * k2) by (nonlinear_arith)
        requires 0 <= a < k1, 0 <= b < k2, 2 * k1 * b + 1 <= 2 * k1 * k2 - 2 * k1 + 1;
}

/// `k1 (3 k2) = 3 (k1 k2)` and `2 k1 k2 = 2 (k1 k2)`.
pub proof fn lemma_grid_prod(k1: int, k2: int)
    ensures k1 * (3 * k2) == 3 * (k1 * k2), 2 * k1 * k2 == 2 * (k1 * k2),
{
    assert(k1 * (3 * k2) == 3 * (k1 * k2)) by (nonlinear_arith);
    assert(2 * k1 * k2 == 2 * (k1 * k2)) by (nonlinear_arith);
}

impl Grid {
    pub open spec fn wf(&self) -> bool {
        0 < self.k1 < BND() && 0 < self.k2 < BND() && self.k1 * self.k2 < BND()
    }

    /// `p` has the sizes of this grid.
    pub open spec fn fits(&self, p: SpecParams) -> bool {
        p.k1 == self.k1 as nat && p.k2 == self.k2 as nat
    }

    pub fn n_legs(&self) -> (r: usize)
        requires self.wf(),
        ensures r == 3 * self.k2, forall|p: SpecParams| self.fits(p) ==> r == #[trigger] n_legs(p),
    {
        3 * self.k2
    }

    pub fn n_cells(&self) -> (r: usize)
        requires self.wf(),
        ensures r == self.k1 * (3 * self.k2), r < 3 * BND(), forall|p: SpecParams| self.fits(p) ==> r == #[trigger] n_cells(p),
    {
        proof {
            assert(self.k1 * (3 * self.k2) == 3 * (self.k1 * self.k2)) by (nonlinear_arith);
        }
        self.k1 * (3 * self.k2)
    }

    /// Rust: `Grid::kind`.
    pub fn kind(&self, leg: usize) -> (r: usize)
        requires self.wf(),
        ensures r == leg / self.k2, forall|p: SpecParams| self.fits(p) ==> r == #[trigger] rust_kind(p, leg as int),
    {
        leg / self.k2
    }

    /// Rust: `Grid::k_leg`.
    pub fn k_leg(&self, leg: usize) -> (r: usize)
        requires self.wf(), leg < 3 * self.k2,
        ensures
            r < 2 * self.k1 * self.k2,
            forall|p: SpecParams| self.fits(p) ==> r == #[trigger] rust_k_leg(p, leg as int),
    {
        let k2 = leg % self.k2;
        proof {
            lemma_grid_prod(self.k1 as int, self.k2 as int);
            let p = gsp(self.k1, self.k2);
            assert(self.k1 * (3 * self.k2) == p.k1 * (3 * p.k2));
            assert(0 <= leg * self.k1 < self.k1 * (3 * self.k2)) by (nonlinear_arith)
                requires leg < 3 * self.k2, self.k1 > 0;
            lemma_cell_bounds(p, (leg * self.k1) as int);
            lemma_fundamental_div_mod_converse((leg * self.k1) as int, self.k1 as int, leg as int, 0);
            assert(2 * self.k1 * k2 + 1 <= 2 * self.k1 * self.k2) by (nonlinear_arith)
                requires k2 < self.k2, self.k1 > 0;
        }
        2 * self.k1 * k2 + if self.kind(leg) == KIND_O { 1 } else { 0 }
    }

    /// Rust: `Grid::cell` (`leg K1 + k1`).
    pub fn cell(&self, k1: usize, leg: usize) -> (r: usize)
        requires self.wf(), k1 < self.k1, leg < 3 * self.k2,
        ensures
            r < self.k1 * (3 * self.k2),
            forall|p: SpecParams| self.fits(p) ==> r == #[trigger] rust_cell(p, k1 as int, leg as int),
    {
        proof {
            lemma_grid_prod(self.k1 as int, self.k2 as int);
            assert(leg * self.k1 + k1 < self.k1 * (3 * self.k2)) by (nonlinear_arith)
                requires k1 < self.k1, leg < 3 * self.k2;
        }
        leg * self.k1 + k1
    }

    /// Rust: `Grid::split`: `(k1, leg)` of a cell id.
    pub fn split(&self, c: usize) -> (r: (usize, usize))
        requires self.wf(),
        ensures
            r.0 == c % self.k1, r.1 == c / self.k1,
            forall|p: SpecParams| self.fits(p) ==> r.0 == #[trigger] rust_split_k1(p, c as int) && r.1 == rust_split_leg(p, c as int),
    {
        (c % self.k1, c / self.k1)
    }

    /// Rust: `Grid::k_c`.
    pub fn k_c(&self, c: usize) -> (r: usize)
        requires self.wf(), c < self.k1 * (3 * self.k2),
        ensures
            r < 2 * self.k1 * self.k2,
            forall|p: SpecParams| self.fits(p) ==> r == #[trigger] rust_k_c(p, c as int),
    {
        let ghost p = gsp(self.k1, self.k2);
        proof {
            lemma_cell_bounds(p, c as int);
            lemma_grid_prod(self.k1 as int, self.k2 as int);
        }
        let (k1, leg) = self.split(c);
        assert(leg == rust_split_leg(p, c as int));
        let kl = self.k_leg(leg);
        assert(kl == rust_k_leg(p, leg as int));
        2 * k1 + kl
    }

    /// Rust: `Grid::is_u`.
    pub fn is_u(&self, c: usize) -> (r: bool)
        requires self.wf(),
        ensures forall|p: SpecParams| self.fits(p) ==> r == #[trigger] rust_is_u(p, c as int),
    {
        self.kind(self.split(c).1) != KIND_V
    }
}

// ------------------------------------------------------------------
// The weights. Rust: weights.rs (`weights`, `xi`). Spec: spec/ext.rs.
// ------------------------------------------------------------------

/// `U(w) = z sigma^(n/2-1)(z)` and `V(w) = z sigma^(n/2)(z)` in `F_{q^n}`.
pub fn weights(z: &Vec<Fr>, n: usize, c0: &Fr, omega: &Fr) -> (r: (Vec<Fr>, Vec<Fr>))
    requires wfs(z@), z.len() == n, 2 <= n < BND(), c0.wf(), omega.wf(),
    ensures
        wfs(r.0@), wfs(r.1@), r.0.len() == n, r.1.len() == n,
        forall|p: SpecParams| #![trigger rust_u(p, vals(z@))] #![trigger u_elem(p, vals(z@))]
            p.n == n && p.c0 == c0.v() && p.omega == omega.v() ==> {
            &&& rust_u(p, vals(z@)) == vals(r.0@) && rust_v(p, vals(z@)) == vals(r.1@)
            &&& u_elem(p, vals(z@)) == vals(r.0@) && v_elem(p, vals(z@)) == vals(r.1@)
        },
{
    let h = n / 2;
    let x1 = pow_u64(omega, (h - 1) as u64);
    let x2 = pow_u64(omega, h as u64);
    let s1 = vx::subst_scale(z, &x1);
    let s2 = vx::subst_scale(z, &x2);
    assert(vals(s1@).len() == s1@.len() && vals(s2@).len() == s2@.len());
    let u = vx::mul(z, &s1, n, c0);
    let v = vx::mul(z, &s2, n, c0);
    proof {
        let vz = vals(z@);
        assert forall|p: SpecParams| p.n == n && p.c0 == c0.v() && p.omega == omega.v() implies {
            &&& rust_u(p, vz) == vals(u@) && rust_v(p, vz) == vals(v@)
            &&& u_elem(p, vz) == vals(u@) && v_elem(p, vz) == vals(v@)
        } by {
            lemma_psubst_eq(vz, x1.v());
            lemma_psubst_eq(vz, x2.v());
            assert((p.n / 2 - 1) as nat == (h - 1) as nat);
            lemma_emul_ext_mul(p, vz, vals(s1@));
            lemma_emul_ext_mul(p, vz, vals(s2@));
            lemma_weights_eq(p, vz);
        }
    }
    (u, v)
}

/// The weight `xi_c(w)` of every cell, from the coefficients of `U` and `V`.
pub fn xi(grid: &Grid, u: &Vec<Fr>, v: &Vec<Fr>) -> (r: Vec<Fr>)
    requires
        grid.wf(), wfs(u@), wfs(v@),
        u.len() == 2 * grid.k1 * grid.k2, v.len() == 2 * grid.k1 * grid.k2,
    ensures
        r.len() == grid.k1 * (3 * grid.k2), wfs(r@),
        forall|p: SpecParams| grid.fits(p) ==> #[trigger] rust_xi(p, vals(u@), vals(v@)) == vals(r@),
{
    let ghost p0 = gsp(grid.k1, grid.k2);
    let nc = grid.n_cells();
    let mut r: Vec<Fr> = Vec::with_capacity(nc);
    let mut c: usize = 0;
    while c < nc
        invariant
            grid.wf(), c <= nc, nc == grid.k1 * (3 * grid.k2), r.len() == c, wfs(r@), wfs(u@), wfs(v@),
            u.len() == 2 * grid.k1 * grid.k2, v.len() == 2 * grid.k1 * grid.k2, p0 == gsp(grid.k1, grid.k2),
            forall|i: int| 0 <= i < c ==> (#[trigger] r@[i]).v() == rust_xi(p0, vals(u@), vals(v@))[i],
        decreases nc - c,
    {
        proof {
            lemma_cell_bounds(p0, c as int);
        }
        let kc = grid.k_c(c);
        if grid.is_u(c) {
            r.push(u[kc]);
        } else {
            r.push(v[kc]);
        }
        c += 1;
    }
    proof {
        assert forall|p: SpecParams| grid.fits(p) implies #[trigger] rust_xi(p, vals(u@), vals(v@)) == vals(r@) by {
            assert(n_cells(p) == nc);
            assert forall|i: int| 0 <= i < nc implies rust_xi(p, vals(u@), vals(v@))[i] == #[trigger] vals(r@)[i] by {
                assert(rust_xi(p0, vals(u@), vals(v@))[i] == r@[i].v());
            }
            assert(rust_xi(p, vals(u@), vals(v@)) =~= vals(r@));
        }
    }
    r
}

// ------------------------------------------------------------------
// The parameters as exec values.
// ------------------------------------------------------------------

/// The parameters of one instance, as exec values. `sp()` is the spec view.
/// Rust: `params::Params` (field map in `spec/params.rs`).
#[derive(Clone, Copy)]
pub struct Prm {
    pub n_vars: usize,
    pub n_c: usize,
    pub nu: usize,
    pub n: usize,
    pub c0: Fr,
    pub omega: Fr,
    pub k1: usize,
    pub k2: usize,
    pub d_r: usize,
    pub k: usize,
    pub ell: usize,
    pub g: u64,
    pub j: usize,
    pub delta: usize,
    pub j2: usize,
    pub delta2: usize,
}

impl Prm {
    pub open spec fn sp(&self) -> SpecParams {
        SpecParams {
            n_vars: self.n_vars as nat, n_c: self.n_c as nat, nu: self.nu as nat, n: self.n as nat,
            c0: self.c0.v(), omega: self.omega.v(), k1: self.k1 as nat, k2: self.k2 as nat,
            d_r: self.d_r as nat, k: self.k as nat, ell: self.ell as nat, g: self.g as nat,
            j: self.j as nat, delta: self.delta as nat, j2: self.j2 as nat, delta2: self.delta2 as nat,
        }
    }

    pub open spec fn grid(&self) -> Grid {
        Grid { k1: self.k1, k2: self.k2 }
    }

    /// The sizes fit the bounds of this module.
    pub open spec fn wf(&self) -> bool {
        &&& self.c0.wf() && self.omega.wf()
        &&& 0 < self.k1 < BND() && 0 < self.k2 < BND() && self.k1 * self.k2 < BND()
        &&& self.n == 2 * self.k1 * self.k2 && 16 * self.n < BND()
        &&& self.n_vars + 1 < BND()
        &&& 2 <= self.nu < BND()
        &&& 1 <= self.j && 1 <= self.j2 && self.delta < BND() && self.delta2 < BND()
        &&& (self.k1 * (3 * self.k2)) * self.j < BND() && (self.k1 * (3 * self.k2)) * self.j2 < BND()
    }
}

/// `n >= 2`, `n_cells = 3 K1 K2`, and the sizes are below `BND`.
pub proof fn lemma_prm_n(prm: &Prm)
    requires prm.wf(),
    ensures
        prm.n >= 2, prm.n % 2 == 0, prm.n / 2 == prm.k1 * prm.k2,
        prm.k1 * (3 * prm.k2) == 3 * (prm.k1 * prm.k2), n_cells(prm.sp()) == prm.k1 * (3 * prm.k2),
        prm.k1 * (3 * prm.k2) < 3 * BND(),
{
    assert(prm.k1 * prm.k2 >= 1) by (nonlinear_arith) requires prm.k1 >= 1, prm.k2 >= 1;
    lemma_grid_prod(prm.k1 as int, prm.k2 as int);
}

// ------------------------------------------------------------------
// The cancellation polynomials. Rust: weights.rs (`cancellation`).
// Spec: spec/cancel.rs.
// ------------------------------------------------------------------

/// The cancellation polynomials: `x0` has 3 vectors (`x^0_1..3`, length `n - 1`),
/// `cross` has 5 (Rust `CROSS` order, length `2n - 1`).
pub struct Canc {
    pub x0: Vec<Vec<Fr>>,
    pub cross: Vec<Vec<Fr>>,
}

/// `cc` holds the spec cancellation polynomials of `(xi, z)`.
pub open spec fn canc_ok(p: SpecParams, xi: Seq<int>, z: Seq<int>, cc: Canc) -> bool {
    &&& cc.x0.len() == 3 && cc.cross.len() == 5
    &&& forall|a: int| 0 <= a < 3 ==> wfs(#[trigger] cc.x0@[a]@) && vals(cc.x0@[a]@) == x0(p, xi, z, a + 1)
    &&& forall|i: int| 0 <= i < 5 ==> wfs(#[trigger] cc.cross@[i]@) && vals(cc.cross@[i]@) == x_cross(p, xi, z, i)
}

/// Term `c` of `rust_grid_sum(p, xi, u, f, kc)`.
pub open spec fn gterm(p: SpecParams, xi: Seq<int>, u: bool, f: spec_fn(int) -> int, kc: int) -> spec_fn(int) -> int {
    |c: int| if rust_is_u(p, c) == u && rust_k_c(p, c) == kc { fmul(coef(xi, c), f(c)) } else { 0int }
}

/// `a[kc]` is the grid sum over the first `cnt` cells, for all `kc < n`.
pub open spec fn gacc(a: Seq<int>, p: SpecParams, xi: Seq<int>, u: bool, f: spec_fn(int) -> int, cnt: nat) -> bool {
    &&& a.len() == p.n
    &&& forall|kc: int| 0 <= kc < p.n ==> #[trigger] a[kc] == fsum(cnt, gterm(p, xi, u, f, kc))
}

pub open spec fn f_one() -> spec_fn(int) -> int {
    |c: int| 1int
}

pub open spec fn f_w2(p: SpecParams) -> spec_fn(int) -> int {
    |c: int| fpow(p.omega, (2 * rust_split_k1(p, c)) as nat)
}

pub open spec fn f_nl(p: SpecParams) -> spec_fn(int) -> int {
    |c: int| fpow(fneg(p.omega), rust_k_leg(p, rust_split_leg(p, c)) as nat)
}

proof fn lemma_gacc_zero(a: Seq<int>, p: SpecParams, xi: Seq<int>, u: bool, f: spec_fn(int) -> int)
    requires a.len() == p.n, forall|i: int| 0 <= i < a.len() ==> a[i] == 0,
    ensures gacc(a, p, xi, u, f, 0),
{
}

proof fn lemma_gacc_step(ao: Seq<int>, an: Seq<int>, p: SpecParams, xi: Seq<int>, u: bool, f: spec_fn(int) -> int, c: int, val: int)
    requires
        gacc(ao, p, xi, u, f, c as nat), c >= 0, cseq(ao),
        rust_is_u(p, c) == u ==> 0 <= rust_k_c(p, c) < p.n && val == fmul(coef(xi, c), f(c))
            && an == ao.update(rust_k_c(p, c), fadd(ao[rust_k_c(p, c)], val)),
        rust_is_u(p, c) != u ==> an == ao,
    ensures gacc(an, p, xi, u, f, (c + 1) as nat),
{
    assert forall|kc: int| 0 <= kc < p.n implies #[trigger] an[kc] == fsum((c + 1) as nat, gterm(p, xi, u, f, kc)) by {
        let g = gterm(p, xi, u, f, kc);
        assert(fsum((c + 1) as nat, g) == fadd(fsum(c as nat, g), g(c)));
        if !(rust_is_u(p, c) == u && rust_k_c(p, c) == kc) {
            lemma_fsum_canon(c as nat, g);
            lemma_fadd_zero(fsum(c as nat, g));
        }
    }
}

/// One cell of the grid sums: add `xi_c f(c)` at `k_c` in the five sums.
fn grid_step(
    prm: &Prm, xi: &Vec<Fr>, c: usize, negw: &Fr,
    u: &mut Vec<Fr>, v: &mut Vec<Fr>, u1: &mut Vec<Fr>, v1: &mut Vec<Fr>, u2: &mut Vec<Fr>,
)
    requires
        prm.wf(), c < prm.k1 * (3 * prm.k2), xi.len() == prm.k1 * (3 * prm.k2), wfs(xi@),
        negw.wf(), negw.v() == fneg(prm.omega.v()),
        wfs(old(u)@), wfs(old(v)@), wfs(old(u1)@), wfs(old(v1)@), wfs(old(u2)@),
        gacc(vals(old(u)@), prm.sp(), vals(xi@), true, f_one(), c as nat),
        gacc(vals(old(v)@), prm.sp(), vals(xi@), false, f_one(), c as nat),
        gacc(vals(old(u1)@), prm.sp(), vals(xi@), true, f_w2(prm.sp()), c as nat),
        gacc(vals(old(v1)@), prm.sp(), vals(xi@), false, f_w2(prm.sp()), c as nat),
        gacc(vals(old(u2)@), prm.sp(), vals(xi@), true, f_nl(prm.sp()), c as nat),
    ensures
        wfs(final(u)@), wfs(final(v)@), wfs(final(u1)@), wfs(final(v1)@), wfs(final(u2)@),
        gacc(vals(final(u)@), prm.sp(), vals(xi@), true, f_one(), (c + 1) as nat),
        gacc(vals(final(v)@), prm.sp(), vals(xi@), false, f_one(), (c + 1) as nat),
        gacc(vals(final(u1)@), prm.sp(), vals(xi@), true, f_w2(prm.sp()), (c + 1) as nat),
        gacc(vals(final(v1)@), prm.sp(), vals(xi@), false, f_w2(prm.sp()), (c + 1) as nat),
        gacc(vals(final(u2)@), prm.sp(), vals(xi@), true, f_nl(prm.sp()), (c + 1) as nat),
{
    let ghost p = prm.sp();
    let ghost vxi = vals(xi@);
    let grid = Grid { k1: prm.k1, k2: prm.k2 };
    proof {
        lemma_cell_bounds(p, c as int);
        lemma_vals_canon(u@);
        lemma_vals_canon(v@);
        lemma_vals_canon(u1@);
        lemma_vals_canon(v1@);
        lemma_vals_canon(u2@);
        lemma_grid_prod(prm.k1 as int, prm.k2 as int);
    }
    let (k1, leg) = grid.split(c);
    let kc = grid.k_c(c);
    let w2k1 = pow_u64(&prm.omega, (2 * k1) as u64);
    let x = xi[c];
    let ghost ou = vals(u@);
    let ghost ov = vals(v@);
    let ghost ou1 = vals(u1@);
    let ghost ov1 = vals(v1@);
    let ghost ou2 = vals(u2@);
    let isu = grid.is_u(c);
    if isu {
        add_at(u, kc, &x);
        let t1 = fr::mul(&x, &w2k1);
        add_at(u1, kc, &t1);
        let wl = pow_u64(negw, grid.k_leg(leg) as u64);
        let t2 = fr::mul(&x, &wl);
        add_at(u2, kc, &t2);
    } else {
        add_at(v, kc, &x);
        let t1 = fr::mul(&x, &w2k1);
        add_at(v1, kc, &t1);
    }
    proof {
        lemma_fr_canon(x);
        lemma_fmul_one(x.v());
        assert(f_one()(c as int) == 1);
        assert(f_w2(p)(c as int) == w2k1.v());
        lemma_gacc_step(ou, vals(u@), p, vxi, true, f_one(), c as int, x.v());
        lemma_gacc_step(ov, vals(v@), p, vxi, false, f_one(), c as int, x.v());
        lemma_gacc_step(ou1, vals(u1@), p, vxi, true, f_w2(p), c as int, fmul(x.v(), w2k1.v()));
        lemma_gacc_step(ov1, vals(v1@), p, vxi, false, f_w2(p), c as int, fmul(x.v(), w2k1.v()));
        lemma_gacc_step(ou2, vals(u2@), p, vxi, true, f_nl(p), c as int,
            fmul(x.v(), fpow(fneg(p.omega), rust_k_leg(p, rust_split_leg(p, c as int)) as nat)));
    }
}

/// The grid sums `U_w, V_w, U'_w, V'_w, U''_w` (Appendix B.1).
pub fn grid_sums(prm: &Prm, xi: &Vec<Fr>) -> (r: (Vec<Fr>, Vec<Fr>, Vec<Fr>, Vec<Fr>, Vec<Fr>))
    requires prm.wf(), wfs(xi@), xi.len() == prm.k1 * (3 * prm.k2),
    ensures
        r.0.len() == prm.n, r.1.len() == prm.n, r.2.len() == prm.n, r.3.len() == prm.n, r.4.len() == prm.n,
        wfs(r.0@), wfs(r.1@), wfs(r.2@), wfs(r.3@), wfs(r.4@),
        vals(r.0@) == cu(prm.sp(), vals(xi@)),
        vals(r.1@) == cv(prm.sp(), vals(xi@)),
        vals(r.2@) == cu1(prm.sp(), vals(xi@)),
        vals(r.3@) == cv1(prm.sp(), vals(xi@)),
        vals(r.4@) == cu2(prm.sp(), vals(xi@)),
{
    let ghost p = prm.sp();
    let ghost vxi = vals(xi@);
    let n = prm.n;
    let negw = fr::neg(&prm.omega);
    let mut u = zeros(n);
    let mut v = zeros(n);
    let mut u1 = zeros(n);
    let mut v1 = zeros(n);
    let mut u2 = zeros(n);
    proof {
        lemma_gacc_zero(vals(u@), p, vxi, true, f_one());
        lemma_gacc_zero(vals(v@), p, vxi, false, f_one());
        lemma_gacc_zero(vals(u1@), p, vxi, true, f_w2(p));
        lemma_gacc_zero(vals(v1@), p, vxi, false, f_w2(p));
        lemma_gacc_zero(vals(u2@), p, vxi, true, f_nl(p));
        lemma_grid_prod(prm.k1 as int, prm.k2 as int);
    }
    let nc = prm.k1 * (3 * prm.k2);
    let mut c: usize = 0;
    while c < nc
        invariant
            prm.wf(), p == prm.sp(), vxi == vals(xi@), negw.wf(), negw.v() == fneg(prm.omega.v()),
            c <= nc, nc == prm.k1 * (3 * prm.k2), xi.len() == nc, wfs(xi@),
            wfs(u@), wfs(v@), wfs(u1@), wfs(v1@), wfs(u2@),
            gacc(vals(u@), p, vxi, true, f_one(), c as nat),
            gacc(vals(v@), p, vxi, false, f_one(), c as nat),
            gacc(vals(u1@), p, vxi, true, f_w2(p), c as nat),
            gacc(vals(v1@), p, vxi, false, f_w2(p), c as nat),
            gacc(vals(u2@), p, vxi, true, f_nl(p), c as nat),
        decreases nc - c,
    {
        grid_step(prm, xi, c, &negw, &mut u, &mut v, &mut u1, &mut v1, &mut u2);
        c += 1;
    }
    proof {
        assert(n_cells(p) == nc);
        assert((|c: int| 1int) =~= f_one());
        assert((|c: int| fpow(p.omega, (2 * rust_split_k1(p, c)) as nat)) =~= f_w2(p));
        assert((|c: int| fpow(fneg(p.omega), rust_k_leg(p, rust_split_leg(p, c)) as nat)) =~= f_nl(p));
        assert(vals(u@) =~= cu(p, vxi));
        assert(vals(v@) =~= cv(p, vxi));
        assert(vals(u1@) =~= cu1(p, vxi));
        assert(vals(v1@) =~= cv1(p, vxi));
        assert(vals(u2@) =~= cu2(p, vxi));
    }
    (u, v, u1, v1, u2)
}

/// `z^o_w = z[-T]`, `z^-_w = z[-T/omega]`, `z^+_w = z[-omega T]`.
pub fn z_shifts(prm: &Prm, z: &Vec<Fr>) -> (r: (Vec<Fr>, Vec<Fr>, Vec<Fr>))
    requires prm.wf(), wfs(z@),
    ensures
        r.0.len() == z.len(), r.1.len() == z.len(), r.2.len() == z.len(),
        wfs(r.0@), wfs(r.1@), wfs(r.2@),
        vals(r.0@) == z_circ(prm.sp(), vals(z@)),
        vals(r.1@) == z_minus(prm.sp(), vals(z@)),
        vals(r.2@) == z_plus(prm.sp(), vals(z@)),
{
    let one = fr::one();
    let m1 = fr::neg(&one);
    let winv = inv(&prm.omega);
    let nwinv = fr::neg(&winv);
    let negw = fr::neg(&prm.omega);
    let z_o = vx::subst_scale(z, &m1);
    let z_m = vx::subst_scale(z, &nwinv);
    let z_p = vx::subst_scale(z, &negw);
    proof {
        lemma_psubst_eq(vals(z@), m1.v());
        lemma_psubst_eq(vals(z@), nwinv.v());
        lemma_psubst_eq(vals(z@), negw.v());
        assert(vals(z_o@).len() == z_o@.len() && vals(z_m@).len() == z_m@.len() && vals(z_p@).len() == z_p@.len());
    }
    (z_o, z_m, z_p)
}

/// `(a b - c d) / P(T)` if the division is exact.
fn tie_div(prm: &Prm, a: &Vec<Fr>, b: &Vec<Fr>, c: &Vec<Fr>, d: &Vec<Fr>) -> (r: Option<Vec<Fr>>)
    requires
        prm.wf(), wfs(a@), wfs(b@), wfs(c@), wfs(d@),
        a.len() == prm.n, b.len() == prm.n, c.len() == prm.n, d.len() == prm.n,
    ensures
        r.is_some() == div_p_exact(prm.sp(), psub(pmul(vals(a@), vals(b@)), pmul(vals(c@), vals(d@)))),
        match r {
            Some(q) => wfs(q@) && vals(q@) == div_p_quot(prm.sp(), psub(pmul(vals(a@), vals(b@)), pmul(vals(c@), vals(d@)))),
            None => true,
        },
{
    proof {
        lemma_prm_n(prm);
    }
    let x = vx::mul_full(a, b);
    let y = vx::mul_full(c, d);
    assert(vals(x@).len() == x@.len() && vals(y@).len() == y@.len());
    let f = psub_vec(&x, &y);
    proof {
        lemma_vals_canon(f@);
        lemma_fr_canon(prm.c0);
        lemma_div_exact_iff(prm.sp(), vals(f@));
    }
    vx::div_exact_p(&f, prm.n, &prm.c0)
}

/// Compute the cancellation polynomials (Equation (6)). `z` is `z(w)` and
/// `xi` the weights of the cells. Returns `None` exactly when one of the
/// three divisions by `P(T)` is not exact (`cancel_exact`). For valid
/// parameters and the weights `xi` of `z`, it returns `Some` (Lemma 5.4,
/// `proofs::canc::lemma_cancellation_some`).
pub fn cancellation(prm: &Prm, xi: &Vec<Fr>, z: &Vec<Fr>) -> (r: Option<Canc>)
    requires prm.wf(), wfs(xi@), wfs(z@), xi.len() == prm.k1 * (3 * prm.k2), z.len() == prm.n,
    ensures
        r.is_some() == cancel_exact(prm.sp(), vals(xi@), vals(z@)),
        lean_valid(prm.sp()) && beta_laws(prm.sp())
            && vals(xi@) == rust_xi(prm.sp(), rust_u(prm.sp(), vals(z@)), rust_v(prm.sp(), vals(z@))) ==> r.is_some(),
        match r {
            Some(cc) => canc_ok(prm.sp(), vals(xi@), vals(z@), cc),
            None => true,
        },
{
    let ghost p = prm.sp();
    let ghost vxi = vals(xi@);
    let ghost vz = vals(z@);
    proof {
        if lean_valid(p) && beta_laws(p) && vxi == rust_xi(p, rust_u(p, vz), rust_v(p, vz)) {
            lemma_vals_canon(z@);
            crate::proofs::canc::lemma_cancellation_some(p, vz);
        }
    }
    let (u, v, u1, v1, u2) = grid_sums(prm, xi);
    let (z_o, z_m, z_p) = z_shifts(prm, z);
    let negw = fr::neg(&prm.omega);
    let u_neg = vx::subst_scale(&u, &negw);
    proof {
        lemma_psubst_eq(vals(u@), negw.v());
        assert(vals(u_neg@).len() == u_neg@.len());
    }
    let q1 = match tie_div(prm, &u, &z_o, &v, &z_m) {
        Some(q) => q,
        None => {
            assert(!div_p_exact(p, x0_num(p, vxi, vz, 1)));
            return None;
        },
    };
    let q2 = match tie_div(prm, &u, &z_p, &u_neg, &z_m) {
        Some(q) => q,
        None => {
            assert(!div_p_exact(p, x0_num(p, vxi, vz, 2)));
            return None;
        },
    };
    let q3 = match tie_div(prm, &v, &z_p, &u_neg, &z_o) {
        Some(q) => q,
        None => {
            assert(!div_p_exact(p, x0_num(p, vxi, vz, 3)));
            return None;
        },
    };
    proof {
        assert forall|a: int| 1 <= a <= 3 implies #[trigger] div_p_exact(p, x0_num(p, vxi, vz, a)) by {
            if a == 1 {} else if a == 2 {} else {}
        }
    }
    // The cross polynomials.
    let c1a = vx::mul_full(&u1, &z_o);
    let c1b = vx::mul_full(&v1, &z_m);
    assert(vals(c1a@).len() == c1a@.len() && vals(c1b@).len() == c1b@.len());
    let xp1 = psub_vec(&c1a, &c1b);
    let xp2 = vx::mul_full(&u1, &z_p);
    let xm2 = pneg_vec(&vx::mul_full(&u2, &z_m));
    let xp3 = vx::mul_full(&v1, &z_p);
    let xm3 = pneg_vec(&vx::mul_full(&u2, &z_o));
    let mut x0s: Vec<Vec<Fr>> = Vec::new();
    x0s.push(q1);
    x0s.push(q2);
    x0s.push(q3);
    let mut cross: Vec<Vec<Fr>> = Vec::new();
    cross.push(xp1);
    cross.push(xp2);
    cross.push(xm2);
    cross.push(xp3);
    cross.push(xm3);
    let cc = Canc { x0: x0s, cross };
    proof {
        assert forall|a: int| 0 <= a < 3 implies wfs(#[trigger] cc.x0@[a]@) && vals(cc.x0@[a]@) == x0(p, vxi, vz, a + 1) by {
            if a == 0 {} else if a == 1 {} else {}
        }
        assert forall|i: int| 0 <= i < 5 implies wfs(#[trigger] cc.cross@[i]@) && vals(cc.cross@[i]@) == x_cross(p, vxi, vz, i) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else {}
        }
    }
    Some(cc)
}

// ------------------------------------------------------------------
// The sampler and the center. Rust: scheme.rs (`sample_r`, `center`).
// Spec: spec/sampler.rs.
// ------------------------------------------------------------------

/// A `u64` sequence as integers.
pub open spec fn useq(s: Seq<u64>) -> Seq<int> {
    Seq::new(s.len(), |i: int| s[i] as int)
}

/// A `u128` sequence as integers.
pub open spec fn u128seq(s: Seq<u128>) -> Seq<int> {
    Seq::new(s.len(), |i: int| s[i] as int)
}

/// `2^126`.
pub open spec fn B126() -> int { 0x4000_0000_0000_0000_0000_0000_0000_0000 }

/// The centered sampler `D_g` (Definition 5.3) from its uniform draws:
/// `r_raw[i - 1] = r_i` and `r_star`, each in `[2, g + 1]`. Then
/// `r_0 = ceil(N (g + 1) / 2) + r_star - floor(sum_i r_i / 2)`.
pub fn sample_r(r_raw: &Vec<u64>, r_star: u64, n_vars: usize, g: u64) -> (r: Vec<u128>)
    requires
        r_raw.len() == n_vars,
        2 <= r_star <= g as int + 1,
        forall|i: int| 0 <= i < n_vars ==> 2 <= #[trigger] r_raw@[i] <= g as int + 1,
        (n_vars as int + 1) * (g as int + 1) < B126(), n_vars + 1 < BND(),
    ensures
        r.len() == n_vars + 1,
        forall|p: SpecParams| p.n_vars == n_vars && p.g == g ==> {
            &&& rust_draws_wf(p, r_star as int, useq(r_raw@))
            &&& #[trigger] rust_sample_r(p, r_star as int, useq(r_raw@)) == u128seq(r@)
        },
{
    let ghost xs = useq(r_raw@);
    let ghost g1 = g as int + 1;
    proof {
        assert(n_vars * g1 < B126()) by (nonlinear_arith) requires (n_vars + 1) * g1 < B126(), g1 >= 1;
    }
    let mut sum: u128 = 0;
    let mut i: usize = 0;
    while i < n_vars
        invariant
            i <= n_vars, r_raw.len() == n_vars, xs == useq(r_raw@), g1 == g as int + 1, n_vars * g1 < B126(),
            forall|k: int| 0 <= k < n_vars ==> 2 <= #[trigger] r_raw@[k] <= g as int + 1,
            sum == isum(xs.take(i as int)), sum <= i * g1,
        decreases n_vars - i,
    {
        proof {
            assert(xs.take(i + 1).drop_last() =~= xs.take(i as int));
            assert((i + 1) * g1 <= n_vars * g1) by (nonlinear_arith) requires i + 1 <= n_vars, g1 >= 1;
            assert(sum + r_raw@[i as int] <= (i + 1) * g1) by (nonlinear_arith)
                requires sum <= i * g1, r_raw@[i as int] <= g1;
        }
        sum = sum + r_raw[i] as u128;
        i += 1;
    }
    let c: u128 = (n_vars as u128 * (g as u128 + 1) + 1) / 2;
    proof {
        assert(xs.take(n_vars as int) =~= xs);
        assert(sum / 2 <= c) by {
            lemma_div_is_ordered(sum as int, (n_vars * g1 + 1) as int, 2);
        }
    }
    let r0 = c + r_star as u128 - sum / 2;
    let mut r: Vec<u128> = Vec::with_capacity(n_vars + 1);
    r.push(r0);
    let mut i: usize = 0;
    while i < n_vars
        invariant
            i <= n_vars, r_raw.len() == n_vars, r.len() == i + 1, r@[0] == r0,
            forall|k: int| 0 <= k < i ==> #[trigger] r@[k + 1] == r_raw@[k] as u128,
        decreases n_vars - i,
    {
        r.push(r_raw[i] as u128);
        i += 1;
    }
    proof {
        assert forall|p: SpecParams| p.n_vars == n_vars && p.g == g implies {
            &&& rust_draws_wf(p, r_star as int, useq(r_raw@))
            &&& #[trigger] rust_sample_r(p, r_star as int, useq(r_raw@)) == u128seq(r@)
        } by {
            assert forall|k: int| 0 <= k < r.len() implies #[trigger] u128seq(r@)[k] == rust_sample_r(p, r_star as int, xs)[k] by {
                if k > 0 {
                    assert(r@[(k - 1) + 1] == r_raw@[k - 1] as u128);
                }
            }
            assert(u128seq(r@) =~= rust_sample_r(p, r_star as int, xs));
        }
    }
    r
}

/// `floor(x / 4)` for a negative `x` is `-ceil(-x / 4)`.
proof fn lemma_floor4(x: int)
    requires x < 0,
    ensures x / 4 == -((-x + 3) / 4),
{
    let y = -x;
    lemma_fundamental_div_mod(y + 3, 4);
    lemma_mod_pos_bound(y + 3, 4);
    let q = (y + 3) / 4;
    let r = (y + 3) % 4;
    lemma_fundamental_div_mod_converse(x, 4, -q, 3 - r);
}

/// The center `c_w = floor(ceil(N (g + 1) / 2) + (g + 3)/2 (1 + wt - N/2))`
/// of the search for the sampler `D_g` (Section 5.2).
pub fn center(n_vars: usize, g: u64, weight: usize) -> (r: i128)
    requires weight <= n_vars, (n_vars as int + 1) * (g as int + 1) < 0x0100_0000_0000_0000_0000_0000_0000_0000,
    ensures forall|p: SpecParams| p.n_vars == n_vars && p.g == g ==> r == #[trigger] rust_center(p, weight as int),
{
    let ghost nn = n_vars as int;
    let ghost gg = g as int;
    let ghost wt = weight as int;
    proof {
        assert(nn * (gg + 1) + 1 <= (nn + 1) * (gg + 1)) by (nonlinear_arith) requires gg >= 0, nn >= 0;
        assert(0 <= nn * (gg + 1)) by (nonlinear_arith) requires gg >= 0, nn >= 0;
        let s = 2 + 2 * wt - nn;
        let b = (nn + 1) * (gg + 1);
        assert(b < 0x0100_0000_0000_0000_0000_0000_0000_0000);
        assert(nn * (gg + 1) + 1 < 0x0100_0000_0000_0000_0000_0000_0000_0000);
        assert(-(6 * b) <= (gg + 3) * s <= 6 * b) by (nonlinear_arith)
            requires 0 <= wt <= nn, gg >= 0, s == 2 + 2 * wt - nn, b == (nn + 1) * (gg + 1);
    }
    let c: i128 = ((n_vars as i128) * (g as i128 + 1) + 1) / 2;
    let x: i128 = (g as i128 + 3) * (2 + 2 * weight as i128 - n_vars as i128);
    let f: i128 = if x >= 0 {
        x / 4
    } else {
        proof {
            lemma_floor4(x as int);
        }
        -((-x + 3) / 4)
    };
    c + f
}

// ------------------------------------------------------------------
// The coins and the public inputs of Enc. Rust: scheme.rs (`Coins`,
// `EncState`). Spec: spec/enc.rs.
// ------------------------------------------------------------------

/// The coins of `Enc` as field elements (`r` reduced mod q).
pub struct EncCoins {
    pub y: Vec<Fr>,
    pub r: Vec<Fr>,
    pub tau: Fr,
    pub o12: Fr,
    pub o22: Fr,
    pub alpha: Fr,
    pub pi: Fr,
    pub s_x: [Fr; 3],
    pub ups: Fr,
    pub zeta: [Fr; 3],
    pub eta: [Fr; 3],
    pub eps: Fr,
}

impl EncCoins {
    /// The spec coins. `r` is the vector of `r_i mod q`, so `r_field(sv()) == sv().r`.
    pub open spec fn sv(&self) -> SpecCoins {
        SpecCoins {
            y: vals(self.y@),
            r: vals(self.r@),
            tau: self.tau.v(),
            om12: self.o12.v(),
            om22: self.o22.v(),
            alpha: self.alpha.v(),
            pi: self.pi.v(),
            s_x: seq![self.s_x[0].v(), self.s_x[1].v(), self.s_x[2].v()],
            ups: self.ups.v(),
            zeta: seq![self.zeta[0].v(), self.zeta[1].v(), self.zeta[2].v()],
            eta: seq![self.eta[0].v(), self.eta[1].v(), self.eta[2].v()],
            eps: self.eps.v(),
        }
    }

    pub open spec fn wf(&self, n1: int) -> bool {
        &&& self.y.len() == n1 && self.r.len() == n1 && wfs(self.y@) && wfs(self.r@)
        &&& self.tau.wf() && self.o12.wf() && self.o22.wf() && self.alpha.wf() && self.pi.wf()
        &&& self.ups.wf() && self.eps.wf()
        &&& self.s_x[0].wf() && self.s_x[1].wf() && self.s_x[2].wf()
        &&& self.zeta[0].wf() && self.zeta[1].wf() && self.zeta[2].wf()
        &&& self.eta[0].wf() && self.eta[1].wf() && self.eta[2].wf()
    }
}

/// The public inputs of `Enc` at `tau`: `A_j(tau)`, `B_j(tau)` (Line 8),
/// `z[x]` at the three points of Line 6, `L_rho(tau)`, `Z(tau)`, `Z_0(tau)`, `rho`.
pub struct EncPub {
    pub a_tau: Vec<Fr>,
    pub b_tau: Vec<Fr>,
    pub z_m: Vec<Fr>,
    pub z_o: Vec<Fr>,
    pub z_p: Vec<Fr>,
    pub l_rho: Fr,
    pub z_tau: Fr,
    pub z0_tau: Fr,
    pub rho: Fr,
}

impl EncPub {
    pub open spec fn wf(&self, n1: int) -> bool {
        &&& self.a_tau.len() == n1 && self.b_tau.len() == n1
        &&& self.z_m.len() == n1 && self.z_o.len() == n1 && self.z_p.len() == n1
        &&& wfs(self.a_tau@) && wfs(self.b_tau@) && wfs(self.z_m@) && wfs(self.z_o@) && wfs(self.z_p@)
        &&& self.l_rho.wf() && self.z_tau.wf() && self.z0_tau.wf() && self.rho.wf()
    }

    /// The inputs are the values of the QAP `dm` and the forms `v` at the coins `c`.
    pub open spec fn matches(&self, p: SpecParams, dm: SpecQap, v: Forms, c: SpecCoins) -> bool {
        &&& forall|j: int| 0 <= j <= p.n_vars ==> #[trigger] self.a_tau@[j].v() == a_tau(dm, c, j) && self.b_tau@[j].v() == b_tau(dm, c, j)
        &&& vals(self.z_m@) == lam(p, v, fmul(fpow(p.omega, (m(p) - 1) as nat), c.ups))
        &&& vals(self.z_o@) == lam(p, v, fneg(c.ups))
        &&& vals(self.z_p@) == lam(p, v, fmul(fneg(p.omega), c.ups))
        &&& self.l_rho.v() == peval(dm.lrho, c.tau)
        &&& self.z_tau.v() == peval(dm.z, c.tau) && cseq(dm.z)
        &&& self.z0_tau.v() == peval(dm.z0, c.tau)
        &&& self.rho.v() == dm.pts.rho % Q()
    }
}

/// The three points of Line 6: `x_m = omega^(m-1) ups` (that is `-ups/omega`),
/// `x_o = -ups`, `x_p = -omega ups`. `praxis` evaluates `z[x]` at them.
pub fn subst_points(prm: &Prm, ups: &Fr) -> (r: (Fr, Fr, Fr))
    requires prm.wf(), ups.wf(),
    ensures
        r.0.wf(), r.1.wf(), r.2.wf(),
        r.0.v() == fmul(fpow(prm.sp().omega, (m(prm.sp()) - 1) as nat), ups.v()),
        r.1.v() == fneg(ups.v()),
        r.2.v() == fmul(fneg(prm.sp().omega), ups.v()),
{
    proof {
        lemma_prm_n(prm);
    }
    let wm = pow_u64(&prm.omega, (prm.n / 2 - 1) as u64);
    let negw = fr::neg(&prm.omega);
    (fr::mul(&wm, ups), fr::neg(ups), fr::mul(&negw, ups))
}

/// `pi_k1 = pi ups^(2 k1) (1 + eps omega^(2 k1))` for `k1 < K1` (Line 5).
pub fn pi_k1(prm: &Prm, c: &EncCoins) -> (r: Vec<Fr>)
    requires prm.wf(), c.wf(prm.n_vars + 1),
    ensures
        r.len() == prm.k1, wfs(r@),
        forall|k: int| 0 <= k < prm.k1 ==> (#[trigger] r@[k]).v() == pi_at(prm.sp(), c.sv(), k) && r@[k].v() == rust_pi_k1(prm.sp(), c.sv(), k),
{
    let one = fr::one();
    let mut r: Vec<Fr> = Vec::with_capacity(prm.k1);
    let mut k: usize = 0;
    while k < prm.k1
        invariant
            prm.wf(), c.wf(prm.n_vars + 1), k <= prm.k1, r.len() == k, wfs(r@), one.wf(), one.v() == 1,
            forall|i: int| 0 <= i < k ==> (#[trigger] r@[i]).v() == pi_at(prm.sp(), c.sv(), i),
        decreases prm.k1 - k,
    {
        let e2 = (2 * k) as u64;
        let a = fr::mul(&c.pi, &pow_u64(&c.ups, e2));
        let b = fr::add(&one, &fr::mul(&c.eps, &pow_u64(&prm.omega, e2)));
        r.push(fr::mul(&a, &b));
        k += 1;
    }
    r
}

/// `s_leg = s_X ups^k_leg` for every leg (Line 5); also the scalars of `S^leg`.
pub fn s_leg(prm: &Prm, c: &EncCoins) -> (r: Vec<Fr>)
    requires prm.wf(), c.wf(prm.n_vars + 1),
    ensures
        r.len() == 3 * prm.k2, wfs(r@),
        forall|l: int| 0 <= l < 3 * prm.k2 ==>
            (#[trigger] r@[l]).v() == leg_scale(prm.sp(), c.sv(), leg_of_id(prm.sp(), l))
            && r@[l].v() == rust_s_leg(prm.sp(), c.sv(), l),
{
    let grid = Grid { k1: prm.k1, k2: prm.k2 };
    let nl = 3 * prm.k2;
    let mut r: Vec<Fr> = Vec::with_capacity(nl);
    let mut l: usize = 0;
    proof {
        lemma_rust_gamma_eq(prm.sp(), c.sv());
    }
    while l < nl
        invariant
            prm.wf(), c.wf(prm.n_vars + 1), grid == prm.grid(), nl == 3 * prm.k2, l <= nl, r.len() == l, wfs(r@),
            forall|i: int| 0 <= i < l ==> (#[trigger] r@[i]).v() == rust_s_leg(prm.sp(), c.sv(), i),
        decreases nl - l,
    {
        let kind = grid.kind(l);
        let kl = grid.k_leg(l);
        proof {
            lemma_multiply_divide_lt(l as int, prm.k2 as int, 3);
            assert(c.sv().s_x[kind as int] == c.s_x[kind as int].v());
        }
        r.push(fr::mul(&c.s_x[kind], &pow_u64(&c.ups, kl as u64)));
        l += 1;
    }
    r
}

/// The scalars of `Enc` that do not change across the rows.
pub struct EncAlg {
    pub prm: Prm,
    pub c: EncCoins,
    pub pb: EncPub,
    pub pi_k1: Vec<Fr>,
    pub s_leg: Vec<Fr>,
    pub eps_inv: Fr,
    pub o22_inv: Fr,
    pub o_ratio: Fr,
    pub zeta_inv: [Fr; 3],
}

impl EncAlg {
    pub open spec fn p(&self) -> SpecParams {
        self.prm.sp()
    }

    pub open spec fn cv(&self) -> SpecCoins {
        self.c.sv()
    }

    /// The public inputs match the QAP `dm` and the forms `v`.
    pub open spec fn ok(&self, dm: SpecQap, v: Forms) -> bool {
        self.pb.matches(self.p(), dm, v, self.cv())
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.prm.wf() && self.c.wf(self.prm.n_vars + 1) && self.pb.wf(self.prm.n_vars + 1)
        &&& self.pi_k1.len() == self.prm.k1 && wfs(self.pi_k1@)
        &&& forall|k: int| 0 <= k < self.prm.k1 ==> (#[trigger] self.pi_k1@[k]).v() == pi_at(self.p(), self.cv(), k)
        &&& self.s_leg.len() == 3 * self.prm.k2 && wfs(self.s_leg@)
        &&& forall|l: int| 0 <= l < 3 * self.prm.k2 ==>
            (#[trigger] self.s_leg@[l]).v() == leg_scale(self.p(), self.cv(), leg_of_id(self.p(), l))
            && self.s_leg@[l].v() == rust_s_leg(self.p(), self.cv(), l)
        &&& self.eps_inv.wf() && self.eps_inv.v() == finv(self.c.eps.v())
        &&& self.o22_inv.wf() && self.o22_inv.v() == finv(self.c.o22.v())
        &&& self.o_ratio.wf() && self.o_ratio.v() == fdiv(self.c.o12.v(), self.c.o22.v())
        &&& forall|a: int| 0 <= a < 3 ==> (#[trigger] self.zeta_inv[a]).wf() && self.zeta_inv[a].v() == finv(self.c.zeta[a].v())
    }

    /// Build the state: `pi_k1`, `s_leg`, and the inverses.
    pub fn new(prm: Prm, c: EncCoins, pb: EncPub) -> (r: EncAlg)
        requires prm.wf(), c.wf(prm.n_vars + 1), pb.wf(prm.n_vars + 1),
        ensures r.inv(), r.prm == prm, r.c == c, r.pb == pb,
    {
        let pk = pi_k1(&prm, &c);
        let sl = s_leg(&prm, &c);
        let eps_inv = inv(&c.eps);
        let o22_inv = inv(&c.o22);
        let o_ratio = fr::mul(&c.o12, &o22_inv);
        let zeta_inv = [inv(&c.zeta[0]), inv(&c.zeta[1]), inv(&c.zeta[2])];
        let r = EncAlg { prm, c, pb, pi_k1: pk, s_leg: sl, eps_inv, o22_inv, o_ratio, zeta_inv };
        proof {
            assert forall|a: int| 0 <= a < 3 implies (#[trigger] r.zeta_inv[a]).wf() && r.zeta_inv[a].v() == finv(r.c.zeta[a].v()) by {
                if a == 0 {} else if a == 1 {} else {}
            }
        }
        r
    }

    /// `gamma_c = pi_k1 s_leg` of a Rust cell id (Line 5).
    pub fn gamma(&self, cell: usize) -> (r: Fr)
        requires self.inv(), cell < self.prm.k1 * (3 * self.prm.k2),
        ensures
            r.wf(), r.v() == rust_gamma(self.p(), self.cv(), cell as int),
            r.v() == gamma(self.p(), self.cv(), cell_of_rust(self.p(), cell as int)),
    {
        proof {
            lemma_cell_bounds(self.p(), cell as int);
            lemma_prm_n(&self.prm);
            lemma_rust_gamma_eq(self.p(), self.cv());
        }
        fr::mul(&self.pi_k1[cell % self.prm.k1], &self.s_leg[cell / self.prm.k1])
    }

    /// `kappa = gamma_c_key L_rho(tau)` (Line 5).
    pub fn kappa(&self) -> (r: Fr)
        requires self.inv(),
        ensures r.wf(), forall|dm: SpecQap, v: Forms| #[trigger] self.ok(dm, v) ==> r.v() == kappa(self.p(), dm, self.cv()),
    {
        proof {
            lemma_prm_n(&self.prm);
            lemma_cell_bounds(self.p(), 0);
            assert(0int % (self.prm.k1 as int) == 0 && 0int / (self.prm.k1 as int) == 0);
            assert(0int % (self.prm.k2 as int) == 0 && 0int / (self.prm.k2 as int) == 0);
        }
        let g = self.gamma(0);
        fr::mul(&g, &self.pb.l_rho)
    }

    /// One left factor (Line 9): `F^k1_i` coordinate `coord` of `pi_k1 (y_i, A_i(tau)) Omega`,
    /// that is `pi_k1 y_i` and `pi_k1 (O12 y_i + O22 A_i(tau))`.
    pub fn left_elem(&self, coord: usize, k1: usize, i: usize) -> (r: Fr)
        requires self.inv(), k1 < self.prm.k1, i <= self.prm.n_vars,
        ensures
            r.wf(),
            forall|dm: SpecQap, v: Forms| #[trigger] self.ok(dm, v) ==> r.v() == g1_exp(self.p(), dm, self.cv(),
                left_idx(coord, k1 as int, i as int)),
    {
        let pk = self.pi_k1[k1];
        let x1 = fr::mul(&pk, &self.c.y[i]);
        if coord == 0 {
            x1
        } else {
            let a = self.pb.a_tau[i];
            let r = fr::add(&fr::mul(&x1, &self.c.o12), &fr::mul(&fr::mul(&pk, &a), &self.c.o22));
            proof {
                let (pv, yv, av, o1, o2) = (pk.v(), self.c.y@[i as int].v(), a.v(), self.c.o12.v(), self.c.o22.v());
                lemma_fmul_assoc(pv, yv, o1);
                lemma_fmul_comm(yv, o1);
                lemma_fmul_assoc(pv, av, o2);
                lemma_fmul_comm(av, o2);
                lemma_fmul_distr(pv, fmul(o1, yv), fmul(o2, av));
            }
            r
        }
    }

    /// The row `k1` of coordinate `coord` of the left factors.
    pub fn left_row(&self, coord: usize, k1: usize) -> (r: Vec<Fr>)
        requires self.inv(), k1 < self.prm.k1,
        ensures
            r.len() == self.prm.n_vars + 1, wfs(r@),
            forall|dm: SpecQap, v: Forms, i: int| #[trigger] self.ok(dm, v) && 0 <= i <= self.prm.n_vars ==> #[trigger] g1_exp(self.p(), dm, self.cv(),
                left_idx(coord, k1 as int, i)) == r@[i].v(),
    {
        let n1 = self.prm.n_vars + 1;
        let mut r: Vec<Fr> = Vec::with_capacity(n1);
        let mut i: usize = 0;
        while i < n1
            invariant
                self.inv(), k1 < self.prm.k1, n1 == self.prm.n_vars + 1, i <= n1, r.len() == i, wfs(r@),
                forall|dm: SpecQap, v: Forms, ii: int| #[trigger] self.ok(dm, v) && 0 <= ii < i ==> #[trigger] g1_exp(self.p(), dm, self.cv(),
                    left_idx(coord, k1 as int, ii)) == r@[ii].v(),
            decreases n1 - i,
        {
            let x = self.left_elem(coord, k1, i);
            r.push(x);
            i += 1;
        }
        r
    }

    /// The constants of one right row (Line 7): `ups^k_leg`,
    /// `(-omega ups)^k_leg / eps`, the kind, and `s_leg`.
    pub open spec fn hctx_ok(&self, hc: HCtx) -> bool {
        let kl = rust_k_leg(self.p(), hc.leg as int) as nat;
        &&& hc.leg < 3 * self.prm.k2
        &&& hc.is_v == (rust_kind(self.p(), hc.leg as int) == 2)
        &&& hc.u_k.wf() && hc.u_k.v() == fpow(self.c.ups.v(), kl)
        &&& hc.w_k.wf() && hc.w_k.v() == fmul(fpow(fmul(fneg(self.prm.omega.v()), self.c.ups.v()), kl), finv(self.c.eps.v()))
        &&& hc.s.wf() && hc.s == self.s_leg@[hc.leg as int]
    }

    pub fn h_ctx(&self, leg: usize) -> (hc: HCtx)
        requires self.inv(), leg < 3 * self.prm.k2,
        ensures self.hctx_ok(hc), hc.leg == leg,
    {
        let grid = Grid { k1: self.prm.k1, k2: self.prm.k2 };
        let kl = grid.k_leg(leg) as u64;
        let u_k = pow_u64(&self.c.ups, kl);
        let nwu = fr::mul(&fr::neg(&self.prm.omega), &self.c.ups);
        let w_k = fr::mul(&pow_u64(&nwu, kl), &self.eps_inv);
        let is_v = grid.kind(leg) == KIND_V;
        HCtx { leg, is_v, u_k, w_k, s: self.s_leg[leg] }
    }

    /// One element `j` of the right row of `hc.leg` (Lines 7, 8):
    /// `Omega^(-1) H^leg_j = (H1 - O12/O22 H2, H2 / O22)`.
    pub fn h_elem(&self, hc: &HCtx, j: usize) -> (r: (Fr, Fr))
        requires self.inv(), self.hctx_ok(*hc), j <= self.prm.n_vars,
        ensures
            r.0.wf(), r.1.wf(),
            forall|dm: SpecQap, v: Forms| #[trigger] self.ok(dm, v) ==> {
                &&& r.0.v() == r1_exp(self.p(), dm, v, self.cv(), leg_of_id(self.p(), hc.leg as int), j as int)
                &&& r.1.v() == r2_exp(self.p(), dm, self.cv(), leg_of_id(self.p(), hc.leg as int), j as int)
                &&& r.0.v() == g2_exp(self.p(), dm, v, self.cv(), G2Idx::ZeroCoordinate(false, leg_of_id(self.p(), hc.leg as int), j as int))
                &&& r.1.v() == g2_exp(self.p(), dm, v, self.cv(), G2Idx::R2(false, leg_of_id(self.p(), hc.leg as int), j as int))
            },
    {
        let c = &self.c;
        let pb = &self.pb;
        let theta = if hc.is_v {
            fr::mul(&hc.u_k, &fr::sub(&fr::mul(&c.eta[2], &pb.z_p[j]), &fr::mul(&c.eta[0], &pb.z_m[j])))
        } else {
            fr::sub(
                &fr::mul(&hc.u_k, &fr::add(&fr::mul(&c.eta[0], &pb.z_o[j]), &fr::mul(&c.eta[1], &pb.z_p[j]))),
                &fr::mul(&hc.w_k, &fr::add(&fr::mul(&c.eta[1], &pb.z_m[j]), &fr::mul(&c.eta[2], &pb.z_o[j]))),
            )
        };
        let a = fr::add(&fr::mul(&hc.s, &fr::add(&c.r[j], &pb.a_tau[j])), &theta);
        let b = fr::mul(&hc.s, &fr::sub(&pb.b_tau[j], &c.y[j]));
        let r0 = fr::sub(&a, &fr::mul(&self.o_ratio, &b));
        let r1 = fr::mul(&b, &self.o22_inv);
        proof {
            assert forall|dm: SpecQap, v: Forms| #[trigger] self.ok(dm, v) implies {
                &&& r0.v() == r1_exp(self.p(), dm, v, self.cv(), leg_of_id(self.p(), hc.leg as int), j as int)
                &&& r1.v() == r2_exp(self.p(), dm, self.cv(), leg_of_id(self.p(), hc.leg as int), j as int)
                &&& r0.v() == g2_exp(self.p(), dm, v, self.cv(), G2Idx::ZeroCoordinate(false, leg_of_id(self.p(), hc.leg as int), j as int))
                &&& r1.v() == g2_exp(self.p(), dm, v, self.cv(), G2Idx::R2(false, leg_of_id(self.p(), hc.leg as int), j as int))
            } by {
                lemma_theta(self, *hc, j as int, dm, v, theta.v());
                lemma_h_val(self, *hc, j as int, dm, v, theta.v(), a.v(), b.v());
                lemma_fr_canon(r1);
            }
        }
        (r0, r1)
    }

    /// The right row of leg `leg`: `(h0, h1)` for all `j` (Lines 7, 8).
    pub fn h_row(&self, leg: usize) -> (r: (Vec<Fr>, Vec<Fr>))
        requires self.inv(), leg < 3 * self.prm.k2,
        ensures
            r.0.len() == self.prm.n_vars + 1, r.1.len() == self.prm.n_vars + 1, wfs(r.0@), wfs(r.1@),
            forall|dm: SpecQap, v: Forms, j: int| self.ok(dm, v) && 0 <= j <= self.prm.n_vars ==>
                #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::ZeroCoordinate(false, leg_of_id(self.p(), leg as int), j)) == r.0@[j].v(),
            forall|dm: SpecQap, v: Forms, j: int| self.ok(dm, v) && 0 <= j <= self.prm.n_vars ==>
                #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::R2(false, leg_of_id(self.p(), leg as int), j)) == r.1@[j].v(),
    {
        let hc = self.h_ctx(leg);
        let n1 = self.prm.n_vars + 1;
        let mut h0: Vec<Fr> = Vec::with_capacity(n1);
        let mut h1: Vec<Fr> = Vec::with_capacity(n1);
        let mut j: usize = 0;
        while j < n1
            invariant
                self.inv(), self.hctx_ok(hc), hc.leg == leg, n1 == self.prm.n_vars + 1, j <= n1,
                h0.len() == j, h1.len() == j, wfs(h0@), wfs(h1@),
                forall|dm: SpecQap, v: Forms, jj: int| self.ok(dm, v) && 0 <= jj < j ==>
                    #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::ZeroCoordinate(false, leg_of_id(self.p(), leg as int), jj)) == h0@[jj].v(),
                forall|dm: SpecQap, v: Forms, jj: int| self.ok(dm, v) && 0 <= jj < j ==>
                    #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::R2(false, leg_of_id(self.p(), leg as int), jj)) == h1@[jj].v(),
            decreases n1 - j,
        {
            let (x, y) = self.h_elem(&hc, j);
            h0.push(x);
            h1.push(y);
            j += 1;
        }
        (h0, h1)
    }
}

/// The exec tie mask is `theta_leg` at `j` (Line 7).
#[verifier::spinoff_prover]
proof fn lemma_theta(st: &EncAlg, hc: HCtx, j: int, dm: SpecQap, v: Forms, th: int)
    requires
        st.inv(), st.hctx_ok(hc), 0 <= j <= st.prm.n_vars, st.ok(dm, v),
        th == (if hc.is_v {
            fmul(hc.u_k.v(), fsub(fmul(st.c.eta[2].v(), st.pb.z_p@[j].v()), fmul(st.c.eta[0].v(), st.pb.z_m@[j].v())))
        } else {
            fsub(
                fmul(hc.u_k.v(), fadd(fmul(st.c.eta[0].v(), st.pb.z_o@[j].v()), fmul(st.c.eta[1].v(), st.pb.z_p@[j].v()))),
                fmul(hc.w_k.v(), fadd(fmul(st.c.eta[1].v(), st.pb.z_m@[j].v()), fmul(st.c.eta[2].v(), st.pb.z_o@[j].v()))),
            )
        }),
    ensures th == coef(leg_mask(st.p(), v, st.cv(), leg_of_id(st.p(), hc.leg as int)), j),
{
    let p = st.p();
    let cv = st.cv();
    let l = leg_of_id(p, hc.leg as int);
    assert(leg_exp(p, l) == rust_k_leg(p, hc.leg as int));
    assert(vals(st.pb.z_m@)[j] == st.pb.z_m@[j].v());
    assert(vals(st.pb.z_o@)[j] == st.pb.z_o@[j].v());
    assert(vals(st.pb.z_p@)[j] == st.pb.z_p@[j].v());
    let kl = leg_exp(p, l) as nat;
    lemma_fmul_comm(finv(cv.eps), fpow(fmul(fneg(p.omega), cv.ups), kl));
}

/// The exec right factor is `Omega^(-1) H^leg_j` (Line 8).
proof fn lemma_h_val(st: &EncAlg, hc: HCtx, j: int, dm: SpecQap, v: Forms, th: int, av: int, bv: int)
    requires
        st.inv(), st.hctx_ok(hc), 0 <= j <= st.prm.n_vars, st.ok(dm, v),
        th == coef(leg_mask(st.p(), v, st.cv(), leg_of_id(st.p(), hc.leg as int)), j),
        av == fadd(fmul(hc.s.v(), fadd(st.c.r@[j].v(), st.pb.a_tau@[j].v())), th),
        bv == fmul(hc.s.v(), fsub(st.pb.b_tau@[j].v(), st.c.y@[j].v())),
    ensures
        fsub(av, fmul(st.o_ratio.v(), bv)) == r1_exp(st.p(), dm, v, st.cv(), leg_of_id(st.p(), hc.leg as int), j),
        fmul(bv, st.o22_inv.v()) == r2_exp(st.p(), dm, st.cv(), leg_of_id(st.p(), hc.leg as int), j),
        fsub(av, fmul(st.o_ratio.v(), bv)) == g2_exp(st.p(), dm, v, st.cv(), G2Idx::ZeroCoordinate(false, leg_of_id(st.p(), hc.leg as int), j)),
        fmul(bv, st.o22_inv.v()) == g2_exp(st.p(), dm, v, st.cv(), G2Idx::R2(false, leg_of_id(st.p(), hc.leg as int), j)),
{
    let p = st.p();
    let cv = st.cv();
    let l = leg_of_id(p, hc.leg as int);
    assert(leg_scale(p, cv, l) == hc.s.v());
    lemma_mod_noops(st.c.r@[j].v(), st.pb.a_tau@[j].v());
    let r0 = fsub(av, fmul(st.o_ratio.v(), bv));
    let r1 = fmul(bv, st.o22_inv.v());
    lemma_canon_ops(av, fmul(st.o_ratio.v(), bv));
    lemma_canon_ops(bv, st.o22_inv.v());
    lemma_fmul_one(r0);
    lemma_fmul_one(r1);
}

/// `F^k1_i` in coordinate 0 (`L1`) or 1 (`L2`).
pub open spec fn left_idx(coord: usize, k1: int, i: int) -> G1Idx {
    if coord == 0 { G1Idx::L1(k1, i) } else { G1Idx::L2(k1, i) }
}

/// The constants of one right row. See `EncAlg::hctx_ok`.
#[derive(Clone, Copy)]
pub struct HCtx {
    pub leg: usize,
    pub is_v: bool,
    pub u_k: Fr,
    pub w_k: Fr,
    pub s: Fr,
}

// ------------------------------------------------------------------
// The remainder index: skip the multiples of nu.
// ------------------------------------------------------------------

/// The `i`-th positive integer that `nu` does not divide (from 0):
/// `k = i + 1 + i / (nu - 1)`. Rust: the index map of `p_rem` in `decrypt_from`.
pub open spec fn rem_k(nu: int, i: int) -> int {
    i + 1 + i / (nu - 1)
}

/// `ceil(a / b)`.
pub open spec fn ceil_div(a: int, b: int) -> int {
    (a + b - 1) / b
}

/// `rem_k` maps `i >= 0` to a `k` with `nu` not dividing `k`; `rem_index`
/// (`k - k / nu - 1`) inverts it; `rem_k` is increasing.
pub proof fn lemma_rem_k(nu: int, i: int)
    requires nu >= 2, i >= 0,
    ensures
        rem_k(nu, i) >= 1, rem_k(nu, i) % nu != 0,
        rem_k(nu, i) - rem_k(nu, i) / nu - 1 == i,
        rem_k(nu, i) < rem_k(nu, i + 1),
{
    let q = i / (nu - 1);
    let s = i % (nu - 1);
    lemma_fundamental_div_mod(i, nu - 1);
    lemma_mod_pos_bound(i, nu - 1);
    lemma_div_pos_is_pos(i, nu - 1);
    let k = rem_k(nu, i);
    assert(k == q * nu + (s + 1)) by (nonlinear_arith) requires k == i + 1 + q, i == (nu - 1) * q + s;
    lemma_fundamental_div_mod_converse(k, nu, q, s + 1);
    lemma_div_is_ordered(i, i + 1, nu - 1);
}

/// Every `k >= 0` with `nu` not dividing `k` is `rem_k(nu, k - k / nu - 1)`.
pub proof fn lemma_rem_index(nu: int, k: int)
    requires nu >= 2, k >= 0, k % nu != 0,
    ensures k - k / nu - 1 >= 0, rem_k(nu, k - k / nu - 1) == k,
{
    let q = k / nu;
    let r = k % nu;
    lemma_fundamental_div_mod(k, nu);
    lemma_mod_pos_bound(k, nu);
    lemma_div_pos_is_pos(k, nu);
    let i = k - q - 1;
    assert(i == q * (nu - 1) + (r - 1)) by (nonlinear_arith) requires i == k - q - 1, k == nu * q + r;
    assert(q * (nu - 1) >= 0) by (nonlinear_arith) requires q >= 0, nu >= 2;
    lemma_fundamental_div_mod_converse(i, nu - 1, q, r - 1);
}

/// How `ceil(k / nu)` changes from `k` to `k + 1`.
pub proof fn lemma_ceil_step(k: int, nu: int)
    requires nu >= 2, k >= 0,
    ensures
        k % nu == 0 ==> ceil_div(k + 1, nu) == ceil_div(k, nu) + 1,
        k % nu != 0 ==> ceil_div(k + 1, nu) == ceil_div(k, nu) && ceil_div(k, nu) == k / nu + 1,
{
    let q = k / nu;
    let r = k % nu;
    lemma_fundamental_div_mod(k, nu);
    lemma_mod_pos_bound(k, nu);
    assert(q * nu == nu * q) by (nonlinear_arith);
    assert((q + 1) * nu == nu * q + nu) by (nonlinear_arith);
    if r == 0 {
        lemma_fundamental_div_mod_converse(k + nu - 1, nu, q, nu - 1);
        lemma_fundamental_div_mod_converse(k + nu, nu, q + 1, 0);
    } else {
        lemma_fundamental_div_mod_converse(k + nu - 1, nu, q + 1, r - 1);
        lemma_fundamental_div_mod_converse(k + nu, nu, q + 1, r);
    }
}

/// `scale tau^k` for `k < count`, skipping the multiples of `nu` when
/// `skip == Some(nu)` (then entry `i` is `k = rem_k(nu, i)`).
/// Rust: `emit_powers` in `encrypt_into`.
pub fn tau_powers(scale: &Fr, tau: &Fr, count: usize, skip: Option<usize>) -> (r: Vec<Fr>)
    requires
        scale.wf(), tau.wf(), count < BND(),
        match skip { Some(nu) => 2 <= nu < BND(), None => true },
    ensures
        wfs(r@),
        match skip {
            None => r.len() == count
                && forall|k: int| 0 <= k < count ==> (#[trigger] r@[k]).v() == fmul(scale.v(), fpow(tau.v(), k as nat)),
            Some(nu) => {
                &&& r.len() == count - ceil_div(count as int, nu as int)
                &&& forall|i: int| 0 <= i < r.len() ==> (#[trigger] r@[i]).v() == fmul(scale.v(), fpow(tau.v(), rem_k(nu as int, i) as nat))
                    && rem_k(nu as int, i) < count
                &&& forall|k: int| 0 <= k < count && k % (nu as int) != 0 ==> #[trigger] (k - k / (nu as int) - 1) < r.len()
            },
        },
{
    let mut x = *scale;
    let mut r: Vec<Fr> = Vec::new();
    let mut k: usize = 0;
    proof {
        lemma_fr_canon(*scale);
        lemma_one_canon();
        lemma_fmul_one(scale.v());
        assert(fpow(tau.v(), 0) == 1);
        match skip {
            Some(nu) => {
                lemma_basic_div(nu as int - 1, nu as int);
            },
            None => {},
        }
    }
    while k < count
        invariant
            scale.wf(), tau.wf(), count < BND(), k <= count, x.wf(), wfs(r@),
            match skip { Some(nu) => 2 <= nu < BND(), None => true },
            x.v() == fmul(scale.v(), fpow(tau.v(), k as nat)),
            match skip {
                None => r.len() == k
                    && forall|kk: int| 0 <= kk < k ==> (#[trigger] r@[kk]).v() == fmul(scale.v(), fpow(tau.v(), kk as nat)),
                Some(nu) => {
                    &&& r.len() == k - ceil_div(k as int, nu as int)
                    &&& forall|i: int| 0 <= i < r.len() ==> (#[trigger] r@[i]).v() == fmul(scale.v(), fpow(tau.v(), rem_k(nu as int, i) as nat))
                        && rem_k(nu as int, i) < k
                    &&& forall|kk: int| 0 <= kk < k && kk % (nu as int) != 0 ==> #[trigger] (kk - kk / (nu as int) - 1) < r.len()
                },
            },
        decreases count - k,
    {
        let keep = match skip {
            None => true,
            Some(nu) => k % nu != 0,
        };
        let ghost len0 = r.len();
        proof {
            match skip {
                Some(nu) => {
                    lemma_ceil_step(k as int, nu as int);
                    if k % nu != 0 {
                        lemma_rem_index(nu as int, k as int);
                    }
                    lemma_div_pos_is_pos(k as int + nu as int - 1, nu as int);
                    lemma_div_is_ordered_by_denominator(k as int + nu as int - 1, 1, nu as int);
                },
                None => {},
            }
        }
        if keep {
            r.push(x);
        }
        proof {
            lemma_fpow_succ(tau.v(), k as nat);
            lemma_fmul_assoc(scale.v(), fpow(tau.v(), k as nat), tau.v());
        }
        x = fr::mul(&x, tau);
        k += 1;
    }
    r
}

/// Index `a w + e` of a block layout.
pub open spec fn idx2(a: int, w: int, e: int) -> int {
    a * w + e
}

proof fn lemma_idx2(a: int, w: int, e: int, na: int)
    requires 0 <= a < na, 0 <= e < w,
    ensures a * w <= idx2(a, w, e) < (a + 1) * w, (a + 1) * w <= na * w, 0 <= idx2(a, w, e) < na * w,
{
    assert((a + 1) * w <= na * w) by (nonlinear_arith) requires a + 1 <= na, w >= 0;
    assert(a * w >= 0) by (nonlinear_arith) requires a >= 0, w >= 0;
    assert((a + 1) * w == a * w + w) by (nonlinear_arith);
}

/// Rows of geometric sequences: entry `idx2(a, len, e)` is `x0s[a] ratio^e`.
/// Rust: the loops `x *= tau_delta`, `x *= ups` in `encrypt_into`.
pub fn geom_rows(x0s: &Vec<Fr>, ratio: &Fr, len: usize) -> (r: Vec<Fr>)
    requires wfs(x0s@), ratio.wf(), x0s.len() * len < BND(),
    ensures
        r.len() == x0s.len() * len, wfs(r@),
        forall|a: int, e: int| 0 <= a < x0s.len() && 0 <= e < len ==>
            (#[trigger] r@[idx2(a, len as int, e)]).v() == fmul(x0s@[a].v(), fpow(ratio.v(), e as nat)),
{
    let na = x0s.len();
    let mut r: Vec<Fr> = Vec::with_capacity(na * len);
    let mut a: usize = 0;
    while a < na
        invariant
            wfs(x0s@), ratio.wf(), na == x0s.len(), na * len < BND(), a <= na, wfs(r@), r.len() == a * len,
            forall|aa: int, e: int| 0 <= aa < a && 0 <= e < len ==>
                (#[trigger] r@[idx2(aa, len as int, e)]).v() == fmul(x0s@[aa].v(), fpow(ratio.v(), e as nat)),
        decreases na - a,
    {
        let mut x = x0s[a];
        let mut e: usize = 0;
        proof {
            lemma_fr_canon(x);
            lemma_one_canon();
            lemma_fmul_one(x.v());
            assert((a + 1) * len <= na * len) by (nonlinear_arith) requires a + 1 <= na;
            assert((a + 1) * len == a * len + len) by (nonlinear_arith);
        }
        while e < len
            invariant
                wfs(x0s@), ratio.wf(), na == x0s.len(), a < na, e <= len, x.wf(), wfs(r@),
                (a + 1) * len <= na * len, na * len < BND(), (a + 1) * len == a * len + len,
                r.len() == a * len + e,
                x.v() == fmul(x0s@[a as int].v(), fpow(ratio.v(), e as nat)),
                forall|aa: int, ee: int| 0 <= aa < a && 0 <= ee < len ==>
                    (#[trigger] r@[idx2(aa, len as int, ee)]).v() == fmul(x0s@[aa].v(), fpow(ratio.v(), ee as nat)),
                forall|ee: int| 0 <= ee < e ==>
                    (#[trigger] r@[idx2(a as int, len as int, ee)]).v() == fmul(x0s@[a as int].v(), fpow(ratio.v(), ee as nat)),
            decreases len - e,
        {
            proof {
                assert forall|aa: int, ee: int| 0 <= aa < a && 0 <= ee < len implies idx2(aa, len as int, ee) < r.len() by {
                    lemma_idx2(aa, len as int, ee, a as int);
                }
            }
            r.push(x);
            proof {
                lemma_fpow_succ(ratio.v(), e as nat);
                lemma_fmul_assoc(x0s@[a as int].v(), fpow(ratio.v(), e as nat), ratio.v());
                assert(idx2(a as int, len as int, e as int) == a * len + e);
            }
            x = fr::mul(&x, ratio);
            e += 1;
        }
        a += 1;
    }
    r
}

/// `fmul(1, fmul(fmul(a, t), zi)) == fmul(fmul(a, zi), t)`: reorder a row value.
proof fn lemma_row_val(a: int, zi: int, t: int)
    ensures fmul(1, fmul(fmul(a, t), zi)) == fmul(fmul(a, zi), t),
{
    lemma_fmul_assoc(a, zi, t);
    lemma_fmul_assoc(a, t, zi);
    lemma_fmul_comm(zi, t);
    lemma_canon_ops(fmul(a, t), zi);
    lemma_fmul_one(fmul(fmul(a, t), zi));
}

/// The key cell is Rust cell 0.
proof fn lemma_key_iff(p: SpecParams, cell: int)
    requires p.k1 > 0, p.k2 > 0, 0 <= cell < n_cells(p),
    ensures is_key_cell(cell_of_rust(p, cell)) == (cell == 0),
{
    lemma_rust_cell_bij(p);
    let cl = cell_of_rust(p, cell);
    if is_key_cell(cl) {
        assert(cl == key_cell());
    }
    if cell == 0 {
        assert(0int % (p.k1 as int) == 0 && 0int / (p.k1 as int) == 0);
        assert(0int % (p.k2 as int) == 0 && 0int / (p.k2 as int) == 0);
    }
}

/// One element of `B^quo`.
proof fn lemma_quo_elem(st: &EncAlg, dm: SpecQap, v: Forms, cell: int, jj: int, zkey: int, x0: int, rv: int)
    requires
        st.inv(), st.ok(dm, v), 0 <= cell < st.prm.k1 * (3 * st.prm.k2), 0 <= jj < st.prm.j,
        zkey == fmul(st.pb.z_tau.v(), fsub(st.c.tau.v(), st.pb.rho.v())),
        x0 == fmul(fmul(gamma(st.p(), st.cv(), cell_of_rust(st.p(), cell)),
            if cell == 0 { zkey } else { st.pb.z_tau.v() }), finv(st.c.zeta[0].v())),
        rv == fmul(x0, fpow(fpow(st.c.tau.v(), st.prm.delta as nat), jj as nat)),
    ensures g2_exp(st.p(), dm, v, st.cv(), G2Idx::QB(false, cell_of_rust(st.p(), cell), jj)) == rv,
{
    let p = st.p();
    let cv = st.cv();
    let tau = st.c.tau.v();
    let cl = cell_of_rust(p, cell);
    lemma_prm_n(&st.prm);
    lemma_key_iff(p, cell);
    lemma_fpow_mul(tau, st.prm.delta as nat, jj as nat);
    assert((p.delta * jj) as nat == (st.prm.delta as nat) * (jj as nat));
    if cell == 0 {
        lemma_peval_xminus(dm.z, dm.pts.rho, tau);
        lemma_mod_noops(tau, dm.pts.rho);
    }
    assert(peval(z_cell(dm, cl), cv.tau) == (if cell == 0 { zkey } else { st.pb.z_tau.v() }));
    lemma_row_val(fmul(gamma(p, cv, cl), peval(z_cell(dm, cl), cv.tau)), finv(cv.zeta[0]), fpow(cv.tau, (p.delta * jj) as nat));
}

impl EncAlg {
    /// `P^quo_k = zeta tau^k` for `k < Delta`.
    pub fn p_quo(&self) -> (r: Vec<Fr>)
        requires self.inv(),
        ensures
            r.len() == self.prm.delta, wfs(r@),
            forall|dm: SpecQap, k: int| 0 <= k < self.prm.delta ==> #[trigger] g1_exp(self.p(), dm, self.cv(), G1Idx::QP(k)) == r@[k].v(),
    {
        tau_powers(&self.c.zeta[0], &self.c.tau, self.prm.delta, None)
    }

    /// `P^rem_k = zeta' tau^k` for `k < Delta'` with `nu` not dividing `k`;
    /// entry `i` is `k = rem_k(nu, i)`.
    pub fn p_rem(&self) -> (r: Vec<Fr>)
        requires self.inv(),
        ensures
            r.len() == self.prm.delta2 - ceil_div(self.prm.delta2 as int, self.prm.nu as int), wfs(r@),
            forall|dm: SpecQap, i: int| 0 <= i < r.len() ==>
                #[trigger] g1_exp(self.p(), dm, self.cv(), G1Idx::RP(rem_k(self.prm.nu as int, i))) == r@[i].v()
                && rem_k(self.prm.nu as int, i) < self.prm.delta2,
            forall|k: int| 0 <= k < self.prm.delta2 && k % (self.prm.nu as int) != 0 ==>
                #[trigger] (k - k / (self.prm.nu as int) - 1) < r.len(),
    {
        tau_powers(&self.c.zeta[1], &self.c.tau, self.prm.delta2, Some(self.prm.nu))
    }

    /// `Y_i = zeta'' y_i`.
    pub fn y_col(&self) -> (r: Vec<Fr>)
        requires self.inv(),
        ensures
            r.len() == self.prm.n_vars + 1, wfs(r@),
            forall|dm: SpecQap, i: int| 0 <= i <= self.prm.n_vars ==> #[trigger] g1_exp(self.p(), dm, self.cv(), G1Idx::GY(i)) == r@[i].v(),
    {
        let n1 = self.prm.n_vars + 1;
        let mut r: Vec<Fr> = Vec::with_capacity(n1);
        let mut i: usize = 0;
        while i < n1
            invariant
                self.inv(), n1 == self.prm.n_vars + 1, i <= n1, r.len() == i, wfs(r@),
                forall|ii: int| 0 <= ii < i ==> (#[trigger] r@[ii]).v() == fmul(self.c.y@[ii].v(), self.c.zeta[2].v()),
            decreases n1 - i,
        {
            r.push(fr::mul(&self.c.y[i], &self.c.zeta[2]));
            i += 1;
        }
        proof {
            assert forall|dm: SpecQap, i: int| 0 <= i <= self.prm.n_vars implies #[trigger] g1_exp(self.p(), dm, self.cv(), G1Idx::GY(i)) == r@[i].v() by {
                lemma_fmul_comm(self.c.y@[i].v(), self.c.zeta[2].v());
            }
        }
        r
    }

    /// `B^quo_{c,j} = gamma_c Z_c(tau) tau^(j Delta) / zeta` at `c J + j`.
    pub fn b_quo(&self) -> (r: Vec<Fr>)
        requires self.inv(),
        ensures
            r.len() == self.prm.k1 * (3 * self.prm.k2) * self.prm.j, wfs(r@),
            forall|dm: SpecQap, v: Forms, cell: int, jj: int|
                #[trigger] self.ok(dm, v) && 0 <= cell < self.prm.k1 * (3 * self.prm.k2) && 0 <= jj < self.prm.j ==>
                #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::QB(false, cell_of_rust(self.p(), cell), jj))
                    == r@[idx2(cell, self.prm.j as int, jj)].v(),
    {
        proof {
            lemma_prm_n(&self.prm);
        }
        let nc = self.prm.k1 * (3 * self.prm.k2);
        let tau = self.c.tau;
        let zkey = fr::mul(&self.pb.z_tau, &fr::sub(&tau, &self.pb.rho));
        let mut x0s: Vec<Fr> = Vec::with_capacity(nc);
        let mut cell: usize = 0;
        while cell < nc
            invariant
                self.inv(), nc == self.prm.k1 * (3 * self.prm.k2), cell <= nc, x0s.len() == cell, wfs(x0s@),
                zkey.wf(), zkey.v() == fmul(self.pb.z_tau.v(), fsub(tau.v(), self.pb.rho.v())), tau == self.c.tau,
                forall|i: int| 0 <= i < cell ==> (#[trigger] x0s@[i]).v() == fmul(fmul(
                    gamma(self.p(), self.cv(), cell_of_rust(self.p(), i)),
                    if i == 0 { zkey.v() } else { self.pb.z_tau.v() }), finv(self.c.zeta[0].v())),
            decreases nc - cell,
        {
            let zc = if cell == 0 { zkey } else { self.pb.z_tau };
            let g = self.gamma(cell);
            x0s.push(fr::mul(&fr::mul(&g, &zc), &self.zeta_inv[0]));
            cell += 1;
        }
        let td = pow_u64(&tau, self.prm.delta as u64);
        let r = geom_rows(&x0s, &td, self.prm.j);
        proof {
            assert forall|dm: SpecQap, v: Forms, cell: int, jj: int|
                #[trigger] self.ok(dm, v) && 0 <= cell < nc && 0 <= jj < self.prm.j implies
                #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::QB(false, cell_of_rust(self.p(), cell), jj))
                    == r@[idx2(cell, self.prm.j as int, jj)].v() by {
                lemma_quo_elem(self, dm, v, cell, jj, zkey.v(), x0s@[cell].v(), r@[idx2(cell, self.prm.j as int, jj)].v());
            }
        }
        r
    }

    /// `B^rem_{c,j} = gamma_c Z_0(tau) tau^(j Delta') / zeta'` at `c J' + j`.
    pub fn b_rem(&self) -> (r: Vec<Fr>)
        requires self.inv(),
        ensures
            r.len() == self.prm.k1 * (3 * self.prm.k2) * self.prm.j2, wfs(r@),
            forall|dm: SpecQap, v: Forms, cell: int, jj: int|
                #[trigger] self.ok(dm, v) && 0 <= cell < self.prm.k1 * (3 * self.prm.k2) && 0 <= jj < self.prm.j2 ==>
                #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::RB(false, cell_of_rust(self.p(), cell), jj))
                    == r@[idx2(cell, self.prm.j2 as int, jj)].v(),
    {
        proof {
            lemma_prm_n(&self.prm);
        }
        let nc = self.prm.k1 * (3 * self.prm.k2);
        let tau = self.c.tau;
        let mut x0s: Vec<Fr> = Vec::with_capacity(nc);
        let mut cell: usize = 0;
        while cell < nc
            invariant
                self.inv(), nc == self.prm.k1 * (3 * self.prm.k2), cell <= nc, x0s.len() == cell, wfs(x0s@),
                forall|i: int| 0 <= i < cell ==> (#[trigger] x0s@[i]).v() == fmul(fmul(
                    gamma(self.p(), self.cv(), cell_of_rust(self.p(), i)), self.pb.z0_tau.v()), finv(self.c.zeta[1].v())),
            decreases nc - cell,
        {
            let g = self.gamma(cell);
            x0s.push(fr::mul(&fr::mul(&g, &self.pb.z0_tau), &self.zeta_inv[1]));
            cell += 1;
        }
        let td = pow_u64(&tau, self.prm.delta2 as u64);
        let r = geom_rows(&x0s, &td, self.prm.j2);
        proof {
            let p = self.p();
            let cv = self.cv();
            assert forall|dm: SpecQap, v: Forms, cell: int, jj: int|
                #[trigger] self.ok(dm, v) && 0 <= cell < nc && 0 <= jj < self.prm.j2 implies
                #[trigger] g2_exp(p, dm, v, cv, G2Idx::RB(false, cell_of_rust(p, cell), jj)) == r@[idx2(cell, self.prm.j2 as int, jj)].v() by {
                let cl = cell_of_rust(p, cell);
                lemma_fpow_mul(tau.v(), self.prm.delta2 as nat, jj as nat);
                assert((p.delta2 * jj) as nat == (self.prm.delta2 as nat) * (jj as nat));
                lemma_row_val(fmul(gamma(p, cv, cl), peval(dm.z0, cv.tau)), finv(cv.zeta[1]), fpow(cv.tau, (p.delta2 * jj) as nat));
            }
        }
        r
    }

    /// `B^0_{a,e} = pi eta_a P(ups) ups^e / zeta''` at `a (n - 1) + e`.
    pub fn b_tie(&self) -> (r: Vec<Fr>)
        requires self.inv(),
        ensures
            r.len() == 3 * (self.prm.n - 1), wfs(r@),
            forall|dm: SpecQap, v: Forms, a: int, e: int| 0 <= a < 3 && 0 <= e < self.prm.n - 1 ==>
                #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::GM(false, a + 1, e)) == r@[idx2(a, self.prm.n - 1, e)].v(),
    {
        proof {
            lemma_prm_n(&self.prm);
        }
        let c = &self.c;
        let p_ups = fr::sub(&pow_u64(&c.ups, self.prm.n as u64), &self.prm.c0);
        let mut x0s: Vec<Fr> = Vec::with_capacity(3);
        let mut a: usize = 0;
        while a < 3
            invariant
                self.inv(), c == &self.c, a <= 3, x0s.len() == a, wfs(x0s@), p_ups.wf(),
                p_ups.v() == kummer_at_u(self.p(), self.cv()),
                forall|i: int| 0 <= i < a ==> (#[trigger] x0s@[i]).v() == fmul(fmul(fmul(c.pi.v(), c_tie(self.cv(), i + 1)), p_ups.v()), finv(c.zeta[2].v())),
            decreases 3 - a,
        {
            proof {
                assert(c_tie(self.cv(), a + 1) == c.eta[a as int].v());
            }
            x0s.push(fr::mul(&fr::mul(&fr::mul(&c.pi, &c.eta[a]), &p_ups), &self.zeta_inv[2]));
            a += 1;
        }
        let r = geom_rows(&x0s, &c.ups, self.prm.n - 1);
        proof {
            let p = self.p();
            let cv = self.cv();
            assert forall|dm: SpecQap, v: Forms, a: int, e: int| 0 <= a < 3 && 0 <= e < self.prm.n - 1 implies
                #[trigger] g2_exp(p, dm, v, cv, G2Idx::GM(false, a + 1, e)) == r@[idx2(a, self.prm.n - 1, e)].v() by {
                lemma_row_val(fmul(fmul(cv.pi, c_tie(cv, a + 1)), kummer_at_u(p, cv)), finv(cv.zeta[2]), fpow(cv.ups, e as nat));
            }
        }
        r
    }

    /// `B^iota_{a,e} = pi eta_a eps^iota ups^e / zeta''` at `i (2n - 1) + e`,
    /// for the Rust `CROSS` order `i`; Lean's order is `rust_cross_to_lean(i)`.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub fn b_cross(&self) -> (r: Vec<Fr>)
        requires self.inv(),
        ensures
            r.len() == 5 * (2 * self.prm.n - 1), wfs(r@),
            forall|dm: SpecQap, v: Forms, i: int, e: int| 0 <= i < 5 && 0 <= e < 2 * self.prm.n - 1 ==>
                #[trigger] g2_exp(self.p(), dm, v, self.cv(), G2Idx::GB(false, rust_cross_to_lean(i), e))
                    == r@[idx2(i, 2 * self.prm.n - 1, e)].v(),
    {
        proof {
            lemma_prm_n(&self.prm);
        }
        let c = &self.c;
        let mut x0s: Vec<Fr> = Vec::with_capacity(5);
        let mut i: usize = 0;
        while i < 5
            invariant
                self.inv(), c == &self.c, i <= 5, x0s.len() == i, wfs(x0s@),
                forall|ii: int| 0 <= ii < i ==> (#[trigger] x0s@[ii]).v()
                    == fmul(fmul(c.pi.v(), cross_val(self.cv(), rust_cross_to_lean(ii))), finv(c.zeta[2].v())),
            decreases 5 - i,
        {
            // CROSS = [(1,+1), (2,+1), (2,-1), (3,+1), (3,-1)] with 0-based a.
            let a: usize = if i == 0 { 0 } else if i <= 2 { 1 } else { 2 };
            let plus = i == 0 || i == 1 || i == 3;
            let e = if plus { c.eps } else { self.eps_inv };
            let x = fr::mul(&fr::mul(&fr::mul(&c.pi, &c.eta[a]), &e), &self.zeta_inv[2]);
            proof {
                lemma_fmul_assoc(c.pi.v(), c.eta[a as int].v(), e.v());
                assert(cross_val(self.cv(), rust_cross_to_lean(i as int)) == fmul(c.eta[a as int].v(), e.v()));
            }
            x0s.push(x);
            i += 1;
        }
        let r = geom_rows(&x0s, &c.ups, 2 * self.prm.n - 1);
        proof {
            let p = self.p();
            let cv = self.cv();
            assert forall|dm: SpecQap, v: Forms, i: int, e: int| 0 <= i < 5 && 0 <= e < 2 * self.prm.n - 1 implies
                #[trigger] g2_exp(p, dm, v, cv, G2Idx::GB(false, rust_cross_to_lean(i), e)) == r@[idx2(i, 2 * self.prm.n - 1, e)].v() by {
                lemma_row_val(fmul(cv.pi, cross_val(cv, rust_cross_to_lean(i))), finv(cv.zeta[2]), fpow(cv.ups, e as nat));
            }
        }
        r
    }
}

// ------------------------------------------------------------------
// The scalar vectors of Dec. Rust: scheme.rs (`decrypt_from`).
// Spec: spec/dec.rs (`psi`, `eval_comb`), spec/cancel.rs (`b_w_scalars`).
// ------------------------------------------------------------------

/// Line 5: the weights `xi_(k1, leg)` for `k1 < K1`, the scalars of
/// `F_w^leg = sum_k1 xi_(k1, leg) F_w^k1`.
pub fn f_leg_scalars(grid: &Grid, xi: &Vec<Fr>, leg: usize) -> (r: Vec<Fr>)
    requires grid.wf(), leg < 3 * grid.k2, xi.len() == grid.k1 * (3 * grid.k2), wfs(xi@),
    ensures
        r.len() == grid.k1, wfs(r@),
        forall|p: SpecParams, k: int| grid.fits(p) && 0 <= k < grid.k1 ==>
            r@[k].v() == coef(vals(xi@), #[trigger] rust_cell(p, k, leg as int)),
{
    let mut r: Vec<Fr> = Vec::with_capacity(grid.k1);
    let mut k: usize = 0;
    while k < grid.k1
        invariant
            grid.wf(), leg < 3 * grid.k2, xi.len() == grid.k1 * (3 * grid.k2), wfs(xi@), k <= grid.k1, r.len() == k, wfs(r@),
            forall|p: SpecParams, kk: int| grid.fits(p) && 0 <= kk < k ==>
                r@[kk].v() == coef(vals(xi@), #[trigger] rust_cell(p, kk, leg as int)),
        decreases grid.k1 - k,
    {
        let c = grid.cell(k, leg);
        r.push(xi[c]);
        k += 1;
    }
    r
}

/// Line 6: `coef(h, base + k)` for `k < len` (0 past the end of `h`).
/// Rust: `hk`, `ho` in `decrypt_from` with `base = j Delta + off`.
pub fn chunk(h: &Vec<Fr>, base: usize, len: usize) -> (r: Vec<Fr>)
    requires wfs(h@), base + len < BND(),
    ensures
        r.len() == len, wfs(r@),
        forall|k: int| 0 <= k < len ==> (#[trigger] r@[k]).v() == coef(vals(h@), base + k),
{
    let z = fr::zero();
    let mut r: Vec<Fr> = Vec::with_capacity(len);
    let mut k: usize = 0;
    while k < len
        invariant
            wfs(h@), base + len < BND(), k <= len, r.len() == k, wfs(r@), z.wf(), z.v() == 0,
            forall|kk: int| 0 <= kk < k ==> (#[trigger] r@[kk]).v() == coef(vals(h@), base + kk),
        decreases len - k,
    {
        let i = base + k;
        r.push(if i < h.len() { h[i] } else { z });
        k += 1;
    }
    r
}

/// Line 6: `coef(r_w, j Delta' + rem_k(nu, i))` for `i` in `[off, off + len)`.
/// The powers `P^rem` skip the multiples of `nu`, so entry `i` of `p_rem`
/// holds `k = rem_k(nu, i) = i + 1 + i / (nu - 1)` (`lemma_rem_k`, `lemma_rem_index`).
pub fn rem_chunk(r_w: &Vec<Fr>, j: usize, delta2: usize, nu: usize, off: usize, len: usize) -> (r: Vec<Fr>)
    requires wfs(r_w@), 2 <= nu < BND(), j * delta2 + 2 * (off + len) + 1 < BND(),
    ensures
        r.len() == len, wfs(r@),
        forall|t: int| 0 <= t < len ==> (#[trigger] r@[t]).v() == coef(vals(r_w@), j * delta2 + rem_k(nu as int, off + t)),
{
    let z = fr::zero();
    let base = j * delta2;
    let mut r: Vec<Fr> = Vec::with_capacity(len);
    let mut t: usize = 0;
    while t < len
        invariant
            wfs(r_w@), 2 <= nu < BND(), j * delta2 + 2 * (off + len) + 1 < BND(), base == j * delta2,
            t <= len, r.len() == t, wfs(r@), z.wf(), z.v() == 0,
            forall|tt: int| 0 <= tt < t ==> (#[trigger] r@[tt]).v() == coef(vals(r_w@), j * delta2 + rem_k(nu as int, off + tt)),
        decreases len - t,
    {
        let i = off + t;
        proof {
            lemma_div_is_ordered_by_denominator(i as int, 1, nu as int - 1);
        }
        let k = base + i + 1 + i / (nu - 1);
        r.push(if k < r_w.len() { r_w[k] } else { z });
        t += 1;
    }
    r
}

/// `out += src`.
fn append(out: &mut Vec<Fr>, src: &Vec<Fr>)
    requires wfs(old(out)@), wfs(src@),
    ensures wfs(final(out)@), vals(final(out)@) == vals(old(out)@) + vals(src@),
{
    let ghost o = vals(out@);
    let mut i: usize = 0;
    while i < src.len()
        invariant
            wfs(out@), wfs(src@), i <= src.len(), vals(out@) == o + vals(src@).take(i as int),
        decreases src.len() - i,
    {
        let ghost before = vals(out@);
        out.push(src[i]);
        assert(vals(out@) =~= before.push(src@[i as int].v()));
        assert(vals(src@).take(i + 1) =~= vals(src@).take(i as int).push(src@[i as int].v()));
        assert(o + vals(src@).take(i + 1) =~= (o + vals(src@).take(i as int)).push(src@[i as int].v()));
        i += 1;
    }
    assert(vals(src@).take(src.len() as int) =~= vals(src@));
}

/// Line 7: the scalars of the cancellation bases, `x^0_1..3` then the five
/// cross polynomials (Rust `CROSS` order).
pub fn b_w_scalars(cc: &Canc) -> (r: Vec<Fr>)
    requires
        cc.x0.len() == 3, cc.cross.len() == 5,
        forall|a: int| 0 <= a < 3 ==> wfs(#[trigger] cc.x0@[a]@),
        forall|i: int| 0 <= i < 5 ==> wfs(#[trigger] cc.cross@[i]@),
    ensures
        wfs(r@),
        vals(r@) == vals(cc.x0@[0]@) + vals(cc.x0@[1]@) + vals(cc.x0@[2]@)
            + vals(cc.cross@[0]@) + vals(cc.cross@[1]@) + vals(cc.cross@[2]@) + vals(cc.cross@[3]@) + vals(cc.cross@[4]@),
        forall|p: SpecParams, xi: Seq<int>, z: Seq<int>| #[trigger] canc_ok(p, xi, z, *cc) ==>
            vals(r@) == crate::spec::cancel::b_w_scalars(p, xi, z),
{
    let mut r: Vec<Fr> = Vec::new();
    assert(vals(r@) =~= Seq::<int>::empty());
    append(&mut r, &cc.x0[0]);
    append(&mut r, &cc.x0[1]);
    append(&mut r, &cc.x0[2]);
    append(&mut r, &cc.cross[0]);
    append(&mut r, &cc.cross[1]);
    append(&mut r, &cc.cross[2]);
    append(&mut r, &cc.cross[3]);
    append(&mut r, &cc.cross[4]);
    proof {
        assert(Seq::<int>::empty() + vals(cc.x0@[0]@) =~= vals(cc.x0@[0]@));
        assert forall|p: SpecParams, xi: Seq<int>, z: Seq<int>| #[trigger] canc_ok(p, xi, z, *cc) implies
            vals(r@) == crate::spec::cancel::b_w_scalars(p, xi, z) by {
            assert(vals(cc.x0@[0]@) == x0(p, xi, z, 1));
            assert(vals(cc.x0@[1]@) == x0(p, xi, z, 2));
            assert(vals(cc.x0@[2]@) == x0(p, xi, z, 3));
            assert(vals(cc.cross@[0]@) == x_cross(p, xi, z, 0));
            assert(vals(cc.cross@[1]@) == x_cross(p, xi, z, 1));
            assert(vals(cc.cross@[2]@) == x_cross(p, xi, z, 2));
            assert(vals(cc.cross@[3]@) == x_cross(p, xi, z, 3));
            assert(vals(cc.cross@[4]@) == x_cross(p, xi, z, 4));
        }
    }
    r
}

} // verus!
