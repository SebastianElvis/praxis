//! The QAP of a system (Definition 4.6, Lemma 4.7, Equation (4)), verified.
//!
//! Evaluation points sit in the domain `H` in bit-reversed order: first the
//! `n_c` cosets `K_t` of the subgroup of order `nu`, then `d_0, ..., d_N`,
//! then `rho`. In coset `K_t` the points of the products come first and
//! `p'_t` follows them. So position `t nu + f` holds product `f`, position
//! `t nu + F_t` holds `p'_t`, position `nu n_c + j` holds `d_j`, and
//! position `D - 1` holds `rho`. `math/qap_pts.rs` proves that this layout
//! is the Lean instance `rust_row_points` and that it is admissible.
//!
//! The polynomials `A_i`, `B_i` are never stored. `ab_at` gives their
//! values at `tau`, and `witness_polys` gives the quotients of Equation (4).
use crate::domain::*;
use crate::field::fr;
use crate::field::fr::Fr;
#[cfg(verus_keep_ghost)]
use crate::math::ext_spec::{lemma_fsum_one, lemma_fsum_swap, lemma_fsum_tail_zero};
use crate::math::interp::*;
use crate::math::modq::*;
use crate::math::ntt_spec::*;
use crate::math::poly::*;
use crate::math::qap_pts::*;
use crate::math::qap_vals::*;
use crate::ntt::{coset_fft, coset_ifft, powers, zero_vec};
#[cfg(verus_keep_ghost)]
use crate::ntt::{all_wf, fvals, lemma_fr_canon, lemma_fvals_canon};
use crate::spec::alg::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The QAP data.
// ---------------------------------------------------------------------------

/// The public QAP data: the domain, the shape, and the blocks of the point sets.
pub struct Qap {
    pub dom: Domain,
    pub n_vars: usize,
    pub n_c: usize,
    pub nu: usize,
    /// `nu = 2^log_nu`.
    pub log_nu: usize,
    /// `D = N + 2 + nu n_c`.
    pub d: usize,
    /// Blocks of `P = [0, D)`.
    pub blocks_p: Vec<Block>,
    /// Blocks of `P_0 = [nu n_c, D)`: the points `d_0..d_N, rho`.
    pub blocks_p0: Vec<Block>,
    /// Blocks of `H \ P = [D, |H|)`.
    pub blocks_q: Vec<Block>,
    pub rho: Fr,
    /// `Z(rho) = prod_{p in P, p != rho} (rho - p)`.
    pub z_rho: Fr,
    /// The shift `g` of the coset `g H` used by `witness_polys`. `g^{|H|} != 1`.
    pub shift: Fr,
}

impl Qap {
    /// The parameters that the QAP uses: `N`, `n_c`, `nu`.
    pub open spec fn sp(&self) -> SpecParams {
        SpecParams {
            n_vars: self.n_vars as nat, n_c: self.n_c as nat, nu: self.nu as nat,
            n: 0, c0: 0, omega: 0, k1: 0, k2: 0, d_r: 0, k: 0, ell: 0, g: 0, j: 0, delta: 0, j2: 0, delta2: 0,
        }
    }

    /// The generator `h` of `H`.
    pub open spec fn h(&self) -> int {
        self.dom.gen.v()
    }

    /// The evaluation points of a system `s` (Lean `RowPoints`).
    pub open spec fn pts(&self, s: SpecSystem) -> RowPoints {
        rust_row_points(self.sp(), self.h(), s)
    }

    /// The spec QAP of a system `s` (Lean `toQAP`).
    #[verifier::opaque]
    pub open spec fn spec_qap(&self, s: SpecSystem) -> SpecQap {
        to_qap(self.sp(), self.pts(s), s)
    }

    #[verifier::opaque]
    pub open spec fn wf(&self) -> bool {
        &&& dom_ok(self.sp(), self.log_nu as nat, self.dom)
        &&& self.d == d_pts(self.sp())
        &&& self.dom.log <= 28
        &&& tiles(self.dom, self.blocks_p@, 0, self.d as int)
        &&& tiles(self.dom, self.blocks_p0@, (self.nu * self.n_c) as int, self.d as int)
        &&& tiles(self.dom, self.blocks_q@, self.d as int, self.dom.size as int)
        &&& self.rho.wf() && self.rho.v() == self.dom.pt(self.d - 1)
        &&& self.z_rho.wf() && self.z_rho.v() == pdiff(self.dom, 0, (self.d - 1) as nat, self.rho.v())
        &&& self.z_rho.v() != 0
        &&& self.shift.wf() && fpow(self.shift.v(), self.dom.size as nat) != 1 && self.shift.v() != 0
    }
}

/// Facts that follow from `wf`.
pub proof fn lemma_qap_facts(q: &Qap)
    requires q.wf(),
    ensures
        q.d <= q.dom.size, q.dom.size <= 0x1000_0000, q.nu >= 1, q.nu * q.n_c < q.d,
        q.d == q.n_vars + 2 + q.nu * q.n_c, q.log_nu <= q.dom.log, q.n_c >= 1,
        is_root(q.dom.gen.v(), q.dom.log as nat), q.dom.wf(),
{
    reveal(Qap::wf);
    lemma_dom_facts(q.sp(), q.log_nu as nat, q.dom);
    lemma_p2_mono(q.dom.log as nat, 28);
    assert(p2(28) == 0x1000_0000) by (compute_only);
}

/// `L_k(tau)`, the Lagrange polynomial of position `k` at `tau`.
#[verifier::opaque]
pub open spec fn lag_val(q: Qap, k: int, tau: int) -> int {
    peval(lag_poly(q.sp(), q.dom, k), tau)
}

/// The points of a valid QAP are admissible for every system in shape
/// (Definition 4.6), so `spec_qap(s)` is a valid QAP (Lean `ValidQAP`).
pub proof fn lemma_qap_admissible(q: &Qap, s: SpecSystem)
    requires q.wf(), in_shape(q.sp(), s),
    ensures admissible(q.sp(), q.pts(s)),
{
    lemma_qap_dom(q);
    lemma_admissible_core(q.sp(), q.log_nu as nat, q.h(), s);
}

/// The simple fields of `wf`.
pub proof fn lemma_qap_basic(q: &Qap)
    requires q.wf(),
    ensures
        q.rho.wf(), q.rho.v() == q.dom.pt(q.d - 1), q.z_rho.wf(), q.z_rho.v() != 0,
        q.shift.wf(), q.shift.v() != 0, fpow(q.shift.v(), q.dom.size as nat) != 1, q.dom.wf(),
{
    reveal(Qap::wf);
}

/// The domain of `wf`.
pub proof fn lemma_qap_dom(q: &Qap)
    requires q.wf(),
    ensures dom_ok(q.sp(), q.log_nu as nat, q.dom), q.d == d_pts(q.sp()),
{
    reveal(Qap::wf);
}

/// The tilings of `wf`, and the points `rho`, `Z(rho)`, the shift.
pub proof fn lemma_qap_tiles(q: &Qap)
    requires q.wf(),
    ensures
        dom_ok(q.sp(), q.log_nu as nat, q.dom),
        tiles(q.dom, q.blocks_p@, 0, q.d as int),
        tiles(q.dom, q.blocks_p0@, (q.nu * q.n_c) as int, q.d as int),
        tiles(q.dom, q.blocks_q@, q.d as int, q.dom.size as int),
        q.rho.wf(), q.rho.v() == q.dom.pt(q.d - 1),
        q.z_rho.wf(), q.z_rho.v() == pdiff(q.dom, 0, (q.d - 1) as nat, q.rho.v()), q.z_rho.v() != 0,
        q.shift.wf(), fpow(q.shift.v(), q.dom.size as nat) != 1, q.shift.v() != 0,
{
    reveal(Qap::wf);
}

/// `Z_P(x) = Z(x) (x - rho)`.
pub proof fn lemma_zp_split(q: &Qap, x: int)
    requires q.wf(),
    ensures pdiff(q.dom, 0, q.d as nat, x) == fmul(pdiff(q.dom, 0, (q.d - 1) as nat, x), fsub(x, q.rho.v())),
{
    lemma_qap_tiles(q);
    lemma_qap_facts(q);
    lemma_pdiff_split(q.dom, 0, (q.d - 1) as nat, 1, x);
    let f = |k: int| fsub(x, q.dom.pt((q.d - 1) + k));
    assert(fprod(1, f) == fmul(fprod(0, f), f(0)));
    lemma_canon_ops(x, q.rho.v());
    lemma_fmul_one(f(0));
}

/// `pdiff` at a point of the range is 0.
pub proof fn lemma_pdiff_root(d: Domain, lo: int, n: nat, pos: int)
    requires lo <= pos < lo + n,
    ensures pdiff(d, lo, n, d.pt(pos)) == 0,
{
    lemma_q_pos();
    let x = d.pt(pos);
    lemma_fsub_zero(x, x);
    lemma_fprod_zero(n, |k: int| fsub(x, d.pt(lo + k)), pos - lo);
}

/// `pdiff` over distinct points at another point is nonzero.
pub proof fn lemma_pdiff_nonzero(d: Domain, lo: int, n: nat, pos: int)
    requires d.wf(), 0 <= lo, lo + n <= d.size, 0 <= pos < d.size, !(lo <= pos < lo + n),
    ensures pdiff(d, lo, n, d.pt(pos)) != 0, canon(pdiff(d, lo, n, d.pt(pos))),
{
    let x = d.pt(pos);
    let f = |k: int| fsub(x, d.pt(lo + k));
    assert forall|k: int| 0 <= k < n implies canon(#[trigger] f(k)) && f(k) != 0 by {
        lemma_pt_diff_nonzero(d, pos, lo + k);
    }
    lemma_fprod_nonzero(n, f);
    lemma_fprod_canon(n, f);
}

/// `x - pt(k) != 0` when `pdiff` over a range with `k` is nonzero.
pub proof fn lemma_pdiff_factor(d: Domain, lo: int, n: nat, k: int, x: int)
    requires lo <= k < lo + n, pdiff(d, lo, n, x) != 0,
    ensures fsub(x, d.pt(k)) != 0,
{
    if fsub(x, d.pt(k)) == 0 {
        lemma_q_pos();
        lemma_fprod_zero(n, |m: int| fsub(x, d.pt(lo + m)), k - lo);
    }
}

// ---------------------------------------------------------------------------
// Small exec helpers.
// ---------------------------------------------------------------------------

/// The points `pt(0), ..., pt(len - 1)`, with one multiplication each.
pub fn elems(d: &Domain, len: usize) -> (out: Vec<Fr>)
    requires d.wf(), len <= d.size,
    ensures out.len() == len, all_wf(out@), forall|k: int| 0 <= k < len ==> #[trigger] out[k].v() == d.pt(k),
{
    let t: usize = if d.log < 10 { d.log } else { 10 };
    proof { lemma_p2_mono(t as nat, d.log as nat); }
    let m = p2_exec(t);
    let g = d.sub_gen_exec(t);
    let pw = powers(&g, m);
    let mut tab: Vec<Fr> = Vec::with_capacity(m);
    let mut j: usize = 0;
    while j < m
        invariant
            j <= m, m == p2(t as nat), tab.len() == j, pw.len() == m, t <= d.log, d.wf(),
            forall|i: int| 0 <= i < m ==> (#[trigger] pw[i]).wf() && pw[i].v() == fpow(g.v(), i as nat),
            forall|i: int| 0 <= i < j ==> (#[trigger] tab[i]).wf() && tab[i].v() == fpow(g.v(), spec_bitrev(i as nat, t as nat)),
        decreases m - j,
    {
        let k = crate::ntt::bitrev(j, t);
        tab.push(pw[k]);
        j += 1;
    }
    let mut out: Vec<Fr> = Vec::with_capacity(len);
    let mut s: usize = 0;
    proof { lemma_p2_pos(t as nat); }
    while s < len
        invariant
            s <= len, len <= d.size, out.len() == s, s == len || (s as nat) % p2(t as nat) == 0,
            m == p2(t as nat), m >= 1, tab.len() == m, t <= d.log, d.wf(), g.v() == d.sub_gen(t as nat),
            forall|i: int| 0 <= i < m ==> (#[trigger] tab[i]).wf() && tab[i].v() == fpow(g.v(), spec_bitrev(i as nat, t as nat)),
            forall|k: int| 0 <= k < s ==> (#[trigger] out[k]).wf() && out[k].v() == d.pt(k),
        decreases len - s,
    {
        let delta = d.elem(s);
        let e = if len - s < m { len - s } else { m };
        let mut j: usize = 0;
        while j < e
            invariant
                j <= e, e <= m, s + e <= len, out.len() == s + j, (s as nat) % p2(t as nat) == 0,
                m == p2(t as nat), tab.len() == m, t <= d.log, d.wf(), g.v() == d.sub_gen(t as nat),
                delta.wf(), delta.v() == d.pt(s as int),
                forall|i: int| 0 <= i < m ==> (#[trigger] tab[i]).wf() && tab[i].v() == fpow(g.v(), spec_bitrev(i as nat, t as nat)),
                forall|k: int| 0 <= k < s + j ==> (#[trigger] out[k]).wf() && out[k].v() == d.pt(k),
            decreases e - j,
        {
            proof {
                lemma_block_elem(d.gen.v(), d.log as nat, s as nat, t as nat, j as nat);
                assert(s as nat + j as nat == (s + j) as nat);
            }
            out.push(fr::mul(&delta, &tab[j]));
            j += 1;
        }
        proof {
            if e == m {
                lemma_mod_add_multiples_vanish(s as int, m as int);
            }
        }
        s = s + e;
    }
    out
}

proof fn lemma_batch_step(iv: int, pi: int, vi: int)
    ensures
        fmul(vi, fmul(iv, pi)) == fmul(iv, fmul(pi, vi)),
        fmul(fmul(iv, vi), pi) == fmul(iv, fmul(pi, vi)),
{
    lemma_fmul_left_comm(vi, iv, pi);
    lemma_fmul_comm(vi, pi);
    lemma_fmul_assoc(iv, vi, pi);
}

/// `prod_{j < n} v_j`.
pub open spec fn vprod(v: Seq<Fr>, n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { fmul(vprod(v, (n - 1) as nat), v[n - 1].v()) }
}

proof fn lemma_vprod_nonzero(v: Seq<Fr>, n: nat)
    requires n <= v.len(), forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).v() != 0,
    ensures vprod(v, n) != 0, canon(vprod(v, n)),
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_vprod_nonzero(v, (n - 1) as nat);
        lemma_fr_canon(v[n - 1]);
        lemma_fmul_nonzero(vprod(v, (n - 1) as nat), v[n - 1].v());
        lemma_canon_ops(vprod(v, (n - 1) as nat), v[n - 1].v());
    }
}

/// `pre[j] = prod_{i < j} v_i` for `j <= n`.
fn prefix_products(v: &Vec<Fr>) -> (pre: Vec<Fr>)
    requires all_wf(v@),
    ensures
        pre.len() == v.len() + 1,
        forall|j: int| 0 <= j <= v.len() ==> (#[trigger] pre[j]).wf() && pre[j].v() == vprod(v@, j as nat),
{
    let n = v.len();
    let mut pre: Vec<Fr> = Vec::new();
    let mut acc = fr::one();
    pre.push(acc);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == v.len(), pre.len() == i + 1, all_wf(v@), acc.wf(), acc == pre[i as int],
            forall|j: int| 0 <= j <= i ==> (#[trigger] pre[j]).wf() && pre[j].v() == vprod(v@, j as nat),
        decreases n - i,
    {
        acc = fr::mul(&acc, &v[i]);
        pre.push(acc);
        i += 1;
    }
    pre
}

/// Montgomery's batch inversion: one inversion and `3 n` multiplications.
pub fn batch_inverse(v: &Vec<Fr>) -> (out: Vec<Fr>)
    requires all_wf(v@), forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).v() != 0,
    ensures
        out.len() == v.len(), all_wf(out@),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] fmul(v[i].v(), out[i].v()) == 1,
{
    let n = v.len();
    let pre = prefix_products(v);
    proof { lemma_vprod_nonzero(v@, n as nat); }
    let mut inv = fr::inverse(&pre[n]);
    proof { lemma_fmul_comm(pre[n as int].v(), inv.v()); }
    let mut out = zero_vec(n);
    let mut i = n;
    while i > 0
        invariant
            i <= n, n == v.len(), pre.len() == n + 1, out.len() == n, all_wf(v@), all_wf(out@), inv.wf(),
            forall|j: int| 0 <= j <= n ==> (#[trigger] pre[j]).wf() && pre[j].v() == vprod(v@, j as nat),
            fmul(inv.v(), pre[i as int].v()) == 1,
            forall|k: int| i <= k < n ==> #[trigger] fmul(v[k].v(), out[k].v()) == 1,
        decreases i,
    {
        i -= 1;
        let o = fr::mul(&inv, &pre[i]);
        let ghost iv = inv.v();
        let ghost pi = pre[i as int].v();
        let ghost vi = v[i as int].v();
        out.set(i, o);
        inv = fr::mul(&inv, &v[i]);
        proof {
            assert(pre[i + 1].v() == fmul(pi, vi));
            lemma_batch_step(iv, pi, vi);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Construction, positions, vanishing polynomials.
// ---------------------------------------------------------------------------

impl Qap {
    /// The QAP of the shape `(N, n_c, nu)` on `H` of order `2^log_h` with
    /// generator `gen`. `None` if the shape or `gen` is not valid: `nu` must
    /// be a power of two, `n_c > 0`, `log_h = ceil(log2 D) <= 28`, and `gen`
    /// a primitive `2^log_h`-th root of unity.
    pub fn new(log_h: usize, gen: Fr, n_vars: usize, n_c: usize, nu: usize) -> (r: Option<Qap>)
        requires gen.wf(),
        ensures
            r matches Some(q) ==> q.wf() && q.dom.gen == gen && q.n_vars == n_vars && q.n_c == n_c && q.nu == nu,
    {
        if log_h > 28 || n_c == 0 || nu == 0 || nu > 0x1000_0000 || n_c > 0x1000_0000 || n_vars > 0x1000_0000 {
            return None;
        }
        // nu = 2^log_nu.
        let mut log_nu: usize = 0;
        let mut pw: usize = 1;
        proof {
            assert(p2(28) == 0x1000_0000) by (compute_only);
        }
        while pw < nu
            invariant pw == p2(log_nu as nat), log_nu <= 28, nu <= 0x1000_0000, p2(28) == 0x1000_0000,
            decreases 28 - log_nu,
        {
            proof {
                if log_nu >= 28 {
                    lemma_p2_mono(28, log_nu as nat);
                }
            }
            pw = pw * 2;
            log_nu = log_nu + 1;
        }
        if pw != nu {
            return None;
        }
        proof {
            assert((nu as u128) * (n_c as u128) <= 0x100_0000_0000_0000u128) by (nonlinear_arith)
                requires nu <= 0x1000_0000, n_c <= 0x1000_0000;
        }
        let d128: u128 = n_vars as u128 + 2 + (nu as u128) * (n_c as u128);
        if d128 > 0x1000_0000 {
            return None;
        }
        let d = d128 as usize;
        proof {
            lemma_p2_mono(log_h as nat, 28);
            assert(p2(28) == 0x1000_0000) by (compute_only);
        }
        let size = p2_exec(log_h);
        if size < d {
            return None;
        }
        if log_h > 0 && p2_exec(log_h - 1) >= d {
            return None;
        }
        // gen must be a primitive 2^log_h-th root.
        let one = fr::one();
        let top = pow2k(&gen, log_h);
        if !fr::eq(&top, &one) {
            return None;
        }
        if log_h > 0 {
            let half = pow2k(&gen, log_h - 1);
            let m1 = fr::neg(&one);
            if !fr::eq(&half, &m1) {
                return None;
            }
        }
        proof {
            lemma_fr_canon(gen);
            lemma_q_pos();
            assert(fneg(1) == Q() - 1);
            assert(is_root(gen.v(), log_h as nat));
        }
        let dom = Domain::new(log_h, gen);
        let ghost sp = SpecParams {
            n_vars: n_vars as nat, n_c: n_c as nat, nu: nu as nat,
            n: 0, c0: 0, omega: 0, k1: 0, k2: 0, d_r: 0, k: 0, ell: 0, g: 0, j: 0, delta: 0, j2: 0, delta2: 0,
        };
        proof {
            assert(nu * n_c >= nu) by (nonlinear_arith) requires n_c >= 1, nu >= 1;
            assert(d == d_pts(sp));
            lemma_clog2_unique(d as nat, log_h as nat);
            assert(dom_ok(sp, log_nu as nat, dom));
        }
        let blocks_p = dom.blocks(0, d);
        let blocks_p0 = dom.blocks(nu * n_c, d);
        let blocks_q = dom.blocks(d, size);
        let rho = dom.elem(d - 1);
        // Z(rho) = |H| / (rho Q(rho)).
        let qv = dom.vanishing_eval(&blocks_q, &rho);
        let rq = fr::mul(&rho, &qv);
        let ghost zr = pdiff(dom, 0, (d - 1) as nat, rho.v());
        proof {
            lemma_tiles_prod(dom, blocks_q@, d as int, size as int, rho.v());
            lemma_pdiff_nonzero(dom, d as int, (size - d) as nat, d - 1);
            lemma_pt_root(dom, d - 1);
            lemma_fmul_nonzero(rho.v(), qv.v());
        }
        let rqi = fr::inverse(&rq);
        let hs = fr::from_u64(size as u64);
        let z_rho = fr::mul(&hs, &rqi);
        proof {
            let x = rho.v();
            let pe = pdiff_ex(dom, 0, size as nat, d - 1, x);
            lemma_dom_prod_ex(dom, d - 1);
            lemma_pdiff_ex_split(dom, 0, d as nat, (size - d) as nat, d - 1, x);
            lemma_pdiff_ex_out(dom, d as int, (size - d) as nat, d - 1, x);
            lemma_pdiff_ex_split(dom, 0, (d - 1) as nat, 1, d - 1, x);
            lemma_pdiff_ex_out(dom, 0, (d - 1) as nat, d - 1, x);
            let one_f = |m: int| if (d - 1) + m == d - 1 { 1int } else { fsub(x, dom.pt((d - 1) + m)) };
            assert(fprod(1, one_f) == fmul(fprod(0, one_f), one_f(0)));
            assert(pdiff_ex(dom, (d - 1) as int, 1, d - 1, x) == 1);
            lemma_pdiff_nonzero(dom, 0, (d - 1) as nat, d - 1);
            lemma_fmul_one(zr);
            assert(pdiff_ex(dom, 0, d as nat, d - 1, x) == zr);
            assert((d as nat) + ((size - d) as nat) == size as nat);
            assert(fmul(x, fmul(zr, qv.v())) == (size as int) % Q());
            // rq zr == |H| == rq z_rho.
            lemma_fmul_assoc(x, qv.v(), zr);
            lemma_fmul_comm(qv.v(), zr);
            lemma_fmul_assoc(x, zr, qv.v());
            assert(fmul(rq.v(), zr) == (size as int) % Q());
            lemma_small_mod(size as nat, Q() as nat);
            lemma_fmul_left_comm(rq.v(), hs.v(), rqi.v());
            lemma_fmul_one(hs.v());
            lemma_fr_canon(z_rho);
            lemma_fmul_cancel(rq.v(), rqi.v(), zr, z_rho.v());
        }
        let shift = fr::from_u64(5);
        let sh = pow2k(&shift, log_h);
        if fr::eq(&sh, &one) || fr::is_zero(&shift) {
            return None;
        }
        let q = Qap { dom, n_vars, n_c, nu, log_nu, d, blocks_p, blocks_p0, blocks_q, rho, z_rho, shift };
        proof { reveal(Qap::wf); }
        Some(q)
    }

    /// Position of product `f` of constraint `t`.
    pub fn pos_prod(&self, t: usize, f: usize) -> (r: usize)
        requires self.wf(), t < self.n_c, f < self.nu,
        ensures r == t * self.nu + f, r < self.nu * self.n_c,
    {
        proof {
            lemma_qap_facts(self);
            lemma_gate_bound(t as int, self.nu as int, f as int, self.n_c as int);
        }
        t * self.nu + f
    }

    /// Position of `d_j`.
    pub fn pos_d(&self, j: usize) -> (r: usize)
        requires self.wf(), j <= self.n_vars,
        ensures r == self.nu * self.n_c + j, r < self.d,
    {
        proof { lemma_qap_facts(self); }
        self.nu * self.n_c + j
    }

    /// `Z_P(x) = Z(x) (x - rho)`, the vanishing polynomial of all `D` points.
    pub fn z_p(&self, x: &Fr) -> (r: Fr)
        requires self.wf(), x.wf(),
        ensures r.wf(), r.v() == pdiff(self.dom, 0, self.d as nat, x.v()),
    {
        proof {
            lemma_qap_tiles(self);
            lemma_tiles_prod(self.dom, self.blocks_p@, 0, self.d as int, x.v());
        }
        self.dom.vanishing_eval(&self.blocks_p, x)
    }

    /// `Z_0(x)` as a product over positions.
    pub fn z0_raw(&self, x: &Fr) -> (r: Fr)
        requires self.wf(), x.wf(),
        ensures r.wf(), r.v() == pdiff(self.dom, (self.nu * self.n_c) as int, (self.n_vars + 2) as nat, x.v()),
    {
        proof {
            lemma_qap_tiles(self);
            lemma_qap_facts(self);
            lemma_tiles_prod(self.dom, self.blocks_p0@, (self.nu * self.n_c) as int, self.d as int, x.v());
        }
        self.dom.vanishing_eval(&self.blocks_p0, x)
    }

    /// `Z_0(x)`, the vanishing polynomial of `d_0..d_N, rho`.
    pub fn z0(&self, x: &Fr) -> (r: Fr)
        requires self.wf(), x.wf(),
        ensures
            r.wf(), r.v() == pdiff(self.dom, (self.nu * self.n_c) as int, (self.n_vars + 2) as nat, x.v()),
            forall|s: SpecSystem| r.v() == peval(z0_poly(#[trigger] self.pts(s)), x.v()),
    {
        proof { reveal(Qap::wf); }
        proof {
            lemma_tiles_prod(self.dom, self.blocks_p0@, (self.nu * self.n_c) as int, self.d as int, x.v());
            lemma_qap_facts(self);
            assert forall|s: SpecSystem| zprod(self.blocks_p0@, x.v()) == peval(z0_poly(#[trigger] self.pts(s)), x.v()) by {
                lemma_z0_eval(self.sp(), self.log_nu as nat, self.dom, s, x.v());
            }
        }
        self.dom.vanishing_eval(&self.blocks_p0, x)
    }
}


/// The fields of `spec_qap`.
pub proof fn lemma_spec_qap(q: Qap, s: SpecSystem)
    ensures
        q.spec_qap(s).pts == q.pts(s),
        q.spec_qap(s).z == z_poly(q.sp(), q.pts(s)),
        q.spec_qap(s).z0 == z0_poly(q.pts(s)),
        forall|i: int| #[trigger] (q.spec_qap(s).a)(i) == interp(q.sp(), point_seq(q.sp(), q.pts(s)), a_vals(q.sp(), q.pts(s), s, i)),
        forall|i: int| #[trigger] (q.spec_qap(s).b)(i) == interp(q.sp(), point_seq(q.sp(), q.pts(s)), b_vals(q.sp(), q.pts(s), s, i)),
{
    reveal(Qap::spec_qap);
}

/// `L_rho(y) = Z(y) / Z(rho)`.
pub proof fn lemma_lrho_eval(q: &Qap, s: SpecSystem, zri: int)
    requires q.wf(), canon(zri), fmul(q.z_rho.v(), zri) == 1,
    ensures
        forall|y: int| #[trigger] peval(q.spec_qap(s).lrho, y) == fmul(pdiff(q.dom, 0, (q.d - 1) as nat, y), zri),
        is_interp(q.spec_qap(s).lrho, point_seq(q.sp(), q.pts(s)), lrho_vals(q.sp()), d_pts(q.sp())),
{
    reveal(Qap::spec_qap);
    reveal(Qap::wf);
    lemma_qap_facts(q);
    let p = q.sp();
    let sb = q.log_nu as nat;
    let pts = q.pts(s);
    let ps = point_seq(p, pts);
    let z = z_poly(p, pts);
    let g = pscale(zri, z);
    let n1 = (q.d - 1) as nat;
    lemma_peval_vanish(ps.take(p.n_vars + 1int) + ps.skip(p.n_vars + 2int), 0);
    assert forall|y: int| #[trigger] peval(g, y) == fmul(pdiff(q.dom, 0, n1, y), zri) by {
        lemma_peval_pscale(zri, z, y);
        lemma_z_eval(p, sb, q.dom, s, y);
        lemma_fmul_comm(zri, pdiff(q.dom, 0, n1, y));
    }
    assert forall|k: int| 0 <= k < ps.len() implies #[trigger] peval(g, ps[k]) == lrho_vals(p)[k] % Q() by {
        lemma_point_seq(p, sb, q.h(), s, k);
        lemma_lean_pos(p, sb, k);
        let pos = lean_pos(p, sb, k);
        assert(ps[k] == q.dom.pt(pos));
        if k == p.n_vars + 1 {
            assert(pos == q.d - 1);
            lemma_fmul_comm(q.z_rho.v(), zri);
        } else {
            assert(pos != q.d - 1);
            lemma_pdiff_root(q.dom, 0, n1, pos);
            lemma_fmul_zero(zri);
        }
    }
    lemma_point_seq_distinct(p, sb, q.h(), s);
    lemma_interp_choose(p, ps, lrho_vals(p), g);
}

impl Qap {
    /// `Z(x)` for `x != rho`.
    pub fn z(&self, x: &Fr) -> (r: Fr)
        requires self.wf(), x.wf(), x.v() != self.rho.v(),
        ensures
            r.wf(), r.v() == pdiff(self.dom, 0, (self.d - 1) as nat, x.v()),
            forall|s: SpecSystem| r.v() == peval(z_poly(self.sp(), #[trigger] self.pts(s)), x.v()),
    {
        proof { reveal(Qap::wf); }
        let zp = self.z_p(x);
        proof { lemma_zp_split(self, x.v()); }
        let dx = fr::sub(x, &self.rho);
        proof {
            lemma_fr_canon(*x);
            lemma_fsub_zero(x.v(), self.rho.v());
            lemma_canon_mod(x.v());
            lemma_canon_mod(self.rho.v());
        }
        let di = fr::inverse(&dx);
        let r = fr::mul(&zp, &di);
        proof {
            let zz = pdiff(self.dom, 0, (self.d - 1) as nat, x.v());
            lemma_fprod_canon((self.d - 1) as nat, |k: int| fsub(x.v(), self.dom.pt(0 + k)));
            lemma_fmul_assoc(zz, dx.v(), di.v());
            lemma_fmul_one(zz);
            assert forall|s: SpecSystem| r.v() == peval(z_poly(self.sp(), #[trigger] self.pts(s)), x.v()) by {
                lemma_z_eval(self.sp(), self.log_nu as nat, self.dom, s, x.v());
            }
        }
        r
    }

    /// `L_rho(x) = Z(x) / Z(rho)` for `x != rho`.
    pub fn l_rho(&self, x: &Fr) -> (r: Fr)
        requires self.wf(), x.wf(), x.v() != self.rho.v(),
        ensures r.wf(), forall|s: SpecSystem| r.v() == peval((#[trigger] self.spec_qap(s)).lrho, x.v()),
    {
        proof { reveal(Qap::wf); }
        let zx = self.z(x);
        let zri = fr::inverse(&self.z_rho);
        let r = fr::mul(&zx, &zri);
        proof {
            lemma_fr_canon(zri);
            assert forall|s: SpecSystem| r.v() == peval((#[trigger] self.spec_qap(s)).lrho, x.v()) by {
                lemma_lrho_eval(self, s, zri.v());
            }
        }
        r
    }

    /// `L_k(tau)` from `Z_P(tau)` and `1 / (tau - pt(k))`.
    #[verifier::spinoff_prover]
    fn lag_one(&self, k: usize, x: &Fr, zp: &Fr, ik: &Fr, hinv: &Fr, Ghost(tau): Ghost<int>) -> (l: Fr)
        requires
            self.wf(), k < self.d, x.wf(), x.v() == self.dom.pt(k as int), zp.wf(), zp.v() == pdiff(self.dom, 0, self.d as nat, tau),
            ik.wf(), fmul(fsub(tau, self.dom.pt(k as int)), ik.v()) == 1, hinv.wf(), fmul(self.dom.size as int, hinv.v()) == 1,
        ensures l.wf(), l.v() == lag_val(*self, k as int, tau),
    {
        proof { lemma_qap_tiles(self); lemma_qap_facts(self); }
        let qk = self.dom.vanishing_eval(&self.blocks_q, x);
        let c = fr::mul(&fr::mul(x, &qk), hinv);
        let pe = fr::mul(zp, ik);
        let l = fr::mul(&c, &pe);
        proof {
            reveal(lag_val);
            let d = self.d;
            lemma_fr_canon(*hinv);
            lemma_tiles_prod(self.dom, self.blocks_q@, d as int, self.dom.size as int, x.v());
            lemma_lagrange(self.sp(), self.log_nu as nat, self.dom, k as int, c.v(), hinv.v());
            lemma_pdiff_ex_in(self.dom, 0, d as nat, k as int, tau);
            let pex = pdiff_ex(self.dom, 0, d as nat, k as int, tau);
            lemma_fprod_canon(d as nat, |m: int| if 0 + m == k { 1int } else { fsub(tau, self.dom.pt(0 + m)) });
            lemma_fmul_assoc(pex, fsub(tau, self.dom.pt(k as int)), ik.v());
            lemma_fmul_one(pex);
        }
        l
    }

    /// All Lagrange values from the inverses of `tau - pt(k)`.
    #[verifier::spinoff_prover]
    fn lag_all(&self, pts: &Vec<Fr>, diffs: &Vec<Fr>, inv: &Vec<Fr>, zp: &Fr, Ghost(tau): Ghost<int>) -> (lag: Vec<Fr>)
        requires
            self.wf(), pts.len() == self.d, inv.len() == self.d, diffs.len() == self.d, all_wf(inv@),
            zp.wf(), zp.v() == pdiff(self.dom, 0, self.d as nat, tau),
            forall|j: int| 0 <= j < self.d ==> (#[trigger] pts[j]).wf() && pts[j].v() == self.dom.pt(j),
            forall|j: int| 0 <= j < self.d ==> (#[trigger] diffs[j]).v() == fsub(tau, self.dom.pt(j)),
            forall|j: int| 0 <= j < self.d ==> #[trigger] fmul(diffs[j].v(), inv[j].v()) == 1,
        ensures
            lag.len() == self.d, all_wf(lag@),
            forall|k: int| 0 <= k < self.d ==> #[trigger] lag[k].v() == lag_val(*self, k, tau),
    {
        proof { lemma_qap_facts(self); }
        let d = self.d;
        let hs = fr::from_u64(self.dom.size as u64);
        proof {
            lemma_q_pos();
            lemma_small_mod(self.dom.size as nat, Q() as nat);
        }
        let hinv = fr::inverse(&hs);
        let mut lag: Vec<Fr> = Vec::with_capacity(d);
        let mut k: usize = 0;
        while k < d
            invariant
                k <= d, d == self.d, lag.len() == k, pts.len() == d, inv.len() == d, diffs.len() == d, self.wf(),
                zp.wf(), zp.v() == pdiff(self.dom, 0, d as nat, tau), hinv.wf(),
                fmul(self.dom.size as int, hinv.v()) == 1, all_wf(inv@),
                forall|j: int| 0 <= j < d ==> (#[trigger] pts[j]).wf() && pts[j].v() == self.dom.pt(j),
                forall|j: int| 0 <= j < d ==> (#[trigger] diffs[j]).v() == fsub(tau, self.dom.pt(j)),
                forall|j: int| 0 <= j < d ==> #[trigger] fmul(diffs[j].v(), inv[j].v()) == 1,
                forall|j: int| 0 <= j < k ==> (#[trigger] lag[j]).wf() && lag[j].v() == lag_val(*self, j, tau),
            decreases d - k,
        {
            proof {
                assert(diffs[k as int].v() == fsub(tau, self.dom.pt(k as int)));
                assert(fmul(diffs[k as int].v(), inv[k as int].v()) == 1);
                assert(pts[k as int].v() == self.dom.pt(k as int));
            }
            let l = self.lag_one(k, &pts[k], zp, &inv[k], &hinv, Ghost(tau));
            lag.push(l);
            k += 1;
        }
        lag
    }

    /// `tau - pt(k)` for every position, all nonzero.
    #[verifier::spinoff_prover]
    fn diffs_of(&self, tau: &Fr, pts: &Vec<Fr>, zp: &Fr) -> (diffs: Vec<Fr>)
        requires
            self.wf(), tau.wf(), pts.len() == self.d, zp.v() == pdiff(self.dom, 0, self.d as nat, tau.v()), zp.v() != 0,
            forall|j: int| 0 <= j < self.d ==> (#[trigger] pts[j]).wf() && pts[j].v() == self.dom.pt(j),
        ensures
            diffs.len() == self.d, all_wf(diffs@),
            forall|j: int| 0 <= j < self.d ==> (#[trigger] diffs[j]).v() == fsub(tau.v(), self.dom.pt(j)) && diffs[j].v() != 0,
    {
        let d = self.d;
        let mut diffs: Vec<Fr> = Vec::with_capacity(d);
        let mut k: usize = 0;
        while k < d
            invariant
                k <= d, d == self.d, diffs.len() == k, pts.len() == d, tau.wf(), self.wf(),
                zp.v() == pdiff(self.dom, 0, d as nat, tau.v()), zp.v() != 0,
                forall|j: int| 0 <= j < d ==> (#[trigger] pts[j]).wf() && pts[j].v() == self.dom.pt(j),
                forall|j: int| 0 <= j < k ==> (#[trigger] diffs[j]).wf() && diffs[j].v() == fsub(tau.v(), self.dom.pt(j)) && diffs[j].v() != 0,
            decreases d - k,
        {
            proof { lemma_pdiff_factor(self.dom, 0, d as nat, k as int, tau.v()); }
            diffs.push(fr::sub(tau, &pts[k]));
            k += 1;
        }
        diffs
    }

    /// The points and the Lagrange values `L_k(tau)` for every position
    /// `k < D`. `None` if `tau` is a point.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn lagrange_full(&self, tau: &Fr) -> (r: Option<(Vec<Fr>, Vec<Fr>)>)
        requires self.wf(), tau.wf(),
        ensures
            r is None <==> pdiff(self.dom, 0, self.d as nat, tau.v()) == 0,
            r matches Some((lag, pts)) ==> lag.len() == self.d && pts.len() == self.d && all_wf(lag@) && all_wf(pts@)
                && (forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k))
                && (forall|k: int| 0 <= k < self.d ==> #[trigger] lag[k].v() == lag_val(*self, k, tau.v())),
    {
        proof { lemma_qap_facts(self); }
        let zp = self.z_p(tau);
        if fr::is_zero(&zp) {
            return None;
        }
        let d = self.d;
        let pts = elems(&self.dom, d);
        let diffs = self.diffs_of(tau, &pts, &zp);
        let inv = batch_inverse(&diffs);
        let lag = self.lag_all(&pts, &diffs, &inv, &zp, Ghost(tau.v()));
        Some((lag, pts))
    }

    /// The Lagrange values `L_k(tau)` for every position `k < D`: `L_k` is 1
    /// at `pt(k)` and 0 at the other points. `None` if `tau` is a point.
    pub fn lagrange_at(&self, tau: &Fr) -> (r: Option<Vec<Fr>>)
        requires self.wf(), tau.wf(),
        ensures
            r is None <==> pdiff(self.dom, 0, self.d as nat, tau.v()) == 0,
            r matches Some(lag) ==> lag.len() == self.d && all_wf(lag@)
                && (forall|k: int| 0 <= k < self.d ==> #[trigger] lag[k].v() == lag_val(*self, k, tau.v())),
    {
        match self.lagrange_full(tau) {
            None => None,
            Some((lag, _pts)) => Some(lag),
        }
    }
}


// ---------------------------------------------------------------------------
// Sparse systems.
// ---------------------------------------------------------------------------

/// One product `<a, x> <b, x>` of sparse linear forms (index, coefficient).
pub struct VProduct {
    pub a: Vec<(u32, Fr)>,
    pub b: Vec<(u32, Fr)>,
}

/// One constraint `sum_f <a_f, x> <b_f, x> = x_0 <c, x>`.
pub struct VConstraint {
    pub products: Vec<VProduct>,
    pub c: Vec<(u32, Fr)>,
}

/// Every coefficient is well formed.
pub open spec fn lc_wf(v: Seq<(u32, Fr)>) -> bool {
    forall|k: int| 0 <= k < v.len() ==> (#[trigger] v[k]).1.wf()
}

pub open spec fn vc_wf(c: VConstraint) -> bool {
    &&& lc_wf(c.c@)
    &&& forall|f: int| 0 <= f < c.products.len() ==> lc_wf((#[trigger] c.products@[f]).a@) && lc_wf(c.products@[f].b@)
}

/// Term `k` of coordinate `i` of the dense form.
pub open spec fn dterm(v: Seq<(u32, Fr)>, i: int) -> spec_fn(int) -> int {
    |k: int| if v[k].0 as int == i { v[k].1.v() } else { 0 }
}

/// The dense form of length `n1`: coordinate `i` sums the entries of index
/// `i`. Entries of index `>= n1` drop out.
pub open spec fn dense(v: Seq<(u32, Fr)>, n1: nat) -> Seq<int> {
    Seq::new(n1, |i: int| fsum(v.len(), dterm(v, i)))
}

/// The spec gate `g` is the constraint `c` (Lean `sparseOf`).
pub open spec fn gate_is(g: SpecGate, c: VConstraint, n1: nat) -> bool {
    &&& g.products == c.products.len()
    &&& forall|f: int| 0 <= f < c.products.len() ==>
        (g.left)(f) == dense((#[trigger] c.products@[f]).a@, n1) && (g.right)(f) == dense(c.products@[f].b@, n1)
    &&& g.linear == dense(c.c@, n1)
}

/// Term `k` of `sc * dense(v)[i]`.
pub open spec fn sterm(v: Seq<(u32, Fr)>, sc: int, i: int) -> spec_fn(int) -> int {
    |k: int| if v[k].0 as int == i { fmul(sc, v[k].1.v()) } else { 0 }
}

/// `acc[i] += sc * dense(lc)[i]` for every `i`.
fn add_sparse(acc: &mut Vec<Fr>, lc: &Vec<(u32, Fr)>, sc: &Fr)
    requires all_wf(old(acc)@), lc_wf(lc@), sc.wf(),
    ensures
        final(acc).len() == old(acc).len(), all_wf(final(acc)@),
        forall|i: int| 0 <= i < old(acc).len() ==>
            #[trigger] final(acc)[i].v() == fadd(old(acc)[i].v(), fmul(sc.v(), dense(lc@, old(acc).len() as nat)[i])),
{
    let n = acc.len();
    let ghost a0 = acc@;
    let mut e: usize = 0;
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] acc[i].v() == fadd(a0[i].v(), fsum(0, sterm(lc@, sc.v(), i))) by {
            lemma_fr_canon(a0[i]);
            lemma_fadd_zero(a0[i].v());
        }
    }
    while e < lc.len()
        invariant
            e <= lc.len(), acc.len() == n, n == a0.len(), all_wf(acc@), all_wf(a0), lc_wf(lc@), sc.wf(),
            forall|i: int| 0 <= i < n ==> #[trigger] acc[i].v() == fadd(a0[i].v(), fsum(e as nat, sterm(lc@, sc.v(), i))),
        decreases lc.len() - e,
    {
        let (idx, c) = lc[e];
        proof { assert(lc@[e as int].1.wf()); }
        if (idx as usize) < n {
            let m = fr::mul(sc, &c);
            let y = fr::add(&acc[idx as usize], &m);
            acc.set(idx as usize, y);
        }
        proof {
            assert forall|i: int| 0 <= i < n implies #[trigger] acc[i].v() == fadd(a0[i].v(), fsum((e + 1) as nat, sterm(lc@, sc.v(), i))) by {
                let st = sterm(lc@, sc.v(), i);
                let s0 = fsum(e as nat, st);
                assert(fsum((e + 1) as nat, st) == fadd(s0, st(e as int)));
                lemma_fsum_canon(e as nat, st);
                if idx as int == i {
                    lemma_fadd_assoc(a0[i].v(), s0, fmul(sc.v(), c.v()));
                } else {
                    lemma_fadd_zero(s0);
                }
            }
        }
        e += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < n implies
            #[trigger] acc[i].v() == fadd(a0[i].v(), fmul(sc.v(), dense(lc@, n as nat)[i])) by {
            let st = sterm(lc@, sc.v(), i);
            let dt = dterm(lc@, i);
            assert forall|k: int| 0 <= k < lc.len() implies #[trigger] st(k) == fmul(sc.v(), dt(k)) by {
                lemma_fmul_zero(sc.v());
            }
            lemma_fsum_scale(lc.len() as nat, sc.v(), dt, st);
        }
    }
}

impl Qap {
    /// The value of `A_i` at position `pos`.
    #[verifier::opaque]
    pub open spec fn arv(&self, s: SpecSystem, i: int, pos: int) -> int {
        a_rv(self.sp(), self.log_nu as nat, self.h(), s, i, pos)
    }

    /// The value of `B_i` at position `pos`.
    #[verifier::opaque]
    pub open spec fn brv(&self, s: SpecSystem, i: int, pos: int) -> int {
        b_rv(self.sp(), self.log_nu as nat, self.h(), s, i, pos)
    }
}

/// `Z0` at a position.
pub open spec fn z0_at(q: Qap, s: SpecSystem, pos: int) -> int {
    peval(z0_poly(q.pts(s)), q.dom.pt(pos))
}

/// The values at gate position `t nu + f`: products first, then `p'_t`, then zeros.
pub proof fn lemma_rv_gate(q: Qap, s: SpecSystem, i: int, t: int, f: int)
    requires q.wf(), 0 <= t < q.n_c, 0 <= f < q.nu,
    ensures ({
        let pos = t * (q.nu as int) + f;
        let g = s(t);
        let ft = g.products as int;
        let z = z0_at(q, s, pos);
        &&& 0 <= pos < q.nu * q.n_c
        &&& canon(z)
        &&& (f < ft ==> q.arv(s, i, pos) == fmul(z, coef((g.left)(f), i)) && q.brv(s, i, pos) == coef((g.right)(f), i) % Q())
        &&& (f == ft ==> q.arv(s, i, pos) == (if i == 0 { z } else { 0 }) && q.brv(s, i, pos) == fneg(coef(g.linear, i)))
        &&& (f > ft ==> q.arv(s, i, pos) == 0 && q.brv(s, i, pos) == 0)
    }),
{
    reveal(Qap::wf);
    reveal(Qap::arv);
    reveal(Qap::brv);
    let pos = t * (q.nu as int) + f;
    lemma_divmod(t, q.nu as int, f);
    lemma_gate_bound(t, q.nu as int, f, q.n_c as int);
    lemma_table_gate(q.sp(), q.log_nu as nat, q.dom, s, i, pos);
    let z = z0_at(q, s, pos);
    lemma_peval_canon(z0_poly(q.pts(s)), q.dom.pt(pos));
    if i == 0 {
        lemma_fmul_one(z);
    } else {
        lemma_fmul_zero(z);
    }
}

/// The values at column position `nu n_c + j`.
pub proof fn lemma_rv_col(q: Qap, s: SpecSystem, i: int, j: int)
    requires q.wf(), 0 <= j <= q.n_vars,
    ensures
        q.arv(s, i, q.nu * q.n_c + j) == (if j == 0 { 0 } else if i == j { 1 } else if i == 0 { Q() - 1 } else { 0 }),
        q.brv(s, i, q.nu * q.n_c + j) == (if i == j { 1int } else { 0 }),
{
    reveal(Qap::wf);
    reveal(Qap::arv);
    reveal(Qap::brv);
    lemma_table_col(q.sp(), q.log_nu as nat, q.dom, s, i, j);
}

/// The values at `rho`.
pub proof fn lemma_rv_rho(q: Qap, s: SpecSystem, i: int)
    requires q.wf(),
    ensures
        q.arv(s, i, q.d - 1) == (if i == 0 { 1int } else { 0 }),
        q.brv(s, i, q.d - 1) == (if i == 0 { 1int } else { 0 }),
{
    reveal(Qap::wf);
    reveal(Qap::arv);
    reveal(Qap::brv);
    lemma_table_rho(q.sp(), q.log_nu as nat, q.dom, s, i);
}

/// `sum_{pos < n} L_pos(tau) A_i(pt(pos))`.
pub open spec fn acc_a(q: Qap, lag: Seq<Fr>, s: SpecSystem, i: int, n: nat) -> int {
    fsum(n, |pos: int| fmul(lag[pos].v(), q.arv(s, i, pos)))
}

/// `sum_{pos < n} L_pos(tau) B_i(pt(pos))`.
pub open spec fn acc_b(q: Qap, lag: Seq<Fr>, s: SpecSystem, i: int, n: nat) -> int {
    fsum(n, |pos: int| fmul(lag[pos].v(), q.brv(s, i, pos)))
}

/// The closure `get` gives the constraints of `sys`.
pub open spec fn gives<F: Fn(usize) -> VConstraint>(get: &F, sys: SpecSystem, n_c: nat, n1: nat) -> bool {
    &&& forall|t: usize| t < n_c ==> get.requires((t,))
    &&& forall|t: usize, c: VConstraint| t < n_c && #[trigger] get.ensures((t,), c) ==> vc_wf(c) && gate_is(sys(t as int), c, n1)
}

/// One step of `acc_a`, `acc_b`.
proof fn lemma_acc_step(q: Qap, lag: Seq<Fr>, s: SpecSystem, i: int, n: nat)
    ensures
        acc_a(q, lag, s, i, n + 1) == fadd(acc_a(q, lag, s, i, n), fmul(lag[n as int].v(), q.arv(s, i, n as int))),
        acc_b(q, lag, s, i, n + 1) == fadd(acc_b(q, lag, s, i, n), fmul(lag[n as int].v(), q.brv(s, i, n as int))),
        canon(acc_a(q, lag, s, i, n)), canon(acc_b(q, lag, s, i, n)),
{
    lemma_fsum_canon(n, |pos: int| fmul(lag[pos].v(), q.arv(s, i, pos)));
    lemma_fsum_canon(n, |pos: int| fmul(lag[pos].v(), q.brv(s, i, pos)));
}

/// `l (z D) == (z l) D` and `l (-D) == (-l) D`.
proof fn lemma_contrib(l: int, z: int, dd: int)
    ensures
        fmul(l, fmul(z, dd)) == fmul(fmul(z, l), dd),
        fmul(l, fneg(dd)) == fmul(fneg(l), dd),
{
    lemma_fmul_assoc(z, l, dd);
    lemma_fmul_left_comm(l, z, dd);
    lemma_fneg_mul(dd, l);
    lemma_fneg_mul(l, dd);
    lemma_fmul_comm(dd, l);
}

impl Qap {
    /// Adds product position `t nu + f` to the sums of `ab_at`.
    #[verifier::spinoff_prover]
    fn ab_prod(&self, t: usize, f: usize, pr: &VProduct, lag: &Vec<Fr>, pts: &Vec<Fr>, a: &mut Vec<Fr>, b: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), t < self.n_c, f < sys(t as int).products, f < self.nu,
            lc_wf(pr.a@), lc_wf(pr.b@),
            (sys(t as int).left)(f as int) == dense(pr.a@, (self.n_vars + 1) as nat),
            (sys(t as int).right)(f as int) == dense(pr.b@, (self.n_vars + 1) as nat),
            lag.len() == self.d, pts.len() == self.d, all_wf(lag@), all_wf(pts@),
            forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
            old(a).len() == self.n_vars + 1, old(b).len() == self.n_vars + 1, all_wf(old(a)@), all_wf(old(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(a)[i].v() == acc_a(*self, lag@, sys, i, (t * self.nu + f) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(b)[i].v() == acc_b(*self, lag@, sys, i, (t * self.nu + f) as nat),
        ensures
            final(a).len() == self.n_vars + 1, final(b).len() == self.n_vars + 1, all_wf(final(a)@), all_wf(final(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(a)[i].v() == acc_a(*self, lag@, sys, i, (t * self.nu + f + 1) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(b)[i].v() == acc_b(*self, lag@, sys, i, (t * self.nu + f + 1) as nat),
    {
        proof { lemma_qap_facts(self); }
        let ghost n1 = (self.n_vars + 1) as nat;
        let pos = self.pos_prod(t, f);
        let l = lag[pos];
        let z = self.z0(&pts[pos]);
        let za = fr::mul(&z, &l);
        add_sparse(a, &pr.a, &za);
        add_sparse(b, &pr.b, &l);
        proof {
            lemma_divmod(t as int, self.nu as int, f as int);
            assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_gate(*self, sys, i, t as int, f as int);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                lemma_contrib(l.v(), z.v(), dense(pr.a@, n1)[i]);
            }
            assert forall|i: int| 0 <= i < n1 implies #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_gate(*self, sys, i, t as int, f as int);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                lemma_fsum_canon(pr.b@.len(), dterm(pr.b@, i));
                lemma_canon_mod(dense(pr.b@, n1)[i]);
            }
        }
    }

    /// Adds the linear position `t nu + F_t` and the unused positions of
    /// coset `t` to the sums of `ab_at`.
    #[verifier::spinoff_prover]
    fn ab_linear(&self, t: usize, nf: usize, lin: &Vec<(u32, Fr)>, lag: &Vec<Fr>, pts: &Vec<Fr>, a: &mut Vec<Fr>, b: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), t < self.n_c, nf == sys(t as int).products, nf < self.nu,
            lc_wf(lin@), sys(t as int).linear == dense(lin@, (self.n_vars + 1) as nat),
            lag.len() == self.d, pts.len() == self.d, all_wf(lag@), all_wf(pts@),
            forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
            old(a).len() == self.n_vars + 1, old(b).len() == self.n_vars + 1, all_wf(old(a)@), all_wf(old(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(a)[i].v() == acc_a(*self, lag@, sys, i, (t * self.nu + nf) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(b)[i].v() == acc_b(*self, lag@, sys, i, (t * self.nu + nf) as nat),
        ensures
            final(a).len() == self.n_vars + 1, final(b).len() == self.n_vars + 1, all_wf(final(a)@), all_wf(final(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(a)[i].v() == acc_a(*self, lag@, sys, i, ((t + 1) * self.nu) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(b)[i].v() == acc_b(*self, lag@, sys, i, ((t + 1) * self.nu) as nat),
    {
        let ghost n1 = (self.n_vars + 1) as nat;
        let ghost p = self.sp();
        let ghost sb = self.log_nu as nat;
        let nu = self.nu;
        proof { lemma_qap_facts(self); }
        let pos = self.pos_prod(t, nf);
        let l = lag[pos];
        let z = self.z0(&pts[pos]);
        let za = fr::mul(&z, &l);
        let a0 = fr::add(&a[0], &za);
        a.set(0, a0);
        let nl = fr::neg(&l);
        add_sparse(b, lin, &nl);
        proof {
            lemma_qap_facts(self);
            lemma_divmod(t as int, nu as int, nf as int);
            assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_gate(*self, sys, i, t as int, nf as int);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                if i != 0 {
                    lemma_fmul_zero(l.v());
                    lemma_fadd_zero(acc_a(*self, lag@, sys, i, pos as nat));
                } else {
                    lemma_fmul_comm(z.v(), l.v());
                }
            }
            assert forall|i: int| 0 <= i < n1 implies #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_gate(*self, sys, i, t as int, nf as int);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                lemma_contrib(l.v(), z.v(), dense(lin@, n1)[i]);
            }
            // The unused positions add nothing.
            let lo = (pos + 1) as nat;
            let hi = ((t + 1) * nu) as nat;
            assert((t + 1) * nu == t * nu + nu) by (nonlinear_arith);
            assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, hi) by {
                let fa = |q: int| fmul(lag@[q].v(), self.arv(sys, i, q));
                assert forall|q: int| lo <= q < hi implies #[trigger] fa(q) == 0 by {
                    lemma_rv_gate(*self, sys, i, t as int, q - t * nu);
                    lemma_fmul_zero(lag@[q].v());
                }
                lemma_fsum_tail_zero(lo, hi, fa);
            }
            assert forall|i: int| 0 <= i < n1 implies #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, hi) by {
                let fb = |q: int| fmul(lag@[q].v(), self.brv(sys, i, q));
                assert forall|q: int| lo <= q < hi implies #[trigger] fb(q) == 0 by {
                    lemma_rv_gate(*self, sys, i, t as int, q - t * nu);
                    lemma_fmul_zero(lag@[q].v());
                }
                lemma_fsum_tail_zero(lo, hi, fb);
            }
        }
    }

    /// Adds the positions of constraint `t` to the sums of `ab_at`.
    pub fn ab_constraint(&self, t: usize, c: &VConstraint, lag: &Vec<Fr>, pts: &Vec<Fr>, a: &mut Vec<Fr>, b: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), t < self.n_c, vc_wf(*c), gate_is(sys(t as int), *c, (self.n_vars + 1) as nat),
            c.products.len() < self.nu,
            lag.len() == self.d, pts.len() == self.d, all_wf(lag@), all_wf(pts@),
            forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
            old(a).len() == self.n_vars + 1, old(b).len() == self.n_vars + 1, all_wf(old(a)@), all_wf(old(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(a)[i].v() == acc_a(*self, lag@, sys, i, (t * self.nu) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(b)[i].v() == acc_b(*self, lag@, sys, i, (t * self.nu) as nat),
        ensures
            final(a).len() == self.n_vars + 1, final(b).len() == self.n_vars + 1, all_wf(final(a)@), all_wf(final(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(a)[i].v() == acc_a(*self, lag@, sys, i, ((t + 1) * self.nu) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(b)[i].v() == acc_b(*self, lag@, sys, i, ((t + 1) * self.nu) as nat),
    {
        let nf = c.products.len();
        let mut f: usize = 0;
        while f < nf
            invariant
                self.wf(), t < self.n_c, f <= nf, nf == c.products.len(), nf < self.nu, vc_wf(*c),
                gate_is(sys(t as int), *c, (self.n_vars + 1) as nat),
                lag.len() == self.d, pts.len() == self.d, all_wf(lag@), all_wf(pts@),
                forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
                a.len() == self.n_vars + 1, b.len() == self.n_vars + 1, all_wf(a@), all_wf(b@),
                forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (t * self.nu + f) as nat),
                forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (t * self.nu + f) as nat),
            decreases nf - f,
        {
            proof { assert(c.products@[f as int] == c.products[f as int]); }
            self.ab_prod(t, f, &c.products[f], lag, pts, a, b, Ghost(sys));
            f += 1;
        }
        self.ab_linear(t, nf, &c.c, lag, pts, a, b, Ghost(sys));
    }
}


/// The sums of `ab_at` are the values of `A_i`, `B_i` at `tau`.
proof fn lemma_acc_final(q: Qap, lag: Seq<Fr>, s: SpecSystem, i: int, tau: int)
    requires
        q.wf(), lag.len() == q.d,
        forall|k: int| 0 <= k < q.d ==> #[trigger] lag[k].v() == lag_val(q, k, tau),
    ensures
        acc_a(q, lag, s, i, q.d as nat) == peval((q.spec_qap(s).a)(i), tau),
        acc_b(q, lag, s, i, q.d as nat) == peval((q.spec_qap(s).b)(i), tau),
{
    reveal(Qap::wf);
    reveal(Qap::arv);
    reveal(Qap::brv);
    reveal(lag_val);
    reveal(Qap::spec_qap);
    let p = q.sp();
    let sb = q.log_nu as nat;
    lemma_a_interp(p, sb, q.dom, s, i);
    lemma_b_interp(p, sb, q.dom, s, i);
    let wa = a_rw(p, sb, q.h(), s, i);
    let wb = b_rw(p, sb, q.h(), s, i);
    assert forall|k: int| 0 <= k < q.d implies
        #[trigger] fmul(lag[k].v(), q.arv(s, i, k)) == fmul(wa(k), peval(lag_poly(p, q.dom, k), tau)) by {
        lemma_fmul_comm(lag[k].v(), q.arv(s, i, k));
    }
    assert forall|k: int| 0 <= k < q.d implies
        #[trigger] fmul(lag[k].v(), q.brv(s, i, k)) == fmul(wb(k), peval(lag_poly(p, q.dom, k), tau)) by {
        lemma_fmul_comm(lag[k].v(), q.brv(s, i, k));
    }
    lemma_fsum_ext(q.d as nat, |pos: int| fmul(lag[pos].v(), q.arv(s, i, pos)),
        |k: int| fmul(wa(k), peval(lag_poly(p, q.dom, k), tau)));
    lemma_fsum_ext(q.d as nat, |pos: int| fmul(lag[pos].v(), q.brv(s, i, pos)),
        |k: int| fmul(wb(k), peval(lag_poly(p, q.dom, k), tau)));
}

/// `lemma_acc_final` for every `i`.
proof fn lemma_acc_final_all(q: Qap, lag: Seq<Fr>, s: SpecSystem, tau: int)
    requires
        q.wf(), lag.len() == q.d,
        forall|k: int| 0 <= k < q.d ==> #[trigger] lag[k].v() == lag_val(q, k, tau),
    ensures
        forall|i: int| 0 <= i <= q.n_vars ==> #[trigger] acc_a(q, lag, s, i, q.d as nat) == peval((q.spec_qap(s).a)(i), tau),
        forall|i: int| 0 <= i <= q.n_vars ==> #[trigger] acc_b(q, lag, s, i, q.d as nat) == peval((q.spec_qap(s).b)(i), tau),
{
    assert forall|i: int| 0 <= i <= q.n_vars implies #[trigger] acc_a(q, lag, s, i, q.d as nat) == peval((q.spec_qap(s).a)(i), tau) by {
        lemma_acc_final(q, lag, s, i, tau);
    }
    assert forall|i: int| 0 <= i <= q.n_vars implies #[trigger] acc_b(q, lag, s, i, q.d as nat) == peval((q.spec_qap(s).b)(i), tau) by {
        lemma_acc_final(q, lag, s, i, tau);
    }
}

/// `acc(0) == 0`.
proof fn lemma_acc_zero(q: Qap, lag: Seq<Fr>, s: SpecSystem, i: int)
    ensures acc_a(q, lag, s, i, 0) == 0, acc_b(q, lag, s, i, 0) == 0,
{
}

impl Qap {
    /// Adds the position of `d_j`, `j >= 1`, to the sums of `ab_at`.
    #[verifier::spinoff_prover]
    fn ab_col(&self, j: usize, lag: &Vec<Fr>, a: &mut Vec<Fr>, b: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), 1 <= j <= self.n_vars, lag.len() == self.d, all_wf(lag@),
            old(a).len() == self.n_vars + 1, old(b).len() == self.n_vars + 1, all_wf(old(a)@), all_wf(old(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(a)[i].v() == acc_a(*self, lag@, sys, i, (self.nu * self.n_c + j) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(b)[i].v() == acc_b(*self, lag@, sys, i, (self.nu * self.n_c + j) as nat),
        ensures
            final(a).len() == self.n_vars + 1, final(b).len() == self.n_vars + 1, all_wf(final(a)@), all_wf(final(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(a)[i].v() == acc_a(*self, lag@, sys, i, (self.nu * self.n_c + j + 1) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(b)[i].v() == acc_b(*self, lag@, sys, i, (self.nu * self.n_c + j + 1) as nat),
    {
        proof { lemma_qap_facts(self); }
        let ghost n1 = (self.n_vars + 1) as nat;
        let pos = self.pos_d(j);
        let l = lag[pos];
        let ghost a1 = a@;
        let ghost b1 = b@;
        let aj = fr::add(&a[j], &l);
        a.set(j, aj);
        let a0 = fr::sub(&a[0], &l);
        a.set(0, a0);
        let bj = fr::add(&b[j], &l);
        b.set(j, bj);
        proof {
            lemma_fr_canon(l);
            lemma_fmul_one(l.v());
            lemma_fmul_m1(l.v());
            lemma_fmul_zero(l.v());
            assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_col(*self, sys, i, j as int);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                if i == 0 {
                    assert(a[i].v() == fsub(a1[i].v(), l.v()));
                    lemma_fadd_fneg(acc_a(*self, lag@, sys, i, pos as nat), l.v());
                } else if i != j {
                    assert(a[i] == a1[i]);
                    lemma_fadd_zero(acc_a(*self, lag@, sys, i, pos as nat));
                } else {
                    assert(a[i].v() == fadd(a1[i].v(), l.v()));
                }
            }
            assert forall|i: int| 0 <= i < n1 implies #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_col(*self, sys, i, j as int);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                if i != j {
                    assert(b[i] == b1[i]);
                    lemma_fadd_zero(acc_b(*self, lag@, sys, i, pos as nat));
                }
            }
        }
    }

    /// Adds the position of `d_0` (`A = 0`, `B = e_0`) to the sums of `ab_at`.
    #[verifier::spinoff_prover]
    fn ab_d0(&self, lag: &Vec<Fr>, b: &mut Vec<Fr>, Ghost(a): Ghost<Seq<Fr>>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), lag.len() == self.d, all_wf(lag@),
            a.len() == self.n_vars + 1, old(b).len() == self.n_vars + 1, all_wf(old(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (self.nu * self.n_c) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(b)[i].v() == acc_b(*self, lag@, sys, i, (self.nu * self.n_c) as nat),
        ensures
            final(b).len() == self.n_vars + 1, all_wf(final(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (self.nu * self.n_c + 1) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(b)[i].v() == acc_b(*self, lag@, sys, i, (self.nu * self.n_c + 1) as nat),
    {
        proof { lemma_qap_facts(self); }
        let ghost n1 = (self.n_vars + 1) as nat;
        let pos = self.pos_d(0);
        let l = lag[pos];
        let ghost b1 = b@;
        let b0 = fr::add(&b[0], &l);
        b.set(0, b0);
        proof {
            lemma_fr_canon(l);
            lemma_fmul_one(l.v());
            lemma_fmul_zero(l.v());
            assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_col(*self, sys, i, 0);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                lemma_fadd_zero(acc_a(*self, lag@, sys, i, pos as nat));
            }
            assert forall|i: int| 0 <= i < n1 implies #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (pos + 1) as nat) by {
                lemma_rv_col(*self, sys, i, 0);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                if i != 0 {
                    assert(b[i] == b1[i]);
                    lemma_fadd_zero(acc_b(*self, lag@, sys, i, pos as nat));
                }
            }
        }
    }

    /// Adds the position of `rho` (`A = B = e_0`) to the sums of `ab_at`.
    #[verifier::spinoff_prover]
    fn ab_rho(&self, lag: &Vec<Fr>, a: &mut Vec<Fr>, b: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), lag.len() == self.d, all_wf(lag@),
            old(a).len() == self.n_vars + 1, old(b).len() == self.n_vars + 1, all_wf(old(a)@), all_wf(old(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(a)[i].v() == acc_a(*self, lag@, sys, i, (self.d - 1) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(b)[i].v() == acc_b(*self, lag@, sys, i, (self.d - 1) as nat),
        ensures
            final(a).len() == self.n_vars + 1, final(b).len() == self.n_vars + 1, all_wf(final(a)@), all_wf(final(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(a)[i].v() == acc_a(*self, lag@, sys, i, self.d as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(b)[i].v() == acc_b(*self, lag@, sys, i, self.d as nat),
    {
        proof { lemma_qap_facts(self); }
        let ghost n1 = (self.n_vars + 1) as nat;
        let pos = self.d - 1;
        let l = lag[pos];
        let ghost a1 = a@;
        let ghost b1 = b@;
        let a0 = fr::add(&a[0], &l);
        a.set(0, a0);
        let b0 = fr::add(&b[0], &l);
        b.set(0, b0);
        proof {
            lemma_fr_canon(l);
            lemma_fmul_one(l.v());
            lemma_fmul_zero(l.v());
            assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, self.d as nat) by {
                lemma_rv_rho(*self, sys, i);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                if i != 0 {
                    assert(a[i] == a1[i]);
                    lemma_fadd_zero(acc_a(*self, lag@, sys, i, pos as nat));
                }
            }
            assert forall|i: int| 0 <= i < n1 implies #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, self.d as nat) by {
                lemma_rv_rho(*self, sys, i);
                lemma_acc_step(*self, lag@, sys, i, pos as nat);
                if i != 0 {
                    assert(b[i] == b1[i]);
                    lemma_fadd_zero(acc_b(*self, lag@, sys, i, pos as nat));
                }
            }
        }
    }

    /// Adds the positions `d_0..d_N` and `rho` to the sums of `ab_at`.
    fn ab_cols(&self, lag: &Vec<Fr>, a: &mut Vec<Fr>, b: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), lag.len() == self.d, all_wf(lag@),
            old(a).len() == self.n_vars + 1, old(b).len() == self.n_vars + 1, all_wf(old(a)@), all_wf(old(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(a)[i].v() == acc_a(*self, lag@, sys, i, (self.nu * self.n_c) as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] old(b)[i].v() == acc_b(*self, lag@, sys, i, (self.nu * self.n_c) as nat),
        ensures
            final(a).len() == self.n_vars + 1, final(b).len() == self.n_vars + 1, all_wf(final(a)@), all_wf(final(b)@),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(a)[i].v() == acc_a(*self, lag@, sys, i, self.d as nat),
            forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] final(b)[i].v() == acc_b(*self, lag@, sys, i, self.d as nat),
    {
        proof { lemma_qap_facts(self); }
        let ghost n1 = (self.n_vars + 1) as nat;
        let base = self.nu * self.n_c;
        self.ab_d0(lag, b, Ghost(a@), Ghost(sys));
        let mut j: usize = 1;
        while j <= self.n_vars
            invariant
                self.wf(), 1 <= j <= self.n_vars + 1, base == self.nu * self.n_c,
                n1 == self.n_vars + 1, lag.len() == self.d, all_wf(lag@),
                a.len() == n1, b.len() == n1, all_wf(a@), all_wf(b@),
                forall|i: int| 0 <= i < n1 ==> #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (base + j) as nat),
                forall|i: int| 0 <= i < n1 ==> #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (base + j) as nat),
            decreases self.n_vars + 1 - j,
        {
            self.ab_col(j, lag, a, b, Ghost(sys));
            j += 1;
        }
        self.ab_rho(lag, a, b, Ghost(sys));
    }

    /// The sums of `ab_at` over the gate positions `[0, nu n_c)`. `None` if a
    /// constraint has `nu` or more products.
    #[verifier::spinoff_prover]
    fn ab_gates<F: Fn(usize) -> VConstraint>(&self, get: &F, Ghost(sys): Ghost<SpecSystem>, lag: &Vec<Fr>, pts: &Vec<Fr>) -> (r: Option<(Vec<Fr>, Vec<Fr>)>)
        requires
            self.wf(), gives(get, sys, self.n_c as nat, (self.n_vars + 1) as nat),
            lag.len() == self.d, pts.len() == self.d, all_wf(lag@), all_wf(pts@),
            forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
        ensures
            match r {
                Some((a, b)) => {
                    &&& in_shape(self.sp(), sys)
                    &&& a.len() == self.n_vars + 1 && b.len() == self.n_vars + 1 && all_wf(a@) && all_wf(b@)
                    &&& forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (self.nu * self.n_c) as nat)
                    &&& forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (self.nu * self.n_c) as nat)
                },
                None => !in_shape(self.sp(), sys),
            },
    {
        proof { lemma_qap_facts(self); }
        let n1 = self.n_vars + 1;
        let mut a = zero_vec(n1);
        let mut b = zero_vec(n1);
        proof {
            assert forall|i: int| 0 <= i < n1 implies #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, 0)
                && b[i].v() == acc_b(*self, lag@, sys, i, 0) by {
                lemma_acc_zero(*self, lag@, sys, i);
            }
        }
        let mut t: usize = 0;
        while t < self.n_c
            invariant
                self.wf(), t <= self.n_c, n1 == self.n_vars + 1, gives(get, sys, self.n_c as nat, n1 as nat),
                lag.len() == self.d, pts.len() == self.d, all_wf(lag@), all_wf(pts@),
                forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
                a.len() == n1, b.len() == n1, all_wf(a@), all_wf(b@), self.nu >= 1,
                forall|i: int| 0 <= i < n1 ==> #[trigger] a[i].v() == acc_a(*self, lag@, sys, i, (t * self.nu) as nat),
                forall|i: int| 0 <= i < n1 ==> #[trigger] b[i].v() == acc_b(*self, lag@, sys, i, (t * self.nu) as nat),
                forall|tt: int| 0 <= tt < t ==> #[trigger] sys(tt).products <= products_max(self.sp()),
            decreases self.n_c - t,
        {
            let c = get(t);
            proof {
                assert(get.ensures((t,), c));
                assert(vc_wf(c) && gate_is(sys(t as int), c, n1 as nat));
                assert(sys(t as int).products == c.products.len());
                assert(products_max(self.sp()) == self.nu - 1);
            }
            if c.products.len() >= self.nu {
                return None;
            }
            self.ab_constraint(t, &c, lag, pts, &mut a, &mut b, Ghost(sys));
            proof {
                assert((t + 1) * self.nu == t * self.nu + self.nu) by (nonlinear_arith);
            }
            t += 1;
        }
        proof {
            assert(self.n_c * self.nu == self.nu * self.n_c) by (nonlinear_arith);
        }
        Some((a, b))
    }

    /// `(A_i(tau))_i` and `(B_i(tau))_i` for `i in [0, N]`, where `A_i`, `B_i`
    /// are the interpolants of Definition 4.6 (`to_qap`). `None` if a
    /// constraint has `nu` or more products, or if `tau` is a point.
    pub fn ab_at<F: Fn(usize) -> VConstraint>(&self, get: &F, Ghost(sys): Ghost<SpecSystem>, tau: &Fr) -> (r: Option<(Vec<Fr>, Vec<Fr>)>)
        requires self.wf(), tau.wf(), gives(get, sys, self.n_c as nat, (self.n_vars + 1) as nat),
        ensures
            match r {
                Some((a, b)) => {
                    &&& in_shape(self.sp(), sys)
                    &&& pdiff(self.dom, 0, self.d as nat, tau.v()) != 0
                    &&& a.len() == self.n_vars + 1 && b.len() == self.n_vars + 1 && all_wf(a@) && all_wf(b@)
                    &&& forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] a[i].v() == peval((self.spec_qap(sys).a)(i), tau.v())
                    &&& forall|i: int| 0 <= i <= self.n_vars ==> #[trigger] b[i].v() == peval((self.spec_qap(sys).b)(i), tau.v())
                },
                None => !in_shape(self.sp(), sys) || pdiff(self.dom, 0, self.d as nat, tau.v()) == 0,
            },
    {
        let (lag, pts) = match self.lagrange_full(tau) {
            None => { return None; },
            Some(x) => x,
        };
        let (mut a, mut b) = match self.ab_gates(get, Ghost(sys), &lag, &pts) {
            None => { return None; },
            Some(x) => x,
        };
        self.ab_cols(&lag, &mut a, &mut b, Ghost(sys));
        proof { lemma_acc_final_all(*self, lag@, sys, tau.v()); }
        Some((a, b))
    }
}


// ---------------------------------------------------------------------------
// Witness values.
// ---------------------------------------------------------------------------

/// A Boolean vector as field values.
pub open spec fn bvec(w: Seq<bool>) -> Seq<int> {
    Seq::new(w.len(), |i: int| if w[i] { 1int } else { 0int })
}

/// Term `k` of `<dense(v), x>` for a sparse `v`.
pub open spec fn xterm(v: Seq<(u32, Fr)>, x: Seq<int>, n: nat) -> spec_fn(int) -> int {
    |k: int| if (v[k].0 as int) < n { fmul(v[k].1.v(), x[v[k].0 as int]) } else { 0 }
}

/// `<dense(v), x> == sum_k v_k x_{i_k}`.
pub proof fn lemma_dot_dense(v: Seq<(u32, Fr)>, x: Seq<int>, n: nat)
    requires x.len() == n,
    ensures dot(dense(v, n), x) == fsum(v.len(), xterm(v, x, n)),
{
    lemma_q_pos();
    let u = dense(v, n);
    let e = v.len();
    let row = |i: int| |k: int| if v[k].0 as int == i { fmul(v[k].1.v(), coef(x, i)) } else { 0 };
    let col = |k: int| |i: int| if v[k].0 as int == i { fmul(v[k].1.v(), coef(x, i)) } else { 0 };
    let g = |i: int| fsum(e, row(i));
    let h = |k: int| fsum(n, col(k));
    assert forall|i: int| 0 <= i < n implies #[trigger] fmul(u[i], coef(x, i)) == g(i) by {
        let dt = dterm(v, i);
        assert forall|k: int| 0 <= k < e implies #[trigger] row(i)(k) == fmul(coef(x, i), dt(k)) by {
            lemma_fmul_comm(v[k].1.v(), coef(x, i));
            lemma_fmul_zero(coef(x, i));
        }
        lemma_fsum_scale(e, coef(x, i), dt, row(i));
        lemma_fmul_comm(u[i], coef(x, i));
    }
    lemma_fsum_ext(n, |i: int| fmul(u[i], coef(x, i)), g);
    lemma_fsum_swap(n, e, row, col, g, h);
    assert forall|k: int| 0 <= k < e implies #[trigger] h(k) == xterm(v, x, n)(k) by {
        let idx = v[k].0 as int;
        if idx < n {
            assert forall|i: int| 0 <= i < n && i != idx implies #[trigger] col(k)(i) == 0 by {}
            lemma_fsum_one(n, col(k), idx);
            lemma_mod_twice(v[k].1.v() * x[idx], Q());
        } else {
            assert forall|i: int| 0 <= i < n implies #[trigger] col(k)(i) == 0 by {}
            lemma_fsum_zero(n, col(k));
        }
    }
    lemma_fsum_ext(e, h, xterm(v, x, n));
}

/// Term `k` of `eval_bool`.
pub open spec fn bterm(v: Seq<(u32, Fr)>, w: Seq<bool>) -> spec_fn(int) -> int {
    |k: int| if (v[k].0 as int) < w.len() && w[v[k].0 as int] { v[k].1.v() } else { 0 }
}

/// `<dense(lc), w>` at a Boolean `w`.
pub fn eval_bool(lc: &Vec<(u32, Fr)>, w: &[bool]) -> (r: Fr)
    requires lc_wf(lc@),
    ensures r.wf(), r.v() == dot(dense(lc@, w.len() as nat), bvec(w@)),
{
    let mut acc = fr::zero();
    let mut e: usize = 0;
    while e < lc.len()
        invariant e <= lc.len(), lc_wf(lc@), acc.wf(), acc.v() == fsum(e as nat, bterm(lc@, w@)),
        decreases lc.len() - e,
    {
        let (idx, c) = lc[e];
        proof { assert(lc@[e as int].1.wf()); }
        let ghost a0 = acc.v();
        let hit = (idx as usize) < w.len() && w[idx as usize];
        if hit {
            acc = fr::add(&acc, &c);
        }
        proof {
            lemma_fsum_canon(e as nat, bterm(lc@, w@));
            if !hit {
                lemma_fadd_zero(a0);
            }
        }
        e += 1;
    }
    proof {
        let n = w.len() as nat;
        let x = bvec(w@);
        lemma_dot_dense(lc@, x, n);
        assert forall|k: int| 0 <= k < lc.len() implies #[trigger] xterm(lc@, x, n)(k) == bterm(lc@, w@)(k) by {
            assert(lc@[k].1.wf());
            lemma_fr_canon(lc@[k].1);
            lemma_fmul_one(lc@[k].1.v());
            lemma_fmul_zero(lc@[k].1.v());
        }
        lemma_fsum_ext(lc.len() as nat, xterm(lc@, x, n), bterm(lc@, w@));
    }
    acc
}

/// The values of `A_x` at position `pos` (Definition 4.6, `x` Boolean, `x_0 = 1`).
#[verifier::opaque]
pub open spec fn wv_a(q: Qap, s: SpecSystem, x: Seq<int>, pos: int) -> int {
    let nu = q.nu as int;
    if pos < q.nu * q.n_c {
        let g = s(pos / nu);
        let f = pos % nu;
        if f < g.products { fmul(z0_at(q, s, pos), dot((g.left)(f), x)) }
        else if f == g.products { z0_at(q, s, pos) }
        else { 0 }
    } else if pos < q.d - 1 {
        let j = pos - q.nu * q.n_c;
        if j == 0 { 0 } else { fsub(x[j], 1) }
    } else {
        1
    }
}

/// The values of `B_x` at position `pos`.
#[verifier::opaque]
pub open spec fn wv_b(q: Qap, s: SpecSystem, x: Seq<int>, pos: int) -> int {
    let nu = q.nu as int;
    if pos < q.nu * q.n_c {
        let g = s(pos / nu);
        let f = pos % nu;
        if f < g.products { dot((g.right)(f), x) }
        else if f == g.products { fneg(dot(g.linear, x)) }
        else { 0 }
    } else if pos < q.d - 1 {
        x[pos - q.nu * q.n_c]
    } else {
        1
    }
}

/// The values of `R_x` at gate position `pos`: `<a_f, x> <b_f, x>`, then `-<c, x>`.
#[verifier::opaque]
pub open spec fn wv_r(q: Qap, s: SpecSystem, x: Seq<int>, pos: int) -> int {
    let nu = q.nu as int;
    let g = s(pos / nu);
    let f = pos % nu;
    if f < g.products { fmul(dot((g.left)(f), x), dot((g.right)(f), x)) }
    else if f == g.products { fneg(dot(g.linear, x)) }
    else { 0 }
}

/// `wv_a`, `wv_b`, `wv_r` at gate position `t nu + f`.
pub proof fn lemma_wv_gate(q: Qap, s: SpecSystem, x: Seq<int>, t: int, f: int)
    requires q.wf(), 0 <= t < q.n_c, 0 <= f < q.nu,
    ensures ({
        let pos = t * (q.nu as int) + f;
        let g = s(t);
        &&& 0 <= pos < q.nu * q.n_c
        &&& wv_a(q, s, x, pos) == (if f < g.products { fmul(z0_at(q, s, pos), dot((g.left)(f), x)) }
                else if f == g.products { z0_at(q, s, pos) } else { 0 })
        &&& wv_b(q, s, x, pos) == (if f < g.products { dot((g.right)(f), x) }
                else if f == g.products { fneg(dot(g.linear, x)) } else { 0 })
        &&& wv_r(q, s, x, pos) == (if f < g.products { fmul(dot((g.left)(f), x), dot((g.right)(f), x)) }
                else if f == g.products { fneg(dot(g.linear, x)) } else { 0 })
    }),
{
    reveal(wv_a);
    reveal(wv_b);
    reveal(wv_r);
    lemma_divmod(t, q.nu as int, f);
    lemma_gate_bound(t, q.nu as int, f, q.n_c as int);
}

/// `wv_a`, `wv_b` at column position `nu n_c + j`.
pub proof fn lemma_wv_col(q: Qap, s: SpecSystem, x: Seq<int>, j: int)
    requires q.wf(), 0 <= j <= q.n_vars,
    ensures
        wv_a(q, s, x, q.nu * q.n_c + j) == (if j == 0 { 0 } else { fsub(x[j], 1) }),
        wv_b(q, s, x, q.nu * q.n_c + j) == x[j],
{
    reveal(wv_a);
    reveal(wv_b);
    lemma_qap_facts(&q);
}

/// `wv_a`, `wv_b` at `rho`.
pub proof fn lemma_wv_rho(q: Qap, s: SpecSystem, x: Seq<int>)
    requires q.wf(),
    ensures wv_a(q, s, x, q.d - 1) == 1, wv_b(q, s, x, q.d - 1) == 1,
{
    reveal(wv_a);
    reveal(wv_b);
    lemma_qap_facts(&q);
}

/// The vectors of `witness_values` agree with the spec up to `n` (and are 0 beyond).
#[verifier::opaque]
pub open spec fn wv_upto(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, n: int) -> bool {
    &&& forall|pos: int| 0 <= pos < n ==> (#[trigger] av[pos]).v() == wv_a(q, s, x, pos) && bv[pos].v() == wv_b(q, s, x, pos)
    &&& forall|pos: int| 0 <= pos < n && pos < q.nu * q.n_c ==> (#[trigger] rv[pos]).v() == wv_r(q, s, x, pos)
    &&& forall|pos: int| n <= pos < av.len() ==> (#[trigger] av[pos]).v() == 0 && bv[pos].v() == 0
    &&& forall|pos: int| n <= pos < rv.len() ==> (#[trigger] rv[pos]).v() == 0
}

/// One more position of `witness_values`.
pub proof fn lemma_wv_step(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, n: int, a1: Fr, b1: Fr, r1: Fr)
    requires
        wv_upto(q, s, x, av, bv, rv, n), 0 <= n < av.len(), bv.len() == av.len(), rv.len() == q.nu * q.n_c,
        a1.v() == wv_a(q, s, x, n), b1.v() == wv_b(q, s, x, n), n < q.nu * q.n_c ==> r1.v() == wv_r(q, s, x, n),
    ensures
        wv_upto(q, s, x, av.update(n, a1), bv.update(n, b1), if n < q.nu * q.n_c { rv.update(n, r1) } else { rv }, n + 1),
{
    reveal(wv_upto);
}

/// Positions with zero values need no writes.
pub proof fn lemma_wv_skip(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, n: int, m: int)
    requires
        wv_upto(q, s, x, av, bv, rv, n), 0 <= n <= m <= av.len(), bv.len() == av.len(), rv.len() == q.nu * q.n_c,
        forall|pos: int| n <= pos < m ==> #[trigger] wv_a(q, s, x, pos) == 0,
        forall|pos: int| n <= pos < m ==> #[trigger] wv_b(q, s, x, pos) == 0,
        forall|pos: int| n <= pos < m ==> #[trigger] wv_r(q, s, x, pos) == 0,
    ensures wv_upto(q, s, x, av, bv, rv, m),
{
    reveal(wv_upto);
}

/// The start: all zero.
pub proof fn lemma_wv_start(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>)
    requires
        forall|pos: int| 0 <= pos < av.len() ==> (#[trigger] av[pos]).v() == 0 && bv[pos].v() == 0,
        forall|pos: int| 0 <= pos < rv.len() ==> (#[trigger] rv[pos]).v() == 0,
    ensures wv_upto(q, s, x, av, bv, rv, 0),
{
    reveal(wv_upto);
}

/// The facts of `wv_upto`.
pub proof fn lemma_wv_elim(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, n: int)
    requires wv_upto(q, s, x, av, bv, rv, n),
    ensures
        forall|pos: int| 0 <= pos < n ==> (#[trigger] av[pos]).v() == wv_a(q, s, x, pos),
        forall|pos: int| 0 <= pos < n ==> (#[trigger] bv[pos]).v() == wv_b(q, s, x, pos),
        forall|pos: int| 0 <= pos < n && pos < q.nu * q.n_c ==> (#[trigger] rv[pos]).v() == wv_r(q, s, x, pos),
{
    reveal(wv_upto);
    assert forall|pos: int| 0 <= pos < n implies (#[trigger] bv[pos]).v() == wv_b(q, s, x, pos) by {
        assert(av[pos].v() == wv_a(q, s, x, pos));
    }
}

impl Qap {
    /// The values at product position `t nu + f`.
    #[verifier::spinoff_prover]
    fn wv_prod(&self, t: usize, f: usize, pr: &VProduct, w: &[bool], pts: &Vec<Fr>,
        av: &mut Vec<Fr>, bv: &mut Vec<Fr>, rv: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), t < self.n_c, f < sys(t as int).products, f < self.nu, w.len() == self.n_vars + 1,
            lc_wf(pr.a@), lc_wf(pr.b@),
            (sys(t as int).left)(f as int) == dense(pr.a@, (self.n_vars + 1) as nat),
            (sys(t as int).right)(f as int) == dense(pr.b@, (self.n_vars + 1) as nat),
            pts.len() == self.d, all_wf(pts@), forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
            old(av).len() == self.d, old(bv).len() == self.d, old(rv).len() == self.nu * self.n_c,
            all_wf(old(av)@), all_wf(old(bv)@), all_wf(old(rv)@),
            wv_upto(*self, sys, bvec(w@), old(av)@, old(bv)@, old(rv)@, t * self.nu + f),
        ensures
            final(av).len() == self.d, final(bv).len() == self.d, final(rv).len() == self.nu * self.n_c,
            all_wf(final(av)@), all_wf(final(bv)@), all_wf(final(rv)@),
            wv_upto(*self, sys, bvec(w@), final(av)@, final(bv)@, final(rv)@, t * self.nu + f + 1),
    {
        proof { lemma_qap_facts(self); }
        let ghost x = bvec(w@);
        let pos = self.pos_prod(t, f);
        let xa = eval_bool(&pr.a, w);
        let yb = eval_bool(&pr.b, w);
        let z = self.z0(&pts[pos]);
        let a1 = fr::mul(&z, &xa);
        let r1 = fr::mul(&xa, &yb);
        let ghost (av0, bv0, rv0) = (av@, bv@, rv@);
        av.set(pos, a1);
        bv.set(pos, yb);
        rv.set(pos, r1);
        proof {
            lemma_wv_gate(*self, sys, x, t as int, f as int);
            lemma_wv_step(*self, sys, x, av0, bv0, rv0, pos as int, a1, yb, r1);
        }
    }

    /// The values at the linear position `t nu + F_t` and the unused positions of coset `t`.
    #[verifier::spinoff_prover]
    fn wv_linear(&self, t: usize, nf: usize, lin: &Vec<(u32, Fr)>, w: &[bool], pts: &Vec<Fr>,
        av: &mut Vec<Fr>, bv: &mut Vec<Fr>, rv: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), t < self.n_c, nf == sys(t as int).products, nf < self.nu, w.len() == self.n_vars + 1,
            lc_wf(lin@), sys(t as int).linear == dense(lin@, (self.n_vars + 1) as nat),
            pts.len() == self.d, all_wf(pts@), forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
            old(av).len() == self.d, old(bv).len() == self.d, old(rv).len() == self.nu * self.n_c,
            all_wf(old(av)@), all_wf(old(bv)@), all_wf(old(rv)@),
            wv_upto(*self, sys, bvec(w@), old(av)@, old(bv)@, old(rv)@, t * self.nu + nf),
        ensures
            final(av).len() == self.d, final(bv).len() == self.d, final(rv).len() == self.nu * self.n_c,
            all_wf(final(av)@), all_wf(final(bv)@), all_wf(final(rv)@),
            wv_upto(*self, sys, bvec(w@), final(av)@, final(bv)@, final(rv)@, (t + 1) * self.nu),
    {
        proof { lemma_qap_facts(self); }
        let ghost x = bvec(w@);
        let nu = self.nu;
        let pos = self.pos_prod(t, nf);
        let cw = eval_bool(lin, w);
        let z = self.z0(&pts[pos]);
        let ncw = fr::neg(&cw);
        let ghost (av0, bv0, rv0) = (av@, bv@, rv@);
        av.set(pos, z);
        bv.set(pos, ncw);
        rv.set(pos, ncw);
        proof {
            lemma_wv_gate(*self, sys, x, t as int, nf as int);
            lemma_wv_step(*self, sys, x, av0, bv0, rv0, pos as int, z, ncw, ncw);
            assert((t + 1) * nu == t * nu + nu) by (nonlinear_arith);
            lemma_gate_bound(t as int, nu as int, nu - 1, self.n_c as int);
            assert forall|q: int| t * nu + nf + 1 <= q < (t + 1) * nu implies #[trigger] wv_a(*self, sys, x, q) == 0 by {
                lemma_wv_gate(*self, sys, x, t as int, q - t * nu);
            }
            assert forall|q: int| t * nu + nf + 1 <= q < (t + 1) * nu implies #[trigger] wv_b(*self, sys, x, q) == 0 by {
                lemma_wv_gate(*self, sys, x, t as int, q - t * nu);
            }
            assert forall|q: int| t * nu + nf + 1 <= q < (t + 1) * nu implies #[trigger] wv_r(*self, sys, x, q) == 0 by {
                lemma_wv_gate(*self, sys, x, t as int, q - t * nu);
            }
            lemma_wv_skip(*self, sys, x, av@, bv@, rv@, pos + 1, (t + 1) * nu);
        }
    }

    /// The values of constraint `t` on its coset.
    fn wv_constraint(&self, t: usize, c: &VConstraint, w: &[bool], pts: &Vec<Fr>,
        av: &mut Vec<Fr>, bv: &mut Vec<Fr>, rv: &mut Vec<Fr>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), t < self.n_c, vc_wf(*c), gate_is(sys(t as int), *c, (self.n_vars + 1) as nat),
            c.products.len() < self.nu, w.len() == self.n_vars + 1,
            pts.len() == self.d, all_wf(pts@), forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
            old(av).len() == self.d, old(bv).len() == self.d, old(rv).len() == self.nu * self.n_c,
            all_wf(old(av)@), all_wf(old(bv)@), all_wf(old(rv)@),
            wv_upto(*self, sys, bvec(w@), old(av)@, old(bv)@, old(rv)@, t * self.nu),
        ensures
            final(av).len() == self.d, final(bv).len() == self.d, final(rv).len() == self.nu * self.n_c,
            all_wf(final(av)@), all_wf(final(bv)@), all_wf(final(rv)@),
            wv_upto(*self, sys, bvec(w@), final(av)@, final(bv)@, final(rv)@, (t + 1) * self.nu),
    {
        let nf = c.products.len();
        let mut f: usize = 0;
        while f < nf
            invariant
                self.wf(), t < self.n_c, f <= nf, nf == c.products.len(), nf < self.nu, vc_wf(*c),
                gate_is(sys(t as int), *c, (self.n_vars + 1) as nat), w.len() == self.n_vars + 1,
                pts.len() == self.d, all_wf(pts@), forall|k: int| 0 <= k < self.d ==> #[trigger] pts[k].v() == self.dom.pt(k),
                av.len() == self.d, bv.len() == self.d, rv.len() == self.nu * self.n_c, all_wf(av@), all_wf(bv@), all_wf(rv@),
                wv_upto(*self, sys, bvec(w@), av@, bv@, rv@, t * self.nu + f),
            decreases nf - f,
        {
            proof { assert(c.products@[f as int] == c.products[f as int]); }
            self.wv_prod(t, f, &c.products[f], w, pts, av, bv, rv, Ghost(sys));
            f += 1;
        }
        self.wv_linear(t, nf, &c.c, w, pts, av, bv, rv, Ghost(sys));
    }

    /// The values of `A_w`, `B_w` on all `D` points and of `R_w` on the
    /// `nu n_c` coset points, for `w` with `w_0 = 1`. `None` if `w` has the
    /// wrong length, `w_0 = 0`, or a constraint has `nu` or more products.
    pub fn witness_values<F: Fn(usize) -> VConstraint>(&self, get: &F, Ghost(sys): Ghost<SpecSystem>, w: &[bool])
        -> (r: Option<(Vec<Fr>, Vec<Fr>, Vec<Fr>)>)
        requires self.wf(), gives(get, sys, self.n_c as nat, (self.n_vars + 1) as nat),
        ensures
            match r {
                None => w.len() != self.n_vars + 1 || !w[0] || !in_shape(self.sp(), sys),
                Some((av, bv, rv)) => {
                    &&& w.len() == self.n_vars + 1 && w[0] && in_shape(self.sp(), sys)
                    &&& av.len() == self.d && bv.len() == self.d && rv.len() == self.nu * self.n_c
                    &&& all_wf(av@) && all_wf(bv@) && all_wf(rv@)
                    &&& wv_upto(*self, sys, bvec(w@), av@, bv@, rv@, self.d as int)
                },
            },
    {
        proof { lemma_qap_facts(self); }
        let n1 = self.n_vars + 1;
        if w.len() != n1 || !w[0] {
            return None;
        }
        let d = self.d;
        let nu = self.nu;
        let pts = elems(&self.dom, d);
        let mut av = zero_vec(d);
        let mut bv = zero_vec(d);
        let mut rv = zero_vec(nu * self.n_c);
        let ghost x = bvec(w@);
        proof { lemma_wv_start(*self, sys, x, av@, bv@, rv@); }
        let mut t: usize = 0;
        while t < self.n_c
            invariant
                self.wf(), t <= self.n_c, n1 == self.n_vars + 1, w.len() == n1, x == bvec(w@), nu == self.nu, d == self.d,
                gives(get, sys, self.n_c as nat, n1 as nat), nu >= 1,
                pts.len() == d, all_wf(pts@), forall|k: int| 0 <= k < d ==> #[trigger] pts[k].v() == self.dom.pt(k),
                av.len() == d, bv.len() == d, rv.len() == nu * self.n_c, all_wf(av@), all_wf(bv@), all_wf(rv@),
                wv_upto(*self, sys, x, av@, bv@, rv@, t * nu),
                forall|tt: int| 0 <= tt < t ==> #[trigger] sys(tt).products <= products_max(self.sp()),
            decreases self.n_c - t,
        {
            let c = get(t);
            proof {
                assert(get.ensures((t,), c));
                assert(vc_wf(c) && gate_is(sys(t as int), c, n1 as nat));
                assert(sys(t as int).products == c.products.len());
                assert(products_max(self.sp()) == self.nu - 1);
            }
            if c.products.len() >= nu {
                return None;
            }
            self.wv_constraint(t, &c, w, &pts, &mut av, &mut bv, &mut rv, Ghost(sys));
            t += 1;
        }
        self.wv_cols(w, &mut av, &mut bv, Ghost(rv@), Ghost(sys));
        Some((av, bv, rv))
    }

    /// The values at `d_0..d_N` and `rho`.
    #[verifier::spinoff_prover]
    fn wv_cols(&self, w: &[bool], av: &mut Vec<Fr>, bv: &mut Vec<Fr>, Ghost(rv): Ghost<Seq<Fr>>, Ghost(sys): Ghost<SpecSystem>)
        requires
            self.wf(), w.len() == self.n_vars + 1, w[0],
            old(av).len() == self.d, old(bv).len() == self.d, rv.len() == self.nu * self.n_c,
            all_wf(old(av)@), all_wf(old(bv)@),
            wv_upto(*self, sys, bvec(w@), old(av)@, old(bv)@, rv, (self.n_c * self.nu) as int),
        ensures
            final(av).len() == self.d, final(bv).len() == self.d, all_wf(final(av)@), all_wf(final(bv)@),
            wv_upto(*self, sys, bvec(w@), final(av)@, final(bv)@, rv, self.d as int),
    {
        proof {
            lemma_qap_facts(self);
            assert(self.n_c * self.nu == self.nu * self.n_c) by (nonlinear_arith);
        }
        let ghost x = bvec(w@);
        let base = self.nu * self.n_c;
        let one = fr::one();
        let zero = fr::zero();
        // d_0: A = 0, B = x_0 = 1.
        let ghost (av0, bv0) = (av@, bv@);
        proof {
            lemma_wv_col(*self, sys, x, 0);
            reveal(wv_upto);
            assert(av0[base as int].v() == 0);
        }
        bv.set(base, one);
        proof {
            lemma_wv_step(*self, sys, x, av0, bv0, rv, base as int, av0[base as int], one, one);
            assert(av0.update(base as int, av0[base as int]) =~= av0);
        }
        let mut j: usize = 1;
        while j <= self.n_vars
            invariant
                self.wf(), 1 <= j <= self.n_vars + 1, base == self.nu * self.n_c, w.len() == self.n_vars + 1, w[0],
                base + self.n_vars + 2 == self.d, self.d <= 0x1000_0000,
                x == bvec(w@), one.wf(), one.v() == 1, zero.wf(), zero.v() == 0,
                av.len() == self.d, bv.len() == self.d, rv.len() == base, all_wf(av@), all_wf(bv@),
                wv_upto(*self, sys, x, av@, bv@, rv, (base + j) as int),
            decreases self.n_vars + 1 - j,
        {
            let xj = if w[j] { one } else { zero };
            let a1 = fr::sub(&xj, &one);
            let ghost (av0, bv0) = (av@, bv@);
            av.set(base + j, a1);
            bv.set(base + j, xj);
            proof {
                lemma_wv_col(*self, sys, x, j as int);
                lemma_wv_step(*self, sys, x, av0, bv0, rv, (base + j) as int, a1, xj, one);
            }
            j += 1;
        }
        // rho: A = B = 1.
        let ghost (av0, bv0) = (av@, bv@);
        av.set(self.d - 1, one);
        bv.set(self.d - 1, one);
        proof {
            lemma_wv_rho(*self, sys, x);
            lemma_wv_step(*self, sys, x, av0, bv0, rv, (self.d - 1) as int, one, one, one);
        }
    }
}

} // verus!
