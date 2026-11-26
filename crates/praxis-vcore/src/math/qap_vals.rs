//! Values of the Rust QAP: `Z0` and `Z` as products over positions, the
//! Lagrange polynomials in position order, the table of `A_i`, `B_i` in
//! position order, and the interpolants `A_i`, `B_i` of `to_qap`.
use crate::domain::*;
#[cfg(verus_keep_ghost)]
use crate::math::ext_spec::lemma_fsum_one;
use crate::math::interp::*;
use crate::math::modq::*;
use crate::math::ntt_spec::*;
use crate::math::poly::*;
use crate::math::qap_pts::*;
use crate::spec::alg::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

/// `d` is the domain of `p`, with `nu = 2^sb`.
pub open spec fn dom_ok(p: SpecParams, sb: nat, d: Domain) -> bool {
    &&& qp_ok(p, sb)
    &&& d.wf()
    &&& d.log == log_h(p)
}

pub proof fn lemma_dom_facts(p: SpecParams, sb: nat, d: Domain)
    requires dom_ok(p, sb, d),
    ensures
        d_pts(p) <= d.size, is_root(d.gen.v(), log_h(p)), d.size == p2(log_h(p)),
        p.nu * p.n_c < d_pts(p), p.nu >= 1, sb <= d.log,
{
    lemma_qp_facts(p, sb);
}

// ---------------------------------------------------------------------------
// Z0 and Z.
// ---------------------------------------------------------------------------

/// `Z0(x)` is the product over positions `[nu n_c, D)`.
pub proof fn lemma_z0_eval(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, x: int)
    requires dom_ok(p, sb, d),
    ensures peval(z0_poly(rust_row_points(p, d.gen.v(), s)), x) == pdiff(d, (p.nu * p.n_c) as int, p.n_vars + 2, x),
{
    lemma_qp_facts(p, sb);
    let pts = rust_row_points(p, d.gen.v(), s);
    let cp = pts.col_pt.push(pts.rho);
    lemma_peval_vanish(cp, x);
    let base = (p.nu * p.n_c) as int;
    assert forall|k: int| 0 <= k < p.n_vars + 2 implies #[trigger] cp[k] == d.pt(base + k) by {
        lemma_bitrev_spec((base + k) as nat, d.log as nat);
        if k == p.n_vars + 1 {
            assert((d_pts(p) - 1) as nat == (base + k) as nat);
        }
    }
    lemma_fprod_ext(p.n_vars + 2, |k: int| fsub(x, cp[k]), |k: int| fsub(x, d.pt(base + k)));
}

/// `Z(x)` is the product over positions `[0, D - 1)`.
pub proof fn lemma_z_eval(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, x: int)
    requires dom_ok(p, sb, d),
    ensures peval(z_poly(p, rust_row_points(p, d.gen.v(), s)), x) == pdiff(d, 0, (d_pts(p) - 1) as nat, x),
{
    lemma_qp_facts(p, sb);
    let h = d.gen.v();
    let pts = rust_row_points(p, h, s);
    let ps = point_seq(p, pts);
    let n1 = p.n_vars + 1;
    let sq = ps.take(p.n_vars + 1int) + ps.skip(p.n_vars + 2int);
    lemma_peval_vanish(sq, x);
    let ng = p.nu * p.n_c;
    let nu = p.nu as int;
    assert(sq.len() == n1 + ng);
    let f = |k: int| fsub(x, sq[k]);
    let gl = |g: int| f(n1 + g);
    lemma_fprod_split(n1, ng, f, gl);
    let base = ng as int;
    // The columns.
    assert forall|k: int| 0 <= k < n1 implies #[trigger] f(k) == fsub(x, d.pt(base + k)) by {
        lemma_point_seq(p, sb, h, s, k);
    }
    lemma_fprod_ext(n1, f, |k: int| fsub(x, d.pt(base + k)));
    // The cosets, in Lean order and in Rust order.
    let blk = |t: int| |j: int| gl(t * nu + j);
    let rf = |k: int| fsub(x, d.pt(0 + k));
    let rblk = |t: int| |j: int| rf(t * nu + j);
    let gb = |t: int| pdiff(d, t * nu, p.nu, x);
    assert forall|t: int| 0 <= t < p.n_c implies #[trigger] gb(t) == fprod(p.nu, blk(t)) by {
        let nat_f = |j: int| fsub(x, d.pt(t * nu + j));
        assert forall|j: int| 0 <= j < p2(sb) implies #[trigger] blk(t)(j) == nat_f(spec_bitrev(j as nat, sb) as int) by {
            lemma_divmod(t, nu, j);
            lemma_gate_bound(t, nu, j, p.n_c as int);
            let k = n1 + 1 + t * nu + j;
            assert(sq[n1 + (t * nu + j)] == ps[k]);
            lemma_point_seq(p, sb, h, s, k);
            assert(k - p.n_vars - 2 == t * nu + j);
        }
        lemma_fprod_bitrev(sb, nat_f, blk(t));
    }
    assert forall|t: int| 0 <= t < p.n_c implies #[trigger] gb(t) == fprod(p.nu, rblk(t)) by {
        lemma_fprod_ext(p.nu, rblk(t), |j: int| fsub(x, d.pt(t * nu + j)));
    }
    assert forall|t: int, j: int| 0 <= t < p.n_c && 0 <= j < p.nu implies #[trigger] blk(t)(j) == gl(t * nu + j) by {}
    assert forall|t: int, j: int| 0 <= t < p.n_c && 0 <= j < p.nu implies #[trigger] rblk(t)(j) == rf(t * nu + j) by {}
    lemma_fprod_block(p.n_c, p.nu, gl, blk, gb);
    lemma_fprod_block(p.n_c, p.nu, rf, rblk, gb);
    lemma_mul_is_commutative(p.n_c as int, p.nu as int);
    lemma_pdiff_split(d, 0, ng, n1, x);
    assert(ng + n1 == (d_pts(p) - 1) as nat);
    lemma_fmul_comm(pdiff(d, base, n1, x), fprod(ng, gl));
}

// ---------------------------------------------------------------------------
// Lagrange polynomials in position order.
// ---------------------------------------------------------------------------

/// The Lagrange polynomial of position `k`: 1 at `pt(k)`, 0 at the other points.
pub open spec fn lag_poly(p: SpecParams, d: Domain, k: int) -> Seq<int> {
    interp(p, rpts(d, d_pts(p)), unit_vec(d_pts(p), k))
}

/// The points without position `k`.
pub open spec fn rpts_ex(d: Domain, n: nat, k: int) -> Seq<int> {
    rpts(d, n).take(k) + rpts(d, n).skip(k + 1)
}

proof fn lemma_pdiff_ex_seq(d: Domain, n: nat, k: int, y: int)
    requires 0 <= k < n,
    ensures fprod((n - 1) as nat, |j: int| fsub(y, rpts_ex(d, n, k)[j])) == pdiff_ex(d, 0, n, k, y),
{
    lemma_q_pos();
    let r = rpts_ex(d, n, k);
    let f = |j: int| fsub(y, r[j]);
    let fk = |j: int| f(k + j);
    let a = k as nat;
    let b = (n - 1 - k) as nat;
    lemma_fprod_split(a, b, f, fk);
    assert(a + b == (n - 1) as nat);
    lemma_pdiff_ex_split(d, 0, a, (n - k) as nat, k, y);
    lemma_pdiff_ex_out(d, 0, a, k, y);
    lemma_pdiff_ex_split(d, k, 1, b, k, y);
    lemma_pdiff_ex_out(d, k + 1, b, k, y);
    let one = |m: int| if k + m == k { 1int } else { fsub(y, d.pt(k + m)) };
    assert(fprod(1, one) == fmul(fprod(0, one), one(0)));
    assert(pdiff_ex(d, k, 1, k, y) == 1);
    lemma_fprod_ext(a, f, |j: int| fsub(y, d.pt(0 + j)));
    lemma_fprod_ext(b, fk, |j: int| fsub(y, d.pt((k + 1) + j)));
    lemma_fprod_canon(b, fk);
    lemma_fmul_one(fprod(b, fk));
    assert((a + (n - k) as nat) == n);
    assert(1 + b == (n - k) as nat);
}

/// The Lagrange polynomial of position `k` is
/// `x_k Q(x_k) |H|^{-1} prod_{j != k} (X - x_j)`, with `Q` the product over `[D, |H|)`.
pub proof fn lemma_lagrange(p: SpecParams, sb: nat, d: Domain, k: int, c: int, hinv: int)
    requires
        dom_ok(p, sb, d), 0 <= k < d_pts(p),
        canon(hinv), fmul(d.size as int, hinv) == 1,
        c == fmul(fmul(d.pt(k), pdiff(d, d_pts(p) as int, (d.size - d_pts(p)) as nat, d.pt(k))), hinv),
    ensures
        is_interp(lag_poly(p, d, k), rpts(d, d_pts(p)), unit_vec(d_pts(p), k), d_pts(p)),
        forall|y: int| #[trigger] peval(lag_poly(p, d, k), y) == fmul(c, pdiff_ex(d, 0, d_pts(p), k, y)),
{
    lemma_q_pos();
    lemma_dom_facts(p, sb, d);
    let n = d_pts(p);
    let r = rpts_ex(d, n, k);
    let g = pscale(c, vanish(r));
    assert forall|y: int| #[trigger] peval(g, y) == fmul(c, pdiff_ex(d, 0, n, k, y)) by {
        lemma_peval_pscale(c, vanish(r), y);
        lemma_peval_vanish(r, y);
        lemma_pdiff_ex_seq(d, n, k, y);
    }
    let xs = rpts(d, n);
    let vals = unit_vec(n, k);
    lemma_peval_vanish(r, 0);
    assert forall|j: int| 0 <= j < xs.len() implies #[trigger] peval(g, xs[j]) == vals[j] % Q() by {
        let x = d.pt(j);
        assert(peval(g, x) == fmul(c, pdiff_ex(d, 0, n, k, x)));
        if j != k {
            let fe = |m: int| if 0 + m == k { 1int } else { fsub(x, d.pt(0 + m)) };
            assert(fe(j) == fsub(x, x));
            lemma_fsub_zero(x, x);
            lemma_fprod_zero(n, fe, j);
            lemma_fmul_zero(c);
        } else {
            let pe = pdiff_ex(d, 0, n, k, x);
            let qv = pdiff(d, n as int, (d.size - n) as nat, x);
            lemma_dom_prod_ex(d, k);
            lemma_pdiff_ex_split(d, 0, n, (d.size - n) as nat, k, x);
            lemma_pdiff_ex_out(d, n as int, (d.size - n) as nat, k, x);
            assert(n + (d.size - n) as nat == d.size as nat);
            assert(fmul(x, fmul(pe, qv)) == (d.size as int) % Q());
            let aa = fmul(x, qv);
            lemma_fmul_assoc(aa, hinv, pe);
            lemma_fmul_comm(hinv, pe);
            lemma_fmul_assoc(aa, pe, hinv);
            lemma_fmul_assoc(x, qv, pe);
            lemma_fmul_comm(qv, pe);
            lemma_fmod(d.size as int, hinv);
        }
    }
    lemma_rpts_distinct(d, n);
    lemma_interp_choose(p, xs, vals, g);
}

/// `|H|` has an inverse.
pub proof fn lemma_size_inv(d: Domain) -> (hinv: int)
    requires d.wf(),
    ensures canon(hinv), fmul(d.size as int, hinv) == 1,
{
    lemma_q_pos();
    lemma_p2_pos(d.log as nat);
    assert(d.size < Q());
    axiom_fermat_q(d.size as int);
    let hinv = fpow(d.size as int, (Q() - 2) as nat);
    lemma_fpow_canon(d.size as int, (Q() - 2) as nat);
    hinv
}

/// The Lagrange polynomials interpolate the unit vectors.
pub proof fn lemma_lag_interp(p: SpecParams, sb: nat, d: Domain, k: int)
    requires dom_ok(p, sb, d), 0 <= k < d_pts(p),
    ensures is_interp(lag_poly(p, d, k), rpts(d, d_pts(p)), unit_vec(d_pts(p), k), d_pts(p)),
{
    let hinv = lemma_size_inv(d);
    let c = fmul(fmul(d.pt(k), pdiff(d, d_pts(p) as int, (d.size - d_pts(p)) as nat, d.pt(k))), hinv);
    lemma_lagrange(p, sb, d, k, c, hinv);
}

// ---------------------------------------------------------------------------
// The table of A_i, B_i in position order.
// ---------------------------------------------------------------------------

/// The value of `A_i` at position `pos`.
pub open spec fn a_rv(p: SpecParams, sb: nat, h: int, s: SpecSystem, i: int, pos: int) -> int {
    a_vals(p, rust_row_points(p, h, s), s, i)[rust_idx(p, sb, pos)]
}

/// The value of `B_i` at position `pos`.
pub open spec fn b_rv(p: SpecParams, sb: nat, h: int, s: SpecSystem, i: int, pos: int) -> int {
    b_vals(p, rust_row_points(p, h, s), s, i)[rust_idx(p, sb, pos)]
}

/// At a gate position `t nu + f`: products first, then `p'_t`, then zeros.
pub proof fn lemma_table_gate(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, i: int, pos: int)
    requires dom_ok(p, sb, d), 0 <= pos < p.nu * p.n_c,
    ensures ({
        let t = pos / (p.nu as int);
        let f = pos % (p.nu as int);
        let g = s(t);
        let ft = g.products as int;
        let z = peval(z0_poly(rust_row_points(p, d.gen.v(), s)), d.pt(pos));
        let a = a_rv(p, sb, d.gen.v(), s, i, pos);
        let b = b_rv(p, sb, d.gen.v(), s, i, pos);
        &&& 0 <= t < p.n_c
        &&& 0 <= f < p.nu
        &&& pos == t * (p.nu as int) + f
        &&& (f < ft ==> a == fmul(z, coef((g.left)(f), i)) && b == coef((g.right)(f), i) % Q())
        &&& (f == ft ==> a == fmul(z, coef(e0(1), i)) && b == fneg(coef(g.linear, i)))
        &&& (f > ft ==> a == 0 && b == 0)
    }),
{
    lemma_qp_facts(p, sb);
    let h = d.gen.v();
    let nu = p.nu as int;
    let pts = rust_row_points(p, h, s);
    let t = pos / nu;
    let f = pos % nu;
    lemma_fundamental_div_mod(pos, nu);
    lemma_mod_bound(pos, nu);
    lemma_div_pos_is_pos(pos, nu);
    assert(t < p.n_c) by {
        if t >= p.n_c {
            assert(nu * t >= nu * p.n_c) by (nonlinear_arith) requires t >= p.n_c, nu >= 1;
        }
    }
    lemma_rust_idx(p, sb, pos);
    let k = rust_idx(p, sb, pos);
    let br = spec_bitrev(f as nat, sb);
    assert(qap_index_of(p, k) == QapIndex::Gate(t, br as int));
    lemma_point_seq(p, sb, h, s, k);
    assert(point_seq(p, pts)[k] == gate_point(pts, t, br as int));
    lemma_bitrev_spec(br, sb);
    lemma_bitrev_inv(f as nat, sb);
    assert((pts.place)(t, br as int) == rust_role(s(t).products, f));
    assert(pos == t * nu + f) by {
        lemma_mul_is_commutative(t, nu);
    }
}

/// At a column position `nu n_c + j`: `A_j = e_j - e_0` (`0` for `j = 0`), `B_j = e_j`.
pub proof fn lemma_table_col(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, i: int, j: int)
    requires dom_ok(p, sb, d), 0 <= j <= p.n_vars,
    ensures
        a_rv(p, sb, d.gen.v(), s, i, (p.nu * p.n_c) + j) == (if j == 0 { 0 } else if i == j { 1 } else if i == 0 { Q() - 1 } else { 0 }),
        b_rv(p, sb, d.gen.v(), s, i, (p.nu * p.n_c) + j) == (if i == j { 1int } else { 0 }),
{
    lemma_qp_facts(p, sb);
}

/// At `rho` (position `D - 1`): `A = B = e_0`.
pub proof fn lemma_table_rho(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, i: int)
    requires dom_ok(p, sb, d),
    ensures
        a_rv(p, sb, d.gen.v(), s, i, d_pts(p) - 1) == coef(e0(1), i),
        b_rv(p, sb, d.gen.v(), s, i, d_pts(p) - 1) == coef(e0(1), i),
{
    lemma_qp_facts(p, sb);
}

// ---------------------------------------------------------------------------
// Interpolants in position order and in Lean order.
// ---------------------------------------------------------------------------

/// A polynomial through the Rust-order values interpolates the Lean values.
pub proof fn lemma_rust_interp(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, vals: Seq<int>, g: Seq<int>)
    requires
        dom_ok(p, sb, d), vals.len() == d_pts(p), g.len() <= d_pts(p),
        forall|pos: int| 0 <= pos < d_pts(p) ==> #[trigger] peval(g, d.pt(pos)) == vals[rust_idx(p, sb, pos)] % Q(),
    ensures is_interp(g, point_seq(p, rust_row_points(p, d.gen.v(), s)), vals, d_pts(p)),
{
    let ps = point_seq(p, rust_row_points(p, d.gen.v(), s));
    assert forall|k: int| 0 <= k < ps.len() implies #[trigger] peval(g, ps[k]) == vals[k] % Q() by {
        lemma_point_seq(p, sb, d.gen.v(), s, k);
        lemma_lean_pos(p, sb, k);
        assert(peval(g, d.pt(lean_pos(p, sb, k))) == vals[rust_idx(p, sb, lean_pos(p, sb, k))] % Q());
    }
}

/// A Lean interpolant at a Rust position.
pub proof fn lemma_lean_interp_at(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, vals: Seq<int>, f: Seq<int>, pos: int)
    requires
        dom_ok(p, sb, d), 0 <= pos < d_pts(p),
        is_interp(f, point_seq(p, rust_row_points(p, d.gen.v(), s)), vals, d_pts(p)),
    ensures peval(f, d.pt(pos)) == vals[rust_idx(p, sb, pos)] % Q(),
{
    lemma_rust_idx(p, sb, pos);
    lemma_point_seq(p, sb, d.gen.v(), s, rust_idx(p, sb, pos));
}

/// The family `k -> L_k`.
pub open spec fn lag_fam(p: SpecParams, d: Domain) -> spec_fn(int) -> Seq<int> {
    |k: int| lag_poly(p, d, k)
}

/// `sum_k w_k L_k`.
pub open spec fn lag_comb(p: SpecParams, d: Domain, w: spec_fn(int) -> int) -> Seq<int> {
    lincomb(d_pts(p), d_pts(p), w, lag_fam(p, d))
}

/// `sum_k w_k L_k(y)`.
pub open spec fn lag_sum(p: SpecParams, d: Domain, w: spec_fn(int) -> int, y: int) -> int {
    fsum(d_pts(p), |k: int| fmul(w(k), peval(lag_poly(p, d, k), y)))
}

/// The weights `k -> A_i(pt(k))`.
pub open spec fn a_rw(p: SpecParams, sb: nat, h: int, s: SpecSystem, i: int) -> spec_fn(int) -> int {
    |k: int| a_rv(p, sb, h, s, i, k)
}

/// The weights `k -> B_i(pt(k))`.
pub open spec fn b_rw(p: SpecParams, sb: nat, h: int, s: SpecSystem, i: int) -> spec_fn(int) -> int {
    |k: int| b_rv(p, sb, h, s, i, k)
}

/// A combination of Lagrange polynomials interpolates its weights.
pub proof fn lemma_lag_comb(p: SpecParams, sb: nat, d: Domain, w: spec_fn(int) -> int)
    requires dom_ok(p, sb, d),
    ensures
        lag_comb(p, d, w).len() == d_pts(p),
        forall|y: int| #[trigger] peval(lag_comb(p, d, w), y) == lag_sum(p, d, w, y),
        forall|j: int| 0 <= j < d_pts(p) ==> #[trigger] peval(lag_comb(p, d, w), d.pt(j)) == w(j) % Q(),
{
    lemma_q_pos();
    let n = d_pts(p);
    let lp = lag_fam(p, d);
    let g = lag_comb(p, d, w);
    assert forall|k: int| 0 <= k < n implies (#[trigger] lp(k)).len() <= n by {
        lemma_lag_interp(p, sb, d, k);
    }
    assert forall|y: int| #[trigger] peval(g, y) == lag_sum(p, d, w, y) by {
        lemma_peval_lincomb(n, n, w, lp, y);
        lemma_fsum_ext(n, |k: int| fmul(w(k), peval(lp(k), y)), |k: int| fmul(w(k), peval(lag_poly(p, d, k), y)));
    }
    assert forall|j: int| 0 <= j < n implies #[trigger] peval(g, d.pt(j)) == w(j) % Q() by {
        let y = d.pt(j);
        let tm = |k: int| fmul(w(k), peval(lag_poly(p, d, k), y));
        assert forall|k: int| 0 <= k < n && k != j implies #[trigger] tm(k) == 0 by {
            lemma_lag_interp(p, sb, d, k);
            assert(rpts(d, n)[j] == y);
            assert(unit_vec(n, k)[j] == 0);
            lemma_fmul_zero(w(k));
        }
        lemma_lag_interp(p, sb, d, j);
        assert(rpts(d, n)[j] == y);
        assert(unit_vec(n, j)[j] == 1);
        lemma_mod_bound(w(j), Q());
        lemma_fmul_one(w(j) % Q());
        lemma_fmod(w(j), 1);
        lemma_fsum_one(n, tm, j);
        lemma_mod_twice(fmul(w(j), 1), Q());
        lemma_mod_twice(w(j), Q());
    }
}

/// `A_i` of `to_qap` interpolates, and its values are the Lagrange
/// combination of the Rust table.
pub proof fn lemma_a_interp(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, i: int)
    requires dom_ok(p, sb, d),
    ensures
        is_interp((to_qap(p, rust_row_points(p, d.gen.v(), s), s).a)(i), point_seq(p, rust_row_points(p, d.gen.v(), s)),
            a_vals(p, rust_row_points(p, d.gen.v(), s), s, i), d_pts(p)),
        forall|y: int| #[trigger] peval((to_qap(p, rust_row_points(p, d.gen.v(), s), s).a)(i), y)
            == lag_sum(p, d, a_rw(p, sb, d.gen.v(), s, i), y),
{
    let h = d.gen.v();
    let pts = rust_row_points(p, h, s);
    let w = a_rw(p, sb, h, s, i);
    let g = lag_comb(p, d, w);
    lemma_lag_comb(p, sb, d, w);
    lemma_rust_interp(p, sb, d, s, a_vals(p, pts, s, i), g);
    lemma_point_seq_distinct(p, sb, h, s);
    lemma_interp_choose(p, point_seq(p, pts), a_vals(p, pts, s, i), g);
}

/// The same for `B_i`.
pub proof fn lemma_b_interp(p: SpecParams, sb: nat, d: Domain, s: SpecSystem, i: int)
    requires dom_ok(p, sb, d),
    ensures
        is_interp((to_qap(p, rust_row_points(p, d.gen.v(), s), s).b)(i), point_seq(p, rust_row_points(p, d.gen.v(), s)),
            b_vals(p, rust_row_points(p, d.gen.v(), s), s, i), d_pts(p)),
        forall|y: int| #[trigger] peval((to_qap(p, rust_row_points(p, d.gen.v(), s), s).b)(i), y)
            == lag_sum(p, d, b_rw(p, sb, d.gen.v(), s, i), y),
{
    let h = d.gen.v();
    let pts = rust_row_points(p, h, s);
    let w = b_rw(p, sb, h, s, i);
    let g = lag_comb(p, d, w);
    lemma_lag_comb(p, sb, d, w);
    lemma_rust_interp(p, sb, d, s, b_vals(p, pts, s, i), g);
    lemma_point_seq_distinct(p, sb, h, s);
    lemma_interp_choose(p, point_seq(p, pts), b_vals(p, pts, s, i), g);
}

} // verus!
