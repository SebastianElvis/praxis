//! The quotient and remainder terms of Rust's `comb` equal (up to the sign)
//! the terms `t_quo`, `t_rem` of Lean's `evalComb` of `lambdaCoeffs`.
//! Rust sums each chunk of a quotient against the powers first (`P_j`), then
//! pairs it once with the weighted sum of the bases. Lean sums over the cells,
//! the chunks, and the powers. Both are equal by bilinearity.
//! Paper: Figure 10 (`Comb`). Rust: `comb`, `decrypt_from` (scheme.rs).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::canc::*;
use crate::proofs::cells::*;
use crate::proofs::comb::*;
use crate::proofs::field::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
#[cfg(verus_keep_ghost)]
use crate::scheme_alg::{ceil_div, lemma_ceil_step, lemma_rem_index, rem_k};
use crate::spec::alg::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Small facts.
// ---------------------------------------------------------------------------

/// The quotient of a cell: `h_key` for the key cell, `h_oth` otherwise.
pub open spec fn hcell(cl: LCell, hk: Seq<int>, ho: Seq<int>) -> Seq<int> {
    if is_key_cell(cl) { hk } else { ho }
}

/// The weight of the key cell is the key weight.
proof fn lemma_key_cell_weight(p: SpecParams, v: Forms, x: Seq<int>, cl: LCell)
    requires is_key_cell(cl),
    ensures weight(p, v, x, cl) == w_key_of(p, v, x),
{
    assert(2 * (p.k1 as int) * 0 == 0);
    assert(cell_exp(p, cl) == 0);
}

/// `ch (a b) = (wc b) (ch2 a)` mod q when `ch = wc ch2` mod q.
proof fn lemma_term_scale(ch: int, ch2: int, wc: int, a: int, b: int)
    requires ch % Q() == (wc * ch2) % Q(),
    ensures fmul(ch, fmul(a, b)) % Q() == (fmul(wc, b) * fmul(ch2, a)) % Q(),
{
    lemma_eqm_mod(a * b);
    lemma_eqm_ops(ch, wc * ch2, fmul(a, b), a * b);
    lemma_eqm_mod(wc * b);
    lemma_eqm_mod(ch2 * a);
    lemma_eqm_ops(fmul(wc, b), wc * b, fmul(ch2, a), ch2 * a);
    assert((wc * ch2) * (a * b) == (wc * b) * (ch2 * a)) by (nonlinear_arith);
    lemma_eqm_mod(ch * fmul(a, b));
}

/// `(w b) R = (-R) ((-w) b)` mod q.
proof fn lemma_neg_pair(w: int, b: int, r: int)
    ensures fmul(fmul(w, b), r) % Q() == (fneg(r) * fmul(fneg(w), b)) % Q(),
{
    let lt = em(em(ev(w), ev(b)), ev(r));
    let rt = em(en(ev(r)), em(en(ev(w)), ev(b)));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    assert((w * b) * r == (-r) * ((-w) * b)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
    lemma_eqm_mod(fneg(r) * fmul(fneg(w), b));
}

/// `R S = -((-R) S)`.
proof fn lemma_neg_neg(r: int, s: int)
    ensures fmul(r, s) == fneg(fmul(fneg(r), s)),
{
    let lt = em(ev(r), ev(s));
    let rt = en(em(en(ev(r)), ev(s)));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert(r * s == -((-r) * s)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// The sum of one quotient chunk term with the key part split off.
proof fn lemma_quo_alg(rk: int, w0: int, b0: int, ro: int, s: int)
    ensures
        fadd(fmul(rk, fmul(fneg(w0), b0)), fmul(ro, s)) == fneg(fadd(fmul(fmul(w0, b0), rk), fmul(fneg(ro), s))),
{
    let lt = ea(em(ev(rk), em(en(ev(w0)), ev(b0))), em(ev(ro), ev(s)));
    let rt = en(ea(em(em(ev(w0), ev(b0)), ev(rk)), em(en(ev(ro)), ev(s))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    assert(rk * (-w0 * b0) + ro * s == -((w0 * b0) * rk + (-ro) * s)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// `h = -l` gives `h = -l` mod q.
proof fn lemma_neg_mod(h: int, l: int)
    requires h == fneg(l),
    ensures h % Q() == (-l) % Q(),
{
    lemma_eqm_mod(-l);
}

/// The coefficients of `h_c` of `lambda_coeffs` are `xi_c` times those of `hcell`.
proof fn lemma_h_coef(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, cl: LCell, k: int)
    requires peq(hk, honest_quot(p, dm, x).0), peq(ho, honest_quot(p, dm, x).1),
    ensures coef((lambda_coeffs(p, dm, v, x).h)(cl), k) % Q() == (weight(p, v, x, cl) * coef(hcell(cl, hk, ho), k)) % Q(),
{
    let hq = honest_quot(p, dm, x);
    let a = if is_key_cell(cl) { hq.0 } else { hq.1 };
    let c = if is_key_cell(cl) { w_key_of(p, v, x) } else { weight(p, v, x, cl) };
    if is_key_cell(cl) {
        lemma_key_cell_weight(p, v, x, cl);
    }
    assert((lambda_coeffs(p, dm, v, x).h)(cl) == pscale(c, a));
    lemma_coef_ops(a, a, c, k);
    let b = hcell(cl, hk, ho);
    assert(coef(a, k) % Q() == coef(b, k) % Q());
    lemma_eqm_ops(c, c, coef(a, k), coef(b, k));
}

/// The coefficients of `R_c` of `lambda_coeffs` are `xi_c` times those of `r`.
proof fn lemma_r_coef(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, r: Seq<int>, cl: LCell, k: int)
    requires peq(r, honest_quot(p, dm, x).2),
    ensures coef((lambda_coeffs(p, dm, v, x).r)(cl), k) % Q() == (weight(p, v, x, cl) * coef(r, k)) % Q(),
{
    let hq = honest_quot(p, dm, x);
    let c = weight(p, v, x, cl);
    assert((lambda_coeffs(p, dm, v, x).r)(cl) == pscale(c, hq.2));
    lemma_coef_ops(hq.2, hq.2, c, k);
    assert(coef(hq.2, k) % Q() == coef(r, k) % Q());
    lemma_eqm_ops(c, c, coef(hq.2, k), coef(r, k));
}

/// Rust id 0 is the key cell, and the other ids are not.
proof fn lemma_rust_key(p: SpecParams, id: int)
    requires p.k1 > 0, p.k2 > 0, 0 <= id < n_cells(p),
    ensures is_key_cell(cell_of_rust(p, id)) == (id == 0),
{
    lemma_rust_cell_bij(p);
    let c = cell_of_rust(p, id);
    assert(rust_cell_of(p, c) == id);
    if is_key_cell(c) {
        assert(leg_id(p, c.leg) == 0);
        assert(rust_cell_of(p, c) == 0 * (p.k1 as int) + 0);
    }
    if id == 0 {
        assert(0int % (p.k1 as int) == 0 && 0int / (p.k1 as int) == 0);
        assert(0int % (p.k2 as int) == 0 && 0int / (p.k2 as int) == 0);
    }
}

/// The weight of Rust cell `id` is `xi[id]`.
proof fn lemma_xi_id(p: SpecParams, v: Forms, x: Seq<int>, id: int)
    requires p.k1 > 0, p.k2 > 0, 0 <= id < n_cells(p),
    ensures coef(hxi(p, v, x), id) == weight(p, v, x, cell_of_rust(p, id)),
{
    crate::math::bridge::lemma_rust_xi_weight(p, z_of(p, v, x), id);
}

/// A cell sum is the sum over the Rust ids.
proof fn lemma_cs_rust(p: SpecParams, t: spec_fn(LCell) -> int)
    requires p.k1 > 0, p.k2 > 0,
    ensures cell_sum(p, t) == fsum(n_cells(p), |id: int| t(cell_of_rust(p, id))),
{
    let g = |id: int| t(cell_of_rust(p, id));
    lemma_rust_sum(p, g);
    lemma_rust_cell_bij(p);
    let l = |c: LCell| g(rust_cell_of(p, c));
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] l(c) % Q() == t(c) % Q() by {
        assert(cell_of_rust(p, rust_cell_of(p, c)) == c);
    }
    lemma_cs_mod(p, l, t);
}

// ---------------------------------------------------------------------------
// The quotient term.
// ---------------------------------------------------------------------------

/// The Lean quotient sum of one cell.
pub open spec fn lq_cell(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs, cl: LCell) -> int {
    fsum(p.delta, |a: int| fsum(p.j, |jj: int|
        fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj))))))
}

/// The quotient sum of one cell in Rust's order: `sum_jj (xi_c B^quo_(c,jj)) P_jj(h_c)`.
pub open spec fn rq_cell(p: SpecParams, ct: ExpCt, sg: bool, v: Forms, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, cl: LCell) -> int {
    fsum(p.j, |jj: int| fmul(fmul(weight(p, v, x, cl), (ct.g2)(G2Idx::QB(sg, cl, jj))), rc_pq(p, ct, hcell(cl, hk, ho), jj)))
}

/// One cell: swap the sums and pull out `xi_c B^quo_(c,jj)`.
proof fn lemma_quo_cell(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool,
    hk: Seq<int>, ho: Seq<int>, cl: LCell)
    requires peq(hk, honest_quot(p, dm, x).0), peq(ho, honest_quot(p, dm, x).1),
    ensures lq_cell(p, ct, sg, lambda_coeffs(p, dm, v, x), cl) == rq_cell(p, ct, sg, v, x, hk, ho, cl),
{
    let lc = lambda_coeffs(p, dm, v, x);
    let h = (lc.h)(cl);
    let hh = hcell(cl, hk, ho);
    let wc = weight(p, v, x, cl);
    let f = |a: int, jj: int| fmul(coef(h, a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj))));
    lemma_fsum_swap(p.delta, p.j, f);
    let l1 = |a: int| fsum(p.j, |jj: int| f(a, jj));
    let l2 = |a: int| fsum(p.j, |jj: int|
        fmul(coef((lc.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj)))));
    assert forall|a: int| 0 <= a < p.delta implies #[trigger] l2(a) == l1(a) by {
        lemma_fsum_ext(p.j, |jj: int|
            fmul(coef((lc.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj)))),
            |jj: int| f(a, jj));
    }
    lemma_fsum_ext(p.delta, l2, l1);
    let s1 = |jj: int| fsum(p.delta, |a: int| f(a, jj));
    let s2 = |jj: int| fmul(fmul(wc, (ct.g2)(G2Idx::QB(sg, cl, jj))), rc_pq(p, ct, hh, jj));
    assert forall|jj: int| 0 <= jj < p.j implies #[trigger] s1(jj) == s2(jj) by {
        let b = (ct.g2)(G2Idx::QB(sg, cl, jj));
        let g = |a: int| fmul(coef(hh, jj * p.delta + a), (ct.g1)(G1Idx::QP(a)));
        let fa = |a: int| f(a, jj);
        assert forall|a: int| 0 <= a < p.delta implies #[trigger] fa(a) % Q() == (fmul(wc, b) * g(a)) % Q() by {
            let k = a + p.delta * jj;
            assert(k == jj * p.delta + a) by (nonlinear_arith) requires k == a + p.delta * jj;
            lemma_h_coef(p, dm, v, x, hk, ho, cl, k);
            lemma_term_scale(coef(h, k), coef(hh, k), wc, (ct.g1)(G1Idx::QP(a)), b);
        }
        lemma_fsum_scale(p.delta, fmul(wc, b), g, fa);
        lemma_fsum_ext(p.delta, fa, |a: int| f(a, jj));
        lemma_fsum_ext(p.delta, g, |a: int| fmul(coef(hh, jj * p.delta + a), (ct.g1)(G1Idx::QP(a))));
    }
    lemma_fsum_ext(p.j, s1, s2);
}

/// One chunk `jj` of the quotient term: the Rust pairs are minus the Lean sum over the ids.
proof fn lemma_quo_jj(p: SpecParams, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool, hk: Seq<int>, ho: Seq<int>, jj: int)
    requires p.k1 > 0, p.k2 > 0,
    ensures ({
        let xi = hxi(p, v, x);
        fadd(
            fmul(rc_pq(p, ct, hk, jj), fmul(fneg(coef(xi, 0)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, 0), jj)))),
            fmul(rc_pq(p, ct, ho, jj), fsum((n_cells(p) - 1) as nat, |c: int|
                fmul(fneg(coef(xi, c + 1)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, c + 1), jj))))))
        == fneg(fsum(n_cells(p), |id: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)),
            (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, id), jj))), rc_pq(p, ct, hcell(cell_of_rust(p, id), hk, ho), jj))))
    }),
{
    lemma_q_pos();
    let xi = hxi(p, v, x);
    let nc = n_cells(p);
    assert(p.k1 * (3 * p.k2) >= 1) by (nonlinear_arith) requires p.k1 > 0, p.k2 > 0;
    let m = (nc - 1) as nat;
    let rk = rc_pq(p, ct, hk, jj);
    let ro = rc_pq(p, ct, ho, jj);
    let qb = |id: int| (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, id), jj));
    let f = |id: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)),
        (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, id), jj))), rc_pq(p, ct, hcell(cell_of_rust(p, id), hk, ho), jj));
    let g = |c: int| f(1 + c);
    lemma_fsum_split(1, m, f, g);
    assert(1 + m == nc);
    // The key id.
    lemma_rust_key(p, 0);
    lemma_xi_id(p, v, x, 0);
    let w0 = coef(xi, 0);
    let b0 = qb(0);
    reveal_with_fuel(fsum, 2);
    lemma_canon_ops(fmul(w0, b0), rk);
    lemma_canon_mod(f(0));
    lemma_small_mod(0, Q() as nat);
    assert(fsum(1, f) == f(0));
    // The other ids.
    let sf = |c: int| fmul(fneg(coef(xi, c + 1)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, c + 1), jj)));
    assert forall|c: int| 0 <= c < m implies #[trigger] g(c) % Q() == (fneg(ro) * sf(c)) % Q() by {
        lemma_rust_key(p, 1 + c);
        lemma_xi_id(p, v, x, 1 + c);
        assert(1 + c == c + 1);
        lemma_neg_pair(coef(xi, c + 1), qb(c + 1), ro);
    }
    lemma_fsum_scale(m, fneg(ro), sf, g);
    let s = fsum(m, sf);
    lemma_quo_alg(rk, w0, b0, ro, s);
}

/// The quotient term: `rc_quo == -cm_quo`, for quotients equal (mod q) to `honest_quot`.
pub proof fn lemma_rc_quo(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool,
    hk: Seq<int>, ho: Seq<int>)
    requires
        lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
        peq(hk, honest_quot(p, dm, x).0), peq(ho, honest_quot(p, dm, x).1),
    ensures rc_quo(p, ct, sg, hxi(p, v, x), hk, ho) == fneg(cm_quo(p, ct, sg, lambda_coeffs(p, dm, v, x))),
{
    lemma_grid_ok(p);
    let lc = lambda_coeffs(p, dm, v, x);
    let xi = hxi(p, v, x);
    let nc = n_cells(p);
    // Lean: per cell, then over the Rust ids.
    let lq = |cl: LCell| lq_cell(p, ct, sg, lc, cl);
    let rq = |cl: LCell| rq_cell(p, ct, sg, v, x, hk, ho, cl);
    let cm = |cl: LCell| fsum(p.delta, |a: int| fsum(p.j, |jj: int|
        fmul(coef((lc.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj))))));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] cm(cl) % Q() == rq(cl) % Q() by {
        lemma_quo_cell(p, dm, v, x, ct, sg, hk, ho, cl);
    }
    lemma_cs_mod(p, cm, rq);
    lemma_cs_rust(p, rq);
    let u = |id: int, jj: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)),
        (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, id), jj))), rc_pq(p, ct, hcell(cell_of_rust(p, id), hk, ho), jj));
    let g1 = |id: int| rq(cell_of_rust(p, id));
    let g2 = |id: int| fsum(p.j, |jj: int| u(id, jj));
    assert forall|id: int| 0 <= id < nc implies #[trigger] g1(id) == g2(id) by {
        let cl = cell_of_rust(p, id);
        lemma_fsum_ext(p.j, |jj: int| fmul(fmul(weight(p, v, x, cl), (ct.g2)(G2Idx::QB(sg, cl, jj))), rc_pq(p, ct, hcell(cl, hk, ho), jj)),
            |jj: int| u(id, jj));
    }
    lemma_fsum_ext(nc, g1, g2);
    lemma_fsum_swap(nc, p.j, u);
    // Rust: per chunk.
    let lj = |jj: int| fsum(nc, |id: int| u(id, jj));
    let rj = |jj: int| fadd(
        fmul(rc_pq(p, ct, hk, jj), fmul(fneg(coef(xi, 0)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, 0), jj)))),
        fmul(rc_pq(p, ct, ho, jj), fsum((n_cells(p) - 1) as nat, |c: int|
            fmul(fneg(coef(xi, c + 1)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, c + 1), jj))))));
    assert forall|jj: int| 0 <= jj < p.j implies #[trigger] rj(jj) % Q() == (-lj(jj)) % Q() by {
        lemma_quo_jj(p, v, x, ct, sg, hk, ho, jj);
        lemma_fsum_ext(nc, |id: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)),
            (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, id), jj))), rc_pq(p, ct, hcell(cell_of_rust(p, id), hk, ho), jj)),
            |id: int| u(id, jj));
        lemma_neg_mod(rj(jj), lj(jj));
    }
    lemma_fsum_neg(p.j, lj, rj);
    let l3 = |jj: int| fsum(nc, |id: int| u(id, jj));
    lemma_fsum_ext(p.j, l3, lj);
}

// ---------------------------------------------------------------------------
// The remainder term.
// ---------------------------------------------------------------------------

/// The sum over `a < n` that skips the multiples of `nu` is the sum over the
/// `i`-th non-multiple `rem_k(nu, i)`, for `i < n - ceil(n / nu)`.
pub proof fn lemma_skip_sum(n: nat, nu: int, f: spec_fn(int) -> int)
    requires nu >= 1,
    ensures
        0 <= n - ceil_div(n as int, nu) <= n,
        fsum(n, |a: int| if a % nu == 0 { 0int } else { f(a) })
            == fsum((n - ceil_div(n as int, nu)) as nat, |i: int| f(rem_k(nu, i))),
    decreases n,
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let g = |a: int| if a % nu == 0 { 0int } else { f(a) };
    let h = |i: int| f(rem_k(nu, i));
    if n == 0 {
        lemma_fundamental_div_mod_converse(nu - 1, nu, 0, nu - 1);
    } else if nu == 1 {
        lemma_fundamental_div_mod_converse(n as int, 1, n as int, 0);
        assert forall|a: int| 0 <= a < n implies #[trigger] g(a) % Q() == 0 by {
            lemma_fundamental_div_mod_converse(a, 1, a, 0);
        }
        lemma_fsum_zero(n, g);
    } else {
        let n1 = (n - 1) as nat;
        lemma_skip_sum(n1, nu, f);
        let c1 = n1 - ceil_div(n1 as int, nu);
        lemma_ceil_step(n1 as int, nu);
        lemma_fsum_canon(n1, g);
        lemma_canon_mod(fsum(n1, g));
        assert(fsum(n, g) == fadd(fsum(n1, g), g(n1 as int)));
        if (n1 as int) % nu == 0 {
            assert(g(n1 as int) == 0);
        } else {
            lemma_rem_index(nu, n1 as int);
            assert(c1 == (n1 as int) - (n1 as int) / nu - 1);
            assert(((n - ceil_div(n as int, nu)) as nat) == (c1 + 1) as nat);
            assert(fsum((c1 + 1) as nat, h) == fadd(fsum(c1 as nat, h), h(c1)));
            assert(h(c1) == f(n1 as int));
        }
    }
}

/// The Lean remainder sum of one cell.
pub open spec fn lr_cell(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs, cl: LCell) -> int {
    fsum(p.delta2, |a: int| fsum(p.j2, |jj: int|
        if a % (p.nu as int) == 0 { 0int } else {
            fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
        }))
}

/// The remainder sum of one cell in Rust's order.
pub open spec fn rr_cell(p: SpecParams, ct: ExpCt, sg: bool, v: Forms, x: Seq<int>, r: Seq<int>, cl: LCell) -> int {
    fsum(p.j2, |jj: int| fmul(fmul(weight(p, v, x, cl), (ct.g2)(G2Idx::RB(sg, cl, jj))), rc_pr(p, ct, r, jj)))
}

/// One cell: swap the sums, skip the multiples of `nu`, and pull out `xi_c B^rem_(c,jj)`.
proof fn lemma_rem_cell(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool, r: Seq<int>, cl: LCell)
    requires p.nu >= 1, peq(r, honest_quot(p, dm, x).2),
    ensures lr_cell(p, ct, sg, lambda_coeffs(p, dm, v, x), cl) == rr_cell(p, ct, sg, v, x, r, cl),
{
    let lc = lambda_coeffs(p, dm, v, x);
    let rc = (lc.r)(cl);
    let wc = weight(p, v, x, cl);
    let nu = p.nu as int;
    let f = |a: int, jj: int| if a % nu == 0 { 0int } else {
        fmul(coef(rc, a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
    };
    lemma_fsum_swap(p.delta2, p.j2, f);
    let l1 = |a: int| fsum(p.j2, |jj: int| f(a, jj));
    let l2 = |a: int| fsum(p.j2, |jj: int|
        if a % (p.nu as int) == 0 { 0int } else {
            fmul(coef((lc.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
        });
    assert forall|a: int| 0 <= a < p.delta2 implies #[trigger] l2(a) == l1(a) by {
        lemma_fsum_ext(p.j2, |jj: int|
            if a % (p.nu as int) == 0 { 0int } else {
                fmul(coef((lc.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
            },
            |jj: int| f(a, jj));
    }
    lemma_fsum_ext(p.delta2, l2, l1);
    let s1 = |jj: int| fsum(p.delta2, |a: int| f(a, jj));
    let s2 = |jj: int| fmul(fmul(wc, (ct.g2)(G2Idx::RB(sg, cl, jj))), rc_pr(p, ct, r, jj));
    assert forall|jj: int| 0 <= jj < p.j2 implies #[trigger] s1(jj) == s2(jj) by {
        let b = (ct.g2)(G2Idx::RB(sg, cl, jj));
        let ff = |a: int| fmul(coef(rc, a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), b));
        lemma_fsum_ext(p.delta2, |a: int| f(a, jj), |a: int| if a % nu == 0 { 0int } else { ff(a) });
        lemma_skip_sum(p.delta2, nu, ff);
        let fi = |i: int| ff(rem_k(nu, i));
        let g = |i: int| fmul(coef(r, jj * p.delta2 + rem_k(nu, i)), (ct.g1)(G1Idx::RP(rem_k(nu, i))));
        assert forall|i: int| 0 <= i < n_rem(p) implies #[trigger] fi(i) % Q() == (fmul(wc, b) * g(i)) % Q() by {
            let a = rem_k(nu, i);
            let k = a + p.delta2 * jj;
            assert(k == jj * p.delta2 + a) by (nonlinear_arith) requires k == a + p.delta2 * jj;
            lemma_r_coef(p, dm, v, x, r, cl, k);
            lemma_term_scale(coef(rc, k), coef(r, k), wc, (ct.g1)(G1Idx::RP(a)), b);
        }
        lemma_fsum_scale(n_rem(p), fmul(wc, b), g, fi);
        lemma_fsum_ext(n_rem(p), g, |i: int| fmul(coef(r, jj * p.delta2 + rem_k(p.nu as int, i)), (ct.g1)(G1Idx::RP(rem_k(p.nu as int, i)))));
    }
    lemma_fsum_ext(p.j2, s1, s2);
}

/// One chunk `jj` of the remainder term.
proof fn lemma_rem_jj(p: SpecParams, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool, r: Seq<int>, jj: int)
    requires p.k1 > 0, p.k2 > 0,
    ensures ({
        let xi = hxi(p, v, x);
        fmul(rc_pr(p, ct, r, jj), fsum(n_cells(p), |c: int| fmul(fneg(coef(xi, c)), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, c), jj)))))
        == fneg(fsum(n_cells(p), |id: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)),
            (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, id), jj))), rc_pr(p, ct, r, jj))))
    }),
{
    let xi = hxi(p, v, x);
    let nc = n_cells(p);
    let rr = rc_pr(p, ct, r, jj);
    let sf = |c: int| fmul(fneg(coef(xi, c)), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, c), jj)));
    let f = |id: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, id), jj))), rr);
    assert forall|c: int| 0 <= c < nc implies #[trigger] f(c) % Q() == (fneg(rr) * sf(c)) % Q() by {
        lemma_xi_id(p, v, x, c);
        lemma_neg_pair(coef(xi, c), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, c), jj)), rr);
    }
    lemma_fsum_scale(nc, fneg(rr), sf, f);
    lemma_neg_neg(rr, fsum(nc, sf));
}

/// The remainder term: `rc_rem == -cm_rem`, for a remainder equal (mod q) to `honest_quot`.
pub proof fn lemma_rc_rem(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool, r: Seq<int>)
    requires
        lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
        peq(r, honest_quot(p, dm, x).2),
    ensures rc_rem(p, ct, sg, hxi(p, v, x), r) == fneg(cm_rem(p, ct, sg, lambda_coeffs(p, dm, v, x))),
{
    lemma_grid_ok(p);
    let lc = lambda_coeffs(p, dm, v, x);
    let xi = hxi(p, v, x);
    let nc = n_cells(p);
    let rq = |cl: LCell| rr_cell(p, ct, sg, v, x, r, cl);
    let cm = |cl: LCell| fsum(p.delta2, |a: int| fsum(p.j2, |jj: int|
        if a % (p.nu as int) == 0 { 0int } else {
            fmul(coef((lc.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
        }));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] cm(cl) % Q() == rq(cl) % Q() by {
        lemma_rem_cell(p, dm, v, x, ct, sg, r, cl);
    }
    lemma_cs_mod(p, cm, rq);
    lemma_cs_rust(p, rq);
    let u = |id: int, jj: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)),
        (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, id), jj))), rc_pr(p, ct, r, jj));
    let g1 = |id: int| rq(cell_of_rust(p, id));
    let g2 = |id: int| fsum(p.j2, |jj: int| u(id, jj));
    assert forall|id: int| 0 <= id < nc implies #[trigger] g1(id) == g2(id) by {
        let cl = cell_of_rust(p, id);
        lemma_fsum_ext(p.j2, |jj: int| fmul(fmul(weight(p, v, x, cl), (ct.g2)(G2Idx::RB(sg, cl, jj))), rc_pr(p, ct, r, jj)),
            |jj: int| u(id, jj));
    }
    lemma_fsum_ext(nc, g1, g2);
    lemma_fsum_swap(nc, p.j2, u);
    let lj = |jj: int| fsum(nc, |id: int| u(id, jj));
    let rj = |jj: int| fmul(rc_pr(p, ct, r, jj), fsum(nc, |c: int|
        fmul(fneg(coef(xi, c)), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, c), jj)))));
    assert forall|jj: int| 0 <= jj < p.j2 implies #[trigger] rj(jj) % Q() == (-lj(jj)) % Q() by {
        lemma_rem_jj(p, v, x, ct, sg, r, jj);
        lemma_fsum_ext(nc, |id: int| fmul(fmul(weight(p, v, x, cell_of_rust(p, id)),
            (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, id), jj))), rc_pr(p, ct, r, jj)),
            |id: int| u(id, jj));
        lemma_neg_mod(rj(jj), lj(jj));
    }
    lemma_fsum_neg(p.j2, lj, rj);
    let l3 = |jj: int| fsum(nc, |id: int| u(id, jj));
    lemma_fsum_ext(p.j2, l3, lj);
}

} // verus!
