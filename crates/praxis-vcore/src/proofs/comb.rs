//! Rust's factored `Comb` (`scheme.rs`, `comb` and `decrypt_from`) equals
//! Lean's `evalComb` of `lambdaCoeffs` (alignment item D18).
//! Rust pairs the scalars once with the sums `F^leg_w`, `H^leg_w`, `P_j`,
//! `Y_w`; Lean sums over the cells, the rows, and the columns. Both give the
//! same `Lambda` and `Psi` by bilinearity.
//! Paper: Figure 10 (`Comb`), Lemma 5.4. Lean: Praxis/Dec.lean (`evalComb`).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::canc::*;
use crate::proofs::cells::*;
use crate::proofs::field::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
#[cfg(verus_keep_ghost)]
use crate::scheme_alg::{ceil_div, rem_k};
use crate::spec::alg::*;
use crate::spec::cancel::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::ties::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The terms of `eval_comb` (the `let` bindings of `spec/dec.rs`).
// ---------------------------------------------------------------------------

pub open spec fn cm_main(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs) -> int {
    let n1 = p.n_vars + 1;
    cell_sum(p, |cl: LCell| fsum(n1, |i: int| fsum(n1, |j: int|
        fmul((k.w)(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j))))))))
}

pub open spec fn cm_sc(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs) -> int {
    let n1 = p.n_vars + 1;
    cell_sum(p, |cl: LCell| fsum(n1, |i: int|
        fmul(coef((k.sc)(cl), i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))))))
}

pub open spec fn cm_quo(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs) -> int {
    cell_sum(p, |cl: LCell| fsum(p.delta, |a: int| fsum(p.j, |jj: int|
        fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj)))))))
}

pub open spec fn cm_rem(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs) -> int {
    cell_sum(p, |cl: LCell| fsum(p.delta2, |a: int| fsum(p.j2, |jj: int|
        if a % (p.nu as int) == 0 { 0int } else {
            fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
        })))
}

pub open spec fn cm_tie(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs) -> int {
    let n1 = p.n_vars + 1;
    fsum(3, |s: int| fsum((p.n - 1) as nat, |e: int| fsum(n1, |i: int|
        fmul((k.q)(s + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s + 1, e)))))))
}

pub open spec fn cm_cross(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs) -> int {
    let n1 = p.n_vars + 1;
    fsum(5, |g: int| fsum((2 * p.n - 1) as nat, |e: int| fsum(n1, |i: int|
        fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e)))))))
}

/// `eval_comb` is the alternating sum of its terms.
pub proof fn lemma_eval_comb_terms(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs)
    ensures
        eval_comb(p, ct, sg, k) == fsub(fsub(fsub(fsub(fsub(fsub(cm_main(p, ct, sg, k), cm_sc(p, ct, sg, k)),
            cm_quo(p, ct, sg, k)), cm_rem(p, ct, sg, k)), cm_tie(p, ct, sg, k)), cm_cross(p, ct, sg, k)),
            if sg { fmul(k.key, ct.gt) } else { 0 }),
{
}

// ---------------------------------------------------------------------------
// Rust's factored form. `xi` is by Rust cell id, `hk`, `ho`, `r` are the
// quotients of `witness_polys`, `bws` is `b_w_scalars`.
// ---------------------------------------------------------------------------

/// The left index of coordinate `coord`: `L1` (0) or `L2` (1).
pub open spec fn lidx(coord: int, k1: int, i: int) -> G1Idx {
    if coord == 0 { G1Idx::L1(k1, i) } else { G1Idx::L2(k1, i) }
}

/// The right index of coordinate `coord`: `ZeroCoordinate` (0) or `R2` (1).
pub open spec fn ridx(sg: bool, coord: int, l: LLeg, j: int) -> G2Idx {
    if coord == 0 { G2Idx::ZeroCoordinate(sg, l, j) } else { G2Idx::R2(sg, l, j) }
}

/// `F^k1_w = sum_i x_i F^k1_i` (one coordinate). Rust: `f_k1` in `decrypt_from`.
pub open spec fn rc_f(p: SpecParams, ct: ExpCt, x: Seq<int>, coord: int, k1: int) -> int {
    fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), (ct.g1)(lidx(coord, k1, i))))
}

/// `F^leg_w = sum_k1 xi_(k1, leg) F^k1_w`. Rust: `f_leg` (`f_leg_scalars`, `g1_msm`).
pub open spec fn rc_fleg(p: SpecParams, ct: ExpCt, x: Seq<int>, xi: Seq<int>, coord: int, leg: int) -> int {
    fsum(p.k1, |k1: int| fmul(coef(xi, rust_cell(p, k1, leg)), rc_f(p, ct, x, coord, k1)))
}

/// `H^leg_w = sum_j x_j H^leg_j` (one coordinate). Rust: `h_w` in `read_ct2`.
pub open spec fn rc_h(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, coord: int, leg: int) -> int {
    fsum(p.n_vars + 1, |j: int| fmul(coef(x, j), (ct.g2)(ridx(sg, coord, leg_of_id(p, leg), j))))
}

/// `sum_leg e(F^leg_w, H^leg_w)` over both coordinates. Rust: the first pairs of `comb`.
pub open spec fn rc_main(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, xi: Seq<int>) -> int {
    fsum(n_legs(p), |leg: int| fadd(
        fmul(rc_fleg(p, ct, x, xi, 0, leg), rc_h(p, ct, sg, x, 0, leg)),
        fmul(rc_fleg(p, ct, x, xi, 1, leg), rc_h(p, ct, sg, x, 1, leg))))
}

/// `P_j = sum_{a < Delta} h_(j Delta + a) P^quo_a`. Rust: `p_key`, `p_oth` (`chunk`, `g1_msm`).
pub open spec fn rc_pq(p: SpecParams, ct: ExpCt, h: Seq<int>, jj: int) -> int {
    fsum(p.delta, |a: int| fmul(coef(h, jj * p.delta + a), (ct.g1)(G1Idx::QP(a))))
}

/// The quotient pairs of `comb`: `e(P^key_j, -xi_0 B^quo_(0,j)) + e(P^oth_j, sum_(c >= 1) -xi_c B^quo_(c,j))`.
pub open spec fn rc_quo(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, hk: Seq<int>, ho: Seq<int>) -> int {
    fsum(p.j, |jj: int| fadd(
        fmul(rc_pq(p, ct, hk, jj), fmul(fneg(coef(xi, 0)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, 0), jj)))),
        fmul(rc_pq(p, ct, ho, jj), fsum((n_cells(p) - 1) as nat, |c: int|
            fmul(fneg(coef(xi, c + 1)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, c + 1), jj)))))))
}

/// The number of remainder powers: `Delta' - ceil(Delta' / nu)`.
pub open spec fn n_rem(p: SpecParams) -> nat {
    (p.delta2 - ceil_div(p.delta2 as int, p.nu as int)) as nat
}

/// `P^rem_j = sum_{i < n_rem} R_(j Delta' + k_i) P^rem_(k_i)`, `k_i = rem_k(nu, i)`.
/// Rust: `p_rem` (`rem_chunk`, `g1_msm`).
pub open spec fn rc_pr(p: SpecParams, ct: ExpCt, r: Seq<int>, jj: int) -> int {
    fsum(n_rem(p), |i: int| fmul(coef(r, jj * p.delta2 + rem_k(p.nu as int, i)), (ct.g1)(G1Idx::RP(rem_k(p.nu as int, i)))))
}

/// The remainder pairs of `comb`: `e(P^rem_j, sum_c -xi_c B^rem_(c,j))`.
pub open spec fn rc_rem(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, r: Seq<int>) -> int {
    fsum(p.j2, |jj: int| fmul(rc_pr(p, ct, r, jj), fsum(n_cells(p), |c: int|
        fmul(fneg(coef(xi, c)), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, c), jj))))))
}

/// `Y_w = sum_i x_i Y_i`. Rust: `y_w`.
pub open spec fn rc_y(p: SpecParams, ct: ExpCt, x: Seq<int>) -> int {
    fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), (ct.g1)(G1Idx::GY(i))))
}

/// The number of cancellation bases: `3 (n - 1) + 5 (2n - 1)`.
pub open spec fn n_canc(p: SpecParams) -> nat {
    (3 * (p.n - 1) + 5 * (2 * p.n - 1)) as nat
}

/// Cancellation base `k` in Rust's order (`b_canc` in `read_ct2`):
/// the tie bases `B^0_(a,e)` at `a (n-1) + e`, then the cross bases at
/// `3 (n-1) + i (2n-1) + e` in Rust's `CROSS` order.
pub open spec fn rc_bc(p: SpecParams, ct: ExpCt, sg: bool, k: int) -> int {
    let n1 = (p.n - 1) as int;
    let n2 = (2 * p.n - 1) as int;
    if k < 3 * n1 {
        (ct.g2)(G2Idx::GM(sg, k / n1 + 1, k % n1))
    } else {
        (ct.g2)(G2Idx::GB(sg, rust_cross_to_lean((k - 3 * n1) / n2), (k - 3 * n1) % n2))
    }
}

/// The cancellation pair of `comb`: `e(Y_w, sum_k -bws_k b_canc_k)`.
pub open spec fn rc_canc(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, bws: Seq<int>) -> int {
    fmul(rc_y(p, ct, x), fsum(n_canc(p), |k: int| fmul(fneg(coef(bws, k)), rc_bc(p, ct, sg, k))))
}

/// `Lambda` of Rust's `comb`.
pub open spec fn rc_lambda(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, xi: Seq<int>,
    hk: Seq<int>, ho: Seq<int>, r: Seq<int>, bws: Seq<int>) -> int {
    fadd(fadd(fadd(rc_main(p, ct, sg, x, xi), rc_quo(p, ct, sg, xi, hk, ho)), rc_rem(p, ct, sg, xi, r)),
        rc_canc(p, ct, sg, x, bws))
}

/// `Psi` of Rust's `comb`: `sum_leg e(F^leg_w (coordinate 0), S^leg)`.
pub open spec fn rc_psi(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, xi: Seq<int>) -> int {
    fsum(n_legs(p), |leg: int| fmul(rc_fleg(p, ct, x, xi, 0, leg), (ct.g2)(G2Idx::SC(sg, leg_of_id(p, leg)))))
}

// ---------------------------------------------------------------------------
// The term lemmas. `lc = lambda_coeffs(p, dm, v, x)`, `xi = hxi(p, v, x)`.
// ---------------------------------------------------------------------------

/// `cm_sc` of `lambda_coeffs` is 0 (the `sc` vectors are 0).
proof fn lemma_cm_sc_zero(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool)
    requires lean_valid(p),
    ensures cm_sc(p, ct, sg, lambda_coeffs(p, dm, v, x)) == 0,
{
    lemma_grid_ok(p);
    lemma_q_pos();
    vstd::arithmetic::div_mod::lemma_small_mod(0, Q() as nat);
    let n1 = p.n_vars + 1;
    let k = lambda_coeffs(p, dm, v, x);
    let f = |cl: LCell| fsum(n1, |i: int|
        fmul(coef((k.sc)(cl), i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg)))));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] f(cl) % Q() == 0 by {
        let g = |i: int| fmul(coef((k.sc)(cl), i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))));
        assert forall|i: int| 0 <= i < n1 implies #[trigger] g(i) % Q() == 0 by {
            assert(coef((k.sc)(cl), i) == 0);
            crate::proofs::polys::lemma_mul_zero_mod(0, pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))));
        }
        lemma_fsum_zero(n1, g);
    }
    lemma_cs_zero(p, f);
}

/// The field step of the assembly: `M - 0 - Q - R - T - C - 0 = M + (-Q) + (-R) + (-(T + C))`.
proof fn lemma_comb_alg(mm: int, qq: int, rr: int, tt: int, cc: int)
    ensures
        fsub(fsub(fsub(fsub(fsub(fsub(mm, 0), qq), rr), tt), cc), 0)
            == fadd(fadd(fadd(mm, fneg(qq)), fneg(rr)), fneg(fadd(tt, cc))),
{
    let l = es(es(es(es(es(es(ev(mm), ev(0)), ev(qq)), ev(rr)), ev(tt)), ev(cc)), ev(0));
    let r = ea(ea(ea(ev(mm), en(ev(qq))), en(ev(rr))), en(ea(ev(tt), ev(cc))));
    reveal_with_fuel(fe, 8);
    reveal_with_fuel(ie, 8);
    lemma_fe_eq(l, r);
}

/// D18: Rust's factored `Comb` gives Lean's `Lambda` and `Psi`, for the
/// quotients of any solution of Eq. (4) (for example `witness_polys`), the
/// Rust weights `xi`, and the Rust cancellation scalars `b_w_scalars`.
pub proof fn theorem_rust_comb(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool,
    hk: Seq<int>, ho: Seq<int>, r: Seq<int>)
    requires
        lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
        valid_qap(p, dm, s), honest_quotient(p, dm, x, hk, ho, r),
    ensures
        rc_lambda(p, ct, sg, x, hxi(p, v, x), hk, ho, r, b_w_scalars(p, hxi(p, v, x), z_of(p, v, x)))
            == lambda(p, dm, v, ct, x, sg),
        rc_psi(p, ct, sg, x, hxi(p, v, x)) == psi(p, ct, v, x, sg),
{
    let t = (hk, ho, r);
    assert(honest_quotient(p, dm, x, t.0, t.1, t.2));
    let hq = honest_quot(p, dm, x);
    crate::proofs::lambda::lemma_honest_quot(p, dm, x);
    crate::proofs::quniq::lemma_quot_unique(p, dm, s, x, hk, ho, r, hq.0, hq.1, hq.2);
    let k = lambda_coeffs(p, dm, v, x);
    crate::proofs::comb_main::lemma_rc_main(p, dm, v, x, ct, sg);
    crate::proofs::comb_main::lemma_rc_psi(p, v, x, ct, sg);
    crate::proofs::comb_quo::lemma_rc_quo(p, dm, v, x, ct, sg, hk, ho);
    crate::proofs::comb_quo::lemma_rc_rem(p, dm, v, x, ct, sg, r);
    crate::proofs::comb_canc::lemma_rc_canc(p, dm, v, x, ct, sg);
    lemma_cm_sc_zero(p, dm, v, x, ct, sg);
    lemma_eval_comb_terms(p, ct, sg, k);
    lemma_q_pos();
    vstd::arithmetic::div_mod::lemma_small_mod(0, Q() as nat);
    assert(k.key == 0);
    assert((if sg { fmul(k.key, ct.gt) } else { 0 }) == 0);
    lemma_comb_alg(cm_main(p, ct, sg, k), cm_quo(p, ct, sg, k), cm_rem(p, ct, sg, k), cm_tie(p, ct, sg, k), cm_cross(p, ct, sg, k));
}

} // verus!
