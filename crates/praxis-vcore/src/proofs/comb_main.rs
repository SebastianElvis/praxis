//! The main term and `Psi` of Rust's factored `Comb` equal Lean's.
//! Rust sums the witness into `F^leg_w` and `H^leg_w` first; Lean sums over
//! the cells and the entries of the honest stack. Bilinearity gives the same value.
//! Paper: Figure 10 (`Comb`). Lean: Praxis/Dec.lean (`evalComb`, `psi`).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::canc::*;
use crate::proofs::cells::*;
use crate::proofs::comb::*;
use crate::proofs::field::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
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
// Field identities.
// ---------------------------------------------------------------------------

/// `x (y s) = s (x y)`.
proof fn lemma_r3(x: int, y: int, s: int)
    ensures fmul(x, fmul(y, s)) == fmul(s, fmul(x, y)),
{
    let lt = em(ev(x), em(ev(y), ev(s)));
    let rt = em(ev(s), em(ev(x), ev(y)));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert(x * (y * s) == s * (x * y)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// `(w (xi xj)) (a0 b0 + a1 b1) = w ((xi a0)(xj b0) + (xi a1)(xj b1))`.
proof fn lemma_r_main(w: int, xi: int, xj: int, a0: int, b0: int, a1: int, b1: int)
    ensures
        fmul(fmul(w, fmul(xi, xj)), fadd(fmul(a0, b0), fmul(a1, b1)))
            == fmul(w, fadd(fmul(fmul(xi, a0), fmul(xj, b0)), fmul(fmul(xi, a1), fmul(xj, b1)))),
{
    let lt = em(em(ev(w), em(ev(xi), ev(xj))), ea(em(ev(a0), ev(b0)), em(ev(a1), ev(b1))));
    let rt = em(ev(w), ea(em(em(ev(xi), ev(a0)), em(ev(xj), ev(b0))), em(em(ev(xi), ev(a1)), em(ev(xj), ev(b1)))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    let u = xi * xj;
    assert((xi * a0) * (xj * b0) == u * (a0 * b0)) by (nonlinear_arith) requires u == xi * xj;
    assert((xi * a1) * (xj * b1) == u * (a1 * b1)) by (nonlinear_arith) requires u == xi * xj;
    let s = a0 * b0 + a1 * b1;
    assert((w * u) * s == w * (u * (a0 * b0) + u * (a1 * b1))) by (nonlinear_arith) requires s == a0 * b0 + a1 * b1;
    lemma_fe_eq(lt, rt);
}

/// `x (f0 h0 + f1 h1) = h0 (x f0) + h1 (x f1)`.
proof fn lemma_r_leg(x: int, f0: int, h0: int, f1: int, h1: int)
    ensures fmul(x, fadd(fmul(f0, h0), fmul(f1, h1))) == fadd(fmul(h0, fmul(x, f0)), fmul(h1, fmul(x, f1))),
{
    let lt = em(ev(x), ea(em(ev(f0), ev(h0)), em(ev(f1), ev(h1))));
    let rt = ea(em(ev(h0), em(ev(x), ev(f0))), em(ev(h1), em(ev(x), ev(f1))));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    assert(x * (f0 * h0 + f1 * h1) == h0 * (x * f0) + h1 * (x * f1)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

// ---------------------------------------------------------------------------
// A cell sum as a sum over legs and `k1`, in Rust's cell order.
// ---------------------------------------------------------------------------

/// If `tc(c) = wt(rust id of c) t(k1, leg id)` on the cells, then the cell sum
/// is `sum_leg sum_k1 wt(rust_cell(k1, leg)) t(k1, leg)`.
pub proof fn lemma_cells_legs(p: SpecParams, wt: spec_fn(int) -> int, t: spec_fn(int, int) -> int, tc: spec_fn(LCell) -> int)
    requires
        p.k1 > 0, p.k2 > 0,
        forall|cl: LCell| cell_wf(p, cl) ==> #[trigger] tc(cl) % Q() == fmul(wt(rust_cell_of(p, cl)), t(cl.k1, leg_id(p, cl.leg))) % Q(),
    ensures cell_sum(p, tc) == fsum(n_legs(p), |l: int| fsum(p.k1, |a: int| fmul(wt(rust_cell(p, a, l)), t(a, l)))),
{
    let k1 = p.k1 as int;
    let g = |c: int| fmul(wt(c), t(rust_split_k1(p, c), rust_split_leg(p, c)));
    lemma_rust_sum(p, g);
    let gc = |cl: LCell| g(rust_cell_of(p, cl));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] gc(cl) % Q() == tc(cl) % Q() by {
        let li = leg_id(p, cl.leg);
        lemma_fundamental_div_mod_converse(li * k1 + cl.k1, k1, li, cl.k1);
    }
    lemma_cs_mod(p, gc, tc);
    lemma_chunks_swapped(p.k1, n_legs(p), g);
    let r1 = |l: int| fsum(p.k1, |a: int| g(a + p.k1 * l));
    let r2 = |l: int| fsum(p.k1, |a: int| fmul(wt(rust_cell(p, a, l)), t(a, l)));
    assert forall|l: int| 0 <= l < n_legs(p) implies #[trigger] r1(l) == r2(l) by {
        assert forall|a: int| 0 <= a < p.k1 implies #[trigger] g(a + p.k1 * l) == fmul(wt(rust_cell(p, a, l)), t(a, l)) by {
            assert(a + k1 * l == l * k1 + a) by (nonlinear_arith);
            lemma_fundamental_div_mod_converse(a + k1 * l, k1, l, a);
        }
        lemma_fsum_ext(p.k1, |a: int| g(a + p.k1 * l), |a: int| fmul(wt(rust_cell(p, a, l)), t(a, l)));
    }
    lemma_fsum_ext(n_legs(p), r1, r2);
}

/// The weight of a cell is the entry of `hxi` at its Rust id.
proof fn lemma_hxi_cell(p: SpecParams, v: Forms, x: Seq<int>, cl: LCell)
    requires p.k1 > 0, p.k2 > 0, cell_wf(p, cl),
    ensures coef(hxi(p, v, x), rust_cell_of(p, cl)) == weight(p, v, x, cl),
{
    lemma_rust_cell_bij(p);
    crate::math::bridge::lemma_rust_xi_weight(p, z_of(p, v, x), rust_cell_of(p, cl));
}

// ---------------------------------------------------------------------------
// The main term.
// ---------------------------------------------------------------------------

/// The term of one cell in `cm_main`.
pub open spec fn main_cell(p: SpecParams, ct: ExpCt, sg: bool, w: Stack, cl: LCell) -> int {
    let n1 = p.n_vars + 1;
    fsum(n1, |i: int| fsum(n1, |j: int|
        fmul(w(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))))))
}

/// The Rust pairing of the main term at `(k1, leg)`, both coordinates.
pub open spec fn main_t(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, a: int, l: int) -> int {
    fadd(fmul(rc_f(p, ct, x, 0, a), rc_h(p, ct, sg, x, 0, l)), fmul(rc_f(p, ct, x, 1, a), rc_h(p, ct, sg, x, 1, l)))
}

/// One cell of the honest stack: `xi_c (F0 H0 + F1 H1)`.
proof fn lemma_main_cell(p: SpecParams, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool, cl: LCell)
    requires p.k2 > 0, cell_wf(p, cl),
    ensures main_cell(p, ct, sg, honest_stack(p, v, x), cl)
        == fmul(weight(p, v, x, cl), main_t(p, ct, sg, x, cl.k1, leg_id(p, cl.leg))),
{
    let n1 = p.n_vars + 1;
    let wc = weight(p, v, x, cl);
    let w = honest_stack(p, v, x);
    lemma_leg_id_bij(p);
    assert(leg_of_id(p, leg_id(p, cl.leg)) == cl.leg);
    let f0 = |i: int| fmul(coef(x, i), (ct.g1)(lidx(0, cl.k1, i)));
    let f1 = |i: int| fmul(coef(x, i), (ct.g1)(lidx(1, cl.k1, i)));
    let g0 = |j: int| fmul(coef(x, j), (ct.g2)(ridx(sg, 0, cl.leg, j)));
    let g1 = |j: int| fmul(coef(x, j), (ct.g2)(ridx(sg, 1, cl.leg, j)));
    let term = |i: int, j: int| fmul(w(cl)(i, j), fadd(
        pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
        pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))));
    let a0 = |i: int, j: int| fmul(f0(i), g0(j));
    let a1 = |i: int, j: int| fmul(f1(i), g1(j));
    let inner = |i: int, j: int| fadd(a0(i, j), a1(i, j));
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n1 implies #[trigger] term(i, j) % Q() == (wc * inner(i, j)) % Q() by {
        lemma_r_main(wc, coef(x, i), coef(x, j),
            (ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j)),
            (ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)));
        lemma_eqm_mod(wc * inner(i, j));
        let tv = fmul(w(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))));
        lemma_eqm_mod(w(cl)(i, j) * fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))));
    }
    lemma_fsum2_scale(n1, n1, wc, inner, term);
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n1 implies #[trigger] inner(i, j) % Q() == (a0(i, j) + a1(i, j)) % Q() by {
        lemma_eqm_mod(a0(i, j) + a1(i, j));
    }
    lemma_fsum2_add(n1, n1, a0, a1, inner);
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n1 implies #[trigger] a0(i, j) % Q() == (f0(i) * g0(j)) % Q() by {
        lemma_eqm_mod(f0(i) * g0(j));
    }
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n1 implies #[trigger] a1(i, j) % Q() == (f1(i) * g1(j)) % Q() by {
        lemma_eqm_mod(f1(i) * g1(j));
    }
    lemma_fsum_prod(n1, n1, f0, g0, a0);
    lemma_fsum_prod(n1, n1, f1, g1, a1);
    assert(f0 =~= (|i: int| fmul(coef(x, i), (ct.g1)(lidx(0, cl.k1, i)))));
    let l = leg_id(p, cl.leg);
    assert(g0 =~= (|j: int| fmul(coef(x, j), (ct.g2)(ridx(sg, 0, leg_of_id(p, l), j)))));
    assert(g1 =~= (|j: int| fmul(coef(x, j), (ct.g2)(ridx(sg, 1, leg_of_id(p, l), j)))));
    assert(fsum(n1, g0) == rc_h(p, ct, sg, x, 0, l));
    assert(fsum(n1, g1) == rc_h(p, ct, sg, x, 1, l));
    assert(fsum(n1, f0) == rc_f(p, ct, x, 0, cl.k1));
    assert(fsum(n1, f1) == rc_f(p, ct, x, 1, cl.k1));
    let tt = |i: int| fsum(n1, |j: int| term(i, j));
    let tm = |i: int| fsum(n1, |j: int| fmul(w(cl)(i, j), fadd(
        pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
        pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j))))));
    assert forall|i: int| #[trigger] tt(i) == tm(i) by {
        assert((|j: int| term(i, j)) =~= (|j: int| fmul(w(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))))));
    }
    assert(tt =~= tm);
}

/// The sum over `k1` of one leg of the main term.
proof fn lemma_main_leg(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, xi: Seq<int>, l: int)
    ensures
        fsum(p.k1, |a: int| fmul(coef(xi, rust_cell(p, a, l)), main_t(p, ct, sg, x, a, l)))
            == fadd(fmul(rc_fleg(p, ct, x, xi, 0, l), rc_h(p, ct, sg, x, 0, l)),
                fmul(rc_fleg(p, ct, x, xi, 1, l), rc_h(p, ct, sg, x, 1, l))),
{
    let h0 = rc_h(p, ct, sg, x, 0, l);
    let h1 = rc_h(p, ct, sg, x, 1, l);
    let u0 = |a: int| fmul(coef(xi, rust_cell(p, a, l)), rc_f(p, ct, x, 0, a));
    let u1 = |a: int| fmul(coef(xi, rust_cell(p, a, l)), rc_f(p, ct, x, 1, a));
    let s0 = |a: int| fmul(h0, u0(a));
    let s1 = |a: int| fmul(h1, u1(a));
    let h = |a: int| fmul(coef(xi, rust_cell(p, a, l)), main_t(p, ct, sg, x, a, l));
    assert forall|a: int| 0 <= a < p.k1 implies #[trigger] h(a) % Q() == (s0(a) + s1(a)) % Q() by {
        lemma_r_leg(coef(xi, rust_cell(p, a, l)), rc_f(p, ct, x, 0, a), h0, rc_f(p, ct, x, 1, a), h1);
        lemma_eqm_mod(s0(a) + s1(a));
        lemma_eqm_mod(coef(xi, rust_cell(p, a, l)) * main_t(p, ct, sg, x, a, l));
    }
    lemma_fsum_add(p.k1, s0, s1, h);
    assert forall|a: int| 0 <= a < p.k1 implies #[trigger] s0(a) % Q() == (h0 * u0(a)) % Q() by {
        lemma_eqm_mod(h0 * u0(a));
    }
    assert forall|a: int| 0 <= a < p.k1 implies #[trigger] s1(a) % Q() == (h1 * u1(a)) % Q() by {
        lemma_eqm_mod(h1 * u1(a));
    }
    lemma_fsum_scale(p.k1, h0, u0, s0);
    lemma_fsum_scale(p.k1, h1, u1, s1);
    assert(u0 =~= (|k1: int| fmul(coef(xi, rust_cell(p, k1, l)), rc_f(p, ct, x, 0, k1))));
    assert(u1 =~= (|k1: int| fmul(coef(xi, rust_cell(p, k1, l)), rc_f(p, ct, x, 1, k1))));
    crate::math::ext_spec::lemma_fmul_comm(h0, rc_fleg(p, ct, x, xi, 0, l));
    crate::math::ext_spec::lemma_fmul_comm(h1, rc_fleg(p, ct, x, xi, 1, l));
}

/// The main term: `rc_main == cm_main`.
pub proof fn lemma_rc_main(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
    ensures rc_main(p, ct, sg, x, hxi(p, v, x)) == cm_main(p, ct, sg, lambda_coeffs(p, dm, v, x)),
{
    let xi = hxi(p, v, x);
    let k = lambda_coeffs(p, dm, v, x);
    let w = honest_stack(p, v, x);
    assert(k.w == w);
    let tc = |cl: LCell| main_cell(p, ct, sg, w, cl);
    let wt = |c: int| coef(xi, c);
    let t = |a: int, l: int| main_t(p, ct, sg, x, a, l);
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] tc(cl) % Q() == fmul(wt(rust_cell_of(p, cl)), t(cl.k1, leg_id(p, cl.leg))) % Q() by {
        lemma_main_cell(p, v, x, ct, sg, cl);
        lemma_hxi_cell(p, v, x, cl);
    }
    lemma_cells_legs(p, wt, t, tc);
    let r1 = |l: int| fsum(p.k1, |a: int| fmul(wt(rust_cell(p, a, l)), t(a, l)));
    let r2 = |l: int| fadd(fmul(rc_fleg(p, ct, x, xi, 0, l), rc_h(p, ct, sg, x, 0, l)),
        fmul(rc_fleg(p, ct, x, xi, 1, l), rc_h(p, ct, sg, x, 1, l)));
    assert forall|l: int| 0 <= l < n_legs(p) implies #[trigger] r1(l) == r2(l) by {
        lemma_main_leg(p, ct, sg, x, xi, l);
        assert((|a: int| fmul(wt(rust_cell(p, a, l)), t(a, l)))
            =~= (|a: int| fmul(coef(xi, rust_cell(p, a, l)), main_t(p, ct, sg, x, a, l))));
    }
    lemma_fsum_ext(n_legs(p), r1, r2);
    assert(r2 =~= (|leg: int| fadd(
        fmul(rc_fleg(p, ct, x, xi, 0, leg), rc_h(p, ct, sg, x, 0, leg)),
        fmul(rc_fleg(p, ct, x, xi, 1, leg), rc_h(p, ct, sg, x, 1, leg)))));
    let n1 = p.n_vars + 1;
    let cm = |cl: LCell| fsum(n1, |i: int| fsum(n1, |j: int|
        fmul((k.w)(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))))));
    assert(cm =~= tc);
}

// ---------------------------------------------------------------------------
// `Psi`.
// ---------------------------------------------------------------------------

/// The term of one cell in `psi`, without the weight.
pub open spec fn psi_cell(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, cl: LCell) -> int {
    fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg)))))
}

/// The Rust pairing of `Psi` at `(k1, leg)`.
pub open spec fn psi_t(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, a: int, l: int) -> int {
    fmul(rc_f(p, ct, x, 0, a), (ct.g2)(G2Idx::SC(sg, leg_of_id(p, l))))
}

/// One cell of `Psi`: `sum_i x_i e(F^k1_i, S^leg) = e(F^k1_w, S^leg)`.
proof fn lemma_psi_cell(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, cl: LCell)
    requires p.k2 > 0, cell_wf(p, cl),
    ensures psi_cell(p, ct, sg, x, cl) == psi_t(p, ct, sg, x, cl.k1, leg_id(p, cl.leg)),
{
    lemma_leg_id_bij(p);
    assert(leg_of_id(p, leg_id(p, cl.leg)) == cl.leg);
    let s = (ct.g2)(G2Idx::SC(sg, cl.leg));
    let f0 = |i: int| fmul(coef(x, i), (ct.g1)(lidx(0, cl.k1, i)));
    let h = |i: int| fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), s));
    assert forall|i: int| 0 <= i < p.n_vars + 1 implies #[trigger] h(i) % Q() == (s * f0(i)) % Q() by {
        lemma_r3(coef(x, i), (ct.g1)(G1Idx::L1(cl.k1, i)), s);
        lemma_eqm_mod(s * f0(i));
        lemma_eqm_mod(coef(x, i) * pair((ct.g1)(G1Idx::L1(cl.k1, i)), s));
    }
    lemma_fsum_scale(p.n_vars + 1, s, f0, h);
    assert(f0 =~= (|i: int| fmul(coef(x, i), (ct.g1)(lidx(0, cl.k1, i)))));
    assert(h =~= (|i: int| fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))))));
    crate::math::ext_spec::lemma_fmul_comm(s, rc_f(p, ct, x, 0, cl.k1));
}

/// The sum over `k1` of one leg of `Psi`.
proof fn lemma_psi_leg(p: SpecParams, ct: ExpCt, sg: bool, x: Seq<int>, xi: Seq<int>, l: int)
    ensures
        fsum(p.k1, |a: int| fmul(coef(xi, rust_cell(p, a, l)), psi_t(p, ct, sg, x, a, l)))
            == fmul(rc_fleg(p, ct, x, xi, 0, l), (ct.g2)(G2Idx::SC(sg, leg_of_id(p, l)))),
{
    let s = (ct.g2)(G2Idx::SC(sg, leg_of_id(p, l)));
    let u0 = |a: int| fmul(coef(xi, rust_cell(p, a, l)), rc_f(p, ct, x, 0, a));
    let h = |a: int| fmul(coef(xi, rust_cell(p, a, l)), psi_t(p, ct, sg, x, a, l));
    assert forall|a: int| 0 <= a < p.k1 implies #[trigger] h(a) % Q() == (s * u0(a)) % Q() by {
        lemma_r3(coef(xi, rust_cell(p, a, l)), rc_f(p, ct, x, 0, a), s);
        lemma_eqm_mod(s * u0(a));
        lemma_eqm_mod(coef(xi, rust_cell(p, a, l)) * psi_t(p, ct, sg, x, a, l));
    }
    lemma_fsum_scale(p.k1, s, u0, h);
    assert(u0 =~= (|k1: int| fmul(coef(xi, rust_cell(p, k1, l)), rc_f(p, ct, x, 0, k1))));
    crate::math::ext_spec::lemma_fmul_comm(s, rc_fleg(p, ct, x, xi, 0, l));
}

/// `Psi`: `rc_psi == psi`.
pub proof fn lemma_rc_psi(p: SpecParams, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
    ensures rc_psi(p, ct, sg, x, hxi(p, v, x)) == psi(p, ct, v, x, sg),
{
    let xi = hxi(p, v, x);
    let tc = |cl: LCell| fmul(weight(p, v, x, cl), psi_cell(p, ct, sg, x, cl));
    let wt = |c: int| coef(xi, c);
    let t = |a: int, l: int| psi_t(p, ct, sg, x, a, l);
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] tc(cl) % Q() == fmul(wt(rust_cell_of(p, cl)), t(cl.k1, leg_id(p, cl.leg))) % Q() by {
        lemma_psi_cell(p, ct, sg, x, cl);
        lemma_hxi_cell(p, v, x, cl);
    }
    lemma_cells_legs(p, wt, t, tc);
    let r1 = |l: int| fsum(p.k1, |a: int| fmul(wt(rust_cell(p, a, l)), t(a, l)));
    let r2 = |l: int| fmul(rc_fleg(p, ct, x, xi, 0, l), (ct.g2)(G2Idx::SC(sg, leg_of_id(p, l))));
    assert forall|l: int| 0 <= l < n_legs(p) implies #[trigger] r1(l) == r2(l) by {
        lemma_psi_leg(p, ct, sg, x, xi, l);
        assert((|a: int| fmul(wt(rust_cell(p, a, l)), t(a, l)))
            =~= (|a: int| fmul(coef(xi, rust_cell(p, a, l)), psi_t(p, ct, sg, x, a, l))));
    }
    lemma_fsum_ext(n_legs(p), r1, r2);
    let ps = |cl: LCell| fmul(weight(p, v, x, cl), fsum(p.n_vars + 1, |i: int|
        fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))))));
    assert(ps =~= tc);
}

} // verus!
