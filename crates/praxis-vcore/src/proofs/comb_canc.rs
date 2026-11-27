//! The cancellation pair of Rust's `comb`: `e(Y_w, sum_k -bws_k b_canc_k)`
//! equals minus the tie and cross terms of Lean's `evalComb` of `lambdaCoeffs`.
//! Rust pairs the scalars `b_w_scalars` once with `Y_w = sum_i x_i Y_i`
//! (alignment item D18). Paper: Figure 10 (`Comb`).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::canc::*;
use crate::proofs::comb::*;
use crate::proofs::field::*;
use crate::proofs::sums::*;
#[cfg(verus_keep_ghost)]
use crate::proofs::ties::forms_ok;
use crate::spec::alg::*;
use crate::spec::cancel::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
use crate::spec::forms::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The tie block `s`: `sum_e x^0_(s+1)[e] B^0_(s+1, e)`.
pub open spec fn tb(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, z: Seq<int>, s: int) -> int {
    fsum((p.n - 1) as nat, |e: int| fmul(x0(p, xi, z, s + 1)[e], (ct.g2)(G2Idx::GM(sg, s + 1, e))))
}

/// The cross block of Lean index `g`: `sum_e x_cross(g)[e] B^g_e`.
pub open spec fn cb(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, z: Seq<int>, g: int) -> int {
    fsum((2 * p.n - 1) as nat, |e: int| fmul(coef(x_cross(p, xi, z, lean_cross_to_rust(g)), e), (ct.g2)(G2Idx::GB(sg, g, e))))
}

/// A rank-one sum: `sum_i (x_i a)(gy_i b) = (a b) sum_i x_i gy_i`.
proof fn lemma_rank1_sum(n1: nat, x: Seq<int>, gy: spec_fn(int) -> int, a: int, b: int, t: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n1 ==> #[trigger] t(i) == fmul(coef(x, i), a),
    ensures
        fsum(n1, |i: int| fmul(t(i), fmul(gy(i), b))) == fmul(fmul(a, b), fsum(n1, |i: int| fmul(coef(x, i), gy(i)))),
{
    let c = fmul(a, b);
    let f = |i: int| fmul(coef(x, i), gy(i));
    let h = |i: int| fmul(t(i), fmul(gy(i), b));
    assert forall|i: int| 0 <= i < n1 implies #[trigger] h(i) % Q() == (c * f(i)) % Q() by {
        let xi = coef(x, i);
        let g = gy(i);
        let lt = em(em(ev(xi), ev(a)), em(ev(g), ev(b)));
        let rt = em(em(ev(a), ev(b)), em(ev(xi), ev(g)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((xi * a) * (g * b) == (a * b) * (xi * g)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_ops(t(i), fmul(g, b));
        lemma_canon_mod(h(i));
    }
    lemma_fsum_scale(n1, c, f, h);
}

/// `sum_j (c_j y) = y sum_j c_j`, for `h(j) = fmul(c_j, y)`.
proof fn lemma_scale_right(n: nat, y: int, f: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|j: int| 0 <= j < n ==> #[trigger] h(j) == fmul(f(j), y),
    ensures fsum(n, h) == fmul(y, fsum(n, f)),
{
    assert forall|j: int| 0 <= j < n implies #[trigger] h(j) % Q() == (y * f(j)) % Q() by {
        assert(f(j) * y == y * f(j)) by (nonlinear_arith);
        lemma_eqm_mod(y * f(j));
    }
    lemma_fsum_scale(n, y, f, h);
}

/// The tie term of `evalComb` is `Y_w` times the tie blocks.
proof fn lemma_cm_tie(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
    ensures ({
        let xi = hxi(p, v, x);
        let z = z_of(p, v, x);
        cm_tie(p, ct, sg, lambda_coeffs(p, dm, v, x)) == fmul(rc_y(p, ct, x), fsum(3, |s: int| tb(p, ct, sg, xi, z, s)))
    }),
{
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    let k = lambda_coeffs(p, dm, v, x);
    let w = honest_stack(p, v, x);
    let n1 = p.n_vars + 1;
    let ne = (p.n - 1) as nat;
    let y = rc_y(p, ct, x);
    let gy = |i: int| (ct.g1)(G1Idx::GY(i));
    assert((|i: int| fmul(coef(x, i), gy(i))) =~= (|i: int| fmul(coef(x, i), (ct.g1)(G1Idx::GY(i)))));
    let mid = |s: int| fsum((p.n - 1) as nat, |e: int| fsum(p.n_vars + 1, |i: int|
        fmul((k.q)(s + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s + 1, e))))));
    assert forall|s: int| 0 <= s < 3 implies #[trigger] mid(s) == fmul(y, tb(p, ct, sg, xi, z, s)) by {
        let f = |e: int| fmul(x0(p, xi, z, s + 1)[e], (ct.g2)(G2Idx::GM(sg, s + 1, e)));
        let h = |e: int| fsum(p.n_vars + 1, |i: int|
            fmul((k.q)(s + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s + 1, e)))));
        assert forall|e: int| 0 <= e < ne implies #[trigger] h(e) == fmul(f(e), y) by {
            let a = x0(p, xi, z, s + 1)[e];
            let b = (ct.g2)(G2Idx::GM(sg, s + 1, e));
            let t = |i: int| (k.q)(s + 1)(e, i);
            assert forall|i: int| 0 <= i < n1 implies #[trigger] t(i) == fmul(coef(x, i), a) by {
                lemma_x0_tie_quot(p, v, x, s + 1, e, i);
                assert(t(i) == tie_quot(p, v, w, s + 1)(e, i));
            }
            lemma_rank1_sum(n1, x, gy, a, b, t);
            assert((|i: int| fmul(t(i), fmul(gy(i), b))) =~= (|i: int|
                fmul((k.q)(s + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s + 1, e))))));
            crate::math::ntt_spec::lemma_fmul_comm(fmul(a, b), y);
        }
        lemma_scale_right(ne, y, f, h);
        assert(f =~= (|e: int| fmul(x0(p, xi, z, s + 1)[e], (ct.g2)(G2Idx::GM(sg, s + 1, e)))));
    }
    let tt = |s: int| tb(p, ct, sg, xi, z, s);
    assert forall|s: int| 0 <= s < 3 implies #[trigger] mid(s) % Q() == (y * tt(s)) % Q() by {
        lemma_eqm_mod(y * tt(s));
    }
    lemma_fsum_scale(3, y, tt, mid);
}

/// The cross term of `evalComb` is `Y_w` times the cross blocks.
proof fn lemma_cm_cross(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
    ensures ({
        let xi = hxi(p, v, x);
        let z = z_of(p, v, x);
        cm_cross(p, ct, sg, lambda_coeffs(p, dm, v, x)) == fmul(rc_y(p, ct, x), fsum(5, |g: int| cb(p, ct, sg, xi, z, g)))
    }),
{
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    let k = lambda_coeffs(p, dm, v, x);
    let w = honest_stack(p, v, x);
    let n1 = p.n_vars + 1;
    let ne = (2 * p.n - 1) as nat;
    let y = rc_y(p, ct, x);
    let gy = |i: int| (ct.g1)(G1Idx::GY(i));
    assert((|i: int| fmul(coef(x, i), gy(i))) =~= (|i: int| fmul(coef(x, i), (ct.g1)(G1Idx::GY(i)))));
    let mid = |g: int| fsum((2 * p.n - 1) as nat, |e: int| fsum(p.n_vars + 1, |i: int|
        fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e))))));
    assert forall|g: int| 0 <= g < 5 implies #[trigger] mid(g) == fmul(y, cb(p, ct, sg, xi, z, g)) by {
        let f = |e: int| fmul(coef(x_cross(p, xi, z, lean_cross_to_rust(g)), e), (ct.g2)(G2Idx::GB(sg, g, e)));
        let h = |e: int| fsum(p.n_vars + 1, |i: int|
            fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e)))));
        assert forall|e: int| 0 <= e < ne implies #[trigger] h(e) == fmul(f(e), y) by {
            let a = coef(x_cross(p, xi, z, lean_cross_to_rust(g)), e);
            let b = (ct.g2)(G2Idx::GB(sg, g, e));
            let t = |i: int| (k.x)(g)(e, i);
            assert forall|i: int| 0 <= i < n1 implies #[trigger] t(i) == fmul(coef(x, i), a) by {
                lemma_cross_poly_rust(p, v, x, g, e, i);
                assert(t(i) == cross_poly(p, v, w, g)(e, i));
            }
            lemma_rank1_sum(n1, x, gy, a, b, t);
            assert((|i: int| fmul(t(i), fmul(gy(i), b))) =~= (|i: int|
                fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e))))));
            crate::math::ntt_spec::lemma_fmul_comm(fmul(a, b), y);
        }
        lemma_scale_right(ne, y, f, h);
        assert(f =~= (|e: int| fmul(coef(x_cross(p, xi, z, lean_cross_to_rust(g)), e), (ct.g2)(G2Idx::GB(sg, g, e)))));
    }
    let cc = |g: int| cb(p, ct, sg, xi, z, g);
    assert forall|g: int| 0 <= g < 5 implies #[trigger] mid(g) % Q() == (y * cc(g)) % Q() by {
        lemma_eqm_mod(y * cc(g));
    }
    lemma_fsum_scale(5, y, cc, mid);
}

/// The entries of `b_w_scalars` by block.
proof fn lemma_bws_index(p: SpecParams, xi: Seq<int>, z: Seq<int>)
    requires
        p.n >= 2,
        forall|i: int| 0 <= i < 5 ==> (#[trigger] x_cross(p, xi, z, i)).len() == 2 * p.n - 1,
    ensures ({
        let bws = b_w_scalars(p, xi, z);
        let n1 = p.n - 1;
        let n2 = 2 * p.n - 1;
        &&& forall|s: int, a: int| 0 <= s < 3 && 0 <= a < n1 ==> #[trigger] coef(bws, a + n1 * s) == x0(p, xi, z, s + 1)[a]
        &&& forall|i: int, a: int| 0 <= i < 5 && 0 <= a < n2 ==>
            #[trigger] coef(bws, 3 * n1 + (a + n2 * i)) == coef(x_cross(p, xi, z, i), a)
    }),
{
    let n1 = p.n - 1;
    let n2 = 2 * p.n - 1;
    let a1 = x0(p, xi, z, 1);
    let a2 = x0(p, xi, z, 2);
    let a3 = x0(p, xi, z, 3);
    let c0 = x_cross(p, xi, z, 0);
    let c1 = x_cross(p, xi, z, 1);
    let c2 = x_cross(p, xi, z, 2);
    let c3 = x_cross(p, xi, z, 3);
    let c4 = x_cross(p, xi, z, 4);
    let bws = b_w_scalars(p, xi, z);
    assert(a1.len() == n1 && a2.len() == n1 && a3.len() == n1);
    assert(c0.len() == n2 && c1.len() == n2 && c2.len() == n2 && c3.len() == n2 && c4.len() == n2);
    let t = a1 + a2 + a3;
    let u = c0 + c1 + c2 + c3 + c4;
    assert(bws =~= t + u);
    assert forall|s: int, a: int| 0 <= s < 3 && 0 <= a < n1 implies #[trigger] coef(bws, a + n1 * s) == x0(p, xi, z, s + 1)[a] by {
        if s == 0 {
        } else if s == 1 {
            assert(a + n1 * s == n1 + a);
        } else {
            assert(a + n1 * s == 2 * n1 + a);
        }
    }
    assert forall|i: int, a: int| 0 <= i < 5 && 0 <= a < n2 implies
        #[trigger] coef(bws, 3 * n1 + (a + n2 * i)) == coef(x_cross(p, xi, z, i), a) by {
        assert(bws[3 * n1 + (a + n2 * i)] == u[a + n2 * i]);
        if i == 0 {
        } else if i == 1 {
            assert(a + n2 * i == n2 + a);
        } else if i == 2 {
            assert(a + n2 * i == 2 * n2 + a);
        } else if i == 3 {
            assert(a + n2 * i == 3 * n2 + a);
        } else {
            assert(a + n2 * i == 4 * n2 + a);
        }
    }
}

/// `fmul(-a, b) == -(fmul(a, b))` mod q.
proof fn lemma_neg_mul(a: int, b: int)
    ensures fmul(fneg(a), b) % Q() == (-fmul(a, b)) % Q(),
{
    let lt = em(en(ev(a)), ev(b));
    let rt = en(em(ev(a), ev(b)));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert((-a) * b == -(a * b)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
    lemma_canon_ops(fneg(a), b);
    lemma_canon_mod(fmul(fneg(a), b));
}

/// The tie part of the sum of `rc_canc`: minus the tie blocks.
proof fn lemma_canc_ties(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, z: Seq<int>)
    requires
        p.n >= 2,
        forall|i: int| 0 <= i < 5 ==> (#[trigger] x_cross(p, xi, z, i)).len() == 2 * p.n - 1,
    ensures
        fsum((3 * (p.n - 1)) as nat, |k: int| fmul(fneg(coef(b_w_scalars(p, xi, z), k)), rc_bc(p, ct, sg, k)))
            == fneg(fsum(3, |s: int| tb(p, ct, sg, xi, z, s))),
{
    lemma_q_pos();
    lemma_bws_index(p, xi, z);
    let bws = b_w_scalars(p, xi, z);
    let n1 = (p.n - 1) as nat;
    let ff = |k: int| fmul(fneg(coef(bws, k)), rc_bc(p, ct, sg, k));
    lemma_chunks_swapped(n1, 3, ff);
    assert(n1 * 3 == 3 * n1) by (nonlinear_arith);
    let tt = |s: int| tb(p, ct, sg, xi, z, s);
    let tblk = |j: int| fsum(n1, |a: int| ff(a + n1 * j));
    assert forall|j: int| 0 <= j < 3 implies #[trigger] tblk(j) == fneg(tt(j)) by {
        let f = |e: int| fmul(x0(p, xi, z, j + 1)[e], (ct.g2)(G2Idx::GM(sg, j + 1, e)));
        let h = |a: int| ff(a + n1 * j);
        assert forall|a: int| 0 <= a < n1 implies #[trigger] h(a) % Q() == (-f(a)) % Q() by {
            let k = a + n1 * j;
            assert(0 <= n1 * j <= 2 * n1) by (nonlinear_arith) requires 0 <= j < 3;
            assert(n1 * j == j * n1) by (nonlinear_arith);
            lemma_fundamental_div_mod_converse(k, n1 as int, j, a);
            assert(rc_bc(p, ct, sg, k) == (ct.g2)(G2Idx::GM(sg, j + 1, a)));
            assert(coef(bws, k) == x0(p, xi, z, j + 1)[a]);
            lemma_neg_mul(x0(p, xi, z, j + 1)[a], (ct.g2)(G2Idx::GM(sg, j + 1, a)));
        }
        lemma_fsum_neg(n1, f, h);
        assert(f =~= (|e: int| fmul(x0(p, xi, z, j + 1)[e], (ct.g2)(G2Idx::GM(sg, j + 1, e)))));
        assert(h =~= (|a: int| ff(a + n1 * j)));
    }
    let tneg = |j: int| fneg(tt(j));
    lemma_fsum_ext(3, tblk, tneg);
    assert forall|j: int| 0 <= j < 3 implies #[trigger] tneg(j) % Q() == (-tt(j)) % Q() by {
        lemma_eqm_mod(-tt(j));
    }
    lemma_fsum_neg(3, tt, tneg);
    assert(tblk =~~= (|j: int| fsum(n1, |a: int| ff(a + n1 * j))));
    assert(tt =~= (|s: int| tb(p, ct, sg, xi, z, s)));
}

/// The cross part of the sum of `rc_canc`, in Rust order: minus the cross
/// blocks `cb(rust_cross_to_lean(j))`.
proof fn lemma_canc_cross(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, z: Seq<int>)
    requires
        p.n >= 2,
        forall|i: int| 0 <= i < 5 ==> (#[trigger] x_cross(p, xi, z, i)).len() == 2 * p.n - 1,
    ensures
        fsum((5 * (2 * p.n - 1)) as nat, |i: int| fmul(fneg(coef(b_w_scalars(p, xi, z), 3 * (p.n - 1) + i)), rc_bc(p, ct, sg, 3 * (p.n - 1) + i)))
            == fneg(fsum(5, |j: int| cb(p, ct, sg, xi, z, rust_cross_to_lean(j)))),
{
    lemma_q_pos();
    lemma_bws_index(p, xi, z);
    lemma_cross_perm();
    let bws = b_w_scalars(p, xi, z);
    let n1 = (p.n - 1) as nat;
    let n2 = (2 * p.n - 1) as nat;
    let gg = |i: int| fmul(fneg(coef(bws, 3 * (p.n - 1) + i)), rc_bc(p, ct, sg, 3 * (p.n - 1) + i));
    lemma_chunks_swapped(n2, 5, gg);
    assert(n2 * 5 == 5 * n2) by (nonlinear_arith);
    let cr = |j: int| cb(p, ct, sg, xi, z, rust_cross_to_lean(j));
    let cblk = |j: int| fsum(n2, |a: int| gg(a + n2 * j));
    assert forall|j: int| 0 <= j < 5 implies #[trigger] cblk(j) == fneg(cr(j)) by {
        let g = rust_cross_to_lean(j);
        assert(lean_cross_to_rust(g) == j);
        let f = |e: int| fmul(coef(x_cross(p, xi, z, lean_cross_to_rust(g)), e), (ct.g2)(G2Idx::GB(sg, g, e)));
        let h = |a: int| gg(a + n2 * j);
        assert forall|a: int| 0 <= a < n2 implies #[trigger] h(a) % Q() == (-f(a)) % Q() by {
            let k = 3 * n1 + (a + n2 * j);
            assert(0 <= n2 * j <= 4 * n2) by (nonlinear_arith) requires 0 <= j < 5;
            assert(n2 * j == j * n2) by (nonlinear_arith);
            lemma_fundamental_div_mod_converse(a + n2 * j, n2 as int, j, a);
            assert(k - 3 * n1 == a + n2 * j);
            assert(rc_bc(p, ct, sg, k) == (ct.g2)(G2Idx::GB(sg, g, a)));
            assert(coef(bws, k) == coef(x_cross(p, xi, z, j), a));
            lemma_neg_mul(coef(x_cross(p, xi, z, j), a), (ct.g2)(G2Idx::GB(sg, g, a)));
        }
        lemma_fsum_neg(n2, f, h);
        assert(f =~= (|e: int| fmul(coef(x_cross(p, xi, z, lean_cross_to_rust(g)), e), (ct.g2)(G2Idx::GB(sg, g, e)))));
        assert(h =~= (|a: int| gg(a + n2 * j)));
    }
    let cneg = |j: int| fneg(cr(j));
    lemma_fsum_ext(5, cblk, cneg);
    assert forall|j: int| 0 <= j < 5 implies #[trigger] cneg(j) % Q() == (-cr(j)) % Q() by {
        lemma_eqm_mod(-cr(j));
    }
    lemma_fsum_neg(5, cr, cneg);
    assert(cblk =~~= (|j: int| fsum(n2, |a: int| gg(a + n2 * j))));
    assert(cr =~= (|j: int| cb(p, ct, sg, xi, z, rust_cross_to_lean(j))));
}

/// A sum over the five cross blocks does not depend on their order.
proof fn lemma_cross_reorder(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, z: Seq<int>)
    ensures
        fsum(5, |j: int| cb(p, ct, sg, xi, z, rust_cross_to_lean(j))) == fsum(5, |g: int| cb(p, ct, sg, xi, z, g)),
{
    let cc = |g: int| cb(p, ct, sg, xi, z, g);
    let cr = |j: int| cb(p, ct, sg, xi, z, rust_cross_to_lean(j));
    reveal_with_fuel(fsum, 6);
    let l = ea(ea(ea(ea(ea(ev(0), ev(cc(0))), ev(cc(1))), ev(cc(3))), ev(cc(2))), ev(cc(4)));
    let r = ea(ea(ea(ea(ea(ev(0), ev(cc(0))), ev(cc(1))), ev(cc(2))), ev(cc(3))), ev(cc(4)));
    reveal_with_fuel(fe, 6);
    reveal_with_fuel(ie, 6);
    lemma_fe_eq(l, r);
    assert(fsum(5, cr) == fe(l));
    assert(fsum(5, cc) == fe(r));
}

/// The sum of `rc_canc` is minus the tie blocks minus the cross blocks.
proof fn lemma_canc_sum(p: SpecParams, ct: ExpCt, sg: bool, xi: Seq<int>, z: Seq<int>)
    requires
        p.n >= 2,
        forall|i: int| 0 <= i < 5 ==> (#[trigger] x_cross(p, xi, z, i)).len() == 2 * p.n - 1,
    ensures
        fsum(n_canc(p), |k: int| fmul(fneg(coef(b_w_scalars(p, xi, z), k)), rc_bc(p, ct, sg, k)))
            == fadd(fneg(fsum(3, |s: int| tb(p, ct, sg, xi, z, s))), fneg(fsum(5, |g: int| cb(p, ct, sg, xi, z, g)))),
{
    let bws = b_w_scalars(p, xi, z);
    let n1 = (p.n - 1) as nat;
    let n2 = (2 * p.n - 1) as nat;
    let ff = |k: int| fmul(fneg(coef(bws, k)), rc_bc(p, ct, sg, k));
    let gg = |i: int| fmul(fneg(coef(bws, 3 * (p.n - 1) + i)), rc_bc(p, ct, sg, 3 * (p.n - 1) + i));
    assert(n_canc(p) == 3 * n1 + 5 * n2);
    assert forall|i: int| 0 <= i < 5 * n2 implies #[trigger] gg(i) == ff(3 * n1 + i) by {}
    lemma_fsum_split(3 * n1, 5 * n2, ff, gg);
    lemma_canc_ties(p, ct, sg, xi, z);
    lemma_canc_cross(p, ct, sg, xi, z);
    lemma_cross_reorder(p, ct, sg, xi, z);
}

/// The cancellation term: `rc_canc == -(cm_tie + cm_cross)`.
pub proof fn lemma_rc_canc(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, ct: ExpCt, sg: bool)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), x.len() == p.n_vars + 1,
    ensures
        rc_canc(p, ct, sg, x, b_w_scalars(p, hxi(p, v, x), z_of(p, v, x)))
            == fneg(fadd(cm_tie(p, ct, sg, lambda_coeffs(p, dm, v, x)), cm_cross(p, ct, sg, lambda_coeffs(p, dm, v, x)))),
{
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    crate::proofs::cells::lemma_grid_ok(p);
    assert forall|i: int| 0 <= i < 5 implies (#[trigger] x_cross(p, xi, z, i)).len() == 2 * p.n - 1 by {
        lemma_x_cross_chi(p, v, x, i, 0);
    }
    assert(p.n >= 2);
    lemma_cm_tie(p, dm, v, x, ct, sg);
    lemma_cm_cross(p, dm, v, x, ct, sg);
    lemma_canc_sum(p, ct, sg, xi, z);
    let y = rc_y(p, ct, x);
    let t = fsum(3, |s: int| tb(p, ct, sg, xi, z, s));
    let c = fsum(5, |g: int| cb(p, ct, sg, xi, z, g));
    let lt = em(ev(y), ea(en(ev(t)), en(ev(c))));
    let rt = en(ea(em(ev(y), ev(t)), em(ev(y), ev(c))));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    assert(y * (-t + -c) == -(y * t + y * c)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

} // verus!
