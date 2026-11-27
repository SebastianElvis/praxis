//! The field algebra of the mask identity, on plain values: the mask of a
//! cell against its share of the cancellation term.
//! Paper: Appendix B.1 ("Masks"), Equation (7).
use crate::math::modq::*;
use crate::proofs::field::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `x^T theta_leg` of an E/O leg: `B S1 - D S2`.
pub proof fn lemma_x_eo(bb: int, dd: int, e0: int, e1: int, e2: int, zo: int, zp: int, zm: int)
    ensures
        fadd(fadd(fmul(fsub(fmul(bb, e0), fmul(dd, e2)), zo), fmul(fmul(bb, e1), zp)), fmul(fneg(fmul(dd, e1)), zm))
            == fsub(fmul(bb, fadd(fmul(e0, zo), fmul(e1, zp))), fmul(dd, fadd(fmul(e1, zm), fmul(e2, zo)))),
{
    let lt = ea(ea(em(es(em(ev(bb), ev(e0)), em(ev(dd), ev(e2))), ev(zo)), em(em(ev(bb), ev(e1)), ev(zp))),
        em(en(em(ev(dd), ev(e1))), ev(zm)));
    let rt = es(em(ev(bb), ea(em(ev(e0), ev(zo)), em(ev(e1), ev(zp)))), em(ev(dd), ea(em(ev(e1), ev(zm)), em(ev(e2), ev(zo)))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    lemma_d(zo, bb * e0, dd * e2);
    lemma_d(zm, dd * e1, 0);
    lemma_d(bb, e0 * zo, e1 * zp);
    lemma_d(dd, e1 * zm, e2 * zo);
    assert((bb * e0) * zo == bb * (e0 * zo)) by (nonlinear_arith);
    assert((bb * e1) * zp == bb * (e1 * zp)) by (nonlinear_arith);
    assert((dd * e2) * zo == dd * (e2 * zo)) by (nonlinear_arith);
    assert((dd * e1) * zm == dd * (e1 * zm)) by (nonlinear_arith);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
}

/// `x^T theta_leg` of a V leg: `B S3`.
pub proof fn lemma_x_v(bb: int, e0: int, e2: int, zo: int, zp: int, zm: int)
    ensures
        fadd(fadd(fmul(0, zo), fmul(fmul(bb, e2), zp)), fmul(fneg(fmul(bb, e0)), zm))
            == fmul(bb, fsub(fmul(e2, zp), fmul(e0, zm))),
{
    let lt = ea(ea(em(ev(0), ev(zo)), em(em(ev(bb), ev(e2)), ev(zp))), em(en(em(ev(bb), ev(e0))), ev(zm)));
    let rt = em(ev(bb), es(em(ev(e2), ev(zp)), em(ev(e0), ev(zm))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    lemma_d(zm, bb * e0, 0);
    lemma_d(bb, e2 * zp, e0 * zm);
    assert((bb * e2) * zp == bb * (e2 * zp)) by (nonlinear_arith);
    assert((bb * e0) * zm == bb * (e0 * zm)) by (nonlinear_arith);
    assert(0 * zo == 0);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
}

/// One E/O cell of the mask identity:
/// `xi pi_k1 (B S1 - eps^(-1) C B S2)` equals its share of the cancellation term.
pub proof fn lemma_cell_u(xi: int, pi: int, a: int, b: int, eps: int, w: int, ie_: int, c: int, s1: int, s2: int, kva: int, kv1: int)
    requires (eps * ie_ - 1) % Q() == 0,
    ensures ({
        let pp = fmul(a, b);
        let pn = fmul(fmul(w, c), fmul(a, b));
        fmul(xi, fmul(fmul(fmul(pi, a), fadd(1, fmul(eps, w))), fsub(fmul(b, s1), fmul(fmul(ie_, fmul(c, b)), s2))))
            == fadd(fadd(fadd(fadd(fadd(
                fmul(fmul(pi, s1), fmul(xi, pp)),
                fmul(kva, 0)),
                fmul(fneg(fmul(pi, s2)), fmul(xi, pn))),
                fmul(fmul(fmul(pi, eps), s1), fmul(w, fmul(xi, pp)))),
                fmul(kv1, 0)),
                fmul(fneg(fmul(fmul(pi, ie_), s2)), fmul(c, fmul(xi, pp))))
    }),
{
    let ab = em(ev(a), ev(b));
    let lt = em(ev(xi), em(em(em(ev(pi), ev(a)), ea(ev(1), em(ev(eps), ev(w)))),
        es(em(ev(b), ev(s1)), em(em(ev(ie_), em(ev(c), ev(b))), ev(s2)))));
    let rt = ea(ea(ea(ea(ea(
        em(em(ev(pi), ev(s1)), em(ev(xi), ab)),
        em(ev(kva), ev(0))),
        em(en(em(ev(pi), ev(s2))), em(ev(xi), em(em(ev(w), ev(c)), ab)))),
        em(em(em(ev(pi), ev(eps)), ev(s1)), em(ev(w), em(ev(xi), ab)))),
        em(ev(kv1), ev(0))),
        em(en(em(em(ev(pi), ev(ie_)), ev(s2))), em(ev(c), em(ev(xi), ab))));
    reveal_with_fuel(fe, 8);
    reveal_with_fuel(ie, 8);
    let t = 1 + eps * w;
    let cb = ie_ * (c * b);
    let y = b * s1 - cb * s2;
    let mx = xi * (pi * a);
    let nn = mx * (eps * w);
    assert(ie(lt) == xi * (((pi * a) * t) * y));
    assert(xi * (((pi * a) * t) * y) == (mx * t) * y) by (nonlinear_arith) requires mx == xi * (pi * a);
    lemma_d(mx, 1, eps * w);
    assert(mx * 1 == mx);
    lemma_d(y, mx, nn);
    lemma_d(mx, b * s1, cb * s2);
    lemma_d(nn, b * s1, cb * s2);
    let k1 = (pi * s1) * (xi * (a * b));
    let k2 = (pi * s2) * (xi * ((w * c) * (a * b)));
    let k3 = ((pi * eps) * s1) * (w * (xi * (a * b)));
    let k4 = ((pi * ie_) * s2) * (c * (xi * (a * b)));
    assert(mx * (b * s1) == k1) by (nonlinear_arith) requires mx == xi * (pi * a), k1 == (pi * s1) * (xi * (a * b));
    assert(mx * (cb * s2) == k4) by {
        let cb2 = c * b;
        assert(xi * (pi * a) == pi * (xi * a)) by (nonlinear_arith);
        let q1 = xi * a;
        assert((ie_ * cb2) * s2 == (ie_ * s2) * cb2) by (nonlinear_arith);
        assert((pi * q1) * ((ie_ * s2) * cb2) == (pi * (ie_ * s2)) * (q1 * cb2)) by (nonlinear_arith);
        assert(pi * (ie_ * s2) == (pi * ie_) * s2) by (nonlinear_arith);
        assert(q1 * cb2 == c * (xi * (a * b))) by (nonlinear_arith) requires q1 == xi * a, cb2 == c * b;
    }
    assert(nn * (b * s1) == k3) by {
        assert(xi * (pi * a) == (xi * a) * pi) by (nonlinear_arith);
        let q1 = xi * a;
        assert((q1 * pi) * (eps * w) == (pi * eps) * (q1 * w)) by (nonlinear_arith);
        let x1 = pi * eps;
        assert((x1 * (q1 * w)) * (b * s1) == (x1 * s1) * (w * (q1 * b))) by (nonlinear_arith);
        assert(q1 * b == xi * (a * b)) by (nonlinear_arith) requires q1 == xi * a;
    }
    assert(nn * (cb * s2) == (eps * ie_) * k2) by {
        let pp = xi * (pi * a);
        let cb2 = c * b;
        assert(pp * (eps * w) == eps * (pp * w)) by (nonlinear_arith);
        assert((ie_ * cb2) * s2 == ie_ * (cb2 * s2)) by (nonlinear_arith);
        assert(ie_ * (c * b) == ie_ * cb2);
        let r1 = pp * w;
        let r2 = cb2 * s2;
        assert((eps * r1) * (ie_ * r2) == (eps * ie_) * (r1 * r2)) by (nonlinear_arith);
        assert(r1 == pi * (xi * (w * a))) by (nonlinear_arith) requires r1 == (xi * (pi * a)) * w;
        let z1 = xi * (w * a);
        assert((pi * z1) * (cb2 * s2) == (pi * s2) * (z1 * cb2)) by (nonlinear_arith);
        assert(z1 * cb2 == xi * ((w * c) * (a * b))) by (nonlinear_arith) requires z1 == xi * (w * a), cb2 == c * b;
    }
    lemma_d(xi * ((w * c) * (a * b)), pi * s2, 0);
    lemma_d(c * (xi * (a * b)), (pi * ie_) * s2, 0);
    assert(kva * 0 == 0 && kv1 * 0 == 0);
    assert(ie(rt) == k1 + 0 + (-k2) + k3 + 0 + (-k4));
    assert(ie(lt) == k1 - k4 + k3 - (eps * ie_) * k2);
    lemma_d(k2, eps * ie_, 1);
    assert(1 * k2 == k2);
    lemma_d(-k2, eps * ie_, 1);
    assert((eps * ie_ - 1) * (-k2) == (eps * ie_) * (-k2) - 1 * (-k2));
    lemma_d(eps * ie_, k2, 0);
    assert(ie(lt) == ie(rt) + (eps * ie_ - 1) * (-k2));
    lemma_fe_eq_mod(lt, rt, eps * ie_ - 1, -k2);
}

/// One V cell of the mask identity: `xi pi_k1 B S3` equals its share.
pub proof fn lemma_cell_v(xi: int, pi: int, a: int, b: int, eps: int, w: int, s3: int, kua: int, kun: int, ku1: int, ku2: int)
    ensures ({
        let pp = fmul(a, b);
        fmul(xi, fmul(fmul(fmul(pi, a), fadd(1, fmul(eps, w))), fmul(b, s3)))
            == fadd(fadd(fadd(fadd(fadd(
                fmul(kua, 0),
                fmul(fmul(pi, s3), fmul(xi, pp))),
                fmul(kun, 0)),
                fmul(ku1, 0)),
                fmul(fmul(fmul(pi, eps), s3), fmul(w, fmul(xi, pp)))),
                fmul(ku2, 0))
    }),
{
    let ab = em(ev(a), ev(b));
    let lt = em(ev(xi), em(em(em(ev(pi), ev(a)), ea(ev(1), em(ev(eps), ev(w)))), em(ev(b), ev(s3))));
    let rt = ea(ea(ea(ea(ea(
        em(ev(kua), ev(0)),
        em(em(ev(pi), ev(s3)), em(ev(xi), ab))),
        em(ev(kun), ev(0))),
        em(ev(ku1), ev(0))),
        em(em(em(ev(pi), ev(eps)), ev(s3)), em(ev(w), em(ev(xi), ab)))),
        em(ev(ku2), ev(0)));
    reveal_with_fuel(fe, 7);
    reveal_with_fuel(ie, 7);
    let t = 1 + eps * w;
    let mx = xi * (pi * a);
    let nn = mx * (eps * w);
    let y = b * s3;
    assert(xi * (((pi * a) * t) * y) == (mx * t) * y) by (nonlinear_arith) requires mx == xi * (pi * a);
    lemma_d(mx, 1, eps * w);
    assert(mx * 1 == mx);
    lemma_d(y, mx, nn);
    assert(mx * y == (pi * s3) * (xi * (a * b))) by (nonlinear_arith) requires mx == xi * (pi * a), y == b * s3;
    assert(nn * y == ((pi * eps) * s3) * (w * (xi * (a * b)))) by (nonlinear_arith) requires nn == (xi * (pi * a)) * (eps * w), y == b * s3;
    assert(kua * 0 == 0 && kun * 0 == 0 && ku1 * 0 == 0 && ku2 * 0 == 0);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
}

/// The tie and cross sum, `T3 + C5`, in the `fsum(3)` and `fsum(5)` shapes.
pub open spec fn mtot(e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int,
    ua: int, va: int, un: int, u1: int, v1: int, u2: int) -> int {
    let t3 = fadd(fadd(fadd(0, fmul(e0, fsub(fmul(ua, zo), fmul(va, zm)))), fmul(e1, fsub(fmul(ua, zp), fmul(un, zm)))),
        fmul(e2, fsub(fmul(va, zp), fmul(un, zo))));
    let c5 = fadd(fadd(fadd(fadd(fadd(0,
        fmul(fmul(e0, eps), fsub(fmul(zo, u1), fmul(zm, v1)))),
        fmul(fmul(e1, eps), fmul(zp, u1))),
        fmul(fmul(e2, eps), fmul(zp, v1))),
        fmul(fmul(e1, ie_), fneg(fmul(zm, u2)))),
        fmul(fmul(e2, ie_), fneg(fmul(zo, u2))));
    fadd(t3, c5)
}

/// The cancellation term grouped by the six cell sums.
pub open spec fn mgroup(pi: int, e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int,
    ua: int, va: int, un: int, u1: int, v1: int, u2: int) -> int {
    let s1 = fadd(fmul(e0, zo), fmul(e1, zp));
    let s2 = fadd(fmul(e1, zm), fmul(e2, zo));
    let s3 = fsub(fmul(e2, zp), fmul(e0, zm));
    fadd(fadd(fadd(fadd(fadd(
        fmul(fmul(pi, s1), ua),
        fmul(fmul(pi, s3), va)),
        fmul(fneg(fmul(pi, s2)), un)),
        fmul(fmul(fmul(pi, eps), s1), u1)),
        fmul(fmul(fmul(pi, eps), s3), v1)),
        fmul(fneg(fmul(fmul(pi, ie_), s2)), u2))
}

pub open spec fn t3_tree(e0: int, e1: int, e2: int, zo: int, zp: int, zm: int, ua: int, va: int, un: int) -> Ex {
    ea(ea(ea(ev(0), em(ev(e0), es(em(ev(ua), ev(zo)), em(ev(va), ev(zm))))), em(ev(e1), es(em(ev(ua), ev(zp)), em(ev(un), ev(zm))))),
        em(ev(e2), es(em(ev(va), ev(zp)), em(ev(un), ev(zo)))))
}

pub open spec fn c5_tree(e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int, u1: int, v1: int, u2: int) -> Ex {
    ea(ea(ea(ea(ea(ev(0),
        em(em(ev(e0), ev(eps)), es(em(ev(zo), ev(u1)), em(ev(zm), ev(v1))))),
        em(em(ev(e1), ev(eps)), em(ev(zp), ev(u1)))),
        em(em(ev(e2), ev(eps)), em(ev(zp), ev(v1)))),
        em(em(ev(e1), ev(ie_)), en(em(ev(zm), ev(u2))))),
        em(em(ev(e2), ev(ie_)), en(em(ev(zo), ev(u2)))))
}

pub open spec fn g_tree(pi: int, e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int,
    ua: int, va: int, un: int, u1: int, v1: int, u2: int) -> Ex {
    let s1 = ea(em(ev(e0), ev(zo)), em(ev(e1), ev(zp)));
    let s2 = ea(em(ev(e1), ev(zm)), em(ev(e2), ev(zo)));
    let s3 = es(em(ev(e2), ev(zp)), em(ev(e0), ev(zm)));
    ea(ea(ea(ea(ea(
        em(em(ev(pi), s1), ev(ua)),
        em(em(ev(pi), s3), ev(va))),
        em(en(em(ev(pi), s2)), ev(un))),
        em(em(em(ev(pi), ev(eps)), s1), ev(u1))),
        em(em(em(ev(pi), ev(eps)), s3), ev(v1))),
        em(en(em(em(ev(pi), ev(ie_)), s2)), ev(u2)))
}

proof fn lemma_t3_tree(e0: int, e1: int, e2: int, zo: int, zp: int, zm: int, ua: int, va: int, un: int)
    ensures
        fe(t3_tree(e0, e1, e2, zo, zp, zm, ua, va, un)) == fadd(fadd(fadd(0, fmul(e0, fsub(fmul(ua, zo), fmul(va, zm)))),
            fmul(e1, fsub(fmul(ua, zp), fmul(un, zm)))), fmul(e2, fsub(fmul(va, zp), fmul(un, zo)))),
        ie(t3_tree(e0, e1, e2, zo, zp, zm, ua, va, un))
            == ((0 + e0 * (ua * zo - va * zm)) + e1 * (ua * zp - un * zm)) + e2 * (va * zp - un * zo),
{
    reveal_with_fuel(fe, 6);
    reveal_with_fuel(ie, 6);
}

proof fn lemma_c5_tree(e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int, u1: int, v1: int, u2: int)
    ensures
        fe(c5_tree(e0, e1, e2, eps, ie_, zo, zp, zm, u1, v1, u2)) == fadd(fadd(fadd(fadd(fadd(0,
            fmul(fmul(e0, eps), fsub(fmul(zo, u1), fmul(zm, v1)))),
            fmul(fmul(e1, eps), fmul(zp, u1))),
            fmul(fmul(e2, eps), fmul(zp, v1))),
            fmul(fmul(e1, ie_), fneg(fmul(zm, u2)))),
            fmul(fmul(e2, ie_), fneg(fmul(zo, u2)))),
        ie(c5_tree(e0, e1, e2, eps, ie_, zo, zp, zm, u1, v1, u2))
            == ((((0 + (e0 * eps) * (zo * u1 - zm * v1)) + (e1 * eps) * (zp * u1)) + (e2 * eps) * (zp * v1))
                + (e1 * ie_) * (-(zm * u2))) + (e2 * ie_) * (-(zo * u2)),
{
    reveal_with_fuel(fe, 8);
    reveal_with_fuel(ie, 8);
}

proof fn lemma_g_tree(pi: int, e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int,
    ua: int, va: int, un: int, u1: int, v1: int, u2: int)
    ensures
        fe(g_tree(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2))
            == mgroup(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2),
        ie(g_tree(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2))
            == (pi * (e0 * zo + e1 * zp)) * ua + (pi * (e2 * zp - e0 * zm)) * va + (-(pi * (e1 * zm + e2 * zo))) * un
            + ((pi * eps) * (e0 * zo + e1 * zp)) * u1 + ((pi * eps) * (e2 * zp - e0 * zm)) * v1
            + (-((pi * ie_) * (e1 * zm + e2 * zo))) * u2,
{
    reveal_with_fuel(fe, 9);
    reveal_with_fuel(ie, 9);
}

/// `pi (T3 + C5)` regrouped by the cell sums.
pub proof fn lemma_mtot(pi: int, e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int,
    ua: int, va: int, un: int, u1: int, v1: int, u2: int)
    ensures
        fmul(pi, mtot(e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2))
            == mgroup(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2),
{
    hide(fe);
    hide(ie);
    hide(mtot);
    hide(mgroup);
    let t3 = t3_tree(e0, e1, e2, zo, zp, zm, ua, va, un);
    let c5 = c5_tree(e0, e1, e2, eps, ie_, zo, zp, zm, u1, v1, u2);
    let g = g_tree(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2);
    lemma_t3_tree(e0, e1, e2, zo, zp, zm, ua, va, un);
    lemma_c5_tree(e0, e1, e2, eps, ie_, zo, zp, zm, u1, v1, u2);
    lemma_g_tree(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2);
    lemma_fe_ie(t3);
    lemma_fe_ie(c5);
    lemma_fe_ie(g);
    let tv = fe(t3);
    let cv = fe(c5);
    let ti = ie(t3);
    let ci = ie(c5);
    let mt = mtot(e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2);
    assert(mt == fadd(tv, cv)) by { reveal(mtot); }
    lemma_eqm_ops(tv, ti, cv, ci);
    lemma_eqm_mod(tv + cv);
    lemma_eqm_ops(pi, pi, mt, ti + ci);
    lemma_lhs_expand(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2);
    lemma_rhs_expand(pi, e0, e1, e2, eps, ie_, zo, zp, zm, ua, va, un, u1, v1, u2);
    assert(pi * (ti + ci) == ie(g));
    lemma_canon_fe(g);
    lemma_canon_mod(fe(g));
}

/// The left side as a sum of monomials.
proof fn lemma_lhs_expand(pi: int, e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int,
    ua: int, va: int, un: int, u1: int, v1: int, u2: int)
    ensures ({
        let t1 = e0 * (ua * zo - va * zm);
        let t2 = e1 * (ua * zp - un * zm);
        let t3 = e2 * (va * zp - un * zo);
        let c0 = (e0 * eps) * (zo * u1 - zm * v1);
        let c1 = (e1 * eps) * (zp * u1);
        let c2 = (e2 * eps) * (zp * v1);
        let c3 = (e1 * ie_) * (-(zm * u2));
        let c4 = (e2 * ie_) * (-(zo * u2));
        pi * ((((0 + t1) + t2) + t3) + (((((0 + c0) + c1) + c2) + c3) + c4))
            == pi * (e0 * (ua * zo)) - pi * (e0 * (va * zm)) + pi * (e1 * (ua * zp)) - pi * (e1 * (un * zm))
            + pi * (e2 * (va * zp)) - pi * (e2 * (un * zo))
            + pi * ((e0 * eps) * (zo * u1)) - pi * ((e0 * eps) * (zm * v1)) + pi * ((e1 * eps) * (zp * u1))
            + pi * ((e2 * eps) * (zp * v1)) - pi * ((e1 * ie_) * (zm * u2)) - pi * ((e2 * ie_) * (zo * u2))
    }),
{
    let t1 = e0 * (ua * zo - va * zm);
    let t2 = e1 * (ua * zp - un * zm);
    let t3 = e2 * (va * zp - un * zo);
    let c0 = (e0 * eps) * (zo * u1 - zm * v1);
    let c1 = (e1 * eps) * (zp * u1);
    let c2 = (e2 * eps) * (zp * v1);
    let c3 = (e1 * ie_) * (-(zm * u2));
    let c4 = (e2 * ie_) * (-(zo * u2));
    let tt = ((0 + t1) + t2) + t3;
    let cc = ((((0 + c0) + c1) + c2) + c3) + c4;
    lemma_d(pi, tt, cc);
    lemma_d(pi, t1 + t2, t3);
    lemma_d(pi, t1, t2);
    lemma_d(pi, c0 + c1 + c2 + c3, c4);
    lemma_d(pi, c0 + c1 + c2, c3);
    lemma_d(pi, c0 + c1, c2);
    lemma_d(pi, c0, c1);
    lemma_d(e0, ua * zo, va * zm);
    lemma_d(e1, ua * zp, un * zm);
    lemma_d(e2, va * zp, un * zo);
    lemma_d(e0 * eps, zo * u1, zm * v1);
    lemma_d(e1 * ie_, zm * u2, 0);
    lemma_d(e2 * ie_, zo * u2, 0);
    lemma_d(pi, e0 * (ua * zo), e0 * (va * zm));
    lemma_d(pi, e1 * (ua * zp), e1 * (un * zm));
    lemma_d(pi, e2 * (va * zp), e2 * (un * zo));
    lemma_d(pi, (e0 * eps) * (zo * u1), (e0 * eps) * (zm * v1));
    lemma_d(pi, (e1 * ie_) * (zm * u2), 0);
    lemma_d(pi, (e2 * ie_) * (zo * u2), 0);
}

/// The right side as a sum of the same monomials.
proof fn lemma_rhs_expand(pi: int, e0: int, e1: int, e2: int, eps: int, ie_: int, zo: int, zp: int, zm: int,
    ua: int, va: int, un: int, u1: int, v1: int, u2: int)
    ensures ({
        let s1 = e0 * zo + e1 * zp;
        let s2 = e1 * zm + e2 * zo;
        let s3 = e2 * zp - e0 * zm;
        (pi * s1) * ua + (pi * s3) * va + (-(pi * s2)) * un + ((pi * eps) * s1) * u1 + ((pi * eps) * s3) * v1
            + (-((pi * ie_) * s2)) * u2
            == pi * (e0 * (ua * zo)) - pi * (e0 * (va * zm)) + pi * (e1 * (ua * zp)) - pi * (e1 * (un * zm))
            + pi * (e2 * (va * zp)) - pi * (e2 * (un * zo))
            + pi * ((e0 * eps) * (zo * u1)) - pi * ((e0 * eps) * (zm * v1)) + pi * ((e1 * eps) * (zp * u1))
            + pi * ((e2 * eps) * (zp * v1)) - pi * ((e1 * ie_) * (zm * u2)) - pi * ((e2 * ie_) * (zo * u2))
    }),
{
    let s1 = e0 * zo + e1 * zp;
    let s2 = e1 * zm + e2 * zo;
    let s3 = e2 * zp - e0 * zm;
    let pe = pi * eps;
    let pi2 = pi * ie_;
    lemma_d(pi, e0 * zo, e1 * zp);
    lemma_d(pi, e1 * zm, e2 * zo);
    lemma_d(pi, e2 * zp, e0 * zm);
    lemma_d(pe, e0 * zo, e1 * zp);
    lemma_d(pe, e2 * zp, e0 * zm);
    lemma_d(pi2, e1 * zm, e2 * zo);
    lemma_d(ua, pi * (e0 * zo), pi * (e1 * zp));
    lemma_d(va, pi * (e2 * zp), pi * (e0 * zm));
    lemma_d(un, pi * s2, 0);
    lemma_d(un, pi * (e1 * zm), pi * (e2 * zo));
    lemma_d(u1, pe * (e0 * zo), pe * (e1 * zp));
    lemma_d(v1, pe * (e2 * zp), pe * (e0 * zm));
    lemma_d(u2, pi2 * s2, 0);
    lemma_d(u2, pi2 * (e1 * zm), pi2 * (e2 * zo));
    assert((pi * (e0 * zo)) * ua == pi * (e0 * (ua * zo))) by (nonlinear_arith);
    assert((pi * (e1 * zp)) * ua == pi * (e1 * (ua * zp))) by (nonlinear_arith);
    assert((pi * (e2 * zp)) * va == pi * (e2 * (va * zp))) by (nonlinear_arith);
    assert((pi * (e0 * zm)) * va == pi * (e0 * (va * zm))) by (nonlinear_arith);
    assert((pi * (e1 * zm)) * un == pi * (e1 * (un * zm))) by (nonlinear_arith);
    assert((pi * (e2 * zo)) * un == pi * (e2 * (un * zo))) by (nonlinear_arith);
    assert((pe * (e0 * zo)) * u1 == pi * ((e0 * eps) * (zo * u1))) by (nonlinear_arith) requires pe == pi * eps;
    assert((pe * (e1 * zp)) * u1 == pi * ((e1 * eps) * (zp * u1))) by (nonlinear_arith) requires pe == pi * eps;
    assert((pe * (e2 * zp)) * v1 == pi * ((e2 * eps) * (zp * v1))) by (nonlinear_arith) requires pe == pi * eps;
    assert((pe * (e0 * zm)) * v1 == pi * ((e0 * eps) * (zm * v1))) by (nonlinear_arith) requires pe == pi * eps;
    assert((pi2 * (e1 * zm)) * u2 == pi * ((e1 * ie_) * (zm * u2))) by (nonlinear_arith) requires pi2 == pi * ie_;
    assert((pi2 * (e2 * zo)) * u2 == pi * ((e2 * ie_) * (zo * u2))) by (nonlinear_arith) requires pi2 == pi * ie_;
}

} // verus!
