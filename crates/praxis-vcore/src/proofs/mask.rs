//! The mask identity (Eq. (7)): along the honest stack, the masks' term
//! `sum_c pi_k1 xi_c(x) x^T theta_leg` equals the term of the tie and cross
//! cancellation polynomials at `ups`.
//! Lean: Praxis/Proofs/DecryptionAlgebra/Lambda.lean, Praxis/Proofs/Ties/Origin.lean.
//! Paper: Equation (7), Appendix B.1 ("Masks").
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::cells::*;
use crate::proofs::evals::*;
use crate::proofs::field::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
use crate::spec::alg::*;
use crate::spec::enc::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use crate::proofs::mask_alg::*;
use vstd::prelude::*;

verus! {

/// `x^T a = sum_j x_j a_j` over `[0, N]`.
pub open spec fn xdot(p: SpecParams, x: Seq<int>, a: Seq<int>) -> int {
    fsum(p.n_vars + 1, |j: int| fmul(coef(x, j), coef(a, j)))
}

/// `x^T z[s] = Z(s)`.
pub proof fn lemma_xdot_lam(p: SpecParams, v: Forms, x: Seq<int>, s: int)
    requires forms_ok(p, v),
    ensures xdot(p, x, lam(p, v, s)) == zev(p, v, x, s),
{
    let n1 = p.n_vars + 1;
    let gg = |j: int, e: int| fmul(coef(x, j), fmul(fpow(s, e as nat), coef(v(e), j)));
    let t1 = |j: int| fmul(coef(x, j), coef(lam(p, v, s), j));
    let t2 = |j: int| fsum(p.n, |e: int| gg(j, e));
    assert forall|j: int| 0 <= j < n1 implies #[trigger] t1(j) == t2(j) by {
        let xj = coef(x, j);
        let f = |e: int| fmul(fpow(s, e as nat), coef(v(e), j));
        let h = |e: int| gg(j, e);
        assert forall|e: int| 0 <= e < p.n implies #[trigger] h(e) % Q() == (xj * f(e)) % Q() by {
            lemma_canon_ops(xj, f(e));
            lemma_canon_mod(h(e));
            lemma_mod_noops(xj, f(e));
        }
        lemma_fsum_scale(p.n, xj, f, h);
        assert(h =~= (|e: int| gg(j, e)));
    }
    lemma_fsum_ext(n1, t1, t2);
    lemma_fsum_swap(n1, p.n, gg);
    let c1 = |e: int| fsum(n1, |j: int| gg(j, e));
    let c2 = |e: int| fmul(fpow(s, e as nat), dot(v(e), x));
    assert forall|e: int| 0 <= e < p.n implies #[trigger] c1(e) == c2(e) by {
        assert(v(e).len() == n1);
        let se = fpow(s, e as nat);
        let f = |k: int| fmul(v(e)[k], coef(x, k));
        let h = |j: int| gg(j, e);
        assert forall|j: int| 0 <= j < n1 implies #[trigger] h(j) % Q() == (se * f(j)) % Q() by {
            let xj = coef(x, j);
            let vj = v(e)[j];
            let lt = em(ev(xj), em(ev(se), ev(vj)));
            let rt = em(ev(se), em(ev(vj), ev(xj)));
            reveal_with_fuel(fe, 3);
            reveal_with_fuel(ie, 3);
            assert(xj * (se * vj) == se * (vj * xj)) by (nonlinear_arith);
            lemma_fe_eq(lt, rt);
            lemma_canon_mod(fe(rt));
            lemma_mod_noops(se, f(j));
        }
        lemma_fsum_scale(n1, se, f, h);
        assert(h =~= (|j: int| gg(j, e)));
    }
    lemma_fsum_ext(p.n, c1, c2);
    assert(t2 =~= (|j: int| fsum(p.n, |e: int| gg(j, e))));
    assert(c1 =~= (|e: int| fsum(n1, |j: int| gg(j, e))));
}

/// The three weights of the mask of a leg on `z[-u]`, `z[-omega u]`, `z[omega^(m-1) u]`.
/// E, O: `B eta1 - eps^(-1) D eta3`, `B eta2`, `-eps^(-1) D eta2`; V: `0`, `B eta3`, `-B eta1`,
/// with `B = u^k_leg`, `D = (-omega u)^k_leg`.
pub open spec fn mask_co(p: SpecParams, cc: SpecCoins, l: LLeg, which: int) -> int {
    let u = cc.ups;
    let kl = leg_exp(p, l) as nat;
    let bb = fpow(u, kl);
    let dd = fmul(finv(cc.eps), fpow(fmul(fneg(p.omega), u), kl));
    if l.kind == KIND_V() {
        if which == 0 { 0 } else if which == 1 { fmul(bb, cc.eta[2]) } else { fneg(fmul(bb, cc.eta[0])) }
    } else {
        if which == 0 { fsub(fmul(bb, cc.eta[0]), fmul(dd, cc.eta[2])) }
        else if which == 1 { fmul(bb, cc.eta[1]) }
        else { fneg(fmul(dd, cc.eta[1])) }
    }
}

/// The algebra of the E/O mask coefficient.
proof fn lemma_mask_alg_eo(bb: int, dd: int, e0: int, e1: int, e2: int, a: int, b: int, c: int)
    ensures
        fsub(fmul(bb, fadd(fmul(e0, a), fmul(e1, b))), fmul(dd, fadd(fmul(e1, c), fmul(e2, a)))) % Q()
            == (fsub(fmul(bb, e0), fmul(dd, e2)) * a + fmul(bb, e1) * b + fneg(fmul(dd, e1)) * c) % Q(),
{
    let lt = es(em(ev(bb), ea(em(ev(e0), ev(a)), em(ev(e1), ev(b)))), em(ev(dd), ea(em(ev(e1), ev(c)), em(ev(e2), ev(a)))));
    let rt = ea(ea(em(es(em(ev(bb), ev(e0)), em(ev(dd), ev(e2))), ev(a)), em(em(ev(bb), ev(e1)), ev(b))),
        em(en(em(ev(dd), ev(e1))), ev(c)));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    lemma_d(bb, e0 * a, e1 * b);
    lemma_d(dd, e1 * c, e2 * a);
    lemma_d(a, bb * e0, dd * e2);
    lemma_d(c, dd * e1, 0);
    assert(bb * (e0 * a) == (bb * e0) * a) by (nonlinear_arith);
    assert(bb * (e1 * b) == (bb * e1) * b) by (nonlinear_arith);
    assert(dd * (e1 * c) == (dd * e1) * c) by (nonlinear_arith);
    assert(dd * (e2 * a) == (dd * e2) * a) by (nonlinear_arith);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
    lemma_fe_ie(rt);
    let m0 = fsub(fmul(bb, e0), fmul(dd, e2));
    let m1 = fmul(bb, e1);
    let m2 = fneg(fmul(dd, e1));
    lemma_fe_ie(es(em(ev(bb), ev(e0)), em(ev(dd), ev(e2))));
    lemma_fe_ie(em(ev(bb), ev(e1)));
    lemma_fe_ie(en(em(ev(dd), ev(e1))));
    lemma_eqm_ops(m0, bb * e0 - dd * e2, a, a);
    lemma_eqm_ops(m1, bb * e1, b, b);
    lemma_eqm_ops(m2, -(dd * e1), c, c);
    lemma_eqm_ops(m0 * a, (bb * e0 - dd * e2) * a, m1 * b, (bb * e1) * b);
    lemma_eqm_ops(m0 * a + m1 * b, (bb * e0 - dd * e2) * a + (bb * e1) * b, m2 * c, (-(dd * e1)) * c);
}

/// The algebra of the V mask coefficient.
proof fn lemma_mask_alg_v(bb: int, e0: int, e2: int, a: int, b: int, c: int)
    ensures
        fmul(bb, fsub(fmul(e2, b), fmul(e0, c))) % Q() == (0 * a + fmul(bb, e2) * b + fneg(fmul(bb, e0)) * c) % Q(),
{
    let lt = em(ev(bb), es(em(ev(e2), ev(b)), em(ev(e0), ev(c))));
    let rt = ea(em(em(ev(bb), ev(e2)), ev(b)), em(en(em(ev(bb), ev(e0))), ev(c)));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    lemma_d(bb, e2 * b, e0 * c);
    lemma_d(c, bb * e0, 0);
    assert(bb * (e2 * b) == (bb * e2) * b) by (nonlinear_arith);
    assert(bb * (e0 * c) == (bb * e0) * c) by (nonlinear_arith);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
    lemma_fe_ie(rt);
    let m1 = fmul(bb, e2);
    let m2 = fneg(fmul(bb, e0));
    lemma_fe_ie(em(ev(bb), ev(e2)));
    lemma_fe_ie(en(em(ev(bb), ev(e0))));
    lemma_eqm_ops(m1, bb * e2, b, b);
    lemma_eqm_ops(m2, -(bb * e0), c, c);
    lemma_eqm_ops(m1 * b, (bb * e2) * b, m2 * c, (-(bb * e0)) * c);
    assert(0 * a == 0);
}

/// The mask is a combination of the three substituted vectors.
proof fn lemma_mask_coef(p: SpecParams, v: Forms, cc: SpecCoins, l: LLeg, j: int)
    requires 0 <= j <= p.n_vars,
    ensures ({
        let u = cc.ups;
        let lo = lam(p, v, fneg(u));
        let lp = lam(p, v, fmul(fneg(p.omega), u));
        let lm = lam(p, v, fmul(fpow(p.omega, (m(p) - 1) as nat), u));
        coef(leg_mask(p, v, cc, l), j) % Q()
            == (mask_co(p, cc, l, 0) * lo[j] + mask_co(p, cc, l, 1) * lp[j] + mask_co(p, cc, l, 2) * lm[j]) % Q()
    }),
{
    hide(lam);
    let u = cc.ups;
    let kl = leg_exp(p, l) as nat;
    let bb = fpow(u, kl);
    let dd = fmul(finv(cc.eps), fpow(fmul(fneg(p.omega), u), kl));
    let lo = lam(p, v, fneg(u));
    let lp = lam(p, v, fmul(fneg(p.omega), u));
    let lm = lam(p, v, fmul(fpow(p.omega, (m(p) - 1) as nat), u));
    assert(lo.len() == p.n_vars + 1 && lp.len() == p.n_vars + 1 && lm.len() == p.n_vars + 1) by { reveal(lam); }
    if l.kind == KIND_V() {
        lemma_mask_alg_v(bb, cc.eta[0], cc.eta[2], lo[j], lp[j], lm[j]);
    } else {
        lemma_mask_alg_eo(bb, dd, cc.eta[0], cc.eta[1], cc.eta[2], lo[j], lp[j], lm[j]);
    }
}

/// `x^T theta_leg = co_0 Z(-u) + co_1 Z(-omega u) + co_2 Z(omega^(m-1) u)`.
pub proof fn lemma_xdot_mask(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins, l: LLeg)
    requires forms_ok(p, v),
    ensures ({
        let u = cc.ups;
        xdot(p, x, leg_mask(p, v, cc, l)) == fadd(fadd(
            fmul(mask_co(p, cc, l, 0), zev(p, v, x, fneg(u))),
            fmul(mask_co(p, cc, l, 1), zev(p, v, x, fmul(fneg(p.omega), u)))),
            fmul(mask_co(p, cc, l, 2), zev(p, v, x, fmul(fpow(p.omega, (m(p) - 1) as nat), u))))
    }),
{
    let u = cc.ups;
    let so = fneg(u);
    let sp = fmul(fneg(p.omega), u);
    let sm = fmul(fpow(p.omega, (m(p) - 1) as nat), u);
    lemma_xdot_lam(p, v, x, so);
    lemma_xdot_lam(p, v, x, sp);
    lemma_xdot_lam(p, v, x, sm);
    let n1 = p.n_vars + 1;
    let f1 = |j: int| fmul(coef(x, j), coef(lam(p, v, so), j));
    let f2 = |j: int| fmul(coef(x, j), coef(lam(p, v, sp), j));
    let f3 = |j: int| fmul(coef(x, j), coef(lam(p, v, sm), j));
    let h = |j: int| fmul(coef(x, j), coef(leg_mask(p, v, cc, l), j));
    let (a, b, c) = (mask_co(p, cc, l, 0), mask_co(p, cc, l, 1), mask_co(p, cc, l, 2));
    assert forall|j: int| 0 <= j < n1 implies #[trigger] h(j) % Q() == (a * f1(j) + b * f2(j) + c * f3(j)) % Q() by {
        lemma_mask_coef(p, v, cc, l, j);
        let xj = coef(x, j);
        let lo = lam(p, v, so)[j];
        let lp = lam(p, v, sp)[j];
        let lm = lam(p, v, sm)[j];
        let mk = coef(leg_mask(p, v, cc, l), j);
        lemma_eqm_ops(xj, xj, mk, a * lo + b * lp + c * lm);
        lemma_eqm_mod(xj * mk);
        lemma_eqm_mod(xj * lo);
        lemma_eqm_mod(xj * lp);
        lemma_eqm_mod(xj * lm);
        lemma_eqm_ops(a, a, f1(j), xj * lo);
        lemma_eqm_ops(b, b, f2(j), xj * lp);
        lemma_eqm_ops(c, c, f3(j), xj * lm);
        lemma_eqm_ops(a * f1(j), a * (xj * lo), b * f2(j), b * (xj * lp));
        lemma_eqm_ops(a * f1(j) + b * f2(j), a * (xj * lo) + b * (xj * lp), c * f3(j), c * (xj * lm));
        lemma_d(xj, a * lo + b * lp, c * lm);
        lemma_d(xj, a * lo, b * lp);
        assert(xj * (a * lo) == a * (xj * lo)) by (nonlinear_arith);
        assert(xj * (b * lp) == b * (xj * lp)) by (nonlinear_arith);
        assert(xj * (c * lm) == c * (xj * lm)) by (nonlinear_arith);
        assert(xj * (a * lo + b * lp + c * lm) == a * (xj * lo) + b * (xj * lp) + c * (xj * lm));
    }
    lemma_fsum_lin3(n1, a, b, c, f1, f2, f3, h);
}

/// The tie part of the cancellation term at `ups`: `sum_s eta_s E_s`.
pub open spec fn tie_term(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    fsum(3, |s: int| fmul(c_tie(cc, s + 1), etie(p, v, x, s + 1, cc.ups)))
}

/// The cross part of the cancellation term at `ups`: `sum_g eta_a eps^iota X_g`.
pub open spec fn cross_term(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    fsum(5, |g: int| fmul(cross_val(cc, g), xcross(p, v, x, g, cc.ups)))
}

/// The masks' term of the honest stack: `sum_c xi_c pi_k1 x^T theta_leg`.
pub open spec fn mask_term(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    cell_sum(p, |c: LCell| fmul(weight(p, v, x, c), fmul(pi_at(p, cc, c.k1), xdot(p, x, leg_mask(p, v, cc, c.leg)))))
}

pub open spec fn zo_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int { zev(p, v, x, fneg(cc.ups)) }
pub open spec fn zp_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int { zev(p, v, x, fmul(fneg(p.omega), cc.ups)) }
pub open spec fn zm_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    zev(p, v, x, fmul(fpow(p.omega, (m(p) - 1) as nat), cc.ups))
}

/// The six cell sums at `ups`.
pub open spec fn ua_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    csw(p, v, x, true, |k: int| fpow(cc.ups, k as nat))
}
pub open spec fn va_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    csw(p, v, x, false, |k: int| fpow(cc.ups, k as nat))
}
pub open spec fn un_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    csw(p, v, x, true, |k: int| fpow(fmul(fpow(p.omega, m(p) + 1), cc.ups), k as nat))
}
pub open spec fn u1_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    csx(p, v, x, true, |c: LCell| cell_theta(p, c), cc.ups)
}
pub open spec fn v1_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    csx(p, v, x, false, |c: LCell| cell_theta(p, c), cc.ups)
}
pub open spec fn u2_(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    csx(p, v, x, true, |c: LCell| cell_beta_leg(p, c), cc.ups)
}

/// The cancellation term in the shape of `mtot`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_cancel_mtot(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins)
    requires grid_ok(p), beta_laws(p),
    ensures
        fadd(tie_term(p, v, x, cc), cross_term(p, v, x, cc)) == mtot(cc.eta[0], cc.eta[1], cc.eta[2], cc.eps, finv(cc.eps),
            zo_(p, v, x, cc), zp_(p, v, x, cc), zm_(p, v, x, cc),
            ua_(p, v, x, cc), va_(p, v, x, cc), un_(p, v, x, cc), u1_(p, v, x, cc), v1_(p, v, x, cc), u2_(p, v, x, cc)),
{
    let u = cc.ups;
    lemma_points(p, u);
    lemma_eval_tau(p, v, x, 1, u);
    lemma_eval_tau(p, v, x, 2, u);
    lemma_eval_tau(p, v, x, 3, u);
    lemma_eval_chi(p, v, x, 0, u);
    lemma_eval_chi(p, v, x, 1, u);
    lemma_eval_chi(p, v, x, 2, u);
    lemma_eval_chi(p, v, x, 3, u);
    lemma_eval_chi(p, v, x, 4, u);
    reveal_with_fuel(fsum, 6);
    assert(tie_term(p, v, x, cc) == fadd(fadd(fadd(0, fmul(cc.eta[0], etie(p, v, x, 1, u))), fmul(cc.eta[1], etie(p, v, x, 2, u))),
        fmul(cc.eta[2], etie(p, v, x, 3, u))));
    assert(cross_term(p, v, x, cc) == fadd(fadd(fadd(fadd(fadd(0, fmul(cross_val(cc, 0), xcross(p, v, x, 0, u))),
        fmul(cross_val(cc, 1), xcross(p, v, x, 1, u))), fmul(cross_val(cc, 2), xcross(p, v, x, 2, u))),
        fmul(cross_val(cc, 3), xcross(p, v, x, 3, u))), fmul(cross_val(cc, 4), xcross(p, v, x, 4, u))));
}

/// Push a constant into a cell sum and add it to another.
proof fn lemma_cs_step(p: SpecParams, prev: spec_fn(LCell) -> int, k: int, f: spec_fn(LCell) -> int)
    requires p.k1 > 0, p.k2 > 0,
    ensures cell_sum(p, |c: LCell| fadd(prev(c), fmul(k, f(c)))) == fadd(cell_sum(p, prev), fmul(k, cell_sum(p, f))),
{
    let kf = |c: LCell| fmul(k, f(c));
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] kf(c) % Q() == (k * f(c)) % Q() by { lemma_eqm_mod(k * f(c)); }
    lemma_cs_scale(p, k, f, kf);
    let h = |c: LCell| fadd(prev(c), fmul(k, f(c)));
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] h(c) % Q() == (prev(c) + kf(c)) % Q() by { lemma_eqm_mod(prev(c) + kf(c)); }
    lemma_cs_add(p, prev, kf, h);
}

/// The term of one cell in the grouped cancellation term.
pub open spec fn rc(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins, c: LCell) -> int {
    let pi = cc.pi;
    let e0 = cc.eta[0];
    let e1 = cc.eta[1];
    let e2 = cc.eta[2];
    let zo = zo_(p, v, x, cc);
    let zp = zp_(p, v, x, cc);
    let zm = zm_(p, v, x, cc);
    let s1 = fadd(fmul(e0, zo), fmul(e1, zp));
    let s2 = fadd(fmul(e1, zm), fmul(e2, zo));
    let s3 = fsub(fmul(e2, zp), fmul(e0, zm));
    let u = cc.ups;
    let xi = weight(p, v, x, c);
    let kc = cell_exp(p, c);
    let isu = is_u_cell(c);
    let ua = if isu { fmul(xi, fpow(u, kc as nat)) } else { 0int };
    let va = if !isu { fmul(xi, fpow(u, kc as nat)) } else { 0int };
    let un = if isu { fmul(xi, fpow(fmul(fpow(p.omega, m(p) + 1), u), kc as nat)) } else { 0int };
    let u1 = if isu { fmul(cell_theta(p, c), fmul(xi, fpow(u, kc as nat))) } else { 0int };
    let v1 = if !isu { fmul(cell_theta(p, c), fmul(xi, fpow(u, kc as nat))) } else { 0int };
    let u2 = if isu { fmul(cell_beta_leg(p, c), fmul(xi, fpow(u, kc as nat))) } else { 0int };
    fadd(fadd(fadd(fadd(fadd(
        fmul(fmul(pi, s1), ua),
        fmul(fmul(pi, s3), va)),
        fmul(fneg(fmul(pi, s2)), un)),
        fmul(fmul(fmul(pi, cc.eps), s1), u1)),
        fmul(fmul(fmul(pi, cc.eps), s3), v1)),
        fmul(fneg(fmul(fmul(pi, finv(cc.eps)), s2)), u2))
}

/// The grouped cancellation term is a sum over the cells.
proof fn lemma_mgroup_cs(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins)
    requires grid_ok(p),
    ensures
        mgroup(cc.pi, cc.eta[0], cc.eta[1], cc.eta[2], cc.eps, finv(cc.eps),
            zo_(p, v, x, cc), zp_(p, v, x, cc), zm_(p, v, x, cc),
            ua_(p, v, x, cc), va_(p, v, x, cc), un_(p, v, x, cc), u1_(p, v, x, cc), v1_(p, v, x, cc), u2_(p, v, x, cc))
            == cell_sum(p, |c: LCell| rc(p, v, x, cc, c)),
{
    let pi = cc.pi;
    let e0 = cc.eta[0];
    let e1 = cc.eta[1];
    let e2 = cc.eta[2];
    let zo = zo_(p, v, x, cc);
    let zp = zp_(p, v, x, cc);
    let zm = zm_(p, v, x, cc);
    let s1 = fadd(fmul(e0, zo), fmul(e1, zp));
    let s2 = fadd(fmul(e1, zm), fmul(e2, zo));
    let s3 = fsub(fmul(e2, zp), fmul(e0, zm));
    let u = cc.ups;
    let y1 = |k: int| fpow(u, k as nat);
    let yn = |k: int| fpow(fmul(fpow(p.omega, m(p) + 1), u), k as nat);
    let th = |c: LCell| cell_theta(p, c);
    let bl = |c: LCell| cell_beta_leg(p, c);
    let fua = |c: LCell| if is_u_cell(c) == true { fmul(weight(p, v, x, c), y1(cell_exp(p, c))) } else { 0int };
    let fva = |c: LCell| if is_u_cell(c) == false { fmul(weight(p, v, x, c), y1(cell_exp(p, c))) } else { 0int };
    let fun = |c: LCell| if is_u_cell(c) == true { fmul(weight(p, v, x, c), yn(cell_exp(p, c))) } else { 0int };
    let fu1 = |c: LCell| if is_u_cell(c) == true { fmul(th(c), fmul(weight(p, v, x, c), fpow(u, cell_exp(p, c) as nat))) } else { 0int };
    let fv1 = |c: LCell| if is_u_cell(c) == false { fmul(th(c), fmul(weight(p, v, x, c), fpow(u, cell_exp(p, c) as nat))) } else { 0int };
    let fu2 = |c: LCell| if is_u_cell(c) == true { fmul(bl(c), fmul(weight(p, v, x, c), fpow(u, cell_exp(p, c) as nat))) } else { 0int };
    let k1 = fmul(pi, s1);
    let k2 = fmul(pi, s3);
    let k3 = fneg(fmul(pi, s2));
    let k4 = fmul(fmul(pi, cc.eps), s1);
    let k5 = fmul(fmul(pi, cc.eps), s3);
    let k6 = fneg(fmul(fmul(pi, finv(cc.eps)), s2));
    let r1 = |c: LCell| fmul(k1, fua(c));
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] r1(c) % Q() == (k1 * fua(c)) % Q() by { lemma_eqm_mod(k1 * fua(c)); }
    lemma_cs_scale(p, k1, fua, r1);
    let r2 = |c: LCell| fadd(r1(c), fmul(k2, fva(c)));
    lemma_cs_step(p, r1, k2, fva);
    let r3 = |c: LCell| fadd(r2(c), fmul(k3, fun(c)));
    lemma_cs_step(p, r2, k3, fun);
    let r4 = |c: LCell| fadd(r3(c), fmul(k4, fu1(c)));
    lemma_cs_step(p, r3, k4, fu1);
    let r5 = |c: LCell| fadd(r4(c), fmul(k5, fv1(c)));
    lemma_cs_step(p, r4, k5, fv1);
    let r6 = |c: LCell| fadd(r5(c), fmul(k6, fu2(c)));
    lemma_cs_step(p, r5, k6, fu2);
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] r6(c) % Q() == rc(p, v, x, cc, c) % Q() by {}
    lemma_cs_mod(p, r6, |c: LCell| rc(p, v, x, cc, c));
}

/// The mask of one cell equals its term in the grouped cancellation term.
proof fn lemma_mask_cell(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins, c: LCell)
    requires grid_ok(p), beta_laws(p), forms_ok(p, v), cc.eps % Q() != 0, cell_wf(p, c),
    ensures
        fmul(weight(p, v, x, c), fmul(pi_at(p, cc, c.k1), xdot(p, x, leg_mask(p, v, cc, c.leg)))) == rc(p, v, x, cc, c),
{
    let u = cc.ups;
    let pi = cc.pi;
    let e0 = cc.eta[0];
    let e1 = cc.eta[1];
    let e2 = cc.eta[2];
    let zo = zo_(p, v, x, cc);
    let zp = zp_(p, v, x, cc);
    let zm = zm_(p, v, x, cc);
    let xi = weight(p, v, x, c);
    lemma_cell_exp_range(p, c);
    let k1 = c.k1;
    let kl = leg_exp(p, c.leg);
    let kc = cell_exp(p, c);
    let a = fpow(u, (2 * k1) as nat);
    let b = fpow(u, kl as nat);
    let w = fpow(p.omega, (2 * k1) as nat);
    let cb = fpow(fneg(p.omega), kl as nat);
    let ie_ = finv(cc.eps);
    lemma_xdot_mask(p, v, x, cc, c.leg);
    assert(kc as nat == (2 * k1) as nat + kl as nat);
    lemma_fpow_add(u, (2 * k1) as nat, kl as nat);
    lemma_fpow_base_mul(fneg(p.omega), u, kl as nat);
    lemma_points(p, u);
    lemma_fpow_base_mul(fneg(p.omega), u, kc as nat);
    lemma_fpow_add(fneg(p.omega), (2 * k1) as nat, kl as nat);
    lemma_fpow_neg_even(p.omega, k1 as nat);
    assert(2 * (k1 as nat) == (2 * k1) as nat);
    let pp = fmul(a, b);
    let pn = fmul(fmul(w, cb), fmul(a, b));
    assert(fpow(u, kc as nat) == pp);
    assert(fpow(fmul(fpow(p.omega, m(p) + 1), u), kc as nat) == pn);
    assert(pi_at(p, cc, k1) == fmul(fmul(pi, a), fadd(1, fmul(cc.eps, w))));
    assert(cell_theta(p, c) == w);
    assert(cell_beta_leg(p, c) == cb);
    lemma_inv(cc.eps);
    lemma_q_pos();
    lemma_sub_mod_noop(cc.eps * ie_, 1, Q());
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    let s1 = fadd(fmul(e0, zo), fmul(e1, zp));
    let s2 = fadd(fmul(e1, zm), fmul(e2, zo));
    let s3 = fsub(fmul(e2, zp), fmul(e0, zm));
    if is_u_cell(c) {
        let dd = fmul(ie_, fpow(fmul(fneg(p.omega), u), kl as nat));
        assert(dd == fmul(ie_, fmul(cb, b)));
        lemma_x_eo(b, dd, e0, e1, e2, zo, zp, zm);
        lemma_cell_u(xi, pi, a, b, cc.eps, w, ie_, cb, s1, s2, fmul(pi, s3), fmul(fmul(pi, cc.eps), s3));
    } else {
        lemma_x_v(b, e0, e2, zo, zp, zm);
        lemma_cell_v(xi, pi, a, b, cc.eps, w, s3, fmul(pi, s1), fneg(fmul(pi, s2)), fmul(fmul(pi, cc.eps), s1),
            fneg(fmul(fmul(pi, ie_), s2)));
    }
}

/// The mask identity (Eq. (7), second line): along the honest stack, the
/// masks' term equals `pi` times the tie and cross cancellation term at `ups`,
/// `sum_c xi_c pi_k1 x^T theta_leg = pi sum_a eta_a (P x^0_a + eps x^+_a + eps^(-1) x^-_a)(ups)`.
/// Paper: Equation (7).
pub proof fn lemma_mask_identity(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), cc.eps % Q() != 0,
    ensures mask_term(p, v, x, cc) == fmul(cc.pi, fadd(tie_term(p, v, x, cc), cross_term(p, v, x, cc))),
{
    lemma_grid_ok(p);
    lemma_cancel_mtot(p, v, x, cc);
    lemma_mtot(cc.pi, cc.eta[0], cc.eta[1], cc.eta[2], cc.eps, finv(cc.eps),
        zo_(p, v, x, cc), zp_(p, v, x, cc), zm_(p, v, x, cc),
        ua_(p, v, x, cc), va_(p, v, x, cc), un_(p, v, x, cc), u1_(p, v, x, cc), v1_(p, v, x, cc), u2_(p, v, x, cc));
    lemma_mgroup_cs(p, v, x, cc);
    let lhs = |c: LCell| fmul(weight(p, v, x, c), fmul(pi_at(p, cc, c.k1), xdot(p, x, leg_mask(p, v, cc, c.leg))));
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] lhs(c) % Q() == rc(p, v, x, cc, c) % Q() by {
        lemma_mask_cell(p, v, x, cc, c);
    }
    lemma_cs_mod(p, lhs, |c: LCell| rc(p, v, x, cc, c));
}

} // verus!
