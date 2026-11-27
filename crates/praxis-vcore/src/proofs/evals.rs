//! The cancellation polynomials of the honest stack at `T = ups`: the cross
//! polynomials are `x` times scalar polynomials `chi`, products evaluate to
//! products, and the tie quotients evaluate through `P(ups)`.
//! Lean: Praxis/Proofs/DecryptionAlgebra/Lambda.lean (the mask identity).
//! Paper: Equations (6) and (7), Appendix B.1.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::cells::*;
use crate::proofs::field::*;
use crate::proofs::kummer::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
use crate::spec::alg::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The scalar of `T^k (W_c v)(a T)` at `T^e` for the honest stack:
/// `xi_c a^(e-k) z_(e-k)`, `k = k_c`.
pub open spec fn xsh(p: SpecParams, v: Forms, x: Seq<int>, c: LCell, a: int, e: int) -> int {
    let k = cell_exp(p, c);
    if k <= e && e - k < p.n { fmul(weight(p, v, x, c), fmul(fpow(a, (e - k) as nat), dot(v(e - k), x))) } else { 0 }
}

/// The scalar of `cross_sum` for the honest stack.
pub open spec fn xcs(p: SpecParams, v: Forms, x: Seq<int>, u: bool, scale: spec_fn(LCell) -> int, a: int, e: int) -> int {
    cell_sum(p, |c: LCell| if is_u_cell(c) == u { fmul(scale(c), xsh(p, v, x, c, a, e)) } else { 0int })
}

/// The scalar cross polynomials of the honest stack: `x^iota_a = x chi_g`.
pub open spec fn chi(p: SpecParams, v: Forms, x: Seq<int>, g: int, e: int) -> int {
    let b = p.omega;
    let bm1 = fpow(p.omega, (m(p) - 1) as nat);
    let th = |c: LCell| cell_theta(p, c);
    let bl = |c: LCell| cell_beta_leg(p, c);
    if g == 0 {
        fsub(xcs(p, v, x, true, th, fneg(1), e), xcs(p, v, x, false, th, bm1, e))
    } else if g == 1 {
        xcs(p, v, x, true, th, fneg(b), e)
    } else if g == 2 {
        xcs(p, v, x, false, th, fneg(b), e)
    } else if g == 3 {
        fneg(xcs(p, v, x, true, bl, bm1, e))
    } else {
        fneg(xcs(p, v, x, true, bl, fneg(1), e))
    }
}

/// `T^k (W_c v)(a T)` of the honest stack at `T^e` is `x xsh`.
pub proof fn lemma_shift_contract(p: SpecParams, v: Forms, x: Seq<int>, c: LCell, a: int, e: int, i: int)
    requires forms_ok(p, v), 0 <= i <= p.n_vars,
    ensures
        coef(shift_lam(p, v, honest_stack(p, v, x)(c), a, cell_exp(p, c), e), i) == fmul(coef(x, i), xsh(p, v, x, c, a, e)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let k = cell_exp(p, c);
    let wc = honest_stack(p, v, x)(c);
    let xi = coef(x, i);
    if k <= e && e - k < p.n {
        let al = fpow(a, (e - k) as nat);
        let u = v(e - k);
        let xi_c = weight(p, v, x, c);
        assert(rank1(x, wc, xi_c));
        lemma_mulvec_rank1(p, x, wc, xi_c, u, i);
        let d = dot(u, x);
        let lt = em(ev(al), em(ev(xi), em(ev(xi_c), ev(d))));
        let rt = em(ev(xi), em(ev(xi_c), em(ev(al), ev(d))));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        assert(al * (xi * (xi_c * d)) == xi * (xi_c * (al * d))) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
    } else {
        lemma_mul_zero_mod(0, xi);
        lemma_mod_noops(xi, 0);
    }
}

/// `cross_sum` of the honest stack is `x xcs`.
pub proof fn lemma_cross_sum_contract(p: SpecParams, v: Forms, x: Seq<int>, u: bool, scale: spec_fn(LCell) -> int, a: int, e: int, i: int)
    requires grid_ok(p), forms_ok(p, v), 0 <= i <= p.n_vars,
    ensures cross_sum(p, v, honest_stack(p, v, x), u, scale, a, e, i) == fmul(coef(x, i), xcs(p, v, x, u, scale, a, e)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let w = honest_stack(p, v, x);
    let xi = coef(x, i);
    let f = |c: LCell| if is_u_cell(c) == u { fmul(scale(c), xsh(p, v, x, c, a, e)) } else { 0int };
    let h = |c: LCell| if is_u_cell(c) == u { fmul(scale(c), coef(shift_lam(p, v, w(c), a, cell_exp(p, c), e), i)) } else { 0int };
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] h(c) % Q() == (xi * f(c)) % Q() by {
        if is_u_cell(c) == u {
            lemma_shift_contract(p, v, x, c, a, e, i);
            let sc = scale(c);
            let xs = xsh(p, v, x, c, a, e);
            let lt = em(ev(sc), em(ev(xi), ev(xs)));
            let rt = em(ev(xi), em(ev(sc), ev(xs)));
            reveal_with_fuel(fe, 3);
            reveal_with_fuel(ie, 3);
            assert(sc * (xi * xs) == xi * (sc * xs)) by (nonlinear_arith);
            lemma_fe_eq(lt, rt);
            lemma_canon_mod(fe(rt));
            lemma_mod_noops(xi, fmul(sc, xs));
        } else {
            assert(xi * 0 == 0);
        }
    }
    lemma_cs_scale(p, xi, f, h);
}

/// The cross polynomials of the honest stack are `x chi_g`.
pub proof fn lemma_cross_contract(p: SpecParams, v: Forms, x: Seq<int>, g: int, e: int, i: int)
    requires grid_ok(p), forms_ok(p, v), 0 <= i <= p.n_vars,
    ensures cross_poly(p, v, honest_stack(p, v, x), g)(e, i) == fmul(coef(x, i), chi(p, v, x, g, e)),
{
    let b = p.omega;
    let bm1 = fpow(p.omega, (m(p) - 1) as nat);
    let th = |c: LCell| cell_theta(p, c);
    let bl = |c: LCell| cell_beta_leg(p, c);
    let xi = coef(x, i);
    if g == 0 {
        lemma_cross_sum_contract(p, v, x, true, th, fneg(1), e, i);
        lemma_cross_sum_contract(p, v, x, false, th, bm1, e, i);
        lemma_fsub_factor(xi, xcs(p, v, x, true, th, fneg(1), e), xcs(p, v, x, false, th, bm1, e));
    } else if g == 1 {
        lemma_cross_sum_contract(p, v, x, true, th, fneg(b), e, i);
    } else if g == 2 {
        lemma_cross_sum_contract(p, v, x, false, th, fneg(b), e, i);
    } else {
        let aa = if g == 3 { bm1 } else { fneg(1) };
        lemma_cross_sum_contract(p, v, x, true, bl, aa, e, i);
        let xc = xcs(p, v, x, true, bl, aa, e);
        let lt = en(em(ev(xi), ev(xc)));
        let rt = em(ev(xi), en(ev(xc)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert(-(xi * xc) == xi * (-xc)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
    }
}

/// A product evaluates to the product of the values:
/// `sum_{t < 2n-1} u^t rawf(A, B, t) = A(u) B(u)`.
pub proof fn lemma_eval_rawf(n: nat, u: int, fa: spec_fn(int) -> int, fb: spec_fn(int) -> int)
    requires n > 0,
    ensures
        fsum((2 * n - 1) as nat, |t: int| fmul(fpow(u, t as nat), rawf(n, fa, fb, t)))
            == fmul(fsum(n, |i: int| fmul(fa(i), fpow(u, i as nat))), fsum(n, |j: int| fmul(fb(j), fpow(u, j as nat)))),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let tt = (2 * n - 1) as nat;
    let ff = |t: int, i: int, j: int| if i + j == t { fmul(fpow(u, t as nat), fmul(fa(i), fb(j))) } else { 0int };
    // Step 1: each term is a double sum.
    let lhs = |t: int| fmul(fpow(u, t as nat), rawf(n, fa, fb, t));
    let mid = |t: int| fsum(n, |i: int| fsum(n, |j: int| ff(t, i, j)));
    assert forall|t: int| 0 <= t < tt implies #[trigger] lhs(t) == mid(t) by {
        let ut = fpow(u, t as nat);
        lemma_rawf_shape(n, fa, fb, t);
        let f = |i: int, j: int| if i + j == t { fmul(fa(i), fb(j)) } else { 0int };
        let h = |i: int, j: int| ff(t, i, j);
        assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] h(i, j) % Q() == (ut * f(i, j)) % Q() by {
            if i + j == t {
                lemma_mod_noops(ut, fmul(fa(i), fb(j)));
                lemma_canon_ops(ut, fmul(fa(i), fb(j)));
                lemma_canon_mod(fmul(ut, fmul(fa(i), fb(j))));
            } else {
                assert(ut * 0 == 0);
            }
        }
        lemma_fsum2_scale(n, n, ut, f, h);
        let x1 = |i: int| fsum(n, |j: int| h(i, j));
        let x2 = |i: int| fsum(n, |j: int| ff(t, i, j));
        assert forall|i: int| #[trigger] x1(i) == x2(i) by {
            assert((|j: int| h(i, j)) =~= (|j: int| ff(t, i, j)));
        }
        assert(x1 =~= x2);
    }
    lemma_fsum_ext(tt, lhs, mid);
    // Step 2: reorder to (i, j, t).
    lemma_sum3_swap12(tt, n, n, ff);
    let g1 = |b: int, a: int, c: int| ff(a, b, c);
    lemma_sum3_swap23(n, tt, n, g1);
    let g2 = |a: int, c: int, b: int| g1(a, b, c);
    // Step 3: the sum over t has one term.
    let pp = |i: int, j: int| fmul(fpow(u, (i + j) as nat), fmul(fa(i), fb(j)));
    let inner = |i: int, j: int| fsum(tt, |t: int| g2(i, j, t));
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] inner(i, j) % Q() == pp(i, j) % Q() by {
        let gt = |t: int| g2(i, j, t);
        assert forall|t: int| 0 <= t < tt && t != i + j implies #[trigger] gt(t) % Q() == 0 by {}
        lemma_fsum_single(tt, i + j, gt);
        assert(gt =~= (|t: int| g2(i, j, t)));
        lemma_eqm_mod(pp(i, j));
    }
    lemma_fsum2_mod(n, n, inner, pp);
    let y1 = |i: int| fsum(n, |j: int| inner(i, j));
    let y2 = |i: int| fsum(n, |j: int| fsum(tt, |t: int| g2(i, j, t)));
    assert forall|i: int| #[trigger] y1(i) == y2(i) by {
        assert((|j: int| inner(i, j)) =~= (|j: int| fsum(tt, |t: int| g2(i, j, t))));
    }
    assert(y1 =~= y2);
    // Step 4: split the power.
    let fa2 = |i: int| fmul(fa(i), fpow(u, i as nat));
    let fb2 = |j: int| fmul(fb(j), fpow(u, j as nat));
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] pp(i, j) % Q() == (fa2(i) * fb2(j)) % Q() by {
        let ui = fpow(u, i as nat);
        let uj = fpow(u, j as nat);
        lemma_fpow_add(u, i as nat, j as nat);
        assert((i + j) as nat == (i as nat) + (j as nat));
        let lt = em(em(ev(ui), ev(uj)), em(ev(fa(i)), ev(fb(j))));
        let rt = em(em(ev(fa(i)), ev(ui)), em(ev(fb(j)), ev(uj)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((ui * uj) * (fa(i) * fb(j)) == (fa(i) * ui) * (fb(j) * uj)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(rt));
        lemma_mod_noops(fa2(i), fb2(j));
    }
    lemma_fsum_prod(n, n, fa2, fb2, pp);
}

/// `rawf(A, B, t) = 0` for `t >= 2n - 1`.
pub proof fn lemma_rawf_high(n: nat, fa: spec_fn(int) -> int, fb: spec_fn(int) -> int, t: int)
    requires t >= 2 * n - 1,
    ensures rawf(n, fa, fb, t) == 0,
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let row = |i: int| fsum(n, |j: int| if i + j == t { fmul(fa(i), fb(j)) } else { 0int });
    assert forall|i: int| 0 <= i < n implies #[trigger] row(i) % Q() == 0 by {
        lemma_fsum_zero(n, |j: int| if i + j == t { fmul(fa(i), fb(j)) } else { 0int });
    }
    lemma_fsum_zero(n, row);
}

/// Division by `P` at `u`: if `T_e + c0 T_(e+n) = 0` for `e < n` and `T_e = 0`
/// from `2n - 1` on, then `P(u) sum_{e < n-1} T_(e+n) u^e = sum_{e < 2n-1} T_e u^e`.
pub proof fn lemma_div_p_eval(n: nat, c0: int, u: int, tf: spec_fn(int) -> int)
    requires
        n > 0,
        forall|e: int| 0 <= e < n ==> fadd(#[trigger] tf(e), fmul(c0, tf(e + n))) == 0,
        forall|e: int| e >= 2 * n - 1 ==> #[trigger] tf(e) == 0,
    ensures
        fmul(fsub(fpow(u, n), c0), fsum((n - 1) as nat, |e: int| fmul(tf(e + n), fpow(u, e as nat))))
            == fsum((2 * n - 1) as nat, |e: int| fmul(tf(e), fpow(u, e as nat))),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let n1 = (n - 1) as nat;
    let all = |e: int| fmul(tf(e), fpow(u, e as nat));
    let hi = |e: int| fmul(tf(e + n), fpow(u, e as nat));
    let hi_full = |e: int| fmul(tf(n + e), fpow(u, (n + e) as nat));
    lemma_fsum_split(n, n1, all, hi_full);
    assert(n + n1 == (2 * n - 1) as nat);
    // The low half: T_e = -c0 T_(e+n).
    let lo2 = |e: int| fmul(fneg(c0), hi(e));
    assert forall|e: int| 0 <= e < n implies #[trigger] all(e) % Q() == lo2(e) % Q() by {
        let te = tf(e);
        let tn = tf(e + n);
        let ue = fpow(u, e as nat);
        // te = -c0 tn mod q.
        lemma_mod_noops(te, fmul(c0, tn));
        lemma_mod_noops(c0, tn);
        assert((te + c0 * tn) % Q() == 0) by {
            lemma_mod_noops(te, c0 * tn);
        }
        let lt = em(ev(te), ev(ue));
        let rt = em(en(ev(c0)), em(ev(tn), ev(ue)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert(ie(lt) == ie(rt) + (te + c0 * tn) * ue) by (nonlinear_arith)
            requires ie(lt) == te * ue, ie(rt) == (-c0) * (tn * ue);
        lemma_fe_eq_mod(lt, rt, te + c0 * tn, ue);
        lemma_canon_mod(fe(lt));
        lemma_canon_mod(fe(rt));
    }
    lemma_fsum_mod(n, all, lo2);
    lemma_fsum_scale(n, fneg(c0), hi, lo2);
    assert(lo2 =~= (|e: int| fmul(fneg(c0), hi(e))));
    // sum_{e < n} hi = sum_{e < n - 1} hi, as T_(2n-1) = 0.
    assert forall|e: int| n1 <= e < n implies #[trigger] hi(e) % Q() == 0 by {
        assert(tf(e + n) == 0);
        lemma_mul_zero_mod(0, fpow(u, e as nat));
    }
    lemma_fsum_extend(n1, n, hi);
    // The high half: u^(n + e) T_(n+e) = u^n (T_(n+e) u^e).
    let un = fpow(u, n);
    assert forall|e: int| 0 <= e < n1 implies #[trigger] hi_full(e) % Q() == (un * hi(e)) % Q() by {
        let ue = fpow(u, e as nat);
        lemma_fpow_add(u, n, e as nat);
        assert((n + e) as nat == n + (e as nat));
        assert(e + n == n + e);
        let t = tf(n + e);
        let lt = em(ev(t), em(ev(un), ev(ue)));
        let rt = em(ev(un), em(ev(t), ev(ue)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert(t * (un * ue) == un * (t * ue)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(rt));
        lemma_mod_noops(un, hi(e));
    }
    lemma_fsum_scale(n1, un, hi, hi_full);
    // Total: (-c0) H + u^n H = (u^n - c0) H.
    let hh = fsum(n1, hi);
    let lt = ea(em(en(ev(c0)), ev(hh)), em(ev(un), ev(hh)));
    let rt = em(es(ev(un), ev(c0)), ev(hh));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert((-c0) * hh + un * hh == (un - c0) * hh) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// `z(x)` at a point: `Z(s) = sum_{e < n} s^e z_e`.
pub open spec fn zev(p: SpecParams, v: Forms, x: Seq<int>, s: int) -> int {
    fsum(p.n, |e: int| fmul(fpow(s, e as nat), dot(v(e), x)))
}

/// `sum_{c in C_U} xi_c y(k_c)` (or over `C_V`).
pub open spec fn csw(p: SpecParams, v: Forms, x: Seq<int>, uu: bool, y: spec_fn(int) -> int) -> int {
    cell_sum(p, |c: LCell| if is_u_cell(c) == uu { fmul(weight(p, v, x, c), y(cell_exp(p, c))) } else { 0int })
}

/// `sum_{c : is_u(c) = uu} scale(c) xi_c u^(k_c)`.
pub open spec fn csx(p: SpecParams, v: Forms, x: Seq<int>, uu: bool, scale: spec_fn(LCell) -> int, u: int) -> int {
    cell_sum(p, |c: LCell| if is_u_cell(c) == uu { fmul(scale(c), fmul(weight(p, v, x, c), fpow(u, cell_exp(p, c) as nat))) } else { 0int })
}

/// `sum_j sigma^s(z)_j u^j = Z(omega^s u)`.
pub proof fn lemma_eval_zsig(p: SpecParams, v: Forms, x: Seq<int>, sv: nat, u: int)
    ensures fsum(p.n, |j: int| fmul(zsig(p, v, x, sv)(j), fpow(u, j as nat))) == zev(p, v, x, fmul(fpow(p.omega, sv), u)),
{
    let w = fpow(p.omega, sv);
    let f = |j: int| fmul(zsig(p, v, x, sv)(j), fpow(u, j as nat));
    let g = |e: int| fmul(fpow(fmul(w, u), e as nat), dot(v(e), x));
    assert forall|j: int| 0 <= j < p.n implies #[trigger] f(j) % Q() == g(j) % Q() by {
        assert((sv * j) as nat == sv * (j as nat)) by (nonlinear_arith) requires j >= 0;
        lemma_fpow_mul_exp(p.omega, sv, j as nat);
        lemma_fpow_base_mul(w, u, j as nat);
        let wj = fpow(w, j as nat);
        let uj = fpow(u, j as nat);
        let zj = dot(v(j), x);
        let lt = em(em(ev(wj), ev(zj)), ev(uj));
        let rt = em(em(ev(wj), ev(uj)), ev(zj));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((wj * zj) * uj == (wj * uj) * zj) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
    }
    lemma_fsum_mod(p.n, f, g);
}

/// `sum_k ucs(k) y(k) = csw(U, y)`.
pub proof fn lemma_eval_ucs(p: SpecParams, v: Forms, x: Seq<int>, y: spec_fn(int) -> int)
    requires grid_ok(p),
    ensures fsum(p.n, |k: int| fmul(ucf(p, v, x)(k), y(k))) == csw(p, v, x, true, y),
{
    let pr = |c: LCell| is_u_cell(c) == true;
    let w = |c: LCell| weight(p, v, x, c);
    lemma_cs_exp_collapse(p, pr, w, y);
    let l1 = |i: int| fmul(cell_sum(p, |c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int }), y(i));
    let l2 = |k: int| fmul(ucf(p, v, x)(k), y(k));
    assert forall|i: int| #[trigger] l1(i) == l2(i) by {
        assert((|c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int })
            =~= (|c: LCell| if is_u_cell(c) && cell_exp(p, c) == i { weight(p, v, x, c) } else { 0int }));
    }
    assert(l1 =~= l2);
    assert((|c: LCell| if pr(c) { fmul(w(c), y(cell_exp(p, c))) } else { 0int })
        =~= (|c: LCell| if is_u_cell(c) == true { fmul(weight(p, v, x, c), y(cell_exp(p, c))) } else { 0int }));
}

/// `sum_k vcs(k) y(k) = csw(V, y)`.
pub proof fn lemma_eval_vcs(p: SpecParams, v: Forms, x: Seq<int>, y: spec_fn(int) -> int)
    requires grid_ok(p),
    ensures fsum(p.n, |k: int| fmul(vcf(p, v, x)(k), y(k))) == csw(p, v, x, false, y),
{
    let pr = |c: LCell| is_u_cell(c) == false;
    let w = |c: LCell| weight(p, v, x, c);
    lemma_cs_exp_collapse(p, pr, w, y);
    let l1 = |i: int| fmul(cell_sum(p, |c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int }), y(i));
    let l2 = |k: int| fmul(vcf(p, v, x)(k), y(k));
    assert forall|i: int| #[trigger] l1(i) == l2(i) by {
        assert((|c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int })
            =~= (|c: LCell| if !is_u_cell(c) && cell_exp(p, c) == i { weight(p, v, x, c) } else { 0int }));
    }
    assert(l1 =~= l2);
    assert((|c: LCell| if pr(c) { fmul(w(c), y(cell_exp(p, c))) } else { 0int })
        =~= (|c: LCell| if is_u_cell(c) == false { fmul(weight(p, v, x, c), y(cell_exp(p, c))) } else { 0int }));
}

/// `sum_k sigma^s(U_w)_k u^k = csw(U, (omega^s u)^k)`.
pub proof fn lemma_eval_ucsig(p: SpecParams, v: Forms, x: Seq<int>, sv: nat, u: int)
    requires grid_ok(p),
    ensures
        fsum(p.n, |k: int| fmul(ucsig(p, v, x, sv)(k), fpow(u, k as nat)))
            == csw(p, v, x, true, |k: int| fpow(fmul(fpow(p.omega, sv), u), k as nat)),
{
    let w = fpow(p.omega, sv);
    let y = |k: int| fpow(fmul(w, u), k as nat);
    lemma_eval_ucs(p, v, x, y);
    let f = |k: int| fmul(ucsig(p, v, x, sv)(k), fpow(u, k as nat));
    let g = |k: int| fmul(ucf(p, v, x)(k), y(k));
    assert forall|k: int| 0 <= k < p.n implies #[trigger] f(k) == g(k) by {
        assert((sv * k) as nat == sv * (k as nat)) by (nonlinear_arith) requires k >= 0;
        lemma_fpow_mul_exp(p.omega, sv, k as nat);
        lemma_fpow_base_mul(w, u, k as nat);
        let wk = fpow(w, k as nat);
        let uk = fpow(u, k as nat);
        let us = ucs(p, v, x, k);
        let lt = em(em(ev(wk), ev(us)), ev(uk));
        let rt = em(ev(us), em(ev(wk), ev(uk)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((wk * us) * uk == us * (wk * uk)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
    }
    lemma_fsum_ext(p.n, f, g);
}

/// One cell of `lemma_eval_xcs`: the sum over `e` is a window of length `n`.
proof fn lemma_eval_xsh(p: SpecParams, v: Forms, x: Seq<int>, c: LCell, sc: int, a: int, u: int)
    requires grid_ok(p), cell_wf(p, c),
    ensures
        fsum((2 * p.n - 1) as nat, |e: int| fmul(fmul(sc, xsh(p, v, x, c, a, e)), fpow(u, e as nat)))
            == fmul(fmul(sc, fmul(weight(p, v, x, c), fpow(u, cell_exp(p, c) as nat))), zev(p, v, x, fmul(a, u))),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    lemma_cell_exp_range(p, c);
    let k = cell_exp(p, c);
    let tt = (2 * p.n - 1) as nat;
    let f = |e: int| fmul(fmul(sc, xsh(p, v, x, c, a, e)), fpow(u, e as nat));
    let g = |j: int| f(k + j);
    assert forall|e: int| 0 <= e < tt && !(k <= e < k + p.n) implies #[trigger] f(e) % Q() == 0 by {
        lemma_mul_zero_mod(0, sc);
        lemma_mul_zero_mod(0, fpow(u, e as nat));
    }
    lemma_fsum_window(tt, k as nat, p.n, f, g);
    let xi = weight(p, v, x, c);
    let uk = fpow(u, k as nat);
    let kk = fmul(sc, fmul(xi, uk));
    let zt = |e: int| fmul(fpow(fmul(a, u), e as nat), dot(v(e), x));
    assert forall|j: int| 0 <= j < p.n implies #[trigger] g(j) % Q() == (kk * zt(j)) % Q() by {
        let aj = fpow(a, j as nat);
        let uj = fpow(u, j as nat);
        let zj = dot(v(j), x);
        assert(k + j - k == j);
        lemma_fpow_add(u, k as nat, j as nat);
        assert((k + j) as nat == (k as nat) + (j as nat));
        lemma_fpow_base_mul(a, u, j as nat);
        let lt = em(em(ev(sc), em(ev(xi), em(ev(aj), ev(zj)))), em(ev(uk), ev(uj)));
        let rt = em(em(ev(sc), em(ev(xi), ev(uk))), em(em(ev(aj), ev(uj)), ev(zj)));
        reveal_with_fuel(fe, 5);
        reveal_with_fuel(ie, 5);
        assert((sc * (xi * (aj * zj))) * (uk * uj) == (sc * (xi * uk)) * ((aj * uj) * zj)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(rt));
        lemma_mod_noops(kk, zt(j));
    }
    lemma_fsum_scale(p.n, kk, zt, g);
}

/// The cross scalars at `u`: `sum_e xcs(e) u^e = Z(a u) csx`.
pub proof fn lemma_eval_xcs(p: SpecParams, v: Forms, x: Seq<int>, uu: bool, scale: spec_fn(LCell) -> int, a: int, u: int)
    requires grid_ok(p),
    ensures
        fsum((2 * p.n - 1) as nat, |e: int| fmul(xcs(p, v, x, uu, scale, a, e), fpow(u, e as nat)))
            == fmul(zev(p, v, x, fmul(a, u)), csx(p, v, x, uu, scale, u)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let tt = (2 * p.n - 1) as nat;
    let gg = |e: int, c: LCell| if is_u_cell(c) == uu { fmul(fmul(scale(c), xsh(p, v, x, c, a, e)), fpow(u, e as nat)) } else { 0int };
    let t1 = |e: int| fmul(xcs(p, v, x, uu, scale, a, e), fpow(u, e as nat));
    let t2 = |e: int| cell_sum(p, |c: LCell| gg(e, c));
    assert forall|e: int| 0 <= e < tt implies #[trigger] t1(e) == t2(e) by {
        let ue = fpow(u, e as nat);
        let f0 = |c: LCell| if is_u_cell(c) == uu { fmul(scale(c), xsh(p, v, x, c, a, e)) } else { 0int };
        let h0 = |c: LCell| gg(e, c);
        assert forall|c: LCell| cell_wf(p, c) implies #[trigger] h0(c) % Q() == (ue * f0(c)) % Q() by {
            if is_u_cell(c) == uu {
                lemma_comm_mod(fmul(scale(c), xsh(p, v, x, c, a, e)), ue);
            } else {
                assert(ue * 0 == 0);
            }
        }
        lemma_cs_scale(p, ue, f0, h0);
        assert(cell_sum(p, f0) * ue == ue * cell_sum(p, f0)) by (nonlinear_arith);
    }
    lemma_fsum_ext(tt, t1, t2);
    lemma_cs_swap(p, tt, gg);
    let za = zev(p, v, x, fmul(a, u));
    let mid = |c: LCell| fsum(tt, |e: int| gg(e, c));
    let f1 = |c: LCell| if is_u_cell(c) == uu { fmul(scale(c), fmul(weight(p, v, x, c), fpow(u, cell_exp(p, c) as nat))) } else { 0int };
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] mid(c) % Q() == (za * f1(c)) % Q() by {
        if is_u_cell(c) == uu {
            lemma_eval_xsh(p, v, x, c, scale(c), a, u);
            assert((|e: int| gg(e, c)) =~= (|e: int| fmul(fmul(scale(c), xsh(p, v, x, c, a, e)), fpow(u, e as nat))));
            lemma_comm_mod(f1(c), za);
        } else {
            lemma_fsum_zero(tt, |e: int| gg(e, c));
            assert(za * 0 == 0);
        }
    }
    lemma_cs_scale(p, za, f1, mid);
}

/// The tie polynomials at `u`: `E_s = sum_{e < 2n-1} tau_s(e) u^e`.
pub open spec fn etie(p: SpecParams, v: Forms, x: Seq<int>, s: int, u: int) -> int {
    fsum((2 * p.n - 1) as nat, |e: int| fmul(tau(p, v, x, s, e), fpow(u, e as nat)))
}

/// The cross polynomials at `u`: `X_g = sum_{e < 2n-1} chi_g(e) u^e`.
pub open spec fn xcross(p: SpecParams, v: Forms, x: Seq<int>, g: int, u: int) -> int {
    fsum((2 * p.n - 1) as nat, |e: int| fmul(chi(p, v, x, g, e), fpow(u, e as nat)))
}

/// `sum_t (r1(t) - r2(t)) u^t = R1(u) - R2(u)` for two products.
proof fn lemma_eval_rawf_sub(n: nat, u: int, a1: spec_fn(int) -> int, b1: spec_fn(int) -> int, a2: spec_fn(int) -> int, b2: spec_fn(int) -> int)
    requires n > 0,
    ensures
        fsum((2 * n - 1) as nat, |e: int| fmul(fsub(rawf(n, a1, b1, e), rawf(n, a2, b2, e)), fpow(u, e as nat)))
            == fsub(fmul(fsum(n, |i: int| fmul(a1(i), fpow(u, i as nat))), fsum(n, |j: int| fmul(b1(j), fpow(u, j as nat)))),
                fmul(fsum(n, |i: int| fmul(a2(i), fpow(u, i as nat))), fsum(n, |j: int| fmul(b2(j), fpow(u, j as nat))))),
{
    let tt = (2 * n - 1) as nat;
    lemma_eval_rawf(n, u, a1, b1);
    lemma_eval_rawf(n, u, a2, b2);
    let f = |t: int| fmul(fpow(u, t as nat), rawf(n, a1, b1, t));
    let g = |t: int| fmul(fpow(u, t as nat), rawf(n, a2, b2, t));
    let h = |e: int| fmul(fsub(rawf(n, a1, b1, e), rawf(n, a2, b2, e)), fpow(u, e as nat));
    assert forall|t: int| 0 <= t < tt implies #[trigger] h(t) % Q() == (f(t) - g(t)) % Q() by {
        let r1 = rawf(n, a1, b1, t);
        let r2 = rawf(n, a2, b2, t);
        let ut = fpow(u, t as nat);
        let lt = em(es(ev(r1), ev(r2)), ev(ut));
        let rt = es(em(ev(ut), ev(r1)), em(ev(ut), ev(r2)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((r1 - r2) * ut == ut * r1 - ut * r2) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(lt));
        lemma_fe_ie(rt);
        lemma_eqm_ops(fmul(ut, r1), ut * r1, fmul(ut, r2), ut * r2);
        lemma_eqm_mod(ut * r1);
        lemma_eqm_mod(ut * r2);
    }
    lemma_fsum_sub(tt, f, g, h);
}

/// The points of `z^o`, `z^+`, `z^-` agree in the spec forms.
pub proof fn lemma_points(p: SpecParams, u: int)
    requires beta_laws(p),
    ensures
        fmul(fpow(p.omega, m(p)), u) == fneg(u),
        fmul(fneg(1), u) == fneg(u),
        fmul(fpow(p.omega, m(p) + 1), u) == fmul(fneg(p.omega), u),
{
    lemma_q_pos();
    let q = Q();
    let l1 = em(ev(q - 1), ev(u));
    let r1 = en(ev(u));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert((q - 1) * u == -u + q * u) by (nonlinear_arith);
    lemma_mod_self_0(q);
    lemma_fe_eq_mod(l1, r1, q, u);
    lemma_small_mod((q - 1) as nat, q as nat);
    lemma_sub_mod_noop(0, 1, q);
    lemma_small_mod(0, q as nat);
    lemma_small_mod(1, q as nat);
    lemma_mod_self_0(q);
    assert(fneg(1) == (-1int) % q);
    assert((-1int) % q == q - 1) by {
        lemma_fundamental_div_mod_converse(-1, q, -1, q - 1);
    }
    // omega^(m+1) = omega (q - 1) = -omega.
    let w = p.omega;
    assert(fpow(w, m(p) + 1) == fmul(w, fpow(w, m(p))));
    let l2 = em(ev(w), ev(q - 1));
    let r2 = en(ev(w));
    assert(w * (q - 1) == -w + q * w) by (nonlinear_arith);
    lemma_fe_eq_mod(l2, r2, q, w);
}

/// The tie polynomials at `u`, as products of the cell sums and `Z`.
pub proof fn lemma_eval_tau(p: SpecParams, v: Forms, x: Seq<int>, s: int, u: int)
    requires grid_ok(p), 1 <= s <= 3,
    ensures ({
        let ua = csw(p, v, x, true, |k: int| fpow(u, k as nat));
        let va = csw(p, v, x, false, |k: int| fpow(u, k as nat));
        let un = csw(p, v, x, true, |k: int| fpow(fmul(fpow(p.omega, m(p) + 1), u), k as nat));
        let zo = zev(p, v, x, fmul(fpow(p.omega, m(p)), u));
        let zp = zev(p, v, x, fmul(fpow(p.omega, m(p) + 1), u));
        let zm = zev(p, v, x, fmul(fpow(p.omega, (m(p) - 1) as nat), u));
        etie(p, v, x, s, u) == if s == 1 { fsub(fmul(ua, zo), fmul(va, zm)) }
            else if s == 2 { fsub(fmul(ua, zp), fmul(un, zm)) }
            else { fsub(fmul(va, zp), fmul(un, zo)) }
    }),
{
    let n = p.n;
    let mm = m(p);
    let mm1 = (m(p) - 1) as nat;
    let mp1 = m(p) + 1;
    let y = |k: int| fpow(u, k as nat);
    let yn = |k: int| fpow(fmul(fpow(p.omega, mp1), u), k as nat);
    lemma_eval_ucs(p, v, x, y);
    lemma_eval_vcs(p, v, x, y);
    lemma_eval_ucsig(p, v, x, mp1, u);
    lemma_fsum_ext(n, |k: int| fmul(ucf(p, v, x)(k), y(k)), |i: int| fmul(ucf(p, v, x)(i), fpow(u, i as nat)));
    lemma_fsum_ext(n, |k: int| fmul(vcf(p, v, x)(k), y(k)), |i: int| fmul(vcf(p, v, x)(i), fpow(u, i as nat)));
    lemma_fsum_ext(n, |k: int| fmul(ucsig(p, v, x, mp1)(k), fpow(u, k as nat)), |i: int| fmul(ucsig(p, v, x, mp1)(i), fpow(u, i as nat)));
    lemma_eval_zsig(p, v, x, mm, u);
    lemma_eval_zsig(p, v, x, mm1, u);
    lemma_eval_zsig(p, v, x, mp1, u);
    if s == 1 {
        lemma_eval_rawf_sub(n, u, ucf(p, v, x), zsig(p, v, x, mm), vcf(p, v, x), zsig(p, v, x, mm1));
    } else if s == 2 {
        lemma_eval_rawf_sub(n, u, ucf(p, v, x), zsig(p, v, x, mp1), ucsig(p, v, x, mp1), zsig(p, v, x, mm1));
    } else {
        lemma_eval_rawf_sub(n, u, vcf(p, v, x), zsig(p, v, x, mp1), ucsig(p, v, x, mp1), zsig(p, v, x, mm));
    }
    let lhs = |e: int| fmul(tau(p, v, x, s, e), fpow(u, e as nat));
    if s == 1 {
        lemma_fsum_ext((2 * n - 1) as nat, lhs,
            |e: int| fmul(fsub(rawf(n, ucf(p, v, x), zsig(p, v, x, mm), e), rawf(n, vcf(p, v, x), zsig(p, v, x, mm1), e)), fpow(u, e as nat)));
    } else if s == 2 {
        lemma_fsum_ext((2 * n - 1) as nat, lhs,
            |e: int| fmul(fsub(rawf(n, ucf(p, v, x), zsig(p, v, x, mp1), e), rawf(n, ucsig(p, v, x, mp1), zsig(p, v, x, mm1), e)), fpow(u, e as nat)));
    } else {
        lemma_fsum_ext((2 * n - 1) as nat, lhs,
            |e: int| fmul(fsub(rawf(n, vcf(p, v, x), zsig(p, v, x, mp1), e), rawf(n, ucsig(p, v, x, mp1), zsig(p, v, x, mm), e)), fpow(u, e as nat)));
    }
}

/// `X_0` at `u`.
proof fn lemma_eval_chi0(p: SpecParams, v: Forms, x: Seq<int>, u: int)
    requires grid_ok(p),
    ensures ({
        let th = |c: LCell| cell_theta(p, c);
        let bm1 = fpow(p.omega, (m(p) - 1) as nat);
        xcross(p, v, x, 0, u) == fsub(fmul(zev(p, v, x, fmul(fneg(1), u)), csx(p, v, x, true, th, u)),
            fmul(zev(p, v, x, fmul(bm1, u)), csx(p, v, x, false, th, u)))
    }),
{
    let tt = (2 * p.n - 1) as nat;
    let bm1 = fpow(p.omega, (m(p) - 1) as nat);
    let th = |c: LCell| cell_theta(p, c);
    let lhs = |e: int| fmul(chi(p, v, x, 0, e), fpow(u, e as nat));
    lemma_eval_xcs(p, v, x, true, th, fneg(1), u);
    lemma_eval_xcs(p, v, x, false, th, bm1, u);
    let f = |e: int| fmul(xcs(p, v, x, true, th, fneg(1), e), fpow(u, e as nat));
    let h = |e: int| fmul(xcs(p, v, x, false, th, bm1, e), fpow(u, e as nat));
    assert forall|e: int| 0 <= e < tt implies #[trigger] lhs(e) % Q() == (f(e) - h(e)) % Q() by {
        let a1 = xcs(p, v, x, true, th, fneg(1), e);
        let a2 = xcs(p, v, x, false, th, bm1, e);
        let ue = fpow(u, e as nat);
        lemma_cong_mul_lin(fsub(a1, a2), a1, a2, ue, false);
        lemma_eqm_mod(a1 - a2);
        lemma_canon_ops(fsub(a1, a2), ue);
        lemma_canon_mod(fmul(fsub(a1, a2), ue));
    }
    lemma_fsum_sub(tt, f, h, lhs);
}

/// `X_1`, `X_2` at `u`.
proof fn lemma_eval_chi12(p: SpecParams, v: Forms, x: Seq<int>, g: int, u: int)
    requires grid_ok(p), g == 1 || g == 2,
    ensures ({
        let th = |c: LCell| cell_theta(p, c);
        xcross(p, v, x, g, u) == fmul(zev(p, v, x, fmul(fneg(p.omega), u)), csx(p, v, x, g == 1, th, u))
    }),
{
    let tt = (2 * p.n - 1) as nat;
    let th = |c: LCell| cell_theta(p, c);
    let lhs = |e: int| fmul(chi(p, v, x, g, e), fpow(u, e as nat));
    lemma_eval_xcs(p, v, x, g == 1, th, fneg(p.omega), u);
    lemma_fsum_ext(tt, lhs, |e: int| fmul(xcs(p, v, x, g == 1, th, fneg(p.omega), e), fpow(u, e as nat)));
}

/// `X_3`, `X_4` at `u`.
proof fn lemma_eval_chi34(p: SpecParams, v: Forms, x: Seq<int>, g: int, u: int)
    requires grid_ok(p), g == 3 || g == 4,
    ensures ({
        let bl = |c: LCell| cell_beta_leg(p, c);
        let aa = if g == 3 { fpow(p.omega, (m(p) - 1) as nat) } else { fneg(1) };
        xcross(p, v, x, g, u) == fneg(fmul(zev(p, v, x, fmul(aa, u)), csx(p, v, x, true, bl, u)))
    }),
{
    let tt = (2 * p.n - 1) as nat;
    let bl = |c: LCell| cell_beta_leg(p, c);
    let aa = if g == 3 { fpow(p.omega, (m(p) - 1) as nat) } else { fneg(1) };
    let lhs = |e: int| fmul(chi(p, v, x, g, e), fpow(u, e as nat));
    lemma_eval_xcs(p, v, x, true, bl, aa, u);
    let f = |e: int| fmul(xcs(p, v, x, true, bl, aa, e), fpow(u, e as nat));
    assert forall|e: int| 0 <= e < tt implies #[trigger] lhs(e) % Q() == (-f(e)) % Q() by {
        let a1 = xcs(p, v, x, true, bl, aa, e);
        let ue = fpow(u, e as nat);
        let lt = em(en(ev(a1)), ev(ue));
        let rt = en(em(ev(a1), ev(ue)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((-a1) * ue == -(a1 * ue)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(lt));
        lemma_fe_ie(rt);
        lemma_eqm_ops(0, 0, f(e), a1 * ue);
        lemma_eqm_mod(a1 * ue);
    }
    lemma_fsum_neg(tt, f, lhs);
}

/// The cross polynomials at `u`, as products of the cell sums and `Z`.
pub proof fn lemma_eval_chi(p: SpecParams, v: Forms, x: Seq<int>, g: int, u: int)
    requires grid_ok(p), 0 <= g < 5,
    ensures ({
        let th = |c: LCell| cell_theta(p, c);
        let bl = |c: LCell| cell_beta_leg(p, c);
        let bm1 = fpow(p.omega, (m(p) - 1) as nat);
        let u1 = csx(p, v, x, true, th, u);
        let v1 = csx(p, v, x, false, th, u);
        let u2 = csx(p, v, x, true, bl, u);
        let zo = zev(p, v, x, fmul(fneg(1), u));
        let zp = zev(p, v, x, fmul(fneg(p.omega), u));
        let zm = zev(p, v, x, fmul(bm1, u));
        xcross(p, v, x, g, u) == if g == 0 { fsub(fmul(zo, u1), fmul(zm, v1)) }
            else if g == 1 { fmul(zp, u1) }
            else if g == 2 { fmul(zp, v1) }
            else if g == 3 { fneg(fmul(zm, u2)) }
            else { fneg(fmul(zo, u2)) }
    }),
{
    if g == 0 {
        lemma_eval_chi0(p, v, x, u);
    } else if g <= 2 {
        lemma_eval_chi12(p, v, x, g, u);
    } else {
        lemma_eval_chi34(p, v, x, g, u);
    }
}

} // verus!
