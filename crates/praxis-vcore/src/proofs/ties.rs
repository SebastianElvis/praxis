//! The tie and cross polynomials of the honest stack: they are `x` times
//! scalar polynomials (`tau`, `chi`), and the honest stack satisfies the
//! ties (`P(T)` divides `t_1, t_2, t_3`).
//! Lean: Praxis/Proofs/Ties/Honest.lean. Paper: Section 5.1 ("the honest
//! stack H(v) satisfies the ties"), Appendix B.1, Equation (6).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::cells::*;
use crate::proofs::field::*;
use crate::proofs::kummer::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use crate::spec::alg::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// Every form is a vector of length `N + 1`, as `forms_of` gives.
pub open spec fn forms_ok(p: SpecParams, v: Forms) -> bool {
    forall|e: int| 0 <= e < p.n ==> (#[trigger] v(e)).len() == p.n_vars + 1
}

/// `sum_{c in C_U, k_c = k} xi_c(x)`, the coefficient `T^k` of `U_w`.
pub open spec fn ucs(p: SpecParams, v: Forms, x: Seq<int>, k: int) -> int {
    cell_sum(p, |c: LCell| if is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int })
}

/// `sum_{c in C_V, k_c = k} xi_c(x)`, the coefficient `T^k` of `V_w`.
pub open spec fn vcs(p: SpecParams, v: Forms, x: Seq<int>, k: int) -> int {
    cell_sum(p, |c: LCell| if !is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int })
}

pub open spec fn ucf(p: SpecParams, v: Forms, x: Seq<int>) -> spec_fn(int) -> int {
    |k: int| ucs(p, v, x, k)
}

pub open spec fn vcf(p: SpecParams, v: Forms, x: Seq<int>) -> spec_fn(int) -> int {
    |k: int| vcs(p, v, x, k)
}

/// `sigma^s(U_w)`: coefficient `k` times `omega^(s k)`.
pub open spec fn ucsig(p: SpecParams, v: Forms, x: Seq<int>, s: nat) -> spec_fn(int) -> int {
    |k: int| fmul(fpow(p.omega, (s * k) as nat), ucs(p, v, x, k))
}

/// `sigma^s(z(x))`: coefficient `y` is `omega^(s y) z_y`.
pub open spec fn zsig(p: SpecParams, v: Forms, x: Seq<int>, s: nat) -> spec_fn(int) -> int {
    |y: int| fmul(fpow(p.omega, (s * y) as nat), dot(v(y), x))
}

/// The scalar tie polynomials of the honest stack: `t_s = x tau_s`.
pub open spec fn tau(p: SpecParams, v: Forms, x: Seq<int>, s: int, t: int) -> int {
    let mm = m(p);
    let mm1 = (m(p) - 1) as nat;
    let mp1 = m(p) + 1;
    if s == 1 {
        fsub(rawf(p.n, ucf(p, v, x), zsig(p, v, x, mm), t), rawf(p.n, vcf(p, v, x), zsig(p, v, x, mm1), t))
    } else if s == 2 {
        fsub(rawf(p.n, ucf(p, v, x), zsig(p, v, x, mp1), t), rawf(p.n, ucsig(p, v, x, mp1), zsig(p, v, x, mm1), t))
    } else {
        fsub(rawf(p.n, vcf(p, v, x), zsig(p, v, x, mp1), t), rawf(p.n, ucsig(p, v, x, mp1), zsig(p, v, x, mm), t))
    }
}

/// A stack entry of the honest form `sc x_i x_j`.
pub open spec fn rank1(x: Seq<int>, mm: Mat, sc: int) -> bool {
    forall|i: int, j: int| #[trigger] mm(i, j) == fmul(sc, fmul(coef(x, i), coef(x, j)))
}

/// `w x = x w` for the weight and a product of entries, mod q.
pub proof fn lemma_comm_mod(wc: int, xx: int)
    ensures fmul(wc, xx) % Q() == (xx * wc) % Q(),
{
    lemma_canon_ops(wc, xx);
    lemma_canon_mod(fmul(wc, xx));
    assert(wc * xx == xx * wc) by (nonlinear_arith);
}

/// `W_U` of the honest stack at `T^k` is `ucs(k) x x^T`.
pub proof fn lemma_stack_u_honest(p: SpecParams, v: Forms, x: Seq<int>, k: int)
    requires grid_ok(p),
    ensures rank1(x, stack_u(p, honest_stack(p, v, x), k), ucs(p, v, x, k)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let w = honest_stack(p, v, x);
    assert forall|i: int, j: int| #[trigger] stack_u(p, w, k)(i, j) == fmul(ucs(p, v, x, k), fmul(coef(x, i), coef(x, j))) by {
        let xx = fmul(coef(x, i), coef(x, j));
        let f0 = |c: LCell| if is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int };
        let h = |c: LCell| if is_u_cell(c) && cell_exp(p, c) == k { w(c)(i, j) } else { 0int };
        assert forall|c: LCell| cell_wf(p, c) implies #[trigger] h(c) % Q() == (xx * f0(c)) % Q() by {
            if is_u_cell(c) && cell_exp(p, c) == k {
                lemma_comm_mod(weight(p, v, x, c), xx);
            } else {
                assert(xx * 0 == 0);
            }
        }
        lemma_cs_scale(p, xx, f0, h);
        assert(xx * ucs(p, v, x, k) == ucs(p, v, x, k) * xx) by (nonlinear_arith);
    }
}

/// `W_V` of the honest stack at `T^k` is `vcs(k) x x^T`.
pub proof fn lemma_poly_v_honest(p: SpecParams, v: Forms, x: Seq<int>, k: int)
    requires grid_ok(p),
    ensures rank1(x, poly_v(p, honest_stack(p, v, x))(k), vcs(p, v, x, k)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let w = honest_stack(p, v, x);
    assert forall|i: int, j: int| #[trigger] poly_v(p, w)(k)(i, j) == fmul(vcs(p, v, x, k), fmul(coef(x, i), coef(x, j))) by {
        let xx = fmul(coef(x, i), coef(x, j));
        let f0 = |c: LCell| if !is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int };
        if k % 2 == 0 {
            let jj = k / 2;
            assert(2 * jj == k);
            let h = |c: LCell| if !is_u_cell(c) && cell_exp(p, c) == 2 * jj { w(c)(i, j) } else { 0int };
            assert forall|c: LCell| cell_wf(p, c) implies #[trigger] h(c) % Q() == (xx * f0(c)) % Q() by {
                if !is_u_cell(c) && cell_exp(p, c) == k {
                    lemma_comm_mod(weight(p, v, x, c), xx);
                } else {
                    assert(xx * 0 == 0);
                }
            }
            lemma_cs_scale(p, xx, f0, h);
            assert(xx * vcs(p, v, x, k) == vcs(p, v, x, k) * xx) by (nonlinear_arith);
        } else {
            assert forall|c: LCell| cell_wf(p, c) implies #[trigger] f0(c) % Q() == 0 by {
                lemma_cell_exp_range(p, c);
            }
            lemma_cs_zero(p, f0);
            lemma_mul_zero_mod(0, xx);
        }
    }
}

/// `sigma^s(W_U)` of the honest stack at `T^k` is `ucsig(k) x x^T`.
pub proof fn lemma_sigma_u_honest(p: SpecParams, v: Forms, x: Seq<int>, s: nat, k: int)
    requires grid_ok(p),
    ensures rank1(x, sigma_mpoly(p, s, poly_u(p, honest_stack(p, v, x)))(k), ucsig(p, v, x, s)(k)),
{
    lemma_stack_u_honest(p, v, x, k);
    let w = honest_stack(p, v, x);
    assert forall|i: int, j: int| #[trigger] sigma_mpoly(p, s, poly_u(p, w))(k)(i, j)
        == fmul(ucsig(p, v, x, s)(k), fmul(coef(x, i), coef(x, j))) by {
        let a = fpow(p.omega, (s * k) as nat);
        let u = ucs(p, v, x, k);
        let xx = fmul(coef(x, i), coef(x, j));
        assert(stack_u(p, w, k)(i, j) == fmul(u, xx));
        let lt = em(ev(a), em(ev(u), ev(xx)));
        let rt = em(em(ev(a), ev(u)), ev(xx));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert(a * (u * xx) == (a * u) * xx) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
    }
}

/// `(M b)_i = x_i sc <b, x>` for `M = sc x x^T`.
pub proof fn lemma_mulvec_rank1(p: SpecParams, x: Seq<int>, mm: Mat, sc: int, b: Seq<int>, i: int)
    requires rank1(x, mm, sc), 0 <= i < b.len(),
    ensures coef(mat_mulvec(mm, b), i) == fmul(coef(x, i), fmul(sc, dot(b, x))),
{
    let xi = coef(x, i);
    let c = fmul(sc, xi);
    let f = |k: int| fmul(b[k], coef(x, k));
    let h = |k: int| fmul(mm(i, k), b[k]);
    assert forall|k: int| 0 <= k < b.len() implies #[trigger] h(k) % Q() == (c * f(k)) % Q() by {
        let xk = coef(x, k);
        assert(mm(i, k) == fmul(sc, fmul(xi, xk)));
        let lt = em(em(ev(sc), em(ev(xi), ev(xk))), ev(b[k]));
        let rt = em(em(ev(sc), ev(xi)), em(ev(b[k]), ev(xk)));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        assert((sc * (xi * xk)) * b[k] == (sc * xi) * (b[k] * xk)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(rt));
        lemma_mod_noops(c, f(k));
    }
    lemma_fsum_scale(b.len(), c, f, h);
    let d = dot(b, x);
    let lt = em(em(ev(sc), ev(xi)), ev(d));
    let rt = em(ev(xi), em(ev(sc), ev(d)));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert((sc * xi) * d == xi * (sc * d)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// `<sigma^s(v)_y, x> = omega^(s y) <v_y, x>`.
pub proof fn lemma_dot_sigma(p: SpecParams, v: Forms, x: Seq<int>, s: nat, y: int)
    ensures dot(sigma_forms(p, s, v)(y), x) == fmul(fpow(p.omega, (s * y) as nat), dot(v(y), x)),
{
    let a = fpow(p.omega, (s * y) as nat);
    let u = v(y);
    let f = |k: int| fmul(u[k], coef(x, k));
    let h = |k: int| fmul(vscale(a, u)[k], coef(x, k));
    assert forall|k: int| 0 <= k < u.len() implies #[trigger] h(k) % Q() == (a * f(k)) % Q() by {
        let lt = em(em(ev(a), ev(u[k])), ev(coef(x, k)));
        let rt = em(ev(a), em(ev(u[k]), ev(coef(x, k))));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((a * u[k]) * coef(x, k) == a * (u[k] * coef(x, k))) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(rt));
        lemma_mod_noops(a, f(k));
    }
    lemma_fsum_scale(u.len(), a, f, h);
}

/// `raw_mul_mv(a, b)(t, i) = x_i rawf(A, B, t)` when each product is `x_i A_x B_y`.
pub proof fn lemma_raw_mv(p: SpecParams, a: MPoly, b: Forms, x: Seq<int>, fa: spec_fn(int) -> int, fb: spec_fn(int) -> int, t: int, i: int)
    requires
        forall|xx: int, yy: int| 0 <= xx < p.n && 0 <= yy < p.n ==>
            #[trigger] coef(mat_mulvec(a(xx), b(yy)), i) == fmul(coef(x, i), fmul(fa(xx), fb(yy))),
    ensures raw_mul_mv(p, a, b)(t, i) == fmul(coef(x, i), rawf(p.n, fa, fb, t)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let n = p.n;
    let xi = coef(x, i);
    let f = |xx: int, yy: int| if xx + yy == t { fmul(fa(xx), fb(yy)) } else { 0int };
    let h = |xx: int, yy: int| if xx + yy == t { coef(mat_mulvec(a(xx), b(yy)), i) } else { 0int };
    assert forall|xx: int, yy: int| 0 <= xx < n && 0 <= yy < n implies #[trigger] h(xx, yy) % Q() == (xi * f(xx, yy)) % Q() by {
        if xx + yy == t {
            lemma_canon_ops(xi, fmul(fa(xx), fb(yy)));
            lemma_canon_mod(fmul(xi, fmul(fa(xx), fb(yy))));
            lemma_mod_noops(xi, fmul(fa(xx), fb(yy)));
        } else {
            assert(xi * 0 == 0);
        }
    }
    lemma_fsum2_scale(n, n, xi, f, h);
    lemma_rawf_shape(n, fa, fb, t);
    let x1 = |xx: int| fsum(n, |yy: int| h(xx, yy));
    let x2 = |xx: int| fsum(n, |yy: int| if xx + yy == t { coef(mat_mulvec(a(xx), b(yy)), i) } else { 0int });
    assert forall|xx: int| #[trigger] x1(xx) == x2(xx) by {
        assert((|yy: int| h(xx, yy)) =~= (|yy: int| if xx + yy == t { coef(mat_mulvec(a(xx), b(yy)), i) } else { 0int }));
    }
    assert(x1 =~= x2);
}


/// One raw product of a tie polynomial of the honest stack.
pub proof fn lemma_raw_part(p: SpecParams, v: Forms, x: Seq<int>, a: MPoly, fa: spec_fn(int) -> int, sv: nat, t: int, i: int)
    requires
        forms_ok(p, v),
        0 <= i <= p.n_vars,
        forall|xx: int| 0 <= xx < p.n ==> rank1(x, #[trigger] a(xx), fa(xx)),
    ensures
        raw_mul_mv(p, a, sigma_forms(p, sv, v))(t, i) == fmul(coef(x, i), rawf(p.n, fa, zsig(p, v, x, sv), t)),
{
    let b = sigma_forms(p, sv, v);
    let fb = zsig(p, v, x, sv);
    assert forall|xx: int, yy: int| 0 <= xx < p.n && 0 <= yy < p.n implies
        #[trigger] coef(mat_mulvec(a(xx), b(yy)), i) == fmul(coef(x, i), fmul(fa(xx), fb(yy))) by {
        assert(v(yy).len() == p.n_vars + 1);
        lemma_mulvec_rank1(p, x, a(xx), fa(xx), b(yy), i);
        lemma_dot_sigma(p, v, x, sv, yy);
    }
    lemma_raw_mv(p, a, b, x, fa, fb, t, i);
}

/// `x a - x b = x (a - b)`.
pub proof fn lemma_fsub_factor(xi: int, a: int, b: int)
    ensures fsub(fmul(xi, a), fmul(xi, b)) == fmul(xi, fsub(a, b)),
{
    let lt = es(em(ev(xi), ev(a)), em(ev(xi), ev(b)));
    let rt = em(ev(xi), es(ev(a), ev(b)));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert(xi * a - xi * b == xi * (a - b)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// The tie polynomials of the honest stack are `x tau_s`.
pub proof fn lemma_tie_contract(p: SpecParams, v: Forms, x: Seq<int>, s: int, t: int, i: int)
    requires grid_ok(p), forms_ok(p, v), 1 <= s <= 3, 0 <= i <= p.n_vars,
    ensures tie_poly(p, v, honest_stack(p, v, x), s)(t, i) == fmul(coef(x, i), tau(p, v, x, s, t)),
{
    let w = honest_stack(p, v, x);
    let mm = m(p);
    let mm1 = (m(p) - 1) as nat;
    let mp1 = m(p) + 1;
    assert forall|xx: int| 0 <= xx < p.n implies rank1(x, #[trigger] poly_u(p, w)(xx), ucf(p, v, x)(xx)) by {
        lemma_stack_u_honest(p, v, x, xx);
    }
    assert forall|xx: int| 0 <= xx < p.n implies rank1(x, #[trigger] poly_v(p, w)(xx), vcf(p, v, x)(xx)) by {
        lemma_poly_v_honest(p, v, x, xx);
    }
    assert forall|xx: int| 0 <= xx < p.n implies rank1(x, #[trigger] sigma_mpoly(p, mp1, poly_u(p, w))(xx), ucsig(p, v, x, mp1)(xx)) by {
        lemma_sigma_u_honest(p, v, x, mp1, xx);
    }
    let xi = coef(x, i);
    if s == 1 {
        lemma_raw_part(p, v, x, poly_u(p, w), ucf(p, v, x), mm, t, i);
        lemma_raw_part(p, v, x, poly_v(p, w), vcf(p, v, x), mm1, t, i);
        lemma_fsub_factor(xi, rawf(p.n, ucf(p, v, x), zsig(p, v, x, mm), t), rawf(p.n, vcf(p, v, x), zsig(p, v, x, mm1), t));
    } else if s == 2 {
        lemma_raw_part(p, v, x, poly_u(p, w), ucf(p, v, x), mp1, t, i);
        lemma_raw_part(p, v, x, sigma_mpoly(p, mp1, poly_u(p, w)), ucsig(p, v, x, mp1), mm1, t, i);
        lemma_fsub_factor(xi, rawf(p.n, ucf(p, v, x), zsig(p, v, x, mp1), t), rawf(p.n, ucsig(p, v, x, mp1), zsig(p, v, x, mm1), t));
    } else {
        lemma_raw_part(p, v, x, poly_v(p, w), vcf(p, v, x), mp1, t, i);
        lemma_raw_part(p, v, x, sigma_mpoly(p, mp1, poly_u(p, w)), ucsig(p, v, x, mp1), mm, t, i);
        lemma_fsub_factor(xi, rawf(p.n, vcf(p, v, x), zsig(p, v, x, mp1), t), rawf(p.n, ucsig(p, v, x, mp1), zsig(p, v, x, mm), t));
    }
}

} // verus!
