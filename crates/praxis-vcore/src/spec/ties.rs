//! Stacks, the tie polynomials (Eq. (5)), and the cross polynomials.
//! Lean: Praxis/Stack.lean, Praxis/Dec.lean (`shiftLam`, `crossPoly`).
//! Paper: Section 5.1, Equation (5), Appendix B.1 ("Ties").
//! Rust: weights.rs (`cancellation`, for the honest stack only; see `cancel.rs`).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use vstd::prelude::*;

verus! {

/// A stack: one matrix for each cell. Lean: `Praxis.Stack` (Praxis/Stack.lean).
/// Paper: a stack `W = (W_c)_c` (Section 5.1).
pub type Stack = spec_fn(LCell) -> Mat;

/// A polynomial in `T` with vector coefficients: `(t, i) -> coefficient i of T^t`.
/// Lean: `ℕ → Vec (Fq P) P.N`.
pub type VPoly = spec_fn(int, int) -> int;

/// A polynomial in `T` with matrix coefficients: `t -> M_t`.
/// Lean: `KPoly (Mat (Fq P) P.N) P.n`.
pub type MPoly = spec_fn(int) -> Mat;

/// `sum_{c in C} f(c)` mod q, over Lean's `cellList` order.
/// Lean: `∑ c : Cell P` (Mathlib `Finset.univ.sum`).
pub open spec fn cell_sum(p: SpecParams, f: spec_fn(LCell) -> int) -> int {
    fsum(n_cells(p), |id: int| f(lean_cell_of_id(p, id)))
}

/// The zero matrix.
pub open spec fn mat_zero() -> Mat {
    |i: int, j: int| 0int
}

/// `W_U` at `T^k`: the sum of `W_c` over E and O cells with `k_c = k`.
/// Lean: `Praxis.stackU` (Praxis/Stack.lean). Paper: `W_U` (Section 5.1).
pub open spec fn stack_u(p: SpecParams, w: Stack, k: int) -> Mat {
    |i: int, j: int| cell_sum(p, |c: LCell| if is_u_cell(c) && cell_exp(p, c) == k { w(c)(i, j) } else { 0int })
}

/// `W_V` at `T^(2j)`: the sum of `W_c` over V cells with `k_c = 2j`.
/// Lean: `Praxis.stackV` (Praxis/Stack.lean). Paper: `W_V` (Section 5.1).
pub open spec fn stack_v(p: SpecParams, w: Stack, jj: int) -> Mat {
    |i: int, j: int| cell_sum(p, |c: LCell| if !is_u_cell(c) && cell_exp(p, c) == 2 * jj { w(c)(i, j) } else { 0int })
}

/// `W_U(T) = sum_k W_U,k T^k`. Lean: `Praxis.polyU` (Praxis/Stack.lean).
pub open spec fn poly_u(p: SpecParams, w: Stack) -> MPoly {
    |k: int| stack_u(p, w, k)
}

/// `W_V(T)`, even powers only. Lean: `Praxis.polyV` (Praxis/Stack.lean).
pub open spec fn poly_v(p: SpecParams, w: Stack) -> MPoly {
    |k: int| if k % 2 == 0 { stack_v(p, w, k / 2) } else { mat_zero() }
}

/// `sigma^s` on the forms: `v_e -> omega^(s e) v_e`.
/// Lean: `Praxis.sigma P s v` (Praxis/Kummer.lean) at `V = Vec`.
pub open spec fn sigma_forms(p: SpecParams, s: nat, v: Forms) -> Forms {
    |e: int| vscale(fpow(p.omega, (s * e) as nat), v(e))
}

/// `sigma^s` on a matrix polynomial. Lean: `Praxis.sigma P s` at `V = Mat`.
pub open spec fn sigma_mpoly(p: SpecParams, s: nat, a: MPoly) -> MPoly {
    |e: int| |i: int, j: int| fmul(fpow(p.omega, (s * e) as nat), a(e)(i, j))
}

/// The product of a matrix polynomial and a vector polynomial, no reduction
/// (exponents below `n` on each side).
/// Lean: `Praxis.rawMulMV` (Praxis/Stack.lean).
pub open spec fn raw_mul_mv(p: SpecParams, a: MPoly, b: Forms) -> VPoly {
    |t: int, i: int| fsum(p.n, |x: int| fsum(p.n, |y: int|
        if x + y == t { coef(mat_mulvec(a(x), b(y)), i) } else { 0int }))
}

/// `f - g`. Lean: `Sub` on `ℕ → Vec`.
pub open spec fn vpoly_sub(f: VPoly, g: VPoly) -> VPoly {
    |t: int, i: int| fsub(f(t, i), g(t, i))
}

/// The tie polynomials `t_1, t_2, t_3` of a stack, before reduction mod `P(T)`
/// (`s` in `{1, 2, 3}`):
/// - `t_1 = W_U sigma^m(v) - W_V sigma^(m-1)(v)`,
/// - `t_2 = W_U sigma^(m+1)(v) - sigma^(m+1)(W_U) sigma^(m-1)(v)`,
/// - `t_3 = W_V sigma^(m+1)(v) - sigma^(m+1)(W_U) sigma^m(v)`.
/// Lean: `Praxis.tiePoly` (Praxis/Stack.lean). Paper: Equation (5).
/// Rust: the numerators of `x01`, `x02`, `x03` in `weights::cancellation`
/// (honest stack only).
pub open spec fn tie_poly(p: SpecParams, v: Forms, w: Stack, s: int) -> VPoly {
    let mm = m(p);
    let mm1 = (m(p) - 1) as nat;
    let mp1 = m(p) + 1;
    if s == 1 {
        vpoly_sub(raw_mul_mv(p, poly_u(p, w), sigma_forms(p, mm, v)), raw_mul_mv(p, poly_v(p, w), sigma_forms(p, mm1, v)))
    } else if s == 2 {
        vpoly_sub(
            raw_mul_mv(p, poly_u(p, w), sigma_forms(p, mp1, v)),
            raw_mul_mv(p, sigma_mpoly(p, mp1, poly_u(p, w)), sigma_forms(p, mm1, v)),
        )
    } else {
        vpoly_sub(
            raw_mul_mv(p, poly_v(p, w), sigma_forms(p, mp1, v)),
            raw_mul_mv(p, sigma_mpoly(p, mp1, poly_u(p, w)), sigma_forms(p, mm, v)),
        )
    }
}

/// The stack satisfies the ties: `P(T)` divides `t_1, t_2, t_3`.
/// Lean: `Praxis.Ties` (Praxis/Stack.lean). Paper: the ties (Section 5.1).
pub open spec fn ties(p: SpecParams, v: Forms, w: Stack) -> bool {
    forall|s: int, e: int, i: int|
        1 <= s <= 3 && 0 <= e < p.n && 0 <= i <= p.n_vars ==>
            fadd(#[trigger] tie_poly(p, v, w, s)(e, i), fmul(p.c0, tie_poly(p, v, w, s)(e + p.n, i))) == 0
}

/// The quotient of `t_s` by `P(T)`: `e -> t_s,(e+n)`.
/// Lean: `Praxis.tieQuot` (Praxis/Stack.lean). Paper: `x^0_a` (Equation (6)).
/// Rust: `x01`, `x02`, `x03` of `cancellation` (honest stack, contracted with `w`).
pub open spec fn tie_quot(p: SpecParams, v: Forms, w: Stack, s: int) -> VPoly {
    |e: int, i: int| tie_poly(p, v, w, s)(e + p.n, i)
}

/// The honest stack `W_c = xi_c(x) x x^T`.
/// Lean: `Praxis.honestStack` (Praxis/Stack.lean). Paper: the stack of a
/// witness (Section 5.1).
pub open spec fn honest_stack(p: SpecParams, v: Forms, x: Seq<int>) -> Stack {
    |c: LCell| |i: int, j: int| fmul(weight(p, v, x, c), fmul(coef(x, i), coef(x, j)))
}

/// The key coefficient `(W_c_key)_00`.
/// Lean: `Praxis.keyCoeff` (Praxis/Stack.lean), a sum over the one key cell.
pub open spec fn key_coeff(w: Stack) -> int {
    w(key_cell())(0, 0) % Q()
}

/// Coefficient `T^e` of `T^k (M v)(a T)`: `a^(e-k) M v_(e-k)`.
/// Lean: `Praxis.shiftLam` (Praxis/Dec.lean).
pub open spec fn shift_lam(p: SpecParams, v: Forms, mm: Mat, a: int, k: int, e: int) -> Seq<int> {
    if k <= e && e - k < p.n { vscale(fpow(a, (e - k) as nat), mat_mulvec(mm, v(e - k))) } else { vzero(p.n_vars + 1) }
}

/// `omega^(2 k1)`. Lean: `Praxis.cellTheta` (Praxis/Dec.lean).
pub open spec fn cell_theta(p: SpecParams, c: LCell) -> int {
    fpow(p.omega, (2 * c.k1) as nat)
}

/// `(-omega)^k_leg`. Lean: `Praxis.cellBetaLeg` (Praxis/Dec.lean).
pub open spec fn cell_beta_leg(p: SpecParams, c: LCell) -> int {
    fpow(fneg(p.omega), leg_exp(p, c.leg) as nat)
}

/// A sum over the E/O cells (`u == true`) or the V cells of
/// `scale(c) shiftLam(W_c, a, k_c, e)`, at entry `i`.
pub open spec fn cross_sum(
    p: SpecParams, v: Forms, w: Stack, u: bool, scale: spec_fn(LCell) -> int, a: int, e: int, i: int,
) -> int {
    cell_sum(p, |c: LCell| if is_u_cell(c) == u {
        fmul(scale(c), coef(shift_lam(p, v, w(c), a, cell_exp(p, c), e), i))
    } else { 0int })
}

/// The cross polynomials of a stack, by Lean's `CrossIdx` order `g`:
/// 0 = `c1eps` (`x_1^+`), 1 = `c2eps` (`x_2^+`), 2 = `c3eps` (`x_3^+`),
/// 3 = `c2div` (`x_2^-`), 4 = `c3div` (`x_3^-`).
/// Lean: `Praxis.crossPoly` (Praxis/Dec.lean). Paper: `x^iota_a` (Equation (6)).
/// Rust: `Cancellation::cross` (honest stack, contracted with `w`, Rust order).
pub open spec fn cross_poly(p: SpecParams, v: Forms, w: Stack, g: int) -> VPoly {
    let b = p.omega;
    let bm1 = fpow(p.omega, (m(p) - 1) as nat);
    let th = |c: LCell| cell_theta(p, c);
    let bl = |c: LCell| cell_beta_leg(p, c);
    |e: int, i: int|
        if g == 0 {
            fsub(cross_sum(p, v, w, true, th, fneg(1), e, i), cross_sum(p, v, w, false, th, bm1, e, i))
        } else if g == 1 {
            cross_sum(p, v, w, true, th, fneg(b), e, i)
        } else if g == 2 {
            cross_sum(p, v, w, false, th, fneg(b), e, i)
        } else if g == 3 {
            fneg(cross_sum(p, v, w, true, bl, bm1, e, i))
        } else {
            fneg(cross_sum(p, v, w, true, bl, fneg(1), e, i))
        }
}

} // verus!
