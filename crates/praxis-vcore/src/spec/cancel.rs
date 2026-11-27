//! The cancellation polynomials of a witness, in Rust's scalar form.
//! Lean: Praxis/Stack.lean (`tieQuot`), Praxis/Dec.lean (`crossPoly`) on
//! the honest stack; these are vectors `x * (scalar)`, and Rust keeps only
//! the scalar. Paper: Equation (6), Appendix B.1 ("Cancellation polynomials").
//! Rust: weights.rs (`cancellation`), with Rust cell ids.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::ext::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use vstd::prelude::*;

verus! {

/// `sum_{c : is_u(c) == u, k_c = kc} xi_c f(c)` over Rust cell ids.
pub open spec fn rust_grid_sum(p: SpecParams, xi: Seq<int>, u: bool, f: spec_fn(int) -> int, kc: int) -> int {
    fsum(n_cells(p), |c: int| if rust_is_u(p, c) == u && rust_k_c(p, c) == kc { fmul(coef(xi, c), f(c)) } else { 0int })
}

/// `U_w = sum xi_c T^k_c` over E and O cells. Paper: `U_w` (Appendix B.1).
/// Rust: `u` in `cancellation`.
pub open spec fn cu(p: SpecParams, xi: Seq<int>) -> Seq<int> {
    Seq::new(p.n, |kc: int| rust_grid_sum(p, xi, true, |c: int| 1int, kc))
}

/// `V_w` over V cells. Paper: `V_w`. Rust: `v` in `cancellation`.
pub open spec fn cv(p: SpecParams, xi: Seq<int>) -> Seq<int> {
    Seq::new(p.n, |kc: int| rust_grid_sum(p, xi, false, |c: int| 1int, kc))
}

/// `U'_w`: the terms of `U_w` times `omega^(2 k1)`. Paper: `U'_w`. Rust: `u1`.
pub open spec fn cu1(p: SpecParams, xi: Seq<int>) -> Seq<int> {
    Seq::new(p.n, |kc: int| rust_grid_sum(p, xi, true, |c: int| fpow(p.omega, (2 * rust_split_k1(p, c)) as nat), kc))
}

/// `V'_w`: the terms of `V_w` times `omega^(2 k1)`. Paper: `V'_w`. Rust: `v1`.
pub open spec fn cv1(p: SpecParams, xi: Seq<int>) -> Seq<int> {
    Seq::new(p.n, |kc: int| rust_grid_sum(p, xi, false, |c: int| fpow(p.omega, (2 * rust_split_k1(p, c)) as nat), kc))
}

/// `U''_w`: the terms of `U_w` times `(-omega)^k_leg`. Paper: `U''_w`. Rust: `u2`.
pub open spec fn cu2(p: SpecParams, xi: Seq<int>) -> Seq<int> {
    Seq::new(p.n, |kc: int| rust_grid_sum(p, xi, true, |c: int| fpow(fneg(p.omega), rust_k_leg(p, rust_split_leg(p, c)) as nat), kc))
}

/// `z^-_w = z[-T/omega]`. Paper: `z^-_w` (Appendix B.1). Rust: `z_m`.
/// Lean: `sigma^(m-1)` of `z` (as `-1/omega = omega^(m-1)`).
pub open spec fn z_minus(p: SpecParams, z: Seq<int>) -> Seq<int> {
    subst_scale(z, fneg(finv(p.omega)))
}

/// `z^o_w = z[-T]`. Paper: `z^o_w`. Rust: `z_o`. Lean: `sigma^m` of `z`.
pub open spec fn z_circ(p: SpecParams, z: Seq<int>) -> Seq<int> {
    subst_scale(z, fneg(1))
}

/// `z^+_w = z[-omega T]`. Paper: `z^+_w`. Rust: `z_p`. Lean: `sigma^(m+1)` of `z`.
pub open spec fn z_plus(p: SpecParams, z: Seq<int>) -> Seq<int> {
    subst_scale(z, fneg(p.omega))
}

/// The numerators of `x^0_a` (`a` in `{1, 2, 3}`), before division by `P`:
/// - `U_w z^o - V_w z^-`,
/// - `U_w z^+ - U_w(-omega T) z^-`,
/// - `V_w z^+ - U_w(-omega T) z^o`.
/// Paper: Equation (6). Rust: the arguments of `div_exact_p` in `cancellation`.
/// Lean: `tiePoly` of the honest stack, contracted with `x`.
pub open spec fn x0_num(p: SpecParams, xi: Seq<int>, z: Seq<int>, a: int) -> Seq<int> {
    let u = cu(p, xi);
    let v = cv(p, xi);
    let u_neg = subst_scale(u, fneg(p.omega));
    if a == 1 {
        psub(pmul(u, z_circ(p, z)), pmul(v, z_minus(p, z)))
    } else if a == 2 {
        psub(pmul(u, z_plus(p, z)), pmul(u_neg, z_minus(p, z)))
    } else {
        psub(pmul(v, z_plus(p, z)), pmul(u_neg, z_circ(p, z)))
    }
}

/// `x^0_a = num_a / P` (length `n - 1`). Paper: Equation (6).
/// Rust: `Cancellation::x0[a - 1]`. Lean: `tieQuot` of the honest stack.
pub open spec fn x0(p: SpecParams, xi: Seq<int>, z: Seq<int>, a: int) -> Seq<int> {
    div_p_quot(p, x0_num(p, xi, z, a))
}

/// The three divisions by `P` are exact.
/// Rust: `cancellation` returns `Some`. Lean: `Ties` of the honest stack.
/// Paper: Lemma 5.4 ("the divisions of Equation (6) are exact").
pub open spec fn cancel_exact(p: SpecParams, xi: Seq<int>, z: Seq<int>) -> bool {
    forall|a: int| 1 <= a <= 3 ==> #[trigger] div_p_exact(p, x0_num(p, xi, z, a))
}

/// The cross polynomials, by Rust's `CROSS` index `i`:
/// 0 = `(1,+1)` `U' z^o - V' z^-`, 1 = `(2,+1)` `U' z^+`, 2 = `(2,-1)` `-U'' z^-`,
/// 3 = `(3,+1)` `V' z^+`, 4 = `(3,-1)` `-U'' z^o`.
/// Paper: `x^±_a` (Equation (6)). Rust: `Cancellation::cross[i]`.
/// Lean: `crossPoly` of the honest stack at `rust_cross_to_lean(i)`.
pub open spec fn x_cross(p: SpecParams, xi: Seq<int>, z: Seq<int>, i: int) -> Seq<int> {
    if i == 0 {
        psub(pmul(cu1(p, xi), z_circ(p, z)), pmul(cv1(p, xi), z_minus(p, z)))
    } else if i == 1 {
        pmul(cu1(p, xi), z_plus(p, z))
    } else if i == 2 {
        pneg(pmul(cu2(p, xi), z_minus(p, z)))
    } else if i == 3 {
        pmul(cv1(p, xi), z_plus(p, z))
    } else {
        pneg(pmul(cu2(p, xi), z_circ(p, z)))
    }
}

/// Rust's `CROSS` index to Lean's `CrossIdx` index (`c1eps, c2eps, c3eps,
/// c2div, c3div`). Rust: `weights::CROSS`. Lean: `Praxis.CrossIdx` (Praxis/Published.lean).
pub open spec fn rust_cross_to_lean(i: int) -> int {
    if i == 0 { 0 } else if i == 1 { 1 } else if i == 2 { 3 } else if i == 3 { 2 } else { 4 }
}

/// Lean's `CrossIdx` index to Rust's `CROSS` index.
pub open spec fn lean_cross_to_rust(g: int) -> int {
    if g == 0 { 0 } else if g == 1 { 1 } else if g == 2 { 3 } else if g == 3 { 2 } else { 4 }
}

/// The two cross orders are inverse permutations of `[0, 5)`.
pub proof fn lemma_cross_perm()
    ensures
        forall|i: int| 0 <= i < 5 ==> 0 <= #[trigger] rust_cross_to_lean(i) < 5 && lean_cross_to_rust(rust_cross_to_lean(i)) == i,
        forall|g: int| 0 <= g < 5 ==> 0 <= #[trigger] lean_cross_to_rust(g) < 5 && rust_cross_to_lean(lean_cross_to_rust(g)) == g,
{
}

/// The scalars that `Comb` pairs with the cancellation bases, in Rust's
/// layout: `x^0_1, x^0_2, x^0_3` (each `n - 1`), then the five cross
/// polynomials (each `2n - 1`). Rust: `b_w_scalars` in `decrypt_from`.
/// Paper: `B_w = sum x^iota_{a,e} B^iota_{a,e}` (Figure 10, Comb).
pub open spec fn b_w_scalars(p: SpecParams, xi: Seq<int>, z: Seq<int>) -> Seq<int> {
    x0(p, xi, z, 1) + x0(p, xi, z, 2) + x0(p, xi, z, 3)
        + x_cross(p, xi, z, 0) + x_cross(p, xi, z, 1) + x_cross(p, xi, z, 2)
        + x_cross(p, xi, z, 3) + x_cross(p, xi, z, 4)
}

} // verus!
