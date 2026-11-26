//! The MSIS matrix over `R_q = F_q[Y]/(Y^d + 1)` and its `n` forms.
//! Lean: Praxis/Forms.lean, Praxis/Kummer.lean (`zOf`, `lam`).
//! Paper: Definition 5.1, Section 5.1. Rust: ring.rs.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::ext::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use vstd::prelude::*;

verus! {

/// The form matrix: entry `(rho, None)` is column 0 (`a*_rho`) and entry
/// `(rho, Some(j))` is column `j + 1`, for rows `rho < k` and `j < ell`.
/// Each entry is an element of `R_q` (`d` coefficients).
/// Lean: `Praxis.FormMatrix` (Praxis/Forms.lean). Paper: the matrix `M`
/// (Definition 5.1). Rust: `ring::Matrix` (see `rust_entry`).
pub type FormMat = spec_fn(int, Option<int>) -> Seq<int>;

/// The forms `v_e` for `e < n`, each a vector of length `N + 1`.
/// Lean: `Fin P.n → Vec (Fq P) P.N`. Paper: `phi_e`.
pub type Forms = spec_fn(int) -> Seq<int>;

/// Entry `(i, j)` of Rust's matrix (`i` in `[1, k]`, `j` in `[0, ell]`).
/// Rust: `Matrix::entry(i, j)` = `H_seed(seed, i, j)`.
pub open spec fn rust_entry(a: FormMat, i: int, j: int) -> Seq<int> {
    a(i - 1, if j == 0 { None } else { Some(j - 1) })
}

/// Coefficient `i` of an element of `R_q` (0 outside `[0, d)`).
/// Lean: `Praxis.rqCoeff` (Praxis/Forms.lean).
pub open spec fn rq_coeff(d: nat, a: Seq<int>, i: int) -> int {
    if 0 <= i < d { coef(a, i) } else { 0 }
}

/// The negacyclic product in `R_q = F_q[Y]/(Y^d + 1)`.
/// Lean: `Praxis.rqMul` (Praxis/Forms.lean). Paper: `R_q` (Definition 5.1).
/// Rust: the inner loops of `Matrix::forms_eval` (`acc += m Y^t`).
pub open spec fn rq_mul(d: nat, a: Seq<int>, b: Seq<int>) -> Seq<int> {
    Seq::new(d, |i: int| fsum(d, |j: int| fsum(d, |k: int|
        if j + k == i { fmul(coef(a, j), coef(b, k)) }
        else if j + k == i + d { fneg(fmul(coef(a, j), coef(b, k))) }
        else { 0int })))
}

/// The ring element of slot `j` of `x`: coefficient `s` is `x[1 + d j + s]`
/// (0 past `N`). Lean: `Praxis.slotPoly` (Praxis/Forms.lean).
/// Paper: `w_hat_j` (Definition 5.1). Rust: `idx = (j-1) d + t + 1` in
/// `Matrix::forms_eval` (Rust `j` is Lean `j + 1`).
pub open spec fn slot_poly(p: SpecParams, x: Seq<int>, j: int) -> Seq<int> {
    Seq::new(p.d_r, |s: int| if 1 + p.d_r * j + s < p.n_vars + 1 { coef(x, 1 + p.d_r * j + s) } else { 0int })
}

/// The form `phi_e(x)`. Block 0 is `x_0` then zeros. Block `rho + 1` is
/// coefficient `e mod d` of `x_0 a*_rho + sum_j M_{rho,j} w_hat_j`.
/// Lean: `Praxis.phi` (Praxis/Forms.lean). Paper: Definition 5.1.
/// Rust: entry `e` of `Matrix::forms_eval` / `forms_eval_bool`.
pub open spec fn phi(p: SpecParams, a: FormMat, e: int, x: Seq<int>) -> int {
    let d = p.d_r as int;
    if e / d == 0 {
        if e % d == 0 { coef(x, 0) } else { 0 }
    } else if e / d - 1 < p.k {
        let rho = e / d - 1;
        fadd(
            fmul(coef(x, 0), rq_coeff(p.d_r, a(rho, None), e % d)),
            fsum(p.ell, |j: int| rq_coeff(p.d_r, rq_mul(p.d_r, a(rho, Some(j)), slot_poly(p, x, j)), e % d)),
        )
    } else {
        0
    }
}

/// The coefficient vector of `phi_e`. Lean: `Praxis.formVec` (Praxis/Forms.lean).
/// Paper: `phi_e` as a vector. Rust: not stored (ring.rs header).
pub open spec fn form_vec(p: SpecParams, a: FormMat, e: int) -> Seq<int> {
    Seq::new(p.n_vars + 1, |c: int| phi(p, a, e, unit_vec(p.n_vars + 1, c)))
}

/// All forms. Lean: `Praxis.formsOf` (Praxis/Enc.lean) after `formsAt`.
/// Paper: `(phi_e)_e ← Forms(M)` (Figure 9, Line 1).
pub open spec fn forms_of(p: SpecParams, a: FormMat) -> Forms {
    |e: int| form_vec(p, a, e)
}

/// `z(x) = (v_e . x)_e`, the `n` coefficients of `z(w) = sum_e phi_e(w) T^e`.
/// Lean: `Praxis.zOf` (Praxis/Kummer.lean). Paper: `z(w)` (Section 5.1).
/// Rust: `Matrix::forms_eval` (see `z_w`).
pub open spec fn z_of(p: SpecParams, v: Forms, x: Seq<int>) -> Seq<int> {
    Seq::new(p.n, |e: int| dot(v(e), x))
}

/// `z(w)` evaluated by the forms directly. Rust: `Matrix::forms_eval`,
/// `Matrix::forms_eval_bool`. Lean: `phi A e x`; it equals `zOf (formVec A) x`
/// by linearity of `phi`.
pub open spec fn z_w(p: SpecParams, a: FormMat, x: Seq<int>) -> Seq<int> {
    Seq::new(p.n, |e: int| phi(p, a, e, x))
}

/// The substituted vector `z[s] = sum_e s^e v_e`.
/// Lean: `Praxis.lam` (Praxis/Kummer.lean). Paper: `z[x]` (Figure 9, Line 6).
/// Rust: `Matrix::forms_subst`.
pub open spec fn lam(p: SpecParams, v: Forms, s: int) -> Seq<int> {
    Seq::new(p.n_vars + 1, |i: int| fsum(p.n, |e: int| fmul(fpow(s, e as nat), coef(v(e), i))))
}

/// The weight `xi_c(x)` of a cell. Lean: `Praxis.weight` (Praxis/Grid.lean).
/// Paper: `xi_c(w)`. Rust: `xi(grid, u, v)[c]`.
pub open spec fn weight(p: SpecParams, v: Forms, x: Seq<int>, c: LCell) -> int {
    cell_weight(p, z_of(p, v, x), c)
}

/// The key weight. Lean: `Praxis.wKey` (Praxis/Grid.lean). Paper: `xi_key(w)`.
/// Rust: `xi[0]` in `decrypt_from`.
pub open spec fn w_key_of(p: SpecParams, v: Forms, x: Seq<int>) -> int {
    w_key(p, z_of(p, v, x))
}

} // verus!
