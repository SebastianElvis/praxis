//! The extension field `F_{q^n} = F_q[T]/(T^n - c0)` and the weights.
//! Lean: Praxis/Kummer.lean, Praxis/Grid.lean (`cellWeight`, `weight`, `wKey`).
//! Paper: Section 5.1. Rust: ext.rs, weights.rs (`weights`, `xi`).
//!
//! An element is its coefficient vector of length `n`.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use vstd::prelude::*;

verus! {

/// Coefficient `t` of the full product of `a` and `b` (indices below `n`).
/// Lean: `Praxis.rawMul` (Praxis/Kummer.lean). Rust: `Ext::mul_full`
/// (as `pmul` in `math/poly.rs`).
pub open spec fn raw_mul_at(n: nat, a: Seq<int>, b: Seq<int>, t: int) -> int {
    fsum(n, |i: int| fsum(n, |j: int| if i + j == t { fmul(coef(a, i), coef(b, j)) } else { 0int }))
}

/// Reduce `p` (degree below `2n`) mod `T^n - c0`: `p_e + c0 p_{e+n}`.
/// Lean: `Praxis.reduceP` (Praxis/Kummer.lean). Paper: Section 5.1.
pub open spec fn reduce_p(n: nat, c0: int, p: spec_fn(int) -> int) -> Seq<int> {
    Seq::new(n, |e: int| fadd(p(e), fmul(c0, p(e + n))))
}

/// The quotient by `T^n` of `p`: `e -> p_{e+n}`.
/// Lean: `Praxis.quotP` (Praxis/Kummer.lean).
pub open spec fn quot_p(n: nat, p: spec_fn(int) -> int) -> spec_fn(int) -> int {
    |e: int| p(e + n)
}

/// `e -> beta^(s e) a_e`. Lean: `Praxis.frob` (Praxis/Kummer.lean).
pub open spec fn frob(beta: int, s: nat, a: Seq<int>) -> Seq<int> {
    Seq::new(a.len(), |e: int| fmul(fpow(beta, (s * e) as nat), a[e]))
}

/// The product in `F_{q^n}`. Lean: `Praxis.kmul` (Praxis/Kummer.lean).
/// Paper: the product of `F_{q^n}` (Section 5.1). Rust: `Ext::mul` (see `ext_mul`).
pub open spec fn kmul(p: SpecParams, a: Seq<int>, b: Seq<int>) -> Seq<int> {
    reduce_p(p.n, p.c0, |t: int| raw_mul_at(p.n, a, b, t))
}

/// The Frobenius power `sigma^s(a)(T) = a(omega^s T)`.
/// Lean: `Praxis.sigma` (Praxis/Kummer.lean). Paper: `sigma^j` (Section 5.1).
/// Rust: `Ext::sigma` (see `rust_sigma`).
pub open spec fn sigma(p: SpecParams, s: nat, a: Seq<int>) -> Seq<int> {
    frob(p.omega, s, a)
}

/// The coefficients of `P(T) = T^n - c0`.
/// Lean: `Praxis.KummerPoly` (Praxis/Kummer.lean). Paper: `P(T)` (Section 5.1).
pub open spec fn kummer_poly(p: SpecParams) -> Seq<int> {
    Seq::new(p.n + 1, |i: int| if i == 0 { fneg(p.c0) } else if i == p.n { 1int } else { 0int })
}

/// Reduce `f` of any length mod `T^n - c0` (`T^(m n + e) = c0^m T^e`).
/// Rust: `Ext::reduce`. Lean: `reduceP` folds two chunks only; both agree
/// for `f.len() <= 2n`.
pub open spec fn ext_reduce(n: nat, c0: int, f: Seq<int>) -> Seq<int> {
    Seq::new(n, |e: int| fsum(((f.len() + n - 1) / (n as int)) as nat, |mm: int| fmul(fpow(c0, mm as nat), coef(f, mm * n + e))))
}

/// The product in `F_{q^n}`, Rust form. Rust: `Ext::mul`.
pub open spec fn ext_mul(p: SpecParams, a: Seq<int>, b: Seq<int>) -> Seq<int> {
    ext_reduce(p.n, p.c0, pmul(a, b))
}

/// `a(x T)`: coefficient `e` times `x^e`. Rust: `Ext::subst_scale`.
/// Lean: `frob x 1` (Praxis/Kummer.lean).
pub open spec fn subst_scale(a: Seq<int>, x: int) -> Seq<int> {
    Seq::new(a.len(), |e: int| fmul(a[e], fpow(x, e as nat)))
}

/// `sigma^j(a) = a(omega^j T)`, Rust form. Rust: `Ext::sigma`.
pub open spec fn rust_sigma(p: SpecParams, a: Seq<int>, j: nat) -> Seq<int> {
    subst_scale(a, fpow(p.omega, j))
}

/// The quotient of an exact division by `P(T)`: `Q_e = f_{e+n}`, `e < n - 1`.
/// Rust: `Ext::div_exact_p` (the `Some` value). Lean: `quotP` on the first
/// `n - 1` exponents.
pub open spec fn div_p_quot(p: SpecParams, f: Seq<int>) -> Seq<int> {
    Seq::new((p.n - 1) as nat, |e: int| coef(f, e + p.n))
}

/// `P(T)` divides `f` (with `f.len() <= 2n - 1`).
/// Rust: `Ext::div_exact_p` returns `Some`. Lean: `reduceP n c0 f = 0`.
pub open spec fn div_p_exact(p: SpecParams, f: Seq<int>) -> bool {
    &&& f.len() <= 2 * p.n - 1
    &&& forall|e: int| 0 <= e < p.n ==> #[trigger] fadd(coef(f, e), fmul(p.c0, coef(div_p_quot(p, f), e))) == 0
}

/// `U(w) = z sigma^(n/2-1)(z)`. Lean: `Praxis.Uw` (Praxis/Kummer.lean, as a
/// whole element). Paper: `U` (Section 5.1). Rust: `weights(...).0`.
pub open spec fn u_elem(p: SpecParams, z: Seq<int>) -> Seq<int> {
    kmul(p, z, sigma(p, (m(p) - 1) as nat, z))
}

/// `V(w) = z sigma^(n/2)(z)`. Lean: `Praxis.Vw` (as a whole element).
/// Paper: `V` (Section 5.1). Rust: `weights(...).1`.
pub open spec fn v_elem(p: SpecParams, z: Seq<int>) -> Seq<int> {
    kmul(p, z, sigma(p, m(p), z))
}

/// Coefficient `k` of `U(w)`. Lean: `Praxis.Uw v x k` (Praxis/Kummer.lean).
pub open spec fn uw(p: SpecParams, z: Seq<int>, k: int) -> int {
    coef(u_elem(p, z), k)
}

/// Coefficient `2j` of `V(w)` (`V` has even powers only).
/// Lean: `Praxis.Vw v x j` (Praxis/Kummer.lean).
pub open spec fn vw(p: SpecParams, z: Seq<int>, j: int) -> int {
    coef(v_elem(p, z), 2 * j)
}

/// The weight `xi_c(w)` of a cell from `z = z(w)`: `U_{k_c}` for E and O
/// cells, `V_{k_c}` for V cells.
/// Lean: `Praxis.cellWeight`, `Praxis.weight` (Praxis/Grid.lean).
/// Paper: `xi_c(w)` (Section 5.1). Rust: `xi` (see `rust_xi`).
pub open spec fn cell_weight(p: SpecParams, z: Seq<int>, c: LCell) -> int {
    if c.leg.kind == KIND_V() { vw(p, z, cell_exp(p, c) / 2) } else { uw(p, z, cell_exp(p, c)) }
}

/// The key weight `xi_key(w) = U_0`. Lean: `Praxis.wKey` (Praxis/Grid.lean).
/// Paper: `xi_key(w)` (Section 5.1). Rust: `xi[0]`.
pub open spec fn w_key(p: SpecParams, z: Seq<int>) -> int {
    uw(p, z, 0)
}

/// The weight of the key cell is the key weight `U_0`.
pub proof fn lemma_key_weight(p: SpecParams, z: Seq<int>)
    requires
        p.k1 > 0,
        p.k2 > 0,
    ensures
        cell_weight(p, z, key_cell()) == w_key(p, z),
        rust_k_c(p, 0) == 0,
        rust_is_u(p, 0),
{
    assert(2 * (p.k1 as int) * 0 == 0);
    assert(cell_exp(p, key_cell()) == 0);
    assert(0int % (p.k1 as int) == 0 && 0int / (p.k1 as int) == 0);
    assert(0int % (p.k2 as int) == 0 && 0int / (p.k2 as int) == 0);
    assert(rust_k_leg(p, 0) == 0);
}

/// `(U, V)`, Rust form. Rust: `weights::weights`.
pub open spec fn rust_u(p: SpecParams, z: Seq<int>) -> Seq<int> {
    ext_mul(p, z, rust_sigma(p, z, (p.n / 2 - 1) as nat))
}

/// Rust: `weights::weights(...).1`.
pub open spec fn rust_v(p: SpecParams, z: Seq<int>) -> Seq<int> {
    ext_mul(p, z, rust_sigma(p, z, p.n / 2))
}

/// The weights of all cells by Rust cell id. Rust: `weights::xi`.
pub open spec fn rust_xi(p: SpecParams, u: Seq<int>, v: Seq<int>) -> Seq<int> {
    Seq::new(n_cells(p), |c: int| if rust_is_u(p, c) { coef(u, rust_k_c(p, c)) } else { coef(v, rust_k_c(p, c)) })
}

} // verus!
