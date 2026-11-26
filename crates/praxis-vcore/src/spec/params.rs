//! Parameters. Lean: Praxis/Params.lean, Praxis/Constants.lean.
//! Paper: Sections 5.1, 5.2, Table 4. Rust: params.rs.
use crate::math::modq::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The parameters of one instance. They are generic; `table4()` gives
/// the values of Table 4.
///
/// Lean: `Praxis.Params` (Praxis/Params.lean). Paper: Table 4.
/// Rust: `params::Params`. Field map (Lean name, Rust name):
/// - `n_vars`: `N`, `n_vars()`. Number of unknowns.
/// - `n_c`: `gatesMax`, `n_constraints()`. Number of constraints.
/// - `nu`: `U`, `nu`. Coset size. Lean has `productsMax = U - 1`.
/// - `n`: `n`, `n`. Number of forms, degree of `T^n - c0`.
/// - `c0`: `c0`, `c0`.
/// - `omega`: `beta`, `omega`. `c0^((q-1)/n)`, of order `n`.
/// - `k1`, `k2`: `K1`, `K2`, `k1`, `k2`.
/// - `d_r`: `d`, `d_r`. Degree of `R_q = F_q[Y]/(Y^d + 1)`.
/// - `k`: `rows`, `k`. Rows of the MSIS matrix.
/// - `ell`: `cols`, `ell`. Columns of the MSIS matrix (column 0 not counted).
/// - `g`: `g`, `g`. Range of the sampler.
/// - `j`: `Mq`, `j`. Number `J` of quotient chunks.
/// - `delta`: `E1`, `delta`. Chunk length `Delta`.
/// - `j2`: `Wr`, `j2`. Number `J'` of remainder chunks.
/// - `delta2`: `U * E1p`, `delta2`. Chunk length `Delta'`.
pub struct SpecParams {
    pub n_vars: nat,
    pub n_c: nat,
    pub nu: nat,
    pub n: nat,
    pub c0: int,
    pub omega: int,
    pub k1: nat,
    pub k2: nat,
    pub d_r: nat,
    pub k: nat,
    pub ell: nat,
    pub g: nat,
    pub j: nat,
    pub delta: nat,
    pub j2: nat,
    pub delta2: nat,
}

/// The values of Table 4. Lean: `Praxis.Params.main` (Praxis/Params.lean),
/// with the constants of Praxis/Constants.lean. Paper: Table 4.
/// Rust: `Params::new(shape, &Preset::lambda100())` with shape
/// `(391693, 1694, 2047)` (test `lambda100_matches_table4`).
pub open spec fn table4() -> SpecParams {
    SpecParams {
        n_vars: 391693,
        n_c: 1694,
        nu: 2048,
        n: 4608,
        c0: 5,
        omega: 15455056031545522072329890326622223210121953105925913337013641664433101999706int,
        k1: 192,
        k2: 12,
        d_r: 64,
        k: 71,
        ell: 6121,
        g: 1736375024658487,
        j: 11,
        delta: 351001,
        j2: 11,
        delta2: 315392,
    }
}

/// `m = n / 2`. Lean: `Params.m`. Rust: `n / 2`.
pub open spec fn m(p: SpecParams) -> nat {
    p.n / 2
}

/// Number of evaluation points `D = N + 2 + nu n_c`.
/// Lean: `Params.D` (with `D_eq`). Paper: Definition 4.6. Rust: `Params::d`.
pub open spec fn d_pts(p: SpecParams) -> nat {
    p.n_vars + 2 + p.nu * p.n_c
}

/// `productsMax = nu - 1`, the products a coset can hold.
/// Lean: `Params.productsMax` (with `products : productsMax + 1 = U`).
/// Rust: none (Rust keeps `F_max` of the shape, `F_max < nu`).
pub open spec fn products_max(p: SpecParams) -> nat {
    (p.nu - 1) as nat
}

/// `E1p = Delta' / nu`, so that `Delta' = U E1p`.
/// Lean: `Params.E1p`. Rust: `delta2 / nu`.
pub open spec fn e1p(p: SpecParams) -> nat {
    p.delta2 / p.nu
}

/// The search bound `B = (N + 1)(g + 1)`.
/// Lean: `Params.tBound` (with `tBound_eq`). Paper: Section 5.2.
/// Rust: `Params::search_bound`.
pub open spec fn t_bound(p: SpecParams) -> nat {
    (p.n_vars + 1) * (p.g + 1)
}

/// Number of right legs `3 K2`. Lean: `legCount` (Praxis/Published.lean).
/// Rust: `Params::n_legs`, `Grid::n_legs`.
pub open spec fn n_legs(p: SpecParams) -> nat {
    3 * p.k2
}

/// Number of cells `K1 3 K2 = 3n/2`. Lean: `cellCount` (Praxis/Published.lean).
/// Rust: `Params::n_cells`, `Grid::n_cells`.
pub open spec fn n_cells(p: SpecParams) -> nat {
    p.k1 * n_legs(p)
}

/// `omega = c0^((q-1)/n)`, `omega` of order `n`, `omega^m = -1`.
/// Lean: `Praxis.BetaLaws` (Praxis/Kummer.lean). Paper: Section 5.1.
/// Rust: `Params::new` (`omega = c0.pow(e)`) and test `lambda100_matches_table4`.
pub open spec fn beta_laws(p: SpecParams) -> bool {
    &&& p.n > 0
    &&& p.omega == fpow(p.c0, ((Q() - 1) / (p.n as int)) as nat)
    &&& p.omega % Q() == p.omega
    &&& fpow(p.omega, p.n) == 1
    &&& forall|i: nat| 0 < i < p.n ==> #[trigger] fpow(p.omega, i) != 1
    &&& fpow(p.omega, m(p)) == Q() - 1
}

/// `x` is prime.
pub open spec fn is_prime(x: nat) -> bool {
    x > 1 && forall|d: nat| 1 < d < x ==> #[trigger] (x % d) != 0
}

/// `T^n - c0` is irreducible over `F_q` by the Kummer criterion: `c0` is
/// not a `pf`-th power for every prime `pf` that divides `n`.
/// Lean: `Praxis.KummerIrreducible` (Praxis/Kummer.lean; proved for
/// `Params.main` in Praxis/KummerIrr.lean). Rust: the loop over
/// `prime_factors(n)` in `Params::new`.
pub open spec fn kummer_irreducible(p: SpecParams) -> bool {
    forall|pf: nat|
        is_prime(pf) && #[trigger] (p.n % pf) == 0 ==> fpow(p.c0, ((Q() - 1) / (pf as int)) as nat) != 1
}

/// The conditions of Lean's `Params.Valid` on these fields.
/// Lean: `Praxis.Params.Valid` (Praxis/Params.lean). Fields that Rust does
/// not carry (`labelBits`, `nameBits`, `reserved`) are left out.
pub open spec fn lean_valid(p: SpecParams) -> bool {
    // pos
    &&& p.n_vars > 0 && p.n_c > 0 && p.nu > 0 && p.n > 0 && p.d_r > 0 && p.k > 0
    &&& p.ell > 0 && p.k1 > 0 && p.k2 > 0 && p.j > 0 && p.j2 > 0 && p.g > 0
    // n_eq, n_dvd
    &&& p.n % 2 == 0
    &&& (Q() - 1) % (p.n as int) == 0
    // rows_eq
    &&& p.n == p.d_r * (p.k + 1)
    // cols_ge, cols_lt
    &&& p.n_vars <= p.ell * p.d_r
    &&& p.ell * p.d_r < p.n_vars + p.d_r
    // legs
    &&& p.k1 * p.k2 == m(p)
    // quot_cover
    &&& d_pts(p) <= p.delta * p.j
    // rem_cover, with Delta' = U E1p
    &&& p.delta2 == p.nu * e1p(p)
    &&& e1p(p) * p.j2 == p.n_c
    // U_dvd
    &&& (Q() - 1) % (p.nu as int) == 0
    // g_odd
    &&& p.g % 2 == 1
    // tBound_lt
    &&& 2 * t_bound(p) + 1 < Q()
}

/// `x` is a power of two.
pub open spec fn is_pow2(x: nat) -> bool {
    exists|e: nat| x == #[trigger] pow2(e)
}

/// `ceil(log2 x)` (0 for `x <= 1`).
/// Rust: `d.next_power_of_two().trailing_zeros()` in `Params::new`.
pub open spec fn clog2(x: nat) -> nat
    decreases x,
{
    if x <= 1 { 0 } else { 1 + clog2(((x + 1) / 2) as nat) }
}

/// `log2 |H|` with `|H| = 2^ceil(log2 D)`. Rust: `Params::log_h`.
pub open spec fn log_h(p: SpecParams) -> nat {
    clog2(d_pts(p))
}

/// The checks of Rust's `Params::new` on these fields, for a shape with
/// `F_max` products at most. Rust: `params::Params::new`.
pub open spec fn rust_valid(p: SpecParams, f_max: nat) -> bool {
    &&& p.n_vars > 0 && p.n_c > 0 && f_max > 0
    // nu = (F_max + 1).next_power_of_two()
    &&& is_pow2(p.nu) && f_max + 1 <= p.nu && (p.nu == 1 || p.nu < 2 * (f_max + 1))
    // log_h <= TWO_ADICITY = 28
    &&& log_h(p) <= 28
    // d_R a power of two, 2 d_R | q - 1
    &&& is_pow2(p.d_r) && 2 * p.d_r <= pow2(28)
    &&& p.n == (p.k + 1) * p.d_r
    &&& p.n % 2 == 0
    &&& (Q() - 1) % (p.n as int) == 0
    &&& kummer_irreducible(p)
    &&& p.omega == fpow(p.c0, ((Q() - 1) / (p.n as int)) as nat)
    &&& p.k1 * p.k2 * 2 == p.n
    &&& p.g >= 1
    // B < 2^126 (leading_zeros >= 2 of a u128)
    &&& t_bound(p) < pow2(126)
    // (P1)
    &&& p.n <= d_pts(p)
    &&& p.j >= 1 && p.j2 >= 1
    &&& p.delta == (d_pts(p) + p.j - 1) / (p.j as int)
    &&& p.j * p.delta <= d_pts(p) + p.n
    &&& p.n_c % p.j2 == 0
    &&& p.delta2 == p.nu * p.n_c / p.j2
    &&& p.ell == (p.n_vars + p.d_r - 1) / (p.d_r as int)
}

/// Table 4 meets the arithmetic conditions of `lean_valid` that do not
/// need `q` to be factored.
pub proof fn lemma_table4_arith()
    ensures
        d_pts(table4()) == 3861007,
        m(table4()) == 2304,
        e1p(table4()) == 154,
        n_cells(table4()) == 6912,
        table4().n == table4().d_r * (table4().k + 1),
        table4().n_vars <= table4().ell * table4().d_r,
        table4().ell * table4().d_r < table4().n_vars + table4().d_r,
        table4().k1 * table4().k2 == m(table4()),
        d_pts(table4()) <= table4().delta * table4().j,
        table4().delta2 == table4().nu * e1p(table4()),
        e1p(table4()) * table4().j2 == table4().n_c,
        table4().g % 2 == 1,
        2 * t_bound(table4()) + 1 < Q(),
        table4().delta == (d_pts(table4()) + table4().j - 1) / (table4().j as int),
        table4().j * table4().delta <= d_pts(table4()) + table4().n,
        table4().delta2 == table4().nu * table4().n_c / table4().j2,
        table4().ell == (table4().n_vars + table4().d_r - 1) / (table4().d_r as int),
{
    assert(2 * t_bound(table4()) + 1 < Q()) by (compute);
    assert(table4().delta == (d_pts(table4()) + table4().j - 1) / (table4().j as int)) by (compute);
    assert(table4().delta2 == table4().nu * table4().n_c / table4().j2) by (compute);
    assert(table4().ell == (table4().n_vars + table4().d_r - 1) / (table4().d_r as int)) by (compute);
    assert(e1p(table4()) == 154) by (compute);
}

} // verus!
