//! The centered sampler `D_g`, the center `c_w`, and `r(w)`.
//! Lean: Praxis/Algebra/Definitions/Sampler.lean, Praxis/Search.lean.
//! Paper: Definition 5.3, Section 5.2, Lemma 5.5.
//! Rust: scheme.rs (`sample_r`, `center`).
use crate::math::modq::*;
use crate::spec::alg::*;
use crate::spec::params::*;
use vstd::prelude::*;

verus! {

/// `centerA = ceil(N (g + 1) / 2)` for widths `G_i = g`.
/// Lean: `Praxis.Algebra.centerA (widths P)` (Sampler.lean, Search.lean).
/// Paper: `ceil(N (g+1) / 2)` (Definition 5.3). Rust: `c` in `sample_r` and `center`.
pub open spec fn center_a(p: SpecParams) -> int {
    ((p.n_vars * (p.g + 1) + 1) as int) / 2
}

/// A draw of the sampler in Lean's encoding: `w1` in `[0, g)` and `w2[i]`
/// in `[0, g)` for `i < N`. Lean: `Praxis.Algebra.GridSample g (widths P)`
/// (Sampler.lean), `Praxis.SearchSample` (Search.lean).
pub open spec fn grid_sample_wf(p: SpecParams, w1: int, w2: Seq<int>) -> bool {
    &&& 0 <= w1 < p.g
    &&& w2.len() == p.n_vars
    &&& forall|i: int| 0 <= i < p.n_vars ==> 0 <= #[trigger] w2[i] < p.g
}

/// `r` from a Lean draw: `r_i = 2 + w2[i-1]` for `i >= 1`,
/// `r_0 = centerA + (2 + w1) - floor(sum_i r_i / 2)`.
/// Lean: `Praxis.Algebra.centeredZ` (Sampler.lean), `Praxis.rInt` (Search.lean).
/// Paper: `D_g` (Definition 5.3).
pub open spec fn centered_z(p: SpecParams, w1: int, w2: Seq<int>) -> Seq<int> {
    let rs = Seq::new(p.n_vars, |i: int| 2 + w2[i]);
    seq![center_a(p) + (2 + w1) - isum(rs) / 2] + rs
}

/// `r` from Rust's draws: `xs[i-1] = r_i` and `r_star`, each in `[2, g + 1]`.
/// Rust: `sample_r` (`r[0] = c + r_star - sum / 2`). Paper: Definition 5.3.
pub open spec fn rust_sample_r(p: SpecParams, r_star: int, xs: Seq<int>) -> Seq<int> {
    seq![center_a(p) + r_star - isum(xs) / 2] + xs
}

/// Rust's draws are in range. Rust: `rng.gen_range(2..=g + 1)`.
pub open spec fn rust_draws_wf(p: SpecParams, r_star: int, xs: Seq<int>) -> bool {
    &&& 2 <= r_star <= p.g + 1
    &&& xs.len() == p.n_vars
    &&& forall|i: int| 0 <= i < p.n_vars ==> 2 <= #[trigger] xs[i] <= p.g + 1
}

/// The Lean and Rust encodings of the sampler give the same `r`, with
/// `r_star = 2 + w1` and `xs[i] = 2 + w2[i]`; the map is a bijection of
/// the draws.
pub proof fn lemma_sampler_map(p: SpecParams, w1: int, w2: Seq<int>)
    requires
        grid_sample_wf(p, w1, w2),
    ensures
        rust_draws_wf(p, 2 + w1, Seq::new(p.n_vars, |i: int| 2 + w2[i])),
        centered_z(p, w1, w2) == rust_sample_r(p, 2 + w1, Seq::new(p.n_vars, |i: int| 2 + w2[i])),
{
}

/// `r(x) = sum_i x_i r_i` over the integers.
/// Lean: `Praxis.rOf` (Praxis/Search.lean). Paper: `r(w)` (Section 5.1).
pub open spec fn r_of(x: Seq<int>, r: Seq<int>) -> int {
    isum(Seq::new(x.len(), |i: int| x[i] * r[i]))
}

/// The weight `wt(x) = sum_{i >= 1} x_i` of an integer vector.
/// Lean: the sum in `Praxis.muX` (Search.lean). Rust: `weight` in `decrypt_from`.
pub open spec fn wt(x: Seq<int>) -> int {
    isum(x.skip(1))
}

/// The center `c_x = floor(centerA + (g+3)/2 (1 + wt(x) - N/2))`, written
/// over the integers as `centerA + floor((g+3)(2 + 2 wt - N) / 4)`.
/// Lean: `Praxis.cX` = `floor(muX x)` (Praxis/Search.lean; `muX` over `ℚ`).
/// Paper: `c_w` (Section 5.2).
pub open spec fn c_x(p: SpecParams, x: Seq<int>) -> int {
    center_a(p) + ((p.g + 3) * (2 + 2 * wt(x) - p.n_vars)) / 4
}

/// The center from the weight. Rust: `scheme::center(n_vars, g, weight)`.
pub open spec fn rust_center(p: SpecParams, weight: int) -> int {
    center_a(p) + ((p.g + 3) * (2 + 2 * weight - p.n_vars)) / 4
}

/// Lean's center and Rust's center agree.
pub proof fn lemma_center_eq(p: SpecParams, x: Seq<int>)
    ensures
        c_x(p, x) == rust_center(p, wt(x)),
{
}

/// The search target `t = r(w) - c_w`.
/// Lean: `rOf (toInt x) (rInt w) - cX (toInt x)` (Praxis/Proofs/Decryption/Correct.lean,
/// the `t` of `findT_spec`). Paper: `t_0 := r(w) - c_w`
/// (proof of Theorem 5.6). Rust: the `t` that `search` returns.
pub open spec fn search_target(p: SpecParams, x: Seq<int>, r: Seq<int>) -> int {
    r_of(x, r) - c_x(p, x)
}

} // verus!
