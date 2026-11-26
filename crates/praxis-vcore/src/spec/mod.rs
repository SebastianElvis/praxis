//! The spec layer: a transcription of the Lean definitions of Praxis
//! (github.com/psivesely/praxis-lean) into Verus spec functions.
//!
//! All functions here are `spec`. Values are `int`. Field values are taken
//! mod `Q()` (see `math/modq.rs`). Vectors are `Seq<int>` of length `N + 1`.
//! Polynomials are `Seq<int>` of coefficients (index = degree).
//! Parameters are generic (`params::SpecParams`); `params::table4()` gives
//! the Lean values `Params.main`.
//!
//! Each function names its Lean source, the paper item, and the Rust
//! function in `crates/praxis/src/`. `SPEC_ALIGNMENT.md` lists them all and
//! the differences between Lean and Rust.
//!
//! Modules:
//! - `alg`: helpers (inverse, products, vectors, polynomial sums, vanishing polynomials).
//! - `params`: `SpecParams`, `table4`, the validity predicates.
//! - `grid`: legs, cells, exponents, the key cell, Lean and Rust layouts.
//! - `ext`: the extension field `F_q[T]/(T^n - c0)`, `sigma^j`, weights.
//! - `forms`: `R_q`, `phi`, `formVec`, `z(w)`, `z[x]`.
//! - `ties`: stacks, the tie polynomials (Eq. (5)), cross polynomials.
//! - `cancel`: the cancellation polynomials of a witness (Eq. (6)), Rust form.
//! - `qap`: Definition 4.6, interpolation, `Z`, `Z0`, `L_rho`, Eq. (4).
//! - `enc`: the coins and every exponent of `Enc` (Figure 9).
//! - `sampler`: the centered sampler `D_g`, the center `c_w`, `r(w)`.
//! - `dec`: `Comb` (`Lambda`, `Psi`), the search, and `Dec` up to the KDF (Figure 10).

pub mod alg;
pub mod cancel;
pub mod dec;
pub mod enc;
pub mod ext;
pub mod forms;
pub mod grid;
pub mod params;
pub mod qap;
pub mod sampler;
pub mod ties;
