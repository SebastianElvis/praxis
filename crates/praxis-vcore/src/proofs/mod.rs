//! Proofs of the main correctness theorems (milestone W6). Proof functions
//! only; no `assume`, `admit`, `external_body`, or new axiom.
//!
//! The statements are in `theorems`:
//! - `theorem_mask_identity`: the honest ties and the mask identity (Eq. (7)).
//! - `theorem_honest_combination`: Lemma 5.4.
//! - `theorem_search_range`: Lemma 5.5.
//! - `theorem_correctness`, `theorem_correctness_sampler`, `theorem_correctness_rust`: Theorem 5.6.
//!
//! `full` removes the hypothesis `has_quot` (`theorem_correctness_full`,
//! `theorem_correctness_full_rust`). `canc` proves that the cancellation is
//! exact (`theorem_cancel_exact`). `quniq` proves that the quotients of Eq. (4)
//! are unique. `comb` and `comb_*` prove Rust's factored `Comb` equal to Lean's
//! (`theorem_rust_comb`).
pub mod field;
pub mod sums;
pub mod range;
pub mod correct;
pub mod polys;
pub mod qapterm;
pub mod kummer;
pub mod cells;
pub mod ties;
pub mod honest;
pub mod evals;
pub mod mask;
pub mod mask_alg;
pub mod lambda_alg;
pub mod lambda;
pub mod theorems;
pub mod full;
pub mod canc;
pub mod comb;
pub mod comb_main;
pub mod comb_quo;
pub mod quniq;
pub mod comb_canc;
