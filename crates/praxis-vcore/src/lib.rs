//! The Verus-verified core of Praxis.
//!
//! Every function in this crate sits inside `verus!` and carries a
//! specification. `cargo verus verify -p praxis-vcore` checks all proofs.
//! The `praxis` crate calls these functions; see `VERIFICATION.md`.
//!
//! Layout:
//! - `math`: spec functions on mathematical integers (arithmetic mod q and
//!   mod p, sums, polynomials) and their lemmas.
//! - `field`: exec field elements in Montgomery form (`Fr` mod q, `Fq` mod p,
//!   `Fq2`), constant-time masks, and the scalar recoding (W2).
//! - `spec`: the transcription of the Lean definitions (W1).
//! - `params_exec`: the parameter derivation of `Params::new`, with all checks (W8).
//! - `ext`, `ring`: the extension field `F_q[T]/(T^n - c0)` and the forms (W3a).
//! - `ntt`, `domain`: the radix-2 NTT and the bit-reversed domain (W3b).
//! - `qap`, `qap_wit`: the QAP, its admissible points, `A_i(tau)`, `B_i(tau)`,
//!   and the witness quotients of Equation (4) (W4).
//! - `qcheck`: the check of quotients from the GPU at one point (G3).
//! - `scheme_alg`: the scalar algebra of `Enc` and `Dec` (W5).
//! - `proofs`: Lemma 4.7 for `Dec`, Lemma 5.4, Lemma 5.5, Theorem 5.6, the mask
//!   identity, the exact cancellation, and Rust's factored `Comb` (W6).
//! - `search`, `cap`: the baby-step giant-step search of `Dec` and its exact cap (W6).
//! - `e2e`: `Enc` and `Dec` over the exponent model and the main theorem `roundtrip` (W6).
//! - `framing`: the byte format of a ciphertext, with a parser proved free of
//!   panics, sound, and complete (W6).
//! - `groth16`: proofs for the Groth16 encoder (`praxis-groth16/DESIGN.md`, W7).

#![allow(non_snake_case)]
// Spec-only imports look unused to rustc, which erases ghost code.
#![allow(unused_imports)]
#![allow(unused_variables)]

pub mod cap;
pub mod ext;
pub mod field;
pub mod framing;
pub mod groth16;
pub mod math;
pub mod domain;
pub mod ntt;
pub mod qap;
pub mod qap_wit;
pub mod qcheck;
pub mod ring;
pub mod search;
pub mod spec;
pub mod proofs;
pub mod scheme_alg;
pub mod e2e;
pub mod params_exec;
