//! The Verus-verified core of Praxis.
//!
//! Every function in this crate sits inside `verus!` and carries a
//! specification. `cargo verus verify -p praxis-vcore` checks all proofs.
//! The `praxis` crate calls these functions; see `VERIFICATION.md`.
//!
//! Layout:
//! - `math`: spec functions on mathematical integers (arithmetic mod q and
//!   mod p, sums, polynomials) and their lemmas.
//! - `field`: exec field elements in Montgomery form (`Fr` mod q, `Fq` mod p).
//! - `framing`: the byte format of a ciphertext, with a parser proved
//!   sound and complete against the spec `encode`.
//! - `spec`: the transcription of the Lean definitions (milestone W1).
//! - `proofs`: Lemma 5.4, Lemma 5.5, Theorem 5.6, and the mask identity (W6).

#![allow(non_snake_case)]
// Spec-only imports look unused to rustc, which erases ghost code.
#![allow(unused_imports)]
#![allow(unused_variables)]

pub mod cap;
pub mod field;
pub mod framing;
pub mod math;
pub mod spec;
pub mod proofs;
