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
//! - `groth16`: proofs for the Groth16 encoder (`praxis-groth16/DESIGN.md`).

#![allow(non_snake_case)]
// Spec-only imports look unused to rustc, which erases ghost code.
#![allow(unused_imports)]
#![allow(unused_variables)]

pub mod field;
pub mod groth16;
pub mod math;
