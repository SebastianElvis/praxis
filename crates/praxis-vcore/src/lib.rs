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
//!   polynomials, and evaluation and interpolation on prefixes.
//!   sound and complete against the spec `encode`.
//!   cancellation, sampler, every exponent), proved against `spec/`.
//! - `domain`: the bit-reversed domain `H`, its aligned blocks, vanishing
//! - `framing`: the byte format of a ciphertext, with a parser proved
//! - `groth16`: proofs for the Groth16 encoder (`praxis-groth16/DESIGN.md`).
//! - `ntt`: the radix-2 NTT over `Fr` (forward, inverse, coset) and bit reversal.
//! - `scheme_alg`: the scalar algebra of `Enc` and `Dec` (grid, weights,
//! - `search`: the baby-step giant-step search of `Dec`, generic over the group.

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
pub mod ring;
pub mod search;
pub mod spec;
pub mod scheme_alg;
