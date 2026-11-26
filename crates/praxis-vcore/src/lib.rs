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
//! - `domain`: the bit-reversed domain `H`, its aligned blocks, vanishing
//!   polynomials, and evaluation and interpolation on prefixes.
//! - `framing`: the byte format of a ciphertext, with a parser proved
//!   sound and complete against the spec `encode`.
//! - `ntt`: the radix-2 NTT over `Fr` (forward, inverse, coset) and bit reversal.
//! - `qap`: the QAP of a system: points, `Z`, `Z0`, `L_rho`, `A_i(tau)`,
//!   `B_i(tau)`, and the quotients of Equation (4).
//! - `qap_wit`: `witness_polys` and the proofs of Equation (4) and Lemma 4.7.

#![allow(non_snake_case)]
// Spec-only imports look unused to rustc, which erases ghost code.
#![allow(unused_imports)]
#![allow(unused_variables)]

pub mod cap;
pub mod ext;
pub mod field;
pub mod framing;
pub mod math;
pub mod domain;
pub mod ntt;
pub mod qap;
pub mod qap_wit;
pub mod ring;
pub mod spec;
