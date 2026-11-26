//! The Verus-verified core of Praxis.
//!
//! Every function in this crate sits inside `verus!` and carries a
//! specification. `cargo verus verify -p praxis-vcore` checks all proofs.
//! The `praxis` crate calls these functions; see `VERIFICATION.md`.
//!
//! Layout:
//! - `math`: spec functions on mathematical integers (arithmetic mod q and
//!   mod p, sums, polynomials) and their lemmas.
//!   `B_i(tau)`, and the quotients of Equation (4).
//!   `Fq2`), constant-time masks, and the scalar recoding.
//!   free of panics, sound, and complete (W6).
//!   polynomials, and evaluation and interpolation on prefixes.
//!   sound and complete against the spec `encode`.
//! - `cap`: the exact search cap.
//! - `domain`: the bit-reversed domain `H`, its aligned blocks, vanishing
//! - `ext`, `ring`: the extension field `F_q[T]/(T^n - c0)` and the forms (W3a).
//! - `field`: exec field elements in Montgomery form (`Fr` mod q, `Fq` mod p).
//! - `field`: exec field elements in Montgomery form (`Fr` mod q, `Fq` mod p,
//! - `framing`: the byte format of a ciphertext, with a parser proved
//! - `groth16`: proofs for the Groth16 encoder (`praxis-groth16/DESIGN.md`, W7).
//! - `ntt`, `domain`: the radix-2 NTT and the bit-reversed domain (W3b).
//! - `ntt`: the radix-2 NTT over `Fr` (forward, inverse, coset) and bit reversal.
//! - `params_exec`: the parameter derivation of `Params::new`, with all checks (W8).
//! - `proofs`: Lemma 5.4, Lemma 5.5, Theorem 5.6, and the mask identity (W6).
//! - `qap_wit`: `witness_polys` and the proofs of Equation (4) and Lemma 4.7.
//! - `qap`, `qap_wit`: the QAP of a system and the witness quotients (W4).
//! - `qap`: the QAP of a system: points, `Z`, `Z0`, `L_rho`, `A_i(tau)`,
//! - `scheme_alg`: the scalar algebra of `Enc` and `Dec` (W5).
//! - `search`: the baby-step giant-step search of `Dec` (W6).
//! - `spec`: the transcription of the Lean definitions (milestone W1).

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
pub mod ring;
pub mod search;
pub mod spec;
pub mod proofs;
pub mod scheme_alg;
pub mod params_exec;
