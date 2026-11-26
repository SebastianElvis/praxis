//! Spec-level mathematics on `int`: arithmetic modulo the BN254 primes,
//! sums over sequences, and polynomials. Other modules add lemmas in their
//! own files under `math/`.

pub mod le;
pub mod modq;
pub mod poly;
pub mod ext_spec;
pub mod interp;
pub mod qap_pts;
pub mod qap_vals;
pub mod ntt_spec;
pub mod powlemmas;
pub mod bridge;
