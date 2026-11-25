//! The BN254 Groth16 verifier as a Boolean quadratic system (BQS) over `F_q`.
//!
//! [`Groth16Bqs`] fixes a verifying key and public inputs. Its witnesses are
//! the bits of a proof `(A, B, C)` and of the verifier's intermediate values.
//! Every witness decodes to a proof that the arkworks verifier accepts.
//! See `DESIGN.md` for the encoding and the soundness argument.

pub mod builder;
pub mod consts;
pub mod encoder;
pub mod gadgets;
pub mod native;

pub use encoder::Groth16Bqs;
