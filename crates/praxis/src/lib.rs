//! Praxis: practical witness encryption for NP.
//!
//! This crate implements the scheme of Appendix A (Figures 9 and 10) of
//! "Praxis: Practical Witness Encryption for NP" by Tse, Vanjani, and
//! Vesely, over BN254, for Boolean quadratic systems ([`praxis_bqs`]).

pub mod backend;
pub mod ct;
pub mod ctfield;
pub mod domain;
pub mod error;
pub mod ext;
pub mod gpu;
#[cfg(target_os = "macos")]
pub mod gpu_qap;
#[cfg(target_os = "macos")]
pub mod gpu_search;
#[cfg(target_os = "macos")]
pub mod gpu_curve;
pub mod io;
pub mod kdf;
pub mod params;
pub mod qap;
pub mod ring;
pub mod scheme;
pub mod search;
pub mod stream;
pub mod vbridge;
pub mod weights;

pub use error::{Error, Result};
pub use params::{Params, Preset};
pub use praxis_bqs as bqs;
pub use backend::{Backend, Bn254Backend, Clear};
pub use scheme::{decrypt, encrypt, setup, Ciphertext, PublicParams};
