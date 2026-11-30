//! Metal GPU kernels for Praxis on Apple Silicon.
//!
//! The GPU code is outside the Verus proofs of `praxis-vcore`. It is part of
//! the trusted base, like arkworks. Callers check GPU results where a cheap
//! check exists (see `README` of this crate and `praxis::gpu`).
//!
//! Field elements use the arkworks byte layout (Montgomery form, `R = 2^256`,
//! little-endian limbs), so `Fr`, `Fq`, `G1Affine`, and `G2Affine` slices go
//! to the GPU as raw bytes.

#[cfg(target_os = "macos")]
mod ctx;
#[cfg(target_os = "macos")]
pub use ctx::*;
#[cfg(target_os = "macos")]
pub mod ntt;
#[cfg(target_os = "macos")]
pub mod search;
#[cfg(target_os = "macos")]
pub mod curve;

/// The Metal source of every kernel, in dependency order.
pub fn shader_source() -> String {
    [
        include_str!("shaders/field.metal"),
        include_str!("shaders/field_tests.metal"),
        include_str!("shaders/ntt.metal"),
        include_str!("shaders/search.metal"),
        include_str!("shaders/curve.metal"),
    ]
    .concat()
}
