//! GPU mode (Metal, Apple Silicon).
//!
//! `GpuMode::All` runs the hot paths of `Enc` and `Dec` on the GPU:
//! fixed-base multiplications, the select-sums and MSMs, the QAP quotients,
//! and the search. `DecOnly` keeps `Enc` (which handles the secret coins) on
//! the CPU. `Off` uses only the CPU.
//!
//! The GPU code is outside the Verus proofs. Results are checked where a
//! cheap check exists; on a failed check the CPU path runs instead.
//!
//! The default is `All` when a Metal device exists. The environment variable
//! `PRAXIS_GPU=off|dec|all` overrides it.

use std::sync::atomic::{AtomicU8, Ordering};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuMode {
    Off = 0,
    DecOnly = 1,
    All = 2,
}

const UNSET: u8 = 255;
static MODE: AtomicU8 = AtomicU8::new(UNSET);

fn default_mode() -> GpuMode {
    match std::env::var("PRAXIS_GPU").ok().as_deref() {
        Some("off") | Some("0") => return GpuMode::Off,
        Some("dec") => return if available() { GpuMode::DecOnly } else { GpuMode::Off },
        _ => {}
    }
    if available() {
        GpuMode::All
    } else {
        GpuMode::Off
    }
}

/// A Metal device exists.
pub fn available() -> bool {
    #[cfg(target_os = "macos")]
    {
        praxis_metal::gpu().is_some()
    }
    #[cfg(not(target_os = "macos"))]
    {
        false
    }
}

pub fn set_mode(m: GpuMode) {
    let m = if available() { m } else { GpuMode::Off };
    MODE.store(m as u8, Ordering::SeqCst);
}

pub fn mode() -> GpuMode {
    let v = MODE.load(Ordering::SeqCst);
    if v == UNSET {
        let m = default_mode();
        MODE.store(m as u8, Ordering::SeqCst);
        return m;
    }
    match v {
        0 => GpuMode::Off,
        1 => GpuMode::DecOnly,
        _ => GpuMode::All,
    }
}

static SUSPENDED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The GPU runs the `Enc` paths.
pub fn for_enc() -> bool {
    !SUSPENDED.load(Ordering::SeqCst) && mode() == GpuMode::All
}

/// The GPU runs the `Dec` paths.
pub fn for_dec() -> bool {
    !SUSPENDED.load(Ordering::SeqCst) && mode() != GpuMode::Off
}

/// Run `f` with the GPU turned off (for a CPU retry), then restore it.
pub fn without_gpu<T>(f: impl FnOnce() -> T) -> T {
    let old = SUSPENDED.swap(true, Ordering::SeqCst);
    let r = f();
    SUSPENDED.store(old, Ordering::SeqCst);
    r
}
