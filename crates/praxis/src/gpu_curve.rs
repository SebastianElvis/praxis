//! GPU routes for the curve operations of [`crate::backend::Bn254Backend`]
//! (`praxis_metal::curve`).
//!
//! Each function returns `None` when the CPU must run: the GPU mode is off
//! for this side, the input is below the size threshold, or a check fails.
//! The thresholds come from `cargo test --release -p praxis-metal --
//! --ignored bench --nocapture` on an M4 Max.

use ark_bn254::Fr;
use ark_ec::short_weierstrass::{Affine, Projective};
use ark_ec::CurveGroup;
use praxis_metal::curve::{self, GpuCurve};
use rand::Rng;
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, Ordering};
use zeroize::Zeroize;

/// The smallest fixed-base batch for the GPU.
pub const GEN_MULS_MIN: usize = 4096;
/// The smallest select-sum (one row) for the GPU. One row of 400k points
/// takes 3.4 ms (G1) and 9.1 ms (G2) on the CPU and 3.6 ms and 10 ms on the
/// GPU, so only longer rows go to the GPU. (Many rows in one call are 3.5
/// times faster on the GPU: `praxis_metal::curve::select_sums`.)
pub const SELECT_MIN: usize = 1 << 20;
/// The smallest MSM for the GPU.
pub const MSM_MIN: usize = 4096;
/// The number of outputs of a GPU fixed-base batch that the CPU checks.
pub const SAMPLE: usize = 64;

static LOGGED: AtomicBool = AtomicBool::new(false);

fn log_once(what: &str) {
    if !LOGGED.swap(true, Ordering::SeqCst) {
        eprintln!("[praxis] GPU {what} did not match the CPU; the CPU computes this batch");
    }
}

/// `[s_i] G` on the GPU. The CPU function `cpu` computes `SAMPLE` random
/// outputs again; on a mismatch the result is `None`.
pub fn gen_muls<P: GpuCurve>(s: &[Fr], cpu: &(dyn Fn(&[Fr]) -> Vec<Affine<P>> + Sync)) -> Option<Vec<Affine<P>>> {
    if !crate::gpu::for_enc() || s.len() < GEN_MULS_MIN {
        return None;
    }
    let out = curve::fixed_base::<P>(s, crate::ct::constant_time_enabled(), P::FAST_W)?;
    let mut rng = rand::thread_rng();
    let idx: Vec<usize> = (0..SAMPLE).map(|_| rng.gen_range(0..s.len())).collect();
    let mut sample: Vec<Fr> = idx.iter().map(|&i| s[i]).collect();
    // Build a lazy table of `cpu` here: a nested build inside the rayon
    // loop can deadlock.
    cpu(&[]);
    let want: Vec<Affine<P>> = sample.par_chunks(4).flat_map_iter(cpu).collect();
    sample.zeroize();
    if idx.iter().zip(&want).any(|(&i, w)| out[i] != *w) {
        log_once("fixed-base multiplication");
        return None;
    }
    Some(out)
}

/// `sum_{i : bits[i]} b[i]` on the GPU.
pub fn select_sum<P: GpuCurve>(b: &[Affine<P>], bits: &[bool]) -> Option<Affine<P>> {
    let m = b.len().min(bits.len());
    if !crate::gpu::for_dec() || m < SELECT_MIN {
        return None;
    }
    Some(curve::select_sums::<P>(&b[..m], m, &bits[..m])?[0].into_affine())
}

/// `select_sum` of each row of `len` points, many rows in one GPU call.
/// Used only for at least two rows (one row is faster on the CPU).
pub fn select_sums<P: GpuCurve>(rows: &[Affine<P>], len: usize, bits: &[bool]) -> Option<Vec<Affine<P>>> {
    if !crate::gpu::for_dec() || len == 0 || rows.len() < 2 * len || rows.len() % len != 0 || bits.len() < len {
        return None;
    }
    let v = curve::select_sums::<P>(rows, len, &bits[..len])?;
    let out = Projective::<P>::normalize_batch(&v);
    // Check one random row on the CPU. On a mismatch the caller sums on the CPU.
    let r = (rand::random::<u64>() as usize) % (rows.len() / len);
    let want: Projective<P> = rows[r * len..(r + 1) * len].iter().zip(&bits[..len]).filter(|(_, b)| **b).map(|(p, _)| *p).sum();
    if want.into_affine() != out[r] {
        eprintln!("[praxis] GPU select-sum check failed; using the CPU");
        return None;
    }
    Some(out)
}

/// `sum_i s_i b_i` on the GPU.
pub fn msm<P: GpuCurve>(b: &[Affine<P>], s: &[Fr]) -> Option<Projective<P>> {
    if !crate::gpu::for_dec() || b.len() < MSM_MIN || b.len() != s.len() {
        return None;
    }
    curve::msm::<P>(b, s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::{Backend, Bn254Backend};
    use crate::gpu::{set_mode, GpuMode};
    use ark_bn254::{g1, g2, G1Affine, G1Projective, G2Affine, G2Projective};
    use ark_ec::{PrimeGroup, VariableBaseMSM};
    use ark_ff::{One, UniformRand, Zero};
    use ark_std::rand::SeedableRng;
    use ark_std::test_rng;
    use std::sync::Mutex;

    /// The tests here change the global GPU mode.
    static LOCK: Mutex<()> = Mutex::new(());

    fn scalars(n: usize) -> Vec<Fr> {
        let mut rng = test_rng();
        let mut s: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
        s[0] = Fr::zero();
        s[1] = Fr::one();
        s[2] = -Fr::one();
        s[n - 1] = Fr::zero();
        s
    }

    #[test]
    fn gen_muls_match_cpu() {
        let _l = LOCK.lock().unwrap();
        set_mode(GpuMode::All);
        let s = scalars(GEN_MULS_MIN + 5);
        let want1: Vec<G1Affine> = s.par_iter().map(|x| (G1Projective::generator() * x).into_affine()).collect();
        let want2: Vec<G2Affine> = s.par_iter().map(|x| (G2Projective::generator() * x).into_affine()).collect();
        for ct in [true, false] {
            crate::ct::set_constant_time(ct);
            let check1 = |c: &[Fr]| c.iter().map(|x| (G1Projective::generator() * x).into_affine()).collect();
            assert_eq!(gen_muls::<g1::Config>(&s, &check1).unwrap(), want1, "ct {ct}");
            assert_eq!(Bn254Backend::g1_gen_muls(&s), want1, "ct {ct}");
            assert_eq!(Bn254Backend::g2_gen_muls(&s), want2, "ct {ct}");
        }
        crate::ct::set_constant_time(true);
        // A CPU check that disagrees makes the GPU path decline.
        let bad = |c: &[Fr]| vec![G1Affine::identity(); c.len()];
        assert!(gen_muls::<g1::Config>(&s, &bad).is_none());
        set_mode(GpuMode::DecOnly);
        assert!(gen_muls::<g1::Config>(&s, &|c| crate::ct::g1_gen_muls_ct(c)).is_none());
        set_mode(GpuMode::All);
    }

    #[test]
    fn sums_and_msms_match_cpu() {
        let _l = LOCK.lock().unwrap();
        set_mode(GpuMode::DecOnly);
        let mut rng = test_rng();
        let n = (1 << 17) + 3;
        let s = scalars(n);
        let mut p1: Vec<G1Affine> = curve::fixed_base::<g1::Config>(&s, false, 16).unwrap();
        p1[7] = G1Affine::identity();
        let bits: Vec<bool> = (0..n).map(|_| rng.gen()).collect();
        let want: G1Projective = p1.iter().zip(&bits).filter(|(_, b)| **b).map(|(p, _)| *p).sum();
        assert_eq!(curve::select_sums::<g1::Config>(&p1, n, &bits).unwrap()[0], want);
        assert_eq!(Bn254Backend::g1_select_sum(&p1, &bits), want.into_affine());
        let m = MSM_MIN + 1;
        let mut p2: Vec<G2Affine> = curve::fixed_base::<g2::Config>(&s[..m], false, 16).unwrap();
        p2[9] = G2Affine::identity();
        let want: G2Projective = p2.iter().zip(&bits).filter(|(_, b)| **b).map(|(p, _)| *p).sum();
        assert_eq!(curve::select_sums::<g2::Config>(&p2, m, &bits[..m]).unwrap()[0], want);
        let sc: Vec<Fr> = s.iter().rev().cloned().collect();
        assert_eq!(Bn254Backend::g1_msm(&p1, &sc), G1Projective::msm(&p1, &sc).unwrap().into_affine());
        assert_eq!(Bn254Backend::g2_msm(&p2, &sc[..m]), G2Projective::msm(&p2, &sc[..m]).unwrap().into_affine());
        assert!(msm(&p2, &sc[..m]).is_some());
        set_mode(GpuMode::All);
    }

    /// The ciphertext bytes do not depend on the GPU mode.
    #[test]
    fn ciphertext_bytes_match_cpu() {
        use praxis_bqs::synthetic::random_satisfiable;
        use praxis_bqs::Shape;
        use rand_chacha::ChaCha20Rng;
        let _l = LOCK.lock().unwrap();
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let shape = Shape { n_vars: GEN_MULS_MIN + 100, n_constraints: 3, max_products: 3 };
        let (sys, w) = random_satisfiable(&mut rng, shape, 2);
        let pp = crate::setup(&sys, &crate::Preset::toy()).unwrap();
        let msg = b"gpu and cpu agree".to_vec();
        for ct in [true, false] {
            crate::ct::set_constant_time(ct);
            let enc = |m: GpuMode| {
                set_mode(m);
                let mut r = ChaCha20Rng::seed_from_u64(11);
                crate::io::to_bytes(&crate::encrypt::<Bn254Backend, _, _>(&pp, &msg, &mut r))
            };
            let cpu = enc(GpuMode::Off);
            let gpu = enc(GpuMode::All);
            assert!(cpu == gpu, "ct {ct}: the ciphertext bytes differ");
            let c = crate::io::from_bytes::<Bn254Backend>(&pp.params, &gpu).unwrap();
            assert_eq!(crate::decrypt(&pp, &c, &w).unwrap(), msg);
        }
        crate::ct::set_constant_time(true);
        set_mode(GpuMode::All);
    }
}
