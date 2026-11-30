//! The search of `Dec` for BN254 on the GPU (Metal).
//!
//! This is the algorithm of [`crate::search`] with the name walks on the GPU.
//! The CPU computes the two start names of each chain in `G_T`. The GPU walks
//! the chains, builds and sorts the baby table, and looks up the giant
//! steps. The CPU checks each match in full in `G_T`. Rounds of giant steps
//! grow outward from `j = 0`, so a small `|t|` ends the search early.
//!
//! The CPU also checks the fingerprints of some baby steps. On a failed
//! check or a GPU error the caller uses the CPU search.

use crate::backend::{fr_from_i128, Backend, Bn254Backend};
use crate::search::SearchStats;
use ark_bn254::{Bn254, Fq, Fr};
use ark_ec::pairing::PairingOutput;
use ark_ff::{AdditiveGroup, UniformRand};
use ark_std::rand::SeedableRng;
use praxis_metal::search::{build_table, fq6_limbs, giant, Chain, Fq6Limbs};
use rand_chacha::ChaCha20Rng;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

type Gt = PairingOutput<Bn254>;

/// The number of chains of the baby walk.
const BABY_CHAINS: u64 = 1 << 17;
/// The number of chains of a giant round, in each direction.
const GIANT_CHAINS: u64 = 1 << 15;
/// The shortest chain of a giant round.
const MIN_LEN: u64 = 16;
/// The `|j|` range of the first giant round.
const FIRST_ROUND: i128 = 1 << 15;
/// The capacity of the match buffer of a round.
const CAP: u32 = 1 << 16;

/// Find `t` with `|t| <= bound` and `t psi = lambda` on the GPU.
/// `Err` means: the GPU failed; use the CPU search.
pub fn search(lambda: &Gt, psi: &Gt, bound: u128, b_bar: u64) -> Result<(Option<i128>, SearchStats), String> {
    let g = praxis_metal::gpu().ok_or("no Metal device")?;
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(g, lambda, psi, bound, b_bar)))
        .map_err(|e| format!("GPU search panicked: {:?}", e.downcast_ref::<String>()))?
}

/// The names `name(base + c stride)` and `name(base + c stride + step)` for
/// `c` in `0..n`, as the start state of `n` chains.
fn chain_starts(base: &Gt, stride: &Gt, step: &Gt, n: u64) -> Vec<Fq6Limbs> {
    let block = n.div_ceil(rayon::current_num_threads() as u64 * 4).max(1);
    (0..n.div_ceil(block))
        .into_par_iter()
        .flat_map_iter(|i| {
            let (c0, c1) = (i * block, ((i + 1) * block).min(n));
            let mut s = *base + *stride * Fr::from(c0);
            let mut v = Vec::with_capacity(2 * (c1 - c0) as usize);
            for _ in c0..c1 {
                v.push(fq6_limbs(&s.0.c0));
                v.push(fq6_limbs(&(s + step).0.c0));
                s += stride;
            }
            v
        })
        .collect()
}

/// Split `m` steps into at most `max` chains of equal length (the last may be shorter).
fn split(m: u64, max: u64) -> Result<(u64, u64), String> {
    let n = (m / MIN_LEN).clamp(1, max);
    let len = m.div_ceil(n);
    if len > u32::MAX as u64 {
        return Err("chain too long".into());
    }
    Ok((m.div_ceil(len), len))
}

fn trace(on: bool, label: &str, t: &mut Instant) {
    if on {
        eprintln!("[praxis]   gpu search: {label:<22} {:>9.3} s", t.elapsed().as_secs_f64());
    }
    *t = Instant::now();
}

fn run(g: &praxis_metal::Gpu, lambda: &Gt, psi: &Gt, bound: u128, b_bar: u64) -> Result<(Option<i128>, SearchStats), String> {
    let tr = std::env::var_os("PRAXIS_TRACE").is_some();
    let mut clock = Instant::now();
    let mut st = SearchStats::default();
    let b_bar = b_bar.max(1);
    if b_bar > u32::MAX as u64 / 2 {
        return Err("b_bar too large".into());
    }
    let mut rng = ChaCha20Rng::from_entropy();
    let key: [Fq; 6] = std::array::from_fn(|_| Fq::rand(&mut rng));

    // Baby steps: chain c covers b in [c len, (c + 1) len).
    let (nb, len) = split(b_bar, BABY_CHAINS)?;
    let chains: Vec<Chain> =
        (0..nb).map(|c| Chain { j0: (c * len) as i64, dj: 1, count: len.min(b_bar - c * len) as u32 }).collect();
    let starts = chain_starts(&Gt::ZERO, &(*psi * Fr::from(len)), psi, nb);
    let sigma = psi.0.c0.double();
    let samples: Vec<usize> = [0, len - 1, b_bar / 2, b_bar - 1].map(|x| x as usize).to_vec();
    trace(tr, "baby starts", &mut clock);
    let (table, fps) = build_table(g, &starts, &sigma, &key, &chains, b_bar as usize, &samples);
    for (&b, &f) in samples.iter().zip(&fps) {
        if Bn254Backend::fingerprint(&(*psi * Fr::from(b as u64)).0.c0, &key) != f {
            return Err(format!("GPU fingerprint of baby step {b} differs"));
        }
    }
    st.baby_steps = b_bar;
    trace(tr, "baby table", &mut clock);

    let width = 2 * b_bar as i128 - 1;
    let step = *psi * fr_from_i128(width);
    let neg = -step;
    let sigma = step.0.c0.double();
    let j_max = (bound as i128 + b_bar as i128 - 1) / width;
    if j_max > (i64::MAX / 4) as i128 {
        return Err("bound too large".into());
    }
    let fm = AtomicU64::new(0);
    let mut lo: i128 = 0;
    let mut round = FIRST_ROUND;
    while lo <= j_max {
        let hi = (lo + round).min(j_max + 1);
        // Down: name(lambda - j step) for j in [lo, hi).
        let (nd, ld) = split((hi - lo) as u64, GIANT_CHAINS)?;
        let mut chains: Vec<Chain> = (0..nd)
            .map(|c| Chain { j0: (lo as u64 + c * ld) as i64, dj: 1, count: ld.min((hi - lo) as u64 - c * ld) as u32 })
            .collect();
        let mut starts = chain_starts(&(*lambda - step * fr_from_i128(lo)), &(neg * Fr::from(ld)), &neg, nd);
        // Up: name(lambda + j step) for j in [max(lo, 1), hi), index -j.
        let lu = lo.max(1);
        if lu < hi {
            let (nu, l) = split((hi - lu) as u64, GIANT_CHAINS)?;
            chains.extend(
                (0..nu).map(|c| Chain { j0: -((lu as u64 + c * l) as i64), dj: -1, count: l.min((hi - lu) as u64 - c * l) as u32 }),
            );
            starts.extend(chain_starts(&(*lambda + step * fr_from_i128(lu)), &(step * Fr::from(l)), &step, nu));
        }
        let cands = giant(g, &table, &starts, &sigma, &key, &chains, CAP).ok_or("too many matches")?;
        st.giant_steps += 2 * (hi - lo) as u64;
        // Check each match in G_T.
        let found = cands
            .par_iter()
            .filter_map(|&(j, b)| {
                let j = j as i128;
                let gj = *lambda - step * fr_from_i128(j);
                let bp = *psi * Fr::from(b as u64);
                let t = if gj == bp {
                    j * width + b as i128
                } else if gj == -bp {
                    j * width - b as i128
                } else {
                    fm.fetch_add(1, Ordering::Relaxed);
                    return None;
                };
                (t.unsigned_abs() <= bound).then_some(t)
            })
            .min_by_key(|t| t.abs());
        if let Some(t) = found {
            st.false_matches = fm.load(Ordering::Relaxed);
            trace(tr, "giant steps", &mut clock);
            return Ok((Some(t), st));
        }
        lo = hi;
        round *= 2;
    }
    st.false_matches = fm.load(Ordering::Relaxed);
    trace(tr, "giant steps", &mut clock);
    Ok((None, st))
}
