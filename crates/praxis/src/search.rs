//! The search of Line 9 of `Dec` (Section 5.2): find the integer `t` of
//! least absolute value with `|t| <= B` and `t Psi = Lambda'`.
//!
//! Baby steps `b Psi` for `0 <= b < b_bar` go into a table of 64-bit
//! fingerprints of their sign-class names, so each entry serves `b` and `-b`.
//! Giant steps `Lambda' - j (2 b_bar - 1) Psi` for `j = 0, +-1, +-2, ...`
//! cover the integers outward from 0. A fingerprint match is checked in
//! full. Rounds of giant steps run in parallel.
//!
//! `praxis_vcore::search` verifies the same algorithm (sequential, generic
//! over the group). The `Clear` backend calls it through
//! `Backend::search_override`. The name walk by the trace recurrence and the
//! parallel rounds stay an unverified speed path for BN254, checked by tests.

use crate::backend::{fr_from_i128, Backend};
use ark_std::rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use rayon::prelude::*;

/// Statistics of one search.
#[derive(Clone, Debug, Default)]
pub struct SearchStats {
    pub baby_steps: u64,
    pub giant_steps: u64,
    pub false_matches: u64,
}

struct Table {
    /// `(fingerprint, b)` sorted by fingerprint.
    entries: Vec<(u64, u32)>,
    /// `dir[h]` is the first entry whose fingerprint has top bits `>= h`.
    dir: Vec<u32>,
    dir_bits: u32,
}

impl Table {
    fn lookup(&self, fp: u64) -> &[(u64, u32)] {
        let h = (fp >> (64 - self.dir_bits)) as usize;
        let (lo, hi) = (self.dir[h] as usize, self.dir[h + 1] as usize);
        let s = &self.entries[lo..hi];
        let start = s.partition_point(|e| e.0 < fp);
        let end = start + s[start..].partition_point(|e| e.0 == fp);
        &s[start..end]
    }
}

/// Choose the number of baby steps from the expected `|t|`.
pub fn baby_steps_for(expected_abs_t: f64, bound: u128) -> u64 {
    let b = expected_abs_t.max(1.0).sqrt().ceil() as u64;
    b.clamp(1, (bound as u64).saturating_add(1).max(1)).min(1 << 31)
}

/// Find `t` with `|t| <= bound` and `t Psi = Lambda'`. A backend with a
/// verified search (`Clear`) uses it; BN254 uses the fast path below.
pub fn search<B: Backend>(lambda: &B::Gt, psi: &B::Gt, bound: u128, b_bar: u64) -> (Option<i128>, SearchStats) {
    let mut st = SearchStats::default();
    if let Some(t) = B::search_override(lambda, psi, bound, b_bar) {
        st.baby_steps = b_bar.max(1);
        return (t, st);
    }
    let zero = B::gt_zero();
    if *psi == zero {
        return (if *lambda == zero { Some(0) } else { None }, st);
    }
    #[cfg(target_os = "macos")]
    if crate::gpu::for_dec() {
        if let Some(r) = search_gpu::<B>(lambda, psi, bound, b_bar) {
            return r;
        }
    }
    search_cpu::<B>(lambda, psi, bound, b_bar)
}

/// The GPU search for BN254 (`crate::gpu_search`). `None` means: the backend
/// is not BN254, the GPU failed, or no match checked; use the CPU search.
#[cfg(target_os = "macos")]
fn search_gpu<B: Backend>(lambda: &B::Gt, psi: &B::Gt, bound: u128, b_bar: u64) -> Option<(Option<i128>, SearchStats)> {
    use std::any::Any;
    type Gt = <crate::backend::Bn254Backend as Backend>::Gt;
    let (l, p) = ((lambda as &dyn Any).downcast_ref::<Gt>()?, (psi as &dyn Any).downcast_ref::<Gt>()?);
    match crate::gpu_search::search(l, p, bound, b_bar) {
        Ok((Some(t), st)) => Some((Some(t), st)),
        Ok((None, _)) => None,
        Err(e) => {
            eprintln!("[praxis] GPU search failed, using the CPU: {e}");
            None
        }
    }
}

/// The search on the CPU.
fn search_cpu<B: Backend>(lambda: &B::Gt, psi: &B::Gt, bound: u128, b_bar: u64) -> (Option<i128>, SearchStats) {
    let mut st = SearchStats::default();
    let b_bar = b_bar.max(1);
    let mut rng = ChaCha20Rng::from_entropy();
    let key = B::fp_key(&mut rng);

    // Baby steps, in parallel chunks.
    let threads = rayon::current_num_threads() as u64;
    let chunk = b_bar.div_ceil(threads).max(1);
    let mut entries: Vec<(u64, u32)> = (0..b_bar.div_ceil(chunk))
        .into_par_iter()
        .flat_map_iter(|c| {
            let lo = c * chunk;
            let hi = (lo + chunk).min(b_bar);
            let start = B::gt_mul(psi, ark_bn254::Fr::from(lo));
            let mut out = Vec::with_capacity((hi - lo) as usize);
            B::name_walk(&start, psi, hi - lo, &mut |j, n| out.push((B::fingerprint(n, &key), (lo + j) as u32)));
            out
        })
        .collect();
    st.baby_steps = b_bar;
    entries.par_sort_unstable();
    let dir_bits = (64 - (entries.len() as u64).leading_zeros()).clamp(1, 28);
    let mut dir = vec![0u32; (1usize << dir_bits) + 1];
    {
        let mut idx = 0usize;
        for (h, d) in dir.iter_mut().enumerate() {
            while idx < entries.len() && ((entries[idx].0 >> (64 - dir_bits)) as usize) < h {
                idx += 1;
            }
            *d = idx as u32;
        }
    }
    let table = Table { entries, dir, dir_bits };

    let width = 2 * b_bar as i128 - 1;
    let step = B::gt_mul(psi, fr_from_i128(width));
    // Largest |j| whose interval [j w - (b-1), j w + (b-1)] meets [-B, B].
    let j_max = (bound as i128 + b_bar as i128 - 1) / width;

    // Check the name of giant step `j` against the table. Returns t if it matches.
    let check = |n: &B::Name, j: i128, fm: &std::sync::atomic::AtomicU64| -> Option<i128> {
        let cands = table.lookup(B::fingerprint(n, &key));
        if cands.is_empty() {
            return None;
        }
        let g = B::gt_sub(lambda, &B::gt_mul(&step, fr_from_i128(j)));
        for &(_, b) in cands {
            let bp = B::gt_mul(psi, ark_bn254::Fr::from(b as u64));
            let t = if g == bp {
                j * width + b as i128
            } else if g == B::gt_neg(&bp) {
                j * width - b as i128
            } else {
                fm.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                continue;
            };
            if t.unsigned_abs() <= bound {
                return Some(t);
            }
        }
        None
    };

    let fm = std::sync::atomic::AtomicU64::new(0);
    // Round r covers |j| in [lo, hi). Rounds grow so small |t| is found fast.
    let mut lo: i128 = 0;
    let mut round: i128 = (threads as i128 * 1024).max(1);
    while lo <= j_max {
        let hi = (lo + round).min(j_max + 1);
        let n_chunks = threads as i128;
        let per = ((hi - lo) + n_chunks - 1) / n_chunks;
        let found: Vec<i128> = (0..n_chunks)
            .into_par_iter()
            .filter_map(|c| {
                let a = lo + c * per;
                let b = (a + per).min(hi);
                if a >= b {
                    return None;
                }
                // Walk j = a..b down (Lambda' - j step) and up (Lambda' + j step).
                let base = B::gt_mul(&step, fr_from_i128(a));
                let neg_step = B::gt_neg(&step);
                let mut best: Option<i128> = None;
                let mut keep = |t: i128| best = Some(best.map_or(t, |x: i128| if t.abs() < x.abs() { t } else { x }));
                B::name_walk(&B::gt_sub(lambda, &base), &neg_step, (b - a) as u64, &mut |k, n| {
                    if let Some(t) = check(n, a + k as i128, &fm) {
                        keep(t);
                    }
                });
                B::name_walk(&B::gt_add(lambda, &base), &step, (b - a) as u64, &mut |k, n| {
                    let j = a + k as i128;
                    if j != 0 {
                        if let Some(t) = check(n, -j, &fm) {
                            keep(t);
                        }
                    }
                });
                best
            })
            .collect();
        st.giant_steps += 2 * (hi - lo) as u64;
        if let Some(t) = found.into_iter().min_by_key(|t| t.abs()) {
            st.false_matches = fm.load(std::sync::atomic::Ordering::Relaxed);
            return (Some(t), st);
        }
        lo = hi;
        round *= 2;
    }
    st.false_matches = fm.load(std::sync::atomic::Ordering::Relaxed);
    (None, st)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::Bn254Backend;
    use ark_bn254::Fr;
    use ark_ff::UniformRand;
    use ark_std::test_rng;

    fn check<B: Backend>(psi: B::Gt) {
        for t in [0i128, 1, -1, 5, -77, 1000, -999, 4096, -12345, 20000, -20000] {
            let lam = B::gt_mul(&psi, fr_from_i128(t));
            for b_bar in [1u64, 3, 16, 100] {
                let (r, _) = search::<B>(&lam, &psi, 20000, b_bar);
                assert_eq!(r, Some(t), "t {t} b_bar {b_bar}");
            }
        }
        let lam = B::gt_mul(&psi, fr_from_i128(20001));
        assert_eq!(search::<B>(&lam, &psi, 20000, 50).0, None);
        // Psi = 0.
        assert_eq!(search::<B>(&B::gt_zero(), &B::gt_zero(), 10, 3).0, Some(0));
        assert_eq!(search::<B>(&psi, &B::gt_zero(), 10, 3).0, None);
    }


    #[test]
    fn bn254_search() {
        check::<Bn254Backend>(Bn254Backend::gt_gen_mul(Fr::rand(&mut test_rng())));
    }

    /// The GPU search finds the same t as the CPU search, without fallback.
    #[cfg(target_os = "macos")]
    #[test]
    fn gpu_search_matches_cpu() {
        if praxis_metal::gpu().is_none() {
            return;
        }
        let psi = Bn254Backend::gt_gen_mul(Fr::rand(&mut test_rng()));
        let cases: [(u128, u64, &[i128]); 3] = [
            (20000, 1, &[0, 1, -1, 7, -20000, 20000]),
            (20000, 100, &[0, 1, -1, 199, -199, 200, 19999, -20000]),
            (3_000_000_000, 4096, &[0, 1, -1, 123_456_789, -2_999_999_999, 3_000_000_000, -3_000_000_000]),
        ];
        for (bound, b_bar, ts) in cases {
            for &t in ts {
                let lam = Bn254Backend::gt_mul(&psi, fr_from_i128(t));
                let (gpu, _) = crate::gpu_search::search(&lam, &psi, bound, b_bar).expect("GPU");
                assert_eq!(gpu, Some(t), "t {t} bound {bound} b_bar {b_bar}");
                assert_eq!(search_cpu::<Bn254Backend>(&lam, &psi, bound, b_bar).0, Some(t));
            }
            // No solution: |t| = bound + 1.
            for t in [bound as i128 + 1, -(bound as i128) - 1] {
                let lam = Bn254Backend::gt_mul(&psi, fr_from_i128(t));
                assert_eq!(crate::gpu_search::search(&lam, &psi, bound, b_bar).expect("GPU").0, None);
                assert_eq!(search::<Bn254Backend>(&lam, &psi, bound, b_bar).0, None);
            }
        }
    }
}
