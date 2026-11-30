//! The name walk of the search on the GPU (`shaders/search.metal`).
//!
//! A chain walks the trace recurrence `N_{k+1} = N_k sigma - N_{k-1}` over
//! F_p6 from two start names that the CPU computes. The baby pass writes the
//! fingerprint of each name and sorts the table by counting sort on the top
//! bits of the fingerprint. The giant pass looks up each name in the table
//! and appends the matches. The caller checks each match in `G_T`.

use crate::{bytes_of, read, Arg, Gpu};
use ark_bn254::{Fq, Fq6};
use ark_ff::PrimeField;
use metal::Buffer;
use rayon::prelude::*;

/// The limbs of an `Fq6` in Montgomery form, as the GPU reads them.
pub type Fq6Limbs = [u64; 24];

/// One chain: step `k < count` has the index `j0 + dj k`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Chain {
    pub j0: i64,
    pub dj: i32,
    pub count: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Params {
    s0: u32,
    s1: u32,
    bits: u32,
    cap: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Cand {
    j: i64,
    b: u32,
    pad: u32,
}

/// Steps of all chains in one dispatch. This keeps each command buffer short.
const STEPS_PER_DISPATCH: u64 = 1 << 24;

pub fn fq6_limbs(x: &Fq6) -> Fq6Limbs {
    let mut r = [0u64; 24];
    for (i, c) in [x.c0.c0, x.c0.c1, x.c1.c0, x.c1.c1, x.c2.c0, x.c2.c1].iter().enumerate() {
        r[4 * i..4 * i + 4].copy_from_slice(&c.0 .0);
    }
    r
}

/// The key in canonical form (not Montgomery).
pub fn key_limbs(key: &[Fq; 6]) -> Fq6Limbs {
    let mut r = [0u64; 24];
    for (i, k) in key.iter().enumerate() {
        r[4 * i..4 * i + 4].copy_from_slice(&k.into_bigint().0);
    }
    r
}

/// The sorted baby table on the GPU.
pub struct Table {
    dir: Buffer,
    keys: Buffer,
    vals: Buffer,
    bits: u32,
    pub len: usize,
}

/// Run the walk of `chains` in dispatches of at most `STEPS_PER_DISPATCH` steps.
/// The kernel arguments are: state, sigma, key, chains, params, then `extra`.
fn walk(g: &Gpu, kernel: &str, starts: &[Fq6Limbs], chains: &[Chain], sk: (&Fq6Limbs, &Fq6Limbs), extra: &[&Buffer], p: Params) {
    let state = g.buffer_from(starts);
    let chains_buf = g.buffer_from(chains);
    let longest = chains.iter().map(|c| c.count).max().unwrap_or(0) as u64;
    let seg = (STEPS_PER_DISPATCH / chains.len().max(1) as u64).max(1);
    let mut s0 = 0u64;
    while s0 < longest {
        let s1 = (s0 + seg).min(longest);
        let p = Params { s0: s0 as u32, s1: s1 as u32, ..p };
        let mut args =
            vec![Arg::Buf(&state), Arg::Bytes(bytes_of(sk.0)), Arg::Bytes(bytes_of(sk.1)), Arg::Buf(&chains_buf), Arg::Bytes(bytes_of(&p))];
        args.extend(extra.iter().map(|b| Arg::Buf(b)));
        g.run(kernel, &args, chains.len());
        s0 = s1;
    }
}

/// Build the baby table. Chain `c` starts at names `starts[2 c]`,
/// `starts[2 c + 1]`, walks with `sigma`, and covers indices `j0 + k` with
/// `dj = 1`. The chains cover `0..total` once. Also returns the fingerprints
/// of the indices in `samples`, for a check on the CPU.
pub fn build_table(
    g: &Gpu,
    starts: &[Fq6Limbs],
    sigma: &Fq6,
    key: &[Fq; 6],
    chains: &[Chain],
    total: usize,
    samples: &[usize],
) -> (Table, Vec<u64>) {
    let bits = (usize::BITS - total.leading_zeros()).clamp(1, 29);
    let buckets = 1usize << bits;
    let fp = g.buffer::<u64>(total);
    let hist = g.buffer::<u32>(buckets + 1);
    let (sg, k) = (fq6_limbs(sigma), key_limbs(key));
    let p = Params { s0: 0, s1: 0, bits, cap: 0 };
    walk(g, "search_baby", starts, chains, (&sg, &k), &[&fp, &hist], p);
    let fps = unsafe { std::slice::from_raw_parts(fp.contents() as *const u64, total) };
    let sample_fps = samples.iter().map(|&i| fps[i]).collect();

    // Exclusive prefix sum of the counts, in place: dir[h] is the first entry of bucket h.
    let dir_slice = unsafe { std::slice::from_raw_parts_mut(hist.contents() as *mut u32, buckets + 1) };
    let parts = rayon::current_num_threads().max(1) * 4;
    let per = buckets.div_ceil(parts);
    let sums: Vec<u32> = dir_slice[..buckets].par_chunks(per).map(|c| c.iter().sum()).collect();
    let mut offs = Vec::with_capacity(sums.len());
    let mut acc = 0u32;
    for s in &sums {
        offs.push(acc);
        acc += s;
    }
    dir_slice[..buckets].par_chunks_mut(per).zip(offs).for_each(|(c, mut o)| {
        for x in c {
            let n = *x;
            *x = o;
            o += n;
        }
    });
    dir_slice[buckets] = acc;
    let cursor = g.buffer_from(&dir_slice[..buckets]);

    let keys = g.buffer::<u64>(total);
    let vals = g.buffer::<u32>(total);
    let chunk = 1usize << 26;
    let mut base = 0usize;
    while base < total {
        let n = chunk.min(total - base);
        let b32 = base as u32;
        g.run(
            "search_scatter",
            &[Arg::Buf(&fp), Arg::Buf(&cursor), Arg::Bytes(bytes_of(&bits)), Arg::Bytes(bytes_of(&b32)), Arg::Buf(&keys), Arg::Buf(&vals)],
            n,
        );
        base += n;
    }
    (Table { dir: hist, keys, vals, bits, len: total }, sample_fps)
}

/// The giant pass: walk `chains` and return each `(j, b)` whose
/// fingerprints match, or `None` if more than `cap` matches occur.
pub fn giant(g: &Gpu, t: &Table, starts: &[Fq6Limbs], sigma: &Fq6, key: &[Fq; 6], chains: &[Chain], cap: u32) -> Option<Vec<(i64, u32)>> {
    let out = g.buffer::<Cand>(cap as usize);
    let count = g.buffer::<u32>(1);
    let (sg, k) = (fq6_limbs(sigma), key_limbs(key));
    let p = Params { s0: 0, s1: 0, bits: t.bits, cap };
    walk(g, "search_giant", starts, chains, (&sg, &k), &[&t.dir, &t.keys, &t.vals, &out, &count], p);
    let n = read::<u32>(&count, 1)[0];
    if n > cap {
        return None;
    }
    Some(read::<Cand>(&out, n as usize).into_iter().map(|c| (c.j, c.b)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu;
    use ark_ff::{Field, UniformRand, Zero};
    use ark_std::test_rng;

    fn fp_cpu(n: &Fq6, key: &[Fq; 6]) -> u64 {
        let c = [n.c0.c0, n.c0.c1, n.c1.c0, n.c1.c1, n.c2.c0, n.c2.c1];
        let s: Fq = c.iter().zip(key).map(|(x, k)| *x * k).sum();
        s.into_bigint().0[0]
    }

    #[test]
    fn fq6_kernels_match_arkworks() {
        let g = gpu().expect("Metal device");
        let mut rng = test_rng();
        let n = 2048;
        let mut a: Vec<Fq6> = (0..n).map(|_| Fq6::rand(&mut rng)).collect();
        let b: Vec<Fq6> = (0..n).map(|_| Fq6::rand(&mut rng)).collect();
        a[0] = Fq6::zero();
        a[1] = -Fq6::ONE;
        a[2] = b[2];
        let al: Vec<Fq6Limbs> = a.iter().map(fq6_limbs).collect();
        let bl: Vec<Fq6Limbs> = b.iter().map(fq6_limbs).collect();
        let (ab, bb) = (g.buffer_from(&al), g.buffer_from(&bl));
        let ops: [(&str, fn(Fq6, Fq6) -> Fq6); 2] = [("fq6_mul_kernel", |x, y| x * y), ("fq6_sub_kernel", |x, y| x - y)];
        for (kernel, want) in ops {
            let out = g.buffer::<Fq6Limbs>(n);
            g.run(kernel, &[Arg::Buf(&ab), Arg::Buf(&bb), Arg::Buf(&out)], n);
            let r: Vec<Fq6Limbs> = read(&out, n);
            for i in 0..n {
                assert_eq!(r[i], fq6_limbs(&want(a[i], b[i])), "{kernel} {i}");
            }
        }
        let key: [Fq; 6] = std::array::from_fn(|_| Fq::rand(&mut rng));
        let kl = key_limbs(&key);
        let out = g.buffer::<u64>(n);
        g.run("fq6_fp_kernel", &[Arg::Buf(&ab), Arg::Bytes(bytes_of(&kl)), Arg::Buf(&out)], n);
        let r: Vec<u64> = read(&out, n);
        for i in 0..n {
            assert_eq!(r[i], fp_cpu(&a[i], &key), "fingerprint {i}");
        }
    }

    /// The walk of the recurrence over random F_p6 starts, against the CPU.
    #[test]
    fn walk_and_lookup_match_cpu() {
        let g = gpu().expect("Metal device");
        let mut rng = test_rng();
        let sigma = Fq6::rand(&mut rng);
        let key: [Fq; 6] = std::array::from_fn(|_| Fq::rand(&mut rng));
        let (nc, len, total) = (37usize, 29u32, 37 * 29 - 11);
        let starts: Vec<[Fq6; 2]> = (0..nc).map(|_| [Fq6::rand(&mut rng), Fq6::rand(&mut rng)]).collect();
        let chains: Vec<Chain> = (0..nc)
            .map(|c| Chain { j0: (c as u32 * len) as i64, dj: 1, count: len.min(total as u32 - c as u32 * len) })
            .collect();
        // CPU names.
        let mut names = vec![Fq6::zero(); total];
        for (c, s) in starts.iter().enumerate() {
            let (mut a, mut b) = (s[0], s[1]);
            for k in 0..chains[c].count as usize {
                names[c * len as usize + k] = a;
                let n = b * sigma - a;
                a = b;
                b = n;
            }
        }
        let sl: Vec<Fq6Limbs> = starts.iter().flat_map(|s| [fq6_limbs(&s[0]), fq6_limbs(&s[1])]).collect();
        let (table, fps) = build_table(g, &sl, &sigma, &key, &chains, total, &[0, 5, total - 1]);
        assert_eq!(fps, vec![fp_cpu(&names[0], &key), fp_cpu(&names[5], &key), fp_cpu(&names[total - 1], &key)]);
        // Giant: the same chains, with indices j = -b.
        let gc: Vec<Chain> = chains.iter().map(|c| Chain { j0: -c.j0, dj: -1, count: c.count }).collect();
        let mut got = giant(g, &table, &sl, &sigma, &key, &gc, 1 << 16).unwrap();
        got.sort();
        let want: Vec<(i64, u32)> = (0..total).rev().map(|b| (-(b as i64), b as u32)).collect();
        assert_eq!(got, want);
    }
}
