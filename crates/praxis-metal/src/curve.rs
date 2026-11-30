//! Curve operations on the GPU (`shaders/curve.metal`): fixed-base batch
//! multiplication, select-sums, and variable-base MSMs, for `G_1` and `G_2`.
//!
//! Points go to the GPU in the arkworks `Affine` layout (x, y, infinity
//! flag) and come back in it. The kernels use homogeneous projective
//! coordinates. A projective result `(X : Y : Z)` becomes the arkworks
//! (Jacobian) point `(X Z, Y Z^2, Z)`, which has the same affine form.

use crate::{bytes_of, gpu, read, Arg, Gpu};
use ark_bn254::{g1, g2, Fq, Fq2, Fr};
use ark_ec::short_weierstrass::{Affine, Projective, SWCurveConfig};
use ark_ec::CurveGroup;
use ark_ff::{AdditiveGroup, Field, Zero};
use metal::Buffer;
use rayon::prelude::*;
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

/// The byte layout of an arkworks affine point.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Layout {
    stride: u32,
    off_x: u32,
    off_y: u32,
    off_inf: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SumParams {
    len: u32,
    rows: u32,
    chunk: u32,
    ngroups: u32,
}

impl SumParams {
    /// `rows` rows of `len` inputs, `chunk` inputs per lane.
    fn new(len: usize, rows: usize, chunk: usize) -> Self {
        let ngroups = len.div_ceil(32 * chunk);
        Self { len: len as u32, rows: rows as u32, chunk: chunk as u32, ngroups: ngroups as u32 }
    }
    fn threads(&self) -> usize {
        self.rows as usize * self.ngroups as usize * 32
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct MsmParams {
    n: u32,
    nwin: u32,
    hb: u32,
    pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SegParams {
    len: u32,
    nseg: u32,
    seglen: u32,
    pad: u32,
}

/// A cached GPU buffer. Metal buffers are safe to share between threads.
struct Shared(Buffer);
unsafe impl Send for Shared {}
unsafe impl Sync for Shared {}

/// The fixed-base tables of one generator, built once.
#[derive(Default)]
pub struct Tables {
    ct: OnceLock<Shared>,
    fast: Mutex<HashMap<u32, &'static Shared>>,
}

/// A BN254 group with GPU kernels.
pub trait GpuCurve: SWCurveConfig<ScalarField = Fr> {
    /// The kernel prefix (`g1` or `g2`).
    const PRE: &'static str;
    /// The fast-mode window, chosen by measurement (the ignored test `bench`).
    const FAST_W: u32;
    fn layout() -> Layout;
    /// `3 b` (G1 kernels ignore it and use `9 a = 8 a + a`).
    fn b3() -> Self::BaseField;
    fn tables() -> &'static Tables;
}

impl GpuCurve for g1::Config {
    const PRE: &'static str = "g1";
    const FAST_W: u32 = 16;
    fn layout() -> Layout {
        type A = Affine<g1::Config>;
        Layout {
            stride: std::mem::size_of::<A>() as u32,
            off_x: std::mem::offset_of!(A, x) as u32,
            off_y: std::mem::offset_of!(A, y) as u32,
            off_inf: std::mem::offset_of!(A, infinity) as u32,
        }
    }
    fn b3() -> Fq {
        g1::Config::COEFF_B * Fq::from(3u64)
    }
    fn tables() -> &'static Tables {
        static T: OnceLock<Tables> = OnceLock::new();
        T.get_or_init(Tables::default)
    }
}

impl GpuCurve for g2::Config {
    const PRE: &'static str = "g2";
    const FAST_W: u32 = 16;
    fn layout() -> Layout {
        type A = Affine<g2::Config>;
        Layout {
            stride: std::mem::size_of::<A>() as u32,
            off_x: std::mem::offset_of!(A, x) as u32,
            off_y: std::mem::offset_of!(A, y) as u32,
            off_inf: std::mem::offset_of!(A, infinity) as u32,
        }
    }
    fn b3() -> Fq2 {
        g2::Config::COEFF_B * Fq2::from(3u64)
    }
    fn tables() -> &'static Tables {
        static T: OnceLock<Tables> = OnceLock::new();
        T.get_or_init(Tables::default)
    }
}

/// A homogeneous point from the GPU as an arkworks point.
pub fn from_hom<P: SWCurveConfig>(p: &[P::BaseField; 3]) -> Projective<P> {
    let [x, y, z] = *p;
    if z.is_zero() {
        return Projective::zero();
    }
    Projective::new_unchecked(x * z, y * z.square(), z)
}

/// An arkworks point as a homogeneous point for the GPU.
pub fn to_hom<P: SWCurveConfig>(p: &Projective<P>) -> [P::BaseField; 3] {
    let a = p.into_affine();
    if a.infinity {
        [P::BaseField::ZERO, P::BaseField::ONE, P::BaseField::ZERO]
    } else {
        [a.x, a.y, P::BaseField::ONE]
    }
}

/// The windows of the fast kernel. For `w` in `3..=16` the top window has
/// at most `w - 1` bits, so its digit takes no carry out.
fn nwin_of(w: u32) -> u32 {
    assert!((3..=16).contains(&w));
    254u32.div_ceil(w)
}

/// The doublings `2^(w i) G` for `i` in `0..n`.
fn window_bases<P: SWCurveConfig>(w: u32, n: u32) -> Vec<Projective<P>> {
    let mut b = Projective::<P>::from(P::GENERATOR);
    let mut v = Vec::with_capacity(n as usize);
    for _ in 0..n {
        v.push(b);
        for _ in 0..w {
            b.double_in_place();
        }
    }
    v
}

/// Fast table: `(j + 1) 2^(w i) G` in affine form, `j < 2^(w - 1)`.
fn fast_table<P: GpuCurve>(g: &Gpu, w: u32) -> &'static Buffer {
    let t = P::tables();
    let mut map = t.fast.lock().unwrap();
    if let Some(b) = map.get(&w) {
        return &b.0;
    }
    let half = 1usize << (w - 1);
    let bases = window_bases::<P>(w, nwin_of(w));
    let entries: Vec<[P::BaseField; 2]> = bases
        .par_iter()
        .flat_map_iter(|b| {
            let mut v = Vec::with_capacity(half);
            let mut acc = *b;
            for _ in 0..half {
                v.push(acc);
                acc += b;
            }
            Projective::normalize_batch(&v).into_iter().map(|a| [a.x, a.y]).collect::<Vec<_>>()
        })
        .collect();
    let s: &'static Shared = Box::leak(Box::new(Shared(g.buffer_from(&entries))));
    map.insert(w, s);
    &s.0
}

/// CT table: `j 16^i G` in homogeneous form, `j` in `0..=8`, 64 windows.
fn ct_table<P: GpuCurve>(g: &Gpu) -> &'static Buffer {
    &P::tables()
        .ct
        .get_or_init(|| {
            let bases = window_bases::<P>(4, 64);
            let mut entries = Vec::with_capacity(64 * 9);
            for b in &bases {
                let mut acc = Projective::<P>::zero();
                for _ in 0..9 {
                    entries.push(to_hom(&acc));
                    acc += b;
                }
            }
            Shared(g.buffer_from(&entries))
        })
        .0
}

/// Points per thread in the affine conversion: fewer for small batches,
/// so that enough threads run.
fn affine_block(n: usize) -> usize {
    (n / 4096).clamp(2, 16)
}

/// Overwrite a shared buffer with zeros (it held secret scalars).
fn wipe(b: &Buffer, len: usize) {
    unsafe { std::ptr::write_bytes(b.contents() as *mut u8, 0, len) };
}

/// `[s_i] G` for each scalar, on the GPU, in affine form.
///
/// `ct` selects the constant-time kernel (signed 4-bit digits, a full
/// masked scan of each table row, complete formulas) and the branch-free
/// GPU affine conversion. Otherwise the fast kernel uses `w`-bit signed
/// windows, and the CPU converts to affine form (its inversion is much
/// faster than the inversion of one GPU thread, which dominates a small batch).
pub fn fixed_base<P: GpuCurve>(s: &[Fr], ct: bool, w: u32) -> Option<Vec<Affine<P>>> {
    let g = gpu()?;
    let n = s.len();
    if n == 0 {
        return Some(Vec::new());
    }
    let sb = g.buffer_from(s);
    let proj = g.buffer::<[P::BaseField; 3]>(n);
    let b3 = P::b3();
    let name = format!("{}_fb_{}", P::PRE, if ct { "ct" } else { "fast" });
    let fb = if ct {
        vec![Arg::Buf(&sb), Arg::Buf(ct_table::<P>(g)), Arg::Buf(&proj), Arg::Bytes(bytes_of(&b3))]
    } else {
        vec![Arg::Buf(&sb), Arg::Buf(fast_table::<P>(g, w)), Arg::Buf(&proj), Arg::Bytes(bytes_of(&w)), Arg::Bytes(bytes_of(&b3))]
    };
    if !ct {
        g.run(&name, &fb, n);
        wipe(&sb, std::mem::size_of_val(s));
        let h = unsafe { std::slice::from_raw_parts(proj.contents() as *const [P::BaseField; 3], n) };
        return Some(to_affine_cpu(h));
    }
    let out = g.buffer::<Affine<P>>(n);
    let lay = P::layout();
    let (n32, k) = (n as u32, affine_block(n) as u32);
    let aff = [Arg::Buf(&proj), Arg::Buf(&out), Arg::Bytes(bytes_of(&lay)), Arg::Bytes(bytes_of(&n32)), Arg::Bytes(bytes_of(&k))];
    let aff_name = format!("{}_to_affine", P::PRE);
    g.run_many(&[(&name, &fb, n), (&aff_name, &aff, n.div_ceil(k as usize))]);
    wipe(&sb, std::mem::size_of_val(s));
    Some(read(&out, n))
}

/// Homogeneous points to affine form (not constant time).
fn to_affine_cpu<P: SWCurveConfig>(h: &[[P::BaseField; 3]]) -> Vec<Affine<P>> {
    h.par_chunks(1024)
        .flat_map_iter(|c| {
            let mut zi: Vec<P::BaseField> = c.iter().map(|p| p[2]).collect();
            ark_ff::batch_inversion(&mut zi);
            c.iter()
                .zip(zi)
                .map(|(p, zi)| if p[2].is_zero() { Affine::identity() } else { Affine::new_unchecked(p[0] * zi, p[1] * zi) })
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Inputs per lane in the first pass of a select-sum: enough lanes to fill
/// the GPU (about 32k), and more inputs per lane beyond that, because each
/// SIMD reduction costs 5 additions per lane.
fn sum_chunk(total: usize) -> usize {
    (total / 32768).clamp(1, 32)
}

/// Buffers and parameters of the passes that reduce `rows` rows of `len`
/// projective points to one point per row (32 to 1 per pass).
fn reduce_steps<P: GpuCurve>(g: &Gpu, first: Buffer, rows: usize, len: usize) -> (Vec<Buffer>, Vec<SumParams>) {
    let mut bufs = vec![first];
    let mut params = Vec::new();
    let mut cnt = len;
    while cnt > 1 {
        let p = SumParams::new(cnt, rows, 1);
        cnt = p.ngroups as usize;
        bufs.push(g.buffer::<[P::BaseField; 3]>(rows * cnt));
        params.push(p);
    }
    (bufs, params)
}

/// Run `pre` and then the reduction passes, in one command buffer.
fn run_with_reduce<P: GpuCurve>(g: &Gpu, pre: &[(&str, &[Arg], usize)], bufs: &[Buffer], params: &[SumParams]) {
    let b3 = P::b3();
    let name = format!("{}_reduce_simd", P::PRE);
    let args: Vec<[Arg; 4]> = params
        .iter()
        .enumerate()
        .map(|(i, p)| [Arg::Buf(&bufs[i]), Arg::Buf(&bufs[i + 1]), Arg::Bytes(bytes_of(p)), Arg::Bytes(bytes_of(&b3))])
        .collect();
    let mut steps: Vec<(&str, &[Arg], usize)> = pre.to_vec();
    for (a, p) in args.iter().zip(params) {
        steps.push((&name, a, p.threads()));
    }
    g.run_many(&steps);
}

/// `sum_{i : bits[i]} pts[r len + i]` for each row `r`.
pub fn select_sums<P: GpuCurve>(pts: &[Affine<P>], len: usize, bits: &[bool]) -> Option<Vec<Projective<P>>> {
    let g = gpu()?;
    assert_eq!(bits.len(), len);
    if len == 0 || pts.is_empty() {
        return Some(vec![Projective::zero(); if len == 0 { 0 } else { pts.len() / len }]);
    }
    assert_eq!(pts.len() % len, 0);
    let rows = pts.len() / len;
    let pb = g.buffer_from(pts);
    let bb = g.buffer_from(bits);
    let (b3, lay) = (P::b3(), P::layout());
    let sp = SumParams::new(len, rows, sum_chunk(pts.len()));
    let (bufs, params) = reduce_steps::<P>(g, g.buffer::<[P::BaseField; 3]>(rows * sp.ngroups as usize), rows, sp.ngroups as usize);
    let name = format!("{}_select_simd", P::PRE);
    let args = [
        Arg::Buf(&pb),
        Arg::Bytes(bytes_of(&lay)),
        Arg::Buf(&bb),
        Arg::Buf(&bufs[0]),
        Arg::Bytes(bytes_of(&sp)),
        Arg::Bytes(bytes_of(&b3)),
    ];
    run_with_reduce::<P>(g, &[(&name, &args, sp.threads())], &bufs, &params);
    let r: Vec<[P::BaseField; 3]> = read(bufs.last().unwrap(), rows);
    Some(r.iter().map(from_hom).collect())
}

/// The Pippenger window for `n` points (by measurement).
fn msm_window(n: usize) -> u32 {
    match n {
        0..=12287 => 8,
        12288..=98303 => 12,
        98304..=1048575 => 13,
        _ => 16,
    }
}

/// `sum_i s_i b_i` on the GPU (Pippenger with signed digits).
/// `None` if there is no GPU.
pub fn msm<P: GpuCurve>(bases: &[Affine<P>], scalars: &[Fr]) -> Option<Projective<P>> {
    msm_with_window(bases, scalars, msm_window(bases.len()))
}

/// Windows `(offset, width)` of at most `c` bits whose widths sum to 255.
fn windows(c: u32) -> Vec<[u32; 2]> {
    let k = 255u32.div_ceil(c);
    let (base, extra) = (255 / k, 255 % k);
    let mut off = 0;
    (0..k)
        .map(|i| {
            let wid = base + u32::from(i < extra);
            off += wid;
            [off - wid, wid]
        })
        .collect()
}

/// Segment length of the weighted bucket sums on the GPU.
const SEG: usize = 8;
/// The CPU finishes a weighted bucket sum when a row has at most this many entries.
const SEG_CPU: usize = 32;

pub fn msm_with_window<P: GpuCurve>(bases: &[Affine<P>], scalars: &[Fr], c: u32) -> Option<Projective<P>> {
    let g = gpu()?;
    assert_eq!(bases.len(), scalars.len());
    let n = bases.len();
    if n == 0 {
        return Some(Projective::zero());
    }
    let wins = windows(c);
    let nwin = wins.len();
    let hb = 1usize << (wins[0][1] - 1);
    let nb = nwin * hb;
    let mp = MsmParams { n: n as u32, nwin: nwin as u32, hb: hb as u32, pad: 0 };
    let sb = g.buffer_from(scalars);
    let digits = g.buffer::<i32>(nwin * n);
    let counts = g.buffer_from(&vec![0u32; nb]);
    let wb = g.buffer_from(&wins);
    g.run("msm_digits", &[Arg::Buf(&sb), Arg::Buf(&digits), Arg::Buf(&counts), Arg::Bytes(bytes_of(&mp)), Arg::Buf(&wb)], n);
    let cnt: Vec<u32> = read(&counts, nb);
    // Bucket offsets in the sorted list, and tasks of at most `m` entries,
    // so that a full bucket does not run long on one thread. About 2^18
    // tasks keep the GPU busy and the partial sums small.
    let total: u64 = cnt.iter().map(|&x| x as u64).sum();
    let m = total.div_ceil(1 << 18).max(8) as u32;
    let mut offsets = Vec::with_capacity(nb + 1);
    let mut toff = Vec::with_capacity(nb + 1);
    let mut tasks: Vec<[u32; 2]> = Vec::with_capacity(nb * 2);
    let mut acc = 0u32;
    for &x in &cnt {
        offsets.push(acc);
        toff.push(tasks.len() as u32);
        let mut lo = acc;
        while lo < acc + x {
            let hi = (lo + m).min(acc + x);
            tasks.push([lo, hi]);
            lo = hi;
        }
        acc += x;
    }
    toff.push(tasks.len() as u32);
    let cursor = g.buffer_from(&offsets);
    let list = g.buffer::<u32>(acc as usize);
    let tb = g.buffer_from(&tasks);
    let tob = g.buffer_from(&toff);
    let pb = g.buffer_from(bases);
    let hom = |len: usize| g.buffer::<[P::BaseField; 3]>(len);
    let partial = hom(tasks.len());
    let buckets = hom(nb);
    // Levels of the weighted sum: x_0 = buckets, x_{i+1} = run_i.
    let mut lens = vec![hb];
    while *lens.last().unwrap() > SEG_CPU {
        lens.push(lens.last().unwrap().div_ceil(SEG));
    }
    let levels = lens.len() - 1;
    let seg_params: Vec<SegParams> =
        (0..levels).map(|i| SegParams { len: lens[i] as u32, nseg: lens[i + 1] as u32, seglen: SEG as u32, pad: 0 }).collect();
    let accs: Vec<Buffer> = (0..levels).map(|i| hom(nwin * lens[i + 1])).collect();
    let runs: Vec<Buffer> = (0..levels).map(|i| hom(nwin * lens[i + 1])).collect();
    let (b3, lay) = (P::b3(), P::layout());
    let scatter = [Arg::Buf(&digits), Arg::Buf(&cursor), Arg::Buf(&list), Arg::Bytes(bytes_of(&mp))];
    let bucket = [
        Arg::Buf(&pb),
        Arg::Bytes(bytes_of(&lay)),
        Arg::Buf(&list),
        Arg::Buf(&tb),
        Arg::Buf(&partial),
        Arg::Bytes(bytes_of(&b3)),
    ];
    let combine = [Arg::Buf(&partial), Arg::Buf(&tob), Arg::Buf(&buckets), Arg::Bytes(bytes_of(&b3))];
    let seg_args: Vec<[Arg; 5]> = (0..levels)
        .map(|i| {
            let x = if i == 0 { &buckets } else { &runs[i - 1] };
            [Arg::Buf(x), Arg::Buf(&accs[i]), Arg::Buf(&runs[i]), Arg::Bytes(bytes_of(&seg_params[i])), Arg::Bytes(bytes_of(&b3))]
        })
        .collect();
    // The sums of each acc_i row, by SIMD reductions.
    let red: Vec<(Vec<Buffer>, Vec<SumParams>)> = (0..levels).map(|i| reduce_steps::<P>(g, accs[i].clone(), nwin, lens[i + 1])).collect();
    let red_name = format!("{}_reduce_simd", P::PRE);
    let red_args: Vec<Vec<[Arg; 4]>> = red
        .iter()
        .map(|(bufs, params)| {
            params
                .iter()
                .enumerate()
                .map(|(j, p)| [Arg::Buf(&bufs[j]), Arg::Buf(&bufs[j + 1]), Arg::Bytes(bytes_of(p)), Arg::Bytes(bytes_of(&b3))])
                .collect()
        })
        .collect();
    let (bn, cn, sn) = (format!("{}_msm_bucket", P::PRE), format!("{}_msm_combine", P::PRE), format!("{}_msm_segment", P::PRE));
    let mut steps: Vec<(&str, &[Arg], usize)> =
        vec![("msm_scatter", &scatter, nwin * n), (&bn, &bucket, tasks.len()), (&cn, &combine, nb)];
    for i in 0..levels {
        steps.push((&sn, &seg_args[i], nwin * lens[i + 1]));
    }
    for (i, a) in red_args.iter().enumerate() {
        for (j, p) in red[i].1.iter().enumerate() {
            steps.push((&red_name, &a[j], p.threads()));
        }
    }
    g.run_many(&steps);
    // Finish on the CPU. With S = sum x_i (the same at every level) and
    // WS(x) = sum_j (j + 1) x_j: WS(x_i) = sum acc_i + L (WS(x_{i+1}) - S).
    let top: Vec<[P::BaseField; 3]> = read(if levels == 0 { &buckets } else { &runs[levels - 1] }, nwin * lens[levels]);
    let acc_sums: Vec<Vec<[P::BaseField; 3]>> = red.iter().map(|(bufs, _)| read(bufs.last().unwrap(), nwin)).collect();
    let per_window: Vec<Projective<P>> = (0..nwin)
        .into_par_iter()
        .map(|w| {
            let row = &top[w * lens[levels]..(w + 1) * lens[levels]];
            let (mut run, mut ws) = (Projective::<P>::zero(), Projective::<P>::zero());
            for x in row.iter().rev() {
                run += from_hom(x);
                ws += run;
            }
            for i in (0..levels).rev() {
                let mut t = ws - run;
                for _ in 0..SEG.trailing_zeros() {
                    t.double_in_place();
                }
                ws = from_hom(&acc_sums[i][w]) + t;
            }
            ws
        })
        .collect();
    // Horner over the windows: sum_w 2^(off_w) W_w.
    let mut r = Projective::<P>::zero();
    for (w, x) in per_window.iter().enumerate().rev() {
        for _ in 0..wins[w][1] {
            r.double_in_place();
        }
        r += x;
    }
    Some(r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_bn254::{G1Affine, G1Projective, G2Affine, G2Projective};
    use ark_ec::{PrimeGroup, VariableBaseMSM};
    use ark_ff::{One, UniformRand};
    use ark_std::test_rng;

    fn scalars(n: usize) -> Vec<Fr> {
        let mut rng = test_rng();
        let mut s: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
        let special = [Fr::zero(), Fr::one(), -Fr::one(), Fr::from(8u64), -Fr::from(8u64), Fr::from(1u64 << 15), Fr::from(65535u64)];
        for (i, x) in special.iter().enumerate() {
            s[i * 7 % n] = *x;
        }
        s
    }

    fn ops<P: GpuCurve>() {
        let g = gpu().unwrap();
        let mut rng = test_rng();
        let n = 64;
        let pts: Vec<Projective<P>> = (0..n).map(|_| Projective::<P>::from(P::GENERATOR) * Fr::rand(&mut rng)).collect();
        let mut a: Vec<Projective<P>> = pts.clone();
        let mut b: Vec<Projective<P>> = pts.iter().rev().cloned().collect();
        a[0] = Projective::zero();
        b[1] = Projective::zero();
        b[2] = a[2];
        b[3] = -a[3];
        a[4] = Projective::zero();
        b[4] = Projective::zero();
        // Scale a by random Z: (xZ, yZ, Z) is the same point.
        let ha: Vec<[P::BaseField; 3]> = a
            .iter()
            .map(|p| {
                let [x, y, z] = to_hom(p);
                let t = P::BaseField::from(7u64);
                [x * t, y * t, z * t]
            })
            .collect();
        let hb: Vec<[P::BaseField; 3]> = b.iter().map(to_hom).collect();
        let out = g.buffer::<[P::BaseField; 3]>(3 * n);
        let b3 = P::b3();
        g.run(
            &format!("{}_ops_test", P::PRE),
            &[Arg::Buf(&g.buffer_from(&ha)), Arg::Buf(&g.buffer_from(&hb)), Arg::Buf(&out), Arg::Bytes(bytes_of(&b3))],
            n,
        );
        let r: Vec<[P::BaseField; 3]> = read(&out, 3 * n);
        for i in 0..n {
            assert_eq!(from_hom(&r[3 * i]), a[i] + b[i], "add {i}");
            assert_eq!(from_hom(&r[3 * i + 1]), a[i].double(), "dbl {i}");
            assert_eq!(from_hom(&r[3 * i + 2]), a[i] + b[i], "madd {i}");
        }
    }

    #[test]
    fn curve_ops_match_arkworks() {
        ops::<g1::Config>();
        ops::<g2::Config>();
    }

    fn fixed<P: GpuCurve>(n: usize) {
        let s = scalars(n);
        let want: Vec<Affine<P>> = s.par_iter().map(|x| (Projective::<P>::from(P::GENERATOR) * x).into_affine()).collect();
        for (ct, w) in [(true, 4), (false, P::FAST_W), (false, 8), (false, 13)] {
            let got = fixed_base::<P>(&s, ct, w).unwrap();
            for i in 0..n {
                assert_eq!(got[i], want[i], "ct {ct} w {w} i {i}");
                assert_eq!(got[i].infinity, want[i].infinity);
            }
        }
    }

    #[test]
    fn fixed_base_matches_arkworks() {
        fixed::<g1::Config>(1000);
        fixed::<g1::Config>(33);
        fixed::<g2::Config>(700);
    }

    fn sums<P: GpuCurve>(len: usize, rows: usize) {
        let mut rng = test_rng();
        let s = scalars(len * rows);
        let mut pts: Vec<Affine<P>> = s.par_iter().map(|x| (Projective::<P>::from(P::GENERATOR) * x).into_affine()).collect();
        let j = 3 % len;
        pts[j] = Affine::identity();
        let mut bits: Vec<bool> = (0..len).map(|_| ark_std::rand::Rng::gen(&mut rng)).collect();
        bits[j] = true;
        let got = select_sums::<P>(&pts, len, &bits).unwrap();
        for r in 0..rows {
            let want: Projective<P> = pts[r * len..(r + 1) * len].iter().zip(&bits).filter(|(_, b)| **b).map(|(p, _)| *p).sum();
            assert_eq!(got[r], want, "row {r}");
        }
        // No bit set gives the identity.
        let got = select_sums::<P>(&pts[..len], len, &vec![false; len]).unwrap();
        assert!(got[0].is_zero());
    }

    #[test]
    fn select_sums_match_arkworks() {
        sums::<g1::Config>(5000, 3);
        sums::<g1::Config>(1, 2);
        sums::<g2::Config>(3001, 2);
    }

    fn msms<P: GpuCurve>(n: usize) {
        let s = scalars(n);
        let mut b: Vec<Affine<P>> = scalars(n).iter().rev().map(|x| (Projective::<P>::from(P::GENERATOR) * x).into_affine()).collect();
        b[5] = Affine::identity();
        let want = Projective::<P>::msm(&b, &s).unwrap();
        for c in [msm_window(n), 4, 11, 16] {
            assert_eq!(msm_with_window(&b, &s, c).unwrap(), want, "n {n} c {c}");
        }
    }

    #[test]
    fn msm_matches_arkworks() {
        msms::<g1::Config>(3000);
        msms::<g1::Config>(10);
        msms::<g2::Config>(2000);
        // All scalars equal: one full bucket per window.
        let b: Vec<G1Affine> = vec![G1Projective::generator().into_affine(); 50000];
        let s = vec![-Fr::from(5u64); 50000];
        assert_eq!(msm::<g1::Config>(&b, &s).unwrap(), G1Projective::generator() * -Fr::from(250000u64));
        let b: Vec<G2Affine> = vec![G2Projective::generator().into_affine(); 3000];
        assert_eq!(msm::<g2::Config>(&b, &s[..3000]).unwrap(), G2Projective::generator() * -Fr::from(15000u64));
    }

    fn time<T>(f: impl Fn() -> T) -> f64 {
        f();
        let mut best = f64::MAX;
        for _ in 0..3 {
            let t = std::time::Instant::now();
            std::hint::black_box(f());
            best = best.min(t.elapsed().as_secs_f64());
        }
        best * 1e3
    }

    fn bench_curve<P: GpuCurve>() {
        let mut rng = test_rng();
        for n in [2048usize, 20001, 262144] {
            let s: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
            let gen = Projective::<P>::from(P::GENERATOR);
            let cpu = time(|| s.par_iter().map(|x| gen * x).collect::<Vec<_>>());
            print!("{} n {n}: cpu(plain mul) {cpu:.2} ms; ct {:.2} ms", P::PRE, time(|| fixed_base::<P>(&s, true, 4)));
            for w in [12, 14, 15, 16] {
                print!("; w{w} {:.2}", time(|| fixed_base::<P>(&s, false, w)));
            }
            println!();
        }
    }

    fn cpu_select<P: GpuCurve>(pts: &[Affine<P>], bits: &[bool]) -> Projective<P> {
        pts.par_chunks(4096)
            .zip(bits.par_chunks(4096))
            .map(|(p, b)| p.iter().zip(b).filter(|x| *x.1).fold(Projective::<P>::zero(), |a, x| a + x.0))
            .reduce(Projective::<P>::zero, |a, b| a + b)
    }

    /// Select-sum timings, one row.
    #[test]
    #[ignore]
    fn bench_select() {
        let mut rng = test_rng();
        for n in [20001usize, 65536, 131072, 262144, 400000] {
            let s: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
            let bits: Vec<bool> = (0..n).map(|_| ark_std::rand::Rng::gen(&mut rng)).collect();
            let p1 = fixed_base::<g1::Config>(&s, false, 16).unwrap();
            let p2 = fixed_base::<g2::Config>(&s, false, 16).unwrap();
            println!(
                "n {n}: g1 cpu {:.2} gpu {:.2}; g2 cpu {:.2} gpu {:.2}",
                time(|| cpu_select(&p1, &bits)),
                time(|| select_sums(&p1, n, &bits)),
                time(|| cpu_select(&p2, &bits)),
                time(|| select_sums(&p2, n, &bits))
            );
        }
        // Many rows at once (the rows of ct_1 in Dec).
        let (len, rows) = (20001, 64);
        let s: Vec<Fr> = (0..len * rows).map(|_| Fr::rand(&mut rng)).collect();
        let bits: Vec<bool> = (0..len).map(|_| ark_std::rand::Rng::gen(&mut rng)).collect();
        let p1 = fixed_base::<g1::Config>(&s, false, 16).unwrap();
        let cpu = time(|| p1.chunks(len).map(|r| cpu_select(r, &bits)).collect::<Vec<_>>());
        println!("{rows} rows of {len}: g1 cpu {cpu:.2} gpu {:.2}", time(|| select_sums(&p1, len, &bits)));
    }

    /// MSM timings at the sizes of `Dec`.
    #[test]
    #[ignore]
    fn bench_msm() {
        let mut rng = test_rng();
        for n in [6912usize, 22299, 59896, 262144] {
            let s: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
            let p1 = fixed_base::<g1::Config>(&s, false, 16).unwrap();
            let p2 = fixed_base::<g2::Config>(&s, false, 16).unwrap();
            print!("n {n}: g1 cpu {:.2}", time(|| G1Projective::msm(&p1, &s)));
            for c in [6, 8, 10, 11, 12, 13, 14, 16] {
                print!("; c{c} {:.2}", time(|| msm_with_window(&p1, &s, c)));
            }
            print!("\n  g2 cpu {:.2}", time(|| G2Projective::msm(&p2, &s)));
            for c in [6, 8, 10, 11, 12, 13, 14, 16] {
                print!("; c{c} {:.2}", time(|| msm_with_window(&p2, &s, c)));
            }
            println!();
        }
    }

    /// Fixed-base timings: `cargo test --release -p praxis-metal -- --ignored bench --nocapture`
    /// (this also runs `bench_select` and `bench_msm`).
    #[test]
    #[ignore]
    fn bench() {
        bench_curve::<g1::Config>();
        bench_curve::<g2::Config>();
    }
}
