//! Radix-2 NTT over `Fr` on the GPU (kernels in `shaders/ntt.metal`).
//!
//! A `Plan` holds the twiddle tables of one size `n = 2^log` and one root
//! `w`. The vector functions `fft`, `ifft`, `coset_fft`, `coset_ifft` take
//! and give natural order, with the semantics of `praxis_vcore::ntt` and
//! ark-poly: `fft(a)[j] = a(w^j)`, `coset_fft(a, g)[j] = a(g w^j)`, and the
//! inverses. The buffer functions `dit` and `dif` work in place and skip the
//! permutation: `dit` takes bit-reversed input, `dif` gives bit-reversed output.

use crate::ctx::{Arg, Gpu};
use ark_bn254::Fr;
use ark_ff::{Field, One};
pub use metal::Buffer;
use metal::{CommandQueue, ComputeCommandEncoderRef, MTLSize};
use rayon::prelude::*;
use std::sync::OnceLock;

/// The largest block of the local kernels (`NTT_LOCAL_MAX` in the shader).
const LOCAL_LOG_MAX: u32 = 9;

/// The Montgomery limbs of `x`.
pub fn limbs(x: &Fr) -> [u64; 4] {
    (x.0).0
}

/// An open compute encoder. All steps run in order.
pub struct Enc<'a> {
    pub gpu: &'a Gpu,
    enc: &'a ComputeCommandEncoderRef,
}

impl Enc<'_> {
    fn bind(&self, name: &str, args: &[Arg]) -> metal::ComputePipelineState {
        let p = self.gpu.pipeline(name);
        self.enc.set_compute_pipeline_state(&p);
        for (i, a) in args.iter().enumerate() {
            match a {
                Arg::Buf(b) => self.enc.set_buffer(i as u64, Some(b), 0),
                Arg::Bytes(x) => self.enc.set_bytes(i as u64, x.len() as u64, x.as_ptr() as *const _),
            }
        }
        p
    }

    /// Run `name` over `n` threads.
    pub fn threads(&self, name: &str, args: &[Arg], n: usize) {
        if n == 0 {
            return;
        }
        let p = self.bind(name, args);
        let tg = p.max_total_threads_per_threadgroup().min(256);
        self.enc.dispatch_threads(MTLSize::new(n as u64, 1, 1), MTLSize::new(tg, 1, 1));
    }

    /// Run `name` over `groups` threadgroups of `tg` threads.
    pub fn groups(&self, name: &str, args: &[Arg], groups: usize, tg: usize) {
        let _ = self.bind(name, args);
        self.enc.dispatch_thread_groups(MTLSize::new(groups as u64, 1, 1), MTLSize::new(tg as u64, 1, 1));
    }
}

fn queue(g: &Gpu) -> &'static CommandQueue {
    static Q: OnceLock<CommandQueue> = OnceLock::new();
    Q.get_or_init(|| g.device.new_command_queue())
}

/// Encode the steps of `f` in one command buffer, run it, and wait.
pub fn submit<R>(g: &Gpu, f: impl FnOnce(&Enc) -> R) -> R {
    let cb = queue(g).new_command_buffer();
    let enc = cb.new_compute_command_encoder();
    let r = f(&Enc { gpu: g, enc });
    enc.end_encoding();
    cb.commit();
    cb.wait_until_completed();
    if cb.status() == metal::MTLCommandBufferStatus::Error {
        panic!("Metal command buffer failed");
    }
    r
}

/// `[x^(2^b) for b in 0..32]`.
fn pow2_table(x: Fr) -> [[u64; 4]; 32] {
    let mut t = [[0u64; 4]; 32];
    let mut y = x;
    for e in t.iter_mut() {
        *e = limbs(&y);
        y.square_in_place();
    }
    t
}

/// `[x^j for j in 0..len]`, in parallel chunks.
pub fn powers(x: Fr, len: usize) -> Vec<Fr> {
    let mut v = vec![Fr::one(); len];
    v.par_chunks_mut(1 << 14).enumerate().for_each(|(c, ch)| {
        let mut y = x.pow([(c << 14) as u64]);
        for e in ch.iter_mut() {
            *e = y;
            y *= x;
        }
    });
    v
}

#[repr(C)]
#[derive(Clone, Copy)]
struct ScaleArgs {
    c: [u64; 4],
    gp: [[u64; 4]; 32],
}

/// The twiddle tables of one NTT size.
pub struct Plan {
    pub log: u32,
    pub n: usize,
    pub w: Fr,
    /// `w^j` for `j < n / 2`.
    pub tw: Buffer,
    /// `w^-j` for `j < n / 2`.
    pub itw: Buffer,
    n_inv: Fr,
    local_log: u32,
}

impl Plan {
    /// The plan of size `2^log` for a primitive `2^log`-th root `w`.
    pub fn new(g: &Gpu, log: u32, w: Fr) -> Self {
        assert!(log <= 28, "size at most 2^28");
        let n = 1usize << log;
        let half = (n / 2).max(1);
        let tw = g.buffer_from(&powers(w, half));
        let itw = g.buffer_from(&powers(w.inverse().expect("w != 0"), half));
        let n_inv = Fr::from(n as u64).inverse().unwrap();
        // The local kernels need 2^(k-1) threads in one threadgroup.
        let max_tg = g.pipeline("ntt_dit_local").max_total_threads_per_threadgroup().min(g.pipeline("ntt_dif_local").max_total_threads_per_threadgroup());
        let mut local_log = LOCAL_LOG_MAX.min(log);
        while local_log > 1 && (1u64 << (local_log - 1)) > max_tg {
            local_log -= 1;
        }
        Self { log, n, w, tw, itw, n_inv, local_log }
    }

    fn table(&self, inv: bool) -> &Buffer {
        if inv {
            &self.itw
        } else {
            &self.tw
        }
    }

    /// In place: bit-reversed input, natural output. With `inv`, the root is `w^-1`
    /// (no scaling by `1/n`).
    pub fn dit(&self, e: &Enc, a: &Buffer, inv: bool) {
        if self.log == 0 {
            return;
        }
        let tw = self.table(inv);
        let k = self.local_log;
        if k >= 1 {
            let p = [k, self.log];
            e.groups("ntt_dit_local", &[Arg::Buf(a), Arg::Buf(tw), Arg::Bytes(crate::bytes_of(&p))], self.n >> k, 1 << (k - 1));
        }
        for lm in k..self.log {
            let p = [lm, self.log];
            e.threads("ntt_dit_stage", &[Arg::Buf(a), Arg::Buf(tw), Arg::Bytes(crate::bytes_of(&p))], self.n / 2);
        }
    }

    /// In place: natural input, bit-reversed output. With `inv`, the root is `w^-1`.
    pub fn dif(&self, e: &Enc, a: &Buffer, inv: bool) {
        if self.log == 0 {
            return;
        }
        let tw = self.table(inv);
        let k = self.local_log;
        for lm in (k..self.log).rev() {
            let p = [lm, self.log];
            e.threads("ntt_dif_stage", &[Arg::Buf(a), Arg::Buf(tw), Arg::Bytes(crate::bytes_of(&p))], self.n / 2);
        }
        if k >= 1 {
            let p = [k, self.log];
            e.groups("ntt_dif_local", &[Arg::Buf(a), Arg::Buf(tw), Arg::Bytes(crate::bytes_of(&p))], self.n >> k, 1 << (k - 1));
        }
    }

    /// `dst[bitrev(i)] = src[i]` for `i < n`.
    pub fn bitrev(&self, e: &Enc, src: &Buffer, dst: &Buffer) {
        e.threads("ntt_bitrev", &[Arg::Buf(src), Arg::Buf(dst), Arg::Bytes(crate::bytes_of(&self.log))], self.n);
    }

    /// `a[i] = c g^i a[i]` for `i < len`.
    pub fn scale_pow(&self, e: &Enc, a: &Buffer, c: Fr, g: Fr, len: usize) {
        let s = ScaleArgs { c: limbs(&c), gp: pow2_table(g) };
        e.threads("ntt_scale_pow", &[Arg::Buf(a), Arg::Bytes(crate::bytes_of(&s))], len);
    }

    /// `1 / n`.
    pub fn n_inv(&self) -> Fr {
        self.n_inv
    }

    fn upload(&self, g: &Gpu, a: &[Fr]) -> Buffer {
        assert!(a.len() <= self.n, "input longer than the NTT size");
        let b = g.buffer::<Fr>(self.n);
        unsafe { std::ptr::copy_nonoverlapping(a.as_ptr(), b.contents() as *mut Fr, a.len()) };
        b
    }

    /// `out[j] = a(w^j)`. `a` is padded with zeros to `n`.
    pub fn fft(&self, g: &Gpu, a: &[Fr]) -> Vec<Fr> {
        self.coset_fft(g, a, Fr::one())
    }

    /// The coefficients `c` with `c(w^j) = e[j]`.
    pub fn ifft(&self, g: &Gpu, e: &[Fr]) -> Vec<Fr> {
        self.coset_ifft(g, e, Fr::one())
    }

    /// `out[j] = a(s w^j)`.
    pub fn coset_fft(&self, g: &Gpu, a: &[Fr], s: Fr) -> Vec<Fr> {
        let src = self.upload(g, a);
        let dst = g.buffer::<Fr>(self.n);
        submit(g, |e| {
            if !s.is_one() {
                self.scale_pow(e, &src, Fr::one(), s, self.n);
            }
            self.bitrev(e, &src, &dst);
            self.dit(e, &dst, false);
        });
        crate::read(&dst, self.n)
    }

    /// The coefficients `c` with `c(s w^j) = e[j]`, for `s != 0`.
    pub fn coset_ifft(&self, g: &Gpu, ev: &[Fr], s: Fr) -> Vec<Fr> {
        assert_eq!(ev.len(), self.n, "one value for each point");
        let src = self.upload(g, ev);
        let dst = g.buffer::<Fr>(self.n);
        let si = s.inverse().expect("s != 0");
        submit(g, |e| {
            self.bitrev(e, &src, &dst);
            self.dit(e, &dst, true);
            self.scale_pow(e, &dst, self.n_inv, si, self.n);
        });
        crate::read(&dst, self.n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu;
    use ark_ff::{FftField, UniformRand};
    use ark_std::test_rng;

    fn naive_eval(a: &[Fr], x: Fr) -> Fr {
        a.iter().rev().fold(Fr::from(0u64), |acc, c| acc * x + c)
    }

    /// Radix-2 recursive FFT on the CPU (reference).
    fn cpu_fft(a: &[Fr], w: Fr) -> Vec<Fr> {
        let n = a.len();
        if n == 1 {
            return a.to_vec();
        }
        let ev: Vec<Fr> = a.iter().step_by(2).copied().collect();
        let od: Vec<Fr> = a.iter().skip(1).step_by(2).copied().collect();
        let (e, o) = (cpu_fft(&ev, w * w), cpu_fft(&od, w * w));
        let mut out = vec![Fr::from(0u64); n];
        let mut x = Fr::one();
        for j in 0..n / 2 {
            out[j] = e[j] + x * o[j];
            out[j + n / 2] = e[j] - x * o[j];
            x *= w;
        }
        out
    }

    #[test]
    fn ntt_matches_cpu() {
        let g = gpu().expect("Metal device");
        let mut rng = test_rng();
        for log in [0u32, 1, 2, 3, 5, 8, 9, 10, 11, 14] {
            let n = 1usize << log;
            let w = Fr::get_root_of_unity(n as u64).unwrap();
            let plan = Plan::new(g, log, w);
            let a: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
            let want = cpu_fft(&a, w);
            assert_eq!(plan.fft(g, &a), want, "fft log {log}");
            assert_eq!(plan.ifft(g, &want), a, "ifft log {log}");
            let s = Fr::from(5u64);
            let ce = plan.coset_fft(g, &a, s);
            for j in [0, n / 2, n - 1] {
                assert_eq!(ce[j], naive_eval(&a, s * w.pow([j as u64])), "coset fft log {log} j {j}");
            }
            assert_eq!(plan.coset_ifft(g, &ce, s), a, "coset ifft log {log}");
        }
    }

    #[test]
    fn ntt_matches_cpu_large() {
        let g = gpu().expect("Metal device");
        let mut rng = test_rng();
        for log in [18u32, 20] {
            let n = 1usize << log;
            let w = Fr::get_root_of_unity(n as u64).unwrap();
            let plan = Plan::new(g, log, w);
            let a: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
            let want = cpu_fft(&a, w);
            assert_eq!(plan.fft(g, &a), want, "fft log {log}");
            assert_eq!(plan.ifft(g, &want), a, "ifft log {log}");
            let s = Fr::from(7u64);
            let ce = plan.coset_fft(g, &a, s);
            let sa: Vec<Fr> = a.iter().zip(powers(s, n)).map(|(x, y)| *x * y).collect();
            assert_eq!(ce, cpu_fft(&sa, w), "coset fft log {log}");
            assert_eq!(plan.coset_ifft(g, &ce, s), a, "coset ifft log {log}");
        }
    }
}
