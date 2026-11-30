//! The quotients of a witness (Equation (4)) on the GPU, with a verified check.
//!
//! The verified `Qap::witness_values` gives the values of `A_w`, `B_w` on
//! the `D` points and of `R_w` on the `nu n_c` coset points. The GPU then
//! finds `h_oth` and `R_w` with NTTs of size `|H|`:
//!
//! - For a polynomial `f` of degree below `|S|` with values `v` on a set `S`
//!   of positions, let `Z_S` and `Z_T` be the vanishing polynomials of `S`
//!   and of `T = H \ S`. Then `G = f Z_T` has degree below `|H|`, equals
//!   `v Z_T` on `S` and `0` on `T`. One inverse NTT on `H` gives `G`.
//! - On the coset `g H`, `Z_S Z_T = X^|H| - 1 = g^|H| - 1 =: c`, so
//!   `f = G Z_S / c`. One coset NTT gives `G` on `g H`.
//! - With `S = P` for `A_w`, `B_w` and `S = [0, nu n_c)` (`Z_S = Z_Pr`,
//!   `Z_Pr Z_0 = Z_P`) for `R_w`: `Z_0 R_w = G_r Z_P / c`, so
//!   `h_oth = (A_w B_w - Z_0 R_w) / Z = (G_a G_b Z_P / c^2 - G_r / c) (X - rho)`
//!   on `g H`. One inverse coset NTT gives `h_oth`, and one gives `R_w`.
//! - `L_rho = Z / Z(rho)`, so `h_key = (h_oth - 1 / Z(rho)) / (X - rho)`
//!   (a division by `X - rho` on the CPU).
//!
//! The GPU code is not verified. The verified `qcheck::check_quotients_vals`
//! tests both identities of Equation (4) at a random point `y`, with
//! `A_w(y) = sum_k A_w(pt_k) L_k(y)` from the verified values and the
//! verified `Qap::lagrange_at(y)`. The GPU never sees `y`.
//! On a failed check the caller uses the verified CPU path.

use crate::domain::Block;
use crate::qap::{Qap, WitnessPolys};
use crate::vbridge::{constraint_to_v, from_v, from_v_vec, to_v, to_v_vec};
use ark_bn254::Fr;
use ark_ff::{Field, One, UniformRand, Zero};
use ark_std::rand::SeedableRng;
use praxis_bqs::System;
use praxis_metal::ntt::{limbs, submit, Plan};
use praxis_metal::{bytes_of, Arg, Gpu};
use rand_chacha::ChaCha20Rng;
use std::sync::{Arc, Mutex};
use vstd::prelude::Ghost;

/// `QAP_MAX_BLOCKS` in `ntt.metal`.
const MAX_BLOCKS: usize = 64;

#[repr(C)]
#[derive(Clone, Copy)]
struct VanArgs {
    shift: [u64; 4],
    log_n: u32,
    nb: u32,
    pad: [u32; 2],
    c: [[u64; 4]; MAX_BLOCKS],
    logs: [u32; MAX_BLOCKS],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct QuoArgs {
    shift: [u64; 4],
    rho: [u64; 4],
    cinv: [u64; 4],
    cinv2: [u64; 4],
    log_n: u32,
    pad: [u32; 3],
}

/// The arguments of `qap_vanish` for the blocks, on the coset `shift H`.
fn van_args(blocks: &[Block], shift: Fr, log_n: u32) -> Option<VanArgs> {
    if blocks.len() > MAX_BLOCKS {
        return None;
    }
    let mut bs = blocks.to_vec();
    bs.sort_by_key(|b| b.log);
    let mut a = VanArgs { shift: limbs(&shift), log_n, nb: bs.len() as u32, pad: [0; 2], c: [[0; 4]; MAX_BLOCKS], logs: [0; MAX_BLOCKS] };
    for (i, b) in bs.iter().enumerate() {
        a.c[i] = limbs(&b.c);
        a.logs[i] = b.log;
    }
    Some(a)
}

/// The NTT plan of the domain, made once.
fn plan(g: &Gpu, log: u32, w: Fr) -> Arc<Plan> {
    static CACHE: Mutex<Option<Arc<Plan>>> = Mutex::new(None);
    let mut c = CACHE.lock().unwrap();
    match c.as_ref() {
        Some(p) if p.log == log && p.w == w => p.clone(),
        _ => {
            let p = Arc::new(Plan::new(g, log, w));
            *c = Some(p.clone());
            p
        }
    }
}

/// A buffer of `n` elements: `v`, then zeros.
fn upload(g: &Gpu, v: &[Fr], n: usize) -> praxis_metal::ntt::Buffer {
    assert!(v.len() <= n);
    let b = g.buffer::<Fr>(n);
    unsafe { std::ptr::copy_nonoverlapping(v.as_ptr(), b.contents() as *mut Fr, v.len()) };
    b
}

/// The first `n` elements of a buffer.
fn view(b: &praxis_metal::ntt::Buffer, n: usize) -> &[Fr] {
    assert!(b.length() as usize >= n * std::mem::size_of::<Fr>());
    unsafe { std::slice::from_raw_parts(b.contents() as *const Fr, n) }
}

fn trace(msg: &str, t: std::time::Instant) {
    if std::env::var_os("PRAXIS_TRACE").is_some() {
        eprintln!("[praxis]   gpu: {msg:<28} {:.3} s", t.elapsed().as_secs_f64());
    }
}

/// `h_key`, `h_oth`, `R_w` from the values of `A_w`, `B_w` on the `D`
/// points and of `R_w` on the `nu n_c` coset points (not checked). `None`
/// if the top coefficients do not vanish (then `w` is not a witness, or
/// the GPU failed).
pub fn quotients(q: &Qap, av: &[Fr], bv: &[Fr], rv: &[Fr]) -> Option<WitnessPolys> {
    let g = praxis_metal::gpu()?;
    let (log, n, d, m) = (q.dom.log_h, q.dom.size, q.d, q.nu * q.n_c);
    if av.len() != d || bv.len() != d || rv.len() != m || d > n || m >= d {
        return None;
    }
    let t = std::time::Instant::now();
    let plan = plan(g, log, q.dom.gen);
    let shift = from_v(&q.v.shift);
    let one = Fr::one();
    let blocks_pr = q.dom.blocks(0, m);
    let va_q = van_args(&q.blocks_q, one, log)?;
    let va_p0 = van_args(&q.blocks_p0, one, log)?;
    let va_p = van_args(&q.blocks_p, shift, log)?;
    let va_pr = van_args(&blocks_pr, shift, log)?;
    let cinv = (shift.pow([n as u64]) - one).inverse()?;
    let qa = QuoArgs { shift: limbs(&shift), rho: limbs(&q.rho), cinv: limbs(&cinv), cinv2: limbs(&cinv.square()), log_n: log, pad: [0; 3] };
    let (ga, gb, gr) = (upload(g, av, n), upload(g, bv, n), upload(g, rv, n));
    let (zq, z0) = (g.buffer::<Fr>(d), g.buffer::<Fr>(m));
    let (zp, zpr) = (g.buffer::<Fr>(n), g.buffer::<Fr>(n));
    trace("plan and upload", t);
    let t = std::time::Instant::now();
    let shift_inv = shift.inverse()?;
    submit(g, |e| {
        // Z_T on the points: Z_Q on P, Z_Q Z_0 on [0, nu n_c).
        e.threads("qap_vanish", &[Arg::Buf(&zq), Arg::Buf(&plan.tw), Arg::Bytes(bytes_of(&va_q))], d);
        e.threads("qap_vanish", &[Arg::Buf(&z0), Arg::Buf(&plan.tw), Arg::Bytes(bytes_of(&va_p0))], m);
        // Z_P and Z_Pr on g H.
        e.threads("qap_vanish", &[Arg::Buf(&zp), Arg::Buf(&plan.tw), Arg::Bytes(bytes_of(&va_p))], n);
        e.threads("qap_vanish", &[Arg::Buf(&zpr), Arg::Buf(&plan.tw), Arg::Bytes(bytes_of(&va_pr))], n);
        e.threads("fr_mul_into", &[Arg::Buf(&ga), Arg::Buf(&zq)], d);
        e.threads("fr_mul_into", &[Arg::Buf(&gb), Arg::Buf(&zq)], d);
        e.threads("fr_mul_into", &[Arg::Buf(&gr), Arg::Buf(&zq)], m);
        e.threads("fr_mul_into", &[Arg::Buf(&gr), Arg::Buf(&z0)], m);
        // Positions are bit-reversed: the inverse NTT is a DIT pass, and
        // the coset NTT (DIF) gives the coset values in position order.
        for x in [&ga, &gb, &gr] {
            plan.dit(e, x, true);
            plan.scale_pow(e, x, plan.n_inv(), shift, n);
            plan.dif(e, x, false);
        }
        e.threads("qap_quot", &[Arg::Buf(&ga), Arg::Buf(&gb), Arg::Buf(&gr), Arg::Buf(&zp), Arg::Buf(&zpr), Arg::Buf(&plan.tw), Arg::Bytes(bytes_of(&qa))], n);
        for x in [&ga, &gr] {
            plan.dit(e, x, true);
            plan.scale_pow(e, x, plan.n_inv(), shift_inv, n);
        }
    });
    trace("kernels", t);
    let t = std::time::Instant::now();
    let (ho, r) = (view(&ga, n), view(&gr, n));
    if ho[d..].iter().any(|x| !x.is_zero()) || r[m..].iter().any(|x| !x.is_zero()) {
        return None;
    }
    // h_key = (h_oth - 1 / Z(rho)) / (X - rho), with a zero remainder.
    let zri = q.z_rho.inverse()?;
    let mut hk = vec![Fr::zero(); d - 1];
    let mut carry = Fr::zero();
    for k in (1..d).rev() {
        carry = ho[k] + q.rho * carry;
        hk[k - 1] = carry;
    }
    if !(ho[0] - zri + q.rho * carry).is_zero() {
        return None;
    }
    let wp = WitnessPolys { h_key: hk, h_oth: ho[..d].to_vec(), r_w: r[..m].to_vec() };
    trace("read and divide", t);
    Some(wp)
}

/// The quotients of `w` on the GPU, checked by the verified
/// `qcheck::check_quotients_vals` at a random point. `None` if `w` is not a
/// witness, the GPU fails, or the check fails.
pub fn witness_polys<S: System + ?Sized>(q: &Qap, sys: &S, w: &[bool]) -> Option<WitnessPolys> {
    // A random point that is not in P (so `lagrange_at` gives `Some`).
    let mut rng = ChaCha20Rng::from_entropy();
    let y = loop {
        let y = Fr::rand(&mut rng);
        if !q.z_p(y).is_zero() {
            break y;
        }
    };
    let vy = to_v(&y);
    // The Lagrange values `L_k(y)` on a CPU thread while the values and the GPU run.
    let (res, lag) = std::thread::scope(|s| {
        let h = s.spawn(|| {
            let t = std::time::Instant::now();
            let lag = q.v.lagrange_at(&vy);
            trace("L_k(y) (CPU)", t);
            lag
        });
        let t = std::time::Instant::now();
        let get = |t: usize| constraint_to_v(&sys.constraint(t));
        let res = q.v.witness_values(&get, Ghost::assume_new(), w).and_then(|(av, bv, rv)| {
            trace("witness values (CPU)", t);
            let wp = quotients(q, &from_v_vec(&av), &from_v_vec(&bv), &from_v_vec(&rv))?;
            Some((wp, av, bv))
        });
        (res, h.join().expect("lagrange thread"))
    });
    let ((wp, av, bv), lag) = (res?, lag?);
    let t = std::time::Instant::now();
    let ok = praxis_vcore::qcheck::check_quotients_vals(&q.v, Ghost::assume_new(), w, &to_v_vec(&wp.h_key), &to_v_vec(&wp.h_oth), &to_v_vec(&wp.r_w), &vy, &av, &bv, Ghost::assume_new(), &lag);
    trace("verified check (CPU)", t);
    if !ok {
        eprintln!("[praxis] the GPU quotients failed the check; the CPU computes them");
        return None;
    }
    Some(wp)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::{Params, Preset};
    use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
    use praxis_bqs::synthetic::random_satisfiable;
    use praxis_bqs::Shape;

    #[test]
    fn gpu_ntt_matches_ark_poly_and_vcore() {
        let g = praxis_metal::gpu().expect("Metal device");
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        for log in [12u32, 22, 23] {
            let n = 1usize << log;
            let dom = Radix2EvaluationDomain::<Fr>::new(n).unwrap();
            let plan = Plan::new(g, log, dom.group_gen);
            let a: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
            assert_eq!(plan.fft(g, &a), dom.fft(&a), "fft 2^{log}");
            if log == 23 {
                continue;
            }
            assert_eq!(plan.ifft(g, &a), dom.ifft(&a), "ifft 2^{log}");
            let s = from_v(&praxis_vcore::field::fr::from_u64(5));
            let cd = dom.get_coset(s).unwrap();
            assert_eq!(plan.coset_fft(g, &a, s), cd.fft(&a), "coset fft 2^{log}");
            assert_eq!(plan.coset_ifft(g, &a, s), cd.ifft(&a), "coset ifft 2^{log}");
            if log == 12 {
                use praxis_vcore::ntt as vn;
                let (va, vw, vs) = (to_v_vec(&a), to_v(&dom.group_gen), to_v(&s));
                let f = from_v_vec;
                assert_eq!(plan.fft(g, &a), f(&vn::fft(&va, &vw, Ghost::assume_new())));
                assert_eq!(plan.ifft(g, &a), f(&vn::ifft(&va, &vw, Ghost::assume_new())));
                assert_eq!(plan.coset_fft(g, &a, s), f(&vn::coset_fft(&va, &vw, &vs, Ghost::assume_new())));
                assert_eq!(plan.coset_ifft(g, &a, s), f(&vn::coset_ifft(&va, &vw, &vs, Ghost::assume_new())));
            }
        }
    }

    fn qap_of(shape: Shape, seed: u64) -> (praxis_bqs::Bqs, Vec<bool>, Qap) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let (sys, w) = random_satisfiable(&mut rng, shape, 3);
        let q = Qap::new(&Params::new(shape, &Preset::toy()).unwrap());
        (sys, w, q)
    }

    #[test]
    fn gpu_quotients_equal_cpu() {
        for (shape, seed) in [
            (Shape { n_vars: 40, n_constraints: 3, max_products: 3 }, 1),
            (Shape { n_vars: 300, n_constraints: 7, max_products: 15 }, 2),
            (Shape { n_vars: 2000, n_constraints: 20, max_products: 63 }, 3),
        ] {
            let (sys, w, q) = qap_of(shape, seed);
            let cpu = q.witness_polys_cpu(&sys, &w).unwrap();
            let (av, bv, rv) = q.witness_values(&sys, &w);
            let gq = quotients(&q, &av, &bv, &rv).expect("GPU quotients");
            assert_eq!(gq.h_key, cpu.h_key, "h_key {shape:?}");
            assert_eq!(gq.h_oth, cpu.h_oth, "h_oth {shape:?}");
            assert_eq!(gq.r_w, cpu.r_w, "r_w {shape:?}");
            let gp = witness_polys(&q, &sys, &w).expect("checked GPU quotients");
            assert_eq!(gp.h_key, cpu.h_key);
        }
    }

    #[test]
    fn check_rejects_wrong_quotients() {
        let shape = Shape { n_vars: 300, n_constraints: 7, max_products: 15 };
        let (sys, w, q) = qap_of(shape, 4);
        let wp = q.witness_polys_cpu(&sys, &w).unwrap();
        let y = Fr::from(1234567u64);
        let get = |t: usize| constraint_to_v(&sys.constraint(t));
        let (a, b) = q.v.ab_at(&get, Ghost::assume_new(), &to_v(&y)).unwrap();
        let check = |hk: &[Fr], ho: &[Fr], r: &[Fr], w: &[bool]| {
            praxis_vcore::qcheck::check_quotients(&q.v, Ghost::assume_new(), w, &to_v_vec(hk), &to_v_vec(ho), &to_v_vec(r), &to_v(&y), &a, &b)
        };
        assert!(check(&wp.h_key, &wp.h_oth, &wp.r_w, &w));
        let mut hk = wp.h_key.clone();
        hk[3] += Fr::one();
        assert!(!check(&hk, &wp.h_oth, &wp.r_w, &w));
        let mut ho = wp.h_oth.clone();
        ho[0] += Fr::one();
        assert!(!check(&wp.h_key, &ho, &wp.r_w, &w));
        let mut r = wp.r_w.clone();
        r[0] = Fr::one();
        assert!(!check(&wp.h_key, &wp.h_oth, &r, &w), "r not allowed");
        // Another witness vector: the quotients no longer fit.
        let mut w2 = w.clone();
        w2[1] = !w2[1];
        assert!(!check(&wp.h_key, &wp.h_oth, &wp.r_w, &w2));
        // The check from the values and the Lagrange values.
        let (av, bv, _) = q.v.witness_values(&get, Ghost::assume_new(), &w).unwrap();
        let lag = q.v.lagrange_at(&to_v(&y)).unwrap();
        let check_v = |hk: &[Fr], r: &[Fr]| {
            praxis_vcore::qcheck::check_quotients_vals(&q.v, Ghost::assume_new(), &w, &to_v_vec(hk), &to_v_vec(&wp.h_oth), &to_v_vec(r), &to_v(&y), &av, &bv, Ghost::assume_new(), &lag)
        };
        assert!(check_v(&wp.h_key, &wp.r_w));
        assert!(!check_v(&hk, &wp.r_w));
        assert!(!check_v(&wp.h_key, &r));
    }
}
