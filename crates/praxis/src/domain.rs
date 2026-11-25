//! The domain `H` of order `2^L` in bit-reversed order (Section 4.4).
//!
//! Position `i` holds `h^{bitrev_L(i)}` for a generator `h` of `H`. An
//! aligned run of `2^s` positions is a coset `delta G_s` of the subgroup of
//! order `2^s`, so its vanishing polynomial is `X^{2^s} - delta^{2^s}`. Any
//! range of positions splits into `O(L)` aligned runs (blocks). This gives
//! fast vanishing polynomials, evaluation, and interpolation on ranges.

use ark_bn254::Fr;
use ark_ff::{batch_inversion, Field, One, Zero};
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
use rayon::prelude::*;

#[derive(Clone, Debug)]
pub struct BitRevDomain {
    pub log_h: u32,
    pub size: usize,
    pub gen: Fr,
}

/// An aligned block of positions `[start, start + 2^log)`.
#[derive(Clone, Copy, Debug)]
pub struct Block {
    pub start: usize,
    pub log: u32,
    /// The coset shift `delta`, the element at position `start`.
    pub delta: Fr,
    /// `delta^{2^log}`: the block's vanishing polynomial is `X^{2^log} - c`.
    pub c: Fr,
}

impl Block {
    pub fn len(&self) -> usize {
        1 << self.log
    }
}

pub fn bitrev(i: usize, bits: u32) -> usize {
    if bits == 0 {
        0
    } else {
        i.reverse_bits() >> (usize::BITS - bits)
    }
}

fn domain(log: u32) -> Radix2EvaluationDomain<Fr> {
    Radix2EvaluationDomain::new(1 << log).expect("domain")
}

impl BitRevDomain {
    pub fn new(log_h: u32) -> Self {
        let size = 1usize << log_h;
        Self { log_h, size, gen: domain(log_h).group_gen }
    }

    /// The element at position `i`.
    pub fn elem(&self, i: usize) -> Fr {
        self.gen.pow([bitrev(i, self.log_h) as u64])
    }

    /// All elements at positions `0..len`.
    pub fn elems(&self, len: usize) -> Vec<Fr> {
        (0..len).into_par_iter().map(|i| self.elem(i)).collect()
    }

    /// Split `[start, end)` into aligned blocks, in increasing position order.
    pub fn blocks(&self, mut start: usize, end: usize) -> Vec<Block> {
        let mut out = Vec::new();
        while start < end {
            let mut log = if start == 0 { self.log_h } else { start.trailing_zeros().min(self.log_h) };
            while start + (1 << log) > end {
                log -= 1;
            }
            let delta = self.elem(start);
            out.push(Block { start, log, delta, c: delta.pow([1u64 << log]) });
            start += 1 << log;
        }
        out
    }

    /// `prod_b (x^{2^{s_b}} - c_b)` over the blocks.
    pub fn vanishing_eval(blocks: &[Block], x: Fr) -> Fr {
        // x^{2^s} for s up to the largest block.
        let max = blocks.iter().map(|b| b.log).max().unwrap_or(0) as usize;
        let mut pows = [Fr::zero(); 33];
        pows[0] = x;
        for s in 1..=max {
            pows[s] = pows[s - 1].square();
        }
        blocks.iter().map(|b| pows[b.log as usize] - b.c).product()
    }

    /// Coefficients of `prod_b (X^{2^{s_b}} - c_b)`.
    pub fn vanishing_coeffs(blocks: &[Block]) -> Vec<Fr> {
        let mut f = vec![Fr::one()];
        for b in blocks {
            f = mul_binomial(&f, b.len(), b.c);
        }
        f
    }

    /// Values of `f` at the positions of `b`, in position order.
    pub fn eval_on_block(f: &[Fr], b: &Block) -> Vec<Fr> {
        let m = b.len();
        // Reduce modulo X^m - c.
        let mut r = vec![Fr::zero(); m];
        let mut scale = Fr::one();
        for chunk in f.chunks(m) {
            for (o, x) in r.iter_mut().zip(chunk) {
                *o += scale * x;
            }
            scale *= b.c;
        }
        if m == 1 {
            return r;
        }
        // g(Y) = r(delta Y), evaluated at the subgroup in natural order.
        let mut p = Fr::one();
        for x in r.iter_mut() {
            *x *= p;
            p *= b.delta;
        }
        domain(b.log).fft_in_place(&mut r);
        (0..m).map(|j| r[bitrev(j, b.log)]).collect()
    }

    /// The polynomial of degree below `2^s` with the given values at the
    /// positions of `b` (position order).
    pub fn interp_on_block(vals: &[Fr], b: &Block) -> Vec<Fr> {
        let m = b.len();
        assert_eq!(vals.len(), m);
        if m == 1 {
            return vals.to_vec();
        }
        let mut r: Vec<Fr> = (0..m).map(|k| vals[bitrev(k, b.log)]).collect();
        domain(b.log).ifft_in_place(&mut r);
        let di = b.delta.inverse().unwrap();
        let mut p = Fr::one();
        for x in r.iter_mut() {
            *x *= p;
            p *= di;
        }
        r
    }

    /// The polynomial of degree below `vals.len()` with value `vals[i]` at
    /// position `i`, for `i` in `0..vals.len()`.
    pub fn interpolate_prefix(&self, vals: &[Fr]) -> Vec<Fr> {
        let blocks = self.blocks(0, vals.len());
        // Incremental CRT. Blocks shrink, so the vanishing polynomial of
        // the earlier (larger) blocks is constant on each later block.
        let mut f: Vec<Fr> = Vec::new();
        let mut done: Vec<Block> = Vec::new();
        for b in &blocks {
            let fb = Self::eval_on_block(&f, b);
            let mb = {
                let mut acc = Fr::one();
                for e in &done {
                    acc *= b.delta.pow([1u64 << e.log]) - e.c;
                }
                acc
            };
            let mb_inv = mb.inverse().unwrap();
            let u_vals: Vec<Fr> = vals[b.start..b.start + b.len()]
                .iter()
                .zip(&fb)
                .map(|(v, x)| (*v - x) * mb_inv)
                .collect();
            let mut u = Self::interp_on_block(&u_vals, b);
            for e in &done {
                u = mul_binomial(&u, e.len(), e.c);
            }
            if f.len() < u.len() {
                f.resize(u.len(), Fr::zero());
            }
            f.par_iter_mut().zip(u.par_iter()).for_each(|(a, b)| *a += b);
            done.push(*b);
        }
        f.resize(vals.len(), Fr::zero());
        f
    }

    /// Values of `f` at positions `0..len`.
    pub fn evaluate_prefix(&self, f: &[Fr], len: usize) -> Vec<Fr> {
        let mut out = Vec::with_capacity(len);
        for b in self.blocks(0, len) {
            out.extend(Self::eval_on_block(f, &b));
        }
        out
    }
}

/// `f * (X^m - c)`.
pub fn mul_binomial(f: &[Fr], m: usize, c: Fr) -> Vec<Fr> {
    let mut out = vec![Fr::zero(); f.len() + m];
    out[m..].par_iter_mut().zip(f.par_iter()).for_each(|(o, x)| *o = *x);
    out[..f.len()].par_iter_mut().zip(f.par_iter()).for_each(|(o, x)| *o -= c * x);
    out
}

/// Inverses of all entries (all must be nonzero).
pub fn inverses(v: &[Fr]) -> Vec<Fr> {
    let mut out = v.to_vec();
    batch_inversion(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext::Ext;
    use ark_ff::UniformRand;
    use ark_std::test_rng;

    #[test]
    fn blocks_are_cosets() {
        let d = BitRevDomain::new(6);
        for b in d.blocks(5, 50) {
            let z = BitRevDomain::vanishing_coeffs(&[b]);
            for i in b.start..b.start + b.len() {
                assert!(Ext::eval(&z, d.elem(i)).is_zero());
            }
        }
        // All 64 positions are distinct elements of order dividing 64.
        let all = d.elems(64);
        for (i, x) in all.iter().enumerate() {
            assert_eq!(x.pow([64u64]), Fr::one());
            for y in &all[..i] {
                assert_ne!(x, y);
            }
        }
    }

    #[test]
    fn vanishing_range() {
        let d = BitRevDomain::new(7);
        let bl = d.blocks(13, 101);
        let z = BitRevDomain::vanishing_coeffs(&bl);
        assert_eq!(z.len(), 101 - 13 + 1);
        for i in 0..128 {
            let v = Ext::eval(&z, d.elem(i));
            assert_eq!(v.is_zero(), (13..101).contains(&i));
            assert_eq!(v, BitRevDomain::vanishing_eval(&bl, d.elem(i)));
        }
    }

    #[test]
    fn interpolation_roundtrip() {
        let d = BitRevDomain::new(7);
        let mut rng = test_rng();
        for len in [1usize, 2, 3, 7, 64, 77, 100, 128] {
            let vals: Vec<Fr> = (0..len).map(|_| Fr::rand(&mut rng)).collect();
            let f = d.interpolate_prefix(&vals);
            assert_eq!(f.len(), len);
            for i in 0..len {
                assert_eq!(Ext::eval(&f, d.elem(i)), vals[i], "len {len} pos {i}");
            }
            assert_eq!(d.evaluate_prefix(&f, len), vals);
        }
    }
}
