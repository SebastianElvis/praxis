//! The domain `H` of order `2^L` in bit-reversed order (Section 4.4).
//!
//! Position `i` holds `h^{bitrev_L(i)}` for a generator `h` of `H`. An
//! aligned run of `2^s` positions is a coset `delta G_s` of the subgroup of
//! order `2^s`, so its vanishing polynomial is `X^{2^s} - delta^{2^s}`. Any
//! range of positions splits into `O(L)` aligned runs (blocks). This gives
//! fast vanishing polynomials, evaluation, and interpolation on ranges.
//!
//! Every method calls the verified `praxis_vcore::domain::Domain`. This
//! file only converts between arkworks and vcore values.

use crate::vbridge::{from_v, from_v_vec, to_v, to_v_vec};
use ark_bn254::Fr;
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
use praxis_vcore::domain as vd;
use vstd::prelude::Ghost;

pub struct BitRevDomain {
    pub log_h: u32,
    pub size: usize,
    pub gen: Fr,
    /// The verified domain.
    pub v: vd::Domain,
}

impl Clone for BitRevDomain {
    fn clone(&self) -> Self {
        let v = vd::Domain { log: self.v.log, size: self.v.size, gen: self.v.gen };
        Self { log_h: self.log_h, size: self.size, gen: self.gen, v }
    }
}

impl std::fmt::Debug for BitRevDomain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BitRevDomain").field("log_h", &self.log_h).field("size", &self.size).finish()
    }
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
    fn to_v(&self) -> vd::Block {
        vd::Block { start: self.start, log: self.log as usize, delta: to_v(&self.delta), c: to_v(&self.c) }
    }
    fn from_v(b: &vd::Block) -> Self {
        Block { start: b.start, log: b.log as u32, delta: from_v(&b.delta), c: from_v(&b.c) }
    }
}

fn to_v_blocks(bs: &[Block]) -> Vec<vd::Block> {
    bs.iter().map(Block::to_v).collect()
}

pub fn bitrev(i: usize, bits: u32) -> usize {
    praxis_vcore::ntt::bitrev(i, bits as usize)
}

impl BitRevDomain {
    pub fn new(log_h: u32) -> Self {
        let size = 1usize << log_h;
        let gen = Radix2EvaluationDomain::<Fr>::new(size).expect("domain").group_gen;
        Self { log_h, size, gen, v: vd::Domain::new(log_h as usize, to_v(&gen)) }
    }

    /// The element at position `i`.
    pub fn elem(&self, i: usize) -> Fr {
        from_v(&self.v.elem(i))
    }

    /// All elements at positions `0..len`.
    pub fn elems(&self, len: usize) -> Vec<Fr> {
        from_v_vec(&praxis_vcore::qap::elems(&self.v, len))
    }

    /// Split `[start, end)` into aligned blocks, in increasing position order.
    pub fn blocks(&self, start: usize, end: usize) -> Vec<Block> {
        self.v.blocks(start, end).iter().map(Block::from_v).collect()
    }

    /// `prod_b (x^{2^{s_b}} - c_b)` over the blocks.
    pub fn vanishing_eval(&self, blocks: &[Block], x: Fr) -> Fr {
        from_v(&self.v.vanishing_eval(&to_v_blocks(blocks), &to_v(&x)))
    }

    /// Coefficients of `prod_b (X^{2^{s_b}} - c_b)`.
    pub fn vanishing_coeffs(&self, blocks: &[Block]) -> Vec<Fr> {
        from_v_vec(&self.v.vanishing_coeffs(&to_v_blocks(blocks), Ghost::assume_new(), Ghost::assume_new()))
    }

    /// Values of `f` at the positions of `b`, in position order.
    pub fn eval_on_block(&self, f: &[Fr], b: &Block) -> Vec<Fr> {
        from_v_vec(&self.v.eval_on_block(&to_v_vec(f), &b.to_v()))
    }

    /// The polynomial of degree below `2^s` with the given values at the
    /// positions of `b` (position order).
    pub fn interp_on_block(&self, vals: &[Fr], b: &Block) -> Vec<Fr> {
        assert_eq!(vals.len(), b.len());
        from_v_vec(&self.v.interp_on_block(&to_v_vec(vals), &b.to_v()))
    }

    /// The polynomial of degree below `vals.len()` with value `vals[i]` at
    /// position `i`, for `i` in `0..vals.len()`.
    pub fn interpolate_prefix(&self, vals: &[Fr]) -> Vec<Fr> {
        assert!(vals.len() <= self.size);
        from_v_vec(&self.v.interpolate_prefix(&to_v_vec(vals)))
    }

    /// Values of `f` at positions `0..len`.
    pub fn evaluate_prefix(&self, f: &[Fr], len: usize) -> Vec<Fr> {
        assert!(len <= self.size);
        from_v_vec(&self.v.evaluate_prefix(&to_v_vec(f), len))
    }
}

/// `f * (X^m - c)`.
pub fn mul_binomial(f: &[Fr], m: usize, c: Fr) -> Vec<Fr> {
    from_v_vec(&vd::mul_binomial(&to_v_vec(f), m, &to_v(&c)))
}

/// Inverses of all entries (all must be nonzero).
pub fn inverses(v: &[Fr]) -> Vec<Fr> {
    use ark_ff::Zero;
    assert!(v.iter().all(|x| !x.is_zero()), "inverses of zero");
    from_v_vec(&praxis_vcore::qap::batch_inverse(&to_v_vec(v)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext::Ext;
    use ark_ff::{Field, One, UniformRand, Zero};
    use ark_std::test_rng;

    #[test]
    fn blocks_are_cosets() {
        let d = BitRevDomain::new(6);
        for b in d.blocks(5, 50) {
            let z = d.vanishing_coeffs(&[b]);
            for i in b.start..b.start + b.len() {
                assert!(Ext::eval(&z, d.elem(i)).is_zero());
            }
        }
        // All 64 positions are distinct elements of order dividing 64.
        let all = d.elems(64);
        for (i, x) in all.iter().enumerate() {
            assert_eq!(x.pow([64u64]), Fr::one());
            assert_eq!(*x, d.elem(i));
            for y in &all[..i] {
                assert_ne!(x, y);
            }
        }
    }

    #[test]
    fn vanishing_range() {
        let d = BitRevDomain::new(7);
        let bl = d.blocks(13, 101);
        let z = d.vanishing_coeffs(&bl);
        assert_eq!(z.len(), 101 - 13 + 1);
        for i in 0..128 {
            let v = Ext::eval(&z, d.elem(i));
            assert_eq!(v.is_zero(), (13..101).contains(&i));
            assert_eq!(v, d.vanishing_eval(&bl, d.elem(i)));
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

    #[test]
    fn batch_inverses() {
        let mut rng = test_rng();
        let v: Vec<Fr> = (0..33).map(|_| Fr::rand(&mut rng)).collect();
        for (x, y) in v.iter().zip(inverses(&v)) {
            assert_eq!(*x * y, Fr::one());
        }
        let f: Vec<Fr> = (0..5).map(|_| Fr::rand(&mut rng)).collect();
        let c = Fr::rand(&mut rng);
        let g = mul_binomial(&f, 3, c);
        let x = Fr::rand(&mut rng);
        assert_eq!(Ext::eval(&g, x), Ext::eval(&f, x) * (x.pow([3u64]) - c));
    }
}
