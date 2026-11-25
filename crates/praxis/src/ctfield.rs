//! Constant-time arithmetic in the BN254 fields `F_p`, `F_p2`, and the
//! conversion of `F_r` scalars to bits.
//!
//! Elements use the Montgomery form of arkworks (`R = 2^256`), so they
//! convert to and from arkworks without arithmetic. Every operation runs
//! the same instructions for all values: the final subtractions and the
//! selections use masks, not branches.

use ark_bn254::{Fq, Fq2, Fr};
use ark_ff::{BigInt, MontConfig};
use std::marker::PhantomData;

/// The constants of a 4-limb Montgomery field.
pub trait Limbs4: Copy + Send + Sync + std::fmt::Debug + Eq + 'static {
    const P: [u64; 4];
    /// `-P^{-1} mod 2^64`.
    const INV: u64;
    /// `R mod P`, the Montgomery form of 1.
    const R: [u64; 4];
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FqLimbs;
impl Limbs4 for FqLimbs {
    const P: [u64; 4] = <ark_bn254::FqConfig as MontConfig<4>>::MODULUS.0;
    const INV: u64 = <ark_bn254::FqConfig as MontConfig<4>>::INV;
    const R: [u64; 4] = <ark_bn254::FqConfig as MontConfig<4>>::R.0;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrLimbs;
impl Limbs4 for FrLimbs {
    const P: [u64; 4] = <ark_bn254::FrConfig as MontConfig<4>>::MODULUS.0;
    const INV: u64 = <ark_bn254::FrConfig as MontConfig<4>>::INV;
    const R: [u64; 4] = <ark_bn254::FrConfig as MontConfig<4>>::R.0;
}

#[inline(always)]
fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let t = a as u128 + b as u128 + carry as u128;
    (t as u64, (t >> 64) as u64)
}

#[inline(always)]
fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let t = (a as u128).wrapping_sub(b as u128 + borrow as u128);
    (t as u64, ((t >> 64) as u64) & 1)
}

#[inline(always)]
fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    let t = a as u128 + (b as u128) * (c as u128) + carry as u128;
    (t as u64, (t >> 64) as u64)
}

/// `a` where `mask = 0`, `b` where `mask = !0`.
#[inline(always)]
fn select4(a: &[u64; 4], b: &[u64; 4], mask: u64) -> [u64; 4] {
    std::array::from_fn(|i| a[i] ^ (mask & (a[i] ^ b[i])))
}

/// `!0` if `x == 0`, else `0`.
#[inline(always)]
pub fn mask_is_zero(x: u64) -> u64 {
    // (x | -x) has its top bit set exactly when x != 0.
    ((x | x.wrapping_neg()) >> 63).wrapping_sub(1)
}

/// `x - P` if `x >= P`, else `x`, without a branch (`x < 2P`).
#[inline(always)]
fn reduce_once<C: Limbs4>(x: [u64; 4], carry: u64) -> [u64; 4] {
    let mut d = [0u64; 4];
    let mut b = 0;
    for i in 0..4 {
        (d[i], b) = sbb(x[i], C::P[i], b);
    }
    // Take d when there was a carry out, or when there was no borrow.
    let take = mask_is_zero(b) | carry.wrapping_neg();
    select4(&x, &d, take)
}

/// An element of `F_P` in Montgomery form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fe<C: Limbs4>(pub [u64; 4], PhantomData<C>);

impl<C: Limbs4> Fe<C> {
    pub const fn from_mont(l: [u64; 4]) -> Self {
        Self(l, PhantomData)
    }
    pub fn zero() -> Self {
        Self::from_mont([0; 4])
    }

    pub fn add(&self, o: &Self) -> Self {
        let mut s = [0u64; 4];
        let mut c = 0;
        for i in 0..4 {
            (s[i], c) = adc(self.0[i], o.0[i], c);
        }
        Self::from_mont(reduce_once::<C>(s, c))
    }

    pub fn sub(&self, o: &Self) -> Self {
        let mut d = [0u64; 4];
        let mut b = 0;
        for i in 0..4 {
            (d[i], b) = sbb(self.0[i], o.0[i], b);
        }
        // Add P back when there was a borrow.
        let m = b.wrapping_neg();
        let mut c = 0;
        for i in 0..4 {
            (d[i], c) = adc(d[i], C::P[i] & m, c);
        }
        Self::from_mont(d)
    }

    pub fn neg(&self) -> Self {
        Self::zero().sub(self)
    }

    pub fn double(&self) -> Self {
        self.add(self)
    }

    /// Montgomery product (CIOS).
    pub fn mul(&self, o: &Self) -> Self {
        let (a, b) = (&self.0, &o.0);
        let mut t = [0u64; 6];
        for i in 0..4 {
            let mut c = 0;
            for j in 0..4 {
                (t[j], c) = mac(t[j], a[j], b[i], c);
            }
            let (x, c2) = adc(t[4], c, 0);
            t[4] = x;
            t[5] = c2;
            let m = t[0].wrapping_mul(C::INV);
            let (_, mut c) = mac(t[0], m, C::P[0], 0);
            for j in 1..4 {
                (t[j - 1], c) = mac(t[j], m, C::P[j], c);
            }
            let (x, c3) = adc(t[4], c, 0);
            t[3] = x;
            t[4] = t[5] + c3;
        }
        Self::from_mont(reduce_once::<C>([t[0], t[1], t[2], t[3]], t[4]))
    }

    /// `self` where `mask = 0`, `o` where `mask = !0`.
    pub fn select(&self, o: &Self, mask: u64) -> Self {
        Self::from_mont(select4(&self.0, &o.0, mask))
    }

    pub fn is_zero_mask(&self) -> u64 {
        mask_is_zero(self.0[0] | self.0[1] | self.0[2] | self.0[3])
    }

    /// `self^(P-2)`, the inverse for nonzero `self`. The exponent is public,
    /// so the square-and-multiply schedule is fixed.
    pub fn inverse(&self) -> Self {
        let mut e = C::P;
        e[0] -= 2; // P is odd and large, so no borrow.
        let mut acc = Self::one();
        for i in (0..256).rev() {
            acc = acc.mul(&acc);
            if (e[i / 64] >> (i % 64)) & 1 == 1 {
                acc = acc.mul(self);
            }
        }
        acc
    }

    /// The Montgomery form of 1.
    pub fn one() -> Self {
        Self::from_mont(C::R)
    }

    /// The canonical integer of the element (out of Montgomery form).
    pub fn to_canonical(&self) -> [u64; 4] {
        self.mul(&Self::from_mont([1, 0, 0, 0])).0
    }
}

pub type CtFq = Fe<FqLimbs>;

pub fn fq_to_ct(x: &Fq) -> CtFq {
    CtFq::from_mont((x.0).0)
}

pub fn fq_from_ct(x: &CtFq) -> Fq {
    Fq::new_unchecked(BigInt(x.0))
}

/// The canonical little-endian limbs of a scalar, in constant time.
pub fn fr_canonical(s: &Fr) -> [u64; 4] {
    Fe::<FrLimbs>::from_mont((s.0).0).to_canonical()
}

/// `F_p2 = F_p[u]/(u^2 + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CtFq2 {
    pub c0: CtFq,
    pub c1: CtFq,
}

impl CtFq2 {
    pub fn from_ark(x: &Fq2) -> Self {
        Self { c0: fq_to_ct(&x.c0), c1: fq_to_ct(&x.c1) }
    }
    pub fn to_ark(&self) -> Fq2 {
        Fq2::new(fq_from_ct(&self.c0), fq_from_ct(&self.c1))
    }
}

/// The field operations that the complete formulas need.
pub trait CtF: Copy + Send + Sync {
    fn zero() -> Self;
    fn add(&self, o: &Self) -> Self;
    fn sub(&self, o: &Self) -> Self;
    fn mul(&self, o: &Self) -> Self;
    fn neg(&self) -> Self;
    fn select(&self, o: &Self, mask: u64) -> Self;
    fn is_zero_mask(&self) -> u64;
    fn inverse(&self) -> Self;
    fn double(&self) -> Self {
        self.add(self)
    }
}

impl CtF for CtFq {
    fn zero() -> Self {
        Fe::zero()
    }
    fn add(&self, o: &Self) -> Self {
        Fe::add(self, o)
    }
    fn sub(&self, o: &Self) -> Self {
        Fe::sub(self, o)
    }
    fn mul(&self, o: &Self) -> Self {
        Fe::mul(self, o)
    }
    fn neg(&self) -> Self {
        Fe::neg(self)
    }
    fn select(&self, o: &Self, mask: u64) -> Self {
        Fe::select(self, o, mask)
    }
    fn is_zero_mask(&self) -> u64 {
        Fe::is_zero_mask(self)
    }
    fn inverse(&self) -> Self {
        Fe::inverse(self)
    }
}

impl CtF for CtFq2 {
    fn zero() -> Self {
        Self { c0: Fe::zero(), c1: Fe::zero() }
    }
    fn add(&self, o: &Self) -> Self {
        Self { c0: self.c0.add(&o.c0), c1: self.c1.add(&o.c1) }
    }
    fn sub(&self, o: &Self) -> Self {
        Self { c0: self.c0.sub(&o.c0), c1: self.c1.sub(&o.c1) }
    }
    fn mul(&self, o: &Self) -> Self {
        // (a0 + a1 u)(b0 + b1 u) = (a0 b0 - a1 b1) + ((a0 + a1)(b0 + b1) - a0 b0 - a1 b1) u.
        let v0 = self.c0.mul(&o.c0);
        let v1 = self.c1.mul(&o.c1);
        let s = self.c0.add(&self.c1).mul(&o.c0.add(&o.c1));
        Self { c0: v0.sub(&v1), c1: s.sub(&v0).sub(&v1) }
    }
    fn neg(&self) -> Self {
        Self { c0: self.c0.neg(), c1: self.c1.neg() }
    }
    fn select(&self, o: &Self, mask: u64) -> Self {
        Self { c0: self.c0.select(&o.c0, mask), c1: self.c1.select(&o.c1, mask) }
    }
    fn is_zero_mask(&self) -> u64 {
        self.c0.is_zero_mask() & self.c1.is_zero_mask()
    }
    fn inverse(&self) -> Self {
        // (c0 + c1 u)^-1 = (c0 - c1 u) / (c0^2 + c1^2).
        let n = self.c0.mul(&self.c0).add(&self.c1.mul(&self.c1)).inverse();
        Self { c0: self.c0.mul(&n), c1: self.c1.neg().mul(&n) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::{Field, PrimeField, UniformRand, Zero};
    use ark_std::test_rng;

    #[test]
    fn fq_matches_arkworks() {
        let mut rng = test_rng();
        let mut vals: Vec<Fq> = (0..200).map(|_| Fq::rand(&mut rng)).collect();
        vals.extend([Fq::zero(), Fq::from(1u64), -Fq::from(1u64), Fq::from(2u64)]);
        for a in &vals {
            for b in vals.iter().take(20) {
                let (ca, cb) = (fq_to_ct(a), fq_to_ct(b));
                assert_eq!(fq_from_ct(&ca.add(&cb)), *a + b);
                assert_eq!(fq_from_ct(&ca.sub(&cb)), *a - b);
                assert_eq!(fq_from_ct(&ca.mul(&cb)), *a * b);
            }
            if !a.is_zero() {
                assert_eq!(fq_from_ct(&fq_to_ct(a).inverse()), a.inverse().unwrap());
            }
            assert_eq!(fq_to_ct(a).is_zero_mask() == !0, a.is_zero());
        }
    }

    #[test]
    fn fq2_matches_arkworks() {
        let mut rng = test_rng();
        for _ in 0..100 {
            let (a, b) = (Fq2::rand(&mut rng), Fq2::rand(&mut rng));
            let (ca, cb) = (CtFq2::from_ark(&a), CtFq2::from_ark(&b));
            assert_eq!(ca.mul(&cb).to_ark(), a * b);
            assert_eq!(ca.sub(&cb).to_ark(), a - b);
            assert_eq!(ca.inverse().to_ark(), a.inverse().unwrap());
        }
    }

    #[test]
    fn scalar_canonical() {
        let mut rng = test_rng();
        for _ in 0..100 {
            let s = Fr::rand(&mut rng);
            assert_eq!(fr_canonical(&s), s.into_bigint().0);
        }
        assert_eq!(fr_canonical(&Fr::zero()), [0; 4]);
        assert_eq!(fr_canonical(&-Fr::from(1u64)), (-Fr::from(1u64)).into_bigint().0);
    }
}
