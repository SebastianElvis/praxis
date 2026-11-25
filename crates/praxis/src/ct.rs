//! Fixed-base scalar multiplication with a uniform schedule (M7).
//!
//! Encryption multiplies the generators by its secret coins. A leak of the
//! coins leaks the message. This module removes the secret-dependent
//! branches and memory accesses at the group level:
//!
//! - The scalar is recoded into signed 4-bit digits without branches.
//! - Each window reads all 9 table entries and selects one by arithmetic
//!   masking (multiplication by 0 or 1).
//! - The addition is the complete projective formula for `a = 0` curves of
//!   Renes, Costello, and Batina (2016, Algorithm 7). It has no special
//!   cases, so the identity and doubling need no branch.
//!
//! Limit: the base-field arithmetic of arkworks is not constant-time (its
//! Montgomery reduction ends with a conditional subtraction). So this code
//! removes the large leaks, but it does not give a full constant-time
//! guarantee.
//!
//! [`set_constant_time`] turns the mode on or off. The default is on.

use ark_ec::short_weierstrass::{Affine, Projective, SWCurveConfig};
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup};

use ark_ff::{AdditiveGroup, BigInteger, Field, One, PrimeField, Zero};
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, Ordering};
use zeroize::Zeroize;

static CT: AtomicBool = AtomicBool::new(true);

/// Turn the uniform-schedule mode on or off for fixed-base multiplication.
pub fn set_constant_time(on: bool) {
    CT.store(on, Ordering::SeqCst);
}

pub fn constant_time_enabled() -> bool {
    CT.load(Ordering::SeqCst)
}

const W: usize = 4;
const N_ENTRIES: usize = (1 << (W - 1)) + 1; // |digit| in 0..=8

/// A point in homogeneous projective coordinates `(X : Y : Z)`.
#[derive(Clone, Copy)]
struct Hom<F: Field> {
    x: F,
    y: F,
    z: F,
}

impl<F: Field> Hom<F> {
    fn identity() -> Self {
        Self { x: F::zero(), y: F::one(), z: F::zero() }
    }

    /// Complete addition for `y^2 = x^3 + b` (RCB16, Algorithm 7), `b3 = 3b`.
    fn add(&self, o: &Self, b3: F) -> Self {
        let (x1, y1, z1) = (self.x, self.y, self.z);
        let (x2, y2, z2) = (o.x, o.y, o.z);
        let mut t0 = x1 * x2;
        let mut t1 = y1 * y2;
        let mut t2 = z1 * z2;
        let mut t3 = x1 + y1;
        let mut t4 = x2 + y2;
        t3 *= t4;
        t4 = t0 + t1;
        t3 -= t4;
        t4 = y1 + z1;
        let mut x3 = y2 + z2;
        t4 *= x3;
        x3 = t1 + t2;
        t4 -= x3;
        x3 = x1 + z1;
        let mut y3 = x2 + z2;
        x3 *= y3;
        y3 = t0 + t2;
        y3 = x3 - y3;
        x3 = t0.double();
        t0 += x3;
        t2 *= b3;
        let mut z3 = t1 + t2;
        t1 -= t2;
        y3 *= b3;
        x3 = t4 * y3;
        t2 = t3 * t1;
        x3 = t2 - x3;
        y3 *= t0;
        t1 *= z3;
        y3 = t1 + y3;
        t0 *= t3;
        z3 *= t4;
        z3 += t0;
        Self { x: x3, y: y3, z: z3 }
    }
}

/// Branch-free signed recoding: digits in `[-8, 8]` with `k = sum d_i 16^i`.
fn recode(bits: &[bool]) -> Vec<i8> {
    let n_win = bits.len().div_ceil(W);
    let mut out = Vec::with_capacity(n_win + 1);
    let mut carry: i32 = 0;
    for i in 0..n_win {
        let mut nib: i32 = 0;
        for b in 0..W {
            let idx = i * W + b;
            let bit = if idx < bits.len() { bits[idx] as i32 } else { 0 };
            nib |= bit << b;
        }
        let v = nib + carry; // 0..=16
        let c = (v + 8) >> 4; // 1 if v >= 8
        out.push((v - (c << 4)) as i8);
        carry = c;
    }
    out.push(carry as i8);
    out
}

/// Field element 0 or 1 without a branch on the secret.
fn bit<F: Field>(b: u64) -> F {
    F::from(b)
}

/// Fixed-base multiplication with the uniform schedule, for `a = 0` curves.
pub fn gen_muls_sw<P: SWCurveConfig>(scalars: &[P::ScalarField]) -> Vec<Affine<P>> {
    assert!(P::COEFF_A.is_zero(), "the formulas need a = 0");
    let b3 = P::COEFF_B.double() + P::COEFF_B;
    let n_bits = P::ScalarField::MODULUS_BIT_SIZE as usize;
    let n_win = n_bits.div_ceil(W) + 1;
    // table[i][j] = j 16^i G for j in 0..=8.
    let mut base = Projective::<P>::generator();
    let mut table: Vec<Vec<Hom<P::BaseField>>> = Vec::with_capacity(n_win);
    for _ in 0..n_win {
        let mut row = Vec::with_capacity(N_ENTRIES);
        let mut acc = Projective::<P>::zero();
        for _ in 0..N_ENTRIES {
            let a = acc.into_affine();
            row.push(match a.xy() {
                Some((x, y)) => Hom { x, y, z: P::BaseField::one() },
                None => Hom::identity(),
            });
            acc += base;
        }
        table.push(row);
        for _ in 0..W {
            base.double_in_place();
        }
    }
    let homs: Vec<Hom<P::BaseField>> = scalars
        .par_iter()
        .map(|s| {
            let mut bits = s.into_bigint().to_bits_le();
            bits.truncate(n_bits);
            let mut digits = recode(&bits);
            bits.zeroize();
            let mut acc = Hom::<P::BaseField>::identity();
            for (i, d) in digits.iter().enumerate() {
                let d = *d as i32;
                let neg = ((d >> 31) & 1) as u64; // 1 if d < 0
                let abs = ((d ^ -(neg as i32)) + neg as i32) as u64;
                let mut sel = Hom { x: P::BaseField::zero(), y: P::BaseField::zero(), z: P::BaseField::zero() };
                for (j, e) in table[i].iter().enumerate() {
                    // m = 1 exactly when j == abs, without a branch.
                    let diff = (j as u64) ^ abs;
                    let m = 1 ^ ((diff | diff.wrapping_neg()) >> 63);
                    let mf: P::BaseField = bit(m);
                    sel.x += e.x * mf;
                    sel.y += e.y * mf;
                    sel.z += e.z * mf;
                }
                // Negate y when d < 0: y * (1 - 2 neg).
                let sign = P::BaseField::one() - bit::<P::BaseField>(neg).double();
                sel.y *= sign;
                acc = acc.add(&sel, b3);
            }
            digits.zeroize();
            acc
        })
        .collect();
    // Batch normalization (public outputs).
    let mut zs: Vec<P::BaseField> = homs.iter().map(|h| h.z).collect();
    ark_ff::batch_inversion(&mut zs);
    homs.iter()
        .zip(zs)
        .map(|(h, zi)| if h.z.is_zero() { Affine::<P>::identity() } else { Affine::<P>::new_unchecked(h.x * zi, h.y * zi) })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_bn254::{Fr, G1Projective, G2Projective};
    use ark_ff::UniformRand;
    use ark_std::test_rng;

    #[test]
    fn matches_arkworks() {
        let mut rng = test_rng();
        let mut s: Vec<Fr> = (0..50).map(|_| Fr::rand(&mut rng)).collect();
        s.push(Fr::zero());
        s.push(Fr::one());
        s.push(-Fr::one());
        s.push(Fr::from(8u64));
        let g1 = gen_muls_sw::<ark_bn254::g1::Config>(&s);
        let g2 = gen_muls_sw::<ark_bn254::g2::Config>(&s);
        for (i, x) in s.iter().enumerate() {
            assert_eq!(g1[i], (G1Projective::generator() * x).into_affine());
            assert_eq!(g2[i], (G2Projective::generator() * x).into_affine());
        }
    }

    #[test]
    fn recode_roundtrip() {
        for k in [0u64, 1, 7, 8, 15, 16, 255, 0x8888_8888, u64::MAX] {
            let bits: Vec<bool> = (0..64).map(|i| k >> i & 1 == 1).collect();
            let d = recode(&bits);
            let v: i128 = d.iter().enumerate().map(|(i, x)| (*x as i128) << (4 * i)).sum();
            assert_eq!(v, k as i128);
            assert!(d.iter().all(|x| (-8..=8).contains(x)));
        }
    }
}
