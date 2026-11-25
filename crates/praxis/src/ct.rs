//! Constant-time fixed-base scalar multiplication on BN254 (M7).
//!
//! Encryption multiplies the generators by its secret coins. A leak of the
//! coins leaks the message. This module runs the same instructions and the
//! same memory accesses for every scalar:
//!
//! - [`crate::ctfield`] gives `F_p` and `F_p2` arithmetic without
//!   value-dependent branches (masked final subtraction, Fermat inversion).
//! - The scalar leaves Montgomery form through the same arithmetic.
//! - The scalar is recoded into signed 4-bit digits without branches.
//! - Each window reads all 9 table entries and selects one with masks.
//! - The addition is the complete projective formula for `a = 0` curves of
//!   Renes, Costello, and Batina (2016, Algorithm 7). It has no special
//!   cases, so the identity and doubling need no branch.
//! - The batch normalization replaces a zero `Z` by 1 with a mask, uses
//!   Montgomery's trick, and inverts once by a fixed exponentiation.
//!
//! The table holds multiples of the public generator, so its construction
//! uses arkworks. [`set_constant_time`] turns the mode on or off. The
//! default is on.

use crate::ctfield::{fq_from_ct, fq_to_ct, fr_canonical, mask_is_zero, CtF, CtFq, CtFq2};
use ark_bn254::{Fr, G1Affine, G1Projective, G2Affine, G2Projective};
use ark_ec::short_weierstrass::SWCurveConfig;
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup};
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;
use zeroize::Zeroize;

static CT: AtomicBool = AtomicBool::new(true);

/// Turn the constant-time mode on or off for fixed-base multiplication.
pub fn set_constant_time(on: bool) {
    CT.store(on, Ordering::SeqCst);
}

pub fn constant_time_enabled() -> bool {
    CT.load(Ordering::SeqCst)
}

const W: usize = 4;
const N_ENTRIES: usize = (1 << (W - 1)) + 1; // |digit| in 0..=8
const N_BITS: usize = 254;
const N_WIN: usize = N_BITS.div_ceil(W) + 1;

/// A point in homogeneous projective coordinates `(X : Y : Z)`.
#[derive(Clone, Copy)]
struct Hom<F: CtF> {
    x: F,
    y: F,
    z: F,
}

impl<F: CtF> Hom<F> {
    fn identity(one: F) -> Self {
        Self { x: F::zero(), y: one, z: F::zero() }
    }

    fn select(&self, o: &Self, mask: u64) -> Self {
        Self { x: self.x.select(&o.x, mask), y: self.y.select(&o.y, mask), z: self.z.select(&o.z, mask) }
    }

    /// Complete addition for `y^2 = x^3 + b` (RCB16, Algorithm 7), `b3 = 3b`.
    fn add(&self, o: &Self, b3: &F) -> Self {
        let (x1, y1, z1) = (self.x, self.y, self.z);
        let (x2, y2, z2) = (o.x, o.y, o.z);
        let mut t0 = x1.mul(&x2);
        let mut t1 = y1.mul(&y2);
        let mut t2 = z1.mul(&z2);
        let mut t3 = x1.add(&y1);
        let mut t4 = x2.add(&y2);
        t3 = t3.mul(&t4);
        t4 = t0.add(&t1);
        t3 = t3.sub(&t4);
        t4 = y1.add(&z1);
        let mut x3 = y2.add(&z2);
        t4 = t4.mul(&x3);
        x3 = t1.add(&t2);
        t4 = t4.sub(&x3);
        x3 = x1.add(&z1);
        let mut y3 = x2.add(&z2);
        x3 = x3.mul(&y3);
        y3 = t0.add(&t2);
        y3 = x3.sub(&y3);
        x3 = t0.double();
        t0 = x3.add(&t0);
        t2 = b3.mul(&t2);
        let mut z3 = t1.add(&t2);
        t1 = t1.sub(&t2);
        y3 = b3.mul(&y3);
        x3 = t4.mul(&y3);
        t2 = t3.mul(&t1);
        x3 = t2.sub(&x3);
        y3 = y3.mul(&t0);
        t1 = t1.mul(&z3);
        y3 = t1.add(&y3);
        t0 = t0.mul(&t3);
        z3 = z3.mul(&t4);
        z3 = z3.add(&t0);
        Self { x: x3, y: y3, z: z3 }
    }
}

/// Branch-free signed recoding: digits in `[-8, 8]` with `k = sum d_i 16^i`.
fn recode(limbs: &[u64; 4]) -> [i8; N_WIN] {
    let mut out = [0i8; N_WIN];
    let mut carry: i32 = 0;
    for (i, o) in out.iter_mut().enumerate().take(N_WIN - 1) {
        let bit = i * W;
        let nib = ((limbs[bit / 64] >> (bit % 64)) & 0xF) as i32;
        let v = nib + carry; // 0..=16
        let c = (v + 8) >> 4; // 1 if v >= 8
        *o = (v - (c << 4)) as i8;
        carry = c;
    }
    out[N_WIN - 1] = carry as i8;
    out
}

/// The curve-specific data of the constant-time multiplication.
struct Curve<F: CtF> {
    b3: F,
    one: F,
    /// `table[i][j] = j 16^i G` for `j` in `0..=8`.
    table: Vec<[Hom<F>; N_ENTRIES]>,
}

fn build<C, F: CtF>(b3: F, one: F, conv: impl Fn(&C::Affine) -> (F, F)) -> Curve<F>
where
    C: CurveGroup + PrimeGroup,
{
    let mut base = C::generator();
    let mut table = Vec::with_capacity(N_WIN);
    for _ in 0..N_WIN {
        let mut acc = C::zero();
        let row: [Hom<F>; N_ENTRIES] = std::array::from_fn(|_| {
            let a = acc.into_affine();
            acc += base;
            if a.is_zero() {
                Hom::identity(one)
            } else {
                let (x, y) = conv(&a);
                Hom { x, y, z: one }
            }
        });
        table.push(row);
        for _ in 0..W {
            base.double_in_place();
        }
    }
    Curve { b3, one, table }
}

fn g1_curve() -> &'static Curve<CtFq> {
    static C: OnceLock<Curve<CtFq>> = OnceLock::new();
    C.get_or_init(|| {
        let b = fq_to_ct(&ark_bn254::g1::Config::COEFF_B);
        let b3 = b.add(&b).add(&b);
        build::<G1Projective, _>(b3, CtFq::one(), |p: &G1Affine| (fq_to_ct(&p.x), fq_to_ct(&p.y)))
    })
}

fn g2_curve() -> &'static Curve<CtFq2> {
    static C: OnceLock<Curve<CtFq2>> = OnceLock::new();
    C.get_or_init(|| {
        let b = CtFq2::from_ark(&ark_bn254::g2::Config::COEFF_B);
        let b3 = b.add(&b).add(&b);
        let one = CtFq2 { c0: CtFq::one(), c1: CtFq::zero() };
        build::<G2Projective, _>(b3, one, |p: &G2Affine| (CtFq2::from_ark(&p.x), CtFq2::from_ark(&p.y)))
    })
}

/// `[s] G` in homogeneous coordinates, with the uniform schedule.
fn mul_one<F: CtF>(cv: &Curve<F>, s: &Fr) -> Hom<F> {
    let mut limbs = fr_canonical(s);
    let mut digits = recode(&limbs);
    limbs.zeroize();
    let mut acc = Hom::identity(cv.one);
    for (i, d) in digits.iter().enumerate() {
        let d = *d as i64;
        let neg = ((d >> 63) & 1) as u64; // 1 if d < 0
        let abs = ((d ^ -(neg as i64)) + neg as i64) as u64;
        let mut sel = cv.table[i][0];
        for (j, e) in cv.table[i].iter().enumerate().skip(1) {
            sel = sel.select(e, mask_is_zero((j as u64) ^ abs));
        }
        let ny = sel.y.neg();
        sel.y = sel.y.select(&ny, neg.wrapping_neg());
        acc = acc.add(&sel, &cv.b3);
    }
    digits.zeroize();
    acc
}

/// Normalize to affine `(x, y, is_identity_mask)` with one inversion per batch.
fn normalize<F: CtF>(cv: &Curve<F>, pts: &[Hom<F>]) -> Vec<(F, F, u64)> {
    // Replace Z = 0 by 1 so that the product has an inverse.
    let zero_masks: Vec<u64> = pts.iter().map(|p| p.z.is_zero_mask()).collect();
    let zs: Vec<F> = pts.iter().zip(&zero_masks).map(|(p, m)| p.z.select(&cv.one, *m)).collect();
    // Montgomery's trick: prefix products, one inversion, back-propagation.
    let mut prefix = Vec::with_capacity(zs.len());
    let mut acc = cv.one;
    for z in &zs {
        prefix.push(acc);
        acc = acc.mul(z);
    }
    let mut inv = acc.inverse();
    let mut out = vec![(F::zero(), F::zero(), 0u64); pts.len()];
    for i in (0..pts.len()).rev() {
        let zi = inv.mul(&prefix[i]);
        inv = inv.mul(&zs[i]);
        out[i] = (pts[i].x.mul(&zi), pts[i].y.mul(&zi), zero_masks[i]);
    }
    out
}

fn gen_muls<F: CtF, A: Send>(cv: &Curve<F>, scalars: &[Fr], to_affine: impl Fn(&(F, F, u64)) -> A + Sync) -> Vec<A> {
    scalars
        .par_chunks(1024)
        .flat_map_iter(|ch| {
            let homs: Vec<Hom<F>> = ch.iter().map(|s| mul_one(cv, s)).collect();
            normalize(cv, &homs).iter().map(&to_affine).collect::<Vec<A>>()
        })
        .collect()
}

/// `[s] G_1` for each scalar, in constant time.
pub fn g1_gen_muls_ct(scalars: &[Fr]) -> Vec<G1Affine> {
    gen_muls(g1_curve(), scalars, |(x, y, z)| {
        // The output point is public, so this branch leaks nothing new.
        if *z == !0 {
            G1Affine::identity()
        } else {
            G1Affine::new_unchecked(fq_from_ct(x), fq_from_ct(y))
        }
    })
}

/// `[s] G_2` for each scalar, in constant time.
pub fn g2_gen_muls_ct(scalars: &[Fr]) -> Vec<G2Affine> {
    gen_muls(g2_curve(), scalars, |(x, y, z)| {
        if *z == !0 {
            G2Affine::identity()
        } else {
            G2Affine::new_unchecked(x.to_ark(), y.to_ark())
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::{One, UniformRand, Zero};
    use ark_std::test_rng;

    #[test]
    fn matches_arkworks() {
        let mut rng = test_rng();
        let mut s: Vec<Fr> = (0..300).map(|_| Fr::rand(&mut rng)).collect();
        s.extend([Fr::zero(), Fr::one(), -Fr::one(), Fr::from(8u64), Fr::from(16u64), -Fr::from(8u64)]);
        let g1 = g1_gen_muls_ct(&s);
        let g2 = g2_gen_muls_ct(&s);
        for (i, x) in s.iter().enumerate() {
            assert_eq!(g1[i], (G1Projective::generator() * x).into_affine());
            assert_eq!(g2[i], (G2Projective::generator() * x).into_affine());
        }
    }

    #[test]
    fn recode_roundtrip() {
        let mut rng = test_rng();
        for _ in 0..200 {
            let s = Fr::rand(&mut rng);
            let d = recode(&fr_canonical(&s));
            assert!(d.iter().all(|x| (-8..=8).contains(x)));
            let mut acc = Fr::zero();
            for x in d.iter().rev() {
                acc = acc * Fr::from(16u64) + if *x < 0 { -Fr::from((-*x) as u64) } else { Fr::from(*x as u64) };
            }
            assert_eq!(acc, s);
        }
    }

    /// Rough timing check: scalars with very different bit patterns take the
    /// same time. Run with `cargo test --release -p praxis -- --ignored timing`.
    #[test]
    #[ignore]
    fn timing_does_not_depend_on_scalar() {
        let mut rng = test_rng();
        let classes: Vec<(&str, Vec<Fr>)> = vec![
            ("zero", vec![Fr::zero(); 4096]),
            ("one", vec![Fr::one(); 4096]),
            ("random", (0..4096).map(|_| Fr::rand(&mut rng)).collect()),
            ("minus one", vec![-Fr::one(); 4096]),
        ];
        let cv = g1_curve();
        // Interleave the classes and keep the best of many rounds, so that
        // other load on the machine affects all classes alike.
        let mut times = vec![f64::MAX; classes.len()];
        for _ in 0..30 {
            for (k, (_, s)) in classes.iter().enumerate() {
                let t = std::time::Instant::now();
                for x in s {
                    std::hint::black_box(mul_one(cv, std::hint::black_box(x)));
                }
                times[k] = times[k].min(t.elapsed().as_secs_f64());
            }
        }
        for ((name, s), t) in classes.iter().zip(&times) {
            println!("{name:>10}: {:.3} us per multiplication", t * 1e6 / s.len() as f64);
        }
        let (lo, hi) = times.iter().fold((f64::MAX, 0f64), |(a, b), t| (a.min(*t), b.max(*t)));
        assert!(hi / lo < 1.05, "timing spread {:.3}", hi / lo);
    }
}
