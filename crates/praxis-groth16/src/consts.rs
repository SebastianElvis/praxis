//! Field constants and the multiplication tensors of `F_p`, `F_p2`, `F_p6`.
//!
//! The base field is `F_p` (`ark_bn254::Fq`). The BQS field is `F_q`
//! (`ark_bn254::Fr`). Coordinates of `F_p12` follow the arkworks tower:
//! index `6a + 2b + c` is `c_a.c_b.c_c` of `Fq12 { c0, c1 }`.
//!
//! The tables and the constants of the gadgets come from Verus-verified
//! code (`praxis_vcore::groth16::{tower, gconst}`, DESIGN 9.2). The unit
//! tests compare them with arkworks.

use crate::builder::aq2;
use ark_bn254::{Fq, Fq12, Fq2, Fq6, Fr};
use ark_ff::{PrimeField, Zero};
use num_bigint::BigUint;
use std::sync::OnceLock;

/// Bits that represent one `F_p` value. A value is `sum_s 2^s x_s`, in `[0, 2^254)`.
pub const NBITS: usize = 254;
/// Bits in one limb of the left factor of a product.
pub const LIMB: usize = 8;

/// `p` as an integer.
pub fn p_big() -> BigUint {
    Fq::MODULUS.into()
}
/// `q` as an integer.
pub fn q_big() -> BigUint {
    Fr::MODULUS.into()
}
/// `r = q`, the group order, as an integer.
pub fn r_big() -> BigUint {
    Fr::MODULUS.into()
}
pub fn fq_big(x: Fq) -> BigUint {
    x.into_bigint().into()
}
pub fn fq_from_big(x: &BigUint) -> Fq {
    Fq::from(x.clone())
}

pub fn fq12_to(x: &Fq12) -> [Fq; 12] {
    let mut o = [Fq::zero(); 12];
    for (a, c6) in [x.c0, x.c1].iter().enumerate() {
        for (b, c2) in [c6.c0, c6.c1, c6.c2].iter().enumerate() {
            o[6 * a + 2 * b] = c2.c0;
            o[6 * a + 2 * b + 1] = c2.c1;
        }
    }
    o
}

pub fn fq12_from(c: &[Fq]) -> Fq12 {
    assert_eq!(c.len(), 12);
    let f2 = |i: usize| Fq2::new(c[i], c[i + 1]);
    Fq12::new(Fq6::new(f2(0), f2(2), f2(4)), Fq6::new(f2(6), f2(8), f2(10)))
}

pub fn fq2_to(x: &Fq2) -> [Fq; 2] {
    [x.c0, x.c1]
}

/// A commutative `F_p`-algebra with a fixed basis, given by its
/// multiplication tensor: `(x y)_k = sum_{(i, j, m) in by_k[k]} m x_i y_j`.
#[derive(Clone, Debug)]
pub struct Algebra {
    pub dim: usize,
    pub by_k: Vec<Vec<(usize, usize, Fq)>>,
}

impl Algebra {
    fn from_mul(dim: usize, mul: impl Fn(usize, usize) -> Vec<Fq>) -> Self {
        let mut by_k = vec![Vec::new(); dim];
        for i in 0..dim {
            for j in 0..dim {
                for (k, m) in mul(i, j).into_iter().enumerate() {
                    if !m.is_zero() {
                        by_k[k].push((i, j, m));
                    }
                }
            }
        }
        Self { dim, by_k }
    }
    /// The algebra of a Verus-verified table (`praxis_vcore::groth16::tower`):
    /// row `k` lists `(i, j, m)`, and `m x_i y_j` adds to coordinate `k`.
    fn from_table(t: Vec<Vec<(usize, usize, i64)>>) -> Self {
        let by_k: Vec<Vec<(usize, usize, Fq)>> = t.into_iter().map(|r| r.into_iter().map(|(i, j, m)| (i, j, Fq::from(m))).collect()).collect();
        Self { dim: by_k.len(), by_k }
    }
    /// The product of two coordinate vectors.
    pub fn mul_vals(&self, x: &[Fq], y: &[Fq]) -> Vec<Fq> {
        self.by_k.iter().map(|t| t.iter().map(|&(i, j, m)| m * x[i] * y[j]).sum()).collect()
    }
}

pub fn fp() -> &'static Algebra {
    static A: OnceLock<Algebra> = OnceLock::new();
    A.get_or_init(|| Algebra::from_mul(1, |_, _| vec![Fq::from(1u64)]))
}

pub fn fp2() -> &'static Algebra {
    static A: OnceLock<Algebra> = OnceLock::new();
    A.get_or_init(|| Algebra::from_table(praxis_vcore::groth16::tower::fp2_table()))
}

/// The matrix of an `F_p`-linear map: entry `[i]` lists the nonzero
/// coordinates `(k, m)` of the image of `e_i`.
pub type LinMap = praxis_vcore::groth16::lin::LMap;

/// Little-endian non-adjacent form of `n`.
pub fn naf(n: &BigUint) -> Vec<i8> {
    let mut n = n.clone();
    let mut out = Vec::new();
    let one = BigUint::from(1u32);
    while n > BigUint::zero() {
        if n.bit(0) {
            let low2 = (&n % 4u32).to_u32_digits().first().copied().unwrap_or(0);
            if low2 == 1 {
                out.push(1);
                n -= &one;
            } else {
                out.push(-1);
                n += &one;
            }
        } else {
            out.push(0);
        }
        n >>= 1;
    }
    out
}

/// The BN parameter `x` with `p = 36x^4 + 36x^3 + 24x^2 + 6x + 1`.
pub fn bn_x() -> BigUint {
    BigUint::from(4965661367192848881u64)
}

/// `F_p2` coordinates of `xi = 9 + u`, the sextic non-residue.
pub fn xi() -> Fq2 {
    Fq2::new(9u64.into(), 1u64.into())
}

/// `psi(x, y) = (conj(x) * PSI_X, conj(y) * PSI_Y)` on the twist `E'`:
/// `xi^((p-1)/3)` and `xi^((p-1)/2)` (verified `gconst::psi_consts`).
pub fn psi_consts() -> (Fq2, Fq2) {
    let (cx, cy) = praxis_vcore::groth16::gconst::psi_consts();
    (aq2(&cx), aq2(&cy))
}

/// `b' = 3 / xi`, the constant of the twist `E': y^2 = x^3 + b'`
/// (verified `gconst::twist_b`).
pub fn twist_b() -> Fq2 {
    aq2(&praxis_vcore::groth16::gconst::twist_b().expect("xi is invertible"))
}

pub fn fq6_to(x: &Fq6) -> [Fq; 6] {
    [x.c0.c0, x.c0.c1, x.c1.c0, x.c1.c1, x.c2.c0, x.c2.c1]
}

pub fn fq6_from(c: &[Fq]) -> Fq6 {
    assert_eq!(c.len(), 6);
    Fq6::new(Fq2::new(c[0], c[1]), Fq2::new(c[2], c[3]), Fq2::new(c[4], c[5]))
}

/// The unit vector `e_i` of `F_p6`.
pub fn fq6_unit(i: usize) -> Fq6 {
    let mut c = [Fq::zero(); 6];
    c[i] = Fq::from(1u64);
    fq6_from(&c)
}

/// `F_p6 = F_p2[v]/(v^3 - xi)`, coordinate `2b + c` is `c_b.c_c`.
pub fn fp6() -> &'static Algebra {
    static A: OnceLock<Algebra> = OnceLock::new();
    A.get_or_init(|| Algebra::from_table(praxis_vcore::groth16::tower::fp6_table()))
}

/// The class map of the Frobenius `x -> x^(p^k)` on `F_p12^* / F_p6^*`:
/// `Frob_k(tau + w) = Frob_k(tau) + kappa_k w`, so the new class is
/// `Frob_k(tau) / kappa_k`. It is `F_p`-linear in `tau`. The verified
/// `gconst::frob_class_map` builds the matrix as the `k`-th power of the
/// map `tau -> (conj(t_j) c_j)_j` with `c = (1 / kappa, kappa, kappa^3)`.
pub fn frobenius_class(k: usize) -> &'static LinMap {
    static F: OnceLock<Vec<LinMap>> = OnceLock::new();
    &F.get_or_init(|| (0..4).map(|k| praxis_vcore::groth16::gconst::frob_class_map(k).expect("kappa is invertible")).collect())[k]
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::builder::aq;
    use ark_ff::{Field, One};

    /// The matrix of an `F_p`-linear map on `F_p6`, from arkworks.
    fn fq6_linmap(f: impl Fn(Fq6) -> Fq6) -> Vec<Vec<(usize, Fq)>> {
        (0..6)
            .map(|i| fq6_to(&f(fq6_unit(i))).iter().enumerate().filter(|(_, m)| !m.is_zero()).map(|(k, m)| (k, *m)).collect())
            .collect()
    }

    fn ark_map(m: &LinMap) -> Vec<Vec<(usize, Fq)>> {
        m.iter().map(|r| r.iter().map(|(k, c)| (*k, aq(c))).collect()).collect()
    }

    /// Trusted-boundary check: the verified constants equal the arkworks
    /// values (`xi^e`, `3 / xi`, the Frobenius class maps, `x -> x v`).
    #[test]
    fn verified_consts_match_arkworks() {
        let p = p_big();
        let e3: BigUint = (&p - 1u32) / 3u32;
        let e2: BigUint = (&p - 1u32) / 2u32;
        assert_eq!(psi_consts(), (xi().pow(e3.to_u64_digits()), xi().pow(e2.to_u64_digits())));
        assert_eq!(twist_b(), Fq2::new(3u64.into(), 0u64.into()) * xi().inverse().unwrap());
        for k in 0..4 {
            let mut w = Fq12::new(Fq6::zero(), Fq6::one());
            w.frobenius_map_in_place(k);
            assert!(w.c0.is_zero());
            let kinv = w.c1.inverse().unwrap();
            let old = fq6_linmap(|mut t| {
                t.frobenius_map_in_place(k);
                t * kinv
            });
            assert_eq!(ark_map(frobenius_class(k)), old, "Frobenius class {k}");
        }
        let v = Fq6::new(Fq2::zero(), Fq2::one(), Fq2::zero());
        assert_eq!(ark_map(&praxis_vcore::groth16::gconst::vmul_map()), fq6_linmap(|e| e * v));
    }

    /// The verified tables equal the tables of the arkworks tower.
    #[test]
    fn verified_tables_match_arkworks() {
        let e = |i: usize| if i == 0 { Fq2::one() } else { Fq2::new(Fq::zero(), Fq::one()) };
        assert_eq!(Algebra::from_mul(2, |i, j| fq2_to(&(e(i) * e(j))).to_vec()).by_k, fp2().by_k);
        assert_eq!(Algebra::from_mul(6, |i, j| fq6_to(&(fq6_unit(i) * fq6_unit(j))).to_vec()).by_k, fp6().by_k);
    }
}
