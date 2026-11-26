//! Conversions between arkworks values and the values of `praxis_vcore`.
//!
//! Both `Fr` types hold the same Montgomery limbs (same modulus, same
//! `R = 2^256`), so a conversion copies the limbs.

use ark_bn254::Fr;
use praxis_bqs::{Constraint, LinComb};
use praxis_vcore::field::fr::Fr as VFr;
use praxis_vcore::qap::{VConstraint, VProduct};

/// An arkworks `Fr` as a vcore `Fr`.
pub fn to_v(x: &Fr) -> VFr {
    VFr { l: (x.0).0 }
}

/// A vcore `Fr` as an arkworks `Fr`.
pub fn from_v(v: &VFr) -> Fr {
    Fr::new_unchecked(ark_ff::BigInt(v.l))
}

pub fn to_v_vec(xs: &[Fr]) -> Vec<VFr> {
    xs.iter().map(to_v).collect()
}

pub fn from_v_vec(vs: &[VFr]) -> Vec<Fr> {
    vs.iter().map(from_v).collect()
}

fn lin_to_v(l: &LinComb) -> Vec<(u32, VFr)> {
    l.0.iter().map(|(i, c)| (*i, to_v(c))).collect()
}

/// A constraint of a BQS as a vcore constraint.
pub fn constraint_to_v(c: &Constraint) -> VConstraint {
    VConstraint {
        products: c.products.iter().map(|p| VProduct { a: lin_to_v(&p.a), b: lin_to_v(&p.b) }).collect(),
        c: lin_to_v(&c.c),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::UniformRand;
    use ark_std::test_rng;

    #[test]
    fn roundtrip_and_arithmetic() {
        let mut rng = test_rng();
        for _ in 0..32 {
            let (a, b) = (Fr::rand(&mut rng), Fr::rand(&mut rng));
            assert_eq!(from_v(&to_v(&a)), a);
            let m = praxis_vcore::field::fr::mul(&to_v(&a), &to_v(&b));
            assert_eq!(from_v(&m), a * b);
        }
    }
}
