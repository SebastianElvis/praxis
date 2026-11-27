//! Conversion between arkworks `Fr` and the verified `praxis_vcore` `Fr`.
//!
//! Both store the same Montgomery limbs (same modulus, same `R = 2^256`),
//! so a conversion copies the limbs. The scalar algebra of `Enc` and `Dec`
//! is in `praxis_vcore::scheme_alg` (verified); see its `VERIFICATION.md`.

use crate::ext::Ext;
use crate::params::Params;
use ark_bn254::Fr;
use ark_ff::BigInt;
use praxis_vcore::field::fr::Fr as VFr;
use praxis_vcore::qap::{VConstraint, VProduct};
use praxis_vcore::scheme_alg::Prm;
use praxis_bqs::{Constraint, LinComb};
use zeroize::Zeroize;

pub fn to_v(x: &Fr) -> VFr {
    VFr { l: (x.0).0 }
}

pub fn from_v(x: &VFr) -> Fr {
    Fr::new_unchecked(BigInt(x.l))
}

pub fn to_v_vec(x: &[Fr]) -> Vec<VFr> {
    x.iter().map(to_v).collect()
}

pub fn from_v_vec(x: &[VFr]) -> Vec<Fr> {
    x.iter().map(from_v).collect()
}

/// Overwrite the limbs with zeros.
pub fn zeroize_v(x: &mut [VFr]) {
    for e in x.iter_mut() {
        e.l.zeroize();
    }
}

/// The parameters as the verified `Prm`.
pub fn prm(p: &Params) -> Prm {
    Prm {
        n_vars: p.n_vars(),
        n_c: p.shape.n_constraints,
        nu: p.nu,
        n: p.n,
        c0: to_v(&p.c0),
        omega: to_v(&p.omega),
        k1: p.k1,
        k2: p.k2,
        d_r: p.d_r,
        k: p.k,
        ell: p.ell,
        g: p.g,
        j: p.j,
        delta: p.delta,
        j2: p.j2,
        delta2: p.delta2,
    }
}

/// The parameters that the weights and the cancellation polynomials read
/// (`n`, `c0`, `omega`, `K1`, `K2`). The other fields are unused there.
pub fn prm_ext(ext: &Ext, k1: usize, k2: usize) -> Prm {
    Prm {
        n_vars: 0,
        n_c: 0,
        nu: 2,
        n: ext.n,
        c0: to_v(&ext.c0),
        omega: to_v(&ext.omega),
        k1,
        k2,
        d_r: 0,
        k: 0,
        ell: 0,
        g: 1,
        j: 1,
        delta: 0,
        j2: 1,
        delta2: 0,
    }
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
