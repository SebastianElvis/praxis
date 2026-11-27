//! Adapters between arkworks field elements and the verified constant-time
//! field arithmetic of `praxis_vcore::field`.
//!
//! The verified `Fq` and `Fr` store the same Montgomery limbs as arkworks
//! (same modulus, same `R = 2^256`), so conversion copies the limbs. The
//! arithmetic itself is proved in `praxis-vcore` (see its `VERIFICATION.md`).

use ark_bn254::{Fq, Fq2, Fr};
use ark_ff::BigInt;
use praxis_vcore::field::{fq, fq2, fr};

pub use praxis_vcore::field::ct::mask_is_zero;
pub use praxis_vcore::field::fq::Fq as CtFq;
pub use praxis_vcore::field::fq2::Fq2 as CtFq2;

pub fn fq_to_ct(x: &Fq) -> CtFq {
    CtFq { l: (x.0).0 }
}

pub fn fq_from_ct(x: &CtFq) -> Fq {
    Fq::new_unchecked(BigInt(x.l))
}

pub fn fq2_from_ark(x: &Fq2) -> CtFq2 {
    CtFq2 { c0: fq_to_ct(&x.c0), c1: fq_to_ct(&x.c1) }
}

pub fn fq2_to_ark(x: &CtFq2) -> Fq2 {
    Fq2::new(fq_from_ct(&x.c0), fq_from_ct(&x.c1))
}

/// The canonical little-endian limbs of a scalar, in constant time.
pub fn fr_canonical(s: &Fr) -> [u64; 4] {
    fr::to_canonical(&fr::Fr { l: (s.0).0 })
}

/// The field operations that the complete formulas need.
pub trait CtF: Copy + Send + Sync {
    fn zero() -> Self;
    fn one() -> Self;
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
        fq::zero()
    }
    fn one() -> Self {
        fq::one()
    }
    fn add(&self, o: &Self) -> Self {
        fq::add(self, o)
    }
    fn sub(&self, o: &Self) -> Self {
        fq::sub(self, o)
    }
    fn mul(&self, o: &Self) -> Self {
        fq::mul(self, o)
    }
    fn neg(&self) -> Self {
        fq::neg(self)
    }
    fn select(&self, o: &Self, mask: u64) -> Self {
        fq::select(self, o, mask)
    }
    fn is_zero_mask(&self) -> u64 {
        fq::is_zero_mask(self)
    }
    fn inverse(&self) -> Self {
        fq::inverse(self)
    }
}

impl CtF for CtFq2 {
    fn zero() -> Self {
        CtFq2 { c0: fq::zero(), c1: fq::zero() }
    }
    fn one() -> Self {
        CtFq2 { c0: fq::one(), c1: fq::zero() }
    }
    fn add(&self, o: &Self) -> Self {
        fq2::add(self, o)
    }
    fn sub(&self, o: &Self) -> Self {
        fq2::sub(self, o)
    }
    fn mul(&self, o: &Self) -> Self {
        fq2::mul(self, o)
    }
    fn neg(&self) -> Self {
        fq2::neg(self)
    }
    fn select(&self, o: &Self, mask: u64) -> Self {
        fq2::select(self, o, mask)
    }
    fn is_zero_mask(&self) -> u64 {
        fq2::is_zero_mask(self)
    }
    fn inverse(&self) -> Self {
        fq2::inverse(self)
    }
}
