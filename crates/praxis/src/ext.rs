//! The extension field `F_{q^n} = F_q[T]/(T^n - c_0)` (Section 5.1).
//!
//! An element is its coefficient vector of length `n`. The arithmetic is
//! the verified `praxis_vcore::ext` (milestone W3a); this type only holds
//! the parameters and converts the limbs.

use crate::vbridge::{from_v, from_v_vec, to_v, to_v_vec};
use ark_bn254::Fr;
use ark_ff::Field;
use praxis_vcore::ext as vext;

/// Context for arithmetic in `F_q[T]/(T^n - c_0)`.
#[derive(Clone, Debug)]
pub struct Ext {
    pub n: usize,
    pub c0: Fr,
    pub omega: Fr,
}

impl Ext {
    pub fn new(n: usize, c0: Fr, omega: Fr) -> Self {
        Self { n, c0, omega }
    }

    /// Full product of two polynomials (no reduction).
    pub fn mul_full(&self, a: &[Fr], b: &[Fr]) -> Vec<Fr> {
        from_v_vec(&vext::mul_full(&to_v_vec(a), &to_v_vec(b)))
    }

    /// Reduce a polynomial modulo `T^n - c_0`.
    pub fn reduce(&self, f: &[Fr]) -> Vec<Fr> {
        from_v_vec(&vext::reduce(&to_v_vec(f), self.n, &to_v(&self.c0)))
    }

    /// Product in `F_{q^n}`.
    pub fn mul(&self, a: &[Fr], b: &[Fr]) -> Vec<Fr> {
        from_v_vec(&vext::mul(&to_v_vec(a), &to_v_vec(b), self.n, &to_v(&self.c0)))
    }

    /// Exact division by `P(T) = T^n - c_0`, or `None` if `P` does not divide `f`.
    pub fn div_exact_p(&self, f: &[Fr]) -> Option<Vec<Fr>> {
        vext::div_exact_p(&to_v_vec(f), self.n, &to_v(&self.c0)).map(|q| from_v_vec(&q))
    }

    /// `a(x T)`: scale coefficient `e` by `x^e`.
    pub fn subst_scale(a: &[Fr], x: Fr) -> Vec<Fr> {
        from_v_vec(&vext::subst_scale(&to_v_vec(a), &to_v(&x)))
    }

    /// The Frobenius power `sigma^j(a)(T) = a(omega^j T)`.
    pub fn sigma(&self, a: &[Fr], j: usize) -> Vec<Fr> {
        Self::subst_scale(a, self.omega.pow([j as u64]))
    }

    /// Evaluate a polynomial at `x` (Horner).
    pub fn eval(a: &[Fr], x: Fr) -> Fr {
        from_v(&vext::eval(&to_v_vec(a), &to_v(&x)))
    }
}
