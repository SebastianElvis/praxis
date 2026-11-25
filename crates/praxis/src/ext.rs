//! The extension field `F_{q^n} = F_q[T]/(T^n - c_0)` (Section 5.1).
//!
//! An element is its coefficient vector of length `n`. Products use FFTs
//! over F_q. The Frobenius power `sigma^j` maps `a(T)` to `a(omega^j T)`.

use ark_bn254::Fr;
use ark_ff::{Field, Zero};
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};

/// Context for arithmetic in `F_q[T]/(T^n - c_0)`.
#[derive(Clone, Debug)]
pub struct Ext {
    pub n: usize,
    pub c0: Fr,
    pub omega: Fr,
    dom: Radix2EvaluationDomain<Fr>,
}

impl Ext {
    pub fn new(n: usize, c0: Fr, omega: Fr) -> Self {
        let dom = Radix2EvaluationDomain::new(2 * n).expect("domain");
        Self { n, c0, omega, dom }
    }

    /// Full product of two polynomials (no reduction). The result has
    /// length `a.len() + b.len() - 1`.
    pub fn mul_full(&self, a: &[Fr], b: &[Fr]) -> Vec<Fr> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let len = a.len() + b.len() - 1;
        if a.len().min(b.len()) <= 16 {
            let mut out = vec![Fr::zero(); len];
            for (i, x) in a.iter().enumerate() {
                if x.is_zero() {
                    continue;
                }
                for (j, y) in b.iter().enumerate() {
                    out[i + j] += *x * y;
                }
            }
            return out;
        }
        let dom = if len <= self.dom.size() {
            self.dom
        } else {
            Radix2EvaluationDomain::new(len).expect("domain")
        };
        let mut fa = a.to_vec();
        let mut fb = b.to_vec();
        dom.fft_in_place(&mut fa);
        dom.fft_in_place(&mut fb);
        for (x, y) in fa.iter_mut().zip(&fb) {
            *x *= y;
        }
        dom.ifft_in_place(&mut fa);
        fa.truncate(len);
        fa
    }

    /// Reduce a polynomial modulo `T^n - c_0`.
    pub fn reduce(&self, f: &[Fr]) -> Vec<Fr> {
        let mut out = vec![Fr::zero(); self.n];
        // T^{m n + e} = c0^m T^e.
        let mut scale = Fr::from(1u64);
        for chunk in f.chunks(self.n) {
            for (o, x) in out.iter_mut().zip(chunk) {
                *o += scale * x;
            }
            scale *= self.c0;
        }
        out
    }

    /// Product in `F_{q^n}`.
    pub fn mul(&self, a: &[Fr], b: &[Fr]) -> Vec<Fr> {
        self.reduce(&self.mul_full(a, b))
    }

    /// Exact division of `f` (degree at most `2n - 2`) by `P(T) = T^n - c_0`.
    /// Returns the quotient (length `n - 1`), or `None` if `P` does not divide `f`.
    pub fn div_exact_p(&self, f: &[Fr]) -> Option<Vec<Fr>> {
        let n = self.n;
        assert!(f.len() <= 2 * n - 1);
        let get = |i: usize| f.get(i).copied().unwrap_or_else(Fr::zero);
        // f = Q (T^n - c0) with deg Q <= n - 2 gives Q_e = f_{e+n} and f_e = -c0 Q_e.
        let q: Vec<Fr> = (0..n - 1).map(|e| get(e + n)).collect();
        for e in 0..n {
            let qe = if e < n - 1 { q[e] } else { Fr::zero() };
            if get(e) + self.c0 * qe != Fr::zero() {
                return None;
            }
        }
        Some(q)
    }

    /// `a(x T)`: scale coefficient `e` by `x^e`.
    pub fn subst_scale(a: &[Fr], x: Fr) -> Vec<Fr> {
        let mut p = Fr::from(1u64);
        a.iter()
            .map(|c| {
                let v = *c * p;
                p *= x;
                v
            })
            .collect()
    }

    /// The Frobenius power `sigma^j(a)(T) = a(omega^j T)`.
    pub fn sigma(&self, a: &[Fr], j: usize) -> Vec<Fr> {
        Self::subst_scale(a, self.omega.pow([j as u64]))
    }

    /// Evaluate a polynomial at `x` (Horner).
    pub fn eval(a: &[Fr], x: Fr) -> Fr {
        a.iter().rev().fold(Fr::zero(), |acc, c| acc * x + c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::{Params, Preset};
    use ark_ff::{PrimeField, UniformRand};
    use ark_std::test_rng;
    use praxis_bqs::Shape;

    trait BitsBe {
        fn to_bits_be_trimmed(&self) -> Vec<bool>;
    }
    impl BitsBe for <Fr as ark_ff::PrimeField>::BigInt {
        fn to_bits_be_trimmed(&self) -> Vec<bool> {
            use ark_ff::BigInteger;
            let bits = self.to_bits_be();
            let first = bits.iter().position(|b| *b).unwrap_or(bits.len());
            bits[first..].to_vec()
        }
    }

    fn ext() -> Ext {
        let p = Params::new(Shape { n_vars: 40, n_constraints: 2, max_products: 1 }, &Preset::toy()).unwrap();
        Ext::new(p.n, p.c0, p.omega)
    }

    fn rand_el(n: usize) -> Vec<Fr> {
        let mut rng = test_rng();
        (0..n).map(|_| Fr::rand(&mut rng)).collect()
    }

    #[test]
    fn sigma_is_frobenius() {
        // sigma(a) = a^q in F_{q^n}.
        let e = ext();
        let a = rand_el(e.n);
        let mut pow = vec![Fr::zero(); e.n];
        pow[0] = Fr::from(1u64);
        // Square-and-multiply with the bits of q.
        for bit in Fr::MODULUS.to_bits_be_trimmed() {
            pow = e.mul(&pow, &pow);
            if bit {
                pow = e.mul(&pow, &a);
            }
        }
        assert_eq!(pow, e.sigma(&a, 1));
    }

    #[test]
    fn sigma_is_multiplicative() {
        let e = ext();
        let mut rng = test_rng();
        let a: Vec<Fr> = (0..e.n).map(|_| Fr::rand(&mut rng)).collect();
        let b: Vec<Fr> = (0..e.n).map(|_| Fr::rand(&mut rng)).collect();
        for j in 0..e.n {
            assert_eq!(e.sigma(&e.mul(&a, &b), j), e.mul(&e.sigma(&a, j), &e.sigma(&b, j)));
        }
    }

    #[test]
    fn fft_matches_schoolbook() {
        let e = Ext::new(64, Fr::from(5u64), Fr::from(1u64));
        let mut rng = test_rng();
        let a: Vec<Fr> = (0..64).map(|_| Fr::rand(&mut rng)).collect();
        let b: Vec<Fr> = (0..50).map(|_| Fr::rand(&mut rng)).collect();
        let full = e.mul_full(&a, &b);
        let mut naive = vec![Fr::zero(); 113];
        for i in 0..64 {
            for j in 0..50 {
                naive[i + j] += a[i] * b[j];
            }
        }
        assert_eq!(full, naive);
    }

    #[test]
    fn exact_division() {
        let e = ext();
        let q = rand_el(e.n - 1);
        let mut p = vec![Fr::zero(); e.n + 1];
        p[0] = -e.c0;
        p[e.n] = Fr::from(1u64);
        let f = e.mul_full(&q, &p);
        assert_eq!(e.div_exact_p(&f).unwrap(), q);
        let mut g = f.clone();
        g[3] += Fr::from(1u64);
        assert!(e.div_exact_p(&g).is_none());
    }
}

