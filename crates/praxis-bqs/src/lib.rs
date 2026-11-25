//! Boolean quadratic systems (BQS), Definition 4.1 of the Praxis paper.
//!
//! A BQS over `F_q` (the BN254 scalar field) has `N` unknowns `w_1..w_N`
//! and the constant `w_0 = 1`. Constraint `t` reads
//! `sum_f a_{t,f}(w) * b_{t,f}(w) = w_0 * c_t(w)`.
//! A witness is an assignment in `{0,1}^{N+1}` with `w_0 = 1` that
//! satisfies every constraint.
//!
//! The [`System`] trait gives constraints on demand. Large systems (for
//! example the Groth16 verifier encoding) can generate each constraint
//! lazily and do not need to store about 2^30 coefficients.

use ark_bn254::Fr;
use ark_ff::{One, Zero};
use rayon::prelude::*;

pub mod synthetic;

/// A sparse linear form `v(w) = sum_i v_i w_i` over indices `0..=N`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LinComb(pub Vec<(u32, Fr)>);

impl LinComb {
    pub fn zero() -> Self {
        Self(Vec::new())
    }
    /// The unit vector `e_i`.
    pub fn unit(i: u32) -> Self {
        Self(vec![(i, Fr::one())])
    }
    /// The constant `c * e_0`.
    pub fn constant(c: Fr) -> Self {
        if c.is_zero() {
            Self::zero()
        } else {
            Self(vec![(0, c)])
        }
    }
    pub fn push(&mut self, i: u32, c: Fr) {
        self.0.push((i, c));
    }
    /// Evaluate at a Boolean assignment (`w[0]` must be `true`).
    pub fn eval_bool(&self, w: &[bool]) -> Fr {
        let mut acc = Fr::zero();
        for &(i, c) in &self.0 {
            if w[i as usize] {
                acc += c;
            }
        }
        acc
    }
    /// Evaluate at a field assignment.
    pub fn eval(&self, w: &[Fr]) -> Fr {
        self.0.iter().map(|&(i, c)| c * w[i as usize]).sum()
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// One product `a(w) * b(w)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Product {
    pub a: LinComb,
    pub b: LinComb,
}

/// One constraint `sum_f a_f(w) b_f(w) = w_0 c(w)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Constraint {
    pub products: Vec<Product>,
    pub c: LinComb,
}

impl Constraint {
    /// The padding constraint `0 = 0` (one product, zero vectors).
    pub fn padding() -> Self {
        Self { products: vec![Product::default()], c: LinComb::zero() }
    }
    /// `lhs - rhs` at a Boolean assignment. Zero means satisfied.
    pub fn residual_bool(&self, w: &[bool]) -> Fr {
        let lhs: Fr = self.products.iter().map(|p| p.a.eval_bool(w) * p.b.eval_bool(w)).sum();
        lhs - self.c.eval_bool(w)
    }
}

/// The shape `(N, n_c, F_max)` of a system (Section 4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Number of unknowns `N` (not counting `w_0`).
    pub n_vars: usize,
    /// Number of constraints `n_c`, after padding.
    pub n_constraints: usize,
    /// Upper bound `F_max` on the products in one constraint.
    pub max_products: usize,
}

/// A Boolean quadratic system that gives its constraints on demand.
pub trait System: Sync {
    fn shape(&self) -> Shape;
    /// Constraint `t` for `t in 0..n_c`. Every constraint must have
    /// between 1 and `F_max` products. Implementations pad with
    /// [`Constraint::padding`] up to `n_c`.
    fn constraint(&self, t: usize) -> Constraint;

    /// Check that `w` (length `N + 1`, `w[0] = true`) is a witness.
    fn is_witness(&self, w: &[bool]) -> bool {
        let s = self.shape();
        if w.len() != s.n_vars + 1 || !w[0] {
            return false;
        }
        (0..s.n_constraints).into_par_iter().all(|t| self.constraint(t).residual_bool(w).is_zero())
    }

    /// The first unsatisfied constraint, if any. Useful for debugging.
    fn first_violation(&self, w: &[bool]) -> Option<usize> {
        (0..self.shape().n_constraints).find(|&t| !self.constraint(t).residual_bool(w).is_zero())
    }
}

/// A system with all constraints stored explicitly.
#[derive(Clone, Debug, Default)]
pub struct Bqs {
    pub n_vars: usize,
    pub constraints: Vec<Constraint>,
}

impl Bqs {
    pub fn new(n_vars: usize) -> Self {
        Self { n_vars, constraints: Vec::new() }
    }
    pub fn push(&mut self, c: Constraint) {
        assert!(!c.products.is_empty(), "a constraint needs at least one product");
        self.constraints.push(c);
    }
    /// Pad with `0 = 0` constraints up to `n` constraints.
    pub fn pad_to(&mut self, n: usize) {
        while self.constraints.len() < n {
            self.constraints.push(Constraint::padding());
        }
    }
    /// Import a rank-one constraint system with Boolean witness.
    ///
    /// Each row `(a, b, c)` becomes `a(w) b(w) = c(w)`. Index 0 is the
    /// constant one. The caller substitutes public inputs into index 0.
    pub fn from_r1cs(n_vars: usize, rows: Vec<(LinComb, LinComb, LinComb)>) -> Self {
        let mut s = Self::new(n_vars);
        for (a, b, c) in rows {
            s.push(Constraint { products: vec![Product { a, b }], c });
        }
        s
    }
}

impl System for Bqs {
    fn shape(&self) -> Shape {
        let max_products = self.constraints.iter().map(|c| c.products.len()).max().unwrap_or(1);
        Shape { n_vars: self.n_vars, n_constraints: self.constraints.len(), max_products }
    }
    fn constraint(&self, t: usize) -> Constraint {
        self.constraints[t].clone()
    }
}

/// A system plus the shape it is declared with. Use it to give a system a
/// larger `n_c` (padding) or `F_max` than its own.
pub struct Padded<'a, S: System + ?Sized> {
    pub inner: &'a S,
    pub shape: Shape,
}

impl<'a, S: System + ?Sized> Padded<'a, S> {
    pub fn new(inner: &'a S, n_constraints: usize, max_products: usize) -> Self {
        let s = inner.shape();
        assert!(n_constraints >= s.n_constraints && max_products >= s.max_products);
        Self { inner, shape: Shape { n_vars: s.n_vars, n_constraints, max_products } }
    }
}

impl<'a, S: System + ?Sized> System for Padded<'a, S> {
    fn shape(&self) -> Shape {
        self.shape
    }
    fn constraint(&self, t: usize) -> Constraint {
        if t < self.inner.shape().n_constraints {
            self.inner.constraint(t)
        } else {
            Constraint::padding()
        }
    }
}
