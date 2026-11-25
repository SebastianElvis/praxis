//! Weights, the grid of copies, and the cancellation polynomials
//! (Sections 5.1 and 5.2, Equation (6)).
//!
//! The copies are the cells of a `K_1 x 3K_2` grid. Right leg `L = X K_2 + k_2`
//! has kind `X` (0 = E, 1 = O, 2 = V) and exponent `k_leg = 2 K_1 k_2`
//! (`+1` for kind O). Cell `(k_1, L)` has id `L K_1 + k_1` and exponent
//! `k_c = 2 k_1 + k_leg`. E and O cells are the copies `(U, k_c)`, and V
//! cells are the copies `(V, k_c / 2)`. The key cell is id 0.

use crate::ext::Ext;
use crate::params::Params;
use ark_bn254::Fr;
use ark_ff::{Field, Zero};

pub const KIND_E: usize = 0;
pub const KIND_O: usize = 1;
pub const KIND_V: usize = 2;

/// The pairs `(a, iota)` with `iota != 0` of the cross bases, 0-based `a`:
/// `(1,+1), (2,+1), (2,-1), (3,+1), (3,-1)`. The pair `(1,-1)` has no term.
pub const CROSS: [(usize, i8); 5] = [(0, 1), (1, 1), (1, -1), (2, 1), (2, -1)];

#[derive(Clone, Copy, Debug)]
pub struct Grid {
    pub k1: usize,
    pub k2: usize,
}

impl Grid {
    pub fn new(p: &Params) -> Self {
        Self { k1: p.k1, k2: p.k2 }
    }
    pub fn n_legs(&self) -> usize {
        3 * self.k2
    }
    pub fn n_cells(&self) -> usize {
        self.k1 * self.n_legs()
    }
    pub fn kind(&self, leg: usize) -> usize {
        leg / self.k2
    }
    pub fn k_leg(&self, leg: usize) -> usize {
        let k2 = leg % self.k2;
        2 * self.k1 * k2 + usize::from(self.kind(leg) == KIND_O)
    }
    pub fn cell(&self, k1: usize, leg: usize) -> usize {
        leg * self.k1 + k1
    }
    /// `(k_1, leg)` of a cell id.
    pub fn split(&self, c: usize) -> (usize, usize) {
        (c % self.k1, c / self.k1)
    }
    pub fn k_c(&self, c: usize) -> usize {
        let (k1, leg) = self.split(c);
        2 * k1 + self.k_leg(leg)
    }
    pub fn is_u(&self, c: usize) -> bool {
        self.kind(self.split(c).1) != KIND_V
    }
}

/// `U(w) = z sigma^{n/2-1}(z)` and `V(w) = z sigma^{n/2}(z)` in `F_{q^n}`.
pub fn weights(ext: &Ext, z: &[Fr]) -> (Vec<Fr>, Vec<Fr>) {
    let n = ext.n;
    let u = ext.mul(z, &ext.sigma(z, n / 2 - 1));
    let v = ext.mul(z, &ext.sigma(z, n / 2));
    (u, v)
}

/// The weight `xi_c(w)` of every cell, from the coefficients of `U` and `V`.
pub fn xi(grid: &Grid, u: &[Fr], v: &[Fr]) -> Vec<Fr> {
    (0..grid.n_cells()).map(|c| if grid.is_u(c) { u[grid.k_c(c)] } else { v[grid.k_c(c)] }).collect()
}

/// The cancellation polynomials of a witness (Equation (6)).
#[derive(Clone, Debug)]
pub struct Cancellation {
    /// `x_a^0` for `a = 1, 2, 3`, each of length `n - 1`.
    pub x0: [Vec<Fr>; 3],
    /// `x_a^iota` for the pairs of [`CROSS`], each of length `2n - 1`.
    pub cross: [Vec<Fr>; 5],
}

/// Compute the cancellation polynomials. `z` is `z(w)`. Returns `None` if a
/// division by `P(T)` is not exact, which cannot happen for any `w`.
pub fn cancellation(ext: &Ext, grid: &Grid, xi: &[Fr], z: &[Fr]) -> Option<Cancellation> {
    let n = ext.n;
    let w = ext.omega;
    let mut u = vec![Fr::zero(); n];
    let mut v = vec![Fr::zero(); n];
    let mut u1 = vec![Fr::zero(); n];
    let mut v1 = vec![Fr::zero(); n];
    let mut u2 = vec![Fr::zero(); n];
    for c in 0..grid.n_cells() {
        let (k1, leg) = grid.split(c);
        let kc = grid.k_c(c);
        let w2k1 = w.pow([2 * k1 as u64]);
        if grid.is_u(c) {
            u[kc] += xi[c];
            u1[kc] += xi[c] * w2k1;
            u2[kc] += xi[c] * (-w).pow([grid.k_leg(leg) as u64]);
        } else {
            v[kc] += xi[c];
            v1[kc] += xi[c] * w2k1;
        }
    }
    let w_inv = w.inverse().unwrap();
    let z_o = Ext::subst_scale(z, -Fr::from(1u64)); // z[-T]
    let z_m = Ext::subst_scale(z, -w_inv); // z[-T/omega]
    let z_p = Ext::subst_scale(z, -w); // z[-omega T]
    let u_neg = Ext::subst_scale(&u, -w); // U_w(-omega T)
    let m = |a: &[Fr], b: &[Fr]| ext.mul_full(a, b);
    let sub = |a: Vec<Fr>, b: Vec<Fr>| -> Vec<Fr> { a.iter().zip(&b).map(|(x, y)| *x - y).collect() };
    let neg = |a: Vec<Fr>| -> Vec<Fr> { a.into_iter().map(|x| -x).collect() };
    let x01 = ext.div_exact_p(&sub(m(&u, &z_o), m(&v, &z_m)))?;
    let x02 = ext.div_exact_p(&sub(m(&u, &z_p), m(&u_neg, &z_m)))?;
    let x03 = ext.div_exact_p(&sub(m(&v, &z_p), m(&u_neg, &z_o)))?;
    let xp1 = sub(m(&u1, &z_o), m(&v1, &z_m));
    let xp2 = m(&u1, &z_p);
    let xm2 = neg(m(&u2, &z_m));
    let xp3 = m(&v1, &z_p);
    let xm3 = neg(m(&u2, &z_o));
    Some(Cancellation { x0: [x01, x02, x03], cross: [xp1, xp2, xm2, xp3, xm3] })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::Preset;
    use ark_ff::UniformRand;
    use ark_std::test_rng;
    use praxis_bqs::Shape;

    fn setup(pr: Preset) -> (Params, Ext, Grid) {
        let p = Params::new(Shape { n_vars: 40, n_constraints: 2, max_products: 1 }, &pr).unwrap();
        let e = Ext::new(p.n, p.c0, p.omega);
        let g = Grid::new(&p);
        (p, e, g)
    }

    #[test]
    fn every_copy_is_one_cell() {
        let (p, _e, g) = setup(Preset::toy());
        let mut seen_u = vec![false; p.n];
        let mut seen_v = vec![false; p.n / 2];
        for c in 0..g.n_cells() {
            let kc = g.k_c(c);
            if g.is_u(c) {
                assert!(!seen_u[kc]);
                seen_u[kc] = true;
            } else {
                assert_eq!(kc % 2, 0);
                assert!(!seen_v[kc / 2]);
                seen_v[kc / 2] = true;
            }
        }
        assert!(seen_u.iter().all(|x| *x) && seen_v.iter().all(|x| *x));
        assert_eq!(g.k_c(0), 0);
        assert!(g.is_u(0));
    }

    #[test]
    fn v_has_even_powers_and_ties_divide() {
        for pr in [Preset::toy(), Preset { d_r: 4, k: 2, k1: 3, k2: 2, ..Preset::toy() }] {
            let (_p, e, g) = setup(pr);
            let mut rng = test_rng();
            let z: Vec<Fr> = (0..e.n).map(|_| Fr::rand(&mut rng)).collect();
            let (u, v) = weights(&e, &z);
            assert!(v.iter().skip(1).step_by(2).all(|c| c.is_zero()));
            let x = xi(&g, &u, &v);
            assert!(cancellation(&e, &g, &x, &z).is_some());
        }
    }
}
