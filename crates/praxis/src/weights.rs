//! Weights, the grid of copies, and the cancellation polynomials
//! (Sections 5.1 and 5.2, Equation (6)).
//!
//! The copies are the cells of a `K_1 x 3K_2` grid. Right leg `L = X K_2 + k_2`
//! has kind `X` (0 = E, 1 = O, 2 = V) and exponent `k_leg = 2 K_1 k_2`
//! (`+1` for kind O). Cell `(k_1, L)` has id `L K_1 + k_1` and exponent
//! `k_c = 2 k_1 + k_leg`. E and O cells are the copies `(U, k_c)`, and V
//! cells are the copies `(V, k_c / 2)`. The key cell is id 0.
//!
//! The bodies call the verified `praxis_vcore::scheme_alg` (see `vbridge`).

use crate::ext::Ext;
use crate::params::Params;
use crate::vbridge::{from_v_vec, prm_ext, to_v, to_v_vec};
use ark_bn254::Fr;
use praxis_vcore::scheme_alg as alg;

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
    /// The verified grid.
    pub fn v(&self) -> alg::Grid {
        alg::Grid { k1: self.k1, k2: self.k2 }
    }
    pub fn n_legs(&self) -> usize {
        self.v().n_legs()
    }
    pub fn n_cells(&self) -> usize {
        self.v().n_cells()
    }
    pub fn kind(&self, leg: usize) -> usize {
        self.v().kind(leg)
    }
    pub fn k_leg(&self, leg: usize) -> usize {
        self.v().k_leg(leg)
    }
    pub fn cell(&self, k1: usize, leg: usize) -> usize {
        self.v().cell(k1, leg)
    }
    /// `(k_1, leg)` of a cell id.
    pub fn split(&self, c: usize) -> (usize, usize) {
        self.v().split(c)
    }
    pub fn k_c(&self, c: usize) -> usize {
        self.v().k_c(c)
    }
    pub fn is_u(&self, c: usize) -> bool {
        self.v().is_u(c)
    }
}

/// `U(w) = z sigma^{n/2-1}(z)` and `V(w) = z sigma^{n/2}(z)` in `F_{q^n}`.
pub fn weights(ext: &Ext, z: &[Fr]) -> (Vec<Fr>, Vec<Fr>) {
    let (u, v) = alg::weights(&to_v_vec(z), ext.n, &to_v(&ext.c0), &to_v(&ext.omega));
    (from_v_vec(&u), from_v_vec(&v))
}

/// The weight `xi_c(w)` of every cell, from the coefficients of `U` and `V`.
pub fn xi(grid: &Grid, u: &[Fr], v: &[Fr]) -> Vec<Fr> {
    from_v_vec(&alg::xi(&grid.v(), &to_v_vec(u), &to_v_vec(v)))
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
    let cc = alg::cancellation(&prm_ext(ext, grid.k1, grid.k2), &to_v_vec(xi), &to_v_vec(z))?;
    let x0 = [0, 1, 2].map(|a| from_v_vec(&cc.x0[a]));
    let cross = [0, 1, 2, 3, 4].map(|i| from_v_vec(&cc.cross[i]));
    Some(Cancellation { x0, cross })
}
