//! The MSIS matrix over `R_q = F_q[Y]/(Y^{d_R} + 1)` and its forms
//! (Definition 5.1).
//!
//! The `n` forms `phi_0..phi_{n-1}` are linear forms on `F_q^{N+1}`. At
//! lambda = 100 their coefficient matrix has about 1.8e9 entries, so this
//! module never stores it. It computes `z(w) = sum_e phi_e(w) T^e` and the
//! substituted vectors `z[x] = sum_e x^e phi_e` from ring arithmetic.

use crate::kdf::h_seed;
use crate::params::Params;
use ark_bn254::Fr;
use ark_ff::BigInt;
use praxis_vcore::field::fr::Fr as VFr;
use praxis_vcore::ring as vring;
use rayon::prelude::*;

/// Copy the Montgomery limbs of an arkworks scalar (same representation).
pub(crate) fn to_v(x: &Fr) -> VFr {
    VFr { l: (x.0).0 }
}

/// Copy the limbs back. The verified code keeps every limb vector below q.
pub(crate) fn from_v(x: &VFr) -> Fr {
    Fr::new_unchecked(BigInt(x.l))
}

/// The matrix `M` with rows `i in [1, k]` and columns `j in [0, ell]`.
/// The arithmetic is the verified `praxis_vcore::ring` (milestone W3a).
pub struct Matrix {
    pub k: usize,
    pub ell: usize,
    pub d_r: usize,
    /// Entry `(i, j)` is at `(i - 1) * (ell + 1) + j`.
    pub inner: vring::Matrix,
}

impl Matrix {
    /// Expand the matrix from a seed with `H_seed`.
    pub fn from_seed(seed: &[u8], p: &Params) -> Self {
        let (k, ell, d_r) = (p.k, p.ell, p.d_r);
        let entries = (0..k * (ell + 1))
            .into_par_iter()
            .map(|idx| {
                h_seed(seed, (idx / (ell + 1) + 1) as u32, (idx % (ell + 1)) as u32, d_r).iter().map(to_v).collect()
            })
            .collect();
        Self { k, ell, d_r, inner: vring::Matrix { k, ell, d: d_r, entries } }
    }

    /// Number of forms `n = (k + 1) d_R`.
    pub fn n_forms(&self) -> usize {
        (self.k + 1) * self.d_r
    }

    /// `z(w)` for a Boolean assignment `w` (`w[0] = true`): the `n` values `phi_e(w)`.
    pub fn forms_eval_bool(&self, w: &[bool]) -> Vec<Fr> {
        vring::forms_eval_bool(&self.inner, &w.to_vec()).iter().map(from_v).collect()
    }

    /// `z(v)` for a field vector `v` (length `N + 1`).
    pub fn forms_eval(&self, v: &[Fr]) -> Vec<Fr> {
        vring::forms_eval(&self.inner, &v.iter().map(to_v).collect()).iter().map(from_v).collect()
    }

    /// The coefficient vector `z[x] = sum_e x^e phi_e` in `F_q^{N+1}`.
    pub fn forms_subst(&self, x: Fr, n_vars: usize) -> Vec<Fr> {
        vring::forms_subst(&self.inner, &to_v(&x), n_vars).iter().map(from_v).collect()
    }

    /// Set every entry to zero (for the test of `xi_key` at the zero matrix).
    pub fn zero_entries(&mut self) {
        for e in self.inner.entries.iter_mut() {
            for c in e.iter_mut() {
                *c = VFr { l: [0; 4] };
            }
        }
    }
}
