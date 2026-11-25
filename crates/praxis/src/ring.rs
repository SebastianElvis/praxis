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
use ark_ff::{Field, One, Zero};
use rayon::prelude::*;

/// The matrix `M` with rows `i in [1, k]` and columns `j in [0, ell]`.
#[derive(Clone, Debug)]
pub struct Matrix {
    pub k: usize,
    pub ell: usize,
    pub d_r: usize,
    /// Entry `(i, j)` is at `(i - 1) * (ell + 1) + j`.
    pub entries: Vec<Vec<Fr>>,
}

impl Matrix {
    /// Expand the matrix from a seed with `H_seed`.
    pub fn from_seed(seed: &[u8], p: &Params) -> Self {
        let (k, ell, d_r) = (p.k, p.ell, p.d_r);
        let entries = (0..k * (ell + 1))
            .into_par_iter()
            .map(|idx| h_seed(seed, (idx / (ell + 1) + 1) as u32, (idx % (ell + 1)) as u32, d_r))
            .collect();
        Self { k, ell, d_r, entries }
    }

    pub fn entry(&self, i: usize, j: usize) -> &[Fr] {
        &self.entries[(i - 1) * (self.ell + 1) + j]
    }

    /// Number of forms `n = (k + 1) d_R`.
    pub fn n_forms(&self) -> usize {
        (self.k + 1) * self.d_r
    }

    /// `z(w)` for a Boolean assignment `w` (`w[0] = true`): the `n` values
    /// `phi_e(w)`.
    pub fn forms_eval_bool(&self, w: &[bool]) -> Vec<Fr> {
        let d = self.d_r;
        let n_vars = w.len() - 1;
        // Positions t of the set bits of each ring element w_hat_j.
        let ones: Vec<Vec<usize>> = (1..=self.ell)
            .map(|j| (0..d).filter(|&t| (j - 1) * d + t + 1 <= n_vars && w[(j - 1) * d + t + 1]).collect())
            .collect();
        let rows: Vec<Vec<Fr>> = (1..=self.k)
            .into_par_iter()
            .map(|i| {
                let mut acc: Vec<Fr> = if w[0] { self.entry(i, 0).to_vec() } else { vec![Fr::zero(); d] };
                for j in 1..=self.ell {
                    let m = self.entry(i, j);
                    for &t in &ones[j - 1] {
                        // acc += m * Y^t (negacyclic).
                        for u in 0..d {
                            if u + t < d {
                                acc[u + t] += m[u];
                            } else {
                                acc[u + t - d] -= m[u];
                            }
                        }
                    }
                }
                acc
            })
            .collect();
        let mut z = vec![Fr::zero(); self.n_forms()];
        z[0] = if w[0] { Fr::one() } else { Fr::zero() };
        for (i, row) in rows.into_iter().enumerate() {
            z[(i + 1) * d..(i + 2) * d].copy_from_slice(&row);
        }
        z
    }

    /// `z(v)` for a field vector `v` (length `N + 1`). Slow; for tests.
    pub fn forms_eval(&self, v: &[Fr]) -> Vec<Fr> {
        let d = self.d_r;
        let n_vars = v.len() - 1;
        let mut z = vec![Fr::zero(); self.n_forms()];
        z[0] = v[0];
        for i in 1..=self.k {
            let mut acc: Vec<Fr> = self.entry(i, 0).iter().map(|c| *c * v[0]).collect();
            for j in 1..=self.ell {
                let m = self.entry(i, j);
                for t in 0..d {
                    let idx = (j - 1) * d + t + 1;
                    if idx > n_vars {
                        continue;
                    }
                    for u in 0..d {
                        if u + t < d {
                            acc[u + t] += m[u] * v[idx];
                        } else {
                            acc[u + t - d] -= m[u] * v[idx];
                        }
                    }
                }
            }
            z[i * d..(i + 1) * d].copy_from_slice(&acc);
        }
        z
    }

    /// The coefficient vector `z[x] = sum_e x^e phi_e` in `F_q^{N+1}`.
    pub fn forms_subst(&self, x: Fr, n_vars: usize) -> Vec<Fr> {
        let d = self.d_r;
        let x_inv = x.inverse().expect("x != 0");
        let x_d = x.pow([d as u64]);
        // x^{i d} for i in [1, k].
        let mut x_id = vec![Fr::one(); self.k + 1];
        for i in 1..=self.k {
            x_id[i] = x_id[i - 1] * x_d;
        }
        let x_pows: Vec<Fr> = std::iter::successors(Some(Fr::one()), |p| Some(*p * x)).take(d + 1).collect();
        let x_inv_pows: Vec<Fr> = std::iter::successors(Some(Fr::one()), |p| Some(*p * x_inv)).take(d + 1).collect();
        // Column j contributes to entries (j-1) d + t + 1 for t < d.
        let cols: Vec<Vec<Fr>> = (0..=self.ell)
            .into_par_iter()
            .map(|j| {
                let mut out = vec![Fr::zero(); if j == 0 { 1 } else { d }];
                for i in 1..=self.k {
                    let m = self.entry(i, j);
                    // Prefix sums S(u) = sum_{v < u} m_v x^v.
                    let mut s = vec![Fr::zero(); d + 1];
                    for u in 0..d {
                        s[u + 1] = s[u] + m[u] * x_pows[u];
                    }
                    if j == 0 {
                        out[0] += x_id[i] * s[d];
                    } else {
                        for t in 0..d {
                            // sum_s x^s coeff_s(m Y^t) = x^t S(d-t) - x^{t-d} (S(d) - S(d-t)).
                            let g = x_pows[t] * s[d - t] - x_inv_pows[d - t] * (s[d] - s[d - t]);
                            out[t] += x_id[i] * g;
                        }
                    }
                }
                out
            })
            .collect();
        let mut z = vec![Fr::zero(); n_vars + 1];
        z[0] = Fr::one() + cols[0][0];
        for j in 1..=self.ell {
            for t in 0..d {
                let idx = (j - 1) * d + t + 1;
                if idx <= n_vars {
                    z[idx] = cols[j][t];
                }
            }
        }
        z
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext::Ext;
    use crate::params::Preset;
    use ark_ff::UniformRand;
    use ark_std::test_rng;
    use praxis_bqs::Shape;
    use rand::Rng;

    fn params(n_vars: usize) -> Params {
        Params::new(Shape { n_vars, n_constraints: 2, max_products: 1 }, &Preset::toy()).unwrap()
    }

    #[test]
    fn bool_matches_field() {
        let p = params(13);
        let m = Matrix::from_seed(b"seed", &p);
        let mut rng = test_rng();
        let mut w = vec![true];
        w.extend((0..13).map(|_| rng.gen::<bool>()));
        let v: Vec<Fr> = w.iter().map(|b| Fr::from(*b as u64)).collect();
        assert_eq!(m.forms_eval_bool(&w), m.forms_eval(&v));
    }

    #[test]
    fn subst_matches_eval() {
        let p = params(13);
        let m = Matrix::from_seed(b"seed2", &p);
        let mut rng = test_rng();
        let v: Vec<Fr> = (0..14).map(|_| Fr::rand(&mut rng)).collect();
        let x = Fr::rand(&mut rng);
        let zx = m.forms_subst(x, 13);
        let lhs: Fr = zx.iter().zip(&v).map(|(a, b)| *a * b).sum();
        let rhs = Ext::eval(&m.forms_eval(&v), x);
        assert_eq!(lhs, rhs);
    }

    #[test]
    fn kernel_is_msis() {
        // v with v_0 = 0 is in the kernel of every form exactly when the
        // columns 1..ell of M map (v_hat_1, ..., v_hat_ell) to zero.
        let p = params(8);
        let m = Matrix::from_seed(b"k", &p);
        let v = vec![Fr::zero(); 9];
        assert!(m.forms_eval(&v).iter().all(|c| c.is_zero()));
        let mut v2 = v.clone();
        v2[3] = Fr::one();
        assert!(m.forms_eval(&v2).iter().any(|c| !c.is_zero()));
        // phi_e = 0 for 0 < e < d_R.
        let mut rng = test_rng();
        let u: Vec<Fr> = (0..9).map(|_| Fr::rand(&mut rng)).collect();
        let z = m.forms_eval(&u);
        assert_eq!(z[0], u[0]);
        assert!(z[1..p.d_r].iter().all(|c| c.is_zero()));
    }
}
