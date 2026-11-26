//! The QAP of a system (Definition 4.6, Lemma 4.7, Equation (4)).
//!
//! Evaluation points sit in the domain `H` in bit-reversed order: first the
//! `n_c` cosets `K_t` of the subgroup of order `nu`, then `d_0, ..., d_N`,
//! then `rho`. In coset `K_t` the points `p_{t,f}` (for the products) come
//! first and `p'_t` follows them. So position `t nu + f` holds `p_{t,f}`
//! (0-based `f`), position `t nu + F_t` holds `p'_t`, position
//! `nu n_c + j` holds `d_j`, and position `D - 1` holds `rho`.
//!
//! The polynomials `A_i`, `B_i` are never stored. Encryption needs their
//! values at `tau`, and decryption needs `A_w = sum w_i A_i` and `B_w`.
//!
//! Every computation calls the verified `praxis_vcore::qap::Qap` (see
//! `praxis-vcore/VERIFICATION.md`). This file converts the values and
//! streams the constraints of the system to it.

use crate::domain::{BitRevDomain, Block};
use crate::error::{Error, Result};
use crate::params::Params;
use crate::vbridge::{constraint_to_v, from_v, from_v_vec, to_v};
use ark_bn254::Fr;
use praxis_bqs::System;
use praxis_vcore::qap as vq;
use vstd::prelude::Ghost;

pub struct Qap {
    pub dom: BitRevDomain,
    /// The verified QAP.
    pub v: vq::Qap,
    pub n_vars: usize,
    pub n_c: usize,
    pub nu: usize,
    pub d: usize,
    /// Blocks of `P = [0, D)`.
    pub blocks_p: Vec<Block>,
    /// Blocks of `P_0 = [nu n_c, D)`: the points `d_0..d_N, rho`.
    pub blocks_p0: Vec<Block>,
    /// Blocks of `H \ P = [D, |H|)`.
    pub blocks_q: Vec<Block>,
    pub rho: Fr,
    /// `Z(rho) = prod_{p in P, p != rho} (rho - p)`.
    pub z_rho: Fr,
}

impl std::fmt::Debug for Qap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Qap").field("n_vars", &self.n_vars).field("n_c", &self.n_c).field("nu", &self.nu).field("d", &self.d).finish()
    }
}

/// The quotients and the remainder of a witness (Equation (4)).
#[derive(Clone, Debug)]
pub struct WitnessPolys {
    /// `h_key`, of degree below `D - 1` (length `D - 1`).
    pub h_key: Vec<Fr>,
    /// `h_oth`, of degree below `D` (length `D`).
    pub h_oth: Vec<Fr>,
    /// The remainder `R_w`, allowed, of degree below `nu n_c` (length `nu n_c`).
    pub r_w: Vec<Fr>,
}

impl Qap {
    pub fn new(p: &Params) -> Self {
        let dom = BitRevDomain::new(p.log_h);
        let n_c = p.n_constraints();
        let v = vq::Qap::new(p.log_h as usize, to_v(&dom.gen), p.n_vars(), n_c, p.nu).expect("valid QAP shape and domain");
        let conv = |bs: &Vec<praxis_vcore::domain::Block>| -> Vec<Block> {
            bs.iter().map(|b| Block { start: b.start, log: b.log as u32, delta: from_v(&b.delta), c: from_v(&b.c) }).collect()
        };
        let (blocks_p, blocks_p0, blocks_q) = (conv(&v.blocks_p), conv(&v.blocks_p0), conv(&v.blocks_q));
        let (rho, z_rho) = (from_v(&v.rho), from_v(&v.z_rho));
        Self { dom, n_vars: p.n_vars(), n_c, nu: p.nu, d: v.d, v, blocks_p, blocks_p0, blocks_q, rho, z_rho }
    }

    pub fn pos_prod(&self, t: usize, f: usize) -> usize {
        assert!(t < self.n_c && f < self.nu);
        self.v.pos_prod(t, f)
    }
    pub fn pos_d(&self, j: usize) -> usize {
        assert!(j <= self.n_vars);
        self.v.pos_d(j)
    }

    /// `Z_P(x) = Z(x) (x - rho)`, the vanishing polynomial of all `D` points.
    pub fn z_p(&self, x: Fr) -> Fr {
        from_v(&self.v.z_p(&to_v(&x)))
    }
    /// `Z_0(x)`, the vanishing polynomial of `d_0..d_N, rho`.
    pub fn z0(&self, x: Fr) -> Fr {
        from_v(&self.v.z0(&to_v(&x)))
    }
    /// `Z(x)` for `x != rho`.
    pub fn z(&self, x: Fr) -> Fr {
        assert!(x != self.rho, "x != rho");
        from_v(&self.v.z(&to_v(&x)))
    }
    /// `L_rho(x) = Z(x) / Z(rho)`.
    pub fn l_rho(&self, x: Fr) -> Fr {
        assert!(x != self.rho, "x != rho");
        from_v(&self.v.l_rho(&to_v(&x)))
    }

    /// The Lagrange values `L_p(tau)` for every position `p < D`.
    pub fn lagrange_at(&self, tau: Fr) -> Vec<Fr> {
        from_v_vec(&self.v.lagrange_at(&to_v(&tau)).expect("tau must not be an evaluation point"))
    }

    /// `(A_i(tau))_i` and `(B_i(tau))_i` for `i in [0, N]`.
    pub fn ab_at<S: System + ?Sized>(&self, sys: &S, tau: Fr) -> (Vec<Fr>, Vec<Fr>) {
        let get = |t: usize| constraint_to_v(&sys.constraint(t));
        let (a, b) = self
            .v
            .ab_at(&get, Ghost::assume_new(), &to_v(&tau))
            .expect("constraint has too many products, or tau is an evaluation point");
        (from_v_vec(&a), from_v_vec(&b))
    }

    /// Values of `A_w`, `B_w` on all `D` points, and of the remainder
    /// `R_w` on the `nu n_c` coset points.
    pub fn witness_values<S: System + ?Sized>(&self, sys: &S, w: &[bool]) -> (Vec<Fr>, Vec<Fr>, Vec<Fr>) {
        let get = |t: usize| constraint_to_v(&sys.constraint(t));
        let (av, bv, rv) = self.v.witness_values(&get, Ghost::assume_new(), w).expect("w has N + 1 entries and w_0 = 1");
        (from_v_vec(&av), from_v_vec(&bv), from_v_vec(&rv))
    }

    /// The quotients `h_key`, `h_oth` and the remainder `R_w` of a witness.
    pub fn witness_polys<S: System + ?Sized>(&self, sys: &S, w: &[bool]) -> Result<WitnessPolys> {
        let get = |t: usize| constraint_to_v(&sys.constraint(t));
        match self.v.witness_polys(&get, Ghost::assume_new(), w) {
            None => Err(Error::NotWitness),
            Some((hk, ho, r)) => Ok(WitnessPolys { h_key: from_v_vec(&hk), h_oth: from_v_vec(&ho), r_w: from_v_vec(&r) }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::{Field, One, Zero};
    use crate::ext::Ext;
    use crate::params::Preset;
    use ark_ff::UniformRand;
    use ark_std::test_rng;
    use praxis_bqs::synthetic::{random_false, random_satisfiable};
    use praxis_bqs::{Bqs, Shape};

    fn setup(shape: Shape, seed: u64) -> (Params, Qap, Bqs, Vec<bool>) {
        let mut rng = ark_std::rand::rngs::StdRng::seed_from_u64(seed);
        let (s, w) = random_satisfiable(&mut rng, shape, 3);
        let p = Params::new(shape, &Preset::toy()).unwrap();
        let q = Qap::new(&p);
        (p, q, s, w)
    }
    use ark_std::rand::SeedableRng;

    /// Coefficients of all A_i and B_i (tests only).
    fn all_ab(q: &Qap, s: &Bqs) -> (Vec<Vec<Fr>>, Vec<Vec<Fr>>) {
        let n1 = q.n_vars + 1;
        let mut av = vec![vec![Fr::zero(); q.d]; n1];
        let mut bv = vec![vec![Fr::zero(); q.d]; n1];
        for t in 0..q.n_c {
            let c = s.constraint(t);
            for (f, pr) in c.products.iter().enumerate() {
                let pos = q.pos_prod(t, f);
                let z0 = q.z0(q.dom.elem(pos));
                for &(i, v) in &pr.a.0 {
                    av[i as usize][pos] += z0 * v;
                }
                for &(i, v) in &pr.b.0 {
                    bv[i as usize][pos] += v;
                }
            }
            let pos = q.pos_prod(t, c.products.len());
            av[0][pos] += q.z0(q.dom.elem(pos));
            for &(i, v) in &c.c.0 {
                bv[i as usize][pos] -= v;
            }
        }
        for j in 1..n1 {
            av[j][q.pos_d(j)] += Fr::one();
            av[0][q.pos_d(j)] -= Fr::one();
            bv[j][q.pos_d(j)] += Fr::one();
        }
        bv[0][q.pos_d(0)] += Fr::one();
        av[0][q.d - 1] += Fr::one();
        bv[0][q.d - 1] += Fr::one();
        let a = av.iter().map(|v| q.dom.interpolate_prefix(v)).collect();
        let b = bv.iter().map(|v| q.dom.interpolate_prefix(v)).collect();
        (a, b)
    }

    /// Definition 4.2 for a symmetric matrix W (row-major).
    fn passes(s: &Bqs, w: &[Vec<Fr>]) -> bool {
        let n1 = w.len();
        for j in 1..n1 {
            if w[j][j] != w[0][j] {
                return false;
            }
        }
        let quad = |a: &praxis_bqs::LinComb, b: &praxis_bqs::LinComb| -> Fr {
            let mut acc = Fr::zero();
            for &(i, x) in &a.0 {
                for &(j, y) in &b.0 {
                    acc += x * y * w[i as usize][j as usize];
                }
            }
            acc
        };
        for c in &s.constraints {
            let lhs: Fr = c.products.iter().map(|p| quad(&p.a, &p.b)).sum();
            if lhs != quad(&praxis_bqs::LinComb::unit(0), &c.c) {
                return false;
            }
        }
        true
    }

    /// Criterion (c) of Lemma 4.7: P_W = h' Z + Z_0 R with R allowed.
    fn criterion_c(q: &Qap, a: &[Vec<Fr>], b: &[Vec<Fr>], w: &[Vec<Fr>]) -> bool {
        let n1 = w.len();
        let e = Ext::new(2, Fr::from(5u64), Fr::one());
        let mut pw = vec![Fr::zero(); 2 * q.d - 1];
        for i in 0..n1 {
            for j in 0..n1 {
                if w[i][j].is_zero() {
                    continue;
                }
                let prod = e.mul_full(&a[i], &b[j]);
                for (o, x) in pw.iter_mut().zip(&prod) {
                    *o += w[i][j] * x;
                }
            }
        }
        // R: values P_W(p) / Z_0(p) on the cosets.
        let rv: Vec<Fr> = (0..q.nu * q.n_c)
            .map(|pos| {
                let p = q.dom.elem(pos);
                Ext::eval(&pw, p) * q.z0(p).inverse().unwrap()
            })
            .collect();
        let r = q.dom.interpolate_prefix(&rv);
        if r.iter().step_by(q.nu).any(|c| !c.is_zero()) {
            return false;
        }
        // P_W - Z_0 R must vanish on P \ {rho}.
        let z0 = q.dom.vanishing_coeffs(&q.blocks_p0);
        let z0r = e.mul_full(&z0, &r);
        for pos in 0..q.d - 1 {
            let p = q.dom.elem(pos);
            let v = Ext::eval(&pw, p) - Ext::eval(&z0r, p);
            if !v.is_zero() {
                return false;
            }
        }
        true
    }

    fn sym_rand(n1: usize) -> Vec<Vec<Fr>> {
        let mut rng = test_rng();
        let mut w = vec![vec![Fr::zero(); n1]; n1];
        for i in 0..n1 {
            for j in i..n1 {
                let x = Fr::rand(&mut rng);
                w[i][j] = x;
                w[j][i] = x;
            }
        }
        w
    }

    #[test]
    fn lemma_4_7_both_directions() {
        let shape = Shape { n_vars: 6, n_constraints: 3, max_products: 3 };
        let (_p, q, s, wit) = setup(shape, 1);
        let (a, b) = all_ab(&q, &s);
        let n1 = 7;
        // Moment matrix of the witness passes.
        let wv: Vec<Fr> = wit.iter().map(|x| Fr::from(*x as u64)).collect();
        let mm: Vec<Vec<Fr>> = (0..n1).map(|i| (0..n1).map(|j| wv[i] * wv[j]).collect()).collect();
        assert!(passes(&s, &mm));
        assert!(criterion_c(&q, &a, &b, &mm));
        // A random symmetric matrix fails both.
        let r = sym_rand(n1);
        assert!(!passes(&s, &r));
        assert!(!criterion_c(&q, &a, &b, &r));
        // A non-witness moment matrix fails both.
        let mut bad = wv.clone();
        bad[1] = Fr::one() - bad[1];
        let mb: Vec<Vec<Fr>> = (0..n1).map(|i| (0..n1).map(|j| bad[i] * bad[j]).collect()).collect();
        assert_eq!(passes(&s, &mb), criterion_c(&q, &a, &b, &mb));
    }

    #[test]
    fn lemma_4_7_on_cheats() {
        // Variables 4..6 appear in no a or b vector: e_i e_j^T + e_j e_i^T passes
        // when the c vectors do not touch row 0 at i, j either.
        let mut s = Bqs::new(6);
        use praxis_bqs::{Constraint as C, LinComb as L, Product as Pr};
        s.push(C { products: vec![Pr { a: L::unit(1), b: L::unit(2) }], c: L::unit(3) });
        s.push(C { products: vec![Pr { a: L::unit(1), b: L::unit(1) }, Pr { a: L::unit(2), b: L::unit(0) }], c: L::unit(3) });
        let p = Params::new(s.shape(), &Preset::toy()).unwrap();
        let q = Qap::new(&p);
        let (a, b) = all_ab(&q, &s);
        let mut w = vec![vec![Fr::zero(); 7]; 7];
        w[4][5] = Fr::one();
        w[5][4] = Fr::one();
        assert!(passes(&s, &w));
        assert!(criterion_c(&q, &a, &b, &w));
        // Breaking Booleanity fails both.
        w[4][4] = Fr::one();
        assert!(!passes(&s, &w));
        assert!(!criterion_c(&q, &a, &b, &w));
    }

    #[test]
    fn ab_at_matches_interpolated() {
        let shape = Shape { n_vars: 9, n_constraints: 4, max_products: 2 };
        let (_p, q, s, _w) = setup(shape, 2);
        let (a, b) = all_ab(&q, &s);
        let tau = Fr::from(123456789u64);
        let (at, bt) = q.ab_at(&s, tau);
        for i in 0..10 {
            assert_eq!(at[i], Ext::eval(&a[i], tau));
            assert_eq!(bt[i], Ext::eval(&b[i], tau));
        }
        // L_rho(tau) via the formula.
        let lr = q.lagrange_at(tau)[q.d - 1];
        assert_eq!(lr, q.l_rho(tau));
    }

    #[test]
    fn equation_4_holds() {
        for (seed, shape) in [
            (3, Shape { n_vars: 9, n_constraints: 4, max_products: 2 }),
            (4, Shape { n_vars: 30, n_constraints: 5, max_products: 7 }),
            (5, Shape { n_vars: 4, n_constraints: 1, max_products: 1 }),
            (8, Shape { n_vars: 60, n_constraints: 1, max_products: 1 }),
        ] {
            let (_p, q, s, w) = setup(shape, seed);
            let (a, b) = all_ab(&q, &s);
            let wv: Vec<Fr> = w.iter().map(|x| Fr::from(*x as u64)).collect();
            let comb = |polys: &[Vec<Fr>]| {
                let mut out = vec![Fr::zero(); q.d];
                for (i, pl) in polys.iter().enumerate() {
                    for (o, x) in out.iter_mut().zip(pl) {
                        *o += wv[i] * x;
                    }
                }
                out
            };
            let (aw, bw) = (comb(&a), comb(&b));
            let wp = q.witness_polys(&s, &w).unwrap();
            let x = Fr::from(987654321u64);
            let ab = Ext::eval(&aw, x) * Ext::eval(&bw, x);
            let z0r = q.z0(x) * Ext::eval(&wp.r_w, x);
            assert_eq!(ab - q.l_rho(x), Ext::eval(&wp.h_key, x) * q.z(x) * (x - q.rho) + z0r);
            assert_eq!(ab, Ext::eval(&wp.h_oth, x) * q.z(x) + z0r);
        }
    }

    #[test]
    fn non_witness_rejected() {
        let shape = Shape { n_vars: 9, n_constraints: 4, max_products: 2 };
        let (_p, q, s, w) = setup(shape, 6);
        let mut bad = w.clone();
        let t = (1..=9).find(|&i| {
            let mut b = w.clone();
            b[i] = !b[i];
            !s.is_witness(&b)
        });
        if let Some(i) = t {
            bad[i] = !bad[i];
            assert!(q.witness_polys(&s, &bad).is_err());
        }
        let mut rng = ark_std::rand::rngs::StdRng::seed_from_u64(7);
        let f = random_false(&mut rng, shape, 2);
        assert!(q.witness_polys(&f, &w).is_err());
    }
}
