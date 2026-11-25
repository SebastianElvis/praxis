//! Algebraic identities of Section 5 and Appendix B, checked on random data.

use ark_bn254::Fr;
use ark_ff::{Field, One, UniformRand, Zero};
use ark_std::rand::{Rng, SeedableRng};
use praxis::ext::Ext;
use praxis::ring::Matrix;
use praxis::weights::{cancellation, weights, xi, Grid, CROSS, KIND_V};
use praxis::{Params, Preset};
use praxis_bqs::Shape;
use rand_chacha::ChaCha20Rng;

fn presets() -> Vec<Preset> {
    vec![
        Preset::toy(),
        Preset { d_r: 4, k: 2, k1: 3, k2: 2, ..Preset::toy() },
        Preset { d_r: 2, k: 1, k1: 2, k2: 1, ..Preset::toy() },
        Preset { d_r: 8, k: 2, k1: 4, k2: 3, ..Preset::toy() },
    ]
}

/// Equation (7), the mask identity, for a Boolean assignment `w`:
/// `sum_c pi_{k1} xi_c(w) w^T theta_leg = pi sum_a eta_a (P x_a^0 + eps x_a^+ + eps^-1 x_a^-)(ups)`.
#[test]
fn mask_identity() {
    let mut rng = ChaCha20Rng::seed_from_u64(9);
    for pr in presets() {
        let n_vars = 37;
        let p = Params::new(Shape { n_vars, n_constraints: 3, max_products: 4 }, &pr).unwrap();
        let ext = Ext::new(p.n, p.c0, p.omega);
        let grid = Grid::new(&p);
        let m = Matrix::from_seed(b"mask", &p);
        let mut w = vec![true];
        w.extend((0..n_vars).map(|_| rng.gen::<bool>()));
        let wf: Vec<Fr> = w.iter().map(|b| Fr::from(*b as u64)).collect();
        let z = m.forms_eval_bool(&w);
        let (u, v) = weights(&ext, &z);
        let xs = xi(&grid, &u, &v);
        let canc = cancellation(&ext, &grid, &xs, &z).unwrap();

        let (pi, ups, eps) = (Fr::rand(&mut rng), Fr::rand(&mut rng), Fr::rand(&mut rng));
        let eta = [Fr::rand(&mut rng), Fr::rand(&mut rng), Fr::rand(&mut rng)];
        let om = p.omega;
        let dot = |a: &[Fr]| -> Fr { a.iter().zip(&wf).map(|(x, y)| *x * y).sum() };
        let z_m = dot(&m.forms_subst(-ups / om, n_vars));
        let z_o = dot(&m.forms_subst(-ups, n_vars));
        let z_p = dot(&m.forms_subst(-om * ups, n_vars));

        let mut lhs = Fr::zero();
        for c in 0..grid.n_cells() {
            let (k1, leg) = grid.split(c);
            let e2 = 2 * k1 as u64;
            let pi_k1 = pi * ups.pow([e2]) * (Fr::one() + eps * om.pow([e2]));
            let kl = grid.k_leg(leg) as u64;
            let theta = if grid.kind(leg) == KIND_V {
                ups.pow([kl]) * (eta[2] * z_p - eta[0] * z_m)
            } else {
                ups.pow([kl]) * (eta[0] * z_o + eta[1] * z_p)
                    - eps.inverse().unwrap() * (-om * ups).pow([kl]) * (eta[1] * z_m + eta[2] * z_o)
            };
            lhs += pi_k1 * xs[c] * theta;
        }
        let p_ups = ups.pow([p.n as u64]) - p.c0;
        let mut rhs = Fr::zero();
        for a in 0..3 {
            rhs += eta[a] * p_ups * Ext::eval(&canc.x0[a], ups);
        }
        for (i, (a, iota)) in CROSS.iter().enumerate() {
            let e = if *iota > 0 { eps } else { eps.inverse().unwrap() };
            rhs += eta[*a] * e * Ext::eval(&canc.cross[i], ups);
        }
        assert_eq!(lhs, pi * rhs);
    }
}

/// The honest stack of any vector satisfies the ties: `P(T)` divides the
/// three tie polynomials of Equation (5) for `W_c = xi_c(v) v v^T`. Up to the
/// factor `v v^T` they are `U z[-T] - V z[-T/omega]`, `U z[-omega T] - U(-omega T) z[-T/omega]`,
/// and `V z[-omega T] - U(-omega T) z[-T]`.
#[test]
fn honest_stacks_satisfy_ties() {
    let mut rng = ChaCha20Rng::seed_from_u64(10);
    for pr in presets() {
        let n_vars = 21;
        let p = Params::new(Shape { n_vars, n_constraints: 3, max_products: 4 }, &pr).unwrap();
        let ext = Ext::new(p.n, p.c0, p.omega);
        let m = Matrix::from_seed(b"ties", &p);
        // A field vector, not only Boolean.
        let v: Vec<Fr> = (0..=n_vars).map(|_| Fr::rand(&mut rng)).collect();
        let z = m.forms_eval(&v);
        let (u, vv) = weights(&ext, &z);
        let om = p.omega;
        let zo = Ext::subst_scale(&z, -Fr::one());
        let zm = Ext::subst_scale(&z, -om.inverse().unwrap());
        let zp = Ext::subst_scale(&z, -om);
        let un = Ext::subst_scale(&u, -om);
        let sub = |a: Vec<Fr>, b: Vec<Fr>| -> Vec<Fr> { a.iter().zip(&b).map(|(x, y)| *x - y).collect() };
        let t1 = sub(ext.mul_full(&u, &zo), ext.mul_full(&vv, &zm));
        let t2 = sub(ext.mul_full(&u, &zp), ext.mul_full(&un, &zm));
        let t3 = sub(ext.mul_full(&vv, &zp), ext.mul_full(&un, &zo));
        for t in [t1, t2, t3] {
            assert!(ext.div_exact_p(&t).is_some());
        }
        // A random stack does not.
        let r: Vec<Fr> = (0..p.n).map(|_| Fr::rand(&mut rng)).collect();
        assert!(ext.div_exact_p(&sub(ext.mul_full(&r, &zo), ext.mul_full(&vv, &zm))).is_none());
    }
}

/// `xi_key(w) = U_0(w)` is 1 when the matrix is zero (Theorem 5.6), so it
/// is a nonzero polynomial in the matrix entries.
#[test]
fn key_weight_is_one_at_zero_matrix() {
    let p = Params::new(Shape { n_vars: 9, n_constraints: 2, max_products: 1 }, &Preset::toy()).unwrap();
    let ext = Ext::new(p.n, p.c0, p.omega);
    let grid = Grid::new(&p);
    let mut m = Matrix::from_seed(b"zero", &p);
    for e in m.entries.iter_mut() {
        e.iter_mut().for_each(|x| *x = Fr::zero());
    }
    let w: Vec<bool> = (0..10).map(|i| i % 3 == 0).collect();
    let z = m.forms_eval_bool(&w);
    let (u, v) = weights(&ext, &z);
    assert_eq!(xi(&grid, &u, &v)[0], Fr::one());
}
