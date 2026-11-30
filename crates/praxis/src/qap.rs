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
    /// In GPU mode the GPU computes them and the verified
    /// `qcheck::check_quotients` tests them at a random point (see
    /// `gpu_qap`). On a failed check, the verified CPU path runs.
    pub fn witness_polys<S: System + ?Sized>(&self, sys: &S, w: &[bool]) -> Result<WitnessPolys> {
        #[cfg(target_os = "macos")]
        if crate::gpu::for_dec() {
            if let Some(wp) = crate::gpu_qap::witness_polys(self, sys, w) {
                return Ok(wp);
            }
        }
        self.witness_polys_cpu(sys, w)
    }

    /// The verified CPU path of `witness_polys`.
    pub fn witness_polys_cpu<S: System + ?Sized>(&self, sys: &S, w: &[bool]) -> Result<WitnessPolys> {
        let get = |t: usize| constraint_to_v(&sys.constraint(t));
        match self.v.witness_polys(&get, Ghost::assume_new(), w) {
            None => Err(Error::NotWitness),
            Some((hk, ho, r)) => Ok(WitnessPolys { h_key: from_v_vec(&hk), h_oth: from_v_vec(&ho), r_w: from_v_vec(&r) }),
        }
    }
}
