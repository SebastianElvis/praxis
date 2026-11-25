//! Setup, encryption, and decryption of Praxis (Appendix A, Figures 9 and 10).

use crate::backend::{fr_from_i128, gt_bytes, Backend};
use crate::error::{Error, Result};
use crate::ext::Ext;
use crate::kdf::{h_key, xor};
use crate::params::{Params, Preset};
use crate::qap::Qap;
use crate::ring::Matrix;
use crate::search::{baby_steps_for, search, SearchStats};
use crate::weights::{cancellation, weights, xi, Grid, CROSS, KIND_V};
use ark_bn254::Fr;
use ark_ff::{Field, One, UniformRand, Zero};
use ark_std::rand::{CryptoRng, Rng, RngCore};
use praxis_bqs::System;
use rayon::prelude::*;
use zeroize::Zeroize;

/// Print the time of a phase to stderr when `PRAXIS_TRACE` is set.
struct Tracer {
    on: bool,
    t: std::time::Instant,
}

impl Tracer {
    fn new() -> Self {
        Self { on: std::env::var_os("PRAXIS_TRACE").is_some(), t: std::time::Instant::now() }
    }
    fn lap(&mut self, label: &str) {
        if self.on {
            eprintln!("[praxis] {label:<28} {:>9.3} s", self.t.elapsed().as_secs_f64());
        }
        self.t = std::time::Instant::now();
    }
}

/// The public parameters `pp` of `Setup(S)`. Setup is deterministic and
/// has no secret.
pub struct PublicParams<'a, S: System + ?Sized> {
    pub params: Params,
    pub qap: Qap,
    pub ext: Ext,
    pub grid: Grid,
    pub sys: &'a S,
}

/// `Setup(S)`: choose the evaluation points and derive the parameters.
pub fn setup<'a, S: System + ?Sized>(sys: &'a S, preset: &Preset) -> Result<PublicParams<'a, S>> {
    let params = Params::new(sys.shape(), preset)?;
    let qap = Qap::new(&params);
    let ext = Ext::new(params.n, params.c0, params.omega);
    let grid = Grid::new(&params);
    Ok(PublicParams { params, qap, ext, grid, sys })
}

/// The part `ct_2` of a ciphertext, in `G_2`. `ct_2^alpha` has the same layout.
#[derive(Clone, Debug, PartialEq)]
pub struct Ct2<B: Backend> {
    /// Right factors `H_j^leg`, two coordinates, at `leg (N+1) + j`.
    pub h0: Vec<B::G2>,
    pub h1: Vec<B::G2>,
    /// Search bases `S^leg`.
    pub s: Vec<B::G2>,
    /// Quotient bases `B^quo_{c,j}` at `c J + j`.
    pub b_quo: Vec<B::G2>,
    /// Remainder bases `B^rem_{c,j}` at `c J' + j`.
    pub b_rem: Vec<B::G2>,
    /// Tie bases `B^0_{a,e}` at `a (n-1) + e`.
    pub b_tie: Vec<B::G2>,
    /// Cross bases `B^iota_{a,e}` at `i (2n-1) + e` for the pairs `CROSS[i]`.
    pub b_cross: Vec<B::G2>,
}

/// A ciphertext `(seed, ct_1, ct_2, ct_2^alpha, K^alpha, m~)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Ciphertext<B: Backend> {
    pub seed: Vec<u8>,
    /// Left factors `F_i^{k1}`, two coordinates, at `k1 (N+1) + i`.
    pub f0: Vec<B::G1>,
    pub f1: Vec<B::G1>,
    /// Quotient powers `P^quo_k` for `k < Delta`.
    pub p_quo: Vec<B::G1>,
    /// Remainder powers `P^rem_k` for `k < Delta'` with `nu` not dividing `k`, in order.
    pub p_rem: Vec<B::G1>,
    /// Cancellation column `Y_i`.
    pub y: Vec<B::G1>,
    pub ct2: Ct2<B>,
    pub ct2_alpha: Ct2<B>,
    pub k_alpha: B::Gt,
    pub masked: Vec<u8>,
}

/// Index of `P^rem_k` in `p_rem` (`k` not divisible by `nu`).
pub fn rem_index(k: usize, nu: usize) -> usize {
    k - k / nu - 1
}

/// The centered sampler `D_g` (Definition 5.3). Entries are integers.
pub fn sample_r<R: Rng>(rng: &mut R, n_vars: usize, g: u64) -> Vec<u128> {
    let mut r = vec![0u128; n_vars + 1];
    let mut sum: u128 = 0;
    for x in r.iter_mut().skip(1) {
        *x = rng.gen_range(2..=g + 1) as u128;
        sum += *x;
    }
    let r_star = rng.gen_range(2..=g + 1) as u128;
    let c = (n_vars as u128 * (g as u128 + 1)).div_ceil(2);
    r[0] = c + r_star - sum / 2;
    r
}

/// The center `c_w` of the search for the sampler `D_g` (Section 5.2).
pub fn center(n_vars: usize, g: u64, weight: usize) -> i128 {
    let c = (n_vars as i128 * (g as i128 + 1) + 1) / 2;
    // floor(c + (g+3)/2 (1 + wt - N/2)) = floor(c + (g+3)(2 + 2 wt - N) / 4).
    c + ((g as i128 + 3) * (2 + 2 * weight as i128 - n_vars as i128)).div_euclid(4)
}

/// The secret coins of `Enc`. They are zeroized on drop.
struct Coins {
    y: Vec<Fr>,
    r: Vec<Fr>,
    tau: Fr,
    o12: Fr,
    o22: Fr,
    alpha: Fr,
    pi: Fr,
    s_x: [Fr; 3],
    ups: Fr,
    zeta: [Fr; 3],
    eta: [Fr; 3],
    eps: Fr,
    kappa: Fr,
}

impl Drop for Coins {
    fn drop(&mut self) {
        self.y.zeroize();
        self.r.zeroize();
        for x in [
            &mut self.tau,
            &mut self.o12,
            &mut self.o22,
            &mut self.alpha,
            &mut self.pi,
            &mut self.ups,
            &mut self.eps,
            &mut self.kappa,
        ] {
            x.zeroize();
        }
        self.s_x.zeroize();
        self.zeta.zeroize();
        self.eta.zeroize();
    }
}

fn nonzero<R: Rng>(rng: &mut R) -> Fr {
    loop {
        let x = Fr::rand(rng);
        if !x.is_zero() {
            return x;
        }
    }
}

/// The scalars of `ct_2` before the multiplication by the generator.
struct Ct2Scalars {
    h0: Vec<Fr>,
    h1: Vec<Fr>,
    s: Vec<Fr>,
    b_quo: Vec<Fr>,
    b_rem: Vec<Fr>,
    b_tie: Vec<Fr>,
    b_cross: Vec<Fr>,
}

impl Drop for Ct2Scalars {
    fn drop(&mut self) {
        for v in [&mut self.h0, &mut self.h1, &mut self.s, &mut self.b_quo, &mut self.b_rem, &mut self.b_tie, &mut self.b_cross] {
            v.zeroize();
        }
    }
}

fn ct2_from<B: Backend>(scalars: &Ct2Scalars, mult: Option<Fr>) -> Ct2<B> {
    let part = |v: &[Fr]| {
        let mut v = v.to_vec();
        if let Some(a) = mult {
            v.par_iter_mut().for_each(|x| *x *= a);
        }
        let pts = B::g2_gen_muls(&v);
        v.zeroize();
        pts
    };
    Ct2 {
        h0: part(&scalars.h0),
        h1: part(&scalars.h1),
        s: part(&scalars.s),
        b_quo: part(&scalars.b_quo),
        b_rem: part(&scalars.b_rem),
        b_tie: part(&scalars.b_tie),
        b_cross: part(&scalars.b_cross),
    }
}

/// `Enc(pp, m)` (Figure 9). The message may have any length; `H_key`
/// stretches the key to it.
pub fn encrypt<B: Backend, S: System + ?Sized, R: RngCore + CryptoRng>(
    pp: &PublicParams<S>,
    m: &[u8],
    rng: &mut R,
) -> Ciphertext<B> {
    let p = &pp.params;
    let (n_vars, n1, n) = (p.n_vars(), p.n_vars() + 1, p.n);
    let grid = &pp.grid;
    let q = &pp.qap;

    let mut tr = Tracer::new();
    // Line 1: seed and forms.
    let mut seed = vec![0u8; p.seed_bytes];
    rng.fill_bytes(&mut seed);
    let mat = Matrix::from_seed(&seed, p);
    tr.lap("enc: matrix from seed");

    // Lines 2 to 4: coins.
    let r_int = sample_r(rng, n_vars, p.g);
    let r: Vec<Fr> = r_int.iter().map(|x| Fr::from(*x)).collect();
    let y: Vec<Fr> = (0..n1).map(|_| Fr::rand(rng)).collect();
    let tau = loop {
        let t = Fr::rand(rng);
        if !q.z_p(t).is_zero() {
            break t;
        }
    };
    let o12 = Fr::rand(rng);
    let o22 = nonzero(rng);
    let alpha = nonzero(rng);
    let pi = nonzero(rng);
    let s_x = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let ups = nonzero(rng);
    let zeta = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let eta = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let omega = p.omega;
    let excluded: Vec<Fr> = (0..p.k1).map(|k1| -omega.pow([2 * k1 as u64]).inverse().unwrap()).collect();
    let eps = loop {
        let e = nonzero(rng);
        if !excluded.contains(&e) {
            break e;
        }
    };
    let mut c = Coins { y, r, tau, o12, o22, alpha, pi, s_x, ups, zeta, eta, eps, kappa: Fr::zero() };

    // Line 5: scalars of the legs and cells.
    let pi_k1: Vec<Fr> = (0..p.k1)
        .map(|k1| {
            let e2 = 2 * k1 as u64;
            c.pi * c.ups.pow([e2]) * (Fr::one() + c.eps * omega.pow([e2]))
        })
        .collect();
    let s_leg: Vec<Fr> = (0..grid.n_legs()).map(|l| c.s_x[grid.kind(l)] * c.ups.pow([grid.k_leg(l) as u64])).collect();
    let gamma = |cell: usize| {
        let (k1, leg) = grid.split(cell);
        pi_k1[k1] * s_leg[leg]
    };
    c.kappa = gamma(0) * q.l_rho(c.tau);

    // Line 6: the substituted forms.
    let w_inv = omega.inverse().unwrap();
    let z_m = mat.forms_subst(-c.ups * w_inv, n_vars);
    let z_o = mat.forms_subst(-c.ups, n_vars);
    let z_p = mat.forms_subst(-omega * c.ups, n_vars);
    let eps_inv = c.eps.inverse().unwrap();
    tr.lap("enc: coins and forms z[x]");

    // Line 8: the factors.
    let (a_tau, b_tau) = q.ab_at(pp.sys, c.tau);
    tr.lap("enc: A_i(tau), B_i(tau)");
    let mut f0 = Vec::with_capacity(p.k1 * n1);
    let mut f1 = Vec::with_capacity(p.k1 * n1);
    for k1 in 0..p.k1 {
        for i in 0..n1 {
            // (F1, F2) Omega = (F1, F1 O12 + F2 O22).
            let (x1, x2) = (pi_k1[k1] * c.y[i], pi_k1[k1] * a_tau[i]);
            f0.push(x1);
            f1.push(x1 * c.o12 + x2 * c.o22);
        }
    }
    let o22_inv = c.o22.inverse().unwrap();
    let o_ratio = c.o12 * o22_inv;
    let mut h0 = vec![Fr::zero(); grid.n_legs() * n1];
    let mut h1 = vec![Fr::zero(); grid.n_legs() * n1];
    h0.par_chunks_mut(n1).zip(h1.par_chunks_mut(n1)).enumerate().for_each(|(leg, (h0, h1))| {
        let kl = grid.k_leg(leg) as u64;
        let u_k = c.ups.pow([kl]);
        let w_k = (-omega * c.ups).pow([kl]) * eps_inv;
        let is_v = grid.kind(leg) == KIND_V;
        for j in 0..n1 {
            // Line 7: the tie mask theta_leg.
            let theta = if is_v {
                u_k * (c.eta[2] * z_p[j] - c.eta[0] * z_m[j])
            } else {
                u_k * (c.eta[0] * z_o[j] + c.eta[1] * z_p[j]) - w_k * (c.eta[1] * z_m[j] + c.eta[2] * z_o[j])
            };
            let a = s_leg[leg] * (c.r[j] + a_tau[j]) + theta;
            let b = s_leg[leg] * (b_tau[j] - c.y[j]);
            // Omega^{-1} (a, b) = (a - O12/O22 b, b / O22).
            h0[j] = a - o_ratio * b;
            h1[j] = b * o22_inv;
        }
    });

    // Powers of tau.
    let tau_pows = |count: usize, scale: Fr| -> Vec<Fr> {
        let mut v = Vec::with_capacity(count);
        let mut x = scale;
        for _ in 0..count {
            v.push(x);
            x *= c.tau;
        }
        v
    };
    let p_quo = tau_pows(p.delta, c.zeta[0]);
    let p_rem: Vec<Fr> = tau_pows(p.delta2, c.zeta[1]).into_iter().enumerate().filter(|(k, _)| k % p.nu != 0).map(|(_, x)| x).collect();
    let y_col: Vec<Fr> = c.y.iter().map(|x| *x * c.zeta[2]).collect();

    // ct_2 scalars.
    let z_tau = q.z(c.tau);
    let z0_tau = q.z0(c.tau);
    let zeta_inv: Vec<Fr> = c.zeta.iter().map(|z| z.inverse().unwrap()).collect();
    let tau_delta = c.tau.pow([p.delta as u64]);
    let tau_delta2 = c.tau.pow([p.delta2 as u64]);
    let mut b_quo = Vec::with_capacity(grid.n_cells() * p.j);
    let mut b_rem = Vec::with_capacity(grid.n_cells() * p.j2);
    for cell in 0..grid.n_cells() {
        let zc = if cell == 0 { z_tau * (c.tau - q.rho) } else { z_tau };
        let mut x = gamma(cell) * zc * zeta_inv[0];
        for _ in 0..p.j {
            b_quo.push(x);
            x *= tau_delta;
        }
        let mut x = gamma(cell) * z0_tau * zeta_inv[1];
        for _ in 0..p.j2 {
            b_rem.push(x);
            x *= tau_delta2;
        }
    }
    let p_ups = c.ups.pow([n as u64]) - p.c0;
    let mut b_tie = Vec::with_capacity(3 * (n - 1));
    for a in 0..3 {
        let mut x = c.pi * c.eta[a] * p_ups * zeta_inv[2];
        for _ in 0..n - 1 {
            b_tie.push(x);
            x *= c.ups;
        }
    }
    let mut b_cross = Vec::with_capacity(5 * (2 * n - 1));
    for (a, iota) in CROSS {
        let e = if iota > 0 { c.eps } else { eps_inv };
        let mut x = c.pi * c.eta[a] * e * zeta_inv[2];
        for _ in 0..2 * n - 1 {
            b_cross.push(x);
            x *= c.ups;
        }
    }
    tr.lap("enc: other scalars");
    let ct2s = Ct2Scalars { h0, h1, s: s_leg.clone(), b_quo, b_rem, b_tie, b_cross };

    // Line 9: multiply by the generators.
    // One part at a time, so that the scalars of only one part are alive.
    let g1_part = |mut v: Vec<Fr>| {
        let pts = B::g1_gen_muls(&v);
        v.zeroize();
        pts
    };
    let (f0, f1, p_quo, p_rem, y_pts) = (g1_part(f0), g1_part(f1), g1_part(p_quo), g1_part(p_rem), g1_part(y_col));
    tr.lap("enc: G1 multiplications");
    let ct2 = ct2_from::<B>(&ct2s, None);
    let ct2_alpha = ct2_from::<B>(&ct2s, Some(c.alpha));
    drop(ct2s);
    tr.lap("enc: G2 multiplications");

    // Line 10: the key element and the masked message.
    let k_alpha = B::gt_gen_mul(c.alpha * c.kappa);
    let key = h_key(&gt_bytes::<B>(&B::gt_gen_mul(c.kappa)), m.len());
    let masked = xor(m, &key);
    drop(c);

    Ciphertext {
        seed,
        f0,
        f1,
        p_quo,
        p_rem,
        y: y_pts,
        ct2,
        ct2_alpha,
        k_alpha,
        masked,
    }
}

/// What `Comb` needs from `ct_1` and the witness (Lines 5 and 6 of `Dec`).
struct Sums<B: Backend> {
    /// `F_w^leg`, two coordinates.
    f_leg: Vec<(B::G1, B::G1)>,
    p_key: Vec<B::G1>,
    p_oth: Vec<B::G1>,
    p_rem: Vec<B::G1>,
    y_w: B::G1,
}

/// `Comb(ct_2)` (Figure 10): returns `(Lambda, Psi)`.
fn comb<B: Backend>(p: &Params, sums: &Sums<B>, ct2: &Ct2<B>, w: &[bool], xi: &[Fr], b_w_scalars: &[Fr]) -> (B::Gt, B::Gt) {
    let n1 = p.n_vars() + 1;
    let n_cells = xi.len();
    let mut g1s: Vec<B::G1> = Vec::new();
    let mut g2s: Vec<B::G2> = Vec::new();
    // sum_leg e(F_w^leg, H_w^leg).
    let h_w: Vec<(B::G2, B::G2)> = (0..sums.f_leg.len())
        .into_par_iter()
        .map(|leg| {
            let r = leg * n1..(leg + 1) * n1;
            (B::g2_select_sum(&ct2.h0[r.clone()], w), B::g2_select_sum(&ct2.h1[r], w))
        })
        .collect();
    for (f, h) in sums.f_leg.iter().zip(&h_w) {
        g1s.push(f.0);
        g2s.push(h.0);
        g1s.push(f.1);
        g2s.push(h.1);
    }
    // Quotient and remainder terms, with negated G2 sides.
    let neg = Fr::from(-1i64);
    for j in 0..p.j {
        g1s.push(sums.p_key[j]);
        g2s.push(B::g2_mul(ct2.b_quo[j], -xi[0]));
        let bases: Vec<B::G2> = (1..n_cells).map(|c| ct2.b_quo[c * p.j + j]).collect();
        let sc: Vec<Fr> = xi[1..].iter().map(|x| -*x).collect();
        g1s.push(sums.p_oth[j]);
        g2s.push(B::g2_msm(&bases, &sc));
    }
    for j in 0..p.j2 {
        let bases: Vec<B::G2> = (0..n_cells).map(|c| ct2.b_rem[c * p.j2 + j]).collect();
        let sc: Vec<Fr> = xi.iter().map(|x| -*x).collect();
        g1s.push(sums.p_rem[j]);
        g2s.push(B::g2_msm(&bases, &sc));
    }
    // Cancellation term.
    let bases: Vec<B::G2> = ct2.b_tie.iter().chain(&ct2.b_cross).copied().collect();
    let b_w = B::g2_msm(&bases, b_w_scalars);
    g1s.push(sums.y_w);
    g2s.push(B::g2_mul(b_w, neg));
    let lambda = B::pairing_sum(&g1s, &g2s);
    let f1: Vec<B::G1> = sums.f_leg.iter().map(|f| f.0).collect();
    let psi = B::pairing_sum(&f1, &ct2.s);
    (lambda, psi)
}

/// Result details of a decryption.
#[derive(Clone, Debug, Default)]
pub struct DecInfo {
    pub t: i128,
    pub search: SearchStats,
}

/// `Dec(pp, ct, w)` (Figure 10).
pub fn decrypt<B: Backend, S: System + ?Sized>(pp: &PublicParams<S>, ct: &Ciphertext<B>, w: &[bool]) -> Result<Vec<u8>> {
    decrypt_with_info(pp, ct, w).map(|x| x.0)
}

pub fn decrypt_with_info<B: Backend, S: System + ?Sized>(
    pp: &PublicParams<S>,
    ct: &Ciphertext<B>,
    w: &[bool],
) -> Result<(Vec<u8>, DecInfo)> {
    let p = &pp.params;
    let n1 = p.n_vars() + 1;
    if w.len() != n1 || !w[0] {
        return Err(Error::NotWitness);
    }
    check_shape(p, ct)?;
    let mut tr = Tracer::new();
    if !pp.sys.is_witness(w) {
        return Err(Error::NotWitness);
    }
    tr.lap("dec: witness check");
    // Line 1: forms and weights.
    let mat = Matrix::from_seed(&ct.seed, p);
    let z = mat.forms_eval_bool(w);
    let (u, v) = weights(&pp.ext, &z);
    let xi = xi(&pp.grid, &u, &v);
    // Line 2.
    if xi[0].is_zero() {
        return Err(Error::DecryptFailed);
    }
    tr.lap("dec: forms and weights");
    // Lines 3 and 4.
    let wp = pp.qap.witness_polys(pp.sys, w)?;
    let canc = cancellation(&pp.ext, &pp.grid, &xi, &z).ok_or(Error::NotWitness)?;
    tr.lap("dec: quotients, cancellation");
    // Line 5.
    let f_k1: Vec<(B::G1, B::G1)> = (0..p.k1)
        .into_par_iter()
        .map(|k1| {
            let r = k1 * n1..(k1 + 1) * n1;
            (B::g1_select_sum(&ct.f0[r.clone()], w), B::g1_select_sum(&ct.f1[r], w))
        })
        .collect();
    let f_leg: Vec<(B::G1, B::G1)> = (0..pp.grid.n_legs())
        .into_par_iter()
        .map(|leg| {
            let sc: Vec<Fr> = (0..p.k1).map(|k1| xi[pp.grid.cell(k1, leg)]).collect();
            let a: Vec<B::G1> = f_k1.iter().map(|x| x.0).collect();
            let b: Vec<B::G1> = f_k1.iter().map(|x| x.1).collect();
            (B::g1_msm(&a, &sc), B::g1_msm(&b, &sc))
        })
        .collect();
    let y_w = B::g1_select_sum(&ct.y, w);
    // Line 6: chunks of the quotients and the remainder.
    let chunk = |h: &[Fr], j: usize, len: usize| -> Vec<Fr> {
        (0..len).map(|k| h.get(j * len + k).copied().unwrap_or_else(Fr::zero)).collect()
    };
    let p_key: Vec<B::G1> = (0..p.j).map(|j| B::g1_msm(&ct.p_quo, &chunk(&wp.h_key, j, p.delta))).collect();
    let p_oth: Vec<B::G1> = (0..p.j).map(|j| B::g1_msm(&ct.p_quo, &chunk(&wp.h_oth, j, p.delta))).collect();
    let p_rem: Vec<B::G1> = (0..p.j2)
        .map(|j| {
            let c = chunk(&wp.r_w, j, p.delta2);
            let sc: Vec<Fr> = c.iter().enumerate().filter(|(k, _)| k % p.nu != 0).map(|(_, x)| *x).collect();
            B::g1_msm(&ct.p_rem, &sc)
        })
        .collect();
    tr.lap("dec: G1 sums and MSMs");
    let sums = Sums::<B> { f_leg, p_key, p_oth, p_rem, y_w };
    let b_w_scalars: Vec<Fr> = canc.x0.iter().chain(canc.cross.iter()).flat_map(|x| x.iter().copied()).collect();
    // Line 7.
    let (lambda, psi) = comb(p, &sums, &ct.ct2, w, &xi, &b_w_scalars);
    let (lambda_a, psi_a) = comb(p, &sums, &ct.ct2_alpha, w, &xi, &b_w_scalars);
    tr.lap("dec: Comb (pairings)");
    // Line 8.
    let weight = w[1..].iter().filter(|b| **b).count();
    let c_w = center(p.n_vars(), p.g, weight);
    let lp = B::gt_sub(&B::gt_sub(&lambda_a, &B::gt_mul(&ct.k_alpha, xi[0])), &B::gt_mul(&psi_a, fr_from_i128(c_w)));
    // Line 9.
    let expected = p.g as f64 * ((p.n_vars() as f64 + 4.0) / 48.0).sqrt() + 1.5;
    let bound = search_cap(p);
    let (t, stats) = search::<B>(&lp, &psi_a, bound, baby_steps_for(expected, bound));
    tr.lap("dec: search");
    if tr.on {
        eprintln!("[praxis] search: {stats:?}");
    }
    let t = t.ok_or(Error::DecryptFailed)?;
    // Line 11.
    let r_w = B::gt_mul(&psi, fr_from_i128(c_w + t));
    let k = B::gt_mul(&B::gt_sub(&lambda, &r_w), xi[0].inverse().unwrap());
    // Line 12.
    let key = h_key(&gt_bytes::<B>(&k), ct.masked.len());
    Ok((xor(&ct.masked, &key), DecInfo { t, search: stats }))
}

/// The largest `|t|` that `Dec` searches: `min(B, 10 g sqrt(N + 4))`.
///
/// `t = r(w) - c_w` is a sum of independent bounded terms whose ranges have
/// squares summing to at most `g^2 (N + 4) / 4`. By Hoeffding's inequality,
/// `Pr[|t| > 10 g sqrt(N+4)] <= 2 exp(-800)`. The cap keeps `Dec` finite on
/// malformed ciphertexts (Section 5.2: a capped search adds this to the error).
pub fn search_cap(p: &Params) -> u128 {
    let cap = 10.0 * p.g as f64 * (p.n_vars() as f64 + 4.0).sqrt();
    p.search_bound().min(cap.ceil() as u128)
}

/// Check the lengths of all parts of a ciphertext against the parameters.
pub fn check_shape<B: Backend>(p: &Params, ct: &Ciphertext<B>) -> Result<()> {
    let n1 = p.n_vars() + 1;
    let n_rem = p.delta2 - p.delta2.div_ceil(p.nu);
    let bad = |m: &str| Err(Error::Malformed(m.into()));
    if ct.seed.len() != p.seed_bytes {
        return bad("seed");
    }
    if ct.f0.len() != p.k1 * n1 || ct.f1.len() != p.k1 * n1 {
        return bad("left factors");
    }
    if ct.p_quo.len() != p.delta || ct.p_rem.len() != n_rem || ct.y.len() != n1 {
        return bad("powers");
    }
    for c2 in [&ct.ct2, &ct.ct2_alpha] {
        let legs = p.n_legs();
        if c2.h0.len() != legs * n1 || c2.h1.len() != legs * n1 || c2.s.len() != legs {
            return bad("right factors");
        }
        if c2.b_quo.len() != p.n_cells() * p.j || c2.b_rem.len() != p.n_cells() * p.j2 {
            return bad("bases");
        }
        if c2.b_tie.len() != 3 * (p.n - 1) || c2.b_cross.len() != 5 * (2 * p.n - 1) {
            return bad("cancellation bases");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::{Bn254Backend, Clear};
    use ark_std::rand::SeedableRng;
    use praxis_bqs::synthetic::random_satisfiable;
    use praxis_bqs::Shape;
    use rand_chacha::ChaCha20Rng;

    fn roundtrip<B: Backend>(shape: Shape, preset: Preset, seed: u64) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let (sys, w) = random_satisfiable(&mut rng, shape, 3);
        let pp = setup(&sys, &preset).unwrap();
        let msg = b"praxis witness encryption test message".to_vec();
        let ct = encrypt::<B, _, _>(&pp, &msg, &mut rng);
        check_shape(&pp.params, &ct).unwrap();
        let (out, info) = decrypt_with_info(&pp, &ct, &w).unwrap();
        assert_eq!(out, msg, "t = {}", info.t);
        // A non-witness is rejected.
        let mut bad = w.clone();
        for i in 1..=shape.n_vars {
            bad[i] = !bad[i];
            if !sys.is_witness(&bad) {
                assert_eq!(decrypt(&pp, &ct, &bad), Err(Error::NotWitness));
                break;
            }
            bad[i] = !bad[i];
        }
    }

    #[test]
    fn sampler_and_center() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        for (n, g) in [(10usize, 7u64), (33, 1000), (1, 1)] {
            for _ in 0..200 {
                let r = sample_r(&mut rng, n, g);
                let wt = rng.gen_range(0..=n);
                let w: Vec<bool> = (0..=n).map(|i| i == 0 || i <= wt).collect();
                let rw: i128 = r.iter().zip(&w).filter(|(_, b)| **b).map(|(x, _)| *x as i128).sum();
                let b = (n as i128 + 1) * (g as i128 + 1);
                assert!((rw - center(n, g, wt)).abs() <= b);
            }
        }
    }

    #[test]
    fn clear_roundtrip_many_shapes() {
        let shapes = [
            (Shape { n_vars: 10, n_constraints: 4, max_products: 2 }, Preset::toy()),
            (Shape { n_vars: 33, n_constraints: 6, max_products: 5 }, Preset { j: 3, j2: 2, ..Preset::toy() }),
            (Shape { n_vars: 50, n_constraints: 3, max_products: 1 }, Preset { d_r: 4, k: 2, k1: 3, k2: 2, j: 4, j2: 3, ..Preset::toy() }),
            (Shape { n_vars: 20, n_constraints: 2, max_products: 3 }, Preset { d_r: 2, k: 1, k1: 2, k2: 1, ..Preset::toy() }),
        ];
        for (i, (s, pr)) in shapes.into_iter().enumerate() {
            roundtrip::<Clear>(s, pr, i as u64);
        }
    }

    #[test]
    fn tampered_ciphertext_fails() {
        let mut rng = ChaCha20Rng::seed_from_u64(77);
        let shape = Shape { n_vars: 15, n_constraints: 4, max_products: 2 };
        let (sys, w) = random_satisfiable(&mut rng, shape, 3);
        let pp = setup(&sys, &Preset::toy()).unwrap();
        let msg = b"secret".to_vec();
        let ct = encrypt::<Bn254Backend, _, _>(&pp, &msg, &mut rng);
        assert_eq!(decrypt(&pp, &ct, &w).unwrap(), msg);
        let g = ct.f0[1];
        let tampers: Vec<Box<dyn Fn(&mut Ciphertext<Bn254Backend>)>> = vec![
            Box::new(move |c| c.f0[0] = g),
            Box::new(|c| c.seed[0] ^= 1),
            Box::new(|c| c.k_alpha = c.k_alpha + c.k_alpha),
            Box::new(|c| c.ct2.b_tie[0] = c.ct2.b_tie[1]),
            Box::new(|c| c.masked[0] ^= 1),
        ];
        for f in tampers {
            let mut bad = ct.clone();
            f(&mut bad);
            assert_ne!(decrypt(&pp, &bad, &w).ok(), Some(msg.clone()));
        }
        // A wrong length is malformed.
        let mut bad = ct.clone();
        bad.y.pop();
        assert!(matches!(decrypt(&pp, &bad, &w), Err(Error::Malformed(_))));
    }

    #[test]
    fn bn254_roundtrip() {
        roundtrip::<Bn254Backend>(Shape { n_vars: 12, n_constraints: 4, max_products: 2 }, Preset::toy(), 42);
    }

    #[test]
    fn bn254_roundtrip_fast_mode() {
        crate::ct::set_constant_time(false);
        roundtrip::<Bn254Backend>(Shape { n_vars: 30, n_constraints: 3, max_products: 3 }, Preset { j: 3, j2: 3, ..Preset::toy() }, 43);
        crate::ct::set_constant_time(true);
    }
}
