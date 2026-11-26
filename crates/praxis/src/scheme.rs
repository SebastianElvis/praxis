//! Setup, encryption, and decryption of Praxis (Appendix A, Figures 9 and 10).

use crate::backend::{fr_from_i128, gt_bytes, Backend};
use crate::error::{Error, Result};
use crate::ext::Ext;
use crate::kdf::{h_key, xor};
use crate::params::{Params, Preset};
use crate::qap::Qap;
use crate::ring::Matrix;
use crate::search::{baby_steps_for, search, SearchStats};
use crate::stream::{MemSource, ReaderSource, Sink, Source, VecSink, WriterSink};
use crate::vbridge::{self, from_v, from_v_vec, to_v, to_v_vec, zeroize_v};
use crate::weights::Grid;
use ark_bn254::Fr;
use ark_ff::{Field, One, UniformRand, Zero};
use ark_std::rand::{CryptoRng, Rng, RngCore};
use praxis_bqs::System;
use rayon::prelude::*;
use praxis_vcore::field::fr::Fr as VFr;
use praxis_vcore::scheme_alg::{self as alg, EncAlg, EncCoins, EncPub};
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
/// The draws stay here; the verified `scheme_alg::sample_r` computes `r`.
pub fn sample_r<R: Rng>(rng: &mut R, n_vars: usize, g: u64) -> Vec<u128> {
    let raw: Vec<u64> = (0..n_vars).map(|_| rng.gen_range(2..=g + 1)).collect();
    let r_star = rng.gen_range(2..=g + 1);
    alg::sample_r(&raw, r_star, n_vars, g)
}

/// The center `c_w` of the search for the sampler `D_g` (Section 5.2).
/// Computed by the verified `scheme_alg::center`.
pub fn center(n_vars: usize, g: u64, weight: usize) -> i128 {
    alg::center(n_vars, g, weight)
}

fn nonzero<R: Rng>(rng: &mut R) -> Fr {
    loop {
        let x = Fr::rand(rng);
        if !x.is_zero() {
            return x;
        }
    }
}

/// Chunk length for streamed parts (scalars and points of one chunk are alive at once).
const CHUNK: usize = 1 << 18;

/// The secret state of `Enc`: the verified scalar algebra
/// (`praxis_vcore::scheme_alg::EncAlg`) and the key scalar. It is zeroized on drop.
struct EncState<'a> {
    alg: EncAlg,
    p: &'a Params,
    grid: &'a Grid,
    alpha: Fr,
    kappa: Fr,
    /// The scalars of the small parts of `ct_2`: `s`, `b_quo`, `b_rem`, `b_tie`, `b_cross`.
    small2: [Vec<VFr>; 5],
}

impl Drop for EncState<'_> {
    fn drop(&mut self) {
        let a = &mut self.alg;
        for v in [&mut a.c.y, &mut a.c.r, &mut a.pb.a_tau, &mut a.pb.b_tau, &mut a.pb.z_m, &mut a.pb.z_o, &mut a.pb.z_p, &mut a.pi_k1, &mut a.s_leg] {
            zeroize_v(v);
        }
        for x in [
            &mut a.c.tau,
            &mut a.c.o12,
            &mut a.c.o22,
            &mut a.c.alpha,
            &mut a.c.pi,
            &mut a.c.ups,
            &mut a.c.eps,
            &mut a.pb.l_rho,
            &mut a.pb.z_tau,
            &mut a.pb.z0_tau,
            &mut a.eps_inv,
            &mut a.o22_inv,
            &mut a.o_ratio,
        ] {
            x.l.zeroize();
        }
        for v in [&mut a.c.s_x, &mut a.c.zeta, &mut a.c.eta, &mut a.zeta_inv] {
            zeroize_v(v);
        }
        self.alpha.zeroize();
        self.kappa.zeroize();
        for v in self.small2.iter_mut() {
            zeroize_v(v);
        }
    }
}

impl EncState<'_> {
    /// The row of leg `leg` of the right factors: `Omega^{-1} H^leg` as
    /// `(h0, h1)` for all `j` (Lines 7 and 8, verified `EncAlg::h_elem`).
    fn h_row(&self, leg: usize) -> (Vec<Fr>, Vec<Fr>) {
        let hc = self.alg.h_ctx(leg);
        (0..self.p.n_vars() + 1)
            .into_par_iter()
            .map(|j| {
                let (a, b) = self.alg.h_elem(&hc, j);
                (from_v(&a), from_v(&b))
            })
            .unzip()
    }
}

/// Multiply the scalars by the `G_1` generator and send the points.
fn emit_g1<B: Backend>(sink: &mut dyn Sink<B>, mut v: Vec<Fr>) -> Result<()> {
    let pts = B::g1_gen_muls(&v);
    v.zeroize();
    sink.g1_chunk(&pts)
}

fn emit_g2<B: Backend>(sink: &mut dyn Sink<B>, mut v: Vec<Fr>, mult: Option<Fr>) -> Result<()> {
    if let Some(a) = mult {
        v.par_iter_mut().for_each(|x| *x *= a);
    }
    let pts = B::g2_gen_muls(&v);
    v.zeroize();
    sink.g2_chunk(&pts)
}

/// Send the powers (from the verified `EncAlg::p_quo` or `p_rem`), in chunks.
fn emit_powers<B: Backend>(sink: &mut dyn Sink<B>, mut v: Vec<VFr>) -> Result<()> {
    sink.g1_begin(v.len())?;
    for c in v.chunks(CHUNK) {
        emit_g1(sink, from_v_vec(c))?;
    }
    zeroize_v(&mut v);
    Ok(())
}

/// Send `ct_2` (with `mult = None`) or `ct_2^alpha` (with `mult = Some(alpha)`).
fn emit_ct2<B: Backend>(st: &EncState, sink: &mut dyn Sink<B>, mult: Option<Fr>) -> Result<()> {
    let n1 = st.p.n_vars() + 1;
    for coord in 0..2 {
        sink.g2_begin(st.grid.n_legs() * n1)?;
        for leg in 0..st.grid.n_legs() {
            let (mut h0, mut h1) = st.h_row(leg);
            let row = if coord == 0 { std::mem::take(&mut h0) } else { std::mem::take(&mut h1) };
            h0.zeroize();
            h1.zeroize();
            emit_g2(sink, row, mult)?;
        }
    }
    for v in &st.small2 {
        sink.g2_begin(v.len())?;
        emit_g2(sink, from_v_vec(v), mult)?;
    }
    Ok(())
}

/// `Enc(pp, m)` (Figure 9). The message may have any length; `H_key`
/// stretches the key to it.
pub fn encrypt<B: Backend, S: System + ?Sized, R: RngCore + CryptoRng>(
    pp: &PublicParams<S>,
    m: &[u8],
    rng: &mut R,
) -> Ciphertext<B> {
    let mut sink = VecSink::<B>::default();
    encrypt_into(pp, m, rng, &mut sink).expect("memory sink does not fail");
    sink.finish()
}

/// `Enc` that writes the ciphertext to `w` as it computes it. The bytes
/// equal [`crate::io::to_bytes`] of the same ciphertext.
pub fn encrypt_to_writer<B: Backend, S: System + ?Sized, R: RngCore + CryptoRng, W: std::io::Write>(
    pp: &PublicParams<S>,
    m: &[u8],
    rng: &mut R,
    w: W,
) -> Result<W> {
    let mut sink = WriterSink::new(w)?;
    encrypt_into::<B, _, _>(pp, m, rng, &mut sink)?;
    sink.into_inner()
}

/// `Enc` into any [`Sink`]. The scalars come from the verified
/// `praxis_vcore::scheme_alg`. The draws, the group multiplications, and the
/// parallel loops stay here.
pub fn encrypt_into<B: Backend, S: System + ?Sized, R: RngCore + CryptoRng>(
    pp: &PublicParams<S>,
    m: &[u8],
    rng: &mut R,
    sink: &mut dyn Sink<B>,
) -> Result<()> {
    let p = &pp.params;
    let (n_vars, n1) = (p.n_vars(), p.n_vars() + 1);
    let grid = &pp.grid;
    let q = &pp.qap;
    let prm = vbridge::prm(p);

    let mut tr = Tracer::new();
    // Line 1: seed and forms.
    let mut seed = vec![0u8; p.seed_bytes];
    rng.fill_bytes(&mut seed);
    let mat = Matrix::from_seed(&seed, p);
    tr.lap("enc: matrix from seed");

    // Lines 2 to 4: coins.
    let r_int = sample_r(rng, n_vars, p.g);
    let mut r: Vec<Fr> = r_int.iter().map(|x| Fr::from(*x)).collect();
    let mut y: Vec<Fr> = (0..n1).map(|_| Fr::rand(rng)).collect();
    let mut tau = loop {
        let t = Fr::rand(rng);
        if !q.z_p(t).is_zero() {
            break t;
        }
    };
    let mut o12 = Fr::rand(rng);
    let mut o22 = nonzero(rng);
    let alpha = nonzero(rng);
    let mut pi = nonzero(rng);
    let mut s_x = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let mut ups = nonzero(rng);
    let mut zeta = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let mut eta = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let omega = p.omega;
    let excluded: Vec<Fr> = (0..p.k1).map(|k1| -omega.pow([2 * k1 as u64]).inverse().unwrap()).collect();
    let mut eps = loop {
        let e = nonzero(rng);
        if !excluded.contains(&e) {
            break e;
        }
    };
    let vc = EncCoins {
        y: to_v_vec(&y),
        r: to_v_vec(&r),
        tau: to_v(&tau),
        o12: to_v(&o12),
        o22: to_v(&o22),
        alpha: to_v(&alpha),
        pi: to_v(&pi),
        s_x: s_x.map(|x| to_v(&x)),
        ups: to_v(&ups),
        zeta: zeta.map(|x| to_v(&x)),
        eta: eta.map(|x| to_v(&x)),
        eps: to_v(&eps),
    };
    y.zeroize();
    r.zeroize();
    for x in [&mut o12, &mut o22, &mut pi, &mut ups, &mut eps] {
        x.zeroize();
    }
    for v in [&mut s_x, &mut zeta, &mut eta] {
        v.zeroize();
    }

    // Line 6: the substituted forms at -ups/omega, -ups, -omega ups.
    let (x_m, x_o, x_p) = alg::subst_points(&prm, &vc.ups);
    let mut z_m = mat.forms_subst(from_v(&x_m), n_vars);
    let mut z_o = mat.forms_subst(from_v(&x_o), n_vars);
    let mut z_p = mat.forms_subst(from_v(&x_p), n_vars);
    tr.lap("enc: coins and forms z[x]");

    // Line 8: A_i(tau), B_i(tau).
    let (mut a_tau, mut b_tau) = q.ab_at(pp.sys, tau);
    tr.lap("enc: A_i(tau), B_i(tau)");

    // Line 5 and the small parts of ct_2 (verified `EncAlg`).
    let pb = EncPub {
        a_tau: to_v_vec(&a_tau),
        b_tau: to_v_vec(&b_tau),
        z_m: to_v_vec(&z_m),
        z_o: to_v_vec(&z_o),
        z_p: to_v_vec(&z_p),
        l_rho: to_v(&q.l_rho(tau)),
        z_tau: to_v(&q.z(tau)),
        z0_tau: to_v(&q.z0(tau)),
        rho: to_v(&q.rho),
    };
    for v in [&mut a_tau, &mut b_tau, &mut z_m, &mut z_o, &mut z_p] {
        v.zeroize();
    }
    tau.zeroize();
    let alg = EncAlg::new(prm, vc, pb);
    let kappa = from_v(&alg.kappa());
    let small2 = [alg.s_leg.clone(), alg.b_quo(), alg.b_rem(), alg.b_tie(), alg.b_cross()];
    let st = EncState { alg, p, grid, alpha, kappa, small2 };
    tr.lap("enc: other scalars");

    // Line 9: compute and send each part. ct_1 first.
    sink.seed(&seed)?;
    // Left factors: (F1, F2) Omega = (F1, F1 O12 + F2 O22) with F = pi_k1 (y_i, A_i(tau)).
    for coord in 0..2 {
        sink.g1_begin(p.k1 * n1)?;
        for k1 in 0..p.k1 {
            let row: Vec<Fr> = (0..n1).into_par_iter().map(|i| from_v(&st.alg.left_elem(coord, k1, i))).collect();
            emit_g1(sink, row)?;
        }
    }
    emit_powers(sink, st.alg.p_quo())?;
    emit_powers(sink, st.alg.p_rem())?;
    sink.g1_begin(n1)?;
    let mut yc = st.alg.y_col();
    emit_g1(sink, from_v_vec(&yc))?;
    zeroize_v(&mut yc);
    tr.lap("enc: G1 multiplications");
    emit_ct2(&st, sink, None)?;
    emit_ct2(&st, sink, Some(st.alpha))?;
    tr.lap("enc: G2 multiplications");

    // Line 10: the key element and the masked message.
    sink.gt(&B::gt_gen_mul(st.alpha * st.kappa))?;
    let mut key = h_key(&gt_bytes::<B>(&B::gt_gen_mul(st.kappa)), m.len());
    sink.masked(&xor(m, &key))?;
    key.zeroize();
    Ok(())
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

/// What `Comb` needs from `ct_2` (or `ct_2^alpha`) and the witness.
struct Ct2Sums<B: Backend> {
    /// `H_w^leg`, two coordinates.
    h_w: Vec<(B::G2, B::G2)>,
    s: Vec<B::G2>,
    b_quo: Vec<B::G2>,
    b_rem: Vec<B::G2>,
    /// The tie bases, then the cross bases.
    b_canc: Vec<B::G2>,
}

/// `Comb(ct_2)` (Figure 10): returns `(Lambda, Psi)`.
fn comb<B: Backend>(p: &Params, sums: &Sums<B>, ct2: &Ct2Sums<B>, xi: &[Fr], b_w_scalars: &[Fr]) -> (B::Gt, B::Gt) {
    let n_cells = xi.len();
    let mut g1s: Vec<B::G1> = Vec::new();
    let mut g2s: Vec<B::G2> = Vec::new();
    // sum_leg e(F_w^leg, H_w^leg).
    for (f, h) in sums.f_leg.iter().zip(&ct2.h_w) {
        g1s.push(f.0);
        g2s.push(h.0);
        g1s.push(f.1);
        g2s.push(h.1);
    }
    // Quotient and remainder terms, with negated G2 sides.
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
    let neg: Vec<Fr> = b_w_scalars.iter().map(|x| -*x).collect();
    g1s.push(sums.y_w);
    g2s.push(B::g2_msm(&ct2.b_canc, &neg));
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
    check_shape(&pp.params, ct)?;
    decrypt_from(pp, &mut MemSource::new(ct), w)
}

/// `Dec` that reads the ciphertext from `r` once, in order. It holds one
/// row of points at a time, not the whole ciphertext.
pub fn decrypt_from_reader<B: Backend, S: System + ?Sized, Rd: std::io::Read>(
    pp: &PublicParams<S>,
    r: Rd,
    w: &[bool],
) -> Result<(Vec<u8>, DecInfo)> {
    decrypt_from_source::<B, S, Rd>(pp, ReaderSource::new(r)?, w)
}

/// [`decrypt_from_reader`] with a configured [`ReaderSource`].
pub fn decrypt_from_source<B: Backend, S: System + ?Sized, Rd: std::io::Read>(
    pp: &PublicParams<S>,
    mut src: ReaderSource<Rd>,
    w: &[bool],
) -> Result<(Vec<u8>, DecInfo)> {
    let out = decrypt_from::<B, S>(pp, &mut src, w)?;
    src.finish()?;
    Ok(out)
}

/// Read the parts of one `ct_2` into the sums that `Comb` needs.
fn read_ct2<B: Backend>(p: &Params, src: &mut dyn Source<B>, w: &[bool]) -> Result<Ct2Sums<B>> {
    let n1 = p.n_vars() + 1;
    let legs = p.n_legs();
    let mut h_w = vec![(B::g2_select_sum(&[], &[]), B::g2_select_sum(&[], &[])); legs];
    for coord in 0..2 {
        src.g2_vec(legs * n1, n1, &mut |off, row| {
            let s = B::g2_select_sum(row, w);
            if coord == 0 {
                h_w[off / n1].0 = s;
            } else {
                h_w[off / n1].1 = s;
            }
        })?;
    }
    let mut all = |len: usize| -> Result<Vec<B::G2>> {
        let mut v = Vec::with_capacity(len);
        src.g2_vec(len, len.max(1), &mut |_, c| v.extend_from_slice(c))?;
        Ok(v)
    };
    let s = all(legs)?;
    let b_quo = all(p.n_cells() * p.j)?;
    let b_rem = all(p.n_cells() * p.j2)?;
    let mut b_canc = all(3 * (p.n - 1))?;
    b_canc.extend(all(5 * (2 * p.n - 1))?);
    Ok(Ct2Sums { h_w, s, b_quo, b_rem, b_canc })
}

/// `Dec` from any [`Source`].
pub fn decrypt_from<B: Backend, S: System + ?Sized>(
    pp: &PublicParams<S>,
    src: &mut dyn Source<B>,
    w: &[bool],
) -> Result<(Vec<u8>, DecInfo)> {
    let p = &pp.params;
    let n1 = p.n_vars() + 1;
    if w.len() != n1 || !w[0] {
        return Err(Error::NotWitness);
    }
    let mut tr = Tracer::new();
    if !pp.sys.is_witness(w) {
        return Err(Error::NotWitness);
    }
    tr.lap("dec: witness check");
    // Line 1: forms and weights.
    let seed = src.seed()?;
    if seed.len() != p.seed_bytes {
        return Err(Error::Malformed("seed".into()));
    }
    let mat = Matrix::from_seed(&seed, p);
    let z = to_v_vec(&mat.forms_eval_bool(w));
    // Verified: U, V, xi, the cancellation polynomials, and the scalar vectors.
    let (u, v) = alg::weights(&z, p.n, &to_v(&p.c0), &to_v(&p.omega));
    let vgrid = pp.grid.v();
    let vxi = alg::xi(&vgrid, &u, &v);
    let xi = from_v_vec(&vxi);
    // Line 2.
    if xi[0].is_zero() {
        return Err(Error::DecryptFailed);
    }
    tr.lap("dec: forms and weights");
    // Lines 3 and 4.
    let wp = pp.qap.witness_polys(pp.sys, w)?;
    let canc = alg::cancellation(&vbridge::prm(p), &vxi, &z).ok_or(Error::NotWitness)?;
    let b_w_scalars = from_v_vec(&alg::b_w_scalars(&canc));
    tr.lap("dec: quotients, cancellation");
    // Line 5: one row of left factors at a time.
    let zero1 = B::g1_select_sum(&[], &[]);
    let mut f_k1 = vec![(zero1, zero1); p.k1];
    for coord in 0..2 {
        src.g1_vec(p.k1 * n1, n1, &mut |off, row| {
            let s = B::g1_select_sum(row, w);
            if coord == 0 {
                f_k1[off / n1].0 = s;
            } else {
                f_k1[off / n1].1 = s;
            }
        })?;
    }
    let f_leg: Vec<(B::G1, B::G1)> = (0..pp.grid.n_legs())
        .into_par_iter()
        .map(|leg| {
            let sc = from_v_vec(&alg::f_leg_scalars(&vgrid, &vxi, leg));
            let a: Vec<B::G1> = f_k1.iter().map(|x| x.0).collect();
            let b: Vec<B::G1> = f_k1.iter().map(|x| x.1).collect();
            (B::g1_msm(&a, &sc), B::g1_msm(&b, &sc))
        })
        .collect();
    // Line 6: the chunks of the quotients pair with the powers, one block at a time.
    let (vh_key, vh_oth, vr_w) = (to_v_vec(&wp.h_key), to_v_vec(&wp.h_oth), to_v_vec(&wp.r_w));
    let add1 = |acc: &mut B::G1, x: B::G1| *acc = B::g1_msm(&[*acc, x], &[Fr::one(), Fr::one()]);
    let mut p_key = vec![zero1; p.j];
    let mut p_oth = vec![zero1; p.j];
    src.g1_vec(p.delta, CHUNK, &mut |off, pts| {
        for j in 0..p.j {
            let base = j * p.delta + off;
            let hk = from_v_vec(&alg::chunk(&vh_key, base, pts.len()));
            let ho = from_v_vec(&alg::chunk(&vh_oth, base, pts.len()));
            add1(&mut p_key[j], B::g1_msm(pts, &hk));
            add1(&mut p_oth[j], B::g1_msm(pts, &ho));
        }
    })?;
    // The remainder powers skip the multiples of nu: index i holds k = i + 1 + i / (nu - 1)
    // (verified `scheme_alg::rem_chunk`, `lemma_rem_k`, `lemma_rem_index`).
    let n_rem = p.delta2 - p.delta2.div_ceil(p.nu);
    let mut p_rem = vec![zero1; p.j2];
    src.g1_vec(n_rem, CHUNK, &mut |off, pts| {
        for j in 0..p.j2 {
            let sc = from_v_vec(&alg::rem_chunk(&vr_w, j, p.delta2, p.nu, off, pts.len()));
            add1(&mut p_rem[j], B::g1_msm(pts, &sc));
        }
    })?;
    let mut y_w = zero1;
    src.g1_vec(n1, n1, &mut |_, pts| y_w = B::g1_select_sum(pts, w))?;
    tr.lap("dec: G1 sums and MSMs");
    let sums = Sums::<B> { f_leg, p_key, p_oth, p_rem, y_w };
    // Line 7.
    let c2 = read_ct2(p, src, w)?;
    let c2a = read_ct2(p, src, w)?;
    let k_alpha = src.gt()?;
    let masked = src.masked()?;
    let (lambda, psi) = comb(p, &sums, &c2, &xi, &b_w_scalars);
    let (lambda_a, psi_a) = comb(p, &sums, &c2a, &xi, &b_w_scalars);
    tr.lap("dec: ct2 sums and Comb");
    // Line 8.
    let weight = w[1..].iter().filter(|b| **b).count();
    let c_w = center(p.n_vars(), p.g, weight);
    let lp = B::gt_sub(&B::gt_sub(&lambda_a, &B::gt_mul(&k_alpha, xi[0])), &B::gt_mul(&psi_a, fr_from_i128(c_w)));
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
    let key = h_key(&gt_bytes::<B>(&k), masked.len());
    Ok((xor(&masked, &key), DecInfo { t, search: stats }))
}

/// The largest `|t|` that `Dec` searches: `min(B, ceil(10 g sqrt(N + 4)))`,
/// computed exactly by the verified `praxis_vcore::cap::search_cap`.
///
/// `t = r(w) - c_w` is a sum of independent bounded terms whose ranges have
/// squares summing to at most `g^2 (N + 4) / 4`. By Hoeffding's inequality,
/// `Pr[|t| > 10 g sqrt(N+4)] <= 2 exp(-800)`. The cap keeps `Dec` finite on
/// malformed ciphertexts (Section 5.2: a capped search adds this to the error).
/// `Params::new` rejects parameters where the product overflows.
pub fn search_cap(p: &Params) -> u128 {
    praxis_vcore::cap::search_cap(p.g, p.n_vars() as u64, p.search_bound()).expect("Params::new checks the cap fits")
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
