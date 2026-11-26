//! The coins of `Enc` and every scalar that `Enc` multiplies a generator by.
//! Lean: Praxis/Enc.lean, Praxis/Published.lean (`G1Idx`, `G2Idx`, `Sector`, `CrossIdx`).
//! Paper: Figure 9. Rust: scheme.rs (`encrypt_into`, `EncState::h_row`).
//!
//! The ciphertext is modelled by its exponents, as Lean's `expGroups`
//! (Praxis/Setting.lean): `[x]_1`, `[x]_2`, `[x]_T` are the scalars `x`.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::prelude::*;

verus! {

/// The coins of `Enc`, with the paper's names.
/// Lean: `Praxis.Coins = Vec × SearchSample × (ScalarCoin → Fq)` (Praxis/Enc.lean).
/// Paper: Figure 9, Lines 2 to 4. Rust: `scheme::Coins`.
/// Name map (paper, Lean `ScalarCoin`, Rust field):
/// - `y`: `c.1`, `y`. `r`: `rField c.2.1`, `r` (integers; see `sampler.rs`).
/// - `tau`: `tau`, `tau`. `om12`, `om22`: `Om12`, `Om22`, `o12`, `o22`.
/// - `alpha`: `alpha`, `alpha`. `pi`: `pi`, `pi`.
/// - `s_x[0..3]` (`s_E, s_O, s_V`): `bE, bO, bV`, `s_x`.
/// - `ups` (`υ`): `u`, `ups`.
/// - `zeta[0..3]` (`ζ, ζ', ζ''`): `zeta, zeta', zeta4`, `zeta`.
/// - `eta[0..3]` (`η1, η2, η3`): `c1, c2, c3`, `eta`.
/// - `eps` (`ε`): `eps`, `eps`.
pub struct SpecCoins {
    pub y: Seq<int>,
    pub r: Seq<int>,
    pub tau: int,
    pub om12: int,
    pub om22: int,
    pub alpha: int,
    pub pi: int,
    pub s_x: Seq<int>,
    pub ups: int,
    pub zeta: Seq<int>,
    pub eta: Seq<int>,
    pub eps: int,
}

/// The coins are in range: `tau` is no point, the unit coins are nonzero,
/// `eps` avoids `0` and `-omega^(-2 k1)`.
/// Lean: `Praxis.ValidCoins` (Praxis/Enc.lean). Paper: Figure 9, Lines 2 to 4.
/// Rust: the loops for `tau` (`z_p(t) != 0`), `nonzero`, and `eps` in `encrypt_into`.
pub open spec fn valid_coins(p: SpecParams, dm: SpecQap, c: SpecCoins) -> bool {
    &&& c.y.len() == p.n_vars + 1 && c.r.len() == p.n_vars + 1
    &&& c.s_x.len() == 3 && c.zeta.len() == 3 && c.eta.len() == 3
    &&& forall|k: int| 0 <= k < d_pts(p) ==> c.tau % Q() != #[trigger] point_seq(p, dm.pts)[k] % Q()
    &&& c.om22 % Q() != 0 && c.alpha % Q() != 0 && c.pi % Q() != 0 && c.ups % Q() != 0
    &&& forall|a: int| 0 <= a < 3 ==> #[trigger] c.s_x[a] % Q() != 0 && c.zeta[a] % Q() != 0 && c.eta[a] % Q() != 0
    &&& c.eps % Q() != 0
    &&& forall|k1: int| 0 <= k1 < p.k1 ==> c.eps % Q() != #[trigger] fneg(finv(fpow(p.omega, (2 * k1) as nat)))
}

/// `r` reduced mod q. Lean: `Praxis.rField` (Praxis/Search.lean).
/// Rust: `r_int.iter().map(Fr::from)`.
pub open spec fn r_field(c: SpecCoins) -> Seq<int> {
    Seq::new(c.r.len(), |i: int| c.r[i] % Q())
}

/// `omega^(2 k1)`. Lean: `Praxis.thetaAt` (Praxis/Enc.lean). Paper: `omega^(2k1)`.
pub open spec fn theta_at(p: SpecParams, k1: int) -> int {
    fpow(p.omega, (2 * k1) as nat)
}

/// `pi_k1 = pi ups^(2 k1) (1 + eps omega^(2 k1))`.
/// Lean: `Praxis.piAt` (Praxis/Enc.lean). Paper: Figure 9, Line 5.
/// Rust: `pi_k1` in `encrypt_into`.
pub open spec fn pi_at(p: SpecParams, c: SpecCoins, k1: int) -> int {
    fmul(fmul(c.pi, fpow(c.ups, (2 * k1) as nat)), fadd(1, fmul(c.eps, theta_at(p, k1))))
}

/// `s_X` of a kind. Lean: `Praxis.bOf` (Praxis/Enc.lean). Rust: `s_x[kind]`.
pub open spec fn b_of(c: SpecCoins, kind: int) -> int {
    c.s_x[kind]
}

/// `s_X ups^(base(X) + 2 K1 k2)`. Lean: `Praxis.legScaleAt` (Praxis/Enc.lean).
pub open spec fn leg_scale_at(p: SpecParams, c: SpecCoins, kind: int, k2: int) -> int {
    fmul(b_of(c, kind), fpow(c.ups, (kind_base(kind) + 2 * p.k1 * k2) as nat))
}

/// `s_leg = s_X ups^k_leg`. Lean: `Praxis.legScale` (Praxis/Enc.lean).
/// Paper: Figure 9, Line 5. Rust: `s_leg` in `encrypt_into`.
pub open spec fn leg_scale(p: SpecParams, c: SpecCoins, l: LLeg) -> int {
    leg_scale_at(p, c, l.kind, l.k2)
}

/// `gamma_c = pi_k1 s_leg`. Lean: `Praxis.gamma` (Praxis/Enc.lean).
/// Paper: Figure 9, Line 5. Rust: `gamma` in `encrypt_into`.
pub open spec fn gamma(p: SpecParams, c: SpecCoins, cl: LCell) -> int {
    fmul(pi_at(p, c, cl.k1), leg_scale(p, c, cl.leg))
}

/// `gamma_c_key`. Lean: `Praxis.gammaKey` (Praxis/Enc.lean). Rust: `gamma(0)`.
pub open spec fn gamma_key(p: SpecParams, c: SpecCoins) -> int {
    fmul(pi_at(p, c, 0), leg_scale_at(p, c, KIND_E(), 0))
}

/// The tie mask `theta_leg` (a vector over `j`):
/// E, O: `ups^k (eta1 z[-ups] + eta2 z[-omega ups]) - eps^(-1) (-omega ups)^k (eta2 z[-ups/omega] + eta3 z[-ups])`;
/// V: `ups^k (eta3 z[-omega ups] - eta1 z[-ups/omega])`, with `k = k_leg`.
/// Lean: `Praxis.legMask` (Praxis/Enc.lean; `-ups/omega` as `omega^(m-1) ups`).
/// Paper: `theta_leg`, Figure 9, Line 7. Rust: `theta` in `EncState::h_row`.
pub open spec fn leg_mask(p: SpecParams, v: Forms, c: SpecCoins, l: LLeg) -> Seq<int> {
    let u = c.ups;
    let bneg = fneg(p.omega);
    let x = leg_exp(p, l) as nat;
    let lm = lam(p, v, fmul(fpow(p.omega, (m(p) - 1) as nat), u));
    let lo = lam(p, v, fneg(u));
    let lp = lam(p, v, fmul(bneg, u));
    if l.kind == KIND_V() {
        vscale(fpow(u, x), vsub(vscale(c.eta[2], lp), vscale(c.eta[0], lm)))
    } else {
        vsub(
            vscale(fpow(u, x), vadd(vscale(c.eta[0], lo), vscale(c.eta[1], lp))),
            vscale(fmul(finv(c.eps), fpow(fmul(bneg, u), x)), vadd(vscale(c.eta[1], lm), vscale(c.eta[2], lo))),
        )
    }
}

/// `A_j(tau)`. Lean: `(pp.qap.A j).eval tau`. Rust: `a_tau[j]` from `Qap::ab_at`.
pub open spec fn a_tau(dm: SpecQap, c: SpecCoins, j: int) -> int {
    peval((dm.a)(j), c.tau)
}

/// `B_j(tau)`. Lean: `(pp.qap.B j).eval tau`. Rust: `b_tau[j]`.
pub open spec fn b_tau(dm: SpecQap, c: SpecCoins, j: int) -> int {
    peval((dm.b)(j), c.tau)
}

/// First coordinate of `H^leg_j`: `s_leg (r_j + A_j(tau)) + theta_leg,j`.
/// Lean: `Praxis.H1` (Praxis/Enc.lean). Paper: Figure 9, Line 8.
/// Rust: `a` in `EncState::h_row`.
pub open spec fn h1(p: SpecParams, dm: SpecQap, v: Forms, c: SpecCoins, l: LLeg, j: int) -> int {
    fadd(fmul(leg_scale(p, c, l), fadd(r_field(c)[j], a_tau(dm, c, j))), coef(leg_mask(p, v, c, l), j))
}

/// Second coordinate of `H^leg_j`: `s_leg (B_j(tau) - y_j)`.
/// Lean: `Praxis.H2` (Praxis/Enc.lean). Paper: Figure 9, Line 8.
/// Rust: `b` in `EncState::h_row`.
pub open spec fn h2(p: SpecParams, dm: SpecQap, c: SpecCoins, l: LLeg, j: int) -> int {
    fmul(leg_scale(p, c, l), fsub(b_tau(dm, c, j), c.y[j]))
}

/// `kappa = gamma_c_key L_rho(tau)`. Lean: `Praxis.kappa` (Praxis/Enc.lean).
/// Paper: Figure 9, Line 5. Rust: `c.kappa` in `encrypt_into`.
pub open spec fn kappa(p: SpecParams, dm: SpecQap, c: SpecCoins) -> int {
    fmul(gamma_key(p, c), peval(dm.lrho, c.tau))
}

/// The scale of a sector: 1 for `ct_2`, `alpha` for `ct_2^alpha`.
/// Lean: `Praxis.sectorScale` (Praxis/Enc.lean). Paper: `ct_2^alpha = alpha ct_2`.
/// Rust: `mult` in `emit_ct2`.
pub open spec fn sector_scale(c: SpecCoins, alpha_sector: bool) -> int {
    if alpha_sector { c.alpha % Q() } else { 1 }
}

/// The cross scalar `eta_a eps^iota` by Lean's `CrossIdx` order
/// (0 `c1eps`, 1 `c2eps`, 2 `c3eps`, 3 `c2div`, 4 `c3div`).
/// Lean: `Praxis.crossVal` (Praxis/Enc.lean). Paper: `eta_a eps^iota` (Figure 9).
/// Rust: `c.eta[a] * e` in the `b_cross` loop (Rust `CROSS` order).
pub open spec fn cross_val(c: SpecCoins, g: int) -> int {
    if g == 0 { fmul(c.eta[0], c.eps) }
    else if g == 1 { fmul(c.eta[1], c.eps) }
    else if g == 2 { fmul(c.eta[2], c.eps) }
    else if g == 3 { fdiv(c.eta[1], c.eps) }
    else { fdiv(c.eta[2], c.eps) }
}

/// `eta_s` for tie `s` in `{1, 2, 3}`. Lean: `Praxis.cTie` (Praxis/Enc.lean).
pub open spec fn c_tie(c: SpecCoins, s: int) -> int {
    c.eta[s - 1]
}

/// `P(ups) = ups^n - c0`. Lean: `Praxis.kummerAtU` (Praxis/Enc.lean).
/// Paper: `P(υ)` (Figure 9). Rust: `p_ups`.
pub open spec fn kummer_at_u(p: SpecParams, c: SpecCoins) -> int {
    fsub(fpow(c.ups, p.n), p.c0)
}

/// An element of `ct_1`. Lean: `Praxis.G1Idx` (Praxis/Published.lean).
/// `TotL1`, `TotL2` are Lean-only (sums over `i`; not in the paper or Rust).
pub enum G1Idx {
    L1(int, int),
    L2(int, int),
    TotL1(int),
    TotL2(int),
    QP(int),
    RP(int),
    GY(int),
}

/// The exponent of each element of `ct_1`:
/// `F^k1_i = pi_k1 (y_i, A_i(tau)) Omega`, `P^quo_s = zeta tau^s`,
/// `P^rem_s = zeta' tau^s`, `Y_i = zeta'' y_i`.
/// Lean: `Praxis.g1Exp` (Praxis/Enc.lean). Paper: Figure 9, table `ct_1`.
/// Rust: `f0`, `f1`, `p_quo`, `p_rem`, `y` in `encrypt_into`.
pub open spec fn g1_exp(p: SpecParams, dm: SpecQap, c: SpecCoins, idx: G1Idx) -> int {
    match idx {
        G1Idx::L1(k1, i) => fmul(pi_at(p, c, k1), c.y[i]),
        G1Idx::L2(k1, i) => fmul(pi_at(p, c, k1), fadd(fmul(c.om12, c.y[i]), fmul(c.om22, a_tau(dm, c, i)))),
        G1Idx::TotL1(k1) => fsum(p.n_vars + 1, |i: int| fmul(pi_at(p, c, k1), c.y[i])),
        G1Idx::TotL2(k1) => fsum(p.n_vars + 1, |i: int| fmul(pi_at(p, c, k1), fadd(fmul(c.om12, c.y[i]), fmul(c.om22, a_tau(dm, c, i))))),
        G1Idx::QP(s) => fmul(c.zeta[0], fpow(c.tau, s as nat)),
        G1Idx::RP(s) => fmul(c.zeta[1], fpow(c.tau, s as nat)),
        G1Idx::GY(i) => fmul(c.zeta[2], c.y[i]),
    }
}

/// First coordinate of `Omega^(-1) H^leg_j`: `H1 - (O12/O22) H2`.
/// Lean: `Praxis.r1Exp` (Praxis/Enc.lean). Rust: `h0` (`a - o_ratio b`).
pub open spec fn r1_exp(p: SpecParams, dm: SpecQap, v: Forms, c: SpecCoins, l: LLeg, j: int) -> int {
    fsub(h1(p, dm, v, c, l, j), fmul(fdiv(c.om12, c.om22), h2(p, dm, c, l, j)))
}

/// Second coordinate of `Omega^(-1) H^leg_j`: `H2 / O22`.
/// Lean: `Praxis.r2Exp` (Praxis/Enc.lean). Rust: `h1` (`b o22_inv`).
pub open spec fn r2_exp(p: SpecParams, dm: SpecQap, c: SpecCoins, l: LLeg, j: int) -> int {
    fdiv(h2(p, dm, c, l, j), c.om22)
}

/// An element of `ct_2` (`false`) or `ct_2^alpha` (`true`).
/// Lean: `Praxis.G2Idx` (Praxis/Published.lean); the `bool` is `Sector`.
/// `TotR1`, `TotR2` are Lean-only. `GB` takes Lean's `CrossIdx` order;
/// `GM` takes the tie `s` in `{1, 2, 3}`.
pub enum G2Idx {
    ZeroCoordinate(bool, LLeg, int),
    R2(bool, LLeg, int),
    TotR1(bool, LLeg),
    TotR2(bool, LLeg),
    QB(bool, LCell, int),
    RB(bool, LCell, int),
    SC(bool, LLeg),
    GB(bool, int, int),
    GM(bool, int, int),
}

/// The exponent of each element of `ct_2` and `ct_2^alpha`:
/// `H^leg_j = Omega^(-1) H^leg_j`, `S^leg = s_leg`,
/// `B^quo_{c,j} = gamma_c Z_c(tau) tau^(j Delta) / zeta`,
/// `B^rem_{c,j} = gamma_c Z0(tau) tau^(j Delta') / zeta'`,
/// `B^0_{a,e} = pi eta_a P(ups) ups^e / zeta''`, `B^iota_{a,e} = pi eta_a eps^iota ups^e / zeta''`,
/// each times `alpha` in `ct_2^alpha`.
/// Lean: `Praxis.g2Exp` (Praxis/Enc.lean). Paper: Figure 9, table `ct_2`.
/// Rust: `h0`, `h1`, `s`, `b_quo`, `b_rem`, `b_tie`, `b_cross` of `Ct2`.
pub open spec fn g2_exp(p: SpecParams, dm: SpecQap, v: Forms, c: SpecCoins, idx: G2Idx) -> int {
    match idx {
        G2Idx::ZeroCoordinate(sg, l, j) => fmul(sector_scale(c, sg), r1_exp(p, dm, v, c, l, j)),
        G2Idx::R2(sg, l, j) => fmul(sector_scale(c, sg), r2_exp(p, dm, c, l, j)),
        G2Idx::TotR1(sg, l) => fmul(sector_scale(c, sg), fsum(p.n_vars + 1, |j: int| r1_exp(p, dm, v, c, l, j))),
        G2Idx::TotR2(sg, l) => fmul(sector_scale(c, sg), fsum(p.n_vars + 1, |j: int| r2_exp(p, dm, c, l, j))),
        G2Idx::QB(sg, cl, j) => fmul(sector_scale(c, sg), fdiv(
            fmul(fmul(gamma(p, c, cl), peval(z_cell(dm, cl), c.tau)), fpow(c.tau, (p.delta * j) as nat)), c.zeta[0])),
        G2Idx::RB(sg, cl, j) => fmul(sector_scale(c, sg), fdiv(
            fmul(fmul(gamma(p, c, cl), peval(dm.z0, c.tau)), fpow(c.tau, (p.delta2 * j) as nat)), c.zeta[1])),
        G2Idx::SC(sg, l) => fmul(sector_scale(c, sg), leg_scale(p, c, l)),
        G2Idx::GB(sg, g, e) => fmul(sector_scale(c, sg), fdiv(
            fmul(fmul(c.pi, cross_val(c, g)), fpow(c.ups, e as nat)), c.zeta[2])),
        G2Idx::GM(sg, s, e) => fmul(sector_scale(c, sg), fdiv(
            fmul(fmul(fmul(c.pi, c_tie(c, s)), kummer_at_u(p, c)), fpow(c.ups, e as nat)), c.zeta[2])),
    }
}

/// The exponent of `K^alpha = [alpha kappa]_T`.
/// Lean: `Praxis.gtExp` (Praxis/Enc.lean). Paper: Figure 9, Line 10.
/// Rust: `B::gt_gen_mul(c.alpha * c.kappa)`.
pub open spec fn gt_exp(p: SpecParams, dm: SpecQap, c: SpecCoins) -> int {
    fmul(c.alpha, kappa(p, dm, c))
}

// ---- Rust names, by Rust ids ----

/// Rust: `pi_k1[k1]`.
pub open spec fn rust_pi_k1(p: SpecParams, c: SpecCoins, k1: int) -> int {
    fmul(fmul(c.pi, fpow(c.ups, (2 * k1) as nat)), fadd(1, fmul(c.eps, fpow(p.omega, (2 * k1) as nat))))
}

/// Rust: `s_leg[leg]` (`s_x[kind(leg)] ups^k_leg(leg)`).
pub open spec fn rust_s_leg(p: SpecParams, c: SpecCoins, leg: int) -> int {
    fmul(c.s_x[rust_kind(p, leg)], fpow(c.ups, rust_k_leg(p, leg) as nat))
}

/// Rust: `gamma(cell)` (`pi_k1[k1] s_leg[leg]`).
pub open spec fn rust_gamma(p: SpecParams, c: SpecCoins, cell: int) -> int {
    fmul(rust_pi_k1(p, c, rust_split_k1(p, cell)), rust_s_leg(p, c, rust_split_leg(p, cell)))
}

/// The Rust and Lean leg scales and `gamma` agree under the cell map.
pub proof fn lemma_rust_gamma_eq(p: SpecParams, c: SpecCoins)
    requires
        p.k1 > 0,
        p.k2 > 0,
    ensures
        forall|leg: int| 0 <= leg < n_legs(p) ==> #[trigger] rust_s_leg(p, c, leg) == leg_scale(p, c, leg_of_id(p, leg)),
        forall|cell: int| 0 <= cell < n_cells(p) ==> #[trigger] rust_gamma(p, c, cell) == gamma(p, c, cell_of_rust(p, cell)),
{
}

} // verus!
