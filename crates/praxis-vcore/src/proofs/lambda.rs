//! Lemma 5.4 (honest combination): `Comb` on an honest ciphertext and the
//! coefficients of a witness gives `Lambda = xi_key kappa + r(x) Psi` and the
//! alpha copies. Lean: Praxis/Proofs/DecryptionAlgebra/Lambda.lean,
//! Psi.lean. Paper: Lemma 5.4, proof in Appendix B.1.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::cells::*;
use crate::proofs::evals::*;
use crate::proofs::field::*;
use crate::proofs::honest::*;
use crate::proofs::lambda_alg::*;
use crate::proofs::mask::*;
use crate::proofs::polys::*;
use crate::proofs::qapterm::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
use crate::spec::alg::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `y(x) = sum_i x_i y_i`.
pub open spec fn yx(p: SpecParams, x: Seq<int>, cc: SpecCoins) -> int {
    fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), cc.y[i]))
}

/// `r(x) = sum_i x_i r_i` in `F_q`.
pub open spec fn rx(p: SpecParams, x: Seq<int>, cc: SpecCoins) -> int {
    fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), r_field(cc)[i]))
}

/// `A_x(tau) = sum_i x_i A_i(tau)`.
pub open spec fn ax(p: SpecParams, dm: SpecQap, x: Seq<int>, cc: SpecCoins) -> int {
    fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), a_tau(dm, cc, i)))
}

/// `B_x(tau) = sum_i x_i B_i(tau)`.
pub open spec fn bx(p: SpecParams, dm: SpecQap, x: Seq<int>, cc: SpecCoins) -> int {
    fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), b_tau(dm, cc, i)))
}

/// The main term of one cell: `sc xi_c (gamma_c (y(x) r(x) + A B) + pi_k1 y(x) x^T theta_leg)`.
pub open spec fn main_c(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell) -> int {
    fmul(sector_scale(cc, sg), fmul(weight(p, v, x, cl), fadd(
        fmul(gamma(p, cc, cl), fadd(fmul(yx(p, x, cc), rx(p, x, cc)), fmul(ax(p, dm, x, cc), bx(p, dm, x, cc)))),
        fmul(pi_at(p, cc, cl.k1), fmul(yx(p, x, cc), xdot(p, x, leg_mask(p, v, cc, cl.leg)))))))
}

/// The coins have the lengths and units that `Comb` needs.
pub open spec fn coins_ok(p: SpecParams, cc: SpecCoins) -> bool {
    &&& cc.y.len() == p.n_vars + 1
    &&& cc.r.len() == p.n_vars + 1
    &&& cc.s_x.len() == 3 && cc.zeta.len() == 3 && cc.eta.len() == 3
    &&& cc.om22 % Q() != 0
    &&& cc.alpha % Q() != 0
    &&& cc.eps % Q() != 0
    &&& cc.zeta[0] % Q() != 0 && cc.zeta[1] % Q() != 0 && cc.zeta[2] % Q() != 0
}

pub proof fn lemma_coins_ok(p: SpecParams, dm: SpecQap, cc: SpecCoins)
    requires valid_coins(p, dm, cc),
    ensures coins_ok(p, cc),
{
    let t0 = cc.s_x[0];
    assert(cc.s_x[0] % Q() != 0);
    assert(cc.zeta[0] % Q() != 0);
    let t1 = cc.s_x[1];
    assert(cc.s_x[1] % Q() != 0);
    assert(cc.zeta[1] % Q() != 0);
    let t2 = cc.s_x[2];
    assert(cc.s_x[2] % Q() != 0);
    assert(cc.zeta[2] % Q() != 0);
}

/// The main pairings of one cell of the honest stack.
pub proof fn lemma_main_cell(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell)
    requires coins_ok(p, cc),
    ensures ({
        let n1 = p.n_vars + 1;
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        fsum(n1, |i: int| fsum(n1, |j: int|
            fmul((k.w)(cl)(i, j), fadd(
                pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
                pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))))))
            == main_c(p, dm, v, x, cc, sg, cl)
    }),
{
    let n1 = p.n_vars + 1;
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let pk = pi_at(p, cc, cl.k1);
    let s = leg_scale(p, cc, cl.leg);
    let sc = sector_scale(cc, sg);
    let xi = weight(p, v, x, cl);
    let kk = fmul(pk, sc);
    let wk = fmul(xi, kk);
    let h1f = |j: int| h1(p, dm, v, cc, cl.leg, j);
    let h2f = |j: int| h2(p, dm, cc, cl.leg, j);
    let f1 = |j: int| fmul(coef(x, j), h1f(j));
    let f2 = |j: int| fmul(coef(x, j), h2f(j));
    let hh1 = fsum(n1, f1);
    let hh2 = fsum(n1, f2);
    let tt = |i: int, j: int| fmul((k.w)(cl)(i, j), fadd(
        pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
        pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))));
    // The rows.
    let row = |i: int| fsum(n1, |j: int| tt(i, j));
    let fy = |i: int| fmul(coef(x, i), cc.y[i]);
    let fa = |i: int| fmul(coef(x, i), a_tau(dm, cc, i));
    assert forall|i: int| 0 <= i < n1 implies #[trigger] row(i) % Q() == (fmul(wk, hh1) * fy(i) + fmul(wk, hh2) * fa(i)) % Q() by {
        let xi_ = coef(x, i);
        let yi = cc.y[i];
        let ai = a_tau(dm, cc, i);
        let ca = fmul(fmul(wk, xi_), yi);
        let cb = fmul(fmul(wk, xi_), ai);
        let ti = |j: int| tt(i, j);
        assert forall|j: int| 0 <= j < n1 implies #[trigger] ti(j) % Q() == (ca * f1(j) + cb * f2(j)) % Q() by {
            lemma_pair_main(pk, yi, ai, h1f(j), h2f(j), sc, cc.om12, cc.om22);
            lemma_term_j(xi, xi_, coef(x, j), kk, yi, h1f(j), ai, h2f(j));
        }
        lemma_fsum_lin2(n1, ca, cb, f1, f2, ti);
        assert(ti =~= (|j: int| tt(i, j)));
        lemma_term_i(xi, kk, xi_, yi, ai, hh1, hh2);
    }
    lemma_fsum_lin2(n1, fmul(wk, hh1), fmul(wk, hh2), fy, fa, row);
    // H1 and H2 summed against x.
    let fr = |j: int| fmul(coef(x, j), r_field(cc)[j]);
    let ft = |j: int| fmul(coef(x, j), coef(leg_mask(p, v, cc, cl.leg), j));
    assert forall|j: int| 0 <= j < n1 implies #[trigger] f1(j) % Q() == (s * fr(j) + s * fa(j) + 1 * ft(j)) % Q() by {
        lemma_h1_term(coef(x, j), s, r_field(cc)[j], a_tau(dm, cc, j), coef(leg_mask(p, v, cc, cl.leg), j));
    }
    lemma_fsum_lin3(n1, s, s, 1, fr, fa, ft, f1);
    let fb = |j: int| fmul(coef(x, j), b_tau(dm, cc, j));
    assert forall|j: int| 0 <= j < n1 implies #[trigger] f2(j) % Q() == (s * fb(j) + (-s) * fy(j)) % Q() by {
        lemma_h2_term(coef(x, j), s, b_tau(dm, cc, j), cc.y[j]);
    }
    lemma_fsum_lin2(n1, s, -s, fb, fy, f2);
    lemma_main_scalar(xi, pk, sc, s, rx(p, x, cc), ax(p, dm, x, cc), bx(p, dm, x, cc), yx(p, x, cc),
        xdot(p, x, leg_mask(p, v, cc, cl.leg)));
    // Bridge the closures of the statement.
    let x1 = |i: int| fsum(n1, |j: int| tt(i, j));
    let x2 = |i: int| fsum(n1, |j: int| fmul((k.w)(cl)(i, j), fadd(
        pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
        pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j))))));
    assert forall|i: int| #[trigger] x1(i) == x2(i) by {
        assert((|j: int| tt(i, j)) =~= (|j: int| fmul((k.w)(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))))));
    }
    assert(x1 =~= x2);
}

/// The quotients of Eq. (4) that `lambda_coeffs` uses, when they exist.
pub open spec fn has_quot(p: SpecParams, dm: SpecQap, x: Seq<int>) -> bool {
    exists|t: (Seq<int>, Seq<int>, Seq<int>)| #[trigger] honest_quotient(p, dm, x, t.0, t.1, t.2)
}

pub proof fn lemma_honest_quot(p: SpecParams, dm: SpecQap, x: Seq<int>)
    requires has_quot(p, dm, x),
    ensures ({
        let hq = honest_quot(p, dm, x);
        honest_quotient(p, dm, x, hq.0, hq.1, hq.2)
    }),
{
}

/// The quotient of a cell vanishes from `Delta J` on.
proof fn lemma_h_cell_deg(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cl: LCell)
    requires lean_valid(p), valid_qap(p, dm, s), has_quot(p, dm, x),
    ensures forall|kx: int| kx >= p.delta * p.j ==> #[trigger] coef((lambda_coeffs(p, dm, v, x).h)(cl), kx) % Q() == 0,
{
    let hq = honest_quot(p, dm, x);
    lemma_honest_quot(p, dm, x);
    lemma_quot_degrees(p, dm, s, x, hq.0, hq.1, hq.2);
    let h = (lambda_coeffs(p, dm, v, x).h)(cl);
    let c = if is_key_cell(cl) { w_key_of(p, v, x) } else { weight(p, v, x, cl) };
    let a = if is_key_cell(cl) { hq.0 } else { hq.1 };
    assert(h == pscale(c, a));
    assert forall|kx: int| kx >= p.delta * p.j implies #[trigger] coef(h, kx) % Q() == 0 by {
        lemma_coef_ops(a, a, c, kx);
        lemma_mul_zero_mod(coef(a, kx), c);
    }
}

/// The chunked quotient pairings of one cell: `sc gamma_c Z_c(tau) h_c(tau)`.
pub proof fn lemma_quo_cell(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell)
    requires lean_valid(p), valid_qap(p, dm, s), has_quot(p, dm, x), coins_ok(p, cc),
    ensures ({
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        fsum(p.delta, |a: int| fsum(p.j, |jj: int|
            fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj))))))
            == fmul(fmul(sector_scale(cc, sg), fmul(gamma(p, cc, cl), peval(z_cell(dm, cl), cc.tau))), peval((k.h)(cl), cc.tau))
    }),
{
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let h = (k.h)(cl);
    let sc = sector_scale(cc, sg);
    let g = fmul(gamma(p, cc, cl), peval(z_cell(dm, cl), cc.tau));
    let term = |a: int, jj: int| fmul(coef(h, a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj))));
    lemma_h_cell_deg(p, dm, s, v, x, cl);
    assert forall|a: int, jj: int| 0 <= a < p.delta && 0 <= jj < p.j implies
        #[trigger] term(a, jj) % Q() == (fmul(sc, g) * fmul(coef(h, a + p.delta * jj), fpow(cc.tau, (a + p.delta * jj) as nat))) % Q() by {
        assert(p.delta * jj >= 0) by (nonlinear_arith) requires jj >= 0;
        lemma_pair_chunk(coef(h, a + p.delta * jj), cc.zeta[0], cc.tau, a as nat, (p.delta * jj) as nat, sc, g);
        assert((a as nat) + ((p.delta * jj) as nat) == (a + p.delta * jj) as nat);
    }
    lemma_chunk_sum(p.delta, p.j, fmul(sc, g), h, cc.tau, term);
    let x1 = |a: int| fsum(p.j, |jj: int| term(a, jj));
    let x2 = |a: int| fsum(p.j, |jj: int|
        fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj)))));
    assert forall|a: int| #[trigger] x1(a) == x2(a) by {
        assert((|jj: int| term(a, jj)) =~= (|jj: int|
            fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj))))));
    }
    assert(x1 =~= x2);
}

/// The chunked remainder pairings of one cell: `sc gamma_c Z0(tau) R_c(tau)`.
pub proof fn lemma_rem_cell(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell)
    requires lean_valid(p), valid_qap(p, dm, s), has_quot(p, dm, x), coins_ok(p, cc),
    ensures ({
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        fsum(p.delta2, |a: int| fsum(p.j2, |jj: int|
            if a % (p.nu as int) == 0 { 0int } else {
                fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
            }))
            == fmul(fmul(sector_scale(cc, sg), fmul(gamma(p, cc, cl), peval(dm.z0, cc.tau))), peval((k.r)(cl), cc.tau))
    }),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let hq = honest_quot(p, dm, x);
    lemma_honest_quot(p, dm, x);
    let rr = hq.2;
    let xi = weight(p, v, x, cl);
    let h = (k.r)(cl);
    assert(h == pscale(xi, rr));
    let sc = sector_scale(cc, sg);
    let g = fmul(gamma(p, cc, cl), peval(dm.z0, cc.tau));
    let nu = p.nu as int;
    let e1 = e1p(p) as int;
    // R_c vanishes at multiples of nu and from nu n_c on.
    assert(p.delta2 * p.j2 == p.nu * p.n_c) by (nonlinear_arith)
        requires p.delta2 == p.nu * e1p(p), e1p(p) * p.j2 == p.n_c;
    assert forall|kx: int| kx >= p.delta2 * p.j2 implies #[trigger] coef(h, kx) % Q() == 0 by {}
    let term = |a: int, jj: int| if a % nu == 0 { 0int } else {
        fmul(coef(h, a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
    };
    assert forall|a: int, jj: int| 0 <= a < p.delta2 && 0 <= jj < p.j2 implies
        #[trigger] term(a, jj) % Q() == (fmul(sc, g) * fmul(coef(h, a + p.delta2 * jj), fpow(cc.tau, (a + p.delta2 * jj) as nat))) % Q() by {
        let kx = a + p.delta2 * jj;
        assert(p.delta2 * jj >= 0) by (nonlinear_arith) requires jj >= 0;
        if a % nu == 0 {
            assert(kx == nu * (e1 * jj) + a) by (nonlinear_arith) requires kx == a + p.delta2 * jj, p.delta2 == nu * e1;
            lemma_mod_multiples_vanish(e1 * jj, a, nu);
            if kx < rr.len() {
                assert(rr[kx] % Q() == 0);
            }
            lemma_coef_ops(rr, rr, xi, kx);
            lemma_mul_zero_mod(coef(rr, kx), xi);
            lemma_mul_zero_mod(coef(h, kx), fpow(cc.tau, kx as nat));
            lemma_mul_zero_mod(0, fmul(sc, g));
        } else {
            lemma_pair_chunk(coef(h, kx), cc.zeta[1], cc.tau, a as nat, (p.delta2 * jj) as nat, sc, g);
            assert((a as nat) + ((p.delta2 * jj) as nat) == kx as nat);
        }
    }
    lemma_chunk_sum(p.delta2, p.j2, fmul(sc, g), h, cc.tau, term);
    let x1 = |a: int| fsum(p.j2, |jj: int| term(a, jj));
    let x2 = |a: int| fsum(p.j2, |jj: int| if a % (p.nu as int) == 0 { 0int } else {
        fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
    });
    assert forall|a: int| #[trigger] x1(a) == x2(a) by {
        assert((|jj: int| term(a, jj)) =~= (|jj: int| if a % (p.nu as int) == 0 { 0int } else {
            fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
        }));
    }
    assert(x1 =~= x2);
}

/// The quotient term of one cell, in the form of `lemma_quo_cell`.
pub open spec fn quo_c(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell) -> int {
    fmul(fmul(sector_scale(cc, sg), fmul(gamma(p, cc, cl), peval(z_cell(dm, cl), cc.tau))),
        peval((lambda_coeffs(p, dm, v, x).h)(cl), cc.tau))
}

/// The remainder term of one cell, in the form of `lemma_rem_cell`.
pub open spec fn rem_c(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell) -> int {
    fmul(fmul(sector_scale(cc, sg), fmul(gamma(p, cc, cl), peval(dm.z0, cc.tau))),
        peval((lambda_coeffs(p, dm, v, x).r)(cl), cc.tau))
}

/// What is left of one cell after the QAP term reduces:
/// `sc y(x) r(x) xi_c gamma_c + sc y(x) xi_c pi_k1 x^T theta_leg + [key] sc xi_key kappa`.
pub open spec fn fin_c(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell) -> int {
    let sc = sector_scale(cc, sg);
    fadd(fadd(
        fmul(fmul(sc, fmul(yx(p, x, cc), rx(p, x, cc))), fmul(weight(p, v, x, cl), gamma(p, cc, cl))),
        fmul(fmul(sc, yx(p, x, cc)), fmul(weight(p, v, x, cl), fmul(pi_at(p, cc, cl.k1), xdot(p, x, leg_mask(p, v, cc, cl.leg)))))),
        if is_key_cell(cl) { fmul(sc, fmul(w_key_of(p, v, x), kappa(p, dm, cc))) } else { 0int })
}

/// Eq. (4) reduces the QAP term of each cell: the key cell keeps `xi_key kappa`.
pub proof fn lemma_qap_cell(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell)
    requires lean_valid(p), valid_qap(p, dm, s), has_quot(p, dm, x), coins_ok(p, cc),
    ensures
        fsub(fsub(main_c(p, dm, v, x, cc, sg, cl), quo_c(p, dm, v, x, cc, sg, cl)), rem_c(p, dm, v, x, cc, sg, cl))
            == fin_c(p, dm, v, x, cc, sg, cl),
{
    let hq = honest_quot(p, dm, x);
    lemma_honest_quot(p, dm, x);
    let t = cc.tau;
    lemma_quot_at(p, dm, s, x, hq.0, hq.1, hq.2, t);
    let n1 = p.n_vars + 1;
    lemma_fsum_ext(n1, |i: int| fmul(coef(x, i), peval((dm.a)(i), t)), |i: int| fmul(coef(x, i), a_tau(dm, cc, i)));
    lemma_fsum_ext(n1, |i: int| fmul(coef(x, i), peval((dm.b)(i), t)), |i: int| fmul(coef(x, i), b_tau(dm, cc, i)));
    let sc = sector_scale(cc, sg);
    let xi = weight(p, v, x, cl);
    let g = gamma(p, cc, cl);
    let ab = fmul(ax(p, dm, x, cc), bx(p, dm, x, cc));
    let pk = pi_at(p, cc, cl.k1);
    let th = xdot(p, x, leg_mask(p, v, cc, cl.leg));
    let z0 = peval(dm.z0, t);
    let rt = peval(hq.2, t);
    lemma_peval_scale(xi, hq.2, t);
    if is_key_cell(cl) {
        assert(cl == key_cell());
        lemma_key_weight(p, z_of(p, v, x));
        assert(xi == w_key_of(p, v, x));
        assert(g == gamma_key(p, cc));
        lemma_peval_scale(w_key_of(p, v, x), hq.0, t);
        let zc = peval(z_cell(dm, cl), t);
        lemma_qap_alg(sc, xi, g, yx(p, x, cc), rx(p, x, cc), ab, pk, th, peval(hq.0, t), zc, z0, rt, peval(dm.lrho, t));
    } else {
        lemma_peval_scale(xi, hq.1, t);
        let zc = peval(dm.z, t);
        lemma_canon_ops(ax(p, dm, x, cc), bx(p, dm, x, cc));
        lemma_canon_mod(ab);
        lemma_q_pos();
        lemma_small_mod(0, Q() as nat);
        assert(fsub(ab, 0) == ab);
        lemma_qap_alg(sc, xi, g, yx(p, x, cc), rx(p, x, cc), ab, pk, th, peval(hq.1, t), zc, z0, rt, 0);
        assert(fmul(sc, fmul(xi, fmul(g, 0))) == 0);
        let f1 = fadd(fmul(fmul(sc, fmul(yx(p, x, cc), rx(p, x, cc))), fmul(xi, g)),
            fmul(fmul(sc, yx(p, x, cc)), fmul(xi, fmul(pk, th))));
        lemma_canon_ops(fmul(fmul(sc, fmul(yx(p, x, cc), rx(p, x, cc))), fmul(xi, g)), fmul(fmul(sc, yx(p, x, cc)), fmul(xi, fmul(pk, th))));
        lemma_canon_mod(f1);
    }
}

/// The double sum of a cancellation column against `Y_i`:
/// `sum_e sum_i term(e, i) = ((sc kp) y(x)) sum_e t(e) u^e`.
pub proof fn lemma_gy_rows(ne: nat, p: SpecParams, x: Seq<int>, cc: SpecCoins, sc: int, kp: int, u: int,
    tf: spec_fn(int) -> int, term: spec_fn(int, int) -> int)
    requires
        forall|e: int, i: int| 0 <= e < ne && 0 <= i <= p.n_vars ==>
            #[trigger] term(e, i) % Q() == (fmul(fmul(sc, kp), fmul(tf(e), fpow(u, e as nat))) * fmul(coef(x, i), cc.y[i])) % Q(),
    ensures
        fsum(ne, |e: int| fsum(p.n_vars + 1, |i: int| term(e, i)))
            == fmul(fmul(fmul(sc, kp), yx(p, x, cc)), fsum(ne, |e: int| fmul(tf(e), fpow(u, e as nat)))),
{
    let n1 = p.n_vars + 1;
    let k = fmul(sc, kp);
    let y = yx(p, x, cc);
    let fy = |i: int| fmul(coef(x, i), cc.y[i]);
    let ce = |e: int| fmul(tf(e), fpow(u, e as nat));
    let row = |e: int| fsum(n1, |i: int| term(e, i));
    assert forall|e: int| 0 <= e < ne implies #[trigger] row(e) % Q() == (fmul(k, y) * ce(e)) % Q() by {
        let te = |i: int| term(e, i);
        let c = fmul(k, ce(e));
        assert forall|i: int| 0 <= i < n1 implies #[trigger] te(i) % Q() == (c * fy(i)) % Q() by {}
        lemma_fsum_scale(n1, c, fy, te);
        assert(te =~= (|i: int| term(e, i)));
        lemma_fsum_canon(n1, te);
        lemma_canon_mod(row(e));
        let lt = em(em(ev(k), ev(ce(e))), ev(y));
        let rt = em(em(ev(k), ev(y)), ev(ce(e)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((k * ce(e)) * y == (k * y) * ce(e)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_mod_noops(fmul(k, y), ce(e));
    }
    lemma_fsum_scale(ne, fmul(k, y), ce, row);
}

/// The tie column for the tie `s0 + 1`.
pub proof fn lemma_tie_s(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, s0: int)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), coins_ok(p, cc), 0 <= s0 < 3,
    ensures ({
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        fsum((p.n - 1) as nat, |e: int| fsum(p.n_vars + 1, |i: int|
            fmul((k.q)(s0 + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s0 + 1, e))))))
            == fmul(fmul(sector_scale(cc, sg), fmul(cc.pi, yx(p, x, cc))), fmul(c_tie(cc, s0 + 1), etie(p, v, x, s0 + 1, cc.ups)))
    }),
{
    lemma_grid_ok(p);
    lemma_omega_ok(p);
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let ss = s0 + 1;
    let sc = sector_scale(cc, sg);
    let eta = c_tie(cc, ss);
    let pu = kummer_at_u(p, cc);
    let kp = fmul(fmul(cc.pi, eta), pu);
    let u = cc.ups;
    let ne = (p.n - 1) as nat;
    let tf = |e: int| tau(p, v, x, ss, e + p.n);
    let term = |e: int, i: int| fmul((k.q)(ss)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, ss, e))));
    assert forall|e: int, i: int| 0 <= e < ne && 0 <= i <= p.n_vars implies
        #[trigger] term(e, i) % Q() == (fmul(fmul(sc, kp), fmul(tf(e), fpow(u, e as nat))) * fmul(coef(x, i), cc.y[i])) % Q() by {
        lemma_tie_contract(p, v, x, ss, e + p.n, i);
        lemma_gy_pair(coef(x, i), tf(e), cc.zeta[2], cc.y[i], sc, kp, fpow(u, e as nat));
    }
    lemma_gy_rows(ne, p, x, cc, sc, kp, u, tf, term);
    // Division by P at u.
    let tt = |e: int| tau(p, v, x, ss, e);
    assert forall|e: int| 0 <= e < p.n implies fadd(#[trigger] tt(e), fmul(p.c0, tt(e + p.n))) == 0 by {
        lemma_tau_ties(p, v, x, ss, e);
    }
    assert forall|e: int| e >= 2 * p.n - 1 implies #[trigger] tt(e) == 0 by {
        lemma_rawf_high(p.n, ucf(p, v, x), zsig(p, v, x, m(p)), e);
        lemma_rawf_high(p.n, vcf(p, v, x), zsig(p, v, x, (m(p) - 1) as nat), e);
        lemma_rawf_high(p.n, ucf(p, v, x), zsig(p, v, x, m(p) + 1), e);
        lemma_rawf_high(p.n, ucsig(p, v, x, m(p) + 1), zsig(p, v, x, (m(p) - 1) as nat), e);
        lemma_rawf_high(p.n, vcf(p, v, x), zsig(p, v, x, m(p) + 1), e);
        lemma_rawf_high(p.n, ucsig(p, v, x, m(p) + 1), zsig(p, v, x, m(p)), e);
        lemma_q_pos();
        lemma_small_mod(0, Q() as nat);
    }
    lemma_div_p_eval(p.n, p.c0, u, tt);
    lemma_fsum_ext(ne, |e: int| fmul(tf(e), fpow(u, e as nat)), |e: int| fmul(tt(e + p.n), fpow(u, e as nat)));
    lemma_fsum_ext((2 * p.n - 1) as nat, |e: int| fmul(tt(e), fpow(u, e as nat)), |e: int| fmul(tau(p, v, x, ss, e), fpow(u, e as nat)));
    let hs = fsum(ne, |e: int| fmul(tf(e), fpow(u, e as nat)));
    lemma_tie_scalar(sc, cc.pi, eta, pu, yx(p, x, cc), hs);
    // Bridge the closures.
    let x1 = |e: int| fsum(p.n_vars + 1, |i: int| term(e, i));
    let x2 = |e: int| fsum(p.n_vars + 1, |i: int|
        fmul((k.q)(s0 + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s0 + 1, e)))));
    assert forall|e: int| #[trigger] x1(e) == x2(e) by {
        assert((|i: int| term(e, i)) =~= (|i: int|
            fmul((k.q)(s0 + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s0 + 1, e))))));
    }
    assert(x1 =~= x2);
}

/// The cross column `g`.
pub proof fn lemma_cross_g(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, g: int)
    requires lean_valid(p), forms_ok(p, v), coins_ok(p, cc), 0 <= g < 5,
    ensures ({
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        fsum((2 * p.n - 1) as nat, |e: int| fsum(p.n_vars + 1, |i: int|
            fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e))))))
            == fmul(fmul(sector_scale(cc, sg), fmul(cc.pi, yx(p, x, cc))), fmul(cross_val(cc, g), xcross(p, v, x, g, cc.ups)))
    }),
{
    lemma_grid_ok(p);
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let sc = sector_scale(cc, sg);
    let cv = cross_val(cc, g);
    let kp = fmul(cc.pi, cv);
    let u = cc.ups;
    let ne = (2 * p.n - 1) as nat;
    let tf = |e: int| chi(p, v, x, g, e);
    let term = |e: int, i: int| fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e))));
    assert forall|e: int, i: int| 0 <= e < ne && 0 <= i <= p.n_vars implies
        #[trigger] term(e, i) % Q() == (fmul(fmul(sc, kp), fmul(tf(e), fpow(u, e as nat))) * fmul(coef(x, i), cc.y[i])) % Q() by {
        lemma_cross_contract(p, v, x, g, e, i);
        lemma_gy_pair(coef(x, i), tf(e), cc.zeta[2], cc.y[i], sc, kp, fpow(u, e as nat));
    }
    lemma_gy_rows(ne, p, x, cc, sc, kp, u, tf, term);
    lemma_fsum_ext(ne, |e: int| fmul(tf(e), fpow(u, e as nat)), |e: int| fmul(chi(p, v, x, g, e), fpow(u, e as nat)));
    lemma_cross_scalar(sc, cc.pi, cv, yx(p, x, cc), xcross(p, v, x, g, u));
    let x1 = |e: int| fsum(p.n_vars + 1, |i: int| term(e, i));
    let x2 = |e: int| fsum(p.n_vars + 1, |i: int|
        fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e)))));
    assert forall|e: int| #[trigger] x1(e) == x2(e) by {
        assert((|i: int| term(e, i)) =~= (|i: int|
            fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e))))));
    }
    assert(x1 =~= x2);
}

/// `Psi` of one cell: `xi_c sum_i x_i e(F^k1_i,1, S^leg) = (sc y(x)) (xi_c gamma_c)`.
pub proof fn lemma_psi_cell(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool, cl: LCell)
    ensures ({
        let ct = enc_exp(p, dm, v, cc);
        fmul(weight(p, v, x, cl), fsum(p.n_vars + 1, |i: int|
            fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))))))
            == fmul(fmul(sector_scale(cc, sg), yx(p, x, cc)), fmul(weight(p, v, x, cl), gamma(p, cc, cl)))
    }),
{
    let ct = enc_exp(p, dm, v, cc);
    let n1 = p.n_vars + 1;
    let sc = sector_scale(cc, sg);
    let pk = pi_at(p, cc, cl.k1);
    let s = leg_scale(p, cc, cl.leg);
    let c = fmul(pk, fmul(sc, s));
    let fy = |i: int| fmul(coef(x, i), cc.y[i]);
    let h = |i: int| fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))));
    assert forall|i: int| 0 <= i < n1 implies #[trigger] h(i) % Q() == (c * fy(i)) % Q() by {
        let xi = coef(x, i);
        let yi = cc.y[i];
        let lt = em(ev(xi), em(em(ev(pk), ev(yi)), em(ev(sc), ev(s))));
        let rt = em(em(ev(pk), em(ev(sc), ev(s))), em(ev(xi), ev(yi)));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        assert(xi * ((pk * yi) * (sc * s)) == (pk * (sc * s)) * (xi * yi)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_canon_mod(fe(rt));
        lemma_mod_noops(c, fy(i));
    }
    lemma_fsum_scale(n1, c, fy, h);
    lemma_psi_scalar(weight(p, v, x, cl), pk, sc, s, yx(p, x, cc));
}

/// `sum_c xi_c gamma_c`.
pub open spec fn cg(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins) -> int {
    cell_sum(p, |c: LCell| fmul(weight(p, v, x, c), gamma(p, cc, c)))
}

/// The main column of `Comb`.
proof fn lemma_tm(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires lean_valid(p), coins_ok(p, cc),
    ensures ({
        let n1 = p.n_vars + 1;
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        cell_sum(p, |cl: LCell| fsum(n1, |i: int| fsum(n1, |j: int|
            fmul((k.w)(cl)(i, j), fadd(
                pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
                pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j))))))))
            == cell_sum(p, |cl: LCell| main_c(p, dm, v, x, cc, sg, cl))
    }),
{
    let n1 = p.n_vars + 1;
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let f = |cl: LCell| fsum(n1, |i: int| fsum(n1, |j: int|
        fmul((k.w)(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j)))))));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] f(cl) % Q() == main_c(p, dm, v, x, cc, sg, cl) % Q() by {
        lemma_main_cell(p, dm, v, x, cc, sg, cl);
    }
    lemma_cs_mod(p, f, |cl: LCell| main_c(p, dm, v, x, cc, sg, cl));
}

/// The quotient column of `Comb`.
proof fn lemma_tq(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires lean_valid(p), valid_qap(p, dm, s), has_quot(p, dm, x), coins_ok(p, cc),
    ensures ({
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        cell_sum(p, |cl: LCell| fsum(p.delta, |a: int| fsum(p.j, |jj: int|
            fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj)))))))
            == cell_sum(p, |cl: LCell| quo_c(p, dm, v, x, cc, sg, cl))
    }),
{
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let f = |cl: LCell| fsum(p.delta, |a: int| fsum(p.j, |jj: int|
        fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj))))));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] f(cl) % Q() == quo_c(p, dm, v, x, cc, sg, cl) % Q() by {
        lemma_quo_cell(p, dm, s, v, x, cc, sg, cl);
    }
    lemma_cs_mod(p, f, |cl: LCell| quo_c(p, dm, v, x, cc, sg, cl));
}

/// The remainder column of `Comb`.
proof fn lemma_tr(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires lean_valid(p), valid_qap(p, dm, s), has_quot(p, dm, x), coins_ok(p, cc),
    ensures ({
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        cell_sum(p, |cl: LCell| fsum(p.delta2, |a: int| fsum(p.j2, |jj: int|
            if a % (p.nu as int) == 0 { 0int } else {
                fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
            })))
            == cell_sum(p, |cl: LCell| rem_c(p, dm, v, x, cc, sg, cl))
    }),
{
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let f = |cl: LCell| fsum(p.delta2, |a: int| fsum(p.j2, |jj: int|
        if a % (p.nu as int) == 0 { 0int } else {
            fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
        }));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] f(cl) % Q() == rem_c(p, dm, v, x, cc, sg, cl) % Q() by {
        lemma_rem_cell(p, dm, s, v, x, cc, sg, cl);
    }
    lemma_cs_mod(p, f, |cl: LCell| rem_c(p, dm, v, x, cc, sg, cl));
}

/// The column of the leg scalars is 0 (`sc = 0` in `lambda_coeffs`).
proof fn lemma_ts(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires lean_valid(p),
    ensures ({
        let n1 = p.n_vars + 1;
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        cell_sum(p, |cl: LCell| fsum(n1, |i: int|
            fmul(coef((k.sc)(cl), i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg)))))) == 0
    }),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let n1 = p.n_vars + 1;
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let f = |cl: LCell| fsum(n1, |i: int|
        fmul(coef((k.sc)(cl), i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg)))));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] f(cl) % Q() == 0 by {
        let g = |i: int| fmul(coef((k.sc)(cl), i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))));
        assert forall|i: int| 0 <= i < n1 implies #[trigger] g(i) % Q() == 0 by {
            lemma_mul_zero_mod(0, pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))));
        }
        lemma_fsum_zero(n1, g);
    }
    lemma_cs_zero(p, f);
}

/// The tie columns of `Comb`: `(sc pi y(x)) sum_s eta_s E_s`.
proof fn lemma_tt(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), coins_ok(p, cc),
    ensures ({
        let n1 = p.n_vars + 1;
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        fsum(3, |s: int| fsum((p.n - 1) as nat, |e: int| fsum(n1, |i: int|
            fmul((k.q)(s + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s + 1, e)))))))
            == fmul(fmul(sector_scale(cc, sg), fmul(cc.pi, yx(p, x, cc))), tie_term(p, v, x, cc))
    }),
{
    let n1 = p.n_vars + 1;
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let kk = fmul(sector_scale(cc, sg), fmul(cc.pi, yx(p, x, cc)));
    let h = |s: int| fsum((p.n - 1) as nat, |e: int| fsum(n1, |i: int|
        fmul((k.q)(s + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s + 1, e))))));
    let f = |s: int| fmul(c_tie(cc, s + 1), etie(p, v, x, s + 1, cc.ups));
    assert forall|s: int| 0 <= s < 3 implies #[trigger] h(s) % Q() == (kk * f(s)) % Q() by {
        lemma_tie_s(p, dm, v, x, cc, sg, s);
        lemma_eqm_mod(kk * f(s));
    }
    lemma_fsum_scale(3, kk, f, h);
}

/// The cross columns of `Comb`: `(sc pi y(x)) sum_g eta_a eps^iota X_g`.
proof fn lemma_tc(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires lean_valid(p), forms_ok(p, v), coins_ok(p, cc),
    ensures ({
        let n1 = p.n_vars + 1;
        let k = lambda_coeffs(p, dm, v, x);
        let ct = enc_exp(p, dm, v, cc);
        fsum(5, |g: int| fsum((2 * p.n - 1) as nat, |e: int| fsum(n1, |i: int|
            fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e)))))))
            == fmul(fmul(sector_scale(cc, sg), fmul(cc.pi, yx(p, x, cc))), cross_term(p, v, x, cc))
    }),
{
    let n1 = p.n_vars + 1;
    let k = lambda_coeffs(p, dm, v, x);
    let ct = enc_exp(p, dm, v, cc);
    let kk = fmul(sector_scale(cc, sg), fmul(cc.pi, yx(p, x, cc)));
    let h = |g: int| fsum((2 * p.n - 1) as nat, |e: int| fsum(n1, |i: int|
        fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e))))));
    let f = |g: int| fmul(cross_val(cc, g), xcross(p, v, x, g, cc.ups));
    assert forall|g: int| 0 <= g < 5 implies #[trigger] h(g) % Q() == (kk * f(g)) % Q() by {
        lemma_cross_g(p, dm, v, x, cc, sg, g);
        lemma_eqm_mod(kk * f(g));
    }
    lemma_fsum_scale(5, kk, f, h);
}

/// The sum of the reduced cells.
proof fn lemma_cs_fin(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires lean_valid(p),
    ensures
        cell_sum(p, |cl: LCell| fin_c(p, dm, v, x, cc, sg, cl)) == fadd(fadd(
            fmul(fmul(sector_scale(cc, sg), fmul(yx(p, x, cc), rx(p, x, cc))), cg(p, v, x, cc)),
            fmul(fmul(sector_scale(cc, sg), yx(p, x, cc)), mask_term(p, v, x, cc))),
            fmul(sector_scale(cc, sg), fmul(w_key_of(p, v, x), kappa(p, dm, cc)))),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    lemma_grid_ok(p);
    let sc = sector_scale(cc, sg);
    let k1 = fmul(sc, fmul(yx(p, x, cc), rx(p, x, cc)));
    let k2 = fmul(sc, yx(p, x, cc));
    let kv = fmul(sc, fmul(w_key_of(p, v, x), kappa(p, dm, cc)));
    let fg = |c: LCell| fmul(weight(p, v, x, c), gamma(p, cc, c));
    let fm = |c: LCell| fmul(weight(p, v, x, c), fmul(pi_at(p, cc, c.k1), xdot(p, x, leg_mask(p, v, cc, c.leg))));
    let a = |c: LCell| fmul(k1, fg(c));
    let b = |c: LCell| fmul(k2, fm(c));
    let kc = |c: LCell| if is_key_cell(c) { kv } else { 0int };
    let ab = |c: LCell| fadd(a(c), b(c));
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] a(c) % Q() == (k1 * fg(c)) % Q() by { lemma_eqm_mod(k1 * fg(c)); }
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] b(c) % Q() == (k2 * fm(c)) % Q() by { lemma_eqm_mod(k2 * fm(c)); }
    lemma_cs_scale(p, k1, fg, a);
    lemma_cs_scale(p, k2, fm, b);
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] ab(c) % Q() == (a(c) + b(c)) % Q() by { lemma_eqm_mod(a(c) + b(c)); }
    lemma_cs_add(p, a, b, ab);
    assert(cell_wf(p, key_cell()));
    assert forall|c: LCell| cell_wf(p, c) && c != key_cell() implies #[trigger] kc(c) % Q() == 0 by {}
    lemma_cs_single(p, key_cell(), kc);
    lemma_canon_ops(sc, fmul(w_key_of(p, v, x), kappa(p, dm, cc)));
    lemma_canon_mod(kv);
    let fin = |c: LCell| fin_c(p, dm, v, x, cc, sg, c);
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] fin(c) % Q() == (ab(c) + kc(c)) % Q() by { lemma_eqm_mod(ab(c) + kc(c)); }
    lemma_cs_add(p, ab, kc, fin);
}

/// The formulas of `Lambda` and `Psi` in each sector, for the honest ciphertext.
pub proof fn lemma_lambda_formula(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, sg: bool)
    requires
        lean_valid(p), beta_laws(p), valid_qap(p, dm, s), forms_ok(p, v), has_quot(p, dm, x), coins_ok(p, cc),
    ensures ({
        let ct = enc_exp(p, dm, v, cc);
        let sc = sector_scale(cc, sg);
        &&& lambda(p, dm, v, ct, x, sg) == fadd(fmul(fmul(sc, fmul(yx(p, x, cc), rx(p, x, cc))), cg(p, v, x, cc)),
            fmul(sc, fmul(w_key_of(p, v, x), kappa(p, dm, cc))))
        &&& psi(p, ct, v, x, sg) == fmul(fmul(sc, yx(p, x, cc)), cg(p, v, x, cc))
    }),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    lemma_grid_ok(p);
    let ct = enc_exp(p, dm, v, cc);
    let k = lambda_coeffs(p, dm, v, x);
    let sc = sector_scale(cc, sg);
    lemma_tm(p, dm, v, x, cc, sg);
    lemma_ts(p, dm, v, x, cc, sg);
    lemma_tq(p, dm, s, v, x, cc, sg);
    lemma_tr(p, dm, s, v, x, cc, sg);
    lemma_tt(p, dm, v, x, cc, sg);
    lemma_tc(p, dm, v, x, cc, sg);
    let tm = cell_sum(p, |cl: LCell| main_c(p, dm, v, x, cc, sg, cl));
    let tq = cell_sum(p, |cl: LCell| quo_c(p, dm, v, x, cc, sg, cl));
    let tr = cell_sum(p, |cl: LCell| rem_c(p, dm, v, x, cc, sg, cl));
    // main - quo - rem, cell by cell.
    let d1 = |cl: LCell| fsub(main_c(p, dm, v, x, cc, sg, cl), quo_c(p, dm, v, x, cc, sg, cl));
    let d2 = |cl: LCell| fsub(d1(cl), rem_c(p, dm, v, x, cc, sg, cl));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] d1(cl) % Q()
        == (main_c(p, dm, v, x, cc, sg, cl) - quo_c(p, dm, v, x, cc, sg, cl)) % Q() by {
        lemma_eqm_mod(main_c(p, dm, v, x, cc, sg, cl) - quo_c(p, dm, v, x, cc, sg, cl));
    }
    lemma_cs_sub(p, |cl: LCell| main_c(p, dm, v, x, cc, sg, cl), |cl: LCell| quo_c(p, dm, v, x, cc, sg, cl), d1);
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] d2(cl) % Q() == (d1(cl) - rem_c(p, dm, v, x, cc, sg, cl)) % Q() by {
        lemma_eqm_mod(d1(cl) - rem_c(p, dm, v, x, cc, sg, cl));
    }
    lemma_cs_sub(p, d1, |cl: LCell| rem_c(p, dm, v, x, cc, sg, cl), d2);
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] d2(cl) % Q() == fin_c(p, dm, v, x, cc, sg, cl) % Q() by {
        lemma_qap_cell(p, dm, s, v, x, cc, sg, cl);
    }
    lemma_cs_mod(p, d2, |cl: LCell| fin_c(p, dm, v, x, cc, sg, cl));
    lemma_cs_fin(p, dm, v, x, cc, sg);
    lemma_mask_identity(p, v, x, cc);
    // The whole sum.
    lemma_fsum_canon(n_cells(p), |id: int| main_c(p, dm, v, x, cc, sg, lean_cell_of_id(p, id)));
    lemma_canon_mod(tm);
    assert(fsub(tm, 0) == tm);
    let kv = fmul(sc, fmul(w_key_of(p, v, x), kappa(p, dm, cc)));
    lemma_final_alg(sc, yx(p, x, cc), rx(p, x, cc), cg(p, v, x, cc), cc.pi, tie_term(p, v, x, cc), cross_term(p, v, x, cc), kv);
    let fl = fadd(fmul(fmul(sc, fmul(yx(p, x, cc), rx(p, x, cc))), cg(p, v, x, cc)), kv);
    lemma_canon_ops(fmul(fmul(sc, fmul(yx(p, x, cc), rx(p, x, cc))), cg(p, v, x, cc)), kv);
    lemma_canon_mod(fl);
    if sg {
        lemma_mul_zero_mod(0, ct.gt);
    }
    // Psi.
    let n1 = p.n_vars + 1;
    let fp = |cl: LCell| fmul(weight(p, v, x, cl), fsum(n1, |i: int|
        fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))))));
    let fq = |cl: LCell| fmul(fmul(sc, yx(p, x, cc)), fmul(weight(p, v, x, cl), gamma(p, cc, cl)));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] fp(cl) % Q() == fq(cl) % Q() by {
        lemma_psi_cell(p, dm, v, x, cc, sg, cl);
    }
    lemma_cs_mod(p, fp, fq);
    let fg = |c: LCell| fmul(weight(p, v, x, c), gamma(p, cc, c));
    assert forall|cl: LCell| cell_wf(p, cl) implies #[trigger] fq(cl) % Q() == (fmul(sc, yx(p, x, cc)) * fg(cl)) % Q() by {
        lemma_eqm_mod(fmul(sc, yx(p, x, cc)) * fg(cl));
    }
    lemma_cs_scale(p, fmul(sc, yx(p, x, cc)), fg, fq);
}

} // verus!
