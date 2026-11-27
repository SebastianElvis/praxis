//! The QAP term of Lemma 5.4: the quotients of a witness have degree below
//! `D`, the chunked pairings encode one pairing with each whole polynomial,
//! and Eq. (4) reduces the QAP term of each cell.
//! Lean: Praxis/Proofs/DecryptionAlgebra/Lambda.lean (`honest_degrees`,
//! `honest_cell_identity`), Lambda/Chunks.lean. Paper: proof of Lemma 5.4,
//! Section 5.2 ("Chunked powers").
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::field::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use crate::spec::alg::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The lengths and leading coefficients of the QAP polynomials.
pub proof fn lemma_qap_shapes(p: SpecParams, dm: SpecQap, s: SpecSystem)
    requires valid_qap(p, dm, s),
    ensures
        dm.z.len() == d_pts(p),
        dm.z[d_pts(p) - 1] == 1,
        pmul(dm.z, x_minus(dm.pts.rho)).len() == d_pts(p) + 1,
        pmul(dm.z, x_minus(dm.pts.rho))[d_pts(p) as int] == 1,
        dm.z0.len() == p.n_vars + 3,
        dm.lrho.len() <= d_pts(p),
{
    let sq = point_seq(p, dm.pts);
    let roots = sq.take(p.n_vars + 1int) + sq.skip(p.n_vars + 2int);
    assert(roots.len() == d_pts(p) - 1);
    lemma_vanish_monic(roots);
    lemma_vanish_monic(dm.pts.col_pt.push(dm.pts.rho));
    lemma_pmul_top(dm.z, x_minus(dm.pts.rho));
    lemma_q_pos();
    lemma_small_mod(1, Q() as nat);
    assert(fmul(1, 1) == (1int * 1int) % Q());
}

/// The quotients of Eq. (4) vanish from `D - 1` (`h_key`) and `D` (`h_oth`) on.
/// Lean: `honest_degrees` (Praxis/Proofs/DecryptionAlgebra/Lambda.lean).
pub proof fn lemma_quot_degrees(p: SpecParams, dm: SpecQap, s: SpecSystem, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, r: Seq<int>)
    requires
        valid_qap(p, dm, s),
        honest_quotient(p, dm, x, hk, ho, r),
    ensures
        forall|k: int| k >= d_pts(p) - 1 ==> #[trigger] coef(hk, k) % Q() == 0,
        forall|k: int| k >= d_pts(p) ==> #[trigger] coef(ho, k) % Q() == 0,
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    lemma_qap_shapes(p, dm, s);
    let d = d_pts(p) as int;
    let ab = pmul(a_x(p, dm, x), b_x(p, dm, x));
    let zr = pmul(dm.z0, r);
    let mm = pmul(dm.z, x_minus(dm.pts.rho));
    assert(ab.len() == 2 * d - 1);
    assert(zr.len() <= d) by {
        if r.len() > 0 {
            assert(zr.len() == dm.z0.len() + r.len() - 1);
        }
    }
    assert forall|k: int| k >= 2 * d - 1 implies #[trigger] coef(pmul(hk, mm), k) % Q() == 0 by {
        lemma_coef_ops(ab, dm.lrho, 0, k);
        lemma_coef_ops(pmul(hk, mm), zr, 0, k);
        assert(coef(psub(ab, dm.lrho), k) % Q() == coef(padd(pmul(hk, mm), zr), k) % Q());
        assert(coef(ab, k) == 0 && coef(dm.lrho, k) == 0 && coef(zr, k) == 0);
    }
    assert forall|k: int| k >= 2 * d - 1 implies #[trigger] coef(pmul(ho, dm.z), k) % Q() == 0 by {
        lemma_coef_ops(pmul(ho, dm.z), zr, 0, k);
        assert(coef(ab, k) % Q() == coef(padd(pmul(ho, dm.z), zr), k) % Q());
        assert(coef(ab, k) == 0 && coef(zr, k) == 0);
    }
    assert forall|k: int| k >= d - 1 implies #[trigger] coef(hk, k) % Q() == 0 by {
        lemma_monic_quot(hk, mm, d as nat, 2 * d - 1, k);
    }
    assert forall|k: int| k >= d implies #[trigger] coef(ho, k) % Q() == 0 by {
        lemma_monic_quot(ho, dm.z, (d - 1) as nat, 2 * d - 1, k);
    }
}

/// `A_x(tau) = sum_i x_i A_i(tau)`, for `A_i` of degree below `D`.
pub proof fn lemma_peval_comb(p: SpecParams, polys: spec_fn(int) -> Seq<int>, x: Seq<int>, t: int)
    requires forall|i: int| 0 <= i <= p.n_vars ==> (#[trigger] polys(i)).len() <= d_pts(p),
    ensures
        peval(Seq::new(d_pts(p), |k: int| fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), coef(polys(i), k)))), t)
            == fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), peval(polys(i), t))),
{
    let d = d_pts(p);
    let n1 = p.n_vars + 1;
    let ax = Seq::new(d, |k: int| fsum(n1, |i: int| fmul(coef(x, i), coef(polys(i), k))));
    let gg = |k: int, i: int| fmul(fmul(coef(x, i), coef(polys(i), k)), fpow(t, k as nat));
    let t1 = |k: int| fmul(ax[k], fpow(t, k as nat));
    let t2 = |k: int| fsum(n1, |i: int| gg(k, i));
    assert forall|k: int| 0 <= k < d implies #[trigger] t1(k) == t2(k) by {
        let f = |i: int| fmul(coef(x, i), coef(polys(i), k));
        let pk = fpow(t, k as nat);
        let gk = |i: int| gg(k, i);
        assert forall|i: int| 0 <= i < n1 implies #[trigger] gk(i) % Q() == (pk * f(i)) % Q() by {
            lemma_canon_ops(f(i), pk);
            lemma_canon_mod(gk(i));
            assert(f(i) * pk == pk * f(i)) by (nonlinear_arith);
        }
        lemma_fsum_scale(n1, pk, f, gk);
        assert(gk =~= (|i: int| gg(k, i)));
        assert(ax[k] * pk == pk * ax[k]) by (nonlinear_arith);
    }
    lemma_fsum_ext(d, t1, t2);
    lemma_fsum_ext(d, |i: int| fmul(ax[i], fpow(t, i as nat)), t1);
    lemma_fsum_swap(d, n1, gg);
    assert(t2 =~= (|k: int| fsum(n1, |i: int| gg(k, i))));
    let col = |i: int| fsum(d, |k: int| gg(k, i));
    let fin = |i: int| fmul(coef(x, i), peval(polys(i), t));
    assert forall|i: int| 0 <= i < n1 implies #[trigger] col(i) == fin(i) by {
        let fk = |k: int| fmul(coef(polys(i), k), fpow(t, k as nat));
        let gi = |k: int| gg(k, i);
        lemma_peval_sum(polys(i), t, d);
        assert forall|k: int| 0 <= k < d implies #[trigger] gi(k) % Q() == (coef(x, i) * fk(k)) % Q() by {
            let l = em(em(ev(coef(x, i)), ev(coef(polys(i), k))), ev(fpow(t, k as nat)));
            let r = em(ev(coef(x, i)), em(ev(coef(polys(i), k)), ev(fpow(t, k as nat))));
            reveal_with_fuel(fe, 3);
            reveal_with_fuel(ie, 3);
            assert((coef(x, i) * coef(polys(i), k)) * fpow(t, k as nat) == coef(x, i) * (coef(polys(i), k) * fpow(t, k as nat))) by (nonlinear_arith);
            lemma_fe_eq(l, r);
            lemma_canon_ops(coef(x, i), fk(k));
            lemma_canon_mod(fmul(coef(x, i), fk(k)));
            lemma_mod_noops(coef(x, i), fk(k));
        }
        lemma_fsum_scale(d, coef(x, i), fk, gi);
        assert(gi =~= (|k: int| gg(k, i)));
    }
    lemma_fsum_ext(n1, col, fin);
    assert(col =~= (|i: int| fsum(d, |k: int| gg(k, i))));
}

/// Eq. (4) at `tau`:
/// `A(tau) B(tau) - L_rho(tau) = h_key(tau) Z(tau) (tau - rho) + Z0(tau) R(tau)` and
/// `A(tau) B(tau) = h_oth(tau) Z(tau) + Z0(tau) R(tau)`, with `A(tau) = sum_i x_i A_i(tau)`.
pub proof fn lemma_quot_at(p: SpecParams, dm: SpecQap, s: SpecSystem, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, r: Seq<int>, t: int)
    requires
        valid_qap(p, dm, s),
        honest_quotient(p, dm, x, hk, ho, r),
    ensures ({
        let av = fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), peval((dm.a)(i), t)));
        let bv = fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), peval((dm.b)(i), t)));
        let zt = peval(dm.z, t);
        let z0t = peval(dm.z0, t);
        let rt = peval(r, t);
        &&& fsub(fmul(av, bv), peval(dm.lrho, t)) == fadd(fmul(peval(hk, t), fmul(zt, fsub(t, dm.pts.rho))), fmul(z0t, rt))
        &&& fmul(av, bv) == fadd(fmul(peval(ho, t), zt), fmul(z0t, rt))
        &&& peval(pmul(dm.z, x_minus(dm.pts.rho)), t) == fmul(zt, fsub(t, dm.pts.rho))
    }),
{
    let ax = a_x(p, dm, x);
    let bx = b_x(p, dm, x);
    assert forall|i: int| 0 <= i <= p.n_vars implies (#[trigger] (dm.a)(i)).len() <= d_pts(p) by {
        assert(is_interp((dm.a)(i), point_seq(p, dm.pts), a_vals(p, dm.pts, s, i), d_pts(p)));
    }
    assert forall|i: int| 0 <= i <= p.n_vars implies (#[trigger] (dm.b)(i)).len() <= d_pts(p) by {
        assert(is_interp((dm.b)(i), point_seq(p, dm.pts), b_vals(p, dm.pts, s, i), d_pts(p)));
    }
    lemma_peval_comb(p, dm.a, x, t);
    lemma_peval_comb(p, dm.b, x, t);
    assert(ax =~= Seq::new(d_pts(p), |k: int| fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), coef((dm.a)(i), k)))));
    assert(bx =~= Seq::new(d_pts(p), |k: int| fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), coef((dm.b)(i), k)))));
    let ab = pmul(ax, bx);
    lemma_peval_pmul(ax, bx, t);
    let mm = pmul(dm.z, x_minus(dm.pts.rho));
    lemma_peval_pmul(dm.z, x_minus(dm.pts.rho), t);
    lemma_peval_x_minus(dm.pts.rho, t);
    lemma_peval_pmul(hk, mm, t);
    lemma_peval_pmul(ho, dm.z, t);
    lemma_peval_pmul(dm.z0, r, t);
    lemma_peval_sub(ab, dm.lrho, t);
    lemma_peval_add(pmul(hk, mm), pmul(dm.z0, r), t);
    lemma_peval_add(pmul(ho, dm.z), pmul(dm.z0, r), t);
    lemma_peval_peq(psub(ab, dm.lrho), padd(pmul(hk, mm), pmul(dm.z0, r)), t);
    lemma_peval_peq(ab, padd(pmul(ho, dm.z), pmul(dm.z0, r)), t);
}

/// The chunked pairings encode one pairing with the whole polynomial:
/// `sum_{a < d} sum_{j < J} K h_{a + d j} tau^(a + d j) = K h(tau)` for `h` of degree below `d J`.
/// Lean: Praxis/Proofs/DecryptionAlgebra/Lambda/Chunks.lean. Paper: Section 5.2.
pub proof fn lemma_chunk_sum(d: nat, jn: nat, kk: int, h: Seq<int>, t: int, term: spec_fn(int, int) -> int)
    requires
        forall|k: int| k >= d * jn ==> #[trigger] coef(h, k) % Q() == 0,
        forall|a: int, jj: int| 0 <= a < d && 0 <= jj < jn ==>
            #[trigger] term(a, jj) % Q() == (kk * fmul(coef(h, a + d * jj), fpow(t, (a + d * jj) as nat))) % Q(),
    ensures fsum(d, |a: int| fsum(jn, |jj: int| term(a, jj))) == fmul(kk, peval(h, t)),
{
    let ff = |k: int| fmul(coef(h, k), fpow(t, k as nat));
    let rows = |a: int| fsum(jn, |jj: int| term(a, jj));
    let grow = |a: int| fsum(jn, |jj: int| ff(a + d * jj));
    assert forall|a: int| 0 <= a < d implies #[trigger] rows(a) % Q() == (kk * grow(a)) % Q() by {
        let ta = |jj: int| term(a, jj);
        let fa = |jj: int| ff(a + d * jj);
        assert forall|jj: int| 0 <= jj < jn implies #[trigger] ta(jj) % Q() == (kk * fa(jj)) % Q() by {}
        lemma_fsum_scale(jn, kk, fa, ta);
        assert(ta =~= (|jj: int| term(a, jj)));
        assert(fa =~= (|jj: int| ff(a + d * jj)));
        lemma_fsum_canon(jn, ta);
        lemma_canon_mod(rows(a));
        lemma_mod_noops(kk, grow(a));
    }
    lemma_fsum_scale(d, kk, grow, rows);
    lemma_fsum_chunks(d, jn, ff);
    assert(grow =~= (|a: int| fsum(jn, |jj: int| ff(a + d * jj))));
    assert(rows =~= (|a: int| fsum(jn, |jj: int| term(a, jj))));
    lemma_peval_sum(h, t, d * jn);
}

/// One pairing of the quotient or remainder column:
/// `c e([z tau^a]_1, [sc g tau^b / z]_2) = (sc g) c tau^(a + b)`.
pub proof fn lemma_pair_chunk(ck: int, z: int, t: int, a: nat, b: nat, sc: int, g: int)
    requires z % Q() != 0,
    ensures
        fmul(ck, fmul(fmul(z, fpow(t, a)), fmul(sc, fdiv(fmul(g, fpow(t, b)), z)))) % Q()
            == (fmul(sc, g) * fmul(ck, fpow(t, a + b))) % Q(),
{
    lemma_q_pos();
    let iz = finv(z);
    lemma_inv(z);
    lemma_fpow_add(t, a, b);
    let ta = fpow(t, a);
    let tb = fpow(t, b);
    let l = em(ev(ck), em(em(ev(z), ev(ta)), em(ev(sc), em(em(ev(g), ev(tb)), ev(iz)))));
    let r = em(em(ev(sc), ev(g)), em(ev(ck), em(ev(ta), ev(tb))));
    reveal_with_fuel(fe, 6);
    reveal_with_fuel(ie, 6);
    let pp = (sc * g) * (ck * (ta * tb));
    let zi = z * iz;
    assert(ck * ((z * ta) * (sc * ((g * tb) * iz))) == zi * pp) by {
        let u = g * tb;
        assert((z * ta) * (sc * (u * iz)) == (z * iz) * (sc * (u * ta))) by (nonlinear_arith);
        assert(ck * ((z * iz) * (sc * (u * ta))) == (z * iz) * (sc * (u * (ck * ta)))) by (nonlinear_arith);
        assert(sc * (u * (ck * ta)) == (sc * g) * (ck * (ta * tb))) by (nonlinear_arith) requires u == g * tb;
    }
    assert(zi * pp == pp + (zi - 1) * pp) by (nonlinear_arith);
    lemma_sub_mod_noop(z * iz, 1, Q());
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    lemma_fe_eq_mod(l, r, z * iz - 1, pp);
    lemma_canon_ops(fmul(sc, g), fmul(ck, fpow(t, a + b)));
    lemma_canon_mod(fe(r));
    lemma_mod_noops(fmul(sc, g), fmul(ck, fpow(t, a + b)));
}

} // verus!
