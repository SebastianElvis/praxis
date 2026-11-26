//! The quotients of Equation (4) are unique up to `peq`. So `Dec` gets the
//! same `Lambda` from the quotients of `witness_polys` and from Lean's
//! `honestQuot`. Paper: Lemma 4.7 (the decomposition is unique).
#[cfg(verus_keep_ghost)]
use crate::math::ext_spec::{lemma_pmul_coef, pterm};
#[cfg(verus_keep_ghost)]
use crate::math::interp::{lemma_fprod_nonzero, lemma_fprod_zero, lemma_fsub_zero, lemma_interp_eq, lemma_peval_vanish};
use crate::math::modq::*;
#[cfg(verus_keep_ghost)]
use crate::math::ntt_spec::{lemma_fmul_cancel, lemma_peval_canon};
use crate::math::poly::*;
use crate::proofs::field::*;
use crate::proofs::polys::*;
#[cfg(verus_keep_ghost)]
use crate::proofs::qapterm::lemma_qap_shapes;
use crate::proofs::sums::*;
use crate::spec::alg::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `coef(a - b, i) == coef(a, i) - coef(b, i)` for `i >= 0`.
proof fn lemma_coef_psub0(a: Seq<int>, b: Seq<int>, i: int)
    requires i >= 0,
    ensures coef(psub(a, b), i) == fsub(coef(a, i), coef(b, i)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
}

/// The product is linear in its left factor, coefficient by coefficient.
proof fn lemma_pmul_lin(a: Seq<int>, b: Seq<int>, m: Seq<int>, k: int)
    ensures coef(pmul(psub(a, b), m), k) % Q() == (coef(pmul(a, m), k) - coef(pmul(b, m), k)) % Q(),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    if k >= 0 {
        let n = (k + 1) as nat;
        lemma_pmul_coef(psub(a, b), m, k);
        lemma_pmul_coef(a, m, k);
        lemma_pmul_coef(b, m, k);
        let h = pterm(psub(a, b), m, k);
        let f = pterm(a, m, k);
        let g = pterm(b, m, k);
        assert forall|i: int| 0 <= i < n implies #[trigger] h(i) % Q() == (f(i) - g(i)) % Q() by {
            lemma_coef_psub0(a, b, i);
            let ai = coef(a, i);
            let bi = coef(b, i);
            let mi = coef(m, k - i);
            let l = em(es(ev(ai), ev(bi)), ev(mi));
            let r = es(em(ev(ai), ev(mi)), em(ev(bi), ev(mi)));
            reveal_with_fuel(fe, 3);
            reveal_with_fuel(ie, 3);
            assert((ai - bi) * mi == ai * mi - bi * mi) by (nonlinear_arith);
            lemma_fe_eq(l, r);
            lemma_canon_ops(f(i), g(i));
            lemma_canon_mod(fsub(f(i), g(i)));
            lemma_canon_ops(fsub(ai, bi), mi);
            lemma_canon_mod(h(i));
        }
        lemma_fsum_sub(n, f, g, h);
        lemma_eqm_mod(coef(pmul(a, m), k) - coef(pmul(b, m), k));
    }
}

/// The product respects `peq` in its right factor.
proof fn lemma_pmul_peq(m: Seq<int>, a: Seq<int>, b: Seq<int>, k: int)
    requires peq(a, b),
    ensures coef(pmul(m, a), k) == coef(pmul(m, b), k),
{
    if k >= 0 {
        lemma_pmul_coef(m, a, k);
        lemma_pmul_coef(m, b, k);
        assert forall|i: int| 0 <= i < k + 1 implies #[trigger] pterm(m, a, k)(i) == pterm(m, b, k)(i) by {
            assert(coef(a, k - i) % Q() == coef(b, k - i) % Q());
            lemma_mod_noops(coef(m, i), coef(a, k - i));
            lemma_mod_noops(coef(m, i), coef(b, k - i));
        }
        lemma_fsum_ext((k + 1) as nat, pterm(m, a, k), pterm(m, b, k));
    }
}

/// The cofactor of a monic `mm` is unique: from `lhs = h1 mm + z0 r1`,
/// `lhs = h2 mm + z0 r2`, and `r1 = r2`, it follows that `h1 = h2`.
proof fn lemma_cof_unique(lhs: Seq<int>, h1: Seq<int>, h2: Seq<int>, mm: Seq<int>, z0: Seq<int>,
    r1: Seq<int>, r2: Seq<int>, d: nat)
    requires
        peq(lhs, padd(pmul(h1, mm), pmul(z0, r1))),
        peq(lhs, padd(pmul(h2, mm), pmul(z0, r2))),
        peq(r1, r2), mm.len() == d + 1, mm[d as int] == 1,
    ensures peq(h1, h2),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let h = psub(h1, h2);
    assert forall|j: int| j >= d implies #[trigger] coef(pmul(h, mm), j) % Q() == 0 by {
        lemma_pmul_lin(h1, h2, mm, j);
        lemma_pmul_peq(z0, r1, r2, j);
        let c1 = coef(pmul(h1, mm), j);
        let c2 = coef(pmul(h2, mm), j);
        let zr = coef(pmul(z0, r1), j);
        let l = coef(lhs, j);
        lemma_coef_ops(pmul(h1, mm), pmul(z0, r1), 0, j);
        lemma_coef_ops(pmul(h2, mm), pmul(z0, r2), 0, j);
        assert(l % Q() == (c1 + zr) % Q());
        assert(l % Q() == (c2 + zr) % Q());
        lemma_eqm_ops(c1 + zr, c2 + zr, zr, zr);
        assert((c1 + zr - zr) == c1 && (c2 + zr - zr) == c2);
        lemma_eqm_ops(c1, c2, c2, c2);
        assert(c2 - c2 == 0);
    }
    assert forall|k: int| #[trigger] coef(h1, k) % Q() == #[trigger] coef(h2, k) % Q() by {
        if k >= 0 {
            lemma_monic_quot(h, mm, d, d as int, k);
            lemma_coef_psub0(h1, h2, k);
            lemma_canon_ops(coef(h1, k), coef(h2, k));
            lemma_canon_mod(coef(h, k));
            lemma_fsub_zero(coef(h1, k), coef(h2, k));
        }
    }
}

/// At a root `y` of `z` that is no root of `z0`, the identities
/// `ab = ho_i z + z0 r_i` give `r1(y) == r2(y)`.
proof fn lemma_r_at(ab: Seq<int>, ho1: Seq<int>, r1: Seq<int>, ho2: Seq<int>, r2: Seq<int>, z: Seq<int>, z0: Seq<int>, y: int)
    requires
        peq(ab, padd(pmul(ho1, z), pmul(z0, r1))),
        peq(ab, padd(pmul(ho2, z), pmul(z0, r2))),
        peval(z, y) == 0, peval(z0, y) != 0,
    ensures peval(r1, y) == peval(r2, y),
{
    lemma_q_pos();
    let zy = peval(z0, y);
    lemma_peval_canon(z0, y);
    lemma_peval_canon(r1, y);
    lemma_peval_canon(r2, y);
    lemma_peval_canon(ab, y);
    lemma_peval_peq(ab, padd(pmul(ho1, z), pmul(z0, r1)), y);
    lemma_peval_peq(ab, padd(pmul(ho2, z), pmul(z0, r2)), y);
    lemma_peval_add(pmul(ho1, z), pmul(z0, r1), y);
    lemma_peval_add(pmul(ho2, z), pmul(z0, r2), y);
    lemma_peval_pmul(ho1, z, y);
    lemma_peval_pmul(ho2, z, y);
    lemma_peval_pmul(z0, r1, y);
    lemma_peval_pmul(z0, r2, y);
    lemma_mul_zero_mod(0, peval(ho1, y));
    lemma_mul_zero_mod(0, peval(ho2, y));
    lemma_canon_ops(zy, peval(r1, y));
    lemma_canon_ops(zy, peval(r2, y));
    lemma_canon_mod(fmul(zy, peval(r1, y)));
    lemma_canon_mod(fmul(zy, peval(r2, y)));
    assert(fadd(0, fmul(zy, peval(r1, y))) == fmul(zy, peval(r1, y)));
    assert(fadd(0, fmul(zy, peval(r2, y))) == fmul(zy, peval(r2, y)));
    lemma_canon_mod(zy);
    lemma_inv(zy);
    lemma_fmul_cancel(zy, finv(zy), peval(r1, y), peval(r2, y));
}

/// A gate point (index `k` in `[N + 2, D)`) is a root of `Z` and no root of `Z0`.
proof fn lemma_gate_root(p: SpecParams, dm: SpecQap, s: SpecSystem, k: int)
    requires valid_qap(p, dm, s), p.n_vars + 2 <= k < d_pts(p),
    ensures
        peval(dm.z, point_seq(p, dm.pts)[k]) == 0,
        peval(dm.z0, point_seq(p, dm.pts)[k]) != 0,
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let sq = point_seq(p, dm.pts);
    let y = sq[k];
    assert(distinct(sq));
    let roots = sq.take(p.n_vars + 1int) + sq.skip(p.n_vars + 2int);
    lemma_peval_vanish(roots, y);
    assert(roots[k - 1] == y);
    lemma_fsub_zero(y, y);
    lemma_fprod_zero(roots.len(), |j: int| fsub(y, roots[j]), k - 1);
    let r0 = dm.pts.col_pt.push(dm.pts.rho);
    lemma_peval_vanish(r0, y);
    assert forall|j: int| 0 <= j < r0.len() implies canon(#[trigger] fsub(y, r0[j])) && fsub(y, r0[j]) != 0 by {
        assert(r0[j] == sq[j]);
        lemma_canon_ops(y, r0[j]);
        lemma_fsub_zero(y, r0[j]);
    }
    lemma_fprod_nonzero(r0.len(), |j: int| fsub(y, r0[j]));
}

/// Two solutions of Equation (4) in a valid QAP are equal up to `peq`.
pub proof fn lemma_quot_unique(p: SpecParams, dm: SpecQap, s: SpecSystem, x: Seq<int>,
    hk1: Seq<int>, ho1: Seq<int>, r1: Seq<int>, hk2: Seq<int>, ho2: Seq<int>, r2: Seq<int>)
    requires
        valid_qap(p, dm, s),
        honest_quotient(p, dm, x, hk1, ho1, r1),
        honest_quotient(p, dm, x, hk2, ho2, r2),
    ensures peq(hk1, hk2), peq(ho1, ho2), peq(r1, r2),
{
    lemma_qap_shapes(p, dm, s);
    let ab = pmul(a_x(p, dm, x), b_x(p, dm, x));
    let sq = point_seq(p, dm.pts);
    let n2 = p.n_vars + 2;
    let gs = sq.skip(n2 as int);
    let nr = p.nu * p.n_c;
    assert(gs.len() == nr);
    // R agrees on the gate points.
    assert forall|k: int| 0 <= k < gs.len() implies #[trigger] peval(r1, gs[k]) == peval(r2, gs[k]) by {
        lemma_gate_root(p, dm, s, k + n2);
        lemma_r_at(ab, ho1, r1, ho2, r2, dm.z, dm.z0, gs[k]);
    }
    let vals = Seq::new(gs.len(), |k: int| peval(r1, gs[k]));
    assert forall|k: int| 0 <= k < gs.len() implies #[trigger] peval(r1, gs[k]) == vals[k] % Q() && peval(r2, gs[k]) == vals[k] % Q() by {
        lemma_peval_canon(r1, gs[k]);
        lemma_canon_mod(vals[k]);
    }
    assert(distinct(sq));
    assert(distinct(gs)) by {
        assert forall|a: int, b: int| 0 <= a < gs.len() && 0 <= b < gs.len() && a != b implies
            #[trigger] gs[a] % Q() != #[trigger] gs[b] % Q() by {
            assert(gs[a] == sq[a + n2] && gs[b] == sq[b + n2]);
        }
    }
    lemma_interp_eq(r1, r2, gs, vals, nr);
    // The quotients follow by monic division.
    let mm = pmul(dm.z, x_minus(dm.pts.rho));
    lemma_cof_unique(ab, ho1, ho2, dm.z, dm.z0, r1, r2, (d_pts(p) - 1) as nat);
    lemma_cof_unique(psub(ab, dm.lrho), hk1, hk2, mm, dm.z0, r1, r2, d_pts(p));
}

} // verus!
