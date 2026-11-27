//! Theorem 5.6 (correctness, the deterministic part) and the search.
//! Lean: Praxis/Proofs/Decryption/Correct.lean, FindT.lean.
//! Paper: Theorem 5.6, Figure 10, Lines 7 to 11.
use crate::math::modq::*;
use crate::proofs::field::*;
use crate::spec::alg::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
use crate::spec::forms::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::sampler::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// A multiple of q in `(-q, q)` is 0.
proof fn lemma_small_multiple(d: int)
    requires d % Q() == 0, -Q() < d < Q(),
    ensures d == 0,
{
    lemma_q_pos();
    lemma_fundamental_div_mod(d, Q());
    let k = d / Q();
    let q = Q();
    assert(d == q * k);
    assert(k == 0) by (nonlinear_arith) requires d == q * k, -q < d < q, q > 0;
}

/// Two solutions of the search in `[-b, b]` are equal when `Psi != 0` and `2b + 1 < q`.
pub proof fn lemma_solves_unique(b: int, h: int, ps: int, t1: int, t2: int)
    requires
        0 <= b, 2 * b + 1 < Q(),
        ps % Q() != 0,
        -b <= t1 <= b, -b <= t2 <= b,
        solves(h, ps, t1), solves(h, ps, t2),
    ensures t1 == t2,
{
    lemma_q_pos();
    lemma_mod_noops(t1, ps);
    lemma_mod_noops(t2, ps);
    lemma_sub_mod_noop(t1 * ps, t2 * ps, Q());
    lemma_small_mod(0, Q() as nat);
    assert((t1 - t2) * ps == t1 * ps - t2 * ps) by (nonlinear_arith);
    lemma_zero_prod(t1 - t2, ps);
    lemma_small_multiple(t1 - t2);
}

/// Lean's search returns the unique solution `t0` in `[-B, B]`.
/// Lean: `findT_spec` (Praxis/Proofs/Decryption/FindT.lean).
pub proof fn lemma_find_t(p: SpecParams, h: int, ps: int, t0: int)
    requires
        2 * t_bound(p) + 1 < Q(),
        ps % Q() != 0,
        abs(t0) <= t_bound(p),
        solves(h, ps, t0),
    ensures find_t(p, h, ps) == Some(t0),
{
    let b = t_bound(p) as int;
    assert(-b <= t0 <= b && solves(h, ps, t0));
    assert forall|t2: int| -b <= t2 < t0 implies !#[trigger] solves(h, ps, t2) by {
        if solves(h, ps, t2) {
            lemma_solves_unique(b, h, ps, t0, t2);
        }
    }
    let t = choose|t: int| -b <= t <= b && #[trigger] solves(h, ps, t)
        && forall|t2: int| -b <= t2 < t ==> !#[trigger] solves(h, ps, t2);
    assert(-b <= t <= b && solves(h, ps, t));
    lemma_solves_unique(b, h, ps, t0, t);
}

/// Rust's search returns the unique solution `t0` in `[-cap, cap]`.
pub proof fn lemma_rust_search(h: int, ps: int, cap: int, t0: int)
    requires
        0 <= cap, 2 * cap + 1 < Q(),
        ps % Q() != 0,
        abs(t0) <= cap,
        solves(h, ps, t0),
    ensures rust_search(h, ps, cap) == Some(t0),
{
    assert(-cap <= t0 <= cap && solves(h, ps, t0));
    assert forall|t2: int| -cap <= t2 <= cap && #[trigger] solves(h, ps, t2) implies abs(t0) <= abs(t2) by {
        lemma_solves_unique(cap, h, ps, t0, t2);
    }
    let t = choose|t: int| -cap <= t <= cap && #[trigger] solves(h, ps, t)
        && forall|t2: int| -cap <= t2 <= cap && #[trigger] solves(h, ps, t2) ==> abs(t) <= abs(t2);
    assert(-cap <= t <= cap && solves(h, ps, t));
    lemma_solves_unique(cap, h, ps, t0, t);
}

/// The algebra of Lines 7 to 11 of `Dec`, from the conclusions of Lemma 5.4.
/// `hh = Lambda^alpha - wk K^alpha - c Psi^alpha = (R - c) Psi^alpha`, and
/// `wk^(-1) (Lambda - R Psi) = kappa`.
pub proof fn lemma_dec_algebra(wk: int, kap: int, rr: int, cx: int, l0: int, l1: int, p0: int, p1: int, gt: int, al: int)
    requires
        wk % Q() != 0,
        al % Q() != 0,
        canon(kap),
        l0 == fadd(fmul(wk, kap), fmul(rr % Q(), p0)),
        l1 == fmul(al, l0),
        p1 == fmul(al, p0),
        gt == fmul(al, kap),
    ensures
        solves(fsub(fsub(l1, fmul(wk, gt)), fmul(cx % Q(), p1)), p1, rr - cx),
        fsub(fsub(l1, fmul(wk, gt)), fmul(cx % Q(), p1)) == fsub(fsub(l1, fmul(gt, wk)), fmul(p1, cx % Q())),
        p1 % Q() == 0 ==> p0 % Q() == 0,
        p0 % Q() == 0 ==> fmul(finv(wk), fsub(l0, fmul(cx % Q(), p0))) == kap,
        fmul(finv(wk), fsub(l0, fmul(rr % Q(), p0))) == kap,
        fmul(fsub(l0, fmul(p0, rr % Q())), finv(wk)) == kap,
        p0 % Q() == 0 ==> fmul(fsub(l0, fmul(p0, cx % Q())), finv(wk)) == kap,
{
    lemma_q_pos();
    let iw = finv(wk);
    lemma_inv(wk);
    let rm = rr % Q();
    let cm = cx % Q();
    let t0m = (rr - cx) % Q();
    // hh = (R - c) al p0.
    let lhh = es(es(em(ev(al), ea(em(ev(wk), ev(kap)), em(ev(rm), ev(p0)))), em(ev(wk), em(ev(al), ev(kap)))),
        em(ev(cm), em(ev(al), ev(p0))));
    let rhh = em(ev(t0m), em(ev(al), ev(p0)));
    reveal_with_fuel(fe, 8);
    reveal_with_fuel(ie, 8);
    let z = (rm - cm) - t0m;
    lemma_mod_twice(rr, Q());
    lemma_mod_twice(cx, Q());
    lemma_sub_mod_noop(rr, cx, Q());
    lemma_sub_mod_noop(rm - cm, t0m, Q());
    lemma_mod_twice(rr - cx, Q());
    lemma_sub_mod_noop(rm, cm, Q());
    assert(z % Q() == 0);
    assert(ie(lhh) == ie(rhh) + z * (al * p0)) by (nonlinear_arith)
        requires ie(lhh) == al * (wk * kap + rm * p0) - wk * (al * kap) - cm * (al * p0),
            ie(rhh) == t0m * (al * p0), z == (rm - cm) - t0m;
    lemma_fe_eq_mod(lhh, rhh, z, al * p0);
    let hh = fsub(fsub(l1, fmul(wk, gt)), fmul(cm, p1));
    lemma_canon_ops(fsub(l1, fmul(wk, gt)), fmul(cm, p1));
    lemma_canon_mod(hh);
    // p1 = 0 gives p0 = 0.
    if p1 % Q() == 0 {
        lemma_mod_noops(al, p0);
        lemma_mod_twice(al * p0, Q());
        assert(p0 * al == al * p0) by (nonlinear_arith);
        lemma_zero_prod(p0, al);
    }
    // K = iw (l0 - R p0) = kap.
    let lk = em(ev(iw), es(ea(em(ev(wk), ev(kap)), em(ev(rm), ev(p0))), em(ev(rm), ev(p0))));
    let rk = em(ev(kap), ev(1));
    assert(ie(lk) == ie(rk) + (wk * iw - 1) * kap) by (nonlinear_arith)
        requires ie(lk) == iw * ((wk * kap + rm * p0) - rm * p0), ie(rk) == kap * 1;
    lemma_sub_mod_noop(wk * iw, 1, Q());
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    lemma_fe_eq_mod(lk, rk, wk * iw - 1, kap);
    lemma_canon_mod(kap);
    assert(fmul(kap, 1) == kap);
    assert(fmul(fsub(l0, fmul(p0, rm)), iw) == fmul(iw, fsub(l0, fmul(rm, p0)))) by {
        assert(p0 * rm == rm * p0) by (nonlinear_arith);
        assert(fsub(l0, fmul(rm, p0)) * iw == iw * fsub(l0, fmul(rm, p0))) by (nonlinear_arith);
    }
    assert(fmul(gt, wk) == fmul(wk, gt)) by { assert(gt * wk == wk * gt) by (nonlinear_arith); }
    assert(fmul(p1, cm) == fmul(cm, p1)) by { assert(p1 * cm == cm * p1) by (nonlinear_arith); }
    // p0 = 0: K = iw (l0 - c p0) = kap.
    if p0 % Q() == 0 {
        let lk2 = em(ev(iw), es(ea(em(ev(wk), ev(kap)), em(ev(rm), ev(p0))), em(ev(cm), ev(p0))));
        assert(ie(lk2) == ie(rk) + (wk * iw - 1) * kap + p0 * (iw * (rm - cm))) by (nonlinear_arith)
            requires ie(lk2) == iw * ((wk * kap + rm * p0) - cm * p0), ie(rk) == kap * 1;
        lemma_mul_mod_noop_left(p0, iw * (rm - cm), Q());
        lemma_mul_mod_noop_left(wk * iw - 1, kap, Q());
        lemma_add_mod_noop((wk * iw - 1) * kap, p0 * (iw * (rm - cm)), Q());
        let zz = (wk * iw - 1) * kap + p0 * (iw * (rm - cm));
        assert(zz % Q() == 0);
        lemma_fe_eq_mod(lk2, rk, zz, 1);
        assert(fmul(fsub(l0, fmul(p0, cm)), iw) == fmul(iw, fsub(l0, fmul(cm, p0)))) by {
            assert(p0 * cm == cm * p0) by (nonlinear_arith);
            assert(fsub(l0, fmul(cm, p0)) * iw == iw * fsub(l0, fmul(cm, p0))) by (nonlinear_arith);
        }
    }
}

/// If `h = t psi` and `psi = 0` (mod q), then `h = 0` (mod q).
proof fn lemma_solves_zero(h: int, ps: int, t: int)
    requires solves(h, ps, t), ps % Q() == 0,
    ensures h % Q() == 0,
{
    lemma_q_pos();
    lemma_mul_mod_noop_right(t % Q(), ps, Q());
    lemma_small_mod(0, Q() as nat);
    assert((t % Q()) * 0 == 0);
}

/// `Dec` returns `kappa` from the identities of Lemma 5.4, when the search
/// target is within the bound. Paper: proof of Theorem 5.6.
pub proof fn lemma_dec_from_comb(p: SpecParams, dm: SpecQap, v: Forms, ct: ExpCt, x: Seq<int>, rv: Seq<int>, al: int, kap: int)
    requires
        2 * t_bound(p) + 1 < Q(),
        w_key_of(p, v, x) % Q() != 0,
        al % Q() != 0,
        canon(kap),
        lambda(p, dm, v, ct, x, false)
            == fadd(fmul(w_key_of(p, v, x), kap), fmul(r_of(x, rv) % Q(), psi(p, ct, v, x, false))),
        lambda(p, dm, v, ct, x, true) == fmul(al, lambda(p, dm, v, ct, x, false)),
        psi(p, ct, v, x, true) == fmul(al, psi(p, ct, v, x, false)),
        ct.gt == fmul(al, kap),
        abs(search_target(p, x, rv)) <= t_bound(p),
    ensures
        dec_key_exp(p, dm, v, ct, x) == Some(kap),
{
    hide(find_t);
    hide(t_bound);
    hide(lambda);
    hide(psi);
    hide(w_key_of);
    hide(c_x);
    hide(r_of);
    let wk = w_key_of(p, v, x);
    let l0 = lambda(p, dm, v, ct, x, false);
    let l1 = lambda(p, dm, v, ct, x, true);
    let p0 = psi(p, ct, v, x, false);
    let p1 = psi(p, ct, v, x, true);
    let cx = c_x(p, x);
    let rr = r_of(x, rv);
    lemma_dec_algebra(wk, kap, rr, cx, l0, l1, p0, p1, ct.gt, al);
    let hh = fsub(fsub(l1, fmul(wk, ct.gt)), fmul(cx % Q(), p1));
    if p1 % Q() != 0 {
        lemma_find_t(p, hh, p1, rr - cx);
        assert(cx + (rr - cx) == rr);
    } else {
        lemma_solves_zero(hh, p1, rr - cx);
        lemma_q_pos();
        lemma_small_mod(0, Q() as nat);
        assert(hh % Q() == fmul(0, p1));
        assert(fmul(0, p1) == 0);
        assert(cx + 0 == cx);
    }
}

/// Rust's `Dec` returns `kappa` from the identities of Lemma 5.4, when the
/// search target is within the cap and the cap is at most `B`.
pub proof fn lemma_rust_dec_from_comb(p: SpecParams, dm: SpecQap, v: Forms, ct: ExpCt, x: Seq<int>, rv: Seq<int>, al: int, kap: int, cap: int)
    requires
        2 * t_bound(p) + 1 < Q(),
        0 <= cap <= t_bound(p),
        w_key_of(p, v, x) % Q() != 0,
        al % Q() != 0,
        canon(kap),
        lambda(p, dm, v, ct, x, false)
            == fadd(fmul(w_key_of(p, v, x), kap), fmul(r_of(x, rv) % Q(), psi(p, ct, v, x, false))),
        lambda(p, dm, v, ct, x, true) == fmul(al, lambda(p, dm, v, ct, x, false)),
        psi(p, ct, v, x, true) == fmul(al, psi(p, ct, v, x, false)),
        ct.gt == fmul(al, kap),
        abs(search_target(p, x, rv)) <= cap,
    ensures
        rust_dec_key_exp(p, dm, v, ct, x, cap) == Some(kap),
{
    hide(lambda);
    hide(psi);
    hide(w_key_of);
    hide(r_of);
    let wk = w_key_of(p, v, x);
    let l0 = lambda(p, dm, v, ct, x, false);
    let l1 = lambda(p, dm, v, ct, x, true);
    let p0 = psi(p, ct, v, x, false);
    let p1 = psi(p, ct, v, x, true);
    let cx = c_x(p, x);
    lemma_center_eq(p, x);
    let rr = r_of(x, rv);
    lemma_dec_algebra(wk, kap, rr, cx, l0, l1, p0, p1, ct.gt, al);
    let hh = fsub(fsub(l1, fmul(ct.gt, wk)), fmul(p1, cx % Q()));
    if p1 % Q() != 0 {
        lemma_rust_search(hh, p1, cap, rr - cx);
        assert(cx + (rr - cx) == rr);
    } else {
        lemma_mod_noops((rr - cx) % Q(), p1);
        lemma_q_pos();
        lemma_small_mod(0, Q() as nat);
        assert(fmul((rr - cx) % Q(), 0) == 0);
        assert(hh % Q() == 0);
        assert(cx + 0 == cx);
    }
}

} // verus!
