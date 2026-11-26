//! Theorem 5.6 without the hypothesis `has_quot`. Lemma 4.7 of the Rust QAP
//! (`qap_wit::lemma_witness_quotients`, W4) gives the quotients of Eq. (4)
//! for every witness. This file moves them to any valid QAP on the same points.
//! Paper: Lemma 4.7, Lemma 5.4, Theorem 5.6.
#[cfg(verus_keep_ghost)]
use crate::math::interp::lemma_interp_eq;
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::correct::*;
use crate::proofs::field::*;
use crate::proofs::lambda::*;
use crate::proofs::polys::*;
use crate::proofs::theorems::*;
#[cfg(verus_keep_ghost)]
use crate::proofs::ties::forms_ok;
use crate::qap::*;
use crate::qap_wit::*;
use crate::spec::alg::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
use crate::spec::forms::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::sampler::*;
use vstd::prelude::*;

verus! {

/// `p` and `p2` have the same shape `(N, n_c, nu)`.
/// The QAP predicates use only these fields.
pub open spec fn same_shape(p: SpecParams, p2: SpecParams) -> bool {
    p.n_vars == p2.n_vars && p.n_c == p2.n_c && p.nu == p2.nu
}

/// The QAP predicates do not change with the other fields of the parameters.
pub proof fn lemma_shape_bridge(p: SpecParams, p2: SpecParams, dm: SpecQap, s: SpecSystem, x: Seq<int>)
    requires same_shape(p, p2),
    ensures
        in_shape(p, s) == in_shape(p2, s),
        is_witness(p, s, x) == is_witness(p2, s, x),
        valid_qap(p, dm, s) == valid_qap(p2, dm, s),
        a_x(p, dm, x) == a_x(p2, dm, x),
        b_x(p, dm, x) == b_x(p2, dm, x),
        forall|hk: Seq<int>, ho: Seq<int>, r: Seq<int>|
            #[trigger] honest_quotient(p, dm, x, hk, ho, r) == honest_quotient(p2, dm, x, hk, ho, r),
{
    assert(d_pts(p) == d_pts(p2));
    assert(point_seq(p, dm.pts) =~= point_seq(p2, dm.pts));
    assert(lrho_vals(p) =~= lrho_vals(p2));
    assert forall|i: int| #[trigger] a_vals(p, dm.pts, s, i) == a_vals(p2, dm.pts, s, i) by {
        assert(a_vals(p, dm.pts, s, i) =~= a_vals(p2, dm.pts, s, i));
    }
    assert forall|i: int| #[trigger] b_vals(p, dm.pts, s, i) == b_vals(p2, dm.pts, s, i) by {
        assert(b_vals(p, dm.pts, s, i) =~= b_vals(p2, dm.pts, s, i));
    }
    assert(a_x(p, dm, x) =~= a_x(p2, dm, x));
    assert(b_x(p, dm, x) =~= b_x(p2, dm, x));
    assert(admissible(p, dm.pts) == admissible(p2, dm.pts));
}

/// `peq(l1, l2)` gives `peq(f - l1, g)` exactly when `peq(f - l2, g)`.
proof fn lemma_peq_sub_right(f: Seq<int>, l1: Seq<int>, l2: Seq<int>, g: Seq<int>)
    requires peq(l1, l2), peq(psub(f, l1), g),
    ensures peq(psub(f, l2), g),
{
    assert forall|k: int| #[trigger] coef(psub(f, l2), k) % Q() == #[trigger] coef(g, k) % Q() by {
        lemma_coef_ops(f, l1, 0, k);
        lemma_coef_ops(f, l2, 0, k);
        assert(coef(l1, k) % Q() == coef(l2, k) % Q());
        lemma_eqm_ops(coef(f, k), coef(f, k), coef(l1, k), coef(l2, k));
    }
}

/// Two valid QAPs on the same points have the same `A_x`, `B_x`, `Z`, `Z0`,
/// and `L_rho` up to `peq`. So they have the same quotients of Eq. (4).
pub proof fn lemma_quot_transfer(p: SpecParams, d1: SpecQap, d2: SpecQap, s: SpecSystem, x: Seq<int>,
    hk: Seq<int>, ho: Seq<int>, r: Seq<int>)
    requires
        valid_qap(p, d1, s), valid_qap(p, d2, s), d1.pts == d2.pts,
        honest_quotient(p, d1, x, hk, ho, r),
    ensures honest_quotient(p, d2, x, hk, ho, r),
{
    let xs = point_seq(p, d1.pts);
    let n = d_pts(p);
    assert(distinct(xs));
    assert forall|i: int| 0 <= i <= p.n_vars implies #[trigger] peq((d1.a)(i), (d2.a)(i)) by {
        lemma_interp_eq((d1.a)(i), (d2.a)(i), xs, a_vals(p, d1.pts, s, i), n);
    }
    assert forall|i: int| 0 <= i <= p.n_vars implies #[trigger] peq((d1.b)(i), (d2.b)(i)) by {
        lemma_interp_eq((d1.b)(i), (d2.b)(i), xs, b_vals(p, d1.pts, s, i), n);
    }
    lemma_interp_eq(d1.lrho, d2.lrho, xs, lrho_vals(p), n);
    assert forall|k: int| 0 <= k < n implies #[trigger] a_x(p, d1, x)[k] == a_x(p, d2, x)[k] by {
        let f1 = |i: int| fmul(coef(x, i), coef((d1.a)(i), k));
        let f2 = |i: int| fmul(coef(x, i), coef((d2.a)(i), k));
        assert forall|i: int| 0 <= i < p.n_vars + 1 implies #[trigger] f1(i) == f2(i) by {
            assert(peq((d1.a)(i), (d2.a)(i)));
            assert(coef((d1.a)(i), k) % Q() == coef((d2.a)(i), k) % Q());
            lemma_mod_noops(coef(x, i), coef((d1.a)(i), k));
            lemma_mod_noops(coef(x, i), coef((d2.a)(i), k));
        }
        lemma_fsum_ext(p.n_vars + 1, f1, f2);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] b_x(p, d1, x)[k] == b_x(p, d2, x)[k] by {
        let f1 = |i: int| fmul(coef(x, i), coef((d1.b)(i), k));
        let f2 = |i: int| fmul(coef(x, i), coef((d2.b)(i), k));
        assert forall|i: int| 0 <= i < p.n_vars + 1 implies #[trigger] f1(i) == f2(i) by {
            assert(peq((d1.b)(i), (d2.b)(i)));
            assert(coef((d1.b)(i), k) % Q() == coef((d2.b)(i), k) % Q());
            lemma_mod_noops(coef(x, i), coef((d1.b)(i), k));
            lemma_mod_noops(coef(x, i), coef((d2.b)(i), k));
        }
        lemma_fsum_ext(p.n_vars + 1, f1, f2);
    }
    assert(a_x(p, d1, x) =~= a_x(p, d2, x));
    assert(b_x(p, d1, x) =~= b_x(p, d2, x));
    let ab = pmul(a_x(p, d1, x), b_x(p, d1, x));
    lemma_peq_sub_right(ab, d1.lrho, d2.lrho, padd(pmul(hk, pmul(d1.z, x_minus(d1.pts.rho))), pmul(d1.z0, r)));
}

/// The spec QAP of the Rust QAP is valid at any parameters of the same shape.
pub proof fn lemma_rust_qap_valid(q: Qap, p: SpecParams, s: SpecSystem)
    requires q.wf(), same_shape(p, q.sp()), in_shape(p, s),
    ensures valid_qap(p, q.spec_qap(s), s), q.spec_qap(s).pts == q.pts(s),
{
    lemma_shape_bridge(p, q.sp(), q.spec_qap(s), s, seq![]);
    lemma_qap_valid(q, s);
    lemma_spec_qap(q, s);
}

/// Lemma 4.7 for decryption: a witness has the quotients of Eq. (4) in every
/// valid QAP on the Rust points (W4 proves it for `q.spec_qap(s)`).
pub proof fn lemma_has_quot(q: Qap, p: SpecParams, dm: SpecQap, s: SpecSystem, x: Seq<int>)
    requires
        q.wf(), same_shape(p, q.sp()), in_shape(p, s),
        valid_qap(p, dm, s), dm.pts == q.pts(s), is_witness(p, s, x),
    ensures has_quot(p, dm, x),
{
    let p2 = q.sp();
    let dq = q.spec_qap(s);
    lemma_shape_bridge(p, p2, dm, s, x);
    lemma_shape_bridge(p, p2, dq, s, x);
    lemma_witness_quotients(q, s, x);
    let (hk, ho, r) = choose|hk: Seq<int>, ho: Seq<int>, r: Seq<int>| #[trigger] honest_quotient(p2, dq, x, hk, ho, r);
    assert(honest_quotient(p, dq, x, hk, ho, r));
    lemma_rust_qap_valid(q, p, s);
    lemma_quot_transfer(p, dq, dm, s, x, hk, ho, r);
    let t = (hk, ho, r);
    assert(honest_quotient(p, dm, x, t.0, t.1, t.2));
}

/// Theorem 5.6 (Lean's `Dec`) without `has_quot`: for every valid QAP on the
/// Rust points, every witness, every valid coins, and a search target within
/// `B`, `Dec` returns `kappa` when `xi_key(x) != 0`, and `None` otherwise.
pub proof fn theorem_correctness_full(q: Qap, p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins)
    requires
        q.wf(), same_shape(p, q.sp()), lean_valid(p), beta_laws(p), in_shape(p, s),
        valid_qap(p, dm, s), dm.pts == q.pts(s), forms_ok(p, v),
        is_witness(p, s, x), valid_coins(p, dm, cc),
        abs(search_target(p, x, cc.r)) <= t_bound(p),
    ensures
        w_key_of(p, v, x) % Q() != 0 ==> dec_key_exp(p, dm, v, enc_exp(p, dm, v, cc), x) == Some(kappa(p, dm, cc)),
        w_key_of(p, v, x) % Q() == 0 ==> dec_key_exp(p, dm, v, enc_exp(p, dm, v, cc), x) is None,
{
    lemma_has_quot(q, p, dm, s, x);
    theorem_correctness(p, dm, s, v, x, cc);
}

/// Theorem 5.6 for Rust's `Dec` (capped search) without `has_quot`, at the
/// QAP that Rust builds (`q.spec_qap(s)`): `Dec` returns `kappa` when
/// `|r(x) - c_x| <= cap` and `xi_key(x) != 0`.
pub proof fn theorem_correctness_full_rust(q: Qap, p: SpecParams, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, cap: int)
    requires
        q.wf(), same_shape(p, q.sp()), lean_valid(p), beta_laws(p), in_shape(p, s), forms_ok(p, v),
        is_witness(p, s, x), valid_coins(p, q.spec_qap(s), cc),
        is_search_cap(p, cap), abs(search_target(p, x, cc.r)) <= cap,
        w_key_of(p, v, x) % Q() != 0,
    ensures
        rust_dec_key_exp(p, q.spec_qap(s), v, enc_exp(p, q.spec_qap(s), v, cc), x, cap) == Some(kappa(p, q.spec_qap(s), cc)),
{
    let dm = q.spec_qap(s);
    lemma_rust_qap_valid(q, p, s);
    lemma_has_quot(q, p, dm, s, x);
    theorem_correctness_rust(p, dm, s, v, x, cc, cap);
}

} // verus!
