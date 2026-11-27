//! End to end: `Enc` and `Dec` of `crates/praxis/src/scheme.rs` over the
//! exponent model, composed from the verified pieces. A group element is its
//! exponent (a field element), a scalar multiplication is a product, and a
//! pairing is a product. `Comb` is computed in Rust's factored form.
//!
//! Main theorem (`roundtrip`): for every system in shape, every witness `w`,
//! and all valid coins whose search target is within the cap,
//! `xi_key(w) != 0` gives `dec_exponents(enc_exponents(coins), w) == Some(kappa)`.
//!
//! This module is not used by `praxis`. It is correct, not fast. The group
//! operations (pairings, MSMs) and the hash functions stay trusted in `praxis`.
use crate::cap::search_cap;
use crate::ext::*;
use crate::field::fr::{self, Fr};
use crate::math::bridge::*;
#[cfg(verus_keep_ghost)]
use crate::math::ext_spec::{cseq, zsubst, zforms, bvals};
use vstd::arithmetic::div_mod::*;
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::canc::*;
use crate::proofs::comb::*;
use crate::proofs::full::*;
#[cfg(verus_keep_ghost)]
use crate::proofs::ties::forms_ok;
use crate::qap::*;
use crate::ring::*;
use crate::scheme_alg::*;
use crate::search::*;
use crate::spec::alg::*;
use crate::spec::cancel::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
#[cfg(verus_keep_ghost)]
use crate::spec::ext::{u_elem, v_elem, rust_u, rust_v, rust_xi, lemma_key_weight};
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::sampler::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The ciphertext over the exponent model, in Rust's layout.
// ---------------------------------------------------------------------------

/// `ct_2` or `ct_2^alpha`. Rust: `Ct2` (`h0`, `h1` by leg, then `s`, `b_quo`,
/// `b_rem`, `b_tie`, `b_cross`).
pub struct Ct2E {
    pub h0: Vec<Vec<Fr>>,
    pub h1: Vec<Vec<Fr>>,
    pub s: Vec<Fr>,
    pub b_quo: Vec<Fr>,
    pub b_rem: Vec<Fr>,
    pub b_tie: Vec<Fr>,
    pub b_cross: Vec<Fr>,
}

/// The ciphertext. Rust: `Ciphertext` (`f0`, `f1` by `k1`, `p_quo`, `p_rem`,
/// `y`, `ct2`, `ct2_alpha`, `gt`). The seed and the masked message are left out.
pub struct CtE {
    pub f0: Vec<Vec<Fr>>,
    pub f1: Vec<Vec<Fr>>,
    pub p_quo: Vec<Fr>,
    pub p_rem: Vec<Fr>,
    pub y: Vec<Fr>,
    pub c2: Ct2E,
    pub c2a: Ct2E,
    pub gt: Fr,
}

/// Rows of length `n1` with values `f(row, i)`.
pub open spec fn rows_ok(m: Seq<Vec<Fr>>, nr: int, n1: int, f: spec_fn(int, int) -> int) -> bool {
    &&& m.len() == nr
    &&& forall|a: int| 0 <= a < nr ==> (#[trigger] m[a])@.len() == n1 && wfs(m[a]@)
    &&& forall|a: int, i: int| 0 <= a < nr && 0 <= i < n1 ==> (#[trigger] m[a]@[i]).v() == f(a, i)
}

/// A flat vector of `na` blocks of length `w` with values `f(a, e)` at `a w + e`.
pub open spec fn flat_ok(v: Seq<Fr>, na: int, w: int, f: spec_fn(int, int) -> int) -> bool {
    &&& v.len() == na * w && wfs(v)
    &&& forall|a: int, e: int| 0 <= a < na && 0 <= e < w ==> (#[trigger] v[idx2(a, w, e)]).v() == f(a, e)
}

/// A vector with values `f(i)`.
pub open spec fn vec_ok(v: Seq<Fr>, n: int, f: spec_fn(int) -> int) -> bool {
    &&& v.len() == n && wfs(v)
    &&& forall|i: int| 0 <= i < n ==> (#[trigger] v[i]).v() == f(i)
}

/// `c2` holds the elements of sector `sg` of `ct`.
pub open spec fn ct2_ok(p: SpecParams, c2: Ct2E, ct: ExpCt, sg: bool) -> bool {
    let n1 = p.n_vars + 1;
    &&& rows_ok(c2.h0@, n_legs(p) as int, n1 as int, |l: int, j: int| (ct.g2)(G2Idx::ZeroCoordinate(sg, leg_of_id(p, l), j)))
    &&& rows_ok(c2.h1@, n_legs(p) as int, n1 as int, |l: int, j: int| (ct.g2)(G2Idx::R2(sg, leg_of_id(p, l), j)))
    &&& vec_ok(c2.s@, n_legs(p) as int, |l: int| (ct.g2)(G2Idx::SC(sg, leg_of_id(p, l))))
    &&& flat_ok(c2.b_quo@, n_cells(p) as int, p.j as int, |c: int, jj: int| (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, c), jj)))
    &&& flat_ok(c2.b_rem@, n_cells(p) as int, p.j2 as int, |c: int, jj: int| (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, c), jj)))
    &&& flat_ok(c2.b_tie@, 3, p.n - 1, |a: int, e: int| (ct.g2)(G2Idx::GM(sg, a + 1, e)))
    &&& flat_ok(c2.b_cross@, 5, 2 * p.n - 1, |i: int, e: int| (ct.g2)(G2Idx::GB(sg, rust_cross_to_lean(i), e)))
}

/// `c` holds the elements of `ct` in Rust's layout.
pub open spec fn ct_ok(p: SpecParams, c: CtE, ct: ExpCt) -> bool {
    let n1 = p.n_vars + 1;
    &&& rows_ok(c.f0@, p.k1 as int, n1 as int, |k1: int, i: int| (ct.g1)(G1Idx::L1(k1, i)))
    &&& rows_ok(c.f1@, p.k1 as int, n1 as int, |k1: int, i: int| (ct.g1)(G1Idx::L2(k1, i)))
    &&& vec_ok(c.p_quo@, p.delta as int, |a: int| (ct.g1)(G1Idx::QP(a)))
    &&& vec_ok(c.p_rem@, n_rem(p) as int, |i: int| (ct.g1)(G1Idx::RP(rem_k(p.nu as int, i))))
    &&& vec_ok(c.y@, n1 as int, |i: int| (ct.g1)(G1Idx::GY(i)))
    &&& ct2_ok(p, c.c2, ct, false)
    &&& ct2_ok(p, c.c2a, ct, true)
    &&& c.gt.wf() && c.gt.v() == ct.gt
}

// ---------------------------------------------------------------------------
// The shape of an instance.
// ---------------------------------------------------------------------------

/// The exec parameters, the QAP, and the matrix of the forms agree, and the
/// sizes fit the bounds of the verified functions.
pub open spec fn inst_ok(prm: Prm, q: Qap, mat: Matrix, a: FormMat) -> bool {
    let p = prm.sp();
    &&& prm.wf() && q.wf() && mat.wf()
    &&& same_shape(p, q.sp())
    &&& mat.k == prm.k && mat.ell == prm.ell && mat.d == prm.d_r
    &&& prm.d_r >= 1 && prm.n == (prm.k + 1) * prm.d_r && prm.n_vars <= prm.ell * prm.d_r
    &&& rust_layout(p, a, mat.mv())
    &&& prm.j * prm.delta + 1 < BND()
    &&& prm.j2 * prm.delta2 + 2 * n_rem(p) + 1 < BND()
}

// ---------------------------------------------------------------------------
// Enc.
// ---------------------------------------------------------------------------

/// Copy a vector.
fn copy_vec(a: &Vec<Fr>) -> (r: Vec<Fr>)
    requires wfs(a@),
    ensures r@ == a@,
{
    let mut r: Vec<Fr> = Vec::with_capacity(a.len());
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a.len(), r@ == a@.take(i as int), wfs(a@),
        decreases a.len() - i,
    {
        r.push(a[i]);
        i += 1;
        assert(r@ =~= a@.take(i as int));
    }
    assert(a@.take(a.len() as int) =~= a@);
    r
}

/// `alpha v`, for the copy `ct_2^alpha` (Rust: `emit_g2` with `mult = Some(alpha)`).
fn scale_vec(a: &Vec<Fr>, s: &Fr) -> (r: Vec<Fr>)
    requires wfs(a@), s.wf(),
    ensures r.len() == a.len(), wfs(r@), forall|i: int| 0 <= i < a.len() ==> (#[trigger] r@[i]).v() == fmul(a@[i].v(), s.v()),
{
    let mut r: Vec<Fr> = Vec::with_capacity(a.len());
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(), r.len() == i, wfs(a@), wfs(r@), s.wf(),
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k]).v() == fmul(a@[k].v(), s.v()),
        decreases a.len() - i,
    {
        r.push(fr::mul(&a[i], s));
        i += 1;
    }
    r
}

/// `tau` is no point of the QAP: `Z_P(tau) != 0` and `tau != rho`.
proof fn lemma_tau_ok(q: Qap, s: SpecSystem, tau: int)
    requires
        q.wf(), canon(tau),
        forall|k: int| 0 <= k < d_pts(q.sp()) ==> tau % Q() != #[trigger] point_seq(q.sp(), q.pts(s))[k] % Q(),
    ensures
        crate::math::qap_pts::pdiff(q.dom, 0, q.d as nat, tau) != 0,
        tau != q.rho.v(),
{
    lemma_qap_facts(&q);
    lemma_qap_dom(&q);
    lemma_qap_basic(&q);
    let p = q.sp();
    let sb = q.log_nu as nat;
    crate::math::qap_vals::lemma_dom_facts(p, sb, q.dom);
    let f = |k: int| fsub(tau, q.dom.pt(0 + k));
    assert forall|pos: int| 0 <= pos < q.d implies canon(#[trigger] f(pos)) && f(pos) != 0 by {
        crate::math::qap_pts::lemma_rust_idx(p, sb, pos);
        let k = crate::math::qap_pts::rust_idx(p, sb, pos);
        crate::math::qap_pts::lemma_point_seq(p, sb, q.h(), s, k);
        assert(point_seq(p, q.pts(s))[k] == q.dom.pt(pos));
        assert(tau % Q() != point_seq(p, q.pts(s))[k] % Q());
        lemma_canon_ops(tau, q.dom.pt(pos));
        crate::math::ntt_spec::lemma_fpow_canon(q.dom.gen.v(), crate::math::ntt_spec::spec_bitrev(pos as nat, q.dom.log as nat));
        lemma_canon_mod(tau);
        lemma_canon_mod(q.dom.pt(pos));
        if f(pos) == 0 {
            crate::math::interp::lemma_fsub_zero(tau, q.dom.pt(pos));
        }
    }
    crate::math::interp::lemma_fprod_nonzero(q.d as nat, f);
    let n = q.d - 1;
    crate::math::qap_pts::lemma_rust_idx(p, sb, n as int);
}

/// The public inputs of `Enc` match the QAP and the forms.
proof fn lemma_pub_matches(prm: Prm, q: Qap, sys: SpecSystem, mat: Matrix, a: FormMat, c: EncCoins, pb: EncPub,
    xm: int, xo: int, xp: int)
    requires
        inst_ok(prm, q, mat, a), c.wf(prm.n_vars + 1), pb.wf(prm.n_vars + 1),
        xm == fmul(fpow(prm.sp().omega, (m(prm.sp()) - 1) as nat), c.ups.v()),
        xo == fneg(c.ups.v()),
        xp == fmul(fneg(prm.sp().omega), c.ups.v()),
        forall|i: int| 0 <= i <= q.n_vars ==> #[trigger] pb.a_tau@[i].v() == peval((q.spec_qap(sys).a)(i), c.tau.v()),
        forall|i: int| 0 <= i <= q.n_vars ==> #[trigger] pb.b_tau@[i].v() == peval((q.spec_qap(sys).b)(i), c.tau.v()),
        vals(pb.z_m@) == zsubst(mat.mv(), mat.k as nat, mat.ell as nat, mat.d as nat, xm, prm.n_vars as nat),
        vals(pb.z_o@) == zsubst(mat.mv(), mat.k as nat, mat.ell as nat, mat.d as nat, xo, prm.n_vars as nat),
        vals(pb.z_p@) == zsubst(mat.mv(), mat.k as nat, mat.ell as nat, mat.d as nat, xp, prm.n_vars as nat),
        pb.l_rho.v() == peval(q.spec_qap(sys).lrho, c.tau.v()),
        pb.z_tau.v() == peval(z_poly(q.sp(), q.pts(sys)), c.tau.v()),
        pb.z0_tau.v() == peval(z0_poly(q.pts(sys)), c.tau.v()),
        pb.rho == q.rho,
    ensures pb.matches(prm.sp(), q.spec_qap(sys), forms_of(prm.sp(), a), c.sv()),
{
    let p = prm.sp();
    let dm = q.spec_qap(sys);
    lemma_spec_qap(q, sys);
    lemma_zsubst_lam(p, a, mat.mv(), xm);
    lemma_zsubst_lam(p, a, mat.mv(), xo);
    lemma_zsubst_lam(p, a, mat.mv(), xp);
    // `Z` has canonical coefficients.
    let ps = point_seq(q.sp(), q.pts(sys));
    crate::math::interp::lemma_peval_vanish(ps.take(q.sp().n_vars + 1int) + ps.skip(q.sp().n_vars + 2int), 0);
    assert(cseq(dm.z));
    // `rho` is the point at position `D - 1`.
    lemma_qap_facts(&q);
    lemma_qap_dom(&q);
    lemma_qap_basic(&q);
    let sb = q.log_nu as nat;
    crate::math::qap_vals::lemma_dom_facts(q.sp(), sb, q.dom);
    crate::math::qap_pts::lemma_point_seq(q.sp(), sb, q.h(), sys, q.sp().n_vars + 1int);
    crate::math::qap_pts::lemma_lean_pos(q.sp(), sb, q.sp().n_vars + 1int);
    crate::math::ntt_spec::lemma_fpow_canon(q.dom.gen.v(), crate::math::ntt_spec::spec_bitrev((q.d - 1) as nat, q.dom.log as nat));
    lemma_canon_mod(q.rho.v());
    assert(dm.pts.rho == ps[q.sp().n_vars + 1int]);
}

/// `ct_2^alpha = alpha ct_2`, element by element.
proof fn lemma_alpha_sector(cc: SpecCoins, x: int)
    ensures fmul(sector_scale(cc, true), x) == fmul(fmul(sector_scale(cc, false), x), cc.alpha),
{
    lemma_q_pos();
    lemma_mod_noops(cc.alpha, x);
    lemma_mod_noops(x, cc.alpha);
    lemma_small_mod(1, Q() as nat);
    assert(1 * x == x);
    crate::math::ntt_spec::lemma_fmul_comm(cc.alpha, x);
}

/// `ct_2` of `Enc` (Rust: `emit_ct2` with `mult = None`).
fn enc_ct2(alg: &EncAlg, Ghost(dm): Ghost<SpecQap>, Ghost(v): Ghost<Forms>) -> (r: Ct2E)
    requires alg.inv(), alg.ok(dm, v),
    ensures ct2_ok(alg.p(), r, enc_exp(alg.p(), dm, v, alg.cv()), false),
{
    let ghost p = alg.p();
    let ghost ct = enc_exp(p, dm, v, alg.cv());
    let nl = 3 * alg.prm.k2;
    let n1 = alg.prm.n_vars + 1;
    let mut h0: Vec<Vec<Fr>> = Vec::new();
    let mut h1: Vec<Vec<Fr>> = Vec::new();
    let mut leg: usize = 0;
    while leg < nl
        invariant
            alg.inv(), alg.ok(dm, v), p == alg.p(), ct == enc_exp(p, dm, v, alg.cv()), nl == 3 * alg.prm.k2, n1 == alg.prm.n_vars + 1,
            leg <= nl,
            rows_ok(h0@, leg as int, n1 as int, |l: int, j: int| (ct.g2)(G2Idx::ZeroCoordinate(false, leg_of_id(p, l), j))),
            rows_ok(h1@, leg as int, n1 as int, |l: int, j: int| (ct.g2)(G2Idx::R2(false, leg_of_id(p, l), j))),
        decreases nl - leg,
    {
        let (r0, r1) = alg.h_row(leg);
        h0.push(r0);
        h1.push(r1);
        leg += 1;
    }
    let s = copy_vec(&alg.s_leg);
    proof {
        assert forall|l: int| 0 <= l < nl implies (#[trigger] s@[l]).v() == (ct.g2)(G2Idx::SC(false, leg_of_id(p, l))) by {
            crate::ext::lemma_fr_canon(s@[l]);
            lemma_canon_mod(s@[l].v());
            assert(1 * s@[l].v() == s@[l].v());
        }
    }
    let b_quo = alg.b_quo();
    let b_rem = alg.b_rem();
    let b_tie = alg.b_tie();
    let b_cross = alg.b_cross();
    proof {
        lemma_prm_n(&alg.prm);
    }
    Ct2E { h0, h1, s, b_quo, b_rem, b_tie, b_cross }
}

/// Rows times `alpha`.
fn scale_rows(m: &Vec<Vec<Fr>>, s: &Fr, Ghost(n1): Ghost<int>) -> (r: Vec<Vec<Fr>>)
    requires s.wf(), forall|a: int| 0 <= a < m.len() ==> (#[trigger] m@[a])@.len() == n1 && wfs(m@[a]@),
    ensures
        r.len() == m.len(),
        forall|a: int| 0 <= a < m.len() ==> (#[trigger] r@[a])@.len() == n1 && wfs(r@[a]@),
        forall|a: int, i: int| 0 <= a < m.len() && 0 <= i < n1 ==> (#[trigger] r@[a]@[i]).v() == fmul(m@[a]@[i].v(), s.v()),
{
    let mut r: Vec<Vec<Fr>> = Vec::new();
    let mut k: usize = 0;
    while k < m.len()
        invariant
            k <= m.len(), r.len() == k, s.wf(),
            forall|a: int| 0 <= a < m.len() ==> (#[trigger] m@[a])@.len() == n1 && wfs(m@[a]@),
            forall|a: int| 0 <= a < k ==> (#[trigger] r@[a])@.len() == n1 && wfs(r@[a]@),
            forall|a: int, i: int| 0 <= a < k && 0 <= i < n1 ==> (#[trigger] r@[a]@[i]).v() == fmul(m@[a]@[i].v(), s.v()),
        decreases m.len() - k,
    {
        r.push(scale_vec(&m[k], s));
        k += 1;
    }
    r
}

/// `ct_2^alpha` from `ct_2` (Rust: `emit_ct2` with `mult = Some(alpha)`).
fn alpha_ct2(c2: &Ct2E, alpha: &Fr, Ghost(p): Ghost<SpecParams>, Ghost(dm): Ghost<SpecQap>, Ghost(v): Ghost<Forms>,
    Ghost(cc): Ghost<SpecCoins>) -> (r: Ct2E)
    requires alpha.wf(), alpha.v() == cc.alpha, ct2_ok(p, *c2, enc_exp(p, dm, v, cc), false),
    ensures ct2_ok(p, r, enc_exp(p, dm, v, cc), true),
{
    let ghost ct = enc_exp(p, dm, v, cc);
    let ghost n1 = p.n_vars + 1;
    let h0 = scale_rows(&c2.h0, alpha, Ghost(n1 as int));
    let h1 = scale_rows(&c2.h1, alpha, Ghost(n1 as int));
    let s = scale_vec(&c2.s, alpha);
    let b_quo = scale_vec(&c2.b_quo, alpha);
    let b_rem = scale_vec(&c2.b_rem, alpha);
    let b_tie = scale_vec(&c2.b_tie, alpha);
    let b_cross = scale_vec(&c2.b_cross, alpha);
    let r = Ct2E { h0, h1, s, b_quo, b_rem, b_tie, b_cross };
    proof {
        assert forall|l: int, j: int| 0 <= l < n_legs(p) && 0 <= j < n1 implies
            (#[trigger] r.h0@[l]@[j]).v() == (ct.g2)(G2Idx::ZeroCoordinate(true, leg_of_id(p, l), j))
            && r.h1@[l]@[j].v() == (ct.g2)(G2Idx::R2(true, leg_of_id(p, l), j)) by {
            lemma_alpha_sector(cc, r1_exp(p, dm, v, cc, leg_of_id(p, l), j));
            lemma_alpha_sector(cc, r2_exp(p, dm, cc, leg_of_id(p, l), j));
        }
        assert forall|l: int, j: int| 0 <= l < n_legs(p) && 0 <= j < n1 implies
            (#[trigger] r.h1@[l]@[j]).v() == (ct.g2)(G2Idx::R2(true, leg_of_id(p, l), j)) by {
            lemma_alpha_sector(cc, r2_exp(p, dm, cc, leg_of_id(p, l), j));
        }
        assert forall|l: int| 0 <= l < n_legs(p) implies (#[trigger] r.s@[l]).v() == (ct.g2)(G2Idx::SC(true, leg_of_id(p, l))) by {
            lemma_alpha_sector(cc, leg_scale(p, cc, leg_of_id(p, l)));
        }
        assert forall|c: int, jj: int| 0 <= c < n_cells(p) && 0 <= jj < p.j implies
            (#[trigger] r.b_quo@[idx2(c, p.j as int, jj)]).v() == (ct.g2)(G2Idx::QB(true, cell_of_rust(p, c), jj)) by {
            let cl = cell_of_rust(p, c);
            lemma_alpha_sector(cc, fdiv(fmul(fmul(gamma(p, cc, cl), peval(z_cell(dm, cl), cc.tau)), fpow(cc.tau, (p.delta * jj) as nat)), cc.zeta[0]));
            assert(0 <= idx2(c, p.j as int, jj) < n_cells(p) * p.j) by (nonlinear_arith) requires 0 <= c < n_cells(p), 0 <= jj < p.j;
        }
        assert forall|c: int, jj: int| 0 <= c < n_cells(p) && 0 <= jj < p.j2 implies
            (#[trigger] r.b_rem@[idx2(c, p.j2 as int, jj)]).v() == (ct.g2)(G2Idx::RB(true, cell_of_rust(p, c), jj)) by {
            let cl = cell_of_rust(p, c);
            lemma_alpha_sector(cc, fdiv(fmul(fmul(gamma(p, cc, cl), peval(dm.z0, cc.tau)), fpow(cc.tau, (p.delta2 * jj) as nat)), cc.zeta[1]));
            assert(0 <= idx2(c, p.j2 as int, jj) < n_cells(p) * p.j2) by (nonlinear_arith) requires 0 <= c < n_cells(p), 0 <= jj < p.j2;
        }
        assert forall|a: int, e: int| 0 <= a < 3 && 0 <= e < p.n - 1 implies
            (#[trigger] r.b_tie@[idx2(a, p.n - 1, e)]).v() == (ct.g2)(G2Idx::GM(true, a + 1, e)) by {
            lemma_alpha_sector(cc, fdiv(fmul(fmul(fmul(cc.pi, c_tie(cc, a + 1)), kummer_at_u(p, cc)), fpow(cc.ups, e as nat)), cc.zeta[2]));
            assert(0 <= idx2(a, p.n - 1, e) < 3 * (p.n - 1)) by (nonlinear_arith) requires 0 <= a < 3, 0 <= e < p.n - 1;
        }
        assert forall|i: int, e: int| 0 <= i < 5 && 0 <= e < 2 * p.n - 1 implies
            (#[trigger] r.b_cross@[idx2(i, 2 * p.n - 1, e)]).v() == (ct.g2)(G2Idx::GB(true, rust_cross_to_lean(i), e)) by {
            lemma_alpha_sector(cc, fdiv(fmul(fmul(cc.pi, cross_val(cc, rust_cross_to_lean(i))), fpow(cc.ups, e as nat)), cc.zeta[2]));
            assert(0 <= idx2(i, 2 * p.n - 1, e) < 5 * (2 * p.n - 1)) by (nonlinear_arith) requires 0 <= i < 5, 0 <= e < 2 * p.n - 1;
        }
    }
    r
}

/// The left rows of coordinate `coord` (Rust: `left_elem` for all `k1`, `i`).
fn left_rows(alg: &EncAlg, coord: usize, Ghost(dm): Ghost<SpecQap>, Ghost(v): Ghost<Forms>) -> (r: Vec<Vec<Fr>>)
    requires alg.inv(), alg.ok(dm, v),
    ensures
        rows_ok(r@, alg.prm.k1 as int, alg.prm.n_vars + 1, |k1: int, i: int| g1_exp(alg.p(), dm, alg.cv(), left_idx(coord, k1, i))),
{
    let mut r: Vec<Vec<Fr>> = Vec::new();
    let mut k: usize = 0;
    while k < alg.prm.k1
        invariant
            alg.inv(), alg.ok(dm, v), k <= alg.prm.k1,
            rows_ok(r@, k as int, alg.prm.n_vars + 1, |k1: int, i: int| g1_exp(alg.p(), dm, alg.cv(), left_idx(coord, k1, i))),
        decreases alg.prm.k1 - k,
    {
        r.push(alg.left_row(coord, k));
        k += 1;
    }
    r
}

/// `Enc` over the exponent model (Figure 9; Rust: `encrypt_into`), with all
/// coins as inputs. It returns the ciphertext and `kappa`, or `None` if the
/// system is not in shape or `tau` is a point of the QAP (Rust draws `tau` again).
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub fn enc_exponents<F: Fn(usize) -> VConstraint>(prm: &Prm, q: &Qap, get: &F, Ghost(sys): Ghost<SpecSystem>,
    mat: &Matrix, Ghost(a): Ghost<FormMat>, c: EncCoins) -> (r: Option<(CtE, Fr)>)
    requires
        inst_ok(*prm, *q, *mat, a), gives(get, sys, q.n_c as nat, (q.n_vars + 1) as nat), c.wf(prm.n_vars + 1),
    ensures
        match r {
            Some((ct, k)) => {
                &&& ct_ok(prm.sp(), ct, enc_exp(prm.sp(), q.spec_qap(sys), forms_of(prm.sp(), a), c.sv()))
                &&& k.wf() && k.v() == kappa(prm.sp(), q.spec_qap(sys), c.sv())
            },
            None => true,
        },
        in_shape(prm.sp(), sys) && valid_coins(prm.sp(), q.spec_qap(sys), c.sv()) ==> r is Some,
{
    let ghost p = prm.sp();
    let ghost dm = q.spec_qap(sys);
    let ghost v = forms_of(p, a);
    let ghost cc = c.sv();
    proof {
        lemma_shape_bridge(p, q.sp(), dm, sys, seq![]);
        lemma_spec_qap(*q, sys);
        if in_shape(p, sys) && valid_coins(p, dm, cc) {
            assert(point_seq(p, dm.pts) =~= point_seq(q.sp(), q.pts(sys)));
            lemma_tau_ok(*q, sys, c.tau.v());
        }
    }
    // Line 6: the forms at the three points.
    let (x_m, x_o, x_p) = subst_points(prm, &c.ups);
    let z_m = forms_subst(mat, &x_m, prm.n_vars);
    let z_o = forms_subst(mat, &x_o, prm.n_vars);
    let z_p = forms_subst(mat, &x_p, prm.n_vars);
    // Line 8: A_i(tau), B_i(tau).
    let (a_tau, b_tau) = match q.ab_at(get, Ghost(sys), &c.tau) {
        None => { return None; },
        Some(t) => t,
    };
    proof {
        lemma_qap_basic(q);
        lemma_qap_facts(q);
        if c.tau.v() == q.rho.v() {
            crate::math::interp::lemma_fprod_zero(q.d as nat, |k: int| fsub(c.tau.v(), q.dom.pt(0 + k)), q.d - 1);
            lemma_q_pos();
            lemma_small_mod(0, Q() as nat);
        }
    }
    let l_rho = q.l_rho(&c.tau);
    let z_tau = q.z(&c.tau);
    let z0_tau = q.z0(&c.tau);
    let pb = EncPub { a_tau, b_tau, z_m, z_o, z_p, l_rho, z_tau, z0_tau, rho: q.rho };
    proof {
        lemma_qap_basic(q);
        assert(pb.wf(prm.n_vars + 1)) by {
            assert(wfs(pb.a_tau@)) by { assert(crate::ntt::all_wf(pb.a_tau@)); }
            assert(wfs(pb.b_tau@)) by { assert(crate::ntt::all_wf(pb.b_tau@)); }
        }
        lemma_pub_matches(*prm, *q, sys, *mat, a, c, pb, x_m.v(), x_o.v(), x_p.v());
    }
    let alpha = c.alpha;
    let alg = EncAlg::new(*prm, c, pb);
    assert(alg.ok(dm, v));
    let kappa = alg.kappa();
    // ct_1.
    let f0 = left_rows(&alg, 0, Ghost(dm), Ghost(v));
    let f1 = left_rows(&alg, 1, Ghost(dm), Ghost(v));
    let p_quo = alg.p_quo();
    let p_rem = alg.p_rem();
    let y = alg.y_col();
    // ct_2 and ct_2^alpha.
    let c2 = enc_ct2(&alg, Ghost(dm), Ghost(v));
    let c2a = alpha_ct2(&c2, &alpha, Ghost(p), Ghost(dm), Ghost(v), Ghost(cc));
    // Line 10: K^alpha.
    let gt = fr::mul(&alpha, &kappa);
    let ct = CtE { f0, f1, p_quo, p_rem, y, c2, c2a, gt };
    proof {
        let ect = enc_exp(p, dm, v, cc);
        assert(rows_ok(ct.f0@, p.k1 as int, (p.n_vars + 1) as int, |k1: int, i: int| (ect.g1)(G1Idx::L1(k1, i))));
        assert(rows_ok(ct.f1@, p.k1 as int, (p.n_vars + 1) as int, |k1: int, i: int| (ect.g1)(G1Idx::L2(k1, i))));
        assert(vec_ok(ct.p_rem@, n_rem(p) as int, |i: int| (ect.g1)(G1Idx::RP(rem_k(p.nu as int, i)))));
    }
    Some((ct, kappa))
}

// ---------------------------------------------------------------------------
// Dec: sums over the ciphertext.
// ---------------------------------------------------------------------------

/// `sum_i [w_i] row_i`, that is `sum_i x_i row_i` (Rust: `g1_select_sum`, `g2_select_sum`).
fn sel_sum(row: &Vec<Fr>, w: &Vec<bool>) -> (r: Fr)
    requires row.len() == w.len(), wfs(row@),
    ensures r.wf(), r.v() == fsum(w.len() as nat, |i: int| fmul(coef(bvec(w@), i), row@[i].v())),
{
    let mut acc = fr::zero();
    let mut i: usize = 0;
    proof { lemma_q_pos(); lemma_small_mod(0, Q() as nat); lemma_small_mod(1, Q() as nat); }
    while i < row.len()
        invariant
            i <= row.len(), row.len() == w.len(), wfs(row@), acc.wf(),
            acc.v() == fsum(i as nat, |k: int| fmul(coef(bvec(w@), k), row@[k].v())),
        decreases row.len() - i,
    {
        proof {
            crate::ext::lemma_fr_canon(row@[i as int]);
            crate::ext::lemma_fr_canon(acc);
            lemma_canon_mod(row@[i as int].v());
            lemma_canon_mod(acc.v());
            assert(1 * row@[i as int].v() == row@[i as int].v());
            assert(0 * row@[i as int].v() == 0);
        }
        if w[i] {
            acc = fr::add(&acc, &row[i]);
        }
        i += 1;
    }
    acc
}

/// `sum_i a_i b_i` (Rust: `g1_msm`, `g2_msm`, `pairing_sum` over exponents).
fn dotv(a: &Vec<Fr>, b: &Vec<Fr>) -> (r: Fr)
    requires a.len() == b.len(), wfs(a@), wfs(b@),
    ensures r.wf(), r.v() == fsum(a.len() as nat, |i: int| fmul(a@[i].v(), b@[i].v())),
{
    let mut acc = fr::zero();
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(), a.len() == b.len(), wfs(a@), wfs(b@), acc.wf(),
            acc.v() == fsum(i as nat, |k: int| fmul(a@[k].v(), b@[k].v())),
        decreases a.len() - i,
    {
        acc = fr::add(&acc, &fr::mul(&a[i], &b[i]));
        i += 1;
    }
    acc
}

/// `a w + e < na w` for `a < na`, `e < w`.
proof fn lemma_idx2_lt(a: int, w: int, e: int, na: int)
    requires 0 <= a < na, 0 <= e < w,
    ensures 0 <= idx2(a, w, e) < na * w, a * w + w <= na * w,
{
    assert((a + 1) * w <= na * w) by (nonlinear_arith) requires a + 1 <= na, w > 0;
    assert(a * w >= 0) by (nonlinear_arith) requires a >= 0, w > 0;
    assert((a + 1) * w == a * w + w) by (nonlinear_arith);
    assert(idx2(a, w, e) == a * w + e);
}

/// The sums of `ct_1` that `Comb` needs (Rust: `Sums`).
pub struct SumsE {
    pub fl0: Vec<Fr>,
    pub fl1: Vec<Fr>,
    pub p_key: Vec<Fr>,
    pub p_oth: Vec<Fr>,
    pub p_rem: Vec<Fr>,
    pub y_w: Fr,
}

/// `sums` holds the spec sums of `ct` for `x`, `xi`, and the quotients.
pub open spec fn sums_ok(p: SpecParams, sm: SumsE, ct: ExpCt, x: Seq<int>, xi: Seq<int>, hk: Seq<int>, ho: Seq<int>, rw: Seq<int>) -> bool {
    &&& vec_ok(sm.fl0@, n_legs(p) as int, |l: int| rc_fleg(p, ct, x, xi, 0, l))
    &&& vec_ok(sm.fl1@, n_legs(p) as int, |l: int| rc_fleg(p, ct, x, xi, 1, l))
    &&& vec_ok(sm.p_key@, p.j as int, |j: int| rc_pq(p, ct, hk, j))
    &&& vec_ok(sm.p_oth@, p.j as int, |j: int| rc_pq(p, ct, ho, j))
    &&& vec_ok(sm.p_rem@, p.j2 as int, |j: int| rc_pr(p, ct, rw, j))
    &&& sm.y_w.wf() && sm.y_w.v() == rc_y(p, ct, x)
}

/// `F^k1_w` for all `k1`, one coordinate (Rust: `f_k1`).
fn left_sums(rows: &Vec<Vec<Fr>>, w: &Vec<bool>, Ghost(p): Ghost<SpecParams>, Ghost(ct): Ghost<ExpCt>, Ghost(coord): Ghost<int>) -> (r: Vec<Fr>)
    requires
        w.len() == p.n_vars + 1,
        rows_ok(rows@, p.k1 as int, (p.n_vars + 1) as int, |k1: int, i: int| (ct.g1)(lidx(coord, k1, i))),
    ensures vec_ok(r@, p.k1 as int, |k1: int| rc_f(p, ct, bvec(w@), coord, k1)),
{
    let mut r: Vec<Fr> = Vec::new();
    let mut k: usize = 0;
    while k < rows.len()
        invariant
            k <= rows.len(), rows.len() == p.k1, w.len() == p.n_vars + 1, r.len() == k, wfs(r@),
            rows_ok(rows@, p.k1 as int, (p.n_vars + 1) as int, |k1: int, i: int| (ct.g1)(lidx(coord, k1, i))),
            forall|kk: int| 0 <= kk < k ==> (#[trigger] r@[kk]).v() == rc_f(p, ct, bvec(w@), coord, kk),
        decreases rows.len() - k,
    {
        let t = sel_sum(&rows[k], w);
        proof {
            let x = bvec(w@);
            let kk = k as int;
            lemma_fsum_ext(p.n_vars + 1, |i: int| fmul(coef(x, i), rows@[kk]@[i].v()),
                |i: int| fmul(coef(x, i), (ct.g1)(lidx(coord, kk, i))));
        }
        r.push(t);
        k += 1;
    }
    r
}

/// `F^leg_w` for all legs, one coordinate (Rust: `f_leg`, with `f_leg_scalars`).
fn leg_sums(prm: &Prm, xi: &Vec<Fr>, fk: &Vec<Fr>, Ghost(ct): Ghost<ExpCt>, Ghost(x): Ghost<Seq<int>>, Ghost(coord): Ghost<int>) -> (r: Vec<Fr>)
    requires
        prm.wf(), xi.len() == prm.k1 * (3 * prm.k2), wfs(xi@),
        vec_ok(fk@, prm.k1 as int, |k1: int| rc_f(prm.sp(), ct, x, coord, k1)),
    ensures vec_ok(r@, n_legs(prm.sp()) as int, |l: int| rc_fleg(prm.sp(), ct, x, vals(xi@), coord, l)),
{
    let ghost p = prm.sp();
    let grid = Grid { k1: prm.k1, k2: prm.k2 };
    let nl = 3 * prm.k2;
    let mut r: Vec<Fr> = Vec::new();
    let mut l: usize = 0;
    while l < nl
        invariant
            prm.wf(), p == prm.sp(), grid == prm.grid(), nl == 3 * prm.k2, l <= nl, r.len() == l, wfs(r@),
            xi.len() == prm.k1 * (3 * prm.k2), wfs(xi@),
            vec_ok(fk@, prm.k1 as int, |k1: int| rc_f(p, ct, x, coord, k1)),
            forall|ll: int| 0 <= ll < l ==> (#[trigger] r@[ll]).v() == rc_fleg(p, ct, x, vals(xi@), coord, ll),
        decreases nl - l,
    {
        let sc = f_leg_scalars(&grid, xi, l);
        let t = dotv(&sc, fk);
        proof {
            let li = l as int;
            assert(grid.fits(p));
            lemma_fsum_ext(p.k1, |i: int| fmul(sc@[i].v(), fk@[i].v()),
                |k1: int| fmul(coef(vals(xi@), rust_cell(p, k1, li)), rc_f(p, ct, x, coord, k1)));
        }
        r.push(t);
        l += 1;
    }
    r
}

/// `P_j` for all `j < J` (Rust: `p_key`, `p_oth`, with `chunk`).
fn quo_sums(prm: &Prm, h: &Vec<Fr>, p_quo: &Vec<Fr>, Ghost(ct): Ghost<ExpCt>) -> (r: Vec<Fr>)
    requires
        prm.wf(), wfs(h@), prm.j * prm.delta + 1 < BND(),
        vec_ok(p_quo@, prm.delta as int, |a: int| (ct.g1)(G1Idx::QP(a))),
    ensures vec_ok(r@, prm.j as int, |j: int| rc_pq(prm.sp(), ct, vals(h@), j)),
{
    let ghost p = prm.sp();
    let mut r: Vec<Fr> = Vec::new();
    let mut j: usize = 0;
    while j < prm.j
        invariant
            prm.wf(), p == prm.sp(), wfs(h@), prm.j * prm.delta + 1 < BND(), j <= prm.j, r.len() == j, wfs(r@),
            vec_ok(p_quo@, prm.delta as int, |a: int| (ct.g1)(G1Idx::QP(a))),
            forall|jj: int| 0 <= jj < j ==> (#[trigger] r@[jj]).v() == rc_pq(p, ct, vals(h@), jj),
        decreases prm.j - j,
    {
        proof {
            assert(j * prm.delta + prm.delta <= prm.j * prm.delta) by (nonlinear_arith) requires j < prm.j;
        }
        let base = j * prm.delta;
        let cs = chunk(h, base, prm.delta);
        let t = dotv(&cs, p_quo);
        proof {
            let ji = j as int;
            lemma_fsum_ext(p.delta, |i: int| fmul(cs@[i].v(), p_quo@[i].v()),
                |a: int| fmul(coef(vals(h@), ji * p.delta + a), (ct.g1)(G1Idx::QP(a))));
        }
        r.push(t);
        j += 1;
    }
    r
}

/// `P^rem_j` for all `j < J'` (Rust: `p_rem`, with `rem_chunk`).
fn rem_sums(prm: &Prm, rw: &Vec<Fr>, p_rem: &Vec<Fr>, Ghost(ct): Ghost<ExpCt>) -> (r: Vec<Fr>)
    requires
        prm.wf(), wfs(rw@), prm.j2 * prm.delta2 + 2 * n_rem(prm.sp()) + 1 < BND(),
        vec_ok(p_rem@, n_rem(prm.sp()) as int, |i: int| (ct.g1)(G1Idx::RP(rem_k(prm.nu as int, i)))),
    ensures vec_ok(r@, prm.j2 as int, |j: int| rc_pr(prm.sp(), ct, vals(rw@), j)),
{
    let ghost p = prm.sp();
    let nr = p_rem.len();
    let mut r: Vec<Fr> = Vec::new();
    let mut j: usize = 0;
    while j < prm.j2
        invariant
            prm.wf(), p == prm.sp(), wfs(rw@), prm.j2 * prm.delta2 + 2 * n_rem(p) + 1 < BND(), nr == n_rem(p),
            j <= prm.j2, r.len() == j, wfs(r@),
            vec_ok(p_rem@, n_rem(p) as int, |i: int| (ct.g1)(G1Idx::RP(rem_k(prm.nu as int, i)))),
            forall|jj: int| 0 <= jj < j ==> (#[trigger] r@[jj]).v() == rc_pr(p, ct, vals(rw@), jj),
        decreases prm.j2 - j,
    {
        proof {
            assert(j * prm.delta2 <= prm.j2 * prm.delta2) by (nonlinear_arith) requires j <= prm.j2;
        }
        let cs = rem_chunk(rw, j, prm.delta2, prm.nu, 0, nr);
        let t = dotv(&cs, p_rem);
        proof {
            let ji = j as int;
            lemma_fsum_ext(n_rem(p), |i: int| fmul(cs@[i].v(), p_rem@[i].v()),
                |i: int| fmul(coef(vals(rw@), ji * p.delta2 + rem_k(p.nu as int, i)), (ct.g1)(G1Idx::RP(rem_k(p.nu as int, i)))));
        }
        r.push(t);
        j += 1;
    }
    r
}

/// The main pairs of `comb`: `sum_leg e(F^leg_w, H^leg_w)`.
fn comb_main_e(prm: &Prm, c2: &Ct2E, sm: &SumsE, w: &Vec<bool>, Ghost(ct): Ghost<ExpCt>, Ghost(sg): Ghost<bool>, Ghost(xi): Ghost<Seq<int>>,
    Ghost(hk): Ghost<Seq<int>>, Ghost(ho): Ghost<Seq<int>>, Ghost(rw): Ghost<Seq<int>>) -> (r: Fr)
    requires
        prm.wf(), w.len() == prm.n_vars + 1, ct2_ok(prm.sp(), *c2, ct, sg), sums_ok(prm.sp(), *sm, ct, bvec(w@), xi, hk, ho, rw),
    ensures r.wf(), r.v() == rc_main(prm.sp(), ct, sg, bvec(w@), xi),
{
    let ghost p = prm.sp();
    let ghost x = bvec(w@);
    let nl = 3 * prm.k2;
    let mut acc = fr::zero();
    let mut l: usize = 0;
    while l < nl
        invariant
            prm.wf(), p == prm.sp(), x == bvec(w@), w.len() == prm.n_vars + 1, nl == 3 * prm.k2, l <= nl,
            ct2_ok(p, *c2, ct, sg), sums_ok(p, *sm, ct, x, xi, hk, ho, rw), acc.wf(),
            acc.v() == fsum(l as nat, |leg: int| fadd(
                fmul(rc_fleg(p, ct, x, xi, 0, leg), rc_h(p, ct, sg, x, 0, leg)),
                fmul(rc_fleg(p, ct, x, xi, 1, leg), rc_h(p, ct, sg, x, 1, leg)))),
        decreases nl - l,
    {
        let h0 = sel_sum(&c2.h0[l], w);
        let h1 = sel_sum(&c2.h1[l], w);
        proof {
            let li = l as int;
            lemma_fsum_ext(p.n_vars + 1, |i: int| fmul(coef(x, i), c2.h0@[li]@[i].v()),
                |j: int| fmul(coef(x, j), (ct.g2)(ridx(sg, 0, leg_of_id(p, li), j))));
            lemma_fsum_ext(p.n_vars + 1, |i: int| fmul(coef(x, i), c2.h1@[li]@[i].v()),
                |j: int| fmul(coef(x, j), (ct.g2)(ridx(sg, 1, leg_of_id(p, li), j))));
        }
        let t = fr::add(&fr::mul(&sm.fl0[l], &h0), &fr::mul(&sm.fl1[l], &h1));
        acc = fr::add(&acc, &t);
        l += 1;
    }
    acc
}

/// The quotient pairs of `comb`.
fn comb_quo_e(prm: &Prm, c2: &Ct2E, sm: &SumsE, xi: &Vec<Fr>, w: &Vec<bool>, Ghost(ct): Ghost<ExpCt>, Ghost(sg): Ghost<bool>,
    Ghost(hk): Ghost<Seq<int>>, Ghost(ho): Ghost<Seq<int>>, Ghost(rw): Ghost<Seq<int>>) -> (r: Fr)
    requires
        prm.wf(), xi.len() == prm.k1 * (3 * prm.k2), wfs(xi@),
        ct2_ok(prm.sp(), *c2, ct, sg), sums_ok(prm.sp(), *sm, ct, bvec(w@), vals(xi@), hk, ho, rw),
    ensures r.wf(), r.v() == rc_quo(prm.sp(), ct, sg, vals(xi@), hk, ho),
{
    let ghost p = prm.sp();
    let ghost vxi = vals(xi@);
    let nc = prm.k1 * (3 * prm.k2);
    let jn = prm.j;
    proof { lemma_prm_n(prm); }
    let mut acc = fr::zero();
    let mut j: usize = 0;
    while j < jn
        invariant
            prm.wf(), p == prm.sp(), vxi == vals(xi@), nc == prm.k1 * (3 * prm.k2), nc == n_cells(p), jn == prm.j, j <= jn,
            nc * jn < BND(), nc >= 1,
            xi.len() == nc, wfs(xi@), ct2_ok(p, *c2, ct, sg), sums_ok(p, *sm, ct, bvec(w@), vxi, hk, ho, rw), acc.wf(),
            acc.v() == fsum(j as nat, |jj: int| fadd(
                fmul(rc_pq(p, ct, hk, jj), fmul(fneg(coef(vxi, 0)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, 0), jj)))),
                fmul(rc_pq(p, ct, ho, jj), fsum((n_cells(p) - 1) as nat, |c: int|
                    fmul(fneg(coef(vxi, c + 1)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, c + 1), jj))))))),
        decreases jn - j,
    {
        let ghost ji = j as int;
        // Cells 1 .. n_cells.
        let mut inner = fr::zero();
        let mut c: usize = 0;
        while c + 1 < nc
            invariant
                prm.wf(), p == prm.sp(), vxi == vals(xi@), nc == n_cells(p), jn == prm.j, j < jn, ji == j, nc * jn < BND(), nc >= 1,
                c + 1 <= nc, xi.len() == nc, wfs(xi@), ct2_ok(p, *c2, ct, sg), inner.wf(),
                inner.v() == fsum(c as nat, |cc: int| fmul(fneg(coef(vxi, cc + 1)), (ct.g2)(G2Idx::QB(sg, cell_of_rust(p, cc + 1), ji)))),
            decreases nc - c,
        {
            proof { lemma_idx2_lt(c as int + 1, jn as int, ji, nc as int); }
            let b = c2.b_quo[(c + 1) * jn + j];
            proof { assert(c2.b_quo@[idx2(c as int + 1, jn as int, ji)] == b); }
            inner = fr::add(&inner, &fr::mul(&fr::neg(&xi[c + 1]), &b));
            c += 1;
        }
        proof { lemma_idx2_lt(0, jn as int, ji, nc as int); }
        let b0 = c2.b_quo[j];
        proof { assert(c2.b_quo@[idx2(0, jn as int, ji)] == b0); }
        let t1 = fr::mul(&sm.p_key[j], &fr::mul(&fr::neg(&xi[0]), &b0));
        let t2 = fr::mul(&sm.p_oth[j], &inner);
        acc = fr::add(&acc, &fr::add(&t1, &t2));
        j += 1;
    }
    acc
}

/// The remainder pairs of `comb`.
fn comb_rem_e(prm: &Prm, c2: &Ct2E, sm: &SumsE, xi: &Vec<Fr>, w: &Vec<bool>, Ghost(ct): Ghost<ExpCt>, Ghost(sg): Ghost<bool>,
    Ghost(hk): Ghost<Seq<int>>, Ghost(ho): Ghost<Seq<int>>, Ghost(rw): Ghost<Seq<int>>) -> (r: Fr)
    requires
        prm.wf(), xi.len() == prm.k1 * (3 * prm.k2), wfs(xi@),
        ct2_ok(prm.sp(), *c2, ct, sg), sums_ok(prm.sp(), *sm, ct, bvec(w@), vals(xi@), hk, ho, rw),
    ensures r.wf(), r.v() == rc_rem(prm.sp(), ct, sg, vals(xi@), rw),
{
    let ghost p = prm.sp();
    let ghost vxi = vals(xi@);
    let nc = prm.k1 * (3 * prm.k2);
    let jn = prm.j2;
    proof { lemma_prm_n(prm); }
    let mut acc = fr::zero();
    let mut j: usize = 0;
    while j < jn
        invariant
            prm.wf(), p == prm.sp(), vxi == vals(xi@), nc == n_cells(p), jn == prm.j2, j <= jn, nc * jn < BND(),
            xi.len() == nc, wfs(xi@), ct2_ok(p, *c2, ct, sg), sums_ok(p, *sm, ct, bvec(w@), vxi, hk, ho, rw), acc.wf(),
            acc.v() == fsum(j as nat, |jj: int| fmul(rc_pr(p, ct, rw, jj), fsum(n_cells(p), |c: int|
                fmul(fneg(coef(vxi, c)), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, c), jj)))))),
        decreases jn - j,
    {
        let ghost ji = j as int;
        let mut inner = fr::zero();
        let mut c: usize = 0;
        while c < nc
            invariant
                prm.wf(), p == prm.sp(), vxi == vals(xi@), nc == n_cells(p), jn == prm.j2, j < jn, ji == j, nc * jn < BND(),
                c <= nc, xi.len() == nc, wfs(xi@), ct2_ok(p, *c2, ct, sg), inner.wf(),
                inner.v() == fsum(c as nat, |cc: int| fmul(fneg(coef(vxi, cc)), (ct.g2)(G2Idx::RB(sg, cell_of_rust(p, cc), ji)))),
            decreases nc - c,
        {
            proof { lemma_idx2_lt(c as int, jn as int, ji, nc as int); }
            let b = c2.b_rem[c * jn + j];
            proof { assert(c2.b_rem@[idx2(c as int, jn as int, ji)] == b); }
            inner = fr::add(&inner, &fr::mul(&fr::neg(&xi[c]), &b));
            c += 1;
        }
        acc = fr::add(&acc, &fr::mul(&sm.p_rem[j], &inner));
        j += 1;
    }
    acc
}

/// Cancellation base `k` of Rust's `b_canc` (`b_tie`, then `b_cross`).
proof fn lemma_bc(p: SpecParams, c2: Ct2E, ct: ExpCt, sg: bool, k: int)
    requires ct2_ok(p, c2, ct, sg), p.n >= 2, 0 <= k < n_canc(p),
    ensures
        k < 3 * (p.n - 1) ==> c2.b_tie@[k].v() == rc_bc(p, ct, sg, k),
        k >= 3 * (p.n - 1) ==> c2.b_cross@[k - 3 * (p.n - 1)].v() == rc_bc(p, ct, sg, k),
{
    let n1 = (p.n - 1) as int;
    let n2 = (2 * p.n - 1) as int;
    if k < 3 * n1 {
        lemma_fundamental_div_mod(k, n1);
        lemma_mod_pos_bound(k, n1);
        lemma_div_pos_is_pos(k, n1);
        lemma_multiply_divide_lt(k, n1, 3);
        assert(idx2(k / n1, n1, k % n1) == k) by (nonlinear_arith) requires k == n1 * (k / n1) + k % n1;
    } else {
        let kk = k - 3 * n1;
        lemma_fundamental_div_mod(kk, n2);
        lemma_mod_pos_bound(kk, n2);
        lemma_div_pos_is_pos(kk, n2);
        assert(kk < 5 * n2);
        lemma_multiply_divide_lt(kk, n2, 5);
        assert(idx2(kk / n2, n2, kk % n2) == kk) by (nonlinear_arith) requires kk == n2 * (kk / n2) + kk % n2;
    }
}

/// The cancellation pair of `comb`.
fn comb_canc_e(prm: &Prm, c2: &Ct2E, sm: &SumsE, bws: &Vec<Fr>, w: &Vec<bool>, Ghost(ct): Ghost<ExpCt>, Ghost(sg): Ghost<bool>,
    Ghost(xi): Ghost<Seq<int>>, Ghost(hk): Ghost<Seq<int>>, Ghost(ho): Ghost<Seq<int>>, Ghost(rw): Ghost<Seq<int>>) -> (r: Fr)
    requires
        prm.wf(), bws.len() == n_canc(prm.sp()), wfs(bws@),
        ct2_ok(prm.sp(), *c2, ct, sg), sums_ok(prm.sp(), *sm, ct, bvec(w@), xi, hk, ho, rw),
    ensures r.wf(), r.v() == rc_canc(prm.sp(), ct, sg, bvec(w@), vals(bws@)),
{
    let ghost p = prm.sp();
    proof { lemma_prm_n(prm); }
    let nt = 3 * (prm.n - 1);
    let nb = bws.len();
    let mut acc = fr::zero();
    let mut k: usize = 0;
    while k < nb
        invariant
            prm.wf(), p == prm.sp(), prm.n >= 2, nt == 3 * (p.n - 1), nb == n_canc(p), nb == bws.len(), k <= nb, wfs(bws@),
            ct2_ok(p, *c2, ct, sg), acc.wf(),
            acc.v() == fsum(k as nat, |kk: int| fmul(fneg(coef(vals(bws@), kk)), rc_bc(p, ct, sg, kk))),
        decreases nb - k,
    {
        proof { lemma_bc(p, *c2, ct, sg, k as int); }
        let b = if k < nt { c2.b_tie[k] } else { c2.b_cross[k - nt] };
        acc = fr::add(&acc, &fr::mul(&fr::neg(&bws[k]), &b));
        k += 1;
    }
    fr::mul(&sm.y_w, &acc)
}

/// `Psi` of `comb`: `sum_leg e(F^leg_w, S^leg)`.
fn comb_psi_e(prm: &Prm, c2: &Ct2E, sm: &SumsE, w: &Vec<bool>, Ghost(ct): Ghost<ExpCt>, Ghost(sg): Ghost<bool>,
    Ghost(xi): Ghost<Seq<int>>, Ghost(hk): Ghost<Seq<int>>, Ghost(ho): Ghost<Seq<int>>, Ghost(rw): Ghost<Seq<int>>) -> (r: Fr)
    requires prm.wf(), ct2_ok(prm.sp(), *c2, ct, sg), sums_ok(prm.sp(), *sm, ct, bvec(w@), xi, hk, ho, rw),
    ensures r.wf(), r.v() == rc_psi(prm.sp(), ct, sg, bvec(w@), xi),
{
    let ghost p = prm.sp();
    let ghost x = bvec(w@);
    let nl = 3 * prm.k2;
    let mut acc = fr::zero();
    let mut l: usize = 0;
    while l < nl
        invariant
            prm.wf(), p == prm.sp(), x == bvec(w@), nl == 3 * prm.k2, l <= nl,
            ct2_ok(p, *c2, ct, sg), sums_ok(p, *sm, ct, x, xi, hk, ho, rw), acc.wf(),
            acc.v() == fsum(l as nat, |leg: int| fmul(rc_fleg(p, ct, x, xi, 0, leg), (ct.g2)(G2Idx::SC(sg, leg_of_id(p, leg))))),
        decreases nl - l,
    {
        acc = fr::add(&acc, &fr::mul(&sm.fl0[l], &c2.s[l]));
        l += 1;
    }
    acc
}

/// `Comb(ct_2)` (Figure 10; Rust: `comb`): `(Lambda, Psi)` in Rust's factored form.
fn comb_e(prm: &Prm, c2: &Ct2E, sm: &SumsE, xi: &Vec<Fr>, bws: &Vec<Fr>, w: &Vec<bool>, Ghost(ct): Ghost<ExpCt>, Ghost(sg): Ghost<bool>,
    Ghost(hk): Ghost<Seq<int>>, Ghost(ho): Ghost<Seq<int>>, Ghost(rw): Ghost<Seq<int>>) -> (r: (Fr, Fr))
    requires
        prm.wf(), w.len() == prm.n_vars + 1, xi.len() == prm.k1 * (3 * prm.k2), wfs(xi@),
        bws.len() == n_canc(prm.sp()), wfs(bws@),
        ct2_ok(prm.sp(), *c2, ct, sg), sums_ok(prm.sp(), *sm, ct, bvec(w@), vals(xi@), hk, ho, rw),
    ensures
        r.0.wf(), r.1.wf(),
        r.0.v() == rc_lambda(prm.sp(), ct, sg, bvec(w@), vals(xi@), hk, ho, rw, vals(bws@)),
        r.1.v() == rc_psi(prm.sp(), ct, sg, bvec(w@), vals(xi@)),
{
    let mn = comb_main_e(prm, c2, sm, w, Ghost(ct), Ghost(sg), Ghost(vals(xi@)), Ghost(hk), Ghost(ho), Ghost(rw));
    let qu = comb_quo_e(prm, c2, sm, xi, w, Ghost(ct), Ghost(sg), Ghost(hk), Ghost(ho), Ghost(rw));
    let re = comb_rem_e(prm, c2, sm, xi, w, Ghost(ct), Ghost(sg), Ghost(hk), Ghost(ho), Ghost(rw));
    let ca = comb_canc_e(prm, c2, sm, bws, w, Ghost(ct), Ghost(sg), Ghost(vals(xi@)), Ghost(hk), Ghost(ho), Ghost(rw));
    let ps = comb_psi_e(prm, c2, sm, w, Ghost(ct), Ghost(sg), Ghost(vals(xi@)), Ghost(hk), Ghost(ho), Ghost(rw));
    (fr::add(&fr::add(&fr::add(&mn, &qu), &re), &ca), ps)
}

// ---------------------------------------------------------------------------
// Dec.
// ---------------------------------------------------------------------------

/// `100 g^2 (N + 4)` fits in `u128`, so the cap exists (`Params::new` checks it).
pub open spec fn cap_fits(p: SpecParams) -> bool {
    100 * p.g * p.g * (p.n_vars + 4) <= u128::MAX
}

/// The cap of Rust's search: `min(B, ceil(10 g sqrt(N + 4)))`.
pub open spec fn the_cap(p: SpecParams) -> int {
    choose|c: int| is_search_cap(p, c)
}

/// An optional field element as an optional value.
pub open spec fn opt_v(r: Option<Fr>) -> Option<int> {
    match r {
        Some(k) => Some(k.v()),
        None => None,
    }
}

/// The cap is unique.
proof fn lemma_cap_unique(p: SpecParams, c: int)
    requires is_search_cap(p, c),
    ensures the_cap(p) == c,
{
    let b = t_bound(p) as int;
    let s = 100 * p.g * p.g * (p.n_vars + 4);
    let c2 = the_cap(p);
    assert(is_search_cap(p, c2));
    let r1 = choose|r: int| #![trigger r * r] 0 <= r && r * r >= s && (r == 0 || (r - 1) * (r - 1) < s)
        && c == if b <= r { b } else { r };
    let r2 = choose|r: int| #![trigger r * r] 0 <= r && r * r >= s && (r == 0 || (r - 1) * (r - 1) < s)
        && c2 == if b <= r { b } else { r };
    if r1 < r2 {
        assert((r2 - 1) * (r2 - 1) >= r1 * r1) by (nonlinear_arith) requires 0 <= r1 <= r2 - 1;
        assert(s >= 0) by (nonlinear_arith) requires s == 100 * p.g * p.g * (p.n_vars + 4);
    }
    if r2 < r1 {
        assert((r1 - 1) * (r1 - 1) >= r2 * r2) by (nonlinear_arith) requires 0 <= r2 <= r1 - 1;
        assert(s >= 0) by (nonlinear_arith) requires s == 100 * p.g * p.g * (p.n_vars + 4);
    }
}

/// A solution of the search lies in `[-bound, bound]`.
proof fn lemma_search_range(h: int, ps: int, bound: int, t: int)
    requires bound >= 0, canon(ps), 2 * bound + 1 < Q(), rust_search(h, ps, bound) == Some(t),
    ensures -bound <= t <= bound,
{
    lemma_canon_mod(ps);
    if ps != 0 {
        let t1 = choose|t1: int| -bound <= t1 <= bound && #[trigger] solves(h, ps, t1);
        crate::search::lemma_result_some(h, ps, bound, t1);
    }
}

/// `|c_w| < 2^100` for the sizes of `Prm::wf`.
proof fn lemma_center_bound(p: SpecParams, weight: int)
    requires p.n_vars < 0x1000_0000, p.g < 0x1_0000_0000_0000_0000, 0 <= weight <= p.n_vars,
    ensures -0x10_0000_0000_0000_0000_0000_0000 < rust_center(p, weight) < 0x10_0000_0000_0000_0000_0000_0000,
{
    let n = p.n_vars as int;
    let g = p.g as int;
    let a = n * (g + 1) + 1;
    let m = 0x1_0000_0000_0000_0000_0000_0000int;
    assert(0 <= a < m) by (nonlinear_arith) requires a == n * (g + 1) + 1, 0 <= n < 0x1000_0000, 0 <= g < 0x1_0000_0000_0000_0000, m == 0x1_0000_0000_0000_0000_0000_0000int;
    let bb = (g + 3) * (2 + 2 * weight - n);
    assert(-m <= bb <= m) by (nonlinear_arith)
        requires bb == (g + 3) * (2 + 2 * weight - n), 0 <= n < 0x1000_0000, 0 <= g < 0x1_0000_0000_0000_0000, 0 <= weight <= n,
            m == 0x1_0000_0000_0000_0000_0000_0000int;
    lemma_div_is_ordered(0, a, 2);
    lemma_div_is_ordered(a, m, 2);
    lemma_div_is_ordered(-m, bb, 4);
    lemma_div_is_ordered(bb, m, 4);
    assert(((p.n_vars * (p.g + 1) + 1) as int) == a);
}

/// The weight `wt(x)` of `x = (w_i)`: the number of `i >= 1` with `w_i` (Rust: `weight`).
fn count_ones(w: &Vec<bool>) -> (r: usize)
    requires w.len() >= 1,
    ensures r < w.len(), r == wt(bvec(w@)),
{
    let ghost x = bvec(w@);
    let mut c: usize = 0;
    let mut i: usize = 1;
    while i < w.len()
        invariant 1 <= i <= w.len(), x == bvec(w@), c < i, c == isum(x.subrange(1, i as int)),
        decreases w.len() - i,
    {
        proof {
            assert(x.subrange(1, i as int + 1).drop_last() =~= x.subrange(1, i as int));
        }
        if w[i] {
            c += 1;
        }
        i += 1;
    }
    proof {
        assert(x.subrange(1, w.len() as int) =~= x.skip(1));
    }
    c
}

/// The Rust facts of Lines 1 to 4 of `Dec` at the spec level: `z(w)`, the
/// weights, the cancellation, and the quotients give the inputs of
/// `theorem_rust_comb`.
proof fn lemma_dec_inputs(prm: Prm, q: Qap, sys: SpecSystem, mat: Matrix, a: FormMat, x: Seq<int>, vz: Seq<int>)
    requires
        inst_ok(prm, q, mat, a), x.len() == prm.n_vars + 1, forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] == 0 || x[i] == 1,
        vz == zforms(mat.mv(), mat.k as nat, mat.ell as nat, mat.d as nat, x),
    ensures vz == z_of(prm.sp(), forms_of(prm.sp(), a), x), vz.len() == prm.n,
{
    let p = prm.sp();
    assert(cseq(x)) by {
        lemma_q_pos();
        assert forall|i: int| 0 <= i < x.len() implies canon(#[trigger] x[i]) by {}
    }
    lemma_zforms_z_w(p, a, mat.mv(), x);
    lemma_z_w_z_of(p, a, mat.mv(), x);
}

/// Lines 8 to 11 of `Dec` at the spec level, from `Lambda`, `Psi` (both
/// sectors), `xi_key`, and `K^alpha`. Rust: the tail of `decrypt_from`.
pub open spec fn dec_tail(p: SpecParams, l0: int, l1: int, p0: int, p1: int, wk: int, gt: int, x: Seq<int>, cap: int) -> Option<int> {
    let cw = rust_center(p, wt(x));
    let hh = fsub(fsub(l1, fmul(gt, wk)), fmul(p1, cw % Q()));
    match rust_search(hh, p1, cap) {
        None => None,
        Some(t) => Some(fmul(fsub(l0, fmul(p0, (cw + t) % Q())), finv(wk))),
    }
}

/// The values that Lines 1 to 7 of `Dec` give.
pub open spec fn front_ok(p: SpecParams, dm: SpecQap, v: Forms, ct: ExpCt, x: Seq<int>, t: (Fr, Fr, Fr, Fr, Fr)) -> bool {
    &&& t.0.wf() && t.1.wf() && t.2.wf() && t.3.wf() && t.4.wf()
    &&& t.0.v() == lambda(p, dm, v, ct, x, false) && t.1.v() == psi(p, ct, v, x, false)
    &&& t.2.v() == lambda(p, dm, v, ct, x, true) && t.3.v() == psi(p, ct, v, x, true)
    &&& t.4.v() == w_key_of(p, v, x)
}

/// Line 1 of `Dec`: `z(w)` and the weights `xi` (Rust: `forms_eval_bool`, `weights`, `xi`).
#[verifier::spinoff_prover]
fn dec_weights(prm: &Prm, q: &Qap, mat: &Matrix, Ghost(a): Ghost<FormMat>, w: &Vec<bool>, Ghost(sys): Ghost<SpecSystem>) -> (r: (Vec<Fr>, Vec<Fr>))
    requires
        inst_ok(*prm, *q, *mat, a), w.len() == prm.n_vars + 1,
    ensures
        r.0.len() == prm.n, wfs(r.0@), vals(r.0@) == z_of(prm.sp(), forms_of(prm.sp(), a), bvec(w@)),
        r.1.len() == prm.k1 * (3 * prm.k2), wfs(r.1@),
        vals(r.1@) == hxi(prm.sp(), forms_of(prm.sp(), a), bvec(w@)),
        vals(r.1@) == rust_xi(prm.sp(), rust_u(prm.sp(), vals(r.0@)), rust_v(prm.sp(), vals(r.0@))),
        r.1@[0].v() == w_key_of(prm.sp(), forms_of(prm.sp(), a), bvec(w@)),
        canon(r.1@[0].v()),
{
    hide(u_elem);
    hide(v_elem);
    hide(rust_u);
    hide(rust_v);
    hide(z_of);
    hide(zforms);
    hide(forms_of);
    let ghost p = prm.sp();
    let ghost v = forms_of(p, a);
    let ghost x = bvec(w@);
    let z = forms_eval_bool(mat, w);
    proof {
        assert(bvals(w@) =~= x);
        lemma_dec_inputs(*prm, *q, sys, *mat, a, x, vals(z@));
        assert(vals(z@).len() == z@.len());
        lemma_prm_n(prm);
    }
    let (u, vv) = weights(&z, prm.n, &prm.c0, &prm.omega);
    let grid = Grid { k1: prm.k1, k2: prm.k2 };
    let xi = xi(&grid, &u, &vv);
    proof {
        assert(u_elem(p, vals(z@)) == vals(u@));
        assert(rust_u(p, vals(z@)) == vals(u@));
        assert(grid.fits(p));
        assert(vals(xi@) == hxi(p, v, x));
        lemma_key_weight(p, z_of(p, v, x));
        assert(n_cells(p) > 0) by (nonlinear_arith) requires p.k1 > 0, p.k2 > 0, n_cells(p) == p.k1 * (3 * p.k2);
        assert(vals(xi@)[0] == xi@[0].v());
        assert(rust_xi(p, vals(u@), vals(vv@))[0] == coef(vals(u@), 0));
        assert(w_key_of(p, v, x) == coef(u_elem(p, z_of(p, v, x)), 0));
        assert(xi@[0].v() == w_key_of(p, v, x));
        crate::ext::lemma_fr_canon(xi@[0]);
    }
    (z, xi)
}

/// Lines 5 and 6 of `Dec`: the sums of `ct_1` (Rust: `f_leg`, `p_key`, `p_oth`, `p_rem`, `y_w`).
fn dec_sums(prm: &Prm, ct: &CtE, w: &Vec<bool>, xi: &Vec<Fr>, hk: &Vec<Fr>, ho: &Vec<Fr>, rw: &Vec<Fr>, Ghost(ect): Ghost<ExpCt>,
    Ghost(a): Ghost<FormMat>, Ghost(q): Ghost<Qap>, Ghost(mat): Ghost<Matrix>) -> (r: SumsE)
    requires
        inst_ok(*prm, q, mat, a), w.len() == prm.n_vars + 1, ct_ok(prm.sp(), *ct, ect),
        xi.len() == prm.k1 * (3 * prm.k2), wfs(xi@), wfs(hk@), wfs(ho@), wfs(rw@),
    ensures sums_ok(prm.sp(), r, ect, bvec(w@), vals(xi@), vals(hk@), vals(ho@), vals(rw@)),
{
    let ghost p = prm.sp();
    let ghost x = bvec(w@);
    let fk0 = left_sums(&ct.f0, w, Ghost(p), Ghost(ect), Ghost(0));
    let fk1 = left_sums(&ct.f1, w, Ghost(p), Ghost(ect), Ghost(1));
    let fl0 = leg_sums(prm, xi, &fk0, Ghost(ect), Ghost(x), Ghost(0));
    let fl1 = leg_sums(prm, xi, &fk1, Ghost(ect), Ghost(x), Ghost(1));
    let p_key = quo_sums(prm, hk, &ct.p_quo, Ghost(ect));
    let p_oth = quo_sums(prm, ho, &ct.p_quo, Ghost(ect));
    let p_rem = rem_sums(prm, rw, &ct.p_rem, Ghost(ect));
    let y_w = sel_sum(&ct.y, w);
    proof {
        lemma_fsum_ext(p.n_vars + 1, |i: int| fmul(coef(x, i), ct.y@[i].v()), |i: int| fmul(coef(x, i), (ect.g1)(G1Idx::GY(i))));
    }
    SumsE { fl0, fl1, p_key, p_oth, p_rem, y_w }
}

/// The cancellation scalars have `3 (n - 1) + 5 (2n - 1)` entries.
proof fn lemma_bws_len(p: SpecParams, xi: Seq<int>, z: Seq<int>)
    requires p.n >= 2, z.len() == p.n,
    ensures crate::spec::cancel::b_w_scalars(p, xi, z).len() == n_canc(p),
{
    let n = p.n;
    assert(cu1(p, xi).len() == n && cv1(p, xi).len() == n && cu2(p, xi).len() == n);
    assert(z_circ(p, z).len() == n && z_minus(p, z).len() == n && z_plus(p, z).len() == n);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] x_cross(p, xi, z, i).len() == 2 * n - 1 by {}
    assert forall|a: int| 1 <= a <= 3 implies #[trigger] x0(p, xi, z, a).len() == n - 1 by {}
    assert(x_cross(p, xi, z, 0).len() == 2 * n - 1);
    assert(x_cross(p, xi, z, 1).len() == 2 * n - 1);
    assert(x_cross(p, xi, z, 2).len() == 2 * n - 1);
    assert(x_cross(p, xi, z, 3).len() == 2 * n - 1);
    assert(x_cross(p, xi, z, 4).len() == 2 * n - 1);
    assert(x0(p, xi, z, 1).len() == n - 1);
    assert(x0(p, xi, z, 2).len() == n - 1);
    assert(x0(p, xi, z, 3).len() == n - 1);
}

/// The values that Lines 1 to 4 of `Dec` give.
pub open spec fn mid_ok(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>,
    t: (Vec<Fr>, Vec<Fr>, Vec<Fr>, Vec<Fr>, Vec<Fr>)) -> bool {
    &&& t.0.len() == p.k1 * (3 * p.k2) && wfs(t.0@) && vals(t.0@) == hxi(p, v, x)
    &&& t.0@[0].v() == w_key_of(p, v, x)
    &&& wfs(t.1@) && wfs(t.2@) && wfs(t.3@)
    &&& honest_quotient(p, dm, x, vals(t.1@), vals(t.2@), vals(t.3@))
    &&& t.4.len() == n_canc(p) && wfs(t.4@)
    &&& vals(t.4@) == crate::spec::cancel::b_w_scalars(p, hxi(p, v, x), z_of(p, v, x))
}

/// Lines 1 to 4 of `Dec`: `z(w)`, the weights, the key weight check, the
/// witness check and the quotients, and the cancellation scalars.
/// It returns `(xi, h_key, h_oth, r_w, b_w_scalars)`.
#[verifier::spinoff_prover]
fn dec_mid<F: Fn(usize) -> VConstraint>(prm: &Prm, q: &Qap, get: &F, Ghost(sys): Ghost<SpecSystem>,
    mat: &Matrix, Ghost(a): Ghost<FormMat>, w: &Vec<bool>) -> (r: Option<(Vec<Fr>, Vec<Fr>, Vec<Fr>, Vec<Fr>, Vec<Fr>)>)
    requires
        inst_ok(*prm, *q, *mat, a), gives(get, sys, q.n_c as nat, (q.n_vars + 1) as nat),
        lean_valid(prm.sp()), beta_laws(prm.sp()),
    ensures
        !(in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@))) ==> r is None,
        in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@)) ==> {
            &&& (r is None <==> w_key_of(prm.sp(), forms_of(prm.sp(), a), bvec(w@)) % Q() == 0)
            &&& r matches Some(t) ==> mid_ok(prm.sp(), q.spec_qap(sys), forms_of(prm.sp(), a), bvec(w@), t)
        },
        r matches Some(t) ==> w.len() == prm.n_vars + 1,
{
    hide(hxi);
    hide(z_of);
    hide(forms_of);
    hide(u_elem);
    hide(v_elem);
    hide(rust_u);
    hide(rust_v);
    hide(honest_quotient);
    hide(w_key_of);
    hide(crate::spec::cancel::b_w_scalars);
    let ghost p = prm.sp();
    let ghost dm = q.spec_qap(sys);
    let ghost v = forms_of(p, a);
    let ghost x = bvec(w@);
    proof {
        lemma_shape_bridge(p, q.sp(), dm, sys, x);
        lemma_prm_n(prm);
        assert(prm.k1 * (3 * prm.k2) > 0) by (nonlinear_arith) requires prm.k1 > 0, prm.k2 > 0;
    }
    let n1 = prm.n_vars + 1;
    if w.len() != n1 || !w[0] {
        return None;
    }
    let (z, xi) = dec_weights(prm, q, mat, Ghost(a), w, Ghost(sys));
    proof { lemma_canon_mod(xi@[0].v()); }
    // Line 2.
    if fr::is_zero(&xi[0]) {
        return None;
    }
    // Lines 3 and 4.
    let (hk, ho, rw) = match q.witness_polys(get, Ghost(sys), w) {
        None => { return None; },
        Some(t) => t,
    };
    let canc = match cancellation(prm, &xi, &z) {
        None => {
            proof { assert(false); }
            return None;
        },
        Some(c) => c,
    };
    let bws = crate::scheme_alg::b_w_scalars(&canc);
    proof {
        assert(vals(hk@) =~= crate::ntt::fvals(hk@));
        assert(vals(ho@) =~= crate::ntt::fvals(ho@));
        assert(vals(rw@) =~= crate::ntt::fvals(rw@));
        assert(wfs(hk@)) by { assert(crate::ntt::all_wf(hk@)); }
        assert(wfs(ho@)) by { assert(crate::ntt::all_wf(ho@)); }
        assert(wfs(rw@)) by { assert(crate::ntt::all_wf(rw@)); }
        assert(vals(bws@) == crate::spec::cancel::b_w_scalars(p, hxi(p, v, x), z_of(p, v, x)));
        lemma_bws_len(p, hxi(p, v, x), z_of(p, v, x));
        assert(bws.len() == vals(bws@).len());
    }
    Some((xi, hk, ho, rw, bws))
}

/// The two sectors of `ct_2` in a ciphertext.
proof fn lemma_ct_parts(p: SpecParams, ct: CtE, ect: ExpCt)
    requires ct_ok(p, ct, ect),
    ensures ct2_ok(p, ct.c2, ect, false), ct2_ok(p, ct.c2a, ect, true), ct.gt.wf(), ct.gt.v() == ect.gt,
{
}

/// D18 for `Dec`: Rust's `Comb` values are Lean's `Lambda` and `Psi`.
proof fn lemma_front_spec(q: Qap, p: SpecParams, sys: SpecSystem, a: FormMat, x: Seq<int>, ect: ExpCt,
    xi: Seq<int>, hk: Seq<int>, ho: Seq<int>, rw: Seq<int>, bws: Seq<int>, l0: int, p0: int, l1: int, p1: int)
    requires
        q.wf(), same_shape(p, q.sp()), in_shape(p, sys), lean_valid(p), beta_laws(p), x.len() == p.n_vars + 1,
        xi == hxi(p, forms_of(p, a), x),
        honest_quotient(p, q.spec_qap(sys), x, hk, ho, rw),
        bws == crate::spec::cancel::b_w_scalars(p, hxi(p, forms_of(p, a), x), z_of(p, forms_of(p, a), x)),
        l0 == rc_lambda(p, ect, false, x, xi, hk, ho, rw, bws), p0 == rc_psi(p, ect, false, x, xi),
        l1 == rc_lambda(p, ect, true, x, xi, hk, ho, rw, bws), p1 == rc_psi(p, ect, true, x, xi),
    ensures
        l0 == lambda(p, q.spec_qap(sys), forms_of(p, a), ect, x, false),
        p0 == psi(p, ect, forms_of(p, a), x, false),
        l1 == lambda(p, q.spec_qap(sys), forms_of(p, a), ect, x, true),
        p1 == psi(p, ect, forms_of(p, a), x, true),
{
    let v = forms_of(p, a);
    let dm = q.spec_qap(sys);
    lemma_rust_qap_valid(q, p, sys);
    crate::proofs::theorems::lemma_forms_of_ok(p, a);
    crate::proofs::comb::theorem_rust_comb(p, dm, sys, v, x, ect, false, hk, ho, rw);
    crate::proofs::comb::theorem_rust_comb(p, dm, sys, v, x, ect, true, hk, ho, rw);
}

/// Lines 1 to 7 of `Dec`: Lines 1 to 4, the sums of `ct_1`, and `Comb` on
/// both sectors. It returns `(Lambda, Psi, Lambda^alpha, Psi^alpha, xi_key)`.
#[verifier::spinoff_prover]
fn dec_front<F: Fn(usize) -> VConstraint>(prm: &Prm, q: &Qap, get: &F, Ghost(sys): Ghost<SpecSystem>,
    mat: &Matrix, Ghost(a): Ghost<FormMat>, ct: &CtE, Ghost(ect): Ghost<ExpCt>, w: &Vec<bool>) -> (r: Option<(Fr, Fr, Fr, Fr, Fr)>)
    requires
        inst_ok(*prm, *q, *mat, a), gives(get, sys, q.n_c as nat, (q.n_vars + 1) as nat),
        ct_ok(prm.sp(), *ct, ect), lean_valid(prm.sp()), beta_laws(prm.sp()),
    ensures
        !(in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@))) ==> r is None,
        in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@)) ==> {
            &&& (r is None <==> w_key_of(prm.sp(), forms_of(prm.sp(), a), bvec(w@)) % Q() == 0)
            &&& r matches Some(t) ==> front_ok(prm.sp(), q.spec_qap(sys), forms_of(prm.sp(), a), ect, bvec(w@), t)
        },
{
    hide(lambda);
    hide(psi);
    hide(rc_lambda);
    hide(rc_psi);
    hide(hxi);
    hide(z_of);
    hide(forms_of);
    hide(honest_quotient);
    hide(w_key_of);
    hide(crate::spec::cancel::b_w_scalars);
    hide(ct_ok);
    hide(ct2_ok);
    hide(sums_ok);
    hide(rows_ok);
    hide(flat_ok);
    hide(vec_ok);
    hide(mid_ok);
    hide(front_ok);
    let ghost p = prm.sp();
    let ghost dm = q.spec_qap(sys);
    let ghost v = forms_of(p, a);
    let ghost x = bvec(w@);
    let (xi, hk, ho, rw, bws) = match dec_mid(prm, q, get, Ghost(sys), mat, Ghost(a), w) {
        None => { return None; },
        Some(t) => t,
    };
    proof {
        lemma_ct_parts(p, *ct, ect);
        reveal(mid_ok);
    }
    let sm = dec_sums(prm, ct, w, &xi, &hk, &ho, &rw, Ghost(ect), Ghost(a), Ghost(*q), Ghost(*mat));
    // Line 7: Comb on ct_2 and ct_2^alpha.
    let (l0, p0) = comb_e(prm, &ct.c2, &sm, &xi, &bws, w, Ghost(ect), Ghost(false), Ghost(vals(hk@)), Ghost(vals(ho@)), Ghost(vals(rw@)));
    let (l1, p1) = comb_e(prm, &ct.c2a, &sm, &xi, &bws, w, Ghost(ect), Ghost(true), Ghost(vals(hk@)), Ghost(vals(ho@)), Ghost(vals(rw@)));
    proof {
        if in_shape(p, sys) && is_witness(p, sys, x) {
            lemma_front_spec(*q, p, sys, a, x, ect, vals(xi@), vals(hk@), vals(ho@), vals(rw@), vals(bws@),
                l0.v(), p0.v(), l1.v(), p1.v());
        }
        reveal(front_ok);
        assert(prm.k1 * (3 * prm.k2) > 0) by (nonlinear_arith) requires prm.k1 > 0, prm.k2 > 0;
    }
    Some((l0, p0, l1, p1, xi[0]))
}

/// Lines 8 to 11 of `Dec`: `H'`, the capped search, and `K`.
#[verifier::spinoff_prover]
fn dec_back(prm: &Prm, l0: &Fr, p0: &Fr, l1: &Fr, p1: &Fr, wk: &Fr, gt: &Fr, w: &Vec<bool>) -> (r: Option<Fr>)
    requires
        prm.wf(), lean_valid(prm.sp()), w.len() == prm.n_vars + 1,
        l0.wf(), p0.wf(), l1.wf(), p1.wf(), wk.wf(), gt.wf(),
    ensures
        cap_fits(prm.sp()) ==>
            opt_v(r) == dec_tail(prm.sp(), l0.v(), l1.v(), p0.v(), p1.v(), wk.v(), gt.v(), bvec(w@), the_cap(prm.sp())),
        cap_fits(prm.sp()) ==> is_search_cap(prm.sp(), the_cap(prm.sp())),
{
    let ghost p = prm.sp();
    let n1 = prm.n_vars + 1;
    // Line 8: H' = Lambda^alpha - xi_key K^alpha - c_w Psi^alpha.
    let weight = count_ones(w);
    proof {
        assert((n1 as int) * (prm.g as int + 1) < 0x1_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires n1 < 0x1000_0000, prm.g < 0x1_0000_0000_0000_0000;
        lemma_center_bound(p, weight as int);
    }
    let cw = center(prm.n_vars, prm.g, weight);
    let cwf = fr_from_i128(cw);
    let hh = fr::sub(&fr::sub(l1, &fr::mul(gt, wk)), &fr::mul(p1, &cwf));
    // Line 9: the capped search.
    let b = (prm.n_vars as u128 + 1) * (prm.g as u128 + 1);
    let cap = match search_cap(prm.g, prm.n_vars as u64, b) {
        None => { return None; },
        Some(c) => c,
    };
    proof {
        assert(b as int == t_bound(p));
        assert(is_search_cap(p, cap as int));
        lemma_cap_unique(p, cap as int);
    }
    let bb = crate::cap::ceil_sqrt(cap);
    let b_bar: u64 = if bb > 0xffff_ffff { 0xffff_ffff } else { bb as u64 };
    let t = match search(&ClearElem { x: hh }, &ClearElem { x: *p1 }, &0u64, cap, b_bar) {
        None => { return None; },
        Some(t) => t,
    };
    proof {
        crate::ext::lemma_fr_canon(*p1);
        lemma_search_range(hh.v(), p1.v(), cap as int, t as int);
    }
    // Line 11: K = xi_key^(-1) (Lambda - (c_w + t) Psi).
    let s = fr_from_i128(cw + t);
    let k = fr::mul(&fr::sub(l0, &fr::mul(p0, &s)), &inv(wk));
    Some(k)
}

/// `Dec` over the exponent model (Figure 10; Rust: `decrypt_from`), in
/// Rust's factored form. `ect` is any ciphertext that `ct` holds.
pub fn dec_exponents<F: Fn(usize) -> VConstraint>(prm: &Prm, q: &Qap, get: &F, Ghost(sys): Ghost<SpecSystem>,
    mat: &Matrix, Ghost(a): Ghost<FormMat>, ct: &CtE, Ghost(ect): Ghost<ExpCt>, w: &Vec<bool>) -> (r: Option<Fr>)
    requires
        inst_ok(*prm, *q, *mat, a), gives(get, sys, q.n_c as nat, (q.n_vars + 1) as nat),
        ct_ok(prm.sp(), *ct, ect), lean_valid(prm.sp()), beta_laws(prm.sp()),
    ensures
        !(in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@))) ==> r is None,
        in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@)) && cap_fits(prm.sp()) ==>
            opt_v(r) == rust_dec_key_exp(prm.sp(), q.spec_qap(sys), forms_of(prm.sp(), a), ect, bvec(w@), the_cap(prm.sp())),
        in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@)) && cap_fits(prm.sp())
            && w_key_of(prm.sp(), forms_of(prm.sp(), a), bvec(w@)) % Q() != 0 ==> is_search_cap(prm.sp(), the_cap(prm.sp())),
{
    match dec_front(prm, q, get, Ghost(sys), mat, Ghost(a), ct, Ghost(ect), w) {
        None => None,
        Some((l0, p0, l1, p1, wk)) => {
            proof {
                if !(in_shape(prm.sp(), sys) && is_witness(prm.sp(), sys, bvec(w@))) {
                    assert(false);
                }
                lemma_shape_bridge(prm.sp(), q.sp(), q.spec_qap(sys), sys, bvec(w@));
            }
            dec_back(prm, &l0, &p0, &l1, &p1, &wk, &ct.gt, w)
        },
    }
}


// ---------------------------------------------------------------------------
// The main theorem.
// ---------------------------------------------------------------------------

/// Main theorem (the exponent model of `crates/praxis/src/scheme.rs`).
/// For every instance in shape (`inst_ok`, `lean_valid`, `beta_laws`,
/// `cap_fits`), every system in shape with a witness `w`, and all valid
/// coins whose search target `r(w) - c_w` is within the cap, with
/// `xi_key(w) != 0`: `Enc` returns a ciphertext and `kappa`, and `Dec` of
/// that ciphertext with `w` returns `kappa`.
pub fn roundtrip<F: Fn(usize) -> VConstraint>(prm: &Prm, q: &Qap, get: &F, Ghost(sys): Ghost<SpecSystem>,
    mat: &Matrix, Ghost(a): Ghost<FormMat>, c: EncCoins, w: &Vec<bool>) -> (r: (Fr, Option<Fr>))
    requires
        inst_ok(*prm, *q, *mat, a), gives(get, sys, q.n_c as nat, (q.n_vars + 1) as nat), c.wf(prm.n_vars + 1),
        lean_valid(prm.sp()), beta_laws(prm.sp()), cap_fits(prm.sp()),
        in_shape(prm.sp(), sys), is_witness(prm.sp(), sys, bvec(w@)),
        valid_coins(prm.sp(), q.spec_qap(sys), c.sv()),
        abs(search_target(prm.sp(), bvec(w@), c.sv().r)) <= the_cap(prm.sp()),
        w_key_of(prm.sp(), forms_of(prm.sp(), a), bvec(w@)) % Q() != 0,
    ensures
        r.0.wf() && r.0.v() == kappa(prm.sp(), q.spec_qap(sys), c.sv()),
        r.1 is Some && r.1.unwrap().v() == r.0.v(),
{
    let ghost p = prm.sp();
    let ghost dm = q.spec_qap(sys);
    let ghost v = forms_of(p, a);
    let ghost cc = c.sv();
    let ghost x = bvec(w@);
    let (ct, kappa) = match enc_exponents(prm, q, get, Ghost(sys), mat, Ghost(a), c) {
        None => {
            proof { assert(false); }
            return (fr::zero(), None);
        },
        Some(t) => t,
    };
    let k = dec_exponents(prm, q, get, Ghost(sys), mat, Ghost(a), &ct, Ghost(enc_exp(p, dm, v, cc)), w);
    proof {
        crate::proofs::theorems::lemma_forms_of_ok(p, a);
        theorem_correctness_full_rust(*q, p, sys, v, x, cc, the_cap(p));
    }
    (kappa, k)
}

} // verus!
