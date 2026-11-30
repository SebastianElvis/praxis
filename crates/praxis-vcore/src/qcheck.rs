//! A verified check of quotients from an untrusted source (the GPU).
//!
//! `check_quotients` tests both identities of Equation (4) at one point `y`,
//! the lengths, and that `R` is allowed. It uses the verified `A_i(y)`,
//! `B_i(y)` (from `Qap::ab_at`) and the verified `Z`, `Z_0`, `L_rho`.
//! A pass at a random `y` gives the polynomial identities except with
//! probability at most `2 D / q` (Schwartz-Zippel; a paper argument, see
//! `VERIFICATION.md`). Then `proofs::quniq::lemma_quot_unique` gives the
//! quotients of `Qap::witness_polys` up to `peq`.
use crate::ext::eval;
#[cfg(verus_keep_ghost)]
use crate::ext::{vals, wfs};
use crate::field::fr::{self, Fr};
#[cfg(verus_keep_ghost)]
use crate::math::interp::{lemma_peval_lincomb, lemma_peval_padd, lemma_peval_pmul, lemma_peval_psub, lemma_peval_xminus, lincomb};
use crate::math::modq::*;
use crate::math::poly::*;
#[cfg(verus_keep_ghost)]
use crate::math::ext_spec::{lemma_fadd_zero, lemma_fmul_comm, lemma_fmul_one, lemma_fmul_zero};
#[cfg(verus_keep_ghost)]
use crate::math::qap_vals::{lag_comb, lag_poly, lemma_a_interp, lemma_b_interp, lemma_lag_comb};
#[cfg(verus_keep_ghost)]
use crate::ntt::{all_wf, fvals, lemma_fr_canon};
use crate::qap::*;
#[cfg(verus_keep_ghost)]
use crate::qap_wit::{bool_vec, lemma_ax_eval, lemma_bx_eval, lemma_rho_spec};
use crate::spec::alg::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::prelude::*;

verus! {

/// Equation (4) at the point `y`: both identities hold as values, and `R`
/// is allowed. `honest_quotient` is the same with `peq` for the values.
pub open spec fn quot_at(p: SpecParams, dm: SpecQap, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, r: Seq<int>, y: int) -> bool {
    let ab = pmul(a_x(p, dm, x), b_x(p, dm, x));
    &&& peval(psub(ab, dm.lrho), y) == peval(padd(pmul(hk, pmul(dm.z, x_minus(dm.pts.rho))), pmul(dm.z0, r)), y)
    &&& peval(ab, y) == peval(padd(pmul(ho, dm.z), pmul(dm.z0, r)), y)
    &&& allowed_rem(p, r)
}

/// `A_x(y) = sum_i x_i A_i(y)` and `B_x(y) = sum_i x_i B_i(y)`.
pub proof fn lemma_axbx_lin(q: Qap, s: SpecSystem, x: Seq<int>, y: int)
    requires q.wf(),
    ensures
        peval(a_x(q.sp(), q.spec_qap(s), x), y)
            == fsum((q.n_vars + 1) as nat, |i: int| fmul(coef(x, i), peval((q.spec_qap(s).a)(i), y))),
        peval(b_x(q.sp(), q.spec_qap(s), x), y)
            == fsum((q.n_vars + 1) as nat, |i: int| fmul(coef(x, i), peval((q.spec_qap(s).b)(i), y))),
{
    reveal(Qap::spec_qap);
    lemma_qap_dom(&q);
    let p = q.sp();
    let sb = q.log_nu as nat;
    let dm = q.spec_qap(s);
    let n1 = (q.n_vars + 1) as nat;
    let n = q.d as nat;
    let c = |i: int| coef(x, i);
    let ax = a_x(p, dm, x);
    let bx = b_x(p, dm, x);
    let la = lincomb(n1, n, c, dm.a);
    let lb = lincomb(n1, n, c, dm.b);
    assert(ax =~= la) by {
        assert forall|m: int| 0 <= m < n implies #[trigger] ax[m] == la[m] by {
            lemma_fsum_ext(n1, |i: int| fmul(coef(x, i), coef((dm.a)(i), m)), |k: int| fmul(c(k), coef((dm.a)(k), m)));
        }
    }
    assert(bx =~= lb) by {
        assert forall|m: int| 0 <= m < n implies #[trigger] bx[m] == lb[m] by {
            lemma_fsum_ext(n1, |i: int| fmul(coef(x, i), coef((dm.b)(i), m)), |k: int| fmul(c(k), coef((dm.b)(k), m)));
        }
    }
    assert forall|i: int| 0 <= i < n1 implies (#[trigger] (dm.a)(i)).len() <= n by {
        lemma_a_interp(p, sb, q.dom, s, i);
    }
    assert forall|i: int| 0 <= i < n1 implies (#[trigger] (dm.b)(i)).len() <= n by {
        lemma_b_interp(p, sb, q.dom, s, i);
    }
    lemma_peval_lincomb(n1, n, c, dm.a, y);
    lemma_peval_lincomb(n1, n, c, dm.b, y);
    lemma_fsum_ext(n1, |k: int| fmul(c(k), peval((dm.a)(k), y)), |i: int| fmul(coef(x, i), peval((dm.a)(i), y)));
    lemma_fsum_ext(n1, |k: int| fmul(c(k), peval((dm.b)(k), y)), |i: int| fmul(coef(x, i), peval((dm.b)(i), y)));
}

/// `sum_i w_i v_i` for a Boolean `w`.
fn bool_dot(w: &[bool], v: &Vec<Fr>, Ghost(e): Ghost<spec_fn(int) -> int>) -> (r: Fr)
    requires
        w.len() == v.len(), all_wf(v@),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] e(i) == v[i].v(),
    ensures r.wf(), r.v() == fsum(w.len() as nat, |i: int| fmul(coef(bvec(w@), i), e(i))),
{
    let ghost f = |i: int| fmul(coef(bvec(w@), i), e(i));
    let mut acc = fr::zero();
    let mut i: usize = 0;
    while i < w.len()
        invariant
            i <= w.len(), w.len() == v.len(), all_wf(v@), acc.wf(),
            forall|k: int| 0 <= k < v.len() ==> #[trigger] e(k) == v[k].v(),
            f == (|i: int| fmul(coef(bvec(w@), i), e(i))),
            acc.v() == fsum(i as nat, f),
        decreases w.len() - i,
    {
        proof {
            lemma_fr_canon(v[i as int]);
            lemma_fr_canon(acc);
            assert(fsum((i + 1) as nat, f) == fadd(fsum(i as nat, f), f(i as int)));
        }
        if w[i] {
            proof {
                assert(coef(bvec(w@), i as int) == 1);
                lemma_fmul_one(v[i as int].v());
                lemma_fmul_comm(1, v[i as int].v());
            }
            acc = fr::add(&acc, &v[i]);
        } else {
            proof {
                assert(coef(bvec(w@), i as int) == 0);
                lemma_fmul_zero(v[i as int].v());
                lemma_fmul_comm(0, v[i as int].v());
                lemma_fadd_zero(acc.v());
            }
        }
        i += 1;
    }
    acc
}

/// `p(y)` for the coefficients `p`.
fn eval_at(p: &Vec<Fr>, y: &Fr) -> (r: Fr)
    requires all_wf(p@), y.wf(),
    ensures r.wf(), r.v() == peval(fvals(p@), y.v()),
{
    proof { assert(vals(p@) =~= fvals(p@)); }
    eval(p, y)
}

/// The values at `y` give the two identities of `quot_at`.
proof fn lemma_quot_vals(q: Qap, s: SpecSystem, xb: Seq<int>, hk: Seq<int>, ho: Seq<int>, r: Seq<int>, y: int,
    aw: int, bw: int, zy: int, z0y: int, ly: int, hky: int, hoy: int, ry: int)
    requires
        q.wf(),
        aw == peval(a_x(q.sp(), q.spec_qap(s), xb), y), bw == peval(b_x(q.sp(), q.spec_qap(s), xb), y),
        zy == peval(z_poly(q.sp(), q.pts(s)), y), z0y == peval(z0_poly(q.pts(s)), y), ly == peval(q.spec_qap(s).lrho, y),
        hky == peval(hk, y), hoy == peval(ho, y), ry == peval(r, y),
        fsub(fmul(aw, bw), ly) == fadd(fmul(hky, fmul(zy, fsub(y, q.rho.v()))), fmul(z0y, ry)),
        fmul(aw, bw) == fadd(fmul(hoy, zy), fmul(z0y, ry)),
    ensures
        ({
            let dm = q.spec_qap(s);
            let ab = pmul(a_x(q.sp(), dm, xb), b_x(q.sp(), dm, xb));
            &&& peval(psub(ab, dm.lrho), y) == peval(padd(pmul(hk, pmul(dm.z, x_minus(dm.pts.rho))), pmul(dm.z0, r)), y)
            &&& peval(ab, y) == peval(padd(pmul(ho, dm.z), pmul(dm.z0, r)), y)
        }),
{
    let dm = q.spec_qap(s);
    lemma_spec_qap(q, s);
    lemma_rho_spec(q, s);
    let ax = a_x(q.sp(), dm, xb);
    let bx = b_x(q.sp(), dm, xb);
    let ab = pmul(ax, bx);
    let zx = pmul(dm.z, x_minus(dm.pts.rho));
    lemma_peval_pmul(ax, bx, y);
    lemma_peval_psub(ab, dm.lrho, y);
    lemma_peval_xminus(dm.pts.rho, y);
    lemma_peval_pmul(dm.z, x_minus(dm.pts.rho), y);
    lemma_peval_pmul(hk, zx, y);
    lemma_peval_pmul(dm.z0, r, y);
    lemma_peval_padd(pmul(hk, zx), pmul(dm.z0, r), y);
    lemma_peval_pmul(ho, dm.z, y);
    lemma_peval_padd(pmul(ho, dm.z), pmul(dm.z0, r), y);
}

/// The result of `allowed_check` is `allowed_rem`.
proof fn lemma_allowed(q: Qap, r: Seq<Fr>)
    requires
        q.wf(), r.len() == q.nu * q.n_c,
        forall|k: int| 0 <= k < r.len() && k % (q.nu as int) == 0 ==> (#[trigger] r[k]).v() == 0,
    ensures allowed_rem(q.sp(), fvals(r)),
{
    lemma_q_pos();
    assert forall|k: int| 0 <= k < fvals(r).len() && k % (q.sp().nu as int) == 0 implies #[trigger] fvals(r)[k] % Q() == 0 by {
        assert(r[k].v() == 0);
    }
}

/// The common part of the checks: `aw = A_x(y)` and `bw = B_x(y)` are given.
fn check_at(q: &Qap, Ghost(sys): Ghost<SpecSystem>, w: &[bool], hk: &Vec<Fr>, ho: &Vec<Fr>, r: &Vec<Fr>,
    y: &Fr, aw: &Fr, bw: &Fr) -> (ok: bool)
    requires
        q.wf(), y.wf(), all_wf(hk@), all_wf(ho@), all_wf(r@), aw.wf(), bw.wf(),
        aw.v() == peval(a_x(q.sp(), q.spec_qap(sys), bvec(w@)), y.v()),
        bw.v() == peval(b_x(q.sp(), q.spec_qap(sys), bvec(w@)), y.v()),
    ensures
        ok ==> {
            &&& hk.len() == q.d - 1 && ho.len() == q.d && r.len() == q.nu * q.n_c
            &&& quot_at(q.sp(), q.spec_qap(sys), bvec(w@), fvals(hk@), fvals(ho@), fvals(r@), y.v())
        },
{
    proof { lemma_qap_facts(q); lemma_qap_basic(q); }
    if hk.len() != q.d - 1 || ho.len() != q.d || r.len() != q.nu * q.n_c {
        return false;
    }
    if !q.allowed_check(r) || fr::eq(y, &q.rho) {
        return false;
    }
    let zy = q.z(y);
    let z0y = q.z0(y);
    let ly = q.l_rho(y);
    let hky = eval_at(hk, y);
    let hoy = eval_at(ho, y);
    let ry = eval_at(r, y);
    let ab = fr::mul(aw, bw);
    let ymr = fr::sub(y, &q.rho);
    let zr = fr::mul(&z0y, &ry);
    let l1 = fr::sub(&ab, &ly);
    let r1 = fr::add(&fr::mul(&hky, &fr::mul(&zy, &ymr)), &zr);
    let r2 = fr::add(&fr::mul(&hoy, &zy), &zr);
    if !fr::eq(&l1, &r1) || !fr::eq(&ab, &r2) {
        return false;
    }
    proof {
        lemma_quot_vals(*q, sys, bvec(w@), fvals(hk@), fvals(ho@), fvals(r@), y.v(),
            aw.v(), bw.v(), zy.v(), z0y.v(), ly.v(), hky.v(), hoy.v(), ry.v());
        lemma_allowed(*q, r@);
    }
    true
}

/// Check candidate quotients `hk`, `ho` and remainder `r` of the Boolean
/// `w` at the point `y`. `a[i] = A_i(y)` and `b[i] = B_i(y)` come from
/// `Qap::ab_at`. A pass gives the lengths of `witness_polys`, `w_0 = 1`,
/// and Equation (4) at `y` (`quot_at`).
pub fn check_quotients(q: &Qap, Ghost(sys): Ghost<SpecSystem>, w: &[bool], hk: &Vec<Fr>, ho: &Vec<Fr>, r: &Vec<Fr>,
    y: &Fr, a: &Vec<Fr>, b: &Vec<Fr>) -> (ok: bool)
    requires
        q.wf(), y.wf(), all_wf(hk@), all_wf(ho@), all_wf(r@), all_wf(a@), all_wf(b@),
        a.len() == q.n_vars + 1, b.len() == q.n_vars + 1,
        forall|i: int| 0 <= i <= q.n_vars ==> #[trigger] a[i].v() == peval((q.spec_qap(sys).a)(i), y.v()),
        forall|i: int| 0 <= i <= q.n_vars ==> #[trigger] b[i].v() == peval((q.spec_qap(sys).b)(i), y.v()),
    ensures
        ok ==> {
            &&& w.len() == q.n_vars + 1 && w[0]
            &&& hk.len() == q.d - 1 && ho.len() == q.d && r.len() == q.nu * q.n_c
            &&& quot_at(q.sp(), q.spec_qap(sys), bvec(w@), fvals(hk@), fvals(ho@), fvals(r@), y.v())
        },
{
    if w.len() != q.n_vars + 1 || !w[0] {
        return false;
    }
    let ghost dm = q.spec_qap(sys);
    let ghost xb = bvec(w@);
    let ghost yv = y.v();
    let aw = bool_dot(w, a, Ghost(|i: int| peval((dm.a)(i), yv)));
    let bw = bool_dot(w, b, Ghost(|i: int| peval((dm.b)(i), yv)));
    proof {
        let n1 = w.len() as nat;
        lemma_axbx_lin(*q, sys, xb, yv);
        assert(xb.len() == w.len());
        lemma_fsum_ext(n1, |i: int| fmul(coef(xb, i), (|i: int| peval((dm.a)(i), yv))(i)),
            |i: int| fmul(coef(xb, i), peval((dm.a)(i), yv)));
        lemma_fsum_ext(n1, |i: int| fmul(coef(xb, i), (|i: int| peval((dm.b)(i), yv))(i)),
            |i: int| fmul(coef(xb, i), peval((dm.b)(i), yv)));
    }
    check_at(q, Ghost(sys), w, hk, ho, r, y, &aw, &bw)
}

/// `sum_k u_k v_k`.
fn dot(u: &Vec<Fr>, v: &Vec<Fr>) -> (r: Fr)
    requires u.len() == v.len(), all_wf(u@), all_wf(v@),
    ensures r.wf(), r.v() == fsum(u.len() as nat, |k: int| fmul(u[k].v(), v[k].v())),
{
    let ghost f = |k: int| fmul(u[k].v(), v[k].v());
    let mut acc = fr::zero();
    let mut k: usize = 0;
    while k < u.len()
        invariant
            k <= u.len(), u.len() == v.len(), all_wf(u@), all_wf(v@), acc.wf(),
            f == (|k: int| fmul(u[k].v(), v[k].v())),
            acc.v() == fsum(k as nat, f),
        decreases u.len() - k,
    {
        proof { assert(fsum((k + 1) as nat, f) == fadd(fsum(k as nat, f), f(k as int))); }
        acc = fr::add(&acc, &fr::mul(&u[k], &v[k]));
        k += 1;
    }
    acc
}

/// `A_x(y) = sum_k A_x(pt(k)) L_k(y)` for the values `av` of `witness_values`.
proof fn lemma_aw_lag(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, lag: Seq<Fr>, y: int)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), av.len() == q.d, bv.len() == q.d, all_wf(av), all_wf(bv),
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        lag.len() == q.d, forall|k: int| 0 <= k < q.d ==> #[trigger] lag[k].v() == lag_val(q, k, y),
    ensures
        peval(a_x(q.sp(), q.spec_qap(s), x), y) == fsum(q.d as nat, |k: int| fmul(av[k].v(), lag[k].v())),
        peval(b_x(q.sp(), q.spec_qap(s), x), y) == fsum(q.d as nat, |k: int| fmul(bv[k].v(), lag[k].v())),
{
    reveal(lag_val);
    lemma_qap_dom(&q);
    lemma_wv_elim(q, s, x, av, bv, rv, q.d as int);
    let p = q.sp();
    let sb = q.log_nu as nat;
    let wa = |k: int| av[k].v();
    let wb = |k: int| bv[k].v();
    let fa = lag_comb(p, q.dom, wa);
    let fb = lag_comb(p, q.dom, wb);
    lemma_lag_comb(p, sb, q.dom, wa);
    lemma_lag_comb(p, sb, q.dom, wb);
    assert forall|pos: int| 0 <= pos < q.d implies #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v() by {
        lemma_fr_canon(av[pos]);
        lemma_canon_mod(av[pos].v());
    }
    assert forall|pos: int| 0 <= pos < q.d implies #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v() by {
        lemma_fr_canon(bv[pos]);
        lemma_canon_mod(bv[pos].v());
    }
    lemma_ax_eval(q, s, x, av, fa);
    lemma_bx_eval(q, s, x, bv, fb);
    lemma_fsum_ext(q.d as nat, |k: int| fmul(wa(k), peval(lag_poly(p, q.dom, k), y)), |k: int| fmul(av[k].v(), lag[k].v()));
    lemma_fsum_ext(q.d as nat, |k: int| fmul(wb(k), peval(lag_poly(p, q.dom, k), y)), |k: int| fmul(bv[k].v(), lag[k].v()));
}

/// The same check as `check_quotients`, with `A_w(y) = sum_k A_w(pt(k)) L_k(y)`
/// from the values `av`, `bv` of `Qap::witness_values` and the Lagrange
/// values `lag` of `Qap::lagrange_at(y)`. It skips the constraints, so it is
/// faster than `ab_at`.
pub fn check_quotients_vals(q: &Qap, Ghost(sys): Ghost<SpecSystem>, w: &[bool], hk: &Vec<Fr>, ho: &Vec<Fr>, r: &Vec<Fr>,
    y: &Fr, av: &Vec<Fr>, bv: &Vec<Fr>, Ghost(rv): Ghost<Seq<Fr>>, lag: &Vec<Fr>) -> (ok: bool)
    requires
        q.wf(), y.wf(), all_wf(hk@), all_wf(ho@), all_wf(r@), all_wf(av@), all_wf(bv@), all_wf(lag@),
        av.len() == q.d, bv.len() == q.d, wv_upto(*q, sys, bvec(w@), av@, bv@, rv, q.d as int),
        lag.len() == q.d, forall|k: int| 0 <= k < q.d ==> #[trigger] lag[k].v() == lag_val(*q, k, y.v()),
    ensures
        ok ==> {
            &&& w.len() == q.n_vars + 1 && w[0]
            &&& hk.len() == q.d - 1 && ho.len() == q.d && r.len() == q.nu * q.n_c
            &&& quot_at(q.sp(), q.spec_qap(sys), bvec(w@), fvals(hk@), fvals(ho@), fvals(r@), y.v())
        },
{
    proof { lemma_qap_facts(q); }
    if w.len() != q.n_vars + 1 || !w[0] {
        return false;
    }
    let aw = dot(av, lag);
    let bw = dot(bv, lag);
    proof {
        let xb = bvec(w@);
        assert(bool_vec(xb, (q.n_vars + 1) as nat)) by {
            assert(xb[0] == 1);
        }
        lemma_aw_lag(*q, sys, xb, av@, bv@, rv, lag@, y.v());
    }
    check_at(q, Ghost(sys), w, hk, ho, r, y, &aw, &bw)
}

} // verus!
