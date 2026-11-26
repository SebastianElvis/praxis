//! Lemmas for `Qap::witness_polys`: the values of `A_x`, `B_x`, `R_x` at the
//! points, the coset `g H`, the identities of Equation (4) at the coset
//! points, and the polynomial identities that follow by root counting.
use crate::domain::*;
use crate::field::fr::Fr;
#[cfg(verus_keep_ghost)]
use crate::math::ext_spec::{lemma_fsum_block, lemma_fsum_one, lemma_fsum_swap, lemma_fsum_tail_zero};
use crate::math::interp::*;
use crate::math::modq::*;
use crate::math::ntt_spec::*;
use crate::math::poly::*;
use crate::math::qap_pts::*;
use crate::math::qap_vals::*;
use crate::ntt::{coset_fft, coset_ifft, powers};
#[cfg(verus_keep_ghost)]
use crate::ntt::{all_wf, fvals, lemma_fr_canon, lemma_fvals_canon};
use crate::qap::*;
use crate::spec::alg::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Field identities.
// ---------------------------------------------------------------------------

/// `((a - b) - l) + b == a - l`.
pub proof fn lemma_sub_add_cancel(a: int, b: int, l: int)
    ensures fadd(fsub(fsub(a, b), l), b) == fsub(a, l),
{
    lemma_q_pos();
    lemma_fmod(a - b, l);
    lemma_fmod(a - b - l, b);
    assert((a - b - l) + b == a - l);
}

/// The quotient value at a coset point: with `zp = Z(y)(y - rho)`,
/// `hk = (ab - z0r)/zp - 1/((y - rho) Z(rho))` gives
/// `hk zp == (ab - z0r) - Z(y)/Z(rho)`.
pub proof fn lemma_hk_val(ab: int, z0r: int, zz: int, ymr: int, zp: int, zpi: int, zrho: int, xr: int, xri: int, zri: int, hk: int)
    requires
        canon(zz), canon(ymr), canon(zpi), canon(xri), canon(zri),
        zp == fmul(zz, ymr), fmul(zp, zpi) == 1, xr == fmul(ymr, zrho), fmul(xr, xri) == 1, fmul(zrho, zri) == 1,
        hk == fsub(fmul(fsub(ab, z0r), zpi), xri),
    ensures fmul(hk, zp) == fsub(fsub(ab, z0r), fmul(zz, zri)),
{
    lemma_q_pos();
    let u = fsub(ab, z0r);
    lemma_canon_ops(ab, z0r);
    // hk zp == u - xri zp.
    lemma_fmul_comm(hk, zp);
    lemma_fmul_dist_sub(zp, fmul(u, zpi), xri);
    lemma_fmul_left_comm(zp, u, zpi);
    lemma_fmul_one(u);
    lemma_fmul_comm(zp, xri);
    // xri zp == zz zri, by cancelling xr.
    let l = fmul(zz, zri);
    lemma_fmul_assoc(xr, xri, zp);
    lemma_canon_ops(xri, zp);
    lemma_canon_ops(zz, ymr);
    lemma_fmul_one(zp);
    lemma_fmul_4(ymr, zrho, zz, zri);
    lemma_canon_ops(ymr, zz);
    lemma_fmul_one(fmul(ymr, zz));
    lemma_fmul_comm(ymr, zz);
    lemma_canon_ops(zz, zri);
    lemma_fmul_cancel(xr, xri, fmul(xri, zp), l);
}

/// The other quotient: `ho = (ab - z0r)/zp (y - rho)` gives `ho Z(y) == ab - z0r`.
pub proof fn lemma_ho_val(ab: int, z0r: int, zz: int, ymr: int, zp: int, zpi: int, ho: int)
    requires zp == fmul(zz, ymr), fmul(zp, zpi) == 1, ho == fmul(fmul(fsub(ab, z0r), zpi), ymr),
    ensures fmul(ho, zz) == fsub(ab, z0r),
{
    lemma_q_pos();
    let u = fsub(ab, z0r);
    lemma_canon_ops(ab, z0r);
    lemma_fmul_assoc(fmul(u, zpi), ymr, zz);
    lemma_fmul_comm(ymr, zz);
    lemma_fmul_assoc(u, zpi, zp);
    lemma_fmul_comm(zpi, zp);
    lemma_fmul_one(u);
}

// ---------------------------------------------------------------------------
// The coset g H.
// ---------------------------------------------------------------------------

/// Point `j` of the coset `g H` in natural order: `g h^j`.
pub open spec fn cpt(q: Qap, j: int) -> int {
    fmul(q.shift.v(), fpow(q.h(), j as nat))
}

/// The coset points.
pub open spec fn cpts(q: Qap) -> Seq<int> {
    Seq::new(q.dom.size as nat, |j: int| cpt(q, j))
}

/// A coset point is canonical, nonzero, and not in `H`.
pub proof fn lemma_cpt(q: Qap, j: int)
    requires q.wf(), 0 <= j < q.dom.size,
    ensures
        canon(cpt(q, j)), cpt(q, j) != 0,
        forall|k: int| 0 <= k < q.dom.size ==> #[trigger] fsub(cpt(q, j), q.dom.pt(k)) != 0,
{
    lemma_qap_tiles(&q);
    lemma_qap_facts(&q);
    let g = q.shift.v();
    let h = q.h();
    let n = q.dom.size as nat;
    let hj = fpow(h, j as nat);
    let y = cpt(q, j);
    lemma_fr_canon(q.shift);
    lemma_fpow_canon(h, j as nat);
    lemma_root_nonzero(h, q.dom.log as nat, j as nat);
    lemma_fmul_nonzero(g, hj);
    lemma_canon_ops(g, hj);
    // y^n == g^n != 1.
    lemma_fpow_fmul(g, hj, n);
    lemma_fpow_mul(h, j as nat, n);
    lemma_fpow_mul(h, n, j as nat);
    lemma_mul_is_commutative(j, n as int);
    lemma_fpow_of_one(j as nat);
    lemma_fpow_canon(g, n);
    lemma_fmul_one(fpow(g, n));
    assert forall|k: int| 0 <= k < q.dom.size implies #[trigger] fsub(cpt(q, j), q.dom.pt(k)) != 0 by {
        lemma_pt_root(q.dom, k);
        lemma_fsub_zero(y, q.dom.pt(k));
        lemma_canon_mod(y);
        lemma_canon_mod(q.dom.pt(k));
    }
}

/// `pdiff` over positions of `H` is nonzero at a coset point.
pub proof fn lemma_cpt_pdiff(q: Qap, j: int, lo: int, n: nat)
    requires q.wf(), 0 <= j < q.dom.size, 0 <= lo, lo + n <= q.dom.size,
    ensures pdiff(q.dom, lo, n, cpt(q, j)) != 0, canon(pdiff(q.dom, lo, n, cpt(q, j))),
{
    lemma_cpt(q, j);
    let y = cpt(q, j);
    let f = |k: int| fsub(y, q.dom.pt(lo + k));
    assert forall|k: int| 0 <= k < n implies canon(#[trigger] f(k)) && f(k) != 0 by {
        lemma_canon_ops(y, q.dom.pt(lo + k));
        assert(fsub(cpt(q, j), q.dom.pt(lo + k)) != 0);
    }
    lemma_fprod_nonzero(n, f);
    lemma_fprod_canon(n, f);
}

/// The coset points are distinct.
pub proof fn lemma_cpt_distinct(q: Qap, a: int, b: int)
    requires q.wf(), 0 <= a < q.dom.size, 0 <= b < q.dom.size, a != b,
    ensures cpt(q, a) != cpt(q, b),
{
    lemma_qap_tiles(&q);
    lemma_qap_facts(&q);
    let g = q.shift.v();
    let h = q.h();
    lemma_fr_canon(q.shift);
    axiom_fermat_q(g);
    let gi = fpow(g, (Q() - 2) as nat);
    lemma_fpow_canon(h, a as nat);
    lemma_fpow_canon(h, b as nat);
    lemma_root_distinct(h, q.dom.log as nat, a as nat, b as nat);
    if cpt(q, a) == cpt(q, b) {
        lemma_fmul_cancel(g, gi, fpow(h, a as nat), fpow(h, b as nat));
    }
}

/// `y - rho != 0` at a coset point.
pub proof fn lemma_cpt_rho(q: Qap, j: int)
    requires q.wf(), 0 <= j < q.dom.size,
    ensures fsub(cpt(q, j), q.rho.v()) != 0,
{
    lemma_qap_basic(&q);
    lemma_qap_facts(&q);
    lemma_cpt(q, j);
    assert(fsub(cpt(q, j), q.dom.pt(q.d - 1)) != 0);
}

/// The points of `[0, D - 1)` and the coset points are distinct.
pub proof fn lemma_roots_distinct(q: Qap)
    requires q.wf(),
    ensures
        distinct(rpts(q.dom, (q.d - 1) as nat) + cpts(q)),
        canon_seq(rpts(q.dom, (q.d - 1) as nat) + cpts(q)),
{
    lemma_qap_facts(&q);
    let n0 = (q.d - 1) as nat;
    let xs = rpts(q.dom, n0) + cpts(q);
    lemma_rpts_distinct(q.dom, n0);
    assert forall|a: int, b: int| 0 <= a < xs.len() && 0 <= b < xs.len() && a != b implies
        #[trigger] xs[a] % Q() != #[trigger] xs[b] % Q() by {
        if a < n0 && b < n0 {
            assert(rpts(q.dom, n0)[a] % Q() != rpts(q.dom, n0)[b] % Q());
        } else if a >= n0 && b >= n0 {
            lemma_cpt_distinct(q, a - n0, b - n0);
            lemma_cpt(q, a - n0);
            lemma_cpt(q, b - n0);
            lemma_canon_mod(cpt(q, a - n0));
            lemma_canon_mod(cpt(q, b - n0));
        } else if a < n0 {
            lemma_cpt(q, b - n0);
            assert(fsub(cpt(q, b - n0), q.dom.pt(a)) != 0);
            lemma_fsub_zero(cpt(q, b - n0), q.dom.pt(a));
        } else {
            lemma_cpt(q, a - n0);
            assert(fsub(cpt(q, a - n0), q.dom.pt(b)) != 0);
            lemma_fsub_zero(cpt(q, a - n0), q.dom.pt(b));
        }
    }
    assert forall|a: int| 0 <= a < xs.len() implies canon(#[trigger] xs[a]) by {
        if a < n0 {
            lemma_pt_root(q.dom, a);
        } else {
            lemma_cpt(q, a - n0);
        }
    }
}

// ---------------------------------------------------------------------------
// Sums.
// ---------------------------------------------------------------------------

/// A sum with two nonzero terms.
pub proof fn lemma_fsum_two(n: nat, f: spec_fn(int) -> int, p1: int, p2: int)
    requires
        0 <= p1 < n, 0 <= p2 < n, p1 != p2, canon(f(p1)), canon(f(p2)),
        forall|i: int| 0 <= i < n && i != p1 && i != p2 ==> #[trigger] f(i) == 0,
    ensures fsum(n, f) == fadd(f(p1), f(p2)),
{
    lemma_q_pos();
    let f1 = |i: int| if i == p1 { f(p1) } else { 0 };
    let f2 = |i: int| if i == p2 { f(p2) } else { 0 };
    assert forall|i: int| 0 <= i < n implies #[trigger] f(i) == fadd(f1(i), f2(i)) by {
        lemma_fadd_zero(f(p1));
        lemma_fadd_zero(f(p2));
    }
    lemma_fsum_add(n, f1, f2, f);
    lemma_fsum_one(n, f1, p1);
    lemma_fsum_one(n, f2, p2);
    lemma_canon_mod(f(p1));
    lemma_canon_mod(f(p2));
}

/// `<u, x> == sum_{i < m} u_i x_i` for `m` at least both lengths.
pub proof fn lemma_dot_coef(u: Seq<int>, x: Seq<int>, m: nat)
    requires m >= u.len(), m >= x.len(),
    ensures dot(u, x) == fsum(m, |i: int| fmul(coef(u, i), coef(x, i))),
{
    let c = |i: int| fmul(coef(u, i), coef(x, i));
    lemma_fsum_ext(u.len(), |i: int| fmul(u[i], coef(x, i)), c);
    assert forall|i: int| u.len() <= i < m implies #[trigger] c(i) == 0 by {
        lemma_fmul_zero(coef(x, i));
    }
    lemma_fsum_tail_zero(u.len(), m, c);
}

/// `sum_{i < n} x_i (z u_i) == z <u, x>`.
proof fn lemma_sum_scaled_dot(x: Seq<int>, u: Seq<int>, z: int, n: nat)
    requires x.len() == n,
    ensures fsum(n, |i: int| fmul(coef(x, i), fmul(z, coef(u, i)))) == fmul(z, dot(u, x)),
{
    let m = if u.len() > n { u.len() } else { n };
    let c = |i: int| fmul(coef(u, i), coef(x, i));
    let t = |i: int| fmul(coef(x, i), fmul(z, coef(u, i)));
    lemma_dot_coef(u, x, m);
    assert forall|i: int| 0 <= i < m implies #[trigger] t(i) == fmul(z, c(i)) by {
        lemma_fmul_left_comm(coef(x, i), z, coef(u, i));
        lemma_fmul_comm(coef(x, i), coef(u, i));
    }
    lemma_fsum_scale(m, z, c, t);
    assert forall|i: int| n <= i < m implies #[trigger] t(i) == 0 by {
        lemma_fmul_zero(fmul(z, coef(u, i)));
    }
    lemma_fsum_tail_zero(n, m, t);
}

/// `sum_{i < n} x_i (u_i mod q) == <u, x>`.
proof fn lemma_sum_dot(x: Seq<int>, u: Seq<int>, n: nat)
    requires x.len() == n,
    ensures fsum(n, |i: int| fmul(coef(x, i), coef(u, i) % Q())) == dot(u, x),
{
    let m = if u.len() > n { u.len() } else { n };
    let c = |i: int| fmul(coef(u, i), coef(x, i));
    let t = |i: int| fmul(coef(x, i), coef(u, i) % Q());
    lemma_dot_coef(u, x, m);
    assert forall|i: int| 0 <= i < m implies #[trigger] t(i) == c(i) by {
        lemma_fmod(coef(u, i), coef(x, i));
        lemma_fmul_comm(coef(x, i), coef(u, i) % Q());
    }
    lemma_fsum_ext(m, t, c);
    assert forall|i: int| n <= i < m implies #[trigger] t(i) == 0 by {
        lemma_fmul_zero(coef(u, i) % Q());
    }
    lemma_fsum_tail_zero(n, m, t);
}

/// `sum_{i < n} x_i (-u_i) == -<u, x>`.
proof fn lemma_sum_neg_dot(x: Seq<int>, u: Seq<int>, n: nat)
    requires x.len() == n,
    ensures fsum(n, |i: int| fmul(coef(x, i), fneg(coef(u, i)))) == fneg(dot(u, x)),
{
    let m = if u.len() > n { u.len() } else { n };
    let c = |i: int| fmul(coef(u, i), coef(x, i));
    let t = |i: int| fmul(coef(x, i), fneg(coef(u, i)));
    lemma_dot_coef(u, x, m);
    assert forall|i: int| 0 <= i < m implies #[trigger] t(i) == fmul(Q() - 1, c(i)) by {
        lemma_fneg_mul(coef(u, i), coef(x, i));
        lemma_fmul_comm(coef(x, i), fneg(coef(u, i)));
        lemma_fmul_m1(c(i));
    }
    lemma_fsum_scale(m, Q() - 1, c, t);
    lemma_fmul_m1(dot(u, x));
    assert forall|i: int| n <= i < m implies #[trigger] t(i) == 0 by {
        lemma_fmul_zero(fneg(coef(u, i)));
    }
    lemma_fsum_tail_zero(n, m, t);
}

/// A Boolean vector with `x_0 = 1`.
pub open spec fn bool_vec(x: Seq<int>, n1: nat) -> bool {
    &&& x.len() == n1
    &&& n1 >= 1
    &&& x[0] == 1
    &&& forall|i: int| 0 <= i < n1 ==> #[trigger] x[i] == 0 || x[i] == 1
}

/// The table sums give the values of `witness_values`: `sum_i x_i A_i(pt) == wv_a`.
pub proof fn lemma_wv_sum_a(q: Qap, s: SpecSystem, x: Seq<int>, pos: int)
    requires q.wf(), bool_vec(x, (q.n_vars + 1) as nat), 0 <= pos < q.d,
    ensures fsum((q.n_vars + 1) as nat, |i: int| fmul(coef(x, i), q.arv(s, i, pos))) == wv_a(q, s, x, pos),
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    let n1 = (q.n_vars + 1) as nat;
    let nu = q.nu as int;
    let base = (q.nu * q.n_c) as int;
    let tm = |i: int| fmul(coef(x, i), q.arv(s, i, pos));
    if pos < base {
        let t = pos / nu;
        let f = pos % nu;
        lemma_fundamental_div_mod(pos, nu);
        lemma_mod_bound(pos, nu);
        lemma_div_pos_is_pos(pos, nu);
        assert(t < q.n_c) by {
            if t >= q.n_c {
                assert(nu * t >= nu * q.n_c) by (nonlinear_arith) requires t >= q.n_c, nu >= 1;
            }
        }
        assert(pos == t * nu + f) by {
            lemma_mul_is_commutative(t, nu);
        }
        lemma_wv_gate(q, s, x, t, f);
        let g = s(t);
        let z = z0_at(q, s, pos);
        lemma_rv_gate(q, s, 0, t, f);
        if f < g.products {
            assert forall|i: int| 0 <= i < n1 implies #[trigger] tm(i) == fmul(coef(x, i), fmul(z, coef((g.left)(f), i))) by {
                lemma_rv_gate(q, s, i, t, f);
            }
            lemma_fsum_ext(n1, tm, |i: int| fmul(coef(x, i), fmul(z, coef((g.left)(f), i))));
            lemma_sum_scaled_dot(x, (g.left)(f), z, n1);
        } else if f == g.products {
            assert forall|i: int| 0 <= i < n1 && i != 0 implies #[trigger] tm(i) == 0 by {
                lemma_rv_gate(q, s, i, t, f);
                lemma_fmul_zero(coef(x, i));
            }
            lemma_fsum_one(n1, tm, 0);
            lemma_fmul_one(z);
            lemma_canon_mod(z);
        } else {
            assert forall|i: int| 0 <= i < n1 implies #[trigger] tm(i) == 0 by {
                lemma_rv_gate(q, s, i, t, f);
                lemma_fmul_zero(coef(x, i));
            }
            lemma_fsum_zero(n1, tm);
        }
    } else if pos < q.d - 1 {
        let j = pos - base;
        lemma_wv_col(q, s, x, j);
        assert forall|i: int| 0 <= i < n1 && i != 0 && i != j implies #[trigger] tm(i) == 0 by {
            lemma_rv_col(q, s, i, j);
            lemma_fmul_zero(coef(x, i));
        }
        if j == 0 {
            assert forall|i: int| 0 <= i < n1 implies #[trigger] tm(i) == 0 by {
                lemma_rv_col(q, s, i, j);
                lemma_fmul_zero(coef(x, i));
            }
            lemma_fsum_zero(n1, tm);
        } else {
            lemma_rv_col(q, s, 0, j);
            lemma_rv_col(q, s, j, j);
            lemma_fmul_one(Q() - 1);
            lemma_fmul_one(x[j]);
            lemma_fsum_two(n1, tm, 0, j);
            // (q - 1) + x_j == x_j - 1.
            lemma_mod_add_multiples_vanish(x[j] - 1, Q());
            assert(Q() - 1 + x[j] == Q() + (x[j] - 1));
        }
    } else {
        lemma_wv_rho(q, s, x);
        assert forall|i: int| 0 <= i < n1 && i != 0 implies #[trigger] tm(i) == 0 by {
            lemma_rv_rho(q, s, i);
            lemma_fmul_zero(coef(x, i));
        }
        lemma_rv_rho(q, s, 0);
        lemma_fsum_one(n1, tm, 0);
    }
}

/// `sum_i x_i B_i(pt) == wv_b`.
pub proof fn lemma_wv_sum_b(q: Qap, s: SpecSystem, x: Seq<int>, pos: int)
    requires q.wf(), bool_vec(x, (q.n_vars + 1) as nat), 0 <= pos < q.d,
    ensures fsum((q.n_vars + 1) as nat, |i: int| fmul(coef(x, i), q.brv(s, i, pos))) == wv_b(q, s, x, pos),
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    let n1 = (q.n_vars + 1) as nat;
    let nu = q.nu as int;
    let base = (q.nu * q.n_c) as int;
    let tm = |i: int| fmul(coef(x, i), q.brv(s, i, pos));
    if pos < base {
        let t = pos / nu;
        let f = pos % nu;
        lemma_fundamental_div_mod(pos, nu);
        lemma_mod_bound(pos, nu);
        lemma_div_pos_is_pos(pos, nu);
        assert(t < q.n_c) by {
            if t >= q.n_c {
                assert(nu * t >= nu * q.n_c) by (nonlinear_arith) requires t >= q.n_c, nu >= 1;
            }
        }
        assert(pos == t * nu + f) by {
            lemma_mul_is_commutative(t, nu);
        }
        lemma_wv_gate(q, s, x, t, f);
        let g = s(t);
        if f < g.products {
            assert forall|i: int| 0 <= i < n1 implies #[trigger] tm(i) == fmul(coef(x, i), coef((g.right)(f), i) % Q()) by {
                lemma_rv_gate(q, s, i, t, f);
            }
            lemma_fsum_ext(n1, tm, |i: int| fmul(coef(x, i), coef((g.right)(f), i) % Q()));
            lemma_sum_dot(x, (g.right)(f), n1);
        } else if f == g.products {
            assert forall|i: int| 0 <= i < n1 implies #[trigger] tm(i) == fmul(coef(x, i), fneg(coef(g.linear, i))) by {
                lemma_rv_gate(q, s, i, t, f);
            }
            lemma_fsum_ext(n1, tm, |i: int| fmul(coef(x, i), fneg(coef(g.linear, i))));
            lemma_sum_neg_dot(x, g.linear, n1);
        } else {
            assert forall|i: int| 0 <= i < n1 implies #[trigger] tm(i) == 0 by {
                lemma_rv_gate(q, s, i, t, f);
                lemma_fmul_zero(coef(x, i));
            }
            lemma_fsum_zero(n1, tm);
        }
    } else if pos < q.d - 1 {
        let j = pos - base;
        lemma_wv_col(q, s, x, j);
        assert forall|i: int| 0 <= i < n1 && i != j implies #[trigger] tm(i) == 0 by {
            lemma_rv_col(q, s, i, j);
            lemma_fmul_zero(coef(x, i));
        }
        lemma_rv_col(q, s, j, j);
        lemma_fsum_one(n1, tm, j);
        lemma_fmul_one(x[j]);
        lemma_canon_mod(x[j]);
    } else {
        lemma_wv_rho(q, s, x);
        assert forall|i: int| 0 <= i < n1 && i != 0 implies #[trigger] tm(i) == 0 by {
            lemma_rv_rho(q, s, i);
            lemma_fmul_zero(coef(x, i));
        }
        lemma_rv_rho(q, s, 0);
        lemma_fsum_one(n1, tm, 0);
    }
}

} // verus!

verus! {

/// `A_x(y) == a(y)` for the interpolant `a` of the values `wv_a`.
pub proof fn lemma_ax_eval(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, fa: Seq<int>)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), av.len() == q.d, all_wf(av),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] av[pos].v() == wv_a(q, s, x, pos),
        fa.len() <= q.d, forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
    ensures forall|y: int| #[trigger] peval(a_x(q.sp(), q.spec_qap(s), x), y) == peval(fa, y),
{
    reveal(Qap::arv);
    reveal(Qap::spec_qap);
    lemma_qap_dom(&q);
    lemma_qap_facts(&q);
    let p = q.sp();
    let sb = q.log_nu as nat;
    let dm = q.spec_qap(s);
    let n1 = (q.n_vars + 1) as nat;
    let n = q.d as nat;
    let ax = a_x(p, dm, x);
    let c = |i: int| coef(x, i);
    let lc = lincomb(n1, n, c, dm.a);
    assert(ax =~= lc) by {
        assert forall|m: int| 0 <= m < n implies #[trigger] ax[m] == lc[m] by {
            lemma_fsum_ext(n1, |i: int| fmul(coef(x, i), coef((dm.a)(i), m)), |k: int| fmul(c(k), coef((dm.a)(k), m)));
        }
    }
    assert forall|i: int| 0 <= i < n1 implies (#[trigger] (dm.a)(i)).len() <= n by {
        lemma_a_interp(p, sb, q.dom, s, i);
    }
    let xs = rpts(q.dom, n);
    let vals = fvals(av);
    assert forall|pos: int| 0 <= pos < xs.len() implies #[trigger] peval(ax, xs[pos]) == vals[pos] % Q() by {
        let y = q.dom.pt(pos);
        lemma_peval_lincomb(n1, n, c, dm.a, y);
        assert forall|i: int| 0 <= i < n1 implies #[trigger] fmul(c(i), peval((dm.a)(i), y)) == fmul(coef(x, i), q.arv(s, i, pos)) by {
            lemma_a_interp(p, sb, q.dom, s, i);
            lemma_lean_interp_at(p, sb, q.dom, s, a_vals(p, q.pts(s), s, i), (dm.a)(i), pos);
            lemma_fmod(q.arv(s, i, pos), coef(x, i));
            lemma_fmul_comm(coef(x, i), q.arv(s, i, pos) % Q());
            lemma_fmul_comm(coef(x, i), q.arv(s, i, pos));
        }
        lemma_fsum_ext(n1, |k: int| fmul(c(k), peval((dm.a)(k), y)), |i: int| fmul(coef(x, i), q.arv(s, i, pos)));
        lemma_wv_sum_a(q, s, x, pos);
        lemma_fr_canon(av[pos]);
        lemma_canon_mod(av[pos].v());
    }
    assert forall|pos: int| 0 <= pos < xs.len() implies #[trigger] peval(fa, xs[pos]) == vals[pos] % Q() by {
        lemma_fr_canon(av[pos]);
        lemma_canon_mod(av[pos].v());
    }
    lemma_rpts_distinct(q.dom, n);
    lemma_interp_eq(ax, fa, xs, vals, n);
}

/// `B_x(y) == b(y)` for the interpolant `b` of the values `wv_b`.
pub proof fn lemma_bx_eval(q: Qap, s: SpecSystem, x: Seq<int>, bv: Seq<Fr>, fb: Seq<int>)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), bv.len() == q.d, all_wf(bv),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] bv[pos].v() == wv_b(q, s, x, pos),
        fb.len() <= q.d, forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
    ensures forall|y: int| #[trigger] peval(b_x(q.sp(), q.spec_qap(s), x), y) == peval(fb, y),
{
    reveal(Qap::brv);
    reveal(Qap::spec_qap);
    lemma_qap_dom(&q);
    lemma_qap_facts(&q);
    let p = q.sp();
    let sb = q.log_nu as nat;
    let dm = q.spec_qap(s);
    let n1 = (q.n_vars + 1) as nat;
    let n = q.d as nat;
    let bx = b_x(p, dm, x);
    let c = |i: int| coef(x, i);
    let lc = lincomb(n1, n, c, dm.b);
    assert(bx =~= lc) by {
        assert forall|m: int| 0 <= m < n implies #[trigger] bx[m] == lc[m] by {
            lemma_fsum_ext(n1, |i: int| fmul(coef(x, i), coef((dm.b)(i), m)), |k: int| fmul(c(k), coef((dm.b)(k), m)));
        }
    }
    assert forall|i: int| 0 <= i < n1 implies (#[trigger] (dm.b)(i)).len() <= n by {
        lemma_b_interp(p, sb, q.dom, s, i);
    }
    let xs = rpts(q.dom, n);
    let vals = fvals(bv);
    assert forall|pos: int| 0 <= pos < xs.len() implies #[trigger] peval(bx, xs[pos]) == vals[pos] % Q() by {
        let y = q.dom.pt(pos);
        lemma_peval_lincomb(n1, n, c, dm.b, y);
        assert forall|i: int| 0 <= i < n1 implies #[trigger] fmul(c(i), peval((dm.b)(i), y)) == fmul(coef(x, i), q.brv(s, i, pos)) by {
            lemma_b_interp(p, sb, q.dom, s, i);
            lemma_lean_interp_at(p, sb, q.dom, s, b_vals(p, q.pts(s), s, i), (dm.b)(i), pos);
            lemma_fmod(q.brv(s, i, pos), coef(x, i));
            lemma_fmul_comm(coef(x, i), q.brv(s, i, pos) % Q());
            lemma_fmul_comm(coef(x, i), q.brv(s, i, pos));
        }
        lemma_fsum_ext(n1, |k: int| fmul(c(k), peval((dm.b)(k), y)), |i: int| fmul(coef(x, i), q.brv(s, i, pos)));
        lemma_wv_sum_b(q, s, x, pos);
        lemma_fr_canon(bv[pos]);
        lemma_canon_mod(bv[pos].v());
    }
    assert forall|pos: int| 0 <= pos < xs.len() implies #[trigger] peval(fb, xs[pos]) == vals[pos] % Q() by {
        lemma_fr_canon(bv[pos]);
        lemma_canon_mod(bv[pos].v());
    }
    lemma_rpts_distinct(q.dom, n);
    lemma_interp_eq(bx, fb, xs, vals, n);
}

/// At a point of `[0, D - 1)`: `A B == Z0 R` (gates), and `A B == 0 == Z0` (columns).
pub proof fn lemma_pos_rel(q: Qap, s: SpecSystem, x: Seq<int>, pos: int)
    requires q.wf(), bool_vec(x, (q.n_vars + 1) as nat), 0 <= pos < q.d - 1,
    ensures
        z0_at(q, s, pos) == pdiff(q.dom, (q.nu * q.n_c) as int, (q.n_vars + 2) as nat, q.dom.pt(pos)),
        pos < q.nu * q.n_c ==> fmul(wv_a(q, s, x, pos), wv_b(q, s, x, pos)) == fmul(z0_at(q, s, pos), wv_r(q, s, x, pos)),
        pos >= q.nu * q.n_c ==> fmul(wv_a(q, s, x, pos), wv_b(q, s, x, pos)) == 0 && z0_at(q, s, pos) == 0,
{
    lemma_qap_tiles(&q);
    lemma_qap_facts(&q);
    lemma_q_pos();
    lemma_z0_eval(q.sp(), q.log_nu as nat, q.dom, s, q.dom.pt(pos));
    let nu = q.nu as int;
    let base = (q.nu * q.n_c) as int;
    if pos < base {
        let t = pos / nu;
        let f = pos % nu;
        lemma_fundamental_div_mod(pos, nu);
        lemma_mod_bound(pos, nu);
        lemma_div_pos_is_pos(pos, nu);
        assert(t < q.n_c) by {
            if t >= q.n_c {
                assert(nu * t >= nu * q.n_c) by (nonlinear_arith) requires t >= q.n_c, nu >= 1;
            }
        }
        assert(pos == t * nu + f) by {
            lemma_mul_is_commutative(t, nu);
        }
        lemma_wv_gate(q, s, x, t, f);
        let g = s(t);
        let z = z0_at(q, s, pos);
        if f < g.products {
            lemma_fmul_assoc(z, dot((g.left)(f), x), dot((g.right)(f), x));
        } else if f == g.products {
        } else {
            lemma_fmul_zero(z);
            lemma_fmul_zero(0);
        }
    } else {
        lemma_pdiff_root(q.dom, base, (q.n_vars + 2) as nat, pos);
        let j = pos - base;
        lemma_wv_col(q, s, x, j);
        if j == 0 {
            lemma_fmul_zero(x[j]);
        } else {
            if x[j] == 0 {
                lemma_fmul_zero(fsub(x[j], 1));
            } else {
                assert(fsub(1, 1) == 0);
                lemma_fmul_zero(x[j]);
            }
        }
    }
}

/// `Z_P(x) = Z(x) (x - rho)` with `Z_P(rho) = 0`; and `rho` of the spec points.
pub proof fn lemma_rho_spec(q: Qap, s: SpecSystem)
    requires q.wf(),
    ensures q.pts(s).rho == q.rho.v(), q.spec_qap(s).pts.rho == q.rho.v(),
{
    lemma_spec_qap(q, s);
    lemma_qap_tiles(&q);
    lemma_qap_facts(&q);
    lemma_bitrev_spec((q.d - 1) as nat, q.dom.log as nat);
}

/// The coset facts of `witness_polys` at point `j`.
pub open spec fn kfacts(q: Qap, fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>, hk: Seq<int>, ho: Seq<int>, zri: int, j: int) -> bool {
    let y = cpt(q, j);
    let ab = fmul(peval(fa, y), peval(fb, y));
    let z0r = fmul(z0_y(q, y), peval(fr_, y));
    let zz = zz_at(q, y);
    &&& fmul(peval(hk, y), zp_at(q, y)) == fsub(fsub(ab, z0r), fmul(zz, zri))
    &&& fmul(peval(ho, y), zz) == fsub(ab, z0r)
}

/// The value of `L - R` for `L = A B - lr`, `R = hk (z (X - rho)) + z0 r`.
proof fn lemma_eval1(ax: Seq<int>, bx: Seq<int>, lr: Seq<int>, hk: Seq<int>, z: Seq<int>, rho: int, z0: Seq<int>, r: Seq<int>, y: int)
    ensures peval(psub(psub(pmul(ax, bx), lr), padd(pmul(hk, pmul(z, x_minus(rho))), pmul(z0, r))), y)
        == fsub(fsub(fmul(peval(ax, y), peval(bx, y)), peval(lr, y)),
                fadd(fmul(peval(hk, y), fmul(peval(z, y), fsub(y, rho))), fmul(peval(z0, y), peval(r, y)))),
{
    let l1 = psub(pmul(ax, bx), lr);
    let r1 = padd(pmul(hk, pmul(z, x_minus(rho))), pmul(z0, r));
    lemma_peval_psub(l1, r1, y);
    lemma_peval_psub(pmul(ax, bx), lr, y);
    lemma_peval_pmul(ax, bx, y);
    lemma_peval_padd(pmul(hk, pmul(z, x_minus(rho))), pmul(z0, r), y);
    lemma_peval_pmul(hk, pmul(z, x_minus(rho)), y);
    lemma_peval_pmul(z, x_minus(rho), y);
    lemma_peval_xminus(rho, y);
    lemma_peval_pmul(z0, r, y);
}

/// The value of `A B - (ho z + z0 r)`.
proof fn lemma_eval2(ax: Seq<int>, bx: Seq<int>, ho: Seq<int>, z: Seq<int>, z0: Seq<int>, r: Seq<int>, y: int)
    ensures peval(psub(pmul(ax, bx), padd(pmul(ho, z), pmul(z0, r))), y)
        == fsub(fmul(peval(ax, y), peval(bx, y)), fadd(fmul(peval(ho, y), peval(z, y)), fmul(peval(z0, y), peval(r, y)))),
{
    lemma_peval_psub(pmul(ax, bx), padd(pmul(ho, z), pmul(z0, r)), y);
    lemma_peval_pmul(ax, bx, y);
    lemma_peval_padd(pmul(ho, z), pmul(z0, r), y);
    lemma_peval_pmul(ho, z, y);
    lemma_peval_pmul(z0, r, y);
}

/// `peq(l, r)` from a zero difference.
proof fn lemma_peq_of_diff(l: Seq<int>, r: Seq<int>)
    requires forall|k: int| 0 <= k < psub(l, r).len() ==> #[trigger] psub(l, r)[k] == 0,
    ensures peq(l, r),
{
    lemma_q_pos();
    assert forall|k: int| #[trigger] coef(l, k) % Q() == coef(r, k) % Q() by {
        if 0 <= k < psub(l, r).len() {
            assert(psub(l, r)[k] == fsub(coef(l, k), coef(r, k)));
            lemma_fsub_zero(coef(l, k), coef(r, k));
        } else {
            assert(coef(l, k) == 0 && coef(r, k) == 0);
        }
    }
}

/// `psub` has canonical coefficients.
proof fn lemma_psub_canon(l: Seq<int>, r: Seq<int>)
    ensures canon_seq(psub(l, r)),
{
    assert forall|k: int| 0 <= k < psub(l, r).len() implies canon(#[trigger] psub(l, r)[k]) by {
        lemma_canon_ops(coef(l, k), coef(r, k));
    }
}

} // verus!

verus! {

/// `Z(y)`, the product over `[0, D - 1)`.
#[verifier::opaque]
pub open spec fn zz_at(q: Qap, y: int) -> int {
    pdiff(q.dom, 0, (q.d - 1) as nat, y)
}

/// `Z0(y)`, the product over `[nu n_c, D)`.
#[verifier::opaque]
pub open spec fn z0_y(q: Qap, y: int) -> int {
    pdiff(q.dom, (q.nu * q.n_c) as int, (q.n_vars + 2) as nat, y)
}

/// `Z_P(y)`, the product over `[0, D)`.
#[verifier::opaque]
pub open spec fn zp_at(q: Qap, y: int) -> int {
    pdiff(q.dom, 0, q.d as nat, y)
}

/// The products behind `zz_at`, `z0_y`, `zp_at`.
pub proof fn lemma_wrap_facts(q: Qap, y: int)
    ensures
        zz_at(q, y) == pdiff(q.dom, 0, (q.d - 1) as nat, y),
        z0_y(q, y) == pdiff(q.dom, (q.nu * q.n_c) as int, (q.n_vars + 2) as nat, y),
        zp_at(q, y) == pdiff(q.dom, 0, q.d as nat, y),
        canon(zz_at(q, y)), canon(z0_y(q, y)), canon(zp_at(q, y)),
{
    reveal(zz_at);
    reveal(z0_y);
    reveal(zp_at);
    lemma_fprod_canon((q.d - 1) as nat, |k: int| fsub(y, q.dom.pt(0 + k)));
    lemma_fprod_canon((q.n_vars + 2) as nat, |k: int| fsub(y, q.dom.pt((q.nu * q.n_c) as int + k)));
    lemma_fprod_canon(q.d as nat, |k: int| fsub(y, q.dom.pt(0 + k)));
}

/// `Z_P(y) == Z(y) (y - rho)`.
pub proof fn lemma_zp_split2(q: Qap, y: int)
    requires q.wf(),
    ensures zp_at(q, y) == fmul(zz_at(q, y), fsub(y, q.rho.v())), canon(zz_at(q, y)),
{
    lemma_wrap_facts(q, y);
    lemma_zp_split(&q, y);
}

/// Both differences vanish at a point of `[0, D - 1)`.
proof fn lemma_root_vals_p(ab: int, z0r: int, zzv: int, ymr: int, hkv: int, hov: int, lrv: int)
    requires zzv == 0, lrv == 0, ab == z0r, canon(ab),
    ensures
        fsub(fsub(ab, lrv), fadd(fmul(hkv, fmul(zzv, ymr)), z0r)) == 0,
        fsub(ab, fadd(fmul(hov, zzv), z0r)) == 0,
{
    lemma_q_pos();
    lemma_fmul_zero(ymr);
    lemma_fmul_zero(hkv);
    lemma_fmul_zero(hov);
    lemma_fadd_zero(ab);
    lemma_fsub_zero(ab, ab);
}

/// Both differences vanish at a coset point.
proof fn lemma_root_vals_c(ab: int, z0r: int, zzv: int, ymr: int, zp: int, hkv: int, hov: int, lrv: int)
    requires
        canon(ab), zp == fmul(zzv, ymr),
        fmul(hkv, zp) == fsub(fsub(ab, z0r), lrv), fmul(hov, zzv) == fsub(ab, z0r),
    ensures
        fsub(fsub(ab, lrv), fadd(fmul(hkv, fmul(zzv, ymr)), z0r)) == 0,
        fsub(ab, fadd(fmul(hov, zzv), z0r)) == 0,
{
    lemma_q_pos();
    lemma_sub_add_cancel(ab, z0r, lrv);
    lemma_canon_ops(ab, lrv);
    lemma_fsub_zero(fsub(ab, lrv), fsub(ab, lrv));
    lemma_fsub_add(ab, z0r);
    lemma_fsub_zero(ab, ab);
}

/// The values of the spec polynomials of `honest_quotient`.
pub open spec fn ev_ok(q: Qap, s: SpecSystem, x: Seq<int>, fa: Seq<int>, fb: Seq<int>, zri: int) -> bool {
    &&& forall|y: int| #[trigger] peval(a_x(q.sp(), q.spec_qap(s), x), y) == peval(fa, y)
    &&& forall|y: int| #[trigger] peval(b_x(q.sp(), q.spec_qap(s), x), y) == peval(fb, y)
    &&& forall|y: int| #[trigger] peval(q.spec_qap(s).lrho, y) == fmul(zz_at(q, y), zri)
    &&& forall|y: int| #[trigger] peval(q.spec_qap(s).z, y) == zz_at(q, y)
    &&& forall|y: int| #[trigger] peval(q.spec_qap(s).z0, y) == z0_y(q, y)
    &&& q.spec_qap(s).pts.rho == q.rho.v()
}

/// `L - R` of the key relation of Equation (4).
pub open spec fn delta1(q: Qap, s: SpecSystem, x: Seq<int>, hk: Seq<int>, r: Seq<int>) -> Seq<int> {
    let dm = q.spec_qap(s);
    psub(psub(pmul(a_x(q.sp(), dm, x), b_x(q.sp(), dm, x)), dm.lrho),
        padd(pmul(hk, pmul(dm.z, x_minus(dm.pts.rho))), pmul(dm.z0, r)))
}

/// `L - R` of the other relation of Equation (4).
pub open spec fn delta2(q: Qap, s: SpecSystem, x: Seq<int>, ho: Seq<int>, r: Seq<int>) -> Seq<int> {
    let dm = q.spec_qap(s);
    psub(pmul(a_x(q.sp(), dm, x), b_x(q.sp(), dm, x)), padd(pmul(ho, dm.z), pmul(dm.z0, r)))
}

/// The values of `Z` and `Z0`.
proof fn lemma_ev_z(q: Qap, s: SpecSystem)
    requires q.wf(),
    ensures
        forall|y: int| #[trigger] peval(q.spec_qap(s).z, y) == zz_at(q, y),
        forall|y: int| #[trigger] peval(q.spec_qap(s).z0, y) == z0_y(q, y),
{
    lemma_qap_dom(&q);
    lemma_spec_qap(q, s);
    let p = q.sp();
    let sb = q.log_nu as nat;
    assert forall|y: int| #[trigger] peval(q.spec_qap(s).z, y) == zz_at(q, y) by {
        lemma_z_eval(p, sb, q.dom, s, y);
        lemma_wrap_facts(q, y);
    }
    assert forall|y: int| #[trigger] peval(q.spec_qap(s).z0, y) == z0_y(q, y) by {
        lemma_z0_eval(p, sb, q.dom, s, y);
        lemma_wrap_facts(q, y);
    }
}

/// The lengths of `Z`, `Z0`, `L_rho`.
proof fn lemma_z_lens(q: Qap, s: SpecSystem, zri: int)
    requires q.wf(), canon(zri), fmul(q.z_rho.v(), zri) == 1,
    ensures
        q.spec_qap(s).z.len() == q.d, q.spec_qap(s).z0.len() == q.n_vars + 3, q.spec_qap(s).lrho.len() <= q.d,
{
    lemma_qap_facts(&q);
    lemma_lrho_eval(&q, s, zri);
    lemma_spec_qap(q, s);
    let p = q.sp();
    let ps = point_seq(p, q.pts(s));
    lemma_peval_vanish(ps.take(p.n_vars + 1int) + ps.skip(p.n_vars + 2int), 0);
    lemma_peval_vanish(q.pts(s).col_pt.push(q.pts(s).rho), 0);
}

/// The evaluation facts.
proof fn lemma_ev_ok(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, fa: Seq<int>, fb: Seq<int>, zri: int)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat),
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c, all_wf(av), all_wf(bv),
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        fa.len() == q.d, fb.len() == q.d,
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
        canon(zri), fmul(q.z_rho.v(), zri) == 1,
    ensures ev_ok(q, s, x, fa, fb, zri),
{
    lemma_wv_elim(q, s, x, av, bv, rv, q.d as int);
    lemma_ax_eval(q, s, x, av, fa);
    lemma_bx_eval(q, s, x, bv, fb);
    lemma_lrho_eval(&q, s, zri);
    assert forall|y: int| #[trigger] peval(q.spec_qap(s).lrho, y) == fmul(zz_at(q, y), zri) by {
        lemma_wrap_facts(q, y);
    }
    lemma_rho_spec(q, s);
    lemma_ev_z(q, s);
}

/// The lengths of the differences.
proof fn lemma_delta_lens(q: Qap, s: SpecSystem, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, r: Seq<int>, zri: int)
    requires
        q.wf(), hk.len() == q.d - 1, ho.len() == q.d, r.len() == q.nu * q.n_c, canon(zri), fmul(q.z_rho.v(), zri) == 1,
    ensures
        delta1(q, s, x, hk, r).len() <= 2 * q.d - 1, delta2(q, s, x, ho, r).len() <= 2 * q.d - 1,
        canon_seq(delta1(q, s, x, hk, r)), canon_seq(delta2(q, s, x, ho, r)),
{
    lemma_qap_dom(&q);
    lemma_p2_pos(q.log_nu as nat);
    assert(q.nu * q.n_c >= 1) by (nonlinear_arith) requires q.nu >= 1, q.n_c >= 1;
    lemma_z_lens(q, s, zri);
    let p = q.sp();
    let dm = q.spec_qap(s);
    let n = q.d as int;
    let ax = a_x(p, dm, x);
    let bx = b_x(p, dm, x);
    assert(pmul(ax, bx).len() == 2 * n - 1);
    assert(pmul(dm.z, x_minus(dm.pts.rho)).len() == n + 1);
    assert(pmul(hk, pmul(dm.z, x_minus(dm.pts.rho))).len() == 2 * n - 1);
    assert(pmul(dm.z0, r).len() == n);
    assert(pmul(ho, dm.z).len() == 2 * n - 1);
    let l1 = psub(pmul(ax, bx), dm.lrho);
    let r1 = padd(pmul(hk, pmul(dm.z, x_minus(dm.pts.rho))), pmul(dm.z0, r));
    lemma_psub_canon(l1, r1);
    lemma_psub_canon(pmul(ax, bx), padd(pmul(ho, dm.z), pmul(dm.z0, r)));
}

/// The differences vanish at a point of `[0, D - 1)`.
proof fn lemma_delta_root_p(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>,
    fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>, hk: Seq<int>, ho: Seq<int>, zri: int, k: int)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), ev_ok(q, s, x, fa, fb, zri), 0 <= k < q.d - 1,
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c,
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
    ensures
        peval(delta1(q, s, x, hk, fr_), q.dom.pt(k)) == 0,
        peval(delta2(q, s, x, ho, fr_), q.dom.pt(k)) == 0,
{
    lemma_qap_facts(&q);
    lemma_wv_elim(q, s, x, av, bv, rv, q.d as int);
    let p = q.sp();
    let dm = q.spec_qap(s);
    let ax = a_x(p, dm, x);
    let bx = b_x(p, dm, x);
    let y = q.dom.pt(k);
    lemma_eval1(ax, bx, dm.lrho, hk, dm.z, dm.pts.rho, dm.z0, fr_, y);
    lemma_eval2(ax, bx, ho, dm.z, dm.z0, fr_, y);
    let ab = fmul(peval(ax, y), peval(bx, y));
    lemma_canon_ops(peval(ax, y), peval(bx, y));
    lemma_pdiff_root(q.dom, 0, (q.d - 1) as nat, k);
    lemma_wrap_facts(q, y);
    lemma_fmul_zero(zri);
    lemma_pos_rel(q, s, x, k);
    if k >= q.nu * q.n_c {
        lemma_fmul_zero(peval(fr_, y));
    }
    lemma_root_vals_p(ab, fmul(peval(dm.z0, y), peval(fr_, y)), peval(dm.z, y), fsub(y, dm.pts.rho),
        peval(hk, y), peval(ho, y), peval(dm.lrho, y));
}

/// The differences vanish at coset point `j`.
proof fn lemma_delta_root_c(q: Qap, s: SpecSystem, x: Seq<int>, fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>,
    hk: Seq<int>, ho: Seq<int>, zri: int, j: int)
    requires
        q.wf(), ev_ok(q, s, x, fa, fb, zri), 0 <= j < q.dom.size, kfacts(q, fa, fb, fr_, hk, ho, zri, j),
    ensures
        peval(delta1(q, s, x, hk, fr_), cpt(q, j)) == 0,
        peval(delta2(q, s, x, ho, fr_), cpt(q, j)) == 0,
{
    let p = q.sp();
    let dm = q.spec_qap(s);
    let ax = a_x(p, dm, x);
    let bx = b_x(p, dm, x);
    let y = cpt(q, j);
    lemma_eval1(ax, bx, dm.lrho, hk, dm.z, dm.pts.rho, dm.z0, fr_, y);
    lemma_eval2(ax, bx, ho, dm.z, dm.z0, fr_, y);
    let ab = fmul(peval(ax, y), peval(bx, y));
    lemma_canon_ops(peval(ax, y), peval(bx, y));
    lemma_zp_split2(q, y);
    lemma_root_vals_c(ab, fmul(peval(dm.z0, y), peval(fr_, y)), peval(dm.z, y), fsub(y, dm.pts.rho), zp_at(q, y),
        peval(hk, y), peval(ho, y), peval(dm.lrho, y));
}

/// Equation (4) for the outputs of `witness_polys`: the quotient relations
/// of `honest_quotient` hold, by root counting on the `D - 1` points of
/// `[0, D - 1)` and the `|H|` points of the coset `g H`.
pub proof fn lemma_honest(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>,
    fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>, hk: Seq<int>, ho: Seq<int>, zri: int)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat),
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c, all_wf(av), all_wf(bv), all_wf(rv),
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        fa.len() == q.d, fb.len() == q.d, fr_.len() == q.nu * q.n_c,
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
        canon(zri), fmul(q.z_rho.v(), zri) == 1,
        hk.len() == q.d - 1, ho.len() == q.d,
        forall|j: int| 0 <= j < q.dom.size ==> #[trigger] kfacts(q, fa, fb, fr_, hk, ho, zri, j),
        forall|k: int| 0 <= k < fr_.len() && k % (q.nu as int) == 0 ==> #[trigger] fr_[k] == 0,
    ensures honest_quotient(q.sp(), q.spec_qap(s), x, hk, ho, fr_),
{
    lemma_qap_facts(&q);
    lemma_ev_ok(q, s, x, av, bv, rv, fa, fb, zri);
    lemma_delta_lens(q, s, x, hk, ho, fr_, zri);
    let d1 = delta1(q, s, x, hk, fr_);
    let d2 = delta2(q, s, x, ho, fr_);
    let n0 = (q.d - 1) as nat;
    let xs = rpts(q.dom, n0) + cpts(q);
    lemma_roots_distinct(q);
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] peval(d1, xs[k]) == 0 by {
        if k < n0 {
            lemma_delta_root_p(q, s, x, av, bv, rv, fa, fb, fr_, hk, ho, zri, k);
        } else {
            lemma_delta_root_c(q, s, x, fa, fb, fr_, hk, ho, zri, k - n0);
        }
    }
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] peval(d2, xs[k]) == 0 by {
        if k < n0 {
            lemma_delta_root_p(q, s, x, av, bv, rv, fa, fb, fr_, hk, ho, zri, k);
        } else {
            lemma_delta_root_c(q, s, x, fa, fb, fr_, hk, ho, zri, k - n0);
        }
    }
    lemma_roots_zero(d1, xs);
    lemma_roots_zero(d2, xs);
    let p = q.sp();
    let dm = q.spec_qap(s);
    let ab = pmul(a_x(p, dm, x), b_x(p, dm, x));
    lemma_peq_of_diff(psub(ab, dm.lrho), padd(pmul(hk, pmul(dm.z, x_minus(dm.pts.rho))), pmul(dm.z0, fr_)));
    lemma_peq_of_diff(ab, padd(pmul(ho, dm.z), pmul(dm.z0, fr_)));
}

} // verus!

verus! {

// ---------------------------------------------------------------------------
// Exec helpers for witness_polys.
// ---------------------------------------------------------------------------

/// `v` padded with zeros to length `n`.
pub fn pad(v: &Vec<Fr>, n: usize) -> (r: Vec<Fr>)
    requires all_wf(v@), v.len() <= n,
    ensures
        r.len() == n, all_wf(r@),
        forall|y: int| #[trigger] peval(fvals(r@), y) == peval(fvals(v@), y),
{
    let mut r: Vec<Fr> = Vec::with_capacity(n);
    let z = crate::field::fr::zero();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, r.len() == i, v.len() <= n, all_wf(v@), z.wf(), z.v() == 0,
            forall|k: int| 0 <= k < i ==> (#[trigger] r[k]).wf() && r[k].v() == (if k < v.len() { v[k].v() } else { 0 }),
        decreases n - i,
    {
        if i < v.len() {
            r.push(v[i]);
        } else {
            r.push(z);
        }
        i += 1;
    }
    proof {
        assert forall|y: int| #[trigger] peval(fvals(r@), y) == peval(fvals(v@), y) by {
            lemma_peval_pad(fvals(v@), fvals(r@), y);
        }
    }
    r
}

/// The first `n` entries of `v`, when the rest are zero.
pub fn take_low(v: &Vec<Fr>, n: usize) -> (r: Vec<Fr>)
    requires all_wf(v@), n <= v.len(), forall|k: int| n <= k < v.len() ==> (#[trigger] v[k]).v() == 0,
    ensures
        r.len() == n, all_wf(r@), forall|k: int| 0 <= k < n ==> #[trigger] r[k] == v[k],
        forall|y: int| #[trigger] peval(fvals(r@), y) == peval(fvals(v@), y),
{
    let mut r: Vec<Fr> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n <= v.len(), r.len() == i, all_wf(v@), forall|k: int| 0 <= k < i ==> #[trigger] r[k] == v[k],
        decreases n - i,
    {
        r.push(v[i]);
        i += 1;
    }
    proof {
        assert forall|y: int| #[trigger] peval(fvals(r@), y) == peval(fvals(v@), y) by {
            lemma_peval_pad(fvals(r@), fvals(v@), y);
        }
    }
    r
}

/// All entries from `from` on are zero.
pub fn top_zero(v: &Vec<Fr>, from: usize) -> (ok: bool)
    requires all_wf(v@),
    ensures ok == (forall|k: int| from <= k < v.len() ==> (#[trigger] v[k]).v() == 0),
{
    let mut k = from;
    while k < v.len()
        invariant all_wf(v@), from <= k || k == from, forall|j: int| from <= j < k ==> (#[trigger] v[j]).v() == 0,
        decreases v.len() - k,
    {
        if !crate::field::fr::is_zero(&v[k]) {
            return false;
        }
        k += 1;
    }
    true
}

impl Qap {
    /// `R` is allowed: the coefficients at the multiples of `nu` are zero.
    pub fn allowed_check(&self, r: &Vec<Fr>) -> (ok: bool)
        requires self.wf(), all_wf(r@), r.len() == self.nu * self.n_c,
        ensures ok == (forall|k: int| 0 <= k < r.len() && k % (self.nu as int) == 0 ==> (#[trigger] r[k]).v() == 0),
    {
        proof { lemma_qap_facts(self); }
        let nu = self.nu;
        let mut m: usize = 0;
        while m < self.n_c
            invariant
                self.wf(), m <= self.n_c, nu == self.nu, nu >= 1, r.len() == nu * self.n_c, all_wf(r@),
                forall|k: int| 0 <= k < m * nu && k % (nu as int) == 0 ==> (#[trigger] r[k]).v() == 0,
            decreases self.n_c - m,
        {
            proof { lemma_gate_bound(m as int, nu as int, 0, self.n_c as int); }
            if !crate::field::fr::is_zero(&r[m * nu]) {
                proof {
                    lemma_divmod(m as int, nu as int, 0);
                }
                return false;
            }
            proof {
                assert((m + 1) * nu == m * nu + nu) by (nonlinear_arith);
                assert forall|k: int| 0 <= k < (m + 1) * nu && k % (nu as int) == 0 implies (#[trigger] r[k]).v() == 0 by {
                    if k >= m * nu {
                        lemma_fundamental_div_mod(k, nu as int);
                        lemma_divmod(m as int, nu as int, k - m * nu);
                    }
                }
            }
            m += 1;
        }
        proof {
            assert(self.n_c * nu == nu * self.n_c) by (nonlinear_arith);
        }
        true
    }

    /// The values of `h_key` and `h_oth` on the coset `g H`, from the values
    /// of `A_w`, `B_w`, `R_w` there.
    fn quot_vals(&self, ae: &Vec<Fr>, be: &Vec<Fr>, re: &Vec<Fr>, Ghost(zri): Ghost<int>) -> (r: (Vec<Fr>, Vec<Fr>))
        requires
            self.wf(), ae.len() == self.dom.size, be.len() == self.dom.size, re.len() == self.dom.size,
            all_wf(ae@), all_wf(be@), all_wf(re@), canon(zri), inv_pair(self.z_rho.v(), zri),
        ensures
            r.0.len() == self.dom.size, r.1.len() == self.dom.size, all_wf(r.0@), all_wf(r.1@),
            forall|j: int| 0 <= j < self.dom.size ==> #[trigger] qfacts(*self, ae[j].v(), be[j].v(), re[j].v(), r.0[j].v(), r.1[j].v(), zri, j),
    {
        let (ys, zp, xr) = self.coset_table();
        let zpi = batch_inverse(&zp);
        let xri = batch_inverse(&xr);
        self.quot_table(ae, be, re, &ys, &zp, &zpi, &xr, &xri, Ghost(zri))
    }

    /// The coset points, `Z_P` there, and `(y - rho) Z(rho)`.
    fn coset_table(&self) -> (r: (Vec<Fr>, Vec<Fr>, Vec<Fr>))
        requires self.wf(),
        ensures
            r.0.len() == self.dom.size, r.1.len() == self.dom.size, r.2.len() == self.dom.size,
            all_wf(r.1@), all_wf(r.2@),
            forall|i: int| 0 <= i < self.dom.size ==> (#[trigger] r.0[i]).wf() && r.0[i].v() == cpt(*self, i),
            forall|i: int| 0 <= i < self.dom.size ==> (#[trigger] r.1[i]).v() == zp_at(*self, cpt(*self, i)) && r.1[i].v() != 0,
            forall|i: int| 0 <= i < self.dom.size ==> xr_rel(*self, cpt(*self, i), (#[trigger] r.2[i]).v()) && r.2[i].v() != 0,
    {
        proof { lemma_qap_basic(self); }
        let n = self.dom.size;
        let pw = powers(&self.dom.gen, n);
        let mut ys: Vec<Fr> = Vec::with_capacity(n);
        let mut zp: Vec<Fr> = Vec::with_capacity(n);
        let mut xr: Vec<Fr> = Vec::with_capacity(n);
        let mut j: usize = 0;
        while j < n
            invariant
                self.wf(), j <= n, n == self.dom.size, pw.len() == n, ys.len() == j, zp.len() == j, xr.len() == j,
                forall|i: int| 0 <= i < n ==> (#[trigger] pw[i]).wf() && pw[i].v() == fpow(self.dom.gen.v(), i as nat),
                forall|i: int| 0 <= i < j ==> (#[trigger] ys[i]).wf() && ys[i].v() == cpt(*self, i),
                forall|i: int| 0 <= i < j ==> (#[trigger] zp[i]).wf() && zp[i].v() == zp_at(*self, cpt(*self, i)) && zp[i].v() != 0,
                forall|i: int| 0 <= i < j ==> (#[trigger] xr[i]).wf() && xr_rel(*self, cpt(*self, i), xr[i].v()) && xr[i].v() != 0,
            decreases n - j,
        {
            let (y, zpj, xrj) = self.coset_row(j, &pw[j]);
            ys.push(y);
            zp.push(zpj);
            xr.push(xrj);
            j += 1;
        }
        (ys, zp, xr)
    }

    /// The quotient values from the tables of the coset.
    fn quot_table(&self, ae: &Vec<Fr>, be: &Vec<Fr>, re: &Vec<Fr>, ys: &Vec<Fr>, zp: &Vec<Fr>, zpi: &Vec<Fr>,
        xr: &Vec<Fr>, xri: &Vec<Fr>, Ghost(zri): Ghost<int>) -> (r: (Vec<Fr>, Vec<Fr>))
        requires
            self.wf(), ae.len() == self.dom.size, be.len() == self.dom.size, re.len() == self.dom.size,
            ys.len() == self.dom.size, zp.len() == self.dom.size, zpi.len() == self.dom.size,
            xr.len() == self.dom.size, xri.len() == self.dom.size,
            all_wf(ae@), all_wf(be@), all_wf(re@), all_wf(zpi@), all_wf(xri@), canon(zri), inv_pair(self.z_rho.v(), zri),
            forall|i: int| 0 <= i < self.dom.size ==> (#[trigger] ys[i]).wf() && ys[i].v() == cpt(*self, i),
            forall|i: int| 0 <= i < self.dom.size ==> (#[trigger] zp[i]).v() == zp_at(*self, cpt(*self, i)),
            forall|i: int| 0 <= i < self.dom.size ==> xr_rel(*self, cpt(*self, i), (#[trigger] xr[i]).v()),
            forall|i: int| 0 <= i < self.dom.size ==> #[trigger] fmul(zp[i].v(), zpi[i].v()) == 1,
            forall|i: int| 0 <= i < self.dom.size ==> #[trigger] fmul(xr[i].v(), xri[i].v()) == 1,
        ensures
            r.0.len() == self.dom.size, r.1.len() == self.dom.size, all_wf(r.0@), all_wf(r.1@),
            forall|j: int| 0 <= j < self.dom.size ==> #[trigger] qfacts(*self, ae[j].v(), be[j].v(), re[j].v(), r.0[j].v(), r.1[j].v(), zri, j),
    {
        let n = self.dom.size;
        let mut hk: Vec<Fr> = Vec::with_capacity(n);
        let mut ho: Vec<Fr> = Vec::with_capacity(n);
        let mut j: usize = 0;
        while j < n
            invariant
                self.wf(), j <= n, n == self.dom.size, ys.len() == n, zp.len() == n, xr.len() == n, zpi.len() == n, xri.len() == n,
                ae.len() == n, be.len() == n, re.len() == n, all_wf(ae@), all_wf(be@), all_wf(re@), all_wf(zpi@), all_wf(xri@),
                canon(zri), inv_pair(self.z_rho.v(), zri), hk.len() == j, ho.len() == j,
                forall|i: int| 0 <= i < n ==> (#[trigger] ys[i]).wf() && ys[i].v() == cpt(*self, i),
                forall|i: int| 0 <= i < n ==> (#[trigger] zp[i]).v() == zp_at(*self, cpt(*self, i)),
                forall|i: int| 0 <= i < n ==> xr_rel(*self, cpt(*self, i), (#[trigger] xr[i]).v()),
                forall|i: int| 0 <= i < n ==> #[trigger] fmul(zp[i].v(), zpi[i].v()) == 1,
                forall|i: int| 0 <= i < n ==> #[trigger] fmul(xr[i].v(), xri[i].v()) == 1,
                forall|i: int| 0 <= i < j ==> (#[trigger] hk[i]).wf() && ho[i].wf()
                    && qfacts(*self, ae[i].v(), be[i].v(), re[i].v(), hk[i].v(), ho[i].v(), zri, i),
                forall|i: int| 0 <= i < j ==> (#[trigger] ho[i]).wf(),
            decreases n - j,
        {
            proof {
                assert(ys[j as int].v() == cpt(*self, j as int));
                assert(inv_pair(zp[j as int].v(), zpi[j as int].v())) by {
                    reveal(inv_pair);
                    assert(fmul(zp[j as int].v(), zpi[j as int].v()) == 1);
                }
                assert(inv_pair(xr[j as int].v(), xri[j as int].v())) by {
                    reveal(inv_pair);
                    assert(fmul(xr[j as int].v(), xri[j as int].v()) == 1);
                }
                assert(xr_rel(*self, cpt(*self, j as int), xr[j as int].v()));
            }
            let (h1, h2) = self.quot_one(&ys[j], &ae[j], &be[j], &re[j], &zp[j], &zpi[j], &xr[j], &xri[j], Ghost(zri), Ghost(j as int));
            hk.push(h1);
            ho.push(h2);
            j += 1;
        }
        (hk, ho)
    }

    /// Coset point `j`, `Z_P` there, and `(y - rho) Z(rho)`.
    fn coset_row(&self, j: usize, pwj: &Fr) -> (r: (Fr, Fr, Fr))
        requires self.wf(), j < self.dom.size, pwj.wf(), pwj.v() == fpow(self.dom.gen.v(), j as nat),
        ensures
            r.0.wf(), r.0.v() == cpt(*self, j as int),
            r.1.wf(), r.1.v() == zp_at(*self, cpt(*self, j as int)), r.1.v() != 0,
            r.2.wf(), xr_rel(*self, cpt(*self, j as int), r.2.v()), r.2.v() != 0,
    {
        proof { lemma_qap_basic(self); }
        let y = crate::field::fr::mul(&self.shift, pwj);
        let zpj = self.zp_cpt(&y, Ghost(j as int));
        let xrj = self.xr_cpt(&y, Ghost(j as int));
        (y, zpj, xrj)
    }

    /// `Z_P` at coset point `j`.
    #[verifier::spinoff_prover]
    fn zp_cpt(&self, y: &Fr, Ghost(j): Ghost<int>) -> (r: Fr)
        requires self.wf(), 0 <= j < self.dom.size, y.wf(), y.v() == cpt(*self, j),
        ensures r.wf(), r.v() == zp_at(*self, y.v()), r.v() != 0,
    {
        let zpj = self.z_p(y);
        proof {
            lemma_qap_facts(self);
            lemma_cpt_pdiff(*self, j, 0, self.d as nat);
            lemma_wrap_facts(*self, y.v());
        }
        zpj
    }

    /// `(y - rho) Z(rho)` at coset point `j`.
    #[verifier::spinoff_prover]
    fn xr_cpt(&self, y: &Fr, Ghost(j): Ghost<int>) -> (r: Fr)
        requires self.wf(), 0 <= j < self.dom.size, y.wf(), y.v() == cpt(*self, j),
        ensures r.wf(), xr_rel(*self, y.v(), r.v()), r.v() != 0,
    {
        proof { lemma_qap_basic(self); }
        let ymr = crate::field::fr::sub(y, &self.rho);
        let xrj = crate::field::fr::mul(&ymr, &self.z_rho);
        proof {
            lemma_cpt_rho(*self, j);
            lemma_fr_canon(self.z_rho);
            lemma_fr_canon(ymr);
            lemma_fmul_nonzero(ymr.v(), self.z_rho.v());
            assert(xr_rel(*self, y.v(), xrj.v())) by {
                reveal(xr_rel);
            }
        }
        xrj
    }

    /// The quotient values at one coset point.
    #[verifier::spinoff_prover]
    fn quot_one(&self, y: &Fr, ae: &Fr, be: &Fr, re: &Fr, zp: &Fr, zpi: &Fr, xr: &Fr, xri: &Fr, Ghost(zri): Ghost<int>, Ghost(j): Ghost<int>)
        -> (r: (Fr, Fr))
        requires
            self.wf(), 0 <= j < self.dom.size, y.wf(), y.v() == cpt(*self, j), ae.wf(), be.wf(), re.wf(), zpi.wf(), xri.wf(),
            zp.v() == zp_at(*self, y.v()), inv_pair(zp.v(), zpi.v()),
            xr_rel(*self, y.v(), xr.v()), inv_pair(xr.v(), xri.v()),
            canon(zri), inv_pair(self.z_rho.v(), zri),
        ensures r.0.wf(), r.1.wf(), qfacts(*self, ae.v(), be.v(), re.v(), r.0.v(), r.1.v(), zri, j),
    {
        proof { lemma_qap_basic(self); }
        let z0 = self.z0_raw(y);
        let num = num_val(ae, be, &z0, re);
        let (h1, h2) = hk_ho(&num, zpi, xri, y, &self.rho);
        proof {
            lemma_fr_canon(*zpi);
            lemma_fr_canon(*xri);
            lemma_quot_one(*self, y.v(), ae.v(), be.v(), re.v(), zp.v(), zpi.v(), xr.v(), xri.v(), zri, j, z0.v(), h1.v(), h2.v());
        }
        (h1, h2)
    }
}

/// `a b == 1`.
#[verifier::opaque]
pub open spec fn inv_pair(a: int, b: int) -> bool {
    fmul(a, b) == 1
}

/// `xr == (y - rho) Z(rho)`.
#[verifier::opaque]
pub open spec fn xr_rel(q: Qap, y: int, xr: int) -> bool {
    xr == fmul(fsub(y, q.rho.v()), q.z_rho.v())
}

/// `ae be - z0 re`.
fn num_val(ae: &Fr, be: &Fr, z0: &Fr, re: &Fr) -> (r: Fr)
    requires ae.wf(), be.wf(), z0.wf(), re.wf(),
    ensures r.wf(), r.v() == fsub(fmul(ae.v(), be.v()), fmul(z0.v(), re.v())),
{
    let ab = crate::field::fr::mul(ae, be);
    let z0r = crate::field::fr::mul(z0, re);
    crate::field::fr::sub(&ab, &z0r)
}

/// `(num zpi - xri, num zpi (y - rho))`.
fn hk_ho(num: &Fr, zpi: &Fr, xri: &Fr, y: &Fr, rho: &Fr) -> (r: (Fr, Fr))
    requires num.wf(), zpi.wf(), xri.wf(), y.wf(), rho.wf(),
    ensures
        r.0.wf(), r.1.wf(),
        r.0.v() == fsub(fmul(num.v(), zpi.v()), xri.v()),
        r.1.v() == fmul(fmul(num.v(), zpi.v()), fsub(y.v(), rho.v())),
{
    let base = crate::field::fr::mul(num, zpi);
    let h1 = crate::field::fr::sub(&base, xri);
    let ymr = crate::field::fr::sub(y, rho);
    let h2 = crate::field::fr::mul(&base, &ymr);
    (h1, h2)
}

/// The algebra of `quot_one`.
proof fn lemma_quot_one(q: Qap, y: int, ae: int, be: int, re: int, zp: int, zpi: int, xr: int, xri: int, zri: int, j: int,
    z0: int, h1: int, h2: int)
    requires
        q.wf(), y == cpt(q, j), canon(zpi), canon(xri), canon(zri),
        zp == zp_at(q, y), inv_pair(zp, zpi),
        xr_rel(q, y, xr), inv_pair(xr, xri), inv_pair(q.z_rho.v(), zri),
        z0 == pdiff(q.dom, (q.nu * q.n_c) as int, (q.n_vars + 2) as nat, y),
        h1 == fsub(fmul(fsub(fmul(ae, be), fmul(z0, re)), zpi), xri),
        h2 == fmul(fmul(fsub(fmul(ae, be), fmul(z0, re)), zpi), fsub(y, q.rho.v())),
    ensures qfacts(q, ae, be, re, h1, h2, zri, j),
{
    reveal(inv_pair);
    reveal(xr_rel);
    let zz = zz_at(q, y);
    assert(z0 == z0_y(q, y)) by {
        lemma_wrap_facts(q, y);
    }
    lemma_zp_split2(q, y);
    let ymr = fsub(y, q.rho.v());
    lemma_canon_ops(y, q.rho.v());
    lemma_hk_val(fmul(ae, be), fmul(z0, re), zz, ymr, zp, zpi, q.z_rho.v(), xr, xri, zri, h1);
    lemma_ho_val(fmul(ae, be), fmul(z0, re), zz, ymr, zp, zpi, h2);
}

/// The coset facts in terms of the values at `cpt(q, j)`.
pub open spec fn qfacts(q: Qap, ae: int, be: int, re: int, hk: int, ho: int, zri: int, j: int) -> bool {
    let y = cpt(q, j);
    let ab = fmul(ae, be);
    let z0r = fmul(z0_y(q, y), re);
    let zz = zz_at(q, y);
    &&& fmul(hk, zp_at(q, y)) == fsub(fsub(ab, z0r), fmul(zz, zri))
    &&& fmul(ho, zz) == fsub(ab, z0r)
}

/// The inverse of `Z(rho)` as a spec value.
pub proof fn lemma_zrho_inv(q: Qap) -> (zri: int)
    requires q.wf(),
    ensures canon(zri), fmul(q.z_rho.v(), zri) == 1,
{
    lemma_qap_tiles(&q);
    lemma_fr_canon(q.z_rho);
    axiom_fermat_q(q.z_rho.v());
    lemma_fpow_canon(q.z_rho.v(), (Q() - 2) as nat);
    fpow(q.z_rho.v(), (Q() - 2) as nat)
}

impl Qap {
    /// The quotients `h_key`, `h_oth` and the remainder `R_w` of a Boolean
    /// `w` with `w_0 = 1` (Equation (4)). It interpolates the values of
    /// `A_w`, `B_w`, `R_w`, checks that `R_w` is allowed, evaluates on the
    /// coset `g H`, divides pointwise by `Z_P`, interpolates back, and checks
    /// that the top coefficients vanish. The result is `Some` exactly when
    /// `w` is a witness of a system in shape.
    pub fn witness_polys<F: Fn(usize) -> VConstraint>(&self, get: &F, Ghost(sys): Ghost<SpecSystem>, w: &[bool])
        -> (r: Option<(Vec<Fr>, Vec<Fr>, Vec<Fr>)>)
        requires self.wf(), gives(get, sys, self.n_c as nat, (self.n_vars + 1) as nat),
        ensures
            r is Some <==> (in_shape(self.sp(), sys) && is_witness(self.sp(), sys, bvec(w@))),
            r matches Some((hk, ho, rw)) ==> {
                &&& hk.len() == self.d - 1 && ho.len() == self.d && rw.len() == self.nu * self.n_c
                &&& all_wf(hk@) && all_wf(ho@) && all_wf(rw@)
                &&& honest_quotient(self.sp(), self.spec_qap(sys), bvec(w@), fvals(hk@), fvals(ho@), fvals(rw@))
            },
    {
        proof { lemma_qap_facts(self); }
        let ghost x = bvec(w@);
        let (av, bv, rv) = match self.witness_values(get, Ghost(sys), w) {
            None => {
                proof {
                    if w.len() == self.n_vars + 1 {
                        assert(x[0] == (if w[0] { 1int } else { 0int }));
                    }
                }
                return None;
            },
            Some(t) => t,
        };
        proof {
            assert(bool_vec(x, (self.n_vars + 1) as nat)) by {
                assert(x[0] == 1);
            }
        }
        let a = self.dom.interpolate_prefix(&av);
        let b = self.dom.interpolate_prefix(&bv);
        let r = self.dom.interpolate_prefix(&rv);
        proof { lemma_fvals_canon(r@); lemma_fvals_canon(a@); lemma_fvals_canon(b@); }
        if !self.allowed_check(&r) {
            proof {
                if is_witness(self.sp(), sys, x) {
                    lemma_witness_allowed(*self, sys, x, av@, bv@, rv@, fvals(r@));
                    assert forall|k: int| 0 <= k < r.len() && k % (self.nu as int) == 0 implies (#[trigger] r[k]).v() == 0 by {
                        assert(fvals(r@)[k] == 0);
                    }
                }
            }
            return None;
        }
        let n = self.dom.size;
        let ghost lg = self.dom.log as nat;
        proof { lemma_qap_tiles(self); }
        let ap = pad(&a, n);
        let bp = pad(&b, n);
        let rp = pad(&r, n);
        let ae = coset_fft(&ap, &self.dom.gen, &self.shift, Ghost(lg));
        let be = coset_fft(&bp, &self.dom.gen, &self.shift, Ghost(lg));
        let re = coset_fft(&rp, &self.dom.gen, &self.shift, Ghost(lg));
        let ghost zri = lemma_zrho_inv(*self);
        proof {
            assert(inv_pair(self.z_rho.v(), zri)) by {
                reveal(inv_pair);
            }
        }
        let (hkv, hov) = self.quot_vals(&ae, &be, &re, Ghost(zri));
        proof { lemma_qap_tiles(self); }
        let hkf = coset_ifft(&hkv, &self.dom.gen, &self.shift, Ghost(lg));
        let hof = coset_ifft(&hov, &self.dom.gen, &self.shift, Ghost(lg));
        let ghost (fa, fb, fr_) = (fvals(a@), fvals(b@), fvals(r@));
        proof {
            assert forall|j: int| 0 <= j < n implies #[trigger] kfacts(*self, fa, fb, fr_, fvals(hkf@), fvals(hof@), zri, j) by {
                assert(qfacts(*self, ae[j].v(), be[j].v(), re[j].v(), hkv[j].v(), hov[j].v(), zri, j));
                assert(cpt(*self, j) == fmul(self.shift.v(), fpow(self.dom.gen.v(), j as nat)));
            }
        }
        if !top_zero(&hkf, self.d - 1) || !top_zero(&hof, self.d) {
            proof {
                lemma_fvals_canon(hkf@);
                lemma_fvals_canon(hof@);
                lemma_quot_top(*self, sys, x, av@, bv@, rv@, fa, fb, fr_, fvals(hkf@), fvals(hof@), zri);
                assert(forall|k: int| self.d - 1 <= k < hkf.len() ==> (#[trigger] hkf[k]).v() == 0) by {
                    assert forall|k: int| self.d - 1 <= k < hkf.len() implies (#[trigger] hkf[k]).v() == 0 by {
                        assert(fvals(hkf@)[k] == 0);
                    }
                }
                assert(forall|k: int| self.d <= k < hof.len() ==> (#[trigger] hof[k]).v() == 0) by {
                    assert forall|k: int| self.d <= k < hof.len() implies (#[trigger] hof[k]).v() == 0 by {
                        assert(fvals(hof@)[k] == 0);
                    }
                }
            }
            return None;
        }
        let hk = take_low(&hkf, self.d - 1);
        let ho = take_low(&hof, self.d);
        proof {
            assert forall|j: int| 0 <= j < n implies #[trigger] kfacts(*self, fa, fb, fr_, fvals(hk@), fvals(ho@), zri, j) by {
                assert(kfacts(*self, fa, fb, fr_, fvals(hkf@), fvals(hof@), zri, j));
            }
            lemma_honest(*self, sys, x, av@, bv@, rv@, fa, fb, fr_, fvals(hk@), fvals(ho@), zri);
            lemma_allowed_witness(*self, sys, x, av@, bv@, rv@, fr_);
        }
        Some((hk, ho, r))
    }
}

} // verus!

verus! {

// ---------------------------------------------------------------------------
// Sums over a coset (Lemma 4.7).
// ---------------------------------------------------------------------------

/// `sum_{f < nu} pt(t nu + f)^k == pt(t nu)^k (nu if nu | k else 0)`.
pub proof fn lemma_pow_sum_coset(q: Qap, t: int, k: nat)
    requires q.wf(), 0 <= t < q.n_c,
    ensures
        fsum(q.nu as nat, |f: int| fpow(q.dom.pt(t * (q.nu as int) + f), k))
            == fmul(fpow(q.dom.pt(t * (q.nu as int)), k), if k % (q.nu as nat) == 0 { q.nu as int } else { 0 }),
{
    lemma_qap_facts(&q);
    lemma_qap_dom(&q);
    lemma_q_pos();
    let nu = q.nu as int;
    let sb = q.log_nu as nat;
    let h = q.h();
    let l = q.dom.log as nat;
    let s = (t * nu) as nat;
    assert(t * nu >= 0) by (nonlinear_arith) requires t >= 0, nu >= 1;
    assert(s % p2(sb) == 0) by {
        lemma_divmod(t, nu, 0);
    }
    let g = fpow(h, p2((l - sb) as nat));
    let dk = fpow(q.dom.pt(s as int), k);
    let u = fpow(g, k);
    lemma_root_pow(h, l, (l - sb) as nat);
    assert((l - (l - sb) as nat) as nat == sb);
    // pt(s + f)^k == dk u^{bitrev(f)}.
    let lhs = |f: int| fpow(q.dom.pt(t * nu + f), k);
    let tw = |f: int| fmul(dk, fpow(u, spec_bitrev(f as nat, sb)));
    assert forall|f: int| 0 <= f < nu implies #[trigger] lhs(f) == tw(f) by {
        lemma_block_elem(h, l, s, sb, f as nat);
        assert(s + f as nat == (t * nu + f) as nat);
        let br = spec_bitrev(f as nat, sb);
        lemma_fpow_fmul(q.dom.pt(s as int), fpow(g, br), k);
        lemma_fpow_mul(g, br, k);
        lemma_fpow_mul(g, k, br);
        lemma_mul_is_commutative(br as int, k as int);
    }
    lemma_fsum_ext(q.nu as nat, lhs, tw);
    let gs = |j: int| fpow(u, j as nat);
    let gb = |f: int| fpow(u, spec_bitrev(f as nat, sb));
    assert forall|f: int| 0 <= f < nu implies #[trigger] tw(f) == fmul(dk, gb(f)) by {}
    lemma_fsum_scale(q.nu as nat, dk, gb, tw);
    lemma_fsum_bitrev(sb, gs, gb);
    // The geometric sum.
    let kn = k % (q.nu as nat);
    lemma_fundamental_div_mod(k as int, nu);
    lemma_mod_bound(k as int, nu);
    assert(k == nu * (k / (q.nu as nat)) + kn);
    // g^nu == 1, so u == g^{k mod nu}.
    lemma_fpow_mul(g, q.nu as nat, (k / (q.nu as nat)) as nat);
    lemma_fpow_of_one((k / (q.nu as nat)) as nat);
    lemma_fpow_add(g, (q.nu * (k / (q.nu as nat))) as nat, kn);
    lemma_fpow_canon(g, kn);
    lemma_fmul_one(fpow(g, kn));
    assert(u == fpow(g, kn)) by {
        assert((q.nu * (k / (q.nu as nat))) as nat + kn == k);
    }
    if kn == 0 {
        lemma_fpow_0_1(g);
        assert forall|j: int| 0 <= j < nu implies #[trigger] gs(j) == 1 by {
            lemma_fpow_of_one(j as nat);
        }
        lemma_fsum_const_one(q.nu as nat, gs);
        lemma_small_mod(q.nu as nat, Q() as nat);
    } else {
        lemma_root_distinct(g, sb, kn, 0);
        lemma_fpow_0_1(g);
        lemma_fpow_canon(g, kn);
        lemma_canon_mod(u);
        // u^nu == (g^nu)^k == 1.
        lemma_fpow_mul(g, k, q.nu as nat);
        lemma_fpow_mul(g, q.nu as nat, k);
        lemma_mul_is_commutative(k as int, nu);
        lemma_fpow_of_one(k);
        lemma_geom_zero(u, q.nu as nat);
        lemma_fsum_ext(q.nu as nat, gs, |j: int| fpow(u, j as nat));
        lemma_fmul_zero(dk);
    }
}

/// `sum_{j < n} f(j) == n` when every term is 1.
proof fn lemma_fsum_const_one(n: nat, f: spec_fn(int) -> int)
    requires forall|j: int| 0 <= j < n ==> #[trigger] f(j) == 1,
    ensures fsum(n, f) == (n as int) % Q(),
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_fsum_const_one((n - 1) as nat, f);
        lemma_mod_noops((n - 1) as int, 1);
        lemma_fmod((n - 1) as int, 1);
    }
}

/// The coefficients of `r` at the multiples of `nu`.
pub open spec fn rsub(q: Qap, r: Seq<int>) -> Seq<int> {
    Seq::new(q.n_c as nat, |m: int| r[m * (q.nu as int)])
}

/// The sum of `R` over coset `t`: `nu sum_m r_{m nu} (delta_t^nu)^m`.
pub proof fn lemma_coset_sum(q: Qap, r: Seq<int>, t: int)
    requires q.wf(), 0 <= t < q.n_c, r.len() == q.nu * q.n_c, canon_seq(r),
    ensures
        fsum(q.nu as nat, |f: int| peval(r, q.dom.pt(t * (q.nu as int) + f)))
            == fmul(q.nu as int, peval(rsub(q, r), fpow(q.dom.pt(t * (q.nu as int)), q.nu as nat))),
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    let nu = q.nu as int;
    let n = r.len();
    let delta = q.dom.pt(t * nu);
    let y = |f: int| q.dom.pt(t * nu + f);
    let row = |f: int| |k: int| fmul(r[k], fpow(y(f), k as nat));
    let col = |k: int| |f: int| fmul(r[k], fpow(y(f), k as nat));
    let g = |f: int| fsum(n, row(f));
    let gk = |k: int| fsum(q.nu as nat, col(k));
    assert forall|f: int| 0 <= f < nu implies #[trigger] peval(r, q.dom.pt(t * nu + f)) == g(f) by {
        lemma_peval_def(r, y(f));
        lemma_fsum_ext(n, pterm(r, y(f)), row(f));
    }
    lemma_fsum_ext(q.nu as nat, |f: int| peval(r, q.dom.pt(t * nu + f)), g);
    lemma_fsum_swap(q.nu as nat, n, row, col, g, gk);
    // gk(k) == r_k delta^k (nu if nu | k else 0).
    let tk = |k: int| fmul(r[k], fmul(fpow(delta, k as nat), if (k as nat) % (q.nu as nat) == 0 { nu } else { 0 }));
    assert forall|k: int| 0 <= k < n implies #[trigger] gk(k) == tk(k) by {
        lemma_pow_sum_coset(q, t, k as nat);
        let pw = |f: int| fpow(q.dom.pt(t * nu + f), k as nat);
        lemma_fsum_ext(q.nu as nat, |f: int| fpow(q.dom.pt(t * (q.nu as int) + f), k as nat), pw);
        lemma_fsum_scale(q.nu as nat, r[k], pw, col(k));
    }
    lemma_fsum_ext(n, gk, tk);
    // Only k = m nu remain.
    let blk = |m: int| |sx: int| tk(m * nu + sx);
    let gm = |m: int| fmul(nu, fmul(rsub(q, r)[m], fpow(fpow(delta, q.nu as nat), m as nat)));
    assert forall|m: int, sx: int| 0 <= m < q.n_c && 0 <= sx < nu implies #[trigger] blk(m)(sx) == tk(m * nu + sx) by {}
    assert forall|m: int| 0 <= m < q.n_c implies #[trigger] gm(m) == fsum(q.nu as nat, blk(m)) by {
        lemma_gate_bound(m, nu, 0, q.n_c as int);
        assert forall|sx: int| 0 <= sx < nu && sx != 0 implies #[trigger] blk(m)(sx) == 0 by {
            lemma_divmod(m, nu, sx);
            lemma_gate_bound(m, nu, sx, q.n_c as int);
            lemma_fmul_zero(fpow(delta, (m * nu + sx) as nat));
            lemma_fmul_zero(r[m * nu + sx]);
        }
        lemma_fsum_one(q.nu as nat, blk(m), 0);
        lemma_divmod(m, nu, 0);
        let mn = m * nu;
        let dm = fpow(delta, mn as nat);
        assert(blk(m)(0) == fmul(r[mn], fmul(dm, nu)));
        // delta^{m nu} == (delta^nu)^m.
        lemma_fpow_mul(delta, q.nu as nat, m as nat);
        assert((q.nu as nat) * (m as nat) == m * nu) by {
            lemma_mul_is_commutative(m, nu);
        }
        assert(mn >= 0);
        lemma_fmul_comm(dm, nu);
        lemma_fmul_left_comm(r[mn], nu, dm);
        lemma_canon_ops(nu, fmul(r[mn], dm));
        lemma_canon_mod(fmul(nu, fmul(r[mn], dm)));
    }
    lemma_mul_is_commutative(q.n_c as int, nu);
    lemma_fsum_block(q.n_c as nat, q.nu as nat, tk, blk, gm);
    let rs = rsub(q, r);
    let d2 = fpow(delta, q.nu as nat);
    let pm = |m: int| fmul(rs[m], fpow(d2, m as nat));
    lemma_fsum_scale(q.n_c as nat, nu, pm, gm);
    lemma_peval_def(rs, d2);
    lemma_fsum_ext(q.n_c as nat, pterm(rs, d2), pm);
}

} // verus!

verus! {

/// `sum_{f < nu} R(pt(t nu + f))`.
pub open spec fn csum(q: Qap, r: Seq<int>, t: int) -> int {
    fsum(q.nu as nat, |f: int| peval(r, q.dom.pt(t * (q.nu as int) + f)))
}

/// An allowed `R` sums to zero over each coset.
pub proof fn lemma_allowed_cosets(q: Qap, r: Seq<int>, t: int)
    requires
        q.wf(), 0 <= t < q.n_c, r.len() == q.nu * q.n_c, canon_seq(r),
        forall|k: int| 0 <= k < r.len() && k % (q.nu as int) == 0 ==> #[trigger] r[k] == 0,
    ensures fsum(q.nu as nat, |f: int| peval(r, q.dom.pt(t * (q.nu as int) + f))) == 0,
{
    lemma_qap_facts(&q);
    lemma_coset_sum(q, r, t);
    let rs = rsub(q, r);
    assert forall|m: int| 0 <= m < rs.len() implies #[trigger] rs[m] == 0 by {
        lemma_divmod(m, q.nu as int, 0);
        lemma_gate_bound(m, q.nu as int, 0, q.n_c as int);
    }
    lemma_peval_zero_coefs(rs, fpow(q.dom.pt(t * (q.nu as int)), q.nu as nat));
    lemma_fmul_zero(q.nu as int);
}

/// If `R` sums to zero over every coset, it is allowed.
pub proof fn lemma_cosets_allowed(q: Qap, r: Seq<int>)
    requires
        q.wf(), r.len() == q.nu * q.n_c, canon_seq(r),
        forall|t: int| 0 <= t < q.n_c ==> #[trigger] csum(q, r, t) == 0,
    ensures forall|k: int| 0 <= k < r.len() && k % (q.nu as int) == 0 ==> #[trigger] r[k] == 0,
{
    lemma_qap_facts(&q);
    lemma_qap_dom(&q);
    lemma_q_pos();
    let nu = q.nu as int;
    let rs = rsub(q, r);
    let h = q.h();
    let l = q.dom.log as nat;
    let sb = q.log_nu as nat;
    let xs = Seq::new(q.n_c as nat, |t: int| fpow(q.dom.pt(t * nu), q.nu as nat));
    assert forall|t: int| 0 <= t < xs.len() implies #[trigger] peval(rs, xs[t]) == 0 by {
        lemma_coset_sum(q, r, t);
        assert(csum(q, r, t) == 0);
        lemma_small_mod(q.nu as nat, Q() as nat);
        lemma_peval_canon(rs, xs[t]);
        lemma_fmul_zero_factor(nu, peval(rs, xs[t]));
    }
    assert(distinct(xs)) by {
        assert forall|a: int, b: int| 0 <= a < xs.len() && 0 <= b < xs.len() && a != b implies
            #[trigger] xs[a] % Q() != #[trigger] xs[b] % Q() by {
            let (sa, sbb) = ((a * nu) as nat, (b * nu) as nat);
            lemma_divmod(a, nu, 0);
            lemma_divmod(b, nu, 0);
            lemma_gate_bound(a, nu, 0, q.n_c as int);
            lemma_gate_bound(b, nu, 0, q.n_c as int);
            if a < b {
                assert(sa + p2(sb) <= sbb) by (nonlinear_arith) requires a < b, sa == a * nu, sbb == b * nu, p2(sb) == nu;
                lemma_distinct_cosets(h, l, sa, sb, sbb);
            } else {
                assert(sbb + p2(sb) <= sa) by (nonlinear_arith) requires b < a, sa == a * nu, sbb == b * nu, p2(sb) == nu;
                lemma_distinct_cosets(h, l, sbb, sb, sa);
            }
            lemma_fpow_canon(q.dom.pt(a * nu), q.nu as nat);
            lemma_fpow_canon(q.dom.pt(b * nu), q.nu as nat);
            lemma_canon_mod(xs[a]);
            lemma_canon_mod(xs[b]);
        }
    }
    assert(canon_seq(rs)) by {
        assert forall|m: int| 0 <= m < rs.len() implies canon(#[trigger] rs[m]) by {
            lemma_gate_bound(m, nu, 0, q.n_c as int);
            lemma_divmod(m, nu, 0);
        }
    }
    lemma_roots_zero(rs, xs);
    assert forall|k: int| 0 <= k < r.len() && k % nu == 0 implies #[trigger] r[k] == 0 by {
        let m = k / nu;
        lemma_fundamental_div_mod(k, nu);
        lemma_div_pos_is_pos(k, nu);
        assert(k == m * nu) by {
            lemma_mul_is_commutative(m, nu);
        }
        assert(m < q.n_c) by {
            if m >= q.n_c {
                assert(m * nu >= q.n_c * nu) by (nonlinear_arith) requires m >= q.n_c, nu >= 1;
                lemma_mul_is_commutative(q.n_c as int, nu);
            }
        }
        assert(rs[m] == 0);
    }
}

/// `sum_f R_x(t nu + f) == sum_f <a_f, x><b_f, x> - <c, x>`.
pub proof fn lemma_rsum(q: Qap, s: SpecSystem, x: Seq<int>, t: int)
    requires q.wf(), 0 <= t < q.n_c, s(t).products < q.nu,
    ensures
        fsum(q.nu as nat, |f: int| wv_r(q, s, x, t * (q.nu as int) + f))
            == fsub(fsum(s(t).products, |f: int| fmul(dot((s(t).left)(f), x), dot((s(t).right)(f), x))), dot(s(t).linear, x)),
{
    lemma_q_pos();
    let nu = q.nu as int;
    let g = s(t);
    let nf = g.products;
    let w = |f: int| wv_r(q, s, x, t * nu + f);
    let p = |f: int| fmul(dot((g.left)(f), x), dot((g.right)(f), x));
    let w2 = |i: int| w(nf + i);
    lemma_fsum_split(nf, (q.nu - nf) as nat, w, w2);
    assert(nf + (q.nu - nf) as nat == q.nu as nat);
    assert forall|f: int| 0 <= f < nf implies #[trigger] w(f) == p(f) by {
        lemma_wv_gate(q, s, x, t, f);
    }
    lemma_fsum_ext(nf, w, p);
    assert forall|i: int| 0 <= i < (q.nu - nf) as nat && i != 0 implies #[trigger] w2(i) == 0 by {
        lemma_wv_gate(q, s, x, t, nf + i);
    }
    lemma_wv_gate(q, s, x, t, nf as int);
    lemma_fsum_one((q.nu - nf) as nat, w2, 0);
    let cw = dot(g.linear, x);
    lemma_canon_ops(cw, cw);
    lemma_canon_mod(fneg(cw));
    lemma_fadd_fneg(fsum(nf, p), cw);
}

/// The sums of `R` over the cosets are the residuals of the constraints.
proof fn lemma_rsum_peval(q: Qap, s: SpecSystem, x: Seq<int>, rv: Seq<Fr>, fr_: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, t: int)
    requires
        q.wf(), 0 <= t < q.n_c, av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c,
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
    ensures
        fsum(q.nu as nat, |f: int| peval(fr_, q.dom.pt(t * (q.nu as int) + f)))
            == fsum(q.nu as nat, |f: int| wv_r(q, s, x, t * (q.nu as int) + f)),
{
    lemma_qap_facts(&q);
    lemma_wv_elim(q, s, x, av, bv, rv, q.d as int);
    let nu = q.nu as int;
    assert forall|f: int| 0 <= f < nu implies #[trigger] peval(fr_, q.dom.pt(t * nu + f)) == wv_r(q, s, x, t * nu + f) by {
        lemma_gate_bound(t, nu, f, q.n_c as int);
    }
    lemma_fsum_ext(q.nu as nat, |f: int| peval(fr_, q.dom.pt(t * nu + f)), |f: int| wv_r(q, s, x, t * nu + f));
}

/// An allowed `R_x` makes `x` a witness.
pub proof fn lemma_allowed_witness(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, fr_: Seq<int>)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), in_shape(q.sp(), s),
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c, wv_upto(q, s, x, av, bv, rv, q.d as int),
        fr_.len() == q.nu * q.n_c, canon_seq(fr_),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
        forall|k: int| 0 <= k < fr_.len() && k % (q.nu as int) == 0 ==> #[trigger] fr_[k] == 0,
    ensures is_witness(q.sp(), s, x),
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    let p = q.sp();
    assert forall|t: int| 0 <= t < p.n_c implies
        fsum(#[trigger] s(t).products, |f: int| fmul(dot((s(t).left)(f), x), dot((s(t).right)(f), x)))
            == fmul(x[0], dot(s(t).linear, x)) by {
        assert(s(t).products <= products_max(p));
        lemma_allowed_cosets(q, fr_, t);
        lemma_rsum_peval(q, s, x, rv, fr_, av, bv, t);
        lemma_rsum(q, s, x, t);
        let ps = fsum(s(t).products, |f: int| fmul(dot((s(t).left)(f), x), dot((s(t).right)(f), x)));
        let cw = dot(s(t).linear, x);
        lemma_fsum_canon(s(t).products, |f: int| fmul(dot((s(t).left)(f), x), dot((s(t).right)(f), x)));
        lemma_fsum_canon(s(t).linear.len(), |i: int| fmul(s(t).linear[i], coef(x, i)));
        lemma_fsub_eq(ps, cw);
        lemma_fmul_one(cw);
    }
}

/// A witness has an allowed `R_x`.
pub proof fn lemma_witness_allowed(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>, fr_: Seq<int>)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), in_shape(q.sp(), s), is_witness(q.sp(), s, x),
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c, wv_upto(q, s, x, av, bv, rv, q.d as int),
        fr_.len() == q.nu * q.n_c, canon_seq(fr_),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
    ensures forall|k: int| 0 <= k < fr_.len() && k % (q.nu as int) == 0 ==> #[trigger] fr_[k] == 0,
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    let p = q.sp();
    assert forall|t: int| 0 <= t < q.n_c implies #[trigger] csum(q, fr_, t) == 0 by {
        assert(s(t).products <= products_max(p));
        lemma_rsum_peval(q, s, x, rv, fr_, av, bv, t);
        lemma_rsum(q, s, x, t);
        let cw = dot(s(t).linear, x);
        lemma_fsum_canon(s(t).linear.len(), |i: int| fmul(s(t).linear[i], coef(x, i)));
        lemma_fmul_one(cw);
        lemma_fsub_zero(cw, cw);
    }
    lemma_cosets_allowed(q, fr_);
}

} // verus!

verus! {

/// Cancel a nonzero factor.
proof fn lemma_cancel(c: int, a: int, b: int)
    requires canon(c), c != 0, canon(a), canon(b), fmul(c, a) == fmul(c, b),
    ensures a == b,
{
    axiom_fermat_q(c);
    let ci = fpow(c, (Q() - 2) as nat);
    lemma_fmul_cancel(c, ci, a, b);
}

/// Two polynomials of length at most `|H|` that agree on the coset are
/// equal; so coefficients beyond `m` vanish when they vanish for `g`.
proof fn lemma_top_from_coset(q: Qap, f: Seq<int>, g: Seq<int>, m: nat)
    requires
        q.wf(), f.len() == q.dom.size, canon_seq(f), g.len() <= m, m <= q.dom.size,
        forall|j: int| 0 <= j < q.dom.size ==> #[trigger] peval(f, cpt(q, j)) == peval(g, cpt(q, j)),
    ensures forall|k: int| m <= k < f.len() ==> #[trigger] f[k] == 0,
{
    lemma_q_pos();
    let xs = cpts(q);
    let n = q.dom.size as nat;
    let vals = Seq::new(n, |j: int| peval(g, cpt(q, j)));
    assert forall|j: int| 0 <= j < xs.len() implies #[trigger] peval(f, xs[j]) == vals[j] % Q() by {
        lemma_peval_canon(g, cpt(q, j));
        lemma_canon_mod(vals[j]);
    }
    assert forall|j: int| 0 <= j < xs.len() implies #[trigger] peval(g, xs[j]) == vals[j] % Q() by {
        lemma_peval_canon(g, cpt(q, j));
        lemma_canon_mod(vals[j]);
    }
    assert(distinct(xs)) by {
        assert forall|a: int, b: int| 0 <= a < xs.len() && 0 <= b < xs.len() && a != b implies
            #[trigger] xs[a] % Q() != #[trigger] xs[b] % Q() by {
            lemma_cpt_distinct(q, a, b);
            lemma_cpt(q, a);
            lemma_cpt(q, b);
            lemma_canon_mod(xs[a]);
            lemma_canon_mod(xs[b]);
        }
    }
    lemma_interp_eq(f, g, xs, vals, n);
    assert forall|k: int| m <= k < f.len() implies #[trigger] f[k] == 0 by {
        assert(coef(f, k) % Q() == coef(g, k) % Q());
        lemma_canon_mod(f[k]);
    }
}

/// `F1 = A B - Z0 R - L_rho` for the interpolants of `witness_values`.
pub open spec fn f1_poly(q: Qap, s: SpecSystem, fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>) -> Seq<int> {
    psub(psub(pmul(fa, fb), pmul(q.spec_qap(s).z0, fr_)), q.spec_qap(s).lrho)
}

/// `F2 = A B - Z0 R`.
pub open spec fn f2_poly(q: Qap, s: SpecSystem, fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>) -> Seq<int> {
    psub(pmul(fa, fb), pmul(q.spec_qap(s).z0, fr_))
}

/// `F1` and `F2` vanish at the points of `[0, D - 1)`; `F1` also at `rho`.
proof fn lemma_f_roots(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>,
    fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>, zri: int, k: int)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), ev_ok(q, s, x, fa, fb, zri), 0 <= k < q.d,
        canon(zri), fmul(q.z_rho.v(), zri) == 1,
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c,
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
    ensures
        peval(f1_poly(q, s, fa, fb, fr_), q.dom.pt(k)) == 0,
        k < q.d - 1 ==> peval(f2_poly(q, s, fa, fb, fr_), q.dom.pt(k)) == 0,
{
    lemma_qap_facts(&q);
    lemma_qap_tiles(&q);
    lemma_wv_elim(q, s, x, av, bv, rv, q.d as int);
    lemma_q_pos();
    let dm = q.spec_qap(s);
    let y = q.dom.pt(k);
    lemma_peval_psub(psub(pmul(fa, fb), pmul(dm.z0, fr_)), dm.lrho, y);
    lemma_peval_psub(pmul(fa, fb), pmul(dm.z0, fr_), y);
    lemma_peval_pmul(fa, fb, y);
    lemma_peval_pmul(dm.z0, fr_, y);
    lemma_wrap_facts(q, y);
    let ab = fmul(peval(fa, y), peval(fb, y));
    lemma_canon_ops(peval(fa, y), peval(fb, y));
    if k < q.d - 1 {
        lemma_pdiff_root(q.dom, 0, (q.d - 1) as nat, k);
        lemma_fmul_zero(zri);
        lemma_pos_rel(q, s, x, k);
        if k >= q.nu * q.n_c {
            lemma_fmul_zero(peval(fr_, y));
        }
        lemma_fsub_zero(ab, ab);
        lemma_fadd_zero(fsub(ab, ab));
    } else {
        // At rho: A = B = 1, Z0 = 0, L_rho = 1.
        lemma_wv_rho(q, s, x);
        lemma_pdiff_root(q.dom, (q.nu * q.n_c) as int, (q.n_vars + 2) as nat, k);
        lemma_fmul_zero(peval(fr_, y));
        assert(fmul(1, 1) == 1);
        lemma_fadd_zero(1);
        lemma_fsub_zero(1, 1);
    }
}

/// The top coefficients of the coset quotients vanish for a Boolean `x`
/// with `x_0 = 1` (the checks of `witness_polys` pass).
pub proof fn lemma_quot_top(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>,
    fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>, hkf: Seq<int>, hof: Seq<int>, zri: int)
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat),
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c, all_wf(av), all_wf(bv), all_wf(rv),
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        fa.len() == q.d, fb.len() == q.d, fr_.len() == q.nu * q.n_c, canon_seq(fa), canon_seq(fb), canon_seq(fr_),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
        canon(zri), fmul(q.z_rho.v(), zri) == 1,
        hkf.len() == q.dom.size, hof.len() == q.dom.size, canon_seq(hkf), canon_seq(hof),
        forall|j: int| 0 <= j < q.dom.size ==> #[trigger] kfacts(q, fa, fb, fr_, hkf, hof, zri, j),
    ensures
        forall|k: int| q.d - 1 <= k < hkf.len() ==> #[trigger] hkf[k] == 0,
        forall|k: int| q.d <= k < hof.len() ==> #[trigger] hof[k] == 0,
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    lemma_ev_ok(q, s, x, av, bv, rv, fa, fb, zri);
    lemma_z_lens(q, s, zri);
    let dm = q.spec_qap(s);
    let n = q.d as int;
    let f1 = f1_poly(q, s, fa, fb, fr_);
    let f2 = f2_poly(q, s, fa, fb, fr_);
    lemma_p2_pos(q.log_nu as nat);
    assert(q.nu * q.n_c >= 1) by (nonlinear_arith) requires q.nu >= 1, q.n_c >= 1;
    assert(pmul(fa, fb).len() == 2 * n - 1);
    assert(pmul(dm.z0, fr_).len() == n);
    lemma_psub_canon(psub(pmul(fa, fb), pmul(dm.z0, fr_)), dm.lrho);
    lemma_psub_canon(pmul(fa, fb), pmul(dm.z0, fr_));
    // F1 == Z_P g1, F2 == Z g2.
    let xs1 = rpts(q.dom, q.d as nat);
    let xs2 = rpts(q.dom, (q.d - 1) as nat);
    lemma_rpts_distinct(q.dom, q.d as nat);
    lemma_rpts_distinct(q.dom, (q.d - 1) as nat);
    assert forall|k: int| 0 <= k < xs1.len() implies #[trigger] peval(f1, xs1[k]) == 0 by {
        lemma_f_roots(q, s, x, av, bv, rv, fa, fb, fr_, zri, k);
    }
    assert forall|k: int| 0 <= k < xs2.len() implies #[trigger] peval(f2, xs2[k]) == 0 by {
        lemma_f_roots(q, s, x, av, bv, rv, fa, fb, fr_, zri, k);
    }
    let g1 = lemma_divide(f1, xs1);
    let g2 = lemma_divide(f2, xs2);
    // On the coset, hk == g1 and ho == g2.
    assert forall|j: int| 0 <= j < q.dom.size implies #[trigger] peval(hkf, cpt(q, j)) == peval(g1, cpt(q, j)) by {
        let y = cpt(q, j);
        assert(kfacts(q, fa, fb, fr_, hkf, hof, zri, j));
        lemma_peval_psub(psub(pmul(fa, fb), pmul(dm.z0, fr_)), dm.lrho, y);
        lemma_peval_psub(pmul(fa, fb), pmul(dm.z0, fr_), y);
        lemma_peval_pmul(fa, fb, y);
        lemma_peval_pmul(dm.z0, fr_, y);
        lemma_fprod_ext(q.d as nat, |k: int| fsub(y, xs1[k]), |k: int| fsub(y, q.dom.pt(0 + k)));
        lemma_wrap_facts(q, y);
        lemma_cpt_pdiff(q, j, 0, q.d as nat);
        lemma_peval_canon(hkf, y);
        lemma_peval_canon(g1, y);
        lemma_fmul_comm(peval(hkf, y), zp_at(q, y));
        lemma_cancel(zp_at(q, y), peval(hkf, y), peval(g1, y));
    }
    assert forall|j: int| 0 <= j < q.dom.size implies #[trigger] peval(hof, cpt(q, j)) == peval(g2, cpt(q, j)) by {
        let y = cpt(q, j);
        assert(kfacts(q, fa, fb, fr_, hkf, hof, zri, j));
        lemma_peval_psub(pmul(fa, fb), pmul(dm.z0, fr_), y);
        lemma_peval_pmul(fa, fb, y);
        lemma_peval_pmul(dm.z0, fr_, y);
        lemma_fprod_ext((q.d - 1) as nat, |k: int| fsub(y, xs2[k]), |k: int| fsub(y, q.dom.pt(0 + k)));
        lemma_wrap_facts(q, y);
        lemma_cpt_pdiff(q, j, 0, (q.d - 1) as nat);
        lemma_peval_canon(hof, y);
        lemma_peval_canon(g2, y);
        lemma_fmul_comm(peval(hof, y), zz_at(q, y));
        lemma_cancel(zz_at(q, y), peval(hof, y), peval(g2, y));
    }
    lemma_top_from_coset(q, hkf, g1, (q.d - 1) as nat);
    lemma_top_from_coset(q, hof, g2, q.d as nat);
}

} // verus!

verus! {

/// The Rust QAP is a valid QAP (Lean `ValidQAP`, Definition 4.6) for every
/// system in shape.
pub proof fn lemma_qap_valid(q: Qap, s: SpecSystem)
    requires q.wf(), in_shape(q.sp(), s),
    ensures valid_qap(q.sp(), q.spec_qap(s), s),
{
    lemma_qap_admissible(&q, s);
    lemma_qap_dom(&q);
    lemma_spec_qap(q, s);
    let zri = lemma_zrho_inv(q);
    lemma_lrho_eval(&q, s, zri);
    let p = q.sp();
    let dm = q.spec_qap(s);
    assert forall|i: int| 0 <= i <= p.n_vars implies is_interp(#[trigger] (dm.a)(i), point_seq(p, dm.pts), a_vals(p, dm.pts, s, i), d_pts(p)) by {
        lemma_a_interp(p, q.log_nu as nat, q.dom, s, i);
        reveal(Qap::spec_qap);
    }
    assert forall|i: int| 0 <= i <= p.n_vars implies is_interp(#[trigger] (dm.b)(i), point_seq(p, dm.pts), b_vals(p, dm.pts, s, i), d_pts(p)) by {
        lemma_b_interp(p, q.log_nu as nat, q.dom, s, i);
        reveal(Qap::spec_qap);
    }
}

} // verus!

verus! {

/// `F1 == Z_P g1` and `F2 == Z g2` with `deg g1 < D - 1`, `deg g2 < D`.
pub proof fn lemma_f_divide(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>,
    fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>, zri: int) -> (g: (Seq<int>, Seq<int>))
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat),
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c, all_wf(av), all_wf(bv), all_wf(rv),
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        fa.len() == q.d, fb.len() == q.d, fr_.len() == q.nu * q.n_c, canon_seq(fa), canon_seq(fb), canon_seq(fr_),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
        canon(zri), fmul(q.z_rho.v(), zri) == 1,
    ensures
        g.0.len() <= q.d - 1, g.1.len() <= q.d, canon_seq(g.0), canon_seq(g.1), ev_ok(q, s, x, fa, fb, zri),
        forall|y: int| #[trigger] peval(f1_poly(q, s, fa, fb, fr_), y) == fmul(zp_at(q, y), peval(g.0, y)),
        forall|y: int| #[trigger] peval(f2_poly(q, s, fa, fb, fr_), y) == fmul(zz_at(q, y), peval(g.1, y)),
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    lemma_ev_ok(q, s, x, av, bv, rv, fa, fb, zri);
    lemma_z_lens(q, s, zri);
    let dm = q.spec_qap(s);
    let n = q.d as int;
    let f1 = f1_poly(q, s, fa, fb, fr_);
    let f2 = f2_poly(q, s, fa, fb, fr_);
    lemma_p2_pos(q.log_nu as nat);
    assert(q.nu * q.n_c >= 1) by (nonlinear_arith) requires q.nu >= 1, q.n_c >= 1;
    assert(pmul(fa, fb).len() == 2 * n - 1);
    assert(pmul(dm.z0, fr_).len() == n);
    lemma_psub_canon(psub(pmul(fa, fb), pmul(dm.z0, fr_)), dm.lrho);
    lemma_psub_canon(pmul(fa, fb), pmul(dm.z0, fr_));
    let xs1 = rpts(q.dom, q.d as nat);
    let xs2 = rpts(q.dom, (q.d - 1) as nat);
    lemma_rpts_distinct(q.dom, q.d as nat);
    lemma_rpts_distinct(q.dom, (q.d - 1) as nat);
    assert forall|k: int| 0 <= k < xs1.len() implies #[trigger] peval(f1, xs1[k]) == 0 by {
        lemma_f_roots(q, s, x, av, bv, rv, fa, fb, fr_, zri, k);
    }
    assert forall|k: int| 0 <= k < xs2.len() implies #[trigger] peval(f2, xs2[k]) == 0 by {
        lemma_f_roots(q, s, x, av, bv, rv, fa, fb, fr_, zri, k);
    }
    let g1 = lemma_divide(f1, xs1);
    let g2 = lemma_divide(f2, xs2);
    assert forall|y: int| #[trigger] peval(f1, y) == fmul(zp_at(q, y), peval(g1, y)) by {
        lemma_fprod_ext(q.d as nat, |k: int| fsub(y, xs1[k]), |k: int| fsub(y, q.dom.pt(0 + k)));
        lemma_wrap_facts(q, y);
    }
    assert forall|y: int| #[trigger] peval(f2, y) == fmul(zz_at(q, y), peval(g2, y)) by {
        lemma_fprod_ext((q.d - 1) as nat, |k: int| fsub(y, xs2[k]), |k: int| fsub(y, q.dom.pt(0 + k)));
        lemma_wrap_facts(q, y);
    }
    (g1, g2)
}

/// An `Fr` with a given canonical value.
pub proof fn lemma_fr_exists(v: int) -> (r: Fr)
    requires canon(v),
    ensures r.wf(), r.v() == v,
{
    lemma_q_pos();
    crate::field::fr::lemma_constants();
    let b = B64();
    let rr = b * b * b * b;
    let n = (v * rr) % Q();
    lemma_mod_bound(v * rr, Q());
    assert(Q() < B64() * B64() * B64() * B64()) by (compute_only);
    let m1 = n / b;
    let m2 = m1 / b;
    let m3 = m2 / b;
    lemma_fundamental_div_mod(n, b);
    lemma_fundamental_div_mod(m1, b);
    lemma_fundamental_div_mod(m2, b);
    lemma_mod_bound(n, b);
    lemma_mod_bound(m1, b);
    lemma_mod_bound(m2, b);
    lemma_div_pos_is_pos(n, b);
    lemma_div_pos_is_pos(m1, b);
    lemma_div_pos_is_pos(m2, b);
    lemma_div_denominator(n, b, b);
    lemma_div_denominator(n, b * b, b);
    assert(m3 == n / (b * b * b));
    assert(m3 < b) by {
        lemma_div_by_multiple_is_strongly_ordered(n, rr, b * b * b, b);
        if m3 >= b {
            assert(n / (b * b * b) >= b);
            lemma_fundamental_div_mod(n, b * b * b);
            assert(n >= (b * b * b) * (n / (b * b * b))) by {
                lemma_mod_bound(n, b * b * b);
            }
            assert((b * b * b) * (n / (b * b * b)) >= (b * b * b) * b) by (nonlinear_arith)
                requires n / (b * b * b) >= b, b > 0;
        }
    }
    let l: [u64; 4] = [(n % b) as u64, (m1 % b) as u64, (m2 % b) as u64, m3 as u64];
    assert(lval(l) == n) by {
        assert(l[0] as int == n % b);
        assert(l[1] as int == m1 % b);
        assert(l[2] as int == m2 % b);
        assert(l[3] as int == m3);
    }
    let r = Fr { l };
    // v() == (v R mod q) R^{-1} mod q == v.
    lemma_mul_mod_noop_left(v * rr, crate::field::fr::rinv(), Q());
    assert(v * rr * crate::field::fr::rinv() == v * (rr * crate::field::fr::rinv())) by (nonlinear_arith);
    lemma_mul_mod_noop_right(v, rr * crate::field::fr::rinv(), Q());
    lemma_canon_mod(v);
    assert(v * 1 == v);
    r
}

/// The values of `witness_values` are canonical.
proof fn lemma_wv_canon(q: Qap, s: SpecSystem, x: Seq<int>, pos: int)
    requires q.wf(), bool_vec(x, (q.n_vars + 1) as nat), 0 <= pos < q.d,
    ensures canon(wv_a(q, s, x, pos)), canon(wv_b(q, s, x, pos)), canon(wv_r(q, s, x, pos)),
{
    reveal(wv_a);
    reveal(wv_b);
    reveal(wv_r);
    lemma_q_pos();
    lemma_qap_facts(&q);
    let nu = q.nu as int;
    let g = s(pos / nu);
    let f = pos % nu;
    lemma_peval_canon(z0_poly(q.pts(s)), q.dom.pt(pos));
    lemma_canon_ops(z0_at(q, s, pos), dot((g.left)(f), x));
    lemma_canon_ops(dot((g.left)(f), x), dot((g.right)(f), x));
    lemma_fsum_canon((g.right)(f).len(), |i: int| fmul((g.right)(f)[i], coef(x, i)));
    lemma_fsum_canon(g.linear.len(), |i: int| fmul(g.linear[i], coef(x, i)));
    lemma_canon_ops(dot(g.linear, x), 0);
    if pos >= q.nu * q.n_c && pos < q.d - 1 {
        let j = pos - q.nu * q.n_c;
        lemma_canon_ops(x[j], 1);
        assert(x[j] == 0 || x[j] == 1);
    }
}

/// The value tables of a Boolean `x`, as field elements.
proof fn lemma_wq_tables(q: Qap, s: SpecSystem, x: Seq<int>) -> (t: (Seq<Fr>, Seq<Fr>, Seq<Fr>))
    requires q.wf(), bool_vec(x, (q.n_vars + 1) as nat),
    ensures
        t.0.len() == q.d, t.1.len() == q.d, t.2.len() == q.nu * q.n_c,
        all_wf(t.0), all_wf(t.1), all_wf(t.2),
        wv_upto(q, s, x, t.0, t.1, t.2, q.d as int),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] t.0[pos].v() == wv_a(q, s, x, pos),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] t.1[pos].v() == wv_b(q, s, x, pos),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] t.2[pos].v() == wv_r(q, s, x, pos),
{
    lemma_qap_facts(&q);
    let n = q.d as nat;
    let nr = (q.nu * q.n_c) as nat;
    let fr_of = |v: int| choose|f: Fr| f.wf() && f.v() == v;
    assert forall|v: int| canon(v) implies (#[trigger] fr_of(v)).wf() && fr_of(v).v() == v by {
        let _f = lemma_fr_exists(v);
    }
    let av = Seq::new(n, |pos: int| fr_of(wv_a(q, s, x, pos)));
    let bv = Seq::new(n, |pos: int| fr_of(wv_b(q, s, x, pos)));
    let rv = Seq::new(nr, |pos: int| fr_of(wv_r(q, s, x, pos)));
    assert forall|pos: int| 0 <= pos < n implies (#[trigger] av[pos]).wf() && av[pos].v() == wv_a(q, s, x, pos)
        && bv[pos].wf() && bv[pos].v() == wv_b(q, s, x, pos) by {
        lemma_wv_canon(q, s, x, pos);
    }
    assert forall|pos: int| 0 <= pos < nr implies (#[trigger] rv[pos]).wf() && rv[pos].v() == wv_r(q, s, x, pos) by {
        lemma_wv_canon(q, s, x, pos);
    }
    assert forall|pos: int| 0 <= pos < n implies (#[trigger] bv[pos]).wf() && bv[pos].v() == wv_b(q, s, x, pos) by {
        lemma_wv_canon(q, s, x, pos);
    }
    assert(wv_upto(q, s, x, av, bv, rv, q.d as int)) by {
        reveal(wv_upto);
    }
    (av, bv, rv)
}

/// The interpolants of the tables.
proof fn lemma_wq_interps(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>) -> (f: (Seq<int>, Seq<int>, Seq<int>))
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat), av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c,
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] av[pos].v() == wv_a(q, s, x, pos),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] bv[pos].v() == wv_b(q, s, x, pos),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] rv[pos].v() == wv_r(q, s, x, pos),
    ensures
        f.0.len() == q.d, f.1.len() == q.d, f.2.len() == q.nu * q.n_c, canon_seq(f.0), canon_seq(f.1), canon_seq(f.2),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(f.0, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(f.1, q.dom.pt(pos)) == bv[pos].v(),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(f.2, q.dom.pt(pos)) == rv[pos].v(),
{
    lemma_qap_facts(&q);
    lemma_qap_dom(&q);
    let p = q.sp();
    let sb = q.log_nu as nat;
    let n = q.d as nat;
    let nr = (q.nu * q.n_c) as nat;
    let wa = |k: int| wv_a(q, s, x, k);
    let wb = |k: int| wv_b(q, s, x, k);
    lemma_lag_comb(p, sb, q.dom, wa);
    lemma_lag_comb(p, sb, q.dom, wb);
    let fa = lag_comb(p, q.dom, wa);
    let fb = lag_comb(p, q.dom, wb);
    assert forall|m: int| 0 <= m < fa.len() implies canon(#[trigger] fa[m]) by {
        lemma_fsum_canon(n, |k: int| fmul(wa(k), coef(lag_fam(p, q.dom)(k), m)));
    }
    assert forall|m: int| 0 <= m < fb.len() implies canon(#[trigger] fb[m]) by {
        lemma_fsum_canon(n, |k: int| fmul(wb(k), coef(lag_fam(p, q.dom)(k), m)));
    }
    assert forall|pos: int| 0 <= pos < q.d implies #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v() by {
        lemma_wv_canon(q, s, x, pos);
        lemma_canon_mod(wv_a(q, s, x, pos));
    }
    assert forall|pos: int| 0 <= pos < q.d implies #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v() by {
        lemma_wv_canon(q, s, x, pos);
        lemma_canon_mod(wv_b(q, s, x, pos));
    }
    let xr = rpts(q.dom, nr);
    let vr = Seq::new(nr, |pos: int| wv_r(q, s, x, pos));
    lemma_rpts_distinct(q.dom, nr);
    let r0 = lemma_interp_exists(xr, vr);
    let fr_ = creduce(r0, nr);
    assert forall|pos: int| 0 <= pos < q.nu * q.n_c implies #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v() by {
        lemma_peval_creduce(r0, nr, q.dom.pt(pos));
        lemma_wv_canon(q, s, x, pos);
        lemma_canon_mod(wv_r(q, s, x, pos));
        assert(xr[pos] == q.dom.pt(pos));
    }
    lemma_peval_creduce(r0, nr, 0);
    (fa, fb, fr_)
}

/// The quotients `g1`, `g2` padded to `D - 1` and `D`, with the coset facts.
proof fn lemma_wq_quot(q: Qap, s: SpecSystem, x: Seq<int>, av: Seq<Fr>, bv: Seq<Fr>, rv: Seq<Fr>,
    fa: Seq<int>, fb: Seq<int>, fr_: Seq<int>, zri: int) -> (h: (Seq<int>, Seq<int>))
    requires
        q.wf(), bool_vec(x, (q.n_vars + 1) as nat),
        av.len() == q.d, bv.len() == q.d, rv.len() == q.nu * q.n_c, all_wf(av), all_wf(bv), all_wf(rv),
        wv_upto(q, s, x, av, bv, rv, q.d as int),
        fa.len() == q.d, fb.len() == q.d, fr_.len() == q.nu * q.n_c, canon_seq(fa), canon_seq(fb), canon_seq(fr_),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fa, q.dom.pt(pos)) == av[pos].v(),
        forall|pos: int| 0 <= pos < q.d ==> #[trigger] peval(fb, q.dom.pt(pos)) == bv[pos].v(),
        forall|pos: int| 0 <= pos < q.nu * q.n_c ==> #[trigger] peval(fr_, q.dom.pt(pos)) == rv[pos].v(),
        canon(zri), fmul(q.z_rho.v(), zri) == 1,
    ensures
        h.0.len() == q.d - 1, h.1.len() == q.d,
        forall|j: int| 0 <= j < q.dom.size ==> #[trigger] kfacts(q, fa, fb, fr_, h.0, h.1, zri, j),
{
    lemma_qap_facts(&q);
    let g = lemma_f_divide(q, s, x, av, bv, rv, fa, fb, fr_, zri);
    let hk = creduce(g.0, (q.d - 1) as nat);
    let ho = creduce(g.1, q.d as nat);
    let dm = q.spec_qap(s);
    assert forall|j: int| 0 <= j < q.dom.size implies #[trigger] kfacts(q, fa, fb, fr_, hk, ho, zri, j) by {
        let y = cpt(q, j);
        lemma_peval_creduce(g.0, (q.d - 1) as nat, y);
        lemma_peval_creduce(g.1, q.d as nat, y);
        lemma_peval_psub(psub(pmul(fa, fb), pmul(dm.z0, fr_)), dm.lrho, y);
        lemma_peval_psub(pmul(fa, fb), pmul(dm.z0, fr_), y);
        lemma_peval_pmul(fa, fb, y);
        lemma_peval_pmul(dm.z0, fr_, y);
        assert(peval(f1_poly(q, s, fa, fb, fr_), y) == fmul(zp_at(q, y), peval(g.0, y)));
        assert(peval(f2_poly(q, s, fa, fb, fr_), y) == fmul(zz_at(q, y), peval(g.1, y)));
        lemma_fmul_comm(zp_at(q, y), peval(g.0, y));
        lemma_fmul_comm(zz_at(q, y), peval(g.1, y));
    }
    (hk, ho)
}

/// Lemma 4.7, the direction used by decryption: a witness has quotients
/// `h_key`, `h_oth` and an allowed remainder `R` that satisfy Equation (4).
pub proof fn lemma_witness_quotients(q: Qap, s: SpecSystem, x: Seq<int>)
    requires q.wf(), in_shape(q.sp(), s), is_witness(q.sp(), s, x),
    ensures exists|hk: Seq<int>, ho: Seq<int>, r: Seq<int>| #[trigger] honest_quotient(q.sp(), q.spec_qap(s), x, hk, ho, r),
{
    lemma_qap_facts(&q);
    assert(bool_vec(x, (q.n_vars + 1) as nat)) by {
        assert forall|i: int| 0 <= i < q.n_vars + 1 implies #[trigger] x[i] == 0 || x[i] == 1 by {
            if i >= 1 {
                assert(x[i] == 0 || x[i] == 1);
            }
        }
    }
    let t = lemma_wq_tables(q, s, x);
    let (av, bv, rv) = (t.0, t.1, t.2);
    let f = lemma_wq_interps(q, s, x, av, bv, rv);
    let (fa, fb, fr_) = (f.0, f.1, f.2);
    lemma_witness_allowed(q, s, x, av, bv, rv, fr_);
    let zri = lemma_zrho_inv(q);
    let h = lemma_wq_quot(q, s, x, av, bv, rv, fa, fb, fr_, zri);
    lemma_honest(q, s, x, av, bv, rv, fa, fb, fr_, h.0, h.1, zri);
}

} // verus!

verus! {

/// Lemma 4.7, the other direction for a Boolean `x` with `x_0 = 1`: if
/// quotients with an allowed remainder satisfy Equation (4), then `x` is a
/// witness.
pub proof fn lemma_quotients_witness(q: Qap, s: SpecSystem, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, r: Seq<int>)
    requires
        q.wf(), in_shape(q.sp(), s), bool_vec(x, (q.n_vars + 1) as nat),
        honest_quotient(q.sp(), q.spec_qap(s), x, hk, ho, r),
    ensures is_witness(q.sp(), s, x),
{
    lemma_qap_facts(&q);
    lemma_q_pos();
    let t = lemma_wq_tables(q, s, x);
    let (av, bv, rv) = (t.0, t.1, t.2);
    let f = lemma_wq_interps(q, s, x, av, bv, rv);
    let (fa, fb) = (f.0, f.1);
    let zri = lemma_zrho_inv(q);
    lemma_ev_ok(q, s, x, av, bv, rv, fa, fb, zri);
    lemma_wv_elim(q, s, x, av, bv, rv, q.d as int);
    let p = q.sp();
    let dm = q.spec_qap(s);
    let nr = (q.nu * q.n_c) as nat;
    let ab = pmul(a_x(p, dm, x), b_x(p, dm, x));
    let rhs = padd(pmul(ho, dm.z), pmul(dm.z0, r));
    // R takes the values wv_r at the gate points.
    let r2 = creduce(r, nr);
    assert forall|pos: int| 0 <= pos < q.nu * q.n_c implies #[trigger] peval(r2, q.dom.pt(pos)) == rv[pos].v() by {
        let y = q.dom.pt(pos);
        lemma_peval_creduce(r, nr, y);
        lemma_peval_peq(ab, rhs, y);
        lemma_peval_pmul(a_x(p, dm, x), b_x(p, dm, x), y);
        lemma_peval_padd(pmul(ho, dm.z), pmul(dm.z0, r), y);
        lemma_peval_pmul(ho, dm.z, y);
        lemma_peval_pmul(dm.z0, r, y);
        lemma_pdiff_root(q.dom, 0, (q.d - 1) as nat, pos);
        lemma_wrap_facts(q, y);
        lemma_fmul_zero(peval(ho, y));
        lemma_pos_rel(q, s, x, pos);
        lemma_pdiff_nonzero(q.dom, (q.nu * q.n_c) as int, (q.n_vars + 2) as nat, pos);
        lemma_peval_canon(dm.z0, y);
        lemma_peval_canon(r, y);
        lemma_canon_ops(peval(dm.z0, y), peval(r, y));
        lemma_fadd_zero(fmul(peval(dm.z0, y), peval(r, y)));
        lemma_wv_canon(q, s, x, pos);
        lemma_cancel(z0_y(q, y), peval(r, y), wv_r(q, s, x, pos));
    }
    lemma_peval_creduce(r, nr, 0);
    assert forall|k: int| 0 <= k < r2.len() && k % (q.nu as int) == 0 implies #[trigger] r2[k] == 0 by {
        if k < r.len() {
            assert(r[k] % Q() == 0);
        }
    }
    lemma_allowed_witness(q, s, x, av, bv, rv, r2);
}

/// Lemma 4.7 for the honest stack: a Boolean `x` with `x_0 = 1` is a
/// witness exactly when quotients with an allowed remainder satisfy
/// Equation (4).
pub proof fn lemma_qap_honest_criterion(q: Qap, s: SpecSystem, x: Seq<int>)
    requires q.wf(), in_shape(q.sp(), s), bool_vec(x, (q.n_vars + 1) as nat),
    ensures
        is_witness(q.sp(), s, x)
            <==> exists|hk: Seq<int>, ho: Seq<int>, r: Seq<int>| #[trigger] honest_quotient(q.sp(), q.spec_qap(s), x, hk, ho, r),
{
    if is_witness(q.sp(), s, x) {
        lemma_witness_quotients(q, s, x);
    }
    if exists|hk: Seq<int>, ho: Seq<int>, r: Seq<int>| #[trigger] honest_quotient(q.sp(), q.spec_qap(s), x, hk, ho, r) {
        let (hk, ho, r) = choose|hk: Seq<int>, ho: Seq<int>, r: Seq<int>| #[trigger] honest_quotient(q.sp(), q.spec_qap(s), x, hk, ho, r);
        lemma_quotients_witness(q, s, x, hk, ho, r);
    }
}

} // verus!
