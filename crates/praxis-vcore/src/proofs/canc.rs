//! The cancellation of `Dec` always succeeds for a Boolean `w` (Lemma 5.4):
//! the three divisions by `P(T)` of Equation (6) are exact. The Rust-form
//! cancellation polynomials (`spec/cancel.rs`: `x0`, `x_cross`) are the
//! scalars of the Lean-form ones (`tie_quot`, `cross_poly` of the honest stack).
//! Paper: Equation (6), Lemma 5.4, Appendix B.1. Rust: weights.rs (`cancellation`).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::cells::*;
use crate::proofs::evals::*;
use crate::proofs::field::*;
#[cfg(verus_keep_ghost)]
use crate::proofs::honest::{lemma_honest_ties, lemma_omega_ok, lemma_tau_ties, omega_ok};
use crate::proofs::kummer::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
use crate::spec::alg::*;
use crate::spec::cancel::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The weights of the cells by Rust cell id, for `z = z(x)`.
/// Rust: `xi(grid, weights(z))`.
pub open spec fn hxi(p: SpecParams, v: Forms, x: Seq<int>) -> Seq<int> {
    rust_xi(p, u_elem(p, z_of(p, v, x)), v_elem(p, z_of(p, v, x)))
}

// ---------------------------------------------------------------------------
// Sums over Rust cell ids are sums over the cells.
// ---------------------------------------------------------------------------

/// `sum_{c < n_cells} g(c) = sum_{cells} g(rust_cell_of(c))`.
pub proof fn lemma_rust_sum(p: SpecParams, g: spec_fn(int) -> int)
    requires p.k1 > 0, p.k2 > 0,
    ensures fsum(n_cells(p), g) == cell_sum(p, |c: LCell| g(rust_cell_of(p, c))),
{
    lemma_leg_id_bij(p);
    let k1 = p.k1;
    let nl = n_legs(p);
    let h = |c: LCell| g(rust_cell_of(p, c));
    let hh = |id: int| h(lean_cell_of_id(p, id));
    lemma_fsum_chunks(k1, nl, g);
    lemma_fsum_chunks(nl, k1, hh);
    assert(k1 * nl == nl * k1) by (nonlinear_arith);
    let ff = |j: int, a: int| g(j + k1 * a);
    // hh(a + nl j) == g(j + k1 a).
    let r1 = |a: int| fsum(k1, |j: int| hh(a + nl * j));
    let r2 = |a: int| fsum(k1, |j: int| ff(j, a));
    assert forall|a: int| 0 <= a < nl implies #[trigger] r1(a) == r2(a) by {
        assert forall|j: int| 0 <= j < k1 implies #[trigger] hh(a + nl * j) == ff(j, a) by {
            let id = a + nl * j;
            lemma_fundamental_div_mod_converse(id, nl as int, j, a);
            assert(id / (nl as int) == j && id % (nl as int) == a);
            let l = leg_of_id(p, a);
            assert(leg_id(p, l) == a);
            assert(rust_cell_of(p, lean_cell_of_id(p, id)) == a * k1 + j);
            assert(a * k1 == k1 * a) by (nonlinear_arith);
        }
        lemma_fsum_ext(k1, |j: int| hh(a + nl * j), |j: int| ff(j, a));
    }
    lemma_fsum_ext(nl, r1, r2);
    lemma_fsum_swap(nl, k1, |a: int, j: int| ff(j, a));
    let s1 = |a: int| fsum(k1, |j: int| (|a: int, j: int| ff(j, a))(a, j));
    assert forall|a: int| #[trigger] s1(a) == r2(a) by {
        assert((|j: int| (|a: int, j: int| ff(j, a))(a, j)) =~= (|j: int| ff(j, a)));
    }
    assert(s1 =~= r2);
    let t1 = |j: int| fsum(nl, |a: int| (|a: int, j: int| ff(j, a))(a, j));
    let t2 = |j: int| fsum(nl, |a: int| g(j + k1 * a));
    assert forall|j: int| #[trigger] t1(j) == t2(j) by {
        assert((|a: int| (|a: int, j: int| ff(j, a))(a, j)) =~= (|a: int| g(j + k1 * a)));
    }
    assert(t1 =~= t2);
    assert(r1 =~= (|a: int| fsum(k1, |j: int| hh(a + nl * j))));
}

/// The Rust grid sum at `k` is the cell sum over the cells with `k_c = k`.
pub proof fn lemma_gsum(p: SpecParams, v: Forms, x: Seq<int>, u: bool, f: spec_fn(int) -> int, sc: spec_fn(LCell) -> int, k: int)
    requires
        grid_ok(p),
        forall|c: LCell| cell_wf(p, c) ==> #[trigger] f(rust_cell_of(p, c)) == sc(c),
    ensures
        rust_grid_sum(p, hxi(p, v, x), u, f, k)
            == cell_sum(p, |c: LCell| if is_u_cell(c) == u && cell_exp(p, c) == k { fmul(weight(p, v, x, c), sc(c)) } else { 0int }),
{
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    let g = |c: int| if rust_is_u(p, c) == u && rust_k_c(p, c) == k { fmul(coef(xi, c), f(c)) } else { 0int };
    lemma_rust_sum(p, g);
    lemma_rust_cell_bij(p);
    let l = |c: LCell| g(rust_cell_of(p, c));
    let r = |c: LCell| if is_u_cell(c) == u && cell_exp(p, c) == k { fmul(weight(p, v, x, c), sc(c)) } else { 0int };
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] l(c) % Q() == r(c) % Q() by {
        let rc = rust_cell_of(p, c);
        crate::math::bridge::lemma_rust_xi_weight(p, z, rc);
        assert(coef(xi, rc) == weight(p, v, x, c));
    }
    lemma_cs_mod(p, l, r);
}

// ---------------------------------------------------------------------------
// The shifts of `z` and the powers of `omega`.
// ---------------------------------------------------------------------------

/// `omega^m = -1`, `omega^(m+1) = -omega`, `omega^(m-1) = -1/omega`.
pub proof fn lemma_omega_pts(p: SpecParams)
    requires beta_laws(p), grid_ok(p),
    ensures
        fpow(p.omega, m(p)) == fneg(1),
        fpow(p.omega, m(p) + 1) == fneg(p.omega),
        fpow(p.omega, (m(p) - 1) as nat) == fneg(finv(p.omega)),
{
    lemma_q_pos();
    let q = Q();
    let w = p.omega;
    lemma_points(p, 1);
    lemma_one_canon_local();
    crate::math::ntt_spec::lemma_fpow_canon(w, m(p) + 1);
    lemma_canon_mod(fpow(w, m(p) + 1));
    lemma_canon_ops(0, w);
    lemma_canon_mod(fneg(w));
    assert(fmul(fpow(w, m(p) + 1), 1) == fpow(w, m(p) + 1));
    assert(fmul(fneg(w), 1) == fneg(w));
    // omega != 0.
    if w % q == 0 {
        assert(fpow(w, p.n) == fmul(w, fpow(w, (p.n - 1) as nat)));
        lemma_mul_zero_mod(w, fpow(w, (p.n - 1) as nat));
        assert(false);
    }
    lemma_inv(w);
    let a = fpow(w, (m(p) - 1) as nat);
    let b = fneg(finv(w));
    assert(fpow(w, m(p)) == fmul(w, a));
    // w b == -(w finv(w)) == -1.
    let lt = em(ev(w), en(ev(finv(w))));
    let rt = en(em(ev(w), ev(finv(w))));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert(w * (-finv(w)) == -(w * finv(w))) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
    assert(fe(lt) == fmul(w, b)) by {
        lemma_mod_noops(w, -finv(w));
    }
    assert(fe(rt) == fneg(fmul(w, finv(w)))) by {
        lemma_mod_noops(0, w * finv(w));
        lemma_eqm_mod(-(w * finv(w)));
        lemma_sub_mod_noop(0, w * finv(w), q);
        lemma_sub_mod_noop(0, fmul(w, finv(w)), q);
    }
    crate::math::ntt_spec::lemma_fpow_canon(w, (m(p) - 1) as nat);
    lemma_canon_ops(0, finv(w));
    crate::math::ntt_spec::lemma_fmul_cancel(w, finv(w), a, b);
}

proof fn lemma_one_canon_local()
    ensures 1int % Q() == 1, 0int % Q() == 0, fneg(1) == Q() - 1,
{
    lemma_q_pos();
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    lemma_fundamental_div_mod_converse(-1, Q(), -1, Q() - 1);
}

/// `z(a T)` at `j` is `sigma^s(z)_j` when `a = omega^s`.
pub proof fn lemma_shift_coef(p: SpecParams, v: Forms, x: Seq<int>, sv: nat, a: int, j: int)
    requires p.n > 0, 0 <= j < p.n, a == fpow(p.omega, sv),
    ensures coef(subst_scale(z_of(p, v, x), a), j) == zsig(p, v, x, sv)(j),
{
    let z = z_of(p, v, x);
    assert((sv * j) as nat == sv * (j as nat)) by (nonlinear_arith) requires j >= 0;
    crate::math::bridge::lemma_fpow_mul(p.omega, sv, j as nat);
    crate::math::ntt_spec::lemma_fmul_comm(z[j], fpow(a, j as nat));
}

// ---------------------------------------------------------------------------
// The ties: `x0_num` is the scalar tie polynomial `tau`.
// ---------------------------------------------------------------------------

/// `G(T) z(aT)` at `t` is `rawf(G, sigma^s(z), t)`.
proof fn lemma_prod_raw(p: SpecParams, v: Forms, x: Seq<int>, gs: Seq<int>, gf: spec_fn(int) -> int, sv: nat, a: int, t: int)
    requires
        p.n > 0, gs.len() == p.n, 0 <= t, a == fpow(p.omega, sv),
        forall|k: int| 0 <= k < p.n ==> #[trigger] gs[k] == gf(k),
    ensures coef(pmul(gs, subst_scale(z_of(p, v, x), a)), t) == rawf(p.n, gf, zsig(p, v, x, sv), t),
{
    let zs = subst_scale(z_of(p, v, x), a);
    crate::math::bridge::lemma_raw_mul_at(p.n, gs, zs, t);
    crate::proofs::honest::lemma_raw_mul_at(p.n, gs, zs, t);
    assert forall|j: int| 0 <= j < p.n implies #[trigger] coef(zs, j) == zsig(p, v, x, sv)(j) by {
        lemma_shift_coef(p, v, x, sv, a, j);
    }
    lemma_rawf_ext(p.n, |i: int| coef(gs, i), gf, |j: int| coef(zs, j), zsig(p, v, x, sv), t);
}

/// `U_w`, `V_w`, and `U_w(-omega T)` are the Lean cell sums.
proof fn lemma_uv_coefs(p: SpecParams, v: Forms, x: Seq<int>, k: int)
    requires grid_ok(p), beta_laws(p), 0 <= k < p.n,
    ensures
        cu(p, hxi(p, v, x))[k] == ucs(p, v, x, k),
        cv(p, hxi(p, v, x))[k] == vcs(p, v, x, k),
        subst_scale(cu(p, hxi(p, v, x)), fneg(p.omega))[k] == ucsig(p, v, x, m(p) + 1)(k),
{
    let xi = hxi(p, v, x);
    let one = |c: int| 1int;
    let one_l = |c: LCell| 1int;
    lemma_gsum(p, v, x, true, one, one_l, k);
    lemma_gsum(p, v, x, false, one, one_l, k);
    let lu = |c: LCell| if is_u_cell(c) == true && cell_exp(p, c) == k { fmul(weight(p, v, x, c), one_l(c)) } else { 0int };
    let ru = |c: LCell| if is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int };
    let lv = |c: LCell| if is_u_cell(c) == false && cell_exp(p, c) == k { fmul(weight(p, v, x, c), one_l(c)) } else { 0int };
    let rv = |c: LCell| if !is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int };
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] lu(c) % Q() == ru(c) % Q() && lv(c) % Q() == rv(c) % Q() by {
        lemma_eqm_mod(weight(p, v, x, c));
    }
    lemma_cs_mod(p, lu, ru);
    lemma_cs_mod(p, lv, rv);
    // U_w(-omega T).
    lemma_omega_pts(p);
    let s = m(p) + 1;
    assert((s * k) as nat == s * (k as nat)) by (nonlinear_arith) requires k >= 0;
    crate::math::bridge::lemma_fpow_mul(p.omega, s, k as nat);
    crate::math::ntt_spec::lemma_fmul_comm(cu(p, xi)[k], fpow(fneg(p.omega), k as nat));
}

/// The tie numerators of Rust are the scalar tie polynomials of the honest stack.
pub proof fn lemma_x0_num_tau(p: SpecParams, v: Forms, x: Seq<int>, a: int, t: int)
    requires grid_ok(p), beta_laws(p), 1 <= a <= 3, 0 <= t,
    ensures
        x0_num(p, hxi(p, v, x), z_of(p, v, x), a).len() == 2 * p.n - 1,
        coef(x0_num(p, hxi(p, v, x), z_of(p, v, x), a), t) == tau(p, v, x, a, t),
{
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    let n = p.n;
    let u = cu(p, xi);
    let vv = cv(p, xi);
    let un = subst_scale(u, fneg(p.omega));
    lemma_omega_pts(p);
    let mm = m(p);
    let mm1 = (m(p) - 1) as nat;
    let mp1 = m(p) + 1;
    assert forall|k: int| 0 <= k < n implies #[trigger] u[k] == ucf(p, v, x)(k) by {
        lemma_uv_coefs(p, v, x, k);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] vv[k] == vcf(p, v, x)(k) by {
        lemma_uv_coefs(p, v, x, k);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] un[k] == ucsig(p, v, x, mp1)(k) by {
        lemma_uv_coefs(p, v, x, k);
    }
    assert(z_circ(p, z) == subst_scale(z, fpow(p.omega, mm)));
    assert(z_minus(p, z) == subst_scale(z, fpow(p.omega, mm1)));
    assert(z_plus(p, z) == subst_scale(z, fpow(p.omega, mp1)));
    let f = x0_num(p, xi, z, a);
    let (l, r) = if a == 1 {
        (pmul(u, z_circ(p, z)), pmul(vv, z_minus(p, z)))
    } else if a == 2 {
        (pmul(u, z_plus(p, z)), pmul(un, z_minus(p, z)))
    } else {
        (pmul(vv, z_plus(p, z)), pmul(un, z_circ(p, z)))
    };
    assert(f == psub(l, r));
    assert(l.len() == 2 * n - 1 && r.len() == 2 * n - 1);
    if t >= 2 * n - 1 {
        lemma_rawf_high(n, ucf(p, v, x), zsig(p, v, x, mm), t);
        lemma_rawf_high(n, vcf(p, v, x), zsig(p, v, x, mm1), t);
        lemma_rawf_high(n, ucf(p, v, x), zsig(p, v, x, mp1), t);
        lemma_rawf_high(n, ucsig(p, v, x, mp1), zsig(p, v, x, mm1), t);
        lemma_rawf_high(n, vcf(p, v, x), zsig(p, v, x, mp1), t);
        lemma_rawf_high(n, ucsig(p, v, x, mp1), zsig(p, v, x, mm), t);
        lemma_one_canon_local();
    }
    lemma_coef_sub_neg(l, r, t);
    if t >= 2 * n - 1 {
    } else if a == 1 {
        lemma_prod_raw(p, v, x, u, ucf(p, v, x), mm, fpow(p.omega, mm), t);
        lemma_prod_raw(p, v, x, vv, vcf(p, v, x), mm1, fpow(p.omega, mm1), t);
    } else if a == 2 {
        lemma_prod_raw(p, v, x, u, ucf(p, v, x), mp1, fpow(p.omega, mp1), t);
        lemma_prod_raw(p, v, x, un, ucsig(p, v, x, mp1), mm1, fpow(p.omega, mm1), t);
    } else {
        lemma_prod_raw(p, v, x, vv, vcf(p, v, x), mp1, fpow(p.omega, mp1), t);
        lemma_prod_raw(p, v, x, un, ucsig(p, v, x, mp1), mm, fpow(p.omega, mm), t);
    }
}

/// Lemma 5.4, the cancellation part: for every `x` (in particular every
/// Boolean witness), `P(T)` divides the three tie numerators, so Rust's
/// `cancellation` returns `Some`.
pub proof fn theorem_cancel_exact(p: SpecParams, v: Forms, x: Seq<int>)
    requires lean_valid(p), beta_laws(p),
    ensures cancel_exact(p, hxi(p, v, x), z_of(p, v, x)),
{
    lemma_grid_ok(p);
    lemma_omega_ok(p);
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    assert forall|a: int| 1 <= a <= 3 implies #[trigger] div_p_exact(p, x0_num(p, xi, z, a)) by {
        let f = x0_num(p, xi, z, a);
        lemma_x0_num_tau(p, v, x, a, 0);
        assert forall|e: int| 0 <= e < p.n implies #[trigger] fadd(coef(f, e), fmul(p.c0, coef(div_p_quot(p, f), e))) == 0 by {
            lemma_x0_num_tau(p, v, x, a, e);
            lemma_x0_num_tau(p, v, x, a, e + p.n);
            lemma_tau_ties(p, v, x, a, e);
        }
    }
}

/// The tie quotients of Rust are the scalars of Lean's `tie_quot` of the
/// honest stack: `tie_quot(a)(e, i) = x_i x^0_a[e]`.
pub proof fn lemma_x0_tie_quot(p: SpecParams, v: Forms, x: Seq<int>, a: int, e: int, i: int)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), 1 <= a <= 3, 0 <= e < p.n - 1, 0 <= i <= p.n_vars,
    ensures
        x0(p, hxi(p, v, x), z_of(p, v, x), a).len() == p.n - 1,
        tie_quot(p, v, honest_stack(p, v, x), a)(e, i) == fmul(coef(x, i), x0(p, hxi(p, v, x), z_of(p, v, x), a)[e]),
{
    lemma_grid_ok(p);
    lemma_x0_num_tau(p, v, x, a, e + p.n);
    lemma_tie_contract(p, v, x, a, e + p.n, i);
}

// ---------------------------------------------------------------------------
// The cross polynomials: `x_cross` is the scalar `chi` of Lean's `cross_poly`.
// ---------------------------------------------------------------------------

/// `G(T) z(aT)` at `e`, where `G_k` sums `xi_c sc(c)` over the cells with
/// `k_c = k`, is the cross scalar `xcs(u, sc, a, e)`.
pub proof fn lemma_cross_coef(p: SpecParams, v: Forms, x: Seq<int>, u: bool, f: spec_fn(int) -> int, sc: spec_fn(LCell) -> int, a: int, e: int)
    requires
        grid_ok(p), 0 <= e,
        forall|c: LCell| cell_wf(p, c) ==> #[trigger] f(rust_cell_of(p, c)) == sc(c),
    ensures
        coef(pmul(Seq::new(p.n, |k: int| rust_grid_sum(p, hxi(p, v, x), u, f, k)), subst_scale(z_of(p, v, x), a)), e)
            == xcs(p, v, x, u, sc, a, e),
{
    lemma_q_pos();
    lemma_one_canon_local();
    let n = p.n;
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    let gs = Seq::new(n, |k: int| rust_grid_sum(p, xi, u, f, k));
    let zs = subst_scale(z, a);
    crate::math::bridge::lemma_raw_mul_at(n, gs, zs, e);
    // Collapse the inner sum.
    let yy = |i: int| if 0 <= e - i < n { coef(zs, e - i) } else { 0int };
    let row = |i: int| fsum(n, |j: int| if i + j == e { fmul(coef(gs, i), coef(zs, j)) } else { 0int });
    let col = |i: int| fmul(coef(gs, i), yy(i));
    assert forall|i: int| 0 <= i < n implies #[trigger] row(i) == col(i) by {
        let ri = |j: int| if i + j == e { fmul(coef(gs, i), coef(zs, j)) } else { 0int };
        if 0 <= e - i < n {
            lemma_fsum_single(n, e - i, ri);
            lemma_canon_ops(coef(gs, i), coef(zs, e - i));
            lemma_canon_mod(fmul(coef(gs, i), coef(zs, e - i)));
        } else {
            lemma_fsum_zero(n, ri);
            lemma_mul_zero_mod(0, coef(gs, i));
        }
        assert(row(i) == fsum(n, ri));
    }
    lemma_fsum_ext(n, row, col);
    // Group the cells by k_c.
    let pr = |c: LCell| is_u_cell(c) == u;
    let w = |c: LCell| fmul(weight(p, v, x, c), sc(c));
    lemma_cs_exp_collapse(p, pr, w, yy);
    let t1 = |i: int| fmul(cell_sum(p, |c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int }), yy(i));
    assert forall|i: int| 0 <= i < n implies #[trigger] t1(i) == col(i) by {
        lemma_gsum(p, v, x, u, f, sc, i);
        assert((|c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int })
            =~= (|c: LCell| if is_u_cell(c) == u && cell_exp(p, c) == i { fmul(weight(p, v, x, c), sc(c)) } else { 0int }));
    }
    lemma_fsum_ext(n, t1, col);
    // Match the terms of xcs.
    let l = |c: LCell| if pr(c) { fmul(w(c), yy(cell_exp(p, c))) } else { 0int };
    let r = |c: LCell| if is_u_cell(c) == u { fmul(sc(c), xsh(p, v, x, c, a, e)) } else { 0int };
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] l(c) % Q() == r(c) % Q() by {
        if pr(c) {
            let k = cell_exp(p, c);
            lemma_cell_exp_range(p, c);
            let wc = weight(p, v, x, c);
            let s = sc(c);
            if k <= e && e - k < n {
                let zj = dot(v(e - k), x);
                let aj = fpow(a, (e - k) as nat);
                assert(coef(zs, e - k) == fmul(zj, aj));
                let lt = em(em(ev(wc), ev(s)), em(ev(zj), ev(aj)));
                let rt = em(ev(s), em(ev(wc), em(ev(aj), ev(zj))));
                reveal_with_fuel(fe, 4);
                reveal_with_fuel(ie, 4);
                assert((wc * s) * (zj * aj) == s * (wc * (aj * zj))) by (nonlinear_arith);
                lemma_fe_eq(lt, rt);
            } else {
                lemma_mul_zero_mod(0, w(c));
                lemma_mul_zero_mod(0, s);
            }
        }
    }
    lemma_cs_mod(p, l, r);
}

/// The cross polynomials of Rust are the scalars `chi` of Lean's cross polynomials.
pub proof fn lemma_x_cross_chi(p: SpecParams, v: Forms, x: Seq<int>, i: int, e: int)
    requires grid_ok(p), beta_laws(p), 0 <= i < 5, 0 <= e,
    ensures
        x_cross(p, hxi(p, v, x), z_of(p, v, x), i).len() == 2 * p.n - 1,
        coef(x_cross(p, hxi(p, v, x), z_of(p, v, x), i), e) == chi(p, v, x, rust_cross_to_lean(i), e),
{
    let xi = hxi(p, v, x);
    let z = z_of(p, v, x);
    lemma_omega_pts(p);
    lemma_rust_cell_bij(p);
    lemma_leg_id_bij(p);
    let b = p.omega;
    let bm1 = fpow(p.omega, (m(p) - 1) as nat);
    let th = |c: LCell| cell_theta(p, c);
    let bl = |c: LCell| cell_beta_leg(p, c);
    let fw = |c: int| fpow(p.omega, (2 * rust_split_k1(p, c)) as nat);
    let fl = |c: int| fpow(fneg(p.omega), rust_k_leg(p, rust_split_leg(p, c)) as nat);
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] fw(rust_cell_of(p, c)) == th(c) by {
        assert(cell_of_rust(p, rust_cell_of(p, c)) == c);
    }
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] fl(rust_cell_of(p, c)) == bl(c) by {
        assert(cell_of_rust(p, rust_cell_of(p, c)) == c);
        let l = c.leg;
        assert(leg_wf(p, l));
        let li = leg_id(p, l);
        assert(leg_of_id(p, li) == l);
        lemma_fundamental_div_mod_converse(li * (p.k1 as int) + c.k1, p.k1 as int, li, c.k1);
        assert(rust_split_leg(p, rust_cell_of(p, c)) == li);
        let k2 = p.k2 as int;
        assert(li / k2 == l.kind && li % k2 == l.k2);
        assert(rust_kind(p, li) == l.kind);
        assert(2 * (p.k1 as int) * (li % k2) == 2 * (p.k1 as int) * l.k2);
        assert(rust_k_leg(p, li) == leg_exp(p, l));
    }
    let u1 = Seq::new(p.n, |k: int| rust_grid_sum(p, xi, true, fw, k));
    let v1 = Seq::new(p.n, |k: int| rust_grid_sum(p, xi, false, fw, k));
    let u2 = Seq::new(p.n, |k: int| rust_grid_sum(p, xi, true, fl, k));
    assert(cu1(p, xi) =~= u1);
    assert(cv1(p, xi) =~= v1);
    assert(cu2(p, xi) =~= u2);
    assert(z_circ(p, z) == subst_scale(z, fneg(1)));
    assert(z_minus(p, z) == subst_scale(z, bm1));
    assert(z_plus(p, z) == subst_scale(z, fneg(b)));
    lemma_one_canon_local();
    if i == 0 {
        lemma_cross_coef(p, v, x, true, fw, th, fneg(1), e);
        lemma_cross_coef(p, v, x, false, fw, th, bm1, e);
    } else if i == 1 {
        lemma_cross_coef(p, v, x, true, fw, th, fneg(b), e);
    } else if i == 2 {
        lemma_cross_coef(p, v, x, true, fl, bl, bm1, e);
    } else if i == 3 {
        lemma_cross_coef(p, v, x, false, fw, th, fneg(b), e);
    } else {
        lemma_cross_coef(p, v, x, true, fl, bl, fneg(1), e);
    }
    let zc = z_circ(p, z);
    let zm = z_minus(p, z);
    let zp = z_plus(p, z);
    lemma_coef_sub_neg(pmul(u1, zc), pmul(v1, zm), e);
    lemma_coef_sub_neg(pmul(u2, zm), pmul(u2, zm), e);
    lemma_coef_sub_neg(pmul(u2, zc), pmul(u2, zc), e);
}

/// `coef(a - b, e) = coef(a, e) - coef(b, e)` and `coef(-a, e) = -coef(a, e)`.
pub proof fn lemma_coef_sub_neg(a: Seq<int>, b: Seq<int>, e: int)
    ensures
        coef(psub(a, b), e) == fsub(coef(a, e), coef(b, e)),
        coef(pneg(a), e) == fneg(coef(a, e)),
{
    lemma_one_canon_local();
}

/// Rust's cross polynomials give Lean's `cross_poly` of the honest stack:
/// `cross_poly(g)(e, i) = x_i x_cross(lean_cross_to_rust(g))[e]`.
pub proof fn lemma_cross_poly_rust(p: SpecParams, v: Forms, x: Seq<int>, g: int, e: int, i: int)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), 0 <= g < 5, 0 <= e, 0 <= i <= p.n_vars,
    ensures
        cross_poly(p, v, honest_stack(p, v, x), g)(e, i)
            == fmul(coef(x, i), coef(x_cross(p, hxi(p, v, x), z_of(p, v, x), lean_cross_to_rust(g)), e)),
{
    lemma_grid_ok(p);
    lemma_cross_perm();
    lemma_cross_contract(p, v, x, g, e, i);
    lemma_x_cross_chi(p, v, x, lean_cross_to_rust(g), e);
}

/// The cancellation of `Dec` succeeds for every `z` of length `n`:
/// with the weights `xi` of `z`, `cancel_exact` holds. So Rust's
/// `scheme_alg::cancellation` returns `Some` (it returns `Some` exactly when
/// `cancel_exact` holds).
pub proof fn lemma_cancellation_some(p: SpecParams, z: Seq<int>)
    requires
        lean_valid(p), beta_laws(p), z.len() == p.n,
        forall|e: int| 0 <= e < z.len() ==> canon(#[trigger] z[e]),
    ensures cancel_exact(p, rust_xi(p, rust_u(p, z), rust_v(p, z)), z),
{
    // z = z(x) for the forms v_e = (z_e) and x = (1).
    let v = |e: int| seq![z[e]];
    let x = seq![1int];
    lemma_one_canon_local();
    assert forall|e: int| 0 <= e < p.n implies #[trigger] z_of(p, v, x)[e] == z[e] by {
        let ve = v(e);
        assert(ve.len() == 1 && ve[0] == z[e]);
        assert(x.len() == 1 && coef(x, 0) == 1);
        let f = |i: int| fmul(ve[i], coef(x, i));
        assert(dot(ve, x) == fsum(1, f));
        reveal_with_fuel(fsum, 2);
        assert(fsum(1, f) == fadd(0, f(0)));
        lemma_canon_mod(z[e]);
        assert(z[e] * 1 == z[e]);
        assert(f(0) == z[e]);
    }
    assert(z_of(p, v, x) =~= z);
    crate::math::bridge::lemma_weights_eq(p, z);
    theorem_cancel_exact(p, v, x);
}

} // verus!
