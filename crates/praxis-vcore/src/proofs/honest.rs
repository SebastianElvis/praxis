//! The honest stack satisfies the ties: `P(T)` divides the tie polynomials
//! `t_1, t_2, t_3` of `W_c = xi_c(x) x x^T`.
//! Lean: `Praxis.Proofs.Ties.honest_ties` (Praxis/Proofs/Ties/Honest.lean).
//! Paper: Section 2.4, Section 5.1 ("the honest stack H(v) satisfies the ties").
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::cells::*;
use crate::proofs::field::*;
use crate::proofs::kummer::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
use crate::spec::alg::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `z(x)` as a coefficient function: `z_y = <v_y, x>`.
pub open spec fn zf(v: Forms, x: Seq<int>) -> spec_fn(int) -> int {
    |y: int| dot(v(y), x)
}

/// The facts on `omega` that the ties need.
pub open spec fn omega_ok(p: SpecParams) -> bool {
    &&& fpow(p.omega, p.n) == 1
    &&& fpow(p.omega, m(p)) == Q() - 1
}

pub proof fn lemma_omega_ok(p: SpecParams)
    requires beta_laws(p),
    ensures omega_ok(p),
{
}

/// `raw_mul_at` is `rawf` on the coefficients.
pub proof fn lemma_raw_mul_at(n: nat, a: Seq<int>, b: Seq<int>, t: int)
    ensures raw_mul_at(n, a, b, t) == rawf(n, |i: int| coef(a, i), |j: int| coef(b, j), t),
{
    let ca = |i: int| coef(a, i);
    let cb = |j: int| coef(b, j);
    let x1 = |i: int| fsum(n, |j: int| if i + j == t { fmul(coef(a, i), coef(b, j)) } else { 0int });
    let x2 = |i: int| fsum(n, |j: int| if i + j == t { fmul(ca(i), cb(j)) } else { 0int });
    assert forall|i: int| #[trigger] x1(i) == x2(i) by {
        assert((|j: int| if i + j == t { fmul(coef(a, i), coef(b, j)) } else { 0int })
            =~= (|j: int| if i + j == t { fmul(ca(i), cb(j)) } else { 0int }));
    }
    assert(x1 =~= x2);
}

/// Coefficient `k` of a product in `F_q[T]/(T^n - c0)` is `kf`.
pub proof fn lemma_coef_kmul(p: SpecParams, a: Seq<int>, b: Seq<int>, k: int)
    requires 0 <= k < p.n,
    ensures coef(kmul(p, a, b), k) == kf(p.n, p.c0, |i: int| coef(a, i), |j: int| coef(b, j), k),
{
    lemma_raw_mul_at(p.n, a, b, k);
    lemma_raw_mul_at(p.n, a, b, k + p.n);
}

/// `kf` on `z(x)` and `sigma^s(z(x))` as sequences equals `kf` on `zf`, `zsig`.
proof fn lemma_kmul_z(p: SpecParams, v: Forms, x: Seq<int>, s: nat, k: int)
    requires 0 <= k < p.n,
    ensures
        coef(kmul(p, z_of(p, v, x), sigma(p, s, z_of(p, v, x))), k) == kf(p.n, p.c0, zf(v, x), zsig(p, v, x, s), k),
{
    let z = z_of(p, v, x);
    let sz = sigma(p, s, z);
    lemma_coef_kmul(p, z, sz, k);
    let ca = |i: int| coef(z, i);
    let cb = |j: int| coef(sz, j);
    assert forall|i: int| 0 <= i < p.n implies #[trigger] ca(i) == zf(v, x)(i) by {}
    assert forall|i: int| 0 <= i < p.n implies #[trigger] cb(i) == zsig(p, v, x, s)(i) by {}
    lemma_kf_ext(p.n, p.c0, ca, zf(v, x), cb, zsig(p, v, x, s), k);
}

/// `U_w` from the cells: `ucs(k) = (z sigma^(m-1)(z))_k`.
pub proof fn lemma_ucs_coef(p: SpecParams, v: Forms, x: Seq<int>, k: int)
    requires grid_ok(p), 0 <= k < p.n,
    ensures ucs(p, v, x, k) == kf(p.n, p.c0, zf(v, x), zsig(p, v, x, (m(p) - 1) as nat), k),
{
    let z = z_of(p, v, x);
    let c0 = u_cell_at(p, k);
    lemma_cell_at(p, k);
    let f = |c: LCell| if is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int };
    assert forall|c: LCell| cell_wf(p, c) && c != c0 implies #[trigger] f(c) % Q() == 0 by {
        if is_u_cell(c) && cell_exp(p, c) == k {
            lemma_cell_unique(p, c, c0);
        }
        lemma_q_pos();
        lemma_small_mod(0, Q() as nat);
    }
    lemma_cs_single(p, c0, f);
    lemma_kmul_z(p, v, x, (m(p) - 1) as nat, k);
    let kv = coef(u_elem(p, z), k);
    assert(u_elem(p, z).len() == p.n);
    assert(kv == fadd(raw_mul_at(p.n, z, sigma(p, (m(p) - 1) as nat, z), k),
        fmul(p.c0, raw_mul_at(p.n, z, sigma(p, (m(p) - 1) as nat, z), k + p.n))));
    lemma_canon_ops(raw_mul_at(p.n, z, sigma(p, (m(p) - 1) as nat, z), k),
        fmul(p.c0, raw_mul_at(p.n, z, sigma(p, (m(p) - 1) as nat, z), k + p.n)));
    lemma_canon_mod(kv);
}

/// `V_w` from the cells: `vcs(k) = (z sigma^m(z))_k`, also for odd `k`.
pub proof fn lemma_vcs_coef(p: SpecParams, v: Forms, x: Seq<int>, k: int)
    requires grid_ok(p), omega_ok(p), 0 <= k < p.n,
    ensures vcs(p, v, x, k) == kf(p.n, p.c0, zf(v, x), zsig(p, v, x, m(p)), k),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let z = z_of(p, v, x);
    let f = |c: LCell| if !is_u_cell(c) && cell_exp(p, c) == k { weight(p, v, x, c) } else { 0int };
    lemma_kmul_z(p, v, x, m(p), k);
    if k % 2 == 0 {
        let c0 = v_cell_at(p, k);
        lemma_cell_at(p, k);
        assert forall|c: LCell| cell_wf(p, c) && c != c0 implies #[trigger] f(c) % Q() == 0 by {
            if !is_u_cell(c) && cell_exp(p, c) == k {
                lemma_cell_unique(p, c, c0);
            }
        }
        lemma_cs_single(p, c0, f);
        assert(2 * (k / 2) == k);
        let kv = coef(v_elem(p, z), k);
        assert(v_elem(p, z).len() == p.n);
        lemma_canon_ops(raw_mul_at(p.n, z, sigma(p, m(p), z), k), fmul(p.c0, raw_mul_at(p.n, z, sigma(p, m(p), z), k + p.n)));
        lemma_canon_mod(kv);
    } else {
        assert forall|c: LCell| cell_wf(p, c) implies #[trigger] f(c) % Q() == 0 by {
            lemma_cell_exp_range(p, c);
        }
        lemma_cs_zero(p, f);
        let zo1 = |j: int| fmul(fpow(p.omega, m(p) * (j as nat)), zf(v, x)(j));
        lemma_kf_odd_zero(p.n, p.c0, p.omega, m(p), zf(v, x), k);
        assert forall|j: int| 0 <= j < p.n implies #[trigger] zo1(j) == zsig(p, v, x, m(p))(j) by {
            assert((m(p) * j) as nat == m(p) * (j as nat)) by (nonlinear_arith) requires j >= 0;
        }
        lemma_kf_ext(p.n, p.c0, zf(v, x), zf(v, x), zo1, zsig(p, v, x, m(p)), k);
    }
}

/// `sigma^(m+1)(sigma^(m-1)(z)) = z`.
proof fn lemma_sigma_back(p: SpecParams, v: Forms, x: Seq<int>, j: int)
    requires grid_ok(p), omega_ok(p), 0 <= j,
    ensures fmul(fpow(p.omega, (m(p) + 1) * (j as nat)), zsig(p, v, x, (m(p) - 1) as nat)(j)) == zf(v, x)(j),
{
    lemma_q_pos();
    let mp = (m(p) + 1) * (j as nat);
    let mn = (((m(p) - 1) as nat) * j) as nat;
    let a = fpow(p.omega, mp);
    let b = fpow(p.omega, mn);
    let zj = dot(v(j), x);
    assert(mp + mn == p.n * (j as nat)) by (nonlinear_arith)
        requires mp == (m(p) + 1) * (j as nat), mn == ((m(p) - 1) as nat) * j, p.n == 2 * m(p), m(p) >= 1, j >= 0;
    lemma_fpow_add(p.omega, mp, mn);
    lemma_fpow_mul_exp(p.omega, p.n, j as nat);
    lemma_fpow_one(j as nat);
    assert(fmul(a, b) == 1);
    let lt = em(ev(a), em(ev(b), ev(zj)));
    let rt = em(em(ev(a), ev(b)), ev(zj));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert(a * (b * zj) == (a * b) * zj) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
    lemma_fsum_canon(v(j).len(), |i: int| fmul(v(j)[i], coef(x, i)));
    lemma_canon_mod(zj);
    lemma_mod_noops(1, zj);
    assert(1 * zj == zj);
}

/// `sigma^(m+1)(U_w) = sigma^(m+1)(z) z`.
pub proof fn lemma_ucsig_coef(p: SpecParams, v: Forms, x: Seq<int>, k: int)
    requires grid_ok(p), omega_ok(p), 0 <= k < p.n,
    ensures ucsig(p, v, x, m(p) + 1)(k) == kf(p.n, p.c0, zsig(p, v, x, m(p) + 1), zf(v, x), k),
{
    let s = m(p) + 1;
    let zm = zsig(p, v, x, (m(p) - 1) as nat);
    lemma_ucs_coef(p, v, x, k);
    lemma_kf_sigma(p.n, p.c0, p.omega, s, zf(v, x), zm, k);
    assert((s * k) as nat == s * (k as nat)) by (nonlinear_arith) requires k >= 0;
    let sa = |i: int| fmul(fpow(p.omega, s * (i as nat)), zf(v, x)(i));
    let sb = |j: int| fmul(fpow(p.omega, s * (j as nat)), zm(j));
    assert forall|i: int| 0 <= i < p.n implies #[trigger] sa(i) == zsig(p, v, x, s)(i) by {
        assert((s * i) as nat == s * (i as nat)) by (nonlinear_arith) requires i >= 0;
    }
    assert forall|j: int| 0 <= j < p.n implies #[trigger] sb(j) == zf(v, x)(j) by {
        lemma_sigma_back(p, v, x, j);
    }
    lemma_kf_ext(p.n, p.c0, sa, zsig(p, v, x, s), sb, zf(v, x), k);
}

/// `R(f - g)_e = R(f)_e - R(g)_e` for the reduction `R(f)_e = f_e + c0 f_(e+n)`.
proof fn lemma_reduce_sub(c0: int, a: int, b: int, a2: int, b2: int)
    ensures fadd(fsub(a, b), fmul(c0, fsub(a2, b2))) == fsub(fadd(a, fmul(c0, a2)), fadd(b, fmul(c0, b2))),
{
    let lt = ea(es(ev(a), ev(b)), em(ev(c0), es(ev(a2), ev(b2))));
    let rt = es(ea(ev(a), em(ev(c0), ev(a2))), ea(ev(b), em(ev(c0), ev(b2))));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    assert((a - b) + c0 * (a2 - b2) == (a + c0 * a2) - (b + c0 * b2)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// The scalar ties: `tau_s(e) + c0 tau_s(e + n) = 0` for `e < n`.
pub proof fn lemma_tau_ties(p: SpecParams, v: Forms, x: Seq<int>, s: int, e: int)
    requires grid_ok(p), omega_ok(p), 1 <= s <= 3, 0 <= e < p.n,
    ensures fadd(tau(p, v, x, s, e), fmul(p.c0, tau(p, v, x, s, e + p.n))) == 0,
{
    let n = p.n;
    let c0 = p.c0;
    let z = zf(v, x);
    let zm = zsig(p, v, x, (m(p) - 1) as nat);
    let zo = zsig(p, v, x, m(p));
    let zp = zsig(p, v, x, m(p) + 1);
    assert forall|k: int| 0 <= k < n implies #[trigger] ucf(p, v, x)(k) == kf(n, c0, z, zm, k) by {
        lemma_ucs_coef(p, v, x, k);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] vcf(p, v, x)(k) == kf(n, c0, z, zo, k) by {
        lemma_vcs_coef(p, v, x, k);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] ucsig(p, v, x, m(p) + 1)(k) == kf(n, c0, zp, z, k) by {
        lemma_ucsig_coef(p, v, x, k);
    }
    let us = ucsig(p, v, x, m(p) + 1);
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    if s == 1 {
        lemma_reduce_sub(c0, rawf(n, ucf(p, v, x), zo, e), rawf(n, vcf(p, v, x), zm, e),
            rawf(n, ucf(p, v, x), zo, e + n), rawf(n, vcf(p, v, x), zm, e + n));
        lemma_kf_assoc(n, c0, z, zm, zo, ucf(p, v, x), e);
        lemma_kf_assoc(n, c0, z, zo, zm, vcf(p, v, x), e);
        lemma_k3_sym(n, c0, z, zm, zo, e);
    } else if s == 2 {
        lemma_reduce_sub(c0, rawf(n, ucf(p, v, x), zp, e), rawf(n, us, zm, e),
            rawf(n, ucf(p, v, x), zp, e + n), rawf(n, us, zm, e + n));
        lemma_kf_assoc(n, c0, z, zm, zp, ucf(p, v, x), e);
        lemma_kf_assoc(n, c0, zp, z, zm, us, e);
        lemma_k3_sym(n, c0, zp, z, zm, e);
        lemma_k3_sym(n, c0, z, zp, zm, e);
    } else {
        lemma_reduce_sub(c0, rawf(n, vcf(p, v, x), zp, e), rawf(n, us, zo, e),
            rawf(n, vcf(p, v, x), zp, e + n), rawf(n, us, zo, e + n));
        lemma_kf_assoc(n, c0, z, zo, zp, vcf(p, v, x), e);
        lemma_kf_assoc(n, c0, zp, z, zo, us, e);
        lemma_k3_sym(n, c0, zp, z, zo, e);
        lemma_k3_sym(n, c0, z, zp, zo, e);
    }
}

/// The honest stack satisfies the ties: `P(T)` divides `t_1, t_2, t_3`.
/// Lean: `Praxis.Proofs.Ties.honest_ties`. Paper: Section 5.1, proof of Lemma 5.4.
pub proof fn lemma_honest_ties(p: SpecParams, v: Forms, x: Seq<int>)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v),
    ensures ties(p, v, honest_stack(p, v, x)),
{
    lemma_grid_ok(p);
    lemma_omega_ok(p);
    let w = honest_stack(p, v, x);
    assert forall|s: int, e: int, i: int| 1 <= s <= 3 && 0 <= e < p.n && 0 <= i <= p.n_vars implies
        fadd(#[trigger] tie_poly(p, v, w, s)(e, i), fmul(p.c0, tie_poly(p, v, w, s)(e + p.n, i))) == 0 by {
        lemma_tie_contract(p, v, x, s, e, i);
        lemma_tie_contract(p, v, x, s, e + p.n, i);
        lemma_tau_ties(p, v, x, s, e);
        let xi = coef(x, i);
        let a = tau(p, v, x, s, e);
        let b = tau(p, v, x, s, e + p.n);
        let lt = ea(em(ev(xi), ev(a)), em(ev(p.c0), em(ev(xi), ev(b))));
        let rt = em(ev(xi), ea(ev(a), em(ev(p.c0), ev(b))));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        assert(xi * a + p.c0 * (xi * b) == xi * (a + p.c0 * b)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
        lemma_mul_zero_mod(0, xi);
        lemma_mod_noops(xi, 0);
    }
}

} // verus!
