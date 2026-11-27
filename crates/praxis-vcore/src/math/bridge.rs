//! Bridge lemmas: the specs of the verified exec code (`math/ext_spec.rs`,
//! milestone W3a) equal the Lean specs of `spec/` (milestone W1).
//!
//! - `lemma_psubst_eq`: `psubst == subst_scale`.
//! - `lemma_psubst_sigma`: `psubst(a, omega^s) == sigma(p, s, a)`.
//! - `lemma_emul_ext_mul`: `emul == ext_mul` for all inputs.
//! - `lemma_emul_kmul`: `emul == kmul` for inputs of length `n` (alignment item 16).
//! - `lemma_weights_eq`: `rust_u == u_elem`, `rust_v == v_elem` for `z` of length `n`.
//! - `lemma_rust_xi_weight`: `rust_xi` gives the Lean weight of each cell.
//! - `lemma_div_exact_iff`: `pdivides == div_p_exact`, `dquot == div_p_quot`.
//! - `lemma_peval_xminus`: `Z_key(tau) = Z(tau) (tau - rho)`.
//! - `lemma_zforms_z_w`: `zforms == z_w` for the Rust matrix layout.
//! - `lemma_z_w_z_of`: `z_w == z_of(forms_of)` (the forms are linear).
//! - `lemma_zsubst_lam`: `zsubst == lam(forms_of)`.
use crate::math::ext_spec::*;
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------
// Powers and substitution.
// ------------------------------------------------------------------

/// `(x^a)^b = x^(a b)`.
pub proof fn lemma_fpow_mul(x: int, a: nat, b: nat)
    ensures fpow(fpow(x, a), b) == fpow(x, a * b),
    decreases b,
{
    if b == 0 {
        assert(a * 0 == 0) by (nonlinear_arith);
    } else {
        lemma_fpow_mul(x, a, (b - 1) as nat);
        assert(a * b == a + a * ((b - 1) as nat)) by (nonlinear_arith) requires b >= 1;
        lemma_fpow_add(x, a, a * ((b - 1) as nat));
    }
}

/// `x^1 = x mod q`.
pub proof fn lemma_fpow_one(x: int)
    ensures fpow(x, 1) == x % Q(),
{
    lemma_one_canon();
    lemma_mod_noops(x, 1);
    assert(fpow(x, 1) == fmul(x, fpow(x, 0)));
}

/// `psubst` (W3a) is `subst_scale` (W1).
pub proof fn lemma_psubst_eq(a: Seq<int>, x: int)
    ensures psubst(a, x) == subst_scale(a, x),
{
    assert(psubst(a, x) =~= subst_scale(a, x));
}

/// `a(omega^s T)` is `sigma^s(a)`: `rust_sigma == sigma`.
pub proof fn lemma_psubst_sigma(p: SpecParams, s: nat, a: Seq<int>)
    ensures
        psubst(a, fpow(p.omega, s)) == sigma(p, s, a),
        rust_sigma(p, a, s) == sigma(p, s, a),
{
    let l = psubst(a, fpow(p.omega, s));
    let r = sigma(p, s, a);
    assert forall|e: int| 0 <= e < a.len() implies #[trigger] l[e] == r[e] by {
        lemma_fpow_mul(p.omega, s, e as nat);
        assert((s * e) as nat == s * (e as nat));
        lemma_fmul_comm(a[e], fpow(p.omega, (s * e) as nat));
    }
    assert(l =~= r);
    lemma_psubst_eq(a, fpow(p.omega, s));
}

// ------------------------------------------------------------------
// The product in F_q[T]/(T^n - c0).
// ------------------------------------------------------------------

/// `emul` (W3a) is `ext_mul` (W1, Rust form) for all inputs.
pub proof fn lemma_emul_ext_mul(p: SpecParams, a: Seq<int>, b: Seq<int>)
    requires p.n >= 1,
    ensures emul(a, b, p.n, p.c0) == ext_mul(p, a, b),
{
    let n = p.n;
    let f = pmul(a, b);
    let len = f.len();
    let cnt = ((len + n - 1) / (n as int)) as nat;
    lemma_fundamental_div_mod(len + n - 1, n as int);
    lemma_mod_pos_bound(len + n - 1, n as int);
    lemma_div_pos_is_pos(len + n - 1, n as int);
    assert(cnt * n >= len) by (nonlinear_arith)
        requires len + n - 1 == n * cnt + (len + n - 1) % (n as int), (len + n - 1) % (n as int) < n, n >= 1;
    assert(cnt <= len) by (nonlinear_arith) requires cnt * n >= len, len + n - 1 == n * cnt + (len + n - 1) % (n as int),
        (len + n - 1) % (n as int) >= 0, n >= 1;
    let l = emul(a, b, n, p.c0);
    let r = ext_mul(p, a, b);
    assert forall|e: int| 0 <= e < n implies #[trigger] l[e] == r[e] by {
        let rt = rterm(f, n as int, p.c0, e);
        assert forall|m: int| cnt <= m < len implies #[trigger] rt(m) == 0 by {
            assert(m * n >= cnt * n) by (nonlinear_arith) requires m >= cnt, n >= 0;
            lemma_fmul_zero(fpow(p.c0, m as nat));
        }
        lemma_fsum_tail_zero(cnt, len, rt);
        let cl = |mm: int| fmul(fpow(p.c0, mm as nat), coef(f, mm * n + e));
        lemma_fsum_ext(cnt, rt, cl);
    }
    assert(l =~= r);
}

/// `fsum(n, j -> if i + j == t { x(j) } else 0) = x(t - i)` when `t - i` is in range, else 0.
proof fn lemma_inner_one(n: nat, x: spec_fn(int) -> int, i: int, t: int)
    requires forall|j: int| 0 <= j < n ==> canon(#[trigger] x(j)),
    ensures
        fsum(n, |j: int| if i + j == t { x(j) } else { 0int }) == (if 0 <= t - i < n { x(t - i) } else { 0 }),
{
    let g = |j: int| if i + j == t { x(j) } else { 0int };
    if 0 <= t - i < n {
        lemma_fsum_one(n, g, t - i);
        lemma_canon_mod(x(t - i));
    } else {
        lemma_fsum_zero(n, g);
    }
}

/// `raw_mul_at` (Lean `rawMul`) is a coefficient of `pmul` for inputs of length `n`.
pub proof fn lemma_raw_mul_at(n: nat, a: Seq<int>, b: Seq<int>, t: int)
    requires a.len() == n, b.len() == n, t >= 0,
    ensures raw_mul_at(n, a, b, t) == coef(pmul(a, b), t),
{
    let row = |i: int| fsum(n, |j: int| if i + j == t { fmul(coef(a, i), coef(b, j)) } else { 0int });
    assert forall|i: int| 0 <= i < n implies #[trigger] row(i) == pterm(a, b, t)(i) by {
        let x = |j: int| fmul(coef(a, i), coef(b, j));
        assert forall|j: int| 0 <= j < n implies canon(#[trigger] x(j)) by {
            lemma_canon_ops(coef(a, i), coef(b, j));
        }
        lemma_inner_one(n, x, i, t);
        assert((|j: int| if i + j == t { x(j) } else { 0int }) =~= (|j: int| if i + j == t { fmul(coef(a, i), coef(b, j)) } else { 0int }));
        if !(0 <= t - i < n) {
            lemma_fmul_zero(coef(a, i));
        }
    }
    lemma_fsum_ext(n, row, pterm(a, b, t));
    lemma_pmul_coef_rows(a, b, t);
}

/// `emul` is Lean's `kmul` for inputs of length `n` (alignment item 16):
/// the degree is at most `2n - 2`, so the two-chunk reduction is exact.
pub proof fn lemma_emul_kmul(p: SpecParams, a: Seq<int>, b: Seq<int>)
    requires p.n >= 1, a.len() == p.n, b.len() == p.n,
    ensures emul(a, b, p.n, p.c0) == kmul(p, a, b),
{
    let n = p.n;
    let c0 = p.c0;
    let f = pmul(a, b);
    let len = f.len();
    assert(len == 2 * n - 1);
    let l = emul(a, b, n, c0);
    let r = kmul(p, a, b);
    lemma_one_canon();
    assert forall|e: int| 0 <= e < n implies #[trigger] l[e] == r[e] by {
        let rt = rterm(f, n as int, c0, e);
        assert forall|m: int| (if len < 2 { len as int } else { 2 }) <= m < (if len < 2 { 2 } else { len as int }) implies #[trigger] rt(m) == 0 by {
            assert(m * n + e >= len) by (nonlinear_arith)
                requires m >= 1, len == 2 * n - 1, n >= 1, e >= 0, (len >= 2 ==> m >= 2);
            lemma_fmul_zero(fpow(c0, m as nat));
        }
        if len < 2 {
            lemma_fsum_tail_zero(len, 2, rt);
        } else {
            lemma_fsum_tail_zero(2, len, rt);
        }
        // fsum(2, rt) = rt(0) + rt(1).
        lemma_pmul_coef(a, b, e);
        lemma_fsum_canon((e + 1) as nat, pterm(a, b, e));
        let fe = coef(f, e);
        let fen = coef(f, e + n);
        assert(canon(fe));
        assert forall|i: int| 0 <= i < f.len() implies canon(#[trigger] f[i]) by {
            lemma_fsum_canon((i + 1) as nat, |k: int| fmul(coef(a, k), coef(b, i - k)));
        }
        lemma_coef_canon(f, e + n);
        assert(0 * (n as int) + e == e);
        assert(1 * (n as int) + e == e + n);
        assert(rt(0) == fmul(fpow(c0, 0), fe));
        lemma_fmul_one(fe);
        lemma_fadd_zero(fe);
        lemma_fpow_one(c0);
        lemma_mod_noops(c0, fen);
        assert(rt(1) == fmul(c0, fen));
        assert(fsum(2, rt) == fadd(fsum(1, rt), rt(1)));
        assert(fsum(1, rt) == fadd(fsum(0, rt), rt(0)));
        assert(fsum(0, rt) == 0);
        lemma_raw_mul_at(n, a, b, e);
        lemma_raw_mul_at(n, a, b, e + n);
    }
    assert(l =~= r);
}

/// The Rust weights equal Lean's `U(w)`, `V(w)` for `z` of length `n`.
pub proof fn lemma_weights_eq(p: SpecParams, z: Seq<int>)
    requires p.n >= 2, z.len() == p.n,
    ensures
        rust_u(p, z) == u_elem(p, z),
        rust_v(p, z) == v_elem(p, z),
{
    let s1 = (p.n / 2 - 1) as nat;
    let s2 = p.n / 2;
    assert(m(p) == s2);
    lemma_psubst_sigma(p, s1, z);
    lemma_psubst_sigma(p, s2, z);
    lemma_emul_ext_mul(p, z, rust_sigma(p, z, s1));
    lemma_emul_ext_mul(p, z, rust_sigma(p, z, s2));
    lemma_emul_kmul(p, z, sigma(p, s1, z));
    lemma_emul_kmul(p, z, sigma(p, s2, z));
}

/// `rust_xi` of the weights is the Lean weight `xi_c` of the cell
/// `cell_of_rust(c)`, for every Rust cell id `c`.
pub proof fn lemma_rust_xi_weight(p: SpecParams, z: Seq<int>, c: int)
    requires p.k1 > 0, p.k2 > 0, 0 <= c < n_cells(p),
    ensures
        rust_xi(p, u_elem(p, z), v_elem(p, z))[c] == cell_weight(p, z, cell_of_rust(p, c)),
{
    lemma_rust_cell_bij(p);
    let cl = cell_of_rust(p, c);
    assert(cell_wf(p, cl));
    assert(rust_cell_of(p, cl) == c);
    let ce = cell_exp(p, cl);
    if cl.leg.kind == KIND_V() {
        assert(ce == 2 * (cl.k1 + p.k1 * cl.leg.k2)) by (nonlinear_arith)
            requires ce == 2 * cl.k1 + (0 + 2 * p.k1 * cl.leg.k2);
        assert(ce / 2 == cl.k1 + p.k1 * cl.leg.k2) by {
            lemma_fundamental_div_mod_converse(ce, 2, cl.k1 + p.k1 * cl.leg.k2, 0);
        }
    }
}

// ------------------------------------------------------------------
// Exact division and the key vanishing polynomial.
// ------------------------------------------------------------------

/// Exact division: W3a's `pdivides` is W1's `div_p_exact`, and the quotients agree.
pub proof fn lemma_div_exact_iff(p: SpecParams, f: Seq<int>)
    requires p.n >= 1, f.len() + 1 <= 2 * p.n, cseq(f), canon(p.c0),
    ensures
        pdivides(f, p.n, p.c0) == div_p_exact(p, f),
        dquot(f, p.n) == div_p_quot(p, f),
{
    assert(dquot(f, p.n) =~= div_p_quot(p, f));
    lemma_div_iff(f, p.n, p.c0);
    if dcheck(f, p.n, p.c0) {
        assert forall|e: int| 0 <= e < p.n implies
            #[trigger] fadd(coef(f, e), fmul(p.c0, coef(div_p_quot(p, f), e))) == 0 by {
            assert(dterm(f, p.n, p.c0, e) == 0);
        }
    }
    if div_p_exact(p, f) {
        assert forall|e: int| 0 <= e < p.n implies #[trigger] dterm(f, p.n, p.c0, e) == 0 by {
            assert(fadd(coef(f, e), fmul(p.c0, coef(div_p_quot(p, f), e))) == 0);
        }
    }
}

/// `ppoly(1, r)` is `X - r`.
proof fn lemma_ppoly_xminus(r: int)
    ensures ppoly(1, r) == x_minus(r),
{
    assert(ppoly(1, r) =~= x_minus(r));
}

/// `(a (X - r))(x) = a(x) (x - r)`. With `a = Z`, this is `Z_key(tau)`.
pub proof fn lemma_peval_xminus(a: Seq<int>, r: int, x: int)
    requires cseq(a),
    ensures peval(pmul(a, x_minus(r)), x) == fmul(peval(a, x), fsub(x, r)),
{
    lemma_one_canon();
    let pa = peval(a, x);
    if a.len() == 0 {
        assert(pmul(a, x_minus(r)).len() == 0);
        lemma_fmul_zero(fsub(x, r));
        assert(pa == 0);
    } else {
        let la = a.len();
        lemma_ppoly_xminus(r);
        let f = pmul(a, x_minus(r));
        assert(f.len() == la + 1);
        // f_k = a_{k-1} - r a_k.
        let s1 = |k: int| fmul(coef(a, k - 1), fpow(x, k as nat));
        let s2 = |k: int| fmul(coef(a, k), fpow(x, k as nat));
        let s2r = |k: int| fmul(r, s2(k));
        let ns2r = |k: int| fneg(s2r(k));
        let tf = |k: int| fmul(f[k], fpow(x, k as nat));
        assert forall|k: int| 0 <= k < la + 1 implies #[trigger] tf(k) == fadd(s1(k), ns2r(k)) by {
            lemma_pmul_ppoly(a, 1, r, k);
            let xk = fpow(x, k as nat);
            assert(f[k] == fsub(coef(a, k - 1), fmul(r, coef(a, k))));
            lemma_fsub_as_add(coef(a, k - 1), fmul(r, coef(a, k)));
            lemma_fmul_distr(xk, coef(a, k - 1), fneg(fmul(r, coef(a, k))));
            lemma_fmul_comm(xk, f[k]);
            lemma_fmul_comm(xk, coef(a, k - 1));
            lemma_fmul_comm(xk, fneg(fmul(r, coef(a, k))));
            lemma_fmul_neg(fneg(fmul(r, coef(a, k))), xk);
            lemma_fmul_neg(xk, fmul(r, coef(a, k)));
            lemma_fmul_assoc(r, coef(a, k), xk);
            lemma_fmul_comm(xk, fmul(r, coef(a, k)));
        }
        lemma_fsum_add(la + 1, s1, ns2r, tf);
        assert(peval(f, x) == fsum(la + 1, tf));
        // sum s1 = x a(x).
        let g1 = |k: int| s1(k + 1);
        lemma_fsum_first(la, s1, g1);
        lemma_fmul_zero(fpow(x, 0));
        lemma_fsum_canon(la, g1);
        lemma_fadd_zero(fsum(la, g1));
        let pt = |i: int| fmul(a[i], fpow(x, i as nat));
        assert forall|k: int| 0 <= k < la implies #[trigger] g1(k) == fmul(x, pt(k)) by {
            lemma_fpow_succ(x, k as nat);
            assert((k + 1) as nat == k as nat + 1);
            lemma_fmul_assoc(a[k], x, fpow(x, k as nat));
            lemma_fmul_assoc(x, a[k], fpow(x, k as nat));
            lemma_fmul_comm(a[k], x);
        }
        lemma_fsum_scale(la, x, pt, g1);
        // sum s2 = a(x).
        assert(s2(la as int) == 0) by {
            lemma_fmul_zero(fpow(x, la));
        }
        lemma_fsum_tail_zero(la, la + 1, s2);
        lemma_fsum_ext(la, s2, pt);
        lemma_fsum_scale(la + 1, r, s2, s2r);
        lemma_fsum_neg(la + 1, s2r, ns2r);
        // x pa - r pa = pa (x - r).
        lemma_fmul_comm(x, pa);
        lemma_fmul_comm(r, pa);
        lemma_fmul_distr_sub(pa, x, r);
        lemma_fsub_as_add(fmul(pa, x), fmul(pa, r));
    }
}

} // verus!

// ------------------------------------------------------------------
// The forms: the Rust matrix layout, z(w), and z[x].
// ------------------------------------------------------------------

verus! {

/// `mv` is the Rust matrix (`ring::Matrix::mv`) of the Lean form matrix `a`:
/// entry `(r + 1, j)` of Rust is `rust_entry(a, r + 1, j)`.
pub open spec fn rust_layout(p: SpecParams, a: FormMat, mv: Seq<Seq<int>>) -> bool {
    &&& mshape(mv, p.k, p.ell, p.d_r)
    &&& forall|r: int, j: int| 0 <= r < p.k && 0 <= j <= p.ell ==> #[trigger] ment(mv, p.ell, r, j) == rust_entry(a, r + 1, j)
}

/// Lean's `rqMul` is W3a's `nmul` (both are the product in `R_q`).
pub proof fn lemma_rq_mul_nmul(d: nat, a: Seq<int>, b: Seq<int>, s: int)
    requires 0 <= s < d,
    ensures rq_coeff(d, rq_mul(d, a, b), s) == nmul(a, b, d)[s],
{
    let di = d as int;
    let t = |j: int, k: int| if j + k == s { fmul(coef(a, j), coef(b, k)) }
        else if j + k == s + di { fneg(fmul(coef(a, j), coef(b, k))) } else { 0int };
    let row = |j: int| |k: int| t(j, k);
    let col = |k: int| |j: int| t(j, k);
    let g = |j: int| fsum(d, |k: int| if j + k == s { fmul(coef(a, j), coef(b, k)) }
        else if j + k == s + di { fneg(fmul(coef(a, j), coef(b, k))) } else { 0int });
    let h = |k: int| fsum(d, col(k));
    assert forall|j: int| 0 <= j < d implies #[trigger] g(j) == fsum(d, row(j)) by {
        assert(row(j) =~= (|k: int| if j + k == s { fmul(coef(a, j), coef(b, k)) }
            else if j + k == s + di { fneg(fmul(coef(a, j), coef(b, k))) } else { 0int }));
    }
    lemma_fsum_swap(d, d, row, col, g, h);
    assert forall|k: int| 0 <= k < d implies #[trigger] h(k) == nterm(a, b, di, s)(k) by {
        let j0 = if k <= s { s - k } else { s + di - k };
        assert forall|j: int| 0 <= j < d && j != j0 implies #[trigger] col(k)(j) == 0 by {}
        lemma_fsum_one(d, col(k), j0);
        lemma_canon_ops(coef(a, j0), coef(b, k));
        lemma_canon_ops(fmul(coef(a, j0), coef(b, k)), 0);
        lemma_fmul_comm(coef(a, j0), coef(b, k));
        if k <= s {
            lemma_canon_mod(fmul(coef(a, j0), coef(b, k)));
        } else {
            lemma_canon_mod(fneg(fmul(coef(a, j0), coef(b, k))));
            lemma_fmul_neg(coef(b, k), coef(a, j0));
        }
    }
    lemma_fsum_ext(d, h, nterm(a, b, di, s));
}

/// For `d <= e < (k + 1) d`: `1 <= e / d <= k`.
proof fn lemma_blk(e: int, d: int, k: int)
    requires d >= 1, d <= e < (k + 1) * d,
    ensures 1 <= e / d, e / d - 1 < k, e == d * (e / d) + e % d, 0 <= e % d < d,
{
    lemma_fundamental_div_mod(e, d);
    lemma_mod_pos_bound(e, d);
    lemma_div_is_ordered(d, e, d);
    lemma_div_by_self(d);
    if e / d - 1 >= k {
        assert(d * (e / d) >= d * (k + 1)) by (nonlinear_arith) requires e / d >= k + 1, d >= 1;
        assert(d * (k + 1) == (k + 1) * d) by (nonlinear_arith);
    }
}

/// `zforms` (W3a) is `z_w` (W1) for the Rust layout.
pub proof fn lemma_zforms_z_w(p: SpecParams, a: FormMat, mv: Seq<Seq<int>>, x: Seq<int>)
    requires rust_layout(p, a, mv), p.d_r >= 1, p.n == (p.k + 1) * p.d_r, x.len() == p.n_vars + 1,
    ensures zforms(mv, p.k, p.ell, p.d_r, x) == z_w(p, a, x),
{
    let d = p.d_r as int;
    let l = zforms(mv, p.k, p.ell, p.d_r, x);
    let r = z_w(p, a, x);
    assert forall|e: int| 0 <= e < p.n implies #[trigger] l[e] == r[e] by {
        if e < d {
            lemma_small_mod(e as nat, d as nat);
            lemma_basic_div(e, d);
        } else {
            lemma_blk(e, d, p.k as int);
            let rho = e / d - 1;
            let s = e % d;
            assert(ment(mv, p.ell, rho, 0) == a(rho, None::<int>));
            lemma_fmul_comm(coef(x, 0), coef(a(rho, None), s));
            let pj = |j: int| rq_coeff(p.d_r, rq_mul(p.d_r, a(rho, Some(j)), slot_poly(p, x, j)), s);
            assert forall|j: int| 0 <= j < p.ell implies #[trigger] zcol(mv, p.ell, p.d_r, x, rho, s)(j) == pj(j) by {
                assert(ment(mv, p.ell, rho, j + 1) == a(rho, Some(j)));
                assert(slot_poly(p, x, j) =~= what(x, j, p.d_r)) by {
                    lemma_mul_is_commutative(d, j);
                }
                lemma_rq_mul_nmul(p.d_r, a(rho, Some(j)), slot_poly(p, x, j), s);
            }
            lemma_fsum_ext(p.ell, zcol(mv, p.ell, p.d_r, x, rho, s), pj);
        }
    }
    assert(l =~= r);
}

/// The coefficient of `w_c` in the form `phi_{(r + 1) d + s}`.
pub open spec fn rcoef(mv: Seq<Seq<int>>, ell: nat, d: nat, r: int, s: int, c: int) -> int {
    if c == 0 {
        coef(ment(mv, ell, r, 0), s)
    } else if (c - 1) / (d as int) < ell {
        nshift(ment(mv, ell, r, (c - 1) / (d as int) + 1), (c - 1) % (d as int), s, d as int)
    } else {
        0
    }
}

proof fn lemma_rcoef_canon(mv: Seq<Seq<int>>, k: nat, ell: nat, d: nat, r: int, s: int, c: int)
    requires mshape(mv, k, ell, d), d >= 1, 0 <= r < k, c >= 0,
    ensures canon(rcoef(mv, ell, d, r, s, c)),
{
    lemma_one_canon();
    if c == 0 {
        lemma_ment(mv, k, ell, d, r, 0);
        lemma_coef_canon(ment(mv, ell, r, 0), s);
    } else if (c - 1) / (d as int) < ell {
        let j = (c - 1) / (d as int);
        lemma_div_pos_is_pos(c - 1, d as int);
        lemma_ment(mv, k, ell, d, r, j + 1);
        let t = (c - 1) % (d as int);
        lemma_coef_canon(ment(mv, ell, r, j + 1), s - t);
        lemma_coef_canon(ment(mv, ell, r, j + 1), s - t + d);
        lemma_canon_ops(coef(ment(mv, ell, r, j + 1), s - t + d), 0);
    }
}

/// A row of the forms is a linear form: `zrow(w) = sum_c rcoef(c) w_c`.
proof fn lemma_zrow_lin(mv: Seq<Seq<int>>, k: nat, ell: nat, d: nat, w: Seq<int>, r: int, s: int, nv: nat)
    requires mshape(mv, k, ell, d), d >= 1, 0 <= r < k, 0 <= s < d, w.len() == nv + 1, nv <= ell * d,
    ensures zrow(mv, ell, d, w, r, s) == fsum(nv + 1, |c: int| fmul(rcoef(mv, ell, d, r, s, c), coef(w, c))),
{
    let di = d as int;
    let hh = |c: int| fmul(rcoef(mv, ell, d, r, s, c), coef(w, c));
    let gg = |c: int| hh(c + 1);
    let blk = |j: int| nterm(ment(mv, ell, r, j + 1), what(w, j, d), di, s);
    let zc = zcol(mv, ell, d, w, r, s);
    assert forall|j: int, t: int| 0 <= j < ell && 0 <= t < d implies #[trigger] blk(j)(t) == gg(j * d + t) by {
        assert(j * d + t >= 0) by (nonlinear_arith) requires j >= 0, t >= 0, d >= 1;
        lemma_fundamental_div_mod_converse(j * d + t, di, j, t);
        assert(j * d + t + 1 - 1 == j * d + t);
        lemma_fmul_comm(coef(w, j * d + t + 1), nshift(ment(mv, ell, r, j + 1), t, s, di));
    }
    assert forall|j: int| 0 <= j < ell implies #[trigger] zc(j) == fsum(d, blk(j)) by {}
    lemma_fsum_block(ell, d, gg, blk, zc);
    assert forall|c: int| nv <= c < ell * d implies #[trigger] gg(c) == 0 by {
        lemma_fmul_zero(rcoef(mv, ell, d, r, s, c + 1));
    }
    lemma_fsum_tail_zero(nv, ell * d, gg);
    lemma_fsum_first(nv, hh, gg);
}

/// `z_w == z_of(forms_of)`: `phi_e(x)` is the inner product of the form
/// vector `phi_e` with `x` (`phi` is linear).
pub proof fn lemma_z_w_z_of(p: SpecParams, a: FormMat, mv: Seq<Seq<int>>, x: Seq<int>)
    requires
        rust_layout(p, a, mv), p.d_r >= 1, p.n == (p.k + 1) * p.d_r, x.len() == p.n_vars + 1, cseq(x),
        p.n_vars <= p.ell * p.d_r,
    ensures z_w(p, a, x) == z_of(p, forms_of(p, a), x),
{
    let d = p.d_r as int;
    let n1 = p.n_vars + 1;
    let l = z_w(p, a, x);
    let r = z_of(p, forms_of(p, a), x);
    lemma_zforms_z_w(p, a, mv, x);
    lemma_one_canon();
    assert forall|e: int| 0 <= e < p.n implies #[trigger] l[e] == r[e] by {
        let fv = form_vec(p, a, e);
        let dt = |i: int| fmul(fv[i], coef(x, i));
        assert(r[e] == fsum(n1, dt));
        assert forall|i: int| 0 <= i < n1 implies #[trigger] fv[i] == zforms(mv, p.k, p.ell, p.d_r, unit_vec(n1, i))[e] by {
            lemma_zforms_z_w(p, a, mv, unit_vec(n1, i));
        }
        if e < d {
            if e == 0 {
                assert forall|i: int| 0 <= i < n1 && i != 0 implies #[trigger] dt(i) == 0 by {
                    lemma_fmul_zero(coef(x, i));
                }
                lemma_fsum_one(n1, dt, 0);
                lemma_coef_canon(x, 0);
                lemma_fmul_one(coef(x, 0));
                lemma_canon_mod(coef(x, 0));
            } else {
                assert forall|i: int| 0 <= i < n1 implies #[trigger] dt(i) == 0 by {
                    lemma_fmul_zero(coef(x, i));
                }
                lemma_fsum_zero(n1, dt);
            }
        } else {
            lemma_blk(e, d, p.k as int);
            let rho = e / d - 1;
            let s = e % d;
            lemma_zforms_idx(mv, p.k, p.ell, p.d_r, x, rho, s);
            assert((rho + 1) * d + s == e) by (nonlinear_arith) requires e == d * (e / d) + s, rho == e / d - 1;
            let rc = |c: int| rcoef(mv, p.ell, p.d_r, rho, s, c);
            assert forall|i: int| 0 <= i < n1 implies #[trigger] fv[i] == rc(i) by {
                let ui = unit_vec(n1, i);
                lemma_zforms_idx(mv, p.k, p.ell, p.d_r, ui, rho, s);
                lemma_zrow_lin(mv, p.k, p.ell, p.d_r, ui, rho, s, p.n_vars);
                let tu = |c: int| fmul(rcoef(mv, p.ell, p.d_r, rho, s, c), coef(ui, c));
                assert forall|c: int| 0 <= c < n1 && c != i implies #[trigger] tu(c) == 0 by {
                    lemma_fmul_zero(rcoef(mv, p.ell, p.d_r, rho, s, c));
                }
                lemma_fsum_one(n1, tu, i);
                lemma_rcoef_canon(mv, p.k, p.ell, p.d_r, rho, s, i);
                lemma_fmul_one(rc(i));
                lemma_canon_mod(rc(i));
            }
            lemma_zrow_lin(mv, p.k, p.ell, p.d_r, x, rho, s, p.n_vars);
            lemma_fsum_ext(n1, dt, |c: int| fmul(rcoef(mv, p.ell, p.d_r, rho, s, c), coef(x, c)));
        }
    }
    assert(l =~= r);
}

/// `zsubst` (W3a, `forms_subst`) is Lean's `lam` of the forms.
pub proof fn lemma_zsubst_lam(p: SpecParams, a: FormMat, mv: Seq<Seq<int>>, x: int)
    requires rust_layout(p, a, mv), p.d_r >= 1, p.n == (p.k + 1) * p.d_r, p.n_vars <= p.ell * p.d_r,
    ensures zsubst(mv, p.k, p.ell, p.d_r, x, p.n_vars) == lam(p, forms_of(p, a), x),
{
    let n1 = p.n_vars + 1;
    let zs = zsubst(mv, p.k, p.ell, p.d_r, x, p.n_vars);
    let lm = lam(p, forms_of(p, a), x);
    lemma_one_canon();
    assert forall|i: int| 0 <= i < n1 implies #[trigger] zs[i] == lm[i] by {
        let ui = unit_vec(n1, i);
        assert(cseq(ui));
        lemma_zsubst_dot(mv, p.k, p.ell, p.d_r, x, p.n_vars, ui);
        let td = |c: int| fmul(zs[c], coef(ui, c));
        assert forall|c: int| 0 <= c < n1 && c != i implies #[trigger] td(c) == 0 by {
            lemma_fmul_zero(zs[c]);
        }
        lemma_fsum_one(n1, td, i);
        assert(canon(zs[i])) by {
            if i == 0 {
                lemma_canon_ops(1, fsum(p.k, zs0term(mv, p.ell, p.d_r, x)));
            } else {
                lemma_fsum_canon(p.k, zscterm(mv, p.ell, p.d_r, x, (i - 1) / (p.d_r as int), (i - 1) % (p.d_r as int)));
            }
        }
        lemma_fmul_one(zs[i]);
        lemma_canon_mod(zs[i]);
        lemma_zforms_z_w(p, a, mv, ui);
        let zf = zforms(mv, p.k, p.ell, p.d_r, ui);
        let pe = |e: int| fmul(zf[e], fpow(x, e as nat));
        let le = |e: int| fmul(fpow(x, e as nat), coef(forms_of(p, a)(e), i));
        assert forall|e: int| 0 <= e < p.n implies #[trigger] pe(e) == le(e) by {
            lemma_fmul_comm(zf[e], fpow(x, e as nat));
        }
        lemma_fsum_ext(p.n, pe, le);
    }
    assert(zs =~= lm);
}

} // verus!
