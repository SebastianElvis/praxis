//! Lemmas on polynomials (`Seq<int>` of coefficients): coefficients of
//! sums and products, evaluation as a ring map, and the degree of a
//! quotient by a monic polynomial.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::field::*;
use crate::proofs::sums::*;
use crate::spec::alg::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `x % q = 0` gives `(x y) % q = 0`.
pub proof fn lemma_mul_zero_mod(x: int, y: int)
    requires x % Q() == 0,
    ensures (x * y) % Q() == 0, (y * x) % Q() == 0, fmul(x, y) == 0, fmul(y, x) == 0,
{
    lemma_q_pos();
    lemma_mul_mod_noop_left(x, y, Q());
    lemma_mul_mod_noop_right(y, x, Q());
    lemma_small_mod(0, Q() as nat);
}

/// The coefficients of `a + b`, `a - b`, `c a`, `-a`.
pub proof fn lemma_coef_ops(a: Seq<int>, b: Seq<int>, c: int, k: int)
    ensures
        coef(padd(a, b), k) % Q() == (coef(a, k) + coef(b, k)) % Q(),
        coef(psub(a, b), k) % Q() == (coef(a, k) - coef(b, k)) % Q(),
        coef(pscale(c, a), k) % Q() == (c * coef(a, k)) % Q(),
        coef(pneg(a), k) % Q() == (-coef(a, k)) % Q(),
{
    lemma_q_pos();
    lemma_eqm_mod(coef(a, k) + coef(b, k));
    lemma_eqm_mod(coef(a, k) - coef(b, k));
    lemma_eqm_mod(c * coef(a, k));
    lemma_eqm_mod(-coef(a, k));
    lemma_small_mod(0, Q() as nat);
    assert(c * 0 == 0);
}

/// `coef(a, k) % q` for `k` outside the sequence is 0.
pub proof fn lemma_coef_out(a: Seq<int>, k: int)
    requires !(0 <= k < a.len()),
    ensures coef(a, k) == 0,
{
}

/// `peval(a, x)` is the sum of the terms below any `n` past the nonzero coefficients.
pub proof fn lemma_peval_sum(a: Seq<int>, x: int, n: nat)
    requires forall|k: int| n <= k < a.len() ==> #[trigger] coef(a, k) % Q() == 0,
    ensures peval(a, x) == fsum(n, |k: int| fmul(coef(a, k), fpow(x, k as nat))),
{
    let f = |k: int| fmul(coef(a, k), fpow(x, k as nat));
    lemma_fsum_ext(a.len(), |i: int| fmul(a[i], fpow(x, i as nat)), f);
    if n <= a.len() {
        assert forall|k: int| n <= k < a.len() implies #[trigger] f(k) % Q() == 0 by {
            lemma_mul_zero_mod(coef(a, k), fpow(x, k as nat));
        }
        lemma_fsum_extend(n, a.len(), f);
    } else {
        assert forall|k: int| a.len() <= k < n implies #[trigger] f(k) % Q() == 0 by {
            lemma_mul_zero_mod(coef(a, k), fpow(x, k as nat));
        }
        lemma_fsum_extend(a.len(), n, f);
    }
}

/// Equal polynomials have equal values.
pub proof fn lemma_peval_peq(a: Seq<int>, b: Seq<int>, x: int)
    requires peq(a, b),
    ensures peval(a, x) == peval(b, x),
{
    let n = max_len(a, b);
    lemma_peval_sum(a, x, n);
    lemma_peval_sum(b, x, n);
    let f = |k: int| fmul(coef(a, k), fpow(x, k as nat));
    let g = |k: int| fmul(coef(b, k), fpow(x, k as nat));
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) % Q() == g(k) % Q() by {
        lemma_mod_noops(coef(a, k), fpow(x, k as nat));
        lemma_mod_noops(coef(b, k), fpow(x, k as nat));
        assert(coef(a, k) % Q() == coef(b, k) % Q());
    }
    lemma_fsum_mod(n, f, g);
}

/// `c = a + b` gives `c p = a p + b p`, and likewise for `-`.
pub proof fn lemma_cong_mul_lin(c: int, a: int, b: int, p: int, plus: bool)
    requires c % Q() == (if plus { a + b } else { a - b }) % Q(),
    ensures fmul(c, p) % Q() == (if plus { fmul(a, p) + fmul(b, p) } else { fmul(a, p) - fmul(b, p) }) % Q(),
{
    let ab = if plus { a + b } else { a - b };
    lemma_eqm_ops(c, ab, p, p);
    lemma_eqm_mod(c * p);
    lemma_eqm_mod(a * p);
    lemma_eqm_mod(b * p);
    lemma_eqm_ops(a * p, fmul(a, p), b * p, fmul(b, p));
    if plus {
        assert((a + b) * p == a * p + b * p) by (nonlinear_arith);
    } else {
        assert((a - b) * p == a * p - b * p) by (nonlinear_arith);
    }
}

/// `(a + b)(x) = a(x) + b(x)`.
pub proof fn lemma_peval_add(a: Seq<int>, b: Seq<int>, x: int)
    ensures peval(padd(a, b), x) == fadd(peval(a, x), peval(b, x)),
{
    let n = max_len(a, b);
    lemma_peval_sum(a, x, n);
    lemma_peval_sum(b, x, n);
    lemma_peval_sum(padd(a, b), x, n);
    let f = |k: int| fmul(coef(a, k), fpow(x, k as nat));
    let g = |k: int| fmul(coef(b, k), fpow(x, k as nat));
    let h = |k: int| fmul(coef(padd(a, b), k), fpow(x, k as nat));
    assert forall|k: int| 0 <= k < n implies #[trigger] h(k) % Q() == (f(k) + g(k)) % Q() by {
        lemma_coef_ops(a, b, 0, k);
        lemma_cong_mul_lin(coef(padd(a, b), k), coef(a, k), coef(b, k), fpow(x, k as nat), true);
    }
    lemma_fsum_add(n, f, g, h);
}

/// `(a - b)(x) = a(x) - b(x)`.
pub proof fn lemma_peval_sub(a: Seq<int>, b: Seq<int>, x: int)
    ensures peval(psub(a, b), x) == fsub(peval(a, x), peval(b, x)),
{
    let n = max_len(a, b);
    lemma_peval_sum(a, x, n);
    lemma_peval_sum(b, x, n);
    lemma_peval_sum(psub(a, b), x, n);
    let f = |k: int| fmul(coef(a, k), fpow(x, k as nat));
    let g = |k: int| fmul(coef(b, k), fpow(x, k as nat));
    let h = |k: int| fmul(coef(psub(a, b), k), fpow(x, k as nat));
    assert forall|k: int| 0 <= k < n implies #[trigger] h(k) % Q() == (f(k) - g(k)) % Q() by {
        lemma_coef_ops(a, b, 0, k);
        lemma_cong_mul_lin(coef(psub(a, b), k), coef(a, k), coef(b, k), fpow(x, k as nat), false);
    }
    lemma_fsum_sub(n, f, g, h);
}

/// `(c a)(x) = c a(x)`.
pub proof fn lemma_peval_scale(c: int, a: Seq<int>, x: int)
    ensures peval(pscale(c, a), x) == fmul(c, peval(a, x)),
{
    let n = a.len();
    lemma_peval_sum(a, x, n);
    lemma_peval_sum(pscale(c, a), x, n);
    let f = |k: int| fmul(coef(a, k), fpow(x, k as nat));
    let h = |k: int| fmul(coef(pscale(c, a), k), fpow(x, k as nat));
    assert forall|k: int| 0 <= k < n implies #[trigger] h(k) % Q() == (c * f(k)) % Q() by {
        let p = fpow(x, k as nat);
        let ca = coef(a, k);
        let l = em(em(ev(c), ev(ca)), ev(p));
        let r = em(ev(c), em(ev(ca), ev(p)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((c * ca) * p == c * (ca * p)) by (nonlinear_arith);
        lemma_fe_eq(l, r);
        lemma_canon_ops(c, fmul(ca, p));
        lemma_canon_mod(fmul(c, fmul(ca, p)));
        lemma_mod_noops(c, fmul(ca, p));
        lemma_mod_noops(c, ca * p);
    }
    lemma_fsum_scale(n, c, f, h);
}

/// `(X - r)(x) = x - r`.
pub proof fn lemma_peval_x_minus(r: int, x: int)
    ensures peval(x_minus(r), x) == fsub(x, r),
{
    lemma_q_pos();
    let s = x_minus(r);
    reveal_with_fuel(fsum, 3);
    reveal_with_fuel(fpow, 2);
    lemma_small_mod(1, Q() as nat);
    let p1 = fpow(x, 1);
    assert(p1 == fmul(x, 1));
    let l = ea(ea(ev(0), em(ev(fneg(r)), ev(1))), em(ev(1), em(ev(x), ev(1))));
    let rr = es(ev(x), ev(r));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    assert(fpow(x, 0) == 1);
    assert(peval(s, x) == fe(l));
    lemma_fe_ie(l);
    lemma_fe_ie(rr);
    lemma_sub_mod_noop(0, r, Q());
    lemma_small_mod(0, Q() as nat);
    lemma_eqm_ops(fneg(r), -r, x, x);
    assert(ie(l) == fneg(r) * 1 + 1 * (x * 1));
    assert(ie(l) % Q() == (fneg(r) + x) % Q());
    assert((-r + x) == x - r);
}

/// The coefficient of the product, written over the first `la` indices.
proof fn lemma_pmul_coef_sum(a: Seq<int>, b: Seq<int>, k: int)
    requires a.len() > 0, b.len() > 0, 0 <= k < a.len() + b.len() - 1,
    ensures pmul(a, b)[k] == fsum(a.len(), |i: int| fmul(coef(a, i), coef(b, k - i))),
{
    let g = |i: int| fmul(coef(a, i), coef(b, k - i));
    if k + 1 <= a.len() {
        assert forall|i: int| k + 1 <= i < a.len() implies #[trigger] g(i) % Q() == 0 by {
            lemma_mul_zero_mod(coef(b, k - i), coef(a, i));
            lemma_q_pos();
            lemma_small_mod(0, Q() as nat);
        }
        lemma_fsum_extend((k + 1) as nat, a.len(), g);
    } else {
        assert forall|i: int| a.len() <= i < k + 1 implies #[trigger] g(i) % Q() == 0 by {
            lemma_mul_zero_mod(coef(a, i), coef(b, k - i));
            lemma_q_pos();
            lemma_small_mod(0, Q() as nat);
        }
        lemma_fsum_extend(a.len(), (k + 1) as nat, g);
    }
}

/// `(a b)(x) = a(x) b(x)`.
pub proof fn lemma_peval_pmul(a: Seq<int>, b: Seq<int>, x: int)
    ensures peval(pmul(a, b), x) == fmul(peval(a, x), peval(b, x)),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    if a.len() == 0 || b.len() == 0 {
        assert(peval(a, x) == 0 || peval(b, x) == 0);
        lemma_mul_zero_mod(0, peval(b, x));
        lemma_mul_zero_mod(0, peval(a, x));
    } else {
        let la = a.len();
        let lb = b.len();
        let kk = (la + lb - 1) as nat;
        let pm = pmul(a, b);
        let gg = |k: int, i: int| fmul(fmul(coef(a, i), coef(b, k - i)), fpow(x, k as nat));
        // Step 1: each term of the product is a sum over i < la.
        let t = |k: int| fmul(pm[k], fpow(x, k as nat));
        let t2 = |k: int| fsum(la, |i: int| gg(k, i));
        assert forall|k: int| 0 <= k < kk implies #[trigger] t(k) == t2(k) by {
            lemma_pmul_coef_sum(a, b, k);
            let g = |i: int| fmul(coef(a, i), coef(b, k - i));
            let gk = |i: int| gg(k, i);
            let p = fpow(x, k as nat);
            assert forall|i: int| 0 <= i < la implies #[trigger] gk(i) % Q() == (p * g(i)) % Q() by {
                lemma_canon_ops(g(i), p);
                lemma_canon_mod(gk(i));
                assert(g(i) * p == p * g(i)) by (nonlinear_arith);
            }
            lemma_fsum_scale(la, p, g, gk);
            assert(fsum(la, gk) == t2(k)) by {
                assert(gk =~= (|i: int| gg(k, i)));
            }
            assert(pm[k] * p == p * pm[k]) by (nonlinear_arith);
        }
        lemma_fsum_ext(kk, t, t2);
        assert(peval(pm, x) == fsum(kk, t)) by {
            assert(pm.len() == kk);
            lemma_fsum_ext(kk, |i: int| fmul(pm[i], fpow(x, i as nat)), t);
        }
        // Step 2: swap the sums.
        lemma_fsum_swap(kk, la, gg);
        assert(t2 =~= (|k: int| fsum(la, |i: int| gg(k, i))));
        // Step 3: for each i, the sum over k is a window of length lb.
        let pb = peval(b, x);
        let fa = |i: int| fmul(a[i], fpow(x, i as nat));
        let col = |i: int| fsum(kk, |k: int| gg(k, i));
        assert forall|i: int| 0 <= i < la implies #[trigger] col(i) % Q() == (pb * fa(i)) % Q() by {
            let gi = |k: int| gg(k, i);
            let w = |j: int| gg(i + j, i);
            assert forall|k: int| 0 <= k < kk && !(i <= k < i + lb) implies #[trigger] gi(k) % Q() == 0 by {
                lemma_mul_zero_mod(coef(b, k - i), coef(a, i));
                lemma_mul_zero_mod(fmul(coef(a, i), coef(b, k - i)), fpow(x, k as nat));
            }
            lemma_fsum_window(kk, i as nat, lb, gi, w);
            let fb = |j: int| fmul(b[j], fpow(x, j as nat));
            let ca = fmul(a[i], fpow(x, i as nat));
            assert forall|j: int| 0 <= j < lb implies #[trigger] w(j) % Q() == (ca * fb(j)) % Q() by {
                let xi = fpow(x, i as nat);
                let xj = fpow(x, j as nat);
                lemma_fpow_add(x, i as nat, j as nat);
                assert((i + j) as nat == (i as nat) + (j as nat));
                let l = em(em(ev(a[i]), ev(b[j])), em(ev(xi), ev(xj)));
                let r = em(em(ev(a[i]), ev(xi)), em(ev(b[j]), ev(xj)));
                reveal_with_fuel(fe, 3);
                reveal_with_fuel(ie, 3);
                assert((a[i] * b[j]) * (xi * xj) == (a[i] * xi) * (b[j] * xj)) by (nonlinear_arith);
                lemma_fe_eq(l, r);
                lemma_canon_ops(ca, fb(j));
                lemma_canon_mod(fmul(ca, fb(j)));
                lemma_canon_ops(fmul(a[i], b[j]), fmul(xi, xj));
                lemma_canon_mod(w(j));
            }
            lemma_fsum_scale(lb, ca, fb, w);
            assert(col(i) == fsum(kk, gi)) by { assert(gi =~= (|k: int| gg(k, i))); }
            assert(fsum(lb, fb) == pb);
            lemma_canon_ops(ca, pb);
            lemma_canon_mod(fmul(ca, pb));
            assert(ca * pb == pb * fa(i)) by (nonlinear_arith) requires ca == fa(i);
        }
        lemma_fsum_scale(la, pb, fa, col);
        assert(col =~= (|i: int| fsum(kk, |k: int| gg(k, i))));
        assert(fsum(la, fa) == peval(a, x));
        assert(pb * peval(a, x) == peval(a, x) * pb) by (nonlinear_arith);
    }
}

/// The top coefficient of `a b` is the product of the top coefficients.
pub proof fn lemma_pmul_top(a: Seq<int>, b: Seq<int>)
    requires a.len() > 0, b.len() > 0,
    ensures pmul(a, b)[a.len() + b.len() - 2] == fmul(a[a.len() - 1], b[b.len() - 1]),
{
    let k = a.len() + b.len() - 2;
    lemma_pmul_coef_sum(a, b, k);
    let g = |i: int| fmul(coef(a, i), coef(b, k - i));
    let top = a.len() - 1;
    assert forall|i: int| 0 <= i < a.len() && i != top implies #[trigger] g(i) % Q() == 0 by {
        lemma_mul_zero_mod(coef(b, k - i), coef(a, i));
        lemma_q_pos();
        lemma_small_mod(0, Q() as nat);
    }
    lemma_fsum_single(a.len(), top, g);
    lemma_canon_ops(a[top], b[b.len() - 1]);
    lemma_canon_mod(g(top));
}

/// `vanish(roots)` is monic of degree `roots.len()`.
pub proof fn lemma_vanish_monic(roots: Seq<int>)
    ensures vanish(roots).len() == roots.len() + 1, vanish(roots)[roots.len() as int] == 1,
    decreases roots.len(),
{
    if roots.len() > 0 {
        let r0 = roots.drop_last();
        lemma_vanish_monic(r0);
        lemma_pmul_top(vanish(r0), x_minus(roots.last()));
        lemma_q_pos();
        lemma_small_mod(1, Q() as nat);
        assert(fmul(1, 1) == (1int * 1int) % Q());
    }
}

/// A product with a monic `M` of degree `d` that vanishes from `ll` on has
/// a cofactor `h` that vanishes from `ll - d` on.
pub proof fn lemma_monic_quot(h: Seq<int>, mm: Seq<int>, d: nat, ll: int, k: int)
    requires
        mm.len() == d + 1,
        mm[d as int] == 1,
        d <= ll,
        forall|j: int| j >= ll ==> #[trigger] coef(pmul(h, mm), j) % Q() == 0,
        k >= ll - d,
    ensures coef(h, k) % Q() == 0,
    decreases h.len() - k,
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    if k < h.len() {
        assert forall|i: int| k < i < h.len() implies #[trigger] coef(h, i) % Q() == 0 by {
            lemma_monic_quot(h, mm, d, ll, i);
        }
        let kd = k + d;
        lemma_pmul_coef_sum(h, mm, kd);
        let g = |i: int| fmul(coef(h, i), coef(mm, kd - i));
        assert forall|i: int| 0 <= i < h.len() && i != k implies #[trigger] g(i) % Q() == 0 by {
            if i < k {
                lemma_mul_zero_mod(coef(mm, kd - i), coef(h, i));
            } else {
                lemma_mul_zero_mod(coef(h, i), coef(mm, kd - i));
            }
        }
        lemma_fsum_single(h.len(), k, g);
        lemma_canon_ops(coef(h, k), 1);
        lemma_canon_mod(g(k));
        assert(coef(pmul(h, mm), kd) % Q() == 0);
        assert(h[k] * 1 == h[k]);
    }
}

} // verus!
