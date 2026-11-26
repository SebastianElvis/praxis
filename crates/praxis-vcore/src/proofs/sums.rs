//! Lemmas on the sums `fsum` (mod q): congruence, linearity, splitting,
//! swapping double sums, indicator sums, windows, and chunks.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::field::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `fadd(s, a)` depends on `a` mod q only.
pub proof fn lemma_fadd_mod(s: int, a: int, b: int)
    requires a % Q() == b % Q(),
    ensures fadd(s, a) == fadd(s, b),
{
    lemma_mod_noops(s, a);
    lemma_mod_noops(s, b);
}

/// A sum depends on its terms mod q only.
pub proof fn lemma_fsum_mod(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] f(i) % Q() == g(i) % Q(),
    ensures fsum(n, f) == fsum(n, g),
    decreases n,
{
    if n > 0 {
        lemma_fsum_mod((n - 1) as nat, f, g);
        lemma_fadd_mod(fsum((n - 1) as nat, f), f(n - 1), g(n - 1));
    }
}

/// A sum of terms that are 0 mod q is 0.
pub proof fn lemma_fsum_zero(n: nat, f: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] f(i) % Q() == 0,
    ensures fsum(n, f) == 0,
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_fsum_zero((n - 1) as nat, f);
        lemma_fadd_mod(0, f(n - 1), 0);
        lemma_small_mod(0, Q() as nat);
    }
}

/// `sum (f + g) = sum f + sum g`, for terms `h(i) = f(i) + g(i)` mod q.
pub proof fn lemma_fsum_add(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) % Q() == (f(i) + g(i)) % Q(),
    ensures fsum(n, h) == fadd(fsum(n, f), fsum(n, g)),
    decreases n,
{
    lemma_q_pos();
    if n == 0 {
        lemma_small_mod(0, Q() as nat);
    } else {
        let n1 = (n - 1) as nat;
        lemma_fsum_add(n1, f, g, h);
        let a = fsum(n1, f);
        let b = fsum(n1, g);
        let l = ea(ea(ea(ev(a), ev(b)), ev(0)), ev(h(n - 1)));
        let r = ea(ea(ev(a), ev(f(n - 1))), ea(ev(b), ev(g(n - 1))));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        lemma_fe_ie(ea(ev(a), ev(b)));
        lemma_small_mod(0, Q() as nat);
        let z = h(n - 1) - (f(n - 1) + g(n - 1));
        lemma_sub_mod_noop(h(n - 1), f(n - 1) + g(n - 1), Q());
        lemma_fe_eq_mod(l, r, z, 1);
        lemma_fsum_canon(n1, f);
        lemma_fsum_canon(n1, g);
        lemma_canon_mod(fadd(a, b));
    }
}

/// `sum (f - g) = sum f - sum g`, for terms `h(i) = f(i) - g(i)` mod q.
pub proof fn lemma_fsum_sub(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) % Q() == (f(i) - g(i)) % Q(),
    ensures fsum(n, h) == fsub(fsum(n, f), fsum(n, g)),
    decreases n,
{
    lemma_q_pos();
    if n == 0 {
        lemma_small_mod(0, Q() as nat);
    } else {
        let n1 = (n - 1) as nat;
        lemma_fsum_sub(n1, f, g, h);
        let a = fsum(n1, f);
        let b = fsum(n1, g);
        let l = ea(es(ev(a), ev(b)), ev(h(n - 1)));
        let r = es(ea(ev(a), ev(f(n - 1))), ea(ev(b), ev(g(n - 1))));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        let z = h(n - 1) - (f(n - 1) - g(n - 1));
        lemma_sub_mod_noop(h(n - 1), f(n - 1) - g(n - 1), Q());
        lemma_small_mod(0, Q() as nat);
        lemma_fe_eq_mod(l, r, z, 1);
    }
}

/// `sum (c f) = c sum f`, for terms `h(i) = c f(i)` mod q.
pub proof fn lemma_fsum_scale(n: nat, c: int, f: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) % Q() == (c * f(i)) % Q(),
    ensures fsum(n, h) == fmul(c, fsum(n, f)),
    decreases n,
{
    lemma_q_pos();
    if n == 0 {
        lemma_small_mod(0, Q() as nat);
    } else {
        let n1 = (n - 1) as nat;
        lemma_fsum_scale(n1, c, f, h);
        let a = fsum(n1, f);
        let l = ea(em(ev(c), ev(a)), ev(h(n - 1)));
        let r = em(ev(c), ea(ev(a), ev(f(n - 1))));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        let z = h(n - 1) - c * f(n - 1);
        lemma_sub_mod_noop(h(n - 1), c * f(n - 1), Q());
        lemma_small_mod(0, Q() as nat);
        assert(ie(l) == ie(r) + z * 1) by (nonlinear_arith)
            requires ie(l) == c * a + h(n - 1), ie(r) == c * (a + f(n - 1)), z == h(n - 1) - c * f(n - 1);
        lemma_fe_eq_mod(l, r, z, 1);
    }
}

/// `sum_{i < n + m} f(i) = sum_{i < n} f(i) + sum_{i < m} f(n + i)`.
pub proof fn lemma_fsum_split(n: nat, m: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < m ==> #[trigger] g(i) == f(n + i),
    ensures fsum(n + m, f) == fadd(fsum(n, f), fsum(m, g)),
    decreases m,
{
    lemma_q_pos();
    lemma_fsum_canon(n, f);
    if m == 0 {
        lemma_canon_mod(fsum(n, f));
    } else {
        let m1 = (m - 1) as nat;
        lemma_fsum_split(n, m1, f, g);
        assert((n + m - 1) as nat == n + m1);
        let a = fsum(n, f);
        let b = fsum(m1, g);
        let l = ea(ea(ev(a), ev(b)), ev(f((n + m1) as int)));
        let r = ea(ev(a), ea(ev(b), ev(g(m1 as int))));
        reveal_with_fuel(fe, 4);
        reveal_with_fuel(ie, 4);
        lemma_fe_eq(l, r);
    }
}

/// `sum_i sum_j f(i, j) = sum_j sum_i f(i, j)`.
pub proof fn lemma_fsum_swap(n: nat, m: nat, f: spec_fn(int, int) -> int)
    ensures
        fsum(n, |i: int| fsum(m, |j: int| f(i, j))) == fsum(m, |j: int| fsum(n, |i: int| f(i, j))),
    decreases n,
{
    lemma_q_pos();
    if n == 0 {
        lemma_fsum_zero(m, |j: int| fsum(0, |i: int| f(i, j)));
    } else {
        let n1 = (n - 1) as nat;
        lemma_fsum_swap(n1, m, f);
        let h = |j: int| fsum(n, |i: int| f(i, j));
        let a = |j: int| fsum(n1, |i: int| f(i, j));
        let b = |j: int| f(n1 as int, j);
        assert forall|j: int| 0 <= j < m implies #[trigger] h(j) % Q() == (a(j) + b(j)) % Q() by {
            lemma_eqm_mod(a(j) + b(j));
        }
        lemma_fsum_add(m, a, b, h);
        lemma_fsum_ext(m, b, |j: int| f(n - 1, j));
    }
}

/// A sum whose terms are 0 mod q except at `k` is the term at `k`.
pub proof fn lemma_fsum_single(n: nat, k: int, f: spec_fn(int) -> int)
    requires
        0 <= k < n,
        forall|i: int| 0 <= i < n && i != k ==> #[trigger] f(i) % Q() == 0,
    ensures fsum(n, f) == f(k) % Q(),
    decreases n,
{
    lemma_q_pos();
    let n1 = (n - 1) as nat;
    if k == n1 {
        lemma_fsum_zero(n1, f);
        lemma_small_mod(0, Q() as nat);
    } else {
        lemma_fsum_single(n1, k, f);
        lemma_fadd_mod(fsum(n1, f), f(n1 as int), 0);
        lemma_fsum_canon(n1, f);
        lemma_canon_mod(fsum(n1, f));
    }
}

/// A sum whose terms vanish outside a window `[a, a + l)` is the sum over the window.
pub proof fn lemma_fsum_window(k: nat, a: nat, l: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires
        a + l <= k,
        forall|j: int| 0 <= j < l ==> #[trigger] g(j) == f(a + j),
        forall|i: int| 0 <= i < k && !(a <= i < a + l) ==> #[trigger] f(i) % Q() == 0,
    ensures fsum(k, f) == fsum(l, g),
{
    lemma_q_pos();
    let r = (k - a - l) as nat;
    let tail = |i: int| f(a + l + i);
    lemma_fsum_split(a + l, r, f, tail);
    assert(a + l + r == k);
    assert forall|i: int| 0 <= i < r implies #[trigger] tail(i) % Q() == 0 by {}
    lemma_fsum_zero(r, tail);
    lemma_fsum_split(a, l, f, g);
    lemma_fsum_zero(a, f);
    lemma_fsum_canon(l, g);
    lemma_canon_mod(fsum(l, g));
    lemma_fsum_canon(a + l, f);
    lemma_canon_mod(fsum(a + l, f));
    lemma_small_mod(0, Q() as nat);
}

/// A sum over `[0, k)` equals the sum over `[0, l)`, `k <= l`, if the terms in `[k, l)` vanish.
pub proof fn lemma_fsum_extend(k: nat, l: nat, f: spec_fn(int) -> int)
    requires
        k <= l,
        forall|i: int| k <= i < l ==> #[trigger] f(i) % Q() == 0,
    ensures fsum(k, f) == fsum(l, f),
{
    lemma_fsum_window(l, 0, k, f, f);
}

/// `sum_{a < d} sum_{j < m} f(a + d j) = sum_{k < d m} f(k)`.
pub proof fn lemma_fsum_chunks(d: nat, m: nat, f: spec_fn(int) -> int)
    ensures fsum(d, |a: int| fsum(m, |j: int| f(a + d * j))) == fsum(d * m, f),
    decreases m,
{
    lemma_q_pos();
    let ff = |a: int, j: int| f(a + d * j);
    lemma_fsum_swap(d, m, ff);
    let a1 = |a: int| fsum(m, |j: int| ff(a, j));
    let a2 = |a: int| fsum(m, |j: int| f(a + d * j));
    assert forall|a: int| #[trigger] a1(a) == a2(a) by {
        assert((|j: int| ff(a, j)) =~= (|j: int| f(a + d * j)));
    }
    assert(a1 =~= a2);
    let b1 = |j: int| fsum(d, |a: int| ff(a, j));
    let b2 = |j: int| fsum(d, |a: int| f(a + d * j));
    assert forall|j: int| #[trigger] b1(j) == b2(j) by {
        assert((|a: int| ff(a, j)) =~= (|a: int| f(a + d * j)));
    }
    assert(b1 =~= b2);
    lemma_chunks_swapped(d, m, f);
}

/// `sum_{j < m} sum_{a < d} f(a + d j) = sum_{k < d m} f(k)`.
pub proof fn lemma_chunks_swapped(d: nat, m: nat, f: spec_fn(int) -> int)
    ensures fsum(m, |j: int| fsum(d, |a: int| f(a + d * j))) == fsum(d * m, f),
    decreases m,
{
    lemma_q_pos();
    if m == 0 {
        assert(d * m == 0) by (nonlinear_arith) requires m == 0;
    } else {
        let m1 = (m - 1) as nat;
        lemma_chunks_swapped(d, m1, f);
        assert(d * m == d * m1 + d) by (nonlinear_arith) requires m1 == m - 1;
        let g = |a: int| f(a + d * m1);
        assert forall|a: int| 0 <= a < d implies #[trigger] g(a) == f(d * m1 + a) by {
            assert(a + d * m1 == d * m1 + a);
        }
        lemma_fsum_split(d * m1, d, f, g);
    }
}

/// `sum_i sum_j f(i) g(j) = (sum f)(sum g)`, for terms `h(i, j) = f(i) g(j)` mod q.
pub proof fn lemma_fsum_prod(n: nat, m: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int, int) -> int)
    requires forall|i: int, j: int| 0 <= i < n && 0 <= j < m ==> #[trigger] h(i, j) % Q() == (f(i) * g(j)) % Q(),
    ensures fsum(n, |i: int| fsum(m, |j: int| h(i, j))) == fmul(fsum(n, f), fsum(m, g)),
{
    lemma_q_pos();
    let gs = fsum(m, g);
    let row = |i: int| fsum(m, |j: int| h(i, j));
    assert forall|i: int| 0 <= i < n implies #[trigger] row(i) % Q() == (gs * f(i)) % Q() by {
        let hi = |j: int| h(i, j);
        assert forall|j: int| 0 <= j < m implies #[trigger] hi(j) % Q() == (f(i) * g(j)) % Q() by {}
        lemma_fsum_scale(m, f(i), g, hi);
        lemma_fsum_canon(m, |j: int| h(i, j));
        lemma_canon_mod(fsum(m, |j: int| h(i, j)));
        assert(f(i) * gs == gs * f(i)) by (nonlinear_arith);
    }
    lemma_fsum_scale(n, gs, f, row);
    assert(gs * fsum(n, f) == fsum(n, f) * gs) by (nonlinear_arith);
}

/// A double sum depends on its terms mod q only.
pub proof fn lemma_fsum2_mod(n: nat, m: nat, f: spec_fn(int, int) -> int, g: spec_fn(int, int) -> int)
    requires forall|i: int, j: int| 0 <= i < n && 0 <= j < m ==> #[trigger] f(i, j) % Q() == g(i, j) % Q(),
    ensures fsum(n, |i: int| fsum(m, |j: int| f(i, j))) == fsum(n, |i: int| fsum(m, |j: int| g(i, j))),
{
    let a = |i: int| fsum(m, |j: int| f(i, j));
    let b = |i: int| fsum(m, |j: int| g(i, j));
    assert forall|i: int| 0 <= i < n implies #[trigger] a(i) == b(i) by {
        let fi = |j: int| f(i, j);
        let gi = |j: int| g(i, j);
        assert forall|j: int| 0 <= j < m implies #[trigger] fi(j) % Q() == gi(j) % Q() by {}
        lemma_fsum_mod(m, fi, gi);
        assert(fi =~= (|j: int| f(i, j)));
        assert(gi =~= (|j: int| g(i, j)));
    }
    lemma_fsum_ext(n, a, b);
    assert(a =~= (|i: int| fsum(m, |j: int| f(i, j))));
    assert(b =~= (|i: int| fsum(m, |j: int| g(i, j))));
}

/// `sum sum (f + g) = sum sum f + sum sum g`.
pub proof fn lemma_fsum2_add(n: nat, m: nat, f: spec_fn(int, int) -> int, g: spec_fn(int, int) -> int, h: spec_fn(int, int) -> int)
    requires forall|i: int, j: int| 0 <= i < n && 0 <= j < m ==> #[trigger] h(i, j) % Q() == (f(i, j) + g(i, j)) % Q(),
    ensures fsum(n, |i: int| fsum(m, |j: int| h(i, j)))
        == fadd(fsum(n, |i: int| fsum(m, |j: int| f(i, j))), fsum(n, |i: int| fsum(m, |j: int| g(i, j)))),
{
    let a = |i: int| fsum(m, |j: int| f(i, j));
    let b = |i: int| fsum(m, |j: int| g(i, j));
    let c = |i: int| fsum(m, |j: int| h(i, j));
    assert forall|i: int| 0 <= i < n implies #[trigger] c(i) % Q() == (a(i) + b(i)) % Q() by {
        let fi = |j: int| f(i, j);
        let gi = |j: int| g(i, j);
        let hi = |j: int| h(i, j);
        assert forall|j: int| 0 <= j < m implies #[trigger] hi(j) % Q() == (fi(j) + gi(j)) % Q() by {}
        lemma_fsum_add(m, fi, gi, hi);
        assert(fi =~= (|j: int| f(i, j)));
        assert(gi =~= (|j: int| g(i, j)));
        assert(hi =~= (|j: int| h(i, j)));
        lemma_eqm_mod(a(i) + b(i));
    }
    lemma_fsum_add(n, a, b, c);
    assert(a =~= (|i: int| fsum(m, |j: int| f(i, j))));
    assert(b =~= (|i: int| fsum(m, |j: int| g(i, j))));
    assert(c =~= (|i: int| fsum(m, |j: int| h(i, j))));
}

/// `sum sum (c f) = c sum sum f`.
pub proof fn lemma_fsum2_scale(n: nat, m: nat, k: int, f: spec_fn(int, int) -> int, h: spec_fn(int, int) -> int)
    requires forall|i: int, j: int| 0 <= i < n && 0 <= j < m ==> #[trigger] h(i, j) % Q() == (k * f(i, j)) % Q(),
    ensures fsum(n, |i: int| fsum(m, |j: int| h(i, j))) == fmul(k, fsum(n, |i: int| fsum(m, |j: int| f(i, j)))),
{
    let a = |i: int| fsum(m, |j: int| f(i, j));
    let c = |i: int| fsum(m, |j: int| h(i, j));
    assert forall|i: int| 0 <= i < n implies #[trigger] c(i) % Q() == (k * a(i)) % Q() by {
        let fi = |j: int| f(i, j);
        let hi = |j: int| h(i, j);
        assert forall|j: int| 0 <= j < m implies #[trigger] hi(j) % Q() == (k * fi(j)) % Q() by {}
        lemma_fsum_scale(m, k, fi, hi);
        assert(fi =~= (|j: int| f(i, j)));
        assert(hi =~= (|j: int| h(i, j)));
        lemma_mod_noops(k, a(i));
        lemma_fsum_canon(m, hi);
        lemma_canon_mod(c(i));
    }
    lemma_fsum_scale(n, k, a, c);
    assert(a =~= (|i: int| fsum(m, |j: int| f(i, j))));
    assert(c =~= (|i: int| fsum(m, |j: int| h(i, j))));
}

/// Swap the inner two sums of a triple sum.
pub proof fn lemma_fsum3_inner_swap(n: nat, m: nat, l: nat, f: spec_fn(int, int, int) -> int)
    ensures
        fsum(n, |a: int| fsum(m, |b: int| fsum(l, |c: int| f(a, b, c))))
            == fsum(n, |a: int| fsum(l, |c: int| fsum(m, |b: int| f(a, b, c)))),
{
    let x = |a: int| fsum(m, |b: int| fsum(l, |c: int| f(a, b, c)));
    let y = |a: int| fsum(l, |c: int| fsum(m, |b: int| f(a, b, c)));
    assert forall|a: int| #[trigger] x(a) == y(a) by {
        let fa = |b: int, c: int| f(a, b, c);
        lemma_fsum_swap(m, l, fa);
        let x1 = |b: int| fsum(l, |c: int| fa(b, c));
        let x2 = |b: int| fsum(l, |c: int| f(a, b, c));
        assert forall|b: int| #[trigger] x1(b) == x2(b) by {
            assert((|c: int| fa(b, c)) =~= (|c: int| f(a, b, c)));
        }
        assert(x1 =~= x2);
        let y1 = |c: int| fsum(m, |b: int| fa(b, c));
        let y2 = |c: int| fsum(m, |b: int| f(a, b, c));
        assert forall|c: int| #[trigger] y1(c) == y2(c) by {
            assert((|b: int| fa(b, c)) =~= (|b: int| f(a, b, c)));
        }
        assert(y1 =~= y2);
    }
    assert(x =~= y);
}

/// Swap the outer two sums of a triple sum.
pub proof fn lemma_fsum3_outer_swap(n: nat, m: nat, l: nat, f: spec_fn(int, int, int) -> int)
    ensures
        fsum(n, |a: int| fsum(m, |b: int| fsum(l, |c: int| f(a, b, c))))
            == fsum(m, |b: int| fsum(n, |a: int| fsum(l, |c: int| f(a, b, c)))),
{
    let g = |a: int, b: int| fsum(l, |c: int| f(a, b, c));
    lemma_fsum_swap(n, m, g);
    let x1 = |a: int| fsum(m, |b: int| g(a, b));
    let x2 = |a: int| fsum(m, |b: int| fsum(l, |c: int| f(a, b, c)));
    assert forall|a: int| #[trigger] x1(a) == x2(a) by {
        assert((|b: int| g(a, b)) =~= (|b: int| fsum(l, |c: int| f(a, b, c))));
    }
    assert(x1 =~= x2);
    let y1 = |b: int| fsum(n, |a: int| g(a, b));
    let y2 = |b: int| fsum(n, |a: int| fsum(l, |c: int| f(a, b, c)));
    assert forall|b: int| #[trigger] y1(b) == y2(b) by {
        assert((|a: int| g(a, b)) =~= (|a: int| fsum(l, |c: int| f(a, b, c))));
    }
    assert(y1 =~= y2);
}

/// `sum_{a < n} sum_{b < m} sum_{c < l} f(a, b, c)`.
pub open spec fn sum3(n: nat, m: nat, l: nat, f: spec_fn(int, int, int) -> int) -> int {
    fsum(n, |a: int| fsum(m, |b: int| fsum(l, |c: int| f(a, b, c))))
}

/// A triple sum depends on its terms mod q only.
pub proof fn lemma_sum3_mod(n: nat, m: nat, l: nat, f: spec_fn(int, int, int) -> int, g: spec_fn(int, int, int) -> int)
    requires
        forall|a: int, b: int, c: int| 0 <= a < n && 0 <= b < m && 0 <= c < l ==> #[trigger] f(a, b, c) % Q() == g(a, b, c) % Q(),
    ensures sum3(n, m, l, f) == sum3(n, m, l, g),
{
    let x1 = |a: int| fsum(m, |b: int| fsum(l, |c: int| f(a, b, c)));
    let x2 = |a: int| fsum(m, |b: int| fsum(l, |c: int| g(a, b, c)));
    assert forall|a: int| 0 <= a < n implies #[trigger] x1(a) == x2(a) by {
        let fa = |b: int, c: int| f(a, b, c);
        let ga = |b: int, c: int| g(a, b, c);
        assert forall|b: int, c: int| 0 <= b < m && 0 <= c < l implies #[trigger] fa(b, c) % Q() == ga(b, c) % Q() by {}
        lemma_fsum2_mod(m, l, fa, ga);
        let y1 = |b: int| fsum(l, |c: int| fa(b, c));
        let y2 = |b: int| fsum(l, |c: int| f(a, b, c));
        assert forall|b: int| #[trigger] y1(b) == y2(b) by {
            assert((|c: int| fa(b, c)) =~= (|c: int| f(a, b, c)));
        }
        assert(y1 =~= y2);
        let z1 = |b: int| fsum(l, |c: int| ga(b, c));
        let z2 = |b: int| fsum(l, |c: int| g(a, b, c));
        assert forall|b: int| #[trigger] z1(b) == z2(b) by {
            assert((|c: int| ga(b, c)) =~= (|c: int| g(a, b, c)));
        }
        assert(z1 =~= z2);
    }
    lemma_fsum_ext(n, x1, x2);
}

/// Swap the first two indices of a triple sum.
pub proof fn lemma_sum3_swap12(n: nat, m: nat, l: nat, f: spec_fn(int, int, int) -> int)
    ensures sum3(n, m, l, f) == sum3(m, n, l, |b: int, a: int, c: int| f(a, b, c)),
{
    lemma_fsum3_outer_swap(n, m, l, f);
    let g = |b: int, a: int, c: int| f(a, b, c);
    let x1 = |b: int| fsum(n, |a: int| fsum(l, |c: int| f(a, b, c)));
    let x2 = |b: int| fsum(n, |a: int| fsum(l, |c: int| g(b, a, c)));
    assert forall|b: int| #[trigger] x1(b) == x2(b) by {
        let y1 = |a: int| fsum(l, |c: int| f(a, b, c));
        let y2 = |a: int| fsum(l, |c: int| g(b, a, c));
        assert forall|a: int| #[trigger] y1(a) == y2(a) by {
            assert((|c: int| f(a, b, c)) =~= (|c: int| g(b, a, c)));
        }
        assert(y1 =~= y2);
    }
    assert(x1 =~= x2);
}

/// Swap the last two indices of a triple sum.
pub proof fn lemma_sum3_swap23(n: nat, m: nat, l: nat, f: spec_fn(int, int, int) -> int)
    ensures sum3(n, m, l, f) == sum3(n, l, m, |a: int, c: int, b: int| f(a, b, c)),
{
    lemma_fsum3_inner_swap(n, m, l, f);
    let g = |a: int, c: int, b: int| f(a, b, c);
    let x1 = |a: int| fsum(l, |c: int| fsum(m, |b: int| f(a, b, c)));
    let x2 = |a: int| fsum(l, |c: int| fsum(m, |b: int| g(a, c, b)));
    assert forall|a: int| #[trigger] x1(a) == x2(a) by {
        let y1 = |c: int| fsum(m, |b: int| f(a, b, c));
        let y2 = |c: int| fsum(m, |b: int| g(a, c, b));
        assert forall|c: int| #[trigger] y1(c) == y2(c) by {
            assert((|b: int| f(a, b, c)) =~= (|b: int| g(a, c, b)));
        }
        assert(y1 =~= y2);
    }
    assert(x1 =~= x2);
}

/// `sum_i sum_j f(i, j)` as a wrapper.
pub open spec fn sum2(n: nat, m: nat, f: spec_fn(int, int) -> int) -> int {
    fsum(n, |a: int| fsum(m, |b: int| f(a, b)))
}

/// `sum2` versions of the double-sum lemmas.
pub proof fn lemma_sum2_ops(n: nat, m: nat, f: spec_fn(int, int) -> int)
    ensures sum2(n, m, f) == sum2(m, n, |b: int, a: int| f(a, b)),
{
    lemma_fsum_swap(n, m, f);
    let g = |b: int, a: int| f(a, b);
    let x1 = |b: int| fsum(n, |a: int| f(a, b));
    let x2 = |b: int| fsum(n, |a: int| g(b, a));
    assert forall|b: int| #[trigger] x1(b) == x2(b) by {
        assert((|a: int| f(a, b)) =~= (|a: int| g(b, a)));
    }
    assert(x1 =~= x2);
}

/// `sum (-f) = -(sum f)`, for terms `h(i) = -f(i)` mod q.
pub proof fn lemma_fsum_neg(n: nat, f: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) % Q() == (-f(i)) % Q(),
    ensures fsum(n, h) == fneg(fsum(n, f)),
{
    lemma_q_pos();
    assert forall|i: int| 0 <= i < n implies #[trigger] h(i) % Q() == ((Q() - 1) * f(i)) % Q() by {
        assert((Q() - 1) * f(i) == -f(i) + Q() * f(i)) by (nonlinear_arith);
        lemma_mod_multiples_vanish(f(i), -f(i), Q());
    }
    lemma_fsum_scale(n, Q() - 1, f, h);
    let zz = fsum(n, f);
    assert((Q() - 1) * zz == -zz + Q() * zz) by (nonlinear_arith);
    lemma_mod_multiples_vanish(zz, -zz, Q());
}

/// `sum (a f1 + b f2 + c f3) = a sum f1 + b sum f2 + c sum f3`.
pub proof fn lemma_fsum_lin3(n: nat, a: int, b: int, c: int, f1: spec_fn(int) -> int, f2: spec_fn(int) -> int,
    f3: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|j: int| 0 <= j < n ==> #[trigger] h(j) % Q() == (a * f1(j) + b * f2(j) + c * f3(j)) % Q(),
    ensures fsum(n, h) == fadd(fadd(fmul(a, fsum(n, f1)), fmul(b, fsum(n, f2))), fmul(c, fsum(n, f3))),
{
    let g1 = |j: int| fmul(a, f1(j));
    let g2 = |j: int| fmul(b, f2(j));
    let g3 = |j: int| fmul(c, f3(j));
    let g12 = |j: int| fadd(g1(j), g2(j));
    assert forall|j: int| 0 <= j < n implies #[trigger] g1(j) % Q() == (a * f1(j)) % Q() by { lemma_eqm_mod(a * f1(j)); }
    assert forall|j: int| 0 <= j < n implies #[trigger] g2(j) % Q() == (b * f2(j)) % Q() by { lemma_eqm_mod(b * f2(j)); }
    assert forall|j: int| 0 <= j < n implies #[trigger] g3(j) % Q() == (c * f3(j)) % Q() by { lemma_eqm_mod(c * f3(j)); }
    lemma_fsum_scale(n, a, f1, g1);
    lemma_fsum_scale(n, b, f2, g2);
    lemma_fsum_scale(n, c, f3, g3);
    assert forall|j: int| 0 <= j < n implies #[trigger] g12(j) % Q() == (g1(j) + g2(j)) % Q() by { lemma_eqm_mod(g1(j) + g2(j)); }
    lemma_fsum_add(n, g1, g2, g12);
    assert forall|j: int| 0 <= j < n implies #[trigger] h(j) % Q() == (g12(j) + g3(j)) % Q() by {
        lemma_eqm_mod(g1(j) + g2(j));
        lemma_eqm_ops(g1(j), a * f1(j), g2(j), b * f2(j));
        lemma_eqm_ops(g12(j), a * f1(j) + b * f2(j), g3(j), c * f3(j));
    }
    lemma_fsum_add(n, g12, g3, h);
}

/// `sum (a f1 + b f2) = a sum f1 + b sum f2`.
pub proof fn lemma_fsum_lin2(n: nat, a: int, b: int, f1: spec_fn(int) -> int, f2: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|j: int| 0 <= j < n ==> #[trigger] h(j) % Q() == (a * f1(j) + b * f2(j)) % Q(),
    ensures fsum(n, h) == fadd(fmul(a, fsum(n, f1)), fmul(b, fsum(n, f2))),
{
    let g1 = |j: int| fmul(a, f1(j));
    let g2 = |j: int| fmul(b, f2(j));
    assert forall|j: int| 0 <= j < n implies #[trigger] g1(j) % Q() == (a * f1(j)) % Q() by { lemma_eqm_mod(a * f1(j)); }
    assert forall|j: int| 0 <= j < n implies #[trigger] g2(j) % Q() == (b * f2(j)) % Q() by { lemma_eqm_mod(b * f2(j)); }
    lemma_fsum_scale(n, a, f1, g1);
    lemma_fsum_scale(n, b, f2, g2);
    assert forall|j: int| 0 <= j < n implies #[trigger] h(j) % Q() == (g1(j) + g2(j)) % Q() by {
        lemma_eqm_ops(g1(j), a * f1(j), g2(j), b * f2(j));
    }
    lemma_fsum_add(n, g1, g2, h);
}

} // verus!
