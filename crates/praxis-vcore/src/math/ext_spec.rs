//! Spec functions and lemmas for the extension field `F_q[T]/(T^n - c0)`
//! (Section 5.1) and for the forms of an MSIS matrix (Definition 5.1).
//!
//! Values are `int` mod q. A polynomial is a `Seq<int>` of coefficients
//! (index = degree). Sums use `fsum` from `poly.rs`.
//!
//! Layout:
//! - Part 1: field algebra on `int` (mod q) and powers.
//! - Part 2: lemmas on `fsum` (zero, add, scale, split, swap, blocks).
//! - Part 3: the extension field: reduction, product, substitution, division.
//! - Part 4: the ring `R_q = F_q[Y]/(Y^d + 1)` and the forms of a matrix.
use super::modq::*;
use super::poly::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------
// Part 1. Field algebra on int, mod q.
// ------------------------------------------------------------------

/// Every element of `s` is canonical.
pub open spec fn cseq(s: Seq<int>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> canon(#[trigger] s[i])
}

pub proof fn lemma_coef_canon(s: Seq<int>, i: int)
    requires cseq(s),
    ensures canon(coef(s, i)),
{
    lemma_q_pos();
}

pub proof fn lemma_one_canon()
    ensures 1int % Q() == 1, 0int % Q() == 0, canon(1), canon(0),
{
    lemma_q_pos();
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
}

pub proof fn lemma_fpow_canon(x: int, e: nat)
    ensures canon(fpow(x, e)),
{
    lemma_one_canon();
    if e > 0 {
        lemma_canon_ops(x, fpow(x, (e - 1) as nat));
    }
}

pub proof fn lemma_fadd_comm(a: int, b: int)
    ensures fadd(a, b) == fadd(b, a),
{
}

pub proof fn lemma_fmul_comm(a: int, b: int)
    ensures fmul(a, b) == fmul(b, a),
{
    lemma_mul_is_commutative(a, b);
}

pub proof fn lemma_fadd_assoc(a: int, b: int, c: int)
    ensures fadd(fadd(a, b), c) == fadd(a, fadd(b, c)),
{
    lemma_mod_noops(a + b, c);
    lemma_mod_noops(a, b + c);
    assert(a + b + c == a + (b + c));
}

pub proof fn lemma_fmul_assoc(a: int, b: int, c: int)
    ensures fmul(fmul(a, b), c) == fmul(a, fmul(b, c)),
{
    lemma_mod_noops(a * b, c);
    lemma_mod_noops(a, b * c);
    lemma_mul_is_associative(a, b, c);
}

pub proof fn lemma_fmul_distr(a: int, b: int, c: int)
    ensures
        fmul(a, fadd(b, c)) == fadd(fmul(a, b), fmul(a, c)),
        fmul(fadd(b, c), a) == fadd(fmul(b, a), fmul(c, a)),
{
    lemma_q_pos();
    lemma_mod_noops(a, b + c);
    lemma_mul_is_distributive_add(a, b, c);
    lemma_add_mod_noop(a * b, a * c, Q());
    lemma_fmul_comm(a, fadd(b, c));
    lemma_fmul_comm(a, b);
    lemma_fmul_comm(a, c);
}

pub proof fn lemma_fmul_distr_sub(a: int, b: int, c: int)
    ensures fmul(a, fsub(b, c)) == fsub(fmul(a, b), fmul(a, c)),
{
    lemma_q_pos();
    lemma_mod_noops(a, b - c);
    lemma_mul_is_distributive_sub(a, b, c);
    lemma_sub_mod_noop(a * b, a * c, Q());
}

pub proof fn lemma_fadd_zero(a: int)
    requires canon(a),
    ensures fadd(a, 0) == a, fadd(0, a) == a,
{
    lemma_canon_mod(a);
}

pub proof fn lemma_fmul_one(a: int)
    requires canon(a),
    ensures fmul(1, a) == a, fmul(a, 1) == a,
{
    lemma_canon_mod(a);
}

pub proof fn lemma_fmul_zero(a: int)
    ensures fmul(a, 0) == 0, fmul(0, a) == 0,
{
    lemma_one_canon();
}

pub proof fn lemma_fsub_as_add(a: int, b: int)
    ensures fsub(a, b) == fadd(a, fneg(b)),
{
    lemma_mod_noops(a, -b);
}

pub proof fn lemma_fneg_zero()
    ensures fneg(0) == 0,
{
    lemma_one_canon();
}

pub proof fn lemma_fmul_neg(a: int, b: int)
    ensures fmul(a, fneg(b)) == fneg(fmul(a, b)), fmul(fneg(a), b) == fneg(fmul(a, b)),
{
    lemma_q_pos();
    lemma_mod_noops(a, -b);
    lemma_mod_noops(-a, b);
    lemma_mul_unary_negation(a, b);
    lemma_sub_mod_noop(0, a * b, Q());
    lemma_one_canon();
}

pub proof fn lemma_fneg_add(a: int, b: int)
    ensures fadd(fneg(a), fneg(b)) == fneg(fadd(a, b)),
{
    lemma_q_pos();
    lemma_add_mod_noop(-a, -b, Q());
    lemma_sub_mod_noop(0, a + b, Q());
    lemma_one_canon();
}

/// `-b + a = a - b`.
pub proof fn lemma_fneg_add_sub(a: int, b: int)
    ensures fadd(fneg(b), a) == fsub(a, b),
{
    lemma_fsub_as_add(a, b);
}

pub proof fn lemma_fadd_swap4(a: int, b: int, c: int, d: int)
    ensures fadd(fadd(a, b), fadd(c, d)) == fadd(fadd(a, c), fadd(b, d)),
{
    lemma_q_pos();
    lemma_add_mod_noop(a + b, c + d, Q());
    lemma_add_mod_noop(a + c, b + d, Q());
    lemma_mod_twice(a + b + c + d, Q());
    assert(a + b + (c + d) == a + c + (b + d));
}

/// `x^(a + b) = x^a x^b`.
pub proof fn lemma_fpow_add(x: int, a: nat, b: nat)
    ensures fpow(x, a + b) == fmul(fpow(x, a), fpow(x, b)),
    decreases a,
{
    lemma_one_canon();
    if a == 0 {
        lemma_fpow_canon(x, b);
        lemma_fmul_one(fpow(x, b));
    } else {
        lemma_fpow_add(x, (a - 1) as nat, b);
        assert((a + b - 1) as nat == (a - 1) as nat + b);
        lemma_fmul_assoc(x, fpow(x, (a - 1) as nat), fpow(x, b));
    }
}

/// `x^(s + 1) = x x^s` and `x^(s + 1) = x^s x`.
pub proof fn lemma_fpow_succ(x: int, s: nat)
    ensures fpow(x, s + 1) == fmul(x, fpow(x, s)), fpow(x, s + 1) == fmul(fpow(x, s), x),
{
    assert((s + 1 - 1) as nat == s);
    lemma_fmul_comm(x, fpow(x, s));
}

/// If `x^n = 1` then `x^(m n) = 1`.
pub proof fn lemma_fpow_one_mul(x: int, n: nat, m: nat)
    requires fpow(x, n) == 1,
    ensures fpow(x, m * n) == 1,
    decreases m,
{
    lemma_one_canon();
    if m > 0 {
        lemma_fpow_one_mul(x, n, (m - 1) as nat);
        lemma_fpow_add(x, ((m - 1) * n) as nat, n);
        assert((m - 1) * n + n == m * n) by (nonlinear_arith);
        assert(((m - 1) * n) as nat + n == m * n);
        lemma_fmul_one(1);
    }
}

// ------------------------------------------------------------------
// Part 2. Lemmas on fsum.
// ------------------------------------------------------------------

pub proof fn lemma_fsum_zero(n: nat, f: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] f(i) == 0,
    ensures fsum(n, f) == 0,
    decreases n,
{
    lemma_one_canon();
    if n > 0 {
        lemma_fsum_zero((n - 1) as nat, f);
    }
}

/// Termwise sum: `sum (f + g) = sum f + sum g`.
pub proof fn lemma_fsum_add(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) == fadd(f(i), g(i)),
    ensures fsum(n, h) == fadd(fsum(n, f), fsum(n, g)),
    decreases n,
{
    lemma_one_canon();
    if n > 0 {
        let n1 = (n - 1) as nat;
        lemma_fsum_add(n1, f, g, h);
        lemma_fadd_swap4(fsum(n1, f), fsum(n1, g), f(n1 as int), g(n1 as int));
    }
}

/// Scaling: `sum (c f) = c sum f`.
pub proof fn lemma_fsum_scale(n: nat, c: int, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] g(i) == fmul(c, f(i)),
    ensures fsum(n, g) == fmul(c, fsum(n, f)),
    decreases n,
{
    lemma_fmul_zero(c);
    if n > 0 {
        let n1 = (n - 1) as nat;
        lemma_fsum_scale(n1, c, f, g);
        lemma_fmul_distr(c, fsum(n1, f), f(n1 as int));
    }
}

/// Negation: `sum (-f) = -(sum f)`.
pub proof fn lemma_fsum_neg(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] g(i) == fneg(f(i)),
    ensures fsum(n, g) == fneg(fsum(n, f)),
    decreases n,
{
    lemma_fneg_zero();
    if n > 0 {
        let n1 = (n - 1) as nat;
        lemma_fsum_neg(n1, f, g);
        lemma_fneg_add(fsum(n1, f), f(n1 as int));
    }
}

/// `sum_{i < a + b} f(i) = sum_{i < a} f(i) + sum_{i < b} f(a + i)`.
pub proof fn lemma_fsum_split(a: nat, b: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < b ==> #[trigger] g(i) == f(a + i),
    ensures fsum(a + b, f) == fadd(fsum(a, f), fsum(b, g)),
    decreases b,
{
    lemma_fsum_canon(a, f);
    if b == 0 {
        lemma_fadd_zero(fsum(a, f));
    } else {
        let b1 = (b - 1) as nat;
        lemma_fsum_split(a, b1, f, g);
        assert((a + b - 1) as nat == a + b1);
        assert(g(b1 as int) == f((a + b1) as int));
        lemma_fadd_assoc(fsum(a, f), fsum(b1, g), g(b1 as int));
    }
}

/// Peel the first term: `sum_{i < n + 1} f(i) = f(0) + sum_{i < n} f(i + 1)`.
pub proof fn lemma_fsum_first(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] g(i) == f(i + 1),
    ensures fsum(n + 1, f) == fadd(f(0), fsum(n, g)),
{
    lemma_one_canon();
    lemma_fsum_split(1, n, f, g);
    assert(fsum(1, f) == fadd(fsum(0, f), f(0)));
    lemma_mod_noops(f(0), fsum(n, g));
    assert(1 + n == n + 1);
}

/// Zero terms at the end do not change a sum.
pub proof fn lemma_fsum_tail_zero(n1: nat, n2: nat, f: spec_fn(int) -> int)
    requires n1 <= n2, forall|i: int| n1 <= i < n2 ==> #[trigger] f(i) == 0,
    ensures fsum(n2, f) == fsum(n1, f),
    decreases n2,
{
    if n2 > n1 {
        let m = (n2 - 1) as nat;
        lemma_fsum_tail_zero(n1, m, f);
        lemma_fsum_canon(m, f);
        lemma_fadd_zero(fsum(m, f));
    }
}

/// A sum with one nonzero term at `p`.
pub proof fn lemma_fsum_one(n: nat, f: spec_fn(int) -> int, p: int)
    requires 0 <= p < n, forall|i: int| 0 <= i < n && i != p ==> #[trigger] f(i) == 0,
    ensures fsum(n, f) == f(p) % Q(),
    decreases n,
{
    lemma_q_pos();
    let m = (n - 1) as nat;
    if p == m {
        lemma_fsum_zero(m, f);
    } else {
        lemma_fsum_one(m, f, p);
        lemma_mod_twice(f(p), Q());
    }
}

proof fn lemma_swap_core(n: nat, m: nat, f: spec_fn(int, int) -> int)
    ensures fsum(n, |i: int| fsum(m, |j: int| f(i, j))) == fsum(m, |j: int| fsum(n, |i: int| f(i, j))),
    decreases n,
{
    lemma_one_canon();
    if n == 0 {
        lemma_fsum_zero(m, |j: int| fsum(0, |i: int| f(i, j)));
    } else {
        let n1 = (n - 1) as nat;
        lemma_swap_core(n1, m, f);
        let c1 = |j: int| fsum(n1, |i: int| f(i, j));
        let c = |j: int| fsum(n, |i: int| f(i, j));
        let r = |j: int| f(n1 as int, j);
        lemma_fsum_add(m, c1, r, c);
    }
}

/// Swap two sums. `row(i)(j)` and `col(j)(i)` give the same term.
pub proof fn lemma_fsum_swap(
    n: nat,
    m: nat,
    row: spec_fn(int) -> spec_fn(int) -> int,
    col: spec_fn(int) -> spec_fn(int) -> int,
    g: spec_fn(int) -> int,
    h: spec_fn(int) -> int,
)
    requires
        forall|i: int, j: int| 0 <= i < n && 0 <= j < m ==> #[trigger] row(i)(j) == col(j)(i),
        forall|i: int| 0 <= i < n ==> #[trigger] g(i) == fsum(m, row(i)),
        forall|j: int| 0 <= j < m ==> #[trigger] h(j) == fsum(n, col(j)),
    ensures fsum(n, g) == fsum(m, h),
{
    let f = |i: int, j: int| row(i)(j);
    lemma_swap_core(n, m, f);
    let gg = |i: int| fsum(m, |j: int| f(i, j));
    let hh = |j: int| fsum(n, |i: int| f(i, j));
    assert forall|i: int| 0 <= i < n implies #[trigger] g(i) == gg(i) by {
        lemma_fsum_ext(m, row(i), |j: int| f(i, j));
    }
    lemma_fsum_ext(n, g, gg);
    assert forall|j: int| 0 <= j < m implies #[trigger] h(j) == hh(j) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] col(j)(i) == f(i, j) by {
            assert(row(i)(j) == col(j)(i));
        }
        lemma_fsum_ext(n, col(j), |i: int| f(i, j));
    }
    lemma_fsum_ext(m, h, hh);
}

/// Cut a sum of `nb d` terms into `nb` blocks of `d` terms.
pub proof fn lemma_fsum_block(
    nb: nat,
    d: nat,
    f: spec_fn(int) -> int,
    blk: spec_fn(int) -> spec_fn(int) -> int,
    g: spec_fn(int) -> int,
)
    requires
        forall|b: int, s: int| 0 <= b < nb && 0 <= s < d ==> #[trigger] blk(b)(s) == f(b * d + s),
        forall|b: int| 0 <= b < nb ==> #[trigger] g(b) == fsum(d, blk(b)),
    ensures fsum(nb * d, f) == fsum(nb, g),
    decreases nb,
{
    if nb == 0 {
        assert(nb * d == 0);
    } else {
        let b1 = (nb - 1) as nat;
        lemma_fsum_block(b1, d, f, blk, g);
        assert(b1 * d + d == nb * d) by (nonlinear_arith) requires b1 + 1 == nb;
        assert forall|s: int| 0 <= s < d implies #[trigger] blk(b1 as int)(s) == f((b1 * d) as nat + s) by {
            assert(blk(b1 as int)(s) == f(b1 * d + s));
        }
        lemma_fsum_split((b1 * d) as nat, d, f, blk(b1 as int));
        assert((b1 * d) as nat + d == nb * d);
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------
// Part 3. The extension field F_q[T]/(T^n - c0).
// ------------------------------------------------------------------

/// Term `i` of coefficient `k` of the product `a b`.
pub open spec fn pterm(a: Seq<int>, b: Seq<int>, k: int) -> spec_fn(int) -> int {
    |i: int| fmul(coef(a, i), coef(b, k - i))
}

/// Term `m` of coefficient `e` of `f mod (T^n - c0)`: `c0^m f[m n + e]`.
pub open spec fn rterm(f: Seq<int>, n: int, c0: int, e: int) -> spec_fn(int) -> int {
    |m: int| fmul(fpow(c0, m as nat), coef(f, m * n + e))
}

/// `f mod (T^n - c0)` as `n` coefficients. As `T^n = c0`, coefficient `e`
/// is `sum_m c0^m f[m n + e]`. The sum runs over `m < f.len()`; the terms
/// with `m n + e >= f.len()` are zero.
pub open spec fn preduce(f: Seq<int>, n: nat, c0: int) -> Seq<int> {
    Seq::new(n, |e: int| fsum(f.len(), rterm(f, n as int, c0, e)))
}

/// The product `a b` in `F_q[T]/(T^n - c0)`.
pub open spec fn emul(a: Seq<int>, b: Seq<int>, n: nat, c0: int) -> Seq<int> {
    preduce(pmul(a, b), n, c0)
}

/// `a(x T)`: coefficient `e` times `x^e`.
pub open spec fn psubst(a: Seq<int>, x: int) -> Seq<int> {
    Seq::new(a.len(), |e: int| fmul(a[e], fpow(x, e as nat)))
}

/// `P(T) = T^n - c0` as `n + 1` coefficients (for `n >= 1`).
pub open spec fn ppoly(n: nat, c0: int) -> Seq<int> {
    Seq::new(n + 1, |i: int| if i == 0 { fneg(c0) } else if i == n { 1 } else { 0 })
}

/// `a` and `b` are the same polynomial: equal coefficients at every degree.
/// Their lengths can differ.
pub open spec fn peq(a: Seq<int>, b: Seq<int>) -> bool {
    forall|i: int| #[trigger] coef(a, i) == coef(b, i)
}

/// `P(T) = T^n - c0` divides `f`: `f = q P` for a polynomial `q`.
pub open spec fn pdivides(f: Seq<int>, n: nat, c0: int) -> bool {
    exists|q: Seq<int>| cseq(q) && #[trigger] peq(f, pmul(q, ppoly(n, c0)))
}

/// The quotient that exact division by `P` computes: `q_e = f_{e + n}` for `e < n - 1`.
pub open spec fn dquot(f: Seq<int>, n: nat) -> Seq<int> {
    Seq::new((n - 1) as nat, |e: int| coef(f, e + n))
}

/// Check `e` of exact division: `f_e + c0 q_e`, with `q = dquot(f, n)`.
pub open spec fn dterm(f: Seq<int>, n: nat, c0: int, e: int) -> int {
    fadd(coef(f, e), fmul(c0, coef(dquot(f, n), e)))
}

/// The checks of exact division: `f_e + c0 q_e = 0` for all `e < n`.
pub open spec fn dcheck(f: Seq<int>, n: nat, c0: int) -> bool {
    forall|e: int| 0 <= e < n ==> #[trigger] dterm(f, n, c0, e) == 0
}

pub proof fn lemma_fmul4(a: int, b: int, c: int, d: int)
    ensures fmul(fmul(a, b), fmul(c, d)) == fmul(fmul(a, c), fmul(b, d)),
{
    lemma_q_pos();
    lemma_mul_mod_noop(a * b, c * d, Q());
    lemma_mul_mod_noop(a * c, b * d, Q());
    assert((a * b) * (c * d) == (a * c) * (b * d)) by (nonlinear_arith);
}

/// `a (b c) = c (a b)`.
pub proof fn lemma_fmul_rot(a: int, b: int, c: int)
    ensures fmul(a, fmul(b, c)) == fmul(c, fmul(a, b)),
{
    lemma_fmul_assoc(a, b, c);
    lemma_fmul_comm(fmul(a, b), c);
}

/// Coefficient `k` of `a b` is `sum_{i <= k} a_i b_{k - i}`.
pub proof fn lemma_pmul_coef(a: Seq<int>, b: Seq<int>, k: int)
    requires k >= 0,
    ensures coef(pmul(a, b), k) == fsum((k + 1) as nat, pterm(a, b, k)),
{
    lemma_one_canon();
    if a.len() == 0 || b.len() == 0 || k >= a.len() + b.len() - 1 {
        assert forall|i: int| 0 <= i < k + 1 implies #[trigger] pterm(a, b, k)(i) == 0 by {
            if i < a.len() && k - i < b.len() {
                assert(false);
            }
            lemma_fmul_zero(coef(a, i));
            lemma_fmul_zero(coef(b, k - i));
        }
        lemma_fsum_zero((k + 1) as nat, pterm(a, b, k));
    } else {
        lemma_fsum_ext((k + 1) as nat, pterm(a, b, k), |i: int| fmul(coef(a, i), coef(b, k - i)));
    }
}

/// Coefficient `k` of `a b` as a sum over `i < a.len()`.
pub proof fn lemma_pmul_coef_rows(a: Seq<int>, b: Seq<int>, k: int)
    requires k >= 0,
    ensures coef(pmul(a, b), k) == fsum(a.len(), pterm(a, b, k)),
{
    lemma_pmul_coef(a, b, k);
    let f = pterm(a, b, k);
    assert forall|i: int| i >= 0 && (i >= a.len() || i > k) implies #[trigger] f(i) == 0 by {
        lemma_fmul_zero(coef(a, i));
        lemma_fmul_zero(coef(b, k - i));
    }
    if a.len() <= k + 1 {
        lemma_fsum_tail_zero(a.len(), (k + 1) as nat, f);
    } else {
        lemma_fsum_tail_zero((k + 1) as nat, a.len(), f);
    }
}

pub proof fn lemma_psubst_coef(a: Seq<int>, x: int, i: int)
    requires i >= 0,
    ensures coef(psubst(a, x), i) == fmul(coef(a, i), fpow(x, i as nat)),
{
    lemma_fmul_zero(fpow(x, i as nat));
}

/// Substitution commutes with the product: `(a b)(x T) = a(x T) b(x T)`.
pub proof fn lemma_pmul_psubst(a: Seq<int>, b: Seq<int>, x: int)
    ensures pmul(psubst(a, x), psubst(b, x)) == psubst(pmul(a, b), x),
{
    let sa = psubst(a, x);
    let sb = psubst(b, x);
    let l = pmul(sa, sb);
    let r = psubst(pmul(a, b), x);
    assert(l.len() == r.len());
    assert forall|k: int| 0 <= k < l.len() implies #[trigger] l[k] == r[k] by {
        lemma_pmul_coef(sa, sb, k);
        lemma_pmul_coef(a, b, k);
        let xk = fpow(x, k as nat);
        assert forall|i: int| 0 <= i < k + 1 implies #[trigger] pterm(sa, sb, k)(i) == fmul(xk, pterm(a, b, k)(i)) by {
            lemma_psubst_coef(a, x, i);
            lemma_psubst_coef(b, x, k - i);
            lemma_fmul4(coef(a, i), fpow(x, i as nat), coef(b, k - i), fpow(x, (k - i) as nat));
            lemma_fpow_add(x, i as nat, (k - i) as nat);
            assert(i as nat + (k - i) as nat == k as nat);
            lemma_fmul_comm(fmul(coef(a, i), coef(b, k - i)), xk);
        }
        lemma_fsum_scale((k + 1) as nat, xk, pterm(a, b, k), pterm(sa, sb, k));
        lemma_fmul_comm(xk, fsum((k + 1) as nat, pterm(a, b, k)));
    }
    assert(l =~= r);
}

/// Substitution commutes with reduction mod `T^n - c0` when `x^n = 1`.
pub proof fn lemma_preduce_psubst(f: Seq<int>, n: nat, c0: int, x: int)
    requires n >= 1, fpow(x, n) == 1,
    ensures preduce(psubst(f, x), n, c0) == psubst(preduce(f, n, c0), x),
{
    let sf = psubst(f, x);
    let l = preduce(sf, n, c0);
    let r = psubst(preduce(f, n, c0), x);
    assert forall|e: int| 0 <= e < n implies #[trigger] l[e] == r[e] by {
        let xe = fpow(x, e as nat);
        assert forall|m: int| 0 <= m < f.len() implies #[trigger] rterm(sf, n as int, c0, e)(m)
            == fmul(xe, rterm(f, n as int, c0, e)(m)) by {
            assert(m * n >= 0) by (nonlinear_arith) requires m >= 0, n >= 0;
            let j = m * n + e;
            lemma_psubst_coef(f, x, j);
            lemma_fpow_add(x, (m * n) as nat, e as nat);
            assert((m * n) as nat + e as nat == j as nat);
            lemma_fpow_one_mul(x, n, m as nat);
            lemma_fpow_canon(x, e as nat);
            lemma_fmul_one(xe);
            lemma_fmul_rot(fpow(c0, m as nat), coef(f, j), xe);
        }
        lemma_fsum_scale(f.len(), xe, rterm(f, n as int, c0, e), rterm(sf, n as int, c0, e));
        lemma_fmul_comm(xe, fsum(f.len(), rterm(f, n as int, c0, e)));
    }
    assert(l =~= r);
}

/// Substitution `a(T) -> a(x T)` with `x^n = 1` is a ring homomorphism of
/// `F_q[T]/(T^n - c0)`. With `x = omega^j` this is `sigma^j(a b) = sigma^j(a) sigma^j(b)`.
pub proof fn lemma_emul_psubst(a: Seq<int>, b: Seq<int>, n: nat, c0: int, x: int)
    requires n >= 1, fpow(x, n) == 1,
    ensures emul(psubst(a, x), psubst(b, x), n, c0) == psubst(emul(a, b, n, c0), x),
{
    lemma_pmul_psubst(a, b, x);
    lemma_preduce_psubst(pmul(a, b), n, c0, x);
}

/// Coefficient `k` of `q P` is `q_{k - n} - c0 q_k`.
pub proof fn lemma_pmul_ppoly(q: Seq<int>, n: nat, c0: int, k: int)
    requires n >= 1, cseq(q),
    ensures coef(pmul(q, ppoly(n, c0)), k) == fsub(coef(q, k - n), fmul(c0, coef(q, k))),
{
    lemma_one_canon();
    lemma_fmul_zero(c0);
    let p = ppoly(n, c0);
    if k < 0 || q.len() == 0 {
        assert(fsub(0, 0) == 0);
    } else {
        lemma_pmul_coef(q, p, k);
        let qk = coef(q, k);
        let qkn = coef(q, k - n);
        lemma_coef_canon(q, k);
        lemma_coef_canon(q, k - n);
        let h1 = |i: int| if i == k { fmul(qk, fneg(c0)) } else { 0 };
        let h2 = |i: int| if i == k - n { qkn } else { 0 };
        lemma_canon_ops(qk, fneg(c0));
        assert forall|i: int| 0 <= i < k + 1 implies #[trigger] pterm(q, p, k)(i) == fadd(h1(i), h2(i)) by {
            if i == k {
                lemma_fadd_zero(fmul(qk, fneg(c0)));
            } else if i == k - n {
                lemma_fmul_one(qkn);
                lemma_fadd_zero(qkn);
            } else {
                lemma_fmul_zero(coef(q, i));
            }
        }
        lemma_fsum_add((k + 1) as nat, h1, h2, pterm(q, p, k));
        lemma_fsum_one((k + 1) as nat, h1, k);
        lemma_canon_mod(fmul(qk, fneg(c0)));
        if k - n >= 0 {
            lemma_fsum_one((k + 1) as nat, h2, k - n);
            lemma_canon_mod(qkn);
        } else {
            lemma_fsum_zero((k + 1) as nat, h2);
        }
        lemma_fsub_as_add(qkn, fmul(c0, qk));
        lemma_fmul_neg(qk, c0);
        lemma_fmul_comm(qk, c0);
        lemma_fadd_comm(qkn, fneg(fmul(c0, qk)));
    }
}

/// For canonical `a, b`: `a + b = 0 (mod q)` gives `a = -b (mod q)`.
pub proof fn lemma_add_zero_neg(a: int, b: int)
    requires canon(a), canon(b), fadd(a, b) == 0,
    ensures a == fneg(b),
{
    lemma_q_pos();
    if a + b < Q() {
        lemma_small_mod((a + b) as nat, Q() as nat);
        lemma_one_canon();
    } else {
        lemma_fundamental_div_mod_converse(a + b, Q(), 1, a + b - Q());
        lemma_fundamental_div_mod_converse(-b, Q(), -1, Q() - b);
    }
}

/// The checks of exact division give `f = dquot(f) P`.
pub proof fn lemma_div_sound(f: Seq<int>, n: nat, c0: int)
    requires n >= 1, f.len() + 1 <= 2 * n, cseq(f), canon(c0), dcheck(f, n, c0),
    ensures peq(f, pmul(dquot(f, n), ppoly(n, c0))),
{
    let dq = dquot(f, n);
    lemma_one_canon();
    assert(cseq(dq)) by {
        assert forall|e: int| 0 <= e < dq.len() implies canon(#[trigger] dq[e]) by {
            lemma_coef_canon(f, e + n);
        }
    }
    assert forall|k: int| #[trigger] coef(f, k) == coef(pmul(dq, ppoly(n, c0)), k) by {
        lemma_pmul_ppoly(dq, n, c0, k);
        lemma_fmul_zero(c0);
        if k < 0 {
            assert(fsub(0, 0) == 0);
        } else if k < n {
            let y = fmul(c0, coef(dq, k));
            lemma_canon_ops(c0, coef(dq, k));
            assert(dterm(f, n, c0, k) == 0);
            assert(fadd(coef(f, k), y) == 0);
            lemma_coef_canon(f, k);
            lemma_add_zero_neg(coef(f, k), y);
            assert(fsub(0, y) == fneg(y));
        } else {
            lemma_coef_canon(dq, k - n);
            lemma_canon_mod(coef(dq, k - n));
        }
    }
}

/// Under `f = q P` with `deg f < 2n - 1`, the coefficients `q_j` with `j >= n - 1` are zero.
proof fn lemma_div_top_zero(f: Seq<int>, n: nat, c0: int, q: Seq<int>, j: int)
    requires n >= 1, f.len() + 1 <= 2 * n, cseq(q), canon(c0), peq(f, pmul(q, ppoly(n, c0))), j >= n - 1,
    ensures coef(q, j) == 0,
    decreases q.len() - j,
{
    if j < q.len() {
        if j + n < q.len() {
            lemma_div_top_zero(f, n, c0, q, j + n);
        }
        assert(coef(f, j + n) == coef(pmul(q, ppoly(n, c0)), j + n));
        lemma_pmul_ppoly(q, n, c0, j + n);
        lemma_fmul_zero(c0);
        lemma_coef_canon(q, j);
        lemma_canon_mod(coef(q, j));
    }
}

/// If `f = q P` for some `q`, the checks of exact division pass.
pub proof fn lemma_div_complete(f: Seq<int>, n: nat, c0: int, q: Seq<int>)
    requires n >= 1, f.len() + 1 <= 2 * n, cseq(f), canon(c0), cseq(q), peq(f, pmul(q, ppoly(n, c0))),
    ensures dcheck(f, n, c0),
{
    lemma_one_canon();
    lemma_fmul_zero(c0);
    assert forall|j: int| j >= n - 1 implies #[trigger] coef(q, j) == 0 by {
        lemma_div_top_zero(f, n, c0, q, j);
    }
    let dq = dquot(f, n);
    assert forall|e: int| 0 <= e < n implies #[trigger] dterm(f, n, c0, e) == 0 by {
        if e < n - 1 {
            assert(coef(f, e + n) == coef(pmul(q, ppoly(n, c0)), e + n));
            lemma_pmul_ppoly(q, n, c0, e + n);
            assert(coef(q, e + n) == 0);
            lemma_coef_canon(q, e);
            lemma_canon_mod(coef(q, e));
            assert(coef(dq, e) == coef(q, e));
        } else {
            assert(coef(q, e) == 0);
        }
        assert(coef(f, e) == coef(pmul(q, ppoly(n, c0)), e));
        lemma_pmul_ppoly(q, n, c0, e);
        let y = fmul(c0, coef(q, e));
        lemma_mod_noops(-y, y);
    }
}

/// The checks of exact division pass exactly when `P` divides `f`.
pub proof fn lemma_div_iff(f: Seq<int>, n: nat, c0: int)
    requires n >= 1, f.len() + 1 <= 2 * n, cseq(f), canon(c0),
    ensures
        dcheck(f, n, c0) ==> pdivides(f, n, c0),
        !dcheck(f, n, c0) ==> !pdivides(f, n, c0),
{
    if dcheck(f, n, c0) {
        lemma_div_sound(f, n, c0);
        let dq = dquot(f, n);
        assert(cseq(dq)) by {
            assert forall|e: int| 0 <= e < dq.len() implies canon(#[trigger] dq[e]) by {
                lemma_coef_canon(f, e + n);
            }
        }
        assert(cseq(dq) && peq(f, pmul(dq, ppoly(n, c0))));
    }
    if pdivides(f, n, c0) {
        let q = choose|q: Seq<int>| cseq(q) && #[trigger] peq(f, pmul(q, ppoly(n, c0)));
        lemma_div_complete(f, n, c0, q);
    }
}

/// A failed check of exact division shows that `P` does not divide `f`.
pub proof fn lemma_div_none(f: Seq<int>, n: nat, c0: int, e: int)
    requires n >= 1, f.len() + 1 <= 2 * n, cseq(f), canon(c0), 0 <= e < n, dterm(f, n, c0, e) != 0,
    ensures !pdivides(f, n, c0),
{
    lemma_div_iff(f, n, c0);
}

/// `p(x) = p_0 + x (p_1 + p_2 x + ...)`: one step of Horner's rule.
pub proof fn lemma_peval_cons(p: Seq<int>, x: int)
    requires p.len() >= 1, cseq(p),
    ensures peval(p, x) == fadd(fmul(peval(p.subrange(1, p.len() as int), x), x), p[0]),
{
    let t = p.subrange(1, p.len() as int);
    let n = t.len();
    let f = |i: int| fmul(p[i], fpow(x, i as nat));
    let g = |i: int| fmul(p[i + 1], fpow(x, (i + 1) as nat));
    let ft = |i: int| fmul(t[i], fpow(x, i as nat));
    lemma_fsum_first(n, f, g);
    assert forall|i: int| 0 <= i < n implies #[trigger] g(i) == fmul(x, ft(i)) by {
        lemma_fpow_succ(x, i as nat);
        assert(fpow(x, (i + 1) as nat) == fmul(x, fpow(x, i as nat)));
        lemma_fmul_assoc(t[i], x, fpow(x, i as nat));
        lemma_fmul_assoc(x, t[i], fpow(x, i as nat));
        lemma_fmul_comm(x, t[i]);
    }
    lemma_fsum_scale(n, x, ft, g);
    lemma_one_canon();
    lemma_fmul_one(p[0]);
    assert(n + 1 == p.len());
    lemma_fmul_comm(x, peval(t, x));
    lemma_fadd_comm(p[0], fmul(peval(t, x), x));
}

} // verus!

verus! {

// ------------------------------------------------------------------
// Part 4. The ring R_q = F_q[Y]/(Y^d + 1) and the forms of a matrix
// (Definition 5.1).
// ------------------------------------------------------------------

/// Coefficient `s` of `a Y^t` in `R_q`, for `0 <= s, t < d`. As `Y^d = -1`,
/// it is `a_{s - t}` if `t <= s` and `-a_{s - t + d}` if `s < t`.
pub open spec fn nshift(a: Seq<int>, t: int, s: int, d: int) -> int {
    if t <= s { coef(a, s - t) } else { fneg(coef(a, s - t + d)) }
}

/// `a Y^t` in `R_q`, as `d` coefficients.
pub open spec fn nshiftp(a: Seq<int>, t: int, d: nat) -> Seq<int> {
    Seq::new(d, |s: int| nshift(a, t, s, d as int))
}

/// Term `t` of coefficient `s` of the negacyclic product `a b`: `b_t (a Y^t)_s`.
pub open spec fn nterm(a: Seq<int>, b: Seq<int>, d: int, s: int) -> spec_fn(int) -> int {
    |t: int| fmul(coef(b, t), nshift(a, t, s, d))
}

/// The negacyclic product `a b = sum_{t < d} b_t (a Y^t)` in `R_q`, as `d` coefficients.
pub open spec fn nmul(a: Seq<int>, b: Seq<int>, d: nat) -> Seq<int> {
    Seq::new(d, |s: int| fsum(d, nterm(a, b, d as int, s)))
}

/// Entry `M_{r + 1, j}` of a matrix with rows `1..k` and columns `0..ell`.
/// The entries are stored row by row: entry `(r + 1, j)` is at `r (ell + 1) + j`.
pub open spec fn ment(m: Seq<Seq<int>>, ell: nat, r: int, j: int) -> Seq<int> {
    m[r * (ell + 1) + j]
}

/// The matrix has `k (ell + 1)` entries, each with `d` canonical coefficients.
pub open spec fn mshape(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat) -> bool {
    &&& m.len() == k * (ell + 1)
    &&& forall|i: int| 0 <= i < m.len() ==> (#[trigger] m[i]).len() == d && cseq(m[i])
}

/// Variable `j d + t + 1` of `w`: coefficient `t` of `w_hat_{j + 1}`.
/// It is 0 beyond the end of `w` (`w_c = 0` for `c > N`).
pub open spec fn vc(w: Seq<int>, j: int, t: int, d: nat) -> int {
    coef(w, j * d + t + 1)
}

/// `w_hat_{j + 1} = sum_{t < d} w_{j d + t + 1} Y^t` (Definition 5.1).
pub open spec fn what(w: Seq<int>, j: int, d: nat) -> Seq<int> {
    Seq::new(d, |t: int| vc(w, j, t, d))
}

/// Term `j` of row `r`: coefficient `s` of `M_{r + 1, j + 1} w_hat_{j + 1}`.
pub open spec fn zcol(m: Seq<Seq<int>>, ell: nat, d: nat, w: Seq<int>, r: int, s: int) -> spec_fn(int) -> int {
    |j: int| nmul(ment(m, ell, r, j + 1), what(w, j, d), d)[s]
}

/// The form `phi_{(r + 1) d + s}(w)`: coefficient `s` of
/// `M_{r + 1, 0} w_0 + sum_{j in [ell]} M_{r + 1, j} w_hat_j`.
pub open spec fn zrow(m: Seq<Seq<int>>, ell: nat, d: nat, w: Seq<int>, r: int, s: int) -> int {
    fadd(fmul(coef(ment(m, ell, r, 0), s), coef(w, 0)), fsum(ell, zcol(m, ell, d, w, r, s)))
}

/// `z(w) = sum_{e < n} phi_e(w) T^e` with `n = (k + 1) d` (Definition 5.1):
/// `phi_0(w) = w_0`, `phi_e = 0` for `0 < e < d`, and block `r + 1` is row `r`.
pub open spec fn zforms(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, w: Seq<int>) -> Seq<int> {
    Seq::new((k + 1) * d, |e: int|
        if e < d {
            if e == 0 { coef(w, 0) } else { 0 }
        } else {
            zrow(m, ell, d, w, e / (d as int) - 1, e % (d as int))
        })
}

/// A Boolean vector as field values 0 and 1.
pub open spec fn bvals(w: Seq<bool>) -> Seq<int> {
    Seq::new(w.len(), |i: int| if w[i] { 1int } else { 0int })
}

/// `x^{(r + 1) d}`.
pub open spec fn xblk(x: int, d: nat, r: int) -> int {
    fpow(x, ((r + 1) * d) as nat)
}

pub open spec fn zs0term(m: Seq<Seq<int>>, ell: nat, d: nat, x: int) -> spec_fn(int) -> int {
    |r: int| fmul(xblk(x, d, r), peval(ment(m, ell, r, 0), x))
}

/// Coordinate 0 of `z[x]`: `1 + sum_r x^{(r + 1) d} M_{r + 1, 0}(x)`.
pub open spec fn zs0(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, x: int) -> int {
    fadd(1, fsum(k, zs0term(m, ell, d, x)))
}

pub open spec fn zscterm(m: Seq<Seq<int>>, ell: nat, d: nat, x: int, j: int, t: int) -> spec_fn(int) -> int {
    |r: int| fmul(xblk(x, d, r), peval(nshiftp(ment(m, ell, r, j + 1), t, d), x))
}

/// Coordinate `j d + t + 1` of `z[x]`: `sum_r x^{(r + 1) d} (M_{r + 1, j + 1} Y^t)(x)`.
pub open spec fn zsc(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, x: int, j: int, t: int) -> int {
    fsum(k, zscterm(m, ell, d, x, j, t))
}

/// `z[x] = sum_{e < n} x^e phi_e` as `N + 1` coefficients. Coordinate `c` is
/// the coefficient of `w_c` in `sum_e x^e phi_e(w)`.
pub open spec fn zsubst(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, x: int, nv: nat) -> Seq<int> {
    Seq::new(nv + 1, |c: int|
        if c == 0 { zs0(m, k, ell, d, x) } else { zsc(m, k, ell, d, x, (c - 1) / (d as int), (c - 1) % (d as int)) })
}

/// The inner product `<a, b> = sum_{i < a.len()} a_i b_i`.
pub open spec fn dot(a: Seq<int>, b: Seq<int>) -> int {
    fsum(a.len(), |i: int| fmul(a[i], coef(b, i)))
}

/// Term `s` of `a(x)`.
pub open spec fn pxterm(a: Seq<int>, x: int) -> spec_fn(int) -> int {
    |s: int| fmul(coef(a, s), fpow(x, s as nat))
}

/// Term `s` of `T(t) = sum_{s < t} a_{s + d - t} x^s`.
pub open spec fn tterm(a: Seq<int>, d: int, t: int, x: int) -> spec_fn(int) -> int {
    |s: int| fmul(coef(a, s + d - t), fpow(x, s as nat))
}

pub proof fn lemma_bvals_canon(w: Seq<bool>)
    ensures cseq(bvals(w)),
{
    lemma_one_canon();
}

pub proof fn lemma_fmul_swap(a: int, b: int, c: int)
    ensures fmul(a, fmul(b, c)) == fmul(b, fmul(a, c)), fmul(fmul(a, b), c) == fmul(b, fmul(a, c)),
{
    lemma_fmul_assoc(a, b, c);
    lemma_fmul_assoc(b, a, c);
    lemma_fmul_comm(a, b);
}

/// Entry `(r + 1, j)` is in range, with `d` canonical coefficients.
pub proof fn lemma_ment(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, r: int, j: int)
    requires mshape(m, k, ell, d), 0 <= r < k, 0 <= j <= ell,
    ensures
        0 <= r * (ell + 1) + j < m.len(),
        ment(m, ell, r, j).len() == d,
        cseq(ment(m, ell, r, j)),
{
    assert(0 <= r * (ell + 1) + j < k * (ell + 1)) by (nonlinear_arith)
        requires 0 <= r < k, 0 <= j <= ell;
}

/// `a(x)` as the sum of `pxterm`.
pub proof fn lemma_peval_px(a: Seq<int>, x: int)
    ensures peval(a, x) == fsum(a.len(), pxterm(a, x)),
{
    lemma_fsum_ext(a.len(), |i: int| fmul(a[i], fpow(x, i as nat)), pxterm(a, x));
}

/// The prefix-sum formula for `(a Y^t)(x)`:
/// `(a Y^t)(x) = x^t S(d - t) - T(t)` with `S(u) = sum_{s < u} a_s x^s`.
pub proof fn lemma_shift_eval(a: Seq<int>, d: nat, t: int, x: int)
    requires a.len() == d, 0 <= t <= d,
    ensures peval(nshiftp(a, t, d), x)
        == fsub(fmul(fpow(x, t as nat), fsum((d - t) as nat, pxterm(a, x))), fsum(t as nat, tterm(a, d as int, t, x))),
{
    let p = nshiftp(a, t, d);
    let f = |s: int| fmul(p[s], fpow(x, s as nat));
    let g = |i: int| f(t + i);
    lemma_fsum_split(t as nat, (d - t) as nat, f, g);
    assert(t as nat + (d - t) as nat == d);
    let xt = fpow(x, t as nat);
    assert forall|i: int| 0 <= i < d - t implies #[trigger] g(i) == fmul(xt, pxterm(a, x)(i)) by {
        lemma_fpow_add(x, t as nat, i as nat);
        assert(t as nat + i as nat == (t + i) as nat);
        lemma_fmul_swap(coef(a, i), xt, fpow(x, i as nat));
    }
    lemma_fsum_scale((d - t) as nat, xt, pxterm(a, x), g);
    assert forall|s: int| 0 <= s < t implies #[trigger] f(s) == fneg(tterm(a, d as int, t, x)(s)) by {
        assert(s - t + d == s + d - t);
        lemma_fmul_neg(coef(a, s + d - t), fpow(x, s as nat));
    }
    lemma_fsum_neg(t as nat, tterm(a, d as int, t, x), f);
    lemma_fneg_add_sub(fmul(xt, fsum((d - t) as nat, pxterm(a, x))), fsum(t as nat, tterm(a, d as int, t, x)));
}

/// `T(t + 1) = a_{d - 1 - t} + x T(t)`.
pub proof fn lemma_tterm_step(a: Seq<int>, d: nat, t: int, x: int)
    requires 0 <= t < d, cseq(a),
    ensures fsum((t + 1) as nat, tterm(a, d as int, t + 1, x))
        == fadd(coef(a, d - 1 - t), fmul(x, fsum(t as nat, tterm(a, d as int, t, x)))),
{
    let f = tterm(a, d as int, t + 1, x);
    let g = |i: int| f(i + 1);
    lemma_fsum_first(t as nat, f, g);
    assert((t + 1) as nat == t as nat + 1);
    assert forall|i: int| 0 <= i < t implies #[trigger] g(i) == fmul(x, tterm(a, d as int, t, x)(i)) by {
        assert(i + 1 + d - (t + 1) == i + d - t);
        lemma_fpow_succ(x, i as nat);
        assert((i + 1) as nat == i as nat + 1);
        lemma_fmul_swap(coef(a, i + d - t), x, fpow(x, i as nat));
    }
    lemma_fsum_scale(t as nat, x, tterm(a, d as int, t, x), g);
    lemma_one_canon();
    lemma_coef_canon(a, d - 1 - t);
    lemma_fmul_one(coef(a, d - 1 - t));
    assert(0 + d - (t + 1) == d - 1 - t);
}

/// Index `(r + 1) d + s` of `z(w)` is `zrow(r, s)`.
pub proof fn lemma_zforms_idx(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, w: Seq<int>, r: int, s: int)
    requires d >= 1, 0 <= r < k, 0 <= s < d,
    ensures
        d <= (r + 1) * d + s < (k + 1) * d,
        zforms(m, k, ell, d, w)[(r + 1) * d + s] == zrow(m, ell, d, w, r, s),
{
    let e = (r + 1) * d + s;
    assert(d <= e < (k + 1) * d) by (nonlinear_arith) requires e == (r + 1) * d + s, 0 <= r < k, 0 <= s < d, d >= 1;
    lemma_fundamental_div_mod_converse(e, d as int, r + 1, s);
}

pub open spec fn prterm(m: Seq<Seq<int>>, ell: nat, d: nat, v: Seq<int>, x: int, r: int) -> spec_fn(int) -> int {
    |s: int| fmul(zrow(m, ell, d, v, r, s), fpow(x, s as nat))
}

pub open spec fn raterm(m: Seq<Seq<int>>, ell: nat, d: nat, v: Seq<int>, x: int) -> spec_fn(int) -> int {
    |r: int| fmul(xblk(x, d, r), fsum(d, prterm(m, ell, d, v, x, r)))
}

/// Step A: `z(v)(x) = v_0 + sum_r x^{(r + 1) d} sum_s zrow(r, s) x^s`.
proof fn lemma_dot_a(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, v: Seq<int>, x: int)
    requires d >= 1, cseq(v),
    ensures peval(zforms(m, k, ell, d, v), x) == fadd(coef(v, 0), fsum(k, raterm(m, ell, d, v, x))),
{
    let z = zforms(m, k, ell, d, v);
    assert(d <= (k + 1) * d) by (nonlinear_arith) requires d >= 1;
    let f = |e: int| fmul(z[e], fpow(x, e as nat));
    let blk = |b: int| |s: int| f(b * d + s);
    let g = |b: int| fsum(d, blk(b));
    lemma_fsum_block(k + 1, d, f, blk, g);
    let g1 = |r: int| g(r + 1);
    lemma_fsum_first(k, g, g1);
    lemma_one_canon();
    assert forall|s: int| 0 <= s < d && s != 0 implies #[trigger] blk(0)(s) == 0 by {
        assert(0 * d + s == s);
        lemma_fmul_zero(fpow(x, s as nat));
    }
    assert(blk(0)(0) == f(0));
    lemma_fsum_one(d, blk(0), 0);
    lemma_coef_canon(v, 0);
    lemma_fmul_one(coef(v, 0));
    lemma_canon_mod(coef(v, 0));
    assert forall|r: int| 0 <= r < k implies #[trigger] g1(r) == raterm(m, ell, d, v, x)(r) by {
        let xr = xblk(x, d, r);
        assert forall|s: int| 0 <= s < d implies #[trigger] blk(r + 1)(s) == fmul(xr, prterm(m, ell, d, v, x, r)(s)) by {
            lemma_zforms_idx(m, k, ell, d, v, r, s);
            assert((r + 1) * d >= 0) by (nonlinear_arith) requires r >= 0, d >= 0;
            lemma_fpow_add(x, ((r + 1) * d) as nat, s as nat);
            assert(((r + 1) * d) as nat + s as nat == ((r + 1) * d + s) as nat);
            lemma_fmul_swap(zrow(m, ell, d, v, r, s), xr, fpow(x, s as nat));
        }
        lemma_fsum_scale(d, xr, prterm(m, ell, d, v, x, r), blk(r + 1));
    }
    lemma_fsum_ext(k, g1, raterm(m, ell, d, v, x));
    assert(z.len() == (k + 1) * d);
}

/// `(M_{r + 1, j + 1} Y^t)(x)`.
pub open spec fn gsh(m: Seq<Seq<int>>, ell: nat, d: nat, x: int, r: int, j: int, t: int) -> int {
    peval(nshiftp(ment(m, ell, r, j + 1), t, d), x)
}

pub open spec fn wterm(m: Seq<Seq<int>>, ell: nat, d: nat, v: Seq<int>, x: int, r: int, j: int) -> spec_fn(int) -> int {
    |t: int| fmul(vc(v, j, t, d), gsh(m, ell, d, x, r, j, t))
}

pub open spec fn wrow(m: Seq<Seq<int>>, ell: nat, d: nat, v: Seq<int>, x: int, r: int) -> spec_fn(int) -> int {
    |j: int| fsum(d, wterm(m, ell, d, v, x, r, j))
}

/// Step B3: `sum_s x^s (M w_hat)_s = sum_t w_hat_t (M Y^t)(x)` for one column.
proof fn lemma_dot_b3(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, v: Seq<int>, x: int, r: int, j: int)
    requires mshape(m, k, ell, d), d >= 1, 0 <= r < k, 0 <= j < ell,
    ensures fsum(d, |s: int| fmul(fpow(x, s as nat), zcol(m, ell, d, v, r, s)(j))) == fsum(d, wterm(m, ell, d, v, x, r, j)),
{
    let a = ment(m, ell, r, j + 1);
    let w = what(v, j, d);
    let row = |s: int| |t: int| fmul(fpow(x, s as nat), nterm(a, w, d as int, s)(t));
    let col = |t: int| |s: int| fmul(fpow(x, s as nat), nterm(a, w, d as int, s)(t));
    let gs = |s: int| fmul(fpow(x, s as nat), zcol(m, ell, d, v, r, s)(j));
    assert forall|s: int| 0 <= s < d implies #[trigger] gs(s) == fsum(d, row(s)) by {
        lemma_fsum_scale(d, fpow(x, s as nat), nterm(a, w, d as int, s), row(s));
    }
    let h = |t: int| fsum(d, col(t));
    lemma_fsum_swap(d, d, row, col, gs, h);
    assert forall|t: int| 0 <= t < d implies #[trigger] h(t) == wterm(m, ell, d, v, x, r, j)(t) by {
        let p = nshiftp(a, t, d);
        let ft = |s: int| fmul(p[s], fpow(x, s as nat));
        assert forall|s: int| 0 <= s < d implies #[trigger] col(t)(s) == fmul(coef(w, t), ft(s)) by {
            lemma_fmul_swap(fpow(x, s as nat), coef(w, t), nshift(a, t, s, d as int));
            lemma_fmul_comm(fpow(x, s as nat), nshift(a, t, s, d as int));
        }
        lemma_fsum_scale(d, coef(w, t), ft, col(t));
    }
    lemma_fsum_ext(d, h, wterm(m, ell, d, v, x, r, j));
}

/// Step B: `sum_s zrow(r, s) x^s = v_0 M_{r + 1, 0}(x) + sum_j sum_t v_{j d + t + 1} (M_{r + 1, j + 1} Y^t)(x)`.
proof fn lemma_dot_b(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, v: Seq<int>, x: int, r: int)
    requires mshape(m, k, ell, d), d >= 1, 0 <= r < k,
    ensures fsum(d, prterm(m, ell, d, v, x, r))
        == fadd(fmul(coef(v, 0), peval(ment(m, ell, r, 0), x)), fsum(ell, wrow(m, ell, d, v, x, r))),
{
    let v0 = coef(v, 0);
    let m0 = ment(m, ell, r, 0);
    lemma_ment(m, k, ell, d, r, 0);
    let fa = |s: int| fmul(v0, pxterm(m0, x)(s));
    let fc = |s: int| fmul(fsum(ell, zcol(m, ell, d, v, r, s)), fpow(x, s as nat));
    assert forall|s: int| 0 <= s < d implies #[trigger] prterm(m, ell, d, v, x, r)(s) == fadd(fa(s), fc(s)) by {
        lemma_fmul_distr(fpow(x, s as nat), fmul(coef(m0, s), v0), fsum(ell, zcol(m, ell, d, v, r, s)));
        lemma_fmul_swap(coef(m0, s), v0, fpow(x, s as nat));
    }
    lemma_fsum_add(d, fa, fc, prterm(m, ell, d, v, x, r));
    lemma_fsum_scale(d, v0, pxterm(m0, x), fa);
    lemma_peval_px(m0, x);
    let row = |s: int| |j: int| fmul(fpow(x, s as nat), zcol(m, ell, d, v, r, s)(j));
    let col = |j: int| |s: int| fmul(fpow(x, s as nat), zcol(m, ell, d, v, r, s)(j));
    assert forall|s: int| 0 <= s < d implies #[trigger] fc(s) == fsum(ell, row(s)) by {
        lemma_fsum_scale(ell, fpow(x, s as nat), zcol(m, ell, d, v, r, s), row(s));
        lemma_fmul_comm(fsum(ell, zcol(m, ell, d, v, r, s)), fpow(x, s as nat));
    }
    let h = |j: int| fsum(d, col(j));
    lemma_fsum_swap(d, ell, row, col, fc, h);
    assert forall|j: int| 0 <= j < ell implies #[trigger] h(j) == wrow(m, ell, d, v, x, r)(j) by {
        lemma_dot_b3(m, k, ell, d, v, x, r, j);
        lemma_fsum_ext(d, col(j), |s: int| fmul(fpow(x, s as nat), zcol(m, ell, d, v, r, s)(j)));
    }
    lemma_fsum_ext(ell, h, wrow(m, ell, d, v, x, r));
}

/// `x^{(r + 1) d} v_{j d + t + 1} (M_{r + 1, j + 1} Y^t)(x)`.
pub open spec fn bterm(m: Seq<Seq<int>>, ell: nat, d: nat, v: Seq<int>, x: int, r: int, j: int, t: int) -> int {
    fmul(xblk(x, d, r), wterm(m, ell, d, v, x, r, j)(t))
}

/// The terms of `sum_j sum_t v_{j d + t + 1} z[x]_{j d + t + 1}`.
pub open spec fn rcterm(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, v: Seq<int>, x: int, j: int) -> spec_fn(int) -> int {
    |t: int| fmul(vc(v, j, t, d), zsc(m, k, ell, d, x, j, t))
}

pub open spec fn rcrow(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, v: Seq<int>, x: int) -> spec_fn(int) -> int {
    |j: int| fsum(d, rcterm(m, k, ell, d, v, x, j))
}

/// Step C: regroup the sum over rows into a sum over the variables.
proof fn lemma_dot_c(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, v: Seq<int>, x: int)
    requires mshape(m, k, ell, d), d >= 1,
    ensures fsum(k, raterm(m, ell, d, v, x))
        == fadd(fmul(coef(v, 0), fsum(k, zs0term(m, ell, d, x))), fsum(ell, rcrow(m, k, ell, d, v, x))),
{
    let v0 = coef(v, 0);
    let t1 = |r: int| fmul(v0, zs0term(m, ell, d, x)(r));
    let t2 = |r: int| fmul(xblk(x, d, r), fsum(ell, wrow(m, ell, d, v, x, r)));
    assert forall|r: int| 0 <= r < k implies #[trigger] raterm(m, ell, d, v, x)(r) == fadd(t1(r), t2(r)) by {
        lemma_dot_b(m, k, ell, d, v, x, r);
        let p0 = peval(ment(m, ell, r, 0), x);
        lemma_fmul_distr(xblk(x, d, r), fmul(v0, p0), fsum(ell, wrow(m, ell, d, v, x, r)));
        lemma_fmul_swap(xblk(x, d, r), v0, p0);
    }
    lemma_fsum_add(k, t1, t2, raterm(m, ell, d, v, x));
    lemma_fsum_scale(k, v0, zs0term(m, ell, d, x), t1);
    // c1: t2(r) = sum_j sum_t bterm(r, j, t).
    let bj = |r: int| |j: int| fsum(d, |t: int| bterm(m, ell, d, v, x, r, j, t));
    let bjc = |j: int| |r: int| fsum(d, |t: int| bterm(m, ell, d, v, x, r, j, t));
    assert forall|r: int| 0 <= r < k implies #[trigger] t2(r) == fsum(ell, bj(r)) by {
        let xr = xblk(x, d, r);
        assert forall|j: int| 0 <= j < ell implies #[trigger] bj(r)(j) == fmul(xr, wrow(m, ell, d, v, x, r)(j)) by {
            lemma_fsum_scale(d, xr, wterm(m, ell, d, v, x, r, j), |t: int| bterm(m, ell, d, v, x, r, j, t));
        }
        lemma_fsum_scale(ell, xr, wrow(m, ell, d, v, x, r), bj(r));
    }
    // c2: swap r and j.
    let hj = |j: int| fsum(k, bjc(j));
    lemma_fsum_swap(k, ell, bj, bjc, t2, hj);
    // c3, c4: per j, swap r and t, then factor v_{j d + t + 1}.
    assert forall|j: int| 0 <= j < ell implies #[trigger] hj(j) == rcrow(m, k, ell, d, v, x)(j) by {
        let row = |r: int| |t: int| bterm(m, ell, d, v, x, r, j, t);
        let col = |t: int| |r: int| bterm(m, ell, d, v, x, r, j, t);
        let ht = |t: int| fsum(k, col(t));
        assert forall|r: int| 0 <= r < k implies #[trigger] bjc(j)(r) == fsum(d, row(r)) by {
            lemma_fsum_ext(d, |t: int| bterm(m, ell, d, v, x, r, j, t), row(r));
        }
        lemma_fsum_swap(k, d, row, col, bjc(j), ht);
        assert forall|t: int| 0 <= t < d implies #[trigger] ht(t) == rcterm(m, k, ell, d, v, x, j)(t) by {
            assert forall|r: int| 0 <= r < k implies #[trigger] col(t)(r)
                == fmul(vc(v, j, t, d), zscterm(m, ell, d, x, j, t)(r)) by {
                lemma_fmul_swap(xblk(x, d, r), vc(v, j, t, d), gsh(m, ell, d, x, r, j, t));
            }
            lemma_fsum_scale(k, vc(v, j, t, d), zscterm(m, ell, d, x, j, t), col(t));
        }
        lemma_fsum_ext(d, ht, rcterm(m, k, ell, d, v, x, j));
    }
    lemma_fsum_ext(ell, hj, rcrow(m, k, ell, d, v, x));
}

pub open spec fn lcterm(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, v: Seq<int>, x: int, j: int) -> spec_fn(int) -> int {
    |t: int| fmul(zsc(m, k, ell, d, x, j, t), vc(v, j, t, d))
}

/// Step D: `<z[x], v> = z[x]_0 v_0 + sum_j sum_t z[x]_{j d + t + 1} v_{j d + t + 1}`.
proof fn lemma_dot_d(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, x: int, nv: nat, v: Seq<int>)
    requires d >= 1, nv <= ell * d, v.len() == nv + 1,
    ensures dot(zsubst(m, k, ell, d, x, nv), v)
        == fadd(fmul(zs0(m, k, ell, d, x), coef(v, 0)), fsum(ell, |j: int| fsum(d, lcterm(m, k, ell, d, v, x, j)))),
{
    let zx = zsubst(m, k, ell, d, x, nv);
    let f = |c: int| fmul(zx[c], coef(v, c));
    let hh = |c: int| fmul(zsc(m, k, ell, d, x, c / (d as int), c % (d as int)), coef(v, c + 1));
    lemma_fsum_first(nv, f, hh);
    assert forall|c: int| nv <= c < ell * d implies #[trigger] hh(c) == 0 by {
        lemma_fmul_zero(zsc(m, k, ell, d, x, c / (d as int), c % (d as int)));
    }
    lemma_fsum_tail_zero(nv, ell * d, hh);
    let blk = |j: int| |t: int| hh(j * d + t);
    let g = |j: int| fsum(d, lcterm(m, k, ell, d, v, x, j));
    assert forall|j: int| 0 <= j < ell implies #[trigger] g(j) == fsum(d, blk(j)) by {
        assert forall|t: int| 0 <= t < d implies #[trigger] blk(j)(t) == lcterm(m, k, ell, d, v, x, j)(t) by {
            lemma_fundamental_div_mod_converse(j * d + t, d as int, j, t);
        }
        lemma_fsum_ext(d, blk(j), lcterm(m, k, ell, d, v, x, j));
    }
    lemma_fsum_block(ell, d, hh, blk, g);
}

/// The vector `z[x]` gives `z(v)(x)` as an inner product:
/// `<z[x], v> = z(v)(x)` for every `v` in `F_q^{N + 1}`.
pub proof fn lemma_zsubst_dot(m: Seq<Seq<int>>, k: nat, ell: nat, d: nat, x: int, nv: nat, v: Seq<int>)
    requires mshape(m, k, ell, d), d >= 1, nv <= ell * d, v.len() == nv + 1, cseq(v),
    ensures dot(zsubst(m, k, ell, d, x, nv), v) == peval(zforms(m, k, ell, d, v), x),
{
    lemma_dot_a(m, k, ell, d, v, x);
    lemma_dot_c(m, k, ell, d, v, x);
    lemma_dot_d(m, k, ell, d, x, nv, v);
    let v0 = coef(v, 0);
    let s0 = fsum(k, zs0term(m, ell, d, x));
    let wl = |j: int| fsum(d, lcterm(m, k, ell, d, v, x, j));
    assert forall|j: int| 0 <= j < ell implies #[trigger] wl(j) == rcrow(m, k, ell, d, v, x)(j) by {
        assert forall|t: int| 0 <= t < d implies #[trigger] lcterm(m, k, ell, d, v, x, j)(t) == rcterm(m, k, ell, d, v, x, j)(t) by {
            lemma_fmul_comm(zsc(m, k, ell, d, x, j, t), vc(v, j, t, d));
        }
        lemma_fsum_ext(d, lcterm(m, k, ell, d, v, x, j), rcterm(m, k, ell, d, v, x, j));
    }
    lemma_fsum_ext(ell, wl, rcrow(m, k, ell, d, v, x));
    let w = fsum(ell, wl);
    lemma_coef_canon(v, 0);
    lemma_fmul_comm(zs0(m, k, ell, d, x), v0);
    lemma_fmul_distr(v0, 1, s0);
    lemma_fmul_one(v0);
    lemma_fadd_assoc(v0, fmul(v0, s0), w);
}

} // verus!
