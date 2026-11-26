//! Polynomial algebra for the QAP: products, evaluation of products and of
//! vanishing polynomials, division by `X - a`, root counting, linear
//! combinations, uniqueness of interpolants, and sums in bit-reversed order.
//!
//! Values are `int` mod q. A polynomial is a `Seq<int>` of coefficients.
#[cfg(verus_keep_ghost)]
use super::ext_spec::{lemma_fsum_one, lemma_fsum_swap, lemma_fsum_tail_zero, lemma_peval_cons, lemma_pmul_coef_rows};
use super::modq::*;
use super::ntt_spec::*;
use super::poly::*;
use crate::spec::alg::*;
#[cfg(verus_keep_ghost)]
use crate::spec::qap::is_interp;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Field facts.
// ---------------------------------------------------------------------------

/// `x - a == 0` exactly when `x` and `a` agree mod q.
pub proof fn lemma_fsub_zero(x: int, a: int)
    ensures (fsub(x, a) == 0) == (x % Q() == a % Q()),
{
    lemma_q_pos();
    lemma_mod_noops(x, a);
    lemma_mod_noops(x % Q(), a);
    let u = x % Q();
    let v = a % Q();
    lemma_mod_bound(x, Q());
    lemma_mod_bound(a, Q());
    lemma_mod_noops(u, v);
    assert(fsub(x, a) == (u - v) % Q()) by {
        lemma_sub_mod_noop(x, a, Q());
    }
    if u == v {
        assert(u - v == 0);
    } else if u > v {
        lemma_small_mod((u - v) as nat, Q() as nat);
    } else {
        lemma_small_mod((u - v + Q()) as nat, Q() as nat);
        lemma_mod_add_multiples_vanish(u - v, Q());
    }
}

/// From `X == m + c` with canonical `c`: `c == X - m`.
pub proof fn lemma_fadd_solve(m: int, c: int)
    requires canon(c),
    ensures fsub(fadd(m, c), m) == c,
{
    lemma_q_pos();
    lemma_mod_noops(m + c, m);
    lemma_fmod(m + c, m);
    assert(fsub(m + c, m) == c % Q());
    lemma_canon_mod(c);
}

/// A zero product of canonical values has a zero factor.
pub proof fn lemma_fmul_zero_factor(a: int, b: int)
    requires canon(a), canon(b), fmul(a, b) == 0, a != 0,
    ensures b == 0,
{
    if b != 0 {
        lemma_fmul_nonzero(a, b);
    }
}

/// Canonical values with `a - b == 0` are equal.
pub proof fn lemma_fsub_eq(a: int, b: int)
    requires canon(a), canon(b), fsub(a, b) == 0,
    ensures a == b,
{
    lemma_fsub_zero(a, b);
    lemma_canon_mod(a);
    lemma_canon_mod(b);
}

/// The inverse is unique: `a b == 1` and `a c == 1` give `b == c`.
pub proof fn lemma_inv_unique(a: int, b: int, c: int)
    requires canon(b), canon(c), fmul(a, b) == 1, fmul(a, c) == 1,
    ensures b == c,
{
    lemma_fmul_cancel(a, b, b, c);
}

// ---------------------------------------------------------------------------
// Products.
// ---------------------------------------------------------------------------

pub proof fn lemma_fprod_canon(n: nat, f: spec_fn(int) -> int)
    ensures canon(fprod(n, f)),
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_canon_ops(fprod((n - 1) as nat, f), f(n - 1));
    }
}

pub proof fn lemma_fprod_ext(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures fprod(n, f) == fprod(n, g),
    decreases n,
{
    if n > 0 {
        lemma_fprod_ext((n - 1) as nat, f, g);
    }
}

pub proof fn lemma_fprod_split(a: nat, b: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < b ==> #[trigger] g(i) == f(a + i),
    ensures fprod(a + b, f) == fmul(fprod(a, f), fprod(b, g)),
    decreases b,
{
    lemma_fprod_canon(a, f);
    if b == 0 {
        lemma_fmul_one(fprod(a, f));
    } else {
        let b1 = (b - 1) as nat;
        lemma_fprod_split(a, b1, f, g);
        assert(fprod(a + b, f) == fmul(fprod(a + b1, f), f((a + b1) as int)));
        assert(fprod(b, g) == fmul(fprod(b1, g), g(b1 as int)));
        lemma_fmul_assoc(fprod(a, f), fprod(b1, g), g(b1 as int));
    }
}

/// A zero factor gives a zero product.
pub proof fn lemma_fprod_zero(n: nat, f: spec_fn(int) -> int, k: int)
    requires 0 <= k < n, f(k) % Q() == 0,
    ensures fprod(n, f) == 0,
    decreases n,
{
    lemma_q_pos();
    let n1 = (n - 1) as nat;
    if k == n1 {
        lemma_fmod(f(k), fprod(n1, f));
        lemma_fmul_comm(fprod(n1, f), f(k));
        lemma_fmul_zero(fprod(n1, f));
    } else {
        lemma_fprod_zero(n1, f, k);
        lemma_fmul_zero(f(n1 as int));
    }
}

/// Nonzero canonical factors give a nonzero product.
pub proof fn lemma_fprod_nonzero(n: nat, f: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> canon(#[trigger] f(i)) && f(i) != 0,
    ensures fprod(n, f) != 0,
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        let n1 = (n - 1) as nat;
        lemma_fprod_nonzero(n1, f);
        lemma_fprod_canon(n1, f);
        assert(canon(f(n1 as int)) && f(n1 as int) != 0);
        lemma_fmul_nonzero(fprod(n1, f), f(n1 as int));
    }
}

/// Products split into even and odd indices.
pub proof fn lemma_fprod_parity(m: nat, f: spec_fn(int) -> int, ge: spec_fn(int) -> int, go: spec_fn(int) -> int)
    requires
        forall|i: int| 0 <= i < m ==> #[trigger] ge(i) == f(2 * i),
        forall|i: int| 0 <= i < m ==> #[trigger] go(i) == f(2 * i + 1),
    ensures fprod(2 * m, f) == fmul(fprod(m, ge), fprod(m, go)),
    decreases m,
{
    lemma_q_pos();
    if m == 0 {
        assert(fmul(1, 1) == 1);
    } else {
        let m1 = (m - 1) as nat;
        lemma_fprod_parity(m1, f, ge, go);
        let i1 = m1 as int;
        let (pe, po) = (fprod(m1, ge), fprod(m1, go));
        assert(fprod(2 * m, f) == fmul(fprod((2 * m1 + 1) as nat, f), f(2 * i1 + 1)));
        assert(fprod((2 * m1 + 1) as nat, f) == fmul(fprod(2 * m1, f), f(2 * i1)));
        assert(ge(i1) == f(2 * i1));
        assert(go(i1) == f(2 * i1 + 1));
        // ((pe po) a) b == (pe a)(po b).
        lemma_fmul_assoc(fmul(pe, po), f(2 * i1), f(2 * i1 + 1));
        lemma_fmul_4(pe, po, f(2 * i1), f(2 * i1 + 1));
        lemma_fmul_assoc(pe, po, fmul(f(2 * i1), f(2 * i1 + 1)));
        lemma_fmul_assoc(pe, f(2 * i1), fmul(po, f(2 * i1 + 1)));
        lemma_fmul_left_comm(po, f(2 * i1), f(2 * i1 + 1));
    }
}

/// A sum in bit-reversed order equals the sum in natural order.
pub proof fn lemma_fsum_bitrev(b: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < p2(b) ==> #[trigger] g(i) == f(spec_bitrev(i as nat, b) as int),
    ensures fsum(p2(b), g) == fsum(p2(b), f),
    decreases b,
{
    lemma_q_pos();
    if b == 0 {
        assert(p2(0) == 1);
        assert(g(0) == f(spec_bitrev(0, 0) as int));
        assert(fsum(1, g) == fadd(fsum(0, g), g(0)));
        assert(fsum(1, f) == fadd(fsum(0, f), f(0)));
    } else {
        let b1 = (b - 1) as nat;
        let m = p2(b1);
        assert(p2(b) == 2 * m);
        let ge = |i: int| g(2 * i);
        let go = |i: int| g(2 * i + 1);
        let fh = |j: int| f(m + j);
        lemma_fsum_parity(m, g, ge, go);
        assert forall|i: int| 0 <= i < p2(b1) implies #[trigger] ge(i) == f(spec_bitrev(i as nat, b1) as int) by {
            assert((2 * i) as nat % 2 == 0);
            assert((2 * i) as nat / 2 == i as nat);
            assert(spec_bitrev((2 * i) as nat, b) == spec_bitrev(i as nat, b1));
        }
        assert forall|i: int| 0 <= i < p2(b1) implies #[trigger] go(i) == fh(spec_bitrev(i as nat, b1) as int) by {
            assert((2 * i + 1) as nat % 2 == 1);
            assert((2 * i + 1) as nat / 2 == i as nat);
            assert(spec_bitrev((2 * i + 1) as nat, b) == m + spec_bitrev(i as nat, b1));
        }
        lemma_fsum_bitrev(b1, f, ge);
        lemma_fsum_bitrev(b1, fh, go);
        lemma_fsum_split(m, m, f, fh);
        assert(m + m == 2 * m);
    }
}

/// A product in bit-reversed order equals the product in natural order.
pub proof fn lemma_fprod_bitrev(b: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < p2(b) ==> #[trigger] g(i) == f(spec_bitrev(i as nat, b) as int),
    ensures fprod(p2(b), g) == fprod(p2(b), f),
    decreases b,
{
    lemma_q_pos();
    if b == 0 {
        assert(p2(0) == 1);
        assert(g(0) == f(spec_bitrev(0, 0) as int));
        assert(fprod(1, g) == fmul(fprod(0, g), g(0)));
        assert(fprod(1, f) == fmul(fprod(0, f), f(0)));
    } else {
        let b1 = (b - 1) as nat;
        let m = p2(b1);
        assert(p2(b) == 2 * m);
        let ge = |i: int| g(2 * i);
        let go = |i: int| g(2 * i + 1);
        let fh = |j: int| f(m + j);
        lemma_fprod_parity(m, g, ge, go);
        assert forall|i: int| 0 <= i < p2(b1) implies #[trigger] ge(i) == f(spec_bitrev(i as nat, b1) as int) by {
            assert((2 * i) as nat % 2 == 0);
            assert((2 * i) as nat / 2 == i as nat);
            assert(spec_bitrev((2 * i) as nat, b) == spec_bitrev(i as nat, b1));
        }
        assert forall|i: int| 0 <= i < p2(b1) implies #[trigger] go(i) == fh(spec_bitrev(i as nat, b1) as int) by {
            assert((2 * i + 1) as nat % 2 == 1);
            assert((2 * i + 1) as nat / 2 == i as nat);
            assert(spec_bitrev((2 * i + 1) as nat, b) == m + spec_bitrev(i as nat, b1));
        }
        lemma_fprod_bitrev(b1, f, ge);
        lemma_fprod_bitrev(b1, fh, go);
        lemma_fprod_split(m, m, f, fh);
        assert(m + m == 2 * m);
    }
}

/// `(b - c) + (a - b) == a - c`.
pub proof fn lemma_fsub_chain(a: int, b: int, c: int)
    ensures fadd(fsub(b, c), fsub(a, b)) == fsub(a, c),
{
    lemma_q_pos();
    lemma_add_mod_noop(b - c, a - b, Q());
    assert((b - c) + (a - b) == a - c);
}

/// `(u - 1) w == u w - w`.
proof fn lemma_geom_step(u: int, w: int)
    requires canon(w),
    ensures fmul(fsub(u, 1), w) == fsub(fmul(u, w), w),
{
    lemma_fmul_comm(fsub(u, 1), w);
    lemma_fmul_dist_sub(w, u, 1);
    lemma_fmul_one(w);
    lemma_fmul_comm(w, u);
}

/// The geometric sum: `(u - 1) sum_{j < n} u^j == u^n - 1`.
pub proof fn lemma_geom(u: int, n: nat)
    ensures fmul(fsub(u, 1), fsum(n, |j: int| fpow(u, j as nat))) == fsub(fpow(u, n), 1),
    decreases n,
{
    lemma_q_pos();
    let s = |j: int| fpow(u, j as nat);
    if n == 0 {
        lemma_fmul_zero(fsub(u, 1));
        lemma_fpow_0_1(u);
        assert(fsub(1, 1) == 0);
    } else {
        let n1 = (n - 1) as nat;
        lemma_geom(u, n1);
        let a = fsum(n1, s);
        let w = fpow(u, n1);
        assert(fsum(n, s) == fadd(a, w));
        lemma_fmul_dist_add(fsub(u, 1), a, w);
        lemma_fpow_canon(u, n1);
        lemma_geom_step(u, w);
        assert(fpow(u, n) == fmul(u, w));
        lemma_fsub_chain(fpow(u, n), w, 1);
    }
}

/// The sum of the powers of a root of unity `u != 1` of order dividing `n` is 0.
pub proof fn lemma_geom_zero(u: int, n: nat)
    requires fpow(u, n) == 1, u % Q() != 1,
    ensures fsum(n, |j: int| fpow(u, j as nat)) == 0,
{
    lemma_q_pos();
    lemma_geom(u, n);
    let s = fsum(n, |j: int| fpow(u, j as nat));
    assert(fsub(1, 1) == 0);
    lemma_fsub_zero(u, 1);
    lemma_canon_ops(u, 1);
    lemma_fsum_canon(n, |j: int| fpow(u, j as nat));
    lemma_fmul_zero_factor(fsub(u, 1), s);
}

// ---------------------------------------------------------------------------
// Evaluation of sums, products, vanishing polynomials.
// ---------------------------------------------------------------------------

/// The canonical coefficients of `f`, padded to length `n`.
pub open spec fn creduce(f: Seq<int>, n: nat) -> Seq<int> {
    Seq::new(n, |k: int| coef(f, k) % Q())
}

pub proof fn lemma_peval_creduce(f: Seq<int>, n: nat, x: int)
    requires f.len() <= n,
    ensures peval(creduce(f, n), x) == peval(f, x), canon_seq(creduce(f, n)),
{
    lemma_q_pos();
    let a = creduce(f, f.len());
    let b = creduce(f, n);
    assert forall|i: int| 0 <= i < f.len() implies #[trigger] pterm(a, x)(i) == pterm(f, x)(i) by {
        lemma_fmod(f[i], fpow(x, i as nat));
    }
    lemma_peval_def(a, x);
    lemma_peval_def(f, x);
    lemma_fsum_ext(f.len(), pterm(a, x), pterm(f, x));
    lemma_peval_pad(a, b, x);
    assert forall|i: int| 0 <= i < n implies canon(#[trigger] b[i]) by {
        lemma_mod_bound(coef(f, i), Q());
    }
}

/// Polynomials that agree mod q have the same values.
pub proof fn lemma_peval_peq(a: Seq<int>, b: Seq<int>, x: int)
    requires peq(a, b),
    ensures peval(a, x) == peval(b, x),
{
    let n = max_len(a, b);
    lemma_peval_creduce(a, n, x);
    lemma_peval_creduce(b, n, x);
    assert(creduce(a, n) =~= creduce(b, n)) by {
        assert forall|k: int| 0 <= k < n implies #[trigger] creduce(a, n)[k] == creduce(b, n)[k] by {
            assert(coef(a, k) % Q() == coef(b, k) % Q());
        }
    }
}

/// All-zero coefficients evaluate to 0.
pub proof fn lemma_peval_zero_coefs(f: Seq<int>, x: int)
    requires forall|k: int| 0 <= k < f.len() ==> #[trigger] f[k] == 0,
    ensures peval(f, x) == 0,
{
    assert(f =~= zeros(f.len()));
    lemma_peval_zeros(f.len(), x);
}

pub proof fn lemma_coef_padd(a: Seq<int>, b: Seq<int>, k: int)
    requires k >= 0,
    ensures coef(padd(a, b), k) == fadd(coef(a, k), coef(b, k)),
{
    lemma_q_pos();
}

pub proof fn lemma_coef_psub(a: Seq<int>, b: Seq<int>, k: int)
    requires k >= 0,
    ensures coef(psub(a, b), k) == fsub(coef(a, k), coef(b, k)),
{
    lemma_q_pos();
}

pub proof fn lemma_peval_padd(a: Seq<int>, b: Seq<int>, x: int)
    ensures peval(padd(a, b), x) == fadd(peval(a, x), peval(b, x)),
{
    let n = max_len(a, b);
    let (ra, rb) = (creduce(a, n), creduce(b, n));
    lemma_peval_creduce(a, n, x);
    lemma_peval_creduce(b, n, x);
    assert forall|i: int| 0 <= i < n implies #[trigger] padd(a, b)[i] == fadd(ra[i], rb[i]) by {
        lemma_fmod(coef(a, i), coef(b, i) % Q());
        lemma_fmod(coef(b, i), coef(a, i));
    }
    lemma_peval_add(ra, rb, padd(a, b), x);
}

pub proof fn lemma_peval_psub(a: Seq<int>, b: Seq<int>, x: int)
    ensures peval(psub(a, b), x) == fsub(peval(a, x), peval(b, x)),
{
    let n = max_len(a, b);
    let (ra, rb) = (creduce(a, n), creduce(b, n));
    lemma_peval_creduce(a, n, x);
    lemma_peval_creduce(b, n, x);
    assert forall|i: int| 0 <= i < n implies #[trigger] psub(a, b)[i] == fsub(ra[i], rb[i]) by {
        lemma_fmod(coef(a, i), coef(b, i) % Q());
        lemma_fmod(coef(b, i), coef(a, i));
    }
    lemma_peval_sub(ra, rb, psub(a, b), x);
}

pub proof fn lemma_peval_pscale(c: int, a: Seq<int>, x: int)
    ensures peval(pscale(c, a), x) == fmul(c, peval(a, x)),
{
    lemma_peval_scale(a, pscale(c, a), c, x);
}

/// `(X - r)(x) == x - r`.
pub proof fn lemma_peval_xminus(r: int, x: int)
    ensures peval(x_minus(r), x) == fsub(x, r),
{
    lemma_q_pos();
    let s = x_minus(r);
    lemma_peval_def(s, x);
    let t = pterm(s, x);
    assert(fsum(1, t) == fadd(fsum(0, t), t(0)));
    assert(fsum(2, t) == fadd(fsum(1, t), t(1)));
    lemma_fpow_0_1(x);
    lemma_canon_ops(r, r);
    lemma_fmul_one(fneg(r));
    lemma_mod_bound(x, Q());
    lemma_fmul_one(x % Q());
    lemma_fadd_zero(fneg(r));
    assert(t(0) == fneg(r));
    assert(t(1) == x % Q());
    lemma_fadd_comm(fneg(r), x % Q());
    lemma_fadd_fneg(x % Q(), r);
    lemma_fmod(x, r);
}

/// `(a b)(x) == a(x) b(x)`.
pub proof fn lemma_peval_pmul(a: Seq<int>, b: Seq<int>, x: int)
    ensures peval(pmul(a, b), x) == fmul(peval(a, x), peval(b, x)),
{
    lemma_q_pos();
    if a.len() == 0 || b.len() == 0 {
        assert(pmul(a, b).len() == 0);
        if a.len() == 0 {
            lemma_fmul_zero(peval(b, x));
        } else {
            lemma_fmul_zero(peval(a, x));
        }
    } else {
        let n = a.len();
        let m = b.len();
        let l = (n + m - 1) as nat;
        let c = pmul(a, b);
        let bx = peval(b, x);
        // term(i, k) = a_i b_{k - i} x^k.
        let row = |k: int| |i: int| fmul(fmul(coef(a, i), coef(b, k - i)), fpow(x, k as nat));
        let col = |i: int| |k: int| fmul(fmul(coef(a, i), coef(b, k - i)), fpow(x, k as nat));
        let g = |k: int| fsum(n, row(k));
        let h = |i: int| fsum(l, col(i));
        lemma_peval_def(c, x);
        assert forall|k: int| 0 <= k < l implies #[trigger] pterm(c, x)(k) == g(k) by {
            lemma_pmul_coef_rows(a, b, k);
            let tk = super::ext_spec::pterm(a, b, k);
            assert(c[k] == coef(c, k));
            assert forall|i: int| 0 <= i < n implies #[trigger] row(k)(i) == fmul(fpow(x, k as nat), tk(i)) by {
                lemma_fmul_comm(tk(i), fpow(x, k as nat));
            }
            lemma_fsum_scale(n, fpow(x, k as nat), tk, row(k));
            lemma_fmul_comm(c[k], fpow(x, k as nat));
        }
        lemma_fsum_ext(l, pterm(c, x), g);
        lemma_fsum_swap(l, n, row, col, g, h);
        // Inner sum: a_i x^i b(x).
        assert forall|i: int| 0 <= i < n implies #[trigger] h(i) == fmul(bx, pterm(a, x)(i)) by {
            let sh = Seq::new(l, |k: int| coef(b, k - i));
            let z = zeros(i as nat) + b;
            assert forall|k: int| 0 <= k < z.len() implies #[trigger] sh[k] == z[k] by {
                if k < i {
                } else {
                    assert(z[k] == b[k - i]);
                }
            }
            assert forall|k: int| z.len() <= k < l implies #[trigger] sh[k] == 0 by {}
            lemma_peval_pad(z, sh, x);
            lemma_peval_shift(i as nat, b, x);
            lemma_peval_def(sh, x);
            assert forall|k: int| 0 <= k < l implies #[trigger] col(i)(k) == fmul(a[i], pterm(sh, x)(k)) by {
                lemma_fmul_assoc(a[i], coef(b, k - i), fpow(x, k as nat));
            }
            lemma_fsum_scale(l, a[i], pterm(sh, x), col(i));
            // a_i (x^i b(x)) == b(x) (a_i x^i).
            lemma_fmul_assoc(a[i], fpow(x, i as nat), bx);
            lemma_fmul_comm(pterm(a, x)(i), bx);
        }
        lemma_fsum_scale(n, bx, pterm(a, x), h);
        lemma_peval_def(a, x);
        lemma_fmul_comm(bx, peval(a, x));
    }
}

/// `vanish(s)` has length `|s| + 1`, canonical coefficients, and value
/// `prod_k (x - s_k)`.
pub proof fn lemma_peval_vanish(s: Seq<int>, x: int)
    ensures
        vanish(s).len() == s.len() + 1,
        canon_seq(vanish(s)),
        peval(vanish(s), x) == fprod(s.len(), |k: int| fsub(x, s[k])),
    decreases s.len(),
{
    lemma_q_pos();
    if s.len() == 0 {
        assert(canon(1int));
        lemma_peval_one(vanish(s), x);
    } else {
        let s1 = s.drop_last();
        lemma_peval_vanish(s1, x);
        let v = vanish(s1);
        let p = pmul(v, x_minus(s.last()));
        assert forall|k: int| 0 <= k < p.len() implies canon(#[trigger] p[k]) by {
            lemma_fsum_canon((k + 1) as nat, |i: int| fmul(coef(v, i), coef(x_minus(s.last()), k - i)));
        }
        lemma_peval_pmul(v, x_minus(s.last()), x);
        lemma_peval_xminus(s.last(), x);
        lemma_fprod_ext(s1.len(), |k: int| fsub(x, s1[k]), |k: int| fsub(x, s[k]));
    }
}

// ---------------------------------------------------------------------------
// Division by X - a, root counting, factoring.
// ---------------------------------------------------------------------------

/// The quotient of `f` by `X - a`: coefficient `k` is `f_{>k}(a)`.
pub open spec fn sdiv(f: Seq<int>, a: int) -> Seq<int> {
    Seq::new(if f.len() == 0 { 0 } else { (f.len() - 1) as nat }, |k: int| peval(f.skip(k + 1), a))
}

/// `f_k == q_{k-1} - a q_k` (with `q_{-1} = f(a)`).
pub proof fn lemma_sdiv_coef(f: Seq<int>, a: int)
    requires canon_seq(f), f.len() >= 1,
    ensures
        canon_seq(sdiv(f, a)),
        forall|k: int| 0 <= k < f.len() ==> #[trigger] coef(sdiv(f, a), k) == peval(f.skip(k + 1), a),
        f[0] == fsub(peval(f, a), fmul(a, coef(sdiv(f, a), 0))),
        forall|k: int| 1 <= k < f.len() ==> #[trigger] f[k] == fsub(coef(sdiv(f, a), k - 1), fmul(a, coef(sdiv(f, a), k))),
{
    lemma_q_pos();
    let q = sdiv(f, a);
    assert forall|k: int| 0 <= k < q.len() implies canon(#[trigger] q[k]) by {
        lemma_peval_canon(f.skip(k + 1), a);
    }
    assert forall|k: int| 0 <= k < f.len() implies #[trigger] coef(q, k) == peval(f.skip(k + 1), a) by {
        if k == f.len() - 1 {
            assert(f.skip(k + 1).len() == 0);
        }
    }
    // One Horner step at each k.
    assert forall|k: int| 0 <= k < f.len() implies
        #[trigger] peval(f.skip(k), a) == fadd(fmul(a, coef(q, k)), f[k]) by {
        let t = f.skip(k);
        assert(t.subrange(1, t.len() as int) =~= f.skip(k + 1));
        assert(super::ext_spec::cseq(t));
        lemma_peval_cons(t, a);
        lemma_fmul_comm(peval(f.skip(k + 1), a), a);
    }
    assert(f.skip(0) =~= f);
    assert(peval(f.skip(0), a) == fadd(fmul(a, coef(q, 0)), f[0]));
    lemma_fadd_solve(fmul(a, coef(q, 0)), f[0]);
    assert forall|k: int| 1 <= k < f.len() implies #[trigger] f[k] == fsub(coef(q, k - 1), fmul(a, coef(q, k))) by {
        assert(peval(f.skip(k), a) == fadd(fmul(a, coef(q, k)), f[k]));
        assert(coef(q, k - 1) == peval(f.skip(k), a));
        lemma_fadd_solve(fmul(a, coef(q, k)), f[k]);
    }
}

/// `f(x) == (x - a) q(x) + f(a)`.
pub proof fn lemma_sdiv_eval(f: Seq<int>, a: int, x: int)
    requires canon_seq(f),
    ensures peval(f, x) == fadd(fmul(fsub(x, a), peval(sdiv(f, a), x)), peval(f, a)),
{
    lemma_q_pos();
    let q = sdiv(f, a);
    if f.len() == 0 {
        lemma_fmul_zero(fsub(x, a));
        assert(fadd(0, 0) == 0);
    } else {
        lemma_sdiv_coef(f, a);
        let r = peval(f, a);
        let xm = x_minus(a);
        let g = padd(pmul(xm, q), seq![r]);
        // g and f have the same coefficients.
        assert forall|k: int| #[trigger] coef(f, k) % Q() == coef(g, k) % Q() by {
            if k >= 0 {
                lemma_coef_padd(pmul(xm, q), seq![r], k);
                lemma_pmul_coef_rows(xm, q, k);
                let tk = super::ext_spec::pterm(xm, q, k);
                assert(fsum(1, tk) == fadd(fsum(0, tk), tk(0)));
                assert(fsum(2, tk) == fadd(fsum(1, tk), tk(1)));
                let (u, v) = (coef(q, k), coef(q, k - 1));
                assert(canon(u) && canon(v)) by {
                    if 0 <= k < q.len() { assert(canon(q[k])); }
                    if 0 <= k - 1 < q.len() { assert(canon(q[k - 1])); }
                }
                lemma_canon_ops(a, u);
                lemma_fneg_mul(a, u);
                assert(tk(0) == fneg(fmul(a, u)));
                lemma_fmul_one(v);
                assert(tk(1) == v);
                lemma_fadd_zero(fneg(fmul(a, u)));
                lemma_fadd_comm(fneg(fmul(a, u)), v);
                lemma_fadd_fneg(v, fmul(a, u));
                let w = fsub(v, fmul(a, u));
                lemma_canon_ops(v, fmul(a, u));
                lemma_peval_canon(f, a);
                if k == 0 {
                    assert(v == 0);
                    lemma_fadd_zero(fneg(fmul(a, u)));
                    lemma_fadd_comm(fneg(fmul(a, u)), r);
                    lemma_fadd_fneg(r, fmul(a, u));
                    assert(coef(g, 0) == fadd(w, r));
                    assert(fadd(fsub(0, fmul(a, u)), r) == fsub(r, fmul(a, u))) by {
                        lemma_mod_noops(0 - fmul(a, u), r);
                        lemma_fmod(0 - fmul(a, u), r);
                    }
                    lemma_canon_mod(f[0]);
                } else {
                    assert(coef(seq![r], k) == 0);
                    lemma_fadd_zero(w);
                    if k < f.len() {
                        lemma_canon_mod(f[k]);
                    } else {
                        assert(u == 0 && v == 0);
                        lemma_fmul_zero(a);
                        assert(fsub(0, 0) == 0);
                    }
                }
                lemma_mod_bound(coef(g, k), Q());
                lemma_canon_mod(coef(g, k));
            }
        }
        lemma_peval_peq(f, g, x);
        lemma_peval_padd(pmul(xm, q), seq![r], x);
        lemma_peval_pmul(xm, q, x);
        lemma_peval_xminus(a, x);
        lemma_peval_canon(f, a);
        lemma_peval_one(seq![r], x);
    }
}

/// A polynomial of length at most `n` with `n` distinct roots is zero.
pub proof fn lemma_roots_zero(f: Seq<int>, xs: Seq<int>)
    requires
        canon_seq(f), distinct(xs), f.len() <= xs.len(),
        forall|k: int| 0 <= k < xs.len() ==> #[trigger] peval(f, xs[k]) == 0,
    ensures forall|k: int| 0 <= k < f.len() ==> #[trigger] f[k] == 0,
    decreases xs.len(),
{
    lemma_q_pos();
    if f.len() > 0 {
        let n = xs.len();
        let a = xs[n - 1];
        let q = sdiv(f, a);
        let xs1 = xs.drop_last();
        lemma_sdiv_coef(f, a);
        assert forall|k: int| 0 <= k < xs1.len() implies #[trigger] peval(q, xs1[k]) == 0 by {
            let y = xs1[k];
            assert(y == xs[k]);
            lemma_sdiv_eval(f, a, y);
            assert(peval(f, a) == 0);
            let d = fsub(y, a);
            lemma_canon_ops(y, a);
            lemma_peval_canon(q, y);
            lemma_canon_ops(d, peval(q, y));
            lemma_fadd_zero(fmul(d, peval(q, y)));
            assert(xs[k] % Q() != xs[n - 1] % Q());
            lemma_fsub_zero(y, a);
            lemma_fmul_zero_factor(d, peval(q, y));
        }
        assert(distinct(xs1)) by {
            assert forall|i: int, j: int| 0 <= i < xs1.len() && 0 <= j < xs1.len() && i != j implies
                #[trigger] xs1[i] % Q() != #[trigger] xs1[j] % Q() by {
                assert(xs1[i] == xs[i] && xs1[j] == xs[j]);
            }
        }
        lemma_roots_zero(q, xs1);
        assert forall|k: int| 0 <= k < f.len() implies #[trigger] f[k] == 0 by {
            lemma_fmul_zero(a);
            assert(fsub(0, 0) == 0);
            if k == 0 {
                assert(coef(q, 0) == 0) by {
                    if q.len() > 0 { assert(q[0] == 0); }
                }
            } else {
                assert(coef(q, k) == 0) by {
                    if k < q.len() { assert(q[k] == 0); }
                }
                assert(coef(q, k - 1) == 0) by {
                    assert(q[k - 1] == 0);
                }
            }
        }
    }
}

/// A polynomial with roots `xs` is `prod_k (X - xs_k)` times a quotient.
pub proof fn lemma_divide(f: Seq<int>, xs: Seq<int>) -> (g: Seq<int>)
    requires
        canon_seq(f), distinct(xs),
        forall|k: int| 0 <= k < xs.len() ==> #[trigger] peval(f, xs[k]) == 0,
    ensures
        canon_seq(g),
        xs.len() <= f.len() ==> g.len() + xs.len() <= f.len(),
        forall|x: int| #[trigger] peval(f, x) == fmul(fprod(xs.len(), |k: int| fsub(x, xs[k])), peval(g, x)),
    decreases xs.len(),
{
    lemma_q_pos();
    if f.len() <= xs.len() {
        lemma_roots_zero(f, xs);
        let g = Seq::<int>::empty();
        assert forall|x: int| #[trigger] peval(f, x) == fmul(fprod(xs.len(), |k: int| fsub(x, xs[k])), peval(g, x)) by {
            lemma_peval_zero_coefs(f, x);
            lemma_fmul_zero(fprod(xs.len(), |k: int| fsub(x, xs[k])));
        }
        g
    } else if xs.len() == 0 {
        assert forall|x: int| #[trigger] peval(f, x) == fmul(fprod(xs.len(), |k: int| fsub(x, xs[k])), peval(f, x)) by {
            lemma_peval_canon(f, x);
            lemma_fmul_one(peval(f, x));
        }
        f
    } else {
        let n = xs.len();
        let a = xs[n - 1];
        let q = sdiv(f, a);
        let xs1 = xs.drop_last();
        lemma_sdiv_coef(f, a);
        assert forall|k: int| 0 <= k < xs1.len() implies #[trigger] peval(q, xs1[k]) == 0 by {
            let y = xs1[k];
            assert(y == xs[k]);
            lemma_sdiv_eval(f, a, y);
            let d = fsub(y, a);
            lemma_canon_ops(y, a);
            lemma_peval_canon(q, y);
            lemma_canon_ops(d, peval(q, y));
            lemma_fadd_zero(fmul(d, peval(q, y)));
            assert(xs[k] % Q() != xs[n - 1] % Q());
            lemma_fsub_zero(y, a);
            lemma_fmul_zero_factor(d, peval(q, y));
        }
        assert(distinct(xs1)) by {
            assert forall|i: int, j: int| 0 <= i < xs1.len() && 0 <= j < xs1.len() && i != j implies
                #[trigger] xs1[i] % Q() != #[trigger] xs1[j] % Q() by {
                assert(xs1[i] == xs[i] && xs1[j] == xs[j]);
            }
        }
        let g = lemma_divide(q, xs1);
        assert forall|x: int| #[trigger] peval(f, x) == fmul(fprod(xs.len(), |k: int| fsub(x, xs[k])), peval(g, x)) by {
            let p1 = fprod(xs1.len(), |k: int| fsub(x, xs1[k]));
            lemma_fprod_ext(xs1.len(), |k: int| fsub(x, xs1[k]), |k: int| fsub(x, xs[k]));
            assert(peval(q, x) == fmul(p1, peval(g, x)));
            lemma_sdiv_eval(f, a, x);
            assert(peval(f, a) == 0);
            lemma_canon_ops(fsub(x, a), peval(q, x));
            lemma_fadd_zero(fmul(fsub(x, a), peval(q, x)));
            lemma_fmul_assoc(fsub(x, a), p1, peval(g, x));
            lemma_fmul_comm(fsub(x, a), p1);
            lemma_fmul_assoc(p1, fsub(x, a), peval(g, x));
            lemma_fmul_left_comm(fsub(x, a), p1, peval(g, x));
            assert(fprod(xs.len(), |k: int| fsub(x, xs[k])) == fmul(p1, fsub(x, a)));
            lemma_fmul_assoc(p1, fsub(x, a), peval(g, x));
        }
        g
    }
}

// ---------------------------------------------------------------------------
// Linear combinations and interpolation.
// ---------------------------------------------------------------------------

/// `sum_k c_k P_k`, as `len` coefficients.
pub open spec fn lincomb(n: nat, len: nat, c: spec_fn(int) -> int, ps: spec_fn(int) -> Seq<int>) -> Seq<int> {
    Seq::new(len, |m: int| fsum(n, |k: int| fmul(c(k), coef(ps(k), m))))
}

/// `(sum_k c_k P_k)(y) == sum_k c_k P_k(y)`.
pub proof fn lemma_peval_lincomb(n: nat, len: nat, c: spec_fn(int) -> int, ps: spec_fn(int) -> Seq<int>, y: int)
    requires forall|k: int| 0 <= k < n ==> (#[trigger] ps(k)).len() <= len,
    ensures peval(lincomb(n, len, c, ps), y) == fsum(n, |k: int| fmul(c(k), peval(ps(k), y))),
{
    let s = lincomb(n, len, c, ps);
    let row = |m: int| |k: int| fmul(fmul(c(k), coef(ps(k), m)), fpow(y, m as nat));
    let col = |k: int| |m: int| fmul(fmul(c(k), coef(ps(k), m)), fpow(y, m as nat));
    let g = |m: int| fsum(n, row(m));
    let h = |k: int| fsum(len, col(k));
    lemma_peval_def(s, y);
    assert forall|m: int| 0 <= m < len implies #[trigger] pterm(s, y)(m) == g(m) by {
        let t = |k: int| fmul(c(k), coef(ps(k), m));
        assert forall|k: int| 0 <= k < n implies #[trigger] row(m)(k) == fmul(fpow(y, m as nat), t(k)) by {
            lemma_fmul_comm(t(k), fpow(y, m as nat));
        }
        lemma_fsum_scale(n, fpow(y, m as nat), t, row(m));
        lemma_fmul_comm(s[m], fpow(y, m as nat));
    }
    lemma_fsum_ext(len, pterm(s, y), g);
    lemma_fsum_swap(len, n, row, col, g, h);
    assert forall|k: int| 0 <= k < n implies #[trigger] h(k) == fmul(c(k), peval(ps(k), y)) by {
        let pk = ps(k);
        let sh = Seq::new(len, |m: int| coef(pk, m));
        assert forall|m: int| 0 <= m < pk.len() implies #[trigger] sh[m] == pk[m] by {}
        assert forall|m: int| pk.len() <= m < len implies #[trigger] sh[m] == 0 by {}
        lemma_peval_pad(pk, sh, y);
        lemma_peval_def(sh, y);
        assert forall|m: int| 0 <= m < len implies #[trigger] col(k)(m) == fmul(c(k), pterm(sh, y)(m)) by {
            lemma_fmul_assoc(c(k), coef(pk, m), fpow(y, m as nat));
        }
        lemma_fsum_scale(len, c(k), pterm(sh, y), col(k));
    }
    lemma_fsum_ext(n, h, |k: int| fmul(c(k), peval(ps(k), y)));
}

/// Two interpolants through the same `n` distinct points agree everywhere.
pub proof fn lemma_interp_eq(f: Seq<int>, g: Seq<int>, xs: Seq<int>, vals: Seq<int>, n: nat)
    requires is_interp(f, xs, vals, n), is_interp(g, xs, vals, n), distinct(xs), n <= xs.len(),
    ensures forall|y: int| #[trigger] peval(f, y) == peval(g, y), peq(f, g),
{
    lemma_q_pos();
    let h = psub(f, g);
    assert(canon_seq(h)) by {
        assert forall|k: int| 0 <= k < h.len() implies canon(#[trigger] h[k]) by {
            lemma_canon_ops(coef(f, k), coef(g, k));
        }
    }
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] peval(h, xs[k]) == 0 by {
        lemma_peval_psub(f, g, xs[k]);
        assert(peval(f, xs[k]) == vals[k] % Q());
        assert(peval(g, xs[k]) == vals[k] % Q());
        lemma_fsub_zero(vals[k] % Q(), vals[k] % Q());
    }
    lemma_roots_zero(h, xs);
    assert forall|y: int| #[trigger] peval(f, y) == peval(g, y) by {
        lemma_peval_zero_coefs(h, y);
        lemma_peval_psub(f, g, y);
        lemma_peval_canon(f, y);
        lemma_peval_canon(g, y);
        lemma_fsub_eq(peval(f, y), peval(g, y));
    }
    assert forall|k: int| #[trigger] coef(f, k) % Q() == coef(g, k) % Q() by {
        if 0 <= k < h.len() {
            lemma_coef_psub(f, g, k);
            assert(h[k] == 0);
            lemma_fsub_zero(coef(f, k), coef(g, k));
        }
    }
}

} // verus!

verus! {

/// Products over `nb` blocks of `d` factors.
pub proof fn lemma_fprod_block(
    nb: nat,
    d: nat,
    f: spec_fn(int) -> int,
    blk: spec_fn(int) -> spec_fn(int) -> int,
    g: spec_fn(int) -> int,
)
    requires
        forall|b: int, s: int| 0 <= b < nb && 0 <= s < d ==> #[trigger] blk(b)(s) == f(b * d + s),
        forall|b: int| 0 <= b < nb ==> #[trigger] g(b) == fprod(d, blk(b)),
    ensures fprod(nb * d, f) == fprod(nb, g),
    decreases nb,
{
    if nb == 0 {
        assert(nb * d == 0);
    } else {
        let b1 = (nb - 1) as nat;
        lemma_fprod_block(b1, d, f, blk, g);
        assert(b1 * d + d == nb * d) by (nonlinear_arith) requires b1 + 1 == nb;
        assert forall|s: int| 0 <= s < d implies #[trigger] blk(b1 as int)(s) == f((b1 * d) as nat + s) by {
            assert(blk(b1 as int)(s) == f(b1 * d + s));
        }
        lemma_fprod_split((b1 * d) as nat, d, f, blk(b1 as int));
        assert((b1 * d) as nat + d == nb * d);
    }
}

/// If some polynomial interpolates, `interp` does too, and they agree.
pub proof fn lemma_interp_choose(p: crate::spec::params::SpecParams, xs: Seq<int>, vals: Seq<int>, g: Seq<int>)
    requires
        xs.len() == crate::spec::params::d_pts(p), distinct(xs),
        is_interp(g, xs, vals, crate::spec::params::d_pts(p)),
    ensures
        is_interp(crate::spec::qap::interp(p, xs, vals), xs, vals, crate::spec::params::d_pts(p)),
        forall|y: int| #[trigger] peval(crate::spec::qap::interp(p, xs, vals), y) == peval(g, y),
        peq(crate::spec::qap::interp(p, xs, vals), g),
{
    let n = crate::spec::params::d_pts(p);
    assert(exists|f: Seq<int>| is_interp(f, xs, vals, n));
    let f = crate::spec::qap::interp(p, xs, vals);
    lemma_interp_eq(f, g, xs, vals, n);
}

} // verus!

verus! {

/// Interpolants exist: through `n` distinct points there is a polynomial of
/// length at most `n` with any values (Newton's form).
pub proof fn lemma_interp_exists(xs: Seq<int>, vals: Seq<int>) -> (g: Seq<int>)
    requires distinct(xs), xs.len() == vals.len(),
    ensures is_interp(g, xs, vals, xs.len()), canon_seq(g),
    decreases xs.len(),
{
    lemma_q_pos();
    if xs.len() == 0 {
        Seq::<int>::empty()
    } else {
        let n = xs.len();
        let xs1 = xs.drop_last();
        let v1 = vals.drop_last();
        assert(distinct(xs1)) by {
            assert forall|i: int, j: int| 0 <= i < xs1.len() && 0 <= j < xs1.len() && i != j implies
                #[trigger] xs1[i] % Q() != #[trigger] xs1[j] % Q() by {
                assert(xs1[i] == xs[i] && xs1[j] == xs[j]);
            }
        }
        let g0 = lemma_interp_exists(xs1, v1);
        let a = xs[n - 1];
        let pv = vanish(xs1);
        lemma_peval_vanish(xs1, a);
        let pa = peval(pv, a);
        let fa = |k: int| fsub(a, xs1[k]);
        assert forall|k: int| 0 <= k < xs1.len() implies canon(#[trigger] fa(k)) && fa(k) != 0 by {
            lemma_canon_ops(a, xs1[k]);
            assert(xs[n - 1] % Q() != xs[k] % Q());
            lemma_fsub_zero(a, xs1[k]);
        }
        lemma_fprod_nonzero(xs1.len(), fa);
        lemma_fprod_canon(xs1.len(), fa);
        lemma_fprod_ext(xs1.len(), fa, |k: int| fsub(a, xs1[k]));
        axiom_fermat_q(pa);
        let pi = fpow(pa, (Q() - 2) as nat);
        lemma_fpow_canon(pa, (Q() - 2) as nat);
        let u = fsub(vals[n - 1], peval(g0, a));
        let c = fmul(u, pi);
        let sp = pscale(c, pv);
        let g = padd(g0, sp);
        assert(canon_seq(g)) by {
            assert forall|k: int| 0 <= k < g.len() implies canon(#[trigger] g[k]) by {
                lemma_canon_ops(coef(g0, k), coef(sp, k));
            }
        }
        assert forall|k: int| 0 <= k < xs.len() implies #[trigger] peval(g, xs[k]) == vals[k] % Q() by {
            let y = xs[k];
            lemma_peval_padd(g0, sp, y);
            lemma_peval_pscale(c, pv, y);
            lemma_peval_vanish(xs1, y);
            lemma_peval_canon(g0, y);
            if k < n - 1 {
                assert(y == xs1[k]);
                assert(peval(g0, xs1[k]) == v1[k] % Q());
                lemma_fsub_zero(y, y);
                lemma_fprod_zero(xs1.len(), |m: int| fsub(y, xs1[m]), k);
                lemma_fmul_zero(c);
                lemma_fadd_zero(peval(g0, y));
            } else {
                // g(a) == g0(a) + (v - g0(a)) / pa * pa == v.
                lemma_fmul_assoc(u, pi, pa);
                lemma_fmul_comm(pi, pa);
                lemma_canon_ops(vals[n - 1], peval(g0, a));
                lemma_fmul_one(u);
                lemma_mod_bound(vals[n - 1], Q());
                lemma_add_fsub(vals[n - 1] % Q(), peval(g0, a));
                lemma_fmod(vals[n - 1], peval(g0, a));
            }
        }
        g
    }
}

} // verus!
