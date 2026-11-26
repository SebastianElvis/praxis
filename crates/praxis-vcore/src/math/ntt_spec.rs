//! Spec helpers for the NTT and the evaluation domain.
//!
//! This file holds field laws on `int` mod q, laws for `fpow`, `fsum`, and
//! `peval`, the recursive DFT `dft` with its two main theorems, roots of
//! unity, and bit reversal.
use super::modq::*;
use super::poly::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Powers of two.
// ---------------------------------------------------------------------------

/// `2^e`.
pub open spec fn p2(e: nat) -> nat
    decreases e,
{
    if e == 0 { 1 } else { 2 * p2((e - 1) as nat) }
}

pub proof fn lemma_p2_pos(e: nat)
    ensures p2(e) >= 1,
    decreases e,
{
    if e > 0 {
        lemma_p2_pos((e - 1) as nat);
    }
}

pub proof fn lemma_p2_gt(e: nat)
    ensures p2(e) > e,
    decreases e,
{
    if e > 0 {
        lemma_p2_gt((e - 1) as nat);
        lemma_p2_pos((e - 1) as nat);
    }
}

pub proof fn lemma_p2_add(a: nat, b: nat)
    ensures p2(a + b) == p2(a) * p2(b),
    decreases a,
{
    if a == 0 {
        assert(p2(0) == 1);
        assert(p2(0) * p2(b) == p2(b)) by (nonlinear_arith) requires p2(0) == 1;
    } else {
        lemma_p2_add((a - 1) as nat, b);
        let c = (a - 1) as nat;
        assert(a + b == (c + b) + 1);
        assert(p2(a + b) == 2 * p2(c + b));
        assert(p2(a) == 2 * p2(c));
        let (x, y, z, pa) = (p2(c) as int, p2(b) as int, p2(c + b) as int, p2(a) as int);
        assert(pa * y == 2 * z) by (nonlinear_arith)
            requires z == x * y, pa == 2 * x;
    }
}

pub proof fn lemma_p2_mono(a: nat, b: nat)
    requires a <= b,
    ensures p2(a) <= p2(b), p2(b) % p2(a) == 0, p2(b) == p2(a) * p2((b - a) as nat),
    decreases b,
{
    lemma_p2_add(a, (b - a) as nat);
    lemma_p2_pos(a);
    lemma_p2_pos((b - a) as nat);
    lemma_mul_increases(p2((b - a) as nat) as int, p2(a) as int);
    lemma_mod_multiples_basic(p2((b - a) as nat) as int, p2(a) as int);
    lemma_mul_is_commutative(p2((b - a) as nat) as int, p2(a) as int);
}

pub proof fn lemma_p2_strict(a: nat, b: nat)
    requires a < b,
    ensures p2(a) < p2(b), 2 * p2(a) <= p2(b),
{
    lemma_p2_mono((a + 1) as nat, b);
    lemma_p2_pos(a);
}

// ---------------------------------------------------------------------------
// Field laws on canonical values.
// ---------------------------------------------------------------------------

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
}

pub proof fn lemma_fmul_assoc(a: int, b: int, c: int)
    ensures fmul(fmul(a, b), c) == fmul(a, fmul(b, c)),
{
    lemma_mod_noops(a * b, c);
    lemma_mod_noops(a, b * c);
    lemma_mul_is_associative(a, b, c);
}

/// `a (b c) == b (a c)`.
pub proof fn lemma_fmul_left_comm(a: int, b: int, c: int)
    ensures fmul(a, fmul(b, c)) == fmul(b, fmul(a, c)),
{
    lemma_fmul_assoc(a, b, c);
    lemma_fmul_assoc(b, a, c);
    lemma_fmul_comm(a, b);
}

/// `(a b)(c d) == (a c)(b d)`.
pub proof fn lemma_fmul_4(a: int, b: int, c: int, d: int)
    ensures fmul(fmul(a, b), fmul(c, d)) == fmul(fmul(a, c), fmul(b, d)),
{
    lemma_fmul_assoc(a, b, fmul(c, d));
    lemma_fmul_left_comm(b, c, d);
    lemma_fmul_assoc(a, c, fmul(b, d));
}

pub proof fn lemma_fmul_dist_add(a: int, b: int, c: int)
    ensures fmul(a, fadd(b, c)) == fadd(fmul(a, b), fmul(a, c)),
{
    lemma_q_pos();
    lemma_mod_noops(a, b + c);
    lemma_mul_is_distributive_add(a, b, c);
    lemma_add_mod_noop(a * b, a * c, Q());
}

pub proof fn lemma_fmul_dist_sub(a: int, b: int, c: int)
    ensures fmul(a, fsub(b, c)) == fsub(fmul(a, b), fmul(a, c)),
{
    lemma_q_pos();
    lemma_mod_noops(a, b - c);
    lemma_mul_is_distributive_sub(a, b, c);
    lemma_sub_mod_noop(a * b, a * c, Q());
}

pub proof fn lemma_fmul_one(a: int)
    requires canon(a),
    ensures fmul(a, 1) == a, fmul(1, a) == a,
{
    lemma_canon_mod(a);
}

pub proof fn lemma_fadd_zero(a: int)
    requires canon(a),
    ensures fadd(a, 0) == a, fadd(0, a) == a, fsub(a, 0) == a,
{
    lemma_canon_mod(a);
}

pub proof fn lemma_fmul_zero(a: int)
    ensures fmul(a, 0) == 0, fmul(0, a) == 0,
{
    lemma_q_pos();
}

/// `(a mod q) * b` and `a * b` agree in the field, on both sides, and so on.
pub proof fn lemma_fmod(a: int, b: int)
    ensures
        fmul(a % Q(), b) == fmul(a, b),
        fmul(b, a % Q()) == fmul(b, a),
        fadd(a % Q(), b) == fadd(a, b),
        fadd(b, a % Q()) == fadd(b, a),
        fsub(a % Q(), b) == fsub(a, b),
        fsub(b, a % Q()) == fsub(b, a),
{
    lemma_mod_noops(a, b);
    lemma_mod_noops(b, a);
}

/// `(-a) b == -(a b)`.
pub proof fn lemma_fneg_mul(a: int, b: int)
    ensures fmul(fneg(a), b) == fneg(fmul(a, b)), fmul(b, fneg(a)) == fneg(fmul(a, b)),
{
    lemma_q_pos();
    lemma_mod_noops(-a, b);
    lemma_mod_noops(b, -a);
    lemma_mul_unary_negation(a, b);
    lemma_mul_is_commutative(a, b);
    lemma_mul_is_commutative(-a, b);
    lemma_sub_mod_noop(0, a * b, Q());
}

/// `(q - 1) a == -a`.
pub proof fn lemma_fmul_m1(a: int)
    ensures fmul(Q() - 1, a) == fneg(a), fmul(a, Q() - 1) == fneg(a),
{
    lemma_q_pos();
    lemma_mul_is_distributive_sub_other_way(a, Q(), 1);
    lemma_mul_is_commutative(a, Q() - 1);
    lemma_mod_multiples_vanish(a, -a, Q());
}

/// `a + (-b) == a - b`.
pub proof fn lemma_fadd_fneg(a: int, b: int)
    ensures fadd(a, fneg(b)) == fsub(a, b),
{
    lemma_mod_noops(a, -b);
}

/// `(a + b) + (a - b) == 2 a` and `(a + b) - (a - b) == 2 b`.
pub proof fn lemma_bfly_sum(a: int, b: int)
    ensures fadd(fadd(a, b), fsub(a, b)) == fmul(2, a), fsub(fadd(a, b), fsub(a, b)) == fmul(2, b),
{
    lemma_q_pos();
    lemma_add_mod_noop(a + b, a - b, Q());
    lemma_sub_mod_noop(a + b, a - b, Q());
}

/// `((a + b) + c) + d == (a + c) + (b + d)`.
pub proof fn lemma_fadd_4(a: int, b: int, c: int, d: int)
    ensures fadd(fadd(fadd(a, b), c), d) == fadd(fadd(a, c), fadd(b, d)),
{
    lemma_q_pos();
    lemma_mod_noops(a + b, c);
    lemma_mod_noops(a + b + c, d);
    lemma_add_mod_noop(a + c, b + d, Q());
}

/// `(a - b) + (c - d) == (a + c) - (b + d)`.
pub proof fn lemma_fsub_4(a: int, b: int, c: int, d: int)
    ensures fadd(fsub(a, b), fsub(c, d)) == fsub(fadd(a, c), fadd(b, d)),
{
    lemma_q_pos();
    lemma_add_mod_noop(a - b, c - d, Q());
    lemma_sub_mod_noop(a + c, b + d, Q());
}

/// `(a - b) + b == a` for canonical `a`.
pub proof fn lemma_fsub_add(a: int, b: int)
    requires canon(a),
    ensures fadd(fsub(a, b), b) == a,
{
    lemma_mod_noops(a - b, b);
    lemma_canon_mod(a);
}

/// `b + (a - b) == a` for canonical `a`.
pub proof fn lemma_add_fsub(a: int, b: int)
    requires canon(a),
    ensures fadd(b, fsub(a, b)) == a,
{
    lemma_mod_noops(b, a - b);
    lemma_canon_mod(a);
}

/// A nonzero product has nonzero factors; a product of nonzero values is nonzero.
pub proof fn lemma_fmul_nonzero(a: int, b: int)
    requires canon(a), canon(b), a != 0, b != 0,
    ensures fmul(a, b) != 0,
{
    lemma_q_pos();
    axiom_fermat_q(a);
    let ai = fpow(a, (Q() - 2) as nat);
    // b == ai (a b), so a b == 0 gives b == 0.
    lemma_fmul_assoc(ai, a, b);
    lemma_fmul_comm(ai, a);
    assert(fmul(a, ai) == 1) by {
        lemma_mod_noops(a, ai);
    }
    lemma_fmul_one(b);
    lemma_fmul_zero(ai);
}

/// If `x y == 1` then `y` is nonzero, and `a == b` follows from `x a == x b`.
pub proof fn lemma_fmul_cancel(x: int, y: int, a: int, b: int)
    requires fmul(x, y) == 1, canon(a), canon(b), fmul(x, a) == fmul(x, b),
    ensures a == b,
{
    lemma_fmul_assoc(y, x, a);
    lemma_fmul_assoc(y, x, b);
    lemma_fmul_comm(y, x);
    lemma_fmul_one(a);
    lemma_fmul_one(b);
}

// ---------------------------------------------------------------------------
// Powers.
// ---------------------------------------------------------------------------

pub proof fn lemma_fpow_canon(a: int, e: nat)
    ensures canon(fpow(a, e)),
{
    lemma_q_pos();
    if e > 0 {
        lemma_canon_ops(a, fpow(a, (e - 1) as nat));
    }
}

pub proof fn lemma_fpow_0_1(a: int)
    ensures fpow(a, 0) == 1, fpow(a, 1) == a % Q(),
{
    lemma_q_pos();
    assert(1int % Q() == 1);
    assert(fpow(a, 0) == 1);
    assert(fpow(a, 1) == fmul(a, fpow(a, 0)));
    assert(fmul(a, 1) == a % Q());
}

pub proof fn lemma_fpow_add(a: int, m: nat, n: nat)
    ensures fpow(a, m + n) == fmul(fpow(a, m), fpow(a, n)),
    decreases m,
{
    lemma_q_pos();
    if m == 0 {
        lemma_fpow_canon(a, n);
        lemma_fmul_one(fpow(a, n));
    } else {
        lemma_fpow_add(a, (m - 1) as nat, n);
        assert(fpow(a, m + n) == fmul(a, fpow(a, (m - 1 + n) as nat)));
        lemma_fmul_assoc(a, fpow(a, (m - 1) as nat), fpow(a, n));
    }
}

pub proof fn lemma_fpow_mul(a: int, m: nat, n: nat)
    ensures fpow(a, m * n) == fpow(fpow(a, m), n),
    decreases n,
{
    lemma_q_pos();
    if n == 0 {
        assert(m * n == 0) by (nonlinear_arith) requires n == 0;
        assert(fpow(a, 0) == 1int % Q());
    } else {
        let n1 = (n - 1) as nat;
        lemma_fpow_mul(a, m, n1);
        assert(m * n == m * n1 + m) by (nonlinear_arith)
            requires n == n1 + 1;
        lemma_fpow_add(a, m * n1, m);
        lemma_fmul_comm(fpow(a, m * n1), fpow(a, m));
        assert(fpow(fpow(a, m), n) == fmul(fpow(a, m), fpow(fpow(a, m), n1)));
    }
}

pub proof fn lemma_fpow_fmul(a: int, b: int, n: nat)
    ensures fpow(fmul(a, b), n) == fmul(fpow(a, n), fpow(b, n)),
    decreases n,
{
    lemma_q_pos();
    if n == 0 {
        assert(1int % Q() == 1);
        assert(fmul(1, 1) == 1);
    } else {
        let n1 = (n - 1) as nat;
        lemma_fpow_fmul(a, b, n1);
        lemma_fmul_4(a, b, fpow(a, n1), fpow(b, n1));
        assert(fpow(fmul(a, b), n) == fmul(fmul(a, b), fpow(fmul(a, b), n1)));
        assert(fpow(a, n) == fmul(a, fpow(a, n1)));
        assert(fpow(b, n) == fmul(b, fpow(b, n1)));
    }
}

pub proof fn lemma_fpow_mod(a: int, n: nat)
    ensures fpow(a % Q(), n) == fpow(a, n),
    decreases n,
{
    if n > 0 {
        lemma_fpow_mod(a, (n - 1) as nat);
        lemma_fmod(a, fpow(a, (n - 1) as nat));
    }
}

pub proof fn lemma_fpow_of_one(n: nat)
    ensures fpow(1, n) == 1,
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_fpow_of_one((n - 1) as nat);
    }
}

pub proof fn lemma_fpow_of_zero(n: nat)
    requires n > 0,
    ensures fpow(0, n) == 0,
{
    lemma_q_pos();
}

/// `(-1)^n` is `1` for even `n` and `-1` for odd `n`.
pub proof fn lemma_fpow_m1(n: nat)
    ensures fpow(Q() - 1, n) == (if n % 2 == 0 { 1 } else { Q() - 1 }),
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_fpow_m1((n - 1) as nat);
        lemma_fmul_m1(fpow(Q() - 1, (n - 1) as nat));
    }
}

/// `(x^{m})^{-1}`: if `u v == 1` then `u^n v^n == 1`.
pub proof fn lemma_fpow_inv(u: int, v: int, n: nat)
    requires fmul(u, v) == 1,
    ensures fmul(fpow(u, n), fpow(v, n)) == 1,
{
    lemma_fpow_fmul(u, v, n);
    lemma_fpow_of_one(n);
}

/// If `u v == 1` and `u^n == -1` then `v^n == -1`.
pub proof fn lemma_fpow_inv_m1(u: int, v: int, n: nat)
    requires fmul(u, v) == 1, fpow(u, n) == Q() - 1,
    ensures fpow(v, n) == Q() - 1,
{
    lemma_q_pos();
    lemma_fpow_inv(u, v, n);
    lemma_fpow_canon(v, n);
    lemma_fmul_m1(fpow(v, n));
    lemma_fmul_m1(1);
    lemma_fmul_cancel(Q() - 1, Q() - 1, fpow(v, n), Q() - 1);
}

/// If `x^n == 1` for some `n > 0`, every power of `x` is nonzero.
pub proof fn lemma_fpow_nonzero(x: int, n: nat, e: nat)
    requires n > 0, fpow(x, n) == 1,
    ensures fpow(x, e) != 0,
{
    lemma_q_pos();
    lemma_fpow_mul(x, n, e);
    lemma_fpow_of_one(e);
    assert(n * e == e + (n - 1) * e) by (nonlinear_arith)
        requires n > 0;
    lemma_fpow_add(x, e, ((n - 1) * e) as nat);
    lemma_fmul_zero(fpow(x, ((n - 1) * e) as nat));
}

// ---------------------------------------------------------------------------
// Sums.
// ---------------------------------------------------------------------------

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
        assert(fsum(a + b, f) == fadd(fsum(a + b1, f), f((a + b1) as int)));
        assert(fsum(b, g) == fadd(fsum(b1, g), g(b1 as int)));
        lemma_fadd_assoc(fsum(a, f), fsum(b1, g), g(b1 as int));
    }
}

pub proof fn lemma_fsum_parity(m: nat, f: spec_fn(int) -> int, ge: spec_fn(int) -> int, go: spec_fn(int) -> int)
    requires
        forall|i: int| 0 <= i < m ==> #[trigger] ge(i) == f(2 * i),
        forall|i: int| 0 <= i < m ==> #[trigger] go(i) == f(2 * i + 1),
    ensures fsum(2 * m, f) == fadd(fsum(m, ge), fsum(m, go)),
    decreases m,
{
    if m == 0 {
    } else {
        let m1 = (m - 1) as nat;
        lemma_fsum_parity(m1, f, ge, go);
        let i1 = m1 as int;
        assert(fsum(2 * m, f) == fadd(fsum((2 * m1 + 1) as nat, f), f(2 * i1 + 1)));
        assert(fsum((2 * m1 + 1) as nat, f) == fadd(fsum(2 * m1, f), f(2 * i1)));
        assert(ge(i1) == f(2 * i1));
        assert(go(i1) == f(2 * i1 + 1));
        lemma_fadd_4(fsum(m1, ge), fsum(m1, go), f(2 * i1), f(2 * i1 + 1));
    }
}

pub proof fn lemma_fsum_scale(n: nat, k: int, f: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) == fmul(k, f(i)),
    ensures fsum(n, h) == fmul(k, fsum(n, f)),
    decreases n,
{
    if n == 0 {
        lemma_fmul_zero(k);
    } else {
        let n1 = (n - 1) as nat;
        lemma_fsum_scale(n1, k, f, h);
        lemma_fmul_dist_add(k, fsum(n1, f), f(n1 as int));
    }
}

pub proof fn lemma_fsum_add(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) == fadd(f(i), g(i)),
    ensures fsum(n, h) == fadd(fsum(n, f), fsum(n, g)),
    decreases n,
{
    if n > 0 {
        let n1 = (n - 1) as nat;
        lemma_fsum_add(n1, f, g, h);
        lemma_q_pos();
        // ((F + G) + (f + g)) == ((F + f) + (G + g)).
        lemma_fadd_assoc(fadd(fsum(n1, f), fsum(n1, g)), f(n1 as int), g(n1 as int));
        lemma_fadd_4(fsum(n1, f), fsum(n1, g), f(n1 as int), g(n1 as int));
    }
}

pub proof fn lemma_fsum_sub(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) == fsub(f(i), g(i)),
    ensures fsum(n, h) == fsub(fsum(n, f), fsum(n, g)),
    decreases n,
{
    lemma_q_pos();
    if n == 0 {
        assert(fsub(0, 0) == 0);
    } else {
        let n1 = (n - 1) as nat;
        lemma_fsum_sub(n1, f, g, h);
        lemma_fsub_4(fsum(n1, f), fsum(n1, g), f(n1 as int), g(n1 as int));
    }
}

pub proof fn lemma_fsum_zero(n: nat, f: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] f(i) == 0,
    ensures fsum(n, f) == 0,
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_fsum_zero((n - 1) as nat, f);
    }
}

// ---------------------------------------------------------------------------
// Polynomial evaluation.
// ---------------------------------------------------------------------------

/// All entries are canonical.
pub open spec fn canon_seq(s: Seq<int>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> canon(#[trigger] s[i])
}

/// The zero sequence of length `n`.
pub open spec fn zeros(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| 0int)
}

/// The term function of `peval`.
pub open spec fn pterm(p: Seq<int>, x: int) -> spec_fn(int) -> int {
    |i: int| fmul(p[i], fpow(x, i as nat))
}

pub proof fn lemma_peval_def(p: Seq<int>, x: int)
    ensures peval(p, x) == fsum(p.len(), pterm(p, x)),
{
    lemma_fsum_ext(p.len(), |i: int| fmul(p[i], fpow(x, i as nat)), pterm(p, x));
}

pub proof fn lemma_peval_canon(p: Seq<int>, x: int)
    ensures canon(peval(p, x)),
{
    lemma_fsum_canon(p.len(), |i: int| fmul(p[i], fpow(x, i as nat)));
}

/// Equal coefficients give equal values.
pub proof fn lemma_peval_ext(a: Seq<int>, b: Seq<int>, x: int)
    requires a.len() == b.len(), forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i],
    ensures peval(a, x) == peval(b, x),
{
    assert(a =~= b);
}

pub proof fn lemma_peval_zeros(n: nat, x: int)
    ensures peval(zeros(n), x) == 0,
{
    lemma_peval_def(zeros(n), x);
    assert forall|i: int| 0 <= i < n implies #[trigger] pterm(zeros(n), x)(i) == 0 by {
        lemma_fmul_zero(fpow(x, i as nat));
    }
    lemma_fsum_zero(n, pterm(zeros(n), x));
}

/// A single coefficient: `peval([c], x) == c`.
pub proof fn lemma_peval_one(p: Seq<int>, x: int)
    requires p.len() == 1, canon(p[0]),
    ensures peval(p, x) == p[0],
{
    lemma_peval_def(p, x);
    lemma_fpow_0_1(x);
    lemma_fmul_one(p[0]);
    lemma_fadd_zero(p[0]);
    assert(fsum(1, pterm(p, x)) == fadd(fsum(0, pterm(p, x)), pterm(p, x)(0)));
}

/// `peval(a + b, x) == peval(a, x) + x^{|a|} peval(b, x)`.
pub proof fn lemma_peval_concat(a: Seq<int>, b: Seq<int>, x: int)
    ensures peval(a + b, x) == fadd(peval(a, x), fmul(fpow(x, a.len()), peval(b, x))),
{
    let c = a + b;
    let n = a.len();
    let fc = pterm(c, x);
    let g = |i: int| fc(n + i);
    lemma_peval_def(c, x);
    lemma_peval_def(a, x);
    lemma_peval_def(b, x);
    lemma_fsum_split(n, b.len(), fc, g);
    lemma_fsum_ext(n, fc, pterm(a, x));
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] g(i) == fmul(fpow(x, n), pterm(b, x)(i)) by {
        lemma_fpow_add(x, n, i as nat);
        lemma_fmul_left_comm(b[i], fpow(x, n), fpow(x, i as nat));
        assert(c[n + i] == b[i]);
        assert((n + i) as nat == n + i as nat);
    }
    lemma_fsum_scale(b.len(), fpow(x, n), pterm(b, x), g);
}

/// Trailing zeros do not change the value.
pub proof fn lemma_peval_pad(a: Seq<int>, b: Seq<int>, x: int)
    requires
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
        forall|i: int| a.len() <= i < b.len() ==> #[trigger] b[i] == 0,
    ensures peval(b, x) == peval(a, x),
{
    let z = zeros((b.len() - a.len()) as nat);
    assert(b =~= a + z);
    lemma_peval_concat(a, z, x);
    lemma_peval_zeros(z.len(), x);
    lemma_fmul_zero(fpow(x, a.len()));
    lemma_peval_canon(a, x);
    lemma_fadd_zero(peval(a, x));
}

/// Leading zeros multiply by a power of `x`.
pub proof fn lemma_peval_shift(m: nat, a: Seq<int>, x: int)
    ensures peval(zeros(m) + a, x) == fmul(fpow(x, m), peval(a, x)),
{
    lemma_peval_concat(zeros(m), a, x);
    lemma_peval_zeros(m, x);
    lemma_q_pos();
    lemma_canon_ops(fpow(x, m), peval(a, x));
    lemma_fadd_zero(fmul(fpow(x, m), peval(a, x)));
}

/// Pointwise sum.
pub proof fn lemma_peval_add(a: Seq<int>, b: Seq<int>, c: Seq<int>, x: int)
    requires
        a.len() == c.len(), b.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] == fadd(a[i], b[i]),
    ensures peval(c, x) == fadd(peval(a, x), peval(b, x)),
{
    lemma_peval_def(a, x);
    lemma_peval_def(b, x);
    lemma_peval_def(c, x);
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] pterm(c, x)(i) == fadd(pterm(a, x)(i), pterm(b, x)(i)) by {
        lemma_fmul_comm(fadd(a[i], b[i]), fpow(x, i as nat));
        lemma_fmul_dist_add(fpow(x, i as nat), a[i], b[i]);
        lemma_fmul_comm(a[i], fpow(x, i as nat));
        lemma_fmul_comm(b[i], fpow(x, i as nat));
    }
    lemma_fsum_add(c.len(), pterm(a, x), pterm(b, x), pterm(c, x));
}

/// Pointwise difference.
pub proof fn lemma_peval_sub(a: Seq<int>, b: Seq<int>, c: Seq<int>, x: int)
    requires
        a.len() == c.len(), b.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] == fsub(a[i], b[i]),
    ensures peval(c, x) == fsub(peval(a, x), peval(b, x)),
{
    lemma_peval_def(a, x);
    lemma_peval_def(b, x);
    lemma_peval_def(c, x);
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] pterm(c, x)(i) == fsub(pterm(a, x)(i), pterm(b, x)(i)) by {
        lemma_fmul_comm(fsub(a[i], b[i]), fpow(x, i as nat));
        lemma_fmul_dist_sub(fpow(x, i as nat), a[i], b[i]);
        lemma_fmul_comm(a[i], fpow(x, i as nat));
        lemma_fmul_comm(b[i], fpow(x, i as nat));
    }
    lemma_fsum_sub(c.len(), pterm(a, x), pterm(b, x), pterm(c, x));
}

/// Pointwise scaling.
pub proof fn lemma_peval_scale(a: Seq<int>, c: Seq<int>, k: int, x: int)
    requires
        a.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] == fmul(k, a[i]),
    ensures peval(c, x) == fmul(k, peval(a, x)),
{
    lemma_peval_def(a, x);
    lemma_peval_def(c, x);
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] pterm(c, x)(i) == fmul(k, pterm(a, x)(i)) by {
        lemma_fmul_assoc(k, a[i], fpow(x, i as nat));
    }
    lemma_fsum_scale(c.len(), k, pterm(a, x), pterm(c, x));
}

/// The twist `c[i] = a[i] u^i` gives `c(x) == a(u x)`.
pub proof fn lemma_peval_twist(a: Seq<int>, c: Seq<int>, u: int, x: int)
    requires
        a.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] == fmul(a[i], fpow(u, i as nat)),
    ensures peval(c, x) == peval(a, fmul(u, x)),
{
    lemma_peval_def(a, fmul(u, x));
    lemma_peval_def(c, x);
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] pterm(c, x)(i) == pterm(a, fmul(u, x))(i) by {
        lemma_fpow_fmul(u, x, i as nat);
        lemma_fmul_assoc(a[i], fpow(u, i as nat), fpow(x, i as nat));
    }
    lemma_fsum_ext(c.len(), pterm(c, x), pterm(a, fmul(u, x)));
}

/// Adding a shorter `f` into the front of `a`.
pub proof fn lemma_peval_add_prefix(a: Seq<int>, f: Seq<int>, c: Seq<int>, x: int)
    requires
        f.len() <= a.len(), c.len() == a.len(), canon_seq(a),
        forall|p: int| 0 <= p < f.len() ==> #[trigger] c[p] == fadd(a[p], f[p]),
        forall|p: int| f.len() <= p < c.len() ==> #[trigger] c[p] == a[p],
    ensures peval(c, x) == fadd(peval(a, x), peval(f, x)),
{
    let b = Seq::new(a.len(), |p: int| if p < f.len() { f[p] } else { 0 });
    assert forall|p: int| 0 <= p < c.len() implies #[trigger] c[p] == fadd(a[p], b[p]) by {
        if p >= f.len() {
            lemma_fadd_zero(a[p]);
        }
    }
    lemma_peval_add(a, b, c, x);
    lemma_peval_pad(f, b, x);
}

/// Even and odd coefficients.
pub open spec fn evens(s: Seq<int>) -> Seq<int> {
    Seq::new(s.len() / 2, |i: int| s[2 * i])
}

pub open spec fn odds(s: Seq<int>) -> Seq<int> {
    Seq::new(s.len() / 2, |i: int| s[2 * i + 1])
}

/// `s(x) == evens(s)(x^2) + x odds(s)(x^2)` for even length.
pub proof fn lemma_peval_evenodd(s: Seq<int>, x: int)
    requires s.len() % 2 == 0,
    ensures peval(s, x) == fadd(peval(evens(s), fmul(x, x)), fmul(x, peval(odds(s), fmul(x, x)))),
{
    let m = s.len() / 2;
    let y = fmul(x, x);
    let f = pterm(s, x);
    let ge = pterm(evens(s), y);
    let go = |i: int| fmul(x, pterm(odds(s), y)(i));
    lemma_peval_def(s, x);
    lemma_peval_def(evens(s), y);
    lemma_peval_def(odds(s), y);
    assert forall|i: int| 0 <= i < m implies #[trigger] ge(i) == f(2 * i) by {
        lemma_fpow_fmul(x, x, i as nat);
        lemma_fpow_add(x, i as nat, i as nat);
        assert((2 * i) as nat == i as nat + i as nat);
    }
    assert forall|i: int| 0 <= i < m implies #[trigger] go(i) == f(2 * i + 1) by {
        lemma_fpow_fmul(x, x, i as nat);
        lemma_fpow_add(x, i as nat, i as nat);
        assert((2 * i) as nat == i as nat + i as nat);
        assert(fpow(x, (2 * i + 1) as nat) == fmul(x, fpow(x, (2 * i) as nat)));
        assert(odds(s)[i] == s[2 * i + 1]);
        lemma_fmul_left_comm(s[2 * i + 1], x, fpow(y, i as nat));
    }
    lemma_fsum_parity(m, f, ge, go);
    lemma_fsum_scale(m, x, pterm(odds(s), y), go);
}

// ---------------------------------------------------------------------------
// Roots of unity.
// ---------------------------------------------------------------------------

/// `w` is a primitive `2^k`-th root of unity: `w^{2^k} == 1` and
/// `w^{2^{k-1}} == -1` when `k > 0`.
pub open spec fn is_root(w: int, k: nat) -> bool {
    &&& canon(w)
    &&& fpow(w, p2(k)) == 1
    &&& (k > 0 ==> fpow(w, p2((k - 1) as nat)) == Q() - 1)
}

/// `w^2` is a primitive `2^{k-1}`-th root.
pub proof fn lemma_root_sq(w: int, k: nat)
    requires is_root(w, k), k > 0,
    ensures is_root(fmul(w, w), (k - 1) as nat), fmul(w, w) == fpow(w, 2),
{
    lemma_q_pos();
    let k1 = (k - 1) as nat;
    lemma_canon_ops(w, w);
    lemma_fpow_0_1(w);
    lemma_canon_mod(w);
    assert(fpow(w, 2) == fmul(w, fpow(w, 1)));
    lemma_fpow_mul(w, 2, p2(k1));
    assert(p2(k) == 2 * p2(k1));
    if k1 > 0 {
        lemma_fpow_mul(w, 2, p2((k1 - 1) as nat));
        assert(p2(k1) == 2 * p2((k1 - 1) as nat));
    }
}

/// A root is nonzero, and so are its powers.
pub proof fn lemma_root_nonzero(w: int, k: nat, e: nat)
    requires is_root(w, k),
    ensures fpow(w, e) != 0, w != 0,
{
    lemma_p2_pos(k);
    lemma_fpow_nonzero(w, p2(k), e);
    lemma_fpow_nonzero(w, p2(k), 1);
    lemma_fpow_0_1(w);
    lemma_canon_mod(w);
}

/// `w^{2^j}` for `j <= k` is a primitive `2^{k-j}`-th root.
pub proof fn lemma_root_pow(w: int, k: nat, j: nat)
    requires is_root(w, k), j <= k,
    ensures is_root(fpow(w, p2(j)), (k - j) as nat),
{
    lemma_fpow_canon(w, p2(j));
    lemma_fpow_mul(w, p2(j), p2((k - j) as nat));
    lemma_p2_add(j, (k - j) as nat);
    assert(j + (k - j) as nat == k);
    if k - j > 0 {
        lemma_fpow_mul(w, p2(j), p2((k - j - 1) as nat));
        lemma_p2_add(j, (k - j - 1) as nat);
        assert(j + (k - j - 1) as nat == (k - 1) as nat);
    }
}

/// The inverse of a root is a root.
pub proof fn lemma_root_inv(w: int, v: int, k: nat)
    requires is_root(w, k), canon(v), fmul(w, v) == 1,
    ensures is_root(v, k),
{
    lemma_fpow_inv(w, v, p2(k));
    lemma_fpow_canon(v, p2(k));
    lemma_fmul_one(fpow(v, p2(k)));
    if k > 0 {
        lemma_fpow_inv_m1(w, v, p2((k - 1) as nat));
    }
}

/// `w^d != 1` for `0 < d < 2^{k+1}` when `w^{2^k} == -1`.
pub proof fn lemma_root_order(w: int, k: nat, d: nat)
    requires canon(w), fpow(w, p2(k)) == Q() - 1, 0 < d < 2 * p2(k),
    ensures fpow(w, d) != 1,
    decreases k,
{
    lemma_q_pos();
    if d % 2 == 1 {
        if fpow(w, d) == 1 {
            // (w^d)^{2^k} == 1 but also == (w^{2^k})^d == (-1)^d == -1.
            lemma_fpow_mul(w, d, p2(k));
            lemma_fpow_mul(w, p2(k), d);
            lemma_fpow_of_one(p2(k));
            lemma_fpow_m1(d);
            lemma_mul_is_commutative(d as int, p2(k) as int);
            assert(false);
        }
    } else {
        // d even: k > 0 and w^d == (w^2)^{d/2}.
        assert(k > 0) by {
            if k == 0 {
                assert(p2(0) == 1);
            }
        }
        let k1 = (k - 1) as nat;
        let w2 = fmul(w, w);
        lemma_canon_ops(w, w);
        lemma_fpow_fmul(w, w, p2(k1));
        lemma_fpow_add(w, p2(k1), p2(k1));
        assert(p2(k) == p2(k1) + p2(k1));
        lemma_fpow_fmul(w, w, (d / 2) as nat);
        lemma_fpow_add(w, (d / 2) as nat, (d / 2) as nat);
        assert(d == (d / 2) as nat + (d / 2) as nat);
        lemma_root_order(w2, k1, (d / 2) as nat);
    }
}

/// Powers `w^a` for distinct `a < 2^k` are distinct, for a primitive root `w`.
pub proof fn lemma_root_distinct(w: int, k: nat, a: nat, b: nat)
    requires is_root(w, k), a < p2(k), b < p2(k), a != b,
    ensures fpow(w, a) != fpow(w, b),
    decreases if a > b { 1int } else { 0int },
{
    if a > b {
        lemma_root_distinct(w, k, b, a);
    } else {
        let n = p2(k);
        let d = (b - a) as nat;
        assert(k > 0) by {
            if k == 0 { assert(p2(0) == 1); }
        }
        let k1 = (k - 1) as nat;
        assert(n == 2 * p2(k1));
        lemma_root_order(w, k1, d);
        if fpow(w, a) == fpow(w, b) {
            // w^{n-a} w^a == 1, and w^{n-a} w^b == w^d.
            lemma_fpow_add(w, (n - a) as nat, a);
            lemma_fpow_add(w, (n - a) as nat, b);
            assert((n - a) as nat + b == n + d);
            lemma_fpow_add(w, n, d);
            lemma_fpow_canon(w, d);
            lemma_fmul_one(fpow(w, d));
            assert((n - a) as nat + a == n);
            assert(false);
        }
    }
}

// ---------------------------------------------------------------------------
// The recursive DFT (radix 2, decimation in time).
// ---------------------------------------------------------------------------

/// The radix-2 DFT of `s` with root `u`, defined by the butterfly recursion.
/// Output index `j` is the value at `u^j` (see `lemma_dft_eval`).
pub open spec fn dft(s: Seq<int>, u: int) -> Seq<int>
    decreases s.len(),
{
    if s.len() <= 1 {
        s
    } else {
        let m = s.len() / 2;
        let p = dft(evens(s), fmul(u, u));
        let q = dft(odds(s), fmul(u, u));
        Seq::new(s.len(), |j: int|
            if j < m { fadd(p[j], fmul(fpow(u, j as nat), q[j])) }
            else { fsub(p[j - m], fmul(fpow(u, (j - m) as nat), q[j - m])) })
    }
}

pub proof fn lemma_dft_len(s: Seq<int>, u: int)
    ensures dft(s, u).len() == s.len(),
{
}

/// `-x` squared is `x` squared, and `a + (-x) b == a - x b`.
proof fn lemma_neg_sq(x: int, a: int, b: int)
    requires canon(x),
    ensures
        fmul(fneg(x), fneg(x)) == fmul(x, x),
        fadd(a, fmul(fneg(x), b)) == fsub(a, fmul(x, b)),
{
    lemma_fneg_mul(x, fneg(x));
    lemma_fneg_mul(x, x);
    lemma_fmul_comm(fneg(x), x);
    lemma_canon_ops(x, x);
    assert(fneg(fneg(fmul(x, x))) == fmul(x, x)) by {
        lemma_canon_mod(fmul(x, x));
    }
    lemma_fneg_mul(x, b);
    lemma_fadd_fneg(a, fmul(x, b));
}

/// One output of the evaluation theorem, from the theorem on the two halves.
proof fn lemma_dft_eval_at(s: Seq<int>, u: int, k: nat, j: int)
    requires
        s.len() == p2(k), k > 0, canon_seq(s), is_root(u, k), 0 <= j < s.len(),
        ({
            let m = p2((k - 1) as nat);
            let jj = if j < m { j } else { j - m };
            &&& dft(evens(s), fmul(u, u))[jj] == peval(evens(s), fpow(fmul(u, u), jj as nat))
            &&& dft(odds(s), fmul(u, u))[jj] == peval(odds(s), fpow(fmul(u, u), jj as nat))
        }),
    ensures dft(s, u)[j] == peval(s, fpow(u, j as nat)),
{
    let k1 = (k - 1) as nat;
    let m = p2(k1);
    assert(s.len() == 2 * m);
    let u2 = fmul(u, u);
    let p = dft(evens(s), u2);
    let q = dft(odds(s), u2);
    lemma_peval_evenodd(s, fpow(u, j as nat));
    if j < m {
        lemma_fpow_fmul(u, u, j as nat);
    } else {
        let j1 = (j - m) as nat;
        let x1 = fpow(u, j1);
        lemma_fpow_add(u, m, j1);
        assert(m + j1 == j as nat);
        // u^j == -u^{j1}.
        lemma_fmul_m1(x1);
        lemma_fpow_canon(u, j1);
        lemma_fpow_fmul(u, u, j1);
        lemma_neg_sq(x1, p[j1 as int], q[j1 as int]);
    }
}

/// The DFT evaluates: `dft(s, u)[j] == s(u^j)`.
pub proof fn lemma_dft_eval(s: Seq<int>, u: int, k: nat)
    requires s.len() == p2(k), canon_seq(s), is_root(u, k),
    ensures
        dft(s, u).len() == s.len(),
        forall|j: int| 0 <= j < s.len() ==> #[trigger] dft(s, u)[j] == peval(s, fpow(u, j as nat)),
    decreases k,
{
    lemma_dft_len(s, u);
    if k == 0 {
        assert forall|j: int| 0 <= j < s.len() implies #[trigger] dft(s, u)[j] == peval(s, fpow(u, j as nat)) by {
            lemma_peval_one(s, fpow(u, j as nat));
        }
    } else {
        let k1 = (k - 1) as nat;
        let m = p2(k1);
        let u2 = fmul(u, u);
        lemma_root_sq(u, k);
        lemma_dft_eval(evens(s), u2, k1);
        lemma_dft_eval(odds(s), u2, k1);
        assert forall|j: int| 0 <= j < s.len() implies #[trigger] dft(s, u)[j] == peval(s, fpow(u, j as nat)) by {
            let jj = if j < m { j } else { j - m };
            assert(0 <= jj < m);
            lemma_dft_eval_at(s, u, k, j);
        }
    }
}

/// The value of `dft(s, u)` at any `x`, from the two half transforms.
pub proof fn lemma_dft_split_eval(s: Seq<int>, u: int, x: int, k: nat)
    requires s.len() == p2(k), k > 0,
    ensures ({
        let m = p2((k - 1) as nat);
        let p = dft(evens(s), fmul(u, u));
        let q = dft(odds(s), fmul(u, u));
        let pp = peval(p, x);
        let tp = peval(q, fmul(u, x));
        &&& peval(dft(s, u), x) == fadd(fadd(pp, tp), fmul(fpow(x, m), fsub(pp, tp)))
        &&& canon(pp) && canon(tp)
    }),
{
    let k1 = (k - 1) as nat;
    let m = p2(k1);
    let n = s.len();
    assert(n == 2 * m);
    let u2 = fmul(u, u);
    let p = dft(evens(s), u2);
    let q = dft(odds(s), u2);
    lemma_dft_len(evens(s), u2);
    lemma_dft_len(odds(s), u2);
    let c = dft(s, u);
    let lo = c.subrange(0, m as int);
    let hi = c.subrange(m as int, n as int);
    let t = Seq::new(m, |i: int| fmul(q[i], fpow(u, i as nat)));
    assert(c =~= lo + hi);
    lemma_peval_concat(lo, hi, x);
    assert forall|i: int| 0 <= i < m implies #[trigger] lo[i] == fadd(p[i], t[i]) by {
        lemma_fmul_comm(q[i], fpow(u, i as nat));
    }
    assert forall|i: int| 0 <= i < m implies #[trigger] hi[i] == fsub(p[i], t[i]) by {
        lemma_fmul_comm(q[i], fpow(u, i as nat));
    }
    lemma_peval_add(p, t, lo, x);
    lemma_peval_sub(p, t, hi, x);
    lemma_peval_twist(q, t, u, x);
    lemma_peval_canon(p, x);
    lemma_peval_canon(q, fmul(u, x));
}

/// `(v^j)^m == (-1)^j` when `v^m == -1`.
proof fn lemma_pow_sign(v: int, m: nat, j: nat)
    requires fpow(v, m) == Q() - 1,
    ensures fpow(fpow(v, j), m) == (if j % 2 == 0 { 1 } else { Q() - 1 }),
{
    lemma_fpow_mul(v, j, m);
    lemma_fpow_mul(v, m, j);
    lemma_mul_is_commutative(j as int, m as int);
    lemma_fpow_m1(j);
}

/// `v^{2i} == (v^2)^i` and `u v^{2i+1} == (v^2)^i` when `u v == 1`.
proof fn lemma_pow_halves(u: int, v: int, i: nat)
    requires fmul(u, v) == 1,
    ensures
        fpow(v, 2 * i) == fpow(fmul(v, v), i),
        fmul(u, fpow(v, 2 * i + 1)) == fpow(fmul(v, v), i),
{
    lemma_fpow_fmul(v, v, i);
    lemma_fpow_add(v, i, i);
    assert(2 * i == i + i);
    let x0 = fpow(v, 2 * i);
    assert(fpow(v, 2 * i + 1) == fmul(v, x0));
    lemma_fmul_assoc(u, v, x0);
    lemma_fpow_canon(v, 2 * i);
    lemma_fmul_one(x0);
}

/// The two butterfly outputs, combined with the sign `(-1)^j`.
proof fn lemma_bfly_sign(pp: int, tp: int, sgn: int, j: int)
    requires canon(pp), canon(tp), sgn == (if j % 2 == 0 { 1 } else { Q() - 1 }),
    ensures fadd(fadd(pp, tp), fmul(sgn, fsub(pp, tp))) == (if j % 2 == 0 { fmul(2, pp) } else { fmul(2, tp) }),
{
    lemma_q_pos();
    lemma_canon_ops(pp, tp);
    lemma_bfly_sum(pp, tp);
    if j % 2 == 0 {
        lemma_fmul_one(fsub(pp, tp));
    } else {
        lemma_fmul_m1(fsub(pp, tp));
        lemma_fadd_fneg(fadd(pp, tp), fsub(pp, tp));
    }
}

/// One output of the inverse theorem, from the theorem on the two halves.
proof fn lemma_dft_inv_at(s: Seq<int>, u: int, v: int, k: nat, j: int)
    requires
        s.len() == p2(k), k > 0, canon_seq(s), is_root(u, k), canon(v), fmul(u, v) == 1,
        0 <= j < s.len(),
        peval(dft(evens(s), fmul(u, u)), fpow(fmul(v, v), (j / 2) as nat)) == fmul(p2((k - 1) as nat) as int, evens(s)[j / 2]),
        peval(dft(odds(s), fmul(u, u)), fpow(fmul(v, v), (j / 2) as nat)) == fmul(p2((k - 1) as nat) as int, odds(s)[j / 2]),
    ensures peval(dft(s, u), fpow(v, j as nat)) == fmul(s.len() as int, s[j]),
{
    lemma_q_pos();
    let k1 = (k - 1) as nat;
    let m = p2(k1);
    let n = s.len();
    assert(n == 2 * m);
    let u2 = fmul(u, u);
    let v2 = fmul(v, v);
    let x = fpow(v, j as nat);
    lemma_dft_split_eval(s, u, x, k);
    let pp = peval(dft(evens(s), u2), x);
    let tp = peval(dft(odds(s), u2), fmul(u, x));
    lemma_fpow_inv_m1(u, v, m);
    lemma_pow_sign(v, m, j as nat);
    let i = (j / 2) as nat;
    lemma_pow_halves(u, v, i);
    lemma_bfly_sign(pp, tp, fpow(x, m), j);
    lemma_fmul_assoc(2, m as int, s[j]);
    assert(2 * (m as int) == n as int);
    lemma_fmod(2 * (m as int), s[j]);
    if j % 2 == 0 {
        assert(j as nat == 2 * i);
        assert(evens(s)[i as int] == s[j]);
    } else {
        assert(j as nat == 2 * i + 1);
        assert(odds(s)[i as int] == s[j]);
    }
}

/// The DFT with root `u` inverts, up to the factor `n`, to evaluation at
/// powers of `v = u^{-1}`: `dft(s, u)(v^j) == n s[j]`.
pub proof fn lemma_dft_inv(s: Seq<int>, u: int, v: int, k: nat)
    requires s.len() == p2(k), canon_seq(s), is_root(u, k), canon(v), fmul(u, v) == 1,
    ensures forall|j: int| 0 <= j < s.len() ==> #[trigger] peval(dft(s, u), fpow(v, j as nat)) == fmul(s.len() as int, s[j]),
    decreases k,
{
    lemma_q_pos();
    lemma_dft_len(s, u);
    if k == 0 {
        assert forall|j: int| 0 <= j < s.len() implies #[trigger] peval(dft(s, u), fpow(v, j as nat)) == fmul(s.len() as int, s[j]) by {
            lemma_peval_one(s, fpow(v, j as nat));
            lemma_fmul_one(s[j]);
        }
    } else {
        let k1 = (k - 1) as nat;
        let u2 = fmul(u, u);
        let v2 = fmul(v, v);
        lemma_root_sq(u, k);
        lemma_canon_ops(v, v);
        lemma_fmul_4(u, u, v, v);
        lemma_fmul_4(u, v, u, v);
        lemma_fmul_one(1);
        lemma_dft_inv(evens(s), u2, v2, k1);
        lemma_dft_inv(odds(s), u2, v2, k1);
        assert forall|j: int| 0 <= j < s.len() implies #[trigger] peval(dft(s, u), fpow(v, j as nat)) == fmul(s.len() as int, s[j]) by {
            lemma_dft_inv_at(s, u, v, k, j);
        }
    }
}

// ---------------------------------------------------------------------------
// Bit reversal.
// ---------------------------------------------------------------------------

/// The low `b` bits of `i`, reversed.
pub open spec fn spec_bitrev(i: nat, b: nat) -> nat
    decreases b,
{
    if b == 0 { 0 } else { (if i % 2 == 0 { 0 } else { p2((b - 1) as nat) }) + spec_bitrev(i / 2, (b - 1) as nat) }
}

pub proof fn lemma_bitrev_bound(i: nat, b: nat)
    ensures spec_bitrev(i, b) < p2(b),
    decreases b,
{
    if b > 0 {
        lemma_bitrev_bound(i / 2, (b - 1) as nat);
    }
}

/// The step that the exec loop takes: one more low bit.
pub proof fn lemma_bitrev_step(i: nat, b: nat)
    ensures spec_bitrev(i, b + 1) == 2 * spec_bitrev(i, b) + (i / p2(b)) % 2,
    decreases b,
{
    if b == 0 {
        assert(p2(0) == 1);
        assert(i / 1 == i);
    } else {
        let b1 = (b - 1) as nat;
        lemma_bitrev_step(i / 2, b1);
        lemma_p2_pos(b1);
        lemma_div_denominator(i as int, 2, p2(b1) as int);
        assert(p2(b) == 2 * p2(b1));
        assert(spec_bitrev(i, b + 1) == (if i % 2 == 0 { 0 } else { p2(b) }) + spec_bitrev(i / 2, b));
        assert(spec_bitrev(i, b) == (if i % 2 == 0 { 0 } else { p2(b1) }) + spec_bitrev(i / 2, b1));
        assert(b1 + 1 == b);
    }
}

/// Bit reversal splits: low part `x < 2^t`, high part `y`.
pub proof fn lemma_bitrev_split(x: nat, y: nat, t: nat, u: nat)
    requires x < p2(t),
    ensures spec_bitrev(x + p2(t) * y, t + u) == p2(u) * spec_bitrev(x, t) + spec_bitrev(y, u),
    decreases t,
{
    if t == 0 {
        assert(p2(0) == 1);
        assert(x == 0);
        assert(spec_bitrev(x, t) == 0);
        assert(p2(t) * y == y) by (nonlinear_arith) requires p2(t) == 1;
        assert(p2(u) * spec_bitrev(x, t) == 0) by (nonlinear_arith) requires spec_bitrev(x, t) == 0;
    } else {
        let t1 = (t - 1) as nat;
        let i = x + p2(t) * y;
        assert(p2(t) == 2 * p2(t1));
        let z = p2(t1) * y;
        assert(i == x + 2 * z) by (nonlinear_arith)
            requires p2(t) == 2 * p2(t1), i == x + p2(t) * y, z == p2(t1) * y;
        assert(i % 2 == x % 2 && i / 2 == x / 2 + z) by {
            lemma_fundamental_div_mod(x as int, 2);
            lemma_fundamental_div_mod_converse(i as int, 2, (x / 2 + z) as int, (x % 2) as int);
        }
        assert(x / 2 < p2(t1));
        lemma_bitrev_split(x / 2, y, t1, u);
        assert((t + u - 1) as nat == t1 + u);
        let hi = if x % 2 == 0 { 0 } else { p2((t1 + u) as nat) };
        let lo = if x % 2 == 0 { 0 } else { p2(t1) };
        assert(spec_bitrev(i, t + u) == hi + spec_bitrev(i / 2, (t1 + u) as nat));
        assert(spec_bitrev(x, t) == lo + spec_bitrev(x / 2, t1));
        lemma_p2_add(t1, u);
        let r = spec_bitrev(x / 2, t1) as int;
        assert(hi + p2(u) * r == p2(u) * (lo + r)) by (nonlinear_arith)
            requires p2((t1 + u) as nat) == p2(t1) * p2(u),
                hi == (if x % 2 == 0 { 0 } else { p2((t1 + u) as nat) }),
                lo == (if x % 2 == 0 { 0 } else { p2(t1) });
    }
}

pub proof fn lemma_bitrev_zero(b: nat)
    ensures spec_bitrev(0, b) == 0,
    decreases b,
{
    if b > 0 {
        lemma_bitrev_zero((b - 1) as nat);
        assert(spec_bitrev(0, b) == spec_bitrev(0, (b - 1) as nat));
    }
}

/// Bit reversal is an involution on `[0, 2^b)`.
pub proof fn lemma_bitrev_inv(i: nat, b: nat)
    requires i < p2(b),
    ensures spec_bitrev(spec_bitrev(i, b), b) == i,
    decreases b,
{
    if b > 0 {
        let b1 = (b - 1) as nat;
        assert(p2(b) == 2 * p2(b1));
        assert(i / 2 < p2(b1));
        lemma_bitrev_bound(i / 2, b1);
        lemma_bitrev_inv(i / 2, b1);
        let r = spec_bitrev(i, b);
        let r1 = spec_bitrev(i / 2, b1);
        // r == r1 + 2^{b1} (i % 2), so the split lemma reverses it.
        assert(r == r1 + p2(b1) * (i % 2)) by (nonlinear_arith)
            requires r == (if i % 2 == 0 { 0 } else { p2(b1) }) + r1, i % 2 == 0 || i % 2 == 1;
        lemma_bitrev_split(r1, i % 2, b1, 1);
        assert(b1 + 1 == b);
        assert(p2(1) == 2) by {
            assert(p2(0) == 1);
        }
        assert(spec_bitrev(i % 2, 1) == i % 2) by {
            assert(spec_bitrev(i % 2, 1) == (if (i % 2) % 2 == 0 { 0 } else { p2(0) }) + spec_bitrev((i % 2) / 2, 0));
        }
        assert(2 * spec_bitrev(r1, b1) + i % 2 == i);
    }
}

/// Bit reversal is a bijection on `[0, 2^b)`.
pub proof fn lemma_bitrev_inj(i: nat, j: nat, b: nat)
    requires i < p2(b), j < p2(b), spec_bitrev(i, b) == spec_bitrev(j, b),
    ensures i == j,
{
    lemma_bitrev_inv(i, b);
    lemma_bitrev_inv(j, b);
}

} // verus!
