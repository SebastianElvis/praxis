//! The algebraic identities of the gadgets (DESIGN 3.1) and the integer
//! facts of the G2 subgroup argument (DESIGN 4, step 5).
//!
//! The model of the tower (DESIGN 1):
//! - `F_p2 = F_p[u]/(u^2 + 1)`: a pair `(a0, a1)` is `a0 + a1 u`;
//! - `F_p6 = F_p2[v]/(v^3 - xi)` with `xi = 9 + u`: a triple `(c0, c1, c2)`
//!   is `c0 + c1 v + c2 v^2`;
//! - `F_p12 = F_p6[w]/(w^2 - v)`: a pair `(h0, h1)` is `h0 + h1 w`.
//!
//! Coordinates are `int`. The operations are the exact product formulas
//! over the integers. A circuit relation holds modulo `p`, so the class
//! lemmas take and give congruences: `x ~ y` when `p` divides every
//! coordinate of `x - y`.
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

pub type F2 = (int, int);

pub type F6 = (F2, F2, F2);

pub type F12 = (F6, F6);

// ---------------------------------------------------------------------
// F_p2
// ---------------------------------------------------------------------

pub open spec fn add2(a: F2, b: F2) -> F2 {
    (a.0 + b.0, a.1 + b.1)
}

pub open spec fn sub2(a: F2, b: F2) -> F2 {
    (a.0 - b.0, a.1 - b.1)
}

/// `(a0 + a1 u)(b0 + b1 u)` with `u^2 = -1`. It is opaque: the lemmas
/// below give its ring laws.
#[verifier::opaque]
pub open spec fn mul2(a: F2, b: F2) -> F2 {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// `xi = 9 + u`.
pub open spec fn xi() -> F2 {
    (9, 1)
}

/// `u^2 = -1`, and `mul2` is the product of `a0 + a1 u` and `b0 + b1 u`
/// as polynomials in `u`, reduced by `u^2 = -1`.
pub proof fn lemma_fp2_mul(a: F2, b: F2)
    ensures
        mul2((0, 1), (0, 1)) == (-1int, 0int),
        mul2(a, b) == sub2((a.0 * b.0, a.0 * b.1 + a.1 * b.0), (a.1 * b.1, 0)),
{
    reveal(mul2);
}

/// `F_p2` multiplication is commutative.
pub proof fn lemma_fp2_comm(a: F2, b: F2)
    ensures mul2(a, b) == mul2(b, a),
{
    reveal(mul2);
}

/// `F_p2` multiplication is associative.
pub proof fn lemma_fp2_assoc(a: F2, b: F2, c: F2)
    ensures mul2(mul2(a, b), c) == mul2(a, mul2(b, c)),
{
    reveal(mul2);
    let (a0, a1, b0, b1, c0, c1) = (a.0, a.1, b.0, b.1, c.0, c.1);
    lemma_mul_is_distributive_sub_other_way(c0, a0 * b0, a1 * b1);
    lemma_mul_is_distributive_add_other_way(c1, a0 * b1, a1 * b0);
    lemma_mul_is_distributive_sub_other_way(c1, a0 * b0, a1 * b1);
    lemma_mul_is_distributive_add_other_way(c0, a0 * b1, a1 * b0);
    lemma_mul_is_distributive_sub(a0, b0 * c0, b1 * c1);
    lemma_mul_is_distributive_add(a1, b0 * c1, b1 * c0);
    lemma_mul_is_distributive_add(a0, b0 * c1, b1 * c0);
    lemma_mul_is_distributive_sub(a1, b0 * c0, b1 * c1);
    lemma_mul_is_associative(a0, b0, c0);
    lemma_mul_is_associative(a0, b0, c1);
    lemma_mul_is_associative(a0, b1, c0);
    lemma_mul_is_associative(a0, b1, c1);
    lemma_mul_is_associative(a1, b0, c0);
    lemma_mul_is_associative(a1, b0, c1);
    lemma_mul_is_associative(a1, b1, c0);
    lemma_mul_is_associative(a1, b1, c1);
}

/// `F_p2` multiplication distributes over `+` and `-`.
pub proof fn lemma_fp2_distrib(a: F2, b: F2, c: F2)
    ensures
        mul2(a, add2(b, c)) == add2(mul2(a, b), mul2(a, c)),
        mul2(a, sub2(b, c)) == sub2(mul2(a, b), mul2(a, c)),
{
    reveal(mul2);
    let (a0, a1, b0, b1, c0, c1) = (a.0, a.1, b.0, b.1, c.0, c.1);
    assert(a0 * (b0 + c0) - a1 * (b1 + c1) == (a0 * b0 - a1 * b1) + (a0 * c0 - a1 * c1)) by (nonlinear_arith);
    assert(a0 * (b1 + c1) + a1 * (b0 + c0) == (a0 * b1 + a1 * b0) + (a0 * c1 + a1 * c0)) by (nonlinear_arith);
    assert(a0 * (b0 - c0) - a1 * (b1 - c1) == (a0 * b0 - a1 * b1) - (a0 * c0 - a1 * c1)) by (nonlinear_arith);
    assert(a0 * (b1 - c1) + a1 * (b0 - c0) == (a0 * b1 + a1 * b0) - (a0 * c1 + a1 * c0)) by (nonlinear_arith);
}

/// `1 = (1, 0)` is the unit and `0 = (0, 0)` is absorbing.
pub proof fn lemma_fp2_units(a: F2)
    ensures
        mul2(a, (1, 0)) == a,
        mul2((1, 0), a) == a,
        mul2(a, (0, 0)) == (0int, 0int),
        mul2((0, 0), a) == (0int, 0int),
{
    reveal(mul2);
}

/// `a (b c) = b (a c)`.
pub proof fn lemma_fp2_swap(a: F2, b: F2, c: F2)
    ensures mul2(a, mul2(b, c)) == mul2(b, mul2(a, c)),
{
    lemma_fp2_assoc(a, b, c);
    lemma_fp2_assoc(b, a, c);
    lemma_fp2_comm(a, b);
}

/// The conjugate `a0 - a1 u`. It is multiplicative. As `p = 3 (mod 4)`,
/// it is the Frobenius `x -> x^p` of `F_p2` (used by `psi`).
pub open spec fn conj(a: F2) -> F2 {
    (a.0, -a.1)
}

pub proof fn lemma_fp2_conj(a: F2, b: F2)
    ensures conj(mul2(a, b)) == mul2(conj(a), conj(b)), P() % 4 == 3,
{
    reveal(mul2);
    assert(-(a.0 * b.1 + a.1 * b.0) == a.0 * (-b.1) + (-a.1) * b.0) by (nonlinear_arith);
    assert((-a.1) * (-b.1) == a.1 * b.1) by (nonlinear_arith);
}

// ---------------------------------------------------------------------
// F_p6
// ---------------------------------------------------------------------

pub open spec fn add6(a: F6, b: F6) -> F6 {
    (add2(a.0, b.0), add2(a.1, b.1), add2(a.2, b.2))
}

pub open spec fn sub6(a: F6, b: F6) -> F6 {
    (sub2(a.0, b.0), sub2(a.1, b.1), sub2(a.2, b.2))
}

/// The product in `F_p2[v]/(v^3 - xi)`.
pub open spec fn mul6(a: F6, b: F6) -> F6 {
    (
        add2(mul2(a.0, b.0), mul2(xi(), add2(mul2(a.1, b.2), mul2(a.2, b.1)))),
        add2(add2(mul2(a.0, b.1), mul2(a.1, b.0)), mul2(xi(), mul2(a.2, b.2))),
        add2(add2(mul2(a.0, b.2), mul2(a.1, b.1)), mul2(a.2, b.0)),
    )
}

pub open spec fn zero6() -> F6 {
    ((0, 0), (0, 0), (0, 0))
}

pub open spec fn one6() -> F6 {
    ((1, 0), (0, 0), (0, 0))
}

/// `v` (coordinate 2 of `F_p6` is 1, as `consts::v6`).
pub open spec fn v6() -> F6 {
    ((0, 0), (1, 0), (0, 0))
}

/// `v x = xi x2 + x0 v + x1 v^2`.
pub open spec fn vshift(x: F6) -> F6 {
    (mul2(xi(), x.2), x.0, x.1)
}

pub proof fn lemma_fp6_comm(a: F6, b: F6)
    ensures mul6(a, b) == mul6(b, a),
{
    lemma_fp2_comm(a.0, b.0);
    lemma_fp2_comm(a.0, b.1);
    lemma_fp2_comm(a.0, b.2);
    lemma_fp2_comm(a.1, b.0);
    lemma_fp2_comm(a.1, b.1);
    lemma_fp2_comm(a.1, b.2);
    lemma_fp2_comm(a.2, b.0);
    lemma_fp2_comm(a.2, b.1);
    lemma_fp2_comm(a.2, b.2);
}

/// `1`, `0` and `v` act as expected.
pub proof fn lemma_fp6_basics(x: F6)
    ensures
        mul6(x, one6()) == x,
        mul6(one6(), x) == x,
        mul6(zero6(), x) == zero6(),
        mul6(x, zero6()) == zero6(),
        mul6(v6(), x) == vshift(x),
        mul6(x, v6()) == vshift(x),
{
    lemma_fp2_units(x.0);
    lemma_fp2_units(x.1);
    lemma_fp2_units(x.2);
    lemma_fp2_units(xi());
    lemma_fp2_units((0, 0));
    lemma_fp6_comm(x, one6());
    lemma_fp6_comm(x, zero6());
    lemma_fp6_comm(x, v6());
}

/// `x (v y) = v (x y)`.
pub proof fn lemma_fp6_vshift(x: F6, y: F6)
    ensures mul6(x, vshift(y)) == vshift(mul6(x, y)),
{
    lemma_fp2_swap(x.0, xi(), y.2);
    lemma_fp2_swap(x.1, xi(), y.2);
    lemma_fp2_swap(x.2, xi(), y.2);
    lemma_fp2_distrib(xi(), add2(mul2(x.0, y.2), mul2(x.1, y.1)), mul2(x.2, y.0));
    lemma_fp2_distrib(xi(), mul2(x.0, y.2), mul2(x.1, y.1));
    lemma_fp2_distrib(xi(), mul2(x.1, y.2), mul2(x.2, y.1));
    lemma_fp2_distrib(xi(), mul2(x.1, y.1), mul2(x.2, y.0));
}

/// `F_p6` multiplication is bilinear: `x (y - z) = x y - x z`.
pub proof fn lemma_fp6_sub(x: F6, y: F6, z: F6)
    ensures mul6(x, sub6(y, z)) == sub6(mul6(x, y), mul6(x, z)),
{
    lemma_fp2_distrib(x.0, y.0, z.0);
    lemma_fp2_distrib(x.0, y.1, z.1);
    lemma_fp2_distrib(x.0, y.2, z.2);
    lemma_fp2_distrib(x.1, y.0, z.0);
    lemma_fp2_distrib(x.1, y.1, z.1);
    lemma_fp2_distrib(x.1, y.2, z.2);
    lemma_fp2_distrib(x.2, y.0, z.0);
    lemma_fp2_distrib(x.2, y.1, z.1);
    lemma_fp2_distrib(x.2, y.2, z.2);
    let s = add2(mul2(x.1, y.2), mul2(x.2, y.1));
    let t = add2(mul2(x.1, z.2), mul2(x.2, z.1));
    assert(add2(mul2(x.1, sub2(y.2, z.2)), mul2(x.2, sub2(y.1, z.1))) == sub2(s, t));
    lemma_fp2_distrib(xi(), s, t);
    lemma_fp2_distrib(xi(), mul2(x.2, y.2), mul2(x.2, z.2));
}

// ---------------------------------------------------------------------
// Congruence modulo p
// ---------------------------------------------------------------------

/// `p | x`.
pub open spec fn dp(x: int) -> bool {
    x % P() == 0
}

/// `x ~ 0` in `F_p2`.
pub open spec fn z2(x: F2) -> bool {
    dp(x.0) && dp(x.1)
}

/// `x ~ 0` in `F_p6`: `p` divides each coordinate.
pub open spec fn z6(x: F6) -> bool {
    z2(x.0) && z2(x.1) && z2(x.2)
}

/// `x ~ y` in `F_p6`.
pub open spec fn eq6(x: F6, y: F6) -> bool {
    z6(sub6(x, y))
}

/// `x ~ y` in `F_p12`.
pub open spec fn eq12(x: F12, y: F12) -> bool {
    eq6(x.0, y.0) && eq6(x.1, y.1)
}

proof fn lemma_dp(a: int, b: int, c: int)
    ensures
        dp(a) && dp(b) ==> dp(a + b) && dp(a - b),
        dp(a) ==> dp(c * a) && dp(a * c),
        dp(0),
{
    lemma_q_pos();
    lemma_small_mod(0, P() as nat);
    if dp(a) && dp(b) {
        lemma_add_mod_noop(a, b, P());
        lemma_sub_mod_noop(a, b, P());
    }
    if dp(a) {
        lemma_mul_mod_noop_right(c, a, P());
        lemma_mul_mod_noop_left(a, c, P());
    }
}

proof fn lemma_z2_lin(a: F2, b: F2)
    requires z2(a), z2(b),
    ensures z2(add2(a, b)), z2(sub2(a, b)),
{
    lemma_dp(a.0, b.0, 0);
    lemma_dp(a.1, b.1, 0);
}

/// `b ~ 0` gives `a b ~ 0` in `F_p2`.
proof fn lemma_fp2_zero(a: F2, b: F2)
    requires z2(b),
    ensures z2(mul2(a, b)),
{
    reveal(mul2);
    lemma_dp(b.0, 0, a.0);
    lemma_dp(b.1, 0, a.1);
    lemma_dp(b.1, 0, a.0);
    lemma_dp(b.0, 0, a.1);
    lemma_dp(a.0 * b.0, a.1 * b.1, 0);
    lemma_dp(a.0 * b.1, a.1 * b.0, 0);
}

/// A product with a factor `~ 0` is `~ 0`.
pub proof fn lemma_fp6_zero(x: F6, y: F6)
    requires z6(y),
    ensures z6(mul6(x, y)),
{
    lemma_fp2_zero(x.0, y.0);
    lemma_fp2_zero(x.0, y.1);
    lemma_fp2_zero(x.0, y.2);
    lemma_fp2_zero(x.1, y.0);
    lemma_fp2_zero(x.1, y.1);
    lemma_fp2_zero(x.1, y.2);
    lemma_fp2_zero(x.2, y.0);
    lemma_fp2_zero(x.2, y.1);
    lemma_fp2_zero(x.2, y.2);
    let s = add2(mul2(x.1, y.2), mul2(x.2, y.1));
    lemma_z2_lin(mul2(x.1, y.2), mul2(x.2, y.1));
    lemma_fp2_zero(xi(), s);
    lemma_fp2_zero(xi(), mul2(x.2, y.2));
    lemma_z2_lin(mul2(x.0, y.0), mul2(xi(), s));
    lemma_z2_lin(mul2(x.0, y.1), mul2(x.1, y.0));
    lemma_z2_lin(add2(mul2(x.0, y.1), mul2(x.1, y.0)), mul2(xi(), mul2(x.2, y.2)));
    lemma_z2_lin(mul2(x.0, y.2), mul2(x.1, y.1));
    lemma_z2_lin(add2(mul2(x.0, y.2), mul2(x.1, y.1)), mul2(x.2, y.0));
}

/// `y ~ z` gives `x y ~ x z`.
pub proof fn lemma_fp6_cong(x: F6, y: F6, z: F6)
    requires eq6(y, z),
    ensures eq6(mul6(x, y), mul6(x, z)),
{
    lemma_fp6_zero(x, sub6(y, z));
    lemma_fp6_sub(x, y, z);
}

/// `~ 0` is closed under `+` and `-`.
pub proof fn lemma_z6_lin(x: F6, y: F6)
    requires z6(x), z6(y),
    ensures z6(add6(x, y)), z6(sub6(x, y)),
{
    lemma_z2_lin(x.0, y.0);
    lemma_z2_lin(x.1, y.1);
    lemma_z2_lin(x.2, y.2);
}

pub proof fn lemma_z6_zero()
    ensures z6(zero6()),
{
    lemma_dp(0, 0, 0);
}

// ---------------------------------------------------------------------
// F_p12 and the classes (DESIGN 3.1)
// ---------------------------------------------------------------------

/// `(a0 + a1 w)(b0 + b1 w)` with `w^2 = v`.
pub open spec fn mul12(a: F12, b: F12) -> F12 {
    (add6(mul6(a.0, b.0), mul6(v6(), mul6(a.1, b.1))), add6(mul6(a.0, b.1), mul6(a.1, b.0)))
}

/// The element `t + w` of the class `t`.
pub open spec fn cls(t: F6) -> F12 {
    (t, one6())
}

/// The element `s` of `F_p6`, inside `F_p12`.
pub open spec fn emb(s: F6) -> F12 {
    (s, zero6())
}

pub open spec fn neg6(x: F6) -> F6 {
    sub6(zero6(), x)
}

/// Helper: `(t1 + w)(t2 + w) = (t1 t2 + v) + (t1 + t2) w` and
/// `s (t3 + w) = s t3 + s w`.
proof fn lemma_cls_products(t1: F6, t2: F6, s: F6, t3: F6)
    ensures
        mul12(cls(t1), cls(t2)) == (add6(mul6(t1, t2), v6()), add6(t1, t2)),
        mul12(emb(s), cls(t3)) == (mul6(t3, s), s),
{
    lemma_fp6_basics(t1);
    lemma_fp6_basics(t2);
    lemma_fp6_basics(s);
    lemma_fp6_basics(t3);
    lemma_fp6_basics(one6());
    lemma_fp6_basics(zero6());
    lemma_fp6_comm(s, t3);
    assert(vshift(one6()) == v6());
    assert(vshift(zero6()) == zero6());
    assert(add6(s, zero6()) == s);
    assert(add6(mul6(t3, s), zero6()) == mul6(t3, s));
}

/// Helper for the degenerate cases. Let `s = a + b ~ 0` and `c s ~ n + k`,
/// where `n = d b` and `m = d a`. Then `m ~ k`.
proof fn lemma_degenerate(a: F6, b: F6, c: F6, d: F6, k: F6)
    requires
        z6(add6(a, b)),
        eq6(mul6(c, add6(a, b)), add6(mul6(d, b), k)),
    ensures eq6(mul6(d, a), k),
{
    let s = add6(a, b);
    let (n, m) = (mul6(d, b), mul6(d, a));
    // n + k ~ 0.
    lemma_fp6_zero(c, s);
    lemma_z6_lin(mul6(c, s), sub6(mul6(c, s), add6(n, k)));
    assert(sub6(mul6(c, s), sub6(mul6(c, s), add6(n, k))) == add6(n, k));
    // b ~ -a, so n ~ -m.
    assert(sub6(b, neg6(a)) == s);
    lemma_fp6_cong(d, b, neg6(a));
    lemma_fp6_sub(d, zero6(), a);
    lemma_fp6_basics(d);
    // m - k = -((n + k) - (n - (-m))).
    let e = sub6(add6(n, k), sub6(n, neg6(m)));
    lemma_z6_lin(add6(n, k), sub6(n, neg6(m)));
    lemma_z6_zero();
    lemma_z6_lin(zero6(), e);
    assert(sub6(m, k) == sub6(zero6(), e));
}

/// Class product (gadget `cls_enforce_mul`). If `t3 (t1 + t2) ~ t1 t2 + v`,
/// then `(t1 + w)(t2 + w) ~ (t1 + t2)(t3 + w)`. If also `t1 + t2 ~ 0`,
/// then `t1^2 ~ v`. That is impossible, because `v` is not a square in
/// `F_p6` (a paper fact).
pub proof fn lemma_cls_mul(t1: F6, t2: F6, t3: F6)
    requires eq6(mul6(t3, add6(t1, t2)), add6(mul6(t1, t2), v6())),
    ensures
        eq12(mul12(cls(t1), cls(t2)), mul12(emb(add6(t1, t2)), cls(t3))),
        z6(add6(t1, t2)) ==> eq6(mul6(t1, t1), v6()),
{
    let s = add6(t1, t2);
    lemma_cls_products(t1, t2, s, t3);
    // (t1 t2 + v) - t3 s = 0 - (t3 s - (t1 t2 + v)).
    lemma_z6_zero();
    lemma_z6_lin(zero6(), sub6(mul6(t3, s), add6(mul6(t1, t2), v6())));
    assert(sub6(add6(mul6(t1, t2), v6()), mul6(t3, s)) == sub6(
        zero6(),
        sub6(mul6(t3, s), add6(mul6(t1, t2), v6())),
    ));
    assert(sub6(s, s) == zero6());
    if z6(s) {
        lemma_degenerate(t1, t2, t3, t1, v6());
    }
}

/// Class square (gadget `cls_sq`). If `t' (2t) ~ t^2 + v`, then
/// `(t + w)^2 ~ (2t)(t' + w)`, and `t` is not `~ 0`.
pub proof fn lemma_cls_sq(t: F6, t2: F6)
    requires eq6(mul6(t2, add6(t, t)), add6(mul6(t, t), v6())),
    ensures
        eq12(mul12(cls(t), cls(t)), mul12(emb(add6(t, t)), cls(t2))),
        !z6(t),
{
    let s = add6(t, t);
    lemma_cls_products(t, t, s, t2);
    lemma_z6_zero();
    lemma_z6_lin(zero6(), sub6(mul6(t2, s), add6(mul6(t, t), v6())));
    assert(sub6(add6(mul6(t, t), v6()), mul6(t2, s)) == sub6(
        zero6(),
        sub6(mul6(t2, s), add6(mul6(t, t), v6())),
    ));
    assert(sub6(s, s) == zero6());
    if z6(t) {
        // Then 2t ~ 0 and t^2 ~ 0, so v ~ 0. But p does not divide 1.
        lemma_z6_lin(t, t);
        lemma_fp6_zero(t2, s);
        lemma_fp6_zero(t, t);
        let (a, b) = (mul6(t2, s), mul6(t, t));
        let d = sub6(a, add6(b, v6()));
        lemma_z6_lin(a, d);
        lemma_z6_lin(sub6(a, d), b);
        assert(sub6(sub6(a, d), b) == v6());
        lemma_q_pos();
        lemma_small_mod(1, P() as nat);
    }
}

/// Line pair (gadget `cls_line_pair`). If `sigma (ba + bc) ~ 1 + bc (ba v)`,
/// then `(1 + ba w)(1 + bc w) ~ (ba + bc)(sigma + w)`. If also
/// `ba + bc ~ 0`, then `(ba v) ba ~ 1`, so `v` is a square. That is
/// impossible (a paper fact).
pub proof fn lemma_line_pair(ba: F6, bc: F6, sigma: F6)
    requires eq6(mul6(sigma, add6(ba, bc)), add6(one6(), mul6(bc, mul6(ba, v6())))),
    ensures
        eq12(mul12((one6(), ba), (one6(), bc)), mul12(emb(add6(ba, bc)), cls(sigma))),
        z6(add6(ba, bc)) ==> eq6(mul6(mul6(ba, v6()), ba), one6()),
{
    let s = add6(ba, bc);
    let x = mul6(ba, v6());
    let k = add6(one6(), mul6(bc, x));
    lemma_cls_products(ba, bc, s, sigma);
    lemma_fp6_basics(one6());
    lemma_fp6_basics(ba);
    lemma_fp6_basics(bc);
    lemma_fp6_basics(mul6(ba, bc));
    lemma_fp6_vshift(bc, ba);
    lemma_fp6_comm(ba, bc);
    // v (ba bc) = bc (ba v).
    assert(mul6(v6(), mul6(ba, bc)) == mul6(bc, x));
    assert(mul12((one6(), ba), (one6(), bc)) == (k, s));
    lemma_z6_zero();
    lemma_z6_lin(zero6(), sub6(mul6(sigma, s), k));
    assert(sub6(k, mul6(sigma, s)) == sub6(zero6(), sub6(mul6(sigma, s), k)));
    assert(sub6(s, s) == zero6());
    if z6(s) {
        lemma_fp6_comm(bc, x);
        assert(add6(mul6(x, bc), one6()) == k);
        lemma_degenerate(ba, bc, sigma, x, one6());
    }
}

/// Inverse class (DESIGN 3.1): `(g + w)(-g + w) = v - g^2` lies in `F_p6`,
/// so the class of `(g + w)^-1` is `-g`.
pub proof fn lemma_cls_inv(g: F6)
    ensures mul12(cls(g), cls(neg6(g))) == emb(sub6(v6(), mul6(g, g))),
{
    lemma_cls_products(g, neg6(g), g, g);
    lemma_fp6_sub(g, zero6(), g);
    lemma_fp6_basics(g);
    assert(add6(mul6(g, neg6(g)), v6()) == sub6(v6(), mul6(g, g)));
}

// ---------------------------------------------------------------------
// The G2 subgroup argument (DESIGN 4, step 5)
// ---------------------------------------------------------------------

/// `Z[psi]/(psi^2 - t psi + p)`: a pair `(c0, c1)` is `c0 + c1 psi`.
pub open spec fn pmul(a: (int, int), b: (int, int), t: int, p: int) -> (int, int) {
    (a.0 * b.0 - p * a.1 * b.1, a.0 * b.1 + a.1 * b.0 + t * a.1 * b.1)
}

/// `a = 6x + 2 + p - t p` of DESIGN 4, step 5.
pub open spec fn phi_a(x: int, t: int, p: int) -> int {
    6 * x + 2 + p - t * p
}

/// `b = 1 - t + t^2 - p` of DESIGN 4, step 5.
pub open spec fn phi_b(t: int, p: int) -> int {
    1 - t + t * t - p
}

/// With `psi^2 = t psi - p`: `psi^3 = (t^2 - p) psi - t p`,
/// `phi = [6x + 2] + psi - psi^2 + psi^3 = a + b psi`, and
/// `(a + b t - b psi)(a + b psi) = N = a^2 + a b t + b^2 p`.
pub proof fn lemma_psi_identities(x: int, t: int, p: int)
    ensures
        pmul((0, 1), (0, 1), t, p) == (-p, t),
        pmul((0, 1), (-p, t), t, p) == (-t * p, t * t - p),
        (6 * x + 2) + 0 - (-p) + (-t * p) == phi_a(x, t, p),
        0 + 1 - t + (t * t - p) == phi_b(t, p),
        pmul((phi_a(x, t, p) + phi_b(t, p) * t, -phi_b(t, p)), (phi_a(x, t, p), phi_b(t, p)), t, p) == (
            phi_a(x, t, p) * phi_a(x, t, p) + phi_a(x, t, p) * phi_b(t, p) * t + phi_b(t, p) * phi_b(t, p) * p,
            0int,
        ),
{
    let a = phi_a(x, t, p);
    let b = phi_b(t, p);
    assert((a + b * t) * a - p * (-b) * b == a * a + a * b * t + b * b * p) by (nonlinear_arith);
    assert((a + b * t) * b + (-b) * a + t * (-b) * b == 0) by (nonlinear_arith);
    assert(-(p * 1 * 1) == -p) by (nonlinear_arith);
    assert(t * 1 * 1 == t) by (nonlinear_arith);
    assert(0 * (-p) - p * 1 * t == -t * p) by (nonlinear_arith);
    assert(0 * t + 1 * (-p) + t * 1 * t == t * t - p) by (nonlinear_arith);
}

/// The BN parameter `x`.
pub open spec fn bn_x() -> int {
    4965661367192848881
}

/// The trace `t = p + 1 - r` of the Frobenius of `E`.
pub open spec fn trace() -> int {
    P() + 1 - Q()
}

/// `N = a^2 + a b t + b^2 p` of DESIGN 4, step 5.
pub open spec fn subgroup_n() -> int {
    let (a, b) = (phi_a(bn_x(), trace(), P()), phi_b(trace(), P()));
    a * a + a * b * trace() + b * b * P()
}

/// `#E'(F_p2) = r (2p - r)`.
pub open spec fn n2() -> int {
    Q() * (2 * P() - Q())
}

/// `lambda = 6x + 2 + p - p^2 + p^3` (DESIGN 1).
pub open spec fn lambda() -> int {
    6 * bn_x() + 2 + P() - P() * P() + P() * P() * P()
}

/// `p^6 + 1`, the order of the class group `Q = F_p12^* / F_p6^*`.
pub open spec fn p6_plus_1() -> int {
    P() * P() * P() * P() * P() * P() + 1
}

pub open spec fn gcd(a: nat, b: nat) -> nat
    decreases b,
{
    if b == 0 { a } else { gcd(b, a % b) }
}

/// Every common divisor of `a` and `b` divides `gcd(a, b)`.
pub proof fn lemma_gcd_common(a: nat, b: nat, d: int)
    requires d > 0, (a as int) % d == 0, (b as int) % d == 0,
    ensures (gcd(a, b) as int) % d == 0,
    decreases b,
{
    if b > 0 {
        lemma_fundamental_div_mod(a as int, b as int);
        let k = (a as int) / (b as int);
        lemma_mod_multiples_vanish(-k, a as int, d);
        lemma_fundamental_div_mod(a as int, d);
        lemma_fundamental_div_mod(b as int, d);
        let (ad, bd) = ((a as int) / d, (b as int) / d);
        assert((a as int) % (b as int) == d * (ad - k * bd)) by (nonlinear_arith)
            requires
                a as int == b as int * k + (a as int) % (b as int),
                a as int == d * ad,
                b as int == d * bd;
        lemma_mod_multiples_basic(ad - k * bd, d);
        lemma_mul_is_commutative(d, ad - k * bd);
        lemma_gcd_common(b, a % b, d);
    }
}

/// The integer facts of the soundness argument (DESIGN 1, 3.1, 3.5, 4):
/// - `t - 1 = 6x^2 = p - r`;
/// - `n2 = r (2p - r)` is odd;
/// - `gcd(N, n2) = r`;
/// - `r | lambda`, `r | p^6 + 1`, and `gcd(lambda, (p^6 + 1) / r) = 1`.
pub proof fn lemma_group_facts()
    ensures
        trace() - 1 == 6 * bn_x() * bn_x(),
        n2() % 2 == 1,
        subgroup_n() > 0,
        gcd(subgroup_n() as nat, n2() as nat) == Q(),
        lambda() % Q() == 0,
        p6_plus_1() % Q() == 0,
        gcd(lambda() as nat, (p6_plus_1() / Q()) as nat) == 1,
{
    assert(trace() - 1 == 6 * bn_x() * bn_x()) by (compute_only);
    assert(n2() % 2 == 1) by (compute_only);
    assert(subgroup_n() > 0) by (compute_only);
    assert(gcd(subgroup_n() as nat, n2() as nat) == Q()) by (compute_only);
    assert(lambda() % Q() == 0) by (compute_only);
    assert(p6_plus_1() % Q() == 0) by (compute_only);
    assert(gcd(lambda() as nat, (p6_plus_1() / Q()) as nat) == 1) by (compute_only);
}

/// DESIGN 4, step 5: if `[N] B = O` and `[n2] B = O`, the order of `B`
/// divides `N` and `n2`, so it divides `r`. (`r` is prime and `B != O`, so
/// the order is `r`: these are paper facts.)
pub proof fn lemma_order_divides_r(ord: int)
    requires ord > 0, subgroup_n() % ord == 0, n2() % ord == 0,
    ensures Q() % ord == 0,
{
    lemma_group_facts();
    lemma_gcd_common(subgroup_n() as nat, n2() as nat, ord);
}

} // verus!
