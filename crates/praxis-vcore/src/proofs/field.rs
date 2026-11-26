//! Field identities in `F_q` by reflection: an expression tree has a field
//! value (`fadd`, `fmul`, ...) and an integer value, and the field value is
//! the integer value mod q.
use crate::math::modq::*;
use crate::spec::alg::*;
use crate::math::powlemmas::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// An expression over `F_q`.
pub enum Ex {
    V(int),
    Add(Box<Ex>, Box<Ex>),
    Sub(Box<Ex>, Box<Ex>),
    Mul(Box<Ex>, Box<Ex>),
    Neg(Box<Ex>),
}

/// The value with field operations.
pub open spec fn fe(e: Ex) -> int
    decreases e,
{
    match e {
        Ex::V(a) => a,
        Ex::Add(a, b) => fadd(fe(*a), fe(*b)),
        Ex::Sub(a, b) => fsub(fe(*a), fe(*b)),
        Ex::Mul(a, b) => fmul(fe(*a), fe(*b)),
        Ex::Neg(a) => fneg(fe(*a)),
    }
}

/// The value with integer operations.
pub open spec fn ie(e: Ex) -> int
    decreases e,
{
    match e {
        Ex::V(a) => a,
        Ex::Add(a, b) => ie(*a) + ie(*b),
        Ex::Sub(a, b) => ie(*a) - ie(*b),
        Ex::Mul(a, b) => ie(*a) * ie(*b),
        Ex::Neg(a) => -ie(*a),
    }
}

/// The field value is the integer value mod q.
pub proof fn lemma_fe_ie(e: Ex)
    ensures
        fe(e) % Q() == ie(e) % Q(),
        !(e is V) ==> fe(e) == ie(e) % Q(),
    decreases e,
{
    lemma_q_pos();
    match e {
        Ex::V(a) => {},
        Ex::Add(a, b) => {
            lemma_fe_ie(*a);
            lemma_fe_ie(*b);
            lemma_mod_noops(ie(*a), ie(*b) % Q());
            lemma_mod_noops(ie(*a), ie(*b));
        },
        Ex::Sub(a, b) => {
            lemma_fe_ie(*a);
            lemma_fe_ie(*b);
            lemma_mod_noops(ie(*a), ie(*b) % Q());
            lemma_mod_noops(ie(*a), ie(*b));
        },
        Ex::Mul(a, b) => {
            lemma_fe_ie(*a);
            lemma_fe_ie(*b);
            lemma_mod_noops(ie(*a), ie(*b) % Q());
            lemma_mod_noops(ie(*a), ie(*b));
        },
        Ex::Neg(a) => {
            lemma_fe_ie(*a);
            lemma_sub_mod_noop(0, ie(*a), Q());
            lemma_sub_mod_noop(0, fe(*a), Q());
            lemma_small_mod(0, Q() as nat);
        },
    }
    if !(e is V) {
        lemma_canon_fe(e);
        lemma_mod_twice(fe(e), Q());
        lemma_small_mod(fe(e) as nat, Q() as nat);
    }
}

/// A tree that is not a leaf has a canonical value.
pub proof fn lemma_canon_fe(e: Ex)
    requires !(e is V),
    ensures canon(fe(e)),
{
    match e {
        Ex::V(a) => {},
        Ex::Add(a, b) => { lemma_canon_ops(fe(*a), fe(*b)); },
        Ex::Sub(a, b) => { lemma_canon_ops(fe(*a), fe(*b)); },
        Ex::Mul(a, b) => { lemma_canon_ops(fe(*a), fe(*b)); },
        Ex::Neg(a) => { lemma_canon_ops(fe(*a), 0); },
    }
}

/// Two trees with the same integer value have the same field value.
pub proof fn lemma_fe_eq(a: Ex, b: Ex)
    requires ie(a) == ie(b), !(a is V), !(b is V),
    ensures fe(a) == fe(b),
{
    lemma_fe_ie(a);
    lemma_fe_ie(b);
}

/// Two trees whose integer values differ by a multiple of `z`, with
/// `z = 0` mod q, have the same field value.
pub proof fn lemma_fe_eq_mod(a: Ex, b: Ex, z: int, k: int)
    requires ie(a) == ie(b) + z * k, z % Q() == 0, !(a is V), !(b is V),
    ensures fe(a) == fe(b),
{
    lemma_fe_ie(a);
    lemma_fe_ie(b);
    lemma_q_pos();
    lemma_mul_mod_noop_left(z, k, Q());
    lemma_small_mod(0, Q() as nat);
    lemma_add_mod_noop(ie(b), z * k, Q());
    lemma_mod_twice(ie(b), Q());
}

pub open spec fn ev(a: int) -> Ex { Ex::V(a) }
pub open spec fn ea(a: Ex, b: Ex) -> Ex { Ex::Add(Box::new(a), Box::new(b)) }
pub open spec fn es(a: Ex, b: Ex) -> Ex { Ex::Sub(Box::new(a), Box::new(b)) }
pub open spec fn em(a: Ex, b: Ex) -> Ex { Ex::Mul(Box::new(a), Box::new(b)) }

pub open spec fn en(a: Ex) -> Ex { Ex::Neg(Box::new(a)) }

/// Two trees whose integer values agree mod q have the same field value.
pub proof fn lemma_fe_eqm(a: Ex, b: Ex)
    requires ie(a) % Q() == ie(b) % Q(), !(a is V), !(b is V),
    ensures fe(a) == fe(b),
{
    lemma_fe_ie(a);
    lemma_fe_ie(b);
}

/// Congruence mod q is kept by `+`, `-`, `*`.
pub proof fn lemma_eqm_ops(a: int, a2: int, b: int, b2: int)
    requires a % Q() == a2 % Q(), b % Q() == b2 % Q(),
    ensures
        (a + b) % Q() == (a2 + b2) % Q(),
        (a - b) % Q() == (a2 - b2) % Q(),
        (a * b) % Q() == (a2 * b2) % Q(),
{
    lemma_q_pos();
    lemma_add_mod_noop(a, b, Q());
    lemma_add_mod_noop(a2, b2, Q());
    lemma_sub_mod_noop(a, b, Q());
    lemma_sub_mod_noop(a2, b2, Q());
    lemma_mul_mod_noop(a, b, Q());
    lemma_mul_mod_noop(a2, b2, Q());
}

/// `x % q` is congruent to `x`.
pub proof fn lemma_eqm_mod(x: int)
    ensures (x % Q()) % Q() == x % Q(),
{
    lemma_q_pos();
    lemma_mod_twice(x, Q());
}

/// `a^e` is canonical.
pub proof fn lemma_fpow_canon(a: int, e: nat)
    ensures canon(fpow(a, e)),
    decreases e,
{
    lemma_q_pos();
    if e == 0 {
        lemma_small_mod(1, Q() as nat);
    } else {
        lemma_canon_ops(a, fpow(a, (e - 1) as nat));
    }
}

/// `a finv(a) = 1` for `a != 0` mod q, and `finv(a)` is canonical.
pub proof fn lemma_inv(a: int)
    requires a % Q() != 0,
    ensures (a * finv(a)) % Q() == 1, canon(finv(a)), fmul(a, finv(a)) == 1,
{
    lemma_q_pos();
    lemma_mod_bound(a, Q());
    axiom_fermat_q(a % Q());
    lemma_mod_noops(a, finv(a));
    lemma_fpow_canon(a % Q(), (Q() - 2) as nat);
}

/// No zero divisors: `a b = 0` and `b != 0` give `a = 0` mod q.
pub proof fn lemma_zero_prod(a: int, b: int)
    requires (a * b) % Q() == 0, b % Q() != 0,
    ensures a % Q() == 0,
{
    let ib = finv(b);
    lemma_inv(b);
    // a = a (b ib) = (a b) ib = 0.
    let l = em(ev(a), ev(1));
    let r = em(em(ev(a), ev(b)), ev(ib));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    assert(a * b * ib == a * 1 + (b * ib - 1) * a) by (nonlinear_arith);
    lemma_sub_mod_noop(b * ib, 1, Q());
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    lemma_fe_eq_mod(r, l, b * ib - 1, a);
    lemma_mod_noops(a * b, ib);
    lemma_mod_noops(a, 1);
    assert(fmul(0, ib) == 0);
}

/// `a^e` depends on `a` mod q only.
pub proof fn lemma_fpow_mod(a: int, e: nat)
    ensures fpow(a % Q(), e) == fpow(a, e),
    decreases e,
{
    if e > 0 {
        lemma_fpow_mod(a, (e - 1) as nat);
        lemma_mod_noops(a, fpow(a, (e - 1) as nat));
    }
}

/// `a^(x + y) = a^x a^y`.
pub proof fn lemma_fpow_add(a: int, x: nat, y: nat)
    ensures fpow(a, x + y) == fmul(fpow(a, x), fpow(a, y)),
{
    lemma_q_pos();
    lemma_fpow_mpow(a, x + y);
    lemma_fpow_mpow(a, x);
    lemma_fpow_mpow(a, y);
    lemma_mpow_add(a, x, y, Q());
}

/// `1^e = 1`.
pub proof fn lemma_fpow_one(e: nat)
    ensures fpow(1, e) == 1,
    decreases e,
{
    lemma_q_pos();
    lemma_small_mod(1, Q() as nat);
    if e > 0 {
        lemma_fpow_one((e - 1) as nat);
    }
}

/// `(a b)^e = a^e b^e`.
pub proof fn lemma_fpow_base_mul(a: int, b: int, e: nat)
    ensures fpow(fmul(a, b), e) == fmul(fpow(a, e), fpow(b, e)), fpow(a * b, e) == fpow(fmul(a, b), e),
    decreases e,
{
    lemma_q_pos();
    lemma_fpow_mod(a * b, e);
    if e == 0 {
        lemma_small_mod(1, Q() as nat);
        assert(1int % Q() == 1);
        assert(fpow(a, e) == 1);
        assert(fpow(b, e) == 1);
        assert((1int * 1int) % Q() == 1);
        assert(fmul(1, 1) == (1int * 1int) % Q());
    } else {
        let e1 = (e - 1) as nat;
        lemma_fpow_base_mul(a, b, e1);
        let pa = fpow(a, e1);
        let pb = fpow(b, e1);
        let l = em(em(ev(a), ev(b)), em(ev(pa), ev(pb)));
        let r = em(em(ev(a), ev(pa)), em(ev(b), ev(pb)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((a * b) * (pa * pb) == (a * pa) * (b * pb)) by (nonlinear_arith);
        lemma_fe_eq(l, r);
        assert(fe(l) == fpow(fmul(a, b), e));
        assert(fe(r) == fmul(fpow(a, e), fpow(b, e)));
    }
}

/// `a^(x y) = (a^x)^y`.
pub proof fn lemma_fpow_mul_exp(a: int, x: nat, y: nat)
    ensures fpow(a, x * y) == fpow(fpow(a, x), y),
    decreases y,
{
    lemma_q_pos();
    if y == 0 {
        assert(x * y == 0) by (nonlinear_arith) requires y == 0;
    } else {
        let y1 = (y - 1) as nat;
        lemma_fpow_mul_exp(a, x, y1);
        assert(x * y == x + x * y1) by (nonlinear_arith) requires y1 == y - 1;
        lemma_fpow_add(a, x, x * y1);
    }
}

/// `(-a)^(2k) = a^(2k)`.
pub proof fn lemma_fpow_neg_even(a: int, k: nat)
    ensures fpow(fneg(a), 2 * k) == fpow(a, 2 * k),
{
    lemma_q_pos();
    lemma_fpow_mul_exp(fneg(a), 2, k);
    lemma_fpow_mul_exp(a, 2, k);
    reveal_with_fuel(fpow, 3);
    let na = fneg(a);
    let l = em(ev(na), em(ev(na), ev(1)));
    let r = em(ev(a), em(ev(a), ev(1)));
    reveal_with_fuel(fe, 3);
    reveal_with_fuel(ie, 3);
    lemma_small_mod(1, Q() as nat);
    assert(ie(l) == ie(r) + (na + a) * (na - a)) by (nonlinear_arith)
        requires ie(l) == na * (na * 1), ie(r) == a * (a * 1);
    lemma_add_mod_noop(-a, a, Q());
    lemma_mod_twice(a, Q());
    lemma_small_mod(0, Q() as nat);
    lemma_add_mod_noop(na, a, Q());
    assert((na + a) % Q() == 0) by {
        lemma_sub_mod_noop(0, a, Q());
        lemma_add_mod_noop(na, a, Q());
        lemma_add_mod_noop(-a, a, Q());
    }
    lemma_fe_eq_mod(l, r, na + a, na - a);
}

/// Distributivity of `*` over `+` and `-`, and signs.
pub proof fn lemma_d(x: int, y: int, z: int)
    ensures
        x * (y + z) == x * y + x * z,
        x * (y - z) == x * y - x * z,
        (y + z) * x == y * x + z * x,
        (y - z) * x == y * x - z * x,
        x * (-y) == -(x * y),
        (-y) * x == -(x * y),
{
    assert(x * (y + z) == x * y + x * z) by (nonlinear_arith);
    assert(x * (y - z) == x * y - x * z) by (nonlinear_arith);
    assert((y + z) * x == y * x + z * x) by (nonlinear_arith);
    assert((y - z) * x == y * x - z * x) by (nonlinear_arith);
    assert(x * (-y) == -(x * y)) by (nonlinear_arith);
    assert((-y) * x == -(x * y)) by (nonlinear_arith);
}

} // verus!
