//! Lemmas on modular powers and on the bits of an exponent. They serve the
//! square-and-multiply loops of `Fr::pow` and `Fq::pow`.
use super::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::bits::*;
use vstd::prelude::*;

verus! {

/// `a^e mod m` for any modulus `m`.
pub open spec fn mpow(a: int, e: nat, m: int) -> int
    decreases e,
{
    if e == 0 { 1int % m } else { (a * mpow(a, (e - 1) as nat, m)) % m }
}

/// `fpow` is `mpow` with `m = q`.
pub proof fn lemma_fpow_mpow(a: int, e: nat)
    ensures fpow(a, e) == mpow(a, e, Q()),
    decreases e,
{
    if e > 0 {
        lemma_fpow_mpow(a, (e - 1) as nat);
    }
}

/// `ppow` is `mpow` with `m = p`.
pub proof fn lemma_ppow_mpow(a: int, e: nat)
    ensures ppow(a, e) == mpow(a, e, P()),
    decreases e,
{
    if e > 0 {
        lemma_ppow_mpow(a, (e - 1) as nat);
    }
}

/// `mpow` is in `[0, m)`.
pub proof fn lemma_mpow_bound(a: int, e: nat, m: int)
    requires m > 0,
    ensures 0 <= mpow(a, e, m) < m,
{
    if e == 0 {
        lemma_mod_bound(1, m);
    } else {
        lemma_mod_bound(a * mpow(a, (e - 1) as nat, m), m);
    }
}

/// `a^(x + y) = a^x a^y mod m`.
pub proof fn lemma_mpow_add(a: int, x: nat, y: nat, m: int)
    requires m > 0,
    ensures mpow(a, x + y, m) == (mpow(a, x, m) * mpow(a, y, m)) % m,
    decreases y,
{
    let px = mpow(a, x, m);
    lemma_mpow_bound(a, x, m);
    if y == 0 {
        lemma_mul_mod_noop_right(px, 1, m);
        lemma_small_mod(px as nat, m as nat);
    } else {
        let y1 = (y - 1) as nat;
        lemma_mpow_add(a, x, y1, m);
        let py1 = mpow(a, y1, m);
        assert((x + y - 1) as nat == x + y1);
        lemma_mul_mod_noop_right(a, px * py1, m);
        lemma_mul_mod_noop_right(px, a * py1, m);
        assert(a * (px * py1) == px * (a * py1)) by (nonlinear_arith);
    }
}

/// One square-and-multiply step: `a^(2x + bit)` from `a^x`.
pub proof fn lemma_mpow_step(a: int, x: nat, bit: int, m: int)
    requires m > 0, bit == 0 || bit == 1,
    ensures
        mpow(a, (2 * x + bit) as nat, m) == (if bit == 1 {
            (((mpow(a, x, m) * mpow(a, x, m)) % m) * a) % m
        } else {
            (mpow(a, x, m) * mpow(a, x, m)) % m
        }),
{
    lemma_mpow_add(a, x, x, m);
    assert(x + x == 2 * x);
    if bit == 1 {
        assert(((2 * x + 1) as nat - 1) as nat == 2 * x);
        lemma_mul_is_commutative(a, mpow(a, 2 * x, m));
    }
}

/// One step of the left-to-right binary expansion of a 64-bit limb `x`
/// below a prefix `h`: the prefix down to bit `s` is twice the prefix down
/// to bit `s + 1`, plus bit `s`.
pub proof fn lemma_bits_step(h: int, x: u64, s: u64)
    requires s < 64, h >= 0,
    ensures
        (x >> s) & 1 <= 1,
        h * pow2((63 - s) as nat) + x as int / (pow2((s + 1) as nat) as int) >= 0,
        2 * (h * pow2((63 - s) as nat) + x as int / (pow2((s + 1) as nat) as int)) + ((x >> s) & 1) as int
            == h * pow2((64 - s) as nat) + x as int / (pow2(s as nat) as int),
{
    let y = x >> s;
    lemma_u64_shr_is_div(x, s);
    assert(y & 1 == y % 2 && y & 1 <= 1) by (bit_vector);
    lemma_pow2_pos(s as nat);
    lemma_pow2_pos((63 - s) as nat);
    lemma_pow2_unfold((s + 1) as nat);
    lemma_pow2_unfold((64 - s) as nat);
    lemma_div_denominator(x as int, pow2(s as nat) as int, 2);
    lemma_fundamental_div_mod(y as int, 2);
    lemma_div_pos_is_pos(x as int, pow2((s + 1) as nat) as int);
    let p = pow2((63 - s) as nat) as int;
    assert(h * p >= 0) by (nonlinear_arith) requires h >= 0, p > 0;
    assert(2 * (h * p) == h * (2 * p)) by (nonlinear_arith);
}

/// The ends of the expansion of one limb: no bits, and all 64 bits.
pub proof fn lemma_bits_ends(h: int, x: u64)
    ensures
        h * pow2(0) + x as int / (pow2(64) as int) == h,
        h * pow2(64) + x as int / (pow2(0) as int) == h * B64() + x,
{
    lemma2_to64();
}

} // verus!
