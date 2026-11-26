//! Signed 4-bit recoding of a 256-bit scalar, for constant-time scalar
//! multiplication with a table of `0..=8` multiples. The code has no branch
//! on the scalar.
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::bits::*;
use vstd::prelude::*;

verus! {

/// `sum_{i < n} d_i 16^i`.
pub open spec fn rsum(d: [i8; 65], n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        rsum(d, (n - 1) as nat) + d[n - 1] as int * pow2((4 * (n - 1)) as nat) as int
    }
}

/// `sum_{j < w} l_j 2^{64 j}`: the low `w` limbs of `l`.
pub open spec fn llo(l: [u64; 4], w: int) -> int
    decreases w,
{
    if w <= 0 {
        0
    } else {
        llo(l, w - 1) + l[w - 1] as int * pow2((64 * (w - 1)) as nat) as int
    }
}

/// `rsum` reads only the first `n` digits.
proof fn lemma_rsum_prefix(d1: [i8; 65], d2: [i8; 65], n: nat)
    requires forall|i: int| 0 <= i < n ==> d1[i] == d2[i],
    ensures rsum(d1, n) == rsum(d2, n),
    decreases n,
{
    if n > 0 {
        lemma_rsum_prefix(d1, d2, (n - 1) as nat);
    }
}

/// The four limbs give `lval`.
proof fn lemma_llo_full(l: [u64; 4])
    ensures llo(l, 4) == lval(l),
{
    reveal_with_fuel(llo, 5);
    lemma2_to64();
    lemma_pow2_adds(64, 64);
    lemma_pow2_adds(128, 64);
    assert(pow2(128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires pow2(128) == pow2(64) * pow2(64), pow2(64) == B64();
    assert(pow2(192) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires pow2(192) == pow2(128) * pow2(64), pow2(64) == B64(),
            pow2(128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000;
    let (l0, l1, l2, l3) = (l[0] as int, l[1] as int, l[2] as int, l[3] as int);
    assert(l0 * pow2(0) + l1 * pow2(64) + l2 * pow2(128) + l3 * pow2(192) == lval(l)) by (nonlinear_arith)
        requires
            pow2(0) == 1, pow2(64) == B64(),
            pow2(128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
            pow2(192) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000,
            l0 == l[0] as int, l1 == l[1] as int, l2 == l[2] as int, l3 == l[3] as int;
}

/// The carry step: for `t = v + 8` with `v` in `[0, 16]`, `t >> 4` is 1
/// exactly when `v >= 8`, and `(t >> 4) << 4` is `16 (t >> 4)`.
proof fn lemma_carry_step(t: i32)
    requires 8 <= t <= 24,
    ensures
        (t >> 4) == (if t >= 16 { 1i32 } else { 0i32 }),
        ((t >> 4) << 4) == 16 * (t >> 4),
{
    assert(8 <= t <= 24 ==> (t >> 4) == (if t >= 16 { 1i32 } else { 0i32 })) by (bit_vector);
    assert(((1i32) << 4) == 16 && ((0i32) << 4) == 0) by (bit_vector);
}

/// Nibble `k` of `x` is `(x / 16^k) mod 16`.
proof fn lemma_nibble(x: u64, k: u64)
    requires k < 16,
    ensures ((x >> ((4 * k) as u64)) & 0xF) as int == (x as int / pow2((4 * k) as nat) as int) % 16,
{
    lemma_u64_shr_is_div(x, (4 * k) as u64);
    let y = x >> ((4 * k) as u64);
    assert(y & 0xF == y % 16) by (bit_vector);
}

/// Signed radix-16 digits of `l`: digit `i` is in `[-8, 8]` and
/// `sum_i d_i 16^i == lval(l)`. Digits `0..64` are in `[-8, 7]`; digit 64 is
/// the final carry.
pub fn recode(l: &[u64; 4]) -> (out: [i8; 65])
    ensures
        forall|i: int| 0 <= i < 65 ==> -8 <= #[trigger] out[i] <= 8,
        rsum(out, 65) == lval(*l),
{
    let mut out = [0i8; 65];
    let mut carry: i32 = 0;
    let mut w: usize = 0;
    proof {
        lemma2_to64();
    }
    // Invariant: the digits so far and the carry encode the low w limbs.
    while w < 4
        invariant
            w <= 4,
            0 <= carry <= 1,
            forall|i: int| 0 <= i < 16 * w ==> -8 <= #[trigger] out[i] <= 8,
            rsum(out, (16 * w) as nat) + carry * pow2((64 * w) as nat) == llo(*l, w as int),
        decreases 4 - w,
    {
        let x = l[w];
        let mut k: usize = 0;
        proof {
            assert(x as int % pow2(0) as int == 0) by { lemma2_to64(); }
        }
        // Invariant: the digits so far and the carry encode the low w limbs
        // and the low k nibbles of limb w.
        while k < 16
            invariant
                w < 4,
                k <= 16,
                0 <= carry <= 1,
                x == l[w as int],
                forall|i: int| 0 <= i < 16 * w + k ==> -8 <= #[trigger] out[i] <= 8,
                rsum(out, (16 * w + k) as nat) + carry * pow2((4 * (16 * w + k)) as nat)
                    == llo(*l, w as int) + (x as int % pow2((4 * k) as nat) as int) * pow2((64 * w) as nat),
            decreases 16 - k,
        {
            let i = 16 * w + k;
            let ghost old_out = out;
            let ghost old_carry = carry as int;
            let sh = 4 * k as u64;
            proof {
                lemma_nibble(x, k as u64);
                assert(((x >> sh) & 0xF) <= 15) by (bit_vector);
            }
            let nib = ((x >> sh) & 0xF) as i32;
            let v = nib + carry; // 0..=16
            proof { lemma_carry_step((v + 8) as i32); }
            let c = (v + 8) >> 4; // 1 if v >= 8
            out[i] = (v - (c << 4)) as i8;
            carry = c;
            proof {
                lemma2_to64();
                let p = pow2((4 * k) as nat) as int;
                let q = pow2((64 * w) as nat) as int;
                let pi = pow2((4 * i) as nat) as int;
                lemma_pow2_adds((4 * k) as nat, (64 * w) as nat);
                lemma_pow2_adds((4 * i) as nat, 4);
                lemma_pow2_pos((4 * k) as nat);
                assert(pow2(4) == 16);
                assert(pi == p * q);
                assert(pow2((4 * (i + 1)) as nat) == pi * 16);
                lemma_rsum_prefix(old_out, out, i as nat);
                assert(rsum(out, (i + 1) as nat) == rsum(out, i as nat) + out[i as int] * pi);
                // x mod 16^(k+1) = x mod 16^k + 16^k nibble_k.
                lemma_mod_breakdown(x as int, p, 16);
                lemma_pow2_adds((4 * k) as nat, 4);
                assert(pow2((4 * (k + 1)) as nat) == p * 16);
                let lo = x as int % p;
                let nb = nib as int;
                let dd = out[i as int] as int;
                assert(dd == nb + old_carry - 16 * c);
                assert(dd * pi + c * (pi * 16) == old_carry * pi + nb * pi) by (nonlinear_arith)
                    requires dd == nb + old_carry - 16 * c;
                assert(nb * pi == (p * nb) * q) by (nonlinear_arith) requires pi == p * q;
                assert(lo * q + (p * nb) * q == (p * nb + lo) * q) by (nonlinear_arith);
            }
            k = k + 1;
        }
        proof {
            lemma2_to64();
            lemma_small_mod(x as nat, pow2(64));
            reveal_with_fuel(llo, 2);
            assert(4 * (16 * w + 16) == 64 * (w + 1));
        }
        w = w + 1;
    }
    let ghost old_out = out;
    out[64] = carry as i8;
    proof {
        lemma_rsum_prefix(old_out, out, 64);
        lemma_llo_full(*l);
        assert(rsum(out, 65) == rsum(out, 64) + out[64] * pow2(256));
    }
    out
}

} // verus!
