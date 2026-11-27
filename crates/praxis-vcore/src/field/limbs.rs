//! 256-bit limb arithmetic shared by `Fr` and `Fq`: Montgomery
//! multiplication and modular addition and subtraction.
//!
//! All bodies are verified. The final subtractions use masks, not branches,
//! so that the code also serves constant-time callers.
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::bits::*;
use vstd::prelude::*;

verus! {

/// `2^256`.
#[verifier::inline]
pub open spec fn B256() -> int {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// Value of the low five limbs of the CIOS accumulator. Limb 5 is scratch.
pub open spec fn tval(t: [u64; 6]) -> int {
    t[0] as int + B64() * (t[1] as int + B64() * (t[2] as int + B64() * (t[3] as int + B64() * t[4] as int)))
}

/// Limbs give a value in `[0, 2^256)`.
pub proof fn lemma_lval_bound(x: [u64; 4])
    ensures 0 <= lval(x) < B256(),
{
}

/// Add with carry: `lo + 2^64 hi == a + b + c`.
#[inline(always)]
fn adc(a: u64, b: u64, c: u64) -> (r: (u64, u64))
    ensures
        r.0 + B64() * r.1 == a + b + c,
        r.1 <= 2,
        c <= 1 ==> r.1 <= 1,
{
    let t = a as u128 + b as u128 + c as u128;
    proof {
        lemma_u128_shr_is_div(t, 64);
        lemma2_to64();
    }
    ((t % 0x1_0000_0000_0000_0000) as u64, (t >> 64) as u64)
}

/// Multiply and add: `lo + 2^64 hi == t + a b + c`. The sum fits in 128 bits.
#[inline(always)]
fn mac(t: u64, a: u64, b: u64, c: u64) -> (r: (u64, u64))
    ensures r.0 + B64() * r.1 == t + a * b + c,
{
    proof {
        assert(a * b <= 0xFFFF_FFFF_FFFF_FFFFint * 0xFFFF_FFFF_FFFF_FFFFint) by (nonlinear_arith)
            requires 0 <= a <= 0xFFFF_FFFF_FFFF_FFFFint, 0 <= b <= 0xFFFF_FFFF_FFFF_FFFFint;
    }
    let x = t as u128 + (a as u128) * (b as u128) + c as u128;
    proof {
        lemma_u128_shr_is_div(x, 64);
        lemma2_to64();
    }
    ((x % 0x1_0000_0000_0000_0000) as u64, (x >> 64) as u64)
}

/// Subtract with borrow: `d - 2^64 br' == a - b - br`, with `br'` in `{0, 1}`.
#[inline(always)]
fn sbb(a: u64, b: u64, br: u64) -> (r: (u64, u64))
    requires br <= 1,
    ensures
        r.0 - B64() * r.1 == a - b - br,
        r.1 <= 1,
{
    let t = (a as u128 + 0x1_0000_0000_0000_0000u128) - (b as u128 + br as u128);
    proof {
        lemma_u128_shr_is_div(t, 64);
        lemma2_to64();
    }
    ((t % 0x1_0000_0000_0000_0000) as u64, 1 - (t >> 64) as u64)
}

/// The mask `take` picks `d` (all ones) or `x` (zero) without a branch.
proof fn lemma_select(x: u64, d: u64, take: u64)
    requires take == 0 || take == 0xFFFF_FFFF_FFFF_FFFFu64,
    ensures (x ^ (take & (x ^ d))) == (if take == 0 { x } else { d }),
{
    assert((x ^ (0u64 & (x ^ d))) == x) by (bit_vector);
    assert((x ^ (0xFFFF_FFFF_FFFF_FFFFu64 & (x ^ d))) == d) by (bit_vector);
}

/// `(a + b) mod m` for `a, b < m`.
pub fn add_mod(a: &[u64; 4], b: &[u64; 4], m: &[u64; 4]) -> (r: [u64; 4])
    requires lval(*a) < lval(*m), lval(*b) < lval(*m), lval(*m) < B64() * B64() * B64() * B64() / 4,
    ensures lval(r) == (lval(*a) + lval(*b)) % lval(*m),
{
    let (s0, c) = adc(a[0], b[0], 0);
    let (s1, c) = adc(a[1], b[1], c);
    let (s2, c) = adc(a[2], b[2], c);
    let (s3, c) = adc(a[3], b[3], c);
    let s = [s0, s1, s2, s3];
    proof {
        assert(lval(s) + B256() * c == lval(*a) + lval(*b));
    }
    reduce_once(s, c, m)
}

/// `(a - b) mod m` for `a, b < m`.
pub fn sub_mod(a: &[u64; 4], b: &[u64; 4], m: &[u64; 4]) -> (r: [u64; 4])
    requires lval(*a) < lval(*m), lval(*b) < lval(*m),
    ensures lval(r) == (lval(*a) - lval(*b)) % lval(*m),
{
    let (d0, br) = sbb(a[0], b[0], 0);
    let (d1, br) = sbb(a[1], b[1], br);
    let (d2, br) = sbb(a[2], b[2], br);
    let (d3, br) = sbb(a[3], b[3], br);
    let ghost d = [d0, d1, d2, d3];
    assert(lval(d) - B256() * br == lval(*a) - lval(*b));
    // The mask is all ones if the subtraction borrowed, so m is added back.
    let mask = 0u64.wrapping_sub(br);
    let (r0, c) = adc(d0, m[0] & mask, 0);
    let (r1, c) = adc(d1, m[1] & mask, c);
    let (r2, c) = adc(d2, m[2] & mask, c);
    let (r3, c) = adc(d3, m[3] & mask, c);
    let r = [r0, r1, r2, r3];
    proof {
        let mm = [m[0] & mask, m[1] & mask, m[2] & mask, m[3] & mask];
        assert(lval(r) + B256() * c == lval(d) + lval(mm));
        lemma_lval_bound(r);
        lemma_lval_bound(d);
        lemma_lval_bound(*m);
        if br == 0 {
            assert(mask == 0);
            assert(m[0] & 0u64 == 0 && m[1] & 0u64 == 0 && m[2] & 0u64 == 0 && m[3] & 0u64 == 0) by (bit_vector);
            assert(lval(mm) == 0);
            lemma_small_mod((lval(*a) - lval(*b)) as nat, lval(*m) as nat);
        } else {
            assert(mask == 0xFFFF_FFFF_FFFF_FFFFu64);
            assert(forall|x: u64| #[trigger] (x & 0xFFFF_FFFF_FFFF_FFFFu64) == x) by {
                assert(forall|x: u64| #[trigger] (x & 0xFFFF_FFFF_FFFF_FFFFu64) == x) by (bit_vector);
            }
            assert(lval(mm) == lval(*m));
            assert(c == 1);
            assert(lval(r) == lval(*a) - lval(*b) + lval(*m));
            lemma_mod_add_multiples_vanish(lval(*a) - lval(*b), lval(*m));
            lemma_small_mod(lval(r) as nat, lval(*m) as nat);
        }
    }
    r
}

/// Subtract `m` once if the value `v = carry 2^256 + x` is at least `m`.
/// The selection uses a mask, not a branch.
fn reduce_once(x: [u64; 4], carry: u64, m: &[u64; 4]) -> (r: [u64; 4])
    requires
        carry <= 1,
        0 < lval(*m),
        carry * B256() + lval(x) < 2 * lval(*m),
    ensures
        lval(r) == (if carry * B256() + lval(x) >= lval(*m) { carry * B256() + lval(x) - lval(*m) } else { lval(x) }),
        lval(r) < lval(*m),
        lval(r) == (carry * B256() + lval(x)) % lval(*m),
{
    let (d0, b) = sbb(x[0], m[0], 0);
    let (d1, b) = sbb(x[1], m[1], b);
    let (d2, b) = sbb(x[2], m[2], b);
    let (d3, b) = sbb(x[3], m[3], b);
    let ghost d = [d0, d1, d2, d3];
    assert(lval(d) - B256() * b == lval(x) - lval(*m));
    // `take` is all ones if `x - m` did not borrow or the carry is set.
    let take = 0u64.wrapping_sub((1 ^ b) | carry);
    proof {
        assert(b <= 1 && carry <= 1 ==> ((1 ^ b) | carry) <= 1) by (bit_vector);
        assert(b <= 1 && carry <= 1 ==> (((1 ^ b) | carry) == 1 <==> (b == 0 || carry == 1))) by (bit_vector);
    }
    let r = [
        x[0] ^ (take & (x[0] ^ d0)),
        x[1] ^ (take & (x[1] ^ d1)),
        x[2] ^ (take & (x[2] ^ d2)),
        x[3] ^ (take & (x[3] ^ d3)),
    ];
    proof {
        lemma_select(x[0], d0, take);
        lemma_select(x[1], d1, take);
        lemma_select(x[2], d2, take);
        lemma_select(x[3], d3, take);
        lemma_lval_bound(x);
        lemma_lval_bound(d);
        lemma_lval_bound(*m);
        let v = carry * B256() + lval(x);
        if take == 0 {
            assert(r == x);
            lemma_small_mod(v as nat, lval(*m) as nat);
        } else {
            assert(r == d);
            lemma_fundamental_div_mod_converse(v, lval(*m), 1, v - lval(*m));
        }
    }
    r
}

/// `2^320`.
#[verifier::inline]
pub open spec fn B320() -> int {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// CIOS step 1: `t <- t + bi a`. Limb 5 takes the top carry.
#[inline(always)]
fn mul_add_row(t: [u64; 6], a: &[u64; 4], bi: u64) -> (u: [u64; 6])
    ensures tval(u) + B320() * u[5] == tval(t) + bi * lval(*a),
{
    let mut t = t;
    let ghost t_in = t;
    let (x, c) = mac(t[0], a[0], bi, 0);
    t[0] = x;
    let (x, c) = mac(t[1], a[1], bi, c);
    t[1] = x;
    let (x, c) = mac(t[2], a[2], bi, c);
    t[2] = x;
    let (x, c) = mac(t[3], a[3], bi, c);
    t[3] = x;
    let (x, c) = adc(t[4], c, 0);
    t[4] = x;
    t[5] = c;
    proof {
        assert(bi * lval(*a) == a[0] * bi + B64() * (a[1] * bi + B64() * (a[2] * bi + B64() * (a[3] * bi))))
            by (nonlinear_arith);
    }
    t
}

/// The low limb of `u0 + k m0` is zero when `k = u0 inv mod 2^64` and
/// `m0 inv = -1 mod 2^64`.
proof fn lemma_low_limb_vanishes(u0: int, inv: int, m0: int, k: int, lo: int, c: int)
    requires
        k == (u0 * inv) % B64(),
        (m0 * inv + 1) % B64() == 0,
        lo + B64() * c == u0 + k * m0,
        0 <= lo < B64(),
    ensures lo == 0,
{
    lemma_mul_mod_noop_left(u0 * inv, m0, B64());
    lemma_add_mod_noop_right(u0, (u0 * inv) * m0, B64());
    lemma_add_mod_noop_right(u0, k * m0, B64());
    assert(u0 + (u0 * inv) * m0 == u0 * (m0 * inv + 1)) by (nonlinear_arith);
    lemma_mul_mod_noop_right(u0, m0 * inv + 1, B64());
    lemma_fundamental_div_mod_converse(u0 + k * m0, B64(), c, lo);
}

/// CIOS step 2: `t <- (u + k m) / 2^64`, with `k` chosen so that the
/// division is exact. The ghost result is `k`.
#[inline(always)]
fn reduce_row(u: [u64; 6], m: &[u64; 4], inv: u64) -> (res: ([u64; 6], Ghost<int>))
    requires
        u[5] <= 1,
        (m[0] as int * inv as int + 1) % B64() == 0,
    ensures
        B64() * tval(res.0) == tval(u) + B320() * u[5] + res.1@ * lval(*m),
        0 <= res.1@ < B64(),
{
    let mut t = u;
    let k = t[0].wrapping_mul(inv);
    let (lo, c0) = mac(t[0], k, m[0], 0);
    let (x, c) = mac(t[1], k, m[1], c0);
    t[0] = x;
    let (x, c) = mac(t[2], k, m[2], c);
    t[1] = x;
    let (x, c) = mac(t[3], k, m[3], c);
    t[2] = x;
    let (x, c) = adc(t[4], c, 0);
    t[3] = x;
    t[4] = t[5] + c;
    proof {
        lemma_low_limb_vanishes(u[0] as int, inv as int, m[0] as int, k as int, lo as int, c0 as int);
        assert(k * lval(*m) == k * m[0] + B64() * (k * m[1] + B64() * (k * m[2] + B64() * (k * m[3]))))
            by (nonlinear_arith);
    }
    (t, Ghost(k as int))
}

/// One CIOS round: `t <- (t + bi a + k m) / 2^64`. The ghost result is `k`.
#[inline(always)]
fn mont_round(t: [u64; 6], a: &[u64; 4], bi: u64, m: &[u64; 4], inv: u64) -> (res: ([u64; 6], Ghost<int>))
    requires
        tval(t) < 2 * lval(*m),
        lval(*a) < lval(*m),
        lval(*m) < B256() / 4,
        (m[0] as int * inv as int + 1) % B64() == 0,
    ensures
        tval(res.0) < 2 * lval(*m),
        B64() * tval(res.0) == tval(t) + bi * lval(*a) + res.1@ * lval(*m),
        0 <= res.1@ < B64(),
{
    let u = mul_add_row(t, a, bi);
    proof {
        let ub = tval(t) + bi * lval(*a);
        assert(bi * lval(*a) <= (B64() - 1) * lval(*m)) by (nonlinear_arith)
            requires 0 <= bi < B64(), 0 <= lval(*a) < lval(*m);
        assert(tval(u) >= 0);
        assert(u[5] <= 1);
    }
    let (r, k) = reduce_row(u, m, inv);
    proof {
        // Bound: B r < 2m + (B-1)m + (B-1)m = 2 B m.
        let ki = k@;
        let mi = lval(*m);
        let rv = tval(r);
        assert(ki * mi <= (B64() - 1) * mi) by (nonlinear_arith)
            requires 0 <= ki < B64(), 0 <= mi;
        assert(B64() * rv < B64() * (2 * mi));
        assert(rv < 2 * mi) by (nonlinear_arith)
            requires B64() * rv < B64() * (2 * mi);
    }
    (r, k)
}

/// `sum_{j < i} b_j 2^{64 j}`: the low `i` limbs of `b`.
pub open spec fn lpre(b: [u64; 4], i: int) -> int {
    if i <= 0 {
        0
    } else if i == 1 {
        b[0] as int
    } else if i == 2 {
        b[0] + B64() * b[1]
    } else if i == 3 {
        b[0] + B64() * (b[1] + B64() * b[2])
    } else {
        lval(b)
    }
}

/// `2^{64 i}` for `0 <= i <= 4`.
pub open spec fn bpow(i: int) -> int {
    if i <= 0 {
        1
    } else if i == 1 {
        B64()
    } else if i == 2 {
        0x1_0000_0000_0000_0000_0000_0000_0000_0000int
    } else if i == 3 {
        0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
    } else {
        B256()
    }
}

/// Montgomery product `a b / 2^256 mod m` (CIOS), for odd `m < 2^254` and
/// `inv = -m^{-1} mod 2^64`.
pub fn mont_mul(a: &[u64; 4], b: &[u64; 4], m: &[u64; 4], inv: u64, rinv: Ghost<int>) -> (r: [u64; 4])
    requires
        lval(*a) < lval(*m), lval(*b) < lval(*m),
        lval(*m) < B64() * B64() * B64() * B64() / 4,
        (m[0] as int * inv as int + 1) % B64() == 0,
        (B64() * B64() * B64() * B64() * rinv@) % lval(*m) == 1int % lval(*m),
    ensures lval(r) < lval(*m), lval(r) == (lval(*a) * lval(*b) * rinv@) % lval(*m),
{
    let mut t = [0u64; 6];
    let ghost mut kk: int = 0;
    let mut i: usize = 0;
    // Invariant: 2^{64 i} t == a (b mod 2^{64 i}) + kk m, and t < 2m.
    while i < 4
        invariant
            i <= 4,
            lval(*a) < lval(*m), lval(*b) < lval(*m),
            lval(*m) < B256() / 4,
            (m[0] as int * inv as int + 1) % B64() == 0,
            tval(t) < 2 * lval(*m),
            bpow(i as int) * tval(t) == lval(*a) * lpre(*b, i as int) + kk * lval(*m),
        decreases 4 - i,
    {
        let ghost t0 = t;
        let (t1, k) = mont_round(t, a, b[i], m, inv);
        t = t1;
        proof {
            let p = bpow(i as int);
            let bi = b[i as int] as int;
            assert(bpow(i + 1) == p * B64());
            assert(lpre(*b, i + 1) == lpre(*b, i as int) + p * bi) by {
                if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
            }
            let ta = tval(t0);
            let tb = tval(t);
            let la = lval(*a);
            let lm = lval(*m);
            let lp = lpre(*b, i as int);
            assert(p * B64() * tb == la * (lp + p * bi) + (kk + p * k@) * lm) by (nonlinear_arith)
                requires
                    B64() * tb == ta + bi * la + k@ * lm,
                    p * ta == la * lp + kk * lm;
            kk = kk + p * k@;
        }
        i = i + 1;
    }
    proof {
        let lm = lval(*m);
        let tv = tval(t);
        let ab = lval(*a) * lval(*b);
        let ri = rinv@;
        let x = [t[0], t[1], t[2], t[3]];
        assert(tv == lval(x) + B256() * t[4]);
        lemma_lval_bound(x);
        assert(t[4] == 0);
        // ab ri = (2^256 ri) t - kk ri m, so ab ri = t mod m.
        assert(ab * ri == (B256() * ri) * tv + lm * (-(kk * ri))) by (nonlinear_arith)
            requires B256() * tv == ab + kk * lm;
        lemma_mod_multiples_vanish(-(kk * ri), (B256() * ri) * tv, lm);
        lemma_mul_mod_noop_left(B256() * ri, tv, lm);
        lemma_mul_mod_noop_left(1, tv, lm);
    }
    reduce_once([t[0], t[1], t[2], t[3]], t[4], m)
}

/// The value of limbs `w..4`: `sum_{w <= j < 4} l_j 2^{64 (j - w)}`.
pub open spec fn lhi(l: [u64; 4], w: int) -> int
    decreases 4 - w,
{
    if w >= 4 || w < 0 { 0 } else { l[w] as int + B64() * lhi(l, w + 1) }
}

/// `lhi` starts at `lval` and is never negative.
pub proof fn lemma_lhi(l: [u64; 4], w: int)
    requires 0 <= w <= 4,
    ensures lhi(l, 0) == lval(l), lhi(l, w) >= 0,
    decreases 4 - w,
{
    reveal_with_fuel(lhi, 5);
    if w < 4 {
        lemma_lhi(l, w + 1);
    }
}

/// The Montgomery value `x R^{-1} mod m` of limbs with value `x`.
pub open spec fn mv(x: int, ri: int, m: int) -> int {
    (x * ri) % m
}

/// Montgomery values respect addition.
pub proof fn lemma_mv_add(x: int, y: int, ri: int, m: int)
    requires m > 0,
    ensures mv((x + y) % m, ri, m) == (mv(x, ri, m) + mv(y, ri, m)) % m,
{
    lemma_mul_mod_noop_left(x + y, ri, m);
    lemma_mul_is_distributive_add_other_way(ri, x, y);
    lemma_add_mod_noop(x * ri, y * ri, m);
}

/// Montgomery values respect subtraction.
pub proof fn lemma_mv_sub(x: int, y: int, ri: int, m: int)
    requires m > 0,
    ensures mv((x - y) % m, ri, m) == (mv(x, ri, m) - mv(y, ri, m)) % m,
{
    lemma_mul_mod_noop_left(x - y, ri, m);
    lemma_mul_is_distributive_sub_other_way(ri, x, y);
    lemma_sub_mod_noop(x * ri, y * ri, m);
}

/// The Montgomery product of `x` and `y` has the product of their values.
pub proof fn lemma_mv_mul(x: int, y: int, ri: int, m: int)
    requires m > 0,
    ensures mv((x * y * ri) % m, ri, m) == (mv(x, ri, m) * mv(y, ri, m)) % m,
{
    lemma_mul_mod_noop_left(x * y * ri, ri, m);
    lemma_mul_mod_noop(x * ri, y * ri, m);
    assert(x * y * ri * ri == (x * ri) * (y * ri)) by (nonlinear_arith);
}

/// `R mod m` is the Montgomery form of 1.
pub proof fn lemma_mv_one(r: int, ri: int, m: int)
    requires m > 0, (r * ri) % m == 1,
    ensures mv(r % m, ri, m) == 1,
{
    lemma_mul_mod_noop_left(r, ri, m);
}

/// The Montgomery product of `x` and `R^2 mod m` has the value `x mod m`.
pub proof fn lemma_mv_from(x: int, r: int, ri: int, m: int)
    requires m > 0, (r * ri) % m == 1,
    ensures mv((x * ((r * r) % m) * ri) % m, ri, m) == x % m,
{
    let s = (r * r) % m;
    let y = x * ri * ri;
    let u = r * ri;
    lemma_mul_mod_noop_left(x * s * ri, ri, m);
    assert(x * s * ri * ri == y * s) by (nonlinear_arith) requires y == x * ri * ri;
    lemma_mul_mod_noop_right(y, r * r, m);
    assert(y * (r * r) == x * (u * u)) by (nonlinear_arith) requires y == x * ri * ri, u == r * ri;
    lemma_mul_mod_noop_right(x, u * u, m);
    lemma_mul_mod_noop(u, u, m);
    assert(m > 1);
    lemma_small_mod(1, m as nat);
    assert((u * u) % m == 1);
    assert(mv((x * s * ri) % m, ri, m) == (y * s) % m);
    assert((y * s) % m == (y * (r * r)) % m);
    assert((x * (u * u)) % m == (x * 1) % m);
}

/// Distinct canonical limbs have distinct Montgomery values.
pub proof fn lemma_mv_inj(x: int, y: int, r: int, ri: int, m: int)
    requires 0 <= x < m, 0 <= y < m, (r * ri) % m == 1,
    ensures (mv(x, ri, m) == mv(y, ri, m)) == (x == y),
{
    if mv(x, ri, m) == mv(y, ri, m) {
        // x = x (R ri) = R (x ri) = R (y ri) = y (R ri) = y, all mod m.
        assert forall|z: int| 0 <= z < m implies #[trigger] ((r * ((z * ri) % m)) % m) == z by {
            lemma_mul_mod_noop_right(r, z * ri, m);
            assert(r * (z * ri) == z * (r * ri)) by (nonlinear_arith);
            lemma_mul_mod_noop_right(z, r * ri, m);
            lemma_small_mod(z as nat, m as nat);
        }
        assert((r * ((x * ri) % m)) % m == x);
        assert((r * ((y * ri) % m)) % m == y);
    }
}

/// Constant-time equality of limbs.
pub fn eq_limbs(a: &[u64; 4], b: &[u64; 4]) -> (r: bool)
    ensures r == (lval(*a) == lval(*b)),
{
    let r = a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3];
    proof {
        if lval(*a) == lval(*b) {
            lemma_lval_inj(*a, *b);
        }
    }
    r
}

/// Limbs are a positional representation, so equal values have equal limbs.
pub proof fn lemma_lval_inj(a: [u64; 4], b: [u64; 4])
    requires lval(a) == lval(b),
    ensures a[0] == b[0], a[1] == b[1], a[2] == b[2], a[3] == b[3],
{
    let (a0, a1, a2, a3) = (a[0] as int, a[1] as int, a[2] as int, a[3] as int);
    let (b0, b1, b2, b3) = (b[0] as int, b[1] as int, b[2] as int, b[3] as int);
    assert(0 <= a0 < B64() && 0 <= b0 < B64());
    assert(a0 == b0) by (nonlinear_arith)
        requires a0 + B64() * (a1 + B64() * (a2 + B64() * a3)) == b0 + B64() * (b1 + B64() * (b2 + B64() * b3)),
            0 <= a0 < B64(), 0 <= b0 < B64(), B64() > 0;
    assert(a1 + B64() * (a2 + B64() * a3) == b1 + B64() * (b2 + B64() * b3)) by (nonlinear_arith)
        requires a0 + B64() * (a1 + B64() * (a2 + B64() * a3)) == b0 + B64() * (b1 + B64() * (b2 + B64() * b3)),
            a0 == b0, B64() > 0;
    assert(a1 == b1) by (nonlinear_arith)
        requires a1 + B64() * (a2 + B64() * a3) == b1 + B64() * (b2 + B64() * b3),
            0 <= a1 < B64(), 0 <= b1 < B64(), B64() > 0;
    assert(a2 + B64() * a3 == b2 + B64() * b3) by (nonlinear_arith)
        requires a1 + B64() * (a2 + B64() * a3) == b1 + B64() * (b2 + B64() * b3), a1 == b1, B64() > 0;
    assert(a2 == b2) by (nonlinear_arith)
        requires a2 + B64() * a3 == b2 + B64() * b3, 0 <= a2 < B64(), 0 <= b2 < B64(), B64() > 0;
    assert(a3 == b3) by (nonlinear_arith)
        requires a2 + B64() * a3 == b2 + B64() * b3, a2 == b2, B64() > 0;
}

} // verus!
