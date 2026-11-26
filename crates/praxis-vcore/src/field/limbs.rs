//! 256-bit limb arithmetic shared by `Fr` and `Fq`: Montgomery
//! multiplication and modular addition and subtraction.
//!
//! Status: the bodies below are trusted (`external_body`) until milestone
//! W2 proves them. Their `ensures` clauses are the contract.
use crate::math::modq::*;
use vstd::prelude::*;

verus! {

/// `(a + b) mod m` for `a, b < m`.
#[verifier::external_body]
pub fn add_mod(a: &[u64; 4], b: &[u64; 4], m: &[u64; 4]) -> (r: [u64; 4])
    requires lval(*a) < lval(*m), lval(*b) < lval(*m), lval(*m) < B64() * B64() * B64() * B64() / 4,
    ensures lval(r) == (lval(*a) + lval(*b)) % lval(*m),
{
    let mut s = [0u64; 4];
    let mut c = 0u64;
    for i in 0..4 {
        let t = a[i] as u128 + b[i] as u128 + c as u128;
        s[i] = t as u64;
        c = (t >> 64) as u64;
    }
    reduce_once(s, c, m)
}

/// `(a - b) mod m` for `a, b < m`.
#[verifier::external_body]
pub fn sub_mod(a: &[u64; 4], b: &[u64; 4], m: &[u64; 4]) -> (r: [u64; 4])
    requires lval(*a) < lval(*m), lval(*b) < lval(*m),
    ensures lval(r) == (lval(*a) - lval(*b)) % lval(*m),
{
    let mut d = [0u64; 4];
    let mut b_ = 0u64;
    for i in 0..4 {
        let t = (a[i] as u128).wrapping_sub(b[i] as u128 + b_ as u128);
        d[i] = t as u64;
        b_ = ((t >> 64) as u64) & 1;
    }
    let mask = b_.wrapping_neg();
    let mut c = 0u64;
    for i in 0..4 {
        let t = d[i] as u128 + (m[i] & mask) as u128 + c as u128;
        d[i] = t as u64;
        c = (t >> 64) as u64;
    }
    d
}

#[verifier::external_body]
fn reduce_once(x: [u64; 4], carry: u64, m: &[u64; 4]) -> [u64; 4] {
    let mut d = [0u64; 4];
    let mut b = 0u64;
    for i in 0..4 {
        let t = (x[i] as u128).wrapping_sub(m[i] as u128 + b as u128);
        d[i] = t as u64;
        b = ((t >> 64) as u64) & 1;
    }
    let take = (((b | b.wrapping_neg()) >> 63).wrapping_sub(1)) | carry.wrapping_neg();
    let mut out = [0u64; 4];
    for i in 0..4 {
        out[i] = x[i] ^ (take & (x[i] ^ d[i]));
    }
    out
}

/// Montgomery product `a b / 2^256 mod m` (CIOS), for odd `m < 2^254` and
/// `inv = -m^{-1} mod 2^64`.
#[verifier::external_body]
pub fn mont_mul(a: &[u64; 4], b: &[u64; 4], m: &[u64; 4], inv: u64, rinv: Ghost<int>) -> (r: [u64; 4])
    requires
        lval(*a) < lval(*m), lval(*b) < lval(*m),
        (B64() * B64() * B64() * B64() * rinv@) % lval(*m) == 1int % lval(*m),
    ensures lval(r) < lval(*m), lval(r) == (lval(*a) * lval(*b) * rinv@) % lval(*m),
{
    let mut t = [0u64; 6];
    for i in 0..4 {
        let mut c = 0u64;
        for j in 0..4 {
            let x = t[j] as u128 + (a[j] as u128) * (b[i] as u128) + c as u128;
            t[j] = x as u64;
            c = (x >> 64) as u64;
        }
        let x = t[4] as u128 + c as u128;
        t[4] = x as u64;
        t[5] = (x >> 64) as u64;
        let k = t[0].wrapping_mul(inv);
        let x = t[0] as u128 + (k as u128) * (m[0] as u128);
        let mut c = (x >> 64) as u64;
        for j in 1..4 {
            let x = t[j] as u128 + (k as u128) * (m[j] as u128) + c as u128;
            t[j - 1] = x as u64;
            c = (x >> 64) as u64;
        }
        let x = t[4] as u128 + c as u128;
        t[3] = x as u64;
        t[4] = t[5] + (x >> 64) as u64;
    }
    reduce_once([t[0], t[1], t[2], t[3]], t[4], m)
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
