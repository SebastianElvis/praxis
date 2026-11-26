//! Branch-free masks and selection on limbs, for constant-time code.
use crate::math::modq::*;
use vstd::prelude::*;

verus! {

/// `!0` if `x == 0`, else `0`, without a branch.
pub fn mask_is_zero(x: u64) -> (r: u64)
    ensures r == (if x == 0 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 }),
{
    // -x mod 2^64 is (!x) + 1, written without overflow as !x + 1 with wrap.
    let nx = (!x).wrapping_add(1);
    let t = (x | nx) >> 63u32;
    proof {
        assert(t == (if x == 0 { 0u64 } else { 1u64 })) by (bit_vector)
            requires nx == (!x).wrapping_add(1), t == (x | nx) >> 63u32;
    }
    let r = t.wrapping_sub(1);
    proof {
        assert(r == (if x == 0 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 })) by (bit_vector)
            requires t == (if x == 0 { 0u64 } else { 1u64 }), r == t.wrapping_sub(1);
    }
    r
}

/// `!0` if all limbs are zero, else `0`.
pub fn mask_is_zero_limbs(a: &[u64; 4]) -> (r: u64)
    ensures r == (if lval(*a) == 0 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 }),
{
    let (a0, a1, a2, a3) = (a[0], a[1], a[2], a[3]);
    let o = a0 | a1 | a2 | a3;
    proof {
        assert((o == 0) == (a0 == 0 && a1 == 0 && a2 == 0 && a3 == 0)) by (bit_vector)
            requires o == a0 | a1 | a2 | a3;
        lemma_lval_zero(*a);
    }
    mask_is_zero(o)
}

proof fn lemma_lval_zero(a: [u64; 4])
    ensures (lval(a) == 0) == (a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0),
{
    let (a0, a1, a2, a3) = (a[0] as int, a[1] as int, a[2] as int, a[3] as int);
    assert(lval(a) >= a0 && lval(a) >= B64() * a1 && lval(a) >= B64() * B64() * a2 && lval(a) >= B64() * B64() * B64() * a3)
        by (nonlinear_arith)
        requires lval(a) == a0 + B64() * (a1 + B64() * (a2 + B64() * a3)), a0 >= 0, a1 >= 0, a2 >= 0, a3 >= 0, B64() > 0;
    assert(lval(a) == 0 ==> a1 == 0 && a2 == 0 && a3 == 0) by (nonlinear_arith)
        requires lval(a) >= B64() * a1, lval(a) >= B64() * B64() * a2, lval(a) >= B64() * B64() * B64() * a3,
            a1 >= 0, a2 >= 0, a3 >= 0, B64() > 0;
}

/// `a` where `mask == 0`, `b` where `mask == !0`, without a branch.
pub fn select_limbs(a: &[u64; 4], b: &[u64; 4], mask: u64) -> (r: [u64; 4])
    requires mask == 0 || mask == 0xffff_ffff_ffff_ffffu64,
    ensures r == (if mask == 0 { *a } else { *b }),
{
    let mut r = [0u64; 4];
    let mut i: usize = 0;
    while i < 4
        invariant
            i <= 4, mask == 0 || mask == 0xffff_ffff_ffff_ffffu64,
            forall|j: int| 0 <= j < i ==> r[j] == (if mask == 0 { a[j] } else { b[j] }),
        decreases 4 - i,
    {
        let (x, y) = (a[i], b[i]);
        let z = x ^ (mask & (x ^ y));
        proof {
            assert(z == (if mask == 0 { x } else { y })) by (bit_vector)
                requires z == x ^ (mask & (x ^ y)), mask == 0 || mask == 0xffff_ffff_ffff_ffffu64;
        }
        r[i] = z;
        i += 1;
    }
    proof {
        assert(r =~= (if mask == 0 { *a } else { *b }));
    }
    r
}

} // verus!
