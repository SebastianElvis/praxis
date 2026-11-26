//! The search cap of `Dec`: `min(B, ceil(10 g sqrt(N + 4)))`, exactly, in
//! integers (spec: `spec::dec::is_search_cap`).
use vstd::prelude::*;

verus! {

/// The least `c >= 0` with `c * c >= s`.
pub fn ceil_sqrt(s: u128) -> (c: u128)
    ensures c * c >= s, c == 0 || (c - 1) * (c - 1) < s,
{
    // Invariant: lo * lo < s or lo == 0 < ... ; hi * hi >= s.
    if s == 0 {
        return 0;
    }
    let mut lo: u128 = 0; // lo * lo < s
    let mut hi: u128 = 0x1_0000_0000_0000_0000; // hi * hi = 2^128 > s
    assert(hi * hi > s) by (nonlinear_arith) requires hi == 0x1_0000_0000_0000_0000u128, s < 0x1_0000_0000_0000_0000_0000_0000_0000_0000;
    while hi - lo > 1
        invariant lo < hi, hi <= 0x1_0000_0000_0000_0000u128, lo * lo < s, hi * hi >= s,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        assert(mid <= 0xffff_ffff_ffff_ffffu128);
        assert(mid * mid <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001u128) by (nonlinear_arith)
            requires mid <= 0xffff_ffff_ffff_ffffu128;
        let m2 = mid * mid;
        if m2 >= s {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    assert(hi - 1 == lo);
    hi
}

/// `min(b, ceil_sqrt(100 g^2 (n_vars + 4)))`. Returns `None` if
/// `100 g^2 (n_vars + 4)` does not fit in `u128`; the caller rejects such
/// parameters.
pub fn search_cap(g: u64, n_vars: u64, b: u128) -> (cap: Option<u128>)
    ensures
        cap matches Some(c) ==> {
            let s = 100 * (g as int) * (g as int) * (n_vars as int + 4);
            exists|r: int| #![trigger r * r] 0 <= r && r * r >= s && (r == 0 || (r - 1) * (r - 1) < s)
                && c == if b <= r { b as int } else { r }
        },
        100 * (g as int) * (g as int) * (n_vars as int + 4) <= u128::MAX ==> cap is Some,
{
    assert((g as u128) * (g as u128) <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001u128) by (nonlinear_arith)
        requires g <= 0xffff_ffff_ffff_ffffu64;
    let g2 = (g as u128) * (g as u128);
    let n4 = n_vars as u128 + 4;
    proof {
        assert(100 * (g as int) * (g as int) * (n_vars as int + 4) == (g2 as int * n4 as int) * 100) by (nonlinear_arith)
            requires g2 == (g as u128) * (g as u128), n4 == n_vars as u128 + 4;
        assert(g2 as int * n4 as int <= (g2 as int * n4 as int) * 100) by (nonlinear_arith)
            requires g2 >= 0, n4 >= 0;
    }
    let t = g2.checked_mul(n4)?;
    let s = t.checked_mul(100)?;
    let r = ceil_sqrt(s);
    proof {
        assert(s as int == 100 * (g as int) * (g as int) * (n_vars as int + 4)) by (nonlinear_arith)
            requires g2 == (g as u128) * (g as u128), n4 == n_vars as u128 + 4, t == g2 * n4, s == t * 100;
        let ri = r as int;
        assert(ri * ri >= s as int && (ri == 0 || (ri - 1) * (ri - 1) < s as int));
    }
    Some(if b <= r { b } else { r })
}

} // verus!
