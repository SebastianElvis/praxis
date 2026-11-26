//! Little-endian byte encodings of natural numbers.
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `2^64`.
pub open spec fn U64_END() -> int { 0x1_0000_0000_0000_0000 }

/// `256^k`.
pub open spec fn pow256(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 256 * pow256((k - 1) as nat) }
}

/// The `k` little-endian bytes of `n` (mod `256^k`).
pub open spec fn le_bytes(n: nat, k: nat) -> Seq<u8>
    decreases k,
{
    if k == 0 { Seq::empty() } else { seq![(n % 256) as u8] + le_bytes(n / 256, (k - 1) as nat) }
}

/// The value of little-endian bytes.
pub open spec fn le_val(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] as nat + 256 * le_val(s.drop_first()) }
}


pub broadcast proof fn lemma_le_bytes_len(n: nat, k: nat)
    ensures #[trigger] le_bytes(n, k).len() == k,
    decreases k,
{
    if k > 0 {
        lemma_le_bytes_len(n / 256, (k - 1) as nat);
    }
}

pub proof fn lemma_pow256(a: nat, b: nat)
    requires a <= b,
    ensures 1 <= pow256(a) <= pow256(b), pow256(8) == U64_END(),
    decreases b,
{
    reveal_with_fuel(pow256, 9);
    if a < b {
        lemma_pow256(a, (b - 1) as nat);
    } else if a > 0 {
        lemma_pow256((a - 1) as nat, (a - 1) as nat);
    }
}

/// Bytes are the encoding of their value.
pub proof fn lemma_le_val_bytes(s: Seq<u8>)
    ensures le_bytes(le_val(s), s.len()) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_first();
        lemma_le_val_bytes(t);
        lemma_fundamental_div_mod_converse(le_val(s) as int, 256, le_val(t) as int, s[0] as int);
        assert(le_bytes(le_val(s), s.len()) =~= s);
    }
}

/// A number below `256^k` is the value of its `k` bytes.
pub proof fn lemma_le_bytes_val(n: nat, k: nat)
    requires n < pow256(k),
    ensures le_val(le_bytes(n, k)) == n,
    decreases k,
{
    if k > 0 {
        let s = le_bytes(n, k);
        assert(s.drop_first() =~= le_bytes(n / 256, (k - 1) as nat));
        lemma_fundamental_div_mod(n as int, 256);
        lemma_le_bytes_val(n / 256, (k - 1) as nat);
    }
}


} // verus!
