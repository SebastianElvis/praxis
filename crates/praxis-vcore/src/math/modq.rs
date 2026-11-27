//! Arithmetic modulo the BN254 group order `q` and base-field prime `p`.
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The order `q` of the BN254 groups (the scalar field `F_q`).
pub open spec fn Q() -> int {
    21888242871839275222246405745257275088548364400416034343698204186575808495617int
}

/// The BN254 base-field prime `p`.
pub open spec fn P() -> int {
    21888242871839275222246405745257275088696311157297823662689037894645226208583int
}

/// `2^64`. Inlined, so that the solver sees a numeral.
#[verifier::inline]
pub open spec fn B64() -> int {
    0x1_0000_0000_0000_0000int
}

/// Integer value of 4 little-endian 64-bit limbs.
pub open spec fn lval(l: [u64; 4]) -> int {
    l[0] as int + B64() * (l[1] as int + B64() * (l[2] as int + B64() * l[3] as int))
}

/// Field operations on canonical representatives in `[0, m)`.
pub open spec fn fadd(a: int, b: int) -> int { (a + b) % Q() }
pub open spec fn fsub(a: int, b: int) -> int { (a - b) % Q() }
pub open spec fn fneg(a: int) -> int { (-a) % Q() }
pub open spec fn fmul(a: int, b: int) -> int { (a * b) % Q() }

/// `a^e mod q`.
pub open spec fn fpow(a: int, e: nat) -> int
    decreases e,
{
    if e == 0 { 1int % Q() } else { fmul(a, fpow(a, (e - 1) as nat)) }
}

/// `a` is canonical: `0 <= a < q`.
pub open spec fn canon(a: int) -> bool { 0 <= a < Q() }

pub proof fn lemma_q_pos()
    ensures Q() > 1, P() > 1,
{
}

pub proof fn lemma_canon_ops(a: int, b: int)
    ensures canon(fadd(a, b)), canon(fsub(a, b)), canon(fneg(a)), canon(fmul(a, b)),
{
    lemma_q_pos();
    lemma_mod_bound(a + b, Q());
    lemma_mod_bound(a - b, Q());
    lemma_mod_bound(-a, Q());
    lemma_mod_bound(a * b, Q());
}

pub proof fn lemma_canon_mod(a: int)
    requires canon(a),
    ensures a % Q() == a,
{
    lemma_small_mod(a as nat, Q() as nat);
}

/// `(a % q) op b` and `a op b` agree mod q, for `+` and `*`.
pub proof fn lemma_mod_noops(a: int, b: int)
    ensures
        fadd(a % Q(), b) == fadd(a, b),
        fadd(a, b % Q()) == fadd(a, b),
        fmul(a % Q(), b) == fmul(a, b),
        fmul(a, b % Q()) == fmul(a, b),
        fsub(a % Q(), b) == fsub(a, b),
        fsub(a, b % Q()) == fsub(a, b),
{
    lemma_q_pos();
    lemma_add_mod_noop(a, b, Q());
    lemma_mod_twice(a, Q());
    lemma_mod_twice(b, Q());
    lemma_add_mod_noop(a % Q(), b, Q());
    lemma_add_mod_noop(a, b % Q(), Q());
    lemma_mul_mod_noop_left(a, b, Q());
    lemma_mul_mod_noop_right(a, b, Q());
    lemma_sub_mod_noop(a, b, Q());
    lemma_sub_mod_noop(a % Q(), b, Q());
    lemma_sub_mod_noop(a, b % Q(), Q());
}

} // verus!

verus! {

/// `a^e mod p`.
pub open spec fn ppow(a: int, e: nat) -> int
    decreases e,
{
    if e == 0 { 1int % P() } else { (a * ppow(a, (e - 1) as nat)) % P() }
}

/// Fermat's little theorem for the prime `q` (trusted: `q` is prime).
pub axiom fn axiom_fermat_q(a: int)
    requires 0 < a < Q(),
    ensures (a * fpow(a, (Q() - 2) as nat)) % Q() == 1;

/// Fermat's little theorem for the prime `p` (trusted: `p` is prime).
pub axiom fn axiom_fermat_p(a: int)
    requires 0 < a < P(),
    ensures (a * ppow(a, (P() - 2) as nat)) % P() == 1;

} // verus!
