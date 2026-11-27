//! The field `F_p` of BN254 in Montgomery form, as `ark_bn254::Fq` stores it.
//!
//! All bodies are verified. `v()` is `mv(lval(l), rinv(), P())`, and
//! `R rinv() = 1 mod P` (see `lemma_constants`).
use super::limbs::*;
use crate::math::modq::*;
use crate::math::powlemmas::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The modulus `P` as limbs.
pub const MOD: [u64; 4] = [4332616871279656263, 10917124144477883021, 13281191951274694749, 3486998266802970665];
/// `-m^{-1} mod 2^64`.
pub const INV: u64 = 9786893198990664585u64;
/// `m - 2`, the Fermat exponent.
pub const MOD_M2: [u64; 4] = [4332616871279656261, 10917124144477883021, 13281191951274694749, 3486998266802970665];
/// `R mod m` with `R = 2^256`: the Montgomery form of 1.
pub const R1: [u64; 4] = [15230403791020821917, 754611498739239741, 7381016538464732716, 1011752739694698287];
/// `R^2 mod m`.
pub const R2: [u64; 4] = [17522657719365597833, 13107472804851548667, 5164255478447964150, 493319470278259999];

/// `R^{-1} mod m`.
pub open spec fn rinv() -> int { 20988524275117001072002809824448087578619730785600314334253784976379291040311int }

/// An element of `F_p`: limbs `l` hold `x R mod m` for the value `x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fq {
    pub l: [u64; 4],
}

impl Fq {
    /// The limbs are below the modulus.
    pub open spec fn wf(self) -> bool { lval(self.l) < P() }

    /// The value of the element, in `[0, m)`.
    pub open spec fn v(self) -> int { (lval(self.l) * rinv()) % P() }
}

/// `MOD`, `R1`, and `R2` have the values their names state.
pub proof fn lemma_constants()
    ensures
        lval(MOD) == P(),
        lval(R1) == (B64() * B64() * B64() * B64()) % P(),
        lval(R2) == (B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()) % P(),
        (B64() * B64() * B64() * B64() * rinv()) % P() == 1,
        lval(MOD) < B64() * B64() * B64() * B64() / 4,
        (MOD[0] as int * INV as int + 1) % B64() == 0,
        lval(R1) < P(),
        lval(R2) < P(),
        B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()
            == (B64() * B64() * B64() * B64()) * (B64() * B64() * B64() * B64()),
{
    assert(lval(MOD) == P()) by (compute_only);
    assert(lval(R1) == (B64() * B64() * B64() * B64()) % P()) by (compute_only);
    assert(lval(R2) == (B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()) % P()) by (compute_only);
    assert((B64() * B64() * B64() * B64() * rinv()) % P() == 1) by (compute_only);
    assert(lval(MOD) < B64() * B64() * B64() * B64() / 4) by (compute_only);
    assert((MOD[0] as int * INV as int + 1) % B64() == 0) by (compute_only);
    assert(lval(R1) < P()) by (compute_only);
    assert(lval(R2) < P()) by (compute_only);
    assert(B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()
        == (B64() * B64() * B64() * B64()) * (B64() * B64() * B64() * B64())) by (compute_only);
}

pub fn zero() -> (r: Fq)
    ensures r.wf(), r.v() == 0,
{
    let r = Fq { l: [0; 4] };
    proof {
        lemma_q_pos();
        assert(lval(r.l) == 0);
    }
    r
}

pub fn one() -> (r: Fq)
    ensures r.wf(), r.v() == 1,
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_one(B64() * B64() * B64() * B64(), rinv(), P());
    }
    Fq { l: R1 }
}

pub fn from_u64(x: u64) -> (r: Fq)
    ensures r.wf(), r.v() == x as int % P(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        assert(lval([x, 0, 0, 0]) == x);
        lemma_mv_from(x as int, B64() * B64() * B64() * B64(), rinv(), P());
    }
    Fq { l: mont_mul(&[x, 0, 0, 0], &R2, &MOD, INV, Ghost(rinv())) }
}

pub fn add(a: &Fq, b: &Fq) -> (r: Fq)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() + b.v()) % P(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_add(lval(a.l), lval(b.l), rinv(), P());
    }
    let r = Fq { l: add_mod(&a.l, &b.l, &MOD) };
    proof { lemma_canon_ops(lval(a.l), lval(b.l)); }
    r
}

pub fn sub(a: &Fq, b: &Fq) -> (r: Fq)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() - b.v()) % P(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_sub(lval(a.l), lval(b.l), rinv(), P());
    }
    let r = Fq { l: sub_mod(&a.l, &b.l, &MOD) };
    proof { lemma_canon_ops(lval(a.l), lval(b.l)); }
    r
}

pub fn neg(a: &Fq) -> (r: Fq)
    requires a.wf(),
    ensures r.wf(), r.v() == (-a.v()) % P(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        assert(lval([0u64, 0, 0, 0]) == 0);
        lemma_mv_sub(0, lval(a.l), rinv(), P());
        assert(mv(0, rinv(), P()) == 0);
        lemma_canon_ops(0, lval(a.l));
    }
    Fq { l: sub_mod(&[0; 4], &a.l, &MOD) }
}

pub fn mul(a: &Fq, b: &Fq) -> (r: Fq)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() * b.v()) % P(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_mul(lval(a.l), lval(b.l), rinv(), P());
    }
    Fq { l: mont_mul(&a.l, &b.l, &MOD, INV, Ghost(rinv())) }
}

pub fn eq(a: &Fq, b: &Fq) -> (r: bool)
    requires a.wf(), b.wf(),
    ensures r == (a.v() == b.v()),
{
    let r = eq_limbs(&a.l, &b.l);
    proof { lemma_v_inj(*a, *b); }
    r
}

pub fn is_zero(a: &Fq) -> (r: bool)
    requires a.wf(),
    ensures r == (a.v() == 0),
{
    let z = zero();
    eq(a, &z)
}

/// Distinct canonical limbs give distinct values (multiplication by `R^{-1}` is injective).
pub proof fn lemma_v_inj(a: Fq, b: Fq)
    requires a.wf(), b.wf(),
    ensures (a.v() == b.v()) == (lval(a.l) == lval(b.l)),
{
    lemma_constants();
    lemma_lval_bound(a.l);
    lemma_lval_bound(b.l);
    lemma_mv_inj(lval(a.l), lval(b.l), B64() * B64() * B64() * B64(), rinv(), P());
}

/// `a^e`, for the exponent `e` given as limbs, with a fixed schedule:
/// one squaring for each of the 256 bits, from bit 255 down to bit 0.
pub fn pow(a: &Fq, e: &[u64; 4]) -> (r: Fq)
    requires a.wf(),
    ensures r.wf(), r.v() == ppow(a.v(), lval(*e) as nat),
{
    let mut acc = one();
    proof {
        lemma_q_pos();
        lemma_lhi(*e, 4);
    }
    let mut w: usize = 4;
    // Invariant: acc = a^(value of limbs w..4).
    while w > 0
        invariant
            w <= 4, a.wf(), acc.wf(),
            acc.v() == mpow(a.v(), lhi(*e, w as int) as nat, P()),
        decreases w,
    {
        w = w - 1;
        let x = e[w];
        let ghost h = lhi(*e, w + 1);
        proof {
            lemma_lhi(*e, w + 1);
            lemma_bits_ends(h, x);
        }
        let mut s: u64 = 64;
        // Invariant: acc = a^(h 2^(64 - s) + x / 2^s), the bits above bit s.
        while s > 0
            invariant
                s <= 64, a.wf(), acc.wf(), h >= 0,
                acc.v() == mpow(a.v(), (h * pow2((64 - s) as nat) + x as int / (pow2(s as nat) as int)) as nat, P()),
            decreases s,
        {
            s = s - 1;
            proof { lemma_bits_step(h, x, s); }
            let ghost n = (h * pow2((63 - s) as nat) + x as int / (pow2((s + 1) as nat) as int)) as nat;
            let ghost bit = ((x >> s) & 1) as int;
            proof { lemma_mpow_step(a.v(), n, bit, P()); }
            acc = mul(&acc, &acc);
            if (x >> s) & 1 == 1 {
                acc = mul(&acc, a);
            }
        }
        proof {
            reveal_with_fuel(lhi, 2);
            lemma_lhi(*e, w as int);
        }
    }
    proof { lemma_ppow_mpow(a.v(), lval(*e) as nat); }
    acc
}

/// The inverse `a^{m-2}` of a nonzero element (Fermat).
pub fn inverse(a: &Fq) -> (r: Fq)
    requires a.wf(), a.v() != 0,
    ensures r.wf(), (a.v() * r.v()) % P() == 1,
{
    let r = pow(a, &MOD_M2);
    proof {
        lemma_constants();
        assert(lval(MOD_M2) == P() - 2) by (compute_only);
        axiom_fermat_p(a.v());
    }
    r
}

/// The canonical limbs of the value (out of Montgomery form).
pub fn to_canonical(a: &Fq) -> (r: [u64; 4])
    requires a.wf(),
    ensures lval(r) == a.v(),
{
    proof {
        lemma_constants();
        assert(lval([1u64, 0, 0, 0]) == 1);
    }
    let r = mont_mul(&a.l, &[1u64, 0, 0, 0], &MOD, INV, Ghost(rinv()));
    proof {
        assert(lval(a.l) * 1 * rinv() == lval(a.l) * rinv());
    }
    r
}

/// `a` where `mask == 0`, `b` where `mask == !0`, without a branch.
pub fn select(a: &Fq, b: &Fq, mask: u64) -> (r: Fq)
    requires a.wf(), b.wf(), mask == 0 || mask == 0xffff_ffff_ffff_ffffu64,
    ensures r == (if mask == 0 { *a } else { *b }),
{
    Fq { l: super::ct::select_limbs(&a.l, &b.l, mask) }
}

/// `!0` if the value is zero, else `0`, without a branch.
pub fn is_zero_mask(a: &Fq) -> (r: u64)
    requires a.wf(),
    ensures r == (if a.v() == 0 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 }),
{
    let r = super::ct::mask_is_zero_limbs(&a.l);
    proof {
        let z = Fq { l: [0u64, 0, 0, 0] };
        assert(lval(z.l) == 0);
        lemma_constants();
        lemma_v_inj(*a, z);
        assert(z.v() == 0);
    }
    r
}

} // verus!
