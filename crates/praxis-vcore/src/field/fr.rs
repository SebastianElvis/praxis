//! The field `F_q` of BN254 in Montgomery form, as `ark_bn254::Fr` stores it.
//!
//! All bodies are verified. `v()` is `mv(lval(l), rinv(), Q())`, and
//! `R rinv() = 1 mod Q` (see `lemma_constants`).
use super::limbs::*;
use crate::math::modq::*;
use crate::math::powlemmas::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The modulus `Q` as limbs.
pub const MOD: [u64; 4] = [4891460686036598785, 2896914383306846353, 13281191951274694749, 3486998266802970665];
/// `-m^{-1} mod 2^64`.
pub const INV: u64 = 14042775128853446655u64;
/// `m - 2`, the Fermat exponent.
pub const MOD_M2: [u64; 4] = [4891460686036598783, 2896914383306846353, 13281191951274694749, 3486998266802970665];
/// `R mod m` with `R = 2^256`: the Montgomery form of 1.
pub const R1: [u64; 4] = [12436184717236109307, 3962172157175319849, 7381016538464732718, 1011752739694698287];
/// `R^2 mod m`.
pub const R2: [u64; 4] = [1997599621687373223, 6052339484930628067, 10108755138030829701, 150537098327114917];

/// `R^{-1} mod m`.
pub open spec fn rinv() -> int { 9915499612839321149637521777990102151350674507940716049588462388200839649614int }

/// An element of `F_q`: limbs `l` hold `x R mod m` for the value `x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fr {
    pub l: [u64; 4],
}

impl Fr {
    /// The limbs are below the modulus.
    pub open spec fn wf(self) -> bool { lval(self.l) < Q() }

    /// The value of the element, in `[0, m)`.
    pub open spec fn v(self) -> int { (lval(self.l) * rinv()) % Q() }
}

/// `MOD`, `R1`, and `R2` have the values their names state.
pub proof fn lemma_constants()
    ensures
        lval(MOD) == Q(),
        lval(R1) == (B64() * B64() * B64() * B64()) % Q(),
        lval(R2) == (B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()) % Q(),
        (B64() * B64() * B64() * B64() * rinv()) % Q() == 1,
        lval(MOD) < B64() * B64() * B64() * B64() / 4,
        (MOD[0] as int * INV as int + 1) % B64() == 0,
        lval(R1) < Q(),
        lval(R2) < Q(),
        B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()
            == (B64() * B64() * B64() * B64()) * (B64() * B64() * B64() * B64()),
{
    assert(lval(MOD) == Q()) by (compute_only);
    assert(lval(R1) == (B64() * B64() * B64() * B64()) % Q()) by (compute_only);
    assert(lval(R2) == (B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()) % Q()) by (compute_only);
    assert((B64() * B64() * B64() * B64() * rinv()) % Q() == 1) by (compute_only);
    assert(lval(MOD) < B64() * B64() * B64() * B64() / 4) by (compute_only);
    assert((MOD[0] as int * INV as int + 1) % B64() == 0) by (compute_only);
    assert(lval(R1) < Q()) by (compute_only);
    assert(lval(R2) < Q()) by (compute_only);
    assert(B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()
        == (B64() * B64() * B64() * B64()) * (B64() * B64() * B64() * B64())) by (compute_only);
}

pub fn zero() -> (r: Fr)
    ensures r.wf(), r.v() == 0,
{
    let r = Fr { l: [0; 4] };
    proof {
        lemma_q_pos();
        assert(lval(r.l) == 0);
    }
    r
}

pub fn one() -> (r: Fr)
    ensures r.wf(), r.v() == 1,
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_one(B64() * B64() * B64() * B64(), rinv(), Q());
    }
    Fr { l: R1 }
}

pub fn from_u64(x: u64) -> (r: Fr)
    ensures r.wf(), r.v() == x as int % Q(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        assert(lval([x, 0, 0, 0]) == x);
        lemma_mv_from(x as int, B64() * B64() * B64() * B64(), rinv(), Q());
    }
    Fr { l: mont_mul(&[x, 0, 0, 0], &R2, &MOD, INV, Ghost(rinv())) }
}

pub fn add(a: &Fr, b: &Fr) -> (r: Fr)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() + b.v()) % Q(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_add(lval(a.l), lval(b.l), rinv(), Q());
    }
    let r = Fr { l: add_mod(&a.l, &b.l, &MOD) };
    proof { lemma_canon_ops(lval(a.l), lval(b.l)); }
    r
}

pub fn sub(a: &Fr, b: &Fr) -> (r: Fr)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() - b.v()) % Q(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_sub(lval(a.l), lval(b.l), rinv(), Q());
    }
    let r = Fr { l: sub_mod(&a.l, &b.l, &MOD) };
    proof { lemma_canon_ops(lval(a.l), lval(b.l)); }
    r
}

pub fn neg(a: &Fr) -> (r: Fr)
    requires a.wf(),
    ensures r.wf(), r.v() == (-a.v()) % Q(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        assert(lval([0u64, 0, 0, 0]) == 0);
        lemma_mv_sub(0, lval(a.l), rinv(), Q());
        assert(mv(0, rinv(), Q()) == 0);
        lemma_canon_ops(0, lval(a.l));
    }
    Fr { l: sub_mod(&[0; 4], &a.l, &MOD) }
}

pub fn mul(a: &Fr, b: &Fr) -> (r: Fr)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() * b.v()) % Q(),
{
    proof {
        lemma_constants();
        lemma_q_pos();
        lemma_mv_mul(lval(a.l), lval(b.l), rinv(), Q());
    }
    Fr { l: mont_mul(&a.l, &b.l, &MOD, INV, Ghost(rinv())) }
}

pub fn eq(a: &Fr, b: &Fr) -> (r: bool)
    requires a.wf(), b.wf(),
    ensures r == (a.v() == b.v()),
{
    let r = eq_limbs(&a.l, &b.l);
    proof { lemma_v_inj(*a, *b); }
    r
}

pub fn is_zero(a: &Fr) -> (r: bool)
    requires a.wf(),
    ensures r == (a.v() == 0),
{
    let z = zero();
    eq(a, &z)
}

/// Distinct canonical limbs give distinct values (multiplication by `R^{-1}` is injective).
pub proof fn lemma_v_inj(a: Fr, b: Fr)
    requires a.wf(), b.wf(),
    ensures (a.v() == b.v()) == (lval(a.l) == lval(b.l)),
{
    lemma_constants();
    lemma_lval_bound(a.l);
    lemma_lval_bound(b.l);
    lemma_mv_inj(lval(a.l), lval(b.l), B64() * B64() * B64() * B64(), rinv(), Q());
}

/// `a^e`, for the exponent `e` given as limbs, with a fixed schedule:
/// one squaring for each of the 256 bits, from bit 255 down to bit 0.
pub fn pow(a: &Fr, e: &[u64; 4]) -> (r: Fr)
    requires a.wf(),
    ensures r.wf(), r.v() == fpow(a.v(), lval(*e) as nat),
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
            acc.v() == mpow(a.v(), lhi(*e, w as int) as nat, Q()),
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
                acc.v() == mpow(a.v(), (h * pow2((64 - s) as nat) + x as int / (pow2(s as nat) as int)) as nat, Q()),
            decreases s,
        {
            s = s - 1;
            proof { lemma_bits_step(h, x, s); }
            let ghost n = (h * pow2((63 - s) as nat) + x as int / (pow2((s + 1) as nat) as int)) as nat;
            let ghost bit = ((x >> s) & 1) as int;
            proof { lemma_mpow_step(a.v(), n, bit, Q()); }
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
    proof { lemma_fpow_mpow(a.v(), lval(*e) as nat); }
    acc
}

/// The inverse `a^{m-2}` of a nonzero element (Fermat).
pub fn inverse(a: &Fr) -> (r: Fr)
    requires a.wf(), a.v() != 0,
    ensures r.wf(), (a.v() * r.v()) % Q() == 1,
{
    let r = pow(a, &MOD_M2);
    proof {
        lemma_constants();
        assert(lval(MOD_M2) == Q() - 2) by (compute_only);
        axiom_fermat_q(a.v());
    }
    r
}

/// The canonical limbs of the value (out of Montgomery form).
pub fn to_canonical(a: &Fr) -> (r: [u64; 4])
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
pub fn select(a: &Fr, b: &Fr, mask: u64) -> (r: Fr)
    requires a.wf(), b.wf(), mask == 0 || mask == 0xffff_ffff_ffff_ffffu64,
    ensures r == (if mask == 0 { *a } else { *b }),
{
    Fr { l: super::ct::select_limbs(&a.l, &b.l, mask) }
}

/// `!0` if the value is zero, else `0`, without a branch.
pub fn is_zero_mask(a: &Fr) -> (r: u64)
    requires a.wf(),
    ensures r == (if a.v() == 0 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 }),
{
    let r = super::ct::mask_is_zero_limbs(&a.l);
    proof {
        let z = Fr { l: [0u64, 0, 0, 0] };
        assert(lval(z.l) == 0);
        lemma_constants();
        lemma_v_inj(*a, z);
        assert(z.v() == 0);
    }
    r
}

} // verus!
