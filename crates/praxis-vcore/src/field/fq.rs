//! The field `F_p` of BN254 in Montgomery form, as `ark_bn254::Fq` stores it.
//!
//! Status: bodies marked `external_body` are trusted until milestone W2
//! proves them.
use super::limbs::*;
use crate::math::modq::*;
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
{
    assert(lval(MOD) == P()) by (compute_only);
    assert(lval(R1) == (B64() * B64() * B64() * B64()) % P()) by (compute_only);
    assert(lval(R2) == (B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()) % P()) by (compute_only);
    assert((B64() * B64() * B64() * B64() * rinv()) % P() == 1) by (compute_only);
}

#[verifier::external_body]
pub fn zero() -> (r: Fq)
    ensures r.wf(), r.v() == 0,
{
    Fq { l: [0; 4] }
}

#[verifier::external_body]
pub fn one() -> (r: Fq)
    ensures r.wf(), r.v() == 1,
{
    Fq { l: R1 }
}

#[verifier::external_body]
pub fn from_u64(x: u64) -> (r: Fq)
    ensures r.wf(), r.v() == x as int % P(),
{
    Fq { l: mont_mul(&[x, 0, 0, 0], &R2, &MOD, INV, Ghost(rinv())) }
}

#[verifier::external_body]
pub fn add(a: &Fq, b: &Fq) -> (r: Fq)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() + b.v()) % P(),
{
    Fq { l: add_mod(&a.l, &b.l, &MOD) }
}

#[verifier::external_body]
pub fn sub(a: &Fq, b: &Fq) -> (r: Fq)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() - b.v()) % P(),
{
    Fq { l: sub_mod(&a.l, &b.l, &MOD) }
}

#[verifier::external_body]
pub fn neg(a: &Fq) -> (r: Fq)
    requires a.wf(),
    ensures r.wf(), r.v() == (-a.v()) % P(),
{
    Fq { l: sub_mod(&[0; 4], &a.l, &MOD) }
}

#[verifier::external_body]
pub fn mul(a: &Fq, b: &Fq) -> (r: Fq)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() * b.v()) % P(),
{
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
#[verifier::external_body]
pub proof fn lemma_v_inj(a: Fq, b: Fq)
    requires a.wf(), b.wf(),
    ensures (a.v() == b.v()) == (lval(a.l) == lval(b.l)),
{
}

/// `a^e`, for the exponent `e` given as limbs, with a fixed schedule.
#[verifier::external_body]
pub fn pow(a: &Fq, e: &[u64; 4]) -> (r: Fq)
    requires a.wf(),
    ensures r.wf(), r.v() == ppow(a.v(), lval(*e) as nat),
{
    let mut acc = one();
    for i in 0..256usize {
        let i = 255 - i;
        acc = mul(&acc, &acc);
        if (e[i / 64] >> (i % 64)) & 1 == 1 {
            acc = mul(&acc, a);
        }
    }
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

} // verus!
