//! The field `F_q` of BN254 in Montgomery form, as `ark_bn254::Fr` stores it.
//!
//! Status: bodies marked `external_body` are trusted until milestone W2
//! proves them.
use super::limbs::*;
use crate::math::modq::*;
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
{
    assert(lval(MOD) == Q()) by (compute_only);
    assert(lval(R1) == (B64() * B64() * B64() * B64()) % Q()) by (compute_only);
    assert(lval(R2) == (B64() * B64() * B64() * B64() * B64() * B64() * B64() * B64()) % Q()) by (compute_only);
    assert((B64() * B64() * B64() * B64() * rinv()) % Q() == 1) by (compute_only);
}

#[verifier::external_body]
pub fn zero() -> (r: Fr)
    ensures r.wf(), r.v() == 0,
{
    Fr { l: [0; 4] }
}

#[verifier::external_body]
pub fn one() -> (r: Fr)
    ensures r.wf(), r.v() == 1,
{
    Fr { l: R1 }
}

#[verifier::external_body]
pub fn from_u64(x: u64) -> (r: Fr)
    ensures r.wf(), r.v() == x as int % Q(),
{
    Fr { l: mont_mul(&[x, 0, 0, 0], &R2, &MOD, INV, Ghost(rinv())) }
}

#[verifier::external_body]
pub fn add(a: &Fr, b: &Fr) -> (r: Fr)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() + b.v()) % Q(),
{
    Fr { l: add_mod(&a.l, &b.l, &MOD) }
}

#[verifier::external_body]
pub fn sub(a: &Fr, b: &Fr) -> (r: Fr)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() - b.v()) % Q(),
{
    Fr { l: sub_mod(&a.l, &b.l, &MOD) }
}

#[verifier::external_body]
pub fn neg(a: &Fr) -> (r: Fr)
    requires a.wf(),
    ensures r.wf(), r.v() == (-a.v()) % Q(),
{
    Fr { l: sub_mod(&[0; 4], &a.l, &MOD) }
}

#[verifier::external_body]
pub fn mul(a: &Fr, b: &Fr) -> (r: Fr)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.v() == (a.v() * b.v()) % Q(),
{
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
#[verifier::external_body]
pub proof fn lemma_v_inj(a: Fr, b: Fr)
    requires a.wf(), b.wf(),
    ensures (a.v() == b.v()) == (lval(a.l) == lval(b.l)),
{
}

/// `a^e`, for the exponent `e` given as limbs, with a fixed schedule.
#[verifier::external_body]
pub fn pow(a: &Fr, e: &[u64; 4]) -> (r: Fr)
    requires a.wf(),
    ensures r.wf(), r.v() == fpow(a.v(), lval(*e) as nat),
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

} // verus!
