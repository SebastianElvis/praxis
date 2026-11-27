//! `F_p2 = F_p[u]/(u^2 + 1)` on top of the verified `Fq`.
use super::fq::{self, Fq};
use crate::math::modq::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fq2 {
    pub c0: Fq,
    pub c1: Fq,
}

impl Fq2 {
    pub open spec fn wf(self) -> bool { self.c0.wf() && self.c1.wf() }
}

/// The spec product `(a0 + a1 u)(b0 + b1 u)` with `u^2 = -1`.
pub open spec fn mul_spec(a0: int, a1: int, b0: int, b1: int) -> (int, int) {
    ((a0 * b0 - a1 * b1) % P(), (a0 * b1 + a1 * b0) % P())
}

pub fn add(a: &Fq2, b: &Fq2) -> (r: Fq2)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.c0.v() == (a.c0.v() + b.c0.v()) % P(), r.c1.v() == (a.c1.v() + b.c1.v()) % P(),
{
    Fq2 { c0: fq::add(&a.c0, &b.c0), c1: fq::add(&a.c1, &b.c1) }
}

pub fn sub(a: &Fq2, b: &Fq2) -> (r: Fq2)
    requires a.wf(), b.wf(),
    ensures r.wf(), r.c0.v() == (a.c0.v() - b.c0.v()) % P(), r.c1.v() == (a.c1.v() - b.c1.v()) % P(),
{
    Fq2 { c0: fq::sub(&a.c0, &b.c0), c1: fq::sub(&a.c1, &b.c1) }
}

pub fn neg(a: &Fq2) -> (r: Fq2)
    requires a.wf(),
    ensures r.wf(), r.c0.v() == (-a.c0.v()) % P(), r.c1.v() == (-a.c1.v()) % P(),
{
    Fq2 { c0: fq::neg(&a.c0), c1: fq::neg(&a.c1) }
}

/// Karatsuba product: three `F_p` multiplications.
pub fn mul(a: &Fq2, b: &Fq2) -> (r: Fq2)
    requires a.wf(), b.wf(),
    ensures r.wf(), (r.c0.v(), r.c1.v()) == mul_spec(a.c0.v(), a.c1.v(), b.c0.v(), b.c1.v()),
{
    let v0 = fq::mul(&a.c0, &b.c0);
    let v1 = fq::mul(&a.c1, &b.c1);
    let sa = fq::add(&a.c0, &a.c1);
    let sb = fq::add(&b.c0, &b.c1);
    let s = fq::mul(&sa, &sb);
    let c0 = fq::sub(&v0, &v1);
    let t = fq::sub(&s, &v0);
    let c1 = fq::sub(&t, &v1);
    proof {
        let (x0, x1, y0, y1) = (a.c0.v(), a.c1.v(), b.c0.v(), b.c1.v());
        let m = P();
        lemma_p_mods(x0 * y0, x1 * y1);
        lemma_p_mods((x0 + x1) % m * ((y0 + y1) % m), x0 * y0);
        // c1 = ((x0+x1)(y0+y1) - x0 y0 - x1 y1) mod p = (x0 y1 + x1 y0) mod p.
        lemma_c1(x0, x1, y0, y1);
    }
    Fq2 { c0, c1 }
}

proof fn lemma_p_mods(x: int, y: int)
    ensures
        ((x % P()) - (y % P())) % P() == (x - y) % P(),
{
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(x, y, P());
}

proof fn lemma_c1(x0: int, x1: int, y0: int, y1: int)
    ensures
        ((((((x0 + x1) % P()) * ((y0 + y1) % P())) % P() - (x0 * y0) % P()) % P()) - (x1 * y1) % P()) % P()
            == (x0 * y1 + x1 * y0) % P(),
{
    let m = P();
    use vstd::arithmetic::div_mod::*;
    lemma_mul_mod_noop((x0 + x1), (y0 + y1), m);
    lemma_sub_mod_noop((x0 + x1) * (y0 + y1), x0 * y0, m);
    lemma_sub_mod_noop((x0 + x1) * (y0 + y1) - x0 * y0, x1 * y1, m);
    lemma_mod_twice((x0 + x1) * (y0 + y1) - x0 * y0, m);
    lemma_sub_mod_noop(((x0 + x1) * (y0 + y1) - x0 * y0) % m, x1 * y1, m);
    assert((x0 + x1) * (y0 + y1) - x0 * y0 - x1 * y1 == x0 * y1 + x1 * y0) by (nonlinear_arith);
    lemma_mod_twice((x0 + x1) * (y0 + y1), m);
    lemma_sub_mod_noop((x0 + x1) * (y0 + y1) % m, x0 * y0, m);
}

/// `!0` if the element is zero, else `0`, without a branch.
pub fn is_zero_mask(a: &Fq2) -> (r: u64)
    requires a.wf(),
    ensures r == (if a.c0.v() == 0 && a.c1.v() == 0 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 }),
{
    let m0 = fq::is_zero_mask(&a.c0);
    let m1 = fq::is_zero_mask(&a.c1);
    proof {
        assert((m0 & m1) == (if m0 == 0xffff_ffff_ffff_ffffu64 && m1 == 0xffff_ffff_ffff_ffffu64 { 0xffff_ffff_ffff_ffffu64 } else { 0u64 }))
            by (bit_vector)
            requires (m0 == 0 || m0 == 0xffff_ffff_ffff_ffffu64), (m1 == 0 || m1 == 0xffff_ffff_ffff_ffffu64);
    }
    m0 & m1
}

pub fn select(a: &Fq2, b: &Fq2, mask: u64) -> (r: Fq2)
    requires a.wf(), b.wf(), mask == 0 || mask == 0xffff_ffff_ffff_ffffu64,
    ensures r == (if mask == 0 { *a } else { *b }),
{
    Fq2 { c0: fq::select(&a.c0, &b.c0, mask), c1: fq::select(&a.c1, &b.c1, mask) }
}

/// `(c0 - c1 u) / (c0^2 + c1^2)`. If the norm is nonzero, the result is
/// the inverse. (The norm is nonzero for every nonzero element, because -1
/// is not a square mod p; the code does not rely on that fact.)
pub fn inverse(a: &Fq2) -> (r: Fq2)
    requires a.wf(),
    ensures
        r.wf(),
        (a.c0.v() * a.c0.v() + a.c1.v() * a.c1.v()) % P() != 0 ==>
            mul_spec(a.c0.v(), a.c1.v(), r.c0.v(), r.c1.v()) == (1int, 0int),
{
    let s0 = fq::mul(&a.c0, &a.c0);
    let s1 = fq::mul(&a.c1, &a.c1);
    let nrm = fq::add(&s0, &s1);
    let zero = fq::zero();
    let is0 = fq::is_zero(&nrm);
    let ni = if is0 { zero } else { fq::inverse(&nrm) };
    let r0 = fq::mul(&a.c0, &ni);
    let nc1 = fq::neg(&a.c1);
    let r1 = fq::mul(&nc1, &ni);
    proof {
        let (x0, x1) = (a.c0.v(), a.c1.v());
        let m = P();
        use vstd::arithmetic::div_mod::*;
        lemma_add_mod_noop(x0 * x0, x1 * x1, m);
        lemma_mod_twice(x0 * x0 + x1 * x1, m);
        if (x0 * x0 + x1 * x1) % m != 0 {
            let n = nrm.v();
            let i = ni.v();
            assert(n == (x0 * x0 + x1 * x1) % m);
            assert((n * i) % m == 1);
            // r0 = x0 i, r1 = -x1 i.
            // c0 = x0 r0 - x1 r1 = (x0^2 + x1^2) i = n i = 1.
            // c1 = x0 r1 + x1 r0 = -x0 x1 i + x1 x0 i = 0.
            lemma_inv_prod(x0, x1, i);
        }
    }
    Fq2 { c0: r0, c1: r1 }
}

proof fn lemma_inv_prod(x0: int, x1: int, i: int)
    requires 0 <= x0 < P(), 0 <= x1 < P(), ((((x0 * x0 + x1 * x1) % P()) * i) % P()) == 1,
    ensures
        mul_spec(x0, x1, (x0 * i) % P(), ((-x1) % P() * i) % P()) == (1int, 0int),
{
    let m = P();
    use vstd::arithmetic::div_mod::*;
    lemma_mul_mod_noop_left(x0 * x0 + x1 * x1, i, m);
    lemma_mul_mod_noop_right(x0, x0 * i, m);
    lemma_mul_mod_noop_right(x1, (-x1) % m * i, m);
    lemma_mul_mod_noop_left(-x1, i, m);
    lemma_mul_mod_noop_right(x1, (-x1) * i, m);
    lemma_mul_mod_noop_right(x0, (-x1) * i, m);
    lemma_mul_mod_noop_right(x1, x0 * i, m);
    lemma_sub_mod_noop(x0 * (x0 * i), x1 * ((-x1) * i), m);
    lemma_add_mod_noop(x0 * ((-x1) * i), x1 * (x0 * i), m);
    lemma_sub_mod_noop(x0 * ((x0 * i) % m), x1 * (((-x1) % m * i) % m), m);
    lemma_add_mod_noop(x0 * (((-x1) % m * i) % m), x1 * ((x0 * i) % m), m);
    assert(x0 * (x0 * i) - x1 * ((-x1) * i) == (x0 * x0 + x1 * x1) * i) by (nonlinear_arith);
    assert(x0 * ((-x1) * i) + x1 * (x0 * i) == 0) by (nonlinear_arith);
    lemma_mul_mod_noop_right(x0, (-x1) % m * i, m);
}

} // verus!
