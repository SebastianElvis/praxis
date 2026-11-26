//! Quadratic forms over `F_p` (`QExpr` of praxis-groth16) and the normal
//! form of `Builder::enforce`.
//!
//! A `VQExpr` holds `sum g X_a X_b + sum g X_a + c`. Its products and
//! linear terms are lists sorted by atom (as the `BTreeMap` of the old
//! code). The value `qv` at an assignment is the integer sum. Each
//! operation keeps the value modulo `p`; `normal` gives the relation of
//! `Builder::enforce` with the same value. The proofs do not use the sort
//! order: it only fixes the shape of the output.
use super::algebra::*;
use super::lin::*;
use crate::field::fq::{self, Fq};
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The order key of an atom. It sorts as the derived `Ord` of `VAt`.
pub open spec fn akey(x: VAt) -> int {
    match x {
        VAt::Fp(i) => i as int,
        VAt::Bit(j) => 0x1_0000_0000 + j as int,
    }
}

pub fn key(x: VAt) -> (k: u64)
    ensures k == akey(x),
{
    match x {
        VAt::Fp(i) => i as u64,
        VAt::Bit(j) => 0x1_0000_0000u64 + j as u64,
    }
}

pub proof fn lemma_key_inj(x: VAt, y: VAt)
    requires akey(x) == akey(y),
    ensures x == y,
{
}

/// A product entry `g X_a X_b`.
pub type QE = (VAt, VAt, Fq);

pub open spec fn qf(a: Asg) -> spec_fn(QE) -> int {
    |e: QE| e.2.v() * (a(e.0) * a(e.1))
}

pub open spec fn qsum(s: Seq<QE>, a: Asg) -> int {
    gsum(s, qf(a))
}

pub open spec fn qwf(s: Seq<QE>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).2.wf()
}

/// A quadratic form `sum g X_a X_b + sum g X_a + c`.
#[derive(Clone, Debug)]
pub struct VQExpr {
    pub quad: Vec<QE>,
    pub lin: Vec<Tm>,
    pub c: Fq,
}

impl VQExpr {
    pub open spec fn wf(&self) -> bool {
        qwf(self.quad@) && twf(self.lin@) && self.c.wf()
    }
}

/// The value of a quadratic form.
pub open spec fn qv(q: VQExpr, a: Asg) -> int {
    qsum(q.quad@, a) + tms(q.lin@, a) + q.c.v()
}

/// The position of `(kx, ky)` in a sorted product list.
fn qpos(v: &Vec<QE>, kx: u64, ky: u64) -> (i: usize)
    ensures i <= v.len(),
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant lo <= hi <= v.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let (a, b, _) = v[mid];
        let (ka, kb) = (key(a), key(b));
        if ka < kx || (ka == kx && kb < ky) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The position of `kx` in a sorted term list.
fn lpos(v: &Vec<Tm>, kx: u64) -> (i: usize)
    ensures i <= v.len(),
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant lo <= hi <= v.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if key(v[mid].0) < kx {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Add `g` to the coefficient of `X_x X_y` (`entry(..).or_insert(0) += g`).
fn quad_add(v: &mut Vec<QE>, x: VAt, y: VAt, g: Fq)
    requires qwf(old(v)@), g.wf(),
    ensures qwf(final(v)@), forall|a: Asg| cg(#[trigger] qsum(final(v)@, a), qsum(old(v)@, a) + g.v() * (a(x) * a(y))),
{
    let (kx, ky) = (key(x), key(y));
    let i = qpos(v, kx, ky);
    if i < v.len() && key(v[i].0) == kx && key(v[i].1) == ky {
        let (_, _, h) = v[i];
        proof {
            lemma_key_inj(v@[i as int].0, x);
            lemma_key_inj(v@[i as int].1, y);
            assert(v@[i as int].2.wf());
        }
        let ghost o = v@;
        let e = (x, y, fq::add(&h, &g));
        v.set(i, e);
        proof {
            assert forall|a: Asg| cg(#[trigger] qsum(v@, a), qsum(o, a) + g.v() * (a(x) * a(y))) by {
                lemma_gsum_update(o, i as int, e, qf(a));
                lemma_cg_mod(h.v() + g.v());
                lemma_cg_mul(e.2.v(), h.v() + g.v(), a(x) * a(y), a(x) * a(y));
                assert((h.v() + g.v()) * (a(x) * a(y)) == h.v() * (a(x) * a(y)) + g.v() * (a(x) * a(y))) by (nonlinear_arith);
                lemma_cg_add(qsum(o, a) - qf(a)(o[i as int]), qsum(o, a) - qf(a)(o[i as int]), e.2.v() * (a(x) * a(y)), (h.v() + g.v()) * (a(x) * a(y)));
            }
            assert forall|k: int| 0 <= k < v@.len() implies (#[trigger] v@[k]).2.wf() by {
                if k != i as int { assert(v@[k] == o[k]); }
            }
        }
    } else {
        let ghost o = v@;
        v.insert(i, (x, y, g));
        proof {
            assert forall|a: Asg| cg(#[trigger] qsum(v@, a), qsum(o, a) + g.v() * (a(x) * a(y))) by {
                lemma_gsum_insert(o, i as int, (x, y, g), qf(a));
            }
            assert forall|k: int| 0 <= k < v@.len() implies (#[trigger] v@[k]).2.wf() by {
                if k < i as int { assert(v@[k] == o[k]); } else if k > i as int { assert(v@[k] == o[k - 1]); }
            }
        }
    }
}

/// Add `g` to the coefficient of `X_x`.
fn lin_add(v: &mut Vec<Tm>, x: VAt, g: Fq)
    requires twf(old(v)@), g.wf(),
    ensures twf(final(v)@), forall|a: Asg| cg(#[trigger] tms(final(v)@, a), tms(old(v)@, a) + g.v() * a(x)),
{
    let kx = key(x);
    let i = lpos(v, kx);
    if i < v.len() && key(v[i].0) == kx {
        let (_, h) = v[i];
        proof {
            lemma_key_inj(v@[i as int].0, x);
            assert(v@[i as int].1.wf());
        }
        let ghost o = v@;
        let e = (x, fq::add(&h, &g));
        v.set(i, e);
        proof {
            assert forall|a: Asg| cg(#[trigger] tms(v@, a), tms(o, a) + g.v() * a(x)) by {
                lemma_gsum_update(o, i as int, e, tf(a));
                lemma_cg_mod(h.v() + g.v());
                lemma_cg_mul(e.1.v(), h.v() + g.v(), a(x), a(x));
                assert((h.v() + g.v()) * a(x) == h.v() * a(x) + g.v() * a(x)) by (nonlinear_arith);
                lemma_cg_add(tms(o, a) - tf(a)(o[i as int]), tms(o, a) - tf(a)(o[i as int]), e.1.v() * a(x), (h.v() + g.v()) * a(x));
            }
            assert forall|k: int| 0 <= k < v@.len() implies (#[trigger] v@[k]).1.wf() by {
                if k != i as int { assert(v@[k] == o[k]); }
            }
        }
    } else {
        let ghost o = v@;
        v.insert(i, (x, g));
        proof {
            assert forall|a: Asg| cg(#[trigger] tms(v@, a), tms(o, a) + g.v() * a(x)) by {
                lemma_gsum_insert(o, i as int, (x, g), tf(a));
            }
            assert forall|k: int| 0 <= k < v@.len() implies (#[trigger] v@[k]).1.wf() by {
                if k < i as int { assert(v@[k] == o[k]); } else if k > i as int { assert(v@[k] == o[k - 1]); }
            }
        }
    }
}
/// `((g h) mod p) ~ g h`, and a step of a congruence chain.
proof fn lemma_mul_step(q2: int, q1: int, s: int, e: int, gh: int, x: int)
    requires cg(q2, q1 + e * x), cg(q1, s), e == gh % P(),
    ensures cg(q2, s + gh * x),
{
    lemma_cg_mod(gh);
    lemma_cg_step(q2, q1, s, e, gh, x);
}

/// One step `q2 = q1 + e y` of a sum `g (t + h y)`, with `e = (g h) mod p`.
proof fn lemma_sum_step(q2: int, q1: int, s0: int, g: int, t: int, h: int, y: int, e: int)
    requires cg(q2, q1 + e * y), cg(q1, s0 + g * t), e == (g * h) % P(),
    ensures cg(q2, s0 + g * (t + h * y)),
{
    lemma_mul_step(q2, q1, s0 + g * t, e, g * h, y);
    assert(g * t + (g * h) * y == g * (t + h * y)) by (nonlinear_arith);
}

proof fn lemma_pt_step(q2: int, q1: int, q0: int, h: int, x: int, t: int, gb: int, yb: int, e: int)
    requires cg(q2, q1 + e * (x * yb)), cg(q1, q0 + h * (x * t)), e == (h * gb) % P(),
    ensures cg(q2, q0 + h * (x * (t + gb * yb))),
{
    lemma_sum_step(q2, q1, q0, h, x * t, gb, x * yb, e);
    assert(x * t + gb * (x * yb) == x * (t + gb * yb)) by (nonlinear_arith);
}

proof fn lemma_pt_end(q2: int, q1: int, q0: int, h: int, x: int, ty: int, yc: int, e: int)
    requires
        cg(q1, q0 + h * (x * ty)),
        yc != 0 ==> cg(q2, q1 + e * x) && e == (h * yc) % P(),
        yc == 0 ==> q2 == q1,
    ensures cg(q2, q0 + h * (x * (ty + yc))),
{
    if yc != 0 {
        lemma_sum_step(q2, q1, q0, h, x * ty, yc, x, e);
    }
    assert(x * ty + yc * x == x * (ty + yc)) by (nonlinear_arith);
}

proof fn lemma_ap_step(q2: int, q1: int, q0: int, g: int, t: int, ly: int, ga: int, xa: int, h: int)
    requires cg(q2, q1 + h * (xa * ly)), cg(q1, q0 + g * (t * ly)), h == (g * ga) % P(),
    ensures cg(q2, q0 + g * ((t + ga * xa) * ly)),
{
    lemma_sum_step(q2, q1, q0, g, t * ly, ga, xa * ly, h);
    assert(t * ly + ga * (xa * ly) == (t + ga * xa) * ly) by (nonlinear_arith);
}

proof fn lemma_ap_end(q2: int, q1: int, q0: int, g: int, tx: int, ly: int, xc: int, e: int)
    requires
        cg(q1, q0 + g * (tx * ly)),
        xc != 0 ==> cg(q2, q1 + e * ly) && e == (g * xc) % P(),
        xc == 0 ==> q2 == q1,
    ensures cg(q2, q0 + g * ((tx + xc) * ly)),
{
    if xc != 0 {
        lemma_sum_step(q2, q1, q0, g, tx * ly, xc, ly, e);
    }
    assert(tx * ly + xc * ly == (tx + xc) * ly) by (nonlinear_arith);
}

pub open spec fn tk(ts: Seq<Tm>, n: int, a: Asg) -> int {
    tms(ts.take(n), a)
}

proof fn lemma_tk_step(ts: Seq<Tm>, n: int, a: Asg)
    requires 0 <= n < ts.len(),
    ensures tk(ts, n + 1, a) == tk(ts, n, a) + ts[n].1.v() * a(ts[n].0),
{
    assert(ts.take(n + 1).drop_last() =~= ts.take(n));
}

proof fn lemma_tk_ends(ts: Seq<Tm>, a: Asg)
    ensures tk(ts, 0, a) == 0, tk(ts, ts.len() as int, a) == tms(ts, a),
{
    assert(ts.take(0) =~= Seq::<Tm>::empty());
    assert(ts.take(ts.len() as int) =~= ts);
}

impl VQExpr {
    pub fn new() -> (q: VQExpr)
        ensures q.wf(), forall|a: Asg| #[trigger] qv(q, a) == 0,
    {
        VQExpr { quad: Vec::new(), lin: Vec::new(), c: fq::zero() }
    }

    /// Add `g` to the coefficient of `X_x X_y`.
    fn qadd(&mut self, x: VAt, y: VAt, g: Fq)
        requires old(self).wf(), g.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + g.v() * (a(x) * a(y))),
    {
        let ghost o = *self;
        quad_add(&mut self.quad, x, y, g);
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(o, a) + g.v() * (a(x) * a(y))) by {
                lemma_cg_add(qsum(self.quad@, a), qsum(o.quad@, a) + g.v() * (a(x) * a(y)), tms(o.lin@, a) + o.c.v(), tms(o.lin@, a) + o.c.v());
            }
        }
    }

    /// Add `g` to the coefficient of `X_x`.
    fn ladd(&mut self, x: VAt, g: Fq)
        requires old(self).wf(), g.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + g.v() * a(x)),
    {
        let ghost o = *self;
        lin_add(&mut self.lin, x, g);
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(o, a) + g.v() * a(x)) by {
                lemma_cg_add(tms(self.lin@, a), tms(o.lin@, a) + g.v() * a(x), qsum(o.quad@, a) + o.c.v(), qsum(o.quad@, a) + o.c.v());
            }
        }
    }

    /// Add `g` to the constant.
    fn cadd(&mut self, g: Fq)
        requires old(self).wf(), g.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + g.v()),
    {
        let ghost o = *self;
        self.c = fq::add(&self.c, &g);
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(o, a) + g.v()) by {
                lemma_cg_mod(o.c.v() + g.v());
                lemma_cg_add(self.c.v(), o.c.v() + g.v(), qsum(o.quad@, a) + tms(o.lin@, a), qsum(o.quad@, a) + tms(o.lin@, a));
            }
        }
    }

    /// Subtract `g` from the constant (`q.c -= g`).
    pub fn sub_c(&mut self, g: Fq)
        requires old(self).wf(), g.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) - g.v()),
    {
        let ghost o = *self;
        self.c = fq::sub(&self.c, &g);
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(o, a) - g.v()) by {
                lemma_cg_mod(o.c.v() - g.v());
                lemma_cg_add(self.c.v(), o.c.v() - g.v(), qsum(o.quad@, a) + tms(o.lin@, a), qsum(o.quad@, a) + tms(o.lin@, a));
            }
        }
    }

    /// Add `h X_x y` (one left term of `add_prod`, with `h = g g_x`).
    fn prod_term(&mut self, x: VAt, h: Fq, y: &VLin)
        requires old(self).wf(), h.wf(), y.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + h.v() * (a(x) * lv(*y, a))),
    {
        let ghost q0 = *self;
        let ny = y.terms.len();
        let mut j: usize = 0;
        proof { assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + h.v() * (a(x) * tk(y.terms@, 0, a))) by { lemma_tk_ends(y.terms@, a); assert(a(x) * 0 == 0); assert(h.v() * 0 == 0); } }
        while j < ny
            invariant
                j <= ny, ny == y.terms.len(), self.wf(), y.wf(), h.wf(),
                forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + h.v() * (a(x) * tk(y.terms@, j as int, a))),
            decreases ny - j,
        {
            let (b, gb) = y.terms[j];
            proof { assert(y.terms@[j as int].1.wf()); }
            let e = fq::mul(&h, &gb);
            let ghost q2 = *self;
            self.qadd(x, b, e);
            proof {
                assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + h.v() * (a(x) * tk(y.terms@, j + 1, a))) by {
                    lemma_tk_step(y.terms@, j as int, a);
                    lemma_pt_step(qv(*self, a), qv(q2, a), qv(q0, a), h.v(), a(x), tk(y.terms@, j as int, a), gb.v(), a(b), e.v());
                }
            }
            j = j + 1;
        }
        let ghost q3 = *self;
        if !fq::is_zero(&y.c) {
            let e = fq::mul(&h, &y.c);
            self.ladd(x, e);
        }
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + h.v() * (a(x) * lv(*y, a))) by {
                lemma_tk_ends(y.terms@, a);
                lemma_pt_end(qv(*self, a), qv(q3, a), qv(q0, a), h.v(), a(x), tms(y.terms@, a), y.c.v(), (h.v() * y.c.v()) % P());
            }
        }
    }

    /// Add `g x y`. The atoms of `x` become left factors.
    pub fn add_prod(&mut self, x: &VLin, y: &VLin, g: Fq)
        requires old(self).wf(), x.wf(), y.wf(), g.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + g.v() * (lv(*x, a) * lv(*y, a))),
    {
        let ghost q0 = *self;
        if fq::is_zero(&g) {
            proof {
                assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * (lv(*x, a) * lv(*y, a))) by { assert(g.v() == 0); assert(0 * (lv(*x, a) * lv(*y, a)) == 0); }
            }
            return;
        }
        let nx = x.terms.len();
        let mut i: usize = 0;
        proof { assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * (tk(x.terms@, 0, a) * lv(*y, a))) by { lemma_tk_ends(x.terms@, a); assert(0 * lv(*y, a) == 0); assert(g.v() * 0 == 0); } }
        while i < nx
            invariant
                i <= nx, nx == x.terms.len(), self.wf(), x.wf(), y.wf(), g.wf(),
                forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * (tk(x.terms@, i as int, a) * lv(*y, a))),
            decreases nx - i,
        {
            let (at, ga) = x.terms[i];
            proof { assert(x.terms@[i as int].1.wf()); }
            let h = fq::mul(&g, &ga);
            let ghost q2 = *self;
            self.prod_term(at, h, y);
            proof {
                assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * (tk(x.terms@, i + 1, a) * lv(*y, a))) by {
                    lemma_tk_step(x.terms@, i as int, a);
                    lemma_ap_step(qv(*self, a), qv(q2, a), qv(q0, a), g.v(), tk(x.terms@, i as int, a), lv(*y, a), ga.v(), a(at), h.v());
                }
            }
            i = i + 1;
        }
        let ghost q4 = *self;
        if !fq::is_zero(&x.c) {
            let h = fq::mul(&g, &x.c);
            self.const_term(h, y);
        }
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * (lv(*x, a) * lv(*y, a))) by {
                lemma_tk_ends(x.terms@, a);
                lemma_ap_end(qv(*self, a), qv(q4, a), qv(q0, a), g.v(), tms(x.terms@, a), lv(*y, a), x.c.v(), (g.v() * x.c.v()) % P());
            }
        }
    }

    /// Add `h y` (the constant left part of `add_prod`, with `h = g c_x`).
    fn const_term(&mut self, h: Fq, y: &VLin)
        requires old(self).wf(), h.wf(), y.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + h.v() * lv(*y, a)),
    {
        let ghost q0 = *self;
        let ny = y.terms.len();
        let mut j: usize = 0;
        proof { assert forall|a: Asg| #[trigger] tk(y.terms@, 0, a) == 0 by { lemma_tk_ends(y.terms@, a); } }
        while j < ny
            invariant
                j <= ny, ny == y.terms.len(), self.wf(), y.wf(), h.wf(),
                forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + h.v() * tk(y.terms@, j as int, a)),
            decreases ny - j,
        {
            let (b, gb) = y.terms[j];
            proof { assert(y.terms@[j as int].1.wf()); }
            let e = fq::mul(&h, &gb);
            let ghost q2 = *self;
            self.ladd(b, e);
            proof {
                assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + h.v() * tk(y.terms@, j + 1, a)) by {
                    lemma_tk_step(y.terms@, j as int, a);
                    lemma_sum_step(qv(*self, a), qv(q2, a), qv(q0, a), h.v(), tk(y.terms@, j as int, a), gb.v(), a(b), e.v());
                }
            }
            j = j + 1;
        }
        let ghost q3 = *self;
        let e = fq::mul(&h, &y.c);
        self.cadd(e);
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + h.v() * lv(*y, a)) by {
                lemma_tk_ends(y.terms@, a);
                assert(e.v() == (h.v() * y.c.v()) % P());
                lemma_sum_step(qv(*self, a), qv(q3, a) - 0, qv(q0, a), h.v(), tms(y.terms@, a), y.c.v(), 1, e.v());
            }
        }
    }

    /// Add `g x`.
    pub fn add_lin(&mut self, x: &VLin, g: Fq)
        requires old(self).wf(), x.wf(), g.wf(),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + g.v() * lv(*x, a)),
    {
        let ghost q0 = *self;
        let n = x.terms.len();
        let mut i: usize = 0;
        proof { assert forall|a: Asg| #[trigger] tk(x.terms@, 0, a) == 0 by { lemma_tk_ends(x.terms@, a); } }
        while i < n
            invariant
                i <= n, n == x.terms.len(), self.wf(), x.wf(), g.wf(),
                forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * tk(x.terms@, i as int, a)),
            decreases n - i,
        {
            let (at, ga) = x.terms[i];
            proof { assert(x.terms@[i as int].1.wf()); }
            let e = fq::mul(&g, &ga);
            let ghost q2 = *self;
            self.ladd(at, e);
            proof {
                assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * tk(x.terms@, i + 1, a)) by {
                    lemma_tk_step(x.terms@, i as int, a);
                    lemma_sum_step(qv(*self, a), qv(q2, a), qv(q0, a), g.v(), tk(x.terms@, i as int, a), ga.v(), a(at), e.v());
                }
            }
            i = i + 1;
        }
        let ghost q3 = *self;
        let e = fq::mul(&g, &x.c);
        self.cadd(e);
        proof {
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * lv(*x, a)) by {
                lemma_tk_ends(x.terms@, a);
                lemma_sum_step(qv(*self, a), qv(q3, a), qv(q0, a), g.v(), tms(x.terms@, a), x.c.v(), 1, e.v());
            }
        }
    }
}


// ---------------------------------------------------------------------
// Rows of a multiplication table (`add_alg`)
// ---------------------------------------------------------------------

/// `m x y` for an entry `(i, j, m)` of a table row.
pub open spec fn rf(x: Seq<VLin>, y: Seq<VLin>, a: Asg) -> spec_fn((usize, usize, i64)) -> int {
    |e: (usize, usize, i64)| e.2 as int * (lv(x[e.0 as int], a) * lv(y[e.1 as int], a))
}

/// `sum m x_i y_j` over a table row.
pub open spec fn rsum(row: Seq<(usize, usize, i64)>, x: Seq<VLin>, y: Seq<VLin>, a: Asg) -> int {
    gsum(row, rf(x, y, a))
}

pub open spec fn row_ok(row: Seq<(usize, usize, i64)>, nx: int, ny: int) -> bool {
    forall|t: int| 0 <= t < row.len() ==> (#[trigger] row[t]).0 < nx && row[t].1 < ny
}

/// `m` as an element of `F_p` (`Fq::from(m)`).
pub fn fq_of_i64(m: i64) -> (r: Fq)
    ensures r.wf(), r.v() == m as int % P(),
{
    if m >= 0 {
        fq::from_u64(m as u64)
    } else {
        let u = (-(m as i128)) as u64;
        let f = fq::from_u64(u);
        let r = fq::neg(&f);
        proof {
            lemma_q_pos();
            assert(u as int == -(m as int));
            assert(u as int <= 0x8000_0000_0000_0000int);
            lemma_small_mod(u as nat, P() as nat);
        }
        r
    }
}

proof fn lemma_alg_step(q2: int, q1: int, q0: int, g: int, r: int, m: int, x: int, y: int, gm: int, added: bool)
    requires
        cg(q1, q0 + g * r),
        added ==> cg(q2, q1 + gm * (x * y)) && gm == (g * (m % P())) % P(),
        !added ==> q2 == q1 && (x == 0 || y == 0),
    ensures cg(q2, q0 + g * (r + m * (x * y))),
{
    if added {
        lemma_cg_mod(m);
        lemma_cg_mul(g, g, m % P(), m);
        lemma_cg_mod(g * (m % P()));
        lemma_cg_step(q2, q1, q0 + g * r, gm, g * m, x * y);
        assert(g * r + (g * m) * (x * y) == g * (r + m * (x * y))) by (nonlinear_arith);
    } else {
        assert(x * y == 0) by (nonlinear_arith) requires x == 0 || y == 0;
        assert(m * 0 == 0);
    }
}

impl VQExpr {
    /// Add `g (x y)_k` for the row `row` of a multiplication table.
    pub fn add_alg(&mut self, row: &Vec<(usize, usize, i64)>, x: &Vec<VLin>, y: &Vec<VLin>, g: Fq)
        requires old(self).wf(), lwf(x@), lwf(y@), g.wf(), row_ok(row@, x.len() as int, y.len() as int),
        ensures final(self).wf(), forall|a: Asg| cg(#[trigger] qv(*final(self), a), qv(*old(self), a) + g.v() * rsum(row@, x@, y@, a)),
    {
        let ghost q0 = *self;
        let n = row.len();
        let mut t: usize = 0;
        proof {
            assert(row@.take(0) =~= Seq::<(usize, usize, i64)>::empty());
            assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * rsum(row@.take(0), x@, y@, a)) by {
                assert(g.v() * 0 == 0);
            }
        }
        while t < n
            invariant
                t <= n, n == row.len(), self.wf(), lwf(x@), lwf(y@), g.wf(), row_ok(row@, x.len() as int, y.len() as int),
                forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * rsum(row@.take(t as int), x@, y@, a)),
            decreases n - t,
        {
            let (i, j, m) = row[t];
            proof {
                assert(row@[t as int].0 < x.len() && row@[t as int].1 < y.len());
                assert(x@[i as int].wf() && y@[j as int].wf());
            }
            let ghost q1 = *self;
            let added = !x[i].is_zero() && !y[j].is_zero();
            let gm = if added { fq::mul(&g, &fq_of_i64(m)) } else { fq::zero() };
            if added {
                self.add_prod(&x[i], &y[j], gm);
            }
            proof {
                assert(row@.take(t + 1).drop_last() =~= row@.take(t as int));
                assert forall|a: Asg| cg(#[trigger] qv(*self, a), qv(q0, a) + g.v() * rsum(row@.take(t + 1), x@, y@, a)) by {
                    lemma_alg_step(qv(*self, a), qv(q1, a), qv(q0, a), g.v(), rsum(row@.take(t as int), x@, y@, a), m as int,
                        lv(x@[i as int], a), lv(y@[j as int], a), gm.v(), added);
                }
            }
            t = t + 1;
        }
        proof { assert(row@.take(n as int) =~= row@); }
    }
}

// ---------------------------------------------------------------------
// The normal form of `Builder::enforce`
// ---------------------------------------------------------------------

/// A product `X_L (sum g X_R)` of a relation in normal form.
pub type NProd = (VAt, Vec<Tm>);

pub open spec fn pf(a: Asg) -> spec_fn(NProd) -> int {
    |p: NProd| a(p.0) * tms(p.1@, a)
}

pub open spec fn psum(ps: Seq<NProd>, a: Asg) -> int {
    gsum(ps, pf(a))
}

pub open spec fn pwf(ps: Seq<NProd>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> twf((#[trigger] ps[i]).1@)
}

/// The value of a relation in normal form.
pub open spec fn nfv(ps: Seq<NProd>, lin: Seq<Tm>, c: Fq, a: Asg) -> int {
    psum(ps, a) + tms(lin, a) + c.v()
}

proof fn lemma_swap_val(s: int, h: int, g: int, x: int, y: int, e: int)
    requires e == (g + h) % P(),
    ensures cg(s - h * (y * x) + e * (y * x) - (g * (x * y)) + 0 * (x * y), s),
{
    lemma_cg_mod(g + h);
    lemma_cg_mul(e, g + h, y * x, y * x);
    assert(s - h * (y * x) + (g + h) * (y * x) - (g * (x * y)) + 0 * (x * y) == s) by (nonlinear_arith);
    lemma_cg_add(s - h * (y * x), s - h * (y * x), e * (y * x), (g + h) * (y * x));
    lemma_cg_add(s - h * (y * x) + e * (y * x), s - h * (y * x) + (g + h) * (y * x), g * (x * y) - 0 * (x * y), g * (x * y) - 0 * (x * y));
}

/// Merge `X_a X_b` into `X_b X_a` when both are present and `a > b`. The
/// merged entry gets the coefficient `0`.
fn merge_swaps(quad: &mut Vec<QE>)
    requires qwf(old(quad)@),
    ensures qwf(final(quad)@), forall|a: Asg| cg(#[trigger] qsum(final(quad)@, a), qsum(old(quad)@, a)),
{
    let ghost q0 = quad@;
    let n = quad.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == quad.len(), qwf(quad@),
            forall|a: Asg| cg(#[trigger] qsum(quad@, a), qsum(q0, a)),
        decreases n - i,
    {
        let (x, y, g) = quad[i];
        let (kx, ky) = (key(x), key(y));
        if kx > ky {
            let j = qpos(quad, ky, kx);
            if j < n && key(quad[j].0) == ky && key(quad[j].1) == kx {
                let h = quad[j].2;
                proof {
                    lemma_key_inj(quad@[j as int].0, y);
                    lemma_key_inj(quad@[j as int].1, x);
                    assert(quad@[i as int].2.wf() && quad@[j as int].2.wf());
                    assert(i != j);
                }
                let ghost o = quad@;
                let ej = (y, x, fq::add(&g, &h));
                quad.set(j, ej);
                let ghost o2 = quad@;
                let ei = (x, y, fq::zero());
                quad.set(i, ei);
                proof {
                    assert forall|a: Asg| cg(#[trigger] qsum(quad@, a), qsum(q0, a)) by {
                        lemma_gsum_update(o, j as int, ej, qf(a));
                        lemma_gsum_update(o2, i as int, ei, qf(a));
                        assert(o2[i as int] == o[i as int]);
                        lemma_swap_val(qsum(o, a), h.v(), g.v(), a(x), a(y), ej.2.v());
                    }
                    assert forall|k: int| 0 <= k < quad@.len() implies (#[trigger] quad@[k]).2.wf() by {
                        if k != i as int && k != j as int { assert(quad@[k] == o[k]); }
                    }
                }
            }
        }
        i = i + 1;
    }
}

/// `gsum` over a prefix grows by one entry.
pub proof fn lemma_gsum_take<T>(s: Seq<T>, i: int, f: spec_fn(T) -> int)
    requires 0 <= i < s.len(),
    ensures gsum(s.take(i + 1), f) == gsum(s.take(i), f) + f(s[i]), gsum(s.take(0), f) == 0, s.take(s.len() as int) == s,
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
    assert(s.take(0) =~= Seq::<T>::empty());
    assert(s.take(s.len() as int) =~= s);
}

proof fn lemma_group_add(xa: int, t: int, g: int, ya: int)
    ensures xa * (t + g * ya) == xa * t + g * (xa * ya), xa * (0 + g * ya) == g * (xa * ya),
{
    assert(xa * (t + g * ya) == xa * t + g * (xa * ya)) by (nonlinear_arith);
    assert(xa * (0 + g * ya) == g * (xa * ya)) by (nonlinear_arith);
}

/// Add `g X_x X_y` to the last group if its left atom is `x`, else open a group.
fn group_push(ps: &mut Vec<NProd>, x: VAt, y: VAt, g: Fq)
    requires pwf(old(ps)@), g.wf(),
    ensures pwf(final(ps)@), forall|a: Asg| #[trigger] psum(final(ps)@, a) == psum(old(ps)@, a) + g.v() * (a(x) * a(y)),
{
    let ghost ps0 = ps@;
    let np = ps.len();
    if np > 0 && key(ps[np - 1].0) == key(x) {
        proof { lemma_key_inj(ps@[np - 1].0, x); }
        let (l, mut rs) = ps.pop().unwrap();
        let ghost rs0 = rs@;
        rs.push((y, g));
        ps.push((l, rs));
        proof {
            assert(ps@ =~= ps0.drop_last().push(ps@[np - 1]));
            assert(ps0 =~= ps0.drop_last().push(ps0[np - 1]));
            assert forall|a: Asg| #[trigger] psum(ps@, a) == psum(ps0, a) + g.v() * (a(x) * a(y)) by {
                lemma_gsum_push(ps0.drop_last(), ps@[np - 1], pf(a));
                lemma_gsum_push(ps0.drop_last(), ps0[np - 1], pf(a));
                lemma_gsum_push(rs0, (y, g), tf(a));
                lemma_group_add(a(x), tms(rs0, a), g.v(), a(y));
            }
            assert(twf(ps0[np - 1].1@));
            assert forall|k: int| 0 <= k < ps@.len() implies twf((#[trigger] ps@[k]).1@) by {
                if k < np - 1 {
                    assert(ps@[k] == ps0[k]);
                } else {
                    assert forall|t: int| 0 <= t < ps@[k].1@.len() implies (#[trigger] ps@[k].1@[t]).1.wf() by {
                        if t < rs0.len() { assert(ps@[k].1@[t] == rs0[t]); }
                    }
                }
            }
        }
    } else {
        let mut rs: Vec<Tm> = Vec::new();
        rs.push((y, g));
        ps.push((x, rs));
        proof {
            assert forall|a: Asg| #[trigger] psum(ps@, a) == psum(ps0, a) + g.v() * (a(x) * a(y)) by {
                lemma_gsum_push(ps0, ps@[np as int], pf(a));
                assert(ps@ =~= ps0.push(ps@[np as int]));
                lemma_gsum_push(Seq::<Tm>::empty(), (y, g), tf(a));
                assert(ps@[np as int].1@ =~= Seq::<Tm>::empty().push((y, g)));
                lemma_group_add(a(x), 0, g.v(), a(y));
            }
            assert forall|k: int| 0 <= k < ps@.len() implies twf((#[trigger] ps@[k]).1@) by {
                if k < np { assert(ps@[k] == ps0[k]); }
            }
        }
    }
}

/// Group the nonzero products by left atom, in order.
fn group(quad: &Vec<QE>) -> (ps: Vec<NProd>)
    requires qwf(quad@),
    ensures pwf(ps@), forall|a: Asg| #[trigger] psum(ps@, a) == qsum(quad@, a),
{
    let n = quad.len();
    let mut ps: Vec<NProd> = Vec::new();
    let mut i: usize = 0;
    proof { assert(quad@.take(0) =~= Seq::<QE>::empty()); }
    while i < n
        invariant
            i <= n, n == quad.len(), qwf(quad@), pwf(ps@),
            forall|a: Asg| #[trigger] psum(ps@, a) == qsum(quad@.take(i as int), a),
        decreases n - i,
    {
        let (x, y, g) = quad[i];
        proof { assert(quad@[i as int].2.wf()); }
        let ghost ps0 = ps@;
        if !fq::is_zero(&g) {
            group_push(&mut ps, x, y, g);
        }
        proof {
            assert forall|a: Asg| #[trigger] psum(ps@, a) == qsum(quad@.take(i + 1), a) by {
                lemma_gsum_take(quad@, i as int, qf(a));
                if g.v() == 0 {
                    assert(0 * (a(x) * a(y)) == 0);
                }
            }
        }
        i = i + 1;
    }
    proof { assert(quad@.take(n as int) =~= quad@); }
    ps
}

/// Drop the terms with coefficient `0`.
fn filter_lin(lin: &Vec<Tm>) -> (r: Vec<Tm>)
    requires twf(lin@),
    ensures twf(r@), forall|a: Asg| #[trigger] tms(r@, a) == tms(lin@, a),
{
    let n = lin.len();
    let mut r: Vec<Tm> = Vec::new();
    let mut i: usize = 0;
    proof { assert(lin@.take(0) =~= Seq::<Tm>::empty()); }
    while i < n
        invariant
            i <= n, n == lin.len(), twf(lin@), twf(r@),
            forall|a: Asg| #[trigger] tms(r@, a) == tms(lin@.take(i as int), a),
        decreases n - i,
    {
        let (x, g) = lin[i];
        proof { assert(lin@[i as int].1.wf()); }
        let ghost r0 = r@;
        if !fq::is_zero(&g) {
            r.push((x, g));
        }
        proof {
            assert(lin@.take(i + 1).drop_last() =~= lin@.take(i as int));
            assert forall|a: Asg| #[trigger] tms(r@, a) == tms(lin@.take(i + 1), a) by {
                lemma_gsum_take(lin@, i as int, tf(a));
                assert(tms(r0, a) == tms(lin@.take(i as int), a));
                if g.v() != 0 {
                    lemma_gsum_push(r0, (x, g), tf(a));
                } else {
                    assert(0 * a(x) == 0);
                }
            }
            assert forall|k: int| 0 <= k < r@.len() implies (#[trigger] r@[k]).1.wf() by {
                if k < r0.len() { assert(r@[k] == r0[k]); }
            }
        }
        i = i + 1;
    }
    proof { assert(lin@.take(n as int) =~= lin@); }
    r
}

/// The relation of `Builder::enforce`: merge `X_a X_b` and `X_b X_a`,
/// drop zero coefficients, group the products by left atom. The value is
/// unchanged modulo `p`.
pub fn normal(q: VQExpr) -> (r: (Vec<NProd>, Vec<Tm>, Fq))
    requires q.wf(),
    ensures pwf(r.0@), twf(r.1@), r.2.wf(), forall|a: Asg| cg(#[trigger] nfv(r.0@, r.1@, r.2, a), qv(q, a)),
{
    let ghost q0 = q;
    let c = q.c;
    let lin = q.lin;
    let mut quad = q.quad;
    merge_swaps(&mut quad);
    let ps = group(&quad);
    let l = filter_lin(&lin);
    proof {
        assert forall|a: Asg| cg(#[trigger] nfv(ps@, l@, c, a), qv(q0, a)) by {
            lemma_cg_add(psum(ps@, a), qsum(q0.quad@, a), tms(l@, a) + c.v(), tms(l@, a) + c.v());
        }
    }
    (ps, l, c)
}

} // verus!
