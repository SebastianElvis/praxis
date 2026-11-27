//! Affine forms over `F_p` (`Lin` of `praxis-groth16`) and their values.
//!
//! An assignment `a` gives an integer to each atom. The value of
//! `sum g_i X_i + c` is `sum g_i a(X_i) + c` over the integers (`lv`). The
//! operations keep the value modulo `p` (`cg`). Coefficients are `Fq` in
//! Montgomery form, as arkworks stores them.
use crate::field::fq::{self, Fq};
use crate::field::fq2::Fq2;
use crate::math::modq::*;
use super::algebra::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// An unknown: an `F_p` variable (by id) or one bit (by BQS index).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum VAt {
    Fp(u32),
    Bit(u32),
}

/// An assignment of integers to the atoms.
pub type Asg = spec_fn(VAt) -> int;

/// A term `g X`.
pub type Tm = (VAt, Fq);

/// An affine form `sum g X + c` over `F_p`.
#[derive(Clone, Debug, PartialEq)]
pub struct VLin {
    pub terms: Vec<Tm>,
    pub c: Fq,
}

/// `x = y (mod p)`.
pub open spec fn cg(x: int, y: int) -> bool {
    x % P() == y % P()
}

/// The sum of `f` over `s`.
pub open spec fn gsum<T>(s: Seq<T>, f: spec_fn(T) -> int) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { gsum(s.drop_last(), f) + f(s.last()) }
}

/// The value of one term.
pub open spec fn tf(a: Asg) -> spec_fn(Tm) -> int {
    |t: Tm| t.1.v() * a(t.0)
}

pub open spec fn tms(ts: Seq<Tm>, a: Asg) -> int {
    gsum(ts, tf(a))
}

/// The value of an affine form.
pub open spec fn lv(l: VLin, a: Asg) -> int {
    tms(l.terms@, a) + l.c.v()
}

pub open spec fn twf(ts: Seq<Tm>) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> (#[trigger] ts[i]).1.wf()
}

impl VLin {
    pub open spec fn wf(&self) -> bool {
        twf(self.terms@) && self.c.wf()
    }
}

/// Every form of `xs` is well formed.
pub open spec fn lwf(xs: Seq<VLin>) -> bool {
    forall|k: int| 0 <= k < xs.len() ==> (#[trigger] xs[k]).wf()
}

/// The values of two and six forms, as elements of the tower model.
pub open spec fn val2(xs: Seq<VLin>, a: Asg) -> F2 {
    (lv(xs[0], a), lv(xs[1], a))
}

pub open spec fn val6(xs: Seq<VLin>, a: Asg) -> F6 {
    ((lv(xs[0], a), lv(xs[1], a)), (lv(xs[2], a), lv(xs[3], a)), (lv(xs[4], a), lv(xs[5], a)))
}

// ---------------------------------------------------------------------
// Lemmas on sums and congruences
// ---------------------------------------------------------------------

pub proof fn lemma_gsum_concat<T>(s1: Seq<T>, s2: Seq<T>, f: spec_fn(T) -> int)
    ensures gsum(s1 + s2, f) == gsum(s1, f) + gsum(s2, f),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        lemma_gsum_concat(s1, s2.drop_last(), f);
    }
}

pub proof fn lemma_gsum_push<T>(s: Seq<T>, x: T, f: spec_fn(T) -> int)
    ensures gsum(s.push(x), f) == gsum(s, f) + f(x),
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn lemma_gsum_update<T>(s: Seq<T>, i: int, x: T, f: spec_fn(T) -> int)
    requires 0 <= i < s.len(),
    ensures gsum(s.update(i, x), f) == gsum(s, f) - f(s[i]) + f(x),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());
    } else {
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));
        lemma_gsum_update(s.drop_last(), i, x, f);
    }
}

pub proof fn lemma_gsum_insert<T>(s: Seq<T>, i: int, x: T, f: spec_fn(T) -> int)
    requires 0 <= i <= s.len(),
    ensures gsum(s.insert(i, x), f) == gsum(s, f) + f(x),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.insert(i, x) =~= s.push(x));
        lemma_gsum_push(s, x, f);
    } else {
        assert(s.insert(i, x).drop_last() =~= s.drop_last().insert(i, x));
        lemma_gsum_insert(s.drop_last(), i, x, f);
    }
}

/// `cg` is closed under `+`, `*` and reduction.
pub proof fn lemma_cg_add(a: int, b: int, c: int, d: int)
    requires cg(a, b), cg(c, d),
    ensures cg(a + c, b + d), cg(a - c, b - d),
{
    lemma_q_pos();
    lemma_add_mod_noop(a, c, P());
    lemma_add_mod_noop(b, d, P());
    lemma_sub_mod_noop(a, c, P());
    lemma_sub_mod_noop(b, d, P());
}

pub proof fn lemma_cg_mul(a: int, b: int, c: int, d: int)
    requires cg(a, b), cg(c, d),
    ensures cg(a * c, b * d),
{
    lemma_q_pos();
    lemma_mul_mod_noop(a, c, P());
    lemma_mul_mod_noop(b, d, P());
}

pub proof fn lemma_cg_mod(a: int)
    ensures cg(a % P(), a),
{
    lemma_q_pos();
    lemma_mod_twice(a, P());
}

/// One step of a chain: `q' = q + g x`, `q ~ s` and `g ~ h` give `q' ~ s + h x`.
pub proof fn lemma_cg_step(q2: int, q1: int, s: int, g: int, h: int, x: int)
    requires cg(q2, q1 + g * x), cg(q1, s), cg(g, h),
    ensures cg(q2, s + h * x),
{
    lemma_cg_mul(g, h, x, x);
    lemma_cg_add(q1, s, g * x, h * x);
}

/// A term-wise scaled sequence has the scaled sum.
pub proof fn lemma_tms_scale(t: Seq<Tm>, r: Seq<Tm>, s: int, a: Asg)
    requires
        r.len() == t.len(),
        forall|i: int| 0 <= i < t.len() ==> (#[trigger] r[i]).0 == t[i].0 && r[i].1.v() == (t[i].1.v() * s) % P(),
    ensures cg(tms(r, a), s * tms(t, a)),
    decreases t.len(),
{
    if t.len() > 0 {
        let n = t.len() - 1;
        lemma_tms_scale(t.drop_last(), r.drop_last(), s, a);
        let (x, y) = (r[n].1.v(), t[n].1.v());
        lemma_cg_mod(y * s);
        lemma_cg_mul(x, y * s, a(t[n].0), a(t[n].0));
        lemma_cg_add(tms(r.drop_last(), a), s * tms(t.drop_last(), a), x * a(t[n].0), y * s * a(t[n].0));
        assert(s * tms(t.drop_last(), a) + y * s * a(t[n].0) == s * (tms(t.drop_last(), a) + y * a(t[n].0))) by (nonlinear_arith);
    }
}

// ---------------------------------------------------------------------
// Exec operations
// ---------------------------------------------------------------------

/// A copy of a term list.
pub fn copy_terms(ts: &Vec<Tm>) -> (r: Vec<Tm>)
    ensures r@ == ts@,
{
    let mut r: Vec<Tm> = Vec::new();
    let mut i: usize = 0;
    while i < ts.len()
        invariant i <= ts.len(), r@ == ts@.take(i as int),
        decreases ts.len() - i,
    {
        r.push(ts[i]);
        i = i + 1;
        proof { assert(r@ =~= ts@.take(i as int)); }
    }
    proof { assert(ts@.take(ts.len() as int) =~= ts@); }
    r
}

/// A copy of a form.
pub fn copy_lin(x: &VLin) -> (r: VLin)
    ensures r.terms@ == x.terms@, r.c == x.c,
{
    VLin { terms: copy_terms(&x.terms), c: x.c }
}

impl VLin {
    pub fn zero() -> (r: VLin)
        ensures r.wf(), r.terms@.len() == 0, forall|a: Asg| #[trigger] lv(r, a) == 0,
    {
        let r = VLin { terms: Vec::new(), c: fq::zero() };
        r
    }

    pub fn constant(c: Fq) -> (r: VLin)
        requires c.wf(),
        ensures r.wf(), forall|a: Asg| #[trigger] lv(r, a) == c.v(),
    {
        VLin { terms: Vec::new(), c }
    }

    pub fn atom(x: VAt) -> (r: VLin)
        ensures r.wf(), forall|a: Asg| #[trigger] lv(r, a) == a(x),
    {
        let mut terms: Vec<Tm> = Vec::new();
        let one = fq::one();
        terms.push((x, one));
        let r = VLin { terms, c: fq::zero() };
        proof {
            assert forall|a: Asg| #[trigger] lv(r, a) == a(x) by {
                lemma_gsum_push(Seq::<Tm>::empty(), (x, one), tf(a));
                assert(r.terms@ =~= Seq::<Tm>::empty().push((x, one)));
            }
        }
        r
    }

    /// No terms and a zero constant: the value is `0`.
    pub fn is_zero(&self) -> (b: bool)
        requires self.wf(),
        ensures b ==> forall|a: Asg| #[trigger] lv(*self, a) == 0,
    {
        self.terms.len() == 0 && fq::is_zero(&self.c)
    }

    pub fn add(&self, o: &VLin) -> (r: VLin)
        requires self.wf(), o.wf(),
        ensures r.wf(), forall|a: Asg| cg(#[trigger] lv(r, a), lv(*self, a) + lv(*o, a)),
    {
        let mut terms = copy_terms(&self.terms);
        let mut i: usize = 0;
        while i < o.terms.len()
            invariant i <= o.terms.len(), terms@ == self.terms@ + o.terms@.take(i as int), self.wf(), o.wf(),
            decreases o.terms.len() - i,
        {
            terms.push(o.terms[i]);
            i = i + 1;
            proof { assert(terms@ =~= self.terms@ + o.terms@.take(i as int)); }
        }
        let c = fq::add(&self.c, &o.c);
        let r = VLin { terms, c };
        proof {
            assert(o.terms@.take(o.terms.len() as int) =~= o.terms@);
            assert forall|k: int| 0 <= k < r.terms@.len() implies (#[trigger] r.terms@[k]).1.wf() by {
                if k >= self.terms@.len() {
                    assert(r.terms@[k] == o.terms@[k - self.terms@.len()]);
                }
            }
            assert forall|a: Asg| cg(#[trigger] lv(r, a), lv(*self, a) + lv(*o, a)) by {
                lemma_gsum_concat(self.terms@, o.terms@, tf(a));
                lemma_cg_mod(self.c.v() + o.c.v());
                lemma_cg_add(tms(r.terms@, a), tms(r.terms@, a), r.c.v(), self.c.v() + o.c.v());
            }
        }
        r
    }

    pub fn scale(&self, s: Fq) -> (r: VLin)
        requires self.wf(), s.wf(),
        ensures r.wf(), forall|a: Asg| cg(#[trigger] lv(r, a), s.v() * lv(*self, a)),
    {
        if fq::is_zero(&s) {
            let r = VLin::zero();
            proof {
                assert forall|a: Asg| cg(#[trigger] lv(r, a), s.v() * lv(*self, a)) by {}
            }
            return r;
        }
        let mut terms: Vec<Tm> = Vec::new();
        let mut i: usize = 0;
        while i < self.terms.len()
            invariant
                i <= self.terms.len(), terms.len() == i, self.wf(), s.wf(),
                forall|j: int| 0 <= j < i ==> (#[trigger] terms@[j]).0 == self.terms@[j].0 && terms@[j].1.wf()
                    && terms@[j].1.v() == (self.terms@[j].1.v() * s.v()) % P(),
            decreases self.terms.len() - i,
        {
            let (x, g) = self.terms[i];
            proof { assert(self.terms@[i as int].1.wf()); }
            terms.push((x, fq::mul(&g, &s)));
            i = i + 1;
        }
        let c = fq::mul(&self.c, &s);
        let r = VLin { terms, c };
        proof {
            assert forall|a: Asg| cg(#[trigger] lv(r, a), s.v() * lv(*self, a)) by {
                lemma_tms_scale(self.terms@, r.terms@, s.v(), a);
                lemma_cg_mod(self.c.v() * s.v());
                assert(self.c.v() * s.v() == s.v() * self.c.v()) by (nonlinear_arith);
                lemma_cg_add(tms(r.terms@, a), s.v() * tms(self.terms@, a), r.c.v(), s.v() * self.c.v());
                assert(s.v() * tms(self.terms@, a) + s.v() * self.c.v() == s.v() * lv(*self, a)) by (nonlinear_arith);
            }
        }
        r
    }

    pub fn neg(&self) -> (r: VLin)
        requires self.wf(),
        ensures r.wf(), forall|a: Asg| cg(#[trigger] lv(r, a), -lv(*self, a)),
    {
        let m = fq::neg(&fq::one());
        let r = self.scale(m);
        proof {
            assert forall|a: Asg| cg(#[trigger] lv(r, a), -lv(*self, a)) by {
                lemma_cg_mod(-1);
                lemma_cg_mul(m.v(), -1, lv(*self, a), lv(*self, a));
            }
        }
        r
    }

    pub fn sub(&self, o: &VLin) -> (r: VLin)
        requires self.wf(), o.wf(),
        ensures r.wf(), forall|a: Asg| cg(#[trigger] lv(r, a), lv(*self, a) - lv(*o, a)),
    {
        let n = o.neg();
        let r = self.add(&n);
        proof {
            assert forall|a: Asg| cg(#[trigger] lv(r, a), lv(*self, a) - lv(*o, a)) by {
                assert(cg(lv(n, a), -lv(*o, a)));
                lemma_cg_add(lv(*self, a), lv(*self, a), lv(n, a), -lv(*o, a));
            }
        }
        r
    }
}

// ---------------------------------------------------------------------
// Vectors of forms (`Ext` of praxis-groth16)
// ---------------------------------------------------------------------

/// Coordinate-wise `x + y` (`ext_add`).
pub fn ext_add(x: &Vec<VLin>, y: &Vec<VLin>) -> (r: Vec<VLin>)
    requires lwf(x@), lwf(y@),
    ensures
        r.len() == (if x.len() <= y.len() { x.len() } else { y.len() }), lwf(r@),
        forall|k: int, a: Asg| 0 <= k < r.len() ==> cg(#[trigger] lv(r@[k], a), lv(x@[k], a) + lv(y@[k], a)),
{
    let n = if x.len() <= y.len() { x.len() } else { y.len() };
    let mut r: Vec<VLin> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n, n <= x.len(), n <= y.len(), r.len() == k, lwf(x@), lwf(y@), lwf(r@),
            forall|j: int, a: Asg| 0 <= j < k ==> cg(#[trigger] lv(r@[j], a), lv(x@[j], a) + lv(y@[j], a)),
        decreases n - k,
    {
        proof { assert(x@[k as int].wf() && y@[k as int].wf()); }
        r.push(x[k].add(&y[k]));
        k = k + 1;
    }
    r
}

/// Coordinate-wise `x - y` (`ext_sub`).
pub fn ext_sub(x: &Vec<VLin>, y: &Vec<VLin>) -> (r: Vec<VLin>)
    requires lwf(x@), lwf(y@),
    ensures
        r.len() == (if x.len() <= y.len() { x.len() } else { y.len() }), lwf(r@),
        forall|k: int, a: Asg| 0 <= k < r.len() ==> cg(#[trigger] lv(r@[k], a), lv(x@[k], a) - lv(y@[k], a)),
{
    let n = if x.len() <= y.len() { x.len() } else { y.len() };
    let mut r: Vec<VLin> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n, n <= x.len(), n <= y.len(), r.len() == k, lwf(x@), lwf(y@), lwf(r@),
            forall|j: int, a: Asg| 0 <= j < k ==> cg(#[trigger] lv(r@[j], a), lv(x@[j], a) - lv(y@[j], a)),
        decreases n - k,
    {
        proof { assert(x@[k as int].wf() && y@[k as int].wf()); }
        r.push(x[k].sub(&y[k]));
        k = k + 1;
    }
    r
}

/// Coordinate-wise `-x` (`ext_neg`).
pub fn ext_neg(x: &Vec<VLin>) -> (r: Vec<VLin>)
    requires lwf(x@),
    ensures
        r.len() == x.len(), lwf(r@),
        forall|k: int, a: Asg| 0 <= k < r.len() ==> cg(#[trigger] lv(r@[k], a), -lv(x@[k], a)),
{
    let mut r: Vec<VLin> = Vec::new();
    let mut k: usize = 0;
    while k < x.len()
        invariant
            k <= x.len(), r.len() == k, lwf(x@), lwf(r@),
            forall|j: int, a: Asg| 0 <= j < k ==> cg(#[trigger] lv(r@[j], a), -lv(x@[j], a)),
        decreases x.len() - k,
    {
        proof { assert(x@[k as int].wf()); }
        r.push(x[k].neg());
        k = k + 1;
    }
    r
}

/// Coordinate-wise `s x` (`ext_scale`).
pub fn ext_scale(x: &Vec<VLin>, s: Fq) -> (r: Vec<VLin>)
    requires lwf(x@), s.wf(),
    ensures
        r.len() == x.len(), lwf(r@),
        forall|k: int, a: Asg| 0 <= k < r.len() ==> cg(#[trigger] lv(r@[k], a), s.v() * lv(x@[k], a)),
{
    let mut r: Vec<VLin> = Vec::new();
    let mut k: usize = 0;
    while k < x.len()
        invariant
            k <= x.len(), r.len() == k, lwf(x@), lwf(r@), s.wf(),
            forall|j: int, a: Asg| 0 <= j < k ==> cg(#[trigger] lv(r@[j], a), s.v() * lv(x@[j], a)),
        decreases x.len() - k,
    {
        proof { assert(x@[k as int].wf()); }
        r.push(x[k].scale(s));
        k = k + 1;
    }
    r
}

/// Two forms are congruent to the coordinates of `y` in `F_p2`.
pub open spec fn cg2(x: Seq<VLin>, y: F2, a: Asg) -> bool {
    x.len() == 2 && cg(lv(x[0], a), y.0) && cg(lv(x[1], a), y.1)
}

/// Six forms are congruent to the coordinates of `y` in `F_p6`.
pub open spec fn cg6(x: Seq<VLin>, y: F6, a: Asg) -> bool {
    &&& x.len() == 6
    &&& cg(lv(x[0], a), y.0.0) && cg(lv(x[1], a), y.0.1)
    &&& cg(lv(x[2], a), y.1.0) && cg(lv(x[3], a), y.1.1)
    &&& cg(lv(x[4], a), y.2.0) && cg(lv(x[5], a), y.2.1)
}

pub open spec fn fq2v(c: Fq2) -> F2 {
    (c.c0.v(), c.c1.v())
}

/// `x c` for a constant `c` in `F_p2` (`fp2_mul_const`).
pub fn fp2_mul_const(x: &Vec<VLin>, c: &Fq2) -> (r: Vec<VLin>)
    requires lwf(x@), x.len() == 2, c.wf(),
    ensures lwf(r@), r.len() == 2, forall|a: Asg| #[trigger] cg2(r@, mul2(val2(x@, a), fq2v(*c)), a),
{
    proof { assert(x@[0].wf() && x@[1].wf()); }
    let s00 = x[0].scale(c.c0);
    let s11 = x[1].scale(c.c1);
    let s01 = x[0].scale(c.c1);
    let s10 = x[1].scale(c.c0);
    let r0 = s00.sub(&s11);
    let r1 = s01.add(&s10);
    let mut r: Vec<VLin> = Vec::new();
    r.push(r0);
    r.push(r1);
    proof {
        assert forall|a: Asg| #[trigger] cg2(r@, mul2(val2(x@, a), fq2v(*c)), a) by {
            let (x0, x1, c0, c1) = (lv(x@[0], a), lv(x@[1], a), c.c0.v(), c.c1.v());
            lemma_fp2_mul((x0, x1), (c0, c1));
            assert(x0 * c0 == c0 * x0 && x1 * c1 == c1 * x1 && x0 * c1 == c1 * x0 && x1 * c0 == c0 * x1) by (nonlinear_arith);
            assert(cg(lv(s00, a), c0 * x0) && cg(lv(s11, a), c1 * x1));
            lemma_cg_add(lv(s00, a), c0 * x0, lv(s11, a), c1 * x1);
            assert(cg(lv(s01, a), c1 * x0) && cg(lv(s10, a), c0 * x1));
            lemma_cg_add(lv(s01, a), c1 * x0, lv(s10, a), c0 * x1);
        }
    }
    r
}

/// The conjugate `x^p` in `F_p2` (`fp2_conj`).
pub fn fp2_conj(x: &Vec<VLin>) -> (r: Vec<VLin>)
    requires lwf(x@), x.len() == 2,
    ensures lwf(r@), r.len() == 2, forall|a: Asg| #[trigger] cg2(r@, conj(val2(x@, a)), a),
{
    proof { assert(x@[0].wf() && x@[1].wf()); }
    let r0 = copy_lin(&x[0]);
    let r1 = x[1].neg();
    let mut r: Vec<VLin> = Vec::new();
    r.push(r0);
    r.push(r1);
    r
}

// ---------------------------------------------------------------------
// F_p-linear maps given by a matrix
// ---------------------------------------------------------------------

/// Row `i` lists the nonzero coordinates `(k, m)` of the image of `e_i`.
pub type LMap = Vec<Vec<(usize, Fq)>>;

pub open spec fn rkf(k: int) -> spec_fn((usize, Fq)) -> int {
    |e: (usize, Fq)| if e.0 == k { e.1.v() } else { 0 }
}

/// Coordinate `k` of the image of `e_i` (row `row`).
pub open spec fn rowk(row: Seq<(usize, Fq)>, k: int) -> int {
    gsum(row, rkf(k))
}

/// Coordinate `k` of `M x` over the first `n` rows.
pub open spec fn mapk(m: Seq<Vec<(usize, Fq)>>, n: nat, x: Seq<VLin>, a: Asg, k: int) -> int
    decreases n,
{
    if n == 0 { 0 } else { mapk(m, (n - 1) as nat, x, a, k) + rowk(m[n - 1]@, k) * lv(x[n - 1], a) }
}

/// The entries are in range and well formed.
pub open spec fn mwf(m: Seq<Vec<(usize, Fq)>>) -> bool {
    forall|i: int, j: int| 0 <= i < m.len() && 0 <= j < m[i].len() ==> (#[trigger] m[i]@[j]).0 < m.len() && m[i]@[j].1.wf()
}

/// `M x` (`apply_map`).
pub fn apply_map(m: &LMap, x: &Vec<VLin>) -> (r: Vec<VLin>)
    requires mwf(m@), lwf(x@), m.len() <= x.len(),
    ensures
        r.len() == m.len(), lwf(r@),
        forall|k: int, a: Asg| 0 <= k < r.len() ==> cg(#[trigger] lv(r@[k], a), mapk(m@, m.len() as nat, x@, a, k)),
{
    let n = m.len();
    let mut out: Vec<VLin> = Vec::new();
    while out.len() < n
        invariant out.len() <= n, lwf(out@), forall|k: int, a: Asg| 0 <= k < out.len() ==> #[trigger] lv(out@[k], a) == 0,
        decreases n - out.len(),
    {
        out.push(VLin::zero());
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == m.len(), out.len() == n, mwf(m@), lwf(x@), n <= x.len(), lwf(out@),
            forall|k: int, a: Asg| 0 <= k < n ==> cg(#[trigger] lv(out@[k], a), mapk(m@, i as nat, x@, a, k)),
        decreases n - i,
    {
        proof { assert(x@[i as int].wf()); }
        let row = &m[i];
        if !x[i].is_zero() {
            let mut j: usize = 0;
            while j < row.len()
                invariant
                    j <= row.len(), i < n, n == m.len(), out.len() == n, mwf(m@), lwf(x@), n <= x.len(), lwf(out@),
                    *row == m@[i as int],
                    forall|k: int, a: Asg| 0 <= k < n ==> cg(#[trigger] lv(out@[k], a),
                        mapk(m@, i as nat, x@, a, k) + rowk(row@.take(j as int), k) * lv(x@[i as int], a)),
                decreases row.len() - j,
            {
                let (idx, c) = row[j];
                proof { assert(m@[i as int]@[j as int].0 < n && m@[i as int]@[j as int].1.wf()); }
                let sc = x[i].scale(c);
                let nl = out[idx].add(&sc);
                let ghost o = out@;
                out.set(idx, nl);
                proof {
                    assert(row@.take(j + 1) =~= row@.take(j as int).push((idx, c)));
                    assert forall|k: int, a: Asg| 0 <= k < n implies cg(#[trigger] lv(out@[k], a),
                        mapk(m@, i as nat, x@, a, k) + rowk(row@.take(j + 1), k) * lv(x@[i as int], a)) by {
                        lemma_gsum_push(row@.take(j as int), (idx, c), rkf(k));
                        let (mk, rj, xi) = (mapk(m@, i as nat, x@, a, k), rowk(row@.take(j as int), k), lv(x@[i as int], a));
                        if k == idx as int {
                            assert(cg(lv(o[k], a), mk + rj * xi));
                            lemma_cg_add(lv(o[k], a), mk + rj * xi, lv(sc, a), c.v() * xi);
                            assert((rj + c.v()) * xi == rj * xi + c.v() * xi) by (nonlinear_arith);
                        } else {
                            assert(out@[k] == o[k]);
                        }
                    }
                    assert forall|k: int| 0 <= k < out@.len() implies (#[trigger] out@[k]).wf() by {
                        if k != idx as int { assert(out@[k] == o[k]); }
                    }
                }
                j = j + 1;
            }
            proof { assert(row@.take(row.len() as int) =~= row@); }
        }
        proof {
            assert forall|k: int, a: Asg| 0 <= k < n implies cg(#[trigger] lv(out@[k], a), mapk(m@, (i + 1) as nat, x@, a, k)) by {
                if x@[i as int].terms@.len() == 0 && x@[i as int].c.v() == 0 {
                    assert(lv(x@[i as int], a) == 0);
                    assert(rowk(m@[i as int]@, k) * 0 == 0);
                }
            }
        }
        i = i + 1;
    }
    out
}

} // verus!
