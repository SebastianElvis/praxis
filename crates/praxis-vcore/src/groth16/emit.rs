//! The relations that the gadgets of `praxis-groth16` emit (DESIGN 9.2).
//!
//! Each function builds the relations of one gadget as `VQExpr`, the same
//! way as the old code (same operations in the same order). Its ensures
//! state: at every assignment `a`, relation `i` is congruent modulo `p` to
//! relation `i` of the spec set in `gadgets.rs`, and all relations vanish
//! (`hold`) exactly when the statement of the gadget holds. The functions
//! check their inputs at run time and return `None` on a bad input.
use super::algebra::*;
use super::gadgets::*;
use super::gconst::*;
use super::lin::*;
use super::qexpr::*;
use super::tower::*;
use crate::field::fq::{self, Fq};
use crate::field::fq2::Fq2;
use crate::math::modq::*;
use crate::field::fr::{self, Fr};
use crate::qap::{VConstraint, VProduct};
#[cfg(verus_keep_ghost)]
use super::encode::{lcv, psv};
#[cfg(verus_keep_ghost)]
use super::encode_spec::{bit, cval, lce, pv, Ent, Lc};
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

/// All relations vanish modulo `p` at `a`.
pub open spec fn hold(r: Seq<VQExpr>, a: Asg) -> bool {
    forall|i: int| 0 <= i < r.len() ==> dp(#[trigger] qv(r[i], a))
}

pub open spec fn rels_wf(r: Seq<VQExpr>) -> bool {
    forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).wf()
}

pub proof fn lemma_cg_dp(x: int, y: int)
    ensures cg(x, y) == dp(x - y), cg(x, y) ==> (dp(x) == dp(y)),
{
    lemma_q_pos();
    lemma_sub_mod_noop(x, y, P());
    lemma_mod_bound(x, P());
    lemma_mod_bound(y, P());
    if dp(x - y) {
        assert((x % P() - y % P()) % P() == 0);
        assert(-P() < x % P() - y % P() < P());
        if x % P() - y % P() != 0 {
            if x % P() - y % P() > 0 {
                lemma_small_mod((x % P() - y % P()) as nat, P() as nat);
            } else {
                lemma_mod_add_multiples_vanish(x % P() - y % P(), P());
                lemma_small_mod((x % P() - y % P() + P()) as nat, P() as nat);
            }
        }
    }
    lemma_small_mod(0, P() as nat);
}

// ---------------------------------------------------------------------
// Run-time checks of the inputs
// ---------------------------------------------------------------------

pub fn fq_ok(x: &Fq) -> (b: bool)
    ensures b == x.wf(),
{
    proof { fq::lemma_constants(); }
    super::encode::lt4(&x.l, &fq::MOD)
}

pub fn lin_ok(x: &VLin) -> (b: bool)
    ensures b ==> x.wf(),
{
    if !fq_ok(&x.c) {
        return false;
    }
    let mut i: usize = 0;
    while i < x.terms.len()
        invariant i <= x.terms.len(), forall|j: int| 0 <= j < i ==> (#[trigger] x.terms@[j]).1.wf(),
        decreases x.terms.len() - i,
    {
        if !fq_ok(&x.terms[i].1) {
            return false;
        }
        i = i + 1;
    }
    true
}

pub fn ext_ok(x: &Vec<VLin>, n: usize) -> (b: bool)
    ensures b ==> x.len() == n && lwf(x@),
{
    if x.len() != n {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == x.len(), forall|j: int| 0 <= j < i ==> (#[trigger] x@[j]).wf(),
        decreases n - i,
    {
        if !lin_ok(&x[i]) {
            return false;
        }
        i = i + 1;
    }
    true
}

/// `q` is well formed (a run-time check for `normal`).
pub fn q_ok(q: &VQExpr) -> (b: bool)
    ensures b ==> q.wf(),
{
    if !fq_ok(&q.c) {
        return false;
    }
    let mut i: usize = 0;
    while i < q.quad.len()
        invariant i <= q.quad.len(), forall|j: int| 0 <= j < i ==> (#[trigger] q.quad@[j]).2.wf(),
        decreases q.quad.len() - i,
    {
        if !fq_ok(&q.quad[i].2) {
            return false;
        }
        i = i + 1;
    }
    let mut i: usize = 0;
    while i < q.lin.len()
        invariant i <= q.lin.len(), forall|j: int| 0 <= j < i ==> (#[trigger] q.lin@[j]).1.wf(),
        decreases q.lin.len() - i,
    {
        if !fq_ok(&q.lin[i].1) {
            return false;
        }
        i = i + 1;
    }
    true
}

/// `normal` with a run-time check of the input (for `Builder::enforce`).
pub fn normal_checked(q: VQExpr) -> (r: Option<(Vec<NProd>, Vec<Tm>, Fq)>)
    ensures
        r is Some ==> ({
            let (ps, l, c) = r->0;
            pwf(ps@) && twf(l@) && c.wf() && forall|a: Asg| cg(#[trigger] nfv(ps@, l@, c, a), qv(q, a))
        }),
{
    if !q_ok(&q) {
        return None;
    }
    Some(normal(q))
}

// ---------------------------------------------------------------------
// Constants and table rows
// ---------------------------------------------------------------------

fn mone() -> (r: Fq)
    ensures r.wf(), cg(r.v(), -1),
{
    let r = fq::neg(&fq::one());
    proof { lemma_cg_mod(-1); }
    r
}

/// `m` as an element of `F_p`, for a small `m`.
fn small(m: u64) -> (r: Fq)
    requires m < 100,
    ensures r.wf(), r.v() == m,
{
    proof { lemma_small_mod(m as nat, P() as nat); }
    fq::from_u64(m)
}

/// The table of `F_p` (one entry `(0, 0, 1)`).
pub open spec fn fp1_by() -> Seq<(usize, usize, i64)> {
    seq![(0usize, 0usize, 1i64)]
}

pub fn fp1_table() -> (t: Vec<Vec<(usize, usize, i64)>>)
    ensures t.len() == 1, t[0]@ == fp1_by(),
{
    let mut r: Vec<(usize, usize, i64)> = Vec::new();
    r.push((0, 0, 1));
    proof { assert(r@ =~= fp1_by()); }
    let mut t = Vec::new();
    t.push(r);
    t
}

proof fn lemma_c6_val6(x: Seq<VLin>, a: Asg, i: int)
    requires x.len() == 6, 0 <= i < 6,
    ensures c6(val6(x, a), i) == lv(x[i], a),
{
}

proof fn lemma_mt3(m: int, x: int, y: int)
    ensures mt(m, x, y) == m * (x * y),
{
    lemma_mt(m, x, y);
    lemma_mul_is_associative(m, x, y);
}

/// A table row gives the same sum as `tsum2` / `tsum6` of `tower.rs`.
proof fn lemma_rsum_t2(t: Seq<(usize, usize, i64)>, n: nat, x: Seq<VLin>, y: Seq<VLin>, a: Asg)
    requires n <= t.len(), x.len() == 2, y.len() == 2, row_ok(t, 2, 2),
    ensures gsum(t.take(n as int), rf(x, y, a)) == tsum2(t, n, val2(x, a), val2(y, a)),
    decreases n,
{
    if n == 0 {
        assert(t.take(0) =~= Seq::<(usize, usize, i64)>::empty());
    } else {
        lemma_rsum_t2(t, (n - 1) as nat, x, y, a);
        assert(t.take(n as int).drop_last() =~= t.take(n - 1));
        let e = t[n - 1];
        assert(e.0 < 2 && e.1 < 2);
        lemma_mt3(e.2 as int, c2(val2(x, a), e.0 as int), c2(val2(y, a), e.1 as int));
    }
}

proof fn lemma_rsum_t6(t: Seq<(usize, usize, i64)>, n: nat, x: Seq<VLin>, y: Seq<VLin>, a: Asg)
    requires n <= t.len(), x.len() == 6, y.len() == 6, row_ok(t, 6, 6),
    ensures gsum(t.take(n as int), rf(x, y, a)) == tsum6(t, n, val6(x, a), val6(y, a)),
    decreases n,
{
    if n == 0 {
        assert(t.take(0) =~= Seq::<(usize, usize, i64)>::empty());
    } else {
        lemma_rsum_t6(t, (n - 1) as nat, x, y, a);
        assert(t.take(n as int).drop_last() =~= t.take(n - 1));
        let e = t[n - 1];
        assert(e.0 < 6 && e.1 < 6);
        lemma_c6_val6(x, a, e.0 as int);
        lemma_c6_val6(y, a, e.1 as int);
        lemma_mt3(e.2 as int, c6(val6(x, a), e.0 as int), c6(val6(y, a), e.1 as int));
    }
}

pub proof fn lemma_rows2(k: int)
    requires 0 <= k < 2,
    ensures row_ok(fp2_by(k), 2, 2),
{
}

pub proof fn lemma_rows6(k: int)
    requires 0 <= k < 6,
    ensures row_ok(fp6_by(k), 6, 6),
{
}

/// Row `k` of the `F_p2` table gives coordinate `k` of `x y` (`t2`).
pub proof fn lemma_rsum2(k: int, x: Seq<VLin>, y: Seq<VLin>, a: Asg)
    requires 0 <= k < 2, x.len() == 2, y.len() == 2,
    ensures rsum(fp2_by(k), x, y, a) == c2(t2(val2(x, a), val2(y, a)), k),
{
    lemma_rows2(k);
    lemma_rsum_t2(fp2_by(k), fp2_by(k).len(), x, y, a);
    assert(fp2_by(k).take(fp2_by(k).len() as int) =~= fp2_by(k));
}

/// Row `k` of the `F_p6` table gives coordinate `k` of `x y` (`t6`).
pub proof fn lemma_rsum6(k: int, x: Seq<VLin>, y: Seq<VLin>, a: Asg)
    requires 0 <= k < 6, x.len() == 6, y.len() == 6,
    ensures rsum(fp6_by(k), x, y, a) == c6(t6(val6(x, a), val6(y, a)), k),
{
    lemma_rows6(k);
    lemma_rsum_t6(fp6_by(k), fp6_by(k).len(), x, y, a);
    assert(fp6_by(k).take(fp6_by(k).len() as int) =~= fp6_by(k));
}

// ---------------------------------------------------------------------
// From congruences to `hold`
// ---------------------------------------------------------------------

pub proof fn lemma_hold1(r: Seq<VQExpr>, a: Asg, e0: int)
    requires r.len() == 1, cg(qv(r[0], a), e0),
    ensures hold(r, a) == dp(e0),
{
    lemma_cg_dp(qv(r[0], a), e0);
}

pub proof fn lemma_hold2(r: Seq<VQExpr>, a: Asg, e0: int, e1: int)
    requires r.len() == 2, cg(qv(r[0], a), e0), cg(qv(r[1], a), e1),
    ensures hold(r, a) == (dp(e0) && dp(e1)),
{
    lemma_cg_dp(qv(r[0], a), e0);
    lemma_cg_dp(qv(r[1], a), e1);
    if dp(e0) && dp(e1) {
        assert forall|i: int| 0 <= i < r.len() implies dp(#[trigger] qv(r[i], a)) by {}
    }
}

pub proof fn lemma_hold4(r: Seq<VQExpr>, a: Asg, e0: int, e1: int, e2: int, e3: int)
    requires r.len() == 4, cg(qv(r[0], a), e0), cg(qv(r[1], a), e1), cg(qv(r[2], a), e2), cg(qv(r[3], a), e3),
    ensures hold(r, a) == (dp(e0) && dp(e1) && dp(e2) && dp(e3)),
{
    lemma_cg_dp(qv(r[0], a), e0);
    lemma_cg_dp(qv(r[1], a), e1);
    lemma_cg_dp(qv(r[2], a), e2);
    lemma_cg_dp(qv(r[3], a), e3);
    if dp(e0) && dp(e1) && dp(e2) && dp(e3) {
        assert forall|i: int| 0 <= i < r.len() implies dp(#[trigger] qv(r[i], a)) by {}
    }
}

/// Six relations congruent to the coordinates of `e`.
pub proof fn lemma_hold6(r: Seq<VQExpr>, a: Asg, e: F6)
    requires r.len() == 6, forall|k: int| 0 <= k < 6 ==> cg(#[trigger] qv(r[k], a), c6(e, k)),
    ensures hold(r, a) == z6(e),
{
    assert(cg(qv(r[0], a), c6(e, 0)) && cg(qv(r[1], a), c6(e, 1)) && cg(qv(r[2], a), c6(e, 2)));
    assert(cg(qv(r[3], a), c6(e, 3)) && cg(qv(r[4], a), c6(e, 4)) && cg(qv(r[5], a), c6(e, 5)));
    lemma_cg_dp(qv(r[0], a), e.0.0);
    lemma_cg_dp(qv(r[1], a), e.0.1);
    lemma_cg_dp(qv(r[2], a), e.1.0);
    lemma_cg_dp(qv(r[3], a), e.1.1);
    lemma_cg_dp(qv(r[4], a), e.2.0);
    lemma_cg_dp(qv(r[5], a), e.2.1);
    if z6(e) {
        assert forall|i: int| 0 <= i < r.len() implies dp(#[trigger] qv(r[i], a)) by {}
    }
}

proof fn lemma_mul2_facts(r: Seq<VQExpr>, x: Seq<VLin>, y: Seq<VLin>, z: Seq<VLin>, a: Asg)
    requires
        r.len() == 2, x.len() == 2, y.len() == 2, z.len() == 2,
        cg(qv(r[0], a), rsum(fp2_by(0), x, y, a) - lv(z[0], a)),
        cg(qv(r[1], a), rsum(fp2_by(1), x, y, a) - lv(z[1], a)),
    ensures
        cg(qv(r[0], a), sub2(t2(val2(x, a), val2(y, a)), val2(z, a)).0),
        cg(qv(r[1], a), sub2(t2(val2(x, a), val2(y, a)), val2(z, a)).1),
        hold(r, a) == eq2(mul2(val2(x, a), val2(y, a)), val2(z, a)),
{
    lemma_rsum2(0, x, y, a);
    lemma_rsum2(1, x, y, a);
    lemma_t2(val2(x, a), val2(y, a));
    let s = sub2(t2(val2(x, a), val2(y, a)), val2(z, a));
    lemma_hold2(r, a, s.0, s.1);
}

// ---------------------------------------------------------------------
// enforce_mul and enforce_eq of the builder
// ---------------------------------------------------------------------

/// The relation `(x y)_k - z_k` (one step of `enforce_mul`).
fn mul_rel(row: &Vec<(usize, usize, i64)>, x: &Vec<VLin>, y: &Vec<VLin>, z: &VLin) -> (q: VQExpr)
    requires lwf(x@), lwf(y@), z.wf(), row_ok(row@, x.len() as int, y.len() as int),
    ensures q.wf(), forall|a: Asg| cg(#[trigger] qv(q, a), rsum(row@, x@, y@, a) - lv(*z, a)),
{
    let mut q = VQExpr::new();
    let one = fq::one();
    let m1 = mone();
    let ghost q0 = q;
    q.add_alg(row, x, y, one);
    let ghost q1 = q;
    q.add_lin(z, m1);
    proof {
        assert forall|a: Asg| cg(#[trigger] qv(q, a), rsum(row@, x@, y@, a) - lv(*z, a)) by {
            lemma_cg_step(qv(q1, a), qv(q0, a), 0, 1, 1, rsum(row@, x@, y@, a));
            lemma_cg_step(qv(q, a), qv(q1, a), 0 + 1 * rsum(row@, x@, y@, a), m1.v(), -1, lv(*z, a));
        }
    }
    q
}

/// The spec of `mul2_rels` at one assignment.
pub open spec fn mul2_at(r: Seq<VQExpr>, x: Seq<VLin>, y: Seq<VLin>, z: Seq<VLin>, a: Asg) -> bool {
    &&& cg(qv(r[0], a), sub2(t2(val2(x, a), val2(y, a)), val2(z, a)).0)
    &&& cg(qv(r[1], a), sub2(t2(val2(x, a), val2(y, a)), val2(z, a)).1)
    &&& hold(r, a) == eq2(mul2(val2(x, a), val2(y, a)), val2(z, a))
}

/// `enforce_mul(fp2(), x, y, z)`: `(x y)_k - z_k` for `k = 0, 1`.
pub fn mul2_rels(x: &Vec<VLin>, y: &Vec<VLin>, z: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures
        r is Some ==> r->0.len() == 2 && rels_wf(r->0@) && x.len() == 2 && y.len() == 2 && z.len() == 2
            && lwf(x@) && lwf(y@) && lwf(z@) && forall|a: Asg| #[trigger] mul2_at(r->0@, x@, y@, z@, a),
{
    if !ext_ok(x, 2) || !ext_ok(y, 2) || !ext_ok(z, 2) {
        return None;
    }
    let t = fp2_table();
    proof { lemma_rows2(0); lemma_rows2(1); }
    let q0 = mul_rel(&t[0], x, y, &z[0]);
    let q1 = mul_rel(&t[1], x, y, &z[1]);
    let mut r = Vec::new();
    r.push(q0);
    r.push(q1);
    proof {
        assert forall|a: Asg| #[trigger] mul2_at(r@, x@, y@, z@, a) by {
            assert(r@[0] == q0 && r@[1] == q1);
            lemma_mul2_facts(r@, x@, y@, z@, a);
        }
        assert(rels_wf(r@));
        assert(r.len() == 2 && x.len() == 2 && y.len() == 2 && z.len() == 2);
    }
    Some(r)
}

/// `enforce_mul(fp6(), x, y, z)`.
pub fn mul6_rels(x: &Vec<VLin>, y: &Vec<VLin>, z: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures
        r is Some ==> ({
            let r = r->0;
            &&& r.len() == 6 && rels_wf(r@) && x.len() == 6 && y.len() == 6 && z.len() == 6
            &&& forall|a: Asg, k: int| 0 <= k < 6 ==> cg(#[trigger] qv(r@[k], a), c6(t6(val6(x@, a), val6(y@, a)), k) - lv(z@[k], a))
        }),
{
    if !ext_ok(x, 6) || !ext_ok(y, 6) || !ext_ok(z, 6) {
        return None;
    }
    let t = fp6_table();
    let mut r: Vec<VQExpr> = Vec::new();
    let mut k: usize = 0;
    while k < 6
        invariant
            k <= 6, r.len() == k, rels_wf(r@), x.len() == 6, y.len() == 6, z.len() == 6, lwf(x@), lwf(y@), lwf(z@),
            t.len() == 6, forall|j: int| 0 <= j < 6 ==> (#[trigger] t[j])@ == fp6_by(j),
            forall|a: Asg, j: int| 0 <= j < k ==> cg(#[trigger] qv(r@[j], a), c6(t6(val6(x@, a), val6(y@, a)), j) - lv(z@[j], a)),
        decreases 6 - k,
    {
        proof { lemma_rows6(k as int); assert(t[k as int]@ == fp6_by(k as int)); assert(z@[k as int].wf()); }
        let q = mul_rel(&t[k], x, y, &z[k]);
        let ghost r0 = r@;
        r.push(q);
        proof {
            assert forall|a: Asg, j: int| 0 <= j < k + 1 implies cg(#[trigger] qv(r@[j], a), c6(t6(val6(x@, a), val6(y@, a)), j) - lv(z@[j], a)) by {
                if j < k { assert(r@[j] == r0[j]); } else { lemma_rsum6(j, x@, y@, a); }
            }
            assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).wf() by {
                if j < k { assert(r@[j] == r0[j]); }
            }
        }
        k = k + 1;
    }
    Some(r)
}

/// `enforce_mul(fp(), [x], [y], [z])`: `x y - z`.
pub fn mul1_rel(x: &VLin, y: &VLin, z: &VLin) -> (r: Option<VQExpr>)
    ensures
        r is Some ==> r->0.wf() && x.wf() && y.wf() && z.wf()
            && forall|a: Asg| cg(#[trigger] qv(r->0, a), lv(*x, a) * lv(*y, a) - lv(*z, a)),
{
    if !lin_ok(x) || !lin_ok(y) || !lin_ok(z) {
        return None;
    }
    let t = fp1_table();
    let mut xs = Vec::new();
    xs.push(copy_lin(x));
    let mut ys = Vec::new();
    ys.push(copy_lin(y));
    proof { assert(row_ok(fp1_by(), 1, 1)); }
    let q = mul_rel(&t[0], &xs, &ys, z);
    proof {
        reveal_with_fuel(gsum, 2);
        assert forall|a: Asg| cg(#[trigger] qv(q, a), lv(*x, a) * lv(*y, a) - lv(*z, a)) by {
            assert(fp1_by().drop_last() =~= Seq::<(usize, usize, i64)>::empty());
            assert(rsum(fp1_by(), xs@, ys@, a) == 1 * (lv(*x, a) * lv(*y, a)));
        }
    }
    Some(q)
}

/// `enforce_eq(x, y)`: `x_k - y_k`.
pub fn eq_rels(x: &Vec<VLin>, y: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures
        r is Some ==> ({
            let r = r->0;
            &&& r.len() == x.len() && x.len() == y.len() && rels_wf(r@)
            &&& forall|a: Asg, k: int| 0 <= k < r.len() ==> cg(#[trigger] qv(r@[k], a), lv(x@[k], a) - lv(y@[k], a))
        }),
{
    if !ext_ok(x, x.len()) || !ext_ok(y, x.len()) {
        return None;
    }
    let one = fq::one();
    let m1 = mone();
    let mut r: Vec<VQExpr> = Vec::new();
    let mut k: usize = 0;
    while k < x.len()
        invariant
            k <= x.len(), r.len() == k, rels_wf(r@), x.len() == y.len(), lwf(x@), lwf(y@), one.wf(), one.v() == 1, m1.wf(), cg(m1.v(), -1),
            forall|a: Asg, j: int| 0 <= j < k ==> cg(#[trigger] qv(r@[j], a), lv(x@[j], a) - lv(y@[j], a)),
        decreases x.len() - k,
    {
        proof { assert(x@[k as int].wf() && y@[k as int].wf()); }
        let mut q = VQExpr::new();
        let ghost q0 = q;
        q.add_lin(&x[k], one);
        let ghost q1 = q;
        q.add_lin(&y[k], m1);
        let ghost r0 = r@;
        r.push(q);
        proof {
            assert forall|a: Asg, j: int| 0 <= j < k + 1 implies cg(#[trigger] qv(r@[j], a), lv(x@[j], a) - lv(y@[j], a)) by {
                if j < k {
                    assert(r@[j] == r0[j]);
                } else {
                    lemma_cg_step(qv(q1, a), qv(q0, a), 0, 1, 1, lv(x@[j], a));
                    lemma_cg_step(qv(q, a), qv(q1, a), 0 + 1 * lv(x@[j], a), m1.v(), -1, lv(y@[j], a));
                }
            }
            assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).wf() by {
                if j < k { assert(r@[j] == r0[j]); }
            }
        }
        k = k + 1;
    }
    Some(r)
}


// ---------------------------------------------------------------------
// Congruence chains and congruent arguments
// ---------------------------------------------------------------------

/// Two steps from `q0 = 0`.
proof fn lemma_ch2(q2: int, q1: int, q0: int, g1: int, h1: int, x1: int, g2: int, h2: int, x2: int)
    requires q0 == 0, cg(q1, q0 + g1 * x1), cg(q2, q1 + g2 * x2), cg(g1, h1), cg(g2, h2),
    ensures cg(q2, h1 * x1 + h2 * x2),
{
    lemma_cg_step(q1, q0, 0, g1, h1, x1);
    lemma_cg_step(q2, q1, 0 + h1 * x1, g2, h2, x2);
}

/// Three steps from `q0 = 0`.
proof fn lemma_ch3(q3: int, q2: int, q1: int, q0: int, g1: int, h1: int, x1: int, g2: int, h2: int, x2: int, g3: int, h3: int, x3: int)
    requires q0 == 0, cg(q1, q0 + g1 * x1), cg(q2, q1 + g2 * x2), cg(q3, q2 + g3 * x3), cg(g1, h1), cg(g2, h2), cg(g3, h3),
    ensures cg(q3, h1 * x1 + h2 * x2 + h3 * x3),
{
    lemma_ch2(q2, q1, q0, g1, h1, x1, g2, h2, x2);
    lemma_cg_step(q3, q2, h1 * x1 + h2 * x2, g3, h3, x3);
}

/// Four steps from `q0 = 0`.
proof fn lemma_ch4(q4: int, q3: int, q2: int, q1: int, q0: int, g1: int, h1: int, x1: int, g2: int, h2: int, x2: int,
    g3: int, h3: int, x3: int, g4: int, h4: int, x4: int)
    requires
        q0 == 0, cg(q1, q0 + g1 * x1), cg(q2, q1 + g2 * x2), cg(q3, q2 + g3 * x3), cg(q4, q3 + g4 * x4),
        cg(g1, h1), cg(g2, h2), cg(g3, h3), cg(g4, h4),
    ensures cg(q4, h1 * x1 + h2 * x2 + h3 * x3 + h4 * x4),
{
    lemma_ch3(q3, q2, q1, q0, g1, h1, x1, g2, h2, x2, g3, h3, x3);
    lemma_cg_step(q4, q3, h1 * x1 + h2 * x2 + h3 * x3, g4, h4, x4);
}

/// Replace the coefficients of a two-term congruence by congruent ones.
proof fn lemma_cg_lin2(q: int, g1: int, h1: int, x1: int, g2: int, h2: int, x2: int, c: int)
    requires cg(q, g1 * x1 + g2 * x2 - c), cg(g1, h1), cg(g2, h2),
    ensures cg(q, h1 * x1 + h2 * x2 - c),
{
    lemma_cg_mul(g1, h1, x1, x1);
    lemma_cg_mul(g2, h2, x2, x2);
    lemma_cg_add(g1 * x1, h1 * x1, g2 * x2, h2 * x2);
    lemma_cg_add(g1 * x1 + g2 * x2, h1 * x1 + h2 * x2, c, c);
}

/// Coordinate-wise congruence in `F_p2` and `F_p6`.
pub open spec fn cg2v(x: F2, y: F2) -> bool {
    cg(x.0, y.0) && cg(x.1, y.1)
}

pub open spec fn cg6v(x: F6, y: F6) -> bool {
    cg2v(x.0, y.0) && cg2v(x.1, y.1) && cg2v(x.2, y.2)
}

/// `t2` respects congruence of the right factor.
proof fn lemma_t2_cg(a: F2, b: F2, b2: F2)
    requires cg2v(b, b2),
    ensures cg2v(t2(a, b), t2(a, b2)),
{
    lemma_t2(a, b);
    lemma_t2(a, b2);
    lemma_red2_mul(a, b);
    lemma_red2_mul(a, b2);
}

proof fn lemma_cg6_eq6(x: F6, y: F6)
    ensures cg6v(x, y) == eq6(x, y),
{
    lemma_cg_dp(x.0.0, y.0.0);
    lemma_cg_dp(x.0.1, y.0.1);
    lemma_cg_dp(x.1.0, y.1.0);
    lemma_cg_dp(x.1.1, y.1.1);
    lemma_cg_dp(x.2.0, y.2.0);
    lemma_cg_dp(x.2.1, y.2.1);
}

/// `t6` respects congruence of either factor.
proof fn lemma_t6_cg(a: F6, b: F6, b2: F6)
    requires cg6v(b, b2),
    ensures cg6v(t6(a, b), t6(a, b2)), cg6v(t6(b, a), t6(b2, a)),
{
    lemma_t6(a, b);
    lemma_t6(a, b2);
    lemma_t6(b, a);
    lemma_t6(b2, a);
    lemma_fp6_comm(a, b);
    lemma_fp6_comm(a, b2);
    lemma_cg6_eq6(b, b2);
    lemma_fp6_cong(a, b, b2);
    lemma_cg6_eq6(mul6(a, b), mul6(a, b2));
}

proof fn lemma_z2_cg(x: F2, y: F2)
    requires cg2v(x, y),
    ensures z2(x) == z2(y),
{
    lemma_cg_dp(x.0, y.0);
    lemma_cg_dp(x.1, y.1);
}

proof fn lemma_z6_cg(x: F6, y: F6)
    requires cg6v(x, y),
    ensures z6(x) == z6(y),
{
    lemma_z2_cg(x.0, y.0);
    lemma_z2_cg(x.1, y.1);
    lemma_z2_cg(x.2, y.2);
}

/// A vector of forms congruent to `y` (as `cg2`) has congruent values.
proof fn lemma_val2_cg(x: Seq<VLin>, y: F2, a: Asg)
    requires cg2(x, y, a),
    ensures cg2v(val2(x, a), y),
{
}

proof fn lemma_val6_cg(x: Seq<VLin>, y: F6, a: Asg)
    requires cg6(x, y, a),
    ensures cg6v(val6(x, a), y),
{
}

/// The F_p2 congruences of `ext_add`, `ext_sub`, `ext_scale`.
pub open spec fn ext_cg(r: Seq<VLin>, s: Seq<VLin>, a: Asg) -> bool {
    forall|k: int| 0 <= k < r.len() ==> cg(#[trigger] lv(r[k], a), lv(s[k], a))
}

// ---------------------------------------------------------------------
// Curve gadgets over F_p and F_p2 (DESIGN 3.2, 3.3)
// ---------------------------------------------------------------------

/// The spec of `g1_on_curve` at one assignment (`lemma_g1_on_curve`).
pub open spec fn g1_at(r: Seq<VQExpr>, x: VLin, y: VLin, xx: VLin, a: Asg) -> bool {
    let (xv, yv, xxv) = (lv(x, a), lv(y, a), lv(xx, a));
    &&& cg(qv(r[0], a), xv * xv - xxv)
    &&& cg(qv(r[1], a), yv * yv - xv * xxv - 3)
    &&& hold(r, a) == (dp(xxv - xv * xv) && dp(yv * yv - xv * (xv * xv) - 3))
}

proof fn lemma_g1_at(r: Seq<VQExpr>, x: VLin, y: VLin, xx: VLin, a: Asg, p0: int, p1: int, p2: int, g1: int, m1: int, c3: int)
    requires
        r.len() == 2, cg(qv(r[0], a), lv(x, a) * lv(x, a) - lv(xx, a)), cg(m1, -1), p0 == 0, g1 == 1, c3 == 3,
        cg(p1, p0 + g1 * (lv(y, a) * lv(y, a))), cg(p2, p1 + m1 * (lv(x, a) * lv(xx, a))), cg(qv(r[1], a), p2 - c3),
    ensures g1_at(r, x, y, xx, a),
{
    let (xv, yv, xxv) = (lv(x, a), lv(y, a), lv(xx, a));
    lemma_ch3(qv(r[1], a), p2, p1, 0, 1, 1, yv * yv, m1, -1, xv * xxv, 1, 1, -3);
    lemma_hold2(r, a, xv * xv - xxv, yv * yv - xv * xxv - 3);
    lemma_g1_on_curve(xv, yv, xxv);
}

/// `g1_on_curve`: `x x - xx` (from `mul(fp(), ..)`) and `y y - x xx - 3`.
#[verifier::spinoff_prover]
pub fn g1_on_curve(x: &VLin, y: &VLin, xx: &VLin) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 2 && rels_wf(r->0@) && forall|a: Asg| #[trigger] g1_at(r->0@, *x, *y, *xx, a),
{
    hide(qv);
    hide(lv);
    hide(g1_at);
    hide(hold);
    let q0 = match mul1_rel(x, x, xx) {
        None => { return None; },
        Some(q) => q,
    };
    let one = fq::one();
    let m1 = mone();
    let three = small(3);
    if !lin_ok(y) {
        return None;
    }
    let mut q = VQExpr::new();
    let ghost p0 = q;
    q.add_prod(y, y, one);
    let ghost p1 = q;
    q.add_prod(x, xx, m1);
    let ghost p2 = q;
    q.sub_c(three);
    let mut r = Vec::new();
    r.push(q0);
    r.push(q);
    proof {
        assert forall|a: Asg| #[trigger] g1_at(r@, *x, *y, *xx, a) by {
            assert(r@[0] == q0 && r@[1] == q);
            lemma_g1_at(r@, *x, *y, *xx, a, qv(p0, a), qv(p1, a), qv(p2, a), one.v(), m1.v(), three.v());
        }
        assert(rels_wf(r@)) by { assert(r@[0] == q0 && r@[1] == q); }
    }
    Some(r)
}

/// One relation `g1 (x1 y1)_k + g2 (x2 y2)_k - c` in `F_p2` or `F_p6`.
fn alg_rel(row: &Vec<(usize, usize, i64)>, x1: &Vec<VLin>, y1: &Vec<VLin>, g1: Fq, x2: &Vec<VLin>, y2: &Vec<VLin>, g2: Fq, c: Fq) -> (q: VQExpr)
    requires
        lwf(x1@), lwf(y1@), lwf(x2@), lwf(y2@), g1.wf(), g2.wf(), c.wf(),
        row_ok(row@, x1.len() as int, y1.len() as int), row_ok(row@, x2.len() as int, y2.len() as int),
    ensures q.wf(), forall|a: Asg| cg(#[trigger] qv(q, a), g1.v() * rsum(row@, x1@, y1@, a) + g2.v() * rsum(row@, x2@, y2@, a) - c.v()),
{
    let mut q = VQExpr::new();
    let ghost p0 = q;
    q.add_alg(row, x1, y1, g1);
    let ghost p1 = q;
    q.add_alg(row, x2, y2, g2);
    let ghost p2 = q;
    q.sub_c(c);
    proof {
        assert forall|a: Asg| cg(#[trigger] qv(q, a), g1.v() * rsum(row@, x1@, y1@, a) + g2.v() * rsum(row@, x2@, y2@, a) - c.v()) by {
            lemma_ch3(qv(q, a), qv(p2, a), qv(p1, a), qv(p0, a), g1.v(), g1.v(), rsum(row@, x1@, y1@, a),
                g2.v(), g2.v(), rsum(row@, x2@, y2@, a), 1, 1, -c.v());
        }
    }
    q
}

/// The spec of `g2_on_curve` (`lemma_g2_on_curve` with `b = b'`).
pub open spec fn g2c_at(r: Seq<VQExpr>, x: Seq<VLin>, y: Seq<VLin>, xx: Seq<VLin>, a: Asg) -> bool {
    let (xv, yv, xxv) = (val2(x, a), val2(y, a), val2(xx, a));
    let e = sub2(sub2(t2(yv, yv), t2(xv, xxv)), twb());
    &&& cg(qv(r[0], a), sub2(t2(xv, xv), xxv).0) && cg(qv(r[1], a), sub2(t2(xv, xv), xxv).1)
    &&& cg(qv(r[2], a), e.0) && cg(qv(r[3], a), e.1)
    &&& hold(r, a) == (eq2(mul2(xv, xv), xxv) && eq2(mul2(yv, yv), add2(mul2(xv, xxv), twb())))
}

proof fn lemma_g2c_at(r: Seq<VQExpr>, mv: Seq<VQExpr>, x: Seq<VLin>, y: Seq<VLin>, xx: Seq<VLin>, a: Asg, m1: int, b: F2)
    requires
        r.len() == 4, mv.len() == 2, r[0] == mv[0], r[1] == mv[1], mul2_at(mv, x, x, xx, a), cg(m1, -1), b == twb(),
        x.len() == 2, y.len() == 2, xx.len() == 2,
        cg(qv(r[2], a), 1 * rsum(fp2_by(0), y, y, a) + m1 * rsum(fp2_by(0), x, xx, a) - b.0),
        cg(qv(r[3], a), 1 * rsum(fp2_by(1), y, y, a) + m1 * rsum(fp2_by(1), x, xx, a) - b.1),
    ensures g2c_at(r, x, y, xx, a),
{
    let (xv, yv, xxv) = (val2(x, a), val2(y, a), val2(xx, a));
    lemma_rsum2(0, y, y, a);
    lemma_rsum2(1, y, y, a);
    lemma_rsum2(0, x, xx, a);
    lemma_rsum2(1, x, xx, a);
    let e = sub2(sub2(t2(yv, yv), t2(xv, xxv)), twb());
    lemma_cg_lin2(qv(r[2], a), 1, 1, c2(t2(yv, yv), 0), m1, -1, c2(t2(xv, xxv), 0), b.0);
    lemma_cg_lin2(qv(r[3], a), 1, 1, c2(t2(yv, yv), 1), m1, -1, c2(t2(xv, xxv), 1), b.1);
    lemma_hold4(r, a, sub2(t2(xv, xv), xxv).0, sub2(t2(xv, xv), xxv).1, e.0, e.1);
    lemma_hold2(mv, a, sub2(t2(xv, xv), xxv).0, sub2(t2(xv, xv), xxv).1);
    lemma_g2_on_curve(xv, yv, xxv, twb());
}

/// `g2_on_curve`: `x x - xx` (from `mul(fp2(), ..)`) and `y y - x xx - b'`.
#[verifier::spinoff_prover]
pub fn g2_on_curve(x: &Vec<VLin>, y: &Vec<VLin>, xx: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures
        r is Some ==> r->0.len() == 4 && rels_wf(r->0@) && is_inv(xi(), inv2(xi()))
            && forall|a: Asg| #[trigger] g2c_at(r->0@, x@, y@, xx@, a),
{
    hide(qv);
    hide(lv);
    hide(g2c_at);
    hide(hold);
    hide(mul2_at);
    hide(rsum);
    hide(cg);
    let m = match mul2_rels(x, x, xx) {
        None => { return None; },
        Some(m) => m,
    };
    if !ext_ok(y, 2) {
        return None;
    }
    let bb = match twist_b() {
        None => { return None; },
        Some(b) => b,
    };
    let t = fp2_table();
    proof { lemma_rows2(0); lemma_rows2(1); }
    let one = fq::one();
    let m1 = mone();
    let c0 = alg_rel(&t[0], y, y, one, x, xx, m1, bb.c0);
    let c1 = alg_rel(&t[1], y, y, one, x, xx, m1, bb.c1);
    let ghost mv = m@;
    let mut r = m;
    r.push(c0);
    r.push(c1);
    proof {
        assert forall|a: Asg| #[trigger] g2c_at(r@, x@, y@, xx@, a) by {
            assert(r@[0] == mv[0] && r@[1] == mv[1] && r@[2] == c0 && r@[3] == c1);
            lemma_g2c_at(r@, mv, x@, y@, xx@, a, m1.v(), fq2v(bb));
        }
        assert(rels_wf(r@)) by {
            assert(mv[0].wf() && mv[1].wf());
        }
    }
    Some(r)
}


// ---------------------------------------------------------------------
// Point arithmetic on E' (DESIGN 3.2, 3.3)
// ---------------------------------------------------------------------

/// `g x_k + h l` with one table row: `add_alg` then `add_lin`.
fn alg_lin_rel(row: &Vec<(usize, usize, i64)>, x: &Vec<VLin>, y: &Vec<VLin>, g: Fq, l: &VLin, h: Fq) -> (q: VQExpr)
    requires lwf(x@), lwf(y@), l.wf(), g.wf(), h.wf(), row_ok(row@, x.len() as int, y.len() as int),
    ensures q.wf(), forall|a: Asg| cg(#[trigger] qv(q, a), g.v() * rsum(row@, x@, y@, a) + h.v() * lv(*l, a)),
{
    let mut q = VQExpr::new();
    let ghost p0 = q;
    q.add_alg(row, x, y, g);
    let ghost p1 = q;
    q.add_lin(l, h);
    proof {
        assert forall|a: Asg| cg(#[trigger] qv(q, a), g.v() * rsum(row@, x@, y@, a) + h.v() * lv(*l, a)) by {
            lemma_ch2(qv(q, a), qv(p1, a), qv(p0, a), g.v(), g.v(), rsum(row@, x@, y@, a), h.v(), h.v(), lv(*l, a));
        }
    }
    q
}

/// `g (x y)_k - c` with one table row: `add_alg` then `q.c -= c`.
fn alg_c_rel(row: &Vec<(usize, usize, i64)>, x: &Vec<VLin>, y: &Vec<VLin>, g: Fq, c: Fq) -> (q: VQExpr)
    requires lwf(x@), lwf(y@), g.wf(), c.wf(), row_ok(row@, x.len() as int, y.len() as int),
    ensures q.wf(), forall|a: Asg| cg(#[trigger] qv(q, a), g.v() * rsum(row@, x@, y@, a) - c.v()),
{
    let mut q = VQExpr::new();
    let ghost p0 = q;
    q.add_alg(row, x, y, g);
    let ghost p1 = q;
    q.sub_c(c);
    proof {
        assert forall|a: Asg| cg(#[trigger] qv(q, a), g.v() * rsum(row@, x@, y@, a) - c.v()) by {
            lemma_ch2(qv(q, a), qv(p1, a), qv(p0, a), g.v(), g.v(), rsum(row@, x@, y@, a), 1, 1, -c.v());
        }
    }
    q
}

/// Two more coordinates of `E'` with value `e` (F_p2).
pub open spec fn cg2at(q0: VQExpr, q1: VQExpr, e: F2, a: Asg) -> bool {
    cg(qv(q0, a), e.0) && cg(qv(q1, a), e.1)
}

/// The spec of `g2_double` (`lemma_g2_double`).
pub open spec fn g2d_at(r: Seq<VQExpr>, x: Seq<VLin>, y: Seq<VLin>, lam: Seq<VLin>, a: Asg) -> bool {
    let (xv, yv, l) = (val2(x, a), val2(y, a), val2(lam, a));
    &&& cg2at(r[0], r[1], sub2(t2(l, sc2(2, yv)), sc2(3, t2(xv, xv))), a)
    &&& hold(r, a) == eq2(mul2(l, add2(yv, yv)), sc2(3, mul2(xv, xv)))
}

proof fn lemma_g2d_at(r: Seq<VQExpr>, x: Seq<VLin>, y: Seq<VLin>, y2: Seq<VLin>, lam: Seq<VLin>, a: Asg, m3: int)
    requires
        r.len() == 2, x.len() == 2, y.len() == 2, y2.len() == 2, lam.len() == 2, cg(m3, -3),
        cg(lv(y2[0], a), 2 * lv(y[0], a)), cg(lv(y2[1], a), 2 * lv(y[1], a)),
        cg(qv(r[0], a), 1 * rsum(fp2_by(0), lam, y2, a) + m3 * rsum(fp2_by(0), x, x, a) - 0),
        cg(qv(r[1], a), 1 * rsum(fp2_by(1), lam, y2, a) + m3 * rsum(fp2_by(1), x, x, a) - 0),
    ensures g2d_at(r, x, y, lam, a),
{
    let (xv, yv, l) = (val2(x, a), val2(y, a), val2(lam, a));
    lemma_rsum2(0, lam, y2, a);
    lemma_rsum2(1, lam, y2, a);
    lemma_rsum2(0, x, x, a);
    lemma_rsum2(1, x, x, a);
    lemma_t2_cg(l, val2(y2, a), sc2(2, yv));
    let (u0, u1) = (c2(t2(l, val2(y2, a)), 0), c2(t2(l, val2(y2, a)), 1));
    lemma_cg_lin2(qv(r[0], a), 1, 1, u0, m3, -3, c2(t2(xv, xv), 0), 0);
    lemma_cg_lin2(qv(r[1], a), 1, 1, u1, m3, -3, c2(t2(xv, xv), 1), 0);
    lemma_cg_add(u0, t2(l, sc2(2, yv)).0, -3 * c2(t2(xv, xv), 0), -3 * c2(t2(xv, xv), 0));
    lemma_cg_add(u1, t2(l, sc2(2, yv)).1, -3 * c2(t2(xv, xv), 1), -3 * c2(t2(xv, xv), 1));
    let e = sub2(t2(l, sc2(2, yv)), sc2(3, t2(xv, xv)));
    lemma_hold2(r, a, e.0, e.1);
    lemma_g2_double(xv, yv, l);
}

/// `g2_double`: `lambda (2 y) - 3 x x`.
#[verifier::spinoff_prover]
pub fn g2_double(x: &Vec<VLin>, y: &Vec<VLin>, lam: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 2 && rels_wf(r->0@) && forall|a: Asg| #[trigger] g2d_at(r->0@, x@, y@, lam@, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    hide(rsum);
    hide(g2d_at);
    if !ext_ok(x, 2) || !ext_ok(y, 2) || !ext_ok(lam, 2) {
        return None;
    }
    let two = small(2);
    let y2 = ext_scale(y, two);
    let t = fp2_table();
    proof { lemma_rows2(0); lemma_rows2(1); }
    let one = fq::one();
    let m3 = fq::neg(&small(3));
    let z = fq::zero();
    let q0 = alg_rel(&t[0], lam, &y2, one, x, x, m3, z);
    let q1 = alg_rel(&t[1], lam, &y2, one, x, x, m3, z);
    let mut r = Vec::new();
    r.push(q0);
    r.push(q1);
    proof {
        lemma_cg_mod(-3);
        assert forall|a: Asg| #[trigger] g2d_at(r@, x@, y@, lam@, a) by {
            assert(r@[0] == q0 && r@[1] == q1);
            assert(cg(lv(y2@[0], a), 2 * lv(y@[0], a)) && cg(lv(y2@[1], a), 2 * lv(y@[1], a)));
            lemma_g2d_at(r@, x@, y@, y2@, lam@, a, m3.v());
        }
        assert(rels_wf(r@)) by { assert(r@[0] == q0 && r@[1] == q1); }
    }
    Some(r)
}

/// The spec of `g2_chord` (`lemma_g2_chord`).
pub open spec fn g2ch_at(r: Seq<VQExpr>, xt: Seq<VLin>, yt: Seq<VLin>, xq: Seq<VLin>, yq: Seq<VLin>, lam: Seq<VLin>, z: Seq<VLin>, a: Asg) -> bool {
    let (dx, dy) = (sub2(val2(xt, a), val2(xq, a)), sub2(val2(yt, a), val2(yq, a)));
    let (l, zv) = (val2(lam, a), val2(z, a));
    let (e, f) = (sub2(t2(l, dx), dy), sub2(t2(zv, dx), (1, 0)));
    &&& cg(qv(r[0], a), e.0) && cg(qv(r[1], a), f.0) && cg(qv(r[2], a), e.1) && cg(qv(r[3], a), f.1)
    &&& hold(r, a) == (eq2(mul2(l, dx), dy) && eq2(mul2(zv, dx), (1, 0)))
    &&& hold(r, a) ==> !z2(dx)
}

/// `q ~ 1 r + m d` with `r = u ~ ue`, `m ~ -1`, `d ~ de` gives `q ~ ue - de`.
proof fn lemma_cg_rd(q: int, r: int, u: int, ue: int, m1: int, d: int, de: int)
    requires cg(q, 1 * r + m1 * d), r == u, cg(u, ue), cg(m1, -1), cg(d, de),
    ensures cg(q, ue - de),
{
    lemma_cg_mul(m1, -1, d, de);
    lemma_cg_add(1 * r, ue, m1 * d, -1 * de);
}

/// `q ~ 1 r - c` with `r = u ~ ue` gives `q ~ ue - c`.
proof fn lemma_cg_rc(q: int, r: int, u: int, ue: int, c: int)
    requires cg(q, 1 * r - c), r == u, cg(u, ue),
    ensures cg(q, ue - c),
{
    lemma_cg_add(1 * r, ue, c, c);
}

proof fn lemma_g2ch_at(r: Seq<VQExpr>, xt: Seq<VLin>, yt: Seq<VLin>, xq: Seq<VLin>, yq: Seq<VLin>, lam: Seq<VLin>, z: Seq<VLin>,
    dxl: Seq<VLin>, dyl: Seq<VLin>, a: Asg, m1: int)
    requires
        r.len() == 4, xt.len() == 2, yt.len() == 2, xq.len() == 2, yq.len() == 2, lam.len() == 2, z.len() == 2,
        dxl.len() == 2, dyl.len() == 2, cg(m1, -1),
        cg(lv(dxl[0], a), lv(xt[0], a) - lv(xq[0], a)), cg(lv(dxl[1], a), lv(xt[1], a) - lv(xq[1], a)),
        cg(lv(dyl[0], a), lv(yt[0], a) - lv(yq[0], a)), cg(lv(dyl[1], a), lv(yt[1], a) - lv(yq[1], a)),
        cg(qv(r[0], a), 1 * rsum(fp2_by(0), lam, dxl, a) + m1 * lv(dyl[0], a)),
        cg(qv(r[2], a), 1 * rsum(fp2_by(1), lam, dxl, a) + m1 * lv(dyl[1], a)),
        cg(qv(r[1], a), 1 * rsum(fp2_by(0), z, dxl, a) - 1),
        cg(qv(r[3], a), 1 * rsum(fp2_by(1), z, dxl, a) - 0),
    ensures g2ch_at(r, xt, yt, xq, yq, lam, z, a),
{
    let (dx, dy) = (sub2(val2(xt, a), val2(xq, a)), sub2(val2(yt, a), val2(yq, a)));
    let (l, zv) = (val2(lam, a), val2(z, a));
    lemma_rsum2(0, lam, dxl, a);
    lemma_rsum2(1, lam, dxl, a);
    lemma_rsum2(0, z, dxl, a);
    lemma_rsum2(1, z, dxl, a);
    lemma_t2_cg(l, val2(dxl, a), dx);
    lemma_t2_cg(zv, val2(dxl, a), dx);
    let (e, f) = (sub2(t2(l, dx), dy), sub2(t2(zv, dx), (1, 0)));
    lemma_cg_rd(qv(r[0], a), rsum(fp2_by(0), lam, dxl, a), c2(t2(l, val2(dxl, a)), 0), t2(l, dx).0, m1, lv(dyl[0], a), dy.0);
    lemma_cg_rd(qv(r[2], a), rsum(fp2_by(1), lam, dxl, a), c2(t2(l, val2(dxl, a)), 1), t2(l, dx).1, m1, lv(dyl[1], a), dy.1);
    lemma_cg_rc(qv(r[1], a), rsum(fp2_by(0), z, dxl, a), c2(t2(zv, val2(dxl, a)), 0), t2(zv, dx).0, 1);
    lemma_cg_rc(qv(r[3], a), rsum(fp2_by(1), z, dxl, a), c2(t2(zv, val2(dxl, a)), 1), t2(zv, dx).1, 0);
    lemma_hold4(r, a, e.0, f.0, e.1, f.1);
    lemma_g2_chord(val2(xt, a), val2(yt, a), val2(xq, a), val2(yq, a), l, zv);
}

/// `g2_chord`: `lambda (x_T - x_Q) - (y_T - y_Q)` and `z (x_T - x_Q) - 1`,
/// in the order `k = 0`, then `k = 1`.
#[verifier::spinoff_prover]
pub fn g2_chord(xt: &Vec<VLin>, yt: &Vec<VLin>, xq: &Vec<VLin>, yq: &Vec<VLin>, lam: &Vec<VLin>, z: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 4 && rels_wf(r->0@) && forall|a: Asg| #[trigger] g2ch_at(r->0@, xt@, yt@, xq@, yq@, lam@, z@, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    hide(rsum);
    hide(g2ch_at);
    if !ext_ok(xt, 2) || !ext_ok(yt, 2) || !ext_ok(xq, 2) || !ext_ok(yq, 2) || !ext_ok(lam, 2) || !ext_ok(z, 2) {
        return None;
    }
    let dx = ext_sub(xt, xq);
    let dy = ext_sub(yt, yq);
    let t = fp2_table();
    proof { lemma_rows2(0); lemma_rows2(1); assert(dy@[0].wf() && dy@[1].wf()); }
    let one = fq::one();
    let m1 = mone();
    let zero = fq::zero();
    let a0 = alg_lin_rel(&t[0], lam, &dx, one, &dy[0], m1);
    let b0 = alg_c_rel(&t[0], z, &dx, one, one);
    let a1 = alg_lin_rel(&t[1], lam, &dx, one, &dy[1], m1);
    let b1 = alg_c_rel(&t[1], z, &dx, one, zero);
    let mut r = Vec::new();
    r.push(a0);
    r.push(b0);
    r.push(a1);
    r.push(b1);
    proof {
        assert forall|a: Asg| #[trigger] g2ch_at(r@, xt@, yt@, xq@, yq@, lam@, z@, a) by {
            assert(r@[0] == a0 && r@[1] == b0 && r@[2] == a1 && r@[3] == b1);
            assert(cg(lv(dx@[0], a), lv(xt@[0], a) - lv(xq@[0], a)) && cg(lv(dx@[1], a), lv(xt@[1], a) - lv(xq@[1], a)));
            assert(cg(lv(dy@[0], a), lv(yt@[0], a) - lv(yq@[0], a)) && cg(lv(dy@[1], a), lv(yt@[1], a) - lv(yq@[1], a)));
            lemma_g2ch_at(r@, xt@, yt@, xq@, yq@, lam@, z@, dx@, dy@, a, m1.v());
        }
        assert(rels_wf(r@)) by { assert(r@[0] == a0 && r@[1] == b0 && r@[2] == a1 && r@[3] == b1); }
    }
    Some(r)
}


/// `x' - lambda^2 + x_T + x_Q` (coordinate `k`): four steps.
fn fin_x_rel(row: &Vec<(usize, usize, i64)>, x2: &VLin, lam: &Vec<VLin>, xt: &VLin, xq: &VLin) -> (q: VQExpr)
    requires x2.wf(), lwf(lam@), xt.wf(), xq.wf(), row_ok(row@, lam.len() as int, lam.len() as int),
    ensures q.wf(), forall|a: Asg| cg(#[trigger] qv(q, a), lv(*x2, a) - rsum(row@, lam@, lam@, a) + lv(*xt, a) + lv(*xq, a)),
{
    let one = fq::one();
    let m1 = mone();
    let mut q = VQExpr::new();
    let ghost p0 = q;
    q.add_lin(x2, one);
    let ghost p1 = q;
    q.add_alg(row, lam, lam, m1);
    let ghost p2 = q;
    q.add_lin(xt, one);
    let ghost p3 = q;
    q.add_lin(xq, one);
    proof {
        assert forall|a: Asg| cg(#[trigger] qv(q, a), lv(*x2, a) - rsum(row@, lam@, lam@, a) + lv(*xt, a) + lv(*xq, a)) by {
            lemma_ch4(qv(q, a), qv(p3, a), qv(p2, a), qv(p1, a), qv(p0, a), 1, 1, lv(*x2, a), m1.v(), -1, rsum(row@, lam@, lam@, a),
                1, 1, lv(*xt, a), 1, 1, lv(*xq, a));
        }
    }
    q
}

/// `y' - lambda dx + y_T` (coordinate `k`): three steps.
fn fin_y_rel(row: &Vec<(usize, usize, i64)>, y2: &VLin, lam: &Vec<VLin>, dx: &Vec<VLin>, yt: &VLin) -> (q: VQExpr)
    requires y2.wf(), lwf(lam@), lwf(dx@), yt.wf(), row_ok(row@, lam.len() as int, dx.len() as int),
    ensures q.wf(), forall|a: Asg| cg(#[trigger] qv(q, a), lv(*y2, a) - rsum(row@, lam@, dx@, a) + lv(*yt, a)),
{
    let one = fq::one();
    let m1 = mone();
    let mut q = VQExpr::new();
    let ghost p0 = q;
    q.add_lin(y2, one);
    let ghost p1 = q;
    q.add_alg(row, lam, dx, m1);
    let ghost p2 = q;
    q.add_lin(yt, one);
    proof {
        assert forall|a: Asg| cg(#[trigger] qv(q, a), lv(*y2, a) - rsum(row@, lam@, dx@, a) + lv(*yt, a)) by {
            lemma_ch3(qv(q, a), qv(p2, a), qv(p1, a), qv(p0, a), 1, 1, lv(*y2, a), m1.v(), -1, rsum(row@, lam@, dx@, a),
                1, 1, lv(*yt, a));
        }
    }
    q
}

/// The spec of `finish_point` (`lemma_finish_point`).
pub open spec fn fin_at(r: Seq<VQExpr>, xt: Seq<VLin>, yt: Seq<VLin>, xq: Seq<VLin>, lam: Seq<VLin>, x2: Seq<VLin>, y2: Seq<VLin>, a: Asg) -> bool {
    let (xtv, ytv, xqv, l, x2v, y2v) = (val2(xt, a), val2(yt, a), val2(xq, a), val2(lam, a), val2(x2, a), val2(y2, a));
    let ex = add2(add2(sub2(x2v, t2(l, l)), xtv), xqv);
    let ey = add2(sub2(y2v, t2(l, sub2(xtv, x2v))), ytv);
    &&& cg2at(r[0], r[1], ex, a) && cg2at(r[2], r[3], ey, a)
    &&& hold(r, a) == (eq2(x2v, sub2(sub2(mul2(l, l), xtv), xqv)) && eq2(y2v, sub2(mul2(l, sub2(xtv, x2v)), ytv)))
}

proof fn lemma_fin_at(r: Seq<VQExpr>, xt: Seq<VLin>, yt: Seq<VLin>, xq: Seq<VLin>, lam: Seq<VLin>, x2: Seq<VLin>, y2: Seq<VLin>,
    dxl: Seq<VLin>, a: Asg)
    requires
        r.len() == 4, xt.len() == 2, yt.len() == 2, xq.len() == 2, lam.len() == 2, x2.len() == 2, y2.len() == 2, dxl.len() == 2,
        cg(lv(dxl[0], a), lv(xt[0], a) - lv(x2[0], a)), cg(lv(dxl[1], a), lv(xt[1], a) - lv(x2[1], a)),
        cg(qv(r[0], a), lv(x2[0], a) - rsum(fp2_by(0), lam, lam, a) + lv(xt[0], a) + lv(xq[0], a)),
        cg(qv(r[1], a), lv(x2[1], a) - rsum(fp2_by(1), lam, lam, a) + lv(xt[1], a) + lv(xq[1], a)),
        cg(qv(r[2], a), lv(y2[0], a) - rsum(fp2_by(0), lam, dxl, a) + lv(yt[0], a)),
        cg(qv(r[3], a), lv(y2[1], a) - rsum(fp2_by(1), lam, dxl, a) + lv(yt[1], a)),
    ensures fin_at(r, xt, yt, xq, lam, x2, y2, a),
{
    let (xtv, ytv, xqv, l, x2v, y2v) = (val2(xt, a), val2(yt, a), val2(xq, a), val2(lam, a), val2(x2, a), val2(y2, a));
    lemma_rsum2(0, lam, lam, a);
    lemma_rsum2(1, lam, lam, a);
    lemma_rsum2(0, lam, dxl, a);
    lemma_rsum2(1, lam, dxl, a);
    let d = sub2(xtv, x2v);
    lemma_t2_cg(l, val2(dxl, a), d);
    let (u0, u1) = (c2(t2(l, val2(dxl, a)), 0), c2(t2(l, val2(dxl, a)), 1));
    lemma_cg_add(y2v.0 + ytv.0, y2v.0 + ytv.0, u0, t2(l, d).0);
    lemma_cg_add(y2v.1 + ytv.1, y2v.1 + ytv.1, u1, t2(l, d).1);
    let ex = add2(add2(sub2(x2v, t2(l, l)), xtv), xqv);
    let ey = add2(sub2(y2v, t2(l, d)), ytv);
    lemma_hold4(r, a, ex.0, ex.1, ey.0, ey.1);
    lemma_finish_point(xtv, ytv, xqv, l, x2v, y2v);
}

/// `finish_point`: `x' - lambda^2 + x_T + x_Q`, then `y' - lambda (x_T - x') + y_T`.
#[verifier::spinoff_prover]
pub fn finish_point(xt: &Vec<VLin>, yt: &Vec<VLin>, xq: &Vec<VLin>, lam: &Vec<VLin>, x2: &Vec<VLin>, y2: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 4 && rels_wf(r->0@) && forall|a: Asg| #[trigger] fin_at(r->0@, xt@, yt@, xq@, lam@, x2@, y2@, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    hide(rsum);
    hide(fin_at);
    if !ext_ok(xt, 2) || !ext_ok(yt, 2) || !ext_ok(xq, 2) || !ext_ok(lam, 2) || !ext_ok(x2, 2) || !ext_ok(y2, 2) {
        return None;
    }
    let t = fp2_table();
    proof {
        lemma_rows2(0);
        lemma_rows2(1);
        assert(x2@[0].wf() && x2@[1].wf() && y2@[0].wf() && y2@[1].wf() && xt@[0].wf() && xt@[1].wf());
        assert(yt@[0].wf() && yt@[1].wf() && xq@[0].wf() && xq@[1].wf());
    }
    let a0 = fin_x_rel(&t[0], &x2[0], lam, &xt[0], &xq[0]);
    let a1 = fin_x_rel(&t[1], &x2[1], lam, &xt[1], &xq[1]);
    let dx = ext_sub(xt, x2);
    let b0 = fin_y_rel(&t[0], &y2[0], lam, &dx, &yt[0]);
    let b1 = fin_y_rel(&t[1], &y2[1], lam, &dx, &yt[1]);
    let mut r = Vec::new();
    r.push(a0);
    r.push(a1);
    r.push(b0);
    r.push(b1);
    proof {
        assert forall|a: Asg| #[trigger] fin_at(r@, xt@, yt@, xq@, lam@, x2@, y2@, a) by {
            assert(r@[0] == a0 && r@[1] == a1 && r@[2] == b0 && r@[3] == b1);
            assert(cg(lv(dx@[0], a), lv(xt@[0], a) - lv(x2@[0], a)) && cg(lv(dx@[1], a), lv(xt@[1], a) - lv(x2@[1], a)));
            lemma_fin_at(r@, xt@, yt@, xq@, lam@, x2@, y2@, dx@, a);
        }
        assert(rels_wf(r@)) by { assert(r@[0] == a0 && r@[1] == a1 && r@[2] == b0 && r@[3] == b1); }
    }
    Some(r)
}

// ---------------------------------------------------------------------
// Line coefficients and F_p division (DESIGN 3.3)
// ---------------------------------------------------------------------

/// `[x, 0]`: an `F_p` value embedded in `F_p2`.
fn emb2(x: &VLin) -> (r: Vec<VLin>)
    requires x.wf(),
    ensures r.len() == 2, lwf(r@), forall|a: Asg| #[trigger] val2(r@, a) == (lv(*x, a), 0int),
{
    let mut r = Vec::new();
    r.push(copy_lin(x));
    r.push(VLin::zero());
    proof {
        assert forall|a: Asg| #[trigger] val2(r@, a) == (lv(*x, a), 0int) by {
            assert(lv(r@[0], a) == lv(*x, a));
        }
    }
    r
}

/// The spec of the `mu'` part of `line_coeffs_scaled`.
pub open spec fn lcs_at(r: Seq<VQExpr>, lam: Seq<VLin>, xt: Seq<VLin>, yt: Seq<VLin>, ya: VLin, mu: Seq<VLin>, a: Asg) -> bool {
    let (l, xtv, ytv, y, m) = (val2(lam, a), val2(xt, a), val2(yt, a), lv(ya, a), val2(mu, a));
    &&& cg2at(r[0], r[1], add2(sub2(t2((y, 0), m), t2(l, xtv)), ytv), a)
    &&& hold(r, a) == eq2(mul2((y, 0), m), sub2(mul2(l, xtv), ytv))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_lcs_at(r: Seq<VQExpr>, lam: Seq<VLin>, xt: Seq<VLin>, yt: Seq<VLin>, ya: VLin, ya2: Seq<VLin>, mu: Seq<VLin>, a: Asg, m1: int)
    requires
        r.len() == 2, lam.len() == 2, xt.len() == 2, yt.len() == 2, ya2.len() == 2, mu.len() == 2, cg(m1, -1),
        val2(ya2, a) == (lv(ya, a), 0int),
        cg(qv(r[0], a), 1 * rsum(fp2_by(0), ya2, mu, a) + m1 * rsum(fp2_by(0), lam, xt, a) - 0 + 1 * lv(yt[0], a)),
        cg(qv(r[1], a), 1 * rsum(fp2_by(1), ya2, mu, a) + m1 * rsum(fp2_by(1), lam, xt, a) - 0 + 1 * lv(yt[1], a)),
    ensures lcs_at(r, lam, xt, yt, ya, mu, a),
{
    let (l, xtv, ytv, y, m) = (val2(lam, a), val2(xt, a), val2(yt, a), lv(ya, a), val2(mu, a));
    lemma_rsum2(0, ya2, mu, a);
    lemma_rsum2(1, ya2, mu, a);
    lemma_rsum2(0, lam, xt, a);
    lemma_rsum2(1, lam, xt, a);
    let (s0, s1) = (rsum(fp2_by(0), lam, xt, a), rsum(fp2_by(1), lam, xt, a));
    lemma_cg_mul(m1, -1, s0, s0);
    lemma_cg_mul(m1, -1, s1, s1);
    let (w0, w1) = (rsum(fp2_by(0), ya2, mu, a), rsum(fp2_by(1), ya2, mu, a));
    lemma_cg_add(1 * w0 + 1 * lv(yt[0], a) - 0, 1 * w0 + 1 * lv(yt[0], a) - 0, m1 * s0, -1 * s0);
    lemma_cg_add(1 * w1 + 1 * lv(yt[1], a) - 0, 1 * w1 + 1 * lv(yt[1], a) - 0, m1 * s1, -1 * s1);
    let e = add2(sub2(t2((y, 0), m), t2(l, xtv)), ytv);
    lemma_hold2(r, a, e.0, e.1);
    lemma_t2((y, 0), m);
    lemma_t2(l, xtv);
}

/// The `mu'` relations of `line_coeffs_scaled`: `y_A mu' - lambda x_T + y_T`.
#[verifier::spinoff_prover]
pub fn line_coeffs_mu(lam: &Vec<VLin>, xt: &Vec<VLin>, yt: &Vec<VLin>, ya: &VLin, mu: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 2 && rels_wf(r->0@) && forall|a: Asg| #[trigger] lcs_at(r->0@, lam@, xt@, yt@, *ya, mu@, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    hide(rsum);
    hide(lcs_at);
    if !ext_ok(lam, 2) || !ext_ok(xt, 2) || !ext_ok(yt, 2) || !lin_ok(ya) || !ext_ok(mu, 2) {
        return None;
    }
    let ya2 = emb2(ya);
    let t = fp2_table();
    proof { lemma_rows2(0); lemma_rows2(1); assert(yt@[0].wf() && yt@[1].wf()); }
    let one = fq::one();
    let m1 = mone();
    let zero = fq::zero();
    let mut q0 = alg_rel(&t[0], &ya2, mu, one, lam, xt, m1, zero);
    let ghost p0 = q0;
    q0.add_lin(&yt[0], one);
    let mut q1 = alg_rel(&t[1], &ya2, mu, one, lam, xt, m1, zero);
    let ghost p1 = q1;
    q1.add_lin(&yt[1], one);
    let mut r = Vec::new();
    r.push(q0);
    r.push(q1);
    proof {
        assert forall|a: Asg| #[trigger] lcs_at(r@, lam@, xt@, yt@, *ya, mu@, a) by {
            assert(r@[0] == q0 && r@[1] == q1);
            lemma_cg_step(qv(q0, a), qv(p0, a), 1 * rsum(fp2_by(0), ya2@, mu@, a) + m1.v() * rsum(fp2_by(0), lam@, xt@, a) - 0, 1, 1, lv(yt@[0], a));
            lemma_cg_step(qv(q1, a), qv(p1, a), 1 * rsum(fp2_by(1), ya2@, mu@, a) + m1.v() * rsum(fp2_by(1), lam@, xt@, a) - 0, 1, 1, lv(yt@[1], a));
            lemma_lcs_at(r@, lam@, xt@, yt@, *ya, ya2@, mu@, a, m1.v());
        }
        assert(rels_wf(r@)) by { assert(r@[0] == q0 && r@[1] == q1); }
    }
    Some(r)
}

/// The spec of the `nu'` part of `line_coeffs_scaled`.
pub open spec fn lcn_at(r: Seq<VQExpr>, av: VLin, lam: Seq<VLin>, nu: Seq<VLin>, a: Asg) -> bool {
    let (x, l, n) = (lv(av, a), val2(lam, a), val2(nu, a));
    &&& cg2at(r[0], r[1], sub2(t2((x, 0), l), n), a)
    &&& hold(r, a) == eq2(mul2((x, 0), l), n)
}

/// The `nu'` relations of `line_coeffs_scaled`: `enforce_mul(fp2(), [a, 0], lambda, nu')`.
pub fn line_coeffs_nu(av: &VLin, lam: &Vec<VLin>, nu: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 2 && rels_wf(r->0@) && forall|a: Asg| #[trigger] lcn_at(r->0@, *av, lam@, nu@, a),
{
    if !lin_ok(av) {
        return None;
    }
    let a2 = emb2(av);
    let r = mul2_rels(&a2, lam, nu);
    proof {
        if r is Some {
            assert forall|a: Asg| #[trigger] lcn_at(r->0@, *av, lam@, nu@, a) by {
                assert(mul2_at(r->0@, a2@, lam@, nu@, a));
            }
        }
    }
    r
}

/// `line_coeffs_scaled` as a whole: both parts hold exactly when the
/// hypotheses of the scaled line hold (`lemma_line_coeffs_scaled`).
pub proof fn lemma_line_coeffs(r1: Seq<VQExpr>, r2: Seq<VQExpr>, lam: Seq<VLin>, xt: Seq<VLin>, yt: Seq<VLin>, ya: VLin, av: VLin,
    mu: Seq<VLin>, nu: Seq<VLin>, a: Asg)
    requires lcs_at(r1, lam, xt, yt, ya, mu, a), lcn_at(r2, av, lam, nu, a),
    ensures
        (hold(r1, a) && hold(r2, a)) == (eq2(mul2((lv(ya, a), 0), val2(mu, a)), sub2(mul2(val2(lam, a), val2(xt, a)), val2(yt, a)))
            && eq2(mul2((lv(av, a), 0), val2(lam, a)), val2(nu, a))),
{
}

/// The spec of `fp_div` (`lemma_fp_div`).
pub open spec fn fpd_at(r: Seq<VQExpr>, x: VLin, y: VLin, z: VLin, a: Asg) -> bool {
    let (xv, yv, zv) = (lv(x, a), lv(y, a), lv(z, a));
    &&& cg(qv(r[0], a), yv * zv - xv)
    &&& hold(r, a) == dp(yv * zv - xv)
    &&& hold(r, a) && xv % P() == 1 ==> !dp(yv)
}

/// `fp_div`: the relation `y z - x` of `z = x / y`.
#[verifier::spinoff_prover]
pub fn fp_div(x: &VLin, y: &VLin, z: &VLin) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 1 && rels_wf(r->0@) && forall|a: Asg| #[trigger] fpd_at(r->0@, *x, *y, *z, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    if !lin_ok(x) || !lin_ok(y) || !lin_ok(z) {
        return None;
    }
    let one = fq::one();
    let m1 = mone();
    let mut q = VQExpr::new();
    let ghost p0 = q;
    q.add_prod(y, z, one);
    let ghost p1 = q;
    q.add_lin(x, m1);
    let mut r = Vec::new();
    r.push(q);
    proof {
        assert forall|a: Asg| #[trigger] fpd_at(r@, *x, *y, *z, a) by {
            assert(r@[0] == q);
            let (xv, yv, zv) = (lv(*x, a), lv(*y, a), lv(*z, a));
            lemma_ch2(qv(q, a), qv(p1, a), qv(p0, a), 1, 1, yv * zv, m1.v(), -1, xv);
            lemma_hold1(r@, a, yv * zv - xv);
            lemma_fp_div(xv, yv, zv);
        }
        assert(rels_wf(r@)) by { assert(r@[0] == q); }
    }
    Some(r)
}


// ---------------------------------------------------------------------
// Class gadgets over F_p6 (DESIGN 3.1, 3.3)
// ---------------------------------------------------------------------

/// The number of distinct atoms of `x` (`n_atoms` of the old code). It
/// only chooses the order of a product, so it needs no spec.
pub fn n_atoms(x: &Vec<VLin>) -> (n: usize) {
    let mut seen: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < x.len()
        invariant i <= x.len(),
        decreases x.len() - i,
    {
        let ts = &x[i].terms;
        let mut j: usize = 0;
        while j < ts.len()
            invariant j <= ts.len(),
            decreases ts.len() - j,
        {
            let k = key(ts[j].0);
            let mut found = false;
            let mut t: usize = 0;
            while t < seen.len()
                invariant t <= seen.len(),
                decreases seen.len() - t,
            {
                if seen[t] == k {
                    found = true;
                }
                t = t + 1;
            }
            if !found {
                seen.push(k);
            }
            j = j + 1;
        }
        i = i + 1;
    }
    seen.len()
}

/// `v` and `1` of `F_p6`, coordinate `k`.
proof fn lemma_v6_one6(k: int)
    requires 0 <= k < 6,
    ensures c6(v6(), k) == (if k == 2 { 1int } else { 0 }), c6(one6(), k) == (if k == 0 { 1int } else { 0 }),
{
}

/// The value of six relations, one per coordinate of `e`.
pub open spec fn cg6at(r: Seq<VQExpr>, e: F6, a: Asg) -> bool {
    r.len() == 6 && forall|k: int| 0 <= k < 6 ==> cg(#[trigger] qv(r[k], a), c6(e, k))
}

/// `q ~ 1 r1 + m r2 - c` with `r1 = u1 ~ e1`, `r2 = e2`, `m ~ -1` gives `q ~ e1 - e2 - c`.
proof fn lemma_cg_rrc(q: int, r1: int, u1: int, e1: int, m1: int, r2: int, e2: int, c: int)
    requires cg(q, 1 * r1 + m1 * r2 - c), r1 == u1, cg(u1, e1), cg(m1, -1), r2 == e2,
    ensures cg(q, e1 - e2 - c),
{
    lemma_cg_mul(m1, -1, r2, e2);
    lemma_cg_add(1 * r1, e1, m1 * r2, -1 * e2);
    lemma_cg_add(1 * r1 + m1 * r2, e1 + -1 * e2, c, c);
}

/// The spec of `cls_enforce_mul` (`lemma_cls_enforce_mul`).
pub open spec fn cem_e(t1: Seq<VLin>, t2: Seq<VLin>, t3: Seq<VLin>, a: Asg) -> F6 {
    let (x, y, z) = (val6(t1, a), val6(t2, a), val6(t3, a));
    sub6(sub6(t6(z, add6(x, y)), t6(x, y)), v6())
}

pub open spec fn cem_at(r: Seq<VQExpr>, t1: Seq<VLin>, t2: Seq<VLin>, t3: Seq<VLin>, a: Asg) -> bool {
    let (x, y, z) = (val6(t1, a), val6(t2, a), val6(t3, a));
    &&& cg6at(r, cem_e(t1, t2, t3, a), a)
    &&& hold(r, a) == eq6(mul6(z, add6(x, y)), add6(mul6(x, y), v6()))
}

/// Relation `k` of `cls_enforce_mul`, with the product in either order.
proof fn lemma_cem_k(q: VQExpr, k: int, t1: Seq<VLin>, t2: Seq<VLin>, t3: Seq<VLin>, s: Seq<VLin>, swap: bool, m1: int, vk: int, a: Asg)
    requires
        0 <= k < 6, t1.len() == 6, t2.len() == 6, t3.len() == 6, s.len() == 6, cg(m1, -1), vk == c6(v6(), k),
        cg6v(val6(s, a), add6(val6(t1, a), val6(t2, a))),
        swap ==> cg(qv(q, a), 1 * rsum(fp6_by(k), t3, s, a) + m1 * rsum(fp6_by(k), t2, t1, a) - vk),
        !swap ==> cg(qv(q, a), 1 * rsum(fp6_by(k), t3, s, a) + m1 * rsum(fp6_by(k), t1, t2, a) - vk),
    ensures cg(qv(q, a), c6(cem_e(t1, t2, t3, a), k)),
{
    let (x, y, z) = (val6(t1, a), val6(t2, a), val6(t3, a));
    lemma_rsum6(k, t3, s, a);
    lemma_rsum6(k, t1, t2, a);
    lemma_rsum6(k, t2, t1, a);
    lemma_t6_cg(z, val6(s, a), add6(x, y));
    lemma_t6(x, y);
    lemma_t6(y, x);
    lemma_fp6_comm(x, y);
    let u1 = c6(t6(z, val6(s, a)), k);
    if swap {
        lemma_cg_rrc(qv(q, a), rsum(fp6_by(k), t3, s, a), u1, c6(t6(z, add6(x, y)), k), m1, rsum(fp6_by(k), t2, t1, a), c6(t6(x, y), k), vk);
    } else {
        lemma_cg_rrc(qv(q, a), rsum(fp6_by(k), t3, s, a), u1, c6(t6(z, add6(x, y)), k), m1, rsum(fp6_by(k), t1, t2, a), c6(t6(x, y), k), vk);
    }
}

/// `cls_enforce_mul`: `t3 (t1 + t2) - t1 t2 - v`. The product `t1 t2` has
/// the factor with fewer atoms on the left.
#[verifier::spinoff_prover]
pub fn cls_enforce_mul(t1: &Vec<VLin>, t2: &Vec<VLin>, t3: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 6 && rels_wf(r->0@) && forall|a: Asg| #[trigger] cem_at(r->0@, t1@, t2@, t3@, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    hide(rsum);
    hide(cem_at);
    hide(cem_e);
    if !ext_ok(t1, 6) || !ext_ok(t2, 6) || !ext_ok(t3, 6) {
        return None;
    }
    let s = ext_add(t1, t2);
    let swap = !(n_atoms(t1) <= n_atoms(t2));
    let t = fp6_table();
    let one = fq::one();
    let m1 = mone();
    let zero = fq::zero();
    let mut r: Vec<VQExpr> = Vec::new();
    let mut k: usize = 0;
    while k < 6
        invariant
            k <= 6, r.len() == k, rels_wf(r@), lwf(t1@), lwf(t2@), lwf(t3@), lwf(s@), t1.len() == 6, t2.len() == 6, t3.len() == 6, s.len() == 6,
            t.len() == 6, forall|j: int| 0 <= j < 6 ==> (#[trigger] t[j])@ == fp6_by(j),
            one.wf(), one.v() == 1, m1.wf(), cg(m1.v(), -1), zero.wf(), zero.v() == 0,
            forall|a: Asg, j: int| 0 <= j < 6 ==> cg(#[trigger] lv(s@[j], a), lv(t1@[j], a) + lv(t2@[j], a)),
            forall|a: Asg, j: int| 0 <= j < k ==> cg(#[trigger] qv(r@[j], a), c6(cem_e(t1@, t2@, t3@, a), j)),
        decreases 6 - k,
    {
        proof { lemma_rows6(k as int); assert(t[k as int]@ == fp6_by(k as int)); }
        let vk = if k == 2 { one } else { zero };
        let q = if swap { alg_rel(&t[k], t3, &s, one, t2, t1, m1, vk) } else { alg_rel(&t[k], t3, &s, one, t1, t2, m1, vk) };
        let ghost r0 = r@;
        r.push(q);
        proof {
            lemma_v6_one6(k as int);
            assert forall|a: Asg, j: int| 0 <= j < k + 1 implies cg(#[trigger] qv(r@[j], a), c6(cem_e(t1@, t2@, t3@, a), j)) by {
                if j < k {
                    assert(r@[j] == r0[j]);
                } else {
                    assert(cg6v(val6(s@, a), add6(val6(t1@, a), val6(t2@, a)))) by {
                        assert(cg(lv(s@[0], a), lv(t1@[0], a) + lv(t2@[0], a)) && cg(lv(s@[1], a), lv(t1@[1], a) + lv(t2@[1], a)));
                        assert(cg(lv(s@[2], a), lv(t1@[2], a) + lv(t2@[2], a)) && cg(lv(s@[3], a), lv(t1@[3], a) + lv(t2@[3], a)));
                        assert(cg(lv(s@[4], a), lv(t1@[4], a) + lv(t2@[4], a)) && cg(lv(s@[5], a), lv(t1@[5], a) + lv(t2@[5], a)));
                    }
                    lemma_cem_k(q, j, t1@, t2@, t3@, s@, swap, m1.v(), vk.v(), a);
                }
            }
            assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).wf() by {
                if j < k { assert(r@[j] == r0[j]); }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|a: Asg| #[trigger] cem_at(r@, t1@, t2@, t3@, a) by {
            reveal(cem_at);
            let (x, y, z) = (val6(t1@, a), val6(t2@, a), val6(t3@, a));
            lemma_hold6(r@, a, cem_e(t1@, t2@, t3@, a));
            reveal(cem_e);
            lemma_cls_enforce_mul(x, y, z, false);
        }
    }
    Some(r)
}

/// The spec of `cls_sq` (`lemma_cls_sq_rel`).
pub open spec fn csq_e(t: Seq<VLin>, t2: Seq<VLin>, a: Asg) -> F6 {
    let (x, y) = (val6(t, a), val6(t2, a));
    sub6(sub6(t6(y, add6(x, x)), t6(x, x)), v6())
}

pub open spec fn csq_at(r: Seq<VQExpr>, t: Seq<VLin>, t2: Seq<VLin>, a: Asg) -> bool {
    let (x, y) = (val6(t, a), val6(t2, a));
    &&& cg6at(r, csq_e(t, t2, a), a)
    &&& hold(r, a) == eq6(mul6(y, add6(x, x)), add6(mul6(x, x), v6()))
}

proof fn lemma_csq_k(q: VQExpr, k: int, t: Seq<VLin>, t2: Seq<VLin>, tt: Seq<VLin>, m1: int, vk: int, a: Asg)
    requires
        0 <= k < 6, t.len() == 6, t2.len() == 6, tt.len() == 6, cg(m1, -1), vk == c6(v6(), k),
        cg6v(val6(tt, a), add6(val6(t, a), val6(t, a))),
        cg(qv(q, a), 1 * rsum(fp6_by(k), t2, tt, a) + m1 * rsum(fp6_by(k), t, t, a) - vk),
    ensures cg(qv(q, a), c6(csq_e(t, t2, a), k)),
{
    let (x, y) = (val6(t, a), val6(t2, a));
    lemma_rsum6(k, t2, tt, a);
    lemma_rsum6(k, t, t, a);
    lemma_t6_cg(y, val6(tt, a), add6(x, x));
    lemma_cg_rrc(qv(q, a), rsum(fp6_by(k), t2, tt, a), c6(t6(y, val6(tt, a)), k), c6(t6(y, add6(x, x)), k), m1,
        rsum(fp6_by(k), t, t, a), c6(t6(x, x), k), vk);
}

/// `cls_sq`: `t' (2 t) - t t - v`.
#[verifier::spinoff_prover]
pub fn cls_sq(t: &Vec<VLin>, t2: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 6 && rels_wf(r->0@) && forall|a: Asg| #[trigger] csq_at(r->0@, t@, t2@, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    hide(rsum);
    hide(csq_at);
    hide(csq_e);
    if !ext_ok(t, 6) || !ext_ok(t2, 6) {
        return None;
    }
    let tt = ext_scale(t, small(2));
    let tb = fp6_table();
    let one = fq::one();
    let m1 = mone();
    let zero = fq::zero();
    let mut r: Vec<VQExpr> = Vec::new();
    let mut k: usize = 0;
    while k < 6
        invariant
            k <= 6, r.len() == k, rels_wf(r@), lwf(t@), lwf(t2@), lwf(tt@), t.len() == 6, t2.len() == 6, tt.len() == 6,
            tb.len() == 6, forall|j: int| 0 <= j < 6 ==> (#[trigger] tb[j])@ == fp6_by(j),
            one.wf(), one.v() == 1, m1.wf(), cg(m1.v(), -1), zero.wf(), zero.v() == 0,
            forall|a: Asg, j: int| 0 <= j < 6 ==> cg(#[trigger] lv(tt@[j], a), 2 * lv(t@[j], a)),
            forall|a: Asg, j: int| 0 <= j < k ==> cg(#[trigger] qv(r@[j], a), c6(csq_e(t@, t2@, a), j)),
        decreases 6 - k,
    {
        proof { lemma_rows6(k as int); assert(tb[k as int]@ == fp6_by(k as int)); }
        let vk = if k == 2 { one } else { zero };
        let q = alg_rel(&tb[k], t2, &tt, one, t, t, m1, vk);
        let ghost r0 = r@;
        r.push(q);
        proof {
            lemma_v6_one6(k as int);
            assert forall|a: Asg, j: int| 0 <= j < k + 1 implies cg(#[trigger] qv(r@[j], a), c6(csq_e(t@, t2@, a), j)) by {
                if j < k {
                    assert(r@[j] == r0[j]);
                } else {
                    assert(cg6v(val6(tt@, a), add6(val6(t@, a), val6(t@, a)))) by {
                        assert(cg(lv(tt@[0], a), 2 * lv(t@[0], a)) && cg(lv(tt@[1], a), 2 * lv(t@[1], a)));
                        assert(cg(lv(tt@[2], a), 2 * lv(t@[2], a)) && cg(lv(tt@[3], a), 2 * lv(t@[3], a)));
                        assert(cg(lv(tt@[4], a), 2 * lv(t@[4], a)) && cg(lv(tt@[5], a), 2 * lv(t@[5], a)));
                    }
                    lemma_csq_k(q, j, t@, t2@, tt@, m1.v(), vk.v(), a);
                }
            }
            assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).wf() by {
                if j < k { assert(r@[j] == r0[j]); }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|a: Asg| #[trigger] csq_at(r@, t@, t2@, a) by {
            reveal(csq_at);
            lemma_hold6(r@, a, csq_e(t@, t2@, a));
            reveal(csq_e);
            lemma_cls_sq_rel(val6(t@, a), val6(t2@, a));
        }
    }
    Some(r)
}

/// The spec of `cls_line_pair` (`lemma_cls_line_pair` with `ba v` exact).
pub open spec fn clp_e(ba: Seq<VLin>, bc: Seq<VLin>, sg: Seq<VLin>, a: Asg) -> F6 {
    let (x, y, s) = (val6(ba, a), val6(bc, a), val6(sg, a));
    sub6(sub6(t6(s, add6(x, y)), t6(y, mul6(x, v6()))), one6())
}

pub open spec fn clp_at(r: Seq<VQExpr>, ba: Seq<VLin>, bc: Seq<VLin>, sg: Seq<VLin>, a: Asg) -> bool {
    let (x, y, s) = (val6(ba, a), val6(bc, a), val6(sg, a));
    &&& cg6at(r, clp_e(ba, bc, sg, a), a)
    &&& hold(r, a) == eq6(mul6(s, add6(x, y)), add6(one6(), mul6(y, mul6(x, v6()))))
}

proof fn lemma_cg6v_c6(u: F6, w: F6, k: int)
    requires cg6v(u, w), 0 <= k < 6,
    ensures cg(c6(u, k), c6(w, k)),
{
}

proof fn lemma_t6_swap(y: F6, m: F6)
    ensures t6(m, y) == t6(y, m),
{
    lemma_t6(y, m);
    lemma_t6(m, y);
    lemma_fp6_comm(y, m);
}

/// The product `bc (ba v)` of `cls_line_pair` in either order.
proof fn lemma_clp_r2(k: int, bc: Seq<VLin>, bav: Seq<VLin>, m: F6, swap: bool, a: Asg)
    requires 0 <= k < 6, bc.len() == 6, bav.len() == 6, cg6v(val6(bav, a), m),
    ensures
        swap ==> cg(rsum(fp6_by(k), bav, bc, a), c6(t6(val6(bc, a), m), k)),
        !swap ==> cg(rsum(fp6_by(k), bc, bav, a), c6(t6(val6(bc, a), m), k)),
{
    let (y, b) = (val6(bc, a), val6(bav, a));
    lemma_rsum6(k, bav, bc, a);
    lemma_rsum6(k, bc, bav, a);
    lemma_t6_cg(y, b, m);
    lemma_t6_swap(y, m);
    lemma_cg6v_c6(t6(y, b), t6(y, m), k);
    lemma_cg6v_c6(t6(b, y), t6(m, y), k);
}

proof fn lemma_clp_k(q: VQExpr, k: int, ba: Seq<VLin>, bc: Seq<VLin>, sg: Seq<VLin>, s: Seq<VLin>, bav: Seq<VLin>, swap: bool, m1: int, ck: int, a: Asg)
    requires
        0 <= k < 6, ba.len() == 6, bc.len() == 6, sg.len() == 6, s.len() == 6, bav.len() == 6, cg(m1, -1), ck == c6(one6(), k),
        cg6v(val6(s, a), add6(val6(ba, a), val6(bc, a))), cg6v(val6(bav, a), mul6(val6(ba, a), v6())),
        swap ==> cg(qv(q, a), 1 * rsum(fp6_by(k), sg, s, a) + m1 * rsum(fp6_by(k), bav, bc, a) - ck),
        !swap ==> cg(qv(q, a), 1 * rsum(fp6_by(k), sg, s, a) + m1 * rsum(fp6_by(k), bc, bav, a) - ck),
    ensures cg(qv(q, a), c6(clp_e(ba, bc, sg, a), k)),
{
    hide(mul6);
    hide(t6);
    let (x, y, sv) = (val6(ba, a), val6(bc, a), val6(sg, a));
    let m = mul6(x, v6());
    lemma_rsum6(k, sg, s, a);
    lemma_t6_cg(sv, val6(s, a), add6(x, y));
    lemma_cg6v_c6(t6(sv, val6(s, a)), t6(sv, add6(x, y)), k);
    lemma_clp_r2(k, bc, bav, m, swap, a);
    let r1 = rsum(fp6_by(k), sg, s, a);
    let e1 = c6(t6(sv, add6(x, y)), k);
    let e2 = c6(t6(y, m), k);
    let r2 = if swap { rsum(fp6_by(k), bav, bc, a) } else { rsum(fp6_by(k), bc, bav, a) };
    assert(cg(qv(q, a), 1 * r1 + m1 * r2 - ck));
    lemma_cg_mul(m1, -1, r2, e2);
    lemma_cg_add(1 * r1, e1, m1 * r2, -1 * e2);
    lemma_cg_add(1 * r1 + m1 * r2, e1 + -1 * e2, ck, ck);
}

/// `ba v` from the `v`-matrix: coordinate-wise congruent to `mul6(ba, v)`.
proof fn lemma_bav(m: Seq<Vec<(usize, Fq)>>, ba: Seq<VLin>, bav: Seq<VLin>, a: Asg)
    requires
        vmul_ok(m), ba.len() == 6, bav.len() == 6,
        forall|k: int| 0 <= k < 6 ==> cg(#[trigger] lv(bav[k], a), mapk(m, 6, ba, a, k)),
    ensures cg6v(val6(bav, a), mul6(val6(ba, a), v6())),
{
    let e = mul6(val6(ba, a), v6());
    lemma_vmul_map(m, ba, a, 0);
    lemma_vmul_map(m, ba, a, 1);
    lemma_vmul_map(m, ba, a, 2);
    lemma_vmul_map(m, ba, a, 3);
    lemma_vmul_map(m, ba, a, 4);
    lemma_vmul_map(m, ba, a, 5);
    assert(cg(lv(bav[0], a), mapk(m, 6, ba, a, 0)) && cg(lv(bav[1], a), mapk(m, 6, ba, a, 1)));
    assert(cg(lv(bav[2], a), mapk(m, 6, ba, a, 2)) && cg(lv(bav[3], a), mapk(m, 6, ba, a, 3)));
    assert(cg(lv(bav[4], a), mapk(m, 6, ba, a, 4)) && cg(lv(bav[5], a), mapk(m, 6, ba, a, 5)));
}

/// `cls_line_pair`: `sigma (ba + bc) - bc (ba v) - 1`, with `ba v` from
/// the `v`-matrix and the product in the order of `add_mul6`.
#[verifier::spinoff_prover]
pub fn cls_line_pair(ba: &Vec<VLin>, bc: &Vec<VLin>, sg: &Vec<VLin>) -> (r: Option<Vec<VQExpr>>)
    ensures r is Some ==> r->0.len() == 6 && rels_wf(r->0@) && forall|a: Asg| #[trigger] clp_at(r->0@, ba@, bc@, sg@, a),
{
    hide(qv);
    hide(lv);
    hide(hold);
    hide(rsum);
    hide(clp_at);
    hide(clp_e);
    hide(mapk);
    if !ext_ok(ba, 6) || !ext_ok(bc, 6) || !ext_ok(sg, 6) {
        return None;
    }
    let s = ext_add(ba, bc);
    let vm = vmul_map();
    let bav = apply_map(&vm, ba);
    let swap = !(n_atoms(bc) <= n_atoms(&bav));
    let tb = fp6_table();
    let one = fq::one();
    let m1 = mone();
    let zero = fq::zero();
    proof {
        assert forall|a: Asg| #[trigger] cg6v(val6(bav@, a), mul6(val6(ba@, a), v6())) by {
            assert forall|k: int| 0 <= k < 6 implies cg(#[trigger] lv(bav@[k], a), mapk(vm@, 6, ba@, a, k)) by {}
            lemma_bav(vm@, ba@, bav@, a);
        }
    }
    let mut r: Vec<VQExpr> = Vec::new();
    let mut k: usize = 0;
    while k < 6
        invariant
            k <= 6, r.len() == k, rels_wf(r@), lwf(ba@), lwf(bc@), lwf(sg@), lwf(s@), lwf(bav@),
            ba.len() == 6, bc.len() == 6, sg.len() == 6, s.len() == 6, bav.len() == 6,
            tb.len() == 6, forall|j: int| 0 <= j < 6 ==> (#[trigger] tb[j])@ == fp6_by(j),
            one.wf(), one.v() == 1, m1.wf(), cg(m1.v(), -1), zero.wf(), zero.v() == 0,
            forall|a: Asg, j: int| 0 <= j < 6 ==> cg(#[trigger] lv(s@[j], a), lv(ba@[j], a) + lv(bc@[j], a)),
            forall|a: Asg| #[trigger] cg6v(val6(bav@, a), mul6(val6(ba@, a), v6())),
            forall|a: Asg, j: int| 0 <= j < k ==> cg(#[trigger] qv(r@[j], a), c6(clp_e(ba@, bc@, sg@, a), j)),
        decreases 6 - k,
    {
        proof { lemma_rows6(k as int); assert(tb[k as int]@ == fp6_by(k as int)); }
        let ck = if k == 0 { one } else { zero };
        let q = if swap { alg_rel(&tb[k], sg, &s, one, &bav, bc, m1, ck) } else { alg_rel(&tb[k], sg, &s, one, bc, &bav, m1, ck) };
        let ghost r0 = r@;
        r.push(q);
        proof {
            lemma_v6_one6(k as int);
            assert forall|a: Asg, j: int| 0 <= j < k + 1 implies cg(#[trigger] qv(r@[j], a), c6(clp_e(ba@, bc@, sg@, a), j)) by {
                if j < k {
                    assert(r@[j] == r0[j]);
                } else {
                    assert(cg6v(val6(s@, a), add6(val6(ba@, a), val6(bc@, a)))) by {
                        assert(cg(lv(s@[0], a), lv(ba@[0], a) + lv(bc@[0], a)) && cg(lv(s@[1], a), lv(ba@[1], a) + lv(bc@[1], a)));
                        assert(cg(lv(s@[2], a), lv(ba@[2], a) + lv(bc@[2], a)) && cg(lv(s@[3], a), lv(ba@[3], a) + lv(bc@[3], a)));
                        assert(cg(lv(s@[4], a), lv(ba@[4], a) + lv(bc@[4], a)) && cg(lv(s@[5], a), lv(ba@[5], a) + lv(bc@[5], a)));
                    }
                    assert(cg6v(val6(bav@, a), mul6(val6(ba@, a), v6())));
                    lemma_clp_k(q, j, ba@, bc@, sg@, s@, bav@, swap, m1.v(), ck.v(), a);
                }
            }
            assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).wf() by {
                if j < k { assert(r@[j] == r0[j]); }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|a: Asg| #[trigger] clp_at(r@, ba@, bc@, sg@, a) by {
            reveal(clp_at);
            lemma_hold6(r@, a, clp_e(ba@, bc@, sg@, a));
            reveal(clp_e);
            let (x, y, sv) = (val6(ba@, a), val6(bc@, a), val6(sg@, a));
            lemma_cls_line_pair(x, y, sv, mul6(x, v6()), false);
        }
    }
    Some(r)
}


// ---------------------------------------------------------------------
// Linear gadgets: psi and the line values beta (DESIGN 3.2, 3.3)
// ---------------------------------------------------------------------

/// The spec of `psi`: `(conj(x) cx, conj(y) cy)` (`lemma_psi_coord`).
pub open spec fn psi_at(rx: Seq<VLin>, ry: Seq<VLin>, x: Seq<VLin>, y: Seq<VLin>, a: Asg) -> bool {
    &&& rx.len() == 2 && ry.len() == 2
    &&& cg2v(val2(rx, a), mul2(conj(val2(x, a)), psi_cx()))
    &&& cg2v(val2(ry, a), mul2(conj(val2(y, a)), psi_cy()))
}

proof fn lemma_mul2_cg_left(b: F2, b2: F2, c: F2)
    requires cg2v(b, b2),
    ensures cg2v(mul2(b, c), mul2(b2, c)),
{
    lemma_red2_mul(b, c);
    lemma_red2_mul(b2, c);
}

/// `conj(x) c` from `fp2_conj` and `fp2_mul_const`.
fn conj_const(x: &Vec<VLin>, c: &Fq2) -> (r: Vec<VLin>)
    requires lwf(x@), x.len() == 2, c.wf(),
    ensures lwf(r@), r.len() == 2, forall|a: Asg| #[trigger] cg2v(val2(r@, a), mul2(conj(val2(x@, a)), fq2v(*c))),
{
    let cj = fp2_conj(x);
    let r = fp2_mul_const(&cj, c);
    proof {
        assert forall|a: Asg| #[trigger] cg2v(val2(r@, a), mul2(conj(val2(x@, a)), fq2v(*c))) by {
            assert(cg2(cj@, conj(val2(x@, a)), a));
            assert(cg2(r@, mul2(val2(cj@, a), fq2v(*c)), a));
            lemma_mul2_cg_left(val2(cj@, a), conj(val2(x@, a)), fq2v(*c));
        }
    }
    r
}

/// `psi(P)`: linear in the coordinates.
pub fn psi(x: &Vec<VLin>, y: &Vec<VLin>) -> (r: Option<(Vec<VLin>, Vec<VLin>)>)
    ensures r is Some ==> lwf((r->0).0@) && lwf((r->0).1@) && forall|a: Asg| #[trigger] psi_at((r->0).0@, (r->0).1@, x@, y@, a),
{
    if !ext_ok(x, 2) || !ext_ok(y, 2) {
        return None;
    }
    let (cx, cy) = psi_consts();
    let rx = conj_const(x, &cx);
    let ry = conj_const(y, &cy);
    Some((rx, ry))
}

/// The spec of `beta_a`: `mu' v - nu'` (`lemma_beta_a`).
pub open spec fn ba_at(r: Seq<VLin>, mu: Seq<VLin>, nu: Seq<VLin>, a: Asg) -> bool {
    let (m, n) = (val2(mu, a), val2(nu, a));
    cg6(r, sub6(mul6(v6(), (m, (0, 0), (0, 0))), (n, (0, 0), (0, 0))), a)
}

/// `beta_a`: `(-nu', mu', 0)` in `F_p6`.
pub fn beta_a(mu: &Vec<VLin>, nu: &Vec<VLin>) -> (r: Option<Vec<VLin>>)
    ensures r is Some ==> lwf(r->0@) && forall|a: Asg| #[trigger] ba_at(r->0@, mu@, nu@, a),
{
    if !ext_ok(mu, 2) || !ext_ok(nu, 2) {
        return None;
    }
    let mut r = Vec::new();
    r.push(nu[0].neg());
    r.push(nu[1].neg());
    r.push(copy_lin(&mu[0]));
    r.push(copy_lin(&mu[1]));
    r.push(VLin::zero());
    r.push(VLin::zero());
    proof {
        assert forall|a: Asg| #[trigger] ba_at(r@, mu@, nu@, a) by {
            lemma_beta_a(val2(mu@, a), val2(nu@, a));
            assert(lv(r@[2], a) == lv(mu@[0], a) && lv(r@[3], a) == lv(mu@[1], a));
        }
        assert(lwf(r@)) by {
            assert forall|k: int| 0 <= k < 6 implies (#[trigger] r@[k]).wf() by {}
        }
    }
    Some(r)
}

/// The spec of `beta_c`: `mu_d c' v - lambda_d a_C` (`lemma_beta_c`).
pub open spec fn bc_at(r: Seq<VLin>, lam: Fq2, mu: Fq2, ac: VLin, cc: VLin, a: Asg) -> bool {
    let (l, m, x, c) = (fq2v(lam), fq2v(mu), lv(ac, a), lv(cc, a));
    cg6(r, sub6(mul6(v6(), (sc2(c, m), (0, 0), (0, 0))), (sc2(x, l), (0, 0), (0, 0))), a)
}

/// `beta_c` of a fixed line `(lambda_d, mu_d)`: `(-lambda_d a_C, mu_d c', 0)`.
pub fn beta_c(lam: &Fq2, mu: &Fq2, ac: &VLin, cc: &VLin) -> (r: Option<Vec<VLin>>)
    ensures r is Some ==> lwf(r->0@) && forall|a: Asg| #[trigger] bc_at(r->0@, *lam, *mu, *ac, *cc, a),
{
    if !fq_ok(&lam.c0) || !fq_ok(&lam.c1) || !fq_ok(&mu.c0) || !fq_ok(&mu.c1) || !lin_ok(ac) || !lin_ok(cc) {
        return None;
    }
    let n0 = fq::neg(&lam.c0);
    let n1 = fq::neg(&lam.c1);
    let mut r = Vec::new();
    r.push(ac.scale(n0));
    r.push(ac.scale(n1));
    r.push(cc.scale(mu.c0));
    r.push(cc.scale(mu.c1));
    r.push(VLin::zero());
    r.push(VLin::zero());
    proof {
        assert forall|a: Asg| #[trigger] bc_at(r@, *lam, *mu, *ac, *cc, a) by {
            let (l, m, x, c) = (fq2v(*lam), fq2v(*mu), lv(*ac, a), lv(*cc, a));
            lemma_beta_c(l, m, x, c);
            lemma_cg_mod(-l.0);
            lemma_cg_mod(-l.1);
            lemma_cg_mul(n0.v(), -l.0, x, x);
            lemma_cg_mul(n1.v(), -l.1, x, x);
            assert(-l.0 * x == 0 - x * l.0 && -l.1 * x == 0 - x * l.1) by (nonlinear_arith);
            assert(m.0 * c == c * m.0 && m.1 * c == c * m.1) by (nonlinear_arith);
        }
        assert(lwf(r@)) by {
            assert forall|k: int| 0 <= k < 6 implies (#[trigger] r@[k]).wf() by {}
        }
    }
    Some(r)
}


// ---------------------------------------------------------------------
// The raw constraint of `bits_exclusive`
// ---------------------------------------------------------------------

/// `bits_exclusive`: the raw constraint `w_{i1} w_{i2} = 0` on two bits.
/// Its value is `w_{i1} w_{i2}`; it vanishes exactly when not both bits
/// are set (`lemma_bits_exclusive`).
pub fn bits_exclusive(i1: u32, i2: u32) -> (c: VConstraint)
    ensures
        forall|w: Seq<bool>| #[trigger] cval(psv(c.products@), lcv(c.c@), w) == bit(w, i1 as int) * bit(w, i2 as int),
        forall|w: Seq<bool>| (#[trigger] cval(psv(c.products@), lcv(c.c@), w) == 0) == !(bit(w, i1 as int) == 1 && bit(w, i2 as int) == 1),
{
    let mut a: Vec<(u32, Fr)> = Vec::new();
    a.push((i1, fr::one()));
    let mut b: Vec<(u32, Fr)> = Vec::new();
    b.push((i2, fr::one()));
    let mut products: Vec<VProduct> = Vec::new();
    products.push(VProduct { a, b });
    let c = VConstraint { products, c: Vec::new() };
    proof {
        reveal(lcv);
        reveal_with_fuel(pv, 2);
        reveal_with_fuel(lce, 2);
        let ps = psv(c.products@);
        assert(ps.len() == 1);
        assert(ps.drop_last() =~= Seq::<(Lc, Lc)>::empty());
        assert(lcv(c.c@) =~= Seq::<Ent>::empty());
        assert(ps[0].0.drop_last() =~= Seq::<Ent>::empty());
        assert(ps[0].1.drop_last() =~= Seq::<Ent>::empty());
        assert forall|w: Seq<bool>| #[trigger] cval(psv(c.products@), lcv(c.c@), w) == bit(w, i1 as int) * bit(w, i2 as int) by {}
        assert forall|w: Seq<bool>| (#[trigger] cval(psv(c.products@), lcv(c.c@), w) == 0) == !(bit(w, i1 as int) == 1 && bit(w, i2 as int) == 1) by {
            lemma_bits_exclusive(bit(w, i1 as int) == 1, bit(w, i2 as int) == 1);
        }
    }
    c
}

} // verus!
