//! The search of Line 9 of `Dec` (Section 5.2), verified for any group.
//!
//! The group is a `SearchGroup`: each element has a discrete logarithm
//! `dlog` mod q. Baby steps `b Psi` for `0 <= b < b_bar` go into a table of
//! 64-bit fingerprints of their sign-class names, sorted by a merge sort.
//! Giant steps `Lambda - j w Psi` with `w = 2 b_bar - 1` run outward from
//! `j = 0`. A binary search finds all entries with the fingerprint of a giant
//! step, and each candidate gets a full check `t Psi == Lambda`.
//!
//! Theorem (`search`): the result equals `rust_search(dlog(Lambda), dlog(Psi), bound)`
//! (spec/dec.rs) for every `b_bar < 2^32` (0 acts as 1) and every `bound <= 2^100`.
//! Rust: `praxis::search::search` (the fast path for BN254) calls `search`
//! for the `Clear` backend.
use crate::field::fr::{self, Fr};
use crate::math::modq::*;
use crate::math::ntt_spec::*;
use crate::spec::dec::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;
use vstd::multiset::Multiset;
use vstd::slice::*;

verus! {


/// A group of prime order q for the search. `dlog` is the exponent mod q.
pub trait SearchGroup: Sized {
    /// The name of a sign class `{V, -V}`.
    type Name;
    /// The key of the fingerprint.
    type Key;

    spec fn wf(&self) -> bool;
    spec fn dlog(&self) -> int;
    spec fn spec_name(&self) -> Self::Name;
    /// Any function. Collisions are allowed.
    spec fn spec_fp(n: Self::Name, key: Self::Key) -> u64;

    proof fn lemma_dlog(a: &Self)
        requires a.wf(),
        ensures canon(a.dlog());

    /// Two elements have the same name if and only if they are in the same sign class.
    proof fn lemma_name(a: &Self, b: &Self)
        requires a.wf(), b.wf(),
        ensures (a.spec_name() == b.spec_name()) <==> (a.dlog() == b.dlog() || a.dlog() == fneg(b.dlog()));

    fn add(&self, b: &Self) -> (r: Self)
        requires self.wf(), b.wf(),
        ensures r.wf(), r.dlog() == fadd(self.dlog(), b.dlog());

    fn neg(&self) -> (r: Self)
        requires self.wf(),
        ensures r.wf(), r.dlog() == fneg(self.dlog());

    fn sub(&self, b: &Self) -> (r: Self)
        requires self.wf(), b.wf(),
        ensures r.wf(), r.dlog() == fsub(self.dlog(), b.dlog());

    fn scalar_mul(&self, s: &Fr) -> (r: Self)
        requires self.wf(), s.wf(),
        ensures r.wf(), r.dlog() == fmul(self.dlog(), s.v());

    fn eq(&self, b: &Self) -> (r: bool)
        requires self.wf(), b.wf(),
        ensures r == (self.dlog() == b.dlog());

    fn name(&self) -> (r: Self::Name)
        requires self.wf(),
        ensures r == self.spec_name();

    fn fingerprint(n: &Self::Name, key: &Self::Key) -> (r: u64)
        ensures r == Self::spec_fp(*n, *key);
}

/// The largest bound that `search` accepts. `search_cap` is at most `2^64`.
pub open spec fn max_bound() -> int { 0x1_0000_0000_0000_0000_0000_0000int }

/// `t` is a solution in range: `|t| <= bound` and `t Psi == Lambda`.
pub open spec fn ok(h: int, ps: int, bound: int, t: int) -> bool {
    -bound <= t <= bound && solves(h, ps, t)
}

/// An exec result as a spec result.
pub open spec fn opt_int(r: Option<i128>) -> Option<int> {
    match r {
        Some(t) => Some(t as int),
        None => None,
    }
}

/// A table entry: `(fingerprint, b)`.
pub type Entry = (u64, u64);

/// The entries are sorted by fingerprint.
pub open spec fn sorted(s: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i].0 <= #[trigger] s[j].0
}

// ---------------------------------------------------------------------------
// Scalars.
// ---------------------------------------------------------------------------

/// `a` as an element of `F_q`.
pub fn fr_from_u128(a: u128) -> (r: Fr)
    ensures r.wf(), r.v() == a as int % Q(),
{
    let hi = (a / 0x1_0000_0000_0000_0000u128) as u64;
    let lo = (a % 0x1_0000_0000_0000_0000u128) as u64;
    let s = fr::from_u64(0x1_0000_0000u64);
    let s64 = fr::mul(&s, &s);
    let h = fr::from_u64(hi);
    let l = fr::from_u64(lo);
    let m = fr::mul(&h, &s64);
    let r = fr::add(&m, &l);
    proof {
        lemma_q_pos();
        let b = B64();
        lemma_small_mod(0x1_0000_0000nat, Q() as nat);
        lemma_small_mod(b as nat, Q() as nat);
        lemma_small_mod(hi as nat, Q() as nat);
        lemma_small_mod(lo as nat, Q() as nat);
        assert(s64.v() == b);
        lemma_fundamental_div_mod(a as int, b);
        assert(a as int == hi as int * b + lo as int);
        lemma_add_mod_noop(hi as int * b, lo as int, Q());
        lemma_mod_twice(lo as int, Q());
    }
    r
}

/// `x` as an element of `F_q`.
pub fn fr_from_i128(x: i128) -> (r: Fr)
    requires x > i128::MIN,
    ensures r.wf(), r.v() == x as int % Q(),
{
    if x >= 0 {
        fr_from_u128(x as u128)
    } else {
        let a = fr_from_u128((-x) as u128);
        let r = fr::neg(&a);
        proof {
            lemma_q_pos();
            lemma_sub_mod_noop(0, -(x as int), Q());
            lemma_small_mod(0, Q() as nat);
        }
        r
    }
}

// ---------------------------------------------------------------------------
// Algebra of the search.
// ---------------------------------------------------------------------------

/// `Lambda - s Psi == (t - s) Psi` if `t Psi == Lambda`.
pub proof fn lemma_shift(h: int, ps: int, s: int, t: int)
    requires canon(h), solves(h, ps, t),
    ensures fsub(h, fmul(ps, s % Q())) == fmul(ps, t - s),
{
    lemma_q_pos();
    lemma_canon_mod(h);
    lemma_mul_mod_noop_left(t, ps, Q());
    lemma_mul_mod_noop_right(ps, s, Q());
    lemma_sub_mod_noop(t * ps, ps * s, Q());
    lemma_mul_is_commutative(t, ps);
    lemma_mul_is_distributive_sub(ps, t, s);
}

/// `ps (-b) == -(ps b)`.
pub proof fn lemma_neg_mul(ps: int, b: int)
    ensures fmul(ps, -b) == fneg(fmul(ps, b)),
{
    lemma_q_pos();
    lemma_mul_unary_negation(ps, b);
    lemma_sub_mod_noop(0, ps * b, Q());
    lemma_small_mod(0, Q() as nat);
}

/// For `Psi != 0` and `2 bound + 1 < q`, at most one `t` is a solution in range.
pub proof fn lemma_unique(h: int, ps: int, bound: int, t1: int, t2: int)
    requires canon(ps), ps != 0, 2 * bound + 1 < Q(), ok(h, ps, bound, t1), ok(h, ps, bound, t2),
    ensures t1 == t2,
{
    lemma_q_pos();
    let d = t1 - t2;
    // (t1 - t2) Psi == 0.
    lemma_mul_mod_noop_left(t1, ps, Q());
    lemma_mul_mod_noop_left(t2, ps, Q());
    lemma_sub_mod_noop(t1 * ps, t2 * ps, Q());
    lemma_mul_is_distributive_sub_other_way(ps, t1, t2);
    assert((d * ps) % Q() == 0);
    lemma_mul_mod_noop_left(d, ps, Q());
    let dm = d % Q();
    lemma_mod_bound(d, Q());
    lemma_canon_mod(ps);
    if dm != 0 {
        lemma_fmul_nonzero(dm, ps);
    }
    // d == 0 mod q and |d| < q.
    if d > 0 {
        lemma_small_mod(d as nat, Q() as nat);
    } else if d < 0 {
        lemma_mod_add_multiples_vanish(d, Q());
        lemma_small_mod((d + Q()) as nat, Q() as nat);
    }
}

/// A solution in range is the result of `rust_search`.
pub proof fn lemma_result_some(h: int, ps: int, bound: int, t: int)
    requires canon(ps), ps != 0, 2 * bound + 1 < Q(), ok(h, ps, bound, t),
    ensures rust_search(h, ps, bound) == Some(t),
{
    lemma_canon_mod(ps);
    assert(-bound <= t <= bound && solves(h, ps, t));
    assert forall|t2: int| -bound <= t2 <= bound && #[trigger] solves(h, ps, t2) implies abs(t) <= abs(t2) by {
        assert(ok(h, ps, bound, t2));
        lemma_unique(h, ps, bound, t, t2);
    }
    let c = choose|c: int| -bound <= c <= bound && #[trigger] solves(h, ps, c)
        && forall|t2: int| -bound <= t2 <= bound && #[trigger] solves(h, ps, t2) ==> abs(c) <= abs(t2);
    assert(ok(h, ps, bound, c));
    lemma_unique(h, ps, bound, t, c);
}

/// With no solution in range, `rust_search` gives `None`.
pub proof fn lemma_result_none(h: int, ps: int, bound: int)
    requires canon(ps), ps != 0, forall|t: int| !#[trigger] ok(h, ps, bound, t),
    ensures rust_search(h, ps, bound) is None,
{
    lemma_canon_mod(ps);
    assert forall|t: int| !(-bound <= t <= bound && #[trigger] solves(h, ps, t)) by {
        assert(!ok(h, ps, bound, t));
    }
}

// ---------------------------------------------------------------------------
// The table: merge sort and binary search.
// ---------------------------------------------------------------------------

/// Merge two sorted vectors.
pub fn merge(a: &Vec<Entry>, b: &Vec<Entry>) -> (r: Vec<Entry>)
    requires sorted(a@), sorted(b@),
    ensures sorted(r@), r@.to_multiset() == a@.to_multiset().add(b@.to_multiset()),
{
    proof {
        broadcast use {vstd::seq_lib::group_to_multiset_ensures, vstd::multiset::group_multiset_axioms};
    }
    let mut r: Vec<Entry> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(a@.subrange(0, 0).to_multiset() =~= Multiset::empty());
        assert(b@.subrange(0, 0).to_multiset() =~= Multiset::empty());
        assert(r@.to_multiset() =~= Multiset::empty());
    }
    while i < a.len() || j < b.len()
        invariant
            i <= a.len(), j <= b.len(), sorted(a@), sorted(b@), sorted(r@),
            r@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset()),
            forall|k: int| 0 <= k < r.len() ==> (i < a.len() ==> #[trigger] r@[k].0 <= a@[i as int].0)
                && (j < b.len() ==> r@[k].0 <= b@[j as int].0),
        decreases a.len() + b.len() - i - j,
    {
        proof {
            broadcast use {vstd::seq_lib::group_to_multiset_ensures, vstd::multiset::group_multiset_axioms};
        }
        if j == b.len() || (i < a.len() && a[i].0 <= b[j].0) {
            let x = a[i];
            proof {
                assert(a@.subrange(0, i + 1) =~= a@.subrange(0, i as int).push(x));
                assert(r@.push(x).to_multiset() =~= r@.to_multiset().insert(x));
                assert(a@.subrange(0, i as int).push(x).to_multiset()
                    =~= a@.subrange(0, i as int).to_multiset().insert(x));
            }
            r.push(x);
            i = i + 1;
            proof {
                assert(r@.to_multiset() =~= a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset()));
            }
        } else {
            let x = b[j];
            proof {
                assert(b@.subrange(0, j + 1) =~= b@.subrange(0, j as int).push(x));
                assert(r@.push(x).to_multiset() =~= r@.to_multiset().insert(x));
                assert(b@.subrange(0, j as int).push(x).to_multiset()
                    =~= b@.subrange(0, j as int).to_multiset().insert(x));
            }
            r.push(x);
            j = j + 1;
            proof {
                assert(r@.to_multiset() =~= a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset()));
            }
        }
    }
    proof {
        assert(a@.subrange(0, a.len() as int) =~= a@);
        assert(b@.subrange(0, b.len() as int) =~= b@);
    }
    r
}

/// Sort entries by fingerprint (merge sort).
pub fn merge_sort(s: &[Entry]) -> (r: Vec<Entry>)
    ensures sorted(r@), r@.to_multiset() == s@.to_multiset(),
    decreases s.len(),
{
    proof {
        broadcast use {vstd::seq_lib::group_to_multiset_ensures, vstd::multiset::group_multiset_axioms};
    }
    if s.len() <= 1 {
        return slice_to_vec(s);
    }
    let mid = s.len() / 2;
    let a = merge_sort(slice_subrange(s, 0, mid));
    let b = merge_sort(slice_subrange(s, mid, s.len()));
    proof {
        assert(s@ =~= s@.subrange(0, mid as int) + s@.subrange(mid as int, s@.len() as int));
        vstd::seq_lib::lemma_multiset_commutative(s@.subrange(0, mid as int), s@.subrange(mid as int, s@.len() as int));
    }
    merge(&a, &b)
}

/// The first index whose fingerprint is at least `fp`.
pub fn lower_bound(t: &Vec<Entry>, fp: u64) -> (lo: usize)
    requires sorted(t@),
    ensures
        lo <= t.len(),
        forall|k: int| 0 <= k < lo ==> #[trigger] t@[k].0 < fp,
        forall|k: int| lo <= k < t.len() ==> #[trigger] t@[k].0 >= fp,
{
    let mut lo: usize = 0;
    let mut hi: usize = t.len();
    while lo < hi
        invariant
            lo <= hi <= t.len(), sorted(t@),
            forall|k: int| 0 <= k < lo ==> #[trigger] t@[k].0 < fp,
            forall|k: int| hi <= k < t.len() ==> #[trigger] t@[k].0 >= fp,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if t[mid].0 < fp {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

// ---------------------------------------------------------------------------
// The search.
// ---------------------------------------------------------------------------

/// The full check: `t Psi == Lambda`.
pub fn full_check<G: SearchGroup>(lambda: &G, psi: &G, t: i128) -> (r: bool)
    requires lambda.wf(), psi.wf(), t > i128::MIN,
    ensures r == solves(lambda.dlog(), psi.dlog(), t as int),
{
    let c = psi.scalar_mul(&fr_from_i128(t));
    let r = lambda.eq(&c);
    proof {
        G::lemma_dlog(lambda);
        lemma_canon_mod(lambda.dlog());
        lemma_fmul_comm(psi.dlog(), t as int % Q());
    }
    r
}

/// The baby steps `b Psi` for `0 <= b < b_bar` are in the table.
pub open spec fn table_ok<G: SearchGroup>(psi: &G, key: G::Key, table: Seq<Entry>, babies: Seq<G>, b_bar: int) -> bool {
    &&& babies.len() == b_bar
    &&& forall|k: int| 0 <= k < b_bar ==> (#[trigger] babies[k]).wf() && babies[k].dlog() == fmul(psi.dlog(), k)
        && table.contains((G::spec_fp(babies[k].spec_name(), key), k as u64))
}

/// Check the giant step `Lambda - jw Psi`: find `t` in range with `|t - jw| < b_bar`.
pub fn check_giant<G: SearchGroup>(
    lambda: &G, psi: &G, key: &G::Key, table: &Vec<Entry>, Ghost(babies): Ghost<Seq<G>>,
    b_bar: u64, bound: u128, jw: i128,
) -> (r: Option<i128>)
    requires
        lambda.wf(), psi.wf(), sorted(table@), 1 <= b_bar, bound <= max_bound(),
        -0x10_0000_0000_0000_0000_0000_0000i128 <= jw <= 0x10_0000_0000_0000_0000_0000_0000i128,
        table_ok(psi, *key, table@, babies, b_bar as int),
    ensures
        r matches Some(t) ==> ok(lambda.dlog(), psi.dlog(), bound as int, t as int),
        r is None ==> forall|t: int| #[trigger] ok(lambda.dlog(), psi.dlog(), bound as int, t)
            ==> !(-(b_bar as int) < t - jw < b_bar as int),
{
    let ghost h = lambda.dlog();
    let ghost ps = psi.dlog();
    let bnd = bound as i128;
    let g = lambda.sub(&psi.scalar_mul(&fr_from_i128(jw)));
    let n = g.name();
    let f = G::fingerprint(&n, key);
    let lo = lower_bound(table, f);
    let mut k = lo;
    while k < table.len() && table[k].0 == f
        invariant
            lo <= k <= table.len(), lambda.wf(), psi.wf(), bnd == bound as int, bound <= max_bound(),
            h == lambda.dlog(), ps == psi.dlog(),
            -0x10_0000_0000_0000_0000_0000_0000i128 <= jw <= 0x10_0000_0000_0000_0000_0000_0000i128,
            forall|i: int| lo <= i < k ==> !ok(h, ps, bound as int, jw + (#[trigger] table@[i]).1)
                && !ok(h, ps, bound as int, jw - table@[i].1),
        decreases table.len() - k,
    {
        let b = table[k].1 as i128;
        let t1 = jw + b;
        if -bnd <= t1 && t1 <= bnd && full_check(lambda, psi, t1) {
            return Some(t1);
        }
        let t2 = jw - b;
        if -bnd <= t2 && t2 <= bnd && full_check(lambda, psi, t2) {
            return Some(t2);
        }
        proof {
            assert(!ok(h, ps, bound as int, jw + table@[k as int].1));
            assert(!ok(h, ps, bound as int, jw - table@[k as int].1));
        }
        k = k + 1;
    }
    proof {
        G::lemma_dlog(lambda);
        G::lemma_dlog(psi);
        // Every entry with fingerprint f lies in [lo, k).
        assert forall|i: int| 0 <= i < table.len() && (#[trigger] table@[i]).0 == f implies lo <= i < k by {
            if i >= k {
                assert(table@[k as int].0 >= f);
                assert(table@[k as int].0 <= table@[i].0);
            }
        }
        assert forall|t: int| #[trigger] ok(h, ps, bound as int, t) implies !(-(b_bar as int) < t - jw < b_bar as int) by {
            if -(b_bar as int) < t - jw < b_bar as int {
                let b: int = if t >= jw { t - jw } else { jw - t };
                let x = babies[b];
                lemma_shift(h, ps, jw as int, t);
                if t < jw {
                    lemma_neg_mul(ps, b);
                }
                lemma_q_pos();
                lemma_small_mod(b as nat, Q() as nat);
                assert(g.dlog() == x.dlog() || g.dlog() == fneg(x.dlog()));
                G::lemma_name(&g, &x);
                let e: Entry = (f, b as u64);
                assert(table@.contains(e));
                let i = choose|i: int| 0 <= i < table@.len() && table@[i] == e;
                assert(lo <= i < k);
                assert(t == jw + table@[i].1 || t == jw - table@[i].1);
            }
        }
    }
    None
}

/// The baby-step giant-step search: the `t` of least `|t|` with `|t| <= bound`
/// and `t Psi == Lambda`; `Some(0)` if `Psi = 0 = Lambda`; else `None`.
/// The result equals the spec `rust_search`. `key` is any fingerprint key.
pub fn search<G: SearchGroup>(lambda: &G, psi: &G, key: &G::Key, bound: u128, b_bar: u64) -> (r: Option<i128>)
    requires lambda.wf(), psi.wf(), bound <= max_bound(), b_bar <= 0xffff_ffff,
    ensures opt_int(r) == rust_search(lambda.dlog(), psi.dlog(), bound as int),
{
    proof {
        broadcast use {vstd::seq_lib::group_to_multiset_ensures, vstd::multiset::group_multiset_axioms};
    }
    let ghost h = lambda.dlog();
    let ghost ps = psi.dlog();
    proof {
        G::lemma_dlog(lambda);
        G::lemma_dlog(psi);
        lemma_canon_mod(h);
        lemma_canon_mod(ps);
        lemma_q_pos();
    }
    let zero = psi.sub(psi);
    if psi.eq(&zero) {
        return if lambda.eq(&zero) { Some(0) } else { None };
    }
    let b_bar = if b_bar == 0 { 1 } else { b_bar };

    // Baby steps.
    let mut entries: Vec<Entry> = Vec::new();
    let ghost mut babies: Seq<G> = Seq::empty();
    let mut b: u64 = 0;
    while b < b_bar
        invariant
            b <= b_bar <= 0xffff_ffff, psi.wf(), entries.len() == b, babies.len() == b, ps == psi.dlog(),
            forall|k: int| 0 <= k < b ==> (#[trigger] babies[k]).wf() && babies[k].dlog() == fmul(ps, k)
                && entries@[k] == (G::spec_fp(babies[k].spec_name(), *key), k as u64),
        decreases b_bar - b,
    {
        let x = psi.scalar_mul(&fr::from_u64(b));
        let n = x.name();
        let f = G::fingerprint(&n, key);
        entries.push((f, b));
        proof {
            lemma_small_mod(b as nat, Q() as nat);
            assert(x.dlog() == fmul(ps, b as int));
            babies = babies.push(x);
            assert(babies[b as int] == x);
            assert(entries@[b as int] == (G::spec_fp(x.spec_name(), *key), b));
        }
        b = b + 1;
    }
    let table = merge_sort(entries.as_slice());
    proof {
        assert forall|k: int| 0 <= k < b_bar implies table@.contains((G::spec_fp((#[trigger] babies[k]).spec_name(), *key), k as u64)) by {
            let e = entries@[k];
            assert(entries@.contains(e));
            assert(entries@.to_multiset().count(e) > 0);
        }
    }

    // Giant steps: jw = j w for j = 0, 1, 2, ..., each with its negative.
    let w: i128 = 2 * b_bar as i128 - 1;
    let x: i128 = bound as i128 + b_bar as i128 - 1;
    let mut jw: i128 = 0;
    while jw <= x
        invariant
            lambda.wf(), psi.wf(), sorted(table@), 1 <= b_bar <= 0xffff_ffff, bound <= max_bound(),
            h == lambda.dlog(), ps == psi.dlog(), canon(ps), ps != 0,
            table_ok(psi, *key, table@, babies, b_bar as int),
            w == 2 * b_bar - 1, x == bound + b_bar - 1, 0 <= jw <= x + w,
            forall|t: int| #[trigger] ok(h, ps, bound as int, t) ==> abs(t) > jw - b_bar,
        decreases x + w - jw,
    {
        let r1 = check_giant(lambda, psi, key, &table, Ghost(babies), b_bar, bound, jw);
        if let Some(t) = r1 {
            proof { lemma_result_some(h, ps, bound as int, t as int); }
            return r1;
        }
        let r2 = if jw > 0 { check_giant(lambda, psi, key, &table, Ghost(babies), b_bar, bound, -jw) } else { None };
        if let Some(t) = r2 {
            proof { lemma_result_some(h, ps, bound as int, t as int); }
            return r2;
        }
        proof {
            // The giant steps jw and -jw cover jw - b_bar < |t| < jw + b_bar.
            assert forall|t: int| #[trigger] ok(h, ps, bound as int, t) implies abs(t) > jw + w - b_bar by {
                assert(abs(t) > jw - b_bar);
                assert(!(-(b_bar as int) < t - jw < b_bar as int));
                if jw > 0 {
                    assert(!(-(b_bar as int) < t + jw < b_bar as int));
                }
            }
        }
        jw = jw + w;
    }
    proof {
        assert forall|t: int| !#[trigger] ok(h, ps, bound as int, t) by {}
        lemma_result_none(h, ps, bound as int);
    }
    None
}

// ---------------------------------------------------------------------------
// The exponent model (the `Clear` backend).
// ---------------------------------------------------------------------------

/// A group element as its exponent: `dlog` is the value of the scalar.
pub struct ClearElem {
    pub x: Fr,
}

/// The element of `F_q` with value `v`.
pub open spec fn fr_of(v: int) -> Fr {
    choose|n: Fr| n.wf() && n.v() == v
}

/// A canonical value has one element: `fr_of(r.v()) == r`.
pub proof fn lemma_fr_of(r: Fr)
    requires r.wf(),
    ensures fr_of(r.v()) == r,
{
    let n = fr_of(r.v());
    assert(n.wf() && n.v() == r.v());
    fr::lemma_v_inj(n, r);
    crate::field::limbs::lemma_lval_inj(n.l, r.l);
    assert(n.l =~= r.l);
}

/// Every canonical value has an element: `fr_of(v).v() == v`.
pub proof fn lemma_fr_exists(v: int)
    requires canon(v),
    ensures fr_of(v).wf(), fr_of(v).v() == v,
{
    fr::lemma_constants();
    lemma_q_pos();
    let b = B64();
    let r = b * b * b * b;
    let m = (v * r) % Q();
    lemma_mod_bound(v * r, Q());
    let m1 = m / b;
    let m2 = m1 / b;
    let x0 = m % b;
    let x1 = m1 % b;
    let x2 = m2 % b;
    let x3 = m2 / b;
    lemma_fundamental_div_mod(m, b);
    lemma_fundamental_div_mod(m1, b);
    lemma_fundamental_div_mod(m2, b);
    lemma_mod_bound(m, b);
    lemma_mod_bound(m1, b);
    lemma_mod_bound(m2, b);
    lemma_div_pos_is_pos(m, b);
    lemma_div_pos_is_pos(m1, b);
    lemma_div_pos_is_pos(m2, b);
    assert(m == x0 + b * (x1 + b * (x2 + b * x3)));
    assert(x3 < b) by (nonlinear_arith)
        requires m == x0 + b * (x1 + b * (x2 + b * x3)), 0 <= x0, 0 <= x1, 0 <= x2, 0 <= x3, m < b * b * b * b, b > 0;
    let l: [u64; 4] = [x0 as u64, x1 as u64, x2 as u64, x3 as u64];
    assert(lval(l) == m);
    let n = Fr { l };
    // v(n) = (v r mod q) rinv mod q = v (r rinv mod q) mod q = v.
    lemma_mul_mod_noop_left(v * r, fr::rinv(), Q());
    lemma_mul_is_associative(v, r, fr::rinv());
    lemma_mul_mod_noop_right(v, r * fr::rinv(), Q());
    lemma_canon_mod(v);
    assert(n.wf() && n.v() == v);
    assert(exists|n: Fr| n.wf() && n.v() == v);
}

/// `a^2 == b^2` if and only if `a == b` or `a == -b`.
pub proof fn lemma_sq(a: int, b: int)
    requires canon(a), canon(b),
    ensures (fmul(a, a) == fmul(b, b)) <==> (a == b || a == fneg(b)),
{
    lemma_q_pos();
    // (a - b)(a + b) == a a - b b.
    lemma_mul_mod_noop_left(a - b, a + b, Q());
    lemma_mul_mod_noop_right((a - b) % Q(), a + b, Q());
    assert((a - b) * (a + b) == a * a - b * b) by (nonlinear_arith);
    lemma_sub_mod_noop(a * a, b * b, Q());
    lemma_canon_ops(a, b);
    if a == fneg(b) {
        lemma_neg_mul(b, b);
        lemma_mul_mod_noop_left(-b, b, Q());
        lemma_mul_mod_noop_right(fneg(b), -b, Q());
        lemma_mul_mod_noop_left(-b, -b, Q());
        assert((-b) * (-b) == b * b) by (nonlinear_arith);
        assert(fmul(a, a) == fmul(b, b));
    }
    if fmul(a, a) == fmul(b, b) {
        assert(fmul(fsub(a, b), fadd(a, b)) == 0);
        if fsub(a, b) != 0 && fadd(a, b) != 0 {
            lemma_fmul_nonzero(fsub(a, b), fadd(a, b));
        }
        if fsub(a, b) == 0 {
            lemma_mod_add_multiples_vanish(a - b, Q());
            if a - b < 0 {
                lemma_small_mod((a - b + Q()) as nat, Q() as nat);
            } else {
                lemma_small_mod((a - b) as nat, Q() as nat);
            }
        } else {
            // a + b == 0 mod q, so a == -b mod q.
            lemma_canon_mod(a);
            lemma_mod_sub_multiples_vanish(a + b, Q());
            lemma_mod_add_multiples_vanish(-b, Q());
            if b == 0 {
                lemma_small_mod(a as nat, Q() as nat);
                lemma_small_mod(0, Q() as nat);
            } else {
                lemma_small_mod((Q() - b) as nat, Q() as nat);
                if a + b < Q() {
                    lemma_small_mod((a + b) as nat, Q() as nat);
                } else {
                    lemma_small_mod((a + b - Q()) as nat, Q() as nat);
                }
            }
        }
    }
}

impl SearchGroup for ClearElem {
    /// The name of `{a, -a}` is `a^2`.
    type Name = Fr;
    type Key = u64;

    open spec fn wf(&self) -> bool { self.x.wf() }
    open spec fn dlog(&self) -> int { self.x.v() }
    open spec fn spec_name(&self) -> Fr { fr_of(fmul(self.x.v(), self.x.v())) }
    open spec fn spec_fp(n: Fr, key: u64) -> u64 { n.l[0] ^ key }

    proof fn lemma_dlog(a: &Self) {
        lemma_q_pos();
        lemma_mod_bound(lval(a.x.l) * fr::rinv(), Q());
    }

    proof fn lemma_name(a: &Self, b: &Self) {
        Self::lemma_dlog(a);
        Self::lemma_dlog(b);
        let fa = fmul(a.x.v(), a.x.v());
        let fb = fmul(b.x.v(), b.x.v());
        lemma_canon_ops(a.x.v(), a.x.v());
        lemma_canon_ops(b.x.v(), b.x.v());
        lemma_sq(a.x.v(), b.x.v());
        lemma_fr_exists(fa);
        lemma_fr_exists(fb);
    }

    fn add(&self, b: &Self) -> (r: Self) { ClearElem { x: fr::add(&self.x, &b.x) } }
    fn neg(&self) -> (r: Self) { ClearElem { x: fr::neg(&self.x) } }
    fn sub(&self, b: &Self) -> (r: Self) { ClearElem { x: fr::sub(&self.x, &b.x) } }
    fn scalar_mul(&self, s: &Fr) -> (r: Self) { ClearElem { x: fr::mul(&self.x, s) } }
    fn eq(&self, b: &Self) -> (r: bool) { fr::eq(&self.x, &b.x) }

    fn name(&self) -> (r: Fr) {
        let r = fr::mul(&self.x, &self.x);
        proof { lemma_fr_of(r); }
        r
    }

    fn fingerprint(n: &Fr, key: &u64) -> (r: u64) { n.l[0] ^ *key }
}

} // verus!
