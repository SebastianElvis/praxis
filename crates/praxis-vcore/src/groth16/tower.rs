//! The multiplication tables of `F_p2` and `F_p6` (DESIGN 9).
//!
//! `consts.rs` of `praxis-groth16` builds the algebras `fp2()` and `fp6()`
//! from `fp2_table` and `fp6_table`. An entry `(i, j, m)` of row `k` adds
//! `m x_i y_j` to coordinate `k` of `x y`. The lemmas show that each row
//! gives coordinate `k` of the product of the tower model (`algebra.rs`),
//! for all `x` and `y`. Coordinate `2b + c` of `F_p6` is `c_b.c_c`.
use super::algebra::*;
use vstd::prelude::*;

verus! {

/// Coordinate `i` of `x` in `F_p2`.
pub open spec fn c2(x: F2, i: int) -> int {
    if i == 0 { x.0 } else { x.1 }
}

/// Coordinate `i = 2b + c` of `x` in `F_p6`.
pub open spec fn c6(x: F6, i: int) -> int {
    if i < 2 { c2(x.0, i) } else if i < 4 { c2(x.1, i - 2) } else { c2(x.2, i - 4) }
}

/// `m x y`, written so that the solver sees a constant factor.
pub open spec fn mt(m: int, x: int, y: int) -> int {
    if m == 1 { x * y } else if m == -1 { -(x * y) } else if m == 9 { 9 * (x * y) } else if m == -9 { -9 * (x * y) } else { m * (x * y) }
}

pub proof fn lemma_mt(m: int, x: int, y: int)
    ensures mt(m, x, y) == m * x * y,
{
    assert(m * x * y == m * (x * y)) by (nonlinear_arith);
    if m == -1 {
        assert(-1 * (x * y) == -(x * y)) by (nonlinear_arith);
    } else if m == 1 {
        assert(1 * (x * y) == x * y) by (nonlinear_arith);
    }
}

/// `sum_(i, j, m) m a_i b_j` over the first `n` entries of a row (`F_p2`).
pub open spec fn tsum2(t: Seq<(usize, usize, i64)>, n: nat, a: F2, b: F2) -> int
    decreases n,
{
    if n == 0 { 0 } else { tsum2(t, (n - 1) as nat, a, b) + mt(t[n - 1].2 as int, c2(a, t[n - 1].0 as int), c2(b, t[n - 1].1 as int)) }
}

/// The same for `F_p6`.
pub open spec fn tsum6(t: Seq<(usize, usize, i64)>, n: nat, a: F6, b: F6) -> int
    decreases n,
{
    if n == 0 { 0 } else { tsum6(t, (n - 1) as nat, a, b) + mt(t[n - 1].2 as int, c6(a, t[n - 1].0 as int), c6(b, t[n - 1].1 as int)) }
}

/// Coordinate `k` of `a b` by the table (the value of `QExpr::add_alg`).
pub open spec fn tab2(a: F2, b: F2, k: int) -> int {
    tsum2(fp2_by(k), fp2_by(k).len(), a, b)
}

pub open spec fn tab6(a: F6, b: F6, k: int) -> int {
    tsum6(fp6_by(k), fp6_by(k).len(), a, b)
}

/// Row `k` of the table of `F_p2 = F_p[u]/(u^2 + 1)`.
pub open spec fn fp2_by(k: int) -> Seq<(usize, usize, i64)> {
    if k == 0 { seq![(0usize, 0usize, 1i64), (1usize, 1usize, -1i64)] } else { seq![(0usize, 1usize, 1i64), (1usize, 0usize, 1i64)] }
}

/// Row `k` of the table of `F_p6 = F_p2[v]/(v^3 - xi)`.
pub open spec fn fp6_by(k: int) -> Seq<(usize, usize, i64)> {
    if k == 0 {
        seq![(0usize, 0usize, 1i64), (1usize, 1usize, -1i64), (2usize, 4usize, 9i64), (2usize, 5usize, -1i64), (3usize, 4usize, -1i64), (3usize, 5usize, -9i64), (4usize, 2usize, 9i64), (4usize, 3usize, -1i64), (5usize, 2usize, -1i64), (5usize, 3usize, -9i64)]
    } else if k == 1 {
        seq![(0usize, 1usize, 1i64), (1usize, 0usize, 1i64), (2usize, 4usize, 1i64), (2usize, 5usize, 9i64), (3usize, 4usize, 9i64), (3usize, 5usize, -1i64), (4usize, 2usize, 1i64), (4usize, 3usize, 9i64), (5usize, 2usize, 9i64), (5usize, 3usize, -1i64)]
    } else if k == 2 {
        seq![(0usize, 2usize, 1i64), (1usize, 3usize, -1i64), (2usize, 0usize, 1i64), (3usize, 1usize, -1i64), (4usize, 4usize, 9i64), (4usize, 5usize, -1i64), (5usize, 4usize, -1i64), (5usize, 5usize, -9i64)]
    } else if k == 3 {
        seq![(0usize, 3usize, 1i64), (1usize, 2usize, 1i64), (2usize, 1usize, 1i64), (3usize, 0usize, 1i64), (4usize, 4usize, 1i64), (4usize, 5usize, 9i64), (5usize, 4usize, 9i64), (5usize, 5usize, -1i64)]
    } else if k == 4 {
        seq![(0usize, 4usize, 1i64), (1usize, 5usize, -1i64), (2usize, 2usize, 1i64), (3usize, 3usize, -1i64), (4usize, 0usize, 1i64), (5usize, 1usize, -1i64)]
    } else if k == 5 {
        seq![(0usize, 5usize, 1i64), (1usize, 4usize, 1i64), (2usize, 3usize, 1i64), (3usize, 2usize, 1i64), (4usize, 1usize, 1i64), (5usize, 0usize, 1i64)]
    } else {
        Seq::empty()
    }
}

pub fn fp2_table() -> (t: Vec<Vec<(usize, usize, i64)>>)
    ensures t.len() == 2, forall|k: int| 0 <= k < 2 ==> (#[trigger] t[k])@ == fp2_by(k),
{
    let mut t0: Vec<(usize, usize, i64)> = Vec::new();
    t0.push((0, 0, 1));
    t0.push((1, 1, -1));
    let mut t1: Vec<(usize, usize, i64)> = Vec::new();
    t1.push((0, 1, 1));
    t1.push((1, 0, 1));
    proof {
        assert(t0@ =~= fp2_by(0));
        assert(t1@ =~= fp2_by(1));
    }
    let mut t = Vec::new();
    t.push(t0);
    t.push(t1);
    t
}

pub fn fp6_table() -> (t: Vec<Vec<(usize, usize, i64)>>)
    ensures t.len() == 6, forall|k: int| 0 <= k < 6 ==> (#[trigger] t[k])@ == fp6_by(k),
{
    let mut t0: Vec<(usize, usize, i64)> = Vec::new();
    t0.push((0, 0, 1));
    t0.push((1, 1, -1));
    t0.push((2, 4, 9));
    t0.push((2, 5, -1));
    t0.push((3, 4, -1));
    t0.push((3, 5, -9));
    t0.push((4, 2, 9));
    t0.push((4, 3, -1));
    t0.push((5, 2, -1));
    t0.push((5, 3, -9));
    let mut t1: Vec<(usize, usize, i64)> = Vec::new();
    t1.push((0, 1, 1));
    t1.push((1, 0, 1));
    t1.push((2, 4, 1));
    t1.push((2, 5, 9));
    t1.push((3, 4, 9));
    t1.push((3, 5, -1));
    t1.push((4, 2, 1));
    t1.push((4, 3, 9));
    t1.push((5, 2, 9));
    t1.push((5, 3, -1));
    let mut t2: Vec<(usize, usize, i64)> = Vec::new();
    t2.push((0, 2, 1));
    t2.push((1, 3, -1));
    t2.push((2, 0, 1));
    t2.push((3, 1, -1));
    t2.push((4, 4, 9));
    t2.push((4, 5, -1));
    t2.push((5, 4, -1));
    t2.push((5, 5, -9));
    let mut t3: Vec<(usize, usize, i64)> = Vec::new();
    t3.push((0, 3, 1));
    t3.push((1, 2, 1));
    t3.push((2, 1, 1));
    t3.push((3, 0, 1));
    t3.push((4, 4, 1));
    t3.push((4, 5, 9));
    t3.push((5, 4, 9));
    t3.push((5, 5, -1));
    let mut t4: Vec<(usize, usize, i64)> = Vec::new();
    t4.push((0, 4, 1));
    t4.push((1, 5, -1));
    t4.push((2, 2, 1));
    t4.push((3, 3, -1));
    t4.push((4, 0, 1));
    t4.push((5, 1, -1));
    let mut t5: Vec<(usize, usize, i64)> = Vec::new();
    t5.push((0, 5, 1));
    t5.push((1, 4, 1));
    t5.push((2, 3, 1));
    t5.push((3, 2, 1));
    t5.push((4, 1, 1));
    t5.push((5, 0, 1));
    proof {
        assert(t0@ =~= fp6_by(0));
        assert(t1@ =~= fp6_by(1));
        assert(t2@ =~= fp6_by(2));
        assert(t3@ =~= fp6_by(3));
        assert(t4@ =~= fp6_by(4));
        assert(t5@ =~= fp6_by(5));
    }
    let mut t = Vec::new();
    t.push(t0);
    t.push(t1);
    t.push(t2);
    t.push(t3);
    t.push(t4);
    t.push(t5);
    t
}

/// Each row of the `F_p2` table gives a coordinate of `mul2`.
pub proof fn lemma_fp2_table(a: F2, b: F2)
    ensures
        c2(mul2(a, b), 0) == tab2(a, b, 0),
        c2(mul2(a, b), 1) == tab2(a, b, 1),
{
    reveal(mul2);
    reveal_with_fuel(tsum2, 3);
}

pub proof fn lemma_fp6_table_0(a: F6, b: F6)
    ensures c6(mul6(a, b), 0) == tab6(a, b, 0),
{
    reveal(mul2);
    reveal_with_fuel(tsum6, 11);
}

pub proof fn lemma_fp6_table_1(a: F6, b: F6)
    ensures c6(mul6(a, b), 1) == tab6(a, b, 1),
{
    reveal(mul2);
    reveal_with_fuel(tsum6, 11);
}

pub proof fn lemma_fp6_table_2(a: F6, b: F6)
    ensures c6(mul6(a, b), 2) == tab6(a, b, 2),
{
    reveal(mul2);
    reveal_with_fuel(tsum6, 11);
}

pub proof fn lemma_fp6_table_3(a: F6, b: F6)
    ensures c6(mul6(a, b), 3) == tab6(a, b, 3),
{
    reveal(mul2);
    reveal_with_fuel(tsum6, 11);
}

pub proof fn lemma_fp6_table_4(a: F6, b: F6)
    ensures c6(mul6(a, b), 4) == tab6(a, b, 4),
{
    reveal(mul2);
    reveal_with_fuel(tsum6, 11);
}

pub proof fn lemma_fp6_table_5(a: F6, b: F6)
    ensures c6(mul6(a, b), 5) == tab6(a, b, 5),
{
    reveal(mul2);
    reveal_with_fuel(tsum6, 11);
}

/// Each row of the `F_p6` table gives a coordinate of `mul6`.
pub proof fn lemma_fp6_table(a: F6, b: F6, k: int)
    requires 0 <= k < 6,
    ensures c6(mul6(a, b), k) == tab6(a, b, k),
{
    lemma_fp6_table_0(a, b);
    lemma_fp6_table_1(a, b);
    lemma_fp6_table_2(a, b);
    lemma_fp6_table_3(a, b);
    lemma_fp6_table_4(a, b);
    lemma_fp6_table_5(a, b);
}

} // verus!
