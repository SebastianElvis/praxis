//! Sums over the cells: linearity, single terms, the exponents `k_c`, and
//! the one cell of each exponent.
//! Lean: Praxis/Grid.lean, Praxis/Published.lean (`cellList`).
//! Paper: Section 5.1 (the copies `C`).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::field::*;
use crate::proofs::sums::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The facts of `lean_valid` on the grid.
pub open spec fn grid_ok(p: SpecParams) -> bool {
    &&& p.k1 > 0 && p.k2 > 0
    &&& p.n == 2 * m(p)
    &&& p.k1 * p.k2 == m(p)
    &&& p.n > 0
}

pub proof fn lemma_grid_ok(p: SpecParams)
    requires lean_valid(p),
    ensures grid_ok(p),
{
}

/// `k_c = 2 k1 + k_leg` lies in `[0, n)`; V cells have even exponents and
/// E, O cells have the parity of their kind.
pub proof fn lemma_cell_exp_range(p: SpecParams, c: LCell)
    requires grid_ok(p), cell_wf(p, c),
    ensures
        0 <= cell_exp(p, c) < p.n,
        0 <= leg_exp(p, c.leg),
        cell_exp(p, c) == 2 * c.k1 + leg_exp(p, c.leg),
        cell_exp(p, c) % 2 == kind_base(c.leg.kind),
        cell_exp(p, c) == 2 * c.k1 + kind_base(c.leg.kind) + 2 * (p.k1 as int) * c.leg.k2,
{
    let k1 = p.k1 as int;
    let k2 = p.k2 as int;
    assert(0 <= 2 * k1 * c.leg.k2 <= 2 * k1 * (k2 - 1)) by (nonlinear_arith)
        requires 0 <= c.leg.k2 < k2, k1 > 0;
    assert(2 * k1 * (k2 - 1) + 2 * k1 == 2 * (k1 * k2)) by (nonlinear_arith);
    let x = 2 * c.k1 + kind_base(c.leg.kind) + 2 * k1 * c.leg.k2;
    assert(x == (c.k1 + k1 * c.leg.k2) * 2 + kind_base(c.leg.kind)) by (nonlinear_arith)
        requires x == 2 * c.k1 + kind_base(c.leg.kind) + 2 * k1 * c.leg.k2;
    assert(0 <= kind_base(c.leg.kind) < 2);
    lemma_fundamental_div_mod_converse(x, 2, c.k1 + k1 * c.leg.k2, kind_base(c.leg.kind));
}

/// Two E/O cells, or two V cells, with the same exponent are equal.
pub proof fn lemma_cell_unique(p: SpecParams, c1: LCell, c2: LCell)
    requires
        grid_ok(p), cell_wf(p, c1), cell_wf(p, c2),
        is_u_cell(c1) == is_u_cell(c2),
        cell_exp(p, c1) == cell_exp(p, c2),
    ensures c1 == c2,
{
    lemma_cell_exp_range(p, c1);
    lemma_cell_exp_range(p, c2);
    let k1 = p.k1 as int;
    let r1 = 2 * c1.k1 + kind_base(c1.leg.kind);
    let r2 = 2 * c2.k1 + kind_base(c2.leg.kind);
    let x = cell_exp(p, c1);
    assert(x == c1.leg.k2 * (2 * k1) + r1) by (nonlinear_arith) requires x == r1 + 2 * k1 * c1.leg.k2;
    assert(x == c2.leg.k2 * (2 * k1) + r2) by (nonlinear_arith) requires x == r2 + 2 * k1 * c2.leg.k2;
    assert(r1 == c1.k1 * 2 + kind_base(c1.leg.kind));
    assert(r2 == c2.k1 * 2 + kind_base(c2.leg.kind));
    lemma_fundamental_div_mod_converse(x, 2 * k1, c1.leg.k2, r1);
    lemma_fundamental_div_mod_converse(x, 2 * k1, c2.leg.k2, r2);
    lemma_fundamental_div_mod_converse(r1, 2, c1.k1, kind_base(c1.leg.kind));
    lemma_fundamental_div_mod_converse(r2, 2, c2.k1, kind_base(c2.leg.kind));
    assert(c1.leg.kind == c2.leg.kind);
}

/// The E/O cell of exponent `k`.
pub open spec fn u_cell_at(p: SpecParams, k: int) -> LCell {
    LCell { k1: (k % (2 * p.k1 as int)) / 2, leg: LLeg { kind: k % 2, k2: k / (2 * p.k1 as int) } }
}

/// The V cell of an even exponent `k`.
pub open spec fn v_cell_at(p: SpecParams, k: int) -> LCell {
    LCell { k1: (k % (2 * p.k1 as int)) / 2, leg: LLeg { kind: KIND_V(), k2: k / (2 * p.k1 as int) } }
}

/// Every exponent in `[0, n)` has an E/O cell; every even one has a V cell.
pub proof fn lemma_cell_at(p: SpecParams, k: int)
    requires grid_ok(p), 0 <= k < p.n,
    ensures
        cell_wf(p, u_cell_at(p, k)), is_u_cell(u_cell_at(p, k)), cell_exp(p, u_cell_at(p, k)) == k,
        k % 2 == 0 ==> cell_wf(p, v_cell_at(p, k)) && !is_u_cell(v_cell_at(p, k)) && cell_exp(p, v_cell_at(p, k)) == k,
{
    let k1 = p.k1 as int;
    let k2 = p.k2 as int;
    let d = 2 * k1;
    lemma_fundamental_div_mod(k, d);
    lemma_mod_pos_bound(k, d);
    lemma_div_pos_is_pos(k, d);
    let r = k % d;
    let h = k / d;
    assert(k < d * k2) by (nonlinear_arith) requires k < p.n, p.n == 2 * m(p), k1 * k2 == m(p), d == 2 * k1;
    lemma_multiply_divide_lt(k, d, k2);
    lemma_fundamental_div_mod(r, 2);
    lemma_mod_pos_bound(r, 2);
    lemma_div_pos_is_pos(r, 2);
    // r % 2 == k % 2, as d is even.
    assert(k == 2 * (k1 * h + r / 2) + r % 2) by (nonlinear_arith) requires k == d * h + r, r == 2 * (r / 2) + r % 2, d == 2 * k1;
    lemma_fundamental_div_mod_converse(k, 2, k1 * h + r / 2, r % 2);
    assert(r / 2 < k1) by {
        assert(2 * (r / 2) <= r);
    }
    let c = u_cell_at(p, k);
    assert(leg_exp(p, c.leg) == kind_base(k % 2) + 2 * k1 * h);
    assert(kind_base(k % 2) == k % 2);
    assert(2 * k1 * h == d * h) by (nonlinear_arith) requires d == 2 * k1;
    if k % 2 == 0 {
        let cv = v_cell_at(p, k);
        assert(leg_exp(p, cv.leg) == 2 * k1 * h);
    }
}

/// A cell sum depends on its terms on the cells mod q only.
pub proof fn lemma_cs_mod(p: SpecParams, f: spec_fn(LCell) -> int, g: spec_fn(LCell) -> int)
    requires
        p.k1 > 0, p.k2 > 0,
        forall|c: LCell| cell_wf(p, c) ==> #[trigger] f(c) % Q() == g(c) % Q(),
    ensures cell_sum(p, f) == cell_sum(p, g),
{
    lemma_lean_cell_bij(p);
    let fi = |id: int| f(lean_cell_of_id(p, id));
    let gi = |id: int| g(lean_cell_of_id(p, id));
    assert forall|id: int| 0 <= id < n_cells(p) implies #[trigger] fi(id) % Q() == gi(id) % Q() by {
        assert(cell_wf(p, lean_cell_of_id(p, id)));
    }
    lemma_fsum_mod(n_cells(p), fi, gi);
}

/// `cs(h) = cs(f) + cs(g)` for `h = f + g` on the cells.
pub proof fn lemma_cs_add(p: SpecParams, f: spec_fn(LCell) -> int, g: spec_fn(LCell) -> int, h: spec_fn(LCell) -> int)
    requires
        p.k1 > 0, p.k2 > 0,
        forall|c: LCell| cell_wf(p, c) ==> #[trigger] h(c) % Q() == (f(c) + g(c)) % Q(),
    ensures cell_sum(p, h) == fadd(cell_sum(p, f), cell_sum(p, g)),
{
    lemma_lean_cell_bij(p);
    let fi = |id: int| f(lean_cell_of_id(p, id));
    let gi = |id: int| g(lean_cell_of_id(p, id));
    let hi = |id: int| h(lean_cell_of_id(p, id));
    assert forall|id: int| 0 <= id < n_cells(p) implies #[trigger] hi(id) % Q() == (fi(id) + gi(id)) % Q() by {
        assert(cell_wf(p, lean_cell_of_id(p, id)));
    }
    lemma_fsum_add(n_cells(p), fi, gi, hi);
}

/// `cs(h) = cs(f) - cs(g)` for `h = f - g` on the cells.
pub proof fn lemma_cs_sub(p: SpecParams, f: spec_fn(LCell) -> int, g: spec_fn(LCell) -> int, h: spec_fn(LCell) -> int)
    requires
        p.k1 > 0, p.k2 > 0,
        forall|c: LCell| cell_wf(p, c) ==> #[trigger] h(c) % Q() == (f(c) - g(c)) % Q(),
    ensures cell_sum(p, h) == fsub(cell_sum(p, f), cell_sum(p, g)),
{
    lemma_lean_cell_bij(p);
    let fi = |id: int| f(lean_cell_of_id(p, id));
    let gi = |id: int| g(lean_cell_of_id(p, id));
    let hi = |id: int| h(lean_cell_of_id(p, id));
    assert forall|id: int| 0 <= id < n_cells(p) implies #[trigger] hi(id) % Q() == (fi(id) - gi(id)) % Q() by {
        assert(cell_wf(p, lean_cell_of_id(p, id)));
    }
    lemma_fsum_sub(n_cells(p), fi, gi, hi);
}

/// `cs(h) = k cs(f)` for `h = k f` on the cells.
pub proof fn lemma_cs_scale(p: SpecParams, k: int, f: spec_fn(LCell) -> int, h: spec_fn(LCell) -> int)
    requires
        p.k1 > 0, p.k2 > 0,
        forall|c: LCell| cell_wf(p, c) ==> #[trigger] h(c) % Q() == (k * f(c)) % Q(),
    ensures cell_sum(p, h) == fmul(k, cell_sum(p, f)),
{
    lemma_lean_cell_bij(p);
    let fi = |id: int| f(lean_cell_of_id(p, id));
    let hi = |id: int| h(lean_cell_of_id(p, id));
    assert forall|id: int| 0 <= id < n_cells(p) implies #[trigger] hi(id) % Q() == (k * fi(id)) % Q() by {
        assert(cell_wf(p, lean_cell_of_id(p, id)));
    }
    lemma_fsum_scale(n_cells(p), k, fi, hi);
}

/// A cell sum whose terms vanish except at `c0` is the term at `c0`.
pub proof fn lemma_cs_single(p: SpecParams, c0: LCell, f: spec_fn(LCell) -> int)
    requires
        p.k1 > 0, p.k2 > 0,
        cell_wf(p, c0),
        forall|c: LCell| cell_wf(p, c) && c != c0 ==> #[trigger] f(c) % Q() == 0,
    ensures cell_sum(p, f) == f(c0) % Q(),
{
    lemma_lean_cell_bij(p);
    let fi = |id: int| f(lean_cell_of_id(p, id));
    let id0 = lean_cell_id(p, c0);
    assert forall|id: int| 0 <= id < n_cells(p) && id != id0 implies #[trigger] fi(id) % Q() == 0 by {
        let c = lean_cell_of_id(p, id);
        assert(cell_wf(p, c));
        if c == c0 {
            assert(lean_cell_id(p, c) == id);
        }
    }
    lemma_fsum_single(n_cells(p), id0, fi);
}

/// A sum over cells of zeros is 0.
pub proof fn lemma_cs_zero(p: SpecParams, f: spec_fn(LCell) -> int)
    requires
        p.k1 > 0, p.k2 > 0,
        forall|c: LCell| cell_wf(p, c) ==> #[trigger] f(c) % Q() == 0,
    ensures cell_sum(p, f) == 0,
{
    lemma_lean_cell_bij(p);
    let fi = |id: int| f(lean_cell_of_id(p, id));
    assert forall|id: int| 0 <= id < n_cells(p) implies #[trigger] fi(id) % Q() == 0 by {
        assert(cell_wf(p, lean_cell_of_id(p, id)));
    }
    lemma_fsum_zero(n_cells(p), fi);
}

/// `sum_{i < n} cs(F(i, .)) = cs(sum_{i < n} F(., c))`.
pub proof fn lemma_cs_swap(p: SpecParams, n: nat, ff: spec_fn(int, LCell) -> int)
    ensures fsum(n, |i: int| cell_sum(p, |c: LCell| ff(i, c))) == cell_sum(p, |c: LCell| fsum(n, |i: int| ff(i, c))),
{
    let g = |i: int, id: int| ff(i, lean_cell_of_id(p, id));
    lemma_fsum_swap(n, n_cells(p), g);
    let x1 = |i: int| fsum(n_cells(p), |id: int| g(i, id));
    let x2 = |i: int| cell_sum(p, |c: LCell| ff(i, c));
    assert forall|i: int| #[trigger] x1(i) == x2(i) by {
        assert((|id: int| g(i, id)) =~= (|id: int| (|c: LCell| ff(i, c))(lean_cell_of_id(p, id))));
    }
    assert(x1 =~= x2);
    let y1 = |id: int| fsum(n, |i: int| g(i, id));
    let y2 = |id: int| (|c: LCell| fsum(n, |i: int| ff(i, c)))(lean_cell_of_id(p, id));
    assert forall|id: int| #[trigger] y1(id) == y2(id) by {
        assert((|i: int| g(i, id)) =~= (|i: int| ff(i, lean_cell_of_id(p, id))));
    }
    assert(y1 =~= y2);
}

/// `sum_{i < n} cs([P(c), k_c = i] w(c)) y(i) = cs([P(c)] w(c) y(k_c))`.
pub proof fn lemma_cs_exp_collapse(p: SpecParams, pr: spec_fn(LCell) -> bool, w: spec_fn(LCell) -> int, y: spec_fn(int) -> int)
    requires grid_ok(p),
    ensures
        fsum(p.n, |i: int| fmul(cell_sum(p, |c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int }), y(i)))
            == cell_sum(p, |c: LCell| if pr(c) { fmul(w(c), y(cell_exp(p, c))) } else { 0int }),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let ff = |i: int, c: LCell| if pr(c) && cell_exp(p, c) == i { fmul(w(c), y(i)) } else { 0int };
    let t1 = |i: int| fmul(cell_sum(p, |c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int }), y(i));
    let t2 = |i: int| cell_sum(p, |c: LCell| ff(i, c));
    assert forall|i: int| 0 <= i < p.n implies #[trigger] t1(i) == t2(i) by {
        let f0 = |c: LCell| if pr(c) && cell_exp(p, c) == i { w(c) } else { 0int };
        let h0 = |c: LCell| ff(i, c);
        assert forall|c: LCell| cell_wf(p, c) implies #[trigger] h0(c) % Q() == (y(i) * f0(c)) % Q() by {
            if pr(c) && cell_exp(p, c) == i {
                lemma_canon_ops(w(c), y(i));
                lemma_canon_mod(fmul(w(c), y(i)));
                assert(w(c) * y(i) == y(i) * w(c)) by (nonlinear_arith);
                assert(h0(c) == fmul(w(c), y(i)));
                assert(f0(c) == w(c));
            } else {
                assert(h0(c) == 0);
                assert(f0(c) == 0);
                assert(y(i) * 0 == 0);
            }
        }
        lemma_cs_scale(p, y(i), f0, h0);
        assert(cell_sum(p, f0) * y(i) == y(i) * cell_sum(p, f0)) by (nonlinear_arith);
    }
    lemma_fsum_ext(p.n, t1, t2);
    lemma_cs_swap(p, p.n, ff);
    let fin = |c: LCell| if pr(c) { fmul(w(c), y(cell_exp(p, c))) } else { 0int };
    let mid = |c: LCell| fsum(p.n, |i: int| ff(i, c));
    assert forall|c: LCell| cell_wf(p, c) implies #[trigger] mid(c) % Q() == fin(c) % Q() by {
        lemma_cell_exp_range(p, c);
        let fc = |i: int| ff(i, c);
        assert forall|i: int| 0 <= i < p.n && i != cell_exp(p, c) implies #[trigger] fc(i) % Q() == 0 by {}
        lemma_fsum_single(p.n, cell_exp(p, c), fc);
        assert(fc =~= (|i: int| ff(i, c)));
        lemma_eqm_mod(fin(c));
    }
    lemma_cs_mod(p, mid, fin);
}

} // verus!
