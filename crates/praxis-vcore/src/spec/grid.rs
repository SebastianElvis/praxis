//! The grid of copies: legs, cells, exponents, the key cell.
//! Lean: Praxis/Grid.lean, Praxis/Published.lean (`legList`, `cellList`).
//! Paper: Section 5.1, Figure 5. Rust: weights.rs (`Grid`).
//!
//! Lean names a cell by `(k1, (kind, k2))`. Rust names it by an id:
//! `leg = kind K2 + k2` and `cell = leg K1 + k1`. Kinds: E = 0, O = 1, V = 2.
use crate::spec::params::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// Kind E. Lean: `LegKind.E`. Rust: `KIND_E`.
pub open spec fn KIND_E() -> int { 0 }

/// Kind O. Lean: `LegKind.O`. Rust: `KIND_O`.
pub open spec fn KIND_O() -> int { 1 }

/// Kind V. Lean: `LegKind.V`. Rust: `KIND_V`.
pub open spec fn KIND_V() -> int { 2 }

/// A right leg `(kind, k2)`. Lean: `Praxis.Leg = LegKind × Fin K2` (Praxis/Grid.lean).
pub struct LLeg {
    pub kind: int,
    pub k2: int,
}

/// A cell `(k1, leg)`. Lean: `Praxis.Cell = Fin K1 × Leg` (Praxis/Grid.lean).
/// Paper: the copies `c = (k1, leg) ∈ C` (Section 5.1).
pub struct LCell {
    pub k1: int,
    pub leg: LLeg,
}

/// The leg is in range. Lean: the `Fin` bounds of `Leg`.
pub open spec fn leg_wf(p: SpecParams, l: LLeg) -> bool {
    0 <= l.kind < 3 && 0 <= l.k2 < p.k2
}

/// The cell is in range. Lean: the `Fin` bounds of `Cell`.
pub open spec fn cell_wf(p: SpecParams, c: LCell) -> bool {
    0 <= c.k1 < p.k1 && leg_wf(p, c.leg)
}

/// 1 for kind O, else 0. Lean: `LegKind.base` (Praxis/Grid.lean).
pub open spec fn kind_base(kind: int) -> int {
    if kind == KIND_O() { 1 } else { 0 }
}

/// `k_leg = base(kind) + 2 K1 k2`. Lean: `Praxis.legExp` (Praxis/Grid.lean).
/// Paper: `k_leg` (Section 5.1). Rust: `Grid::k_leg`.
pub open spec fn leg_exp(p: SpecParams, l: LLeg) -> int {
    kind_base(l.kind) + 2 * p.k1 * l.k2
}

/// `k_c = 2 k1 + k_leg`. Lean: `Praxis.cellExp` (Praxis/Grid.lean).
/// Paper: `k_c` (Section 5.1). Rust: `Grid::k_c`.
pub open spec fn cell_exp(p: SpecParams, c: LCell) -> int {
    2 * c.k1 + leg_exp(p, c.leg)
}

/// E and O cells are the copies of `U`. Lean: `Praxis.IsUCell` (Praxis/Grid.lean).
/// Rust: `Grid::is_u`.
pub open spec fn is_u_cell(c: LCell) -> bool {
    c.leg.kind != KIND_V()
}

/// The key cell `(0, (E, 0))`. Lean: `Praxis.IsKeyCell` (Praxis/Grid.lean).
/// Paper: `c_key` (Section 5.1). Rust: cell id 0.
pub open spec fn is_key_cell(c: LCell) -> bool {
    c.k1 == 0 && c.leg.kind == KIND_E() && c.leg.k2 == 0
}

/// Lean: `Praxis.keyCell` (Praxis/Grid.lean). Paper: `c_key`.
pub open spec fn key_cell() -> LCell {
    LCell { k1: 0, leg: LLeg { kind: 0, k2: 0 } }
}

/// The index of a leg in Lean's `legList` (kind first, then `k2`).
/// It equals the Rust leg id `kind K2 + k2`.
/// Lean: position in `Praxis.legList` (Praxis/Published.lean).
/// Rust: the `leg` index of `Grid` (`kind = leg / K2`).
pub open spec fn leg_id(p: SpecParams, l: LLeg) -> int {
    l.kind * p.k2 + l.k2
}

/// The leg of a leg id. Inverse of `leg_id`.
pub open spec fn leg_of_id(p: SpecParams, id: int) -> LLeg {
    LLeg { kind: id / (p.k2 as int), k2: id % (p.k2 as int) }
}

/// The index of a cell in Lean's `cellList` (`k1` first, then the leg).
/// Lean: position in `Praxis.cellList` (Praxis/Published.lean).
pub open spec fn lean_cell_id(p: SpecParams, c: LCell) -> int {
    c.k1 * (n_legs(p) as int) + leg_id(p, c.leg)
}

/// The cell at a position of Lean's `cellList`. Inverse of `lean_cell_id`.
pub open spec fn lean_cell_of_id(p: SpecParams, id: int) -> LCell {
    LCell { k1: id / (n_legs(p) as int), leg: leg_of_id(p, id % (n_legs(p) as int)) }
}

/// Rust: `Grid::kind`.
pub open spec fn rust_kind(p: SpecParams, leg: int) -> int {
    leg / (p.k2 as int)
}

/// Rust: `Grid::k_leg`.
pub open spec fn rust_k_leg(p: SpecParams, leg: int) -> int {
    2 * p.k1 * (leg % (p.k2 as int)) + (if rust_kind(p, leg) == KIND_O() { 1int } else { 0int })
}

/// Rust: `Grid::cell` (`leg K1 + k1`).
pub open spec fn rust_cell(p: SpecParams, k1: int, leg: int) -> int {
    leg * p.k1 + k1
}

/// Rust: `Grid::split(c).0`.
pub open spec fn rust_split_k1(p: SpecParams, c: int) -> int {
    c % (p.k1 as int)
}

/// Rust: `Grid::split(c).1`.
pub open spec fn rust_split_leg(p: SpecParams, c: int) -> int {
    c / (p.k1 as int)
}

/// Rust: `Grid::k_c`.
pub open spec fn rust_k_c(p: SpecParams, c: int) -> int {
    2 * rust_split_k1(p, c) + rust_k_leg(p, rust_split_leg(p, c))
}

/// Rust: `Grid::is_u`.
pub open spec fn rust_is_u(p: SpecParams, c: int) -> bool {
    rust_kind(p, rust_split_leg(p, c)) != KIND_V()
}

/// The map from Lean cells to Rust cell ids.
pub open spec fn rust_cell_of(p: SpecParams, c: LCell) -> int {
    rust_cell(p, c.k1, leg_id(p, c.leg))
}

/// The map from Rust cell ids to Lean cells. Inverse of `rust_cell_of`.
pub open spec fn cell_of_rust(p: SpecParams, c: int) -> LCell {
    LCell { k1: rust_split_k1(p, c), leg: leg_of_id(p, rust_split_leg(p, c)) }
}

proof fn lemma_div_mod_of(x: int, d: int, a: int, b: int)
    requires
        0 < d,
        0 <= b < d,
        x == a * d + b,
    ensures
        x / d == a,
        x % d == b,
{
    lemma_fundamental_div_mod_converse(x, d, a, b);
}

/// `leg_id` and `leg_of_id` are inverse bijections between legs and `[0, 3 K2)`.
pub proof fn lemma_leg_id_bij(p: SpecParams)
    requires
        p.k2 > 0,
    ensures
        forall|l: LLeg| #[trigger] leg_wf(p, l) ==> leg_of_id(p, leg_id(p, l)) == l && 0 <= leg_id(p, l) < n_legs(p),
        forall|id: int| 0 <= id < n_legs(p) ==> leg_wf(p, #[trigger] leg_of_id(p, id)) && leg_id(p, leg_of_id(p, id)) == id,
{
    let k2 = p.k2 as int;
    assert forall|l: LLeg| #[trigger] leg_wf(p, l) implies leg_of_id(p, leg_id(p, l)) == l && 0 <= leg_id(p, l) < n_legs(p) by {
        lemma_div_mod_of(l.kind * k2 + l.k2, k2, l.kind, l.k2);
        assert(l.kind * k2 <= 2 * k2) by (nonlinear_arith) requires 0 <= l.kind < 3, k2 > 0;
        assert(l.kind * k2 >= 0) by (nonlinear_arith) requires 0 <= l.kind, k2 > 0;
    }
    assert forall|id: int| 0 <= id < n_legs(p) implies leg_wf(p, #[trigger] leg_of_id(p, id)) && leg_id(p, leg_of_id(p, id)) == id by {
        lemma_fundamental_div_mod(id, k2);
        lemma_mod_pos_bound(id, k2);
        lemma_div_pos_is_pos(id, k2);
        lemma_multiply_divide_lt(id, k2, 3);
        assert(k2 * (id / k2) == (id / k2) * k2) by (nonlinear_arith);
    }
}

/// `rust_cell_of` and `cell_of_rust` are inverse bijections between Lean
/// cells and Rust cell ids `[0, n_cells)`. They keep `k_c`, the kind, and
/// the key cell.
pub proof fn lemma_rust_cell_bij(p: SpecParams)
    requires
        p.k1 > 0,
        p.k2 > 0,
    ensures
        forall|c: LCell| #[trigger] cell_wf(p, c) ==> {
            &&& cell_of_rust(p, rust_cell_of(p, c)) == c
            &&& 0 <= rust_cell_of(p, c) < n_cells(p)
            &&& rust_k_c(p, rust_cell_of(p, c)) == cell_exp(p, c)
            &&& rust_is_u(p, rust_cell_of(p, c)) == is_u_cell(c)
        },
        forall|id: int| 0 <= id < n_cells(p) ==> cell_wf(p, #[trigger] cell_of_rust(p, id)) && rust_cell_of(p, cell_of_rust(p, id)) == id,
        rust_cell_of(p, key_cell()) == 0,
{
    lemma_leg_id_bij(p);
    let k1 = p.k1 as int;
    let nl = n_legs(p) as int;
    assert forall|c: LCell| #[trigger] cell_wf(p, c) implies {
        &&& cell_of_rust(p, rust_cell_of(p, c)) == c
        &&& 0 <= rust_cell_of(p, c) < n_cells(p)
        &&& rust_k_c(p, rust_cell_of(p, c)) == cell_exp(p, c)
        &&& rust_is_u(p, rust_cell_of(p, c)) == is_u_cell(c)
    } by {
        assert(leg_wf(p, c.leg));
        let l = leg_id(p, c.leg);
        lemma_div_mod_of(l * k1 + c.k1, k1, l, c.k1);
        assert(0 <= l * k1 + c.k1 < nl * k1) by (nonlinear_arith) requires 0 <= l < nl, 0 <= c.k1 < k1;
        assert(nl * k1 == n_cells(p)) by (nonlinear_arith) requires nl == n_legs(p), k1 == p.k1;
    }
    assert forall|id: int| 0 <= id < n_cells(p) implies cell_wf(p, #[trigger] cell_of_rust(p, id)) && rust_cell_of(p, cell_of_rust(p, id)) == id by {
        lemma_fundamental_div_mod(id, k1);
        lemma_mod_pos_bound(id, k1);
        lemma_div_pos_is_pos(id, k1);
        assert(id < k1 * nl) by (nonlinear_arith) requires id < n_cells(p), nl == n_legs(p), k1 == p.k1;
        lemma_multiply_divide_lt(id, k1, nl);
        assert(k1 * (id / k1) == (id / k1) * k1) by (nonlinear_arith);
    }
    assert(leg_wf(p, key_cell().leg));
    assert(0 * (p.k2 as int) + 0 == 0);
    assert(0 * k1 + 0 == 0);
    assert(leg_id(p, key_cell().leg) == 0 * (p.k2 as int) + 0);
}

/// `lean_cell_id` and `lean_cell_of_id` are inverse bijections between Lean
/// cells and `[0, n_cells)`. Sums over cells in this spec run over these ids.
pub proof fn lemma_lean_cell_bij(p: SpecParams)
    requires
        p.k1 > 0,
        p.k2 > 0,
    ensures
        forall|c: LCell| #[trigger] cell_wf(p, c) ==> lean_cell_of_id(p, lean_cell_id(p, c)) == c && 0 <= lean_cell_id(p, c) < n_cells(p),
        forall|id: int| 0 <= id < n_cells(p) ==> cell_wf(p, #[trigger] lean_cell_of_id(p, id)) && lean_cell_id(p, lean_cell_of_id(p, id)) == id,
{
    lemma_leg_id_bij(p);
    let k1 = p.k1 as int;
    let nl = n_legs(p) as int;
    assert forall|c: LCell| #[trigger] cell_wf(p, c) implies lean_cell_of_id(p, lean_cell_id(p, c)) == c && 0 <= lean_cell_id(p, c) < n_cells(p) by {
        assert(leg_wf(p, c.leg));
        let l = leg_id(p, c.leg);
        lemma_div_mod_of(c.k1 * nl + l, nl, c.k1, l);
        assert(0 <= c.k1 * nl + l < k1 * nl) by (nonlinear_arith) requires 0 <= l < nl, 0 <= c.k1 < k1;
    }
    assert forall|id: int| 0 <= id < n_cells(p) implies cell_wf(p, #[trigger] lean_cell_of_id(p, id)) && lean_cell_id(p, lean_cell_of_id(p, id)) == id by {
        lemma_fundamental_div_mod(id, nl);
        lemma_mod_pos_bound(id, nl);
        lemma_div_pos_is_pos(id, nl);
        lemma_multiply_divide_lt(id, nl, k1);
        assert(nl * (id / nl) == (id / nl) * nl) by (nonlinear_arith);
    }
}

} // verus!
