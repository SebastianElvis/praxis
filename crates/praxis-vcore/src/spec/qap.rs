//! The QAP of a system: evaluation points, the values table, `A_i`, `B_i`,
//! `Z`, `Z0`, `L_rho`, allowed remainders, and the quotient relations.
//! Lean: Praxis/QAP.lean, Praxis/Domain.lean, Praxis/Relation.lean,
//! Praxis/Algebra/Definitions/Relation.lean.
//! Paper: Definition 4.6, Lemma 4.7, Equation (4), Section 4.4.
//! Rust: qap.rs, domain.rs.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::ties::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// One constraint `sum_f <left_f, x> <right_f, x> = x_0 <linear, x>`.
/// Lean: `Praxis.Algebra.Gate` (Praxis/Algebra/Definitions/Relation.lean).
/// Paper: a constraint of a BQS (Section 4.1). Rust: `praxis_bqs::Constraint`
/// (`products[f].a`, `products[f].b`, `c`).
pub struct SpecGate {
    pub products: nat,
    pub left: spec_fn(int) -> Seq<int>,
    pub right: spec_fn(int) -> Seq<int>,
    pub linear: Seq<int>,
}

/// A system: `n_c` constraints. Lean: `Praxis.Relation` (Praxis/Relation.lean).
/// Rust: `praxis_bqs::System`.
pub type SpecSystem = spec_fn(int) -> SpecGate;

/// Every constraint has at most `nu - 1` products.
/// Lean: `Praxis.InShape` (Praxis/Relation.lean). Rust: `Shape::max_products`.
pub open spec fn in_shape(p: SpecParams, s: SpecSystem) -> bool {
    forall|t: int| 0 <= t < p.n_c ==> #[trigger] s(t).products <= products_max(p)
}

/// `x` is a witness: `x_0 = 1`, Boolean, and every constraint holds.
/// Lean: `Praxis.Algebra.Sat` (Praxis/Algebra/Definitions/Relation.lean).
/// Rust: `System::is_witness`.
pub open spec fn is_witness(p: SpecParams, s: SpecSystem, x: Seq<int>) -> bool {
    &&& x.len() == p.n_vars + 1
    &&& x[0] == 1
    &&& forall|i: int| 1 <= i <= p.n_vars ==> #[trigger] x[i] == 0 || x[i] == 1
    &&& forall|t: int| 0 <= t < p.n_c ==>
        fsum(#[trigger] s(t).products, |f: int| fmul(dot((s(t).left)(f), x), dot((s(t).right)(f), x)))
            == fmul(x[0], dot(s(t).linear, x))
}

/// An index of an evaluation point: `d_i`, `rho`, or the gate point `(t, j)`.
/// Lean: `Praxis.QAPIndex` (Praxis/QAP.lean).
pub enum QapIndex {
    Col(int),
    Rho,
    Gate(int, int),
}

/// The evaluation points. `place(t, j)` is the role of `delta_t mu^j`:
/// `Some(f)` for product `f`, `None` for the linear point `p'_t`.
/// Lean: `Praxis.RowPoints` (Praxis/Domain.lean). Paper: Definition 4.6.
/// Rust: positions of `BitRevDomain` (see `rust_row_points`).
pub struct RowPoints {
    pub col_pt: Seq<int>,
    pub rho: int,
    pub delta: Seq<int>,
    pub mu: int,
    pub place: spec_fn(int, int) -> Option<int>,
}

/// `delta_t mu^j`. Lean: `RowPoints.gatePoint` (Praxis/Domain.lean).
/// Paper: the coset `K_t = delta_t <mu>` (Definition 4.6).
pub open spec fn gate_point(pts: RowPoints, t: int, j: int) -> int {
    fmul(pts.delta[t], fpow(pts.mu, j as nat))
}

/// The point of an index. Lean: `RowPoints.point` (Praxis/Domain.lean).
pub open spec fn point(pts: RowPoints, k: QapIndex) -> int {
    match k {
        QapIndex::Col(i) => pts.col_pt[i],
        QapIndex::Rho => pts.rho,
        QapIndex::Gate(t, j) => gate_point(pts, t, j),
    }
}

/// Lean's order of `QAPIndex` (`Fin (N+1) ⊕ (Unit ⊕ (Fin n_c × Fin U))`):
/// `d_0..d_N`, then `rho`, then `(t, j)` with `t` first.
pub open spec fn qap_index_of(p: SpecParams, k: int) -> QapIndex {
    if k <= p.n_vars { QapIndex::Col(k) }
    else if k == p.n_vars + 1 { QapIndex::Rho }
    else { QapIndex::Gate((k - p.n_vars - 2) / (p.nu as int), (k - p.n_vars - 2) % (p.nu as int)) }
}

/// All `D` points in Lean's index order.
/// Lean: `RowPoints.point` over `QAPIndex`. Paper: the set `P` (Definition 4.6).
pub open spec fn point_seq(p: SpecParams, pts: RowPoints) -> Seq<int> {
    Seq::new(d_pts(p), |k: int| point(pts, qap_index_of(p, k)))
}

/// `place(t, .)` is a bijection `[0, nu) -> Option([0, nu - 1))`.
/// Lean: `place : Fin n_c → (Fin U ≃ Option (Fin productsMax))`.
pub open spec fn place_ok(p: SpecParams, pts: RowPoints) -> bool {
    &&& forall|t: int, j: int| 0 <= t < p.n_c && 0 <= j < p.nu ==> match #[trigger] (pts.place)(t, j) {
        Some(f) => 0 <= f < products_max(p),
        None => true,
    }
    &&& forall|t: int, a: int, b: int| 0 <= t < p.n_c && 0 <= a < p.nu && 0 <= b < p.nu && a != b ==>
        #[trigger] (pts.place)(t, a) != #[trigger] (pts.place)(t, b)
}

/// Admissible points: `mu` of order `nu`, distinct cosets, distinct points.
/// Lean: `RowPoints.Admissible` (Praxis/Domain.lean). Paper: Definition 4.6.
/// Rust: the bit-reversed domain `H` (domain.rs).
pub open spec fn admissible(p: SpecParams, pts: RowPoints) -> bool {
    &&& pts.col_pt.len() == p.n_vars + 1
    &&& pts.delta.len() == p.n_c
    &&& has_order(pts.mu, p.nu)
    &&& distinct(Seq::new(p.n_c, |t: int| fpow(pts.delta[t], p.nu)))
    &&& distinct(point_seq(p, pts))
    &&& place_ok(p, pts)
}

/// `Z0(X) = (X - rho) prod_j (X - d_j)`.
/// Lean: `Praxis.z0Poly`, `RowPoints.Z0` (Praxis/QAP.lean, Praxis/Domain.lean).
/// Paper: `Z_0` (Definition 4.6). Rust: `Qap::z0` (its values).
pub open spec fn z0_poly(pts: RowPoints) -> Seq<int> {
    vanish(pts.col_pt.push(pts.rho))
}

/// `Z(X) = prod_{p in P, p != rho} (X - p)`.
/// Lean: `Praxis.zPoly`, `RowPoints.Z` (Praxis/QAP.lean, Praxis/Domain.lean).
/// Paper: `Z` (Definition 4.6). Rust: `Qap::z` (its values).
pub open spec fn z_poly(p: SpecParams, pts: RowPoints) -> Seq<int> {
    let s = point_seq(p, pts);
    vanish(s.take(p.n_vars + 1int) + s.skip(p.n_vars + 2int))
}

/// The values of `(A_i, B_i)` at a gate point, from the role of the point.
/// `None` (linear point `p'_t`): `(Z0(p) e0_i, -linear_i)`.
/// `Some(f)`, `f < F_t`: `(Z0(p) left_f,i, right_f,i)`. Else `(0, 0)`.
/// Lean: `Praxis.gateVals` (Praxis/QAP.lean). Paper: the table of Definition 4.6.
/// Rust: `Qap::ab_at`, `Qap::witness_values` (products at `t nu + f`, then `p'_t`).
pub open spec fn gate_vals(pl: Option<int>, g: SpecGate, z0d: int, i: int) -> (int, int) {
    match pl {
        None => (fmul(z0d, coef(e0(1), i)), fneg(coef(g.linear, i))),
        Some(f) => if 0 <= f < g.products {
            (fmul(z0d, coef((g.left)(f), i)), coef((g.right)(f), i) % Q())
        } else {
            (0, 0)
        },
    }
}

/// The value of `A_i` at the point of index `k` (the table of Definition 4.6).
/// Lean: `RowPoints.aVal` (Praxis/Domain.lean). Paper: Definition 4.6.
/// Rust: `Qap::ab_at` (the `a` accumulator), `Qap::witness_values` (`av`).
pub open spec fn a_val(p: SpecParams, pts: RowPoints, s: SpecSystem, i: int, k: QapIndex) -> int {
    match k {
        QapIndex::Col(j) => if j == 0 { 0 } else if i == j { 1 } else if i == 0 { Q() - 1 } else { 0 },
        QapIndex::Rho => coef(e0(1), i),
        QapIndex::Gate(t, j) => gate_vals((pts.place)(t, j), s(t), peval(z0_poly(pts), gate_point(pts, t, j)), i).0,
    }
}

/// The value of `B_i` at the point of index `k`.
/// Lean: `RowPoints.bVal` (Praxis/Domain.lean). Paper: Definition 4.6.
/// Rust: `Qap::ab_at` (`b`), `Qap::witness_values` (`bv`).
pub open spec fn b_val(p: SpecParams, pts: RowPoints, s: SpecSystem, i: int, k: QapIndex) -> int {
    match k {
        QapIndex::Col(j) => if i == j { 1 } else { 0 },
        QapIndex::Rho => coef(e0(1), i),
        QapIndex::Gate(t, j) => gate_vals((pts.place)(t, j), s(t), peval(z0_poly(pts), gate_point(pts, t, j)), i).1,
    }
}

/// `f` has degree below `bound` and takes the value `vals[k]` at `xs[k]`.
/// Lean: the `natDegree` and `eval` fields of `ValidQAP` (Praxis/QAP.lean),
/// and `Lagrange.interpolate` (Mathlib). Paper: "the polynomial of degree
/// below D with these values" (Definition 4.6).
pub open spec fn is_interp(f: Seq<int>, xs: Seq<int>, vals: Seq<int>, bound: nat) -> bool {
    &&& f.len() <= bound
    &&& xs.len() == vals.len()
    &&& forall|k: int| 0 <= k < xs.len() ==> #[trigger] peval(f, xs[k]) == vals[k] % Q()
}

/// The interpolant of degree below `D` through `(xs[k], vals[k])`.
/// Lean: `RowPoints.interp` (Praxis/Domain.lean). Rust: `BitRevDomain::interpolate_prefix`.
pub open spec fn interp(p: SpecParams, xs: Seq<int>, vals: Seq<int>) -> Seq<int> {
    choose|f: Seq<int>| is_interp(f, xs, vals, d_pts(p))
}

/// The values of `A_i` on all points, in Lean's index order.
pub open spec fn a_vals(p: SpecParams, pts: RowPoints, s: SpecSystem, i: int) -> Seq<int> {
    Seq::new(d_pts(p), |k: int| a_val(p, pts, s, i, qap_index_of(p, k)))
}

/// The values of `B_i` on all points, in Lean's index order.
pub open spec fn b_vals(p: SpecParams, pts: RowPoints, s: SpecSystem, i: int) -> Seq<int> {
    Seq::new(d_pts(p), |k: int| b_val(p, pts, s, i, qap_index_of(p, k)))
}

/// The values of `L_rho`: 1 at `rho`, 0 at every other point.
pub open spec fn lrho_vals(p: SpecParams) -> Seq<int> {
    Seq::new(d_pts(p), |k: int| if k == p.n_vars + 1 { 1int } else { 0int })
}

/// The public QAP data. Lean: `Praxis.QAPData` (Praxis/QAP.lean).
/// Paper: `pp` of `Setup` (Figure 9). Rust: `qap::Qap` (which keeps the
/// points and evaluates `A_i`, `B_i`, `Z`, `Z0`, `L_rho` on demand).
pub struct SpecQap {
    pub pts: RowPoints,
    pub a: spec_fn(int) -> Seq<int>,
    pub b: spec_fn(int) -> Seq<int>,
    pub z0: Seq<int>,
    pub z: Seq<int>,
    pub lrho: Seq<int>,
}

/// `Setup` from admissible points. Lean: `RowPoints.toQAP` (Praxis/Domain.lean).
/// Paper: `Setup(S)` (Figure 9). Rust: `scheme::setup`, `Qap::new`.
pub open spec fn to_qap(p: SpecParams, pts: RowPoints, s: SpecSystem) -> SpecQap {
    SpecQap {
        pts,
        a: |i: int| interp(p, point_seq(p, pts), a_vals(p, pts, s, i)),
        b: |i: int| interp(p, point_seq(p, pts), b_vals(p, pts, s, i)),
        z0: z0_poly(pts),
        z: z_poly(p, pts),
        lrho: interp(p, point_seq(p, pts), lrho_vals(p)),
    }
}

/// The QAP of `S` is valid. Lean: `Praxis.ValidQAP` (Praxis/QAP.lean).
/// Paper: Definition 4.6.
pub open spec fn valid_qap(p: SpecParams, dm: SpecQap, s: SpecSystem) -> bool {
    &&& admissible(p, dm.pts)
    &&& dm.z0 == z0_poly(dm.pts)
    &&& dm.z == z_poly(p, dm.pts)
    &&& is_interp(dm.lrho, point_seq(p, dm.pts), lrho_vals(p), d_pts(p))
    &&& forall|i: int| 0 <= i <= p.n_vars ==> is_interp(#[trigger] (dm.a)(i), point_seq(p, dm.pts), a_vals(p, dm.pts, s, i), d_pts(p))
    &&& forall|i: int| 0 <= i <= p.n_vars ==> is_interp(#[trigger] (dm.b)(i), point_seq(p, dm.pts), b_vals(p, dm.pts, s, i), d_pts(p))
}

/// The key-cell factor: `Z (X - rho)` for the key cell, `Z` otherwise.
/// Lean: `QAPData.zCell` (Praxis/QAP.lean). Paper: `Z_c` (Figure 9).
/// Rust: `zc` in `encrypt_into`.
pub open spec fn z_cell(dm: SpecQap, c: LCell) -> Seq<int> {
    if is_key_cell(c) { pmul(dm.z, x_minus(dm.pts.rho)) } else { dm.z }
}

/// `P_W = sum_{i,j} W_ij A_i B_j`. Lean: `QAPData.qapPoly` (Praxis/QAP.lean).
/// Paper: `P_W` (Lemma 4.7).
pub open spec fn qap_poly(p: SpecParams, dm: SpecQap, w: Mat) -> Seq<int> {
    Seq::new((2 * d_pts(p) - 1) as nat, |k: int| fsum(p.n_vars + 1, |i: int| fsum(p.n_vars + 1, |j: int|
        fmul(w(i, j), coef(pmul((dm.a)(i), (dm.b)(j)), k)))))
}

/// `A_x = sum_i x_i A_i`. Lean: `QAPData.Ax` (Praxis/QAP.lean).
/// Paper: `A_w` (Lemma 4.7). Rust: `interpolate_prefix(av)` in `witness_polys`.
pub open spec fn a_x(p: SpecParams, dm: SpecQap, x: Seq<int>) -> Seq<int> {
    Seq::new(d_pts(p), |k: int| fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), coef((dm.a)(i), k))))
}

/// `B_x = sum_i x_i B_i`. Lean: `QAPData.Bx` (Praxis/QAP.lean).
/// Paper: `B_w`. Rust: `interpolate_prefix(bv)` in `witness_polys`.
pub open spec fn b_x(p: SpecParams, dm: SpecQap, x: Seq<int>) -> Seq<int> {
    Seq::new(d_pts(p), |k: int| fsum(p.n_vars + 1, |i: int| fmul(coef(x, i), coef((dm.b)(i), k))))
}

/// `R` is allowed: degree below `nu n_c`, no exponent divisible by `nu`.
/// Lean: `Praxis.AllowedRem` (Praxis/QAP.lean). Paper: allowed polynomials
/// (Section 4.3). Rust: the check `r.iter().step_by(nu)` in `witness_polys`.
pub open spec fn allowed_rem(p: SpecParams, r: Seq<int>) -> bool {
    &&& r.len() <= p.nu * p.n_c
    &&& forall|k: int| 0 <= k < r.len() && k % (p.nu as int) == 0 ==> #[trigger] r[k] % Q() == 0
}

/// The QAP criterion: `P_W - W_00 L_rho = h Z (X - rho) + Z0 R` with `R` allowed.
/// Lean: `Praxis.QAPCriterion` (Praxis/QAP.lean). Paper: Lemma 4.7 (b).
pub open spec fn qap_criterion(p: SpecParams, dm: SpecQap, w: Mat) -> bool {
    exists|h: Seq<int>, r: Seq<int>| #[trigger] qap_criterion_at(p, dm, w, h, r)
}

/// The QAP criterion with given `h` and `R`.
pub open spec fn qap_criterion_at(p: SpecParams, dm: SpecQap, w: Mat, h: Seq<int>, r: Seq<int>) -> bool {
    &&& peq(psub(qap_poly(p, dm, w), pscale(w(0, 0), dm.lrho)),
            padd(pmul(h, pmul(dm.z, x_minus(dm.pts.rho))), pmul(dm.z0, r)))
    &&& allowed_rem(p, r)
}

/// The quotient relation of one cell: `P_{W_c} - [key] W_c,00 L_rho = h Z_c + Z0 R`,
/// `R` allowed, `deg h < Delta J`.
/// Lean: `Praxis.CellQuotient` (Praxis/QAP.lean). Paper: Equation (4).
pub open spec fn cell_quotient(p: SpecParams, dm: SpecQap, w: Stack, c: LCell, h: Seq<int>, r: Seq<int>) -> bool {
    &&& peq(psub(qap_poly(p, dm, w(c)), if is_key_cell(c) { pscale(w(c)(0, 0), dm.lrho) } else { seq![] }),
            padd(pmul(h, z_cell(dm, c)), pmul(dm.z0, r)))
    &&& allowed_rem(p, r)
    &&& h.len() <= p.delta * p.j
}

/// The quotients of a cell (zero if none exist).
/// Lean: `Praxis.cellQuot` (Praxis/QAP.lean).
pub open spec fn cell_quot(p: SpecParams, dm: SpecQap, w: Stack, c: LCell) -> (Seq<int>, Seq<int>) {
    if exists|hr: (Seq<int>, Seq<int>)| #[trigger] cell_quotient(p, dm, w, c, hr.0, hr.1) {
        choose|hr: (Seq<int>, Seq<int>)| #[trigger] cell_quotient(p, dm, w, c, hr.0, hr.1)
    } else {
        (seq![], seq![])
    }
}

/// The quotients of a witness:
/// `A_x B_x - L_rho = h_key Z (X - rho) + Z0 R` and `A_x B_x = h_oth Z + Z0 R`, `R` allowed.
/// Lean: `Praxis.HonestQuotient` (Praxis/QAP.lean). Paper: Equation (4).
/// Rust: `Qap::witness_polys` (`WitnessPolys { h_key, h_oth, r_w }`).
pub open spec fn honest_quotient(p: SpecParams, dm: SpecQap, x: Seq<int>, hk: Seq<int>, ho: Seq<int>, r: Seq<int>) -> bool {
    let ab = pmul(a_x(p, dm, x), b_x(p, dm, x));
    &&& peq(psub(ab, dm.lrho), padd(pmul(hk, pmul(dm.z, x_minus(dm.pts.rho))), pmul(dm.z0, r)))
    &&& peq(ab, padd(pmul(ho, dm.z), pmul(dm.z0, r)))
    &&& allowed_rem(p, r)
}

/// `(h_key, h_oth, R_w)` of a witness (zero if none exist).
/// Lean: `Praxis.honestQuot` (Praxis/QAP.lean). Rust: `Qap::witness_polys`.
pub open spec fn honest_quot(p: SpecParams, dm: SpecQap, x: Seq<int>) -> (Seq<int>, Seq<int>, Seq<int>) {
    if exists|t: (Seq<int>, Seq<int>, Seq<int>)| #[trigger] honest_quotient(p, dm, x, t.0, t.1, t.2) {
        choose|t: (Seq<int>, Seq<int>, Seq<int>)| #[trigger] honest_quotient(p, dm, x, t.0, t.1, t.2)
    } else {
        (seq![], seq![], seq![])
    }
}

// ---- Rust layout of the points (qap.rs header, domain.rs) ----

/// `bitrev_bits(i)`: the low `bits` bits of `i`, reversed.
/// Rust: `domain::bitrev`.
pub open spec fn bitrev(i: nat, bits: nat) -> nat
    decreases bits,
{
    if bits == 0 { 0 } else { (i % 2) * pow2((bits - 1) as nat) + bitrev(i / 2, (bits - 1) as nat) }
}

/// The element at position `i` of `H`: `h^(bitrev_L(i))`.
/// Rust: `BitRevDomain::elem`.
pub open spec fn rust_elem(h: int, log_h: nat, i: nat) -> int {
    fpow(h, bitrev(i, log_h))
}

/// The role of offset `f` in coset `t` of Rust: products first, then `p'_t`,
/// then unused slots (value 0, as product `f - 1 >= F_t`).
/// Rust: `Qap::pos_prod(t, f)` and `pos_prod(t, F_t)` in `ab_at`.
pub open spec fn rust_role(f_t: nat, f: int) -> Option<int> {
    if f < f_t { Some(f) } else if f == f_t { None } else { Some(f - 1) }
}

/// Rust's points as Lean `RowPoints`. With `s = log2 nu`, position
/// `t nu + f` holds `delta_t mu^(bitrev_s(f))`, where
/// `delta_t = h^(bitrev_(L-s)(t))` and `mu = h^(2^(L-s))`. So Lean's
/// `gatePoint t j` is Rust position `t nu + bitrev_s(j)`, and
/// `place(t, j) = rust_role(F_t, bitrev_s(j))`. Position `nu n_c + j`
/// holds `d_j`, and position `D - 1` holds `rho`.
/// Rust: `Qap::new`, `Qap::pos_prod`, `Qap::pos_d`, `BitRevDomain`.
/// Lean: an instance of `Praxis.RowPoints` (Praxis/Domain.lean).
pub open spec fn rust_row_points(p: SpecParams, h: int, s: SpecSystem) -> RowPoints {
    let l = log_h(p);
    let sb = clog2(p.nu);
    RowPoints {
        col_pt: Seq::new(p.n_vars + 1, |j: int| rust_elem(h, l, (p.nu * p.n_c + j) as nat)),
        rho: rust_elem(h, l, (d_pts(p) - 1) as nat),
        delta: Seq::new(p.n_c, |t: int| fpow(h, bitrev(t as nat, (l - sb) as nat))),
        mu: fpow(h, pow2((l - sb) as nat)),
        place: |t: int, j: int| rust_role(s(t).products, bitrev(j as nat, sb) as int),
    }
}

/// The generator of `H` has order `|H| = 2^L`.
/// Rust: `Radix2EvaluationDomain::group_gen` in `BitRevDomain::new`.
pub open spec fn is_domain_gen(p: SpecParams, h: int) -> bool {
    has_order(h, pow2(log_h(p)))
}

} // verus!
