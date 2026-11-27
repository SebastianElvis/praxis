//! Helpers that the spec needs on top of `math/`: the inverse in `F_q`,
//! products, integer sums, vectors, matrices, and polynomial sums.
use crate::math::modq::*;
use crate::math::poly::*;
use vstd::prelude::*;

verus! {

/// A matrix over `F_q` with rows and columns in `[0, N]`.
/// Lean: `Praxis.Algebra.Mat` (Praxis/Algebra/Definitions/Relation.lean).
pub type Mat = spec_fn(int, int) -> int;

/// The inverse `a^(q-2)`. It is `a^(-1)` for `a != 0` and 0 for `a == 0`,
/// as the inverse in Lean's `ZMod q`.
/// Lean: `Inv (ZMod q)` (Mathlib). Rust: `Field::inverse` (ark-ff).
pub open spec fn finv(a: int) -> int {
    fpow(a % Q(), (Q() - 2) as nat)
}

/// `a / b = a b^(-1)`, with `a / 0 = 0` as in Lean.
/// Lean: `HDiv (ZMod q)` (Mathlib).
pub open spec fn fdiv(a: int, b: int) -> int {
    fmul(a, finv(b))
}

/// `prod_{i < n} f(i)` mod q.
/// Lean: `Finset.prod` (Mathlib).
pub open spec fn fprod(n: nat, f: spec_fn(int) -> int) -> int
    decreases n,
{
    if n == 0 { 1 } else { fmul(fprod((n - 1) as nat, f), f(n - 1)) }
}

/// `sum_i s[i]` over the integers (no reduction).
/// Lean: `Finset.sum` over `ℤ`.
pub open spec fn isum(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { isum(s.drop_last()) + s.last() }
}

/// `sum_i u[i] x[i]` mod q, over the indices of `u`.
/// Lean: `Praxis.Algebra.dot` (Praxis/Algebra/Definitions/Relation.lean).
pub open spec fn dot(u: Seq<int>, x: Seq<int>) -> int {
    fsum(u.len(), |i: int| fmul(u[i], coef(x, i)))
}

/// The zero vector of length `len`.
pub open spec fn vzero(len: nat) -> Seq<int> {
    Seq::new(len, |i: int| 0int)
}

/// The unit vector `e_c` of length `len`.
/// Lean: `Pi.single c 1` (Mathlib).
pub open spec fn unit_vec(len: nat, c: int) -> Seq<int> {
    Seq::new(len, |i: int| if i == c { 1int } else { 0int })
}

/// `e_0` of length `len`.
/// Lean: `Praxis.Algebra.e0` (Praxis/Algebra/Definitions/Stack.lean).
pub open spec fn e0(len: nat) -> Seq<int> {
    unit_vec(len, 0)
}

/// `a v` for a scalar `a`.
pub open spec fn vscale(a: int, v: Seq<int>) -> Seq<int> {
    Seq::new(v.len(), |i: int| fmul(a, v[i]))
}

/// `u + v` (length of `u`).
pub open spec fn vadd(u: Seq<int>, v: Seq<int>) -> Seq<int> {
    Seq::new(u.len(), |i: int| fadd(u[i], coef(v, i)))
}

/// `u - v` (length of `u`).
pub open spec fn vsub(u: Seq<int>, v: Seq<int>) -> Seq<int> {
    Seq::new(u.len(), |i: int| fsub(u[i], coef(v, i)))
}

/// `M v` for a matrix `M` and a vector `v` (length of `v`).
/// Lean: `Matrix.mulVec` (Mathlib).
pub open spec fn mat_mulvec(m: Mat, v: Seq<int>) -> Seq<int> {
    Seq::new(v.len(), |i: int| fsum(v.len(), |k: int| fmul(m(i, k), v[k])))
}

/// The larger of two lengths.
pub open spec fn max_len(a: Seq<int>, b: Seq<int>) -> nat {
    if a.len() >= b.len() { a.len() } else { b.len() }
}

/// The sum of two polynomials.
pub open spec fn padd(a: Seq<int>, b: Seq<int>) -> Seq<int> {
    Seq::new(max_len(a, b), |k: int| fadd(coef(a, k), coef(b, k)))
}

/// The difference of two polynomials.
pub open spec fn psub(a: Seq<int>, b: Seq<int>) -> Seq<int> {
    Seq::new(max_len(a, b), |k: int| fsub(coef(a, k), coef(b, k)))
}

/// The negation of a polynomial.
pub open spec fn pneg(a: Seq<int>) -> Seq<int> {
    Seq::new(a.len(), |k: int| fneg(a[k]))
}

/// `c a` for a constant `c`.
/// Lean: `Polynomial.C c * a` (Mathlib).
pub open spec fn pscale(c: int, a: Seq<int>) -> Seq<int> {
    Seq::new(a.len(), |k: int| fmul(c, a[k]))
}

/// Two polynomials are equal in `F_q[X]`: every coefficient agrees mod q.
/// Trailing zeros do not count.
pub open spec fn peq(a: Seq<int>, b: Seq<int>) -> bool {
    forall|k: int| #[trigger] coef(a, k) % Q() == #[trigger] coef(b, k) % Q()
}

/// The polynomial `X - r`.
/// Lean: `X - C r` (Mathlib).
pub open spec fn x_minus(r: int) -> Seq<int> {
    seq![fneg(r), 1int]
}

/// `prod_i (X - roots[i])`, in the order of `roots`.
/// Lean: `∏ p ∈ s, (X - C p)` (Mathlib), for the set of the roots.
pub open spec fn vanish(roots: Seq<int>) -> Seq<int>
    decreases roots.len(),
{
    if roots.len() == 0 {
        seq![1int]
    } else {
        pmul(vanish(roots.drop_last()), x_minus(roots.last()))
    }
}

/// The values of `s` are distinct mod q.
/// Lean: `Function.Injective` (Mathlib).
pub open spec fn distinct(s: Seq<int>) -> bool {
    forall|a: int, b: int|
        0 <= a < s.len() && 0 <= b < s.len() && a != b ==> #[trigger] s[a] % Q() != #[trigger] s[b] % Q()
}

/// The multiplicative order of `x` is exactly `k`.
/// Lean: `orderOf x = k` (Mathlib).
pub open spec fn has_order(x: int, k: nat) -> bool {
    &&& k > 0
    &&& fpow(x, k) == 1
    &&& forall|i: nat| 0 < i < k ==> #[trigger] fpow(x, i) != 1
}

} // verus!
