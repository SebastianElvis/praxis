//! The product of `F_q[T]/(T^n - c0)` on coefficient functions: it is
//! associative and commutative (through the triple product `k3`), `sigma^s`
//! is a ring map, and `z sigma^(n/2)(z)` has no odd coefficients.
//! Lean: Praxis/Kummer.lean, Praxis/Proofs/Ties/Honest.lean.
//! Paper: Section 5.1 ("Ties"), Appendix B.1.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::field::*;
use crate::proofs::polys::*;
use crate::proofs::sums::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// Coefficient `t` of the product of `a` and `b`, no reduction (indices below `n`).
/// Lean: `Praxis.rawMul` (Praxis/Kummer.lean), on coefficient functions.
pub open spec fn rawf(n: nat, a: spec_fn(int) -> int, b: spec_fn(int) -> int, t: int) -> int {
    fsum(n, |i: int| fsum(n, |j: int| if i + j == t { fmul(a(i), b(j)) } else { 0int }))
}

/// Coefficient `e` of the product in `F_q[T]/(T^n - c0)`: `raw_e + c0 raw_(e+n)`.
/// Lean: `Praxis.kmul` (Praxis/Kummer.lean), on coefficient functions.
pub open spec fn kf(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, e: int) -> int {
    fadd(rawf(n, a, b, e), fmul(c0, rawf(n, a, b, e + n)))
}

/// The weight of `T^s` in coefficient `e` after one reduction.
pub open spec fn kap(n: nat, c0: int, s: int, e: int) -> int {
    if s == e { 1 } else if s == e + n { c0 % Q() } else { 0 }
}

/// The weight of `T^s` in coefficient `e` after two reductions.
pub open spec fn kap3(n: nat, c0: int, s: int, e: int) -> int {
    if s == e { 1 } else if s == e + n { c0 % Q() } else if s == e + 2 * n { fmul(c0, c0) } else { 0 }
}

/// Coefficient `e` of the product of three elements.
pub open spec fn k3(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int) -> int {
    fsum(n, |i: int| fsum(n, |j: int| fsum(n, |l: int| fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l))))))
}

/// Coefficient `e` of `T^l u`.
pub open spec fn sh(n: nat, c0: int, u: spec_fn(int) -> int, l: int, e: int) -> int {
    if l <= e { u(e - l) % Q() } else { fmul(c0, u(e + n - l)) }
}

/// `rawf` depends on the coefficients below `n` only.
pub proof fn lemma_rawf_ext(n: nat, a: spec_fn(int) -> int, a2: spec_fn(int) -> int, b: spec_fn(int) -> int, b2: spec_fn(int) -> int, t: int)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] a(i) == a2(i),
        forall|i: int| 0 <= i < n ==> #[trigger] b(i) == b2(i),
    ensures rawf(n, a, b, t) == rawf(n, a2, b2, t),
{
    let f = |i: int, j: int| if i + j == t { fmul(a(i), b(j)) } else { 0int };
    let g = |i: int, j: int| if i + j == t { fmul(a2(i), b2(j)) } else { 0int };
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] f(i, j) % Q() == g(i, j) % Q() by {}
    lemma_fsum2_mod(n, n, f, g);
    lemma_rawf_shape(n, a, b, t);
    lemma_rawf_shape(n, a2, b2, t);
}

/// `rawf` as a double sum of a named term.
pub proof fn lemma_rawf_shape(n: nat, a: spec_fn(int) -> int, b: spec_fn(int) -> int, t: int)
    ensures ({
        let f = |i: int, j: int| if i + j == t { fmul(a(i), b(j)) } else { 0int };
        rawf(n, a, b, t) == fsum(n, |i: int| fsum(n, |j: int| f(i, j)))
    }),
{
    let f = |i: int, j: int| if i + j == t { fmul(a(i), b(j)) } else { 0int };
    let x1 = |i: int| fsum(n, |j: int| f(i, j));
    let x2 = |i: int| fsum(n, |j: int| if i + j == t { fmul(a(i), b(j)) } else { 0int });
    assert forall|i: int| #[trigger] x1(i) == x2(i) by {
        assert((|j: int| f(i, j)) =~= (|j: int| if i + j == t { fmul(a(i), b(j)) } else { 0int }));
    }
    assert(x1 =~= x2);
}

/// `kf` depends on the coefficients below `n` only.
pub proof fn lemma_kf_ext(n: nat, c0: int, a: spec_fn(int) -> int, a2: spec_fn(int) -> int, b: spec_fn(int) -> int, b2: spec_fn(int) -> int, e: int)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] a(i) == a2(i),
        forall|i: int| 0 <= i < n ==> #[trigger] b(i) == b2(i),
    ensures kf(n, c0, a, b, e) == kf(n, c0, a2, b2, e),
{
    lemma_rawf_ext(n, a, a2, b, b2, e);
    lemma_rawf_ext(n, a, a2, b, b2, e + n);
}

/// `kf(a, b)_e = sum_i sum_j kap(i + j, e) a_i b_j`.
pub proof fn lemma_kf_kap(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, e: int)
    requires n > 0,
    ensures kf(n, c0, a, b, e) == fsum(n, |i: int| fsum(n, |j: int| fmul(kap(n, c0, i + j, e), fmul(a(i), b(j))))),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    lemma_small_mod(1, Q() as nat);
    let f1 = |i: int, j: int| if i + j == e { fmul(a(i), b(j)) } else { 0int };
    let f2 = |i: int, j: int| if i + j == e + n { fmul(a(i), b(j)) } else { 0int };
    let cf2 = |i: int, j: int| fmul(c0, f2(i, j));
    let g = |i: int, j: int| fmul(kap(n, c0, i + j, e), fmul(a(i), b(j)));
    lemma_rawf_shape(n, a, b, e);
    lemma_rawf_shape(n, a, b, e + n);
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] cf2(i, j) % Q() == (c0 * f2(i, j)) % Q() by {
        lemma_eqm_mod(c0 * f2(i, j));
    }
    lemma_fsum2_scale(n, n, c0, f2, cf2);
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] g(i, j) % Q() == (f1(i, j) + cf2(i, j)) % Q() by {
        let ab = fmul(a(i), b(j));
        lemma_canon_ops(a(i), b(j));
        lemma_canon_mod(ab);
        if i + j == e {
            assert(f2(i, j) == 0);
            lemma_mul_zero_mod(0, c0);
            assert(fmul(1, ab) == ab) by { lemma_mod_noops(1, ab); }
        } else if i + j == e + n {
            lemma_mod_noops(c0, ab);
        } else {
            lemma_mul_zero_mod(0, ab);
            lemma_mul_zero_mod(0, c0);
        }
    }
    lemma_fsum2_add(n, n, f1, cf2, g);
    let x1 = |i: int| fsum(n, |j: int| g(i, j));
    let x2 = |i: int| fsum(n, |j: int| fmul(kap(n, c0, i + j, e), fmul(a(i), b(j))));
    assert forall|i: int| #[trigger] x1(i) == x2(i) by {
        assert((|j: int| g(i, j)) =~= (|j: int| fmul(kap(n, c0, i + j, e), fmul(a(i), b(j)))));
    }
    assert(x1 =~= x2);
}

/// `kf(u, c)_e = sum_l c_l (T^l u)_e`.
pub proof fn lemma_kf_shift(n: nat, c0: int, u: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int)
    requires n > 0, 0 <= e < n,
    ensures kf(n, c0, u, c, e) == fsum(n, |l: int| fmul(c(l), sh(n, c0, u, l, e))),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    lemma_kf_kap(n, c0, u, c, e);
    let g = |k: int, l: int| fmul(kap(n, c0, k + l, e), fmul(u(k), c(l)));
    lemma_fsum_swap(n, n, g);
    let x1 = |k: int| fsum(n, |l: int| g(k, l));
    let x2 = |k: int| fsum(n, |l: int| fmul(kap(n, c0, k + l, e), fmul(u(k), c(l))));
    assert forall|k: int| #[trigger] x1(k) == x2(k) by {
        assert((|l: int| g(k, l)) =~= (|l: int| fmul(kap(n, c0, k + l, e), fmul(u(k), c(l)))));
    }
    assert(x1 =~= x2);
    let col = |l: int| fsum(n, |k: int| g(k, l));
    let fin = |l: int| fmul(c(l), sh(n, c0, u, l, e));
    assert forall|l: int| 0 <= l < n implies #[trigger] col(l) == fin(l) by {
        let gl = |k: int| g(k, l);
        let k0 = if l <= e { e - l } else { e + n - l };
        assert forall|k: int| 0 <= k < n && k != k0 implies #[trigger] gl(k) % Q() == 0 by {
            lemma_mul_zero_mod(0, fmul(u(k), c(l)));
        }
        lemma_fsum_single(n, k0, gl);
        assert(gl =~= (|k: int| g(k, l)));
        let ul = u(k0);
        if l <= e {
            let lt = em(ev(1), em(ev(ul), ev(c(l))));
            let rt = em(ev(c(l)), em(ev(ul), ev(1)));
            reveal_with_fuel(fe, 3);
            reveal_with_fuel(ie, 3);
            assert(1 * (ul * c(l)) == c(l) * (ul * 1)) by (nonlinear_arith);
            lemma_fe_eq(lt, rt);
            lemma_canon_ops(1, fmul(ul, c(l)));
            lemma_canon_mod(fe(lt));
            assert(ul % Q() == fmul(ul, 1)) by { lemma_mod_noops(ul, 1); }
        } else {
            let lt = em(ev(c0 % Q()), em(ev(ul), ev(c(l))));
            let rt = em(ev(c(l)), em(ev(c0), ev(ul)));
            reveal_with_fuel(fe, 3);
            reveal_with_fuel(ie, 3);
            let zz = c0 % Q() - c0;
            lemma_mod_twice(c0, Q());
            lemma_sub_mod_noop(c0 % Q(), c0, Q());
            assert(ie(lt) == ie(rt) + zz * (ul * c(l))) by (nonlinear_arith)
                requires ie(lt) == (c0 % Q()) * (ul * c(l)), ie(rt) == c(l) * (c0 * ul), zz == c0 % Q() - c0;
            lemma_fe_eq_mod(lt, rt, zz, ul * c(l));
            lemma_canon_ops(c0 % Q(), fmul(ul, c(l)));
            lemma_canon_mod(fe(lt));
        }
    }
    lemma_fsum_ext(n, col, fin);
    assert(col =~= (|l: int| fsum(n, |k: int| g(k, l))));
}

/// `kap(s, e - l) = kap3(s + l, e)` and `c0 kap(s, e + n - l) = kap3(s + l, e)` for the
/// exponents of a product.
proof fn lemma_kap_shift(n: nat, c0: int, s: int, l: int, e: int)
    requires 0 <= s <= 2 * n - 2, 0 <= l < n, 0 <= e < n,
    ensures
        l <= e ==> kap(n, c0, s, e - l) == kap3(n, c0, s + l, e),
        l > e ==> fmul(c0, kap(n, c0, s, e + n - l)) == kap3(n, c0, s + l, e),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    if l > e {
        lemma_mod_noops(c0, c0);
        lemma_mod_noops(c0, 1);
        lemma_small_mod(1, Q() as nat);
        assert(c0 * 1 == c0);
        lemma_mul_zero_mod(0, c0);
    }
}

/// `(T^l kf(a, b))_e = sum_i sum_j kap3(i + j + l, e) a_i b_j`.
proof fn lemma_sh_kf(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, u: spec_fn(int) -> int, l: int, e: int)
    requires
        n > 0, 0 <= l < n, 0 <= e < n,
        forall|k: int| 0 <= k < n ==> #[trigger] u(k) == kf(n, c0, a, b, k),
    ensures
        sh(n, c0, u, l, e) == fsum(n, |i: int| fsum(n, |j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j))))),
{
    lemma_q_pos();
    let g3 = |i: int, j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j)));
    if l <= e {
        let k = e - l;
        lemma_kf_kap(n, c0, a, b, k);
        let g = |i: int, j: int| fmul(kap(n, c0, i + j, k), fmul(a(i), b(j)));
        assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] g(i, j) % Q() == g3(i, j) % Q() by {
            lemma_kap_shift(n, c0, i + j, l, e);
        }
        lemma_fsum2_mod(n, n, g, g3);
        lemma_fsum_canon(n, |i: int| fsum(n, |j: int| g(i, j)));
        let x1 = |i: int| fsum(n, |j: int| g(i, j));
        let x2 = |i: int| fsum(n, |j: int| fmul(kap(n, c0, i + j, k), fmul(a(i), b(j))));
        assert forall|i: int| #[trigger] x1(i) == x2(i) by {
            assert((|j: int| g(i, j)) =~= (|j: int| fmul(kap(n, c0, i + j, k), fmul(a(i), b(j)))));
        }
        assert(x1 =~= x2);
        let y1 = |i: int| fsum(n, |j: int| g3(i, j));
        let y2 = |i: int| fsum(n, |j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j))));
        assert forall|i: int| #[trigger] y1(i) == y2(i) by {
            assert((|j: int| g3(i, j)) =~= (|j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j)))));
        }
        assert(y1 =~= y2);
        lemma_canon_mod(u(k));
    } else {
        let k = e + n - l;
        lemma_kf_kap(n, c0, a, b, k);
        let g = |i: int, j: int| fmul(kap(n, c0, i + j, k), fmul(a(i), b(j)));
        let x1 = |i: int| fsum(n, |j: int| g(i, j));
        let x2 = |i: int| fsum(n, |j: int| fmul(kap(n, c0, i + j, k), fmul(a(i), b(j))));
        assert forall|i: int| #[trigger] x1(i) == x2(i) by {
            assert((|j: int| g(i, j)) =~= (|j: int| fmul(kap(n, c0, i + j, k), fmul(a(i), b(j)))));
        }
        assert(x1 =~= x2);
        let y1 = |i: int| fsum(n, |j: int| g3(i, j));
        let y2 = |i: int| fsum(n, |j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j))));
        assert forall|i: int| #[trigger] y1(i) == y2(i) by {
            assert((|j: int| g3(i, j)) =~= (|j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j)))));
        }
        assert(y1 =~= y2);
        assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] g3(i, j) % Q() == (c0 * g(i, j)) % Q() by {
            lemma_kap_shift(n, c0, i + j, l, e);
            let kp = kap(n, c0, i + j, k);
            let ab = fmul(a(i), b(j));
            let lt = em(em(ev(c0), ev(kp)), ev(ab));
            let rt = em(ev(c0), em(ev(kp), ev(ab)));
            reveal_with_fuel(fe, 3);
            reveal_with_fuel(ie, 3);
            assert((c0 * kp) * ab == c0 * (kp * ab)) by (nonlinear_arith);
            lemma_fe_eq(lt, rt);
            lemma_canon_ops(c0, fmul(kp, ab));
            lemma_canon_mod(fe(rt));
            lemma_canon_ops(kap3(n, c0, i + j + l, e), ab);
            lemma_canon_mod(g3(i, j));
            lemma_mod_noops(c0, g(i, j));
        }
        lemma_fsum2_scale(n, n, c0, g, g3);
    }
}

/// The term of the triple sums, with `l` first.
pub open spec fn t3f(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int, l: int, i: int, j: int) -> int {
    fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l)))
}

/// `kf(u, c)_e = sum_l sum_i sum_j t3f(l, i, j)` for `u = kf(a, b)`.
proof fn lemma_kf_assoc_a(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, u: spec_fn(int) -> int, e: int)
    requires
        n > 0, 0 <= e < n,
        forall|k: int| 0 <= k < n ==> #[trigger] u(k) == kf(n, c0, a, b, k),
    ensures kf(n, c0, u, c, e) == fsum(n, |l: int| fsum(n, |i: int| fsum(n, |j: int| t3f(n, c0, a, b, c, e, l, i, j)))),
{
    lemma_q_pos();
    lemma_kf_shift(n, c0, u, c, e);
    let rowl = |l: int| fmul(c(l), sh(n, c0, u, l, e));
    let rowl2 = |l: int| fsum(n, |i: int| fsum(n, |j: int| t3f(n, c0, a, b, c, e, l, i, j)));
    assert forall|l: int| 0 <= l < n implies #[trigger] rowl(l) == rowl2(l) by {
        lemma_sh_kf(n, c0, a, b, u, l, e);
        let g3 = |i: int, j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j)));
        let h = |i: int, j: int| t3f(n, c0, a, b, c, e, l, i, j);
        assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] h(i, j) % Q() == (c(l) * g3(i, j)) % Q() by {
            let kp = kap3(n, c0, i + j + l, e);
            let lt = em(ev(kp), em(em(ev(a(i)), ev(b(j))), ev(c(l))));
            let rt = em(ev(c(l)), em(ev(kp), em(ev(a(i)), ev(b(j)))));
            reveal_with_fuel(fe, 4);
            reveal_with_fuel(ie, 4);
            assert(kp * ((a(i) * b(j)) * c(l)) == c(l) * (kp * (a(i) * b(j)))) by (nonlinear_arith);
            lemma_fe_eq(lt, rt);
            lemma_canon_mod(fe(rt));
            lemma_mod_noops(c(l), g3(i, j));
        }
        lemma_fsum2_scale(n, n, c(l), g3, h);
        let x1 = |i: int| fsum(n, |j: int| g3(i, j));
        let x2 = |i: int| fsum(n, |j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j))));
        assert forall|i: int| #[trigger] x1(i) == x2(i) by {
            assert((|j: int| g3(i, j)) =~= (|j: int| fmul(kap3(n, c0, i + j + l, e), fmul(a(i), b(j)))));
        }
        assert(x1 =~= x2);
        let y1 = |i: int| fsum(n, |j: int| h(i, j));
        let y2 = |i: int| fsum(n, |j: int| t3f(n, c0, a, b, c, e, l, i, j));
        assert forall|i: int| #[trigger] y1(i) == y2(i) by {
            assert((|j: int| h(i, j)) =~= (|j: int| t3f(n, c0, a, b, c, e, l, i, j)));
        }
        assert(y1 =~= y2);
    }
    lemma_fsum_ext(n, rowl, rowl2);
}

/// Reorder `sum_l sum_i sum_j` to `sum_i sum_j sum_l`.
proof fn lemma_k3_reorder(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int)
    ensures
        fsum(n, |l: int| fsum(n, |i: int| fsum(n, |j: int| t3f(n, c0, a, b, c, e, l, i, j))))
            == fsum(n, |i: int| fsum(n, |j: int| fsum(n, |l: int| t3f(n, c0, a, b, c, e, l, i, j)))),
{
    let f = |l: int, i: int, j: int| t3f(n, c0, a, b, c, e, l, i, j);
    lemma_fsum3_outer_swap(n, n, n, f);
    let g = |i: int, l: int, j: int| t3f(n, c0, a, b, c, e, l, i, j);
    lemma_fsum3_inner_swap(n, n, n, g);
    // Bridge the closures.
    let a1 = |l: int| fsum(n, |i: int| fsum(n, |j: int| f(l, i, j)));
    let a2 = |l: int| fsum(n, |i: int| fsum(n, |j: int| t3f(n, c0, a, b, c, e, l, i, j)));
    assert forall|l: int| #[trigger] a1(l) == a2(l) by {
        let p1 = |i: int| fsum(n, |j: int| f(l, i, j));
        let p2 = |i: int| fsum(n, |j: int| t3f(n, c0, a, b, c, e, l, i, j));
        assert forall|i: int| #[trigger] p1(i) == p2(i) by {
            assert((|j: int| f(l, i, j)) =~= (|j: int| t3f(n, c0, a, b, c, e, l, i, j)));
        }
        assert(p1 =~= p2);
    }
    assert(a1 =~= a2);
    let b1 = |i: int| fsum(n, |l: int| fsum(n, |j: int| f(l, i, j)));
    let b2 = |i: int| fsum(n, |l: int| fsum(n, |j: int| g(i, l, j)));
    assert forall|i: int| #[trigger] b1(i) == b2(i) by {
        let p1 = |l: int| fsum(n, |j: int| f(l, i, j));
        let p2 = |l: int| fsum(n, |j: int| g(i, l, j));
        assert forall|l: int| #[trigger] p1(l) == p2(l) by {
            assert((|j: int| f(l, i, j)) =~= (|j: int| g(i, l, j)));
        }
        assert(p1 =~= p2);
    }
    assert(b1 =~= b2);
    let c1 = |i: int| fsum(n, |j: int| fsum(n, |l: int| g(i, l, j)));
    let c2 = |i: int| fsum(n, |j: int| fsum(n, |l: int| t3f(n, c0, a, b, c, e, l, i, j)));
    assert forall|i: int| #[trigger] c1(i) == c2(i) by {
        let p1 = |j: int| fsum(n, |l: int| g(i, l, j));
        let p2 = |j: int| fsum(n, |l: int| t3f(n, c0, a, b, c, e, l, i, j));
        assert forall|j: int| #[trigger] p1(j) == p2(j) by {
            assert((|l: int| g(i, l, j)) =~= (|l: int| t3f(n, c0, a, b, c, e, l, i, j)));
        }
        assert(p1 =~= p2);
    }
    assert(c1 =~= c2);
}

/// `sum_i sum_j sum_l t3f(l, i, j) = k3(a, b, c)_e`.
proof fn lemma_k3_shape(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int)
    ensures fsum(n, |i: int| fsum(n, |j: int| fsum(n, |l: int| t3f(n, c0, a, b, c, e, l, i, j)))) == k3(n, c0, a, b, c, e),
{
    let c1 = |i: int| fsum(n, |j: int| fsum(n, |l: int| t3f(n, c0, a, b, c, e, l, i, j)));
    let c2 = |i: int| fsum(n, |j: int| fsum(n, |l: int| fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l)))));
    assert forall|i: int| #[trigger] c1(i) == c2(i) by {
        let p1 = |j: int| fsum(n, |l: int| t3f(n, c0, a, b, c, e, l, i, j));
        let p2 = |j: int| fsum(n, |l: int| fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l))));
        assert forall|j: int| #[trigger] p1(j) == p2(j) by {
            assert((|l: int| t3f(n, c0, a, b, c, e, l, i, j)) =~= (|l: int| fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l)))));
        }
        assert(p1 =~= p2);
    }
    assert(c1 =~= c2);
}

/// Associativity: `kf(kf(a, b), c)_e = k3(a, b, c)_e`.
pub proof fn lemma_kf_assoc(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, u: spec_fn(int) -> int, e: int)
    requires
        n > 0, 0 <= e < n,
        forall|k: int| 0 <= k < n ==> #[trigger] u(k) == kf(n, c0, a, b, k),
    ensures kf(n, c0, u, c, e) == k3(n, c0, a, b, c, e),
{
    lemma_kf_assoc_a(n, c0, a, b, c, u, e);
    lemma_k3_reorder(n, c0, a, b, c, e);
    lemma_k3_shape(n, c0, a, b, c, e);
}

/// The term of `kf` as a double sum.
pub open spec fn kapt(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, e: int, i: int, j: int) -> int {
    fmul(kap(n, c0, i + j, e), fmul(a(i), b(j)))
}

/// `kf` as a `sum2`.
pub proof fn lemma_kf_sum2(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, e: int)
    requires n > 0,
    ensures kf(n, c0, a, b, e) == sum2(n, n, |i: int, j: int| kapt(n, c0, a, b, e, i, j)),
{
    lemma_kf_kap(n, c0, a, b, e);
    let x1 = |i: int| fsum(n, |j: int| fmul(kap(n, c0, i + j, e), fmul(a(i), b(j))));
    let x2 = |i: int| fsum(n, |j: int| (|i: int, j: int| kapt(n, c0, a, b, e, i, j))(i, j));
    assert forall|i: int| #[trigger] x1(i) == x2(i) by {
        assert((|j: int| fmul(kap(n, c0, i + j, e), fmul(a(i), b(j)))) =~= (|j: int| (|i: int, j: int| kapt(n, c0, a, b, e, i, j))(i, j)));
    }
    assert(x1 =~= x2);
}

/// The term of `k3`.
pub open spec fn k3t(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int, i: int, j: int, l: int) -> int {
    fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l)))
}

/// `k3` as a `sum3`.
pub proof fn lemma_k3_sum3(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int)
    ensures k3(n, c0, a, b, c, e) == sum3(n, n, n, |i: int, j: int, l: int| k3t(n, c0, a, b, c, e, i, j, l)),
{
    let f = |i: int, j: int, l: int| k3t(n, c0, a, b, c, e, i, j, l);
    let x1 = |i: int| fsum(n, |j: int| fsum(n, |l: int| fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l)))));
    let x2 = |i: int| fsum(n, |j: int| fsum(n, |l: int| f(i, j, l)));
    assert forall|i: int| #[trigger] x1(i) == x2(i) by {
        let y1 = |j: int| fsum(n, |l: int| fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l))));
        let y2 = |j: int| fsum(n, |l: int| f(i, j, l));
        assert forall|j: int| #[trigger] y1(j) == y2(j) by {
            assert((|l: int| fmul(kap3(n, c0, i + j + l, e), fmul(fmul(a(i), b(j)), c(l)))) =~= (|l: int| f(i, j, l)));
        }
        assert(y1 =~= y2);
    }
    assert(x1 =~= x2);
}

/// `k3` is symmetric: `k3(a, b, c) = k3(b, a, c) = k3(a, c, b)`.
pub proof fn lemma_k3_sym(n: nat, c0: int, a: spec_fn(int) -> int, b: spec_fn(int) -> int, c: spec_fn(int) -> int, e: int)
    ensures
        k3(n, c0, a, b, c, e) == k3(n, c0, b, a, c, e),
        k3(n, c0, a, b, c, e) == k3(n, c0, a, c, b, e),
{
    let f = |i: int, j: int, l: int| k3t(n, c0, a, b, c, e, i, j, l);
    lemma_k3_sum3(n, c0, a, b, c, e);
    lemma_k3_sum3(n, c0, b, a, c, e);
    lemma_k3_sum3(n, c0, a, c, b, e);
    lemma_sum3_swap12(n, n, n, f);
    lemma_sum3_swap23(n, n, n, f);
    let g12 = |j: int, i: int, l: int| f(i, j, l);
    let g23 = |i: int, l: int, j: int| f(i, j, l);
    assert forall|x: int, y: int, l: int| 0 <= x < n && 0 <= y < n && 0 <= l < n implies
        #[trigger] g12(x, y, l) % Q() == k3t(n, c0, b, a, c, e, x, y, l) % Q() by {
        assert(y + x + l == x + y + l);
        assert(a(y) * b(x) == b(x) * a(y)) by (nonlinear_arith);
    }
    lemma_sum3_mod(n, n, n, g12, |i: int, j: int, l: int| k3t(n, c0, b, a, c, e, i, j, l));
    assert forall|x: int, y: int, l: int| 0 <= x < n && 0 <= y < n && 0 <= l < n implies
        #[trigger] g23(x, y, l) % Q() == k3t(n, c0, a, c, b, e, x, y, l) % Q() by {
        assert(x + l + y == x + y + l);
        let lt = em(em(ev(a(x)), ev(b(l))), ev(c(y)));
        let rt = em(em(ev(a(x)), ev(c(y))), ev(b(l)));
        reveal_with_fuel(fe, 3);
        reveal_with_fuel(ie, 3);
        assert((a(x) * b(l)) * c(y) == (a(x) * c(y)) * b(l)) by (nonlinear_arith);
        lemma_fe_eq(lt, rt);
    }
    lemma_sum3_mod(n, n, n, g23, |i: int, j: int, l: int| k3t(n, c0, a, c, b, e, i, j, l));
}

/// One term of `lemma_kf_sigma`.
proof fn lemma_kf_sigma_term(n: nat, c0: int, om: int, s: nat, ai: int, bj: int, i: int, j: int, k: int)
    requires n > 0, 0 <= k < n, 0 <= i < n, 0 <= j < n, fpow(om, n) == 1,
    ensures ({
        let kp = kap(n, c0, i + j, k);
        let wi = fpow(om, s * (i as nat));
        let wj = fpow(om, s * (j as nat));
        let w = fpow(om, s * (k as nat));
        fmul(kp, fmul(fmul(wi, ai), fmul(wj, bj))) % Q() == (w * fmul(kp, fmul(ai, bj))) % Q()
    }),
{
    lemma_q_pos();
    let kp = kap(n, c0, i + j, k);
    let wi = fpow(om, s * (i as nat));
    let wj = fpow(om, s * (j as nat));
    let w = fpow(om, s * (k as nat));
    lemma_fpow_add(om, s * (i as nat), s * (j as nat));
    assert(s * (i as nat) + s * (j as nat) == s * ((i + j) as nat)) by (nonlinear_arith) requires i >= 0, j >= 0;
    if i + j == k + n {
        lemma_fpow_add(om, s * (k as nat), s * n);
        assert(s * ((i + j) as nat) == s * (k as nat) + s * n) by (nonlinear_arith) requires i + j == k + n, k >= 0;
        lemma_fpow_mul_exp(om, n, s);
        assert(n * s == s * n) by (nonlinear_arith);
        lemma_fpow_one(s);
        lemma_fpow_canon(om, s * (k as nat));
        lemma_canon_mod(w);
        lemma_mod_noops(w, 1);
        assert(w * 1 == w);
    }
    let lt = em(ev(kp), em(em(ev(wi), ev(ai)), em(ev(wj), ev(bj))));
    let rt = em(ev(w), em(ev(kp), em(ev(ai), ev(bj))));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    if kp % Q() != 0 {
        assert(fmul(wi, wj) == w);
        let mid = em(ev(kp), em(em(ev(wi), ev(wj)), em(ev(ai), ev(bj))));
        assert((kp * ((wi * ai) * (wj * bj))) == kp * ((wi * wj) * (ai * bj))) by (nonlinear_arith);
        lemma_fe_eq(lt, mid);
        let mid2 = em(ev(kp), em(ev(w), em(ev(ai), ev(bj))));
        assert(fe(mid) == fe(mid2));
        assert(kp * (w * (ai * bj)) == w * (kp * (ai * bj))) by (nonlinear_arith);
        lemma_fe_eq(mid2, rt);
    } else {
        lemma_mul_zero_mod(kp, fmul(fmul(wi, ai), fmul(wj, bj)));
        lemma_mul_zero_mod(kp, fmul(ai, bj));
        lemma_mul_zero_mod(0, w);
        lemma_small_mod(0, Q() as nat);
    }
    lemma_canon_mod(fe(rt));
    lemma_mod_noops(w, fmul(kp, fmul(ai, bj)));
}

/// `sigma^s` is a ring map: `omega^(s k) kf(a, b)_k = kf(sigma^s a, sigma^s b)_k`.
pub proof fn lemma_kf_sigma(n: nat, c0: int, om: int, s: nat, a: spec_fn(int) -> int, b: spec_fn(int) -> int, k: int)
    requires n > 0, 0 <= k < n, fpow(om, n) == 1,
    ensures
        fmul(fpow(om, s * (k as nat)), kf(n, c0, a, b, k))
            == kf(n, c0, |i: int| fmul(fpow(om, s * (i as nat)), a(i)), |j: int| fmul(fpow(om, s * (j as nat)), b(j)), k),
{
    lemma_q_pos();
    let sa = |i: int| fmul(fpow(om, s * (i as nat)), a(i));
    let sb = |j: int| fmul(fpow(om, s * (j as nat)), b(j));
    let w = fpow(om, s * (k as nat));
    lemma_kf_sum2(n, c0, a, b, k);
    lemma_kf_sum2(n, c0, sa, sb, k);
    let f = |i: int, j: int| kapt(n, c0, a, b, k, i, j);
    let h = |i: int, j: int| kapt(n, c0, sa, sb, k, i, j);
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] h(i, j) % Q() == (w * f(i, j)) % Q() by {
        lemma_kf_sigma_term(n, c0, om, s, a(i), b(j), i, j, k);
    }
    lemma_fsum2_scale(n, n, w, f, h);
}

/// `(-1)^t` is 1 for even `t` and `q - 1` for odd `t`.
pub proof fn lemma_fpow_minus1(t: nat)
    ensures fpow(Q() - 1, t) == if t % 2 == 0 { 1 } else { Q() - 1 },
    decreases t,
{
    lemma_q_pos();
    lemma_small_mod(1, Q() as nat);
    if t > 0 {
        lemma_fpow_minus1((t - 1) as nat);
        let q = Q();
        if (t - 1) as nat % 2 == 0 {
            lemma_small_mod((q - 1) as nat, q as nat);
            assert((q - 1) * 1 == q - 1);
        } else {
            assert((q - 1) * (q - 1) == q * (q - 2) + 1) by (nonlinear_arith);
            lemma_mod_multiples_vanish(q - 2, 1, q);
            assert(q * (q - 2) + 1 == q * (q - 2) + 1);
        }
    }
}

/// One pair of terms of `lemma_kf_odd_zero`.
proof fn lemma_odd_term(n: nat, c0: int, om: int, m: nat, zi: int, zj: int, i: int, j: int, k: int)
    requires n > 0, n == 2 * m, 0 <= k < n, k % 2 == 1, fpow(om, m) == Q() - 1, 0 <= i < n, 0 <= j < n,
    ensures ({
        let kp = kap(n, c0, i + j, k);
        let si = fpow(om, m * (i as nat));
        let sj = fpow(om, m * (j as nat));
        (fmul(kp, fmul(zi, fmul(sj, zj))) + fmul(kp, fmul(zj, fmul(si, zi)))) % Q() == 0
    }),
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let kp = kap(n, c0, i + j, k);
    let si = fpow(om, m * (i as nat));
    let sj = fpow(om, m * (j as nat));
    lemma_fpow_mul_exp(om, m, i as nat);
    lemma_fpow_mul_exp(om, m, j as nat);
    lemma_fpow_minus1(i as nat);
    lemma_fpow_minus1(j as nat);
    let lt = ea(em(ev(kp), em(ev(zi), em(ev(sj), ev(zj)))), em(ev(kp), em(ev(zj), em(ev(si), ev(zi)))));
    let rt = em(ev(0), ev(0));
    reveal_with_fuel(fe, 6);
    reveal_with_fuel(ie, 6);
    if kp % Q() != 0 {
        assert(i + j == k || i + j == k + n);
        assert((i + j) % 2 == 1);
        assert(i % 2 != j % 2);
        assert(si + sj == Q());
        let kk = kp * zi * zj;
        assert(ie(lt) == ie(rt) + Q() * kk) by (nonlinear_arith)
            requires ie(lt) == kp * (zi * (sj * zj)) + kp * (zj * (si * zi)), ie(rt) == 0 * 0,
                si + sj == Q(), kk == kp * zi * zj;
        lemma_mod_self_0(Q());
        lemma_fe_eq_mod(lt, rt, Q(), kk);
    } else {
        lemma_mul_zero_mod(kp, fmul(zi, fmul(sj, zj)));
        lemma_mul_zero_mod(kp, fmul(zj, fmul(si, zi)));
    }
}

/// `z sigma^m(z)` has no odd coefficients when `omega^m = -1` and `n` is even.
pub proof fn lemma_kf_odd_zero(n: nat, c0: int, om: int, m: nat, z: spec_fn(int) -> int, k: int)
    requires n > 0, n == 2 * m, 0 <= k < n, k % 2 == 1, fpow(om, m) == Q() - 1,
    ensures kf(n, c0, z, |j: int| fmul(fpow(om, m * (j as nat)), z(j)), k) == 0,
{
    lemma_q_pos();
    lemma_small_mod(0, Q() as nat);
    let zo = |j: int| fmul(fpow(om, m * (j as nat)), z(j));
    lemma_kf_sum2(n, c0, z, zo, k);
    let f = |i: int, j: int| kapt(n, c0, z, zo, k, i, j);
    lemma_sum2_ops(n, n, f);
    let g = |b: int, a: int| f(a, b);
    let h = |i: int, j: int| 0int;
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n implies #[trigger] h(i, j) % Q() == (f(i, j) + g(i, j)) % Q() by {
        lemma_odd_term(n, c0, om, m, z(i), z(j), i, j, k);
        assert(kap(n, c0, j + i, k) == kap(n, c0, i + j, k));
        lemma_small_mod(0, Q() as nat);
    }
    lemma_fsum2_add(n, n, f, g, h);
    let s0 = sum2(n, n, f);
    assert(sum2(n, n, h) == 0) by {
        let row = |a: int| fsum(n, |b: int| h(a, b));
        assert forall|a: int| 0 <= a < n implies #[trigger] row(a) % Q() == 0 by {
            lemma_fsum_zero(n, |b: int| h(a, b));
        }
        lemma_fsum_zero(n, row);
    }
    // 2 s0 = 0, so s0 = 0.
    lemma_mod_noops(s0, s0);
    assert(s0 + s0 == s0 * 2);
    lemma_small_mod(2, Q() as nat);
    lemma_zero_prod(s0, 2);
    lemma_fsum_canon(n, |a: int| fsum(n, |b: int| f(a, b)));
    lemma_canon_mod(s0);
}

} // verus!
