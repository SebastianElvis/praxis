//! The evaluation points of the Rust QAP layout (Section 4.4).
//!
//! Position `i` of the domain `H` holds `pt(i) = h^{bitrev_L(i)}`. This file
//! proves:
//! - products of `x - pt(i)` over a block or a tiling (`lemma_block_prod`,
//!   `lemma_tiles_prod`), and the product without one point
//!   (`lemma_block_prod_ex`, `lemma_dom_prod_ex`);
//! - the maps between Lean indices and Rust positions (`lean_pos`, `rust_idx`);
//! - `admissible(rust_row_points(...))` (`lemma_rust_points_admissible`).
use crate::domain::*;
use crate::math::interp::*;
use crate::math::modq::*;
use crate::math::ntt_spec::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::lemma_pow0;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{pow2, lemma_pow2, lemma_pow2_unfold};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Powers of two, bit reversal, ceil(log2).
// ---------------------------------------------------------------------------

pub proof fn lemma_pow2_p2(e: nat)
    ensures pow2(e) == p2(e),
    decreases e,
{
    if e == 0 {
        lemma_pow2(0);
        lemma_pow0(2);
    } else {
        lemma_pow2_unfold(e);
        lemma_pow2_p2((e - 1) as nat);
    }
}

/// The two definitions of bit reversal agree.
pub proof fn lemma_bitrev_spec(i: nat, b: nat)
    ensures bitrev(i, b) == spec_bitrev(i, b),
    decreases b,
{
    if b > 0 {
        lemma_bitrev_spec(i / 2, (b - 1) as nat);
        lemma_pow2_p2((b - 1) as nat);
        assert(i % 2 == 0 || i % 2 == 1);
        if i % 2 == 0 {
            assert((i % 2) * pow2((b - 1) as nat) == 0);
        } else {
            assert((i % 2) * pow2((b - 1) as nat) == pow2((b - 1) as nat));
        }
    }
}

pub proof fn lemma_clog2_pow2(e: nat)
    ensures clog2(p2(e)) == e,
    decreases e,
{
    lemma_p2_pos(e);
    if e > 0 {
        let e1 = (e - 1) as nat;
        lemma_p2_pos(e1);
        assert(p2(e) == 2 * p2(e1));
        assert((p2(e) + 1) / 2 == p2(e1));
        lemma_clog2_pow2(e1);
    }
}

/// `2^{c-1} < x <= 2^c` for `c = clog2(x)`.
pub proof fn lemma_clog2_bound(x: nat)
    requires x >= 1,
    ensures x <= p2(clog2(x)), clog2(x) > 0 ==> p2((clog2(x) - 1) as nat) < x,
    decreases x,
{
    if x > 1 {
        let y = ((x + 1) / 2) as nat;
        lemma_clog2_bound(y);
        let c = clog2(y);
        assert(clog2(x) == 1 + c);
        assert(p2(clog2(x)) == 2 * p2(c));
        assert(((1 + c) - 1) as nat == c);
        if c > 0 {
            assert(p2(c) == 2 * p2((c - 1) as nat));
        }
    }
}

/// `clog2` is fixed by the bounds.
pub proof fn lemma_clog2_unique(x: nat, c: nat)
    requires x >= 1, x <= p2(c), c > 0 ==> p2((c - 1) as nat) < x,
    ensures clog2(x) == c,
{
    lemma_clog2_bound(x);
    let k = clog2(x);
    if k < c {
        lemma_p2_mono(k, (c - 1) as nat);
    } else if k > c {
        lemma_p2_mono(c, (k - 1) as nat);
    }
}

// ---------------------------------------------------------------------------
// Products over positions.
// ---------------------------------------------------------------------------

/// `prod_{k < n} (x - pt(lo + k))`.
pub open spec fn pdiff(d: Domain, lo: int, n: nat, x: int) -> int {
    fprod(n, |k: int| fsub(x, d.pt(lo + k)))
}

/// The same product without the factor of position `i`.
pub open spec fn pdiff_ex(d: Domain, lo: int, n: nat, i: int, x: int) -> int {
    fprod(n, |k: int| if lo + k == i { 1 } else { fsub(x, d.pt(lo + k)) })
}

/// The points of `d` are canonical, nonzero, and roots of `X^{|H|} - 1`.
pub proof fn lemma_pt_root(d: Domain, a: int)
    requires d.wf(), a >= 0,
    ensures canon(d.pt(a)), d.pt(a) != 0, fpow(d.pt(a), d.size as nat) == 1,
{
    let h = d.gen.v();
    let l = d.log as nat;
    let e = spec_bitrev(a as nat, l);
    lemma_fpow_canon(h, e);
    lemma_root_nonzero(h, l, e);
    lemma_fpow_mul(h, e, p2(l));
    lemma_fpow_mul(h, p2(l), e);
    lemma_mul_is_commutative(e as int, p2(l) as int);
    lemma_fpow_of_one(e);
}

/// The elements `elem(h, l, a)` for `a < 2^l` are distinct and canonical.
pub proof fn lemma_elem_distinct(h: int, l: nat, a: int, b: int)
    requires is_root(h, l), 0 <= a < p2(l), 0 <= b < p2(l), a != b,
    ensures elem(h, l, a as nat) != elem(h, l, b as nat), canon(elem(h, l, a as nat)),
        elem(h, l, a as nat) % Q() != elem(h, l, b as nat) % Q(),
{
    lemma_bitrev_bound(a as nat, l);
    lemma_bitrev_bound(b as nat, l);
    if spec_bitrev(a as nat, l) == spec_bitrev(b as nat, l) {
        lemma_bitrev_inj(a as nat, b as nat, l);
    }
    lemma_root_distinct(h, l, spec_bitrev(a as nat, l), spec_bitrev(b as nat, l));
    lemma_fpow_canon(h, spec_bitrev(a as nat, l));
    lemma_fpow_canon(h, spec_bitrev(b as nat, l));
    lemma_canon_mod(elem(h, l, a as nat));
    lemma_canon_mod(elem(h, l, b as nat));
}

/// The points of `d` are distinct.
pub proof fn lemma_pt_distinct(d: Domain, a: int, b: int)
    requires d.wf(), 0 <= a < d.size, 0 <= b < d.size, a != b,
    ensures d.pt(a) != d.pt(b),
{
    lemma_elem_distinct(d.gen.v(), d.log as nat, a, b);
}

/// `x - pt(a) != 0` when `x` is another point.
pub proof fn lemma_pt_diff_nonzero(d: Domain, a: int, b: int)
    requires d.wf(), 0 <= a < d.size, 0 <= b < d.size, a != b,
    ensures fsub(d.pt(a), d.pt(b)) != 0, canon(fsub(d.pt(a), d.pt(b))),
{
    lemma_q_pos();
    lemma_pt_distinct(d, a, b);
    lemma_pt_root(d, a);
    lemma_pt_root(d, b);
    lemma_fsub_zero(d.pt(a), d.pt(b));
    lemma_canon_mod(d.pt(a));
    lemma_canon_mod(d.pt(b));
    lemma_canon_ops(d.pt(a), d.pt(b));
}

pub proof fn lemma_pdiff_split(d: Domain, lo: int, a: nat, b: nat, x: int)
    ensures pdiff(d, lo, a + b, x) == fmul(pdiff(d, lo, a, x), pdiff(d, lo + a, b, x)),
{
    lemma_fprod_split(a, b, |k: int| fsub(x, d.pt(lo + k)), |k: int| fsub(x, d.pt((lo + a) + k)));
}

pub proof fn lemma_pdiff_ex_split(d: Domain, lo: int, a: nat, b: nat, i: int, x: int)
    ensures pdiff_ex(d, lo, a + b, i, x) == fmul(pdiff_ex(d, lo, a, i, x), pdiff_ex(d, lo + a, b, i, x)),
{
    lemma_fprod_split(a, b, |k: int| if lo + k == i { 1 } else { fsub(x, d.pt(lo + k)) },
        |k: int| if (lo + a) + k == i { 1 } else { fsub(x, d.pt((lo + a) + k)) });
}

/// Without `i` in the range, nothing changes.
pub proof fn lemma_pdiff_ex_out(d: Domain, lo: int, n: nat, i: int, x: int)
    requires i < lo || i >= lo + n,
    ensures pdiff_ex(d, lo, n, i, x) == pdiff(d, lo, n, x),
{
    lemma_fprod_ext(n, |k: int| if lo + k == i { 1 } else { fsub(x, d.pt(lo + k)) }, |k: int| fsub(x, d.pt(lo + k)));
}

/// With `i` in the range, the full product has one more factor.
pub proof fn lemma_pdiff_ex_in(d: Domain, lo: int, n: nat, i: int, x: int)
    requires lo <= i < lo + n,
    ensures pdiff(d, lo, n, x) == fmul(pdiff_ex(d, lo, n, i, x), fsub(x, d.pt(i))),
    decreases n,
{
    lemma_q_pos();
    let n1 = (n - 1) as nat;
    let f = |k: int| fsub(x, d.pt(lo + k));
    let g = |k: int| if lo + k == i { 1 } else { fsub(x, d.pt(lo + k)) };
    let pe = pdiff_ex(d, lo, n1, i, x);
    let di = fsub(x, d.pt(i));
    assert(pdiff(d, lo, n, x) == fmul(pdiff(d, lo, n1, x), f(n1 as int)));
    assert(pdiff_ex(d, lo, n, i, x) == fmul(pe, g(n1 as int)));
    if i == lo + n1 {
        lemma_pdiff_ex_out(d, lo, n1, i, x);
        lemma_fprod_canon(n1, g);
        lemma_fmul_one(pe);
    } else {
        lemma_pdiff_ex_in(d, lo, n1, i, x);
        lemma_fmul_assoc(pe, di, f(n1 as int));
        lemma_fmul_comm(di, f(n1 as int));
        lemma_fmul_assoc(pe, f(n1 as int), di);
    }
}

/// `pt(s + m) = -pt(s)` after `2^{t-1}` squarings, for an aligned block of `2^t`.
proof fn lemma_half_shift(d: Domain, s: nat, t: nat)
    requires d.wf(), 0 < t <= d.log, s % p2(t) == 0,
    ensures fpow(d.pt((s + p2((t - 1) as nat)) as int), p2((t - 1) as nat)) == fneg(fpow(d.pt(s as int), p2((t - 1) as nat))),
{
    lemma_q_pos();
    let h = d.gen.v();
    let l = d.log as nat;
    let t1 = (t - 1) as nat;
    let m = p2(t1);
    assert(p2(t) == 2 * m);
    lemma_p2_pos(t1);
    lemma_block_elem(h, l, s, t, m);
    let g = fpow(h, p2((l - t) as nat));
    // bitrev_t(2^{t-1}) == 1.
    lemma_bitrev_split(0, 1, t1, 1);
    assert(0 + p2(t1) * 1 == m);
    assert(t1 + 1 == t);
    lemma_bitrev_zero(t1);
    assert(spec_bitrev(1, 1) == 1) by {
        assert(p2(0) == 1);
        assert(spec_bitrev(0, 0) == 0);
        assert(1nat % 2 == 1 && 1nat / 2 == 0);
        assert(spec_bitrev(1, 1) == (if 1nat % 2 == 0 { 0 } else { p2(0) }) + spec_bitrev(1nat / 2, 0));
    }
    assert(p2(1) * spec_bitrev(0, t1) == 0) by (nonlinear_arith) requires spec_bitrev(0, t1) == 0;
    assert(spec_bitrev(m, t) == 1);
    lemma_fpow_0_1(g);
    lemma_fpow_canon(h, p2((l - t) as nat));
    lemma_canon_mod(g);
    assert(s + m == (s + m) as nat);
    let ds = d.pt(s as int);
    assert(d.pt((s + m) as int) == fmul(ds, g));
    lemma_fpow_fmul(ds, g, m);
    assert(fpow(g, m) == Q() - 1);
    lemma_fmul_m1(fpow(ds, m));
}

/// `(y - c)(y + c) == y^2 - c^2`.
pub proof fn lemma_diff_squares(y: int, c: int)
    ensures fmul(fsub(y, c), fsub(y, fneg(c))) == fsub(fmul(y, y), fmul(c, c)),
{
    lemma_q_pos();
    lemma_mod_noops(y, -c);
    assert(fsub(y, fneg(c)) == (y + c) % Q());
    lemma_mod_noops(y - c, y + c);
    lemma_mod_noops(y - c, (y + c) % Q());
    lemma_fmod(y - c, (y + c));
    assert(fmul(fsub(y, c), fsub(y, fneg(c))) == ((y - c) * (y + c)) % Q()) by {
        lemma_mul_mod_noop_left(y - c, (y + c) % Q(), Q());
        lemma_mul_mod_noop_right(y - c, y + c, Q());
    }
    assert((y - c) * (y + c) == y * y - c * c) by (nonlinear_arith);
    lemma_sub_mod_noop(y * y, c * c, Q());
}

/// A block of `2^t` positions: `prod (x - pt) == x^{2^t} - pt(s)^{2^t}`.
pub proof fn lemma_block_prod(d: Domain, s: nat, t: nat, x: int)
    requires d.wf(), t <= d.log, s % p2(t) == 0,
    ensures pdiff(d, s as int, p2(t), x) == fsub(fpow(x, p2(t)), fpow(d.pt(s as int), p2(t))),
    decreases t,
{
    lemma_q_pos();
    if t == 0 {
        assert(p2(0) == 1);
        let f = |k: int| fsub(x, d.pt(s + k));
        assert(fprod(1, f) == fmul(1, f(0)));
        lemma_canon_ops(x, d.pt(s as int));
        lemma_fmul_one(f(0));
        lemma_fpow_0_1(x);
        lemma_fpow_0_1(d.pt(s as int));
        lemma_pt_root(d, s as int);
        lemma_canon_mod(d.pt(s as int));
        lemma_fmod(x, d.pt(s as int));
    } else {
        let t1 = (t - 1) as nat;
        let m = p2(t1);
        assert(p2(t) == 2 * m);
        lemma_mod_p2_weaken(s, t, t1);
        assert((s + m) % m == 0) by {
            lemma_p2_pos(t1);
            lemma_mod_add_multiples_vanish(s as int, m as int);
        }
        lemma_block_prod(d, s, t1, x);
        lemma_block_prod(d, s + m, t1, x);
        lemma_pdiff_split(d, s as int, m, m, x);
        assert(m + m == p2(t));
        lemma_half_shift(d, s, t);
        let c1 = fpow(d.pt(s as int), m);
        let y = fpow(x, m);
        lemma_diff_squares(y, c1);
        lemma_fpow_add(x, m, m);
        lemma_fpow_add(d.pt(s as int), m, m);
    }
}

/// The tiling of `[start, end)`: `zprod == prod (x - pt)`.
pub proof fn lemma_tiles_prod(d: Domain, bs: Seq<Block>, start: int, end: int, x: int)
    requires d.wf(), tiles(d, bs, start, end), 0 <= start,
    ensures start <= end, zprod(bs, x) == pdiff(d, start, (end - start) as nat, x),
    decreases bs.len(),
{
    lemma_q_pos();
    lemma_bstart_mono(d, bs, start, end, 0, 0);
    if bs.len() == 0 {
        reveal(bstart);
    } else {
        let n = bs.len() as int;
        let b = bs[n - 1];
        let bd = bs.drop_last();
        let mid = b.start as int;
        lemma_bstart_step(d, bs, start, end, n - 1);
        lemma_bstart_mono(d, bs, start, end, n - 1, n);
        assert(tiles(d, bd, start, mid)) by {
            reveal(bstart);
            assert forall|e: int| 0 <= e < bd.len() implies block_ok(d, #[trigger] bd[e]) by {
                assert(bd[e] == bs[e]);
            }
            assert forall|e: int| 0 <= e < bd.len() implies (#[trigger] bd[e]).start == bstart(bd, e, start) by {
                assert(bd[e] == bs[e]);
                if e > 0 {
                    assert(bd[e - 1] == bs[e - 1]);
                }
            }
            if n - 1 > 0 {
                assert(bd[n - 2] == bs[n - 2]);
            }
        }
        lemma_tiles_prod(d, bd, start, mid, x);
        assert(block_ok(d, b));
        lemma_block_prod(d, b.start as nat, b.log as nat, x);
        assert(b.start as nat as int == b.start as int);
        lemma_pdiff_split(d, start, (mid - start) as nat, p2(b.log as nat), x);
        assert(bs.last() == b);
        assert((mid - start) as nat + p2(b.log as nat) == (end - start) as nat) by {
            reveal(bstart);
        }
        assert(start + (mid - start) as nat == mid);
    }
}

/// `x prod_{y in block, y != x} (x - y) == 2^t x^{2^t}`, for `x = pt(i)` in the block.
pub proof fn lemma_block_prod_ex(d: Domain, s: nat, t: nat, i: int)
    requires d.wf(), t <= d.log, s % p2(t) == 0, s <= i < s + p2(t),
    ensures fmul(d.pt(i), pdiff_ex(d, s as int, p2(t), i, d.pt(i))) == fmul(p2(t) as int, fpow(d.pt(i), p2(t))),
    decreases t,
{
    lemma_q_pos();
    let x = d.pt(i);
    lemma_pt_root(d, i);
    if t == 0 {
        assert(p2(0) == 1);
        let g = |k: int| if s + k == i { 1 } else { fsub(x, d.pt(s + k)) };
        assert(fprod(0, g) == 1);
        assert(fprod(1, g) == fmul(fprod(0, g), g(0)));
        assert(g(0) == 1);
        lemma_fmul_one(x);
        lemma_fpow_0_1(x);
        lemma_canon_mod(x);
    } else {
        let t1 = (t - 1) as nat;
        let m = p2(t1);
        assert(p2(t) == 2 * m);
        lemma_p2_pos(t1);
        lemma_mod_p2_weaken(s, t, t1);
        assert((s + m) % m == 0) by {
            lemma_mod_add_multiples_vanish(s as int, m as int);
        }
        lemma_pdiff_ex_split(d, s as int, m, m, i, x);
        assert(m + m == p2(t));
        lemma_half_shift(d, s, t);
        let c1 = fpow(d.pt(s as int), m);
        let c2 = fpow(d.pt((s + m) as int), m);
        let xm = fpow(x, m);
        lemma_fpow_add(x, m, m);
        let h = d.gen.v();
        let l = d.log as nat;
        lemma_fpow_canon(d.pt(s as int), m);
        let p1 = pdiff_ex(d, s as int, m, i, x);
        let p2_ = pdiff_ex(d, (s + m) as int, m, i, x);
        if i < s + m {
            lemma_block_prod_ex(d, s, t1, i);
            lemma_pdiff_ex_out(d, (s + m) as int, m, i, x);
            lemma_block_prod(d, s + m, t1, x);
            assert(s + (i - s) as nat == i);
            lemma_block_pow(h, l, s, t1, (i - s) as nat, t1);
            assert(xm == c1);
            // p2_ == c1 - (-c1) == 2 c1.
            assert(p2_ == fsub(c1, fneg(c1)));
            lemma_twice(c1);
            // x (p1 p2_) == (x p1) p2_ == (m c1)(2 c1).
            lemma_fmul_assoc(x, p1, p2_);
            lemma_two_m(m as int, c1);
        } else {
            lemma_block_prod_ex(d, s + m, t1, i);
            lemma_pdiff_ex_out(d, s as int, m, i, x);
            lemma_block_prod(d, s, t1, x);
            assert((s + m) + (i - s - m) as nat == i);
            lemma_block_pow(h, l, s + m, t1, (i - s - m) as nat, t1);
            assert(xm == c2);
            assert(c2 == fneg(c1));
            assert(p1 == fsub(c2, c1));
            lemma_twice_neg(c1);
            assert(p1 == fmul(2, c2));
            // x (p1 p2_) == p1 (x p2_) == (2 c2)(m c2).
            lemma_fmul_left_comm(x, p1, p2_);
            lemma_fmul_comm(fmul(2, c2), fmul(m as int, c2));
            lemma_two_m(m as int, c2);
        }
    }
}

/// `c - (-c) == 2 c`.
proof fn lemma_twice(c: int)
    ensures fsub(c, fneg(c)) == fmul(2, c),
{
    lemma_q_pos();
    lemma_mod_noops(c, -c);
    assert(c - (-c) == 2 * c);
}

/// `(-c) - c == 2 (-c)` for canonical `c`.
proof fn lemma_twice_neg(c: int)
    ensures fsub(fneg(c), c) == fmul(2, fneg(c)),
{
    lemma_q_pos();
    lemma_fmod(-c, c);
    lemma_fmod(-c, 2);
    lemma_mod_noops(2, -c);
    assert(-c - c == 2 * (-c));
}

/// `(m c)(2 c) == 2m c^2`.
proof fn lemma_two_m(m: int, c: int)
    ensures fmul(fmul(m, c), fmul(2, c)) == fmul(2 * m, fmul(c, c)),
{
    lemma_fmul_4(m, c, 2, c);
    lemma_fmul_comm(m, 2);
    lemma_fmod(2 * m, fmul(c, c));
    assert(fmul(2, m) == (2 * m) % Q());
}

/// On the whole domain: `x prod_{y in H, y != x} (x - y) == |H|`.
pub proof fn lemma_dom_prod_ex(d: Domain, i: int)
    requires d.wf(), 0 <= i < d.size,
    ensures fmul(d.pt(i), pdiff_ex(d, 0, d.size as nat, i, d.pt(i))) == (d.size as int) % Q(),
{
    lemma_q_pos();
    lemma_block_prod_ex(d, 0, d.log as nat, i);
    lemma_pt_root(d, i);
    assert(fmul(d.size as int, 1) == (d.size as int) % Q());
}

// ---------------------------------------------------------------------------
// Lean indices and Rust positions.
// ---------------------------------------------------------------------------

/// The shape facts the layout needs: `nu = 2^sb` and at least one constraint.
pub open spec fn qp_ok(p: SpecParams, sb: nat) -> bool {
    &&& p.nu == p2(sb)
    &&& p.n_c > 0
}

/// The Rust position of Lean index `k`.
pub open spec fn lean_pos(p: SpecParams, sb: nat, k: int) -> int {
    let base = (p.nu * p.n_c) as int;
    if k <= p.n_vars + 1 {
        base + k
    } else {
        let g = k - p.n_vars - 2;
        (g / (p.nu as int)) * (p.nu as int) + spec_bitrev((g % (p.nu as int)) as nat, sb) as int
    }
}

/// The Lean index of Rust position `pos`.
pub open spec fn rust_idx(p: SpecParams, sb: nat, pos: int) -> int {
    let base = (p.nu * p.n_c) as int;
    if pos >= base {
        pos - base
    } else {
        p.n_vars + 2 + (pos / (p.nu as int)) * (p.nu as int) + spec_bitrev((pos % (p.nu as int)) as nat, sb) as int
    }
}

/// Basic facts of a valid shape.
pub proof fn lemma_qp_facts(p: SpecParams, sb: nat)
    requires qp_ok(p, sb),
    ensures
        clog2(p.nu) == sb,
        p.nu >= 1,
        p.nu <= p.nu * p.n_c,
        p.nu * p.n_c < d_pts(p),
        d_pts(p) <= p2(log_h(p)),
        sb <= log_h(p),
{
    lemma_clog2_pow2(sb);
    lemma_p2_pos(sb);
    assert(p.nu <= p.nu * p.n_c) by (nonlinear_arith) requires p.n_c >= 1, p.nu >= 1;
    lemma_clog2_bound(d_pts(p));
    if sb > log_h(p) {
        lemma_p2_mono(log_h(p), (sb - 1) as nat);
        lemma_p2_pos((sb - 1) as nat);
        assert(p2(sb) == 2 * p2((sb - 1) as nat));
    }
}

/// `(t nu + r) / nu == t` and `% nu == r` for `r < nu`.
pub proof fn lemma_divmod(t: int, nu: int, r: int)
    requires nu > 0, 0 <= r < nu, t >= 0,
    ensures (t * nu + r) / nu == t, (t * nu + r) % nu == r, t * nu + r >= 0,
{
    lemma_fundamental_div_mod_converse(t * nu + r, nu, t, r);
    assert(t * nu >= 0) by (nonlinear_arith) requires t >= 0, nu > 0;
}

/// A gate position `t nu + f` with `t < n_c` and `f < nu` is below `nu n_c`.
pub proof fn lemma_gate_bound(t: int, nu: int, f: int, nc: int)
    requires 0 <= t < nc, 0 <= f < nu,
    ensures t * nu + f < nu * nc,
{
    assert(t * nu + nu <= nc * nu) by (nonlinear_arith) requires t + 1 <= nc, nu >= 0;
    lemma_mul_is_commutative(nc, nu);
}

/// `lean_pos` maps `[0, D)` into `[0, D)` and `rust_idx` undoes it.
pub proof fn lemma_lean_pos(p: SpecParams, sb: nat, k: int)
    requires qp_ok(p, sb), 0 <= k < d_pts(p),
    ensures
        0 <= lean_pos(p, sb, k) < d_pts(p),
        rust_idx(p, sb, lean_pos(p, sb, k)) == k,
        k <= p.n_vars + 1 <==> lean_pos(p, sb, k) >= p.nu * p.n_c,
{
    lemma_qp_facts(p, sb);
    let nu = p.nu as int;
    let base = (p.nu * p.n_c) as int;
    if k > p.n_vars + 1 {
        let g = k - p.n_vars - 2;
        let t = g / nu;
        let j = g % nu;
        lemma_fundamental_div_mod(g, nu);
        lemma_mod_bound(g, nu);
        assert(t >= 0) by {
            lemma_div_pos_is_pos(g, nu);
        }
        assert(t < p.n_c) by {
            if t >= p.n_c {
                assert(nu * t >= nu * p.n_c) by (nonlinear_arith) requires t >= p.n_c, nu >= 1;
            }
        }
        lemma_bitrev_bound(j as nat, sb);
        lemma_bitrev_inv(j as nat, sb);
        let br = spec_bitrev(j as nat, sb) as int;
        lemma_gate_bound(t, nu, br, p.n_c as int);
        lemma_divmod(t, nu, br);
        assert(g == t * nu + j) by {
            lemma_mul_is_commutative(t, nu);
        }
    }
}

/// `rust_idx` maps `[0, D)` into `[0, D)` and `lean_pos` undoes it.
pub proof fn lemma_rust_idx(p: SpecParams, sb: nat, pos: int)
    requires qp_ok(p, sb), 0 <= pos < d_pts(p),
    ensures
        0 <= rust_idx(p, sb, pos) < d_pts(p),
        lean_pos(p, sb, rust_idx(p, sb, pos)) == pos,
        pos < p.nu * p.n_c ==> rust_idx(p, sb, pos) >= p.n_vars + 2
            && (rust_idx(p, sb, pos) - p.n_vars - 2) / (p.nu as int) == pos / (p.nu as int)
            && (rust_idx(p, sb, pos) - p.n_vars - 2) % (p.nu as int) == spec_bitrev((pos % (p.nu as int)) as nat, sb),
{
    lemma_qp_facts(p, sb);
    let nu = p.nu as int;
    if pos < p.nu * p.n_c {
        let t = pos / nu;
        let f = pos % nu;
        lemma_fundamental_div_mod(pos, nu);
        lemma_mod_bound(pos, nu);
        lemma_div_pos_is_pos(pos, nu);
        assert(t < p.n_c) by {
            if t >= p.n_c {
                assert(nu * t >= nu * p.n_c) by (nonlinear_arith) requires t >= p.n_c, nu >= 1;
            }
        }
        lemma_bitrev_bound(f as nat, sb);
        lemma_bitrev_inv(f as nat, sb);
        let br = spec_bitrev(f as nat, sb) as int;
        lemma_gate_bound(t, nu, br, p.n_c as int);
        lemma_divmod(t, nu, br);
        assert(pos == t * nu + f) by {
            lemma_mul_is_commutative(t, nu);
        }
    }
}

/// The Lean point of index `k` is the Rust point at `lean_pos(k)`.
pub proof fn lemma_point_seq(p: SpecParams, sb: nat, h: int, s: SpecSystem, k: int)
    requires qp_ok(p, sb), is_root(h, log_h(p)), 0 <= k < d_pts(p),
    ensures point_seq(p, rust_row_points(p, h, s))[k] == elem(h, log_h(p), lean_pos(p, sb, k) as nat),
{
    lemma_qp_facts(p, sb);
    let l = log_h(p);
    let pts = rust_row_points(p, h, s);
    let nu = p.nu as int;
    if k <= p.n_vars + 1 {
        let pos = (p.nu * p.n_c + k) as nat;
        lemma_bitrev_spec(pos, l);
        if k == p.n_vars + 1 {
            assert((d_pts(p) - 1) as nat == pos);
        }
    } else {
        let g = k - p.n_vars - 2;
        let t = g / nu;
        let j = g % nu;
        lemma_mod_bound(g, nu);
        lemma_div_pos_is_pos(g, nu);
        lemma_fundamental_div_mod(g, nu);
        assert(t < p.n_c) by {
            if t >= p.n_c {
                assert(nu * t >= nu * p.n_c) by (nonlinear_arith) requires t >= p.n_c, nu >= 1;
            }
        }
        assert(qap_index_of(p, k) == QapIndex::Gate(t, j));
        let u = (l - sb) as nat;
        lemma_pow2_p2(u);
        lemma_bitrev_spec(t as nat, u);
        lemma_bitrev_bound(j as nat, sb);
        lemma_bitrev_inv(j as nat, sb);
        let br = spec_bitrev(j as nat, sb);
        let st = (t * nu) as nat;
        assert(st % p2(sb) == 0) by {
            lemma_divmod(t, nu, 0);
        }
        // pt(t nu + br) == pt(t nu) mu^{bitrev(br)} == delta_t mu^j.
        lemma_block_elem(h, l, st, sb, br);
        assert(t * nu >= 0) by (nonlinear_arith) requires t >= 0, nu >= 1;
        assert(lean_pos(p, sb, k) == st + br);
        // pt(t nu) == h^{bitrev_u(t)}.
        lemma_bitrev_split(0, t as nat, sb, u);
        lemma_bitrev_zero(sb);
        assert(0 + p2(sb) * (t as nat) == st) by {
            lemma_mul_is_commutative(t, nu);
        }
        assert(sb + u == l);
        assert(p2(u) * spec_bitrev(0, sb) == 0) by (nonlinear_arith) requires spec_bitrev(0, sb) == 0;
        assert(elem(h, l, st) == pts.delta[t]);
    }
}

/// The Rust points are distinct.
pub open spec fn rpts(d: Domain, n: nat) -> Seq<int> {
    Seq::new(n, |k: int| d.pt(k))
}

pub proof fn lemma_rpts_distinct(d: Domain, n: nat)
    requires d.wf(), n <= d.size,
    ensures distinct(rpts(d, n)), canon_seq(rpts(d, n)),
{
    assert forall|a: int, b: int| 0 <= a < n && 0 <= b < n && a != b implies
        #[trigger] rpts(d, n)[a] % Q() != #[trigger] rpts(d, n)[b] % Q() by {
        lemma_pt_distinct(d, a, b);
        lemma_pt_root(d, a);
        lemma_pt_root(d, b);
        lemma_canon_mod(d.pt(a));
        lemma_canon_mod(d.pt(b));
    }
    assert forall|a: int| 0 <= a < n implies canon(#[trigger] rpts(d, n)[a]) by {
        lemma_pt_root(d, a);
    }
}

/// The Lean points are distinct.
pub proof fn lemma_point_seq_distinct(p: SpecParams, sb: nat, h: int, s: SpecSystem)
    requires qp_ok(p, sb), is_root(h, log_h(p)),
    ensures distinct(point_seq(p, rust_row_points(p, h, s))),
{
    lemma_qp_facts(p, sb);
    let ps = point_seq(p, rust_row_points(p, h, s));
    assert forall|a: int, b: int| 0 <= a < ps.len() && 0 <= b < ps.len() && a != b implies
        #[trigger] ps[a] % Q() != #[trigger] ps[b] % Q() by {
        lemma_point_seq(p, sb, h, s, a);
        lemma_point_seq(p, sb, h, s, b);
        lemma_lean_pos(p, sb, a);
        lemma_lean_pos(p, sb, b);
        let (pa, pb) = (lean_pos(p, sb, a), lean_pos(p, sb, b));
        lemma_p2_mono(log_h(p), log_h(p));
        lemma_elem_distinct(h, log_h(p), pa, pb);
    }
}

// ---------------------------------------------------------------------------
// Admissibility.
// ---------------------------------------------------------------------------

/// A primitive `2^k`-th root has order `2^k`.
pub proof fn lemma_root_order_exact(w: int, k: nat)
    requires is_root(w, k),
    ensures has_order(w, p2(k)),
{
    lemma_p2_pos(k);
    assert forall|i: nat| 0 < i < p2(k) implies #[trigger] fpow(w, i) != 1 by {
        lemma_root_distinct(w, k, i, 0);
        lemma_fpow_0_1(w);
    }
}

/// An element of order `2^k` is a primitive `2^k`-th root.
pub proof fn lemma_order_root(w: int, k: nat)
    requires canon(w), has_order(w, p2(k)),
    ensures is_root(w, k),
{
    lemma_q_pos();
    if k > 0 {
        let k1 = (k - 1) as nat;
        let y = fpow(w, p2(k1));
        assert(p2(k) == p2(k1) + p2(k1));
        lemma_fpow_add(w, p2(k1), p2(k1));
        lemma_p2_pos(k1);
        assert(y != 1);
        lemma_fpow_canon(w, p2(k1));
        // (y - 1)(y + 1) == y^2 - 1 == 0, so y == -1.
        lemma_diff_squares(y, 1);
        assert(fneg(1) == Q() - 1);
        assert(fmul(1, 1) == 1);
        assert(fsub(1, 1) == 0);
        lemma_canon_ops(y, 1);
        lemma_canon_ops(y, fneg(1));
        lemma_fsub_zero(y, 1);
        lemma_canon_mod(y);
        lemma_fmul_zero_factor(fsub(y, 1), fsub(y, fneg(1)));
        lemma_fsub_zero(y, fneg(1));
        lemma_canon_mod(fneg(1));
    }
}

/// Rust's points are admissible (Definition 4.6): `mu` has order `nu`, the
/// cosets `delta_t <mu>` are distinct, all `D` points are distinct, and each
/// coset assigns distinct roles. This holds for every shape with
/// `nu = 2^s > F_max`, `n_c > 0`, and a generator `h` of `H`, `|H| = 2^L >= D`.
pub proof fn lemma_rust_points_admissible(p: SpecParams, h: int, s: SpecSystem)
    requires
        crate::spec::params::is_pow2(p.nu),
        p.n_c > 0,
        in_shape(p, s),
        canon(h),
        is_domain_gen(p, h),
    ensures admissible(p, rust_row_points(p, h, s)),
{
    let sb = choose|e: nat| p.nu == #[trigger] pow2(e);
    lemma_pow2_p2(sb);
    assert(qp_ok(p, sb));
    lemma_qp_facts(p, sb);
    let l = log_h(p);
    lemma_pow2_p2(l);
    lemma_order_root(h, l);
    lemma_admissible_core(p, sb, h, s);
}

/// The core of the admissibility proof, with `nu = 2^sb`.
pub proof fn lemma_admissible_core(p: SpecParams, sb: nat, h: int, s: SpecSystem)
    requires qp_ok(p, sb), in_shape(p, s), is_root(h, log_h(p)),
    ensures admissible(p, rust_row_points(p, h, s)),
{
    lemma_qp_facts(p, sb);
    let l = log_h(p);
    let pts = rust_row_points(p, h, s);
    let u = (l - sb) as nat;
    // mu has order nu.
    lemma_pow2_p2(u);
    lemma_root_pow(h, l, u);
    assert((l - u) as nat == sb);
    lemma_root_order_exact(pts.mu, sb);
    // The cosets are distinct: delta_t = pt(t nu).
    let dl = Seq::new(p.n_c, |t: int| fpow(pts.delta[t], p.nu));
    assert forall|a: int, b: int| 0 <= a < dl.len() && 0 <= b < dl.len() && a != b implies
        #[trigger] dl[a] % Q() != #[trigger] dl[b] % Q() by {
        lemma_delta_elem(p, sb, h, s, a);
        lemma_delta_elem(p, sb, h, s, b);
        let (sa, sb2) = ((a * p.nu) as nat, (b * p.nu) as nat);
        assert(sa % p2(sb) == 0 && sb2 % p2(sb) == 0) by {
            lemma_divmod(a, p.nu as int, 0);
            lemma_divmod(b, p.nu as int, 0);
        }
        lemma_gate_bound(a, p.nu as int, 0, p.n_c as int);
        lemma_gate_bound(b, p.nu as int, 0, p.n_c as int);
        if a < b {
            assert(sa + p2(sb) <= sb2) by (nonlinear_arith) requires a < b, sa == a * p.nu, sb2 == b * p.nu, p2(sb) == p.nu;
            lemma_distinct_cosets(h, l, sa, sb, sb2);
        } else {
            assert(sb2 + p2(sb) <= sa) by (nonlinear_arith) requires b < a, sa == a * p.nu, sb2 == b * p.nu, p2(sb) == p.nu;
            lemma_distinct_cosets(h, l, sb2, sb, sa);
        }
        lemma_fpow_canon(elem(h, l, sa), p2(sb));
        lemma_fpow_canon(elem(h, l, sb2), p2(sb));
        lemma_canon_mod(dl[a]);
        lemma_canon_mod(dl[b]);
    }
    // All points are distinct.
    lemma_point_seq_distinct(p, sb, h, s);
    // Roles.
    assert forall|t: int, j: int| 0 <= t < p.n_c && 0 <= j < p.nu implies match #[trigger] (pts.place)(t, j) {
        Some(f) => 0 <= f < products_max(p),
        None => true,
    } by {
        lemma_bitrev_spec(j as nat, sb);
        lemma_bitrev_bound(j as nat, sb);
        assert(s(t).products <= products_max(p));
    }
    assert forall|t: int, a: int, b: int| 0 <= t < p.n_c && 0 <= a < p.nu && 0 <= b < p.nu && a != b implies
        #[trigger] (pts.place)(t, a) != #[trigger] (pts.place)(t, b) by {
        lemma_bitrev_spec(a as nat, sb);
        lemma_bitrev_spec(b as nat, sb);
        lemma_bitrev_bound(a as nat, sb);
        lemma_bitrev_bound(b as nat, sb);
        if spec_bitrev(a as nat, sb) == spec_bitrev(b as nat, sb) {
            lemma_bitrev_inj(a as nat, b as nat, sb);
        }
    }
}

/// `delta_t == pt(t nu)`.
proof fn lemma_delta_elem(p: SpecParams, sb: nat, h: int, s: SpecSystem, t: int)
    requires qp_ok(p, sb), 0 <= t < p.n_c,
    ensures rust_row_points(p, h, s).delta[t] == elem(h, log_h(p), (t * p.nu) as nat),
{
    lemma_qp_facts(p, sb);
    let l = log_h(p);
    let u = (l - sb) as nat;
    lemma_bitrev_spec(t as nat, u);
    lemma_bitrev_split(0, t as nat, sb, u);
    lemma_bitrev_zero(sb);
    assert(t * p.nu >= 0) by (nonlinear_arith) requires t >= 0;
    assert(0 + p2(sb) * (t as nat) == (t * p.nu) as nat) by {
        lemma_mul_is_commutative(t, p.nu as int);
    }
    assert(sb + u == l);
    assert(p2(u) * spec_bitrev(0, sb) == 0) by (nonlinear_arith) requires spec_bitrev(0, sb) == 0;
}

} // verus!
