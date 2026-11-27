//! The domain `H` of order `2^L` in bit-reversed order (Section 4.4).
//!
//! Position `i` holds `h^{bitrev_L(i)}` for a primitive `2^L`-th root `h`.
//! The caller supplies `h`. An aligned run of `2^t` positions (a block) is
//! a coset `delta G_t` of the subgroup `G_t` of order `2^t`, so its
//! vanishing polynomial is `X^{2^t} - delta^{2^t}`. A range of positions
//! splits into `O(L)` blocks. This gives fast vanishing polynomials,
//! evaluation, and interpolation on ranges.
use crate::field::fr;
use crate::field::fr::Fr;
use crate::math::modq::*;
use crate::math::ntt_spec::*;
use crate::math::poly::*;
use crate::ntt::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Spec.
// ---------------------------------------------------------------------------

/// Position `i` of the domain with root `h` and size `2^l`: `h^{bitrev_l(i)}`.
pub open spec fn elem(h: int, l: nat, i: nat) -> int {
    fpow(h, spec_bitrev(i, l))
}

/// The domain `H`.
pub struct Domain {
    pub log: usize,
    pub size: usize,
    pub gen: Fr,
}

impl Domain {
    /// `size == 2^log` and `gen` is a primitive `2^log`-th root of unity.
    pub open spec fn wf(&self) -> bool {
        &&& self.size == p2(self.log as nat)
        &&& self.size < usize::MAX
        &&& self.gen.wf()
        &&& is_root(self.gen.v(), self.log as nat)
    }

    /// The element at position `i`.
    pub open spec fn pt(&self, i: int) -> int {
        elem(self.gen.v(), self.log as nat, i as nat)
    }

    /// The generator of the subgroup of order `2^t`: `h^{2^{L - t}}`.
    pub open spec fn sub_gen(&self, t: nat) -> int {
        fpow(self.gen.v(), p2((self.log - t) as nat))
    }
}

/// An aligned block of positions `[start, start + 2^log)`.
#[derive(Clone, Copy)]
pub struct Block {
    pub start: usize,
    pub log: usize,
    /// The coset shift `delta`, the element at position `start`.
    pub delta: Fr,
    /// `delta^{2^log}`: the vanishing polynomial is `X^{2^log} - c`.
    pub c: Fr,
}

/// One past the last position of `b`.
pub open spec fn bend(b: Block) -> int {
    b.start + p2(b.log as nat)
}

/// `b` is an aligned block of `d` with the right `delta` and `c`.
pub open spec fn block_ok(d: Domain, b: Block) -> bool {
    &&& b.log <= d.log
    &&& (b.start as nat) % p2(b.log as nat) == 0
    &&& bend(b) <= d.size
    &&& b.delta.wf()
    &&& b.c.wf()
    &&& b.delta.v() == d.pt(b.start as int)
    &&& b.c.v() == fpow(b.delta.v(), p2(b.log as nat))
}

/// The start of block `e` in a tiling that starts at `start`.
#[verifier::opaque]
pub open spec fn bstart(bs: Seq<Block>, e: int, start: int) -> int {
    if e <= 0 { start } else { bend(bs[e - 1]) }
}

/// `bs` are valid blocks that cover `[start, end)` in order.
pub open spec fn tiles(d: Domain, bs: Seq<Block>, start: int, end: int) -> bool {
    &&& forall|e: int| 0 <= e < bs.len() ==> block_ok(d, #[trigger] bs[e])
    &&& forall|e: int| 0 <= e < bs.len() ==> (#[trigger] bs[e]).start == bstart(bs, e, start)
    &&& bstart(bs, bs.len() as int, start) == end
}

/// The block sizes strictly decrease.
pub open spec fn shrinking(bs: Seq<Block>) -> bool {
    forall|a: int, b: int| 0 <= a < b < bs.len() ==> (#[trigger] bs[b]).log < (#[trigger] bs[a]).log
}

/// The factor `x^{2^t} - c` of a block.
pub open spec fn bfactor(b: Block, x: int) -> int {
    fsub(fpow(x, p2(b.log as nat)), b.c.v())
}

/// The vanishing polynomial of the blocks, at `x`.
pub open spec fn zprod(bs: Seq<Block>, x: int) -> int
    decreases bs.len(),
{
    if bs.len() == 0 { 1 } else { fmul(zprod(bs.drop_last(), x), bfactor(bs.last(), x)) }
}

// ---------------------------------------------------------------------------
// Lemmas.
// ---------------------------------------------------------------------------

/// A valid block is the coset `delta G_t`: position `start + j` holds
/// `delta g_t^{bitrev_t(j)}` for the generator `g_t` of `G_t`, and it is a
/// root of the block's vanishing polynomial `X^{2^t} - c`.
pub proof fn lemma_block_roots(d: Domain, b: Block, j: int)
    requires d.wf(), block_ok(d, b), 0 <= j < p2(b.log as nat),
    ensures
        is_root(d.sub_gen(b.log as nat), b.log as nat),
        d.pt(b.start + j) == fmul(b.delta.v(), fpow(d.sub_gen(b.log as nat), spec_bitrev(j as nat, b.log as nat))),
        bfactor(b, d.pt(b.start + j)) == 0,
{
    let s = b.start as nat;
    let h = d.gen.v();
    let l = d.log as nat;
    assert(s + j as nat == (b.start + j) as nat);
    assert(s + 0 == s);
    lemma_block_elem(h, l, s, b.log as nat, j as nat);
    lemma_block_pow(h, l, s, b.log as nat, j as nat, b.log as nat);
    lemma_fr_canon(b.c);
}

/// `a % 2^x == 0` gives `a % 2^y == 0` for `y <= x`.
pub proof fn lemma_mod_p2_weaken(a: nat, x: nat, y: nat)
    requires a % p2(x) == 0, y <= x,
    ensures a % p2(y) == 0,
{
    lemma_p2_mono(y, x);
    lemma_p2_pos(y);
    lemma_p2_pos((x - y) as nat);
    lemma_mod_mod(a as int, p2(y) as int, p2((x - y) as nat) as int);
}

/// A block of positions is a coset: `elem(s + j) == delta g_t^{bitrev_t(j)}`.
pub proof fn lemma_block_elem(h: int, l: nat, s: nat, t: nat, j: nat)
    requires is_root(h, l), t <= l, s % p2(t) == 0, j < p2(t),
    ensures
        is_root(fpow(h, p2((l - t) as nat)), t),
        elem(h, l, s + j) == fmul(elem(h, l, s), fpow(fpow(h, p2((l - t) as nat)), spec_bitrev(j, t))),
{
    let u = (l - t) as nat;
    let g = fpow(h, p2(u));
    lemma_root_pow(h, l, u);
    assert((l - u) as nat == t);
    lemma_p2_pos(t);
    let y = s / p2(t);
    lemma_fundamental_div_mod(s as int, p2(t) as int);
    assert(s == p2(t) * y);
    lemma_bitrev_split(j, y, t, u);
    lemma_bitrev_split(0, y, t, u);
    lemma_bitrev_zero(t);
    assert(t + u == l);
    let bj = spec_bitrev(j, t);
    let by_ = spec_bitrev(y, u);
    assert(p2(u) * spec_bitrev(0, t) == 0) by (nonlinear_arith) requires spec_bitrev(0, t) == 0;
    assert(spec_bitrev(s, l) == by_) by {
        assert(0 + p2(t) * y == s);
    }
    assert(spec_bitrev(s + j, l) == p2(u) * bj + by_) by {
        assert(j + p2(t) * y == s + j);
    }
    lemma_fpow_add(h, p2(u) * bj, by_);
    lemma_fpow_mul(h, p2(u), bj);
    lemma_fmul_comm(fpow(g, bj), fpow(h, by_));
}

/// The power `x^{2^e}`, `e >= t`, is constant on a block of size `2^t`.
pub proof fn lemma_block_pow(h: int, l: nat, s: nat, t: nat, j: nat, e: nat)
    requires is_root(h, l), t <= e, t <= l, s % p2(t) == 0, j < p2(t),
    ensures fpow(elem(h, l, s + j), p2(e)) == fpow(elem(h, l, s), p2(e)),
{
    lemma_block_elem(h, l, s, t, j);
    let g = fpow(h, p2((l - t) as nat));
    let d = elem(h, l, s);
    let bj = spec_bitrev(j, t);
    lemma_fpow_fmul(d, fpow(g, bj), p2(e));
    lemma_fpow_mul(g, bj, p2(e));
    lemma_fpow_mul(g, p2(e), bj);
    lemma_mul_is_commutative(bj as int, p2(e) as int);
    lemma_p2_mono(t, e);
    lemma_fpow_mul(g, p2(t), p2((e - t) as nat));
    lemma_fpow_of_one(p2((e - t) as nat));
    lemma_fpow_of_one(bj);
    lemma_fpow_canon(d, p2(e));
    lemma_fmul_one(fpow(d, p2(e)));
}

/// `(h^{a})^{2^t} == (h^{2^t})^{bitrev_u(a / 2^t)}` for `a < 2^L`, `L = t + u`.
proof fn lemma_coset_key(h: int, l: nat, t: nat, a: nat)
    requires is_root(h, l), t <= l, a < p2(l),
    ensures
        fpow(elem(h, l, a), p2(t)) == fpow(fpow(h, p2(t)), spec_bitrev(a / p2(t), (l - t) as nat)),
{
    let u = (l - t) as nat;
    lemma_p2_pos(t);
    let x = a % p2(t);
    let y = a / p2(t);
    lemma_fundamental_div_mod(a as int, p2(t) as int);
    assert(a == x + p2(t) * y);
    lemma_bitrev_split(x, y, t, u);
    assert(t + u == l);
    let bx = spec_bitrev(x, t);
    let by_ = spec_bitrev(y, u);
    let ba = spec_bitrev(a, l);
    assert(ba == p2(u) * bx + by_);
    // (h^{ba})^{2^t} == h^{2^L bx} h^{2^t by}.
    lemma_fpow_mul(h, ba, p2(t));
    lemma_p2_add(t, u);
    assert(ba * p2(t) == p2(l) * bx + p2(t) * by_) by (nonlinear_arith)
        requires ba == p2(u) * bx + by_, p2(l) == p2(t) * p2(u);
    lemma_fpow_add(h, p2(l) * bx, p2(t) * by_);
    lemma_fpow_mul(h, p2(l), bx);
    lemma_fpow_of_one(bx);
    lemma_fpow_mul(h, p2(t), by_);
    lemma_fpow_canon(fpow(h, p2(t)), by_);
    lemma_fmul_one(fpow(fpow(h, p2(t)), by_));
}

/// Two blocks: the later block is not in the coset of the earlier block,
/// so `delta_b^{2^{t_e}} != c_e`.
pub proof fn lemma_distinct_cosets(h: int, l: nat, se: nat, te: nat, sb: nat)
    requires is_root(h, l), te <= l, se % p2(te) == 0, se + p2(te) <= sb, sb < p2(l),
    ensures fpow(elem(h, l, sb), p2(te)) != fpow(elem(h, l, se), p2(te)),
{
    let u = (l - te) as nat;
    lemma_p2_pos(te);
    lemma_p2_add(te, u);
    assert(te + u == l);
    let pt = p2(te) as int;
    assert(se < p2(l));
    lemma_coset_key(h, l, te, sb);
    lemma_coset_key(h, l, te, se);
    let yb = sb / p2(te);
    let ye = se / p2(te);
    // ye < yb < 2^u.
    lemma_fundamental_div_mod(se as int, pt);
    lemma_fundamental_div_mod(sb as int, pt);
    assert(se == pt * ye);
    assert(yb > ye) by {
        if yb <= ye {
            assert(pt * yb <= pt * ye) by (nonlinear_arith) requires yb <= ye, pt > 0;
            assert(sb % p2(te) < pt);
        }
    }
    assert(yb < p2(u)) by {
        if yb >= p2(u) {
            assert(pt * yb >= pt * p2(u)) by (nonlinear_arith) requires yb >= p2(u), pt > 0;
        }
    }
    lemma_bitrev_bound(yb, u);
    lemma_bitrev_bound(ye, u);
    if spec_bitrev(yb, u) == spec_bitrev(ye, u) {
        lemma_bitrev_inj(yb, ye, u);
    }
    lemma_root_pow(h, l, te);
    assert((l - te) as nat == u);
    lemma_root_distinct(fpow(h, p2(te)), u, spec_bitrev(yb, u), spec_bitrev(ye, u));
}

pub proof fn lemma_zprod_canon(bs: Seq<Block>, x: int)
    ensures canon(zprod(bs, x)),
    decreases bs.len(),
{
    lemma_q_pos();
    if bs.len() > 0 {
        lemma_zprod_canon(bs.drop_last(), x);
        lemma_canon_ops(zprod(bs.drop_last(), x), bfactor(bs.last(), x));
    }
}

/// One more block: `zprod(bs[..i+1]) == zprod(bs[..i]) * factor(bs[i])`.
pub proof fn lemma_zprod_take(bs: Seq<Block>, i: int, x: int)
    requires 0 <= i < bs.len(),
    ensures zprod(bs.take(i + 1), x) == fmul(zprod(bs.take(i), x), bfactor(bs[i], x)),
{
    assert(bs.take(i + 1).drop_last() =~= bs.take(i));
}

/// A zero factor makes the product zero.
pub proof fn lemma_zprod_zero(bs: Seq<Block>, x: int, e: int)
    requires 0 <= e < bs.len(), bfactor(bs[e], x) == 0,
    ensures zprod(bs, x) == 0,
    decreases bs.len(),
{
    if e == bs.len() - 1 {
        lemma_fmul_zero(zprod(bs.drop_last(), x));
    } else {
        lemma_zprod_zero(bs.drop_last(), x, e);
        lemma_fmul_zero(bfactor(bs.last(), x));
    }
}

/// Points with equal powers `x^{2^t}` give equal products.
pub proof fn lemma_zprod_cong(bs: Seq<Block>, x: int, y: int)
    requires forall|e: int| 0 <= e < bs.len() ==> fpow(x, p2((#[trigger] bs[e]).log as nat)) == fpow(y, p2(bs[e].log as nat)),
    ensures zprod(bs, x) == zprod(bs, y),
    decreases bs.len(),
{
    if bs.len() > 0 {
        let bd = bs.drop_last();
        assert forall|e: int| 0 <= e < bd.len() implies fpow(x, p2((#[trigger] bd[e]).log as nat)) == fpow(y, p2(bd[e].log as nat)) by {
            assert(bd[e] == bs[e]);
        }
        lemma_zprod_cong(bd, x, y);
        assert(bs.last() == bs[bs.len() - 1]);
    }
}

/// Nonzero factors give a nonzero product.
pub proof fn lemma_zprod_nonzero(bs: Seq<Block>, x: int)
    requires forall|e: int| 0 <= e < bs.len() ==> bfactor(#[trigger] bs[e], x) != 0,
    ensures zprod(bs, x) != 0,
    decreases bs.len(),
{
    lemma_q_pos();
    if bs.len() > 0 {
        let bd = bs.drop_last();
        assert forall|e: int| 0 <= e < bd.len() implies bfactor(#[trigger] bd[e], x) != 0 by {
            assert(bd[e] == bs[e]);
        }
        lemma_zprod_nonzero(bd, x);
        lemma_zprod_canon(bd, x);
        assert(bs.last() == bs[bs.len() - 1]);
        lemma_canon_ops(fpow(x, p2(bs.last().log as nat)), bs.last().c.v());
        lemma_fmul_nonzero(zprod(bd, x), bfactor(bs.last(), x));
    }
}

/// `bstart` of the first block, and of a pushed block.
pub proof fn lemma_bstart_push(bs: Seq<Block>, b: Block, start: int, e: int)
    requires 0 <= e <= bs.len(),
    ensures
        bstart(bs, 0, start) == start,
        bstart(bs.push(b), e, start) == bstart(bs, e, start),
        bstart(bs.push(b), bs.len() as int + 1, start) == bend(b),
{
    reveal(bstart);
    if e > 0 {
        assert(bs.push(b)[e - 1] == bs[e - 1]);
    }
    assert(bs.push(b)[bs.len() as int] == b);
}

/// One step along a tiling: `bstart(a + 1) == bstart(a) + 2^{t_a}`.
pub proof fn lemma_bstart_step(d: Domain, bs: Seq<Block>, start: int, end: int, a: int)
    requires tiles(d, bs, start, end), 0 <= a < bs.len(),
    ensures
        bs[a].start == bstart(bs, a, start),
        bstart(bs, a + 1, start) == bstart(bs, a, start) + p2(bs[a].log as nat),
{
    reveal(bstart);
}

proof fn lemma_bstart_le(d: Domain, bs: Seq<Block>, start: int, end: int, a: int, b: int)
    requires tiles(d, bs, start, end), 0 <= a <= b <= bs.len(),
    ensures bstart(bs, a, start) <= bstart(bs, b, start),
    decreases b - a,
{
    if a < b {
        lemma_bstart_le(d, bs, start, end, a, b - 1);
        lemma_bstart_step(d, bs, start, end, b - 1);
        lemma_p2_pos(bs[b - 1].log as nat);
    }
}

/// Starts grow along a tiling and stay in `[start, end]`.
pub proof fn lemma_bstart_mono(d: Domain, bs: Seq<Block>, start: int, end: int, a: int, b: int)
    requires tiles(d, bs, start, end), 0 <= a <= b <= bs.len(),
    ensures
        bstart(bs, a, start) <= bstart(bs, b, start), start <= bstart(bs, a, start) <= end,
        bstart(bs, 0, start) == start,
{
    lemma_bstart_le(d, bs, start, end, a, b);
    lemma_bstart_le(d, bs, start, end, 0, a);
    lemma_bstart_le(d, bs, start, end, a, bs.len() as int);
    reveal(bstart);
}

/// The factor of block `e` is nonzero at `delta` of a later block `b` in a
/// shrinking tiling from 0.
proof fn lemma_mb_nonzero(d: Domain, bs: Seq<Block>, len: int, bi: int)
    requires d.wf(), tiles(d, bs, 0, len), shrinking(bs), 0 <= bi < bs.len(),
    ensures zprod(bs.take(bi), bs[bi].delta.v()) != 0,
{
    let b = bs[bi];
    let tk = bs.take(bi);
    assert forall|e: int| 0 <= e < tk.len() implies bfactor(#[trigger] tk[e], b.delta.v()) != 0 by {
        let be = bs[e];
        assert(tk[e] == be);
        assert(block_ok(d, be));
        assert(block_ok(d, b));
        lemma_bstart_mono(d, bs, 0, len, e + 1, bi);
        lemma_bstart_step(d, bs, 0, len, e);
        lemma_bstart_step(d, bs, 0, len, bi);
        lemma_p2_pos(b.log as nat);
        lemma_distinct_cosets(d.gen.v(), d.log as nat, be.start as nat, be.log as nat, b.start as nat);
        lemma_fpow_canon(b.delta.v(), p2(be.log as nat));
        lemma_fr_canon(be.c);
    }
    lemma_zprod_nonzero(tk, b.delta.v());
}

/// On block `bi` of a shrinking tiling, the earlier factors are constant
/// and the factor of block `bi` vanishes.
proof fn lemma_on_block(d: Domain, bs: Seq<Block>, len: int, bi: int, j: int)
    requires d.wf(), tiles(d, bs, 0, len), shrinking(bs), 0 <= bi < bs.len(), 0 <= j < p2(bs[bi].log as nat),
    ensures
        zprod(bs.take(bi), d.pt(bs[bi].start + j)) == zprod(bs.take(bi), bs[bi].delta.v()),
        bfactor(bs[bi], d.pt(bs[bi].start + j)) == 0,
{
    let b = bs[bi];
    let s = b.start as nat;
    let h = d.gen.v();
    let l = d.log as nat;
    let x = d.pt(b.start + j);
    assert(block_ok(d, b));
    assert(s + j as nat == (b.start + j) as nat);
    assert(s + 0 == s);
    let tk = bs.take(bi);
    assert forall|e: int| 0 <= e < tk.len() implies
        fpow(x, p2((#[trigger] tk[e]).log as nat)) == fpow(b.delta.v(), p2(tk[e].log as nat)) by {
        assert(tk[e] == bs[e]);
        assert(bs[bi].log < bs[e].log);
        lemma_block_pow(h, l, s, b.log as nat, j as nat, bs[e].log as nat);
    }
    lemma_zprod_cong(tk, x, b.delta.v());
    lemma_block_pow(h, l, s, b.log as nat, j as nat, b.log as nat);
    lemma_fr_canon(b.c);
}

/// The CRT step at an old point: `u` vanishes there.
proof fn lemma_crt_old(x: int, v: int, f0x: int, u0x: int, z: int, uux: int, f1x: int, fct: int, z1: int)
    requires canon(v), f0x == v, z == 0, uux == fmul(u0x, z), f1x == fadd(uux, f0x), z1 == fmul(z, fct),
    ensures f1x == v, z1 == 0,
{
    lemma_fmul_zero(u0x);
    lemma_fadd_zero(v);
    lemma_fmul_zero(fct);
}

/// The CRT step at a new point: `u` corrects the value.
proof fn lemma_crt_new(v: int, fbj: int, mb: int, mbi: int, u0x: int, uux: int, f1x: int, z1: int, fct: int)
    requires
        canon(v), canon(fbj), fmul(mb, mbi) == 1, u0x == fmul(fsub(v, fbj), mbi),
        uux == fmul(u0x, mb), f1x == fadd(uux, fbj), fct == 0, z1 == fmul(mb, fct),
    ensures f1x == v, z1 == 0,
{
    lemma_q_pos();
    let w = fsub(v, fbj);
    lemma_fmul_assoc(w, mbi, mb);
    lemma_fmul_comm(mbi, mb);
    lemma_canon_ops(v, fbj);
    lemma_fmul_one(w);
    lemma_fsub_add(v, fbj);
    lemma_fmul_zero(mb);
}

/// The CRT step at one point `p` of `[0, bend(b))`.
proof fn lemma_crt_point(
    d: Domain, bs: Seq<Block>, len: int, bi: int,
    f0: Seq<int>, fb: Seq<int>, vals: Seq<int>, mb: int, mbi: int, u0: Seq<int>, uu: Seq<int>, f1: Seq<int>, p: int,
)
    requires
        d.wf(), tiles(d, bs, 0, len), shrinking(bs), 0 <= bi < bs.len(),
        vals.len() == len, canon_seq(vals), bend(bs[bi]) <= len, 0 <= p < bend(bs[bi]),
        p < bs[bi].start ==> peval(f0, d.pt(p)) == vals[p] && zprod(bs.take(bi), d.pt(p)) == 0,
        fb.len() == p2(bs[bi].log as nat), canon_seq(fb),
        p >= bs[bi].start ==> fb[p - bs[bi].start] == peval(f0, d.pt(p)),
        mb == zprod(bs.take(bi), bs[bi].delta.v()), fmul(mb, mbi) == 1,
        p >= bs[bi].start ==> peval(u0, d.pt(p)) == fmul(fsub(vals[p], fb[p - bs[bi].start]), mbi),
        peval(uu, d.pt(p)) == fmul(peval(u0, d.pt(p)), zprod(bs.take(bi), d.pt(p))),
        peval(f1, d.pt(p)) == fadd(peval(uu, d.pt(p)), peval(f0, d.pt(p))),
    ensures peval(f1, d.pt(p)) == vals[p], zprod(bs.take(bi + 1), d.pt(p)) == 0,
{
    let b = bs[bi];
    let s = b.start as int;
    let x = d.pt(p);
    lemma_zprod_take(bs, bi, x);
    if p < s {
        lemma_crt_old(x, vals[p], peval(f0, x), peval(u0, x), zprod(bs.take(bi), x), peval(uu, x),
            peval(f1, x), bfactor(b, x), zprod(bs.take(bi + 1), x));
    } else {
        let j = p - s;
        assert(s + j == p);
        lemma_on_block(d, bs, len, bi, j);
        lemma_crt_new(vals[p], fb[j], mb, mbi, peval(u0, x), peval(uu, x), peval(f1, x),
            zprod(bs.take(bi + 1), x), bfactor(b, x));
    }
}

/// One step of the incremental CRT.
proof fn lemma_crt_step(
    d: Domain, bs: Seq<Block>, len: int, bi: int,
    f0: Seq<int>, fb: Seq<int>, vals: Seq<int>, mb: int, mbi: int, u0: Seq<int>, uu: Seq<int>, f1: Seq<int>,
)
    requires
        d.wf(), tiles(d, bs, 0, len), shrinking(bs), 0 <= bi < bs.len(),
        vals.len() == len, canon_seq(vals),
        f0.len() == bs[bi].start,
        forall|p: int| 0 <= p < bs[bi].start ==> #[trigger] peval(f0, d.pt(p)) == vals[p],
        forall|p: int| 0 <= p < bs[bi].start ==> #[trigger] zprod(bs.take(bi), d.pt(p)) == 0,
        fb.len() == p2(bs[bi].log as nat), canon_seq(fb),
        forall|j: int| 0 <= j < fb.len() ==> #[trigger] fb[j] == peval(f0, d.pt(bs[bi].start + j)),
        mb == zprod(bs.take(bi), bs[bi].delta.v()), fmul(mb, mbi) == 1,
        forall|j: int| 0 <= j < fb.len() ==> #[trigger] peval(u0, d.pt(bs[bi].start + j)) == fmul(fsub(vals[bs[bi].start + j], fb[j]), mbi),
        forall|x: int| #[trigger] peval(uu, x) == fmul(peval(u0, x), zprod(bs.take(bi), x)),
        forall|x: int| #[trigger] peval(f1, x) == fadd(peval(uu, x), peval(f0, x)),
    ensures
        forall|p: int| 0 <= p < bend(bs[bi]) ==> #[trigger] peval(f1, d.pt(p)) == vals[p],
        forall|p: int| 0 <= p < bend(bs[bi]) ==> #[trigger] zprod(bs.take(bi + 1), d.pt(p)) == 0,
{
    let b = bs[bi];
    let s = b.start as int;
    lemma_bstart_mono(d, bs, 0, len, bi + 1, bs.len() as int);
    lemma_bstart_step(d, bs, 0, len, bi);
    assert(bend(b) <= len);
    assert forall|p: int| 0 <= p < bend(b) implies #[trigger] peval(f1, d.pt(p)) == vals[p] by {
        lemma_crt_point(d, bs, len, bi, f0, fb, vals, mb, mbi, u0, uu, f1, p);
    }
    assert forall|p: int| 0 <= p < bend(b) implies #[trigger] zprod(bs.take(bi + 1), d.pt(p)) == 0 by {
        lemma_crt_point(d, bs, len, bi, f0, fb, vals, mb, mbi, u0, uu, f1, p);
    }
}

// ---------------------------------------------------------------------------
// Exec helpers.
// ---------------------------------------------------------------------------

/// `2^t` as a `usize`.
pub fn p2_exec(t: usize) -> (r: usize)
    requires p2(t as nat) <= usize::MAX,
    ensures r == p2(t as nat),
{
    let mut r: usize = 1;
    let mut i: usize = 0;
    while i < t
        invariant i <= t, r == p2(i as nat), p2(t as nat) <= usize::MAX,
        decreases t - i,
    {
        proof { lemma_p2_mono((i + 1) as nat, t as nat); }
        r = 2 * r;
        i += 1;
    }
    r
}

/// `x^{2^t}` by `t` squarings.
pub fn pow2k(x: &Fr, t: usize) -> (r: Fr)
    requires x.wf(),
    ensures r.wf(), r.v() == fpow(x.v(), p2(t as nat)),
{
    let mut r = *x;
    let mut i: usize = 0;
    proof {
        lemma_fpow_0_1(x.v());
        lemma_fr_canon(*x);
        lemma_canon_mod(x.v());
    }
    while i < t
        invariant i <= t, x.wf(), r.wf(), r.v() == fpow(x.v(), p2(i as nat)),
        decreases t - i,
    {
        let ghost ri = r.v();
        r = fr::mul(&r, &r);
        proof { lemma_fpow_add(x.v(), p2(i as nat), p2(i as nat)); }
        i += 1;
    }
    r
}

/// `f * (X^m - c)`.
#[verifier::loop_isolation(false)]
pub fn mul_binomial(f: &Vec<Fr>, m: usize, c: &Fr) -> (r: Vec<Fr>)
    requires all_wf(f@), c.wf(), f.len() + m <= usize::MAX,
    ensures
        r.len() == f.len() + m, all_wf(r@),
        forall|x: int| #[trigger] peval(fvals(r@), x) == fmul(peval(fvals(f@), x), fsub(fpow(x, m as nat), c.v())),
{
    let n = f.len();
    let ghost a = Seq::new((n + m) as nat, |p: int| if p >= m { f[p - m].v() } else { 0 });
    let ghost b = Seq::new((n + m) as nat, |p: int| if p < n { f[p].v() } else { 0 });
    let mut r: Vec<Fr> = Vec::with_capacity(n + m);
    let z = fr::zero();
    let mut p: usize = 0;
    while p < n + m
        invariant
            p <= n + m, r.len() == p, z.wf(), z.v() == 0, n == f.len(), n + m <= usize::MAX, all_wf(f@), c.wf(),
            forall|q: int| 0 <= q < p ==> (#[trigger] r[q]).wf() && r[q].v() == fsub(a[q], fmul(c.v(), b[q])),
        decreases n + m - p,
    {
        let lo = if p >= m { f[p - m] } else { z };
        let hi = if p < n { fr::mul(c, &f[p]) } else { z };
        proof {
            lemma_fmul_zero(c.v());
            assert(lo.v() == a[p as int]);
            assert(hi.v() == fmul(c.v(), b[p as int]));
        }
        r.push(fr::sub(&lo, &hi));
        p += 1;
    }
    proof {
        let cb = Seq::new((n + m) as nat, |p: int| fmul(c.v(), b[p]));
        assert forall|p: int| 0 <= p < n + m implies #[trigger] fvals(r@)[p] == fsub(a[p], cb[p]) by {
            if p >= n {
                lemma_fmul_zero(c.v());
                if p >= m {
                    lemma_fr_canon(f[p - m]);
                }
                lemma_fadd_zero(a[p]);
            }
        }
        assert(a =~= zeros(m as nat) + fvals(f@));
        assert(b =~= fvals(f@) + zeros(m as nat));
        assert forall|x: int| #[trigger] peval(fvals(r@), x) == fmul(peval(fvals(f@), x), fsub(fpow(x, m as nat), c.v())) by {
            let fx = peval(fvals(f@), x);
            lemma_peval_sub(a, cb, fvals(r@), x);
            lemma_peval_scale(b, cb, c.v(), x);
            lemma_peval_shift(m as nat, fvals(f@), x);
            lemma_peval_pad(fvals(f@), b, x);
            lemma_fmul_dist_sub(fx, fpow(x, m as nat), c.v());
            lemma_fmul_comm(fx, fpow(x, m as nat));
            lemma_fmul_comm(fx, c.v());
        }
    }
    r
}

/// `r[i] += sc * f[pos + i]` for `i < cl`.
#[verifier::loop_isolation(false)]
fn add_scaled(r: &mut Vec<Fr>, f: &Vec<Fr>, pos: usize, cl: usize, sc: &Fr)
    requires cl <= old(r).len(), pos + cl <= f.len(), all_wf(old(r)@), all_wf(f@), sc.wf(),
    ensures
        final(r).len() == old(r).len(), all_wf(final(r)@),
        forall|i: int| 0 <= i < cl ==> #[trigger] final(r)[i].v() == fadd(old(r)[i].v(), fmul(sc.v(), f[pos + i].v())),
        forall|i: int| cl <= i < final(r).len() ==> #[trigger] final(r)[i] == old(r)[i],
{
    let mut i: usize = 0;
    while i < cl
        invariant
            i <= cl, cl <= r.len(), r.len() == old(r).len(), pos + cl <= f.len(), all_wf(f@), all_wf(r@), sc.wf(),
            forall|p: int| 0 <= p < old(r).len() ==> (#[trigger] old(r)[p]).wf(),
            forall|p: int| 0 <= p < i ==> #[trigger] r[p].v() == fadd(old(r)[p].v(), fmul(sc.v(), f[pos + p].v())),
            forall|p: int| i <= p < r.len() ==> #[trigger] r[p] == old(r)[p],
        decreases cl - i,
    {
        let t = fr::mul(sc, &f[pos + i]);
        let y = fr::add(&r[i], &t);
        r.set(i, y);
        i += 1;
    }
}

/// One chunk of the reduction modulo `X^m - c`.
proof fn lemma_reduce_step(
    r0: Seq<int>, r1: Seq<int>, fs: Seq<int>, pos: nat, cl: nat, m: nat, sc: int, c: int, kk: nat,
)
    requires
        r0.len() == m, r1.len() == m, cl <= m, pos + cl <= fs.len(), pos == kk * m,
        sc == fpow(c, kk), canon_seq(r0),
        forall|i: int| 0 <= i < cl ==> #[trigger] r1[i] == fadd(r0[i], fmul(sc, fs[pos + i])),
        forall|i: int| cl <= i < m ==> #[trigger] r1[i] == r0[i],
        forall|x: int| fpow(x, m) == c ==> #[trigger] peval(r0, x) == peval(fs.take(pos as int), x),
    ensures
        forall|x: int| fpow(x, m) == c ==> #[trigger] peval(r1, x) == peval(fs.take((pos + cl) as int), x),
{
    let ch = fs.subrange(pos as int, (pos + cl) as int);
    let sch = Seq::new(cl, |i: int| fmul(sc, ch[i]));
    assert(fs.take((pos + cl) as int) =~= fs.take(pos as int) + ch);
    assert forall|x: int| fpow(x, m) == c implies #[trigger] peval(r1, x) == peval(fs.take((pos + cl) as int), x) by {
        lemma_peval_add_prefix(r0, sch, r1, x);
        lemma_peval_scale(ch, sch, sc, x);
        lemma_peval_concat(fs.take(pos as int), ch, x);
        lemma_fpow_mul(x, m, kk);
        lemma_mul_is_commutative(m as int, kk as int);
        assert(fs.take(pos as int).len() == pos);
    }
}

/// The loop step of `blocks`: push the largest aligned block at `s`.
proof fn lemma_blocks_step(d: Domain, o: Seq<Block>, b: Block, start: int, end: int)
    requires
        d.wf(), start <= b.start < end <= d.size,
        tiles(d, o, start, b.start as int),
        start == 0 ==> shrinking(o),
        start == 0 && o.len() > 0 ==> (b.start as nat) % p2(o.last().log as nat) == 0
            && (b.start >= end || end - b.start < p2(o.last().log as nat)),
        block_ok(d, b), bend(b) <= end,
        forall|t2: nat| b.log < t2 <= d.log ==> !((b.start as nat) % p2(t2) == 0 && #[trigger] p2(t2) <= end - b.start),
    ensures
        tiles(d, o.push(b), start, bend(b)),
        start == 0 ==> shrinking(o.push(b)),
        start == 0 ==> (bend(b) as nat) % p2(b.log as nat) == 0 && (bend(b) >= end || end - bend(b) < p2(b.log as nat)),
{
    let s = b.start as int;
    let t = b.log as nat;
    let pt = p2(t) as int;
    lemma_p2_pos(t);
    let o2 = o.push(b);
    assert forall|e: int| 0 <= e < o2.len() implies (#[trigger] o2[e]).start == bstart(o2, e, start) by {
        lemma_bstart_push(o, b, start, e);
        if e < o.len() {
            assert(o2[e] == o[e]);
        }
    }
    assert forall|e: int| 0 <= e < o2.len() implies block_ok(d, #[trigger] o2[e]) by {
        if e < o.len() {
            assert(o2[e] == o[e]);
        }
    }
    lemma_bstart_push(o, b, start, 0);
    assert(bstart(o2, o2.len() as int, start) == s + pt);
    if start == 0 && o.len() > 0 {
        let tl = o.last().log as nat;
        assert(t < tl) by {
            if t >= tl {
                lemma_p2_mono(tl, t);
            }
        }
    }
    if start == 0 {
        assert forall|a: int, bb: int| 0 <= a < bb < o2.len() implies (#[trigger] o2[bb]).log < (#[trigger] o2[a]).log by {
            if bb == o.len() {
                assert(o.last() == o[o.len() - 1]);
                if a < o.len() - 1 {
                    assert(o[o.len() - 1].log < o[a].log);
                }
            } else {
                assert(o2[bb] == o[bb]);
                assert(o2[a] == o[a]);
            }
        }
        // The next block is smaller than this one.
        let s2 = s + pt;
        if s2 < end && end - s2 >= pt {
            let t1 = (t + 1) as nat;
            assert(p2(t1) == 2 * pt);
            if t == d.log {
                assert(false);
            } else {
                if o.len() == 0 {
                    reveal(bstart);
                    assert(s == 0);
                    assert(0nat % p2(t1) == 0) by {
                        lemma_p2_pos(t1);
                    }
                } else {
                    let tl = o.last().log as nat;
                    lemma_mod_p2_weaken(s as nat, tl, t1);
                }
                assert(!((s as nat) % p2(t1) == 0 && p2(t1) <= end - s));
                assert(false);
            }
        }
        assert((s2 as nat) % p2(t) == 0) by {
            lemma_mod_add_multiples_vanish(s, pt);
        }
    }
}

// ---------------------------------------------------------------------------
// The domain.
// ---------------------------------------------------------------------------

impl Domain {
    /// The domain of size `2^log` with the primitive `2^log`-th root `gen`.
    pub fn new(log: usize, gen: Fr) -> (d: Domain)
        requires gen.wf(), is_root(gen.v(), log as nat), p2(log as nat) < usize::MAX,
        ensures d.wf(), d.log == log, d.gen == gen,
    {
        let size = p2_exec(log);
        Domain { log, size, gen }
    }

    /// The element at position `i`.
    pub fn elem(&self, i: usize) -> (r: Fr)
        requires self.wf(),
        ensures r.wf(), r.v() == self.pt(i as int),
    {
        let e = bitrev(i, self.log);
        let r = fr::pow(&self.gen, &[e as u64, 0, 0, 0]);
        proof {
            assert(lval([e as u64, 0, 0, 0]) == e);
        }
        r
    }

    /// The generator `h^{2^{L - t}}` of the subgroup of order `2^t`.
    pub fn sub_gen_exec(&self, t: usize) -> (r: Fr)
        requires self.wf(), t <= self.log,
        ensures r.wf(), r.v() == self.sub_gen(t as nat), is_root(r.v(), t as nat),
    {
        proof {
            lemma_root_pow(self.gen.v(), self.log as nat, (self.log - t) as nat);
            assert((self.log - (self.log - t)) as nat == t as nat);
        }
        pow2k(&self.gen, self.log - t)
    }

    /// Splits `[start, end)` into aligned blocks, in increasing position
    /// order. From `start == 0` the block sizes strictly decrease.
    #[verifier::loop_isolation(false)]
    pub fn blocks(&self, start: usize, end: usize) -> (bs: Vec<Block>)
        requires self.wf(), start <= end <= self.size,
        ensures tiles(*self, bs@, start as int, end as int), start == 0 ==> shrinking(bs@),
    {
        let mut out: Vec<Block> = Vec::new();
        let mut s = start;
        proof {
            reveal(bstart);
            assert(bstart(out@, 0, start as int) == start);
        }
        while s < end
            invariant
                self.wf(), start <= s <= end <= self.size,
                tiles(*self, out@, start as int, s as int),
                start == 0 ==> shrinking(out@),
                start == 0 && out.len() > 0 ==> (s as nat) % p2(out@.last().log as nat) == 0
                    && (s >= end || end - s < p2(out@.last().log as nat)),
            decreases end - s,
        {
            // The largest t <= L with 2^t | s and s + 2^t <= end.
            let mut t = self.log;
            let mut pt = self.size;
            proof { lemma_p2_pos(t as nat); }
            while !(s % pt == 0 && pt <= end - s)
                invariant
                    self.wf(), s < end <= self.size, t <= self.log, pt == p2(t as nat), pt >= 1,
                    forall|t2: nat| t < t2 <= self.log ==> !((s as nat) % p2(t2) == 0 && #[trigger] p2(t2) <= end - s),
                decreases t,
            {
                proof {
                    if t == 0 {
                        assert(p2(0) == 1);
                        assert(false);
                    }
                }
                t -= 1;
                pt = pt / 2;
                proof { lemma_p2_pos(t as nat); }
            }
            let delta = self.elem(s);
            let c = pow2k(&delta, t);
            let b = Block { start: s, log: t, delta, c };
            proof {
                lemma_p2_pos(t as nat);
                assert(block_ok(*self, b));
                lemma_blocks_step(*self, out@, b, start as int, end as int);
            }
            out.push(b);
            s = s + pt;
        }
        out
    }

    /// `prod_b (x^{2^{t_b}} - c_b)` over the blocks.
    #[verifier::loop_isolation(false)]
    pub fn vanishing_eval(&self, bs: &Vec<Block>, x: &Fr) -> (r: Fr)
        requires self.wf(), x.wf(), forall|e: int| 0 <= e < bs.len() ==> block_ok(*self, #[trigger] bs[e]),
        ensures r.wf(), r.v() == zprod(bs@, x.v()),
    {
        // x^{2^t} for t <= L.
        let mut pows: Vec<Fr> = Vec::new();
        let mut p = *x;
        let mut t: usize = 0;
        proof {
            lemma_p2_gt(self.log as nat);
            lemma_fpow_0_1(x.v());
            lemma_fr_canon(*x);
            lemma_canon_mod(x.v());
        }
        while t <= self.log
            invariant
                self.wf(), x.wf(), t <= self.log + 1, pows.len() == t, p.wf(), p.v() == fpow(x.v(), p2(t as nat)),
                forall|i: int| 0 <= i < t ==> (#[trigger] pows[i]).wf() && pows[i].v() == fpow(x.v(), p2(i as nat)),
            decreases self.log + 1 - t,
        {
            pows.push(p);
            p = fr::mul(&p, &p);
            proof { lemma_fpow_add(x.v(), p2(t as nat), p2(t as nat)); }
            t += 1;
        }
        let mut acc = fr::one();
        let mut e: usize = 0;
        proof { assert(bs@.take(0) =~= Seq::<Block>::empty()); }
        while e < bs.len()
            invariant
                self.wf(), e <= bs.len(), pows.len() == self.log + 1, acc.wf(),
                acc.v() == zprod(bs@.take(e as int), x.v()),
                forall|i: int| 0 <= i < pows.len() ==> (#[trigger] pows[i]).wf() && pows[i].v() == fpow(x.v(), p2(i as nat)),
                forall|i: int| 0 <= i < bs.len() ==> block_ok(*self, #[trigger] bs[i]),
            decreases bs.len() - e,
        {
            let b = bs[e];
            proof { assert(block_ok(*self, bs[e as int])); }
            let f = fr::sub(&pows[b.log], &b.c);
            acc = fr::mul(&acc, &f);
            proof { lemma_zprod_take(bs@, e as int, x.v()); }
            e += 1;
        }
        proof { assert(bs@.take(bs.len() as int) =~= bs@); }
        acc
    }

    /// Coefficients of `prod_b (X^{2^{t_b}} - c_b)` over the blocks of a
    /// tiling of `[start, end)`.
    #[verifier::loop_isolation(false)]
    pub fn vanishing_coeffs(&self, bs: &Vec<Block>, Ghost(start): Ghost<int>, Ghost(end): Ghost<int>) -> (r: Vec<Fr>)
        requires self.wf(), tiles(*self, bs@, start, end), 0 <= start <= end,
        ensures
            r.len() == end - start + 1, all_wf(r@),
            forall|x: int| #[trigger] peval(fvals(r@), x) == zprod(bs@, x),
    {
        let f = fr::one();
        let mut r: Vec<Fr> = Vec::new();
        r.push(f);
        proof {
            assert forall|x: int| #[trigger] peval(fvals(r@), x) == zprod(bs@.take(0), x) by {
                lemma_peval_one(fvals(r@), x);
            }
        }
        let mut e: usize = 0;
        proof { lemma_bstart_mono(*self, bs@, start, end, 0, 0); }
        while e < bs.len()
            invariant
                self.wf(), tiles(*self, bs@, start, end), 0 <= start <= end, e <= bs.len(),
                r.len() == bstart(bs@, e as int, start) - start + 1, all_wf(r@),
                forall|x: int| #[trigger] peval(fvals(r@), x) == zprod(bs@.take(e as int), x),
            decreases bs.len() - e,
        {
            let b = bs[e];
            proof {
                assert(block_ok(*self, bs[e as int]));
                lemma_bstart_mono(*self, bs@, start, end, e as int, e as int + 1);
                lemma_bstart_mono(*self, bs@, start, end, e as int + 1, bs.len() as int);
                lemma_bstart_step(*self, bs@, start, end, e as int);
            }
            let m = p2_exec(b.log);
            let ghost r0 = fvals(r@);
            r = mul_binomial(&r, m, &b.c);
            proof {
                assert forall|x: int| #[trigger] peval(fvals(r@), x) == zprod(bs@.take(e as int + 1), x) by {
                    lemma_zprod_take(bs@, e as int, x);
                    assert(peval(r0, x) == zprod(bs@.take(e as int), x));
                }
            }
            e += 1;
        }
        proof { assert(bs@.take(bs.len() as int) =~= bs@); }
        r
    }

    /// Values of `f` at the positions of `b`, in position order.
    #[verifier::loop_isolation(false)]
    pub fn eval_on_block(&self, f: &Vec<Fr>, b: &Block) -> (out: Vec<Fr>)
        requires self.wf(), block_ok(*self, *b), all_wf(f@),
        ensures
            out.len() == p2(b.log as nat), all_wf(out@),
            forall|j: int| 0 <= j < out.len() ==> #[trigger] out[j].v() == peval(fvals(f@), self.pt(b.start + j)),
    {
        proof {
            lemma_p2_mono(b.log as nat, self.log as nat);
        }
        let m = p2_exec(b.log);
        // Reduce modulo X^m - c.
        let mut r = zero_vec(m);
        let n = f.len();
        let mut pos: usize = 0;
        let mut scale = fr::one();
        let ghost mut kk: nat = 0;
        proof {
            lemma_fpow_0_1(b.c.v());
            assert forall|x: int| fpow(x, m as nat) == b.c.v() implies #[trigger] peval(fvals(r@), x) == peval(fvals(f@).take(0), x) by {
                assert(fvals(r@) =~= zeros(m as nat));
                lemma_peval_zeros(m as nat, x);
            }
        }
        while pos < n
            invariant
                self.wf(), block_ok(*self, *b), all_wf(f@), n == f.len(), m == p2(b.log as nat),
                pos <= n, r.len() == m, all_wf(r@), scale.wf(), scale.v() == fpow(b.c.v(), kk),
                pos == kk * m || pos == n,
                forall|x: int| fpow(x, m as nat) == b.c.v() ==> #[trigger] peval(fvals(r@), x) == peval(fvals(f@).take(pos as int), x),
            decreases n - pos,
        {
            let cl = if n - pos < m { n - pos } else { m };
            let ghost r0 = r@;
            add_scaled(&mut r, f, pos, cl, &scale);
            proof {
                lemma_fvals_canon(r0);
                assert(pos == kk * m);
                lemma_reduce_step(fvals(r0), fvals(r@), fvals(f@), pos as nat, cl as nat, m as nat, scale.v(), b.c.v(), kk);
                assert((kk + 1) * m == kk * m + m) by (nonlinear_arith);
            }
            pos = pos + cl;
            let ghost sc = scale.v();
            scale = fr::mul(&scale, &b.c);
            proof {
                assert(fpow(b.c.v(), kk + 1) == fmul(b.c.v(), fpow(b.c.v(), kk)));
                lemma_fmul_comm(sc, b.c.v());
                kk = kk + 1;
            }
        }
        proof {
            assert(fvals(f@).take(n as int) =~= fvals(f@));
        }
        // r(delta Y) on the subgroup, in natural order.
        let g = self.sub_gen_exec(b.log);
        let nat_vals = coset_fft(&r, &g, &b.delta, Ghost(b.log as nat));
        let mut out: Vec<Fr> = Vec::with_capacity(m);
        let mut j: usize = 0;
        while j < m
            invariant
                self.wf(), block_ok(*self, *b), m == p2(b.log as nat), j <= m, out.len() == j,
                nat_vals.len() == m, all_wf(nat_vals@), g.v() == self.sub_gen(b.log as nat),
                forall|k: int| 0 <= k < m ==> #[trigger] nat_vals[k].v() == peval(fvals(r@), fmul(b.delta.v(), fpow(g.v(), k as nat))),
                forall|x: int| fpow(x, m as nat) == b.c.v() ==> #[trigger] peval(fvals(r@), x) == peval(fvals(f@), x),
                forall|p: int| 0 <= p < j ==> (#[trigger] out[p]).wf() && out[p].v() == peval(fvals(f@), self.pt(b.start + p)),
            decreases m - j,
        {
            let k = bitrev(j, b.log);
            proof {
                let h = self.gen.v();
                let l = self.log as nat;
                lemma_block_elem(h, l, b.start as nat, b.log as nat, j as nat);
                lemma_block_pow(h, l, b.start as nat, b.log as nat, j as nat, b.log as nat);
                assert(b.start as nat + j as nat == (b.start + j) as nat);
                assert(b.start as nat + 0 == b.start as nat);
            }
            out.push(nat_vals[k]);
            j += 1;
        }
        out
    }

    /// The polynomial of degree below `2^t` with the given values at the
    /// positions of `b` (position order).
    #[verifier::loop_isolation(false)]
    pub fn interp_on_block(&self, vals: &Vec<Fr>, b: &Block) -> (u: Vec<Fr>)
        requires self.wf(), block_ok(*self, *b), all_wf(vals@), vals.len() == p2(b.log as nat),
        ensures
            u.len() == vals.len(), all_wf(u@),
            forall|j: int| 0 <= j < vals.len() ==> #[trigger] peval(fvals(u@), self.pt(b.start + j)) == vals[j].v(),
    {
        let m = vals.len();
        let mut r: Vec<Fr> = Vec::with_capacity(m);
        let mut k: usize = 0;
        while k < m
            invariant
                self.wf(), block_ok(*self, *b), m == vals.len(), m == p2(b.log as nat), all_wf(vals@), k <= m, r.len() == k,
                forall|i: int| 0 <= i < k ==> (#[trigger] r[i]).wf() && r[i].v() == vals[spec_bitrev(i as nat, b.log as nat) as int].v(),
            decreases m - k,
        {
            let i = bitrev(k, b.log);
            r.push(vals[i]);
            k += 1;
        }
        let g = self.sub_gen_exec(b.log);
        proof {
            lemma_root_nonzero(self.gen.v(), self.log as nat, spec_bitrev(b.start as nat, self.log as nat));
        }
        let u = coset_ifft(&r, &g, &b.delta, Ghost(b.log as nat));
        proof {
            assert forall|j: int| 0 <= j < vals.len() implies #[trigger] peval(fvals(u@), self.pt(b.start + j)) == vals[j].v() by {
                let h = self.gen.v();
                let l = self.log as nat;
                let t = b.log as nat;
                lemma_block_elem(h, l, b.start as nat, t, j as nat);
                assert(b.start as nat + j as nat == (b.start + j) as nat);
                assert(b.start as nat + 0 == b.start as nat);
                lemma_bitrev_bound(j as nat, t);
                lemma_bitrev_inv(j as nat, t);
                let k = spec_bitrev(j as nat, t) as int;
                assert(r[k].v() == vals[j].v());
            }
        }
        u
    }

    /// The polynomial of degree below `vals.len()` with value `vals[i]` at
    /// position `i`, for `i < vals.len()`. Incremental CRT over the blocks
    /// of `[0, vals.len())`.
    #[verifier::loop_isolation(false)]
    pub fn interpolate_prefix(&self, vals: &Vec<Fr>) -> (f: Vec<Fr>)
        requires self.wf(), vals.len() <= self.size, all_wf(vals@),
        ensures
            f.len() == vals.len(), all_wf(f@),
            forall|i: int| 0 <= i < vals.len() ==> #[trigger] peval(fvals(f@), self.pt(i)) == vals[i].v(),
    {
        let len = vals.len();
        let bs = self.blocks(0, len);
        let mut f: Vec<Fr> = Vec::new();
        let mut bi: usize = 0;
        proof {
            lemma_fvals_canon(vals@);
            lemma_bstart_mono(*self, bs@, 0, len as int, 0, 0);
        }
        while bi < bs.len()
            invariant
                self.wf(), len == vals.len(), len <= self.size, all_wf(vals@), canon_seq(fvals(vals@)),
                tiles(*self, bs@, 0, len as int), shrinking(bs@), bi <= bs.len(),
                f.len() == bstart(bs@, bi as int, 0), all_wf(f@),
                forall|p: int| 0 <= p < f.len() ==> #[trigger] peval(fvals(f@), self.pt(p)) == vals[p].v(),
                forall|p: int| 0 <= p < f.len() ==> #[trigger] zprod(bs@.take(bi as int), self.pt(p)) == 0,
            decreases bs.len() - bi,
        {
            let b = bs[bi];
            proof {
                assert(block_ok(*self, bs[bi as int]));
                lemma_bstart_step(*self, bs@, 0, len as int, bi as int);
                assert(b.start == f.len());
                lemma_bstart_mono(*self, bs@, 0, len as int, bi as int + 1, bs.len() as int);
                lemma_bstart_mono(*self, bs@, 0, len as int, 0, 0);
                lemma_p2_mono(b.log as nat, self.log as nat);
            }
            let s = b.start;
            let fb = self.eval_on_block(&f, &b);
            let m = fb.len();
            // mb: the earlier blocks' vanishing polynomial, constant on b.
            let mut mb = fr::one();
            let mut e: usize = 0;
            while e < bi
                invariant
                    self.wf(), bi < bs.len(), e <= bi, mb.wf(), block_ok(*self, b),
                    forall|i: int| 0 <= i < bs.len() ==> block_ok(*self, #[trigger] bs[i]),
                    mb.v() == zprod(bs@.take(e as int), b.delta.v()),
                decreases bi - e,
            {
                let be = bs[e];
                proof { assert(block_ok(*self, bs[e as int])); }
                let p = pow2k(&b.delta, be.log);
                let fct = fr::sub(&p, &be.c);
                mb = fr::mul(&mb, &fct);
                proof { lemma_zprod_take(bs@, e as int, b.delta.v()); }
                e += 1;
            }
            proof { lemma_mb_nonzero(*self, bs@, len as int, bi as int); }
            let mbi = fr::inverse(&mb);
            // Values of the correction u on b.
            let mut uv: Vec<Fr> = Vec::with_capacity(m);
            let mut j: usize = 0;
            while j < m
                invariant
                    j <= m, uv.len() == j, m == fb.len(), all_wf(fb@), all_wf(vals@), s + m <= len, len == vals.len(), mbi.wf(),
                    forall|i: int| 0 <= i < j ==> (#[trigger] uv[i]).wf() && uv[i].v() == fmul(fsub(vals[s + i].v(), fb[i].v()), mbi.v()),
                decreases m - j,
            {
                let d = fr::sub(&vals[s + j], &fb[j]);
                uv.push(fr::mul(&d, &mbi));
                j += 1;
            }
            let mut u = self.interp_on_block(&uv, &b);
            let ghost u0 = fvals(u@);
            // u * prod over earlier blocks.
            let mut e: usize = 0;
            proof {
                assert forall|x: int| #[trigger] peval(fvals(u@), x) == fmul(peval(u0, x), zprod(bs@.take(0), x)) by {
                    lemma_peval_canon(u0, x);
                    lemma_fmul_one(peval(u0, x));
                }
            }
            while e < bi
                invariant
                    self.wf(), tiles(*self, bs@, 0, len as int), bi < bs.len(), e <= bi, len <= self.size,
                    s == bstart(bs@, bi as int, 0), s + m <= len,
                    u.len() == m + bstart(bs@, e as int, 0), all_wf(u@),
                    forall|x: int| #[trigger] peval(fvals(u@), x) == fmul(peval(u0, x), zprod(bs@.take(e as int), x)),
                decreases bi - e,
            {
                let be = bs[e];
                proof {
                    assert(block_ok(*self, bs[e as int]));
                    lemma_bstart_mono(*self, bs@, 0, len as int, e as int + 1, bi as int);
                    lemma_bstart_step(*self, bs@, 0, len as int, e as int);
                    lemma_p2_mono(be.log as nat, self.log as nat);
                }
                let me = p2_exec(be.log);
                let ghost uprev = fvals(u@);
                u = mul_binomial(&u, me, &be.c);
                proof {
                    assert forall|x: int| #[trigger] peval(fvals(u@), x) == fmul(peval(u0, x), zprod(bs@.take(e as int + 1), x)) by {
                        lemma_zprod_take(bs@, e as int, x);
                        assert(peval(uprev, x) == fmul(peval(u0, x), zprod(bs@.take(e as int), x)));
                        lemma_fmul_assoc(peval(u0, x), zprod(bs@.take(e as int), x), bfactor(be, x));
                    }
                }
                e += 1;
            }
            // f + u.
            let ghost uu = fvals(u@);
            let ghost f0 = f@;
            let mut i: usize = 0;
            let fl = f.len();
            while i < fl
                invariant
                    i <= fl, fl == f.len(), fl <= u.len(), u.len() == uu.len(), all_wf(f@), all_wf(u@), f@ == f0,
                    forall|p: int| 0 <= p < i ==> #[trigger] u[p].v() == fadd(uu[p], f[p].v()),
                    forall|p: int| i <= p < u.len() ==> #[trigger] u[p].v() == uu[p],
                decreases fl - i,
            {
                let y = fr::add(&u[i], &f[i]);
                u.set(i, y);
                i += 1;
            }
            proof {
                lemma_fvals_canon(u@);
                assert forall|x: int| #[trigger] peval(fvals(u@), x) == fadd(peval(uu, x), peval(fvals(f0), x)) by {
                    lemma_fvals_canon(f0);
                    assert(canon_seq(uu)) by {
                        assert forall|p: int| 0 <= p < uu.len() implies canon(#[trigger] uu[p]) by {
                            lemma_q_pos();
                        }
                    }
                    lemma_peval_add_prefix(uu, fvals(f0), fvals(u@), x);
                }
                lemma_fvals_canon(fb@);
                lemma_crt_step(*self, bs@, len as int, bi as int, fvals(f0), fvals(fb@), fvals(vals@),
                    mb.v(), mbi.v(), u0, uu, fvals(u@));
            }
            f = u;
            bi += 1;
        }
        proof { assert(bs@.take(bs.len() as int) =~= bs@); }
        f
    }

    /// Values of `f` at positions `0..len`.
    #[verifier::loop_isolation(false)]
    pub fn evaluate_prefix(&self, f: &Vec<Fr>, len: usize) -> (out: Vec<Fr>)
        requires self.wf(), len <= self.size, all_wf(f@),
        ensures
            out.len() == len, all_wf(out@),
            forall|i: int| 0 <= i < len ==> #[trigger] out[i].v() == peval(fvals(f@), self.pt(i)),
    {
        let bs = self.blocks(0, len);
        let mut out: Vec<Fr> = Vec::new();
        let mut bi: usize = 0;
        proof { lemma_bstart_mono(*self, bs@, 0, len as int, 0, 0); }
        while bi < bs.len()
            invariant
                self.wf(), tiles(*self, bs@, 0, len as int), bi <= bs.len(), all_wf(f@),
                out.len() == bstart(bs@, bi as int, 0), all_wf(out@),
                forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i].v() == peval(fvals(f@), self.pt(i)),
            decreases bs.len() - bi,
        {
            let b = bs[bi];
            proof {
                assert(block_ok(*self, bs[bi as int]));
                lemma_bstart_mono(*self, bs@, 0, len as int, bi as int + 1, bs.len() as int);
                lemma_bstart_step(*self, bs@, 0, len as int, bi as int);
            }
            let fb = self.eval_on_block(f, &b);
            let mut j: usize = 0;
            while j < fb.len()
                invariant
                    j <= fb.len(), out.len() == b.start + j, all_wf(fb@), all_wf(out@),
                    b.start + fb.len() <= len,
                    forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i].v() == peval(fvals(f@), self.pt(i)),
                decreases fb.len() - j,
            {
                proof { assert(fb[j as int].v() == peval(fvals(f@), self.pt(b.start + j))); }
                out.push(fb[j]);
                j += 1;
            }
            bi += 1;
        }
        out
    }
}

} // verus!
