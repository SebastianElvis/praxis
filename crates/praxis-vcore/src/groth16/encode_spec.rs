//! The integers of DESIGN 2.2 - 2.4 as spec functions, and their lemmas.
//!
//! A relation (`VRel`) has products `X_L (sum g X_R)`, linear terms `g X_a`
//! and a constant `c`. An atom `X` is the integer of the bits
//! `start .. start + len` of the assignment `w`.
//!
//! A coefficient map `f(g, e)` gives the coefficient of a bit of weight
//! `2^e` of a term with coefficient `g`. The sums `sint`, `bsum`, `lsum`,
//! `psum` and `tsum` follow the loops of the encoder:
//! - `ideal`: `f(g, e) = g 2^e`. Then `tsum` is the relation value `R`.
//! - `md0`: `f(g, e) = [g 2^e]`, the representative in `[0, p)`. Then
//!   `tsum` is `S` of DESIGN 2.2.
//! - `(c0, m)`: `f(g, e) = (c0 [g 2^e]) mod m`. For `(1, q)` this is the
//!   mod-q constraint, for `(2^s, M)` the group constraint.
use super::encode::*;
use super::exact::*;
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// An entry `(index, value)` of a sparse linear form.
pub type Ent = (int, int);

pub type Lc = Seq<Ent>;

/// Products `(a, b)` of a constraint.
pub type Prods = Seq<(Lc, Lc)>;

/// A coefficient map `(g, e) -> coefficient`.
pub type Cf = spec_fn(int, nat) -> int;

/// A mode `(c0, m, filter)`: coefficients `(c0 [g 2^e]) mod m` (no
/// reduction if `m = 0`); `filter` drops entries of value 0.
pub type Md = (int, int, bool);

/// The products of a relation with the right terms as sequences.
pub type PTerms = Seq<(VAtom, Seq<Term>)>;

pub open spec fn pview(p: Seq<(VAtom, Vec<Term>)>) -> PTerms {
    p.map_values(|x: (VAtom, Vec<Term>)| (x.0, x.1@))
}

// ---------------------------------------------------------------------
// Values
// ---------------------------------------------------------------------

/// Bit `i` of `w` as 0 or 1.
pub open spec fn bit(w: Seq<bool>, i: int) -> int {
    if 0 <= i < w.len() && w[i] { 1 } else { 0 }
}

/// The integer `sum_(s < len) 2^s w[st + s]`.
pub open spec fn xv(w: Seq<bool>, st: int, len: nat) -> int
    decreases len,
{
    if len == 0 { 0 } else { xv(w, st, (len - 1) as nat) + pow2((len - 1) as nat) * bit(w, st + len - 1) }
}

pub open spec fn cf(g: int, e: nat, md: Md) -> int {
    if md.1 == 0 { md.0 * ((g * pow2(e)) % P()) } else { (md.0 * ((g * pow2(e)) % P())) % md.1 }
}

pub open spec fn cfm(md: Md) -> Cf {
    |g: int, e: nat| cf(g, e, md)
}

pub open spec fn ideal() -> Cf {
    |g: int, e: nat| g * pow2(e)
}

/// The representatives in `[0, p)` (DESIGN 2.2).
pub open spec fn md0() -> Md {
    (1, 0, false)
}

/// The mod-q constraint (DESIGN 2.3).
pub open spec fn mdq() -> Md {
    (1, Q(), false)
}

/// Relation `i` of a group with shift `s` (DESIGN 2.4).
pub open spec fn mdg(s: nat, mu: nat) -> Md {
    (pow2(s) as int, pow2(mu) as int, true)
}

/// Number of limbs of a left factor of `len` bits.
pub open spec fn nl(len: nat) -> nat {
    ((len + 7) / 8) as nat
}

/// Length of limb `l`.
pub open spec fn ll(len: nat, l: nat) -> nat {
    if len >= 8 * l + 8 { 8 } else { (len - 8 * l) as nat }
}

pub open spec fn sint(w: Seq<bool>, st: int, len: nat, g: int, e: nat, f: Cf) -> int
    decreases len,
{
    if len == 0 { 0 } else { sint(w, st, (len - 1) as nat, g, e, f) + f(g, (e + len - 1) as nat) * bit(w, st + len - 1) }
}

pub open spec fn bsum(w: Seq<bool>, rs: Seq<Term>, e: nat, f: Cf) -> int
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        let t = rs.last();
        bsum(w, rs.drop_last(), e, f) + sint(w, t.0.start as int, t.0.len as nat, lval(t.1), e, f)
    }
}

pub open spec fn lsum(w: Seq<bool>, a: VAtom, rs: Seq<Term>, f: Cf, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        let l = (n - 1) as nat;
        lsum(w, a, rs, f, l) + xv(w, a.start + 8 * l, ll(a.len as nat, l)) * bsum(w, rs, 8 * l, f)
    }
}

pub open spec fn psum(w: Seq<bool>, ps: PTerms, f: Cf) -> int
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        psum(w, ps.drop_last(), f) + lsum(w, ps.last().0, ps.last().1, f, nl(ps.last().0.len as nat))
    }
}

/// The relation sum without carries: `S` for `md0`, `R` for `ideal`.
pub open spec fn tsum(w: Seq<bool>, r: VRel, f: Cf) -> int {
    psum(w, pview(r.prods@), f) + bsum(w, r.lin@, 0, f) + f(lval(r.c), 0)
}

/// `S` of DESIGN 2.2.
pub open spec fn sval(w: Seq<bool>, r: VRel) -> int {
    tsum(w, r, cfm(md0()))
}

/// The carry `k`.
pub open spec fn kval(w: Seq<bool>, r: VRel) -> int {
    xv(w, r.k_start as int, r.k_len as nat)
}

pub open spec fn rlin(w: Seq<bool>, ts: Seq<Term>) -> int
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        rlin(w, ts.drop_last()) + lval(ts.last().1) * xv(w, ts.last().0.start as int, ts.last().0.len as nat)
    }
}

pub open spec fn rquad(w: Seq<bool>, ps: PTerms) -> int
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        rquad(w, ps.drop_last()) + xv(w, ps.last().0.start as int, ps.last().0.len as nat) * rlin(w, ps.last().1)
    }
}

/// The relation `R(X) = sum X_L (sum g X_R) + sum g X_a + c` over the integers.
pub open spec fn rval(w: Seq<bool>, r: VRel) -> int {
    rquad(w, pview(r.prods@)) + rlin(w, r.lin@) + lval(r.c)
}

// Term counts (the factor of the largest coefficient in the bound).

pub open spec fn nb(ts: Seq<Term>) -> int
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else { nb(ts.drop_last()) + ts.last().0.len }
}

pub open spec fn lcount(len: nat, n: nat) -> int
    decreases n,
{
    if n == 0 { 0 } else { lcount(len, (n - 1) as nat) + (pow2(ll(len, (n - 1) as nat)) - 1) }
}

pub open spec fn pcount(ps: PTerms) -> int
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        pcount(ps.drop_last()) + lcount(ps.last().0.len as nat, nl(ps.last().0.len as nat)) * nb(ps.last().1)
    }
}

/// `S_max = tcount (p - 1)` and `em = tcount + K` (DESIGN 2.2, 2.4).
pub open spec fn tcount(r: VRel) -> int {
    pcount(pview(r.prods@)) + nb(r.lin@) + 1
}

// ---------------------------------------------------------------------
// Entries (what the exec encoder emits)
// ---------------------------------------------------------------------

pub open spec fn lce(v: Lc, w: Seq<bool>) -> int
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { lce(v.drop_last(), w) + v.last().1 * bit(w, v.last().0) }
}

pub open spec fn pv(ps: Prods, w: Seq<bool>) -> int
    decreases ps.len(),
{
    if ps.len() == 0 { 0 } else { pv(ps.drop_last(), w) + lce(ps.last().0, w) * lce(ps.last().1, w) }
}

/// The value `sum_f a_f b_f - c` of a constraint.
pub open spec fn cval(ps: Prods, c: Lc, w: Seq<bool>) -> int {
    pv(ps, w) - lce(c, w)
}

/// The bits of one term: `(st + s, f(g, e + s))`.
pub open spec fn sseq(st: int, len: nat, g: int, e: nat, md: Md) -> Lc
    decreases len,
{
    if len == 0 {
        Seq::empty()
    } else {
        let pre = sseq(st, (len - 1) as nat, g, e, md);
        let x = cf(g, (e + len - 1) as nat, md);
        if md.2 && x == 0 { pre } else { pre.push((st + len - 1, x)) }
    }
}

pub open spec fn bseq(rs: Seq<Term>, e: nat, md: Md) -> Lc
    decreases rs.len(),
{
    if rs.len() == 0 {
        Seq::empty()
    } else {
        let t = rs.last();
        bseq(rs.drop_last(), e, md) + sseq(t.0.start as int, t.0.len as nat, lval(t.1), e, md)
    }
}

/// A limb `sum_i 2^i w[st + i]`.
pub open spec fn aseq(st: int, len: nat) -> Lc {
    Seq::new(len, |i: int| (st + i, pow2(i as nat) as int))
}

pub open spec fn lprods(a: VAtom, rs: Seq<Term>, md: Md, n: nat) -> Prods
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let l = (n - 1) as nat;
        lprods(a, rs, md, l).push((aseq(a.start + 8 * l, ll(a.len as nat, l)), bseq(rs, 8 * l, md)))
    }
}

pub open spec fn pseq(ps: PTerms, md: Md) -> Prods
    decreases ps.len(),
{
    if ps.len() == 0 { Seq::empty() } else { pseq(ps.drop_last(), md) + lprods(ps.last().0, ps.last().1, md, nl(ps.last().0.len as nat)) }
}

/// The constant at index 0 (`w_0 = 1`).
pub open spec fn constseq(c: int, md: Md) -> Lc {
    let x = cf(c, 0, md);
    if (if md.2 { x != 0 } else { c % P() != 0 }) { seq![(0int, x)] } else { Seq::empty() }
}

/// Negation modulo `q`.
pub open spec fn negs(v: Lc) -> Lc {
    v.map_values(|e: Ent| (e.0, (-e.1) % Q()))
}

/// `(2^t p) mod q` at carry bit `t` (mod-q constraint).
pub open spec fn kpos(ks: int, kl: nat) -> Lc {
    Seq::new(kl, |t: int| (ks + t, (pow2(t as nat) * P()) % Q()))
}

/// `kappa_t = (-c0 2^t p) mod m` at carry bit `t` (group constraint).
pub open spec fn kk(t: nat, md: Md) -> int {
    (-(md.0 * pow2(t) * P())) % md.1
}

pub open spec fn kseq(ks: int, kl: nat, md: Md) -> Lc
    decreases kl,
{
    if kl == 0 {
        Seq::empty()
    } else {
        let pre = kseq(ks, (kl - 1) as nat, md);
        let x = kk((kl - 1) as nat, md);
        if x == 0 { pre } else { pre.push((ks + kl - 1, x)) }
    }
}

pub open spec fn ksum(w: Seq<bool>, ks: int, kl: nat, md: Md) -> int
    decreases kl,
{
    if kl == 0 { 0 } else { ksum(w, ks, (kl - 1) as nat, md) + kk((kl - 1) as nat, md) * bit(w, ks + kl - 1) }
}

/// `2^(mu + u) mod q` at bit `u` of the group carry `j`.
pub open spec fn jseq(js: int, jl: nat, mu: nat) -> Lc {
    Seq::new(jl, |u: int| (js + u, (pow2((mu + u) as nat) as int) % Q()))
}

/// The products of the mod-q constraint (one empty product if none).
pub open spec fn rel_prods(r: VRel) -> Prods {
    let ps = pseq(pview(r.prods@), mdq());
    if ps.len() == 0 { seq![(Seq::<Ent>::empty(), Seq::<Ent>::empty())] } else { ps }
}

/// The linear side of the mod-q constraint: `-(linear terms) - c + k p`.
pub open spec fn rel_c(r: VRel) -> Lc {
    negs(bseq(r.lin@, 0, mdq())) + negs(constseq(lval(r.c), mdq())) + kpos(r.k_start as int, r.k_len as nat)
}

// ---------------------------------------------------------------------
// Basic lemmas
// ---------------------------------------------------------------------

/// `m | a` and `m | b` give `m | a + k b`.
pub proof fn lemma_mod0_comb(a: int, b: int, k: int, m: int)
    requires m > 0, a % m == 0, b % m == 0,
    ensures (a + k * b) % m == 0,
{
    lemma_fundamental_div_mod(a, m);
    lemma_fundamental_div_mod(b, m);
    let (x, y) = (a / m, b / m);
    assert(a + k * b == m * (x + k * y)) by (nonlinear_arith)
        requires a == m * x + 0, b == m * y + 0;
    lemma_mod_multiples_basic(x + k * y, m);
    lemma_mul_is_commutative(m, x + k * y);
}

/// One step of a congruence of sums: `x1 = c x2` and `y1 = c y2` (mod `m`)
/// give `x1 + k y1 = c (x2 + k y2)` (mod `m`).
pub proof fn lemma_cg_step(x1: int, x2: int, y1: int, y2: int, k: int, c: int, m: int)
    requires m > 0, (x1 - c * x2) % m == 0, (y1 - c * y2) % m == 0,
    ensures ((x1 + k * y1) - c * (x2 + k * y2)) % m == 0,
{
    lemma_mod0_comb(x1 - c * x2, y1 - c * y2, k, m);
    assert((x1 + k * y1) - c * (x2 + k * y2) == (x1 - c * x2) + k * (y1 - c * y2)) by (nonlinear_arith);
}

/// The same step with the weight on the right: `x + y k`.
pub proof fn lemma_cg_step2(x1: int, x2: int, y1: int, y2: int, k: int, c: int, m: int)
    requires m > 0, (x1 - c * x2) % m == 0, (y1 - c * y2) % m == 0,
    ensures ((x1 + y1 * k) - c * (x2 + y2 * k)) % m == 0,
{
    lemma_cg_step(x1, x2, y1, y2, k, c, m);
    assert(y1 * k == k * y1 && y2 * k == k * y2) by (nonlinear_arith);
}

/// `x mod m = x` modulo `m`.
pub proof fn lemma_mod_sub_self(x: int, m: int)
    requires m > 0,
    ensures (x % m - x) % m == 0, 0 <= x % m < m,
{
    lemma_fundamental_div_mod(x, m);
    lemma_mod_bound(x, m);
    let d = x / m;
    assert(x % m - x == (-d) * m) by (nonlinear_arith) requires x == m * d + x % m;
    lemma_mod_multiples_basic(-d, m);
}

/// `(c0 (x mod p)) mod m = c0 (x mod p)` modulo `m`.
proof fn lemma_cf_cong(g: int, e: nat, md: Md)
    requires md.1 > 0,
    ensures (cf(g, e, md) - md.0 * cf(g, e, md0())) % md.1 == 0,
{
    let x = md.0 * ((g * pow2(e)) % P());
    lemma_mod_sub_self(x, md.1);
    assert(md.0 * (1 * ((g * pow2(e)) % P())) == x);
}

/// `[g 2^e] = g 2^e` modulo `p`.
proof fn lemma_cf0_ideal(g: int, e: nat)
    ensures (cf(g, e, md0()) - 1 * ideal()(g, e)) % P() == 0,
{
    lemma_q_pos();
    lemma_mod_sub_self(g * pow2(e), P());
}

pub open spec fn cfb(md: Md) -> int {
    if md.1 == 0 { md.0 * (P() - 1) } else { md.1 - 1 }
}

pub proof fn lemma_cf_bound(g: int, e: nat, md: Md)
    requires md.0 >= 0, md.1 >= 0,
    ensures 0 <= cf(g, e, md) <= cfb(md),
{
    lemma_q_pos();
    let y = (g * pow2(e)) % P();
    lemma_mod_bound(g * pow2(e), P());
    if md.1 == 0 {
        assert(0 <= md.0 * y <= md.0 * (P() - 1)) by (nonlinear_arith) requires md.0 >= 0, 0 <= y < P();
    } else {
        lemma_mod_bound(md.0 * y, md.1);
    }
}

pub proof fn lemma_xv_bound(w: Seq<bool>, st: int, len: nat)
    ensures 0 <= xv(w, st, len) <= pow2(len) - 1,
    decreases len,
{
    if len > 0 {
        lemma_xv_bound(w, st, (len - 1) as nat);
        lemma_pow2_unfold(len);
        lemma_pow2_pos((len - 1) as nat);
    } else {
        lemma2_to64();
    }
}

/// `xv(st, a + b) = xv(st, a) + 2^a xv(st + a, b)`.
pub proof fn lemma_xv_split(w: Seq<bool>, st: int, a: nat, b: nat)
    ensures xv(w, st, a + b) == xv(w, st, a) + pow2(a) * xv(w, st + a, b),
    decreases b,
{
    if b > 0 {
        lemma_xv_split(w, st, a, (b - 1) as nat);
        lemma_pow2_adds(a, (b - 1) as nat);
        let (pa, pb) = (pow2(a) as int, pow2((b - 1) as nat) as int);
        let (x, y) = (xv(w, st + a, (b - 1) as nat), bit(w, st + a + b - 1));
        assert(((a + b - 1) as nat) == a + (b - 1) as nat);
        assert(pa * x + (pa * pb) * y == pa * (x + pb * y)) by (nonlinear_arith);
    }
}

pub proof fn lemma_lce_concat(a: Lc, b: Lc, w: Seq<bool>)
    ensures lce(a + b, w) == lce(a, w) + lce(b, w),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_lce_concat(a, b.drop_last(), w);
    } else {
        assert(a + b =~= a);
    }
}

pub proof fn lemma_lce_push(a: Lc, x: Ent, w: Seq<bool>)
    ensures lce(a.push(x), w) == lce(a, w) + x.1 * bit(w, x.0),
{
    assert(a.push(x).drop_last() =~= a);
}

pub proof fn lemma_pv_concat(a: Prods, b: Prods, w: Seq<bool>)
    ensures pv(a + b, w) == pv(a, w) + pv(b, w),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_pv_concat(a, b.drop_last(), w);
    } else {
        assert(a + b =~= a);
    }
}

/// `lce` of a negated form: `-lce` modulo `q`.
pub proof fn lemma_lce_negs(v: Lc, w: Seq<bool>)
    ensures (lce(negs(v), w) - (-1) * lce(v, w)) % Q() == 0,
    decreases v.len(),
{
    lemma_q_pos();
    if v.len() == 0 {
        assert(negs(v) =~= Seq::<Ent>::empty());
    } else {
        assert(negs(v).drop_last() =~= negs(v.drop_last()));
        lemma_lce_negs(v.drop_last(), w);
        let x = v.last().1;
        lemma_mod_sub_self(-x, Q());
        lemma_cg_step2(lce(negs(v.drop_last()), w), lce(v.drop_last(), w), (-x) % Q(), x, bit(w, v.last().0), -1, Q());
    }
}

// ---------------------------------------------------------------------
// Entries give the sums
// ---------------------------------------------------------------------

pub proof fn lemma_sseq(w: Seq<bool>, st: int, len: nat, g: int, e: nat, md: Md)
    ensures lce(sseq(st, len, g, e, md), w) == sint(w, st, len, g, e, cfm(md)),
    decreases len,
{
    if len > 0 {
        lemma_sseq(w, st, (len - 1) as nat, g, e, md);
        let pre = sseq(st, (len - 1) as nat, g, e, md);
        lemma_lce_push(pre, (st + len - 1, cf(g, (e + len - 1) as nat, md)), w);
    }
}

pub proof fn lemma_bseq(w: Seq<bool>, rs: Seq<Term>, e: nat, md: Md)
    ensures lce(bseq(rs, e, md), w) == bsum(w, rs, e, cfm(md)),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let t = rs.last();
        lemma_bseq(w, rs.drop_last(), e, md);
        lemma_sseq(w, t.0.start as int, t.0.len as nat, lval(t.1), e, md);
        lemma_lce_concat(bseq(rs.drop_last(), e, md), sseq(t.0.start as int, t.0.len as nat, lval(t.1), e, md), w);
    }
}

pub proof fn lemma_aseq(w: Seq<bool>, st: int, len: nat)
    ensures lce(aseq(st, len), w) == xv(w, st, len),
    decreases len,
{
    if len > 0 {
        assert(aseq(st, len).drop_last() =~= aseq(st, (len - 1) as nat));
        lemma_aseq(w, st, (len - 1) as nat);
    }
}

pub proof fn lemma_lprods(w: Seq<bool>, a: VAtom, rs: Seq<Term>, md: Md, n: nat)
    ensures pv(lprods(a, rs, md, n), w) == lsum(w, a, rs, cfm(md), n),
    decreases n,
{
    if n > 0 {
        let l = (n - 1) as nat;
        lemma_lprods(w, a, rs, md, l);
        assert(lprods(a, rs, md, n).drop_last() =~= lprods(a, rs, md, l));
        lemma_aseq(w, a.start + 8 * l, ll(a.len as nat, l));
        lemma_bseq(w, rs, 8 * l, md);
    }
}

pub proof fn lemma_pseq(w: Seq<bool>, ps: PTerms, md: Md)
    ensures pv(pseq(ps, md), w) == psum(w, ps, cfm(md)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let x = ps.last();
        lemma_pseq(w, ps.drop_last(), md);
        lemma_lprods(w, x.0, x.1, md, nl(x.0.len as nat));
        lemma_pv_concat(pseq(ps.drop_last(), md), lprods(x.0, x.1, md, nl(x.0.len as nat)), w);
    }
}

pub proof fn lemma_kpos(w: Seq<bool>, ks: int, kl: nat)
    ensures (lce(kpos(ks, kl), w) - P() * xv(w, ks, kl)) % Q() == 0,
    decreases kl,
{
    lemma_q_pos();
    if kl == 0 {
        assert(kpos(ks, kl) =~= Seq::<Ent>::empty());
    } else {
        let t = (kl - 1) as nat;
        assert(kpos(ks, kl).drop_last() =~= kpos(ks, t));
        lemma_kpos(w, ks, t);
        let x = pow2(t) * P();
        lemma_mod_sub_self(x, Q());
        assert(P() * pow2(t) == x) by (nonlinear_arith) requires x == pow2(t) * P();
        lemma_cg_step2(lce(kpos(ks, t), w), xv(w, ks, t), x % Q(), pow2(t) as int, bit(w, ks + kl - 1), P(), Q());
    }
}

pub proof fn lemma_jseq(w: Seq<bool>, js: int, jl: nat, mu: nat)
    ensures (lce(jseq(js, jl, mu), w) - pow2(mu) * xv(w, js, jl)) % Q() == 0,
    decreases jl,
{
    lemma_q_pos();
    if jl == 0 {
        assert(jseq(js, jl, mu) =~= Seq::<Ent>::empty());
    } else {
        let u = (jl - 1) as nat;
        assert(jseq(js, jl, mu).drop_last() =~= jseq(js, u, mu));
        lemma_jseq(w, js, u, mu);
        let x = pow2((mu + u) as nat) as int;
        lemma_pow2_adds(mu, u);
        lemma_mod_sub_self(x, Q());
        lemma_cg_step2(lce(jseq(js, u, mu), w), xv(w, js, u), x % Q(), pow2(u) as int, bit(w, js + jl - 1), pow2(mu) as int, Q());
    }
}

pub proof fn lemma_kseq(w: Seq<bool>, ks: int, kl: nat, md: Md)
    requires md.1 > 0,
    ensures
        lce(kseq(ks, kl, md), w) == ksum(w, ks, kl, md),
        (ksum(w, ks, kl, md) - (-(md.0 * P())) * xv(w, ks, kl)) % md.1 == 0,
        0 <= ksum(w, ks, kl, md) <= kl * (md.1 - 1),
    decreases kl,
{
    if kl > 0 {
        let t = (kl - 1) as nat;
        lemma_kseq(w, ks, t, md);
        let x = kk(t, md);
        let pre = kseq(ks, t, md);
        lemma_lce_push(pre, (ks + kl - 1, x), w);
        let y = -(md.0 * pow2(t) * P());
        lemma_mod_sub_self(y, md.1);
        assert(-(md.0 * P()) * pow2(t) == y) by (nonlinear_arith) requires y == -(md.0 * pow2(t) * P());
        let b = bit(w, ks + kl - 1);
        assert(0 <= x * b <= md.1 - 1) by (nonlinear_arith) requires 0 <= x < md.1, b == 0 || b == 1;
        assert(t * (md.1 - 1) + (md.1 - 1) == kl * (md.1 - 1)) by (nonlinear_arith) requires t + 1 == kl;
        lemma_cg_step2(ksum(w, ks, t, md), xv(w, ks, t), x, pow2(t) as int, bit(w, ks + kl - 1), -(md.0 * P()), md.1);
    } else {
        lemma_small_mod(0, md.1 as nat);
    }
}

// ---------------------------------------------------------------------
// Congruence of coefficient maps lifts to the sums
// ---------------------------------------------------------------------

pub open spec fn cong_cf(f1: Cf, f2: Cf, c: int, m: int) -> bool {
    forall|g: int, e: nat| (#[trigger] f1(g, e) - c * f2(g, e)) % m == 0
}

pub proof fn lemma_cg_sint(w: Seq<bool>, st: int, len: nat, g: int, e: nat, f1: Cf, f2: Cf, c: int, m: int)
    requires m > 0, cong_cf(f1, f2, c, m),
    ensures (sint(w, st, len, g, e, f1) - c * sint(w, st, len, g, e, f2)) % m == 0,
    decreases len,
{
    if len > 0 {
        let l = (len - 1) as nat;
        lemma_cg_sint(w, st, l, g, e, f1, f2, c, m);
        let ee = (e + len - 1) as nat;
        assert((f1(g, ee) - c * f2(g, ee)) % m == 0);
        lemma_cg_step(sint(w, st, l, g, e, f1), sint(w, st, l, g, e, f2), f1(g, ee), f2(g, ee), bit(w, st + len - 1), c, m);
    } else {
        lemma_small_mod(0, m as nat);
    }
}

pub proof fn lemma_cg_bsum(w: Seq<bool>, rs: Seq<Term>, e: nat, f1: Cf, f2: Cf, c: int, m: int)
    requires m > 0, cong_cf(f1, f2, c, m),
    ensures (bsum(w, rs, e, f1) - c * bsum(w, rs, e, f2)) % m == 0,
    decreases rs.len(),
{
    if rs.len() > 0 {
        let t = rs.last();
        lemma_cg_bsum(w, rs.drop_last(), e, f1, f2, c, m);
        lemma_cg_sint(w, t.0.start as int, t.0.len as nat, lval(t.1), e, f1, f2, c, m);
        lemma_cg_step(bsum(w, rs.drop_last(), e, f1), bsum(w, rs.drop_last(), e, f2),
            sint(w, t.0.start as int, t.0.len as nat, lval(t.1), e, f1), sint(w, t.0.start as int, t.0.len as nat, lval(t.1), e, f2), 1, c, m);
    } else {
        lemma_small_mod(0, m as nat);
    }
}

pub proof fn lemma_cg_lsum(w: Seq<bool>, a: VAtom, rs: Seq<Term>, f1: Cf, f2: Cf, c: int, m: int, n: nat)
    requires m > 0, cong_cf(f1, f2, c, m),
    ensures (lsum(w, a, rs, f1, n) - c * lsum(w, a, rs, f2, n)) % m == 0,
    decreases n,
{
    if n > 0 {
        let l = (n - 1) as nat;
        lemma_cg_lsum(w, a, rs, f1, f2, c, m, l);
        lemma_cg_bsum(w, rs, 8 * l, f1, f2, c, m);
        lemma_cg_step(lsum(w, a, rs, f1, l), lsum(w, a, rs, f2, l), bsum(w, rs, 8 * l, f1), bsum(w, rs, 8 * l, f2),
            xv(w, a.start + 8 * l, ll(a.len as nat, l)), c, m);
    } else {
        lemma_small_mod(0, m as nat);
    }
}

pub proof fn lemma_cg_psum(w: Seq<bool>, ps: PTerms, f1: Cf, f2: Cf, c: int, m: int)
    requires m > 0, cong_cf(f1, f2, c, m),
    ensures (psum(w, ps, f1) - c * psum(w, ps, f2)) % m == 0,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let x = ps.last();
        let n = nl(x.0.len as nat);
        lemma_cg_psum(w, ps.drop_last(), f1, f2, c, m);
        lemma_cg_lsum(w, x.0, x.1, f1, f2, c, m, n);
        lemma_cg_step(psum(w, ps.drop_last(), f1), psum(w, ps.drop_last(), f2), lsum(w, x.0, x.1, f1, n), lsum(w, x.0, x.1, f2, n), 1, c, m);
    } else {
        lemma_small_mod(0, m as nat);
    }
}

pub proof fn lemma_cg_tsum(w: Seq<bool>, r: VRel, f1: Cf, f2: Cf, c: int, m: int)
    requires m > 0, cong_cf(f1, f2, c, m),
    ensures (tsum(w, r, f1) - c * tsum(w, r, f2)) % m == 0,
{
    let ps = pview(r.prods@);
    lemma_cg_psum(w, ps, f1, f2, c, m);
    lemma_cg_bsum(w, r.lin@, 0, f1, f2, c, m);
    let g = lval(r.c);
    assert((f1(g, 0) - c * f2(g, 0)) % m == 0);
    lemma_cg_step(psum(w, ps, f1), psum(w, ps, f2), bsum(w, r.lin@, 0, f1), bsum(w, r.lin@, 0, f2), 1, c, m);
    lemma_cg_step(psum(w, ps, f1) + 1 * bsum(w, r.lin@, 0, f1), psum(w, ps, f2) + 1 * bsum(w, r.lin@, 0, f2), f1(g, 0), f2(g, 0), 1, c, m);
}

/// `T(md) = c0 S (mod m)`.
pub proof fn lemma_tsum_mode(w: Seq<bool>, r: VRel, md: Md)
    requires md.1 > 0,
    ensures (tsum(w, r, cfm(md)) - md.0 * sval(w, r)) % md.1 == 0,
{
    assert forall|g: int, e: nat| (#[trigger] cfm(md)(g, e) - md.0 * cfm(md0())(g, e)) % md.1 == 0 by {
        lemma_cf_cong(g, e, md);
    }
    lemma_cg_tsum(w, r, cfm(md), cfm(md0()), md.0, md.1);
}

// ---------------------------------------------------------------------
// The ideal map gives R exactly
// ---------------------------------------------------------------------

proof fn lemma_id_sint(w: Seq<bool>, st: int, len: nat, g: int, e: nat)
    ensures sint(w, st, len, g, e, ideal()) == g * pow2(e) * xv(w, st, len),
    decreases len,
{
    if len > 0 {
        let l = (len - 1) as nat;
        lemma_id_sint(w, st, l, g, e);
        lemma_pow2_adds(e, l);
        assert(((e + len - 1) as nat) == e + l);
        let (pe, pl, x, b) = (pow2(e) as int, pow2(l) as int, xv(w, st, l), bit(w, st + len - 1));
        assert(g * pe * x + g * (pe * pl) * b == g * pe * (x + pl * b)) by (nonlinear_arith);
    }
}

proof fn lemma_id_bsum(w: Seq<bool>, rs: Seq<Term>, e: nat)
    ensures bsum(w, rs, e, ideal()) == pow2(e) * rlin(w, rs),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let t = rs.last();
        lemma_id_bsum(w, rs.drop_last(), e);
        lemma_id_sint(w, t.0.start as int, t.0.len as nat, lval(t.1), e);
        let (pe, a, g, x) = (pow2(e) as int, rlin(w, rs.drop_last()), lval(t.1), xv(w, t.0.start as int, t.0.len as nat));
        assert(pe * a + g * pe * x == pe * (a + g * x)) by (nonlinear_arith);
    }
}

proof fn lemma_id_lsum(w: Seq<bool>, a: VAtom, rs: Seq<Term>, n: nat)
    requires n <= nl(a.len as nat),
    ensures lsum(w, a, rs, ideal(), n) == xv(w, a.start as int, if 8 * n <= a.len { 8 * n } else { a.len as nat }) * rlin(w, rs),
    decreases n,
{
    if n > 0 {
        let l = (n - 1) as nat;
        lemma_id_lsum(w, a, rs, l);
        lemma_id_bsum(w, rs, 8 * l);
        let len = a.len as nat;
        assert(8 * l < len);
        lemma_xv_split(w, a.start as int, 8 * l, ll(len, l));
        assert(8 * l + ll(len, l) == (if 8 * n <= len { 8 * n } else { len }));
        let (x0, x1, p8, rl) = (xv(w, a.start as int, 8 * l), xv(w, a.start + 8 * l, ll(len, l)), pow2(8 * l) as int, rlin(w, rs));
        assert(x0 * rl + x1 * (p8 * rl) == (x0 + p8 * x1) * rl) by (nonlinear_arith);
    } else {
        assert(xv(w, a.start as int, 0) == 0);
    }
}

proof fn lemma_id_psum(w: Seq<bool>, ps: PTerms)
    ensures psum(w, ps, ideal()) == rquad(w, ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let x = ps.last();
        lemma_id_psum(w, ps.drop_last());
        lemma_id_lsum(w, x.0, x.1, nl(x.0.len as nat));
    }
}

/// DESIGN 2.2: `S = R (mod p)`.
pub proof fn lemma_s_cong_r(w: Seq<bool>, r: VRel)
    ensures (sval(w, r) - rval(w, r)) % P() == 0,
{
    lemma_q_pos();
    assert forall|g: int, e: nat| (#[trigger] cfm(md0())(g, e) - 1 * ideal()(g, e)) % P() == 0 by {
        lemma_cf0_ideal(g, e);
    }
    lemma_cg_tsum(w, r, cfm(md0()), ideal(), 1, P());
    lemma_id_psum(w, pview(r.prods@));
    lemma_id_bsum(w, r.lin@, 0);
    lemma2_to64();
}

// ---------------------------------------------------------------------
// Bounds
// ---------------------------------------------------------------------

pub open spec fn cf_le(f: Cf, b: int) -> bool {
    forall|g: int, e: nat| 0 <= #[trigger] f(g, e) <= b
}

proof fn lemma_bd_sint(w: Seq<bool>, st: int, len: nat, g: int, e: nat, f: Cf, b: int)
    requires cf_le(f, b),
    ensures 0 <= sint(w, st, len, g, e, f) <= len * b,
    decreases len,
{
    if len > 0 {
        lemma_bd_sint(w, st, (len - 1) as nat, g, e, f, b);
        let x = f(g, (e + len - 1) as nat);
        let bt = bit(w, st + len - 1);
        assert(0 <= x <= b);
        assert(0 <= x * bt <= b) by (nonlinear_arith) requires 0 <= x <= b, bt == 0 || bt == 1;
        assert((len - 1) * b + b == len * b) by (nonlinear_arith);
    }
}

proof fn lemma_bd_bsum(w: Seq<bool>, rs: Seq<Term>, e: nat, f: Cf, b: int)
    requires cf_le(f, b),
    ensures 0 <= bsum(w, rs, e, f) <= nb(rs) * b,
    decreases rs.len(),
{
    if rs.len() > 0 {
        let t = rs.last();
        lemma_bd_bsum(w, rs.drop_last(), e, f, b);
        lemma_bd_sint(w, t.0.start as int, t.0.len as nat, lval(t.1), e, f, b);
        assert(nb(rs.drop_last()) * b + t.0.len * b == nb(rs) * b) by (nonlinear_arith)
            requires nb(rs) == nb(rs.drop_last()) + t.0.len;
    }
}

proof fn lemma_bd_lsum(w: Seq<bool>, a: VAtom, rs: Seq<Term>, f: Cf, b: int, n: nat)
    requires cf_le(f, b),
    ensures 0 <= lsum(w, a, rs, f, n) <= lcount(a.len as nat, n) * (nb(rs) * b),
    decreases n,
{
    if n > 0 {
        let l = (n - 1) as nat;
        lemma_bd_lsum(w, a, rs, f, b, l);
        lemma_bd_bsum(w, rs, 8 * l, f, b);
        lemma_xv_bound(w, a.start + 8 * l, ll(a.len as nat, l));
        let (x, y, xm, ym, c) = (xv(w, a.start + 8 * l, ll(a.len as nat, l)), bsum(w, rs, 8 * l, f),
            pow2(ll(a.len as nat, l)) - 1, nb(rs) * b, lcount(a.len as nat, l));
        assert(0 <= x * y <= xm * ym) by (nonlinear_arith) requires 0 <= x <= xm, 0 <= y <= ym;
        assert(c * ym + xm * ym == (c + xm) * ym) by (nonlinear_arith);
    }
}

proof fn lemma_bd_psum(w: Seq<bool>, ps: PTerms, f: Cf, b: int)
    requires cf_le(f, b),
    ensures 0 <= psum(w, ps, f) <= pcount(ps) * b,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let x = ps.last();
        let n = nl(x.0.len as nat);
        lemma_bd_psum(w, ps.drop_last(), f, b);
        lemma_bd_lsum(w, x.0, x.1, f, b, n);
        let (c, d) = (lcount(x.0.len as nat, n), nb(x.1));
        assert(c * (d * b) == (c * d) * b) by (nonlinear_arith);
        assert(pcount(ps.drop_last()) * b + (c * d) * b == pcount(ps) * b) by (nonlinear_arith)
            requires pcount(ps) == pcount(ps.drop_last()) + c * d;
    }
}

/// `0 <= T(md) <= tcount * cfb(md)`. For `md0` this is `0 <= S <= S_max`.
pub proof fn lemma_tsum_bound(w: Seq<bool>, r: VRel, md: Md)
    requires md.0 >= 0, md.1 >= 0,
    ensures 0 <= tsum(w, r, cfm(md)) <= tcount(r) * cfb(md),
{
    assert forall|g: int, e: nat| 0 <= #[trigger] cfm(md)(g, e) <= cfb(md) by {
        lemma_cf_bound(g, e, md);
    }
    let b = cfb(md);
    lemma_bd_psum(w, pview(r.prods@), cfm(md), b);
    lemma_bd_bsum(w, r.lin@, 0, cfm(md), b);
    lemma_cf_bound(lval(r.c), 0, md);
    let (pc, n) = (pcount(pview(r.prods@)), nb(r.lin@));
    assert(pc * b + n * b + b == (pc + n + 1) * b) by (nonlinear_arith);
}

// ---------------------------------------------------------------------
// The mod-q constraint
// ---------------------------------------------------------------------

/// The constant entry has the value `cf(c, 0, md)` (at `w_0 = 1`).
pub proof fn lemma_constseq(w: Seq<bool>, c: int, md: Md)
    requires w.len() > 0, w[0], 0 <= c < P(), md.1 >= 0,
    ensures lce(constseq(c, md), w) == cf(c, 0, md),
{
    lemma_q_pos();
    let x = cf(c, 0, md);
    lemma_lce_push(Seq::<Ent>::empty(), (0int, x), w);
    assert(seq![(0int, x)] =~= Seq::<Ent>::empty().push((0int, x)));
    assert(x * 1 == x);
    if !md.2 && c % P() == 0 {
        lemma2_to64();
        lemma_small_mod(c as nat, P() as nat);
        assert(c == 0);
        assert(c * pow2(0) == 0);
        lemma_small_mod(0, P() as nat);
        assert(md.0 * 0 == 0);
        if md.1 != 0 {
            lemma_small_mod(0, md.1 as nat);
        }
    }
}

/// DESIGN 2.3: the mod-q constraint has the value `E = S - k p` modulo `q`.
pub proof fn theorem_rel_value(w: Seq<bool>, r: VRel)
    requires w.len() > 0, w[0], lval(r.c) < P(),
    ensures (cval(rel_prods(r), rel_c(r), w) - (sval(w, r) - P() * kval(w, r))) % Q() == 0,
{
    lemma_q_pos();
    let ps = pseq(pview(r.prods@), mdq());
    lemma_pseq(w, pview(r.prods@), mdq());
    if ps.len() == 0 {
        let e = seq![(Seq::<Ent>::empty(), Seq::<Ent>::empty())];
        assert(e.drop_last() =~= Seq::<(Lc, Lc)>::empty());
        assert(pv(e, w) == 0);
        assert(pv(ps, w) == 0);
    }
    assert(pv(rel_prods(r), w) == psum(w, pview(r.prods@), cfm(mdq())));
    let (l1, l2, l3) = (bseq(r.lin@, 0, mdq()), constseq(lval(r.c), mdq()), kpos(r.k_start as int, r.k_len as nat));
    lemma_lce_concat(negs(l1) + negs(l2), l3, w);
    lemma_lce_concat(negs(l1), negs(l2), w);
    lemma_lce_negs(l1, w);
    lemma_lce_negs(l2, w);
    lemma_kpos(w, r.k_start as int, r.k_len as nat);
    lemma_bseq(w, r.lin@, 0, mdq());
    lemma_constseq(w, lval(r.c), mdq());
    lemma_tsum_mode(w, r, mdq());
    // cval = psum - (n1 + n2 + k3) with n1 = -lin, n2 = -c, k3 = k p (mod q).
    let (n1, n2, k3) = (lce(negs(l1), w), lce(negs(l2), w), lce(l3, w));
    let (a1, a2) = (lce(l1, w), lce(l2, w));
    let t = tsum(w, r, cfm(mdq()));
    assert(t == psum(w, pview(r.prods@), cfm(mdq())) + a1 + a2);
    lemma_mod0_comb(n1 - (-1) * a1, n2 - (-1) * a2, 1, Q());
    lemma_mod0_comb((n1 - (-1) * a1) + 1 * (n2 - (-1) * a2), k3 - P() * kval(w, r), 1, Q());
    lemma_mod0_comb(t - 1 * sval(w, r), (n1 - (-1) * a1) + 1 * (n2 - (-1) * a2) + 1 * (k3 - P() * kval(w, r)), -1, Q());
}

// ---------------------------------------------------------------------
// Step lemmas for the exec loops (the exec code hides the recursive specs)
// ---------------------------------------------------------------------

pub open spec fn opt_neg(neg: bool, v: Lc) -> Lc {
    if neg { negs(v) } else { v }
}

/// One more bit of a stream that the exec code pushes.
pub proof fn lemma_stream_push(b0: Lc, neg: bool, st: int, i: nat, g: int, e: nat, md: Md, yv: int)
    requires
        !(md.2 && cf(g, e + i, md) == 0),
        yv == (if neg { (-cf(g, e + i, md)) % Q() } else { cf(g, e + i, md) }),
    ensures (b0 + opt_neg(neg, sseq(st, i, g, e, md))).push((st + i, yv)) == b0 + opt_neg(neg, sseq(st, i + 1, g, e, md)),
{
    let pre = sseq(st, i, g, e, md);
    let t = (st + i, cf(g, e + i, md));
    assert(((e + (i + 1) - 1) as nat) == e + i);
    assert(((i + 1 - 1) as nat) == i);
    assert(sseq(st, i + 1, g, e, md) == pre.push(t));
    assert(negs(pre.push(t)) =~= negs(pre).push((t.0, (-t.1) % Q())));
    assert((b0 + opt_neg(neg, pre)).push((st + i, yv)) =~= b0 + opt_neg(neg, pre.push(t)));
}

/// One more bit of a stream with a dropped zero entry.
pub proof fn lemma_stream_skip(st: int, i: nat, g: int, e: nat, md: Md)
    requires md.2, cf(g, e + i, md) == 0,
    ensures sseq(st, i + 1, g, e, md) == sseq(st, i, g, e, md),
{
    assert(((e + (i + 1) - 1) as nat) == e + i);
    assert(((i + 1 - 1) as nat) == i);
}

pub proof fn lemma_sseq_zero(b0: Lc, neg: bool, st: int, g: int, e: nat, md: Md)
    ensures b0 + opt_neg(neg, sseq(st, 0, g, e, md)) == b0,
{
    assert(negs(Seq::<Ent>::empty()) =~= Seq::<Ent>::empty());
    assert(b0 + Seq::<Ent>::empty() =~= b0);
}

pub proof fn lemma_bseq_take(rs: Seq<Term>, r: int, e: nat, md: Md)
    requires 0 <= r < rs.len(),
    ensures
        bseq(rs.take(r + 1), e, md) == bseq(rs.take(r), e, md) + sseq(rs[r].0.start as int, rs[r].0.len as nat, lval(rs[r].1), e, md),
{
    assert(rs.take(r + 1).drop_last() =~= rs.take(r));
}

pub proof fn lemma_bseq_nil(rs: Seq<Term>, e: nat, md: Md)
    ensures bseq(rs.take(0), e, md) == Seq::<Ent>::empty(), rs.take(rs.len() as int) == rs,
{
    assert(rs.take(0) =~= Seq::<Term>::empty());
    assert(rs.take(rs.len() as int) =~= rs);
}

pub proof fn lemma_lprods_next(pre: Prods, a: VAtom, rs: Seq<Term>, md: Md, l: nat)
    ensures
        (pre + lprods(a, rs, md, l)).push((aseq(a.start + 8 * l, ll(a.len as nat, l)), bseq(rs, 8 * l, md)))
            == pre + lprods(a, rs, md, l + 1),
        pre + lprods(a, rs, md, 0) == pre,
{
    assert(((l + 1 - 1) as nat) == l);
    assert((pre + lprods(a, rs, md, l)).push((aseq(a.start + 8 * l, ll(a.len as nat, l)), bseq(rs, 8 * l, md)))
        =~= pre + lprods(a, rs, md, l + 1));
    assert(pre + lprods(a, rs, md, 0) =~= pre);
}

pub proof fn lemma_pseq_take(ps: PTerms, i: int, md: Md)
    requires 0 <= i < ps.len(),
    ensures pseq(ps.take(i + 1), md) == pseq(ps.take(i), md) + lprods(ps[i].0, ps[i].1, md, nl(ps[i].0.len as nat)),
{
    assert(ps.take(i + 1).drop_last() =~= ps.take(i));
}

pub proof fn lemma_pseq_nil(ps: PTerms, md: Md)
    ensures pseq(ps.take(0), md) == Seq::<(Lc, Lc)>::empty(), ps.take(ps.len() as int) == ps,
{
    assert(ps.take(0) =~= Seq::<(VAtom, Seq<Term>)>::empty());
    assert(ps.take(ps.len() as int) =~= ps);
}

pub proof fn lemma_kpos_next(ks: int, u: nat, yv: int)
    requires yv == (pow2(u) * P()) % Q(),
    ensures kpos(ks, u + 1) == kpos(ks, u).push((ks + u, yv)), kpos(ks, 0) == Seq::<Ent>::empty(),
{
    assert(kpos(ks, u + 1) =~= kpos(ks, u).push((ks + u, yv)));
    assert(kpos(ks, 0) =~= Seq::<Ent>::empty());
}

pub proof fn lemma_jseq_next(js: int, u: nat, mu: nat, yv: int)
    requires yv == (pow2(mu + u) as int) % Q(),
    ensures jseq(js, u + 1, mu) == jseq(js, u, mu).push((js + u, yv)), jseq(js, 0, mu) == Seq::<Ent>::empty(),
{
    assert(jseq(js, u + 1, mu) =~= jseq(js, u, mu).push((js + u, yv)));
    assert(jseq(js, 0, mu) =~= Seq::<Ent>::empty());
}

pub proof fn lemma_kseq_next(b0: Lc, ks: int, u: nat, md: Md, yv: int)
    ensures
        kk(u, md) != 0 && yv == (-kk(u, md)) % Q() ==> (b0 + negs(kseq(ks, u, md))).push((ks + u, yv)) == b0 + negs(
            kseq(ks, u + 1, md),
        ),
        kk(u, md) == 0 ==> kseq(ks, u + 1, md) == kseq(ks, u, md),
        b0 + negs(kseq(ks, 0, md)) == b0,
{
    assert(((u + 1 - 1) as nat) == u);
    let pre = kseq(ks, u, md);
    let t = (ks + u, kk(u, md));
    assert(negs(pre.push(t)) =~= negs(pre).push((t.0, (-t.1) % Q())));
    assert((b0 + negs(pre)).push((ks + u, yv)) =~= b0 + negs(pre).push((ks + u, yv)));
    assert(negs(Seq::<Ent>::empty()) =~= Seq::<Ent>::empty());
    assert(b0 + Seq::<Ent>::empty() =~= b0);
}

pub proof fn lemma_negs_concat(a: Lc, b: Lc)
    ensures negs(a + b) == negs(a) + negs(b),
{
    assert(negs(a + b) =~= negs(a) + negs(b));
}

} // verus!
