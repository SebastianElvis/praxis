//! The exec encoder of an `F_p` relation as BQS constraints (DESIGN 2.2 - 2.4).
//!
//! - `rel_cons`: the mod-q constraint of one relation. Its output equals
//!   `rel_prods` and `rel_c` (`encode_spec.rs`), so `theorem_rel_value`
//!   gives its value `E = S - k p (mod q)`.
//! - `group_cons`: the mod-M constraint of a group. Its output equals
//!   `group_prods` and `group_c` (`encode_thm.rs`), so
//!   `theorem_group_value` gives its value `G - j M (mod q)`.
//! - `rel_tcount`, `rel_check`: `S_max = tcount (p - 1)` and the bounds of
//!   DESIGN 2.3.
//!
//! The encoder streams the representatives `[g 2^(e+s)]` bit by bit: it
//! doubles `v` modulo `p` and keeps `x = c0 v mod m` next to it.
use super::bounds::*;
use super::encode_spec::*;
use super::encode_thm::*;
use super::exact::*;
use crate::field::fr::{self, Fr};
use crate::field::limbs::*;
use crate::math::modq::*;
use crate::qap::{VConstraint, VProduct};
#[cfg(verus_keep_ghost)]
use crate::qap::{lc_wf, vc_wf};
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// An atom: the bits `start .. start + len` of the assignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VAtom {
    pub start: u32,
    pub len: u32,
}

/// A term `g X` with the coefficient `g` as little-endian limbs.
pub type Term = (VAtom, [u64; 4]);

/// One `F_p` relation `sum X_L (sum g X_R) + sum g X_a + c = 0 (mod p)`
/// and the bits of its carry `k`.
pub struct VRel {
    pub prods: Vec<(VAtom, Vec<Term>)>,
    pub lin: Vec<Term>,
    pub c: [u64; 4],
    pub k_start: u32,
    pub k_len: u32,
}

#[verifier::opaque]
pub open spec fn lcv(v: Seq<(u32, Fr)>) -> Lc {
    v.map_values(|t: (u32, Fr)| (t.0 as int, t.1.v()))
}

pub open spec fn psv(ps: Seq<VProduct>) -> Prods {
    ps.map_values(|p: VProduct| (lcv(p.a@), lcv(p.b@)))
}

pub open spec fn ps_wf(ps: Seq<VProduct>) -> bool {
    forall|f: int| 0 <= f < ps.len() ==> lc_wf((#[trigger] ps[f]).a@) && lc_wf(ps[f].b@)
}

#[verifier::opaque]
pub open spec fn pw_ok(pw: Seq<Fr>) -> bool {
    pw.len() == 8 && forall|i: int| 0 <= i < 8 ==> (#[trigger] pw[i]).wf() && pw[i].v() == pow2(i as nat)
}

pub const MAXU: u64 = 0xffff_ffff;

/// `p` as limbs.
pub const PL4: [u64; 4] = [4332616871279656263, 10917124144477883021, 13281191951274694749, 3486998266802970665];

/// `q` as limbs.
pub const QL4: [u64; 4] = [4891460686036598785, 2896914383306846353, 13281191951274694749, 3486998266802970665];

/// `p - q` as limbs.
pub const PMQL4: [u64; 4] = [17887900258952609094, 8020209761171036667, 0, 0];

/// `p - 1` as a triple of `u128` (see `bounds.rs`).
pub const PM1: T3 = (201385395114098847380338600778089168198, 64323764613183177041862057485226039389, 0);

pub proof fn lemma_consts()
    ensures
        lval(PL4) == P(), lval(QL4) == Q(), lval(PMQL4) == P() - Q(), v3(PM1) == P() - 1,
        P() < 0x4000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int,
        Q() < P(), P() < 2 * Q(), P() - Q() < Q(),
        pow2(64) == B64(),
{
    assert(lval(PL4) == P()) by (compute_only);
    assert(lval(QL4) == Q()) by (compute_only);
    assert(lval(PMQL4) == P() - Q()) by (compute_only);
    assert(v3(PM1) == P() - 1) by (compute_only);
    lemma2_to64();
    lemma2_to64_rest();
}

// ---------------------------------------------------------------------
// Limb helpers
// ---------------------------------------------------------------------

/// One limb of a subtraction with borrow: `d - 2^64 br' = a - b - br`.
pub fn sbb1(a: u64, b: u64, br: u64) -> (r: (u64, u64))
    requires br <= 1,
    ensures r.1 <= 1, r.0 as int - B64() * r.1 == a as int - b as int - br as int,
{
    let t: u128 = (a as u128) + 0x1_0000_0000_0000_0000u128 - (b as u128) - (br as u128);
    let d = (t % 0x1_0000_0000_0000_0000u128) as u64;
    let nb: u64 = if t < 0x1_0000_0000_0000_0000u128 { 1 } else { 0 };
    (d, nb)
}

/// `a - b = d - 2^256 br`.
pub fn sub_b(a: &[u64; 4], b: &[u64; 4]) -> (r: ([u64; 4], u64))
    ensures r.1 <= 1, lval(r.0) - B256() * r.1 == lval(*a) - lval(*b),
{
    let (d0, br) = sbb1(a[0], b[0], 0);
    let (d1, br) = sbb1(a[1], b[1], br);
    let (d2, br) = sbb1(a[2], b[2], br);
    let (d3, br) = sbb1(a[3], b[3], br);
    let d = [d0, d1, d2, d3];
    assert(lval(d) - B256() * br == lval(*a) - lval(*b));
    (d, br)
}

/// `a < b`.
pub fn lt4(a: &[u64; 4], b: &[u64; 4]) -> (r: bool)
    ensures r == (lval(*a) < lval(*b)),
{
    let (d, br) = sub_b(a, b);
    proof {
        lemma_lval_bound(d);
    }
    br == 1
}

/// `a == 0`.
pub fn is_zero4(a: &[u64; 4]) -> (r: bool)
    ensures r == (lval(*a) == 0),
{
    a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0
}

/// The element of `F_q` with the value `x < q`.
pub fn from_canonical(x: &[u64; 4]) -> (r: Fr)
    requires lval(*x) < Q(),
    ensures r.wf(), r.v() == lval(*x),
{
    proof {
        fr::lemma_constants();
        lemma_q_pos();
        lemma_mv_from(lval(*x), B64() * B64() * B64() * B64(), fr::rinv(), Q());
        lemma_small_mod(lval(*x) as nat, Q() as nat);
    }
    Fr { l: mont_mul(x, &fr::R2, &fr::MOD, fr::INV, Ghost(fr::rinv())) }
}

/// `2^k` for `k < 64`.
pub fn pow2_u64(k: u32) -> (r: u64)
    requires k < 64,
    ensures r == pow2(k as nat),
{
    let mut r: u64 = 1;
    let mut i: u32 = 0;
    proof {
        lemma2_to64();
    }
    while i < k
        invariant i <= k < 64, r == pow2(i as nat),
        decreases k - i,
    {
        proof {
            lemma_pow2_unfold((i + 1) as nat);
            lemma_pow2_strictly_increases((i + 1) as nat, 64);
            lemma2_to64_rest();
        }
        r = 2 * r;
        i = i + 1;
    }
    r
}

/// `2^k` as limbs, `k < 256`.
pub fn p2l(k: u32) -> (r: [u64; 4])
    requires k < 256,
    ensures lval(r) == pow2(k as nat),
{
    let j = k / 64;
    let rb = k % 64;
    let x = pow2_u64(rb);
    proof {
        lemma_pow2_64j(j as int, rb as nat);
        assert(k as nat == (64 * j + rb) as nat);
        assert(pow2(k as nat) == pw64(j as int) * x);
    }
    let r = [if j == 0 { x } else { 0 }, if j == 1 { x } else { 0 }, if j == 2 { x } else { 0 }, if j == 3 { x } else { 0 }];
    proof {
        assert(j <= 3);
        assert(r[0] == (if j == 0 { x } else { 0 }));
        assert(r[1] == (if j == 1 { x } else { 0 }));
        assert(r[2] == (if j == 2 { x } else { 0 }));
        assert(r[3] == (if j == 3 { x } else { 0 }));
        if j == 0 {
            assert(lval(r) == x);
        } else if j == 1 {
            assert(lval(r) == B64() * x);
        } else if j == 2 {
            assert(lval(r) == r[0] as int + B64() * (r[1] as int + B64() * (r[2] as int + B64() * r[3] as int)));
            assert(lval(r) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000int * x);
        } else {
            assert(lval(r) == r[0] as int + B64() * (r[1] as int + B64() * (r[2] as int + B64() * r[3] as int)));
            assert(lval(r) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int * x);
        }
    }
    r
}

/// `2^(64 i)` for `0 <= i <= 3`.
pub open spec fn pw64(i: int) -> int {
    if i <= 0 { 1 } else if i == 1 { B64() } else if i == 2 { 0x1_0000_0000_0000_0000_0000_0000_0000_0000int } else { 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int }
}

/// `2^(64 j + rb) = 2^(64 j) 2^rb` with `2^(64 j)` as a numeral.
pub proof fn lemma_pow2_64j(j: int, rb: nat)
    requires 0 <= j <= 3,
    ensures pow2((64 * j + rb) as nat) == pw64(j) * pow2(rb), pow2(64) == B64(),
{
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 64);
    lemma_pow2_adds(128, 64);
    lemma_pow2_adds((64 * j) as nat, rb);
    if j == 0 {
        assert(pow2(0) == 1);
    } else if j == 1 {
        assert(pow2(64) == B64());
    } else if j == 2 {
        assert(pow2(128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000int);
    } else {
        assert(pow2(192) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int);
    }
}

pub proof fn lemma_mask(lo: int, mid: int, hi: int, bj: int, pr: int)
    requires 0 <= lo < bj, 0 <= mid, 0 <= hi, pr > 0, B64() % pr == 0,
    ensures (lo + bj * (mid + B64() * hi)) % (bj * pr) == lo + bj * (mid % pr),
{
    let x = lo + bj * (mid + B64() * hi);
    let h = mid + B64() * hi;
    assert(0 <= x) by (nonlinear_arith) requires 0 <= lo, bj > 0, h >= 0, x == lo + bj * h;
    lemma_mod_breakdown(x, bj, pr);
    assert(x == h * bj + lo) by (nonlinear_arith) requires x == lo + bj * h;
    lemma_fundamental_div_mod_converse(x, bj, h, lo);
    lemma_fundamental_div_mod(B64(), pr);
    let d = B64() / pr;
    assert(h == pr * (d * hi) + mid) by (nonlinear_arith) requires h == mid + B64() * hi, B64() == pr * d + 0;
    lemma_mod_multiples_vanish(d * hi, mid, pr);
}

/// `x mod 2^k` for `1 <= k <= 255`.
pub fn mod_pow2(x: &[u64; 4], k: u32) -> (r: [u64; 4])
    requires 1 <= k <= 255,
    ensures lval(r) == lval(*x) % (pow2(k as nat) as int),
{
    let j = k / 64;
    let rb = k % 64;
    let pr = pow2_u64(rb);
    proof {
        lemma2_to64_rest();
        lemma_pow2_pos(rb as nat);
        lemma_pow2_adds(rb as nat, (64 - rb) as nat);
        assert((rb + (64 - rb)) as nat == 64);
        lemma_pow2_pos((64 - rb) as nat);
        lemma_mod_multiples_basic(pow2((64 - rb) as nat) as int, pr as int);
        lemma_mul_is_commutative(pow2((64 - rb) as nat) as int, pr as int);
        lemma_pow2_64j(j as int, rb as nat);
        assert(k as nat == (64 * j + rb) as nat);
        assert(pow2(k as nat) == pw64(j as int) * pr);
    }
    if j == 0 {
        let r = [x[0] % pr, 0, 0, 0];
        proof {
            lemma_mask(0, x[0] as int, x[1] as int + B64() * (x[2] as int + B64() * x[3] as int), 1, pr as int);
            assert(1 * (pr as int) == pr as int);
        }
        r
    } else if j == 1 {
        let r = [x[0], x[1] % pr, 0, 0];
        proof {
            lemma_mask(x[0] as int, x[1] as int, x[2] as int + B64() * x[3] as int, B64(), pr as int);
        }
        r
    } else if j == 2 {
        let r = [x[0], x[1], x[2] % pr, 0];
        proof {
            lemma_mask(x[0] as int + B64() * x[1] as int, x[2] as int, x[3] as int, 0x1_0000_0000_0000_0000_0000_0000_0000_0000int, pr as int);
            assert(lval(*x) == x[0] as int + B64() * x[1] as int + 0x1_0000_0000_0000_0000_0000_0000_0000_0000int * (x[2] as int + B64() * x[3] as int));
            assert(lval(r) == x[0] as int + B64() * x[1] as int + 0x1_0000_0000_0000_0000_0000_0000_0000_0000int * (x[2] as int % (pr as int)));
        }
        r
    } else {
        let r = [x[0], x[1], x[2], x[3] % pr];
        proof {
            lemma_mask(x[0] as int + B64() * (x[1] as int + B64() * x[2] as int), x[3] as int, 0, 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int, pr as int);
            assert(lval(*x) == x[0] as int + B64() * (x[1] as int + B64() * x[2] as int) + 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int * (x[3] as int + B64() * 0));
            assert(lval(r) == x[0] as int + B64() * (x[1] as int + B64() * x[2] as int) + 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int * (x[3] as int % (pr as int)));
        }
        r
    }
}

pub proof fn lemma_pow2_253()
    ensures pow2(253) == 0x2000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int,
{
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 64);
    lemma_pow2_adds(128, 64);
    lemma_pow2_adds(192, 61);
}

/// `0 <= x < 2m` gives `x mod m`.
pub proof fn lemma_mod_2m(x: int, m: int)
    requires 0 <= x < 2 * m, m > 0,
    ensures x % m == (if x < m { x } else { x - m }),
{
    if x < m {
        lemma_small_mod(x as nat, m as nat);
    } else {
        lemma_mod_add_multiples_vanish(x - m, m);
        lemma_small_mod((x - m) as nat, m as nat);
    }
}

/// `2 [g 2^e]_m = [g 2^(e+1)]_m`.
pub proof fn lemma_dbl_pow(g: int, e: nat, m: int)
    requires m > 0,
    ensures (2 * ((g * pow2(e)) % m)) % m == (g * pow2(e + 1)) % m,
{
    lemma_mul_mod_noop_right(2, g * pow2(e), m);
    lemma_pow2_unfold(e + 1);
    assert(2 * (g * pow2(e)) == g * pow2(e + 1)) by (nonlinear_arith) requires pow2(e + 1) == 2 * pow2(e);
}

// ---------------------------------------------------------------------
// Streams of coefficients
// ---------------------------------------------------------------------

/// The state `(v, x)` of a mod-q stream at exponent `e`.
#[verifier::opaque]
pub open spec fn rst_ok(v: [u64; 4], x: Fr, g: int, e: nat) -> bool {
    lval(v) < P() && lval(v) == (g * pow2(e)) % P() && x.wf() && x.v() == lval(v) % Q()
}

/// The state `(v, x)` of a mod-M stream at exponent `e`: `x = c0 v mod M`.
#[verifier::opaque]
pub open spec fn gst_ok(v: [u64; 4], x: [u64; 4], g: int, e: nat, c0: int, m: int) -> bool {
    lval(v) < P() && lval(v) == (g * pow2(e)) % P() && lval(x) == (c0 * lval(v)) % m
}

#[verifier::opaque]
pub open spec fn pmq_ok(pmq: Fr) -> bool {
    pmq.wf() && pmq.v() == P() % Q()
}

/// The modulus `M = 2^mu` and `pm = c0 p mod M`.
pub open spec fn gm_ok(m: [u64; 4], pm: [u64; 4], c0: int) -> bool {
    &&& 0 < lval(m) <= 0x2000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int
    &&& lval(pm) == (c0 * P()) % lval(m)
}

/// Double `v` modulo `p` and keep `x = v mod q`.
pub fn rstep(v: [u64; 4], x: Fr, pmq: &Fr, Ghost(g): Ghost<int>, Ghost(e): Ghost<nat>) -> (r: ([u64; 4], Fr))
    requires rst_ok(v, x, g, e), pmq_ok(*pmq),
    ensures rst_ok(r.0, r.1, g, e + 1),
{
    reveal(rst_ok);
    reveal(pmq_ok);
    proof {
        lemma_consts();
    }
    let d = add_mod(&v, &v, &PL4);
    let y = fr::add(&x, &x);
    let w = lt4(&d, &v);
    proof {
        lemma_q_pos();
        lemma_mod_2m(2 * lval(v), P());
        lemma_dbl_pow(g, e, P());
        lemma_add_mod_noop(lval(v), lval(v), Q());
    }
    if w {
        let z = fr::sub(&y, pmq);
        proof {
            assert(lval(d) == 2 * lval(v) - P());
            lemma_sub_mod_noop(2 * lval(v), P(), Q());
        }
        (d, z)
    } else {
        (d, y)
    }
}

/// Double `v` modulo `p` and keep `x = c0 v mod M`.
pub fn gstep(v: [u64; 4], x: [u64; 4], pm: &[u64; 4], m: &[u64; 4], Ghost(g): Ghost<int>, Ghost(e): Ghost<nat>, Ghost(c0): Ghost<int>) -> (r: ([u64; 4], [u64; 4]))
    requires gst_ok(v, x, g, e, c0, lval(*m)), gm_ok(*m, *pm, c0),
    ensures gst_ok(r.0, r.1, g, e + 1, c0, lval(*m)),
{
    reveal(gst_ok);
    proof {
        lemma_consts();
        lemma_mod_bound(c0 * lval(v), lval(*m));
        lemma_mod_bound(c0 * P(), lval(*m));
    }
    let d = add_mod(&v, &v, &PL4);
    let y = add_mod(&x, &x, m);
    let w = lt4(&d, &v);
    let ghost mm = lval(*m);
    proof {
        lemma_q_pos();
        lemma_mod_2m(2 * lval(v), P());
        lemma_dbl_pow(g, e, P());
        lemma_add_mod_noop(c0 * lval(v), c0 * lval(v), mm);
        assert(c0 * lval(v) + c0 * lval(v) == c0 * (2 * lval(v))) by (nonlinear_arith);
        lemma_mod_bound(lval(y), mm);
    }
    if w {
        let z = sub_mod(&y, pm, m);
        proof {
            assert(lval(d) == 2 * lval(v) - P());
            lemma_sub_mod_noop(c0 * (2 * lval(v)), c0 * P(), mm);
            assert(c0 * (2 * lval(v)) - c0 * P() == c0 * lval(d)) by (nonlinear_arith) requires lval(d) == 2 * lval(v) - P();
        }
        (d, z)
    } else {
        (d, y)
    }
}

pub proof fn lemma_lcv_empty(b: Seq<(u32, Fr)>)
    requires b.len() == 0,
    ensures lcv(b) == Seq::<Ent>::empty(),
{
    reveal(lcv);
    assert(lcv(b) =~= Seq::<Ent>::empty());
}

pub proof fn lemma_lcv_push(b: Seq<(u32, Fr)>, t: (u32, Fr))
    ensures lcv(b.push(t)) == lcv(b).push((t.0 as int, t.1.v())),
{
    reveal(lcv);
    assert(lcv(b.push(t)) =~= lcv(b).push((t.0 as int, t.1.v())));
}

pub proof fn lemma_negs_push(a: Lc, t: Ent)
    ensures negs(a.push(t)) == negs(a).push((t.0, (-t.1) % Q())),
{
    assert(negs(a.push(t)) =~= negs(a).push((t.0, (-t.1) % Q())));
}

/// Push the entries `sseq(st, len, g, e, mdq)` (negated if `neg`).
pub fn rstream(b: &mut Vec<(u32, Fr)>, st: u32, len: u32, v0: [u64; 4], x0: Fr, pmq: &Fr, neg: bool, Ghost(g): Ghost<int>, Ghost(e): Ghost<nat>)
    requires st as int + len as int <= MAXU, rst_ok(v0, x0, g, e), pmq_ok(*pmq), lc_wf(old(b)@),
    ensures lc_wf(final(b)@), lcv(final(b)@) == lcv(old(b)@) + opt_neg(neg, sseq(st as int, len as nat, g, e, mdq())),
{
    hide(sseq);
    hide(Fr::v);
    let ghost b0 = b@;
    let mut v = v0;
    let mut x = x0;
    let mut i: u32 = 0;
    proof {
        lemma_sseq_zero(lcv(b0), neg, st as int, g, e, mdq());
    }
    while i < len
        invariant
            i <= len, st as int + len as int <= MAXU, pmq_ok(*pmq),
            rst_ok(v, x, g, (e + i) as nat),
            lc_wf(b@),
            lcv(b@) == lcv(b0) + opt_neg(neg, sseq(st as int, i as nat, g, e, mdq())),
        decreases len - i,
    {
        proof {
            reveal(rst_ok);
        }
        let y = if neg { fr::neg(&x) } else { x };
        let ghost bo = b@;
        b.push((st + i, y));
        proof {
            lemma_lcv_push(bo, ((st + i) as u32, y));
            let ee = (e + i) as nat;
            reveal(rst_ok);
            assert(mdq().1 == Q() && Q() != 0);
            assert(1 * ((g * pow2(ee)) % P()) == lval(v));
            assert(cf(g, ee, mdq()) == x.v());
            lemma_stream_push(lcv(b0), neg, st as int, i as nat, g, e, mdq(), y.v());
        }
        let r = rstep(v, x, pmq, Ghost(g), Ghost((e + i) as nat));
        v = r.0;
        x = r.1;
        i = i + 1;
    }
}

/// Push the entries `sseq(st, len, g, e, mdg)` (negated if `neg`).
pub fn gstream(
    b: &mut Vec<(u32, Fr)>,
    st: u32,
    len: u32,
    v0: [u64; 4],
    x0: [u64; 4],
    pm: &[u64; 4],
    m: &[u64; 4],
    neg: bool,
    Ghost(g): Ghost<int>,
    Ghost(e): Ghost<nat>,
    Ghost(md): Ghost<Md>,
)
    requires
        st as int + len as int <= MAXU, md.1 == lval(*m), md.2,
        gst_ok(v0, x0, g, e, md.0, lval(*m)), gm_ok(*m, *pm, md.0), lc_wf(old(b)@),
    ensures lc_wf(final(b)@), lcv(final(b)@) == lcv(old(b)@) + opt_neg(neg, sseq(st as int, len as nat, g, e, md)),
{
    hide(sseq);
    hide(Fr::v);
    let ghost b0 = b@;
    let mut v = v0;
    let mut x = x0;
    let mut i: u32 = 0;
    proof {
        lemma_sseq_zero(lcv(b0), neg, st as int, g, e, md);
    }
    while i < len
        invariant
            i <= len, st as int + len as int <= MAXU, md.1 == lval(*m), md.2, gm_ok(*m, *pm, md.0),
            gst_ok(v, x, g, (e + i) as nat, md.0, lval(*m)),
            lc_wf(b@),
            lcv(b@) == lcv(b0) + opt_neg(neg, sseq(st as int, i as nat, g, e, md)),
        decreases len - i,
    {
        let ghost bo = b@;
        proof {
            reveal(gst_ok);
            lemma_mod_bound(md.0 * lval(v), md.1);
            assert(cf(g, (e + i) as nat, md) == lval(x));
        }
        if !is_zero4(&x) {
            proof {
                lemma_consts();
                lemma_pow2_253();
            }
            let f = from_canonical(&x);
            let y = if neg { fr::neg(&f) } else { f };
            b.push((st + i, y));
            proof {
                lemma_lcv_push(bo, ((st + i) as u32, y));
                lemma_stream_push(lcv(b0), neg, st as int, i as nat, g, e, md, y.v());
            }
        } else {
            proof {
                lemma_stream_skip(st as int, i as nat, g, e, md);
            }
        }
        let r = gstep(v, x, pm, m, Ghost(g), Ghost((e + i) as nat), Ghost(md.0));
        v = r.0;
        x = r.1;
        i = i + 1;
    }
}

/// Advance a mod-q stream by `n` bits.
pub fn radv(v0: [u64; 4], x0: Fr, n: u32, pmq: &Fr, Ghost(g): Ghost<int>, Ghost(e): Ghost<nat>) -> (r: ([u64; 4], Fr))
    requires rst_ok(v0, x0, g, e), pmq_ok(*pmq),
    ensures rst_ok(r.0, r.1, g, (e + n) as nat),
{
    let mut st = (v0, x0);
    let mut i: u32 = 0;
    while i < n
        invariant i <= n, pmq_ok(*pmq), rst_ok(st.0, st.1, g, (e + i) as nat),
        decreases n - i,
    {
        st = rstep(st.0, st.1, pmq, Ghost(g), Ghost((e + i) as nat));
        i = i + 1;
    }
    st
}

/// Advance a mod-M stream by `n` bits.
pub fn gadv(v0: [u64; 4], x0: [u64; 4], n: u32, pm: &[u64; 4], m: &[u64; 4], Ghost(g): Ghost<int>, Ghost(e): Ghost<nat>, Ghost(c0): Ghost<int>) -> (r: ([u64; 4], [u64; 4]))
    requires gst_ok(v0, x0, g, e, c0, lval(*m)), gm_ok(*m, *pm, c0),
    ensures gst_ok(r.0, r.1, g, (e + n) as nat, c0, lval(*m)),
{
    let mut st = (v0, x0);
    let mut i: u32 = 0;
    while i < n
        invariant i <= n, gm_ok(*m, *pm, c0), gst_ok(st.0, st.1, g, (e + i) as nat, c0, lval(*m)),
        decreases n - i,
    {
        st = gstep(st.0, st.1, pm, m, Ghost(g), Ghost((e + i) as nat), Ghost(c0));
        i = i + 1;
    }
    st
}

/// The start of a mod-q stream of the coefficient `g < p`.
pub fn rinit(g: &[u64; 4]) -> (r: Option<([u64; 4], Fr)>)
    ensures r matches Some(s) ==> lval(*g) < P() && rst_ok(s.0, s.1, lval(*g), 0),
{
    reveal(rst_ok);
    proof {
        lemma_consts();
        lemma2_to64();
        lemma_q_pos();
    }
    if !lt4(g, &PL4) {
        return None;
    }
    proof {
        lemma_small_mod(lval(*g) as nat, P() as nat);
        assert(lval(*g) * pow2(0) == lval(*g));
        lemma_mod_2m(lval(*g), Q());
    }
    let vq = if lt4(g, &QL4) { *g } else { sub_b(g, &QL4).0 };
    proof {
        lemma_lval_bound(vq);
    }
    Some((*g, from_canonical(&vq)))
}

/// `(c0 x) mod M` with `c0 = 2^s`, for `x < p`.
pub fn ginit(x: &[u64; 4], s: u32, mu: u32, m: &[u64; 4]) -> (r: [u64; 4])
    requires 1 <= mu <= 253, lval(*m) == pow2(mu as nat),
    ensures lval(r) == (pow2(s as nat) * lval(*x)) % (pow2(mu as nat) as int),
{
    proof {
        lemma_pow2_pos(mu as nat);
        if mu < 253 {
            lemma_pow2_strictly_increases(mu as nat, 253);
        }
        lemma2_to64();
    }
    let mut y = mod_pow2(x, mu);
    let mut i: u32 = 0;
    let ghost mm = pow2(mu as nat) as int;
    proof {
        lemma_pow2_253();
        assert(pow2(0) * lval(*x) == lval(*x));
    }
    while i < s
        invariant
            i <= s, lval(*m) == mm, mm == pow2(mu as nat), 0 < mm <= pow2(253),
            pow2(253) <= 0x2000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int,
            lval(y) == (pow2(i as nat) * lval(*x)) % mm,
        decreases s - i,
    {
        proof {
            lemma_pow2_253();
            lemma_mod_bound(pow2(i as nat) * lval(*x), mm);
            lemma_add_mod_noop(pow2(i as nat) * lval(*x), pow2(i as nat) * lval(*x), mm);
            lemma_pow2_unfold((i + 1) as nat);
            assert(pow2(i as nat) * lval(*x) + pow2(i as nat) * lval(*x) == pow2((i + 1) as nat) * lval(*x)) by (nonlinear_arith)
                requires pow2((i + 1) as nat) == 2 * pow2(i as nat);
        }
        y = add_mod(&y, &y, m);
        i = i + 1;
    }
    y
}

/// The 8 limb weights `2^i`.
pub fn pow2_frs() -> (pw: Vec<Fr>)
    ensures pw_ok(pw@),
{
    hide(Fr::v);
    let mut pw: Vec<Fr> = Vec::new();
    let mut x: u64 = 1;
    let mut i: u32 = 0;
    proof {
        lemma2_to64();
        lemma_q_pos();
    }
    while i < 8
        invariant i <= 8, pw.len() == i, x == pow2(i as nat),
            forall|t: int| 0 <= t < i ==> (#[trigger] pw@[t]).wf() && pw@[t].v() == pow2(t as nat),
        decreases 8 - i,
    {
        let f = fr::from_u64(x);
        proof {
            lemma2_to64();
            lemma_q_pos();
            lemma_pow2_strictly_increases(i as nat, 8);
            lemma_small_mod(x as nat, Q() as nat);
            lemma_pow2_unfold((i + 1) as nat);
        }
        pw.push(f);
        x = 2 * x;
        i = i + 1;
    }
    proof {
        reveal(pw_ok);
    }
    pw
}

/// The limb `sum_i 2^i w[st + i]` as a linear form.
pub fn limb_comb(st: u32, ln: u32, pw: &Vec<Fr>) -> (a: Vec<(u32, Fr)>)
    requires ln <= 8, st as int + ln as int <= MAXU, pw_ok(pw@),
    ensures lc_wf(a@), lcv(a@) == aseq(st as int, ln as nat),
{
    let mut a: Vec<(u32, Fr)> = Vec::new();
    let mut i: u32 = 0;
    proof {
        reveal(pw_ok);
        lemma_lcv_empty(a@);
        assert(aseq(st as int, 0) =~= Seq::<Ent>::empty());
    }
    while i < ln
        invariant i <= ln <= 8, st as int + ln as int <= MAXU, pw_ok(pw@), lc_wf(a@), lcv(a@) == aseq(st as int, i as nat),
        decreases ln - i,
    {
        let ghost ao = a@;
        proof {
            reveal(pw_ok);
        }
        a.push((st + i, pw[i as usize]));
        proof {
            lemma_lcv_push(ao, ((st + i) as u32, pw@[i as int]));
            assert(aseq(st as int, (i + 1) as nat) =~= aseq(st as int, i as nat).push(((st + i) as int, pow2(i as nat) as int)));
        }
        i = i + 1;
    }
    a
}

/// Limb count and limb length of a left factor.
pub fn limb_shape(len: u32, l: u32) -> (r: u32)
    requires 8 * l < len,
    ensures r == ll(len as nat, l as nat), r <= 8,
{
    if len - 8 * l >= 8 { 8 } else { len - 8 * l }
}

pub fn n_limbs(len: u32) -> (r: u32)
    ensures r == nl(len as nat), 8 * (r as int) < len as int + 8,
{
    len / 8 + if len % 8 == 0 { 0 } else { 1 }
}

// ---------------------------------------------------------------------
// The mod-q constraint
// ---------------------------------------------------------------------

} // verus!
