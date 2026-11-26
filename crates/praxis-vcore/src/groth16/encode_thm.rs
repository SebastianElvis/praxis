//! The group constraint (DESIGN 2.4) and Lemma 1 for the emitted constraints.
//!
//! `theorem_group_sound`: if the mod-q constraint of each relation of a
//! group and the group constraint hold at a Boolean `w` (with `w_0 = 1`),
//! and the checked bounds hold, then every relation holds modulo `p`.
//! `theorem_rel_sound`: the same for a relation outside groups (`Lambda = 0`).
use super::encode::*;
use super::encode_spec::*;
use super::exact::*;
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The products of all relations of a group before the merge, in order.
pub open spec fn gconts(rels: Seq<VRel>, s: Seq<nat>, mu: nat) -> Prods
    decreases rels.len(),
{
    if rels.len() == 0 {
        Seq::empty()
    } else {
        gconts(rels.drop_last(), s.drop_last(), mu) + pseq(pview(rels.last().prods@), mdg(s.last(), mu))
    }
}

/// The linear side of one relation in the group constraint.
pub open spec fn gc1(r: VRel, md: Md) -> Lc {
    negs(bseq(r.lin@, 0, md)) + negs(constseq(lval(r.c), md)) + negs(kseq(r.k_start as int, r.k_len as nat, md))
}

pub open spec fn gcs(rels: Seq<VRel>, s: Seq<nat>, mu: nat) -> Lc
    decreases rels.len(),
{
    if rels.len() == 0 { Seq::empty() } else { gcs(rels.drop_last(), s.drop_last(), mu) + gc1(rels.last(), mdg(s.last(), mu)) }
}

/// The linear side of the group constraint: `-(residues) + j M`.
pub open spec fn group_c(rels: Seq<VRel>, s: Seq<nat>, mu: nat, js: int, jl: nat) -> Lc {
    gcs(rels, s, mu) + jseq(js, jl, mu)
}

/// Merge products with the same left limb. Contribution `t` goes to the
/// product `slots[t]`: a new one, or an earlier one with the same `a`.
pub open spec fn merge(cs: Prods, slots: Seq<u32>) -> Option<Prods>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Some(Seq::empty())
    } else {
        match merge(cs.drop_last(), slots) {
            None => None,
            Some(ps) => {
                let k = slots[cs.len() - 1] as int;
                let x = cs.last();
                if k == ps.len() {
                    Some(ps.push(x))
                } else if 0 <= k < ps.len() && ps[k].0 == x.0 {
                    Some(ps.update(k, (x.0, ps[k].1 + x.1)))
                } else {
                    None
                }
            },
        }
    }
}

/// The products of the group constraint (one empty product if none).
pub open spec fn group_prods(rels: Seq<VRel>, s: Seq<nat>, mu: nat, slots: Seq<u32>) -> Prods {
    let ps = merge(gconts(rels, s, mu), slots).unwrap();
    if ps.len() == 0 { seq![(Seq::<Ent>::empty(), Seq::<Ent>::empty())] } else { ps }
}

/// The residue sum of relation `i`: `T_i + sum_t kappa_t k_t`.
pub open spec fn gterm(w: Seq<bool>, r: VRel, s: nat, mu: nat) -> int {
    tsum(w, r, cfm(mdg(s, mu))) + ksum(w, r.k_start as int, r.k_len as nat, mdg(s, mu))
}

/// `G` of DESIGN 2.4.
pub open spec fn gval(w: Seq<bool>, rels: Seq<VRel>, s: Seq<nat>, mu: nat) -> int
    decreases rels.len(),
{
    if rels.len() == 0 { 0 } else { gval(w, rels.drop_last(), s.drop_last(), mu) + gterm(w, rels.last(), s.last(), mu) }
}

/// `E_i = S_i - k_i p`.
pub open spec fn eseq(w: Seq<bool>, rels: Seq<VRel>) -> Seq<int> {
    rels.map_values(|r: VRel| sval(w, r) - P() * kval(w, r))
}

/// `em_i = tcount_i + K_i`.
pub open spec fn ems(rels: Seq<VRel>) -> Seq<int> {
    rels.map_values(|r: VRel| tcount(r) + r.k_len)
}

pub open spec fn coefs_ok(rels: Seq<VRel>) -> bool {
    forall|i: int| 0 <= i < rels.len() ==> lval((#[trigger] rels[i]).c) < P()
}

// ---------------------------------------------------------------------
// The merge keeps the value
// ---------------------------------------------------------------------

proof fn lemma_pv_update(ps: Prods, k: int, x: Lc, w: Seq<bool>)
    requires 0 <= k < ps.len(),
    ensures pv(ps.update(k, (ps[k].0, ps[k].1 + x)), w) == pv(ps, w) + lce(ps[k].0, w) * lce(x, w),
    decreases ps.len(),
{
    let u = ps.update(k, (ps[k].0, ps[k].1 + x));
    lemma_lce_concat(ps[k].1, x, w);
    if k == ps.len() - 1 {
        assert(u.drop_last() =~= ps.drop_last());
        let (a, b, c) = (lce(ps[k].0, w), lce(ps[k].1, w), lce(x, w));
        assert(a * (b + c) == a * b + a * c) by (nonlinear_arith);
    } else {
        assert(u.drop_last() =~= ps.drop_last().update(k, (ps[k].0, ps[k].1 + x)));
        lemma_pv_update(ps.drop_last(), k, x, w);
    }
}

pub proof fn lemma_merge(cs: Prods, slots: Seq<u32>, w: Seq<bool>)
    requires merge(cs, slots) is Some,
    ensures pv(merge(cs, slots).unwrap(), w) == pv(cs, w),
    decreases cs.len(),
{
    if cs.len() > 0 {
        lemma_merge(cs.drop_last(), slots, w);
        let ps = merge(cs.drop_last(), slots).unwrap();
        let k = slots[cs.len() - 1] as int;
        if k == ps.len() {
            assert(ps.push(cs.last()).drop_last() =~= ps);
        } else {
            lemma_pv_update(ps, k, cs.last().1, w);
        }
    }
}

// ---------------------------------------------------------------------
// The value of the group constraint
// ---------------------------------------------------------------------

proof fn lemma_gc1(w: Seq<bool>, r: VRel, md: Md)
    requires w.len() > 0, w[0], lval(r.c) < P(), md.1 > 0,
    ensures
        (lce(gc1(r, md), w) + (bsum(w, r.lin@, 0, cfm(md)) + cf(lval(r.c), 0, md)
            + ksum(w, r.k_start as int, r.k_len as nat, md))) % Q() == 0,
{
    lemma_q_pos();
    let (l1, l2, l3) = (bseq(r.lin@, 0, md), constseq(lval(r.c), md), kseq(r.k_start as int, r.k_len as nat, md));
    lemma_lce_concat(negs(l1) + negs(l2), negs(l3), w);
    lemma_lce_concat(negs(l1), negs(l2), w);
    lemma_lce_negs(l1, w);
    lemma_lce_negs(l2, w);
    lemma_lce_negs(l3, w);
    lemma_bseq(w, r.lin@, 0, md);
    lemma_constseq(w, lval(r.c), md);
    lemma_kseq(w, r.k_start as int, r.k_len as nat, md);
    let (n1, n2, n3) = (lce(negs(l1), w), lce(negs(l2), w), lce(negs(l3), w));
    let (a1, a2, a3) = (lce(l1, w), lce(l2, w), lce(l3, w));
    lemma_mod0_comb(n1 - (-1) * a1, n2 - (-1) * a2, 1, Q());
    lemma_mod0_comb((n1 - (-1) * a1) + 1 * (n2 - (-1) * a2), n3 - (-1) * a3, 1, Q());
}

proof fn lemma_gsum(w: Seq<bool>, rels: Seq<VRel>, s: Seq<nat>, mu: nat)
    requires w.len() > 0, w[0], coefs_ok(rels), rels.len() == s.len(),
    ensures (pv(gconts(rels, s, mu), w) - lce(gcs(rels, s, mu), w) - gval(w, rels, s, mu)) % Q() == 0,
    decreases rels.len(),
{
    lemma_q_pos();
    if rels.len() == 0 {
        lemma_small_mod(0, Q() as nat);
    } else {
        let (rs, ss) = (rels.drop_last(), s.drop_last());
        assert(coefs_ok(rs)) by {
            assert forall|i: int| 0 <= i < rs.len() implies lval((#[trigger] rs[i]).c) < P() by {
                assert(rs[i] == rels[i]);
            }
        }
        lemma_gsum(w, rs, ss, mu);
        let r = rels.last();
        let md = mdg(s.last(), mu);
        lemma_pow2_pos(mu);
        assert(lval(rels[rels.len() - 1].c) < P());
        lemma_gc1(w, r, md);
        lemma_pseq(w, pview(r.prods@), md);
        lemma_pv_concat(gconts(rs, ss, mu), pseq(pview(r.prods@), md), w);
        lemma_lce_concat(gcs(rs, ss, mu), gc1(r, md), w);
        let d0 = pv(gconts(rs, ss, mu), w) - lce(gcs(rs, ss, mu), w) - gval(w, rs, ss, mu);
        let d1 = lce(gc1(r, md), w) + (bsum(w, r.lin@, 0, cfm(md)) + cf(lval(r.c), 0, md)
            + ksum(w, r.k_start as int, r.k_len as nat, md));
        lemma_mod0_comb(d0, d1, -1, Q());
    }
}

/// DESIGN 2.4: the group constraint has the value `G - j M` modulo `q`.
pub proof fn theorem_group_value(w: Seq<bool>, rels: Seq<VRel>, s: Seq<nat>, mu: nat, slots: Seq<u32>, js: int, jl: nat)
    requires w.len() > 0, w[0], coefs_ok(rels), rels.len() == s.len(), merge(gconts(rels, s, mu), slots) is Some,
    ensures
        (cval(group_prods(rels, s, mu, slots), group_c(rels, s, mu, js, jl), w)
            - (gval(w, rels, s, mu) - pow2(mu) * xv(w, js, jl))) % Q() == 0,
{
    lemma_q_pos();
    lemma_gsum(w, rels, s, mu);
    lemma_merge(gconts(rels, s, mu), slots, w);
    let ps = merge(gconts(rels, s, mu), slots).unwrap();
    if ps.len() == 0 {
        let e = seq![(Seq::<Ent>::empty(), Seq::<Ent>::empty())];
        assert(e.drop_last() =~= Seq::<(Lc, Lc)>::empty());
        assert(pv(e, w) == 0);
    }
    lemma_lce_concat(gcs(rels, s, mu), jseq(js, jl, mu), w);
    lemma_jseq(w, js, jl, mu);
    let d0 = pv(gconts(rels, s, mu), w) - lce(gcs(rels, s, mu), w) - gval(w, rels, s, mu);
    let d1 = lce(jseq(js, jl, mu), w) - pow2(mu) * xv(w, js, jl);
    lemma_mod0_comb(d0, d1, -1, Q());
}

// ---------------------------------------------------------------------
// G modulo M, and its bound (B1)
// ---------------------------------------------------------------------

proof fn lemma_wsum_last(x: Seq<int>, s: Seq<nat>)
    requires x.len() == s.len(), x.len() > 0,
    ensures wsum(x, s) == wsum(x.drop_last(), s.drop_last()) + x.last() * pow2(s.last()),
    decreases x.len(),
{
    assert(wsum(x, s) == x[0] * pow2(s[0]) + wsum(x.skip(1), s.skip(1)));
    if x.len() == 1 {
        assert(x.skip(1).len() == 0);
        assert(wsum(x.skip(1), s.skip(1)) == 0);
        assert(x.drop_last().len() == 0);
        assert(wsum(x.drop_last(), s.drop_last()) == 0);
    } else {
        lemma_wsum_last(x.skip(1), s.skip(1));
        assert(x.skip(1).drop_last() =~= x.drop_last().skip(1));
        assert(s.skip(1).drop_last() =~= s.drop_last().skip(1));
        assert(x.drop_last()[0] == x[0] && s.drop_last()[0] == s[0]);
        assert(wsum(x.drop_last(), s.drop_last()) == x[0] * pow2(s[0]) + wsum(x.drop_last().skip(1), s.drop_last().skip(1)));
        assert(x.skip(1).last() == x.last() && s.skip(1).last() == s.last());
    }
}

proof fn lemma_gval_mod(w: Seq<bool>, rels: Seq<VRel>, s: Seq<nat>, mu: nat)
    requires rels.len() == s.len(),
    ensures (gval(w, rels, s, mu) - wsum(eseq(w, rels), s)) % (pow2(mu) as int) == 0,
    decreases rels.len(),
{
    lemma_pow2_pos(mu);
    let m = pow2(mu) as int;
    if rels.len() == 0 {
        assert(eseq(w, rels).len() == 0);
        lemma_small_mod(0, m as nat);
    } else {
        let (rs, ss) = (rels.drop_last(), s.drop_last());
        lemma_gval_mod(w, rs, ss, mu);
        assert(eseq(w, rels).drop_last() =~= eseq(w, rs));
        lemma_wsum_last(eseq(w, rels), s);
        let r = rels.last();
        let md = mdg(s.last(), mu);
        lemma_tsum_mode(w, r, md);
        lemma_kseq(w, r.k_start as int, r.k_len as nat, md);
        let (c0, sv, kv) = (pow2(s.last()) as int, sval(w, r), kval(w, r));
        let t = tsum(w, r, cfm(md));
        let k = ksum(w, r.k_start as int, r.k_len as nat, md);
        lemma_mod0_comb(t - c0 * sv, k - (-(c0 * P())) * kv, 1, m);
        assert(eseq(w, rels).last() == sv - P() * kv);
        assert((sv - P() * kv) * c0 == c0 * sv + (-(c0 * P())) * kv) by (nonlinear_arith);
        let d0 = gval(w, rs, ss, mu) - wsum(eseq(w, rs), ss);
        lemma_mod0_comb(d0, (t - c0 * sv) + 1 * (k - (-(c0 * P())) * kv), 1, m);
    }
}

proof fn lemma_gval_bound(w: Seq<bool>, rels: Seq<VRel>, s: Seq<nat>, mu: nat)
    requires rels.len() == s.len(),
    ensures 0 <= gval(w, rels, s, mu) <= isum(ems(rels)) * (pow2(mu) - 1),
    decreases rels.len(),
{
    lemma_pow2_pos(mu);
    if rels.len() == 0 {
        assert(ems(rels).len() == 0);
    } else {
        let (rs, ss) = (rels.drop_last(), s.drop_last());
        lemma_gval_bound(w, rs, ss, mu);
        assert(ems(rels).drop_last() =~= ems(rs));
        let r = rels.last();
        let md = mdg(s.last(), mu);
        lemma_pow2_pos(s.last());
        lemma_tsum_bound(w, r, md);
        lemma_kseq(w, r.k_start as int, r.k_len as nat, md);
        let m1 = pow2(mu) - 1;
        let (a, b) = (isum(ems(rs)), tcount(r) + r.k_len);
        assert(ems(rels).last() == b);
        assert(a * m1 + tcount(r) * m1 + r.k_len * m1 == (a + b) * m1) by (nonlinear_arith)
            requires b == tcount(r) + r.k_len;
    }
}

// ---------------------------------------------------------------------
// Lemma 1 for the emitted constraints
// ---------------------------------------------------------------------

/// The bounds of one relation that `rel_check` verifies (DESIGN 2.3).
pub open spec fn rel_ok(r: VRel, lam: int) -> bool {
    e_abs(tcount(r) * (P() - 1), r.k_len as nat) < (lam + 1) * Q()
}

/// One relation: a satisfied mod-q constraint gives `E = l q`, `|l| <= Lambda`.
proof fn lemma_rel_l(w: Seq<bool>, r: VRel, lam: int)
    requires w.len() > 0, w[0], lval(r.c) < P(), rel_ok(r, lam), cval(rel_prods(r), rel_c(r), w) % Q() == 0,
    ensures
        ({
            let e = sval(w, r) - P() * kval(w, r);
            e == (e / Q()) * Q() && -lam <= e / Q() <= lam
        }),
{
    lemma_q_pos();
    theorem_rel_value(w, r);
    lemma_tsum_bound(w, r, md0());
    lemma_xv_bound(w, r.k_start as int, r.k_len as nat);
    let (sv, kv) = (sval(w, r), kval(w, r));
    let c = cval(rel_prods(r), rel_c(r), w);
    lemma_mod0_comb(c, c - (sv - P() * kv), -1, Q());
    assert(kv * P() == P() * kv) by (nonlinear_arith);
    lemma_rel_carry(sv, tcount(r) * (P() - 1), kv, r.k_len as nat, lam);
}

/// DESIGN Lemma 1 for a relation outside groups (`Lambda = 0`).
pub proof fn theorem_rel_sound(w: Seq<bool>, r: VRel)
    requires w.len() > 0, w[0], lval(r.c) < P(), rel_ok(r, 0), cval(rel_prods(r), rel_c(r), w) % Q() == 0,
    ensures rval(w, r) % P() == 0,
{
    lemma_rel_l(w, r, 0);
    lemma_s_cong_r(w, r);
    let (sv, kv) = (sval(w, r), kval(w, r));
    assert(kv * P() == P() * kv) by (nonlinear_arith);
    lemma_rel_holds(rval(w, r), sv, kv);
}

/// DESIGN Lemma 1 for a group. The hypotheses are what the builder checks
/// (`group_params`, `rel_check`) and the satisfied constraints.
pub proof fn theorem_group_sound(
    w: Seq<bool>,
    rels: Seq<VRel>,
    s: Seq<nat>,
    mu: nat,
    jl: nat,
    js: int,
    lams: Seq<int>,
    slots: Seq<u32>,
)
    requires
        w.len() > 0,
        w[0],
        rels.len() == s.len(),
        lams.len() == rels.len(),
        coefs_ok(rels),
        group_ok(lams, ems(rels), s, mu, jl),
        forall|i: int| 0 <= i < rels.len() ==> rel_ok(#[trigger] rels[i], lams[i]),
        forall|i: int| 0 <= i < rels.len() ==> cval(rel_prods(#[trigger] rels[i]), rel_c(rels[i]), w) % Q() == 0,
        merge(gconts(rels, s, mu), slots) is Some,
        cval(group_prods(rels, s, mu, slots), group_c(rels, s, mu, js, jl), w) % Q() == 0,
    ensures
        forall|i: int| 0 <= i < rels.len() ==> rval(w, #[trigger] rels[i]) % P() == 0,
{
    lemma_q_pos();
    let n = rels.len() as int;
    let e = eseq(w, rels);
    let l = Seq::new(n as nat, |i: int| e[i] / Q());
    assert forall|i: int| 0 <= i < e.len() implies #[trigger] e[i] == l[i] * Q() && -lams[i] <= l[i] <= lams[i] by {
        assert(lval(rels[i].c) < P());
        lemma_rel_l(w, rels[i], lams[i]);
    }
    let g = gval(w, rels, s, mu);
    let j = xv(w, js, jl);
    theorem_group_value(w, rels, s, mu, slots, js, jl);
    let c = cval(group_prods(rels, s, mu, slots), group_c(rels, s, mu, js, jl), w);
    lemma_mod0_comb(c, c - (g - pow2(mu) * j), -1, Q());
    assert(j * pow2(mu) == pow2(mu) * j) by (nonlinear_arith);
    lemma_gval_mod(w, rels, s, mu);
    lemma_gval_bound(w, rels, s, mu);
    lemma_xv_bound(w, js, jl);
    lemma_group_ok_exact(lams, ems(rels), s, mu, jl, e, l, g, j);
    assert forall|i: int| 0 <= i < rels.len() implies rval(w, #[trigger] rels[i]) % P() == 0 by {
        let r = rels[i];
        assert(e[i] == 0);
        lemma_s_cong_r(w, r);
        let (sv, kv) = (sval(w, r), kval(w, r));
        assert(kv * P() == P() * kv) by (nonlinear_arith);
        lemma_rel_holds(rval(w, r), sv, kv);
    }
}

} // verus!
