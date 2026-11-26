//! The exec group constraint of DESIGN 2.4 (see `encode.rs`).
use super::bounds::*;
use super::encode::*;
use super::encode_cons::*;
use super::encode_spec::*;
use super::encode_thm::*;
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

/// The modulus `M = 2^mu` and `pm = 2^s p mod M` of one relation.
pub open spec fn gmod_ok(m: [u64; 4], pm: [u64; 4], s: nat, mu: nat) -> bool {
    1 <= mu <= 253 && lval(m) == pow2(mu) && gm_ok(m, pm, pow2(s) as int)
}

/// The stream state `st` of term `t` at exponent `e` (mod-M stream).
#[verifier::opaque]
pub open spec fn gok(st: ([u64; 4], [u64; 4]), t: Term, e: nat, s: nat, mu: nat) -> bool {
    term_ok(t) && gst_ok(st.0, st.1, lval(t.1), e, pow2(s) as int, pow2(mu) as int)
}

/// Product `k` has the limb `keys[k]` as its left form.
#[verifier::opaque]
pub open spec fn key_ok(p: VProduct, key: (u32, u32)) -> bool {
    lcv(p.a@) == aseq(key.0 as int, key.1 as nat)
}

pub open spec fn keys_ok(ps: Seq<VProduct>, keys: Seq<(u32, u32)>) -> bool {
    keys.len() == ps.len() && forall|k: int| 0 <= k < ps.len() ==> #[trigger] key_ok(ps[k], keys[k])
}

proof fn lemma_lcv_concat(a: Seq<(u32, Fr)>, b: Seq<(u32, Fr)>)
    ensures lcv(a + b) == lcv(a) + lcv(b),
{
    reveal(lcv);
    assert(lcv(a + b) =~= lcv(a) + lcv(b));
}

/// `(M, 2^s p mod M)` for `1 <= mu <= 253`.
fn gmod(s: u32, mu: u32) -> (r: ([u64; 4], [u64; 4]))
    requires 1 <= mu <= 253,
    ensures gmod_ok(r.0, r.1, s as nat, mu as nat),
{
    let m = p2l(mu);
    proof {
        lemma_consts();
        lemma_pow2_253();
        lemma_pow2_pos(mu as nat);
        if mu < 253 {
            lemma_pow2_strictly_increases(mu as nat, 253);
        }
    }
    let pm = ginit(&PL4, s, mu, &m);
    (m, pm)
}

/// The start of a mod-M stream of the coefficient `g < p`.
fn gstart(g: &[u64; 4], s: u32, mu: u32, m: &[u64; 4], Ghost(t): Ghost<Term>) -> (r: Option<([u64; 4], [u64; 4])>)
    requires 1 <= mu <= 253, lval(*m) == pow2(mu as nat), t.1 == *g, term_ok(t),
    ensures r matches Some(st) ==> lval(*g) < P() && gok(st, t, 0, s as nat, mu as nat),
{
    proof {
        lemma_consts();
    }
    if !lt4(g, &PL4) {
        return None;
    }
    let x = ginit(g, s, mu, m);
    proof {
        reveal(gok);
        reveal(gst_ok);
        lemma2_to64();
        lemma_small_mod(lval(*g) as nat, P() as nat);
        assert(lval(*g) * pow2(0) == lval(*g));
    }
    Some((*g, x))
}

/// Push the products of one left factor into the merged group products.
fn prod_grp(
    products: &mut Vec<VProduct>,
    keys: &mut Vec<(u32, u32)>,
    ctr: &mut usize,
    slots: &Vec<u32>,
    left: VAtom,
    rights: &Vec<Term>,
    m: &[u64; 4],
    pm: &[u64; 4],
    pw: &Vec<Fr>,
    s: u32,
    mu: u32,
    Ghost(pre): Ghost<Prods>,
) -> (ok: bool)
    requires
        gmod_ok(*m, *pm, s as nat, mu as nat), pw_ok(pw@),
        ps_wf(old(products)@), keys_ok(old(products)@, old(keys)@),
        merge(pre, slots@) == Some(psv(old(products)@)), *old(ctr) == pre.len(),
    ensures
        ps_wf(final(products)@), keys_ok(final(products)@, final(keys)@),
        ok ==> merge(pre + lprods(left, rights@, mdg(s as nat, mu as nat), nl(left.len as nat)), slots@) == Some(psv(final(products)@)),
        ok ==> *final(ctr) == (pre + lprods(left, rights@, mdg(s as nat, mu as nat), nl(left.len as nat))).len(),
{
    hide(lprods);
    hide(bseq);
    hide(sseq);
    hide(merge);
    let ghost md = mdg(s as nat, mu as nat);
    if left.start as u64 + left.len as u64 + 8 > MAXU {
        return false;
    }
    let nr = rights.len();
    let mut sts: Vec<([u64; 4], [u64; 4])> = Vec::new();
    let mut r: usize = 0;
    while r < nr
        invariant
            r <= nr, nr == rights.len(), sts.len() == r, 1 <= mu <= 253, lval(*m) == pow2(mu as nat),
            ps_wf(products@), keys_ok(products@, keys@),
            forall|t: int| 0 <= t < r as int ==> #[trigger] gok(sts@[t], rights@[t], 0, s as nat, mu as nat),
        decreases nr - r,
    {
        let (a, g) = rights[r];
        if a.start as u64 + a.len as u64 > MAXU {
            return false;
        }
        match gstart(&g, s, mu, m, Ghost(rights@[r as int])) {
            None => {
                return false;
            },
            Some(st) => {
                let ghost so = sts@;
                sts.push(st);
                proof {
                    assert forall|t: int| 0 <= t < r + 1 implies #[trigger] gok(sts@[t], rights@[t], 0, s as nat, mu as nat) by {
                        if t < r {
                            assert(sts@[t] == so[t]);
                        }
                    }
                }
            },
        }
        r = r + 1;
    }
    let nlimb = n_limbs(left.len);
    let ghost pre2 = pre;
    let mut l: u32 = 0;
    proof {
        lemma_lprods_next(pre, left, rights@, md, 0);
        assert(((8 * l) as nat) == 0nat);
    }
    while l < nlimb
        invariant
            l <= nlimb, nlimb == nl(left.len as nat), 8 * (nlimb as int) < left.len as int + 8,
            left.start as int + left.len as int + 8 <= MAXU,
            nr == rights.len(), sts.len() == nr, gmod_ok(*m, *pm, s as nat, mu as nat), pw_ok(pw@), md == mdg(s as nat, mu as nat),
            forall|t: int| 0 <= t < nr as int ==> #[trigger] gok(sts@[t], rights@[t], (8 * l) as nat, s as nat, mu as nat),
            ps_wf(products@), keys_ok(products@, keys@),
            merge(pre + lprods(left, rights@, md, l as nat), slots@) == Some(psv(products@)),
            *ctr == (pre + lprods(left, rights@, md, l as nat)).len(),
        decreases nlimb - l,
    {
        let st = left.start + 8 * l;
        let ln = limb_shape(left.len, l);
        let a = limb_comb(st, ln, pw);
        let mut b: Vec<(u32, Fr)> = Vec::new();
        let ghost e = (8 * l) as nat;
        let mut r: usize = 0;
        proof {
            lemma_bseq_nil(rights@, e, md);
            lemma_lcv_empty(b@);
        }
        while r < nr
            invariant
                r <= nr, nr == rights.len(), sts.len() == nr, gmod_ok(*m, *pm, s as nat, mu as nat), md == mdg(s as nat, mu as nat),
                forall|t: int| 0 <= t < nr as int ==> #[trigger] gok(sts@[t], rights@[t], e, s as nat, mu as nat),
                lc_wf(b@), lcv(b@) == bseq(rights@.take(r as int), e, md),
            decreases nr - r,
        {
            let (at, _) = rights[r];
            let x = sts[r];
            proof {
                assert(gok(sts@[r as int], rights@[r as int], e, s as nat, mu as nat));
                reveal(gok);
            }
            gstream(&mut b, at.start, at.len, x.0, x.1, pm, m, false, Ghost(lval(rights@[r as int].1)), Ghost(e), Ghost(md));
            proof {
                lemma_bseq_take(rights@, r as int, e, md);
            }
            r = r + 1;
        }
        proof {
            lemma_bseq_nil(rights@, e, md);
        }
        // Merge the contribution (a, b) into product `slots[ctr]`.
        let ghost x = (aseq(st as int, ln as nat), bseq(rights@, e, md));
        let ghost cs = pre + lprods(left, rights@, md, l as nat);
        proof {
            lemma_lprods_next(pre, left, rights@, md, l as nat);
            assert(cs.push(x).drop_last() =~= cs);
            reveal_with_fuel(merge, 1);
        }
        if *ctr >= slots.len() {
            return false;
        }
        let k = slots[*ctr];
        let ghost po = products@;
        let ghost ps = psv(po);
        if k as usize == products.len() {
            products.push(VProduct { a, b });
            keys.push((st, ln));
            proof {
                reveal(lcv);
                assert(psv(products@) =~= ps.push(x));
                reveal(key_ok);
                assert(keys_ok(products@, keys@));
            }
        } else if (k as usize) < products.len() && keys[k as usize] == (st, ln) {
            let ghost bk = products@[k as int].b@;
            let ghost bb = b@;
            products[k as usize].b.append(&mut b);
            proof {
                lemma_lcv_concat(bk, bb);
                assert(products@[k as int].b@ == bk + bb);
                assert(products@[k as int].a == po[k as int].a);
                assert(products@.len() == po.len());
                assert forall|j: int| 0 <= j < po.len() && j != k implies #[trigger] products@[j] == po[j] by {}
                assert(key_ok(po[k as int], keys@[k as int]));
                reveal(key_ok);
                assert(ps[k as int].0 == x.0);
                assert(psv(products@) =~= ps.update(k as int, (x.0, ps[k as int].1 + x.1)));
                assert forall|j: int| 0 <= j < products@.len() implies #[trigger] key_ok(products@[j], keys@[j]) by {
                    if j != k {
                        assert(products@[j] == po[j]);
                    }
                }
            }
        } else {
            return false;
        }
        *ctr = *ctr + 1;
        let mut sts2: Vec<([u64; 4], [u64; 4])> = Vec::new();
        let mut r: usize = 0;
        while r < nr
            invariant
                r <= nr, nr == rights.len(), sts.len() == nr, sts2.len() == r, gmod_ok(*m, *pm, s as nat, mu as nat),
                forall|t: int| 0 <= t < nr as int ==> #[trigger] gok(sts@[t], rights@[t], e, s as nat, mu as nat),
                forall|t: int| 0 <= t < r as int ==> #[trigger] gok(sts2@[t], rights@[t], (e + 8) as nat, s as nat, mu as nat),
            decreases nr - r,
        {
            let x = sts[r];
            proof {
                assert(gok(sts@[r as int], rights@[r as int], e, s as nat, mu as nat));
                reveal(gok);
            }
            let x2 = gadv(x.0, x.1, 8, pm, m, Ghost(lval(rights@[r as int].1)), Ghost(e), Ghost(pow2(s as nat) as int));
            let ghost so = sts2@;
            sts2.push(x2);
            proof {
                reveal(gok);
                assert forall|t: int| 0 <= t < r + 1 implies #[trigger] gok(sts2@[t], rights@[t], (e + 8) as nat, s as nat, mu as nat) by {
                    if t < r {
                        assert(sts2@[t] == so[t]);
                    }
                }
            }
            r = r + 1;
        }
        sts = sts2;
        l = l + 1;
    }
    true
}

pub proof fn lemma_gconts_take(rels: Seq<VRel>, sh: Seq<nat>, i: int, mu: nat)
    requires rels.len() == sh.len(), 0 <= i < rels.len(),
    ensures
        gconts(rels.take(i + 1), sh.take(i + 1), mu) == gconts(rels.take(i), sh.take(i), mu) + pseq(pview(rels[i].prods@), mdg(sh[i], mu)),
        gcs(rels.take(i + 1), sh.take(i + 1), mu) == gcs(rels.take(i), sh.take(i), mu) + gc1(rels[i], mdg(sh[i], mu)),
{
    assert(rels.take(i + 1).drop_last() =~= rels.take(i));
    assert(sh.take(i + 1).drop_last() =~= sh.take(i));
}

pub proof fn lemma_gconts_nil(rels: Seq<VRel>, sh: Seq<nat>, mu: nat)
    ensures
        gconts(rels.take(0), sh.take(0), mu) == Seq::<(Lc, Lc)>::empty(),
        gcs(rels.take(0), sh.take(0), mu) == Seq::<Ent>::empty(),
        rels.take(rels.len() as int) == rels,
        sh.take(sh.len() as int) == sh,
{
    assert(rels.take(0) =~= Seq::<VRel>::empty());
    assert(rels.take(rels.len() as int) =~= rels);
    assert(sh.take(sh.len() as int) =~= sh);
}

fn group_products(rels: &Vec<VRel>, shifts: &Vec<u32>, mu: u32, slots: &Vec<u32>, pw: &Vec<Fr>) -> (out: Option<Vec<VProduct>>)
    requires 1 <= mu <= 253, pw_ok(pw@), rels.len() == shifts.len(),
    ensures
        out matches Some(ps) ==> {
            &&& ps_wf(ps@)
            &&& merge(gconts(rels@, nats_of(shifts@), mu as nat), slots@) is Some
            &&& psv(ps@) == group_prods(rels@, nats_of(shifts@), mu as nat, slots@)
        },
{
    hide(gconts);
    hide(pseq);
    hide(merge);
    hide(lprods);
    let mut products: Vec<VProduct> = Vec::new();
    let mut keys: Vec<(u32, u32)> = Vec::new();
    let mut ctr: usize = 0;
    let n = rels.len();
    let ghost sh = nats_of(shifts@);
    let mut i: usize = 0;
    proof {
        lemma_gconts_nil(rels@, sh, mu as nat);
        reveal_with_fuel(merge, 1);
        assert(psv(products@) =~= Seq::<(Lc, Lc)>::empty());
        reveal(key_ok);
    }
    while i < n
        invariant
            i <= n, n == rels.len(), n == shifts.len(), sh == nats_of(shifts@), 1 <= mu <= 253, pw_ok(pw@),
            ps_wf(products@), keys_ok(products@, keys@),
            merge(gconts(rels@.take(i as int), sh.take(i as int), mu as nat), slots@) == Some(psv(products@)),
            ctr == gconts(rels@.take(i as int), sh.take(i as int), mu as nat).len(),
        decreases n - i,
    {
        let s = shifts[i];
        let (m, pm) = gmod(s, mu);
        let r = &rels[i];
        let np = r.prods.len();
        let ghost x0 = gconts(rels@.take(i as int), sh.take(i as int), mu as nat);
        let ghost ps = pview(r.prods@);
        let ghost md = mdg(s as nat, mu as nat);
        let mut pi: usize = 0;
        proof {
            lemma_pseq_nil(ps, md);
            assert(x0 + Seq::<(Lc, Lc)>::empty() =~= x0);
        }
        while pi < np
            invariant
                pi <= np, np == r.prods.len(), ps == pview(r.prods@), md == mdg(s as nat, mu as nat),
                gmod_ok(m, pm, s as nat, mu as nat), pw_ok(pw@),
                ps_wf(products@), keys_ok(products@, keys@),
                merge(x0 + pseq(ps.take(pi as int), md), slots@) == Some(psv(products@)),
                ctr == (x0 + pseq(ps.take(pi as int), md)).len(),
            decreases np - pi,
        {
            let left = r.prods[pi].0;
            let ghost y = x0 + pseq(ps.take(pi as int), md);
            if !prod_grp(&mut products, &mut keys, &mut ctr, slots, left, &r.prods[pi].1, &m, &pm, pw, s, mu, Ghost(y)) {
                return None;
            }
            proof {
                lemma_pseq_take(ps, pi as int, md);
                assert(ps[pi as int] == (left, r.prods@[pi as int].1@));
                assert(y + lprods(left, r.prods@[pi as int].1@, md, nl(left.len as nat)) =~= x0 + pseq(ps.take(pi + 1), md));
            }
            pi = pi + 1;
        }
        proof {
            lemma_pseq_nil(ps, md);
            lemma_gconts_take(rels@, sh, i as int, mu as nat);
            assert(sh[i as int] == s as nat);
        }
        i = i + 1;
    }
    proof {
        lemma_gconts_nil(rels@, sh, mu as nat);
    }
    if products.len() == 0 {
        let a0: Vec<(u32, Fr)> = Vec::new();
        let b0: Vec<(u32, Fr)> = Vec::new();
        proof {
            lemma_lcv_empty(a0@);
            lemma_lcv_empty(b0@);
        }
        products.push(VProduct { a: a0, b: b0 });
        proof {
            assert(psv(products@) =~= seq![(Seq::<Ent>::empty(), Seq::<Ent>::empty())]);
        }
    }
    Some(products)
}

/// Push `gc1(r, mdg(s, mu))`: the negated residues of the linear terms,
/// the constant and the carry bits of one relation.
fn gc1_exec(c: &mut Vec<(u32, Fr)>, r: &VRel, s: u32, mu: u32, m: &[u64; 4], pm: &[u64; 4]) -> (ok: bool)
    requires gmod_ok(*m, *pm, s as nat, mu as nat), lc_wf(old(c)@),
    ensures
        lc_wf(final(c)@),
        ok ==> lval(r.c) < P() && lcv(final(c)@) == lcv(old(c)@) + gc1(*r, mdg(s as nat, mu as nat)),
{
    hide(bseq);
    hide(sseq);
    hide(kseq);
    let ghost md = mdg(s as nat, mu as nat);
    let ghost c0 = lcv(c@);
    let n = r.lin.len();
    let mut t: usize = 0;
    proof {
        lemma_bseq_nil(r.lin@, 0, md);
        assert(negs(Seq::<Ent>::empty()) =~= Seq::<Ent>::empty());
        assert(c0 + Seq::<Ent>::empty() =~= c0);
    }
    while t < n
        invariant
            t <= n, n == r.lin.len(), gmod_ok(*m, *pm, s as nat, mu as nat), md == mdg(s as nat, mu as nat), lc_wf(c@),
            lcv(c@) == c0 + negs(bseq(r.lin@.take(t as int), 0, md)),
        decreases n - t,
    {
        let (a, g) = r.lin[t];
        if a.start as u64 + a.len as u64 > MAXU {
            return false;
        }
        let st = match gstart(&g, s, mu, m, Ghost(r.lin@[t as int])) {
            None => {
                return false;
            },
            Some(st) => st,
        };
        proof {
            reveal(gok);
        }
        gstream(c, a.start, a.len, st.0, st.1, pm, m, true, Ghost(lval(g)), Ghost(0), Ghost(md));
        proof {
            lemma_bseq_take(r.lin@, t as int, 0, md);
            lemma_negs_concat(bseq(r.lin@.take(t as int), 0, md), sseq(a.start as int, a.len as nat, lval(g), 0, md));
            assert(c0 + negs(bseq(r.lin@.take(t + 1), 0, md)) =~= (c0 + negs(bseq(r.lin@.take(t as int), 0, md))) + negs(
                sseq(a.start as int, a.len as nat, lval(g), 0, md),
            ));
        }
        t = t + 1;
    }
    proof {
        lemma_bseq_nil(r.lin@, 0, md);
        lemma_consts();
    }
    let ghost c1 = lcv(c@);
    // The constant.
    if !lt4(&r.c, &PL4) {
        return false;
    }
    let x = ginit(&r.c, s, mu, m);
    let ghost cv = lval(r.c);
    proof {
        lemma2_to64();
        lemma_small_mod(cv as nat, P() as nat);
        assert(cv * pow2(0) == cv);
        assert(cf(cv, 0, md) == lval(x));
        lemma_pow2_253();
        lemma_mod_bound(pow2(s as nat) * cv, pow2(mu as nat) as int);
    }
    if !is_zero4(&x) {
        let f = from_canonical(&x);
        let y = fr::neg(&f);
        let ghost co = c@;
        c.push((0, y));
        proof {
            lemma_lcv_push(co, (0u32, y));
            assert(negs(seq![(0int, cf(cv, 0, md))]) =~= seq![(0int, y.v())]);
            assert(lcv(c@) =~= c1 + negs(constseq(cv, md)));
        }
    } else {
        proof {
            assert(negs(Seq::<Ent>::empty()) =~= Seq::<Ent>::empty());
            assert(lcv(c@) =~= c1 + negs(constseq(cv, md)));
        }
    }
    let ghost c2 = lcv(c@);
    if r.k_start as u64 + r.k_len as u64 > MAXU {
        return false;
    }
    let zero: [u64; 4] = [0, 0, 0, 0];
    let mut y = *pm;
    let mut u: u32 = 0;
    let ghost mm = pow2(mu as nat) as int;
    let ghost cp = pow2(s as nat) * P();
    proof {
        lemma_kseq_next(c2, r.k_start as int, 0, md, 0);
        lemma2_to64();
        assert(cp * pow2(0) == cp);
        lemma_pow2_pos(mu as nat);
        lemma_mod_bound(cp, mm);
    }
    while u < r.k_len
        invariant
            u <= r.k_len, r.k_start as int + r.k_len as int <= MAXU, lc_wf(c@),
            gmod_ok(*m, *pm, s as nat, mu as nat), md == mdg(s as nat, mu as nat), mm == pow2(mu as nat), cp == pow2(s as nat) * P(),
            lval(zero) == 0,
            lval(y) == (cp * pow2(u as nat)) % mm,
            lcv(c@) == c2 + negs(kseq(r.k_start as int, u as nat, md)),
        decreases r.k_len - u,
    {
        proof {
            lemma_pow2_pos(mu as nat);
            lemma_mod_bound(cp * pow2(u as nat), mm);
        }
        let kap = sub_mod(&zero, &y, m);
        proof {
            lemma_sub_mod_noop(0, cp * pow2(u as nat), mm);
            lemma_small_mod(0, mm as nat);
            assert(md.0 * pow2(u as nat) * P() == cp * pow2(u as nat)) by (nonlinear_arith)
                requires md.0 == pow2(s as nat), cp == pow2(s as nat) * P();
            assert(lval(kap) == kk(u as nat, md));
            lemma_consts();
            lemma_pow2_253();
            lemma_mod_bound(0 - cp * pow2(u as nat), mm);
        }
        if !is_zero4(&kap) {
            let f = from_canonical(&kap);
            let yv = fr::neg(&f);
            let ghost co = c@;
            c.push((r.k_start + u, yv));
            proof {
                lemma_lcv_push(co, ((r.k_start + u) as u32, yv));
                lemma_kseq_next(c2, r.k_start as int, u as nat, md, yv.v());
            }
        } else {
            proof {
                lemma_kseq_next(c2, r.k_start as int, u as nat, md, 0);
            }
        }
        proof {
            lemma_dbl_pow(cp, u as nat, mm);
            lemma_add_mod_noop(cp * pow2(u as nat), cp * pow2(u as nat), mm);
        }
        y = add_mod(&y, &y, m);
        u = u + 1;
    }
    proof {
        assert(lcv(c@) =~= c0 + gc1(*r, md));
    }
    true
}

/// The linear side of the group constraint without the carry `j`.
fn group_lin(rels: &Vec<VRel>, shifts: &Vec<u32>, mu: u32) -> (out: Option<Vec<(u32, Fr)>>)
    requires 1 <= mu <= 253, rels.len() == shifts.len(),
    ensures out matches Some(c) ==> lc_wf(c@) && coefs_ok(rels@) && lcv(c@) == gcs(rels@, nats_of(shifts@), mu as nat),
{
    hide(gcs);
    hide(gc1);
    let mut c: Vec<(u32, Fr)> = Vec::new();
    let n = rels.len();
    let ghost sh = nats_of(shifts@);
    let mut i: usize = 0;
    proof {
        lemma_gconts_nil(rels@, sh, mu as nat);
        lemma_lcv_empty(c@);
    }
    while i < n
        invariant
            i <= n, n == rels.len(), n == shifts.len(), sh == nats_of(shifts@), 1 <= mu <= 253, lc_wf(c@),
            forall|t: int| 0 <= t < i ==> lval((#[trigger] rels@[t]).c) < P(),
            lcv(c@) == gcs(rels@.take(i as int), sh.take(i as int), mu as nat),
        decreases n - i,
    {
        let s = shifts[i];
        let (m, pm) = gmod(s, mu);
        if !gc1_exec(&mut c, &rels[i], s, mu, &m, &pm) {
            return None;
        }
        proof {
            lemma_gconts_take(rels@, sh, i as int, mu as nat);
            assert(sh[i as int] == s as nat);
        }
        i = i + 1;
    }
    proof {
        lemma_gconts_nil(rels@, sh, mu as nat);
    }
    Some(c)
}

/// The group constraint (DESIGN 2.4) of the relations `rels` with the
/// shifts `shifts`, `M = 2^mu`, and the carry `j` at bits
/// `j_start .. j_start + j_len`. `slots` merges products with the same left
/// limb (`merge`). `None` if a check fails.
pub fn group_cons(rels: &Vec<VRel>, shifts: &Vec<u32>, mu: u32, j_start: u32, j_len: u32, slots: &Vec<u32>) -> (out: Option<VConstraint>)
    ensures
        out matches Some(c) ==> {
            &&& vc_wf(c)
            &&& rels.len() == shifts.len()
            &&& coefs_ok(rels@)
            &&& merge(gconts(rels@, nats_of(shifts@), mu as nat), slots@) is Some
            &&& psv(c.products@) == group_prods(rels@, nats_of(shifts@), mu as nat, slots@)
            &&& lcv(c.c@) == group_c(rels@, nats_of(shifts@), mu as nat, j_start as int, j_len as nat)
        },
{
    if mu < 1 || mu > 253 || rels.len() != shifts.len() || j_start as u64 + j_len as u64 > MAXU {
        return None;
    }
    let pw = pow2_frs();
    let products = match group_products(rels, shifts, mu, slots, &pw) {
        None => {
            return None;
        },
        Some(ps) => ps,
    };
    let mut c = match group_lin(rels, shifts, mu) {
        None => {
            return None;
        },
        Some(c) => c,
    };
    push_j(&mut c, mu, j_start, j_len);
    Some(VConstraint { products, c })
}

/// Push the carry terms `2^(mu + u) j_u` of the group constraint.
fn push_j(c: &mut Vec<(u32, Fr)>, mu: u32, j_start: u32, j_len: u32)
    requires 1 <= mu <= 253, j_start as int + j_len as int <= MAXU, lc_wf(old(c)@),
    ensures lc_wf(final(c)@), lcv(final(c)@) == lcv(old(c)@) + jseq(j_start as int, j_len as nat, mu as nat),
{
    hide(jseq);
    hide(Fr::v);
    let ghost c1 = lcv(c@);
    let m = p2l(mu);
    proof {
        lemma_consts();
        lemma_pow2_253();
        if mu < 253 {
            lemma_pow2_strictly_increases(mu as nat, 253);
        }
    }
    let mut z = from_canonical(&m);
    let mut u: u32 = 0;
    proof {
        lemma_jseq_next(j_start as int, 0, mu as nat, (pow2((mu + 0) as nat) as int) % Q());
        assert(c1 + Seq::<Ent>::empty() =~= c1);
        lemma_small_mod(pow2(mu as nat), Q() as nat);
        assert((mu + 0) as nat == mu as nat);
    }
    while u < j_len
        invariant
            u <= j_len, j_start as int + j_len as int <= MAXU, lc_wf(c@),
            z.wf(), z.v() == (pow2((mu + u) as nat) as int) % Q(),
            lcv(c@) == c1 + jseq(j_start as int, u as nat, mu as nat),
        decreases j_len - u,
    {
        let ghost co = c@;
        c.push((j_start + u, z));
        proof {
            lemma_lcv_push(co, ((j_start + u) as u32, z));
            lemma_jseq_next(j_start as int, u as nat, mu as nat, z.v());
            assert(c1 + jseq(j_start as int, (u + 1) as nat, mu as nat) =~= (c1 + jseq(j_start as int, u as nat, mu as nat)).push(
                ((j_start + u) as int, z.v()),
            ));
            lemma_q_pos();
            lemma_dbl_pow(1, (mu + u) as nat, Q());
            lemma_add_mod_noop(pow2((mu + u) as nat) as int, pow2((mu + u) as nat) as int, Q());
            assert((mu + u + 1) as nat == (mu + u) as nat + 1);
        }
        z = fr::add(&z, &z);
        u = u + 1;
    }
}

} // verus!
