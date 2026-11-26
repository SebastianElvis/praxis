//! The exec constraints of DESIGN 2.3 and 2.4 (see `encode.rs`).
use super::bounds::*;
use super::encode::*;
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

pub open spec fn term_ok(t: Term) -> bool {
    t.0.start as int + t.0.len as int <= MAXU
}

/// The stream state `st` of term `t` at exponent `e`.
#[verifier::opaque]
pub open spec fn sok(st: ([u64; 4], Fr), t: Term, e: nat) -> bool {
    term_ok(t) && rst_ok(st.0, st.1, lval(t.1), e)
}


/// Push the products of one left factor (mod-q constraint).
fn prod_rel(products: &mut Vec<VProduct>, left: VAtom, rights: &Vec<Term>, pmq: &Fr, pw: &Vec<Fr>) -> (ok: bool)
    requires pmq_ok(*pmq), pw_ok(pw@), ps_wf(old(products)@),
    ensures
        ps_wf(final(products)@),
        ok ==> psv(final(products)@) == psv(old(products)@) + lprods(left, rights@, mdq(), nl(left.len as nat)),
{
    hide(lprods);
    hide(bseq);
    hide(sseq);
    if left.start as u64 + left.len as u64 + 8 > MAXU {
        return false;
    }
    let nr = rights.len();
    let mut sts: Vec<([u64; 4], Fr)> = Vec::new();
    let mut r: usize = 0;
    while r < nr
        invariant r <= nr, nr == rights.len(), sts.len() == r, ps_wf(products@), forall|t: int| 0 <= t < r as int ==> #[trigger] sok(sts@[t], rights@[t], 0), products@ == old(products)@,
        decreases nr - r,
    {
        let (a, g) = rights[r];
        if a.start as u64 + a.len as u64 > MAXU {
            return false;
        }
        match rinit(&g) {
            None => {
                return false;
            },
            Some(s) => {
                let ghost so = sts@;
                sts.push(s);
                proof {
                    assert(sts@[r as int] == s);
                    assert(g == rights@[r as int].1);
                    assert(term_ok(rights@[r as int]));
                    reveal(sok);
                    assert forall|t: int| 0 <= t < r + 1 implies #[trigger] sok(sts@[t], rights@[t], 0) by {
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
    let ghost pre = psv(products@);
    let mut l: u32 = 0;
    proof {
        assert(((8 * l) as nat) == 0nat);
        lemma_lprods_next(pre, left, rights@, mdq(), 0);
    }
    while l < nlimb
        invariant
            l <= nlimb, nlimb == nl(left.len as nat), 8 * (nlimb as int) < left.len as int + 8,
            left.start as int + left.len as int + 8 <= MAXU,
            nr == rights.len(), sts.len() == nr, pmq_ok(*pmq), pw_ok(pw@),
            forall|t: int| 0 <= t < nr as int ==> #[trigger] sok(sts@[t], rights@[t], (8 * l) as nat),
            ps_wf(products@),
            psv(products@) == pre + lprods(left, rights@, mdq(), l as nat),
        decreases nlimb - l,
    {
        let st = left.start + 8 * l;
        let ln = limb_shape(left.len, l);
        let a = limb_comb(st, ln, pw);
        let mut b: Vec<(u32, Fr)> = Vec::new();
        let mut r: usize = 0;
        let ghost e = (8 * l) as nat;
        proof {
            lemma_bseq_nil(rights@, e, mdq());
            lemma_lcv_empty(b@);
        }
        while r < nr
            invariant
                r <= nr, nr == rights.len(), sts.len() == nr, pmq_ok(*pmq),
                forall|t: int| 0 <= t < nr as int ==> #[trigger] sok(sts@[t], rights@[t], e),
                lc_wf(b@), lcv(b@) == bseq(rights@.take(r as int), e, mdq()),
                left.start as int + left.len as int + 8 <= MAXU, 8 * (l as int) < left.len as int,
                st == left.start + 8 * l, ln == ll(left.len as nat, l as nat), lc_wf(a@), lcv(a@) == aseq(st as int, ln as nat),
                l < nlimb, nlimb == nl(left.len as nat), 8 * (nlimb as int) < left.len as int + 8, pw_ok(pw@), e == 8 * l,
                ps_wf(products@), psv(products@) == pre + lprods(left, rights@, mdq(), l as nat),
            decreases nr - r,
        {
            let (at, _) = rights[r];
            let s = sts[r];
            proof {
                assert(sok(sts@[r as int], rights@[r as int], e));
                reveal(sok);
            }
            rstream(&mut b, at.start, at.len, s.0, s.1, pmq, false, Ghost(lval(rights@[r as int].1)), Ghost(e));
            proof {
                lemma_bseq_take(rights@, r as int, e, mdq());
            }
            r = r + 1;
        }
        proof {
            lemma_bseq_nil(rights@, e, mdq());
        }
        let ghost po = products@;
        products.push(VProduct { a, b });
        proof {
            let x = (aseq(left.start + 8 * l, ll(left.len as nat, l as nat)), bseq(rights@, e, mdq()));
            assert(psv(products@) =~= psv(po).push(x));
            lemma_lprods_next(pre, left, rights@, mdq(), l as nat);
        }
        let mut sts2: Vec<([u64; 4], Fr)> = Vec::new();
        let mut r: usize = 0;
        while r < nr
            invariant
                r <= nr, sts2.len() == r, forall|t: int| 0 <= t < r as int ==> #[trigger] sok(sts2@[t], rights@[t], (e + 8) as nat),
                nr == rights.len(), sts.len() == nr, pmq_ok(*pmq),
                forall|t: int| 0 <= t < nr as int ==> #[trigger] sok(sts@[t], rights@[t], e),
                left.start as int + left.len as int + 8 <= MAXU, 8 * (l as int) < left.len as int,
                l < nlimb, nlimb == nl(left.len as nat), 8 * (nlimb as int) < left.len as int + 8, pw_ok(pw@), e == 8 * l,
                ps_wf(products@), psv(products@) == pre + lprods(left, rights@, mdq(), (l + 1) as nat),
            decreases nr - r,
        {
            let s = sts[r];
            proof {
                assert(sok(sts@[r as int], rights@[r as int], e));
                reveal(sok);
            }
            let s2 = radv(s.0, s.1, 8, pmq, Ghost(lval(rights@[r as int].1)), Ghost(e));
            let ghost so = sts2@;
            sts2.push(s2);
            proof {
                reveal(sok);
                assert forall|t: int| 0 <= t < r + 1 implies #[trigger] sok(sts2@[t], rights@[t], (e + 8) as nat) by {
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

fn rel_products(r: &VRel, pmq: &Fr, pw: &Vec<Fr>) -> (out: Option<Vec<VProduct>>)
    requires pmq_ok(*pmq), pw_ok(pw@),
    ensures out matches Some(ps) ==> ps_wf(ps@) && psv(ps@) == rel_prods(*r),
{
    hide(pseq);
    let mut products: Vec<VProduct> = Vec::new();
    let n = r.prods.len();
    let ghost ps = pview(r.prods@);
    let mut i: usize = 0;
    proof {
        lemma_pseq_nil(ps, mdq());
        assert(psv(products@) =~= Seq::<(Lc, Lc)>::empty());
    }
    while i < n
        invariant
            i <= n, n == r.prods.len(), ps == pview(r.prods@), pmq_ok(*pmq), pw_ok(pw@),
            ps_wf(products@), psv(products@) == pseq(ps.take(i as int), mdq()),
        decreases n - i,
    {
        let left = r.prods[i].0;
        if !prod_rel(&mut products, left, &r.prods[i].1, pmq, pw) {
            return None;
        }
        proof {
            lemma_pseq_take(ps, i as int, mdq());
            assert(ps[i as int] == (left, r.prods@[i as int].1@));
        }
        i = i + 1;
    }
    proof {
        lemma_pseq_nil(ps, mdq());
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

/// The linear terms of the mod-q constraint, negated.
fn rel_lin(lin: &Vec<Term>, pmq: &Fr) -> (out: Option<Vec<(u32, Fr)>>)
    requires pmq_ok(*pmq),
    ensures out matches Some(c) ==> lc_wf(c@) && lcv(c@) == negs(bseq(lin@, 0, mdq())),
{
    hide(bseq);
    hide(sseq);
    let mut c: Vec<(u32, Fr)> = Vec::new();
    let n = lin.len();
    let mut t: usize = 0;
    proof {
        lemma_bseq_nil(lin@, 0, mdq());
        lemma_lcv_empty(c@);
        assert(negs(Seq::<Ent>::empty()) =~= Seq::<Ent>::empty());
    }
    while t < n
        invariant
            t <= n, n == lin.len(), pmq_ok(*pmq), lc_wf(c@),
            lcv(c@) == negs(bseq(lin@.take(t as int), 0, mdq())),
        decreases n - t,
    {
        let (a, g) = lin[t];
        if a.start as u64 + a.len as u64 > MAXU {
            return None;
        }
        let s = match rinit(&g) {
            None => {
                return None;
            },
            Some(s) => s,
        };
        rstream(&mut c, a.start, a.len, s.0, s.1, pmq, true, Ghost(lval(g)), Ghost(0));
        proof {
            lemma_bseq_take(lin@, t as int, 0, mdq());
            lemma_negs_concat(bseq(lin@.take(t as int), 0, mdq()), sseq(a.start as int, a.len as nat, lval(g), 0, mdq()));
        }
        t = t + 1;
    }
    proof {
        lemma_bseq_nil(lin@, 0, mdq());
    }
    Some(c)
}

/// Push `-c` and the carry terms `2^t p k_t` of the mod-q constraint.
fn rel_ck(c: &mut Vec<(u32, Fr)>, r: &VRel, pmq: &Fr) -> (ok: bool)
    requires pmq_ok(*pmq), lc_wf(old(c)@),
    ensures
        lc_wf(final(c)@),
        ok ==> lval(r.c) < P() && lcv(final(c)@) == lcv(old(c)@) + negs(constseq(lval(r.c), mdq())) + kpos(r.k_start as int, r.k_len as nat),
{
    hide(kpos);
    let s = match rinit(&r.c) {
        None => {
            return false;
        },
        Some(s) => s,
    };
    let ghost c1 = lcv(c@);
    let ghost cv = lval(r.c);
    proof {
        reveal(rst_ok);
        lemma2_to64();
        lemma_q_pos();
        assert(cv * pow2(0) == cv);
        lemma_small_mod(cv as nat, P() as nat);
        assert(mdq().1 == Q() && Q() != 0);
        assert(1 * ((cv * pow2(0)) % P()) == lval(s.0));
        assert(cf(cv, 0, mdq()) == s.1.v());
    }
    if !is_zero4(&r.c) {
        let y = fr::neg(&s.1);
        let ghost co = c@;
        c.push((0, y));
        proof {
            lemma_lcv_push(co, (0u32, y));
            assert(negs(seq![(0int, cf(cv, 0, mdq()))]) =~= seq![(0int, y.v())]);
            assert(lcv(c@) =~= c1 + negs(constseq(cv, mdq())));
        }
    } else {
        proof {
            assert(negs(Seq::<Ent>::empty()) =~= Seq::<Ent>::empty());
            assert(lcv(c@) =~= c1 + negs(constseq(cv, mdq())));
        }
    }
    let ghost c2 = lcv(c@);
    if r.k_start as u64 + r.k_len as u64 > MAXU {
        return false;
    }
    proof {
        reveal(pmq_ok);
    }
    let mut y = *pmq;
    let mut u: u32 = 0;
    proof {
        lemma_kpos_next(r.k_start as int, 0, (pow2(0) * P()) % Q());
        assert(c2 + Seq::<Ent>::empty() =~= c2);
        lemma2_to64();
        assert(pow2(0) * P() == P());
    }
    while u < r.k_len
        invariant
            u <= r.k_len, r.k_start as int + r.k_len as int <= MAXU, lc_wf(c@),
            y.wf(), y.v() == (pow2(u as nat) * P()) % Q(),
            lcv(c@) == c2 + kpos(r.k_start as int, u as nat),
        decreases r.k_len - u,
    {
        let ghost co = c@;
        c.push((r.k_start + u, y));
        proof {
            lemma_lcv_push(co, ((r.k_start + u) as u32, y));
            lemma_kpos_next(r.k_start as int, u as nat, y.v());
            assert(c2 + kpos(r.k_start as int, (u + 1) as nat) =~= (c2 + kpos(r.k_start as int, u as nat)).push(((r.k_start + u) as int, y.v())));
            lemma_q_pos();
            lemma_dbl_pow(P(), u as nat, Q());
            lemma_add_mod_noop(pow2(u as nat) * P(), pow2(u as nat) * P(), Q());
            assert(P() * pow2(u as nat) == pow2(u as nat) * P() && P() * pow2((u + 1) as nat) == pow2((u + 1) as nat) * P()) by (nonlinear_arith);
            assert(pow2(u as nat) * P() + pow2(u as nat) * P() == 2 * (P() * pow2(u as nat))) by (nonlinear_arith);
        }
        y = fr::add(&y, &y);
        u = u + 1;
    }
    true
}

/// The mod-q constraint of relation `r` (DESIGN 2.3). `None` if a
/// coefficient is not below `p` or an index overflows.
pub fn rel_cons(r: &VRel) -> (out: Option<VConstraint>)
    ensures
        out matches Some(c) ==> {
            &&& vc_wf(c)
            &&& lval(r.c) < P()
            &&& psv(c.products@) == rel_prods(*r)
            &&& lcv(c.c@) == rel_c(*r)
        },
{
    proof {
        lemma_consts();
        lemma_q_pos();
        lemma_small_mod((P() - Q()) as nat, Q() as nat);
        lemma_mod_add_multiples_vanish(P() - Q(), Q());
    }
    let pmq = from_canonical(&PMQL4);
    proof {
        reveal(pmq_ok);
    }
    let pw = pow2_frs();
    let products = match rel_products(r, &pmq, &pw) {
        None => {
            return None;
        },
        Some(ps) => ps,
    };
    let mut c = match rel_lin(&r.lin, &pmq) {
        None => {
            return None;
        },
        Some(c) => c,
    };
    if !rel_ck(&mut c, r, &pmq) {
        return None;
    }
    let out = VConstraint { products, c };
    proof {
        assert(vc_wf(out));
    }
    Some(out)
}

// ---------------------------------------------------------------------
// Bounds of one relation (DESIGN 2.2, 2.3)
// ---------------------------------------------------------------------

fn nb_exec(ts: &Vec<Term>) -> (out: Option<u128>)
    ensures out matches Some(x) ==> x == nb(ts@),
{
    let n = ts.len();
    let mut x: u128 = 0;
    let mut i: usize = 0;
    proof {
        assert(ts@.take(0) =~= Seq::<Term>::empty());
    }
    while i < n
        invariant i <= n, n == ts.len(), x == nb(ts@.take(i as int)),
        decreases n - i,
    {
        x = match x.checked_add(ts[i].0.len as u128) {
            None => {
                return None;
            },
            Some(y) => y,
        };
        proof {
            assert(ts@.take(i + 1).drop_last() =~= ts@.take(i as int));
        }
        i = i + 1;
    }
    proof {
        assert(ts@.take(n as int) =~= ts@);
    }
    Some(x)
}

fn lcount_exec(len: u32) -> (out: u128)
    ensures out == lcount(len as nat, nl(len as nat)),
{
    let n = n_limbs(len);
    let mut c: u128 = 0;
    let mut l: u32 = 0;
    while l < n
        invariant l <= n, n == nl(len as nat), 8 * (n as int) < len as int + 8, c == lcount(len as nat, l as nat), c <= 255 * l,
        decreases n - l,
    {
        let ln = limb_shape(len, l);
        let x = pow2_u64(ln);
        proof {
            lemma2_to64();
            lemma_pow2_pos(ln as nat);
            if ln < 8 {
                lemma_pow2_strictly_increases(ln as nat, 8);
            }
            assert(((l + 1 - 1) as nat) == l as nat);
        }
        c = c + (x as u128 - 1);
        l = l + 1;
    }
    c
}

/// `tcount(r)`: `S_max = tcount (p - 1)` (DESIGN 2.2).
pub fn rel_tcount(r: &VRel) -> (out: Option<u128>)
    ensures out matches Some(t) ==> t == tcount(*r),
{
    let n = r.prods.len();
    let ghost ps = pview(r.prods@);
    let mut x: u128 = 0;
    let mut i: usize = 0;
    proof {
        assert(ps.take(0) =~= Seq::<(VAtom, Seq<Term>)>::empty());
    }
    while i < n
        invariant i <= n, n == r.prods.len(), ps == pview(r.prods@), x == pcount(ps.take(i as int)),
        decreases n - i,
    {
        let lc = lcount_exec(r.prods[i].0.len);
        let nr = match nb_exec(&r.prods[i].1) {
            None => {
                return None;
            },
            Some(y) => y,
        };
        let y = match lc.checked_mul(nr) {
            None => {
                return None;
            },
            Some(y) => y,
        };
        x = match x.checked_add(y) {
            None => {
                return None;
            },
            Some(z) => z,
        };
        proof {
            assert(ps.take(i + 1).drop_last() =~= ps.take(i as int));
            assert(ps[i as int] == (r.prods@[i as int].0, r.prods@[i as int].1@));
        }
        i = i + 1;
    }
    proof {
        assert(ps.take(n as int) =~= ps);
    }
    let nl_ = match nb_exec(&r.lin) {
        None => {
            return None;
        },
        Some(y) => y,
    };
    let t = match x.checked_add(nl_) {
        None => {
            return None;
        },
        Some(z) => z,
    };
    t.checked_add(1)
}

/// `p - 1` as a triple of `u128`.
const PM1T: T3 = (201385395114098847380338600778089168198, 64323764613183177041862057485226039389, 0);

/// The bounds of relation `r` with `Lambda = lam` (DESIGN 2.3). `Some(em)`
/// gives `rel_ok(r, lam)` (`E_abs < (Lambda + 1) q`), `S_max < 2^K p` (an
/// honest carry fits in `K` bits), and `em = tcount + K` (DESIGN 2.4).
pub fn rel_check(r: &VRel, lam: u128) -> (out: Option<u128>)
    ensures
        out matches Some(em) ==> {
            &&& rel_ok(*r, lam as int)
            &&& tcount(*r) * (P() - 1) < pow2(r.k_len as nat) * P()
            &&& em == tcount(*r) + r.k_len
        },
{
    let t = match rel_tcount(r) {
        None => {
            return None;
        },
        Some(t) => t,
    };
    proof {
        assert(v3(PM1T) == P() - 1) by (compute_only);
    }
    let smax = match mul3(PM1T, t) {
        None => {
            return None;
        },
        Some(s) => s,
    };
    proof {
        assert(v3(smax) == tcount(*r) * (P() - 1)) by (nonlinear_arith)
            requires v3(smax) == v3(PM1T) * t, v3(PM1T) == P() - 1, t == tcount(*r);
    }
    if !rel_bound_ok(smax, r.k_len, lam) {
        return None;
    }
    t.checked_add(r.k_len as u128)
}

} // verus!
