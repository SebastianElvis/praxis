//! Verified forms of an MSIS matrix over `R_q = F_q[Y]/(Y^d + 1)`
//! (Definition 5.1).
//!
//! The `n = (k + 1) d` forms `phi_0..phi_{n-1}` are linear forms on
//! `F_q^{N+1}`. This module never stores their coefficient matrix. It computes
//! `z(w) = sum_e phi_e(w) T^e` with ring arithmetic, and the vector
//! `z[x] = sum_e x^e phi_e` with prefix sums. The specs are `zforms` and
//! `zsubst` in `math/ext_spec.rs`; `lemma_zsubst_dot` proves
//! `<z[x], v> = z(v)(x)` for every `v`.
use crate::ext::*;
use crate::field::fr::{self, Fr};
use crate::math::ext_spec::*;
use crate::math::modq::*;
use crate::math::poly::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The matrix `M` over `R_q` with rows `i in [1, k]`, columns `j in [0, ell]`,
/// and ring degree `d`. Entry `(i, j)` is at `(i - 1) (ell + 1) + j`.
pub struct Matrix {
    pub k: usize,
    pub ell: usize,
    pub d: usize,
    pub entries: Vec<Vec<Fr>>,
}

impl Matrix {
    /// The values of the entries.
    pub open spec fn mv(&self) -> Seq<Seq<int>> {
        Seq::new(self.entries@.len(), |i: int| vals(self.entries@[i]@))
    }

    /// The shape is right, all coefficients are well formed, and the sizes fit in `usize`.
    pub open spec fn wf(&self) -> bool {
        &&& self.d >= 1
        &&& self.entries@.len() == self.k * (self.ell + 1)
        &&& forall|i: int| 0 <= i < self.entries@.len() ==>
            (#[trigger] self.entries@[i])@.len() == self.d && wfs(self.entries@[i]@)
        &&& (self.k + 1) * self.d <= usize::MAX
        &&& self.ell * self.d + self.d + 1 <= usize::MAX
    }
}

proof fn lemma_mshape(m: &Matrix)
    requires m.wf(),
    ensures mshape(m.mv(), m.k as nat, m.ell as nat, m.d as nat),
{
    assert forall|i: int| 0 <= i < m.mv().len() implies (#[trigger] m.mv()[i]).len() == m.d && cseq(m.mv()[i]) by {
        lemma_vals_canon(m.entries@[i]@);
    }
}

/// The index of entry `(r + 1, j)`.
fn eidx(m: &Matrix, r: usize, j: usize) -> (i: usize)
    requires m.wf(), r < m.k, j <= m.ell,
    ensures
        i == r * (m.ell + 1) + j,
        i < m.entries@.len(),
        m.entries@[i as int]@.len() == m.d,
        wfs(m.entries@[i as int]@),
        vals(m.entries@[i as int]@) == ment(m.mv(), m.ell as nat, r as int, j as int),
{
    let n = m.entries.len();
    proof {
        assert(m.ell <= m.ell * m.d) by (nonlinear_arith) requires m.d >= 1;
        assert(0 <= r * (m.ell + 1) + j < m.k * (m.ell + 1)) by (nonlinear_arith) requires r < m.k, j <= m.ell;
        assert(0 <= r * (m.ell + 1) <= r * (m.ell + 1) + j) by (nonlinear_arith) requires r >= 0, j >= 0;
    }
    let w = m.ell + 1;
    r * w + j
}

/// `acc += c (a Y^t)` in `R_q`, with `d = a.len()`. If `unit`, then `c = 1`
/// and the products are skipped.
fn add_shift(acc: &mut Vec<Fr>, a: &Vec<Fr>, t: usize, c: &Fr, unit: bool)
    requires
        old(acc)@.len() == a@.len(), wfs(old(acc)@), wfs(a@), c.wf(), t < a@.len(),
        unit ==> c.v() == 1,
    ensures
        final(acc)@.len() == a@.len(), wfs(final(acc)@),
        forall|s: int| 0 <= s < a@.len() ==> (#[trigger] final(acc)@[s]).v()
            == fadd(old(acc)@[s].v(), fmul(c.v(), nshift(vals(a@), t as int, s, a@.len() as int))),
{
    let ghost va = vals(a@);
    let ghost o = old(acc)@;
    let d = a.len();
    let mut s: usize = 0;
    // s < t: the coefficient wraps around, with sign -1.
    while s < t
        invariant
            s <= t, t < d, d == a@.len(), acc@.len() == d, wfs(acc@), wfs(a@), c.wf(), unit ==> c.v() == 1,
            va == vals(a@), o.len() == d,
            forall|j: int| 0 <= j < d ==> (#[trigger] acc@[j]).v() == (if j < s {
                fadd(o[j].v(), fmul(c.v(), nshift(va, t as int, j, d as int)))
            } else {
                o[j].v()
            }),
        decreases t - s,
    {
        let ia = d - t + s;
        let y = if unit { a[ia] } else { fr::mul(c, &a[ia]) };
        let nv = fr::sub(&acc[s], &y);
        let ghost si = s as int;
        proof {
            let av = va[ia as int];
            lemma_fr_canon(a@[ia as int]);
            if unit {
                lemma_fmul_one(av);
            }
            assert(y.v() == fmul(c.v(), av));
            assert(si - t + d == ia);
            assert(nshift(va, t as int, si, d as int) == fneg(av));
            lemma_fmul_neg(c.v(), av);
            assert(acc@[si].v() == o[si].v());
            lemma_fsub_as_add(o[si].v(), y.v());
            assert(nv.v() == fadd(o[si].v(), fmul(c.v(), nshift(va, t as int, si, d as int))));
        }
        acc.set(s, nv);
        s += 1;
        proof {
            assert forall|j: int| 0 <= j < d implies (#[trigger] acc@[j]).v() == (if j < s {
                fadd(o[j].v(), fmul(c.v(), nshift(va, t as int, j, d as int)))
            } else {
                o[j].v()
            }) by {
                if j != si {
                }
            }
        }
    }
    // t <= s < d: no wrap.
    while s < d
        invariant
            t <= s <= d, t < d, d == a@.len(), acc@.len() == d, wfs(acc@), wfs(a@), c.wf(), unit ==> c.v() == 1,
            va == vals(a@), o.len() == d,
            forall|j: int| 0 <= j < d ==> (#[trigger] acc@[j]).v() == (if j < s {
                fadd(o[j].v(), fmul(c.v(), nshift(va, t as int, j, d as int)))
            } else {
                o[j].v()
            }),
        decreases d - s,
    {
        let y = if unit { a[s - t] } else { fr::mul(c, &a[s - t]) };
        let nv = fr::add(&acc[s], &y);
        proof {
            let av = va[s - t];
            lemma_fr_canon(a@[s - t]);
            if unit {
                lemma_fmul_one(av);
            }
            assert(y.v() == fmul(c.v(), av));
        }
        acc.set(s, nv);
        s += 1;
    }
}

/// Row `r` of `z(v)`: the `d` values `zrow(r, s)`. If `unit`, every value of `v` is 0 or 1.
fn row_eval(m: &Matrix, v: &Vec<Fr>, r: usize, unit: bool) -> (acc: Vec<Fr>)
    requires
        m.wf(), r < m.k, v@.len() >= 1, wfs(v@),
        unit ==> forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).v() == 0 || v@[i].v() == 1,
    ensures
        acc@.len() == m.d, wfs(acc@),
        forall|s: int| 0 <= s < m.d ==> (#[trigger] acc@[s]).v() == zrow(m.mv(), m.ell as nat, m.d as nat, vals(v@), r as int, s),
{
    let ghost mv = m.mv();
    let ghost vv = vals(v@);
    let ghost ell = m.ell as nat;
    let ghost dn = m.d as nat;
    let d = m.d;
    proof {
        lemma_mshape(m);
        lemma_vals_canon(v@);
    }
    let i0 = eidx(m, r, 0);
    let m0 = &m.entries[i0];
    let v0 = v[0];
    // acc = M_{r+1, 0} v_0.
    let mut acc: Vec<Fr> = Vec::with_capacity(d);
    let mut s: usize = 0;
    while s < d
        invariant
            s <= d, d == m.d, acc@.len() == s, wfs(acc@), m0@.len() == d, wfs(m0@), v0.wf(),
            vals(m0@) == ment(mv, ell, r as int, 0),
            forall|j: int| 0 <= j < s ==> (#[trigger] acc@[j]).v() == fmul(coef(vals(m0@), j), v0.v()),
        decreases d - s,
    {
        acc.push(fr::mul(&m0[s], &v0));
        s += 1;
    }
    let mut j: usize = 0;
    let mut base: usize = 1;
    proof {
        assert forall|s: int| 0 <= s < d implies (#[trigger] acc@[s]).v()
            == fadd(fmul(coef(ment(mv, ell, r as int, 0), s), coef(vv, 0)), fsum(j as nat, zcol(mv, ell, dn, vv, r as int, s))) by {
            lemma_canon_ops(coef(ment(mv, ell, r as int, 0), s), coef(vv, 0));
            lemma_fadd_zero(fmul(coef(ment(mv, ell, r as int, 0), s), coef(vv, 0)));
        }
    }
    while j < m.ell
        invariant
            m.wf(), r < m.k, j <= m.ell, d == m.d, acc@.len() == d, wfs(acc@), wfs(v@), mv == m.mv(), vv == vals(v@),
            ell == m.ell, dn == m.d, base == j * d + 1, mshape(mv, m.k as nat, ell, dn), cseq(vv),
            unit ==> forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).v() == 0 || v@[i].v() == 1,
            forall|s: int| 0 <= s < d ==> (#[trigger] acc@[s]).v()
                == fadd(fmul(coef(ment(mv, ell, r as int, 0), s), coef(vv, 0)), fsum(j as nat, zcol(mv, ell, dn, vv, r as int, s))),
        decreases m.ell - j,
    {
        let ia = eidx(m, r, j + 1);
        let a = &m.entries[ia];
        let ghost va = vals(a@);
        let ghost w = what(vv, j as int, dn);
        let ghost x0 = Seq::new(dn, |s: int| acc@[s].v());
        proof {
            assert((j + 1) * d <= m.ell * d) by (nonlinear_arith) requires j < m.ell;
            assert(base + d == (j + 1) * d + 1) by (nonlinear_arith) requires base == j * d + 1;
            assert forall|s: int| 0 <= s < d implies (#[trigger] acc@[s]).v() == fadd(x0[s], fsum(0, nterm(va, w, d as int, s))) by {
                lemma_fr_canon(acc@[s]);
                lemma_fadd_zero(x0[s]);
            }
        }
        let mut t: usize = 0;
        while t < d
            invariant
                t <= d, d == m.d, d == a@.len(), acc@.len() == d, wfs(acc@), wfs(a@), wfs(v@), va == vals(a@), vv == vals(v@),
                base == j * d + 1, base + d <= m.ell * m.d + 1, m.ell * m.d + m.d + 1 <= usize::MAX, dn == d, x0.len() == d,
                w == what(vv, j as int, dn), cseq(vv),
                unit ==> forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).v() == 0 || v@[i].v() == 1,
                forall|s: int| 0 <= s < d ==> (#[trigger] acc@[s]).v() == fadd(x0[s], fsum(t as nat, nterm(va, w, d as int, s))),
            decreases d - t,
        {
            let idx = base + t;
            let ghost old_acc = acc@;
            proof {
                assert(idx == j * d + t + 1);
                assert(coef(w, t as int) == vc(vv, j as int, t as int, dn));
            }
            if idx < v.len() && !fr::is_zero(&v[idx]) {
                let c = v[idx];
                add_shift(&mut acc, a, t, &c, unit);
                proof {
                    assert forall|s: int| 0 <= s < d implies (#[trigger] acc@[s]).v() == fadd(x0[s], fsum((t + 1) as nat, nterm(va, w, d as int, s))) by {
                        assert(nterm(va, w, d as int, s)(t as int) == fmul(c.v(), nshift(va, t as int, s, d as int)));
                        lemma_fadd_assoc(x0[s], fsum(t as nat, nterm(va, w, d as int, s)), nterm(va, w, d as int, s)(t as int));
                    }
                }
            } else {
                proof {
                    assert(coef(w, t as int) == 0);
                    assert forall|s: int| 0 <= s < d implies (#[trigger] acc@[s]).v() == fadd(x0[s], fsum((t + 1) as nat, nterm(va, w, d as int, s))) by {
                        lemma_fmul_zero(nshift(va, t as int, s, d as int));
                        lemma_fsum_canon(t as nat, nterm(va, w, d as int, s));
                        lemma_fadd_zero(fsum(t as nat, nterm(va, w, d as int, s)));
                    }
                }
            }
            t += 1;
        }
        proof {
            assert forall|s: int| 0 <= s < d implies (#[trigger] acc@[s]).v()
                == fadd(fmul(coef(ment(mv, ell, r as int, 0), s), coef(vv, 0)), fsum((j + 1) as nat, zcol(mv, ell, dn, vv, r as int, s))) by {
                assert(zcol(mv, ell, dn, vv, r as int, s)(j as int) == fsum(dn, nterm(va, w, d as int, s)));
                lemma_fadd_assoc(
                    fmul(coef(ment(mv, ell, r as int, 0), s), coef(vv, 0)),
                    fsum(j as nat, zcol(mv, ell, dn, vv, r as int, s)),
                    zcol(mv, ell, dn, vv, r as int, s)(j as int),
                );
            }
        }
        j += 1;
        base += d;
    }
    acc
}

/// `z(v)` as the `(k + 1) d` values `phi_e(v)`. If `unit`, every value of `v` is 0 or 1.
fn forms_core(m: &Matrix, v: &Vec<Fr>, unit: bool) -> (z: Vec<Fr>)
    requires
        m.wf(), v@.len() >= 1, wfs(v@),
        unit ==> forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).v() == 0 || v@[i].v() == 1,
    ensures
        wfs(z@), vals(z@) == zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, vals(v@)),
{
    let ghost zf = zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, vals(v@));
    let d = m.d;
    proof {
        assert(d <= (m.k + 1) * d) by (nonlinear_arith) requires d >= 1;
    }
    proof {
        assert(m.k + 1 <= (m.k + 1) * d) by (nonlinear_arith) requires d >= 1;
    }
    let mut z: Vec<Fr> = Vec::with_capacity((m.k + 1) * d);
    z.push(v[0]);
    let zero = fr::zero();
    let mut s: usize = 1;
    while s < d
        invariant
            1 <= s <= d, d == m.d, z@.len() == s, wfs(z@), wfs(v@), zero.wf(), zero.v() == 0, d <= (m.k + 1) * d,
            zf == zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, vals(v@)),
            forall|e: int| 0 <= e < s ==> (#[trigger] z@[e]).v() == zf[e],
        decreases d - s,
    {
        z.push(zero);
        s += 1;
    }
    let mut r: usize = 0;
    while r < m.k
        invariant
            m.wf(), r <= m.k, d == m.d, z@.len() == (r + 1) * d, wfs(z@), wfs(v@), v@.len() >= 1,
            unit ==> forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).v() == 0 || v@[i].v() == 1,
            zf == zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, vals(v@)),
            z@.len() <= zf.len(),
            forall|e: int| 0 <= e < z@.len() ==> (#[trigger] z@[e]).v() == zf[e],
        decreases m.k - r,
    {
        let row = row_eval(m, v, r, unit);
        let mut s: usize = 0;
        while s < d
            invariant
                s <= d, d == m.d, d >= 1, r < m.k, z@.len() == (r + 1) * d + s, wfs(z@), row@.len() == d, wfs(row@),
                zf == zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, vals(v@)),
                forall|j: int| 0 <= j < d ==> (#[trigger] row@[j]).v() == zrow(m.mv(), m.ell as nat, m.d as nat, vals(v@), r as int, j),
                z@.len() <= zf.len(),
                forall|e: int| 0 <= e < z@.len() ==> (#[trigger] z@[e]).v() == zf[e],
            decreases d - s,
        {
            proof {
                lemma_zforms_idx(m.mv(), m.k as nat, m.ell as nat, m.d as nat, vals(v@), r as int, s as int);
            }
            z.push(row[s]);
            s += 1;
        }
        proof {
            assert((r + 1) * d + d == (r + 2) * d) by (nonlinear_arith);
        }
        r += 1;
    }
    proof {
        assert(vals(z@) =~= zf);
    }
    z
}

/// `z(v)` for a field vector `v` (length `N + 1`): the `n = (k + 1) d` values `phi_e(v)`.
pub fn forms_eval(m: &Matrix, v: &Vec<Fr>) -> (z: Vec<Fr>)
    requires m.wf(), v@.len() >= 1, wfs(v@),
    ensures wfs(z@), vals(z@) == zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, vals(v@)),
{
    forms_core(m, v, false)
}

/// `z(w)` for a Boolean assignment `w` (length `N + 1`). It adds shifted
/// entries for the set bits and does no field multiplication in the columns `1..ell`.
pub fn forms_eval_bool(m: &Matrix, w: &Vec<bool>) -> (z: Vec<Fr>)
    requires m.wf(), w@.len() >= 1,
    ensures wfs(z@), vals(z@) == zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, bvals(w@)),
{
    let one = fr::one();
    let zero = fr::zero();
    let mut v: Vec<Fr> = Vec::with_capacity(w.len());
    let mut i: usize = 0;
    while i < w.len()
        invariant
            i <= w@.len(), v@.len() == i, wfs(v@), one.wf(), one.v() == 1, zero.wf(), zero.v() == 0,
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).v() == bvals(w@)[j],
        decreases w@.len() - i,
    {
        v.push(if w[i] { one } else { zero });
        i += 1;
    }
    proof {
        assert(vals(v@) =~= bvals(w@));
    }
    forms_core(m, &v, true)
}

/// `x^u` for `u < len`.
fn powers(x: &Fr, len: usize) -> (p: Vec<Fr>)
    requires x.wf(), len >= 1,
    ensures p@.len() == len, wfs(p@), forall|u: int| 0 <= u < len ==> (#[trigger] p@[u]).v() == fpow(x.v(), u as nat),
{
    let mut p: Vec<Fr> = Vec::with_capacity(len);
    let mut cur = fr::one();
    let mut u: usize = 0;
    proof {
        lemma_one_canon();
    }
    while u < len
        invariant
            u <= len, p@.len() == u, wfs(p@), x.wf(), cur.wf(), cur.v() == fpow(x.v(), u as nat),
            forall|j: int| 0 <= j < u ==> (#[trigger] p@[j]).v() == fpow(x.v(), j as nat),
        decreases len - u,
    {
        p.push(cur);
        cur = fr::mul(&cur, x);
        proof {
            lemma_fpow_succ(x.v(), u as nat);
        }
        u += 1;
    }
    p
}

/// Column `j + 1` of `z[x]`: the `d` values `zsc(j, t)`. For each row it
/// uses the prefix sums `S(u) = sum_{s < u} a_s x^s` and the sums
/// `T(t) = sum_{s < t} a_{s + d - t} x^s`, so `(a Y^t)(x) = x^t S(d - t) - T(t)`.
fn col_subst(m: &Matrix, j: usize, x: &Fr, xp: &Vec<Fr>) -> (out: Vec<Fr>)
    requires
        m.wf(), j < m.ell, x.wf(), xp@.len() == m.d + 1, wfs(xp@),
        forall|u: int| 0 <= u <= m.d ==> (#[trigger] xp@[u]).v() == fpow(x.v(), u as nat),
    ensures
        out@.len() == m.d, wfs(out@),
        forall|t: int| 0 <= t < m.d ==> (#[trigger] out@[t]).v()
            == zsc(m.mv(), m.k as nat, m.ell as nat, m.d as nat, x.v(), j as int, t),
{
    let ghost mv = m.mv();
    let ghost ell = m.ell as nat;
    let ghost dn = m.d as nat;
    let ghost xv = x.v();
    let d = m.d;
    let xd = xp[d];
    let mut out = zeros(d);
    let mut xr = xd;
    let mut r: usize = 0;
    proof {
        lemma_mshape(m);
        assert((0int + 1) * (d as int) == d as int) by (nonlinear_arith);
    }
    while r < m.k
        invariant
            m.wf(), j < m.ell, r <= m.k, d == m.d, x.wf(), xp@.len() == d + 1, wfs(xp@), out@.len() == d, wfs(out@),
            mv == m.mv(), ell == m.ell, dn == m.d, xv == x.v(), xd == xp@[d as int], xr.wf(),
            forall|u: int| 0 <= u <= m.d ==> (#[trigger] xp@[u]).v() == fpow(xv, u as nat),
            xr.v() == xblk(xv, dn, r as int),
            forall|t: int| 0 <= t < d ==> (#[trigger] out@[t]).v() == fsum(r as nat, zscterm(mv, ell, dn, xv, j as int, t)),
        decreases m.k - r,
    {
        let ia = eidx(m, r, j + 1);
        let a = &m.entries[ia];
        let ghost va = vals(a@);
        proof {
            lemma_vals_canon(a@);
        }
        // Prefix sums sp[u] = S(u).
        let mut sp: Vec<Fr> = Vec::with_capacity(d + 1);
        sp.push(fr::zero());
        let mut u: usize = 0;
        while u < d
            invariant
                u <= d, d == m.d, d == a@.len(), sp@.len() == u + 1, wfs(sp@), wfs(a@), wfs(xp@), xp@.len() == d + 1,
                va == vals(a@), xv == x.v(),
                forall|i: int| 0 <= i <= m.d ==> (#[trigger] xp@[i]).v() == fpow(xv, i as nat),
                forall|i: int| 0 <= i <= u ==> (#[trigger] sp@[i]).v() == fsum(i as nat, pxterm(va, xv)),
            decreases d - u,
        {
            let nx = fr::add(&sp[u], &fr::mul(&a[u], &xp[u]));
            sp.push(nx);
            u += 1;
        }
        let mut tt = fr::zero();
        let mut t: usize = 0;
        while t < d
            invariant
                t <= d, d == m.d, d == a@.len(), sp@.len() == d + 1, wfs(sp@), wfs(a@), wfs(xp@), xp@.len() == d + 1,
                out@.len() == d, wfs(out@), tt.wf(), xr.wf(), x.wf(), cseq(va),
                va == vals(a@), xv == x.v(), dn == d,
                va == ment(mv, ell, r as int, j as int + 1),
                xr.v() == xblk(xv, dn, r as int),
                forall|i: int| 0 <= i <= m.d ==> (#[trigger] xp@[i]).v() == fpow(xv, i as nat),
                forall|i: int| 0 <= i <= d ==> (#[trigger] sp@[i]).v() == fsum(i as nat, pxterm(va, xv)),
                tt.v() == fsum(t as nat, tterm(va, d as int, t as int, xv)),
                forall|i: int| 0 <= i < d ==> (#[trigger] out@[i]).v() == (if i < t {
                    fsum((r + 1) as nat, zscterm(mv, ell, dn, xv, j as int, i))
                } else {
                    fsum(r as nat, zscterm(mv, ell, dn, xv, j as int, i))
                }),
            decreases d - t,
        {
            let g = fr::sub(&fr::mul(&xp[t], &sp[d - t]), &tt);
            proof {
                lemma_shift_eval(va, dn, t as int, xv);
            }
            let o = fr::add(&out[t], &fr::mul(&xr, &g));
            out.set(t, o);
            let ghost t0 = t as int;
            tt = fr::add(&a[d - 1 - t], &fr::mul(x, &tt));
            proof {
                lemma_tterm_step(va, dn, t0, xv);
                lemma_fmul_comm(xv, fsum(t0 as nat, tterm(va, d as int, t0, xv)));
            }
            t += 1;
        }
        xr = fr::mul(&xr, &xd);
        proof {
            assert((r + 1) * d >= 0) by (nonlinear_arith);
            lemma_fpow_add(xv, ((r + 1) * d) as nat, dn);
            assert((r + 1) * d + d == (r + 2) * d) by (nonlinear_arith);
            assert(((r + 1) * d) as nat + dn == (((r + 1) + 1) * d) as nat);
        }
        r += 1;
    }
    out
}

/// The vector `z[x] = sum_e x^e phi_e` in `F_q^{N+1}`, with `N = n_vars`.
/// It satisfies `<z[x], v> = z(v)(x)` for every `v` in `F_q^{N+1}`.
pub fn forms_subst(m: &Matrix, x: &Fr, n_vars: usize) -> (z: Vec<Fr>)
    requires m.wf(), x.wf(), n_vars <= m.ell * m.d,
    ensures
        z@.len() == n_vars + 1, wfs(z@),
        vals(z@) == zsubst(m.mv(), m.k as nat, m.ell as nat, m.d as nat, x.v(), n_vars as nat),
        forall|v: Seq<int>| v.len() == n_vars + 1 && cseq(v) ==>
            #[trigger] dot(vals(z@), v) == peval(zforms(m.mv(), m.k as nat, m.ell as nat, m.d as nat, v), x.v()),
{
    let ghost mv = m.mv();
    let ghost ell = m.ell as nat;
    let ghost dn = m.d as nat;
    let ghost xv = x.v();
    let ghost zs = zsubst(mv, m.k as nat, ell, dn, xv, n_vars as nat);
    let d = m.d;
    let xp = powers(x, d + 1);
    let xd = xp[d];
    proof {
        lemma_mshape(m);
        assert((0int + 1) * (d as int) == d as int) by (nonlinear_arith);
    }
    // Coordinate 0: 1 + sum_r x^{(r+1) d} M_{r+1, 0}(x).
    let mut acc = fr::zero();
    let mut xr = xd;
    let mut r: usize = 0;
    while r < m.k
        invariant
            m.wf(), r <= m.k, d == m.d, x.wf(), xd.wf(), acc.wf(), xr.wf(), mv == m.mv(), ell == m.ell, dn == m.d, xv == x.v(),
            xd.v() == fpow(xv, dn),
            xr.v() == xblk(xv, dn, r as int),
            acc.v() == fsum(r as nat, zs0term(mv, ell, dn, xv)),
        decreases m.k - r,
    {
        let i0 = eidx(m, r, 0);
        let e = eval(&m.entries[i0], x);
        acc = fr::add(&acc, &fr::mul(&xr, &e));
        xr = fr::mul(&xr, &xd);
        proof {
            assert((r + 1) * d >= 0) by (nonlinear_arith);
            lemma_fpow_add(xv, ((r + 1) * d) as nat, dn);
            assert((r + 1) * d + d == (r + 2) * d) by (nonlinear_arith);
            assert(((r + 1) * d) as nat + dn == (((r + 1) + 1) * d) as nat);
        }
        r += 1;
    }
    let z0 = fr::add(&fr::one(), &acc);
    let mut z: Vec<Fr> = Vec::with_capacity(n_vars + 1);
    z.push(z0);
    // Coordinates j d + t + 1 for the columns j + 1 = 1..ell.
    let mut j: usize = 0;
    let mut base: usize = 0;
    while j < m.ell && base < n_vars
        invariant
            m.wf(), j <= m.ell, d == m.d, x.wf(), xp@.len() == d + 1, wfs(xp@), wfs(z@),
            mv == m.mv(), ell == m.ell, dn == m.d, xv == x.v(), n_vars <= m.ell * m.d,
            zs == zsubst(mv, m.k as nat, ell, dn, xv, n_vars as nat),
            forall|u: int| 0 <= u <= m.d ==> (#[trigger] xp@[u]).v() == fpow(xv, u as nat),
            base == j * d, base <= m.ell * m.d,
            z@.len() == (if base <= n_vars { base as int } else { n_vars as int }) + 1,
            forall|c: int| 0 <= c < z@.len() ==> (#[trigger] z@[c]).v() == zs[c],
        decreases m.ell - j,
    {
        let col = col_subst(m, j, x, &xp);
        let mut t: usize = 0;
        while t < d && base + t < n_vars
            invariant
                t <= d, d == m.d, base == j * d, j < m.ell, base < n_vars, base + t <= n_vars, wfs(z@),
                col@.len() == d, wfs(col@), z@.len() == base + t + 1, n_vars <= m.ell * m.d, m.ell * m.d + m.d + 1 <= usize::MAX,
                zs == zsubst(mv, m.k as nat, ell, dn, xv, n_vars as nat), dn == d, ell == m.ell,
                forall|i: int| 0 <= i < d ==> (#[trigger] col@[i]).v() == zsc(mv, m.k as nat, ell, dn, xv, j as int, i),
                forall|c: int| 0 <= c < z@.len() ==> (#[trigger] z@[c]).v() == zs[c],
            decreases d - t,
        {
            proof {
                lemma_fundamental_div_mod_converse(base + t, d as int, j as int, t as int);
            }
            z.push(col[t]);
            t += 1;
        }
        proof {
            assert(base + d == (j + 1) * d) by (nonlinear_arith) requires base == j * d;
            assert((j + 1) * d <= m.ell * m.d) by (nonlinear_arith) requires j < m.ell, d == m.d;
        }
        j += 1;
        base += d;
    }
    proof {
        assert(m.ell * m.d == j * d || base >= n_vars);
        assert(vals(z@) =~= zs);
        assert forall|v: Seq<int>| v.len() == n_vars + 1 && cseq(v) implies
            #[trigger] dot(vals(z@), v) == peval(zforms(mv, m.k as nat, ell, dn, v), xv) by {
            lemma_zsubst_dot(mv, m.k as nat, ell, dn, xv, n_vars as nat, v);
        }
    }
    z
}

} // verus!
