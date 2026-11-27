//! Verified arithmetic in the extension field `F_{q^n} = F_q[T]/(T^n - c0)`
//! (Section 5.1).
//!
//! An element is a `Vec<Fr>` of coefficients (index = degree). The view of
//! a vector is `vals(v@)`, the `Seq<int>` of its values. The specs are in
//! `math/ext_spec.rs`. Products use schoolbook multiplication.
//! The Frobenius power `sigma^j` is `subst_scale(a, omega^j)`;
//! `lemma_emul_psubst` proves that it respects products.
use crate::field::fr::{self, Fr};
use crate::math::ext_spec::*;
use crate::math::modq::*;
use crate::math::poly::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// The values of a sequence of field elements.
pub open spec fn vals(s: Seq<Fr>) -> Seq<int> {
    Seq::new(s.len(), |i: int| s[i].v())
}

/// Every element of `s` is well formed.
pub open spec fn wfs(s: Seq<Fr>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].wf()
}

/// The value of a field element is canonical.
pub proof fn lemma_fr_canon(a: Fr)
    ensures canon(a.v()),
{
    lemma_q_pos();
    lemma_mod_bound(lval(a.l) * fr::rinv(), Q());
}

/// The values of a sequence are canonical.
pub proof fn lemma_vals_canon(s: Seq<Fr>)
    ensures cseq(vals(s)),
{
    assert forall|i: int| 0 <= i < s.len() implies canon(#[trigger] vals(s)[i]) by {
        lemma_fr_canon(s[i]);
    }
}

/// A vector of `n` zeros.
pub fn zeros(n: usize) -> (r: Vec<Fr>)
    ensures r.len() == n, wfs(r@), forall|i: int| 0 <= i < n ==> (#[trigger] r@[i]).v() == 0,
{
    let z = fr::zero();
    let mut r: Vec<Fr> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, r.len() == i, z.wf(), z.v() == 0,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == z,
        decreases n - i,
    {
        r.push(z);
        i += 1;
    }
    r
}

/// The full product of two polynomials (no reduction), by schoolbook
/// multiplication. The result has length `a.len() + b.len() - 1`.
pub fn mul_full(a: &Vec<Fr>, b: &Vec<Fr>) -> (r: Vec<Fr>)
    requires wfs(a@), wfs(b@), a.len() + b.len() <= usize::MAX,
    ensures wfs(r@), vals(r@) == pmul(vals(a@), vals(b@)),
{
    let ghost va = vals(a@);
    let ghost vb = vals(b@);
    if a.len() == 0 || b.len() == 0 {
        let r: Vec<Fr> = Vec::new();
        assert(vals(r@) =~= pmul(va, vb));
        return r;
    }
    let len = a.len() + b.len() - 1;
    let mut out = zeros(len);
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(), out.len() == len, len == a.len() + b.len() - 1, wfs(out@), wfs(a@), wfs(b@),
            va == vals(a@), vb == vals(b@),
            forall|k: int| 0 <= k < len ==> (#[trigger] out@[k]).v() == fsum(i as nat, pterm(va, vb, k)),
        decreases a.len() - i,
    {
        let ai = a[i];
        let mut j: usize = 0;
        while j < b.len()
            invariant
                i < a.len(), j <= b.len(), out.len() == len, len == a.len() + b.len() - 1,
                wfs(out@), wfs(a@), wfs(b@), ai == a@[i as int], va == vals(a@), vb == vals(b@),
                forall|k: int| 0 <= k < len ==> (#[trigger] out@[k]).v() == (if i <= k < i + j {
                    fadd(fsum(i as nat, pterm(va, vb, k)), pterm(va, vb, k)(i as int))
                } else {
                    fsum(i as nat, pterm(va, vb, k))
                }),
            decreases b.len() - j,
        {
            let t = fr::mul(&ai, &b[j]);
            let s = fr::add(&out[i + j], &t);
            out.set(i + j, s);
            j += 1;
        }
        proof {
            assert forall|k: int| 0 <= k < len implies (#[trigger] out@[k]).v() == fsum((i + 1) as nat, pterm(va, vb, k)) by {
                lemma_fsum_canon(i as nat, pterm(va, vb, k));
                if !(i <= k < i + b.len()) {
                    lemma_fmul_zero(coef(va, i as int));
                    lemma_fadd_zero(fsum(i as nat, pterm(va, vb, k)));
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < len implies #[trigger] vals(out@)[k] == pmul(va, vb)[k] by {
            lemma_pmul_coef_rows(va, vb, k);
        }
        assert(vals(out@) =~= pmul(va, vb));
    }
    out
}

/// Reduce `f` modulo `T^n - c0`: coefficient `e` is `sum_m c0^m f[m n + e]`.
pub fn reduce(f: &Vec<Fr>, n: usize, c0: &Fr) -> (r: Vec<Fr>)
    requires wfs(f@), n >= 1, c0.wf(), f.len() + n <= usize::MAX,
    ensures wfs(r@), r.len() == n, vals(r@) == preduce(vals(f@), n as nat, c0.v()),
{
    let ghost vf = vals(f@);
    let ghost c = c0.v();
    let mut out = zeros(n);
    let mut scale = fr::one();
    let mut base: usize = 0;
    let ghost mut m: int = 0;
    proof {
        assert forall|e: int| 0 <= e < n implies (#[trigger] out@[e]).v() == fsum(0, rterm(vf, n as int, c, e)) by {}
    }
    while base < f.len()
        invariant
            out.len() == n, wfs(out@), wfs(f@), scale.wf(), c0.wf(), n >= 1, f.len() + n <= usize::MAX,
            vf == vals(f@), c == c0.v(), 0 <= m <= f.len(), base == m * n,
            scale.v() == fpow(c, m as nat),
            forall|e: int| 0 <= e < n ==> (#[trigger] out@[e]).v() == fsum(m as nat, rterm(vf, n as int, c, e)),
        decreases f.len() - m,
    {
        let end = if f.len() - base < n { f.len() - base } else { n };
        let mut e: usize = 0;
        while e < end
            invariant
                out.len() == n, wfs(out@), wfs(f@), scale.wf(), end <= n, base + end <= f.len(),
                vf == vals(f@), c == c0.v(), 0 <= m, base == m * n, scale.v() == fpow(c, m as nat), e <= end,
                forall|j: int| 0 <= j < n ==> (#[trigger] out@[j]).v() == (if j < e {
                    fadd(fsum(m as nat, rterm(vf, n as int, c, j)), rterm(vf, n as int, c, j)(m))
                } else {
                    fsum(m as nat, rterm(vf, n as int, c, j))
                }),
            decreases end - e,
        {
            let t = fr::mul(&scale, &f[base + e]);
            let s = fr::add(&out[e], &t);
            out.set(e, s);
            e += 1;
        }
        proof {
            assert forall|j: int| 0 <= j < n implies (#[trigger] out@[j]).v() == fsum((m + 1) as nat, rterm(vf, n as int, c, j)) by {
                assert((m + 1) as nat - 1 == m as nat);
                if j >= end {
                    lemma_fsum_canon(m as nat, rterm(vf, n as int, c, j));
                    lemma_fmul_zero(fpow(c, m as nat));
                    lemma_fadd_zero(fsum(m as nat, rterm(vf, n as int, c, j)));
                }
            }
            assert(m <= base) by (nonlinear_arith) requires base == m * n, n >= 1, m >= 0;
            assert(base + n == (m + 1) * n) by (nonlinear_arith) requires base == m * n;
        }
        scale = fr::mul(&scale, c0);
        proof {
            lemma_fpow_succ(c, m as nat);
            m = m + 1;
        }
        base += n;
    }
    proof {
        let len = f.len();
        assert forall|e: int| 0 <= e < n implies #[trigger] vals(out@)[e] == preduce(vf, n as nat, c)[e] by {
            assert forall|j: int| m <= j < len implies #[trigger] rterm(vf, n as int, c, e)(j) == 0 by {
                assert(j * n >= m * n) by (nonlinear_arith) requires j >= m, n >= 0;
                lemma_fmul_zero(fpow(c, j as nat));
            }
            lemma_fsum_tail_zero(m as nat, len as nat, rterm(vf, n as int, c, e));
        }
        assert(vals(out@) =~= preduce(vf, n as nat, c));
    }
    out
}

/// The product `a b` in `F_q[T]/(T^n - c0)`.
pub fn mul(a: &Vec<Fr>, b: &Vec<Fr>, n: usize, c0: &Fr) -> (r: Vec<Fr>)
    requires wfs(a@), wfs(b@), c0.wf(), n >= 1, a.len() + b.len() + n <= usize::MAX,
    ensures wfs(r@), r.len() == n, vals(r@) == emul(vals(a@), vals(b@), n as nat, c0.v()),
{
    let f = mul_full(a, b);
    assert(f.len() == vals(f@).len());
    reduce(&f, n, c0)
}

/// `a(x T)`: coefficient `e` times `x^e`.
pub fn subst_scale(a: &Vec<Fr>, x: &Fr) -> (r: Vec<Fr>)
    requires wfs(a@), x.wf(),
    ensures wfs(r@), vals(r@) == psubst(vals(a@), x.v()),
{
    let ghost va = vals(a@);
    let mut out: Vec<Fr> = Vec::with_capacity(a.len());
    let mut p = fr::one();
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(), out.len() == i, wfs(out@), wfs(a@), x.wf(), p.wf(), va == vals(a@),
            p.v() == fpow(x.v(), i as nat),
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]).v() == fmul(va[j], fpow(x.v(), j as nat)),
        decreases a.len() - i,
    {
        out.push(fr::mul(&a[i], &p));
        p = fr::mul(&p, x);
        proof {
            lemma_fpow_succ(x.v(), i as nat);
        }
        i += 1;
    }
    assert(vals(out@) =~= psubst(va, x.v()));
    out
}

/// Evaluate `a` at `x` by Horner's rule.
pub fn eval(a: &Vec<Fr>, x: &Fr) -> (r: Fr)
    requires wfs(a@), x.wf(),
    ensures r.wf(), r.v() == peval(vals(a@), x.v()),
{
    let ghost va = vals(a@);
    let mut acc = fr::zero();
    let mut i: usize = a.len();
    proof {
        assert(va.subrange(a.len() as int, a.len() as int).len() == 0);
    }
    while i > 0
        invariant
            i <= a.len(), wfs(a@), x.wf(), acc.wf(), va == vals(a@),
            acc.v() == peval(va.subrange(i as int, a.len() as int), x.v()),
        decreases i,
    {
        i -= 1;
        let t = fr::mul(&acc, x);
        acc = fr::add(&t, &a[i]);
        proof {
            let s = va.subrange(i as int, a.len() as int);
            lemma_vals_canon(a@);
            assert(cseq(s));
            lemma_peval_cons(s, x.v());
            assert(s.subrange(1, s.len() as int) =~= va.subrange(i + 1, a.len() as int));
        }
    }
    assert(va.subrange(0, a.len() as int) =~= va);
    acc
}

/// Exact division of `f` (degree at most `2n - 2`) by `P(T) = T^n - c0`.
/// Returns the quotient (length `n - 1`), or `None` if `P` does not divide `f`.
pub fn div_exact_p(f: &Vec<Fr>, n: usize, c0: &Fr) -> (r: Option<Vec<Fr>>)
    requires wfs(f@), c0.wf(), n >= 1, f.len() + 1 <= 2 * n, 2 * n <= usize::MAX,
    ensures
        r.is_some() == pdivides(vals(f@), n as nat, c0.v()),
        match r {
            Some(q) => wfs(q@) && q.len() == n - 1 && vals(q@) == dquot(vals(f@), n as nat)
                && peq(vals(f@), pmul(vals(q@), ppoly(n as nat, c0.v()))),
            None => true,
        },
{
    let ghost vf = vals(f@);
    let ghost c = c0.v();
    let z = fr::zero();
    // f = Q (T^n - c0) with deg Q <= n - 2 gives Q_e = f_{e+n} and f_e = -c0 Q_e.
    let mut q: Vec<Fr> = Vec::with_capacity(n - 1);
    let mut e: usize = 0;
    while e < n - 1
        invariant
            e <= n - 1, q.len() == e, wfs(q@), wfs(f@), z.wf(), z.v() == 0, vf == vals(f@), 2 * n <= usize::MAX,
            forall|j: int| 0 <= j < e ==> (#[trigger] q@[j]).v() == coef(vf, j + n),
        decreases n - 1 - e,
    {
        let idx = e + n;
        if idx < f.len() {
            q.push(f[idx]);
        } else {
            q.push(z);
        }
        e += 1;
    }
    assert(vals(q@) =~= dquot(vf, n as nat));
    let mut e: usize = 0;
    while e < n
        invariant
            e <= n, q.len() == n - 1, wfs(q@), wfs(f@), c0.wf(), z.wf(), z.v() == 0, f.len() + 1 <= 2 * n,
            vf == vals(f@), c == c0.v(),
            forall|j: int| 0 <= j < n - 1 ==> (#[trigger] q@[j]).v() == coef(vf, j + n),
            forall|j: int| 0 <= j < e ==> #[trigger] dterm(vf, n as nat, c, j) == 0,
        decreases n - e,
    {
        let fe = if e < f.len() { f[e] } else { z };
        let qe = if e < n - 1 { q[e] } else { z };
        assert(fe.v() == coef(vf, e as int));
        assert(qe.v() == coef(dquot(vf, n as nat), e as int)) by {
            if e < n - 1 {
                assert(q@[e as int].v() == coef(vf, e + n));
            }
        }
        let cq = fr::mul(c0, &qe);
        let t = fr::add(&fe, &cq);
        assert(t.v() == dterm(vf, n as nat, c, e as int));
        if !fr::is_zero(&t) {
            proof {
                lemma_vals_canon(f@);
                lemma_fr_canon(*c0);
                lemma_div_none(vf, n as nat, c, e as int);
            }
            return None;
        }
        let ghost e0 = e as int;
        assert(dterm(vf, n as nat, c, e0) == 0);
        e += 1;
        assert forall|j: int| 0 <= j < e implies #[trigger] dterm(vf, n as nat, c, j) == 0 by {
            if j < e0 {
            } else {
                assert(j == e0);
            }
        }
    }
    proof {
        lemma_vals_canon(f@);
        lemma_fr_canon(*c0);
        lemma_div_iff(vf, n as nat, c);
        lemma_div_sound(vf, n as nat, c);
    }
    assert(vals(q@) =~= dquot(vf, n as nat));
    Some(q)
}

} // verus!
