//! The radix-2 number-theoretic transform (NTT) over `F_q`.
//!
//! `fft` evaluates a polynomial at the powers of a root of unity. `ifft`
//! interpolates. `coset_fft` and `coset_ifft` do the same on a coset
//! `g <w>`. The transform is recursive and out of place: each level reads
//! the input with a stride and writes a contiguous block of the output,
//! then runs the butterflies in place. It costs `O(n log n)` field
//! operations and allocates the output and one twiddle table of `n / 2`.
use crate::field::fr;
use crate::field::fr::Fr;
use crate::math::modq::*;
use crate::math::ntt_spec::*;
use crate::math::poly::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

/// The values of a sequence of field elements.
pub open spec fn fvals(s: Seq<Fr>) -> Seq<int> {
    Seq::new(s.len(), |i: int| s[i].v())
}

/// Every element is well formed.
pub open spec fn all_wf(s: Seq<Fr>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).wf()
}

/// The values `s[off + stride i]` for `i < n`.
pub open spec fn strided(s: Seq<Fr>, off: int, stride: int, n: nat) -> Seq<int> {
    Seq::new(n, |i: int| s[off + stride * i].v())
}

pub proof fn lemma_fr_canon(x: Fr)
    ensures canon(x.v()),
{
    lemma_q_pos();
    vstd::arithmetic::div_mod::lemma_mod_bound(lval(x.l) * fr::rinv(), Q());
}

pub proof fn lemma_fvals_canon(s: Seq<Fr>)
    ensures canon_seq(fvals(s)),
{
    assert forall|i: int| 0 <= i < s.len() implies canon(#[trigger] fvals(s)[i]) by {
        lemma_fr_canon(s[i]);
    }
}

/// `n` copies of zero.
pub fn zero_vec(n: usize) -> (r: Vec<Fr>)
    ensures r.len() == n, all_wf(r@), forall|i: int| 0 <= i < n ==> (#[trigger] r[i]).v() == 0,
{
    let mut r: Vec<Fr> = Vec::with_capacity(n);
    let z = fr::zero();
    let mut i = 0;
    while i < n
        invariant i <= n, r.len() == i, z.wf(), z.v() == 0,
            forall|j: int| 0 <= j < i ==> (#[trigger] r[j]).wf() && r[j].v() == 0,
        decreases n - i,
    {
        r.push(z);
        i += 1;
    }
    r
}

/// The powers `w^j` for `j < n`.
pub fn powers(w: &Fr, n: usize) -> (r: Vec<Fr>)
    requires w.wf(),
    ensures
        r.len() == n,
        forall|j: int| 0 <= j < n ==> (#[trigger] r[j]).wf() && r[j].v() == fpow(w.v(), j as nat),
{
    let mut r: Vec<Fr> = Vec::with_capacity(n);
    let mut p = fr::one();
    let mut j = 0;
    proof { lemma_fpow_0_1(w.v()); }
    while j < n
        invariant
            j <= n, r.len() == j, w.wf(), p.wf(), p.v() == fpow(w.v(), j as nat),
            forall|i: int| 0 <= i < j ==> (#[trigger] r[i]).wf() && r[i].v() == fpow(w.v(), i as nat),
        decreases n - j,
    {
        r.push(p);
        let ghost pj = p.v();
        p = fr::mul(&p, w);
        proof {
            assert(fpow(w.v(), (j + 1) as nat) == fmul(w.v(), fpow(w.v(), j as nat)));
            lemma_fmul_comm(pj, w.v());
        }
        j += 1;
    }
    r
}

/// Multiplies entry `i` by `g^i`.
pub fn twist(a: &Vec<Fr>, g: &Fr) -> (r: Vec<Fr>)
    requires all_wf(a@), g.wf(),
    ensures
        r.len() == a.len(), all_wf(r@),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] r[i]).v() == fmul(a[i].v(), fpow(g.v(), i as nat)),
        forall|x: int| #[trigger] peval(fvals(r@), x) == peval(fvals(a@), fmul(g.v(), x)),
{
    let n = a.len();
    let mut r: Vec<Fr> = Vec::with_capacity(n);
    let mut p = fr::one();
    let mut i = 0;
    proof { lemma_fpow_0_1(g.v()); }
    while i < n
        invariant
            i <= n, n == a.len(), r.len() == i, all_wf(a@), g.wf(), p.wf(), p.v() == fpow(g.v(), i as nat),
            forall|j: int| 0 <= j < i ==> (#[trigger] r[j]).wf() && r[j].v() == fmul(a[j].v(), fpow(g.v(), j as nat)),
        decreases n - i,
    {
        r.push(fr::mul(&a[i], &p));
        let ghost pi = p.v();
        p = fr::mul(&p, g);
        proof {
            assert(fpow(g.v(), (i + 1) as nat) == fmul(g.v(), fpow(g.v(), i as nat)));
            lemma_fmul_comm(pi, g.v());
        }
        i += 1;
    }
    proof {
        assert forall|x: int| #[trigger] peval(fvals(r@), x) == peval(fvals(a@), fmul(g.v(), x)) by {
            lemma_peval_twist(fvals(a@), fvals(r@), g.v(), x);
        }
    }
    r
}

/// Multiplies every entry by `c`, in place.
pub fn scale_in_place(a: &mut Vec<Fr>, c: &Fr)
    requires all_wf(old(a)@), c.wf(),
    ensures
        final(a).len() == old(a).len(), all_wf(final(a)@),
        forall|i: int| 0 <= i < final(a).len() ==> (#[trigger] final(a)[i]).v() == fmul(c.v(), old(a)[i].v()),
        forall|x: int| #[trigger] peval(fvals(final(a)@), x) == fmul(c.v(), peval(fvals(old(a)@), x)),
{
    let n = a.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n, n == a.len(), c.wf(), old(a).len() == n,
            forall|j: int| 0 <= j < n ==> (#[trigger] old(a)[j]).wf(),
            forall|j: int| 0 <= j < i ==> (#[trigger] a[j]).wf() && a[j].v() == fmul(c.v(), old(a)[j].v()),
            forall|j: int| i <= j < n ==> #[trigger] a[j] == old(a)[j],
        decreases n - i,
    {
        let x = fr::mul(c, &a[i]);
        a.set(i, x);
        i += 1;
    }
    proof {
        assert forall|x: int| #[trigger] peval(fvals(a@), x) == fmul(c.v(), peval(fvals(old(a)@), x)) by {
            lemma_peval_scale(fvals(old(a)@), fvals(a@), c.v(), x);
        }
    }
}

/// The recursive transform. It writes `dft(s, u^stride)` of the strided
/// input `s = a[off + stride i]`, `i < n`, to `out[o .. o + n]`. Twiddle
/// `tw[j]` is `u^j`; this level uses `tw[j * stride]`.
#[verifier::loop_isolation(false)]
fn fft_rec(
    a: &Vec<Fr>,
    off: usize,
    stride: usize,
    n: usize,
    tw: &Vec<Fr>,
    out: &mut Vec<Fr>,
    o: usize,
    Ghost(u): Ghost<int>,
    Ghost(k): Ghost<nat>,
)
    requires
        n == p2(k), stride >= 1, off < stride, stride * n <= a.len(), all_wf(a@),
        o + n <= old(out).len(),
        n == 1 || stride * n <= 2 * tw.len(),
        forall|j: int| 0 <= j < tw.len() ==> (#[trigger] tw[j]).wf() && tw[j].v() == fpow(u, j as nat),
    ensures
        final(out).len() == old(out).len(),
        forall|p: int| 0 <= p < final(out).len() && !(o <= p < o + n) ==> #[trigger] final(out)[p] == old(out)[p],
        forall|p: int| o <= p < o + n ==> (#[trigger] final(out)[p]).wf()
            && final(out)[p].v() == dft(strided(a@, off as int, stride as int, n as nat), fpow(u, stride as nat))[p - o],
    decreases n,
{
    let ghost s = strided(a@, off as int, stride as int, n as nat);
    let ghost ur = fpow(u, stride as nat);
    if n == 1 {
        proof {
            assert(stride * n == stride) by (nonlinear_arith) requires n == 1;
            assert(off + stride * 0 == off);
        }
        out.set(o, a[off]);
    } else {
        let ghost k1 = (k - 1) as nat;
        let m = n / 2;
        proof {
            lemma_p2_pos(k);
            assert(n == 2 * p2(k1));
            assert(m == p2(k1));
            assert(stride * n == (2 * stride) * m) by (nonlinear_arith)
                requires n == 2 * m;
            assert(2 * stride <= stride * n) by (nonlinear_arith)
                requires n >= 2;
        }
        let s2 = 2 * stride;
        fft_rec(a, off, s2, m, tw, out, o, Ghost(u), Ghost(k1));
        fft_rec(a, off + stride, s2, m, tw, out, o + m, Ghost(u), Ghost(k1));
        let ghost mid = out@;
        let ghost ev = strided(a@, off as int, s2 as int, m as nat);
        let ghost od = strided(a@, (off + stride) as int, s2 as int, m as nat);
        let ghost u2 = fpow(u, s2 as nat);
        let ghost d = dft(s, ur);
        proof {
            assert(evens(s) =~= ev) by {
                assert forall|i: int| 0 <= i < m implies #[trigger] evens(s)[i] == ev[i] by {
                    assert(stride * (2 * i) == s2 * i) by (nonlinear_arith) requires s2 == 2 * stride;
                }
            }
            assert(odds(s) =~= od) by {
                assert forall|i: int| 0 <= i < m implies #[trigger] odds(s)[i] == od[i] by {
                    assert(stride * (2 * i + 1) == stride + s2 * i) by (nonlinear_arith) requires s2 == 2 * stride;
                }
            }
            lemma_fpow_add(u, stride as nat, stride as nat);
            assert(fmul(ur, ur) == u2);
            lemma_dft_len(ev, u2);
            lemma_dft_len(od, u2);
            lemma_dft_len(s, ur);
        }
        let mut j: usize = 0;
        while j < m
            invariant
                j <= m, out.len() == mid.len(),
                forall|p: int| 0 <= p < out.len() && !(o <= p < o + n) ==> #[trigger] out[p] == old(out)[p],
                forall|p: int| o + j <= p < o + m ==> #[trigger] out[p] == mid[p],
                forall|p: int| o + m + j <= p < o + n ==> #[trigger] out[p] == mid[p],
                forall|p: int| o <= p < o + j ==> (#[trigger] out[p]).wf() && out[p].v() == d[p - o],
                forall|p: int| o + m <= p < o + m + j ==> (#[trigger] out[p]).wf() && out[p].v() == d[p - o],
            decreases m - j,
        {
            proof {
                assert(j * stride < tw.len()) by (nonlinear_arith)
                    requires j < m, stride * n <= 2 * tw.len(), n == 2 * m, stride >= 1;
                lemma_fpow_mul(u, stride as nat, j as nat);
                lemma_mul_is_commutative(j as int, stride as int);
            }
            let t = fr::mul(&tw[j * stride], &out[o + m + j]);
            let e = out[o + j];
            proof {
                assert(mid[o + j as int].v() == dft(ev, u2)[j as int]);
                assert(mid[o + m + j as int].v() == dft(od, u2)[j as int]);
                assert(d[j as int] == fadd(e.v(), t.v()));
                assert(d[m + j as int] == fsub(e.v(), t.v()));
            }
            out.set(o + j, fr::add(&e, &t));
            out.set(o + m + j, fr::sub(&e, &t));
            j += 1;
        }
    }
}

/// The forward transform: `out[j] = a(w^j)` for a primitive `2^k`-th root `w`.
pub fn fft(a: &Vec<Fr>, w: &Fr, Ghost(k): Ghost<nat>) -> (out: Vec<Fr>)
    requires a.len() == p2(k), all_wf(a@), w.wf(), is_root(w.v(), k),
    ensures
        out.len() == a.len(), all_wf(out@),
        forall|j: int| 0 <= j < out.len() ==> #[trigger] out[j].v() == peval(fvals(a@), fpow(w.v(), j as nat)),
{
    let n = a.len();
    proof {
        if k > 0 {
            assert(n == 2 * p2((k - 1) as nat));
        }
    }
    let tw = powers(w, n / 2);
    let mut out = zero_vec(n);
    fft_rec(a, 0, 1, n, &tw, &mut out, 0, Ghost(w.v()), Ghost(k));
    proof {
        let s = strided(a@, 0, 1, n as nat);
        assert(s =~= fvals(a@));
        lemma_fpow_0_1(w.v());
        lemma_canon_mod(w.v());
        lemma_fvals_canon(a@);
        lemma_dft_eval(fvals(a@), w.v(), k);
        assert forall|j: int| 0 <= j < out.len() implies #[trigger] out[j].v() == peval(fvals(a@), fpow(w.v(), j as nat)) by {
            assert(out[j].v() == dft(s, w.v())[j - 0]);
        }
    }
    out
}

/// The raw inverse: `peval(out, w^j) == e[j]` for a primitive `2^k`-th root `w`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn ifft(e: &Vec<Fr>, w: &Fr, Ghost(k): Ghost<nat>) -> (out: Vec<Fr>)
    requires e.len() == p2(k), all_wf(e@), w.wf(), is_root(w.v(), k),
    ensures
        out.len() == e.len(), all_wf(out@),
        forall|j: int| 0 <= j < e.len() ==> #[trigger] peval(fvals(out@), fpow(w.v(), j as nat)) == e[j].v(),
{
    let n = e.len();
    proof {
        if k > 0 {
            assert(n == 2 * p2((k - 1) as nat));
        }
        lemma_root_nonzero(w.v(), k, 1);
    }
    let wi = fr::inverse(w);
    proof {
        lemma_fr_canon(wi);
        lemma_root_inv(w.v(), wi.v(), k);
        lemma_fmul_comm(w.v(), wi.v());
    }
    let tw = powers(&wi, n / 2);
    let mut out = zero_vec(n);
    fft_rec(e, 0, 1, n, &tw, &mut out, 0, Ghost(wi.v()), Ghost(k));
    let ghost raw = out@;
    let nf = fr::from_u64(n as u64);
    proof {
        lemma_q_pos();
        lemma_p2_pos(k);
        assert(n < Q());
        lemma_small_mod(n as nat, Q() as nat);
    }
    let ni = fr::inverse(&nf);
    scale_in_place(&mut out, &ni);
    proof {
        let s = strided(e@, 0, 1, n as nat);
        assert(s =~= fvals(e@));
        lemma_fpow_0_1(wi.v());
        lemma_canon_mod(wi.v());
        lemma_fvals_canon(e@);
        lemma_fr_canon(*w);
        lemma_dft_inv(fvals(e@), wi.v(), w.v(), k);
        lemma_dft_len(s, wi.v());
        assert(fvals(raw) =~= dft(s, wi.v())) by {
            assert forall|j: int| 0 <= j < n implies #[trigger] fvals(raw)[j] == dft(s, wi.v())[j] by {
                assert(raw[j].v() == dft(s, wi.v())[j - 0]);
            }
        }
        assert forall|j: int| 0 <= j < e.len() implies #[trigger] peval(fvals(out@), fpow(w.v(), j as nat)) == e[j].v() by {
            let x = fpow(w.v(), j as nat);
            assert(peval(fvals(out@), x) == fmul(ni.v(), peval(fvals(raw), x)));
            assert(peval(fvals(raw), x) == fmul(n as int, e[j].v()));
            lemma_fmul_assoc(ni.v(), n as int, e[j].v());
            lemma_fmod(n as int, ni.v());
            lemma_fmul_comm(n as int, ni.v());
            lemma_fr_canon(e[j]);
            lemma_fmul_one(e[j].v());
        }
    }
    out
}

/// The transform on a coset: `out[j] = a(g w^j)`.
pub fn coset_fft(a: &Vec<Fr>, w: &Fr, g: &Fr, Ghost(k): Ghost<nat>) -> (out: Vec<Fr>)
    requires a.len() == p2(k), all_wf(a@), w.wf(), g.wf(), is_root(w.v(), k),
    ensures
        out.len() == a.len(), all_wf(out@),
        forall|j: int| 0 <= j < out.len() ==> #[trigger] out[j].v() == peval(fvals(a@), fmul(g.v(), fpow(w.v(), j as nat))),
{
    let b = twist(a, g);
    let out = fft(&b, w, Ghost(k));
    out
}

/// The inverse on a coset: `peval(out, g w^j) == e[j]` for nonzero `g`.
pub fn coset_ifft(e: &Vec<Fr>, w: &Fr, g: &Fr, Ghost(k): Ghost<nat>) -> (out: Vec<Fr>)
    requires e.len() == p2(k), all_wf(e@), w.wf(), g.wf(), g.v() != 0, is_root(w.v(), k),
    ensures
        out.len() == e.len(), all_wf(out@),
        forall|j: int| 0 <= j < e.len() ==> #[trigger] peval(fvals(out@), fmul(g.v(), fpow(w.v(), j as nat))) == e[j].v(),
{
    let q = ifft(e, w, Ghost(k));
    let gi = fr::inverse(g);
    let out = twist(&q, &gi);
    proof {
        assert forall|j: int| 0 <= j < e.len() implies #[trigger] peval(fvals(out@), fmul(g.v(), fpow(w.v(), j as nat))) == e[j].v() by {
            let x = fpow(w.v(), j as nat);
            lemma_fmul_assoc(gi.v(), g.v(), x);
            lemma_fmul_comm(gi.v(), g.v());
            lemma_fpow_canon(w.v(), j as nat);
            lemma_fmul_one(x);
        }
    }
    out
}

/// The low `bits` bits of `i`, reversed.
pub fn bitrev(i: usize, bits: usize) -> (r: usize)
    requires p2(bits as nat) <= usize::MAX,
    ensures r == spec_bitrev(i as nat, bits as nat), r < p2(bits as nat),
{
    let mut r: usize = 0;
    let mut x: usize = i;
    let mut b: usize = 0;
    proof { assert(p2(0) == 1); }
    while b < bits
        invariant
            b <= bits, p2(bits as nat) <= usize::MAX,
            r == spec_bitrev(i as nat, b as nat), r < p2(b as nat), x == i as nat / p2(b as nat),
        decreases bits - b,
    {
        proof {
            lemma_bitrev_step(i as nat, b as nat);
            lemma_p2_mono((b + 1) as nat, bits as nat);
            lemma_p2_pos(b as nat);
            lemma_div_denominator(i as int, p2(b as nat) as int, 2);
            lemma_mul_is_commutative(p2(b as nat) as int, 2);
        }
        r = 2 * r + x % 2;
        x = x / 2;
        b += 1;
    }
    r
}

/// Bit reversal is an involution on `[0, 2^bits)`; so it is a bijection.
pub proof fn lemma_bitrev_involution(i: nat, bits: nat)
    requires i < p2(bits),
    ensures spec_bitrev(i, bits) < p2(bits), spec_bitrev(spec_bitrev(i, bits), bits) == i,
{
    lemma_bitrev_bound(i, bits);
    lemma_bitrev_inv(i, bits);
}

} // verus!
