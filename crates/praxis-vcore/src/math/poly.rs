//! Sums over sequences and polynomials over `F_q`, as `Seq<int>` of
//! coefficients (index = degree). Values are reduced mod q.
use super::modq::*;
use vstd::prelude::*;

verus! {

/// `sum_{i < s.len()} s[i]` mod q.
pub open spec fn ssum(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { fadd(ssum(s.drop_last()), s.last()) }
}

/// `sum_{i < n} f(i)` mod q.
pub open spec fn fsum(n: nat, f: spec_fn(int) -> int) -> int
    decreases n,
{
    if n == 0 { 0 } else { fadd(fsum((n - 1) as nat, f), f(n - 1)) }
}

/// `p(x) = sum_i p[i] x^i` mod q.
pub open spec fn peval(p: Seq<int>, x: int) -> int {
    fsum(p.len(), |i: int| fmul(p[i], fpow(x, i as nat)))
}

/// Coefficient `i` of `p` (0 outside the sequence).
pub open spec fn coef(p: Seq<int>, i: int) -> int {
    if 0 <= i < p.len() { p[i] } else { 0 }
}

/// The product of two polynomials, of length `a.len() + b.len() - 1`
/// (empty if either is empty).
pub open spec fn pmul(a: Seq<int>, b: Seq<int>) -> Seq<int> {
    if a.len() == 0 || b.len() == 0 {
        Seq::empty()
    } else {
        Seq::new((a.len() + b.len() - 1) as nat, |k: int| fsum((k + 1) as nat, |i: int| fmul(coef(a, i), coef(b, k - i))))
    }
}

pub proof fn lemma_fsum_canon(n: nat, f: spec_fn(int) -> int)
    ensures canon(fsum(n, f)),
    decreases n,
{
    lemma_q_pos();
    if n > 0 {
        lemma_fsum_canon((n - 1) as nat, f);
        lemma_canon_ops(fsum((n - 1) as nat, f), f(n - 1));
    } else {
        assert(canon(0));
    }
}

/// Sums depend only on the values of `f` below `n`.
pub proof fn lemma_fsum_ext(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures fsum(n, f) == fsum(n, g),
    decreases n,
{
    if n > 0 {
        lemma_fsum_ext((n - 1) as nat, f, g);
    }
}

} // verus!
