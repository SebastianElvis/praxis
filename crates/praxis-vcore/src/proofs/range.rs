//! Lemma 5.5 (search range): for the centered sampler, `|r(x) - c_x| <= B`.
//! Lean: Praxis/Proofs/Decryption/Range.lean. Paper: Lemma 5.5, Appendix B.1.
use crate::spec::alg::*;
use crate::spec::dec::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::sampler::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `isum(s) = s[0] + isum(s without s[0])`.
pub proof fn lemma_isum_first(s: Seq<int>)
    requires s.len() > 0,
    ensures isum(s) == s[0] + isum(s.drop_first()),
    decreases s.len(),
{
    if s.len() > 1 {
        let t = s.drop_last();
        lemma_isum_first(t);
        assert(t.drop_first() =~= s.drop_first().drop_last());
        assert(s.drop_first().last() == s.last());
        assert(isum(s.drop_first()) == isum(s.drop_first().drop_last()) + s.drop_first().last());
    } else {
        assert(s.drop_first().len() == 0);
        assert(s.drop_last().len() == 0);
        assert(isum(s.drop_last()) == 0);
        assert(isum(s.drop_first()) == 0);
    }
}

/// Bounds on the sums of the draws `a` and of the Boolean `b`:
/// `0 <= sum a_i b_i <= sum a_i <= len (g + 1)` and `0 <= sum b_i <= len`.
pub proof fn lemma_draw_sums(g: int, a: Seq<int>, b: Seq<int>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> 2 <= #[trigger] a[i] <= g + 1,
        forall|i: int| 0 <= i < b.len() ==> #[trigger] b[i] == 0 || b[i] == 1,
    ensures
        0 <= isum(Seq::new(a.len(), |i: int| b[i] * a[i])) <= isum(a),
        isum(a) <= a.len() * (g + 1),
        0 <= isum(b) <= b.len(),
    decreases a.len(),
{
    let c = Seq::new(a.len(), |i: int| b[i] * a[i]);
    if a.len() > 0 {
        let n1 = (a.len() - 1) as int;
        let a1 = a.drop_last();
        let b1 = b.drop_last();
        lemma_draw_sums(g, a1, b1);
        assert(c.drop_last() =~= Seq::new(a1.len(), |i: int| b1[i] * a1[i]));
        assert(0 <= b[n1] * a[n1] <= a[n1]) by (nonlinear_arith)
            requires b[n1] == 0 || b[n1] == 1, a[n1] >= 2;
        assert(a1.len() * (g + 1) + (g + 1) == a.len() * (g + 1)) by (nonlinear_arith)
            requires a1.len() + 1 == a.len();
    }
}

/// The search target is the sum of the draw terms and the rounding.
proof fn lemma_target_bound(n: int, g: int, r_star: int, s: int, xx: int, w: int)
    requires
        n >= 1, g >= 1,
        2 <= r_star <= g + 1,
        0 <= xx <= s, s <= n * (g + 1),
        0 <= w <= n,
    ensures
        ({
            let t = r_star - s / 2 + xx - ((g + 3) * (2 + 2 * w - n)) / 4;
            -((n + 1) * (g + 1)) <= t <= (n + 1) * (g + 1)
        }),
{
    let pp = (g + 3) * (2 + 2 * w - n);
    lemma_fundamental_div_mod(s, 2);
    lemma_mod_pos_bound(s, 2);
    lemma_fundamental_div_mod(pp, 4);
    lemma_mod_bound(pp, 4);
    let s2 = s / 2;
    let p4 = pp / 4;
    let gn = g * n;
    assert(pp == 2 * g + 6 - gn - 3 * n + 2 * ((g + 3) * w)) by (nonlinear_arith)
        requires pp == (g + 3) * (2 + 2 * w - n), gn == g * n;
    assert(0 <= (g + 3) * w <= g * n + 3 * n) by (nonlinear_arith)
        requires 0 <= w <= n, g >= 1;
    assert(s <= gn + n) by (nonlinear_arith) requires s <= n * (g + 1), gn == g * n;
    assert((n + 1) * (g + 1) == gn + n + g + 1) by (nonlinear_arith) requires gn == g * n;
    assert(gn >= n) by (nonlinear_arith) requires g >= 1, n >= 1, gn == g * n;
}

/// Lemma 5.5, Rust's draws: `|r(x) - c_x| <= B` for every draw of the
/// centered sampler and every Boolean `x` with `x_0 = 1`.
pub proof fn lemma_search_range_rust(p: SpecParams, x: Seq<int>, r_star: int, xs: Seq<int>)
    requires
        p.g >= 1,
        p.n_vars >= 1,
        x.len() == p.n_vars + 1,
        x[0] == 1,
        forall|i: int| 1 <= i <= p.n_vars ==> #[trigger] x[i] == 0 || x[i] == 1,
        rust_draws_wf(p, r_star, xs),
    ensures
        abs(search_target(p, x, rust_sample_r(p, r_star, xs))) <= t_bound(p),
{
    let r = rust_sample_r(p, r_star, xs);
    let n = p.n_vars as int;
    let xb = x.skip(1);
    assert forall|i: int| 0 <= i < xb.len() implies #[trigger] xb[i] == 0 || xb[i] == 1 by {
        assert(xb[i] == x[i + 1]);
    }
    lemma_draw_sums(p.g as int, xs, xb);
    let prod = Seq::new(x.len(), |i: int| x[i] * r[i]);
    lemma_isum_first(prod);
    let cc = Seq::new(xs.len(), |i: int| xb[i] * xs[i]);
    assert(prod.drop_first() =~= cc);
    assert(r[0] == center_a(p) + r_star - isum(xs) / 2);
    assert(prod[0] == r[0]);
    assert(r_of(x, r) == r[0] + isum(cc));
    lemma_target_bound(n, p.g as int, r_star, isum(xs), isum(cc), wt(x));
}

/// Lemma 5.5, Lean's draws: `|r(x) - c_x| <= B` for every draw `(w1, w2)` of
/// the centered sampler (`centered_z`). Lean: `Praxis.Proofs.Decryption.range`.
pub proof fn lemma_search_range(p: SpecParams, x: Seq<int>, w1: int, w2: Seq<int>)
    requires
        p.g >= 1,
        p.n_vars >= 1,
        x.len() == p.n_vars + 1,
        x[0] == 1,
        forall|i: int| 1 <= i <= p.n_vars ==> #[trigger] x[i] == 0 || x[i] == 1,
        grid_sample_wf(p, w1, w2),
    ensures
        abs(search_target(p, x, centered_z(p, w1, w2))) <= t_bound(p),
{
    lemma_sampler_map(p, w1, w2);
    lemma_search_range_rust(p, x, 2 + w1, Seq::new(p.n_vars, |i: int| 2 + w2[i]));
}

/// Lemma 5.5 for a witness.
pub proof fn lemma_search_range_witness(p: SpecParams, s: SpecSystem, x: Seq<int>, w1: int, w2: Seq<int>)
    requires
        lean_valid(p),
        is_witness(p, s, x),
        grid_sample_wf(p, w1, w2),
    ensures
        abs(search_target(p, x, centered_z(p, w1, w2))) <= t_bound(p),
{
    lemma_search_range(p, x, w1, w2);
}

} // verus!
