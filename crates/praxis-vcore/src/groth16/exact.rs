//! Lemma 1 of `praxis-groth16/DESIGN.md` (sections 2.3 and 2.4), over `int`.
//!
//! One relation `i` has the integer `E_i = S_i - k_i p`. Its mod-q
//! constraint says `q | E_i`. A group of relations has one more
//! constraint `G - j M = 0` in `F_q`, with `M = 2^mu`. The lemmas below
//! show that these constraints and the bounds force every `E_i = 0`.
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// `sum_i x_i 2^(s_i)`: the shifted group sum (DESIGN 2.4).
pub open spec fn wsum(x: Seq<int>, s: Seq<nat>) -> int
    decreases x.len(),
{
    if x.len() == 0 || s.len() == 0 {
        0
    } else {
        x[0] * pow2(s[0]) + wsum(x.skip(1), s.skip(1))
    }
}

/// `sum_i x_i`.
pub open spec fn isum(x: Seq<int>) -> int
    decreases x.len(),
{
    if x.len() == 0 { 0 } else { isum(x.drop_last()) + x.last() }
}

/// The shifts separate the bounds (DESIGN 2.4): each `Lambda_i >= 0`, and
/// `s_i <= s_(i+1)` and `2^(s_(i+1) - s_i) > Lambda_i` for `i < n - 1`.
pub open spec fn separated(lam: Seq<int>, s: Seq<nat>) -> bool {
    &&& lam.len() == s.len()
    &&& forall|i: int| 0 <= i < lam.len() ==> 0 <= #[trigger] lam[i]
    &&& forall|i: int| 0 <= i && i + 1 < lam.len() ==> #[trigger] sep_step(lam, s, i)
}

/// One step of `separated`: `s_i <= s_(i+1)` and `Lambda_i < 2^(s_(i+1) - s_i)`.
pub open spec fn sep_step(lam: Seq<int>, s: Seq<nat>, i: int) -> bool {
    s[i] <= s[i + 1] && lam[i] < pow2((s[i + 1] - s[i]) as nat)
}

/// `separated`, and the last bound also fits below `2^top`.
pub open spec fn separated_to(lam: Seq<int>, s: Seq<nat>, top: nat) -> bool {
    &&& separated(lam, s)
    &&& lam.len() > 0 ==> s[lam.len() - 1] <= top && lam[lam.len() - 1] < pow2(
        (top - s[lam.len() - 1]) as nat,
    )
}

/// The bound data of one group meets the hypotheses of Lemma 1 (DESIGN 2.4):
/// - the shifts separate the bounds `Lambda_i`;
/// - `M = 2^mu > 2 P_max` with `P_max = sum_i 2^(s_i) Lambda_i`;
/// - (B2) `G_max = em (M - 1) < q`, with `em = sum_i em_i`;
/// - (B2) `(2^J - 1) M < q`.
pub open spec fn group_ok(lam: Seq<int>, em: Seq<int>, s: Seq<nat>, mu: nat, jl: nat) -> bool {
    &&& separated(lam, s)
    &&& em.len() == lam.len()
    &&& forall|i: int| 0 <= i < em.len() ==> 0 <= #[trigger] em[i]
    &&& pow2(mu) > 2 * wsum(lam, s)
    &&& isum(em) * (pow2(mu) - 1) < Q()
    &&& (pow2(jl) - 1) * pow2(mu) < Q()
}

pub proof fn lemma_q_odd()
    ensures Q() % 2 == 1, P() % 2 == 1, Q() > 0x1_0000_0000_0000_0000_0000_0000_0000_0000int,
{
}

/// A multiple of `m` in `(-m, m)` is 0.
pub proof fn lemma_small_zero(x: int, m: int)
    requires m > 0, -m < x < m, x % m == 0,
    ensures x == 0,
{
    lemma_fundamental_div_mod(x, m);
    let d = x / m;
    assert(x == m * d);
    if d >= 1 {
        assert(m * d >= m) by (nonlinear_arith) requires d >= 1, m > 0;
    } else if d <= -1 {
        assert(m * d <= -m) by (nonlinear_arith) requires d <= -1, m > 0;
    } else {
        assert(m * d == 0) by (nonlinear_arith) requires d == 0;
    }
}

/// `m | a` and `m | a - b` give `m | b`.
pub proof fn lemma_mod0_sub(a: int, b: int, m: int)
    requires m > 0, a % m == 0, (a - b) % m == 0,
    ensures b % m == 0,
{
    lemma_fundamental_div_mod(a, m);
    lemma_fundamental_div_mod(a - b, m);
    let k = a / m - (a - b) / m;
    lemma_mul_is_distributive_sub(m, a / m, (a - b) / m);
    assert(b == k * m) by (nonlinear_arith)
        requires a == m * (a / m), a - b == m * ((a - b) / m), m * k == m * (a / m) - m * ((a - b) / m);
    lemma_mod_multiples_basic(k, m);
}

/// For odd `c`: `2^k | c x` gives `2^k | x`.
pub proof fn lemma_odd_pow2_div(c: int, x: int, k: nat)
    requires c % 2 == 1, (c * x) % (pow2(k) as int) == 0,
    ensures x % (pow2(k) as int) == 0,
    decreases k,
{
    if k == 0 {
        lemma2_to64();
        lemma_fundamental_div_mod(x, 1);
        lemma_mod_multiples_basic(x, 1);
    } else {
        let m = pow2((k - 1) as nat) as int;
        lemma_pow2_unfold(k);
        lemma_pow2_pos((k - 1) as nat);
        assert(pow2(k) == 2 * m);
        lemma_fundamental_div_mod(c * x, 2 * m);
        let d = (c * x) / (2 * m);
        assert(c * x == 2 * (m * d)) by (nonlinear_arith)
            requires c * x == (2 * m) * d + 0;
        lemma_mod_multiples_basic(m * d, 2);
        lemma_mul_mod_noop(c, x, 2);
        lemma_fundamental_div_mod(x, 2);
        let x2 = x / 2;
        if x % 2 == 1 {
            assert((c % 2) * (x % 2) == 1);
            assert(false);
        }
        assert(x == 2 * x2);
        assert(c * x2 == m * d) by (nonlinear_arith)
            requires c * x == 2 * (m * d), x == 2 * x2;
        lemma_mod_multiples_basic(d, m);
        lemma_mul_is_commutative(m, d);
        lemma_odd_pow2_div(c, x2, (k - 1) as nat);
        lemma_fundamental_div_mod(x2, m);
        let e = x2 / m;
        assert(x == (e * 2) * m) by (nonlinear_arith)
            requires x == 2 * x2, x2 == m * e + 0;
        lemma_mod_multiples_basic(e * 2, 2 * m);
        assert(x == (e) * (2 * m)) by (nonlinear_arith)
            requires x == (e * 2) * m;
        lemma_mod_multiples_basic(e, 2 * m);
    }
}

/// `wsum` is linear: if `e_i = c l_i`, then `wsum(e) = c wsum(l)`.
pub proof fn lemma_wsum_scale(e: Seq<int>, l: Seq<int>, s: Seq<nat>, c: int)
    requires e.len() == l.len(), forall|i: int| 0 <= i < e.len() ==> #[trigger] e[i] == c * l[i],
    ensures wsum(e, s) == c * wsum(l, s),
    decreases e.len(),
{
    if e.len() > 0 && s.len() > 0 {
        assert(forall|i: int| 0 <= i < e.skip(1).len() ==> #[trigger] e.skip(1)[i] == c * l.skip(1)[i]) by {
            assert forall|i: int| 0 <= i < e.skip(1).len() implies #[trigger] e.skip(1)[i] == c * l.skip(1)[i] by {
                assert(e[i + 1] == c * l[i + 1]);
            }
        }
        lemma_wsum_scale(e.skip(1), l.skip(1), s.skip(1), c);
        assert(e[0] == c * l[0]);
        let a = l[0];
        let w = wsum(l.skip(1), s.skip(1));
        let p = pow2(s[0]) as int;
        assert((c * a) * p + c * w == c * (a * p + w)) by (nonlinear_arith);
    }
}

/// `|l_i| <= lam_i` for all `i` gives `|wsum(l)| <= wsum(lam)`.
pub proof fn lemma_wsum_abs(l: Seq<int>, lam: Seq<int>, s: Seq<nat>)
    requires
        l.len() == lam.len(),
        forall|i: int| 0 <= i < l.len() ==> -lam[i] <= #[trigger] l[i] <= lam[i],
    ensures -wsum(lam, s) <= wsum(l, s) <= wsum(lam, s),
    decreases l.len(),
{
    if l.len() > 0 && s.len() > 0 {
        assert forall|i: int| 0 <= i < l.skip(1).len() implies -lam.skip(1)[i] <= #[trigger] l.skip(1)[i]
            <= lam.skip(1)[i] by {
            assert(-lam[i + 1] <= l[i + 1] <= lam[i + 1]);
        }
        lemma_wsum_abs(l.skip(1), lam.skip(1), s.skip(1));
        assert(-lam[0] <= l[0] <= lam[0]);
        let p = pow2(s[0]) as int;
        lemma_pow2_pos(s[0]);
        assert(-(lam[0] * p) <= l[0] * p <= lam[0] * p) by (nonlinear_arith)
            requires -lam[0] <= l[0] <= lam[0], p > 0;
    }
}

/// `wsum` of nonnegative values is nonnegative.
pub proof fn lemma_wsum_nonneg(x: Seq<int>, s: Seq<nat>)
    requires forall|i: int| 0 <= i < x.len() ==> 0 <= #[trigger] x[i],
    ensures wsum(x, s) >= 0,
    decreases x.len(),
{
    if x.len() > 0 && s.len() > 0 {
        assert forall|i: int| 0 <= i < x.skip(1).len() implies 0 <= #[trigger] x.skip(1)[i] by {
            assert(0 <= x[i + 1]);
        }
        lemma_wsum_nonneg(x.skip(1), s.skip(1));
        assert(0 <= x[0]);
        lemma_mul_nonnegative(x[0], pow2(s[0]) as int);
    }
}

/// `s - m` for each shift.
pub open spec fn shift_down(s: Seq<nat>, m: nat) -> Seq<nat> {
    s.map_values(|t: nat| (t - m) as nat)
}

/// If the shifts do not decrease and `m <= s_0`, then
/// `wsum(x, s) = 2^m wsum(x, s - m)`.
pub proof fn lemma_wsum_shift(x: Seq<int>, s: Seq<nat>, m: nat)
    requires
        x.len() == s.len(),
        forall|i: int| 0 <= i && i + 1 < s.len() ==> #[trigger] s[i] <= s[i + 1],
        s.len() > 0 ==> m <= s[0],
    ensures wsum(x, s) == pow2(m) * wsum(x, shift_down(s, m)),
    decreases x.len(),
{
    if x.len() > 0 {
        let t = shift_down(s, m);
        assert(t.skip(1) =~= shift_down(s.skip(1), m));
        assert forall|i: int| 0 <= i && i + 1 < s.skip(1).len() implies #[trigger] s.skip(1)[i] <= s.skip(1)[i + 1] by {
            assert(s[i + 1] <= s[i + 2]);
        }
        if s.len() > 1 {
            assert(s[0] <= s[1]);
        }
        lemma_wsum_shift(x.skip(1), s.skip(1), m);
        lemma_pow2_adds(m, t[0]);
        assert(t[0] + m == s[0]);
        let a = x[0];
        let pm = pow2(m) as int;
        let pt = pow2(t[0]) as int;
        let w = wsum(x.skip(1), t.skip(1));
        assert(a * (pm * pt) + pm * w == pm * (a * pt + w)) by (nonlinear_arith);
    }
}

/// The separation step of Lemma 1: if `sum_i 2^(s_i) l_i = 0` and
/// `|l_i| <= Lambda_i`, then every `l_i = 0`.
pub proof fn lemma_wsum_zero(l: Seq<int>, lam: Seq<int>, s: Seq<nat>)
    requires
        separated(lam, s),
        l.len() == lam.len(),
        forall|i: int| 0 <= i < l.len() ==> -lam[i] <= #[trigger] l[i] <= lam[i],
        wsum(l, s) == 0,
    ensures forall|i: int| 0 <= i < l.len() ==> l[i] == 0,
    decreases l.len(),
{
    if l.len() > 0 {
        let p0 = pow2(s[0]) as int;
        lemma_pow2_pos(s[0]);
        if l.len() == 1 {
            assert(wsum(l.skip(1), s.skip(1)) == 0);
            assert(l[0] * p0 == 0);
            lemma_mul_nonzero(l[0], p0);
        } else {
            let (l1, lam1, s1) = (l.skip(1), lam.skip(1), s.skip(1));
            // The rest of the sum is a multiple of 2^(s_1).
            assert forall|i: int| 0 <= i && i + 1 < s1.len() implies #[trigger] s1[i] <= s1[i + 1] by {
                assert(sep_step(lam, s, i + 1));
            }
            lemma_wsum_shift(l1, s1, s[1]);
            let w = wsum(l1, shift_down(s1, s[1]));
            assert(sep_step(lam, s, 0));
            let d = (s[1] - s[0]) as nat;
            let pd = pow2(d) as int;
            lemma_pow2_adds(s[0], d);
            lemma_pow2_pos(d);
            // 0 = 2^(s_0) (l_0 + 2^d w), so l_0 = -2^d w.
            assert(l[0] * p0 + (p0 * pd) * w == 0);
            assert(p0 * (l[0] + pd * w) == 0) by (nonlinear_arith)
                requires l[0] * p0 + (p0 * pd) * w == 0;
            lemma_mul_nonzero(p0, l[0] + pd * w);
            assert(-lam[0] <= l[0] <= lam[0]);
            if w != 0 {
                assert(pd * w >= pd || pd * w <= -pd) by (nonlinear_arith) requires w != 0, pd > 0;
            }
            assert(l[0] == 0);
            assert(wsum(l1, s1) == 0);
            assert(separated(lam1, s1)) by {
                assert forall|i: int| 0 <= i < lam1.len() implies 0 <= #[trigger] lam1[i] by {
                    assert(0 <= lam[i + 1]);
                }
                assert forall|i: int| 0 <= i && i + 1 < lam1.len() implies #[trigger] sep_step(lam1, s1, i) by {
                    assert(sep_step(lam, s, i + 1));
                }
            }
            assert forall|i: int| 0 <= i < l1.len() implies -lam1[i] <= #[trigger] l1[i] <= lam1[i] by {
                assert(-lam[i + 1] <= l[i + 1] <= lam[i + 1]);
            }
            lemma_wsum_zero(l1, lam1, s1);
            assert forall|i: int| 0 <= i < l.len() implies l[i] == 0 by {
                if i > 0 {
                    assert(l1[i - 1] == 0);
                }
            }
        }
    }
}

/// Add one relation to a separated group: the old top becomes its shift,
/// and `Lambda < 2^b` moves the top to `top + b`.
pub proof fn lemma_separated_push(lam: Seq<int>, s: Seq<nat>, top: nat, x: int, b: nat)
    requires separated_to(lam, s, top), 0 <= x < pow2(b),
    ensures separated_to(lam.push(x), s.push(top), top + b),
{
    let (lam2, s2) = (lam.push(x), s.push(top));
    let n = lam.len() as int;
    assert forall|i: int| 0 <= i < lam2.len() implies 0 <= #[trigger] lam2[i] by {
        if i < n {
            assert(0 <= lam[i]);
        }
    }
    assert forall|i: int| 0 <= i && i + 1 < lam2.len() implies #[trigger] sep_step(lam2, s2, i) by {
        if i + 1 < n {
            assert(sep_step(lam, s, i));
        }
    }
    assert(s2[n] == top && lam2[n] == x);
    assert((top + b - top) as nat == b);
}

/// Telescoping: `separated_to(lam, s, top)` gives
/// `sum_i 2^(s_i) Lambda_i + 2^(s_0) <= 2^top`. So `P_max < 2^top`.
pub proof fn lemma_wsum_bound(lam: Seq<int>, s: Seq<nat>, top: nat)
    requires separated_to(lam, s, top), lam.len() > 0,
    ensures wsum(lam, s) + pow2(s[0]) <= pow2(top),
    decreases lam.len(),
{
    let n = lam.len();
    assert(separated(lam, s));
    let p0 = pow2(s[0]) as int;
    lemma_pow2_pos(s[0]);
    if n == 1 {
        let d = (top - s[0]) as nat;
        lemma_pow2_adds(s[0], d);
        let pd = pow2(d) as int;
        assert(lam[0] < pd);
        assert(wsum(lam.skip(1), s.skip(1)) == 0);
        assert(lam[0] * p0 + p0 <= pd * p0) by (nonlinear_arith)
            requires lam[0] < pd, p0 > 0;
        lemma_mul_is_commutative(pd, p0);
    } else {
        let (lam1, s1) = (lam.skip(1), s.skip(1));
        assert(s1[lam1.len() - 1] == s[n - 1] && lam1[lam1.len() - 1] == lam[n - 1]);
        assert forall|i: int| 0 <= i < lam1.len() implies 0 <= #[trigger] lam1[i] by {
            assert(0 <= lam[i + 1]);
        }
        assert forall|i: int| 0 <= i && i + 1 < lam1.len() implies #[trigger] sep_step(lam1, s1, i) by {
            assert(sep_step(lam, s, i + 1));
        }
        assert(lam1.len() == s1.len());
        assert(separated(lam1, s1));
        assert(separated_to(lam1, s1, top));
        lemma_wsum_bound(lam1, s1, top);
        assert(sep_step(lam, s, 0));
        let d = (s[1] - s[0]) as nat;
        lemma_pow2_adds(s[0], d);
        let pd = pow2(d) as int;
        assert(lam[0] * p0 + p0 <= pd * p0) by (nonlinear_arith)
            requires lam[0] < pd, p0 > 0;
        lemma_mul_is_commutative(pd, p0);
    }
}

/// `E_abs = max(S_max, (2^K - 1) p)` (DESIGN 2.3).
pub open spec fn e_abs(smax: int, kl: nat) -> int {
    if smax >= (pow2(kl) - 1) * P() { smax } else { (pow2(kl) - 1) * P() }
}

/// DESIGN 2.3. Let `E = S - k p` with `0 <= S <= S_max` and `0 <= k < 2^K`.
/// Let `E_abs < (Lambda + 1) q` (true for `Lambda = floor(E_abs / q)`).
/// If `q | E`, then `E = l q` with `|l| <= Lambda`, for `l = E / q`.
/// With `Lambda = 0`, the mod-q constraint alone gives `E = 0`.
pub proof fn lemma_rel_carry(s: int, smax: int, k: int, kl: nat, lam: int)
    requires
        0 <= s <= smax,
        0 <= k < pow2(kl),
        e_abs(smax, kl) < (lam + 1) * Q(),
        (s - k * P()) % Q() == 0,
    ensures
        s - k * P() == ((s - k * P()) / Q()) * Q(),
        -lam <= (s - k * P()) / Q() <= lam,
{
    let e = s - k * P();
    let qq = Q();
    let ea = e_abs(smax, kl);
    lemma_q_odd();
    assert(0 <= k * P() <= (pow2(kl) - 1) * P()) by (nonlinear_arith)
        requires 0 <= k <= pow2(kl) - 1, P() > 0;
    assert(-ea <= e <= ea);
    lemma_fundamental_div_mod(e, qq);
    let l = e / qq;
    lemma_mul_is_commutative(qq, l);
    assert(e == l * qq);
    if l > lam {
        assert(l * qq >= (lam + 1) * qq) by (nonlinear_arith)
            requires l >= lam + 1, qq > 0;
        assert(false);
    }
    if l < -lam {
        assert(-l * qq >= (lam + 1) * qq) by (nonlinear_arith)
            requires -l >= lam + 1, qq > 0;
        assert(false);
    }
}

/// `Lambda = floor(E_abs / q)` meets `E_abs < (Lambda + 1) q`.
pub proof fn lemma_lambda_floor(ea: int)
    ensures ea < (ea / Q() + 1) * Q(),
{
    lemma_q_odd();
    lemma_fundamental_div_mod(ea, Q());
    let lam = ea / Q();
    assert(ea < (lam + 1) * Q()) by (nonlinear_arith)
        requires ea == Q() * lam + ea % Q(), ea % Q() < Q();
}

/// Lemma 1, grouped form (DESIGN 2.4). The hypotheses are the ones of the
/// proof in DESIGN.md:
/// - 2.3: each `E_i = l_i q` with `|l_i| <= Lambda_i`;
/// - the shifts separate the bounds, and `M = 2^mu > 2 P_max`;
/// - (B1) `0 <= G <= G_max`, (B2) `G_max < q` and `(2^J - 1) M < q`;
/// - `j` has `J` bits;
/// - the group constraint `G - j M = 0` holds in `F_q`;
/// - `G = sum_i 2^(s_i) E_i (mod M)` (the residues of the constants).
///
/// Then every `E_i = 0`.
pub proof fn lemma_group_exact(
    lam: Seq<int>,
    s: Seq<nat>,
    mu: nat,
    jl: nat,
    gmax: int,
    e: Seq<int>,
    l: Seq<int>,
    g: int,
    j: int,
)
    requires
        separated(lam, s),
        pow2(mu) > 2 * wsum(lam, s),
        e.len() == lam.len(),
        l.len() == lam.len(),
        forall|i: int| 0 <= i < e.len() ==> #[trigger] e[i] == l[i] * Q() && -lam[i] <= l[i] <= lam[i],
        0 <= g <= gmax,
        gmax < Q(),
        0 <= j < pow2(jl),
        (pow2(jl) - 1) * pow2(mu) < Q(),
        (g - j * pow2(mu)) % Q() == 0,
        (g - wsum(e, s)) % (pow2(mu) as int) == 0,
    ensures
        forall|i: int| 0 <= i < e.len() ==> e[i] == 0,
{
    let m = pow2(mu) as int;
    let qq = Q();
    lemma_q_odd();
    lemma_pow2_pos(mu);
    // |G - j M| < q, so G = j M over the integers.
    let jm = j * m;
    let jmax = pow2(jl) - 1;
    assert(0 <= jm <= jmax * m) by (nonlinear_arith)
        requires 0 <= j <= jmax, m > 0, jm == j * m;
    lemma_small_zero(g - jm, qq);
    assert(g == jm);
    // So sum_i 2^(s_i) E_i = 0 (mod M).
    lemma_mod_multiples_basic(j, m);
    lemma_mod0_sub(g, wsum(e, s), m);
    // sum_i 2^(s_i) E_i = q P with P = sum_i 2^(s_i) l_i.
    assert forall|i: int| 0 <= i < e.len() implies #[trigger] e[i] == qq * l[i] by {
        assert(e[i] == l[i] * qq);
        lemma_mul_is_commutative(l[i], qq);
    }
    lemma_wsum_scale(e, l, s, qq);
    let pp = wsum(l, s);
    // q is odd and M is a power of 2, so M | P.
    lemma_odd_pow2_div(qq, pp, mu);
    // |P| <= P_max < M / 2, so P = 0.
    assert forall|i: int| 0 <= i < l.len() implies -lam[i] <= #[trigger] l[i] <= lam[i] by {
        assert(e[i] == l[i] * qq);
        assert(-lam[i] <= l[i] <= lam[i]);
    }
    lemma_wsum_abs(l, lam, s);
    lemma_wsum_nonneg(lam, s);
    lemma_small_zero(pp, m);
    // The separation of the shifts gives every l_i = 0.
    lemma_wsum_zero(l, lam, s);
    assert forall|i: int| 0 <= i < e.len() implies e[i] == 0 by {
        assert(e[i] == l[i] * qq);
        assert(l[i] == 0);
    }
}

/// Lemma 1 from the checked bound data (`group_ok`, see `bounds.rs`).
/// (B1) is `0 <= G <= em (M - 1)`: `G` has `em` terms, and each residue
/// is at most `M - 1`.
pub proof fn lemma_group_ok_exact(
    lam: Seq<int>,
    em: Seq<int>,
    s: Seq<nat>,
    mu: nat,
    jl: nat,
    e: Seq<int>,
    l: Seq<int>,
    g: int,
    j: int,
)
    requires
        group_ok(lam, em, s, mu, jl),
        e.len() == lam.len(),
        l.len() == lam.len(),
        forall|i: int| 0 <= i < e.len() ==> #[trigger] e[i] == l[i] * Q() && -lam[i] <= l[i] <= lam[i],
        0 <= g <= isum(em) * (pow2(mu) - 1),
        0 <= j < pow2(jl),
        (g - j * pow2(mu)) % Q() == 0,
        (g - wsum(e, s)) % (pow2(mu) as int) == 0,
    ensures
        forall|i: int| 0 <= i < e.len() ==> e[i] == 0,
{
    lemma_group_exact(lam, s, mu, jl, isum(em) * (pow2(mu) - 1), e, l, g, j);
}

/// The last step of Lemma 1: `E = S - k p = 0` and `S = R (mod p)` give
/// `R = 0 (mod p)`.
pub proof fn lemma_rel_holds(r: int, s: int, k: int)
    requires s - k * P() == 0, (s - r) % P() == 0,
    ensures r % P() == 0,
{
    lemma_q_odd();
    lemma_mod_multiples_basic(k, P());
    lemma_mod0_sub(s, r, P());
}

} // verus!
