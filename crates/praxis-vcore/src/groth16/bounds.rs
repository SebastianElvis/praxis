//! The exec checkers of the bounds of Lemma 1 (DESIGN 2.3 and 2.4).
//!
//! `group_params` takes `(Lambda_i, em_i)` of each relation of a group. It
//! computes the shifts `s_i`, `mu` and `J` as the builder of
//! `praxis-groth16` did, and it checks the bounds. If it returns `Some`,
//! the hypotheses `group_ok` of Lemma 1 (`exact.rs`) hold.
//!
//! `rel_bound_ok` checks the bounds of one relation (DESIGN 2.3).
//!
//! Values up to `2^256` are pairs `(hi, lo)` of `u128` with the value
//! `hi 2^128 + lo`. Values up to `2^384` are triples of `u128` limbs.
use super::exact::*;
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// `2^128`.
pub open spec fn B128() -> int {
    0x1_0000_0000_0000_0000_0000_0000_0000_0000int
}

/// `2^127`.
const H127: u128 = 0x8000_0000_0000_0000_0000_0000_0000_0000;

/// The value `hi 2^128 + lo` of a pair.
pub open spec fn v2(x: (u128, u128)) -> int {
    x.0 as int * B128() + x.1 as int
}

/// `q` as a pair.
const QH: u128 = 64323764613183177041862057485226039389;
const QL: u128 = 53438638232309528389504892708671455233;

proof fn lemma_pow2_128()
    ensures pow2(128) == B128(), pow2(127) == H127 as int, pow2(256) == B128() * B128(),
{
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(63, 64);
    lemma_pow2_adds(64, 64);
    lemma_pow2_adds(128, 128);
}

/// `2 x`, or `None` if it is `2^256` or more.
fn dbl(x: (u128, u128)) -> (r: Option<(u128, u128)>)
    ensures r matches Some(y) ==> v2(y) == 2 * v2(x),
{
    if x.0 >= H127 {
        None
    } else {
        let c = x.1 / H127;
        let lo = (x.1 % H127) * 2;
        let hi = 2 * x.0 + c;
        proof {
            lemma_fundamental_div_mod(x.1 as int, H127 as int);
        }
        Some((hi, lo))
    }
}

/// `x 2^k`, or `None` if it is `2^256` or more.
fn shl(x: (u128, u128), k: u32) -> (r: Option<(u128, u128)>)
    ensures r matches Some(y) ==> v2(y) == v2(x) * pow2(k as nat),
{
    let mut y = x;
    let mut i: u32 = 0;
    proof {
        lemma2_to64();
        assert(v2(x) * pow2(0) == v2(x)) by (nonlinear_arith)
            requires pow2(0) == 1;
    }
    while i < k
        invariant i <= k, v2(y) == v2(x) * pow2(i as nat),
        decreases k - i,
    {
        match dbl(y) {
            Some(z) => {
                proof {
                    lemma_pow2_unfold((i + 1) as nat);
                    let a = v2(x);
                    let b = pow2(i as nat) as int;
                    assert(2 * (a * b) == a * (2 * b)) by (nonlinear_arith);
                }
                y = z;
            },
            None => {
                return None;
            },
        }
        i = i + 1;
    }
    Some(y)
}

/// `x - a` for `a <= x`.
fn sub_small(x: (u128, u128), a: u128) -> (r: (u128, u128))
    requires v2(x) >= a,
    ensures v2(r) == v2(x) - a,
{
    if x.1 >= a {
        (x.0, x.1 - a)
    } else {
        (x.0 - 1, x.1 + (u128::MAX - a) + 1)
    }
}

/// `x < q`.
fn lt_q(x: (u128, u128)) -> (r: bool)
    ensures r == (v2(x) < Q()),
{
    assert(v2((QH, QL)) == Q());
    x.0 < QH || (x.0 == QH && x.1 < QL)
}

/// `floor(x / 2)`.
fn shr1(x: (u128, u128)) -> (r: (u128, u128))
    ensures v2(r) == v2(x) / 2,
{
    let r = (x.0 / 2, x.1 / 2 + (x.0 % 2) * H127);
    proof {
        assert(v2(x) == 2 * v2(r) + x.1 % 2);
        lemma_fundamental_div_mod_converse(v2(x), 2, v2(r), (x.1 % 2) as int);
    }
    r
}

/// `floor(x / 2^k)`.
fn shr(x: (u128, u128), k: u32) -> (r: (u128, u128))
    ensures v2(r) == v2(x) / pow2(k as nat) as int,
{
    let mut y = x;
    let mut i: u32 = 0;
    proof {
        lemma2_to64();
    }
    while i < k
        invariant i <= k, v2(y) == v2(x) / pow2(i as nat) as int,
        decreases k - i,
    {
        proof {
            lemma_pow2_unfold((i + 1) as nat);
            lemma_pow2_pos(i as nat);
            lemma_div_denominator(v2(x), pow2(i as nat) as int, 2);
            lemma_mul_is_commutative(pow2(i as nat) as int, 2);
        }
        y = shr1(y);
        i = i + 1;
    }
    y
}

/// The bit length `b` of `x`: `x < 2^b`. It equals `BigUint::bits`.
fn bitlen(x: u128) -> (b: u32)
    ensures b <= 128, (x as int) < pow2(b as nat),
{
    let mut y = x;
    let mut b: u32 = 0;
    proof {
        lemma2_to64();
        lemma_pow2_128();
    }
    while y > 0
        invariant b <= 128, y as int == x as int / pow2(b as nat) as int,
        decreases y,
    {
        proof {
            lemma_pow2_pos(b as nat);
            lemma_pow2_unfold((b + 1) as nat);
            lemma_div_denominator(x as int, pow2(b as nat) as int, 2);
            lemma_mul_is_commutative(pow2(b as nat) as int, 2);
            if b == 128 {
                lemma_pow2_128();
                lemma_basic_div(x as int, B128());
                assert(false);
            }
        }
        y = y / 2;
        b = b + 1;
    }
    proof {
        lemma_pow2_pos(b as nat);
        lemma_fundamental_div_mod(x as int, pow2(b as nat) as int);
        lemma_mod_pos_bound(x as int, pow2(b as nat) as int);
    }
    b
}

/// The bit length `b` of a pair: `x < 2^b`.
fn bitlen2(x: (u128, u128)) -> (b: u32)
    ensures b <= 256, v2(x) < pow2(b as nat),
{
    proof {
        lemma_pow2_128();
    }
    if x.0 > 0 {
        let b = bitlen(x.0);
        proof {
            lemma_pow2_adds(b as nat, 128);
            let ph = pow2(b as nat) as int;
            assert(v2(x) < ph * B128()) by (nonlinear_arith)
                requires v2(x) == x.0 as int * B128() + x.1 as int, x.1 < B128(), x.0 < ph, x.0 >= 0;
        }
        b + 128
    } else {
        bitlen(x.1)
    }
}

/// `Lambda_i` of each member.
pub open spec fn lams_of(m: Seq<(u128, u128)>) -> Seq<int> {
    m.map_values(|x: (u128, u128)| x.0 as int)
}

/// `em_i` of each member.
pub open spec fn ems_of(m: Seq<(u128, u128)>) -> Seq<int> {
    m.map_values(|x: (u128, u128)| x.1 as int)
}

/// The shifts as `Seq<nat>`.
pub open spec fn nats_of(s: Seq<u32>) -> Seq<nat> {
    s.map_values(|x: u32| x as nat)
}

/// Shifts, `mu` and `J` of a group, or `None` if the bounds fail. Members
/// are `(Lambda_i, em_i)` of each relation (DESIGN 2.4):
/// `s_0 = 0`, `s_(i+1) = s_i + bitlen(Lambda_i)`, `mu = bitlen(2 P_max)`
/// (this is `s_n + 1`), `J = max(bitlen(G_max / M), 1)`.
///
/// `Some` gives the hypotheses of Lemma 1 (`group_ok`). It also gives
/// `G_max / M < 2^J`, so an honest carry `j` fits in `J` bits.
pub fn group_params(members: &[(u128, u128)]) -> (r: Option<(Vec<u32>, u32, u32)>)
    ensures
        r matches Some((s, mu, jl)) ==> {
            &&& s.len() == members.len()
            &&& (s.len() > 0 ==> s[0] == 0)
            &&& group_ok(lams_of(members@), ems_of(members@), nats_of(s@), mu as nat, jl as nat)
            &&& isum(ems_of(members@)) * (pow2(mu as nat) - 1) / (pow2(mu as nat) as int) < pow2(jl as nat)
        },
{
    let n = members.len();
    let ghost lams = lams_of(members@);
    let ghost ems = ems_of(members@);
    let mut shifts: Vec<u32> = Vec::new();
    let mut s: u32 = 0;
    let mut em: u128 = 0;
    let mut i: usize = 0;
    proof {
        assert(lams.take(0) =~= Seq::<int>::empty());
        assert(nats_of(shifts@) =~= Seq::<nat>::empty());
        assert(ems.take(0) =~= Seq::<int>::empty());
    }
    while i < n
        invariant
            i <= n,
            n == members.len(),
            lams == lams_of(members@),
            ems == ems_of(members@),
            shifts.len() == i,
            s <= 252,
            separated_to(lams.take(i as int), nats_of(shifts@), s as nat),
            em as int == isum(ems.take(i as int)),
            i > 0 ==> shifts[0] == 0,
            i == 0 ==> s == 0,
        decreases n - i,
    {
        let (lam, e) = members[i];
        let b = bitlen(lam);
        proof {
            lemma_separated_push(lams.take(i as int), nats_of(shifts@), s as nat, lam as int, b as nat);
            assert(lams.take(i as int).push(lam as int) =~= lams.take(i + 1));
            assert(nats_of(shifts@).push(s as nat) =~= nats_of(shifts@.push(s)));
            assert(ems.take(i + 1).drop_last() =~= ems.take(i as int));
        }
        shifts.push(s);
        em = match em.checked_add(e) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        if s + b > 252 {
            return None;
        }
        s = s + b;
        i = i + 1;
    }
    proof {
        assert(lams.take(n as int) =~= lams);
        assert(ems.take(n as int) =~= ems);
    }
    // mu = s_n + 1 <= 253, and P_max < 2^(s_n), so 2^mu > 2 P_max.
    let mu = s + 1;
    proof {
        lemma_pow2_unfold(mu as nat);
        lemma_wsum_nonneg(lams, nats_of(shifts@));
        if n > 0 {
            lemma_wsum_bound(lams, nats_of(shifts@), s as nat);
            lemma_pow2_pos(nats_of(shifts@)[0]);
        } else {
            lemma_pow2_pos(s as nat);
        }
        assert forall|k: int| 0 <= k < ems.len() implies 0 <= #[trigger] ems[k] by {}
    }
    // G_max = em (2^mu - 1) < q.
    let x = match shl((0, em), mu) {
        Some(x) => x,
        None => {
            return None;
        },
    };
    proof {
        lemma_pow2_pos(mu as nat);
        let pm = pow2(mu as nat) as int;
        assert(em as int * pm >= em as int) by (nonlinear_arith)
            requires pm >= 1, em >= 0;
        assert(em as int * pm - em as int == em as int * (pm - 1)) by (nonlinear_arith);
    }
    let gm = sub_small(x, em);
    if !lt_q(gm) {
        return None;
    }
    // J = max(bitlen(G_max / M), 1).
    let jq = shr(gm, mu);
    let b2 = bitlen2(jq);
    let jl = if b2 == 0 { 1 } else { b2 };
    proof {
        lemma2_to64();
    }
    // (2^J - 1) M < q.
    let pj = match shl((0, 1), jl) {
        Some(y) => y,
        None => {
            return None;
        },
    };
    proof {
        lemma_pow2_pos(jl as nat);
        assert(v2(pj) == pow2(jl as nat)) by (nonlinear_arith)
            requires v2(pj) == v2((0u128, 1u128)) * pow2(jl as nat), v2((0u128, 1u128)) == 1;
    }
    let pj1 = sub_small(pj, 1);
    let jm = match shl(pj1, mu) {
        Some(y) => y,
        None => {
            return None;
        },
    };
    if !lt_q(jm) {
        return None;
    }
    Some((shifts, mu, jl))
}

// ---------------------------------------------------------------------
// One relation (DESIGN 2.3). Values below 2^384 are triples of u128
// limbs, little-endian.
// ---------------------------------------------------------------------

pub type T3 = (u128, u128, u128);

/// The value `x0 + 2^128 x1 + 2^256 x2` of a triple.
pub open spec fn v3(x: T3) -> int {
    x.0 as int + B128() * (x.1 as int + B128() * x.2 as int)
}

/// `p` as a pair.
const PH: u128 = 64323764613183177041862057485226039389;
const PL: u128 = 201385395114098847380338600778089168199;

/// `a + b + c = s + 2^128 c'` for carries `c, c' <= 1`.
fn add_c(a: u128, b: u128, c: u128) -> (r: (u128, u128))
    requires c <= 1,
    ensures r.1 <= 1, a + b + c == r.0 + B128() * r.1,
{
    if a <= u128::MAX - b && a + b <= u128::MAX - c {
        (a + b + c, 0)
    } else if a > u128::MAX - b {
        (a - (u128::MAX - b) - 1 + c, 1)
    } else {
        (0, 1)
    }
}

/// `x + y`, or `None` if it is `2^384` or more.
fn add3(x: T3, y: T3) -> (r: Option<T3>)
    ensures r matches Some(z) ==> v3(z) == v3(x) + v3(y),
{
    let (s0, c0) = add_c(x.0, y.0, 0);
    let (s1, c1) = add_c(x.1, y.1, c0);
    let (s2, c2) = add_c(x.2, y.2, c1);
    if c2 != 0 {
        None
    } else {
        Some((s0, s1, s2))
    }
}

/// `x < y`.
fn lt3(x: T3, y: T3) -> (r: bool)
    ensures r == (v3(x) < v3(y)),
{
    let r = x.2 < y.2 || (x.2 == y.2 && (x.1 < y.1 || (x.1 == y.1 && x.0 < y.0)));
    proof {
        let b = B128();
        let (lx, ly) = (x.0 as int + b * x.1 as int, y.0 as int + b * y.1 as int);
        assert(0 <= lx < b * b && 0 <= ly < b * b) by (nonlinear_arith)
            requires lx == x.0 as int + b * x.1 as int, ly == y.0 as int + b * y.1 as int,
                0 <= x.0 < b, 0 <= x.1 < b, 0 <= y.0 < b, 0 <= y.1 < b, b > 0;
        assert(v3(x) == lx + b * b * x.2 as int && v3(y) == ly + b * b * y.2 as int) by (nonlinear_arith)
            requires lx == x.0 as int + b * x.1 as int, ly == y.0 as int + b * y.1 as int,
                v3(x) == x.0 as int + b * (x.1 as int + b * x.2 as int),
                v3(y) == y.0 as int + b * (y.1 as int + b * y.2 as int);
        if x.2 < y.2 {
            assert(b * b * x.2 as int + b * b <= b * b * y.2 as int) by (nonlinear_arith)
                requires x.2 < y.2, b > 0;
        } else if x.2 > y.2 {
            assert(b * b * y.2 as int + b * b <= b * b * x.2 as int) by (nonlinear_arith)
                requires y.2 < x.2, b > 0;
        } else if x.1 < y.1 {
            assert(b * x.1 as int + b <= b * y.1 as int) by (nonlinear_arith)
                requires x.1 < y.1, b > 0;
        } else if x.1 > y.1 {
            assert(b * y.1 as int + b <= b * x.1 as int) by (nonlinear_arith)
                requires y.1 < x.1, b > 0;
        }
    }
    r
}

/// `c x`, or `None` if it is `2^384` or more.
pub fn mul3(c: T3, x: u128) -> (r: Option<T3>)
    ensures r matches Some(z) ==> v3(z) == v3(c) * x,
{
    let mut acc: T3 = (0, 0, 0);
    let mut cc: T3 = c;
    let mut y = x;
    let ghost mut i: nat = 0;
    proof {
        lemma2_to64();
        lemma_mod_multiples_basic(x as int, 1);
        assert(v3(c) * 1 == v3(c));
    }
    while y > 0
        invariant
            v3(acc) == (x as int % pow2(i) as int) * v3(c),
            y > 0 ==> v3(cc) == v3(c) * pow2(i),
            y as int == x as int / pow2(i) as int,
        decreases y,
    {
        let ghost pi = pow2(i) as int;
        proof {
            lemma_pow2_pos(i);
            lemma_pow2_unfold(i + 1);
            lemma_mod_breakdown(x as int, pi, 2);
            lemma_div_denominator(x as int, pi, 2);
        }
        let ghost acc0 = acc;
        if y % 2 == 1 {
            acc = match add3(acc, cc) {
                Some(a) => a,
                None => {
                    return None;
                },
            };
        }
        proof {
            let (m, b, vc) = (x as int % pi, (y % 2) as int, v3(c));
            assert(m * vc + b * (vc * pi) == (pi * b + m) * vc) by (nonlinear_arith);
            assert(pi * 2 == pow2(i + 1));
            if b == 1 {
                assert(v3(acc) == m * vc + vc * pi);
                assert(b * (vc * pi) == vc * pi) by (nonlinear_arith) requires b == 1;
            } else {
                assert(v3(acc) == m * vc);
                assert(b * (vc * pi) == 0) by (nonlinear_arith) requires b == 0;
            }
            assert(v3(acc) == (x as int % pow2(i + 1) as int) * vc);
        }
        y = y / 2;
        if y > 0 {
            cc = match add3(cc, cc) {
                Some(d) => d,
                None => {
                    return None;
                },
            };
            proof {
                assert(v3(c) * pi + v3(c) * pi == v3(c) * (pi * 2)) by (nonlinear_arith);
            }
        }
        proof {
            i = i + 1;
        }
    }
    proof {
        lemma_pow2_pos(i);
        let pi = pow2(i) as int;
        lemma_fundamental_div_mod(x as int, pi);
        lemma_mod_pos_bound(x as int, pi);
        assert(pi * (x as int / pi) == 0) by (nonlinear_arith) requires x as int / pi == 0;
        lemma_small_mod(x as nat, pow2(i));
        assert(v3(c) * x == x * v3(c)) by (nonlinear_arith);
    }
    Some(acc)
}

/// `2^k` for `k < 128`.
fn pow2_u128(k: u32) -> (r: u128)
    requires k < 128,
    ensures r == pow2(k as nat),
{
    let mut r: u128 = 1;
    let mut i: u32 = 0;
    proof {
        lemma2_to64();
    }
    while i < k
        invariant i <= k < 128, r == pow2(i as nat),
        decreases k - i,
    {
        proof {
            lemma_pow2_unfold((i + 1) as nat);
            lemma_pow2_strictly_increases((i + 1) as nat, 128);
            lemma_pow2_128();
        }
        r = 2 * r;
        i = i + 1;
    }
    r
}

/// The bounds of one relation (DESIGN 2.3). `smax` is `S_max`, `k_len`
/// is `K`, and `lam` is `Lambda`. `true` gives:
/// - `E_abs = max(S_max, (2^K - 1) p) < (Lambda + 1) q`, so `|l| <= Lambda`
///   (`lemma_rel_carry`);
/// - `S_max < 2^K p`, so an honest carry `k = S / p` fits in `K` bits.
pub fn rel_bound_ok(smax: T3, k_len: u32, lam: u128) -> (r: bool)
    ensures
        r ==> 1 <= k_len < 128 && e_abs(v3(smax), k_len as nat) < (lam + 1) * Q() && v3(smax) < pow2(
            k_len as nat,
        ) * P(),
{
    if k_len == 0 || k_len >= 128 {
        return false;
    }
    let pt: T3 = (PL, PH, 0);
    let qt: T3 = (QL, QH, 0);
    assert(v3(pt) == P() && v3(qt) == Q());
    let pk = pow2_u128(k_len);
    proof {
        lemma_pow2_pos(k_len as nat);
    }
    let kp = match mul3(pt, pk - 1) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    let kpp = match add3(kp, pt) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    proof {
        assert(v3(kpp) == pow2(k_len as nat) * P()) by (nonlinear_arith)
            requires v3(kpp) == v3(kp) + P(), v3(kp) == P() * (pow2(k_len as nat) - 1);
    }
    if !lt3(smax, kpp) {
        return false;
    }
    let ea = if lt3(smax, kp) { kp } else { smax };
    assert(v3(ea) == e_abs(v3(smax), k_len as nat));
    if lam == u128::MAX {
        return false;
    }
    let bound = match mul3(qt, lam + 1) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    lt3(ea, bound)
}

} // verus!
