//! The parameter derivation of `Params::new`, verified (W8).
//!
//! `derive` computes every value of `Params::new` and does every check.
//! It returns `Ok` exactly when `ok_spec` holds, and then its values are
//! `spec_of(shape, preset)`, which meets `rust_valid` (`spec/params.rs`).
//! Rust: `praxis::params::Params::new` calls `derive`. Notes: `PARAMS.md`.
use crate::field::fr::{self, Fr};
use crate::math::modq::*;
#[cfg(verus_keep_ghost)]
use crate::math::ntt_spec::{lemma_fmul_nonzero, lemma_fpow_0_1, lemma_fpow_canon, lemma_fpow_mul};
#[cfg(verus_keep_ghost)]
use crate::math::powlemmas::{lemma_fpow_mpow, lemma_mpow_step, mpow};
use crate::spec::params::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered, lemma_div_is_ordered_by_denominator, lemma_div_multiples_vanish,
    lemma_div_pos_is_pos, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
    lemma_mod_multiples_basic, lemma_mod_multiples_vanish, lemma_mod_self_0, lemma_small_mod,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{
    lemma2_to64, lemma2_to64_rest, lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases,
    lemma_pow2_unfold, pow2,
};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Powers of two and ceil(log2).
// ---------------------------------------------------------------------------

/// `pow2` is monotone.
proof fn lemma_pow2_le(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
{
    if a < b {
        lemma_pow2_strictly_increases(a, b);
    }
}

/// `2^(clog2 x - 1) < x <= 2^(clog2 x)`.
pub proof fn lemma_clog2(x: nat)
    requires x >= 1,
    ensures x <= pow2(clog2(x)), clog2(x) == 0 || pow2((clog2(x) - 1) as nat) < x,
    decreases x,
{
    lemma2_to64();
    if x > 1 {
        let y = ((x + 1) / 2) as nat;
        lemma_clog2(y);
        let c = clog2(y);
        assert(clog2(x) == c + 1);
        lemma_pow2_unfold(c + 1);
        if c > 0 {
            lemma_pow2_unfold(c);
        }
    }
}

/// `clog2(x) <= e` exactly when `x <= 2^e`.
pub proof fn lemma_clog2_le(x: nat, e: nat)
    requires x >= 1,
    ensures (clog2(x) <= e) == (x <= pow2(e)),
{
    lemma_clog2(x);
    let c = clog2(x);
    if c <= e {
        lemma_pow2_le(c, e);
    } else {
        lemma_pow2_le(e, (c - 1) as nat);
    }
}

/// `x` is a power of two exactly when `x == 2^(clog2 x)`.
proof fn lemma_is_pow2_clog2(x: nat)
    requires x >= 1,
    ensures is_pow2(x) == (pow2(clog2(x)) == x),
{
    lemma_clog2(x);
    let c = clog2(x);
    if is_pow2(x) {
        let f = choose|f: nat| x == #[trigger] pow2(f);
        lemma_clog2_le(x, f);
        if c < f {
            lemma_pow2_strictly_increases(c, f);
        }
    }
    if pow2(c) == x {
        assert(x == pow2(c));
    }
}

/// The least power of two `>= x` (`x.next_power_of_two()`).
pub open spec fn next_pow2(x: nat) -> nat {
    pow2(clog2(x))
}

/// `next_pow2(f + 1)` meets the `nu` conditions of `rust_valid`.
pub proof fn lemma_nu(f: nat)
    requires f > 0,
    ensures ({ let nu = next_pow2(f + 1);
        is_pow2(nu) && f + 1 <= nu && nu < 2 * (f + 1) }),
{
    let x = f + 1;
    lemma_clog2(x);
    let c = clog2(x);
    assert(c >= 1);
    lemma_pow2_unfold(c);
    assert(next_pow2(x) == pow2(c));
}

/// `clog2(x)`, by halving as in the spec.
fn clog2_exec(x: u64) -> (r: u32)
    requires x >= 1,
    ensures r == clog2(x as nat),
{
    proof {
        lemma2_to64();
        lemma_clog2_le(x as nat, 64);
    }
    let mut y = x;
    let mut c: u32 = 0;
    while y > 1
        invariant y >= 1, c + clog2(y as nat) == clog2(x as nat), clog2(x as nat) <= 64,
        decreases y,
    {
        y = y / 2 + y % 2;
        c = c + 1;
    }
    c
}

/// `2^e`.
fn pow2_exec(e: u32) -> (r: u64)
    requires e < 64,
    ensures r == pow2(e as nat),
{
    proof {
        lemma2_to64();
        lemma2_to64_rest();
    }
    let mut t: u64 = 1;
    let mut i: u32 = 0;
    while i < e
        invariant i <= e, e < 64, t == pow2(i as nat), pow2(63) == 0x8000000000000000nat,
        decreases e - i,
    {
        proof {
            lemma_pow2_unfold((i + 1) as nat);
            lemma_pow2_le(i as nat, 62);
            lemma_pow2_unfold(63);
        }
        t = t * 2;
        i = i + 1;
    }
    t
}

// ---------------------------------------------------------------------------
// Exact division of q - 1 by a 64-bit integer.
// ---------------------------------------------------------------------------

/// `q - 1` as 64-bit limbs, little endian.
pub const QM1: [u64; 4] = [4891460686036598784, 2896914383306846353, 13281191951274694749, 3486998266802970665];

/// One step of long division: `rem 2^64 + x == d qd + r` with `r < d`.
fn div_step(rem: u128, x: u64, d: u64) -> (res: (u64, u128))
    requires d > 0, rem < d,
    ensures res.1 < d, rem * B64() + x == d * res.0 + res.1,
{
    assert(rem * 0x1_0000_0000_0000_0000 + x < d * 0x1_0000_0000_0000_0000) by (nonlinear_arith)
        requires rem + 1 <= d, x < 0x1_0000_0000_0000_0000int;
    assert(d * 0x1_0000_0000_0000_0000 <= 0xffff_ffff_ffff_ffff_0000_0000_0000_0000int) by (nonlinear_arith)
        requires d <= 0xffff_ffff_ffff_ffffint;
    let cur = rem * 0x1_0000_0000_0000_0000u128 + x as u128;
    let dd = d as u128;
    let qd = cur / dd;
    let r = cur % dd;
    proof {
        lemma_fundamental_div_mod(cur as int, dd as int);
        assert(qd < 0x1_0000_0000_0000_0000int) by (nonlinear_arith)
            requires dd * qd <= cur, cur < dd * 0x1_0000_0000_0000_0000int, dd > 0;
    }
    (qd as u64, r)
}

/// `(q - 1) / d` as limbs, if `d` divides `q - 1`.
pub fn qm1_div(d: u64) -> (res: Option<[u64; 4]>)
    requires d > 0,
    ensures
        res is Some <==> (Q() - 1) % (d as int) == 0,
        res matches Some(e) ==> lval(e) == (Q() - 1) / (d as int),
{
    let (q3, r3) = div_step(0, QM1[3], d);
    let (q2, r2) = div_step(r3, QM1[2], d);
    let (q1, r1) = div_step(r2, QM1[1], d);
    let (q0, r0) = div_step(r1, QM1[0], d);
    let e = [q0, q1, q2, q3];
    proof {
        assert(lval(QM1) == Q() - 1) by (compute_only);
        let b = B64();
        let di = d as int;
        let (a0, a1, a2, a3) = (QM1[0] as int, QM1[1] as int, QM1[2] as int, QM1[3] as int);
        let (x0, x1, x2, x3) = (q0 as int, q1 as int, q2 as int, q3 as int);
        let t2 = a2 + b * a3;
        assert(t2 == di * (x2 + b * x3) + r2) by (nonlinear_arith)
            requires a3 == di * x3 + r3, r3 * b + a2 == di * x2 + r2, t2 == a2 + b * a3;
        let t1 = a1 + b * t2;
        assert(t1 == di * (x1 + b * (x2 + b * x3)) + r1) by (nonlinear_arith)
            requires t2 == di * (x2 + b * x3) + r2, r2 * b + a1 == di * x1 + r1, t1 == a1 + b * t2;
        let t0 = a0 + b * t1;
        assert(t0 == di * (x0 + b * (x1 + b * (x2 + b * x3))) + r0) by (nonlinear_arith)
            requires t1 == di * (x1 + b * (x2 + b * x3)) + r1, r1 * b + a0 == di * x0 + r0, t0 == a0 + b * t1;
        assert(lval(e) == x0 + b * (x1 + b * (x2 + b * x3)));
        assert(lval(QM1) == t0);
        assert(Q() - 1 == lval(e) * di + r0) by (nonlinear_arith)
            requires Q() - 1 == t0, t0 == di * lval(e) + r0;
        lemma_fundamental_div_mod_converse(Q() - 1, di, lval(e), r0 as int);
    }
    if r0 == 0 { Some(e) } else { None }
}

// ---------------------------------------------------------------------------
// Divisibility and primes.
// ---------------------------------------------------------------------------

/// `a | b` and `b | c` give `a | c`.
proof fn lemma_dvd_trans(a: int, b: int, c: int)
    requires a > 0, b > 0, b % a == 0, c % b == 0,
    ensures c % a == 0,
{
    lemma_fundamental_div_mod(b, a);
    lemma_fundamental_div_mod(c, b);
    let x = b / a;
    let y = c / b;
    assert(c == (x * y) * a) by (nonlinear_arith) requires b == a * x, c == b * y;
    lemma_mod_multiples_basic(x * y, a);
}

/// Euclid's lemma for `0 < a < pf`: `pf | a b` gives `pf | b`.
proof fn lemma_euclid_small(pf: nat, a: nat, b: nat)
    requires is_prime(pf), 0 < a < pf, ((a * b) as int) % (pf as int) == 0,
    ensures (b as int) % (pf as int) == 0,
    decreases a,
{
    if a > 1 {
        assert(pf % a != 0);
        let t = (pf / a) as int;
        let r = (pf % a) as int;
        lemma_fundamental_div_mod(pf as int, a as int);
        lemma_fundamental_div_mod((a * b) as int, pf as int);
        let s = ((a * b) as int) / (pf as int);
        assert(r * b == (b - t * s) * pf) by (nonlinear_arith)
            requires pf == a * t + r, a * b == pf * s;
        lemma_mod_multiples_basic(b - t * s, pf as int);
        lemma_euclid_small(pf, r as nat, b);
    } else {
        assert(a * b == b) by (nonlinear_arith) requires a == 1;
    }
}

/// Euclid's lemma: a prime that divides `a b` and not `a` divides `b`.
pub proof fn lemma_euclid(pf: nat, a: nat, b: nat)
    requires is_prime(pf), ((a * b) as int) % (pf as int) == 0, (a as int) % (pf as int) != 0,
    ensures (b as int) % (pf as int) == 0,
{
    let a1 = (a % pf) as int;
    let t = (a / pf) as int;
    lemma_fundamental_div_mod(a as int, pf as int);
    assert(a * b == pf * (t * b) + a1 * b) by (nonlinear_arith) requires a == pf * t + a1;
    lemma_mod_multiples_vanish(t * b, a1 * b, pf as int);
    lemma_euclid_small(pf, a1 as nat, b);
}

/// A divisor `p` of `m` is prime if `m` has no divisor in `[2, p)`.
proof fn lemma_new_prime(m: nat, p: nat)
    requires p >= 2, m >= 1, m % p == 0, forall|dd: nat| 2 <= dd < p ==> #[trigger] (m % dd) != 0,
    ensures is_prime(p),
{
    assert forall|dd: nat| 1 < dd < p implies #[trigger] (p % dd) != 0 by {
        if p % dd == 0 {
            lemma_dvd_trans(dd as int, p as int, m as int);
        }
    }
}

/// `m > 1` with no divisor in `[2, p)` and `m < p^2` is a prime `>= p`.
proof fn lemma_last_prime(m: nat, p: nat)
    requires m > 1, p >= 2, p * p > m, forall|dd: nat| 2 <= dd < p ==> #[trigger] (m % dd) != 0,
    ensures is_prime(m), m >= p,
{
    assert forall|dd: nat| 1 < dd < m implies #[trigger] (m % dd) != 0 by {
        if dd >= p && m % dd == 0 {
            lemma_fundamental_div_mod(m as int, dd as int);
            let e = m / dd;
            assert(2 <= e < p) by (nonlinear_arith)
                requires m == dd * e, dd < m, dd >= p, p * p > m, dd > 0;
            lemma_mod_multiples_basic(dd as int, e as int);
            assert(m % e == 0);
        }
    }
    if m < p {
        lemma_mod_self_0(m as int);
    }
}

/// `x` occurs in `s`.
pub open spec fn occurs(s: Seq<u64>, x: nat) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] as nat == x
}

proof fn lemma_occurs_push(s: Seq<u64>, a: u64, x: nat)
    ensures occurs(s, x) ==> occurs(s.push(a), x), occurs(s.push(a), a as nat),
{
    if occurs(s, x) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] as nat == x;
        assert(s.push(a)[i] as nat == x);
    }
    assert(s.push(a)[s.len() as int] == a);
}

/// The distinct primes that divide `n`, in increasing order (trial division).
pub fn prime_factors(n: u64) -> (out: Vec<u64>)
    requires n >= 1,
    ensures
        forall|i: int| 0 <= i < out.len() ==> is_prime(#[trigger] out[i] as nat) && (n as nat) % (out[i] as nat) == 0,
        forall|i: int, j: int| 0 <= i < j < out.len() ==> out[i] < out[j],
        forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 ==> occurs(out@, pf),
{
    let mut out: Vec<u64> = Vec::new();
    let mut m: u64 = n;
    let mut p: u64 = 2;
    while p <= m / p
        invariant
            2 <= p, 1 <= m <= n, (n as nat) % (m as nat) == 0,
            forall|dd: nat| 2 <= dd < p ==> #[trigger] ((m as nat) % dd) != 0,
            forall|i: int| 0 <= i < out.len() ==> is_prime(#[trigger] out[i] as nat) && (n as nat) % (out[i] as nat) == 0 && out[i] < p,
            forall|i: int, j: int| 0 <= i < j < out.len() ==> out[i] < out[j],
            forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 ==> occurs(out@, pf) || (m as nat) % pf == 0,
        decreases n - p,
    {
        proof {
            lemma_div_is_ordered_by_denominator(m as int, 2, p as int);
        }
        if m % p == 0 {
            proof { lemma_new_prime(m as nat, p as nat); }
            let ghost o = out@;
            out.push(p);
            proof {
                assert forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 implies occurs(out@, pf) || (m as nat) % pf == 0 by {
                    lemma_occurs_push(o, p, pf);
                }
                lemma_occurs_push(o, p, p as nat);
                lemma_dvd_trans(p as int, m as int, n as int);
                assert(out[out.len() - 1] == p);
            }
            while m % p == 0
                invariant
                    2 <= p, 1 <= m <= n, (n as nat) % (m as nat) == 0, is_prime(p as nat), occurs(out@, p as nat),
                    forall|dd: nat| 2 <= dd < p ==> #[trigger] ((m as nat) % dd) != 0,
                    forall|i: int| 0 <= i < out.len() ==> is_prime(#[trigger] out[i] as nat) && (n as nat) % (out[i] as nat) == 0 && out[i] <= p,
                    forall|i: int, j: int| 0 <= i < j < out.len() ==> out[i] < out[j],
                    forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 ==> occurs(out@, pf) || (m as nat) % pf == 0,
                decreases m,
            {
                proof {
                    let mi = m as nat;
                    let pi = p as nat;
                    let m2 = mi / pi;
                    lemma_fundamental_div_mod(mi as int, pi as int);
                    assert(1 <= m2 < mi) by (nonlinear_arith) requires mi == pi * m2, mi >= 1, pi >= 2;
                    lemma_mod_multiples_basic(pi as int, m2 as int);
                    assert(mi % m2 == 0);
                    lemma_dvd_trans(m2 as int, mi as int, n as int);
                    assert forall|dd: nat| 2 <= dd < p implies #[trigger] (m2 % dd) != 0 by {
                        if m2 % dd == 0 {
                            lemma_dvd_trans(dd as int, m2 as int, mi as int);
                        }
                    }
                    assert forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 implies occurs(out@, pf) || m2 % pf == 0 by {
                        if !occurs(out@, pf) {
                            assert(pf != pi);
                            if pi % pf == 0 {
                                if pf > pi {
                                    lemma_small_mod(pi, pf);
                                }
                            }
                            assert(mi == pi * m2);
                            lemma_euclid(pf, pi, m2);
                        }
                    }
                }
                m = m / p;
            }
        }
        p = p + 1;
    }
    proof {
        lemma_fundamental_div_mod(m as int, p as int);
        assert((p as int) * (p as int) > m) by (nonlinear_arith)
            requires m == p * (m / p) + m % p, m % p < p, m / p < p, p > 0;
    }
    if m > 1 {
        proof { lemma_last_prime(m as nat, p as nat); }
        let ghost o = out@;
        out.push(m);
        proof {
            assert forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 implies occurs(out@, pf) by {
                lemma_occurs_push(o, m, pf);
                if !occurs(o, pf) {
                    // pf divides the prime m, so pf == m.
                    if pf < m {
                        assert((m as nat) % pf != 0);
                    }
                    if pf > m {
                        lemma_small_mod(m as nat, pf);
                    }
                }
            }
        }
    } else {
        proof {
            assert forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 implies occurs(out@, pf) by {
                if !occurs(out@, pf) {
                    lemma_small_mod(1, pf);
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Powers of c0 and the root omega.
// ---------------------------------------------------------------------------

/// `x^2 == 1` and `x != 1` give `x == -1`.
proof fn lemma_sq_one(x: int)
    requires canon(x), fmul(x, x) == 1, x != 1,
    ensures x == Q() - 1,
{
    lemma_q_pos();
    if x != Q() - 1 {
        if x == 0 {
            assert(fmul(0, 0) == 0);
        }
        lemma_fmul_nonzero(x - 1, x + 1);
        lemma_fundamental_div_mod(x * x, Q());
        let k = (x * x) / Q();
        assert((x - 1) * (x + 1) == k * Q()) by (nonlinear_arith)
            requires x * x == Q() * k + 1;
        lemma_mod_multiples_basic(k, Q());
    }
}

/// `T^n - c0` is irreducible (Kummer): `c0` is no `pf`-th power for each prime `pf | n`.
/// Same body as `kummer_irreducible` of `spec/params.rs`.
pub open spec fn kum(n: nat, c0: int) -> bool {
    forall|pf: nat| is_prime(pf) && #[trigger] (n % pf) == 0 ==> fpow(c0, ((Q() - 1) / (pf as int)) as nat) != 1
}

/// `omega = c0^((q-1)/n)` has `omega^n = 1` (Fermat) and `omega^(n/2) = -1`
/// (`c0^((q-1)/2)` squares to 1 and is not 1, since 2 divides n).
pub proof fn lemma_beta(n: nat, c0: int)
    requires n > 0, n % 2 == 0, (Q() - 1) % (n as int) == 0, 0 < c0 < Q(), kum(n, c0),
    ensures ({
        let om = fpow(c0, ((Q() - 1) / (n as int)) as nat);
        fpow(om, n) == 1 && fpow(om, n / 2) == Q() - 1
    }),
{
    lemma_q_pos();
    let e = ((Q() - 1) / (n as int)) as nat;
    let h = ((Q() - 1) / 2) as nat;
    let n2 = n / 2;
    lemma_fundamental_div_mod(Q() - 1, n as int);
    assert(e * n == Q() - 1) by (nonlinear_arith) requires Q() - 1 == n * e;
    assert(e * n2 == h) by (nonlinear_arith) requires e * n == Q() - 1, n == 2 * n2, h == (Q() - 1) / 2, (Q() - 1) % 2 == 0;
    lemma_fpow_mul(c0, e, n);
    lemma_fpow_mul(c0, e, n2);
    // Fermat: c0^(q-1) == 1.
    axiom_fermat_q(c0);
    assert(fpow(c0, (Q() - 1) as nat) == fmul(c0, fpow(c0, (Q() - 2) as nat)));
    // x = c0^((q-1)/2) has x^2 == 1 and x != 1.
    let x = fpow(c0, h);
    lemma_fpow_mul(c0, h, 2);
    assert(h * 2 == Q() - 1);
    lemma_fpow_canon(c0, h);
    lemma_fpow_0_1(x);
    lemma_canon_mod(x);
    assert(fpow(x, 2) == fmul(x, fpow(x, 1)));
    assert(is_prime(2));
    assert(n % 2 == 0);
    lemma_sq_one(x);
}

// ---------------------------------------------------------------------------
// The inputs, the result, and the spec of `derive`.
// ---------------------------------------------------------------------------

/// The shape of a system. Rust: `praxis_bqs::Shape` (`usize` fields).
#[derive(Clone, Copy, Debug)]
pub struct ShapeV {
    pub n_vars: u64,
    pub n_c: u64,
    pub f_max: u64,
}

/// The fixed values of a parameter set. Rust: `params::Preset` (without `seed_bytes`).
#[derive(Clone, Copy, Debug)]
pub struct PresetV {
    pub d_r: u64,
    pub k: u64,
    pub c0: u64,
    pub k1: u64,
    pub k2: u64,
    pub g: u64,
    pub j: u64,
    pub j2: u64,
}

/// The derived parameters. Rust: `params::Params`.
#[derive(Clone, Copy, Debug)]
pub struct ParamsV {
    pub n_vars: u64,
    pub n_c: u64,
    pub nu: u64,
    pub d: u64,
    pub log_h: u32,
    pub n: u64,
    pub c0: Fr,
    pub omega: Fr,
    pub d_r: u64,
    pub k: u64,
    pub ell: u64,
    pub k1: u64,
    pub k2: u64,
    pub g: u64,
    pub j: u64,
    pub delta: u64,
    pub j2: u64,
    pub delta2: u64,
}

impl ParamsV {
    pub open spec fn sp(&self) -> SpecParams {
        SpecParams {
            n_vars: self.n_vars as nat, n_c: self.n_c as nat, nu: self.nu as nat, n: self.n as nat,
            c0: self.c0.v(), omega: self.omega.v(), k1: self.k1 as nat, k2: self.k2 as nat,
            d_r: self.d_r as nat, k: self.k as nat, ell: self.ell as nat, g: self.g as nat,
            j: self.j as nat, delta: self.delta as nat, j2: self.j2 as nat, delta2: self.delta2 as nat,
        }
    }
}

/// The reason why `derive` rejects the inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamError {
    /// `N`, `n_c`, or `F_max` is 0.
    EmptyShape,
    /// `N`, `n_c`, or `F_max` is at least `2^28`, so `|H| > 2^28`.
    ShapeTooLarge,
    /// `|H| = 2^log_h` with `log_h > 28`, the 2-adicity of `F_q`.
    TwoAdicity { log_h: u32 },
    /// `d_R` is not a power of two with `2 d_R | q - 1`.
    BadDr,
    /// (P1) needs `n <= D`.
    NAboveD { n_wide: u128, d: u64 },
    /// `n` is odd.
    NOdd { n: u64 },
    /// `n` does not divide `q - 1`.
    NNotDivQ { n: u64 },
    /// `c0 == 0`, so `T^n - c0` is reducible.
    C0Zero,
    /// `c0` is a `pf`-th power for a prime `pf | n`.
    Reducible { pf: u64 },
    /// `K1 K2 != n / 2`.
    Legs { k1: u64, k2: u64, n: u64 },
    /// `g` is even or 0.
    BadG,
    /// `100 g^2 (N + 4)` does not fit in 128 bits.
    CapFit,
    /// `B = (N + 1)(g + 1) >= 2^126`.
    BTooLarge,
    /// `J == 0` or `J' == 0`.
    JZero,
    /// (P1) needs `J Delta <= D + n`.
    JDelta,
    /// `J'` does not divide `n_c`.
    BadJ2 { j2: u64, n_c: u64 },
}

/// `nu = (F_max + 1).next_power_of_two()`.
pub open spec fn nu_of(s: ShapeV) -> nat {
    next_pow2(s.f_max as nat + 1)
}

/// `D = N + 2 + nu n_c`.
pub open spec fn d_of(s: ShapeV) -> nat {
    s.n_vars as nat + 2 + nu_of(s) * (s.n_c as nat)
}

/// `n = (k + 1) d_R`.
pub open spec fn n_of(p: PresetV) -> nat {
    (p.k as nat + 1) * (p.d_r as nat)
}

/// The values that `Params::new` computes.
pub open spec fn spec_of(s: ShapeV, p: PresetV) -> SpecParams {
    let nu = nu_of(s);
    let d = d_of(s);
    let n = n_of(p);
    SpecParams {
        n_vars: s.n_vars as nat,
        n_c: s.n_c as nat,
        nu,
        n,
        c0: p.c0 as int,
        omega: fpow(p.c0 as int, ((Q() - 1) / (n as int)) as nat),
        k1: p.k1 as nat,
        k2: p.k2 as nat,
        d_r: p.d_r as nat,
        k: p.k as nat,
        ell: ((s.n_vars as nat + p.d_r as nat - 1) / (p.d_r as int)) as nat,
        g: p.g as nat,
        j: p.j as nat,
        delta: ((d + p.j as nat - 1) / (p.j as int)) as nat,
        j2: p.j2 as nat,
        delta2: nu * (s.n_c as nat) / (p.j2 as nat),
    }
}

/// `100 g^2 (N + 4)` fits in `u128`, so `cap::search_cap` returns `Some`.
pub open spec fn cap_fits(s: ShapeV, p: PresetV) -> bool {
    100 * (p.g as int) * (p.g as int) * (s.n_vars as int + 4) <= u128::MAX as int
}

/// `derive` accepts the inputs. Beyond `rust_valid`: `c0 != 0` (else
/// `T^n - c0 = T^n` is reducible), `g` odd (Lean's `Params.Valid`), and the cap fit.
#[verifier::opaque]
pub open spec fn ok_spec(s: ShapeV, p: PresetV) -> bool {
    &&& rust_valid(spec_of(s, p), s.f_max as nat)
    &&& p.c0 != 0
    &&& p.g % 2 == 1
    &&& cap_fits(s, p)
}

/// The checks on the shape.
pub open spec fn conds_a(s: ShapeV) -> bool {
    s.n_vars > 0 && s.n_c > 0 && s.f_max > 0 && clog2(d_of(s)) <= 28
}

/// The checks on `d_R`, `n`, and `c0`.
pub open spec fn conds_b(p: PresetV, d: nat) -> bool {
    &&& is_pow2(p.d_r as nat) && 2 * p.d_r <= pow2(28)
    &&& n_of(p) <= d
    &&& n_of(p) % 2 == 0
    &&& (Q() - 1) % (n_of(p) as int) == 0
    &&& p.c0 != 0
    &&& kum(n_of(p), p.c0 as int)
}

/// The other checks.
pub open spec fn conds_c(s: ShapeV, p: PresetV, d: nat, n: nat) -> bool {
    &&& p.k1 * p.k2 * 2 == n
    &&& p.g >= 1 && p.g % 2 == 1
    &&& cap_fits(s, p)
    &&& (s.n_vars as nat + 1) * (p.g as nat + 1) < pow2(126)
    &&& p.j >= 1 && p.j2 >= 1
    &&& p.j * ((d + p.j - 1) / (p.j as int)) <= d + n
    &&& s.n_c % p.j2 == 0
}

/// `ok_spec` splits into the checks of the three stages.
pub proof fn lemma_ok_iff(s: ShapeV, p: PresetV)
    ensures ok_spec(s, p) == (conds_a(s) && conds_b(p, d_of(s)) && conds_c(s, p, d_of(s), n_of(p))),
{
    reveal(ok_spec);
    let sp = spec_of(s, p);
    if s.f_max > 0 {
        lemma_nu(s.f_max as nat);
    }
    let n = n_of(p);
    let c0 = p.c0 as int;
    if kum(n, c0) {
        assert forall|pf: nat| is_prime(pf) && #[trigger] (sp.n % pf) == 0 implies
            fpow(sp.c0, ((Q() - 1) / (pf as int)) as nat) != 1 by {
            assert(n % pf == 0);
        }
    }
    if kummer_irreducible(sp) {
        assert forall|pf: nat| is_prime(pf) && #[trigger] (n % pf) == 0 implies
            fpow(c0, ((Q() - 1) / (pf as int)) as nat) != 1 by {
            assert(sp.n % pf == 0);
        }
    }
    assert(kummer_irreducible(sp) == kum(n, c0));
    assert(d_pts(sp) == d_of(s));
    if p.j >= 1 {
        lemma_div_pos_is_pos(d_of(s) + p.j - 1, p.j as int);
    }
    if is_pow2(p.d_r as nat) {
        let f = choose|f: nat| p.d_r as nat == #[trigger] pow2(f);
        lemma_pow2_pos(f);
        lemma_div_pos_is_pos(s.n_vars + p.d_r - 1, p.d_r as int);
    }
}

// ---------------------------------------------------------------------------
// The three stages and `derive`.
// ---------------------------------------------------------------------------

/// `nu`, `D`, and `log_h`, with the checks on the shape.
fn shape_stage(s: ShapeV) -> (res: Result<(u64, u64, u32), ParamError>)
    ensures
        res is Ok <==> conds_a(s),
        res matches Ok((nu, d, lh)) ==> nu == nu_of(s) && d == d_of(s) && lh == clog2(d as nat)
            && d <= 0x1000_0000 && 1 <= nu && s.n_vars < d && nu * s.n_c <= d,
{
    if s.n_vars == 0 || s.n_c == 0 || s.f_max == 0 {
        return Err(ParamError::EmptyShape);
    }
    proof {
        lemma2_to64();
        lemma_nu(s.f_max as nat);
    }
    if s.n_vars >= 0x1000_0000 || s.n_c >= 0x1000_0000 || s.f_max >= 0x1000_0000 {
        proof {
            let nu = nu_of(s);
            assert(d_of(s) > 0x1000_0000) by (nonlinear_arith)
                requires
                    d_of(s) == s.n_vars + 2 + nu * s.n_c, nu >= s.f_max + 1, s.n_c >= 1,
                    s.n_vars >= 0x1000_0000 || s.n_c >= 0x1000_0000 || s.f_max >= 0x1000_0000;
            lemma_clog2_le(d_of(s), 28);
        }
        return Err(ParamError::ShapeTooLarge);
    }
    let c = clog2_exec(s.f_max + 1);
    proof {
        lemma_clog2_le(s.f_max as nat + 1, 28);
        lemma_pow2_le(c as nat, 28);
    }
    let nu = pow2_exec(c);
    assert(nu * s.n_c < 0x100_0000_0000_0000) by (nonlinear_arith)
        requires nu <= 0x1000_0000, s.n_c < 0x1000_0000;
    let d = s.n_vars + 2 + nu * s.n_c;
    let lh = clog2_exec(d);
    if lh > 28 {
        return Err(ParamError::TwoAdicity { log_h: lh });
    }
    proof {
        lemma_clog2_le(d as nat, 28);
    }
    Ok((nu, d, lh))
}

/// The Kummer test of `T^n - c0`: `None` if `c0^((q-1)/pf) != 1` for every
/// prime `pf | n`, else `Some(pf)` for a prime `pf | n` that fails.
fn kummer_check(n: u64, c0f: &Fr) -> (res: Option<u64>)
    requires n >= 1, (Q() - 1) % (n as int) == 0, c0f.wf(),
    ensures res is None <==> kum(n as nat, c0f.v()),
{
    let one = fr::one();
    let fs = prime_factors(n);
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs.len(), c0f.wf(), one.wf(), one.v() == 1, n >= 1, (Q() - 1) % (n as int) == 0,
            forall|t: int| 0 <= t < fs.len() ==> is_prime(#[trigger] fs[t] as nat) && (n as nat) % (fs[t] as nat) == 0,
            forall|t: int| 0 <= t < i ==> fpow(c0f.v(), ((Q() - 1) / (#[trigger] fs[t] as int)) as nat) != 1,
        decreases fs.len() - i,
    {
        let pf = fs[i];
        proof { lemma_dvd_trans(pf as int, n as int, Q() - 1); }
        let e_p = match qm1_div(pf) {
            Some(x) => x,
            None => { return Some(pf); },
        };
        let x = fr::pow(c0f, &e_p);
        if fr::eq(&x, &one) {
            proof { assert((n as nat) % (pf as nat) == 0); }
            return Some(pf);
        }
        i = i + 1;
    }
    proof {
        assert forall|pf: nat| is_prime(pf) && #[trigger] ((n as nat) % pf) == 0 implies
            fpow(c0f.v(), ((Q() - 1) / (pf as int)) as nat) != 1 by {
            let t = choose|t: int| 0 <= t < fs.len() && fs[t] as nat == pf;
            assert(fpow(c0f.v(), ((Q() - 1) / (fs[t] as int)) as nat) != 1);
        }
    }
    None
}

/// `n`, `c0`, and `omega`, with the checks on `d_R`, `n`, and `c0`.
fn ring_stage(p: PresetV, d: u64) -> (res: Result<(u64, Fr, Fr), ParamError>)
    requires d <= 0x1000_0000,
    ensures
        res is Ok <==> conds_b(p, d as nat),
        res matches Ok((n, c0f, om)) ==> {
            &&& n == n_of(p) && n >= 1 && 1 <= p.d_r <= 0x800_0000
            &&& c0f.wf() && c0f.v() == p.c0 as int
            &&& om.wf() && om.v() == fpow(p.c0 as int, ((Q() - 1) / (n as int)) as nat)
            &&& fpow(om.v(), n as nat) == 1 && fpow(om.v(), (n / 2) as nat) == Q() - 1
        },
{
    proof { lemma2_to64(); }
    if p.d_r == 0 || p.d_r > 0x800_0000 {
        proof {
            if p.d_r == 0 && is_pow2(0) {
                let f = choose|f: nat| 0 == #[trigger] pow2(f);
                lemma_pow2_pos(f);
            }
        }
        return Err(ParamError::BadDr);
    }
    let c = clog2_exec(p.d_r);
    proof {
        lemma_clog2_le(p.d_r as nat, 27);
        lemma_is_pow2_clog2(p.d_r as nat);
    }
    let t = pow2_exec(c);
    if t != p.d_r {
        return Err(ParamError::BadDr);
    }
    assert((p.k as int + 1) * (p.d_r as int) <= 0x1_0000_0000_0000_0000 * 0x800_0000) by (nonlinear_arith)
        requires p.k as int + 1 <= 0x1_0000_0000_0000_0000int, p.d_r <= 0x800_0000;
    assert((p.k as int + 1) * (p.d_r as int) >= 1) by (nonlinear_arith)
        requires p.k as int + 1 >= 1, p.d_r >= 1;
    let n128 = (p.k as u128 + 1) * (p.d_r as u128);
    if n128 > d as u128 {
        return Err(ParamError::NAboveD { n_wide: n128, d });
    }
    let n = n128 as u64;
    if n % 2 != 0 {
        return Err(ParamError::NOdd { n });
    }
    let e = match qm1_div(n) {
        Some(e) => e,
        None => { return Err(ParamError::NNotDivQ { n }); },
    };
    if p.c0 == 0 {
        return Err(ParamError::C0Zero);
    }
    let c0f = fr::from_u64(p.c0);
    proof { lemma_small_mod(p.c0 as nat, Q() as nat); }
    if let Some(pf) = kummer_check(n, &c0f) {
        return Err(ParamError::Reducible { pf });
    }
    let om = fr::pow(&c0f, &e);
    proof { lemma_beta(n as nat, p.c0 as int); }
    Ok((n, c0f, om))
}

/// `Delta`, `Delta'`, and `ell`, with the other checks.
fn rest_stage(s: ShapeV, p: PresetV, nu: u64, d: u64, n: u64) -> (res: Result<(u64, u64, u64), ParamError>)
    requires
        d <= 0x1000_0000, 1 <= n <= d, n % 2 == 0, s.n_vars < d, nu * s.n_c <= d, 1 <= p.d_r <= 0x800_0000,
    ensures
        res is Ok <==> conds_c(s, p, d as nat, n as nat),
        res matches Ok((delta, delta2, ell)) ==> {
            &&& delta as int == (d as nat + p.j as nat - 1) / (p.j as int)
            &&& delta2 as nat == (nu as nat) * (s.n_c as nat) / (p.j2 as nat)
            &&& ell as int == (s.n_vars as nat + p.d_r as nat - 1) / (p.d_r as int)
        },
{
    assert((p.k1 as int) * (p.k2 as int) <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001int) by (nonlinear_arith)
        requires p.k1 <= 0xffff_ffff_ffff_ffffu64, p.k2 <= 0xffff_ffff_ffff_ffffu64;
    let k12 = (p.k1 as u128) * (p.k2 as u128);
    if k12 != (n / 2) as u128 {
        return Err(ParamError::Legs { k1: p.k1, k2: p.k2, n });
    }
    if p.g < 1 || p.g % 2 == 0 {
        return Err(ParamError::BadG);
    }
    assert((p.g as int) * (p.g as int) <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001int) by (nonlinear_arith)
        requires p.g <= 0xffff_ffff_ffff_ffffu64;
    let g2 = (p.g as u128) * (p.g as u128);
    let n4 = s.n_vars as u128 + 4;
    let ghost cap = 100 * (p.g as int) * (p.g as int) * (s.n_vars as int + 4);
    assert(cap == 100 * (g2 * n4)) by (nonlinear_arith)
        requires
            cap == 100 * (p.g as int) * (p.g as int) * (s.n_vars as int + 4),
            g2 == (p.g as int) * (p.g as int), n4 == s.n_vars as int + 4;
    let t = match g2.checked_mul(n4) {
        Some(t) => t,
        None => {
            assert(cap > u128::MAX) by (nonlinear_arith)
                requires cap == 100 * (g2 * n4), g2 * n4 > u128::MAX;
            return Err(ParamError::CapFit);
        },
    };
    if t.checked_mul(100).is_none() {
        return Err(ParamError::CapFit);
    }
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_adds(64, 62);
        assert(pow2(126) == 0x4000_0000_0000_0000_0000_0000_0000_0000nat);
    }
    assert((s.n_vars as int + 1) * (p.g as int + 1) <= 0x1000_0000 * 0x1_0000_0000_0000_0000) by (nonlinear_arith)
        requires s.n_vars < 0x1000_0000, p.g as int + 1 <= 0x1_0000_0000_0000_0000int;
    let b = (s.n_vars as u128 + 1) * (p.g as u128 + 1);
    if b >= 0x4000_0000_0000_0000_0000_0000_0000_0000u128 {
        return Err(ParamError::BTooLarge);
    }
    if p.j == 0 || p.j2 == 0 {
        return Err(ParamError::JZero);
    }
    let dj = d as u128 + p.j as u128 - 1;
    let delta128 = dj / (p.j as u128);
    proof {
        let di = d as int;
        let ji = p.j as int;
        assert(di + ji - 1 <= di * ji) by (nonlinear_arith) requires di >= 1, ji >= 1;
        lemma_div_is_ordered(di + ji - 1, di * ji, ji);
        lemma_div_multiples_vanish(di, ji);
        assert(ji * di == di * ji) by (nonlinear_arith);
    }
    let delta = delta128 as u64;
    assert((p.j as int) * (delta as int) <= 0x1_0000_0000_0000_0000 * 0x1000_0000) by (nonlinear_arith)
        requires p.j as int <= 0x1_0000_0000_0000_0000int, delta <= 0x1000_0000;
    if (p.j as u128) * (delta as u128) > d as u128 + n as u128 {
        return Err(ParamError::JDelta);
    }
    if s.n_c % p.j2 != 0 {
        return Err(ParamError::BadJ2 { j2: p.j2, n_c: s.n_c });
    }
    let delta2 = nu * s.n_c / p.j2;
    let ell = (s.n_vars + p.d_r - 1) / p.d_r;
    Ok((delta, delta2, ell))
}

/// Derive and check all parameters, as `Params::new` does.
///
/// `Ok` exactly when `ok_spec`. Then the values are `spec_of(s, p)`, they
/// meet `rust_valid`, `omega^n = 1`, and `omega^(n/2) = -1`.
pub fn derive(s: ShapeV, p: PresetV) -> (res: Result<ParamsV, ParamError>)
    ensures
        res is Ok <==> ok_spec(s, p),
        res matches Ok(r) ==> {
            &&& r.sp() == spec_of(s, p)
            &&& rust_valid(r.sp(), s.f_max as nat)
            &&& r.d == d_pts(r.sp()) && r.log_h == log_h(r.sp())
            &&& r.c0.wf() && r.omega.wf()
            &&& fpow(r.omega.v(), r.n as nat) == 1
            &&& fpow(r.omega.v(), (r.n / 2) as nat) == Q() - 1
        },
{
    proof { lemma_ok_iff(s, p); }
    let (nu, d, log_h) = match shape_stage(s) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    let (n, c0, omega) = match ring_stage(p, d) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    let (delta, delta2, ell) = match rest_stage(s, p, nu, d, n) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    let r = ParamsV {
        n_vars: s.n_vars, n_c: s.n_c, nu, d, log_h, n, c0, omega, d_r: p.d_r, k: p.k, ell,
        k1: p.k1, k2: p.k2, g: p.g, j: p.j, delta, j2: p.j2, delta2,
    };
    assert(r.sp() == spec_of(s, p));
    assert(rust_valid(r.sp(), s.f_max as nat)) by { reveal(ok_spec); }
    Ok(r)
}

// ---------------------------------------------------------------------------
// The presets, and what `derive` returns for them.
// ---------------------------------------------------------------------------

/// The shape of Table 4: `(N, n_c, F_max) = (391693, 1694, 2047)`.
pub open spec fn table4_shape() -> ShapeV {
    ShapeV { n_vars: 391693, n_c: 1694, f_max: 2047 }
}

/// The preset of Table 4 (lambda = 100). Rust: `Preset::lambda100`.
pub open spec fn lambda100_spec() -> PresetV {
    PresetV { d_r: 64, k: 71, c0: 5, k1: 192, k2: 12, g: 1736375024658487, j: 11, j2: 11 }
}

/// The toy shape of the old test `toy_is_valid`: `(10, 4, 2)`.
pub open spec fn toy_shape() -> ShapeV {
    ShapeV { n_vars: 10, n_c: 4, f_max: 2 }
}

/// The toy preset (no security). Rust: `Preset::toy`.
pub open spec fn toy_spec() -> PresetV {
    PresetV { d_r: 4, k: 1, c0: 5, k1: 2, k2: 2, g: 1001, j: 2, j2: 1 }
}

pub fn lambda100() -> (r: PresetV)
    ensures r == lambda100_spec(),
{
    PresetV { d_r: 64, k: 71, c0: 5, k1: 192, k2: 12, g: 1736375024658487, j: 11, j2: 11 }
}

pub fn toy() -> (r: PresetV)
    ensures r == toy_spec(),
{
    PresetV { d_r: 4, k: 1, c0: 5, k1: 2, k2: 2, g: 1001, j: 2, j2: 1 }
}

/// `(h * h) mod q`.
pub open spec fn sq(h: int) -> int {
    (h * h) % Q()
}

/// `a^e mod q` by squaring, so that `compute` can evaluate it for large `e`.
pub open spec fn spow(a: int, e: nat) -> int
    decreases e,
{
    if e == 0 { 1 } else if e % 2 == 1 { (sq(spow(a, e / 2)) * a) % Q() } else { sq(spow(a, e / 2)) }
}

proof fn lemma_spow(a: int, e: nat)
    ensures spow(a, e) == fpow(a, e),
    decreases e,
{
    lemma_q_pos();
    lemma_fpow_mpow(a, e);
    if e > 0 {
        lemma_spow(a, e / 2);
        lemma_fpow_mpow(a, e / 2);
        lemma_mpow_step(a, e / 2, (e % 2) as int, Q());
        assert(e == (2 * (e / 2) + e % 2) as nat);
    }
}

/// `x` has no prime factor other than 2 and 3.
pub open spec fn smooth23(x: nat) -> bool
    decreases x,
{
    if x <= 1 {
        x == 1
    } else if x % 2 == 0 {
        smooth23(x / 2)
    } else if x % 3 == 0 {
        smooth23(x / 3)
    } else {
        false
    }
}

proof fn lemma_smooth23(x: nat, pf: nat)
    requires smooth23(x), is_prime(pf), x % pf == 0,
    ensures pf == 2 || pf == 3,
    decreases x,
{
    if x <= 1 {
        lemma_small_mod(1, pf);
    } else {
        let b: nat = if x % 2 == 0 { 2 } else { 3 };
        let y = x / b;
        lemma_fundamental_div_mod(x as int, b as int);
        if y % pf == 0 {
            lemma_smooth23(y, pf);
        } else {
            assert(x == y * b);
            lemma_euclid(pf, y, b);
            if pf > b {
                lemma_small_mod(b, pf);
            }
        }
    }
}

/// `kum(n, c0)` for an `n` of the form `2^a 3^b`, from the tests at 2 and 3.
proof fn lemma_kum23(n: nat, c0: int)
    requires
        smooth23(n),
        spow(c0, ((Q() - 1) / 2) as nat) != 1,
        spow(c0, ((Q() - 1) / 3) as nat) != 1,
    ensures kum(n, c0),
{
    lemma_spow(c0, ((Q() - 1) / 2) as nat);
    lemma_spow(c0, ((Q() - 1) / 3) as nat);
    assert forall|pf: nat| is_prime(pf) && #[trigger] (n % pf) == 0 implies
        fpow(c0, ((Q() - 1) / (pf as int)) as nat) != 1 by {
        lemma_smooth23(n, pf);
    }
}

/// `5` is no square and no cube in `F_q`.
proof fn lemma_five()
    ensures
        spow(5, ((Q() - 1) / 2) as nat) != 1,
        spow(5, ((Q() - 1) / 3) as nat) != 1,
{
    assert(spow(5, ((Q() - 1) / 2) as nat) != 1) by (compute_only);
    assert(spow(5, ((Q() - 1) / 3) as nat) != 1) by (compute_only);
}

/// Replaces the test `lambda100_matches_table4`: `derive(table4_shape(),
/// lambda100())` returns `Ok(r)` with `r.sp() == table4()`, `D = 3861007`,
/// and `log_h = 22` (the ensures of `derive` give `omega^n = 1`,
/// `omega^(n/2) = -1`; `n_cells(table4()) == 6912` is in `lemma_table4_arith`).
pub proof fn lemma_derive_table4()
    ensures
        ok_spec(table4_shape(), lambda100_spec()),
        spec_of(table4_shape(), lambda100_spec()) == table4(),
        d_pts(table4()) == 3861007,
        log_h(table4()) == 22,
{
    let s = table4_shape();
    let p = lambda100_spec();
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 62);
    assert(clog2(2048) == 11) by (compute_only);
    assert(nu_of(s) == 2048);
    assert(d_of(s) == 3861007);
    assert(clog2(3861007) == 22) by (compute_only);
    let e = ((Q() - 1) / 4608) as nat;
    assert(spow(5, ((Q() - 1) / 4608) as nat) == table4().omega) by (compute_only);
    lemma_spow(5, e);
    assert(n_of(p) == 4608);
    assert(spec_of(s, p).omega == table4().omega);
    assert(spec_of(s, p).delta == 351001);
    assert(spec_of(s, p).delta2 == 315392);
    assert(spec_of(s, p).ell == 6121);
    assert(spec_of(s, p) == table4());
    lemma_ok_iff(s, p);
    assert(is_pow2(64)) by { assert(64 == pow2(6)); }
    assert((Q() - 1) % 4608 == 0) by (compute_only);
    assert(smooth23(4608)) by (compute_only);
    lemma_five();
    lemma_kum23(4608, 5);
    assert(cap_fits(table4_shape(), lambda100_spec())) by (compute_only);
    assert((391693nat + 1) * (1736375024658487nat + 1) < 0x4000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(conds_b(p, d_of(s)));
    assert(conds_c(s, p, d_of(s), n_of(p)));
}

/// Replaces the test `toy_is_valid`: `derive(toy_shape(), toy())` returns
/// `Ok(r)` with `n = 8`; the ensures of `derive` give `omega^8 = 1` and
/// `omega^4 = -1 != 1`.
pub proof fn lemma_derive_toy()
    ensures ok_spec(toy_shape(), toy_spec()), n_of(toy_spec()) == 8,
{
    let s = toy_shape();
    let p = toy_spec();
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 62);
    assert(clog2(3) == 2) by (compute_only);
    assert(nu_of(s) == 4);
    assert(d_of(s) == 28);
    assert(clog2(28) == 5) by (compute_only);
    lemma_ok_iff(s, p);
    assert(is_pow2(4)) by { assert(4 == pow2(2)); }
    assert((Q() - 1) % 8 == 0) by (compute_only);
    assert(smooth23(8)) by (compute_only);
    lemma_five();
    lemma_kum23(8, 5);
    assert(cap_fits(toy_shape(), toy_spec())) by (compute_only);
    assert(pow2(126) == 0x4000_0000_0000_0000_0000_0000_0000_0000nat);
    assert((10nat + 1) * (1001nat + 1) < 0x4000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert(s.n_vars as nat + 1 == 11nat && p.g as nat + 1 == 1002nat);
    assert((s.n_vars as nat + 1) * (p.g as nat + 1) == (10nat + 1) * (1001nat + 1));
    assert(p.j * ((d_of(s) + p.j - 1) / (p.j as int)) <= d_of(s) + n_of(p));
    assert(s.n_c % p.j2 == 0);
    assert(conds_b(p, d_of(s)));
    assert(toy_spec().k1 * toy_spec().k2 * 2 == 8 && n_of(toy_spec()) == 8) by (compute_only);
    assert(p.g >= 1 && p.g % 2 == 1);
    assert(cap_fits(s, p));
    assert((s.n_vars as nat + 1) * (p.g as nat + 1) < pow2(126));
    assert(p.j >= 1 && p.j2 >= 1);
    assert(conds_c(s, p, d_of(s), n_of(p)));
}

/// Replaces the test `rejects_reducible`: with `c0 = 4`, a square,
/// `derive(toy_shape(), ...)` returns `Err`.
pub proof fn lemma_derive_toy_c0_square()
    ensures !ok_spec(toy_shape(), PresetV { c0: 4, ..toy_spec() }),
{
    let s = toy_shape();
    let p = PresetV { c0: 4, ..toy_spec() };
    lemma_ok_iff(s, p);
    let h = ((Q() - 1) / 2) as nat;
    assert(spow(4, ((Q() - 1) / 2) as nat) == 1) by (compute_only);
    lemma_spow(4, h);
    assert(is_prime(2));
    assert(n_of(p) % 2 == 0);
    assert(!kum(n_of(p), 4));
}

} // verus!
