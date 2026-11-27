//! The constants of the gadgets, from verified field arithmetic (DESIGN 9.2).
//!
//! - `twist_b`: `b' = 3 / xi`, the constant of `E': y^2 = x^3 + b'`.
//! - `psi_consts`: `xi^((p-1)/3)` and `xi^((p-1)/2)` of `psi`.
//! - `frob_class_map`: the matrix of the Frobenius class map
//!   `tau -> Frob_k(tau) / kappa_k` (`fck`), with `kappa = xi^((p-1)/6)`.
//! - `vmul_map`: the matrix of `x -> x v` in `F_p6`.
//!
//! `red2` reduces both coordinates modulo `p`; `pw2(a, n)` is `a^n` in
//! `F_p2` with reduction at each step.
use super::algebra::*;
use super::lin::*;
#[cfg(verus_keep_ghost)]
use super::tower::c6;
use crate::field::fq::{self, Fq};
use crate::field::fq2::{self, Fq2};
use crate::field::limbs::*;
use crate::math::modq::*;
use crate::math::powlemmas::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

pub open spec fn red2(x: F2) -> F2 {
    (x.0 % P(), x.1 % P())
}

pub open spec fn canon2(b: F2) -> bool {
    0 <= b.0 < P() && 0 <= b.1 < P()
}

/// `a^n` in `F_p2`.
pub open spec fn pw2(a: F2, n: nat) -> F2
    decreases n,
{
    if n == 0 { (1, 0) } else { red2(mul2(pw2(a, (n - 1) as nat), a)) }
}

/// Reduction of a factor does not change the reduced product.
pub proof fn lemma_red2_mul(x: F2, y: F2)
    ensures red2(mul2(red2(x), y)) == red2(mul2(x, y)), red2(mul2(x, red2(y))) == red2(mul2(x, y)),
{
    reveal(mul2);
    let (x0, x1, y0, y1) = (x.0, x.1, y.0, y.1);
    lemma_cg_mod(x0);
    lemma_cg_mod(x1);
    lemma_cg_mod(y0);
    lemma_cg_mod(y1);
    lemma_cg_mul(x0 % P(), x0, y0, y0);
    lemma_cg_mul(x1 % P(), x1, y1, y1);
    lemma_cg_mul(x0 % P(), x0, y1, y1);
    lemma_cg_mul(x1 % P(), x1, y0, y0);
    lemma_cg_add(x0 % P() * y0, x0 * y0, x1 % P() * y1, x1 * y1);
    lemma_cg_add(x0 % P() * y1, x0 * y1, x1 % P() * y0, x1 * y0);
    lemma_cg_mul(x0, x0, y0 % P(), y0);
    lemma_cg_mul(x1, x1, y1 % P(), y1);
    lemma_cg_mul(x0, x0, y1 % P(), y1);
    lemma_cg_mul(x1, x1, y0 % P(), y0);
    lemma_cg_add(x0 * (y0 % P()), x0 * y0, x1 * (y1 % P()), x1 * y1);
    lemma_cg_add(x0 * (y1 % P()), x0 * y1, x1 * (y0 % P()), x1 * y0);
}

pub proof fn lemma_red2_canon(x: F2)
    requires canon2(x),
    ensures red2(x) == x,
{
    lemma_small_mod(x.0 as nat, P() as nat);
    lemma_small_mod(x.1 as nat, P() as nat);
}

pub proof fn lemma_red2_is_canon(x: F2)
    ensures canon2(red2(x)), red2(red2(x)) == red2(x),
{
    lemma_q_pos();
    lemma_mod_bound(x.0, P());
    lemma_mod_bound(x.1, P());
    lemma_red2_canon(red2(x));
}

pub proof fn lemma_pw2_canon(a: F2, n: nat)
    ensures canon2(pw2(a, n)),
{
    lemma_q_pos();
    if n > 0 {
        lemma_red2_is_canon(mul2(pw2(a, (n - 1) as nat), a));
    }
}

/// `a^(m + n) = a^m a^n`.
pub proof fn lemma_pw2_add(a: F2, m: nat, n: nat)
    ensures pw2(a, m + n) == red2(mul2(pw2(a, m), pw2(a, n))),
    decreases n,
{
    let pm = pw2(a, m);
    if n == 0 {
        lemma_fp2_units(pm);
        lemma_pw2_canon(a, m);
        lemma_red2_canon(pm);
    } else {
        let n1 = (n - 1) as nat;
        lemma_pw2_add(a, m, n1);
        let pn1 = pw2(a, n1);
        assert((m + n - 1) as nat == m + n1);
        // a^(m+n) = ((pm pn1) a) = pm (pn1 a).
        lemma_red2_mul(mul2(pm, pn1), a);
        lemma_fp2_assoc(pm, pn1, a);
        lemma_red2_mul(pm, mul2(pn1, a));
    }
}

/// One square-and-multiply step.
pub proof fn lemma_pw2_step(a: F2, x: nat, bit: int)
    requires bit == 0 || bit == 1,
    ensures
        pw2(a, (2 * x + bit) as nat) == (if bit == 1 {
            red2(mul2(red2(mul2(pw2(a, x), pw2(a, x))), a))
        } else {
            red2(mul2(pw2(a, x), pw2(a, x)))
        }),
{
    lemma_pw2_add(a, x, x);
    assert(x + x == 2 * x);
    if bit == 1 {
        assert(((2 * x + 1) as nat - 1) as nat == 2 * x);
    }
}

pub fn fq2_one() -> (r: Fq2)
    ensures r.wf(), fq2v(r) == (1int, 0int),
{
    proof { lemma_q_pos(); lemma_small_mod(1, P() as nat); }
    Fq2 { c0: fq::one(), c1: fq::zero() }
}

/// The exec product with the spec of the model.
pub fn mul2x(a: &Fq2, b: &Fq2) -> (r: Fq2)
    requires a.wf(), b.wf(),
    ensures r.wf(), fq2v(r) == red2(mul2(fq2v(*a), fq2v(*b))),
{
    proof { reveal(mul2); }
    fq2::mul(a, b)
}

/// `a^e` in `F_p2`, with the schedule of `Fq::pow`.
pub fn fq2_pow(a: &Fq2, e: &[u64; 4]) -> (r: Fq2)
    requires a.wf(),
    ensures r.wf(), fq2v(r) == pw2(fq2v(*a), lval(*e) as nat),
{
    let ghost av = fq2v(*a);
    let mut acc = fq2_one();
    proof {
        lemma_lhi(*e, 4);
        reveal_with_fuel(lhi, 2);
    }
    let mut w: usize = 4;
    while w > 0
        invariant
            w <= 4, a.wf(), acc.wf(), av == fq2v(*a),
            fq2v(acc) == pw2(av, lhi(*e, w as int) as nat),
        decreases w,
    {
        w = w - 1;
        let x = e[w];
        let ghost h = lhi(*e, w + 1);
        proof {
            lemma_lhi(*e, w + 1);
            lemma_bits_ends(h, x);
        }
        let mut s: u64 = 64;
        while s > 0
            invariant
                s <= 64, a.wf(), acc.wf(), h >= 0, av == fq2v(*a),
                fq2v(acc) == pw2(av, (h * pow2((64 - s) as nat) + x as int / (pow2(s as nat) as int)) as nat),
            decreases s,
        {
            s = s - 1;
            proof { lemma_bits_step(h, x, s); }
            let ghost n = (h * pow2((63 - s) as nat) + x as int / (pow2((s + 1) as nat) as int)) as nat;
            let ghost bit = ((x >> s) & 1) as int;
            proof { lemma_pw2_step(av, n, bit); }
            acc = mul2x(&acc, &acc);
            if (x >> s) & 1 == 1 {
                acc = mul2x(&acc, a);
            }
        }
        proof {
            reveal_with_fuel(lhi, 2);
            lemma_lhi(*e, w as int);
        }
    }
    proof { lemma_lhi(*e, 0); }
    acc
}

/// `xi = 9 + u`.
pub fn xi_exec() -> (r: Fq2)
    ensures r.wf(), fq2v(r) == xi(),
{
    proof { lemma_small_mod(9, P() as nat); lemma_small_mod(1, P() as nat); }
    Fq2 { c0: fq::from_u64(9), c1: fq::from_u64(1) }
}

/// `(p - 1) / 6`, `(p - 1) / 3`, `(p - 1) / 2` as limbs.
pub const E6: [u64; 4] = [3796560157498201313, 17191807418837606850, 17585818719970408804, 581166377800495110];
pub const E3: [u64; 4] = [7593120314996402626, 15936870763965662084, 16724893366231265993, 1162332755600990221];
pub const E2: [u64; 4] = [11389680472494603939, 14681934109093717318, 15863968012492123182, 1743499133401485332];

pub proof fn lemma_exps()
    ensures lval(E6) == (P() - 1) / 6, lval(E3) == (P() - 1) / 3, lval(E2) == (P() - 1) / 2,
{
    assert(lval(E6) == (P() - 1) / 6) by (compute_only);
    assert(lval(E3) == (P() - 1) / 3) by (compute_only);
    assert(lval(E2) == (P() - 1) / 2) by (compute_only);
}

// ---------------------------------------------------------------------
// Inverses in F_p2
// ---------------------------------------------------------------------

pub open spec fn is_inv(x: F2, b: F2) -> bool {
    canon2(b) && red2(mul2(x, b)) == (1int, 0int)
}

/// The inverse of `x` in `F_p2` (unique when it exists).
pub open spec fn inv2(x: F2) -> F2 {
    choose|b: F2| is_inv(x, b)
}

pub proof fn lemma_inv_unique(x: F2, b: F2, c: F2)
    requires is_inv(x, b), is_inv(x, c),
    ensures b == c,
{
    // b = b (x c) = (b x) c = (x b) c = c.
    lemma_red2_canon(b);
    lemma_red2_canon(c);
    lemma_fp2_units(b);
    lemma_fp2_units(c);
    lemma_red2_mul(b, mul2(x, c));
    lemma_fp2_assoc(b, x, c);
    lemma_fp2_comm(b, x);
    lemma_red2_mul(mul2(x, b), c);
}

pub proof fn lemma_inv2(x: F2, b: F2)
    requires is_inv(x, b),
    ensures inv2(x) == b,
{
    let c = inv2(x);
    lemma_inv_unique(x, c, b);
}

/// The exec inverse, when the norm is nonzero.
pub fn inv2x(a: &Fq2) -> (r: Option<Fq2>)
    requires a.wf(),
    ensures r is Some ==> r->0.wf() && fq2v(r->0) == inv2(fq2v(*a)) && is_inv(fq2v(*a), fq2v(r->0)),
{
    let n = fq::add(&fq::mul(&a.c0, &a.c0), &fq::mul(&a.c1, &a.c1));
    if fq::is_zero(&n) {
        return None;
    }
    let r = fq2::inverse(a);
    proof {
        let (x0, x1) = (a.c0.v(), a.c1.v());
        lemma_cg_mod(x0 * x0);
        lemma_cg_mod(x1 * x1);
        lemma_cg_add((x0 * x0) % P(), x0 * x0, (x1 * x1) % P(), x1 * x1);
        lemma_cg_mod((x0 * x0) % P() + (x1 * x1) % P());
        reveal(mul2);
        lemma_q_pos();
        lemma_mod_bound(r.c0.v() * 1, P());
        assert(is_inv(fq2v(*a), fq2v(r)));
        lemma_inv2(fq2v(*a), fq2v(r));
    }
    Some(r)
}

// ---------------------------------------------------------------------
// The constants
// ---------------------------------------------------------------------

/// `b' = 3 / xi`.
pub open spec fn twb() -> F2 {
    red2(mul2((3, 0), inv2(xi())))
}

/// `b' xi = 3`: the defining equation of `b'`.
pub proof fn lemma_twb()
    requires is_inv(xi(), inv2(xi())),
    ensures red2(mul2(twb(), xi())) == (3int, 0int),
{
    let i = inv2(xi());
    lemma_red2_mul(mul2((3, 0), i), xi());
    lemma_fp2_assoc((3, 0), i, xi());
    lemma_fp2_comm(i, xi());
    lemma_red2_mul((3, 0), mul2(xi(), i));
    lemma_fp2_units((3, 0));
    lemma_small_mod(3, P() as nat);
}

pub fn twist_b() -> (r: Option<Fq2>)
    ensures r is Some ==> r->0.wf() && fq2v(r->0) == twb() && is_inv(xi(), inv2(xi())),
{
    let x = xi_exec();
    match inv2x(&x) {
        None => None,
        Some(i) => {
            proof { lemma_small_mod(3, P() as nat); lemma_small_mod(0, P() as nat); }
            let three = Fq2 { c0: fq::from_u64(3), c1: fq::zero() };
            proof { assert(fq2v(three) == (3int, 0int)); }
            Some(mul2x(&three, &i))
        },
    }
}

/// `xi^((p-1)/3)` and `xi^((p-1)/2)`: `psi(x, y) = (conj(x) cx, conj(y) cy)`.
pub open spec fn psi_cx() -> F2 {
    pw2(xi(), ((P() - 1) / 3) as nat)
}

pub open spec fn psi_cy() -> F2 {
    pw2(xi(), ((P() - 1) / 2) as nat)
}

pub fn psi_consts() -> (r: (Fq2, Fq2))
    ensures r.0.wf(), r.1.wf(), fq2v(r.0) == psi_cx(), fq2v(r.1) == psi_cy(),
{
    proof { lemma_exps(); }
    let x = xi_exec();
    (fq2_pow(&x, &E3), fq2_pow(&x, &E2))
}

/// `kappa = xi^((p-1)/6)`, with `w^p = kappa w`.
pub open spec fn kap() -> F2 {
    pw2(xi(), ((P() - 1) / 6) as nat)
}

/// The constants of the Frobenius class map: `(1 / kappa, kappa, kappa^3)`.
pub open spec fn fcc() -> (F2, F2, F2) {
    (inv2(kap()), kap(), psi_cy())
}

/// `Frob(tau) / kappa` for `tau = t0 + t1 v + t2 v^2`: `Frob(v) = kappa^2 v`
/// and `Frob(v^2) = kappa^4 v^2`, so the coordinates are `conj(t_j) c_j`.
pub open spec fn fc1(t: F6, c: (F2, F2, F2)) -> F6 {
    (mul2(conj(t.0), c.0), mul2(conj(t.1), c.1), mul2(conj(t.2), c.2))
}

/// The class map of `Frob_k = Frob^k`.
pub open spec fn fck(k: nat, t: F6, c: (F2, F2, F2)) -> F6
    decreases k,
{
    if k == 0 { t } else { fc1(fck((k - 1) as nat, t, c), c) }
}

pub open spec fn red6(t: F6) -> F6 {
    (red2(t.0), red2(t.1), red2(t.2))
}

pub open spec fn arr6(t: [Fq; 6]) -> F6 {
    ((t[0].v(), t[1].v()), (t[2].v(), t[3].v()), (t[4].v(), t[5].v()))
}

pub open spec fn arr_wf(t: [Fq; 6]) -> bool {
    forall|i: int| 0 <= i < 6 ==> (#[trigger] t[i]).wf()
}

/// `conj(t) c` in `F_p2`.
fn conj_mul(t0: Fq, t1: Fq, c: &Fq2) -> (r: Fq2)
    requires t0.wf(), t1.wf(), c.wf(),
    ensures r.wf(), fq2v(r) == red2(mul2(conj((t0.v(), t1.v())), fq2v(*c))),
{
    let x = Fq2 { c0: t0, c1: fq::neg(&t1) };
    let r = mul2x(&x, c);
    proof {
        lemma_q_pos();
        lemma_mod_bound(t0.v() * 1, P());
        assert(t0.v() % P() == t0.v()) by { lemma_small_mod(t0.v() as nat, P() as nat); }
        assert(fq2v(x) == red2(conj((t0.v(), t1.v()))));
        lemma_red2_mul(conj((t0.v(), t1.v())), fq2v(*c));
    }
    r
}

pub proof fn lemma_fc1_cg(x: F6, y: F6, c: (F2, F2, F2))
    requires red6(x) == red6(y),
    ensures red6(fc1(x, c)) == red6(fc1(y, c)),
{
    lemma_conj_cg(x.0, y.0, c.0);
    lemma_conj_cg(x.1, y.1, c.1);
    lemma_conj_cg(x.2, y.2, c.2);
}

proof fn lemma_conj_cg(x: F2, y: F2, c: F2)
    requires red2(x) == red2(y),
    ensures red2(mul2(conj(x), c)) == red2(mul2(conj(y), c)),
{
    lemma_cg_add(0, 0, x.1, y.1);
    assert(red2(conj(x)) == red2(conj(y)));
    lemma_red2_mul(conj(x), c);
    lemma_red2_mul(conj(y), c);
}

fn fc1_exec(t: &[Fq; 6], c: &[Fq2; 3]) -> (r: [Fq; 6])
    requires arr_wf(*t), c[0].wf(), c[1].wf(), c[2].wf(),
    ensures arr_wf(r), arr6(r) == red6(fc1(arr6(*t), (fq2v(c[0]), fq2v(c[1]), fq2v(c[2])))),
{
    proof { assert(t[0].wf() && t[1].wf() && t[2].wf() && t[3].wf() && t[4].wf() && t[5].wf()); }
    let r0 = conj_mul(t[0], t[1], &c[0]);
    let r1 = conj_mul(t[2], t[3], &c[1]);
    let r2 = conj_mul(t[4], t[5], &c[2]);
    let r = [r0.c0, r0.c1, r1.c0, r1.c1, r2.c0, r2.c1];
    proof {
        assert forall|i: int| 0 <= i < 6 implies (#[trigger] r[i]).wf() by {}
    }
    r
}

/// The unit vector `e_i` of `F_p6`.
pub open spec fn unit6(i: int) -> F6 {
    (
        (if i == 0 { 1int } else { 0 }, if i == 1 { 1int } else { 0 }),
        (if i == 2 { 1int } else { 0 }, if i == 3 { 1int } else { 0 }),
        (if i == 4 { 1int } else { 0 }, if i == 5 { 1int } else { 0 }),
    )
}

fn unit_exec(i: usize) -> (r: [Fq; 6])
    requires i < 6,
    ensures arr_wf(r), arr6(r) == unit6(i as int),
{
    let z = fq::zero();
    let mut r = [z, z, z, z, z, z];
    r[i] = fq::one();
    proof {
        assert forall|j: int| 0 <= j < 6 implies (#[trigger] r[j]).wf() by {}
    }
    r
}

/// The images `Frob_k(e_i) / kappa_k`, as rows of nonzero coordinates.
pub open spec fn frob_row_ok(row: Seq<(usize, Fq)>, k: nat, i: int) -> bool {
    &&& forall|j: int| 0 <= j < row.len() ==> (#[trigger] row[j]).0 < 6 && row[j].1.wf()
    &&& forall|kk: int| 0 <= kk < 6 ==> #[trigger] rowk(row, kk) == c6(red6(fck(k, unit6(i), fcc())), kk)
}

/// The nonzero coordinates of `t` as a row.
fn sparse_row(t: &[Fq; 6]) -> (row: Vec<(usize, Fq)>)
    requires arr_wf(*t),
    ensures
        forall|j: int| 0 <= j < row@.len() ==> (#[trigger] row@[j]).0 < 6 && row@[j].1.wf(),
        forall|kk: int| 0 <= kk < 6 ==> #[trigger] rowk(row@, kk) == c6(arr6(*t), kk),
{
    let mut row: Vec<(usize, Fq)> = Vec::new();
    let mut k: usize = 0;
    while k < 6
        invariant
            k <= 6, arr_wf(*t),
            forall|j: int| 0 <= j < row@.len() ==> (#[trigger] row@[j]).0 < k && row@[j].1.wf(),
            forall|kk: int| 0 <= kk < 6 ==> #[trigger] rowk(row@, kk) == (if kk < k { c6(arr6(*t), kk) } else { 0 }),
        decreases 6 - k,
    {
        let ghost r0 = row@;
        proof { assert(t[k as int].wf()); }
        if !fq::is_zero(&t[k]) {
            row.push((k, t[k]));
        }
        proof {
            assert forall|kk: int| 0 <= kk < 6 implies #[trigger] rowk(row@, kk) == (if kk < k + 1 { c6(arr6(*t), kk) } else { 0 }) by {
                assert(rowk(r0, kk) == (if kk < k { c6(arr6(*t), kk) } else { 0 }));
                if t[k as int].v() != 0 {
                    lemma_gsum_push(r0, (k, t[k as int]), rkf(kk));
                }
            }
            assert forall|j: int| 0 <= j < row@.len() implies (#[trigger] row@[j]).0 < k + 1 && row@[j].1.wf() by {
                if j < r0.len() { assert(row@[j] == r0[j]); }
            }
        }
        k = k + 1;
    }
    row
}

/// The matrix of the Frobenius class map `fck(k, ., fcc())`, or `None`
/// if `kappa` has no inverse.
pub fn frob_class_map(k: u32) -> (r: Option<LMap>)
    ensures
        r is Some ==> r->0.len() == 6 && mwf(r->0@) && is_inv(kap(), inv2(kap()))
            && forall|i: int| 0 <= i < 6 ==> #[trigger] frob_row_ok(r->0@[i]@, k as nat, i),
{
    proof { lemma_exps(); }
    let x = xi_exec();
    let kp = fq2_pow(&x, &E6);
    let ki = match inv2x(&kp) {
        None => { return None; },
        Some(ki) => ki,
    };
    let cy = fq2_pow(&x, &E2);
    let c = [ki, kp, cy];
    proof {
        assert(fq2v(c[0]) == fcc().0 && fq2v(c[1]) == fcc().1 && fq2v(c[2]) == fcc().2);
        lemma_pw2_canon(xi(), ((P() - 1) / 6) as nat);
    }
    let mut m: LMap = Vec::new();
    let mut i: usize = 0;
    while i < 6
        invariant
            i <= 6, m.len() == i, c[0].wf(), c[1].wf(), c[2].wf(),
            (fq2v(c[0]), fq2v(c[1]), fq2v(c[2])) == fcc(),
            forall|ii: int| 0 <= ii < i ==> #[trigger] frob_row_ok(m@[ii]@, k as nat, ii),
        decreases 6 - i,
    {
        let mut t = unit_exec(i);
        let mut s: u32 = 0;
        proof { lemma_red6_unit(i as int); }
        while s < k
            invariant
                s <= k, arr_wf(t), c[0].wf(), c[1].wf(), c[2].wf(), (fq2v(c[0]), fq2v(c[1]), fq2v(c[2])) == fcc(),
                arr6(t) == red6(fck(s as nat, unit6(i as int), fcc())),
            decreases k - s,
        {
            let ghost t0 = t;
            t = fc1_exec(&t, &c);
            proof {
                lemma_red6_twice(fck(s as nat, unit6(i as int), fcc()));
                lemma_fc1_cg(arr6(t0), fck(s as nat, unit6(i as int), fcc()), fcc());
                assert(fck((s + 1) as nat, unit6(i as int), fcc()) == fc1(fck(s as nat, unit6(i as int), fcc()), fcc()));
            }
            s = s + 1;
        }
        let row = sparse_row(&t);
        let ghost m0 = m@;
        m.push(row);
        proof {
            assert forall|ii: int| 0 <= ii < i + 1 implies #[trigger] frob_row_ok(m@[ii]@, k as nat, ii) by {
                if ii < i { assert(m@[ii] == m0[ii]); }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|ii: int, j: int| 0 <= ii < m@.len() && 0 <= j < m@[ii].len() implies (#[trigger] m@[ii]@[j]).0 < m@.len() && m@[ii]@[j].1.wf() by {
            assert(frob_row_ok(m@[ii]@, k as nat, ii));
        }
    }
    Some(m)
}

proof fn lemma_red6_twice(t: F6)
    ensures red6(red6(t)) == red6(t),
{
    lemma_red2_is_canon(t.0);
    lemma_red2_is_canon(t.1);
    lemma_red2_is_canon(t.2);
}

proof fn lemma_red6_unit(i: int)
    ensures red6(unit6(i)) == unit6(i),
{
    lemma_q_pos();
    lemma_small_mod(0, P() as nat);
    lemma_small_mod(1, P() as nat);
}


// ---------------------------------------------------------------------
// The matrices as linear maps
// ---------------------------------------------------------------------

pub open spec fn sc6(m: int, t: F6) -> F6 {
    ((m * t.0.0, m * t.0.1), (m * t.1.0, m * t.1.1), (m * t.2.0, m * t.2.1))
}

proof fn lemma_cm2(s: F2, t: F2, m: int, c: F2)
    ensures
        mul2(conj(add2(s, t)), c) == add2(mul2(conj(s), c), mul2(conj(t), c)),
        mul2(conj((m * s.0, m * s.1)), c) == (m * mul2(conj(s), c).0, m * mul2(conj(s), c).1),
{
    reveal(mul2);
    assert((s.0 + t.0) * c.0 - (-(s.1 + t.1)) * c.1 == (s.0 * c.0 - (-s.1) * c.1) + (t.0 * c.0 - (-t.1) * c.1)) by (nonlinear_arith);
    assert((s.0 + t.0) * c.1 + (-(s.1 + t.1)) * c.0 == (s.0 * c.1 + (-s.1) * c.0) + (t.0 * c.1 + (-t.1) * c.0)) by (nonlinear_arith);
    assert((m * s.0) * c.0 - (-(m * s.1)) * c.1 == m * (s.0 * c.0 - (-s.1) * c.1)) by (nonlinear_arith);
    assert((m * s.0) * c.1 + (-(m * s.1)) * c.0 == m * (s.0 * c.1 + (-s.1) * c.0)) by (nonlinear_arith);
}

/// `fck` is linear over the integers.
pub proof fn lemma_fck_lin(k: nat, s: F6, t: F6, m: int, c: (F2, F2, F2))
    ensures fck(k, add6(s, t), c) == add6(fck(k, s, c), fck(k, t, c)), fck(k, sc6(m, t), c) == sc6(m, fck(k, t, c)),
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_fck_lin(k1, s, t, m, c);
        let (fs, ft) = (fck(k1, s, c), fck(k1, t, c));
        lemma_cm2(fs.0, ft.0, m, c.0);
        lemma_cm2(fs.1, ft.1, m, c.1);
        lemma_cm2(fs.2, ft.2, m, c.2);
        lemma_cm2(ft.0, ft.0, m, c.0);
        lemma_cm2(ft.1, ft.1, m, c.1);
        lemma_cm2(ft.2, ft.2, m, c.2);
    }
}

/// `t = sum_i t_i e_i`, and the image of `t` is `sum_i t_i fck(e_i)`.
pub proof fn lemma_fck_dec(k: nat, t: F6, c: (F2, F2, F2), kk: int)
    requires 0 <= kk < 6,
    ensures
        c6(fck(k, t, c), kk) == t.0.0 * c6(fck(k, unit6(0), c), kk) + t.0.1 * c6(fck(k, unit6(1), c), kk)
            + t.1.0 * c6(fck(k, unit6(2), c), kk) + t.1.1 * c6(fck(k, unit6(3), c), kk)
            + t.2.0 * c6(fck(k, unit6(4), c), kk) + t.2.1 * c6(fck(k, unit6(5), c), kk),
{
    let z = zero6();
    let (t0, t1, t2, t3, t4, t5) = (t.0.0, t.0.1, t.1.0, t.1.1, t.2.0, t.2.1);
    let u0 = sc6(t0, unit6(0));
    let u1 = sc6(t1, unit6(1));
    let u2 = sc6(t2, unit6(2));
    let u3 = sc6(t3, unit6(3));
    let u4 = sc6(t4, unit6(4));
    let u5 = sc6(t5, unit6(5));
    let s4 = add6(u4, u5);
    let s3 = add6(u3, s4);
    let s2 = add6(u2, s3);
    let s1 = add6(u1, s2);
    let s0 = add6(u0, s1);
    assert(t0 * 1 == t0 && t0 * 0 == 0 && t1 * 1 == t1 && t1 * 0 == 0 && t2 * 1 == t2 && t2 * 0 == 0);
    assert(t3 * 1 == t3 && t3 * 0 == 0 && t4 * 1 == t4 && t4 * 0 == 0 && t5 * 1 == t5 && t5 * 0 == 0);
    assert(s0.0 == t.0 && s0.1 == t.1 && s0.2 == t.2);
    lemma_fck_lin(k, z, unit6(0), t0, c);
    lemma_fck_lin(k, z, unit6(1), t1, c);
    lemma_fck_lin(k, z, unit6(2), t2, c);
    lemma_fck_lin(k, z, unit6(3), t3, c);
    lemma_fck_lin(k, z, unit6(4), t4, c);
    lemma_fck_lin(k, z, unit6(5), t5, c);
    lemma_fck_lin(k, u4, u5, 0, c);
    lemma_fck_lin(k, u3, s4, 0, c);
    lemma_fck_lin(k, u2, s3, 0, c);
    lemma_fck_lin(k, u1, s2, 0, c);
    lemma_fck_lin(k, u0, s1, 0, c);
}

/// `c6` of a reduced vector is the reduced coordinate.
proof fn lemma_c6_red(t: F6, kk: int)
    requires 0 <= kk < 6,
    ensures c6(red6(t), kk) == c6(t, kk) % P(),
{
}

proof fn lemma_sum6_cg(r0: int, r1: int, r2: int, r3: int, r4: int, r5: int, f0: int, f1: int, f2: int, f3: int, f4: int, f5: int,
    x0: int, x1: int, x2: int, x3: int, x4: int, x5: int)
    requires cg(r0, f0), cg(r1, f1), cg(r2, f2), cg(r3, f3), cg(r4, f4), cg(r5, f5),
    ensures cg(r0 * x0 + r1 * x1 + r2 * x2 + r3 * x3 + r4 * x4 + r5 * x5, x0 * f0 + x1 * f1 + x2 * f2 + x3 * f3 + x4 * f4 + x5 * f5),
{
    lemma_cg_mul(r0, f0, x0, x0);
    lemma_cg_mul(r1, f1, x1, x1);
    lemma_cg_mul(r2, f2, x2, x2);
    lemma_cg_mul(r3, f3, x3, x3);
    lemma_cg_mul(r4, f4, x4, x4);
    lemma_cg_mul(r5, f5, x5, x5);
    lemma_cg_add(r0 * x0, f0 * x0, r1 * x1, f1 * x1);
    lemma_cg_add(r0 * x0 + r1 * x1, f0 * x0 + f1 * x1, r2 * x2, f2 * x2);
    lemma_cg_add(r0 * x0 + r1 * x1 + r2 * x2, f0 * x0 + f1 * x1 + f2 * x2, r3 * x3, f3 * x3);
    lemma_cg_add(r0 * x0 + r1 * x1 + r2 * x2 + r3 * x3, f0 * x0 + f1 * x1 + f2 * x2 + f3 * x3, r4 * x4, f4 * x4);
    lemma_cg_add(r0 * x0 + r1 * x1 + r2 * x2 + r3 * x3 + r4 * x4, f0 * x0 + f1 * x1 + f2 * x2 + f3 * x3 + f4 * x4, r5 * x5, f5 * x5);
    assert(f0 * x0 + f1 * x1 + f2 * x2 + f3 * x3 + f4 * x4 + f5 * x5 == x0 * f0 + x1 * f1 + x2 * f2 + x3 * f3 + x4 * f4 + x5 * f5)
        by (nonlinear_arith);
}

/// One row of the Frobenius class matrix, reduced.
proof fn lemma_frob_row(m: Seq<Vec<(usize, Fq)>>, k: nat, i: int, kk: int)
    requires 0 <= i < 6, 0 <= kk < 6, i < m.len(), frob_row_ok(m[i]@, k, i),
    ensures cg(rowk(m[i]@, kk), c6(fck(k, unit6(i), fcc()), kk)),
{
    lemma_c6_red(fck(k, unit6(i), fcc()), kk);
    lemma_cg_mod(c6(fck(k, unit6(i), fcc()), kk));
}

/// The Frobenius class matrix applied to `x` gives `fck(k, x)`.
pub proof fn lemma_frob_map(m: Seq<Vec<(usize, Fq)>>, k: nat, x: Seq<VLin>, a: Asg, kk: int)
    requires m.len() == 6, x.len() >= 6, 0 <= kk < 6, forall|i: int| 0 <= i < 6 ==> #[trigger] frob_row_ok(m[i]@, k, i),
    ensures cg(mapk(m, 6, x, a, kk), c6(fck(k, val6(x, a), fcc()), kk)),
{
    reveal_with_fuel(mapk, 7);
    lemma_frob_row(m, k, 0, kk);
    lemma_frob_row(m, k, 1, kk);
    lemma_frob_row(m, k, 2, kk);
    lemma_frob_row(m, k, 3, kk);
    lemma_frob_row(m, k, 4, kk);
    lemma_frob_row(m, k, 5, kk);
    lemma_sum6_cg(rowk(m[0]@, kk), rowk(m[1]@, kk), rowk(m[2]@, kk), rowk(m[3]@, kk), rowk(m[4]@, kk), rowk(m[5]@, kk),
        c6(fck(k, unit6(0), fcc()), kk), c6(fck(k, unit6(1), fcc()), kk), c6(fck(k, unit6(2), fcc()), kk),
        c6(fck(k, unit6(3), fcc()), kk), c6(fck(k, unit6(4), fcc()), kk), c6(fck(k, unit6(5), fcc()), kk),
        lv(x[0], a), lv(x[1], a), lv(x[2], a), lv(x[3], a), lv(x[4], a), lv(x[5], a));
    lemma_fck_dec(k, val6(x, a), fcc(), kk);
}

/// The rows of `x -> x v`: `e_0..e_3` shift by two, `v^3 = xi` and `u v^3 = u xi`.
pub open spec fn vmul_ok(m: Seq<Vec<(usize, Fq)>>) -> bool {
    &&& m.len() == 6
    &&& m[0]@.len() == 1 && m[0]@[0].0 == 2 && m[0]@[0].1.v() == 1
    &&& m[1]@.len() == 1 && m[1]@[0].0 == 3 && m[1]@[0].1.v() == 1
    &&& m[2]@.len() == 1 && m[2]@[0].0 == 4 && m[2]@[0].1.v() == 1
    &&& m[3]@.len() == 1 && m[3]@[0].0 == 5 && m[3]@[0].1.v() == 1
    &&& m[4]@.len() == 2 && m[4]@[0].0 == 0 && m[4]@[0].1.v() == 9 && m[4]@[1].0 == 1 && m[4]@[1].1.v() == 1
    &&& m[5]@.len() == 2 && m[5]@[0].0 == 0 && m[5]@[0].1.v() == P() - 1 && m[5]@[1].0 == 1 && m[5]@[1].1.v() == 9
}

fn one_row(k: usize, c: Fq) -> (r: Vec<(usize, Fq)>)
    ensures r@ == seq![(k, c)],
{
    let mut r = Vec::new();
    r.push((k, c));
    proof { assert(r@ =~= seq![(k, c)]); }
    r
}

/// The matrix of `x -> x v` in `F_p6` (`fq6_linmap(|e| e * v)`).
pub fn vmul_map() -> (m: LMap)
    ensures vmul_ok(m@), mwf(m@),
{
    let one = fq::one();
    let nine = fq::from_u64(9);
    let m1 = fq::neg(&one);
    proof { lemma_small_mod(9, P() as nat); lemma_q_pos(); assert((-1int) % P() == P() - 1) by (compute_only); }
    let mut m: LMap = Vec::new();
    m.push(one_row(2, one));
    m.push(one_row(3, one));
    m.push(one_row(4, one));
    m.push(one_row(5, one));
    let mut r4 = one_row(0, nine);
    r4.push((1, one));
    let mut r5 = one_row(0, m1);
    r5.push((1, nine));
    m.push(r4);
    m.push(r5);
    proof {
        assert forall|i: int, j: int| 0 <= i < m@.len() && 0 <= j < m@[i].len() implies (#[trigger] m@[i]@[j]).0 < m@.len() && m@[i]@[j].1.wf() by {}
    }
    m
}
/// The row sums of the `v`-matrix.
proof fn lemma_vrows(m: Seq<Vec<(usize, Fq)>>, kk: int)
    requires vmul_ok(m), 0 <= kk < 6,
    ensures
        rowk(m[0]@, kk) == (if kk == 2 { 1int } else { 0 }),
        rowk(m[1]@, kk) == (if kk == 3 { 1int } else { 0 }),
        rowk(m[2]@, kk) == (if kk == 4 { 1int } else { 0 }),
        rowk(m[3]@, kk) == (if kk == 5 { 1int } else { 0 }),
        rowk(m[4]@, kk) == (if kk == 0 { 9int } else if kk == 1 { 1int } else { 0 }),
        rowk(m[5]@, kk) == (if kk == 0 { P() - 1 } else if kk == 1 { 9int } else { 0 }),
{
    reveal_with_fuel(gsum, 3);
    assert(m[0]@.drop_last() =~= Seq::<(usize, Fq)>::empty());
    assert(m[1]@.drop_last() =~= Seq::<(usize, Fq)>::empty());
    assert(m[2]@.drop_last() =~= Seq::<(usize, Fq)>::empty());
    assert(m[3]@.drop_last() =~= Seq::<(usize, Fq)>::empty());
    assert(m[4]@.drop_last().drop_last() =~= Seq::<(usize, Fq)>::empty());
    assert(m[5]@.drop_last().drop_last() =~= Seq::<(usize, Fq)>::empty());
    assert(m[4]@.drop_last().last() == m[4]@[0]);
    assert(m[5]@.drop_last().last() == m[5]@[0]);
}

/// The coordinates of `t v = (xi t2, t0, t1)`.
proof fn lemma_vshift_c6(t: F6)
    ensures
        c6(mul6(t, v6()), 0) == 9 * t.2.0 - t.2.1, c6(mul6(t, v6()), 1) == t.2.0 + 9 * t.2.1,
        c6(mul6(t, v6()), 2) == t.0.0, c6(mul6(t, v6()), 3) == t.0.1,
        c6(mul6(t, v6()), 4) == t.1.0, c6(mul6(t, v6()), 5) == t.1.1,
{
    lemma_fp6_basics(t);
    reveal(mul2);
}

/// The `v`-matrix applied to `x` gives `x v`.
pub proof fn lemma_vmul_map(m: Seq<Vec<(usize, Fq)>>, x: Seq<VLin>, a: Asg, kk: int)
    requires vmul_ok(m), x.len() >= 6, 0 <= kk < 6,
    ensures cg(mapk(m, 6, x, a, kk), c6(mul6(val6(x, a), v6()), kk)),
{
    reveal_with_fuel(mapk, 7);
    lemma_vrows(m, kk);
    lemma_vshift_c6(val6(x, a));
    let (x4, x5) = (lv(x[4], a), lv(x[5], a));
    if kk == 0 {
        lemma_cg_mod(-1);
        lemma_cg_mul(P() - 1, -1, x5, x5);
        lemma_cg_add(9 * x4, 9 * x4, (P() - 1) * x5, -1 * x5);
    }
}

} // verus!
