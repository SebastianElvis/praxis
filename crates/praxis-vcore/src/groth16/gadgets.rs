//! The relations of the gadgets of `praxis-groth16/src/gadgets.rs` and what
//! they enforce (DESIGN 3, 9).
//!
//! A gadget emits relations with `QExpr::add_alg` (a row of a table of
//! `tower.rs`), `add_prod`, `add_lin` and constants. The spec functions
//! below give the values of these relations at the values of the inputs,
//! in the same order as the code. Each lemma shows: all values are `0`
//! modulo `p` exactly when the intended statement holds in the tower.
//! The tower statements then feed the class lemmas of `algebra.rs`.
use super::algebra::*;
#[cfg(verus_keep_ghost)]
use super::encode_spec::lemma_mod0_comb;
use super::tower::*;
use crate::math::modq::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `a b` in `F_p2` by the table (the relations of `add_alg(fp2(), ..)`).
pub open spec fn t2(a: F2, b: F2) -> F2 {
    (tab2(a, b, 0), tab2(a, b, 1))
}

/// `a b` in `F_p6` by the table.
pub open spec fn t6(a: F6, b: F6) -> F6 {
    ((tab6(a, b, 0), tab6(a, b, 1)), (tab6(a, b, 2), tab6(a, b, 3)), (tab6(a, b, 4), tab6(a, b, 5)))
}

pub proof fn lemma_t2(a: F2, b: F2)
    ensures t2(a, b) == mul2(a, b),
{
    lemma_fp2_table(a, b);
}

pub proof fn lemma_t6(a: F6, b: F6)
    ensures t6(a, b) == mul6(a, b),
{
    lemma_fp6_table(a, b, 0);
    lemma_fp6_table(a, b, 1);
    lemma_fp6_table(a, b, 2);
    lemma_fp6_table(a, b, 3);
    lemma_fp6_table(a, b, 4);
    lemma_fp6_table(a, b, 5);
}

/// `c a` for a constant `c` in `F_p` (`ext_scale`).
pub open spec fn sc2(c: int, a: F2) -> F2 {
    (c * a.0, c * a.1)
}

/// `x ~ y` in `F_p2`.
pub open spec fn eq2(x: F2, y: F2) -> bool {
    z2(sub2(x, y))
}

// ---------------------------------------------------------------------
// F_p gadgets
// ---------------------------------------------------------------------

/// `fp_div`: the relation `y z - x`. With `x = 1` it forces `y != 0`.
pub proof fn lemma_fp_div(x: int, y: int, z: int)
    ensures dp(y * z - x) && x % P() == 1 ==> !dp(y),
{
    lemma_q_pos();
    if dp(y * z - x) && x % P() == 1 && dp(y) {
        lemma_mod0_comb(y * z - x, y, -z, P());
        assert((y * z - x) + (-z) * y == -x) by (nonlinear_arith);
        lemma_mod0_comb(-x, 0, 0, P());
        lemma_mod0_comb(0, -x, -1, P());
        assert(0 + (-1) * (-x) == x);
    }
}

/// `g1_on_curve`: `x x - xx` (from `mul(fp(), ..)`) and `y y - x xx - 3`.
/// Both vanish exactly when `xx = x^2` and `y^2 = x^3 + 3`.
pub proof fn lemma_g1_on_curve(x: int, y: int, xx: int)
    ensures
        (dp(x * x - xx) && dp(y * y - x * xx - 3)) == (dp(xx - x * x) && dp(y * y - x * (x * x) - 3)),
{
    lemma_q_pos();
    let (r1, r2) = (x * x - xx, y * y - x * xx - 3);
    assert(y * y - x * (x * x) - 3 == r2 + (-x) * r1) by (nonlinear_arith) requires r1 == x * x - xx, r2 == y * y - x * xx - 3;
    assert(r2 == (y * y - x * (x * x) - 3) + x * (-(xx - x * x)) + 0) by (nonlinear_arith) requires r2 == y * y - x * xx - 3;
    if dp(r1) && dp(r2) {
        lemma_mod0_comb(r2, r1, -x, P());
        lemma_mod0_comb(0, r1, -1, P());
    }
    if dp(xx - x * x) && dp(y * y - x * (x * x) - 3) {
        lemma_mod0_comb(0, xx - x * x, -1, P());
        lemma_mod0_comb(y * y - x * (x * x) - 3, -(xx - x * x), x, P());
        lemma_mod0_comb(0, xx - x * x, -1, P());
    }
}

/// `bits_exclusive`: the raw constraint `b1 b2 = 0` on two bits.
pub proof fn lemma_bits_exclusive(b1: bool, b2: bool)
    ensures ((if b1 { 1int } else { 0 }) * (if b2 { 1int } else { 0 }) == 0) == !(b1 && b2),
{
}

// ---------------------------------------------------------------------
// Curve gadgets over F_p2 (DESIGN 3.2, 3.3)
// ---------------------------------------------------------------------

/// `g2_on_curve`: `x x - xx` and `y y - x xx - b'`.
pub proof fn lemma_g2_on_curve(x: F2, y: F2, xx: F2, b: F2)
    ensures
        (z2(sub2(t2(x, x), xx)) && z2(sub2(sub2(t2(y, y), t2(x, xx)), b))) == (eq2(mul2(x, x), xx) && eq2(
            mul2(y, y),
            add2(mul2(x, xx), b),
        )),
{
    lemma_t2(x, x);
    lemma_t2(y, y);
    lemma_t2(x, xx);
}

/// `g2_double`: `lambda (2 y) - 3 x x`. It vanishes exactly when
/// `lambda (2 y) = 3 x^2`.
pub proof fn lemma_g2_double(x: F2, y: F2, lam: F2)
    ensures
        z2(sub2(t2(lam, sc2(2, y)), sc2(3, t2(x, x)))) == eq2(mul2(lam, add2(y, y)), sc2(3, mul2(x, x))),
{
    lemma_t2(lam, sc2(2, y));
    lemma_t2(x, x);
    assert(sc2(2, y) == add2(y, y));
}

/// `g2_chord`: `lambda (x_T - x_Q) - (y_T - y_Q)` and `z (x_T - x_Q) - 1`.
/// They vanish exactly when `lambda dx = dy` and `z dx = 1`. Then
/// `dx != 0`, so `x_T != x_Q`.
pub proof fn lemma_g2_chord(xt: F2, yt: F2, xq: F2, yq: F2, lam: F2, z: F2)
    ensures
        ({
            let (dx, dy) = (sub2(xt, xq), sub2(yt, yq));
            &&& (z2(sub2(t2(lam, dx), dy)) && z2(sub2(t2(z, dx), (1, 0)))) == (eq2(mul2(lam, dx), dy) && eq2(mul2(z, dx), (1, 0)))
            &&& eq2(mul2(z, dx), (1, 0)) ==> !z2(dx)
        }),
{
    let dx = sub2(xt, xq);
    lemma_t2(lam, dx);
    lemma_t2(z, dx);
    if eq2(mul2(z, dx), (1, 0)) && z2(dx) {
        reveal(mul2);
        lemma_q_pos();
        let m = mul2(z, dx);
        lemma_mod0_comb(0, dx.0, z.0, P());
        lemma_mod0_comb(z.0 * dx.0, dx.1, -z.1, P());
        assert(0 + z.0 * dx.0 == z.0 * dx.0);
        assert(z.0 * dx.0 + (-z.1) * dx.1 == m.0) by (nonlinear_arith) requires m.0 == z.0 * dx.0 - z.1 * dx.1;
        lemma_mod0_comb(m.0, m.0 - 1, -1, P());
        assert(m.0 + (-1) * (m.0 - 1) == 1);
        lemma_small_mod(1, P() as nat);
    }
}

/// `finish_point`: `x' - lambda^2 + x_T + x_Q` and
/// `y' - lambda (x_T - x') + y_T`. They vanish exactly when
/// `x' = lambda^2 - x_T - x_Q` and `y' = lambda (x_T - x') - y_T`.
pub proof fn lemma_finish_point(xt: F2, yt: F2, xq: F2, lam: F2, x2: F2, y2: F2)
    ensures
        (z2(add2(add2(sub2(x2, t2(lam, lam)), xt), xq)) && z2(add2(sub2(y2, t2(lam, sub2(xt, x2))), yt))) == (eq2(
            x2,
            sub2(sub2(mul2(lam, lam), xt), xq),
        ) && eq2(y2, sub2(mul2(lam, sub2(xt, x2)), yt))),
{
    lemma_t2(lam, lam);
    lemma_t2(lam, sub2(xt, x2));
}

/// `line_coeffs_scaled`: `y_A mu' - lambda x_T + y_T` and
/// `a lambda - nu'` (with `y_A`, `a` in `F_p`, embedded in `F_p2`).
pub proof fn lemma_line_coeffs_scaled(lam: F2, xt: F2, yt: F2, ya: int, a: int, mu: F2, nu: F2)
    ensures
        (z2(add2(sub2(t2((ya, 0), mu), t2(lam, xt)), yt)) && z2(sub2(t2((a, 0), lam), nu))) == (eq2(
            mul2((ya, 0), mu),
            sub2(mul2(lam, xt), yt),
        ) && eq2(mul2((a, 0), lam), nu)),
{
    lemma_t2((ya, 0), mu);
    lemma_t2(lam, xt);
    lemma_t2((a, 0), lam);
}

/// `psi` maps `x` to `conj(x) c` with `fp2_mul_const`.
pub proof fn lemma_psi_coord(x: F2, c: F2)
    ensures ((x.0 * c.0 - (-x.1) * c.1), (x.0 * c.1 + (-x.1) * c.0)) == mul2(conj(x), c),
{
    reveal(mul2);
}

// ---------------------------------------------------------------------
// Class gadgets over F_p6 (DESIGN 3.1, 3.3)
// ---------------------------------------------------------------------

/// `cls_enforce_mul`: `t3 (t1 + t2) - t1 t2 - v` (the product `t1 t2` in
/// either order). It vanishes exactly when the hypothesis of
/// `lemma_cls_mul` holds.
pub proof fn lemma_cls_enforce_mul(t1: F6, t2v: F6, t3: F6, swap: bool)
    ensures
        ({
            let p12 = if swap { t6(t2v, t1) } else { t6(t1, t2v) };
            z6(sub6(sub6(t6(t3, add6(t1, t2v)), p12), v6())) == eq6(mul6(t3, add6(t1, t2v)), add6(mul6(t1, t2v), v6()))
        }),
{
    lemma_t6(t3, add6(t1, t2v));
    lemma_t6(t1, t2v);
    lemma_t6(t2v, t1);
    lemma_fp6_comm(t1, t2v);
}

/// `cls_sq`: `t' (2 t) - t t - v`, the hypothesis of `lemma_cls_sq`.
pub proof fn lemma_cls_sq_rel(t: F6, t2v: F6)
    ensures z6(sub6(sub6(t6(t2v, add6(t, t)), t6(t, t)), v6())) == eq6(mul6(t2v, add6(t, t)), add6(mul6(t, t), v6())),
{
    lemma_t6(t2v, add6(t, t));
    lemma_t6(t, t);
}

/// `cls_line_pair`: `sigma (ba + bc) - bc (ba v) - 1` (the product in
/// either order), with `ba v` given as `bav`. It vanishes exactly when the
/// hypothesis of `lemma_line_pair` holds.
pub proof fn lemma_cls_line_pair(ba: F6, bc: F6, sigma: F6, bav: F6, swap: bool)
    requires bav == mul6(ba, v6()),
    ensures
        ({
            let p = if swap { t6(bav, bc) } else { t6(bc, bav) };
            z6(sub6(sub6(t6(sigma, add6(ba, bc)), p), one6())) == eq6(mul6(sigma, add6(ba, bc)), add6(one6(), mul6(bc, mul6(ba, v6()))))
        }),
{
    lemma_t6(sigma, add6(ba, bc));
    lemma_t6(bc, bav);
    lemma_t6(bav, bc);
    lemma_fp6_comm(bc, bav);
}

/// `beta_a`: `(-nu', mu', 0)` is `mu' v - nu'`.
pub proof fn lemma_beta_a(mu: F2, nu: F2)
    ensures (sub2((0, 0), nu), mu, (0int, 0int)) == sub6(mul6(v6(), (mu, (0, 0), (0, 0))), (nu, (0, 0), (0, 0))),
{
    lemma_fp6_basics((mu, (0, 0), (0, 0)));
    lemma_fp2_units(xi());
}

/// `beta_c`: `(-lambda_d a_C, mu_d c', 0)` is `mu_d c' v - lambda_d a_C`.
pub proof fn lemma_beta_c(lam: F2, mu: F2, ac: int, cc: int)
    ensures
        (sub2((0, 0), sc2(ac, lam)), sc2(cc, mu), (0int, 0int)) == sub6(mul6(v6(), (sc2(cc, mu), (0, 0), (0, 0))), (sc2(ac, lam), (0, 0), (0, 0))),
{
    lemma_fp6_basics((sc2(cc, mu), (0, 0), (0, 0)));
    lemma_fp2_units(xi());
}

} // verus!
