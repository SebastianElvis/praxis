//! Gadgets: extension-field and curve arithmetic as `F_p` relations.
//!
//! An extension element is a vector of affine forms ([`Ext`]): length 2
//! for `F_p2` and 6 for a class in `F_p6`.
//!
//! The relations come from Verus-verified functions of
//! `praxis_vcore::groth16::emit`: each one returns the relations of one
//! gadget, and its ensures state that they vanish exactly when the
//! statement of the gadget holds (DESIGN 9.2). This file only computes the
//! native values of the new variables (completeness) and allocates them.

use crate::builder::{vq, vq2, Builder, Lin};
use crate::consts::*;
use ark_bn254::{Fq, Fq2, Fq6};
use ark_ff::{AdditiveGroup, Field, One, Zero};
use num_bigint::BigUint;
use praxis_vcore::groth16::emit;

pub use praxis_vcore::groth16::lin::{apply_map, ext_add, ext_neg, ext_scale, ext_sub, fp2_conj, fp2_mul_const};

pub type Ext = Vec<Lin>;

pub fn ext_const(v: &[Fq]) -> Ext {
    v.iter().map(|&c| Lin::constant(vq(c))).collect()
}

pub fn fq2_of(v: &[Fq]) -> Fq2 {
    Fq2::new(v[0], v[1])
}

/// Enforce `y^2 = x^3 + 3` on `E(F_p)`.
pub fn g1_on_curve(b: &mut Builder, x: &Lin, y: &Lin) {
    let xv = b.val(x);
    let xx = b.fp(xv * xv);
    b.enforce_all(emit::g1_on_curve(x, y, &xx));
}

/// A point of `E'(F_p2)` with coordinates as affine forms.
#[derive(Clone, Debug)]
pub struct G2Var {
    pub x: Ext,
    pub y: Ext,
}

impl G2Var {
    pub fn neg(&self) -> Self {
        G2Var { x: self.x.clone(), y: ext_neg(&self.y) }
    }
    pub fn val(&self, b: &Builder) -> crate::native::Pt {
        crate::native::Pt { x: fq2_of(&b.vals_of(&self.x)), y: fq2_of(&b.vals_of(&self.y)) }
    }
}

/// `psi(P)`. It is linear in the coordinates.
pub fn psi(p: &G2Var) -> G2Var {
    let (x, y) = emit::psi(&p.x, &p.y).expect("psi inputs");
    G2Var { x, y }
}

/// Enforce `y^2 = x^3 + b'` on `E'(F_p2)`.
pub fn g2_on_curve(b: &mut Builder, p: &G2Var) {
    let xx = b.alloc(&fp2().mul_vals(&b.vals_of(&p.x), &b.vals_of(&p.x)));
    b.enforce_all(emit::g2_on_curve(&p.x, &p.y, &xx));
}

/// Doubling of `T` on `E'`. Return the slope and `2T`.
///
/// It enforces `lambda (2 y) = 3 x^2`. A point of `E'(F_p2)` has `y != 0`
/// because `#E'(F_p2)` is odd, so `lambda` is unique.
pub fn g2_double(b: &mut Builder, t: &G2Var) -> (Ext, G2Var) {
    let (lv, nt) = crate::native::dbl(t.val(b));
    let lam = b.alloc(&fq2_to(&lv));
    b.enforce_all(emit::g2_double(&t.x, &t.y, &lam));
    let nt = finish_point(b, t, None, &lam, nt);
    (lam, nt)
}

/// The slope of the chord through `T` and `Q`. It also enforces
/// `z (x_T - x_Q) = 1`, so `x_T != x_Q` and the slope is unique.
pub fn g2_chord(b: &mut Builder, t: &G2Var, q: &G2Var) -> Ext {
    let (tv, qv) = (t.val(b), q.val(b));
    let (lv, _) = crate::native::add(tv, qv);
    let lam = b.alloc(&fq2_to(&lv));
    let z = b.alloc(&fq2_to(&(tv.x - qv.x).inverse().unwrap_or_default()));
    b.enforce_all(emit::g2_chord(&t.x, &t.y, &q.x, &q.y, &lam, &z));
    lam
}

/// `T + Q` on `E'`, with the inverse check. Return the slope and the sum.
pub fn g2_add(b: &mut Builder, t: &G2Var, q: &G2Var) -> (Ext, G2Var) {
    let lam = g2_chord(b, t, q);
    let (_, nt) = crate::native::add(t.val(b), q.val(b));
    let nt = finish_point(b, t, Some(q), &lam, nt);
    (lam, nt)
}

/// Given the slope, enforce `x' = lambda^2 - x_T - x_Q` and
/// `y' = lambda (x_T - x') - y_T` (with `Q = T` for doubling).
fn finish_point(b: &mut Builder, t: &G2Var, q: Option<&G2Var>, lam: &Ext, nv: crate::native::Pt) -> G2Var {
    let x = b.alloc(&fq2_to(&nv.x));
    let y = b.alloc(&fq2_to(&nv.y));
    let xq = q.map(|q| q.x.clone()).unwrap_or_else(|| t.x.clone());
    b.enforce_all(emit::finish_point(&t.x, &t.y, &xq, lam, &x, &y));
    G2Var { x, y }
}

/// `[s] P` by signed double-and-add on the NAF of `s >= 2`.
pub fn g2_mul(b: &mut Builder, p: &G2Var, s: &BigUint) -> G2Var {
    let mut d = naf(s);
    d.reverse();
    let mut t = p.clone();
    for &di in &d[1..] {
        t = g2_double(b, &t).1;
        if di != 0 {
            let q = if di > 0 { p.clone() } else { p.neg() };
            t = g2_add(b, &t, &q).1;
        }
    }
    t
}

/// Enforce `psi(P) = [6x^2] P`. With `P` on `E'`, this holds exactly when
/// `[r] P = O` (see `DESIGN.md`).
pub fn g2_subgroup_check(b: &mut Builder, p: &G2Var) {
    let t = g2_mul(b, p, &six_x_sq());
    let ps = psi(p);
    b.enforce_eq(&t.x, &ps.x);
    b.enforce_eq(&t.y, &ps.y);
}

/// The scalar `6x^2 = p - r` of the subgroup check.
pub fn six_x_sq() -> BigUint {
    let x = bn_x();
    let s = &x * &x * 6u32;
    assert_eq!(s, p_big() - r_big());
    s
}

/// The raw constraint `b_1 b_2 = 0` on two bits (verified `emit::bits_exclusive`).
pub fn bits_exclusive(b: &mut Builder, b1: &Lin, b2: &Lin) {
    let idx = |l: &Lin| match l.terms[0].0 {
        crate::builder::Atom::Bit(i) => i,
        _ => panic!("not a bit"),
    };
    b.raw(crate::builder::constraint_of(emit::bits_exclusive(idx(b1), idx(b2))));
}

// ---------------------------------------------------------------------
// Classes in F_p12^* / F_p6^*.
//
// An element `h = h0 + h1 w` with `h1 != 0` has the class of `tau + w`,
// `tau = h0 / h1` in `F_p6`. Elements of `F_p6^*` are `r`-th powers, so
// the final check only needs classes. A class costs 6 `F_p` values.
// ---------------------------------------------------------------------

/// The coordinates of `v` in `F_p6`.
pub fn v6() -> [Fq; 6] {
    fq6_to(&Fq6::new(Fq2::zero(), Fq2::one(), Fq2::zero()))
}

/// Enforce `t3 (t1 + t2) = t1 t2 + v`, that is,
/// `(t1 + w)(t2 + w) = (t1 + t2)(t3 + w)`.
pub fn cls_enforce_mul(b: &mut Builder, t1: &Ext, t2: &Ext, t3: &Ext) {
    b.enforce_all(emit::cls_enforce_mul(t1, t2, t3));
}

/// The class of `(t1 + w)(t2 + w)`.
pub fn cls_mul(b: &mut Builder, t1: &Ext, t2: &Ext) -> Ext {
    let (x, y) = (fq6_from(&b.vals_of(t1)), fq6_from(&b.vals_of(t2)));
    let v = fq6_from(&v6());
    let t3 = b.alloc(&fq6_to(&((x * y + v) * (x + y).inverse().unwrap_or_default())));
    cls_enforce_mul(b, t1, t2, &t3);
    t3
}

/// The class of `(t + w)^2`: `t' (2 t) = t^2 + v`.
pub fn cls_sq(b: &mut Builder, t: &Ext) -> Ext {
    let x = fq6_from(&b.vals_of(t));
    let v = fq6_from(&v6());
    let t2 = b.alloc(&fq6_to(&((x.square() + v) * x.double().inverse().unwrap_or_default())));
    b.enforce_all(emit::cls_sq(t, &t2));
    t2
}

/// The class `sigma` of `(1 + ba w)(1 + bc w)`:
/// `sigma (ba + bc) = 1 + ba bc v`.
pub fn cls_line_pair(b: &mut Builder, ba: &Ext, bc: &Ext) -> Ext {
    let (x, y) = (fq6_from(&b.vals_of(ba)), fq6_from(&b.vals_of(bc)));
    let v = fq6_from(&v6());
    let sv = (Fq6::one() + x * y * v) * (x + y).inverse().unwrap_or_default();
    let sigma = b.alloc(&fq6_to(&sv));
    b.enforce_all(emit::cls_line_pair(ba, bc, &sigma));
    sigma
}

/// Line values of a Miller step, scaled by `1 / y_A`:
/// `mu' y_A = lambda x_T - y_T` and `nu' = lambda a` with `a = x_A / y_A`.
/// The scaled line at `A` is `1 + (mu' v - nu') w`.
pub fn line_coeffs_scaled(b: &mut Builder, lam: &Ext, t: &G2Var, ya: &Lin, a: &Lin) -> (Ext, Ext) {
    let lv = fq2_of(&b.vals_of(lam));
    let tv = t.val(b);
    let yav = b.val(ya);
    let av = b.val(a);
    let mu = b.alloc(&fq2_to(&((lv * tv.x - tv.y) * Fq2::new(yav.inverse().unwrap_or_default(), Fq::zero()))));
    b.enforce_all(emit::line_coeffs_mu(lam, &t.x, &t.y, ya, &mu));
    let nu = b.alloc(&fq2_to(&(lv * Fq2::new(av, Fq::zero()))));
    b.enforce_all(emit::line_coeffs_nu(a, lam, &nu));
    (mu, nu)
}

/// `beta` of the scaled line at `A`: `mu' v - nu'` in `F_p6`.
pub fn beta_a(mu: &Ext, nu: &Ext) -> Ext {
    emit::beta_a(mu, nu).expect("beta_a inputs")
}

/// `beta` of a fixed line at `C`, scaled by `1 / y_C`:
/// `mu_d c' v - lambda_d a_C` with `a_C = x_C / y_C`, `c' = 1 / y_C`.
pub fn beta_c(line: &crate::native::Line, ac: &Lin, cc: &Lin) -> Ext {
    emit::beta_c(&vq2(line.lambda), &vq2(line.mu), ac, cc).expect("beta_c inputs")
}

/// A new value `z = x / y` in `F_p`, with the relation `z y = x`.
pub fn fp_div(b: &mut Builder, x: &Lin, y: &Lin) -> Lin {
    let zv = b.val(x) * b.val(y).inverse().unwrap_or_default();
    let z = b.fp(zv);
    b.enforce_all(emit::fp_div(x, y, &z));
    z
}
