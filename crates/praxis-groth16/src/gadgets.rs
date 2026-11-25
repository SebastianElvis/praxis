//! Gadgets: extension-field and curve arithmetic as `F_p` relations.
//!
//! An extension element is a vector of affine forms ([`Ext`]): length 2
//! for `F_p2` and 12 for `F_p12`.

use crate::builder::{Builder, Lin, QExpr};
use crate::consts::*;
use ark_bn254::{Fq, Fq12, Fq2, Fq6};
use ark_ff::{AdditiveGroup, Field, One, Zero};
use num_bigint::BigUint;
use praxis_bqs::{Constraint, LinComb, Product};

pub type Ext = Vec<Lin>;

pub fn ext_const(v: &[Fq]) -> Ext {
    v.iter().map(|&c| Lin::constant(c)).collect()
}
pub fn ext_add(x: &[Lin], y: &[Lin]) -> Ext {
    x.iter().zip(y).map(|(a, b)| a.add(b)).collect()
}
pub fn ext_sub(x: &[Lin], y: &[Lin]) -> Ext {
    x.iter().zip(y).map(|(a, b)| a.sub(b)).collect()
}
pub fn ext_neg(x: &[Lin]) -> Ext {
    x.iter().map(|a| a.neg()).collect()
}
pub fn ext_scale(x: &[Lin], s: Fq) -> Ext {
    x.iter().map(|a| a.scale(s)).collect()
}

/// `x c` for a constant `c` in `F_p2`.
pub fn fp2_mul_const(x: &[Lin], c: Fq2) -> Ext {
    vec![x[0].scale(c.c0).sub(&x[1].scale(c.c1)), x[0].scale(c.c1).add(&x[1].scale(c.c0))]
}

/// The conjugate `x^p` in `F_p2`.
pub fn fp2_conj(x: &[Lin]) -> Ext {
    vec![x[0].clone(), x[1].neg()]
}

/// Apply an `F_p`-linear map (of `F_p12` or `F_p6`).
pub fn apply_map(m: &LinMap, x: &[Lin]) -> Ext {
    let mut out = vec![Lin::zero(); m.len()];
    for (i, img) in m.iter().enumerate() {
        if x[i].is_zero() {
            continue;
        }
        for &(k, c) in img {
            out[k] = out[k].add(&x[i].scale(c));
        }
    }
    out
}

/// `x g` for a constant `g` in `F_p12`.
pub fn fp12_mul_const(x: &[Lin], g: Fq12) -> Ext {
    apply_map(&fq12_linmap(|e| e * g), x)
}

pub fn fq2_of(v: &[Fq]) -> Fq2 {
    Fq2::new(v[0], v[1])
}

/// Enforce `y^2 = x^3 + 3` on `E(F_p)`.
pub fn g1_on_curve(b: &mut Builder, x: &Lin, y: &Lin) {
    let xx = b.mul(fp(), std::slice::from_ref(x), std::slice::from_ref(x));
    let one = Fq::from(1u64);
    let mut q = QExpr::default();
    q.add_prod(y, y, one);
    q.add_prod(x, &xx[0], -one);
    q.c -= Fq::from(3u64);
    b.enforce(q);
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
    let (cx, cy) = psi_consts();
    G2Var { x: fp2_mul_const(&fp2_conj(&p.x), cx), y: fp2_mul_const(&fp2_conj(&p.y), cy) }
}

/// Enforce `y^2 = x^3 + b'` on `E'(F_p2)`.
pub fn g2_on_curve(b: &mut Builder, p: &G2Var) {
    let xx = b.mul(fp2(), &p.x, &p.x);
    let bb = fq2_to(&twist_b());
    let one = Fq::from(1u64);
    for k in 0..2 {
        let mut q = QExpr::default();
        q.add_alg(fp2(), &p.y, &p.y, k, one);
        q.add_alg(fp2(), &p.x, &xx, k, -one);
        q.c -= bb[k];
        b.enforce(q);
    }
}

/// Doubling of `T` on `E'`. Return the slope and `2T`.
///
/// It enforces `lambda (2 y) = 3 x^2`. A point of `E'(F_p2)` has `y != 0`
/// because `#E'(F_p2)` is odd, so `lambda` is unique.
pub fn g2_double(b: &mut Builder, t: &G2Var) -> (Ext, G2Var) {
    let (lv, nt) = crate::native::dbl(t.val(b));
    let one = Fq::from(1u64);
    let lam = b.alloc(&fq2_to(&lv));
    let y2 = ext_scale(&t.y, Fq::from(2u64));
    for k in 0..2 {
        let mut q = QExpr::default();
        q.add_alg(fp2(), &lam, &y2, k, one);
        q.add_alg(fp2(), &t.x, &t.x, k, -Fq::from(3u64));
        b.enforce(q);
    }
    let nt = finish_point(b, t, None, &lam, nt);
    (lam, nt)
}

/// The slope of the chord through `T` and `Q`. It also enforces
/// `z (x_T - x_Q) = 1`, so `x_T != x_Q` and the slope is unique.
pub fn g2_chord(b: &mut Builder, t: &G2Var, q: &G2Var) -> Ext {
    let (tv, qv) = (t.val(b), q.val(b));
    let (lv, _) = crate::native::add(tv, qv);
    let one = Fq::from(1u64);
    let dx = ext_sub(&t.x, &q.x);
    let dy = ext_sub(&t.y, &q.y);
    let lam = b.alloc(&fq2_to(&lv));
    let z = b.alloc(&fq2_to(&(tv.x - qv.x).inverse().unwrap_or_default()));
    for k in 0..2 {
        let mut qq = QExpr::default();
        qq.add_alg(fp2(), &lam, &dx, k, one);
        qq.add_lin(&dy[k], -one);
        b.enforce(qq);
        let mut qz = QExpr::default();
        qz.add_alg(fp2(), &z, &dx, k, one);
        if k == 0 {
            qz.c -= one;
        }
        b.enforce(qz);
    }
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
fn finish_point(b: &mut Builder, t: &G2Var, q: Option<&G2Var>, lam: &[Lin], nv: crate::native::Pt) -> G2Var {
    let one = Fq::from(1u64);
    let x = b.alloc(&fq2_to(&nv.x));
    let y = b.alloc(&fq2_to(&nv.y));
    let xq = q.map(|q| q.x.clone()).unwrap_or_else(|| t.x.clone());
    for k in 0..2 {
        let mut qq = QExpr::default();
        qq.add_lin(&x[k], one);
        qq.add_alg(fp2(), lam, lam, k, -one);
        qq.add_lin(&t.x[k], one);
        qq.add_lin(&xq[k], one);
        b.enforce(qq);
    }
    let dx = ext_sub(&t.x, &x);
    for k in 0..2 {
        let mut qq = QExpr::default();
        qq.add_lin(&y[k], one);
        qq.add_alg(fp2(), lam, &dx, k, -one);
        qq.add_lin(&t.y[k], one);
        b.enforce(qq);
    }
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

/// The line at `A = (x_A, y_A)` as a sparse `F_p12` element:
/// `y_A - nu w + mu v w` with `nu = lambda x_A`.
pub fn line_at_a(ya: &Lin, nu: &[Lin], mu: &[Lin]) -> Ext {
    let mut l = vec![Lin::zero(); 12];
    l[0] = ya.clone();
    l[6] = nu[0].neg();
    l[7] = nu[1].neg();
    l[8] = mu[0].clone();
    l[9] = mu[1].clone();
    l
}

/// A fixed line (constants `lambda`, `mu`) at the variable point `C`.
pub fn line_at_c(line: &crate::native::Line, xc: &Lin, yc: &Lin) -> Ext {
    let mut l = vec![Lin::zero(); 12];
    l[0] = yc.clone();
    l[6] = xc.scale(-line.lambda.c0);
    l[7] = xc.scale(-line.lambda.c1);
    l[8] = Lin::constant(line.mu.c0);
    l[9] = Lin::constant(line.mu.c1);
    l
}

/// The line values of a Miller step: `mu = lambda x_T - y_T` and
/// `nu = lambda x_A`.
pub fn line_coeffs(b: &mut Builder, lam: &[Lin], t: &G2Var, xa: &Lin) -> (Ext, Ext) {
    let one = Fq::from(1u64);
    let lv = fq2_of(&b.vals_of(lam));
    let tv = t.val(b);
    let xav = b.val(xa);
    let mu = b.alloc(&fq2_to(&(lv * tv.x - tv.y)));
    for k in 0..2 {
        let mut q = QExpr::default();
        q.add_lin(&mu[k], one);
        q.add_alg(fp2(), lam, &t.x, k, -one);
        q.add_lin(&t.y[k], one);
        b.enforce(q);
    }
    let xa2 = vec![xa.clone(), Lin::zero()];
    let nu = b.alloc(&fq2_to(&(lv * Fq2::new(xav, Fq::zero()))));
    b.enforce_mul(fp2(), lam, &xa2, &nu);
    (mu, nu)
}

/// The raw constraint `b_1 b_2 = 0` on two bits.
pub fn bits_exclusive(b: &mut Builder, b1: &Lin, b2: &Lin) {
    let idx = |l: &Lin| match l.terms[0].0 {
        crate::builder::Atom::Bit(i) => i,
        _ => panic!("not a bit"),
    };
    b.raw(Constraint { products: vec![Product { a: LinComb::unit(idx(b1)), b: LinComb::unit(idx(b2)) }], c: LinComb::zero() });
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

fn n_atoms(x: &[Lin]) -> usize {
    let mut s: Vec<_> = x.iter().flat_map(|l| l.terms.iter().map(|t| t.0)).collect();
    s.sort();
    s.dedup();
    s.len()
}

/// Add `g x y` for every coordinate `k` into `qs`, with the factor that has
/// fewer atoms on the left.
fn add_mul6(qs: &mut [QExpr], x: &[Lin], y: &[Lin], g: Fq) {
    let (l, r) = if n_atoms(x) <= n_atoms(y) { (x, y) } else { (y, x) };
    for (k, q) in qs.iter_mut().enumerate() {
        q.add_alg(fp6(), l, r, k, g);
    }
}

/// Enforce `t3 (t1 + t2) = t1 t2 + v`, that is,
/// `(t1 + w)(t2 + w) = (t1 + t2)(t3 + w)`.
pub fn cls_enforce_mul(b: &mut Builder, t1: &[Lin], t2: &[Lin], t3: &[Lin]) {
    let one = Fq::one();
    let mut qs = vec![QExpr::default(); 6];
    let s = ext_add(t1, t2);
    for (k, q) in qs.iter_mut().enumerate() {
        q.add_alg(fp6(), t3, &s, k, one);
    }
    add_mul6(&mut qs, t1, t2, -one);
    for (q, vk) in qs.into_iter().zip(v6()) {
        let mut q = q;
        q.c -= vk;
        b.enforce(q);
    }
}

/// The class of `(t1 + w)(t2 + w)`.
pub fn cls_mul(b: &mut Builder, t1: &[Lin], t2: &[Lin]) -> Ext {
    let (x, y) = (fq6_from(&b.vals_of(t1)), fq6_from(&b.vals_of(t2)));
    let v = fq6_from(&v6());
    let t3 = b.alloc(&fq6_to(&((x * y + v) * (x + y).inverse().unwrap_or_default())));
    cls_enforce_mul(b, t1, t2, &t3);
    t3
}

/// The class of `(t + w)^2`: `t' (2 t) = t^2 + v`.
pub fn cls_sq(b: &mut Builder, t: &[Lin]) -> Ext {
    let x = fq6_from(&b.vals_of(t));
    let v = fq6_from(&v6());
    let t2 = b.alloc(&fq6_to(&((x.square() + v) * x.double().inverse().unwrap_or_default())));
    let one = Fq::one();
    let tt = ext_scale(t, Fq::from(2u64));
    for (k, vk) in v6().into_iter().enumerate() {
        let mut q = QExpr::default();
        q.add_alg(fp6(), &t2, &tt, k, one);
        q.add_alg(fp6(), t, t, k, -one);
        q.c -= vk;
        b.enforce(q);
    }
    t2
}

/// The class `sigma` of `(1 + ba w)(1 + bc w)`:
/// `sigma (ba + bc) = 1 + ba bc v`.
pub fn cls_line_pair(b: &mut Builder, ba: &[Lin], bc: &[Lin]) -> Ext {
    let (x, y) = (fq6_from(&b.vals_of(ba)), fq6_from(&b.vals_of(bc)));
    let v = fq6_from(&v6());
    let sv = (Fq6::one() + x * y * v) * (x + y).inverse().unwrap_or_default();
    let sigma = b.alloc(&fq6_to(&sv));
    let one = Fq::one();
    let s = ext_add(ba, bc);
    let bav = apply_map(&fq6_linmap(|e| e * v), ba);
    let mut qs = vec![QExpr::default(); 6];
    for (k, q) in qs.iter_mut().enumerate() {
        q.add_alg(fp6(), &sigma, &s, k, one);
    }
    add_mul6(&mut qs, bc, &bav, -one);
    for (k, mut q) in qs.into_iter().enumerate() {
        if k == 0 {
            q.c -= one;
        }
        b.enforce(q);
    }
    sigma
}

/// Line values of a Miller step, scaled by `1 / y_A`:
/// `mu' y_A = lambda x_T - y_T` and `nu' = lambda a` with `a = x_A / y_A`.
/// The scaled line at `A` is `1 + (mu' v - nu') w`.
pub fn line_coeffs_scaled(b: &mut Builder, lam: &[Lin], t: &G2Var, ya: &Lin, a: &Lin) -> (Ext, Ext) {
    let one = Fq::one();
    let lv = fq2_of(&b.vals_of(lam));
    let tv = t.val(b);
    let yav = b.val(ya);
    let av = b.val(a);
    let mu = b.alloc(&fq2_to(&((lv * tv.x - tv.y) * Fq2::new(yav.inverse().unwrap_or_default(), Fq::zero()))));
    let ya2 = vec![ya.clone(), Lin::zero()];
    for k in 0..2 {
        let mut q = QExpr::default();
        q.add_alg(fp2(), &ya2, &mu, k, one);
        q.add_alg(fp2(), lam, &t.x, k, -one);
        q.add_lin(&t.y[k], one);
        b.enforce(q);
    }
    let a2 = vec![a.clone(), Lin::zero()];
    let nu = b.alloc(&fq2_to(&(lv * Fq2::new(av, Fq::zero()))));
    b.enforce_mul(fp2(), &a2, lam, &nu);
    (mu, nu)
}

/// `beta` of the scaled line at `A`: `mu' v - nu'` in `F_p6`.
pub fn beta_a(mu: &[Lin], nu: &[Lin]) -> Ext {
    vec![nu[0].neg(), nu[1].neg(), mu[0].clone(), mu[1].clone(), Lin::zero(), Lin::zero()]
}

/// `beta` of a fixed line at `C`, scaled by `1 / y_C`:
/// `mu_d c' v - lambda_d a_C` with `a_C = x_C / y_C`, `c' = 1 / y_C`.
pub fn beta_c(line: &crate::native::Line, ac: &Lin, cc: &Lin) -> Ext {
    vec![
        ac.scale(-line.lambda.c0),
        ac.scale(-line.lambda.c1),
        cc.scale(line.mu.c0),
        cc.scale(line.mu.c1),
        Lin::zero(),
        Lin::zero(),
    ]
}

/// A new value `z = x / y` in `F_p`, with the relation `z y = x`.
pub fn fp_div(b: &mut Builder, x: &Lin, y: &Lin) -> Lin {
    let zv = b.val(x) * b.val(y).inverse().unwrap_or_default();
    let z = b.fp(zv);
    let mut q = QExpr::default();
    q.add_prod(y, &z, Fq::one());
    q.add_lin(x, -Fq::one());
    b.enforce(q);
    z
}
