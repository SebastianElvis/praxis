//! Each gadget as a small standalone BQS, checked against arkworks.

use ark_bn254::{Fq, Fq12, Fq2, Fr, G1Affine, G2Affine, G2Projective};
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup};
use ark_ff::{Field, One, UniformRand};
use ark_std::test_rng;
use num_bigint::BigUint;
use praxis_bqs::System;
use praxis_groth16::builder::{Atom, Builder, Circuit, Lin};
use praxis_groth16::consts::*;
use praxis_groth16::gadgets::*;
use praxis_groth16::native::{self, Pt};

/// Finish the builder. Return the circuit, the assignment, and whether
/// the builder values satisfy every relation.
fn finish(b: Builder) -> (Circuit, Vec<bool>, bool) {
    let clean = b.bad.is_empty();
    let (c, wit) = b.finish();
    let (w, ok) = c.assign(&wit);
    assert_eq!(ok, clean);
    (c, w, ok)
}

fn var(l: &Lin) -> u32 {
    match l.terms[0].0 {
        Atom::Fp(v) => v,
        _ => panic!(),
    }
}

/// Set variable `v` to the integer `x` and recompute the carries.
fn forge(c: &Circuit, w: &[bool], v: u32, x: &BigUint) -> Vec<bool> {
    let mut w = w.to_vec();
    c.set_fp_bits(&mut w, v, x);
    c.fill_carries(&mut w);
    w
}

fn assert_good(c: &Circuit, w: &[bool], ok: bool) {
    assert!(ok);
    assert!(c.is_witness(w));
}

#[test]
fn fp_mul() {
    let mut rng = test_rng();
    let (x, y) = (Fq::rand(&mut rng), Fq::rand(&mut rng));
    let mut b = Builder::new();
    let xv = b.fp(x);
    let yv = b.fp(y);
    let z = b.mul(fp(), std::slice::from_ref(&xv), &[yv]);
    assert_eq!(b.val(&z[0]), x * y);
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    let zv = var(&z[0]);
    // A wrong product fails for any carries.
    let bad = forge(&c, &w, zv, &fq_big(x * y + Fq::one()));
    assert!(!c.is_witness(&bad));
    // A non-canonical representative of the right product passes.
    let alt = fq_big(x * y) + p_big();
    if alt.bits() <= 254 {
        assert!(c.is_witness(&forge(&c, &w, zv, &alt)));
    }
    // The largest 254-bit value of x is not congruent to x.
    let max = (BigUint::from(1u32) << 254) - 1u32;
    assert!(!c.is_witness(&forge(&c, &w, var(&xv), &max)));
}

#[test]
fn fp2_mul_and_square() {
    let mut rng = test_rng();
    let (x, y) = (Fq2::rand(&mut rng), Fq2::rand(&mut rng));
    let mut b = Builder::new();
    let xv = b.alloc(&fq2_to(&x));
    let yv = b.alloc(&fq2_to(&y));
    let z = b.mul(fp2(), &xv, &yv);
    let s = b.mul(fp2(), &xv, &xv);
    assert_eq!(fq2_of(&b.vals_of(&z)), x * y);
    assert_eq!(fq2_of(&b.vals_of(&s)), x.square());
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    let bad = forge(&c, &w, var(&z[1]), &fq_big((x * y).c1 + Fq::one()));
    assert!(!c.is_witness(&bad));
    let bad = forge(&c, &w, var(&s[0]), &fq_big(Fq::from(7u64)));
    assert!(!c.is_witness(&bad));
}

#[test]
fn fp12_mul_square_frobenius() {
    let mut rng = test_rng();
    let (x, y) = (Fq12::rand(&mut rng), Fq12::rand(&mut rng));
    let mut b = Builder::new();
    let xv = b.alloc(&fq12_to(&x));
    let yv = b.alloc(&fq12_to(&y));
    let z = b.mul(fp12(), &xv, &yv);
    let s = b.mul(fp12(), &xv, &xv);
    assert_eq!(fq12_from(&b.vals_of(&z)), x * y);
    assert_eq!(fq12_from(&b.vals_of(&s)), x.square());
    // Frobenius maps and a product of two of them.
    for k in 1..4 {
        let mut fx = x;
        fx.frobenius_map_in_place(k);
        assert_eq!(fq12_from(&b.vals_of(&apply_map(frobenius(k), &xv))), fx);
    }
    let f13 = b.mul(fp12(), &apply_map(frobenius(1), &xv), &apply_map(frobenius(3), &yv));
    let (mut x1, mut y3) = (x, y);
    x1.frobenius_map_in_place(1);
    y3.frobenius_map_in_place(3);
    assert_eq!(fq12_from(&b.vals_of(&f13)), x1 * y3);
    // Multiplication by a constant.
    let g = Fq12::rand(&mut rng);
    assert_eq!(fq12_from(&b.vals_of(&fp12_mul_const(&xv, g))), x * g);
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    for (out, k) in [(&z, 5usize), (&s, 0), (&f13, 11)] {
        let v = var(&out[k]);
        let cur = fq_from_big(&c.read_fp(&w, v));
        assert!(!c.is_witness(&forge(&c, &w, v, &fq_big(cur + Fq::one()))));
    }
}

#[test]
fn fp12_sparse_line_products() {
    let mut rng = test_rng();
    let p = (G1Affine::generator() * Fr::rand(&mut rng)).into_affine();
    let q = (G2Projective::generator() * Fr::rand(&mut rng)).into_affine();
    let line = native::lines(Pt::from_affine(&q))[0];
    let h = Fq12::rand(&mut rng);
    let (px, py) = p.xy().unwrap();
    let mut b = Builder::new();
    let hv = b.alloc(&fq12_to(&h));
    let xc = b.fp(px);
    let yc = b.fp(py);
    let r = b.mul(fp12(), &line_at_c(&line, &xc, &yc), &hv);
    assert_eq!(fq12_from(&b.vals_of(&r)), h * native::line_val(&line, px, py));
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    // Move C: the product no longer matches.
    let bad = forge(&c, &w, var(&xc), &fq_big(px + Fq::one()));
    assert!(!c.is_witness(&bad));
}

#[test]
fn g1_on_curve_gadget() {
    let mut rng = test_rng();
    let p = (G1Affine::generator() * Fr::rand(&mut rng)).into_affine();
    let (x, y) = p.xy().unwrap();
    let mut b = Builder::new();
    let xv = b.fp(x);
    let yv = b.fp(y);
    g1_on_curve(&mut b, &xv, &yv);
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    // A point off the curve.
    let mut b = Builder::new();
    let xv = b.fp(x);
    let yv = b.fp(y + Fq::one());
    g1_on_curve(&mut b, &xv, &yv);
    let (c, w, ok) = finish(b);
    assert!(!ok && !c.is_witness(&w));
}

fn g2_var(b: &mut Builder, q: &G2Affine) -> G2Var {
    let (x, y) = q.xy().unwrap();
    G2Var { x: b.alloc(&fq2_to(&x)), y: b.alloc(&fq2_to(&y)) }
}

#[test]
fn g2_double_add_psi() {
    let mut rng = test_rng();
    let t = (G2Projective::generator() * Fr::rand(&mut rng)).into_affine();
    let q = (G2Projective::generator() * Fr::rand(&mut rng)).into_affine();
    let mut b = Builder::new();
    let tv = g2_var(&mut b, &t);
    let qv = g2_var(&mut b, &q);
    let (_, d) = g2_double(&mut b, &tv);
    let (_, s) = g2_add(&mut b, &tv, &qv);
    assert_eq!(d.val(&b).to_affine(), (t + t).into_affine());
    assert_eq!(s.val(&b).to_affine(), (t + q).into_affine());
    let ps = psi(&tv);
    assert_eq!(ps.val(&b).to_affine(), (t * Fr::from(six_x_sq())).into_affine());
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    let bad = forge(&c, &w, var(&s.x[0]), &BigUint::from(5u32));
    assert!(!c.is_witness(&bad));
}

#[test]
fn g2_chord_rejects_equal_x() {
    // T = Q: no inverse of x_T - x_Q exists, so no witness.
    let q = G2Affine::generator();
    let mut b = Builder::new();
    let tv = g2_var(&mut b, &q);
    let qv = g2_var(&mut b, &q);
    g2_chord(&mut b, &tv, &qv);
    let (c, w, ok) = finish(b);
    assert!(!ok && !c.is_witness(&w));
}

#[test]
fn g2_subgroup_gadget() {
    let mut rng = test_rng();
    let q = (G2Projective::generator() * Fr::rand(&mut rng)).into_affine();
    let mut b = Builder::new();
    let qv = g2_var(&mut b, &q);
    g2_on_curve(&mut b, &qv);
    g2_subgroup_check(&mut b, &qv);
    let (c, w, ok) = finish(b);
    println!("subgroup check: {:?}", c.shape());
    assert_good(&c, &w, ok);

    // A point of E'(F_p2) outside G2: on the curve, but not in the subgroup.
    let bad = non_subgroup_point();
    let mut b = Builder::new();
    let qv = g2_var(&mut b, &bad);
    g2_on_curve(&mut b, &qv);
    let n_on_curve = b.rels.len();
    g2_subgroup_check(&mut b, &qv);
    assert!(b.bad.iter().all(|&i| i >= n_on_curve));
    let (c, w, ok) = finish(b);
    assert!(!ok && !c.is_witness(&w));
}

fn non_subgroup_point() -> G2Affine {
    let bb = twist_b();
    for i in 1u64.. {
        let x = Fq2::new(Fq::from(i), Fq::one());
        if let Some(y) = (x.square() * x + bb).sqrt() {
            let p = G2Affine::new_unchecked(x, y);
            if !p.is_in_correct_subgroup_assuming_on_curve() {
                return p;
            }
        }
    }
    unreachable!()
}

#[test]
fn miller_step_line_coeffs() {
    // One doubling step: the line at A from the BQS equals the native line.
    let mut rng = test_rng();
    let a = (G1Affine::generator() * Fr::rand(&mut rng)).into_affine();
    let q = (G2Projective::generator() * Fr::rand(&mut rng)).into_affine();
    let (xa, ya) = a.xy().unwrap();
    let mut b = Builder::new();
    let xav = b.fp(xa);
    let yav = b.fp(ya);
    let tv = g2_var(&mut b, &q);
    let (lam, _) = g2_double(&mut b, &tv);
    let (mu, nu) = line_coeffs(&mut b, &lam, &tv, &xav);
    let l = line_at_a(&yav, &nu, &mu);
    let want = native::line_val(&native::lines(Pt::from_affine(&q))[0], xa, ya);
    assert_eq!(fq12_from(&b.vals_of(&l)), want);
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    let bad = forge(&c, &w, var(&nu[0]), &BigUint::from(1u32));
    assert!(!c.is_witness(&bad));
}

#[test]
fn exclusive_bits() {
    for (x, y, good) in [(false, false, true), (true, false, true), (false, true, true), (true, true, false)] {
        let mut b = Builder::new();
        let b1 = b.bit(x);
        let b2 = b.bit(y);
        bits_exclusive(&mut b, &b1, &b2);
        let (c, w, _) = finish(b);
        assert_eq!(c.is_witness(&w), good);
    }
}

#[test]
fn bounds_hold_for_all_relations() {
    // Each relation of an F_p12 product has carries and moduli in range.
    let mut b = Builder::new();
    let x = b.alloc(&fq12_to(&Fq12::one()));
    b.mul(fp12(), &x, &x);
    let (c, _, _) = finish(b);
    for r in &c.rels {
        assert!(r.k_len < 64 && r.lam > 0);
    }
    for g in &c.groups {
        assert!(g.mu < 254 && g.j_len < 64);
    }
}

/// The class `h0 / h1` of `h = h0 + h1 w`.
fn class(h: &Fq12) -> ark_bn254::Fq6 {
    h.c0 * h.c1.inverse().unwrap()
}

#[test]
fn class_mul_sq_and_line_pair() {
    let mut rng = test_rng();
    let (x, y) = (Fq12::rand(&mut rng), Fq12::rand(&mut rng));
    let mut b = Builder::new();
    let tx = b.alloc(&fq6_to(&class(&x)));
    let ty = b.alloc(&fq6_to(&class(&y)));
    let m = cls_mul(&mut b, &tx, &ty);
    let s = cls_sq(&mut b, &tx);
    assert_eq!(fq6_from(&b.vals_of(&m)), class(&(x * y)));
    assert_eq!(fq6_from(&b.vals_of(&s)), class(&x.square()));
    // Frobenius classes.
    for k in 1..4 {
        let mut fx = x;
        fx.frobenius_map_in_place(k);
        assert_eq!(fq6_from(&b.vals_of(&apply_map(frobenius_class(k), &tx))), class(&fx));
    }
    // The inverse has class -tau.
    assert_eq!(-class(&x), class(&x.inverse().unwrap()));
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    for out in [&m, &s] {
        let v = var(&out[3]);
        let cur = fq_from_big(&c.read_fp(&w, v));
        assert!(!c.is_witness(&forge(&c, &w, v, &fq_big(cur + Fq::one()))));
    }
}

#[test]
fn line_pair_class_matches_native_lines() {
    let mut rng = test_rng();
    let a = (G1Affine::generator() * Fr::rand(&mut rng)).into_affine();
    let cpt = (G1Affine::generator() * Fr::rand(&mut rng)).into_affine();
    let q = (G2Projective::generator() * Fr::rand(&mut rng)).into_affine();
    let d = (G2Projective::generator() * Fr::rand(&mut rng)).into_affine();
    let (xa, ya) = a.xy().unwrap();
    let (xc, yc) = cpt.xy().unwrap();
    let dl = native::lines(Pt::from_affine(&d))[0];
    let mut b = Builder::new();
    let xav = b.fp(xa);
    let yav = b.fp(ya);
    let xcv = b.fp(xc);
    let ycv = b.fp(yc);
    let one = Lin::constant(Fq::one());
    let av = fp_div(&mut b, &xav, &yav);
    let acv = fp_div(&mut b, &xcv, &ycv);
    let ccv = fp_div(&mut b, &one, &ycv);
    let tv = g2_var(&mut b, &q);
    let (lam, _) = g2_double(&mut b, &tv);
    let (mu, nu) = line_coeffs_scaled(&mut b, &lam, &tv, &yav, &av);
    let sigma = cls_line_pair(&mut b, &beta_a(&mu, &nu), &beta_c(&dl, &acv, &ccv));
    let want = native::line_val(&native::lines(Pt::from_affine(&q))[0], xa, ya) * native::line_val(&dl, xc, yc);
    assert_eq!(fq6_from(&b.vals_of(&sigma)), class(&want));
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    // A wrong y_A breaks the scaled line relations.
    assert!(!c.is_witness(&forge(&c, &w, var(&yav), &fq_big(ya + Fq::one()))));
}

#[test]
fn grouped_mod_m_rejects_q_shift_cheat() {
    // The cheat z' = x y - q (mod p) satisfies every mod-q constraint with
    // the right carry, but the group constraint modulo M rejects it.
    let mut rng = test_rng();
    let (x, y) = (Fq::rand(&mut rng), Fq::rand(&mut rng));
    let mut b = Builder::new();
    let xv = b.fp(x);
    let yv = b.fp(y);
    let z = b.mul(fp(), std::slice::from_ref(&xv), &[yv]);
    let (c, w, ok) = finish(b);
    assert_good(&c, &w, ok);
    let zq = x * y - fq_from_big(&q_big());
    let mut bad = forge(&c, &w, var(&z[0]), &fq_big(zq));
    // Choose k so that E = S - k p = q exactly: the mod-q constraint holds.
    let r = &c.rels[0];
    let (k, _) = c.rel_carry(r, &bad);
    for i in 0..r.k_len {
        bad[(r.k_start + i) as usize] = k.bit(i as u64);
    }
    // S = k p + q here, so E = q and the mod-q constraint holds.
    use ark_ff::Zero;
    assert!(c.rel_constraint(r).residual_bool(&bad).is_zero());
    c.fill_carries(&mut bad);
    assert!(!c.is_witness(&bad));
}
