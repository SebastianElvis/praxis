//! Native checks of the formulas that the encoding uses.

use ark_bn254::{Bn254, Fq, Fq2, Fr, G1Affine, G1Projective, G2Affine, G2Projective};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup, PrimeGroup};
use ark_ff::{Field, One, UniformRand, Zero};
use ark_std::test_rng;
use praxis_groth16::consts::*;
use praxis_groth16::gadgets::six_x_sq;
use praxis_groth16::native::*;

fn rand_g1(rng: &mut impl ark_std::rand::Rng) -> G1Affine {
    (G1Projective::generator() * Fr::rand(rng)).into_affine()
}
fn rand_g2(rng: &mut impl ark_std::rand::Rng) -> G2Affine {
    (G2Projective::generator() * Fr::rand(rng)).into_affine()
}

#[test]
fn miller_matches_arkworks_pairing() {
    let mut rng = test_rng();
    for _ in 0..4 {
        let (p, q) = (rand_g1(&mut rng), rand_g2(&mut rng));
        let f = miller(&p, &q);
        let e = Bn254::final_exponentiation(ark_ec::pairing::MillerLoopOutput(f)).unwrap().0;
        assert_eq!(e, Bn254::pairing(p, q).0);
    }
}

#[test]
fn psi_constants_and_eigenvalue() {
    let (cx, cy) = psi_consts();
    assert_eq!(cx, <ark_bn254::Config as ark_ec::bn::BnConfig>::TWIST_MUL_BY_Q_X);
    assert_eq!(cy, <ark_bn254::Config as ark_ec::bn::BnConfig>::TWIST_MUL_BY_Q_Y);
    assert_eq!(twist_b(), <ark_bn254::g2::Config as ark_ec::short_weierstrass::SWCurveConfig>::COEFF_B);
    let mut rng = test_rng();
    let q = rand_g2(&mut rng);
    let pq = psi(Pt::from_affine(&q)).to_affine();
    let s = Fr::from(six_x_sq());
    assert_eq!(pq, (q * s).into_affine());
}

/// A point of `E'(F_p2)` that is not in `G2`.
pub fn non_subgroup_point() -> G2Affine {
    let b = twist_b();
    for i in 1u64.. {
        let x = Fq2::new(Fq::from(i), Fq::one());
        if let Some(y) = (x.square() * x + b).sqrt() {
            let p = G2Affine::new_unchecked(x, y);
            assert!(p.is_on_curve());
            if !p.is_in_correct_subgroup_assuming_on_curve() {
                return p;
            }
        }
    }
    unreachable!()
}

#[test]
fn psi_char_poly_on_whole_twist() {
    // psi^2 - t psi + p = 0 on all of E'(F_p2), with t - 1 = 6x^2.
    let q = non_subgroup_point();
    let qp = Pt::from_affine(&q);
    let t = six_x_sq() + 1u32;
    let psi2 = G2Projective::from(psi(psi(qp)).to_affine());
    // Scalars above r: multiply with big-integer limbs.
    let tpsi = G2Projective::from(psi(qp).to_affine()).mul_bigint(t.to_u64_digits());
    let pq = G2Projective::from(q).mul_bigint(p_big().to_u64_digits());
    assert!((psi2 - tpsi + pq).into_affine().is_zero());
    // The order of E'(F_p2) is r (2p - r).
    let n2 = r_big() * (p_big() * 2u32 - r_big());
    assert!(G2Projective::from(q).mul_bigint(n2.to_u64_digits()).into_affine().is_zero());
    // The subgroup test rejects this point.
    let sq = G2Projective::from(q).mul_bigint(six_x_sq().to_u64_digits()).into_affine();
    assert_ne!(sq, psi(qp).to_affine());
}

#[test]
fn residue_witness_works() {
    let mut rng = test_rng();
    let rs = residue();
    println!("3-adic valuation of p^12 - 1: {}", rs.s);
    let (p, q) = (rand_g1(&mut rng), rand_g2(&mut rng));
    // f(P, Q) f(-P, Q) has final exponentiation 1.
    let x = miller(&p, &q) * miller(&(-p), &q);
    let (c, j) = residue_witness(&x).expect("residue exists");
    let w = [ark_bn254::Fq12::one(), rs.g, rs.g.square()][j];
    assert_eq!(pow(&c, &rs.lambda), x * w);
    // A non-residue has no witness.
    assert!(residue_witness(&miller(&p, &q)).is_none());
    // Each j occurs for some input: scale by g^i.
    let mut seen = [false; 3];
    for i in 0..3u32 {
        let xi = x * rs.g.pow([i as u64]);
        if let Some((_, j)) = residue_witness(&xi) {
            seen[j] = true;
        }
    }
    assert!(seen.iter().filter(|s| **s).count() >= 2);
}

#[test]
fn residue_class_works() {
    let mut rng = test_rng();
    let (p, q) = (rand_g1(&mut rng), rand_g2(&mut rng));
    let x = miller(&p, &q) * miller(&(-p), &q);
    let c = residue_class(&x).expect("class residue exists");
    // c^lambda = x s with s in F_p6.
    let d = pow(&c, &residue().lambda) * x.inverse().unwrap();
    assert!(d.c1.is_zero());
    assert!(residue_class(&miller(&p, &q)).is_none());
}

/// `[6x+2] Q + psi(Q) - psi^2(Q) + psi^3(Q)`, the end of the Miller loop.
fn loop_end(q: &G2Affine) -> G2Affine {
    let qp = Pt::from_affine(q);
    let s = bn_x() * 6u32 + 2u32;
    let p1 = G2Projective::from(psi(qp).to_affine());
    let p2 = G2Projective::from(psi(psi(qp)).to_affine());
    let p3 = G2Projective::from(psi(psi(psi(qp))).to_affine());
    (G2Projective::from(*q).mul_bigint(s.to_u64_digits()) + p1 - p2 + p3).into_affine()
}

#[test]
fn merged_subgroup_identity() {
    let mut rng = test_rng();
    assert!(loop_end(&rand_g2(&mut rng)).is_zero());
    assert!(!loop_end(&non_subgroup_point()).is_zero());
}
