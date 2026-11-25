//! End-to-end tests with a real Groth16 proof of `x^3 + x + 5 = y`.

use ark_bn254::{Bn254, Fq12, Fr, G1Affine, G1Projective};
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{One, UniformRand};
use ark_groth16::{Groth16, Proof, VerifyingKey};
use ark_relations::lc;
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError, Variable};
use ark_snark::SNARK;
use ark_std::rand::SeedableRng;
use ark_std::test_rng;
use praxis_bqs::System;
use praxis_groth16::consts::{fq_big, p_big};
use praxis_groth16::Groth16Bqs;
use std::sync::OnceLock;
use std::time::Instant;

#[derive(Clone)]
struct Cubic {
    x: Option<Fr>,
    y: Option<Fr>,
}

impl ConstraintSynthesizer<Fr> for Cubic {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        let miss = SynthesisError::AssignmentMissing;
        let y = cs.new_input_variable(|| self.y.ok_or(miss))?;
        let x = cs.new_witness_variable(|| self.x.ok_or(miss))?;
        let x2 = cs.new_witness_variable(|| self.x.map(|x| x * x).ok_or(miss))?;
        let x3 = cs.new_witness_variable(|| self.x.map(|x| x * x * x).ok_or(miss))?;
        cs.enforce_constraint(lc!() + x, lc!() + x, lc!() + x2)?;
        cs.enforce_constraint(lc!() + x2, lc!() + x, lc!() + x3)?;
        cs.enforce_constraint(lc!() + x3 + x + (Fr::from(5u64), Variable::One), lc!() + Variable::One, lc!() + y)?;
        Ok(())
    }
}

struct Fixture {
    vk: VerifyingKey<Bn254>,
    y: Fr,
    proof: Proof<Bn254>,
    enc: Groth16Bqs,
    w: Vec<bool>,
}

fn fixture() -> &'static Fixture {
    static F: OnceLock<Fixture> = OnceLock::new();
    F.get_or_init(|| {
        let mut rng = ark_std::rand::rngs::StdRng::seed_from_u64(7);
        let (pk, vk) = Groth16::<Bn254>::circuit_specific_setup(Cubic { x: None, y: None }, &mut rng).unwrap();
        let x = Fr::from(3u64);
        let y = x * x * x + x + Fr::from(5u64);
        let proof = Groth16::<Bn254>::prove(&pk, Cubic { x: Some(x), y: Some(y) }, &mut rng).unwrap();
        assert!(Groth16::<Bn254>::verify(&vk, &[y], &proof).unwrap());
        let t = Instant::now();
        let enc = Groth16Bqs::new(&vk, &[y]);
        println!("encoder built in {:?}", t.elapsed());
        let t = Instant::now();
        let w = enc.witness(&proof).expect("valid proof has a witness");
        println!("witness built in {:?}", t.elapsed());
        Fixture { vk, y, proof, enc, w }
    })
}

#[test]
fn honest_witness_and_decode() {
    let f = fixture();
    let s = f.enc.shape();
    assert_eq!(f.w.len(), s.n_vars + 1);
    assert!(f.w[0]);
    let t = Instant::now();
    assert!(f.enc.is_witness(&f.w));
    println!("is_witness in {:?}", t.elapsed());
    assert_eq!(f.enc.decode(&f.w), f.proof);
}

#[test]
fn non_canonical_coordinate_still_decodes() {
    // Replace x_A (variable 0) by x_A + p < 2^254. Every relation is mod p,
    // so this is still a witness, and decode reduces it.
    let f = fixture();
    let c = &f.enc.circuit;
    let xa = fq_big(f.proof.a.x().unwrap()) + p_big();
    if xa.bits() <= 254 {
        let mut w = f.w.clone();
        c.set_fp_bits(&mut w, 0, &xa);
        assert!(c.fill_carries(&mut w));
        assert!(f.enc.is_witness(&w));
        assert_eq!(f.enc.decode(&w), f.proof);
    }
}

#[test]
fn tampered_proofs_have_no_witness() {
    let f = fixture();
    let mut bad = f.proof.clone();
    bad.c = (bad.c + G1Affine::generator()).into_affine();
    assert!(!Groth16::<Bn254>::verify(&f.vk, &[f.y], &bad).unwrap());
    assert!(f.enc.witness(&bad).is_none());

    let mut bad = f.proof.clone();
    bad.a = (bad.a + G1Affine::generator()).into_affine();
    assert!(f.enc.witness(&bad).is_none());

    // The same proof for another public input.
    let enc2 = Groth16Bqs::new(&f.vk, &[f.y + Fr::one()]);
    assert!(enc2.witness(&f.proof).is_none());
}

#[test]
fn forged_assignments_are_rejected() {
    let f = fixture();
    let c = &f.enc.circuit;
    let n = f.w.len();
    // Flip one bit of an F_p variable: x_A, a middle variable, the last one.
    let nv = c.fp_start.len();
    for &(v, bit) in &[(0usize, 0u32), (0, 253), (nv / 2, 17), (nv - 1, 100)] {
        let i = (c.fp_start[v] + bit) as usize;
        let mut w = f.w.clone();
        w[i] = !w[i];
        assert!(!f.enc.is_witness(&w), "flip of bit {i} accepted");
        // Recompute the carries for the new value. It must still fail.
        assert!(!c.fill_carries(&mut w));
        assert!(!f.enc.is_witness(&w), "flip of bit {i} with new carries accepted");
    }
    // Flip a carry bit (the last bit is a carry of the last relation).
    // Recomputing the carries restores the witness: carries are unique.
    let mut w = f.w.clone();
    w[n - 1] = !w[n - 1];
    assert!(!f.enc.is_witness(&w));
    assert!(c.fill_carries(&mut w));
    assert_eq!(w, f.w);

    // The tampered proof with an arbitrary residue witness.
    let mut bad = f.proof.clone();
    bad.c = (G1Projective::from(bad.c) * Fr::from(2u64)).into_affine();
    let mut rng = test_rng();
    for j in 0..3 {
        let (w, ok) = f.enc.assignment(&bad, Fq12::rand(&mut rng), j);
        assert!(!ok);
        assert!(f.enc.first_violation(&w).is_some());
    }
}

#[test]
fn shape_and_nonzeros() {
    let f = fixture();
    let s = f.enc.shape();
    let t = Instant::now();
    let nz = f.enc.count_nonzeros();
    let fp_vars = f.enc.circuit.fp_start.len();
    let rels = f.enc.circuit.rels.len();
    let pow = (s.max_products + 1).next_power_of_two();
    println!("shape: N = {}, n_c = {}, F_max = {}", s.n_vars, s.n_constraints, s.max_products);
    println!("F_p variables = {fp_vars} ({} bits), F_p relations = {rels}, carry bits = {}", fp_vars * 254, s.n_vars - fp_vars * 254);
    let kb: u32 = f.enc.circuit.rels.iter().map(|r| r.k_len).sum();
    let jb: u32 = f.enc.circuit.groups.iter().map(|g| g.j_len).sum();
    println!("k bits = {kb}, groups = {}, j bits = {jb}", f.enc.circuit.groups.len());
    println!("n_c * nextpow2(F_max + 1) = {} (2^{:.2})", s.n_constraints * pow, ((s.n_constraints * pow) as f64).log2());
    println!("nonzero coefficients = {nz} (2^{:.2}), counted in {:?}", (nz as f64).log2(), t.elapsed());
    assert!(s.n_vars <= 800_000);
    assert!(s.n_constraints * pow <= 1 << 26);
}
