//! Encrypt a message to a Groth16 statement with Praxis, then decrypt it
//! with a proof (Section 6.1).
//!
//! The statement: "I know x with x^3 + x + 5 = y" for a public y, proved
//! with Groth16 on BN254. Whoever holds a valid proof can decrypt.
//!
//! Usage: cargo run --release -p praxis-groth16 --example encrypt_to_groth16 -- [toy|lambda100] [--ct]

use ark_bn254::{Bn254, Fr};
use ark_groth16::Groth16;
use ark_relations::lc;
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError, Variable};
use ark_snark::SNARK;
use ark_std::rand::SeedableRng;
use praxis::scheme::{decrypt_from_reader, encrypt_to_writer, setup};
use praxis::{Bn254Backend, Error, Preset};
use praxis_bqs::{Padded, System};
use praxis_groth16::Groth16Bqs;
use rand_chacha::ChaCha20Rng;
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

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let preset = if args.iter().any(|a| a == "lambda100") { Preset::lambda100() } else { Preset::toy() };
    praxis::ct::set_constant_time(args.iter().any(|a| a == "--ct"));
    let mut rng = ChaCha20Rng::seed_from_u64(2026);

    // The Groth16 statement and a proof.
    let (pk, vk) = Groth16::<Bn254>::circuit_specific_setup(Cubic { x: None, y: None }, &mut rng).unwrap();
    let x = Fr::from(3u64);
    let y = x * x * x + x + Fr::from(5u64);
    let proof = Groth16::<Bn254>::prove(&pk, Cubic { x: Some(x), y: Some(y) }, &mut rng).unwrap();

    // The verifier as a Boolean quadratic system. Pad n_c so that J' divides it.
    let enc = Groth16Bqs::new(&vk, &[y]);
    let s = enc.shape();
    let n_c = s.n_constraints.next_multiple_of(preset.j2);
    let sys = Padded::new(&enc, n_c, s.max_products);
    println!("system: N = {}, n_c = {} (padded {}), F_max = {}", s.n_vars, s.n_constraints, n_c, s.max_products);

    let t = Instant::now();
    let pp = setup(&sys, &preset).expect("params");
    let msg = b"released to whoever holds a Groth16 proof".to_vec();
    // Stream the ciphertext to a file: neither side holds all of it.
    let path = std::env::temp_dir().join(format!("praxis-groth16-{}.ct", std::process::id()));
    let f = std::io::BufWriter::with_capacity(1 << 24, std::fs::File::create(&path).unwrap());
    encrypt_to_writer::<Bn254Backend, _, _, _>(&pp, &msg, &mut rng, f).expect("encrypt");
    let bytes = std::fs::metadata(&path).unwrap().len();
    println!("encrypt: {:.1} s (D = {}, n = {}), {bytes} bytes", t.elapsed().as_secs_f64(), pp.params.d, pp.params.n);

    // Decrypt with the witness read off the proof.
    let w = enc.witness(&proof).expect("a valid proof gives a witness");
    let t = Instant::now();
    let open = || std::io::BufReader::with_capacity(1 << 24, std::fs::File::open(&path).unwrap());
    let (out, info) = decrypt_from_reader::<Bn254Backend, _, _>(&pp, open(), &w).expect("decrypt");
    assert_eq!(out, msg);
    println!("decrypt: {:.1} s, t = {}, {:?}", t.elapsed().as_secs_f64(), info.t, info.search);
    println!("message: {}", String::from_utf8_lossy(&out));

    // A proof for another statement gives no witness of this system.
    let y2 = y + Fr::from(1u64);
    let x_wrong = Cubic { x: Some(x), y: Some(y2) };
    let wrong = Groth16::<Bn254>::prove(&pk, x_wrong, &mut rng).unwrap();
    assert!(enc.witness(&wrong).is_none());
    // The honest witness with one flipped bit is rejected.
    let mut bad = w.clone();
    bad[1] = !bad[1];
    assert_eq!(decrypt_from_reader::<Bn254Backend, _, _>(&pp, open(), &bad).err(), Some(Error::NotWitness));
    std::fs::remove_file(&path).unwrap();
    println!("negative checks: ok");
}
