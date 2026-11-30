//! End-to-end benchmark on a random satisfiable system.
//!
//! Usage:
//!   cargo run --release --example bench -- [toy|lambda100] N n_c F_max [--ct] [--clear] [--stream [--no-subgroup-checks]] [--gpu off|dec|all] [--terms K]
//!
//! Example (the shape of the paper's Groth16 system):
//!   PRAXIS_TRACE=1 cargo run --release --example bench -- lambda100 391693 1694 2047

use ark_std::rand::SeedableRng;
use praxis::backend::{Backend, Bn254Backend, Clear};
use praxis::scheme::{decrypt_with_info, encrypt, setup, Ciphertext};
use praxis::Preset;
use praxis_bqs::synthetic::random_satisfiable;
use praxis_bqs::Shape;
use rand_chacha::ChaCha20Rng;
use std::time::Instant;

fn size<B: Backend>(ct: &Ciphertext<B>) -> (usize, usize, usize) {
    let g1 = ct.f0.len() + ct.f1.len() + ct.p_quo.len() + ct.p_rem.len() + ct.y.len();
    let g2: usize = [&ct.ct2, &ct.ct2_alpha]
        .iter()
        .map(|c| c.h0.len() + c.h1.len() + c.s.len() + c.b_quo.len() + c.b_rem.len() + c.b_tie.len() + c.b_cross.len())
        .sum();
    (g1, g2, g1 * B::G1_BYTES + g2 * B::G2_BYTES + B::GT_BYTES + ct.seed.len() + ct.masked.len())
}

/// Encrypt to a file and decrypt from it. Neither side holds the whole ciphertext.
fn run_stream<B: Backend>(preset: Preset, shape: Shape, terms: usize) {
    use praxis::scheme::encrypt_to_writer;
    let mut rng = ChaCha20Rng::seed_from_u64(2026);
    let (sys, w) = random_satisfiable(&mut rng, shape, terms);
    let pp = setup(&sys, &preset).expect("params");
    let path = std::env::temp_dir().join(format!("praxis-bench-{}.ct", std::process::id()));
    let msg = b"a message under 100-bit witness encryption".to_vec();
    let t = Instant::now();
    let f = std::io::BufWriter::with_capacity(1 << 24, std::fs::File::create(&path).unwrap());
    encrypt_to_writer::<B, _, _, _>(&pp, &msg, &mut rng, f).expect("encrypt");
    let enc = t.elapsed().as_secs_f64();
    let bytes = std::fs::metadata(&path).unwrap().len();
    eprintln!("encrypt (streamed): {enc:.1} s; {bytes} bytes in {}", path.display());
    let t = Instant::now();
    let f = std::io::BufReader::with_capacity(1 << 24, std::fs::File::open(&path).unwrap());
    let mut src = praxis::stream::ReaderSource::new(f).expect("magic");
    if std::env::args().any(|a| a == "--no-subgroup-checks") {
        src = src.without_subgroup_checks();
    }
    let (out, info) = praxis::scheme::decrypt_from_source::<B, _, _>(&pp, src, &w).expect("decrypt");
    let dec = t.elapsed().as_secs_f64();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(out, msg);
    eprintln!("decrypt (streamed): {dec:.1} s; t = {}; {:?}", info.t, info.search);
    println!("RESULT stream=true N={} nc={} Fmax={} enc_s={enc:.2} dec_s={dec:.2} bytes={bytes} ok=true", shape.n_vars, shape.n_constraints, shape.max_products);
}

fn run<B: Backend>(preset: Preset, shape: Shape, terms: usize) {
    let mut rng = ChaCha20Rng::seed_from_u64(2026);
    let t = Instant::now();
    let (sys, w) = random_satisfiable(&mut rng, shape, terms);
    eprintln!("system: {shape:?}, {:.1} s", t.elapsed().as_secs_f64());
    let t = Instant::now();
    let pp = setup(&sys, &preset).expect("params");
    eprintln!("setup: D = {}, |H| = 2^{}, n = {}, {:.1} s", pp.params.d, pp.params.log_h, pp.params.n, t.elapsed().as_secs_f64());
    let msg = b"a message under 100-bit witness encryption".to_vec();
    let t = Instant::now();
    let ct = encrypt::<B, _, _>(&pp, &msg, &mut rng);
    let enc = t.elapsed().as_secs_f64();
    let (g1, g2, bytes) = size(&ct);
    eprintln!("encrypt: {enc:.1} s; {g1} G1 + {g2} G2 elements, {:.3} GiB compressed", bytes as f64 / (1u64 << 30) as f64);
    let t = Instant::now();
    let (out, info) = decrypt_with_info(&pp, &ct, &w).expect("decrypt");
    let dec = t.elapsed().as_secs_f64();
    assert_eq!(out, msg);
    eprintln!("decrypt: {dec:.1} s; t = {}; {:?}", info.t, info.search);
    println!("RESULT preset_n={} N={} nc={} Fmax={} enc_s={enc:.2} dec_s={dec:.2} g1={g1} g2={g2} bytes={bytes} ok=true", pp.params.n, shape.n_vars, shape.n_constraints, shape.max_products);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let flag = |f: &str| args.iter().any(|a| a == f);
    let pos: Vec<&String> = args.iter().enumerate().filter(|(i, a)| !a.starts_with("--") && (*i == 0 || args[*i - 1] != "--gpu" && args[*i - 1] != "--terms")).map(|(_, a)| a).collect();
    let preset = match pos.first().map(|s| s.as_str()) {
        Some("lambda100") => Preset::lambda100(),
        _ => Preset::toy(),
    };
    let num = |i: usize, d: usize| pos.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let shape = Shape { n_vars: num(1, 1000), n_constraints: num(2, 10), max_products: num(3, 15) };
    let terms = args.iter().position(|a| a == "--terms").and_then(|i| args.get(i + 1)).and_then(|s| s.parse().ok()).unwrap_or(2);
    praxis::ct::set_constant_time(flag("--ct"));
    // --gpu off|dec|all (default: PRAXIS_GPU, else all when a Metal device exists).
    if let Some(m) = args.iter().position(|a| a == "--gpu").and_then(|i| args.get(i + 1)) {
        use praxis::gpu::{set_mode, GpuMode};
        set_mode(match m.as_str() {
            "off" => GpuMode::Off,
            "dec" => GpuMode::DecOnly,
            _ => GpuMode::All,
        });
    }
    eprintln!("gpu mode: {:?}", praxis::gpu::mode());
    if flag("--stream") {
        run_stream::<Bn254Backend>(preset, shape, terms);
    } else if flag("--clear") {
        run::<Clear>(preset, shape, terms);
    } else {
        run::<Bn254Backend>(preset, shape, terms);
    }
}
