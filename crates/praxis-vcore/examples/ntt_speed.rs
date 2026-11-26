//! Times the verified NTT on 2^20 elements.
//!
//! Run: `cargo run --release -p praxis-vcore --example ntt_speed`.
use praxis_vcore::field::fr::{self, Fr, MOD};
use praxis_vcore::ntt;
use std::time::Instant;
use vstd::prelude::Ghost;

const LOG: u32 = 20;

/// `(q - 1) >> s` as limbs.
fn qm1_shr(s: u32) -> [u64; 4] {
    let mut l = MOD;
    l[0] -= 1;
    let mut out = [0u64; 4];
    for i in 0..4 {
        let hi = if i + 1 < 4 { l[i + 1] << (64 - s) } else { 0 };
        out[i] = (l[i] >> s) | hi;
    }
    out
}

fn main() {
    let n = 1usize << LOG;
    // 5 generates F_q^*, so 5^((q-1)/2^20) is a primitive 2^20-th root.
    let w = fr::pow(&fr::from_u64(5), &qm1_shr(LOG));
    let half = fr::pow(&w, &[1u64 << (LOG - 1), 0, 0, 0]);
    assert_eq!(half, fr::neg(&fr::one()), "w^(2^19) must be -1");

    let mut x = fr::from_u64(7);
    let a: Vec<Fr> = (0..n)
        .map(|_| {
            x = fr::add(&fr::mul(&x, &x), &fr::one());
            x
        })
        .collect();

    let t = Instant::now();
    let e = ntt::fft(&a, &w, Ghost::assume_new());
    let t_fft = t.elapsed();

    let t = Instant::now();
    let b = ntt::ifft(&e, &w, Ghost::assume_new());
    let t_ifft = t.elapsed();
    assert!(a == b, "ifft(fft(a)) must equal a");

    println!("fft  2^{LOG}: {:?}", t_fft);
    println!("ifft 2^{LOG}: {:?}", t_ifft);
}
