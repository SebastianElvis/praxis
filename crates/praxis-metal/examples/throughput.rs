//! G0: field multiplications per second, GPU against CPU.

#[cfg(target_os = "macos")]
mod imp {
    use ark_bn254::Fr;
    use ark_ff::UniformRand;
    use praxis_metal::{gpu, read, Arg, bytes_of};
    use rayon::prelude::*;
    use std::time::Instant;

    pub fn main() {
        let g = gpu().expect("Metal");
        println!("device: {}", g.name());
        let mut rng = ark_std::test_rng();
        let n: usize = 1 << 20;
        let iters: u32 = 2000;
        let a: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
        let buf = g.buffer_from(&a);
        g.run("fr_mul_chain", &[Arg::Buf(&buf), Arg::Bytes(bytes_of(&1u32))], n); // warm up
        let buf = g.buffer_from(&a);
        let t = Instant::now();
        g.run("fr_mul_chain", &[Arg::Buf(&buf), Arg::Bytes(bytes_of(&iters))], n);
        let gpu_s = t.elapsed().as_secs_f64();
        let out: Vec<Fr> = read(&buf, n);
        let total = n as f64 * iters as f64;
        println!("GPU: {:.3e} Fr mul/s ({gpu_s:.2} s)", total / gpu_s);
        // CPU: all cores, arkworks (asm).
        let m = n / 16;
        let t = Instant::now();
        let cpu: Vec<Fr> = a[..m].par_iter().map(|x| { let mut y = *x; for _ in 0..iters { y *= x; } y }).collect();
        let cpu_s = t.elapsed().as_secs_f64();
        println!("CPU (16 threads, arkworks): {:.3e} Fr mul/s", m as f64 * iters as f64 / cpu_s);
        for i in 0..m { assert_eq!(cpu[i], out[i]); }
        println!("results agree");
    }
}

fn main() {
    #[cfg(target_os = "macos")]
    imp::main();
    #[cfg(not(target_os = "macos"))]
    eprintln!("this example needs macOS and Metal");
}
