//! The Metal device, the compiled library, and dispatch helpers.

use metal::{
    Buffer, CommandQueue, CompileOptions, ComputePipelineState, Device, Library, MTLResourceOptions, MTLSize,
};
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

/// One Metal device with the Praxis kernels compiled.
pub struct Gpu {
    pub device: Device,
    queue: CommandQueue,
    library: Library,
    pipelines: Mutex<HashMap<String, ComputePipelineState>>,
}

// Metal objects are thread-safe to use from several threads (Apple docs:
// MTLDevice, MTLCommandQueue, MTLLibrary, MTLComputePipelineState).
unsafe impl Send for Gpu {}
unsafe impl Sync for Gpu {}

static GPU: OnceLock<Option<Gpu>> = OnceLock::new();

/// The shared GPU, or `None` if no Metal device is present.
pub fn gpu() -> Option<&'static Gpu> {
    GPU.get_or_init(|| Gpu::new().ok()).as_ref()
}

/// An argument of a kernel.
pub enum Arg<'a> {
    /// A device buffer.
    Buf(&'a Buffer),
    /// Small constant bytes (`setBytes`, at most 4 KB).
    Bytes(&'a [u8]),
}

impl Gpu {
    pub fn new() -> Result<Self, String> {
        let device = Device::system_default().ok_or("no Metal device")?;
        let opts = CompileOptions::new();
        opts.set_fast_math_enabled(false);
        let library = device.new_library_with_source(&crate::shader_source(), &opts)?;
        let queue = device.new_command_queue();
        Ok(Self { device, queue, library, pipelines: Mutex::new(HashMap::new()) })
    }

    pub fn name(&self) -> String {
        self.device.name().to_string()
    }

    /// The pipeline of a kernel function, compiled once.
    pub fn pipeline(&self, name: &str) -> ComputePipelineState {
        let mut map = self.pipelines.lock().unwrap();
        if let Some(p) = map.get(name) {
            return p.clone();
        }
        let f = self.library.get_function(name, None).unwrap_or_else(|e| panic!("kernel {name}: {e}"));
        let p = self.device.new_compute_pipeline_state_with_function(&f).unwrap_or_else(|e| panic!("pipeline {name}: {e}"));
        map.insert(name.to_string(), p.clone());
        p
    }

    /// A shared buffer with a copy of `data`.
    pub fn buffer_from<T: Copy>(&self, data: &[T]) -> Buffer {
        let bytes = std::mem::size_of_val(data).max(16);
        let b = self.device.new_buffer(bytes as u64, MTLResourceOptions::StorageModeShared);
        if !data.is_empty() {
            unsafe {
                std::ptr::copy_nonoverlapping(data.as_ptr() as *const u8, b.contents() as *mut u8, std::mem::size_of_val(data));
            }
        }
        b
    }

    /// A shared buffer of `len` elements of `T` (zeroed by Metal).
    pub fn buffer<T>(&self, len: usize) -> Buffer {
        let bytes = (len * std::mem::size_of::<T>()).max(16);
        self.device.new_buffer(bytes as u64, MTLResourceOptions::StorageModeShared)
    }

    /// Run `name` over `n` threads and wait.
    pub fn run(&self, name: &str, args: &[Arg], n: usize) {
        self.run_many(&[(name, args, n)]);
    }

    /// Run several kernels in order in one command buffer, and wait.
    pub fn run_many(&self, steps: &[(&str, &[Arg], usize)]) {
        let cb = self.queue.new_command_buffer();
        for (name, args, n) in steps {
            if *n == 0 {
                continue;
            }
            let p = self.pipeline(name);
            let enc = cb.new_compute_command_encoder();
            enc.set_compute_pipeline_state(&p);
            for (i, a) in args.iter().enumerate() {
                match a {
                    Arg::Buf(b) => enc.set_buffer(i as u64, Some(b), 0),
                    Arg::Bytes(x) => enc.set_bytes(i as u64, x.len() as u64, x.as_ptr() as *const _),
                }
            }
            let w = p.thread_execution_width().max(1);
            let tg = (p.max_total_threads_per_threadgroup() / w).max(1) * w;
            enc.dispatch_threads(MTLSize::new(*n as u64, 1, 1), MTLSize::new(tg.min(256), 1, 1));
            enc.end_encoding();
        }
        cb.commit();
        cb.wait_until_completed();
        if let Some(e) = cb_error(cb) {
            panic!("Metal command buffer failed: {e}");
        }
    }
}

fn cb_error(cb: &metal::CommandBufferRef) -> Option<String> {
    match cb.status() {
        metal::MTLCommandBufferStatus::Error => Some(format!("{:?}", cb.status())),
        _ => None,
    }
}

/// Copy a buffer back into a vector of `len` elements.
pub fn read<T: Copy>(b: &Buffer, len: usize) -> Vec<T> {
    let mut v = Vec::with_capacity(len);
    unsafe {
        std::ptr::copy_nonoverlapping(b.contents() as *const T, v.as_mut_ptr(), len);
        v.set_len(len);
    }
    v
}

/// The bytes of a plain value (for `Arg::Bytes`).
pub fn bytes_of<T: Copy>(x: &T) -> &[u8] {
    unsafe { std::slice::from_raw_parts(x as *const T as *const u8, std::mem::size_of::<T>()) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_bn254::{Fq, Fq2, Fr};
    use ark_ff::{One, UniformRand, Zero};
    use ark_std::test_rng;

    fn rand_vec<T: UniformRand>(n: usize) -> Vec<T> {
        let mut rng = test_rng();
        (0..n).map(|_| T::rand(&mut rng)).collect()
    }

    #[test]
    fn field_kernels_match_arkworks() {
        let g = gpu().expect("Metal device");
        let n = 4096;
        let mut a: Vec<Fr> = rand_vec(n);
        let mut b: Vec<Fr> = rand_vec(n);
        a[0] = Fr::zero();
        b[1] = -Fr::one();
        a[2] = -Fr::one();
        b[2] = -Fr::one();
        let out = g.buffer::<Fr>(n);
        g.run("fr_mul_kernel", &[Arg::Buf(&g.buffer_from(&a)), Arg::Buf(&g.buffer_from(&b)), Arg::Buf(&out)], n);
        let r: Vec<Fr> = read(&out, n);
        for i in 0..n {
            assert_eq!(r[i], a[i] * b[i], "fr mul {i}");
        }
        let a: Vec<Fq> = rand_vec(n);
        let mut b: Vec<Fq> = rand_vec(n);
        b[3] = a[3];
        let out = g.buffer::<Fq>(n);
        g.run("fq_mul_kernel", &[Arg::Buf(&g.buffer_from(&a)), Arg::Buf(&g.buffer_from(&b)), Arg::Buf(&out)], n);
        let r: Vec<Fq> = read(&out, n);
        for i in 0..n {
            assert_eq!(r[i], a[i] * b[i], "fq mul {i}");
        }
        let out = g.buffer::<Fq>(2 * n);
        g.run("fq_addsub_kernel", &[Arg::Buf(&g.buffer_from(&a)), Arg::Buf(&g.buffer_from(&b)), Arg::Buf(&out)], n);
        let r: Vec<Fq> = read(&out, 2 * n);
        for i in 0..n {
            assert_eq!(r[2 * i], a[i] + b[i]);
            assert_eq!(r[2 * i + 1], a[i] - b[i]);
        }
        let a: Vec<Fq2> = rand_vec(n);
        let b: Vec<Fq2> = rand_vec(n);
        let out = g.buffer::<Fq2>(n);
        g.run("fq2_mul_kernel", &[Arg::Buf(&g.buffer_from(&a)), Arg::Buf(&g.buffer_from(&b)), Arg::Buf(&out)], n);
        let r: Vec<Fq2> = read(&out, n);
        for i in 0..n {
            assert_eq!(r[i], a[i] * b[i], "fq2 mul {i}");
        }
    }
}
