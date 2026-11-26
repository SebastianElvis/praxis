//! Streaming ciphertext output and input (Section 6.3, "Memory").
//!
//! `Enc` writes each part to a [`Sink`] as it computes the part, so it never
//! holds the whole ciphertext. `Dec` reads each part from a [`Source`] once,
//! in order, into partial sums. The writer and reader use the format of
//! [`crate::io`], so a streamed file and [`crate::io::to_bytes`] give the
//! same bytes.
//!
//! The order of the parts is: seed, `f0`, `f1`, `p_quo`, `p_rem`, `y`, the
//! seven vectors of `ct_2`, the seven vectors of `ct_2^alpha`, `K^alpha`,
//! and the masked message.

use crate::backend::Backend;
use crate::error::{Error, Result};
use crate::scheme::{Ciphertext, Ct2};
use praxis_vcore::framing;
use rayon::prelude::*;
use std::io::{Read, Write};

/// Where `Enc` puts the parts of a ciphertext.
pub trait Sink<B: Backend> {
    fn seed(&mut self, seed: &[u8]) -> Result<()>;
    /// Start a vector of `len` elements of `G_1`.
    fn g1_begin(&mut self, len: usize) -> Result<()>;
    fn g1_chunk(&mut self, pts: &[B::G1]) -> Result<()>;
    fn g2_begin(&mut self, len: usize) -> Result<()>;
    fn g2_chunk(&mut self, pts: &[B::G2]) -> Result<()>;
    fn gt(&mut self, x: &B::Gt) -> Result<()>;
    fn masked(&mut self, m: &[u8]) -> Result<()>;
}

/// Where `Dec` reads the parts of a ciphertext from.
pub trait Source<B: Backend> {
    fn seed(&mut self) -> Result<Vec<u8>>;
    /// Read the next `G_1` vector. It must have `len` elements. The source
    /// calls `f(offset, chunk)` with consecutive chunks of `chunk` elements
    /// (the last chunk can be shorter).
    fn g1_vec(&mut self, len: usize, chunk: usize, f: &mut dyn FnMut(usize, &[B::G1])) -> Result<()>;
    fn g2_vec(&mut self, len: usize, chunk: usize, f: &mut dyn FnMut(usize, &[B::G2])) -> Result<()>;
    fn gt(&mut self) -> Result<B::Gt>;
    fn masked(&mut self) -> Result<Vec<u8>>;
}

fn io_err(e: std::io::Error) -> Error {
    Error::Malformed(format!("i/o: {e}"))
}

// ---------------------------------------------------------------- memory

/// Collect the parts into a [`Ciphertext`].
pub struct VecSink<B: Backend> {
    seed: Vec<u8>,
    g1: Vec<Vec<B::G1>>,
    g2: Vec<Vec<B::G2>>,
    gt: Option<B::Gt>,
    masked: Vec<u8>,
}

impl<B: Backend> Default for VecSink<B> {
    fn default() -> Self {
        Self { seed: Vec::new(), g1: Vec::new(), g2: Vec::new(), gt: None, masked: Vec::new() }
    }
}

impl<B: Backend> VecSink<B> {
    pub fn finish(self) -> Ciphertext<B> {
        let mut g1 = self.g1.into_iter();
        let mut g2 = self.g2.into_iter();
        let mut ct2 = || Ct2 {
            h0: g2.next().unwrap(),
            h1: g2.next().unwrap(),
            s: g2.next().unwrap(),
            b_quo: g2.next().unwrap(),
            b_rem: g2.next().unwrap(),
            b_tie: g2.next().unwrap(),
            b_cross: g2.next().unwrap(),
        };
        let (c2, c2a) = (ct2(), ct2());
        Ciphertext {
            seed: self.seed,
            f0: g1.next().unwrap(),
            f1: g1.next().unwrap(),
            p_quo: g1.next().unwrap(),
            p_rem: g1.next().unwrap(),
            y: g1.next().unwrap(),
            ct2: c2,
            ct2_alpha: c2a,
            k_alpha: self.gt.unwrap(),
            masked: self.masked,
        }
    }
}

impl<B: Backend> Sink<B> for VecSink<B> {
    fn seed(&mut self, seed: &[u8]) -> Result<()> {
        self.seed = seed.to_vec();
        Ok(())
    }
    fn g1_begin(&mut self, len: usize) -> Result<()> {
        self.g1.push(Vec::with_capacity(len));
        Ok(())
    }
    fn g1_chunk(&mut self, pts: &[B::G1]) -> Result<()> {
        self.g1.last_mut().unwrap().extend_from_slice(pts);
        Ok(())
    }
    fn g2_begin(&mut self, len: usize) -> Result<()> {
        self.g2.push(Vec::with_capacity(len));
        Ok(())
    }
    fn g2_chunk(&mut self, pts: &[B::G2]) -> Result<()> {
        self.g2.last_mut().unwrap().extend_from_slice(pts);
        Ok(())
    }
    fn gt(&mut self, x: &B::Gt) -> Result<()> {
        self.gt = Some(*x);
        Ok(())
    }
    fn masked(&mut self, m: &[u8]) -> Result<()> {
        self.masked = m.to_vec();
        Ok(())
    }
}

/// Read the parts of a [`Ciphertext`] in memory.
pub struct MemSource<'a, B: Backend> {
    ct: &'a Ciphertext<B>,
    g1_next: usize,
    g2_next: usize,
}

impl<'a, B: Backend> MemSource<'a, B> {
    pub fn new(ct: &'a Ciphertext<B>) -> Self {
        Self { ct, g1_next: 0, g2_next: 0 }
    }
}

fn feed<T>(v: &[T], len: usize, chunk: usize, f: &mut dyn FnMut(usize, &[T])) -> Result<()> {
    if v.len() != len {
        return Err(Error::Malformed("vector length".into()));
    }
    for (i, c) in v.chunks(chunk.max(1)).enumerate() {
        f(i * chunk, c);
    }
    Ok(())
}

impl<'a, B: Backend> Source<B> for MemSource<'a, B> {
    fn seed(&mut self) -> Result<Vec<u8>> {
        Ok(self.ct.seed.clone())
    }
    fn g1_vec(&mut self, len: usize, chunk: usize, f: &mut dyn FnMut(usize, &[B::G1])) -> Result<()> {
        let c = self.ct;
        let v = [&c.f0, &c.f1, &c.p_quo, &c.p_rem, &c.y][self.g1_next];
        self.g1_next += 1;
        feed(v, len, chunk, f)
    }
    fn g2_vec(&mut self, len: usize, chunk: usize, f: &mut dyn FnMut(usize, &[B::G2])) -> Result<()> {
        let c2 = if self.g2_next < 7 { &self.ct.ct2 } else { &self.ct.ct2_alpha };
        let v = [&c2.h0, &c2.h1, &c2.s, &c2.b_quo, &c2.b_rem, &c2.b_tie, &c2.b_cross][self.g2_next % 7];
        self.g2_next += 1;
        feed(v, len, chunk, f)
    }
    fn gt(&mut self) -> Result<B::Gt> {
        Ok(self.ct.k_alpha)
    }
    fn masked(&mut self) -> Result<Vec<u8>> {
        Ok(self.ct.masked.clone())
    }
}

// ---------------------------------------------------------------- bytes

/// Write the parts in the format of [`crate::io`].
pub struct WriterSink<W: Write> {
    w: W,
    buf: Vec<u8>,
}

impl<W: Write> WriterSink<W> {
    pub fn new(mut w: W) -> Result<Self> {
        let mut m = Vec::with_capacity(8);
        framing::write_header(&mut m);
        w.write_all(&m).map_err(io_err)?;
        Ok(Self { w, buf: Vec::new() })
    }
    pub fn into_inner(mut self) -> Result<W> {
        self.w.flush().map_err(io_err)?;
        Ok(self.w)
    }
    fn len(&mut self, n: usize) -> Result<()> {
        let mut b = Vec::with_capacity(8);
        framing::put_len(&mut b, n as u64);
        self.w.write_all(&b).map_err(io_err)
    }
}

fn encode_par<T: Sync>(pts: &[T], size: usize, write: fn(&T, &mut Vec<u8>), out: &mut Vec<u8>) {
    out.clear();
    out.resize(pts.len() * size, 0);
    out.par_chunks_mut(size).zip(pts.par_iter()).for_each(|(o, p)| {
        let mut v = Vec::with_capacity(size);
        write(p, &mut v);
        o.copy_from_slice(&v);
    });
}

impl<B: Backend, W: Write> Sink<B> for WriterSink<W> {
    fn seed(&mut self, seed: &[u8]) -> Result<()> {
        self.len(seed.len())?;
        self.w.write_all(seed).map_err(io_err)
    }
    fn g1_begin(&mut self, len: usize) -> Result<()> {
        self.len(len)
    }
    fn g1_chunk(&mut self, pts: &[B::G1]) -> Result<()> {
        encode_par(pts, B::G1_BYTES, B::g1_write, &mut self.buf);
        self.w.write_all(&self.buf).map_err(io_err)
    }
    fn g2_begin(&mut self, len: usize) -> Result<()> {
        self.len(len)
    }
    fn g2_chunk(&mut self, pts: &[B::G2]) -> Result<()> {
        encode_par(pts, B::G2_BYTES, B::g2_write, &mut self.buf);
        self.w.write_all(&self.buf).map_err(io_err)
    }
    fn gt(&mut self, x: &B::Gt) -> Result<()> {
        let mut v = Vec::new();
        B::gt_write(x, &mut v);
        self.w.write_all(&v).map_err(io_err)
    }
    fn masked(&mut self, m: &[u8]) -> Result<()> {
        self.len(m.len())?;
        self.w.write_all(m).map_err(io_err)
    }
}

/// Read the parts from bytes in the format of [`crate::io`]. It checks
/// every length against the expected length before it reads.
pub struct ReaderSource<R: Read> {
    r: R,
    buf: Vec<u8>,
    subgroup_checks: bool,
}

impl<R: Read> ReaderSource<R> {
    pub fn new(mut r: R) -> Result<Self> {
        let mut m = [0u8; 8];
        r.read_exact(&mut m).map_err(io_err)?;
        if !framing::is_magic(&m) {
            return Err(Error::Malformed("bad magic".into()));
        }
        Ok(Self { r, buf: Vec::new(), subgroup_checks: true })
    }
    /// Skip the `G_2` subgroup check (about 73 us of the 89 us that a `G_2`
    /// point costs to read). The points stay on the curve.
    ///
    /// Use this only when the decryptor does not reveal its output. A
    /// malicious encryptor can put points outside the subgroup, and the
    /// output can then depend on the witness in small subgroups.
    pub fn without_subgroup_checks(mut self) -> Self {
        self.subgroup_checks = false;
        self
    }
    /// Read a length. It must equal `expected` if set and be at most `max`.
    fn len(&mut self, expected: Option<usize>, max: u64, what: &str) -> Result<usize> {
        let mut b = [0u8; 8];
        self.r.read_exact(&mut b).map_err(io_err)?;
        let n = framing::read_u64(&b, 0).ok_or_else(|| Error::Malformed("length".into()))?;
        framing::check_len(n, expected.map(|e| e as u64), max).map_err(|_| Error::Malformed(what.into()))
    }
    fn vec<T: Send>(
        &mut self,
        len: usize,
        chunk: usize,
        size: usize,
        read: fn(&[u8]) -> Option<T>,
        f: &mut dyn FnMut(usize, &[T]),
    ) -> Result<()> {
        self.len(Some(len), u64::MAX, "vector length")?;
        let chunk = chunk.max(1);
        let mut off = 0;
        while off < len {
            let n = chunk.min(len - off);
            self.buf.resize(n * size, 0);
            self.r.read_exact(&mut self.buf).map_err(io_err)?;
            let pts: Vec<T> = self
                .buf
                .par_chunks_exact(size)
                .map(read)
                .collect::<Option<Vec<T>>>()
                .ok_or_else(|| Error::Malformed("bad group element".into()))?;
            f(off, &pts);
            off += n;
        }
        Ok(())
    }
    /// Fail if bytes remain after the ciphertext.
    pub fn finish(mut self) -> Result<()> {
        let mut b = [0u8; 1];
        match self.r.read(&mut b).map_err(io_err)? {
            0 => Ok(()),
            _ => Err(Error::Malformed("trailing bytes".into())),
        }
    }
}

impl<B: Backend, R: Read> Source<B> for ReaderSource<R> {
    fn seed(&mut self) -> Result<Vec<u8>> {
        let n = self.len(None, 1024, "seed length")?;
        let mut s = vec![0u8; n];
        self.r.read_exact(&mut s).map_err(io_err)?;
        Ok(s)
    }
    fn g1_vec(&mut self, len: usize, chunk: usize, f: &mut dyn FnMut(usize, &[B::G1])) -> Result<()> {
        self.vec(len, chunk, B::G1_BYTES, B::g1_read, f)
    }
    fn g2_vec(&mut self, len: usize, chunk: usize, f: &mut dyn FnMut(usize, &[B::G2])) -> Result<()> {
        let read = if self.subgroup_checks { B::g2_read } else { B::g2_read_no_subgroup_check };
        self.vec(len, chunk, B::G2_BYTES, read, f)
    }
    fn gt(&mut self) -> Result<B::Gt> {
        let mut b = vec![0u8; B::GT_BYTES];
        self.r.read_exact(&mut b).map_err(io_err)?;
        B::gt_read(&b).ok_or_else(|| Error::Malformed("bad G_T element".into()))
    }
    fn masked(&mut self) -> Result<Vec<u8>> {
        let n = self.len(None, 1 << 30, "message length")?;
        let mut m = vec![0u8; n];
        self.r.read_exact(&mut m).map_err(io_err)?;
        Ok(m)
    }
}

#[cfg(test)]
mod tests {
    use crate::backend::{Bn254Backend, Clear};
    use crate::io::to_bytes;
    use crate::scheme::{decrypt_from_reader, encrypt, encrypt_to_writer, setup};
    use crate::{Backend, Error, Preset};
    use ark_std::rand::SeedableRng;
    use praxis_bqs::synthetic::random_satisfiable;
    use praxis_bqs::Shape;
    use rand_chacha::ChaCha20Rng;

    fn check<B: Backend>() {
        let mut rng = ChaCha20Rng::seed_from_u64(5);
        let shape = Shape { n_vars: 300, n_constraints: 6, max_products: 9 };
        let (sys, w) = random_satisfiable(&mut rng, shape, 3);
        let pp = setup(&sys, &Preset { j: 3, j2: 3, ..Preset::toy() }).unwrap();
        let msg = b"streamed".to_vec();
        // The same coins give the same bytes, in memory or streamed.
        let ct = encrypt::<B, _, _>(&pp, &msg, &mut ChaCha20Rng::seed_from_u64(1));
        let streamed = encrypt_to_writer::<B, _, _, _>(&pp, &msg, &mut ChaCha20Rng::seed_from_u64(1), Vec::new()).unwrap();
        assert_eq!(streamed, to_bytes(&ct));
        // Streamed decryption from a file.
        let path = std::env::temp_dir().join(format!("praxis-stream-{}.ct", std::process::id()));
        std::fs::write(&path, &streamed).unwrap();
        let f = std::io::BufReader::new(std::fs::File::open(&path).unwrap());
        let (out, _) = decrypt_from_reader::<B, _, _>(&pp, f, &w).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(out, msg);
        // Truncated or extended input fails.
        for cut in [0, 7, 100, streamed.len() / 2, streamed.len() - 1] {
            assert!(matches!(decrypt_from_reader::<B, _, _>(&pp, &streamed[..cut], &w), Err(Error::Malformed(_))));
        }
        let mut longer = streamed.clone();
        longer.push(0);
        assert!(matches!(decrypt_from_reader::<B, _, _>(&pp, &longer[..], &w), Err(Error::Malformed(_))));
    }

    #[test]
    fn stream_clear() {
        check::<Clear>();
    }

    #[test]
    fn stream_bn254() {
        crate::ct::set_constant_time(false);
        check::<Bn254Backend>();
        crate::ct::set_constant_time(true);
    }
}
