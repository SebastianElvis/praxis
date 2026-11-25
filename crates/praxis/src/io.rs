//! Binary format for ciphertexts.
//!
//! The format is:
//! - the magic `PRAXISv1`,
//! - the seed, as a `u64` length and raw bytes,
//! - the vector fields, as a `u64` length and fixed-size elements,
//! - `k_alpha`, as one `G_T` element,
//! - `masked`, as a `u64` length and raw bytes.
//!
//! Lengths are little-endian. The reader checks every length against the
//! input before it allocates memory.

use crate::backend::Backend;
use crate::error::{Error, Result};
use crate::params::Params;
use crate::scheme::{check_shape, Ciphertext, Ct2};
use rayon::prelude::*;
use std::path::Path;

const MAGIC: &[u8; 8] = b"PRAXISv1";

fn malformed(m: impl Into<String>) -> Error {
    Error::Malformed(m.into())
}

/// Encode a ciphertext as bytes.
pub fn to_bytes<B: Backend>(ct: &Ciphertext<B>) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    put_raw(&mut out, &ct.seed);
    put_vec(&mut out, &ct.f0, B::g1_write);
    put_vec(&mut out, &ct.f1, B::g1_write);
    put_vec(&mut out, &ct.p_quo, B::g1_write);
    put_vec(&mut out, &ct.p_rem, B::g1_write);
    put_vec(&mut out, &ct.y, B::g1_write);
    put_ct2::<B>(&mut out, &ct.ct2);
    put_ct2::<B>(&mut out, &ct.ct2_alpha);
    B::gt_write(&ct.k_alpha, &mut out);
    put_raw(&mut out, &ct.masked);
    out
}

/// Decode a ciphertext from bytes. The lengths must match `p`.
pub fn from_bytes<B: Backend>(p: &Params, bytes: &[u8]) -> Result<Ciphertext<B>> {
    let mut r = Reader { buf: bytes, pos: 0 };
    if r.take(MAGIC.len())? != MAGIC {
        return Err(malformed("bad magic"));
    }
    let seed = r.raw()?;
    let f0 = get_vec(&mut r, B::G1_BYTES, B::g1_read)?;
    let f1 = get_vec(&mut r, B::G1_BYTES, B::g1_read)?;
    let p_quo = get_vec(&mut r, B::G1_BYTES, B::g1_read)?;
    let p_rem = get_vec(&mut r, B::G1_BYTES, B::g1_read)?;
    let y = get_vec(&mut r, B::G1_BYTES, B::g1_read)?;
    let ct2 = get_ct2::<B>(&mut r)?;
    let ct2_alpha = get_ct2::<B>(&mut r)?;
    let k_alpha = B::gt_read(r.take(B::GT_BYTES)?).ok_or_else(|| malformed("bad G_T element"))?;
    let masked = r.raw()?;
    if r.remaining() != 0 {
        return Err(malformed("trailing bytes"));
    }
    let ct = Ciphertext { seed, f0, f1, p_quo, p_rem, y, ct2, ct2_alpha, k_alpha, masked };
    check_shape(p, &ct)?;
    Ok(ct)
}

/// Write a ciphertext to a file. An existing file is replaced.
pub fn write_file<B: Backend>(ct: &Ciphertext<B>, path: &Path) -> std::io::Result<()> {
    std::fs::write(path, to_bytes(ct))
}

/// Read a ciphertext from a file. The lengths must match `p`.
pub fn read_file<B: Backend>(p: &Params, path: &Path) -> Result<Ciphertext<B>> {
    let bytes = std::fs::read(path).map_err(|e| malformed(format!("cannot read file: {e}")))?;
    from_bytes(p, &bytes)
}

// ---------------------------------------------------------------- writing

fn put_len(out: &mut Vec<u8>, n: usize) {
    out.extend_from_slice(&(n as u64).to_le_bytes());
}

fn put_raw(out: &mut Vec<u8>, b: &[u8]) {
    put_len(out, b.len());
    out.extend_from_slice(b);
}

fn put_vec<T>(out: &mut Vec<u8>, v: &[T], write: impl Fn(&T, &mut Vec<u8>)) {
    put_len(out, v.len());
    for x in v {
        write(x, out);
    }
}

fn put_ct2<B: Backend>(out: &mut Vec<u8>, c: &Ct2<B>) {
    put_vec(out, &c.h0, B::g2_write);
    put_vec(out, &c.h1, B::g2_write);
    put_vec(out, &c.s, B::g2_write);
    put_vec(out, &c.b_quo, B::g2_write);
    put_vec(out, &c.b_rem, B::g2_write);
    put_vec(out, &c.b_tie, B::g2_write);
    put_vec(out, &c.b_cross, B::g2_write);
}

// ---------------------------------------------------------------- reading

/// A cursor over the input. Every read checks the bytes that remain.
struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        if n > self.remaining() {
            return Err(malformed("unexpected end of input"));
        }
        let out = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(out)
    }

    /// Read a `u64` count of elements of `elem` bytes each.
    /// Fail if the elements do not fit in the rest of the input.
    fn count(&mut self, elem: usize) -> Result<usize> {
        let raw: [u8; 8] = self.take(8)?.try_into().map_err(|_| malformed("bad length"))?;
        let n = usize::try_from(u64::from_le_bytes(raw)).map_err(|_| malformed("length too large"))?;
        match n.checked_mul(elem) {
            Some(total) if total <= self.remaining() => Ok(n),
            _ => Err(malformed("length exceeds input")),
        }
    }

    /// Read a length and the raw bytes that follow it.
    fn raw(&mut self) -> Result<Vec<u8>> {
        let n = self.count(1)?;
        Ok(self.take(n)?.to_vec())
    }
}

/// Read a vector of fixed-size elements. Decode the elements in parallel.
fn get_vec<T: Send>(r: &mut Reader, elem: usize, read: impl Fn(&[u8]) -> Option<T> + Send + Sync) -> Result<Vec<T>> {
    let n = r.count(elem)?;
    let bytes = r.take(n * elem)?;
    bytes
        .par_chunks_exact(elem)
        .map(read)
        .collect::<Option<Vec<T>>>()
        .ok_or_else(|| malformed("bad group element"))
}

fn get_ct2<B: Backend>(r: &mut Reader) -> Result<Ct2<B>> {
    Ok(Ct2 {
        h0: get_vec(r, B::G2_BYTES, B::g2_read)?,
        h1: get_vec(r, B::G2_BYTES, B::g2_read)?,
        s: get_vec(r, B::G2_BYTES, B::g2_read)?,
        b_quo: get_vec(r, B::G2_BYTES, B::g2_read)?,
        b_rem: get_vec(r, B::G2_BYTES, B::g2_read)?,
        b_tie: get_vec(r, B::G2_BYTES, B::g2_read)?,
        b_cross: get_vec(r, B::G2_BYTES, B::g2_read)?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::{Bn254Backend, Clear};
    use crate::params::Preset;
    use crate::scheme::{decrypt, encrypt, setup};
    use ark_std::rand::{Rng, SeedableRng};
    use praxis_bqs::synthetic::random_satisfiable;
    use praxis_bqs::Shape;
    use proptest::prelude::*;
    use rand_chacha::ChaCha20Rng;

    const SHAPE: Shape = Shape { n_vars: 12, n_constraints: 4, max_products: 2 };
    const MSG: &[u8] = b"praxis witness encryption test message";

    fn params() -> Params {
        Params::new(SHAPE, &Preset::toy()).unwrap()
    }

    /// A system, a witness, and a ciphertext of `MSG`.
    fn fixture<B: Backend>() -> (praxis_bqs::Bqs, Vec<bool>, Ciphertext<B>) {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let (sys, w) = random_satisfiable(&mut rng, SHAPE, 3);
        let ct = {
            let pp = setup(&sys, &Preset::toy()).unwrap();
            encrypt::<B, _, _>(&pp, MSG, &mut rng)
        };
        (sys, w, ct)
    }

    fn assert_same_ct2<B: Backend>(a: &Ct2<B>, b: &Ct2<B>) {
        assert_eq!(a.h0, b.h0);
        assert_eq!(a.h1, b.h1);
        assert_eq!(a.s, b.s);
        assert_eq!(a.b_quo, b.b_quo);
        assert_eq!(a.b_rem, b.b_rem);
        assert_eq!(a.b_tie, b.b_tie);
        assert_eq!(a.b_cross, b.b_cross);
    }

    fn assert_same<B: Backend>(a: &Ciphertext<B>, b: &Ciphertext<B>) {
        assert_eq!(a.seed, b.seed);
        assert_eq!(a.f0, b.f0);
        assert_eq!(a.f1, b.f1);
        assert_eq!(a.p_quo, b.p_quo);
        assert_eq!(a.p_rem, b.p_rem);
        assert_eq!(a.y, b.y);
        assert_same_ct2(&a.ct2, &b.ct2);
        assert_same_ct2(&a.ct2_alpha, &b.ct2_alpha);
        assert_eq!(a.k_alpha, b.k_alpha);
        assert_eq!(a.masked, b.masked);
    }

    fn round_trip<B: Backend>() {
        let (sys, w, ct) = fixture::<B>();
        let bytes = to_bytes(&ct);
        let back: Ciphertext<B> = from_bytes(&params(), &bytes).unwrap();
        assert_same(&back, &ct);
        assert_eq!(to_bytes(&back), bytes);
        let pp = setup(&sys, &Preset::toy()).unwrap();
        assert_eq!(decrypt(&pp, &back, &w).unwrap(), MSG.to_vec());
    }

    #[test]
    fn round_trip_clear() {
        round_trip::<Clear>();
    }

    #[test]
    fn round_trip_bn254() {
        round_trip::<Bn254Backend>();
    }

    #[test]
    fn file_round_trip() {
        let (_, _, ct) = fixture::<Clear>();
        let path = std::env::temp_dir().join(format!("praxis-io-test-{}.bin", std::process::id()));
        write_file(&ct, &path).unwrap();
        let back: Ciphertext<Clear> = read_file(&params(), &path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_same(&back, &ct);
    }

    /// Every prefix of the encoding must fail to decode, and none may panic.
    fn check_truncations<B: Backend>(step: usize) {
        let (_, _, ct) = fixture::<B>();
        let bytes = to_bytes(&ct);
        let lens = (0..bytes.len()).step_by(step).chain(bytes.len().saturating_sub(10)..bytes.len());
        for len in lens {
            assert!(from_bytes::<B>(&params(), &bytes[..len]).is_err(), "prefix of {len} bytes decoded");
        }
    }

    #[test]
    fn truncations_clear() {
        check_truncations::<Clear>(7);
    }

    #[test]
    fn truncations_bn254() {
        check_truncations::<Bn254Backend>(997);
    }

    /// Change single bytes at random positions. The decoder may accept or
    /// reject the input, but it must not panic.
    fn check_flips<B: Backend>(count: usize) {
        let (_, _, ct) = fixture::<B>();
        let bytes = to_bytes(&ct);
        let p = params();
        let mut rng = ChaCha20Rng::seed_from_u64(99);
        for _ in 0..count {
            let i = rng.gen_range(0..bytes.len());
            let mut bad = bytes.clone();
            bad[i] ^= rng.gen_range(1..=255u8);
            let _ = from_bytes::<B>(&p, &bad);
        }
    }

    #[test]
    fn flips_clear() {
        check_flips::<Clear>(200);
    }

    #[test]
    fn flips_bn254() {
        check_flips::<Bn254Backend>(200);
    }

    proptest! {
        #[test]
        fn arbitrary_bytes_do_not_panic(bytes in proptest::collection::vec(any::<u8>(), 0..=4096)) {
            let _ = from_bytes::<Clear>(&params(), &bytes);
        }

        #[test]
        fn magic_then_arbitrary_bytes_do_not_panic(tail in proptest::collection::vec(any::<u8>(), 0..=4096)) {
            let mut bytes = MAGIC.to_vec();
            bytes.extend_from_slice(&tail);
            let _ = from_bytes::<Clear>(&params(), &bytes);
        }
    }
}
