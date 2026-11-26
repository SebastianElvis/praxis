//! Binary format for ciphertexts.
//!
//! The format is:
//! - the magic `PRAXISv1`,
//! - the seed, as a `u64` length and raw bytes,
//! - the vector fields, as a `u64` length and fixed-size elements,
//! - `k_alpha`, as one `G_T` element,
//! - `masked`, as a `u64` length and raw bytes.
//!
//! Lengths are little-endian. The verified parser
//! `praxis_vcore::framing::parse` reads the framing. It checks every length
//! against the input before this module allocates memory.

use crate::backend::Backend;
use crate::error::{Error, Result};
use crate::params::Params;
use crate::scheme::{check_shape, Ciphertext, Ct2};
use praxis_vcore::framing::{self, FieldKind, ParseError};
use rayon::prelude::*;
use std::path::Path;

fn malformed(m: impl Into<String>) -> Error {
    Error::Malformed(m.into())
}

fn parse_error(e: ParseError) -> Error {
    malformed(match e {
        ParseError::BadMagic => "bad magic",
        ParseError::Truncated => "unexpected end of input",
        ParseError::TooLong => "length exceeds input",
        ParseError::Count => "length does not match the parameters",
        ParseError::Trailing => "trailing bytes",
        ParseError::Layout => "bad layout",
    })
}

/// Encode a ciphertext as bytes.
pub fn to_bytes<B: Backend>(ct: &Ciphertext<B>) -> Vec<u8> {
    let mut out = Vec::new();
    framing::write_header(&mut out);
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

/// The fields of a ciphertext, in order.
fn layout<B: Backend>() -> Vec<FieldKind> {
    let g1 = FieldKind::Elems { size: B::G1_BYTES };
    let g2 = FieldKind::Elems { size: B::G2_BYTES };
    let mut l = vec![FieldKind::Raw, g1, g1, g1, g1, g1];
    l.extend([g2; 14]);
    l.extend([FieldKind::Fixed { size: B::GT_BYTES }, FieldKind::Raw]);
    l
}

/// The count of each field that `p` gives (see [`check_shape`]).
fn expected_counts(p: &Params) -> Vec<Option<u64>> {
    let n1 = p.n_vars() + 1;
    let legs = p.n_legs();
    let n_rem = p.delta2 - p.delta2.div_ceil(p.nu);
    let ct2 = [legs * n1, legs * n1, legs, p.n_cells() * p.j, p.n_cells() * p.j2, 3 * (p.n - 1), 5 * (2 * p.n - 1)];
    let counts = [p.seed_bytes, p.k1 * n1, p.k1 * n1, p.delta, n_rem, n1].into_iter().chain(ct2).chain(ct2);
    counts.map(|c| Some(c as u64)).chain([None, None]).collect()
}

/// Decode a ciphertext from bytes. The lengths must match `p`.
pub fn from_bytes<B: Backend>(p: &Params, bytes: &[u8]) -> Result<Ciphertext<B>> {
    let ranges = framing::parse(&layout::<B>(), bytes, &expected_counts(p)).map_err(parse_error)?;
    let mut fields = ranges.iter().map(|&(start, len, _)| &bytes[start..start + len]);
    let mut next = || fields.next().ok_or_else(|| malformed("bad layout"));
    let seed = next()?.to_vec();
    let f0 = get_vec(next()?, B::G1_BYTES, B::g1_read)?;
    let f1 = get_vec(next()?, B::G1_BYTES, B::g1_read)?;
    let p_quo = get_vec(next()?, B::G1_BYTES, B::g1_read)?;
    let p_rem = get_vec(next()?, B::G1_BYTES, B::g1_read)?;
    let y = get_vec(next()?, B::G1_BYTES, B::g1_read)?;
    let ct2 = get_ct2::<B>(&mut next)?;
    let ct2_alpha = get_ct2::<B>(&mut next)?;
    let k_alpha = B::gt_read(next()?).ok_or_else(|| malformed("bad G_T element"))?;
    let masked = next()?.to_vec();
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
    framing::put_len(out, n as u64);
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

/// Decode the elements of `elem` bytes each in `bytes`, in parallel.
fn get_vec<T: Send>(bytes: &[u8], elem: usize, read: impl Fn(&[u8]) -> Option<T> + Send + Sync) -> Result<Vec<T>> {
    bytes
        .par_chunks_exact(elem)
        .map(read)
        .collect::<Option<Vec<T>>>()
        .ok_or_else(|| malformed("bad group element"))
}

fn get_ct2<'a, B: Backend>(next: &mut impl FnMut() -> Result<&'a [u8]>) -> Result<Ct2<B>> {
    Ok(Ct2 {
        h0: get_vec(next()?, B::G2_BYTES, B::g2_read)?,
        h1: get_vec(next()?, B::G2_BYTES, B::g2_read)?,
        s: get_vec(next()?, B::G2_BYTES, B::g2_read)?,
        b_quo: get_vec(next()?, B::G2_BYTES, B::g2_read)?,
        b_rem: get_vec(next()?, B::G2_BYTES, B::g2_read)?,
        b_tie: get_vec(next()?, B::G2_BYTES, B::g2_read)?,
        b_cross: get_vec(next()?, B::G2_BYTES, B::g2_read)?,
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
            let mut bytes = Vec::new();
            framing::write_header(&mut bytes);
            bytes.extend_from_slice(&tail);
            let _ = from_bytes::<Clear>(&params(), &bytes);
        }
    }
}
