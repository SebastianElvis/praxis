//! The two random oracles of Section 3.3, built on SHAKE256 with domain tags.
//!
//! The paper does not fix a hash function. These choices are ours.

use ark_bn254::Fr;
use ark_ff::PrimeField;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

const TAG_SEED: &[u8] = b"praxis/v1/H_seed";
const TAG_KEY: &[u8] = b"praxis/v1/H_key";

/// `H_seed(seed, i, j)`: one entry of the MSIS matrix, an element of `R_q`
/// with `d_r` coefficients. Each coefficient takes 48 bytes (384 bits)
/// reduced modulo `q`, so its bias is below 2^-130.
pub fn h_seed(seed: &[u8], i: u32, j: u32, d_r: usize) -> Vec<Fr> {
    let mut h = Shake256::default();
    h.update(TAG_SEED);
    h.update(&(seed.len() as u32).to_le_bytes());
    h.update(seed);
    h.update(&i.to_le_bytes());
    h.update(&j.to_le_bytes());
    let mut rd = h.finalize_xof();
    let mut buf = [0u8; 48];
    (0..d_r)
        .map(|_| {
            rd.read(&mut buf);
            Fr::from_le_bytes_mod_order(&buf)
        })
        .collect()
}

/// `H_key(K)`: a key stream of `len` bytes from the bytes of `K` in `G_T`.
pub fn h_key(gt_bytes: &[u8], len: usize) -> Vec<u8> {
    let mut h = Shake256::default();
    h.update(TAG_KEY);
    h.update(&(gt_bytes.len() as u32).to_le_bytes());
    h.update(gt_bytes);
    let mut out = vec![0u8; len];
    h.finalize_xof().read(&mut out);
    out
}

/// XOR two byte strings of equal length.
pub fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}
