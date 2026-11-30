//! Bilinear group backends.
//!
//! [`Bn254`] is the real instantiation. [`Clear`] replaces every group
//! element `[x]` by the scalar `x` and the pairing by a product. Clear has no
//! security. It runs the same code paths fast, so tests can check the
//! algebra of the scheme apart from the curve code.
//!
//! All groups are written additively, as in the paper.

use ark_bn254::{Bn254, Fq, Fq12, Fq6, Fr, G1Affine, G1Projective, G2Affine, G2Projective};
use ark_ec::pairing::{Pairing, PairingOutput};
use ark_ec::scalar_mul::BatchMulPreprocessing;
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup, VariableBaseMSM};
use ark_ff::{AdditiveGroup, PrimeField, UniformRand, Zero};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize, Compress, Validate};
use ark_std::rand::Rng;
use rayon::prelude::*;
use std::fmt::Debug;
use std::hash::Hash;

pub trait Backend: Sync + Send + 'static {
    type G1: Copy + Clone + Send + Sync + PartialEq + Debug;
    type G2: Copy + Clone + Send + Sync + PartialEq + Debug;
    type Gt: Copy + Clone + Send + Sync + PartialEq + Debug;
    /// The name of a sign class `{V, -V}` of `G_T` (Section 5.2).
    type Name: Copy + Clone + Send + Sync + Eq + Hash + Debug;
    /// The key of a random 64-bit fingerprint of names.
    type FpKey: Clone + Send + Sync;

    const G1_BYTES: usize;
    const G2_BYTES: usize;
    const GT_BYTES: usize;

    /// `[s_i]_1` for every scalar (fixed-base batch multiplication).
    fn g1_gen_muls(s: &[Fr]) -> Vec<Self::G1>;
    fn g2_gen_muls(s: &[Fr]) -> Vec<Self::G2>;
    fn gt_gen_mul(s: Fr) -> Self::Gt;

    fn g1_msm(b: &[Self::G1], s: &[Fr]) -> Self::G1;
    fn g2_msm(b: &[Self::G2], s: &[Fr]) -> Self::G2;
    /// `sum_{i : bits[i]} b[i]`.
    fn g1_select_sum(b: &[Self::G1], bits: &[bool]) -> Self::G1;
    fn g2_select_sum(b: &[Self::G2], bits: &[bool]) -> Self::G2;
    /// `g1_select_sum` of each row of `len` points in `rows`.
    fn g1_select_sums(rows: &[Self::G1], len: usize, bits: &[bool]) -> Vec<Self::G1> {
        rows.par_chunks(len).map(|r| Self::g1_select_sum(r, bits)).collect()
    }
    /// `g2_select_sum` of each row of `len` points in `rows`.
    fn g2_select_sums(rows: &[Self::G2], len: usize, bits: &[bool]) -> Vec<Self::G2> {
        rows.par_chunks(len).map(|r| Self::g2_select_sum(r, bits)).collect()
    }
    fn g1_mul(p: Self::G1, s: Fr) -> Self::G1;
    fn g2_mul(p: Self::G2, s: Fr) -> Self::G2;

    /// `sum_i e(a_i, b_i)`.
    fn pairing_sum(a: &[Self::G1], b: &[Self::G2]) -> Self::Gt;

    fn gt_zero() -> Self::Gt;
    fn gt_add(a: &Self::Gt, b: &Self::Gt) -> Self::Gt;
    fn gt_neg(a: &Self::Gt) -> Self::Gt;
    fn gt_sub(a: &Self::Gt, b: &Self::Gt) -> Self::Gt {
        Self::gt_add(a, &Self::gt_neg(b))
    }
    fn gt_mul(a: &Self::Gt, s: Fr) -> Self::Gt;
    fn gt_name(a: &Self::Gt) -> Self::Name;
    /// Call `f(j, name(start + j step))` for `j` in `0..count`.
    fn name_walk(start: &Self::Gt, step: &Self::Gt, count: u64, f: &mut dyn FnMut(u64, &Self::Name)) {
        let mut cur = *start;
        for j in 0..count {
            f(j, &Self::gt_name(&cur));
            cur = Self::gt_add(&cur, step);
        }
    }
    fn fp_key<R: Rng>(rng: &mut R) -> Self::FpKey;
    fn fingerprint(n: &Self::Name, key: &Self::FpKey) -> u64;
    /// The verified search (`praxis_vcore::search::search`), if the backend
    /// has one. `None` means: use the fast path of [`crate::search::search`].
    fn search_override(_lambda: &Self::Gt, _psi: &Self::Gt, _bound: u128, _b_bar: u64) -> Option<Option<i128>> {
        None
    }

    fn g1_write(p: &Self::G1, out: &mut Vec<u8>);
    fn g2_write(p: &Self::G2, out: &mut Vec<u8>);
    fn gt_write(p: &Self::Gt, out: &mut Vec<u8>);
    fn g1_read(b: &[u8]) -> Option<Self::G1>;
    fn g2_read(b: &[u8]) -> Option<Self::G2>;
    /// Read a point of the curve without the prime-order subgroup check.
    /// Decompression puts the point on the curve. See [`crate::stream::ReaderSource::without_subgroup_checks`].
    fn g2_read_no_subgroup_check(b: &[u8]) -> Option<Self::G2> {
        Self::g2_read(b)
    }
    fn gt_read(b: &[u8]) -> Option<Self::Gt>;
}

/// `i` as a field element (any sign).
pub fn fr_from_i128(i: i128) -> Fr {
    let f = Fr::from(i.unsigned_abs());
    if i < 0 {
        -f
    } else {
        f
    }
}

// ---------------------------------------------------------------- Clear

/// Group elements are their discrete logarithms. No security.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clear;

impl Backend for Clear {
    type G1 = Fr;
    type G2 = Fr;
    type Gt = Fr;
    type Name = Fr;
    type FpKey = u64;
    const G1_BYTES: usize = 32;
    const G2_BYTES: usize = 32;
    const GT_BYTES: usize = 32;

    fn g1_gen_muls(s: &[Fr]) -> Vec<Fr> {
        s.to_vec()
    }
    fn g2_gen_muls(s: &[Fr]) -> Vec<Fr> {
        s.to_vec()
    }
    fn gt_gen_mul(s: Fr) -> Fr {
        s
    }
    fn g1_msm(b: &[Fr], s: &[Fr]) -> Fr {
        b.par_iter().zip(s.par_iter()).map(|(x, y)| *x * y).sum()
    }
    fn g2_msm(b: &[Fr], s: &[Fr]) -> Fr {
        Self::g1_msm(b, s)
    }
    fn g1_select_sum(b: &[Fr], bits: &[bool]) -> Fr {
        b.iter().zip(bits).filter(|(_, t)| **t).map(|(x, _)| *x).sum()
    }
    fn g2_select_sum(b: &[Fr], bits: &[bool]) -> Fr {
        Self::g1_select_sum(b, bits)
    }
    fn g1_mul(p: Fr, s: Fr) -> Fr {
        p * s
    }
    fn g2_mul(p: Fr, s: Fr) -> Fr {
        p * s
    }
    fn pairing_sum(a: &[Fr], b: &[Fr]) -> Fr {
        a.iter().zip(b).map(|(x, y)| *x * y).sum()
    }
    fn gt_zero() -> Fr {
        Fr::zero()
    }
    fn gt_add(a: &Fr, b: &Fr) -> Fr {
        *a + b
    }
    fn gt_neg(a: &Fr) -> Fr {
        -*a
    }
    fn gt_mul(a: &Fr, s: Fr) -> Fr {
        *a * s
    }
    fn gt_name(a: &Fr) -> Fr {
        let b = -*a;
        if a.into_bigint() <= b.into_bigint() {
            *a
        } else {
            b
        }
    }
    fn fp_key<R: Rng>(rng: &mut R) -> u64 {
        rng.gen()
    }
    fn fingerprint(n: &Fr, key: &u64) -> u64 {
        n.into_bigint().0[0] ^ key
    }
    /// The verified search over the exponent model. Its result equals the
    /// spec `rust_search` (praxis-vcore `search.rs`).
    fn search_override(lambda: &Fr, psi: &Fr, bound: u128, b_bar: u64) -> Option<Option<i128>> {
        use ark_std::rand::SeedableRng;
        use praxis_vcore::search::{search, ClearElem};
        if bound > 1 << 100 || b_bar > u32::MAX as u64 {
            return None;
        }
        // The verified `Fr` holds the same Montgomery limbs as arkworks.
        let elem = |x: &Fr| ClearElem { x: praxis_vcore::field::fr::Fr { l: (x.0).0 } };
        let key: u64 = rand_chacha::ChaCha20Rng::from_entropy().gen();
        Some(search(&elem(lambda), &elem(psi), &key, bound, b_bar))
    }
    fn g1_write(p: &Fr, out: &mut Vec<u8>) {
        p.serialize_compressed(out).unwrap();
    }
    fn g2_write(p: &Fr, out: &mut Vec<u8>) {
        p.serialize_compressed(out).unwrap();
    }
    fn gt_write(p: &Fr, out: &mut Vec<u8>) {
        p.serialize_compressed(out).unwrap();
    }
    fn g1_read(b: &[u8]) -> Option<Fr> {
        Fr::deserialize_compressed(b).ok()
    }
    fn g2_read(b: &[u8]) -> Option<Fr> {
        Fr::deserialize_compressed(b).ok()
    }
    fn gt_read(b: &[u8]) -> Option<Fr> {
        Fr::deserialize_compressed(b).ok()
    }
}

// ---------------------------------------------------------------- BN254

/// BN254 through arkworks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bn254Backend;

type Gt254 = PairingOutput<Bn254>;

fn select_sum<C: CurveGroup>(b: &[C::Affine], bits: &[bool]) -> C::Affine {
    b.par_chunks(4096)
        .zip(bits.par_chunks(4096))
        .map(|(bc, tc)| {
            let mut acc = C::zero();
            for (p, t) in bc.iter().zip(tc) {
                if *t {
                    acc += p;
                }
            }
            acc
        })
        .reduce(C::zero, |a, b| a + b)
        .into_affine()
}

/// The fixed-base tables of the two generators, built once (about 36 MB
/// for `G_1` and 72 MB for `G_2`). Streamed encryption calls the
/// multiplication once per row, so a table per call would cost too much.
fn table<C>(cell: &'static std::sync::OnceLock<BatchMulPreprocessing<C>>) -> &'static BatchMulPreprocessing<C>
where
    C: CurveGroup + PrimeGroup + ark_ec::ScalarMul<ScalarField = Fr, MulBase = C::Affine>,
{
    table_for(cell, 1 << 22)
}

fn table_for<C>(cell: &'static std::sync::OnceLock<BatchMulPreprocessing<C>>, n: usize) -> &'static BatchMulPreprocessing<C>
where
    C: CurveGroup + PrimeGroup + ark_ec::ScalarMul<ScalarField = Fr, MulBase = C::Affine>,
{
    cell.get_or_init(|| BatchMulPreprocessing::new(C::generator(), n))
}

fn gen_muls<C>(s: &[Fr], pre: &BatchMulPreprocessing<C>) -> Vec<C::Affine>
where
    C: CurveGroup + PrimeGroup + ark_ec::ScalarMul<ScalarField = Fr, MulBase = C::Affine>,
{
    // Bound the memory of the projective intermediates.
    s.par_chunks(1 << 20).flat_map_iter(|c| pre.batch_mul(c)).collect()
}

static G1_TABLE: std::sync::OnceLock<BatchMulPreprocessing<G1Projective>> = std::sync::OnceLock::new();
static G2_TABLE: std::sync::OnceLock<BatchMulPreprocessing<G2Projective>> = std::sync::OnceLock::new();
// Small tables for the CPU check of GPU batches (fast mode).
#[cfg(target_os = "macos")]
static G1_CHECK: std::sync::OnceLock<BatchMulPreprocessing<G1Projective>> = std::sync::OnceLock::new();
#[cfg(target_os = "macos")]
static G2_CHECK: std::sync::OnceLock<BatchMulPreprocessing<G2Projective>> = std::sync::OnceLock::new();

/// The CPU fixed-base path for checks: constant time if the mode is on.
#[cfg(target_os = "macos")]
fn g1_check(s: &[Fr]) -> Vec<G1Affine> {
    if crate::ct::constant_time_enabled() {
        crate::ct::g1_gen_muls_ct(s)
    } else {
        table_for(&G1_CHECK, 1 << 10).batch_mul(s)
    }
}

#[cfg(target_os = "macos")]
fn g2_check(s: &[Fr]) -> Vec<G2Affine> {
    if crate::ct::constant_time_enabled() {
        crate::ct::g2_gen_muls_ct(s)
    } else {
        table_for(&G2_CHECK, 1 << 10).batch_mul(s)
    }
}

impl Backend for Bn254Backend {
    type G1 = G1Affine;
    type G2 = G2Affine;
    type Gt = Gt254;
    type Name = Fq6;
    type FpKey = [Fq; 6];
    const G1_BYTES: usize = 32;
    const G2_BYTES: usize = 64;
    const GT_BYTES: usize = 384;

    fn g1_gen_muls(s: &[Fr]) -> Vec<G1Affine> {
        #[cfg(target_os = "macos")]
        if let Some(v) = crate::gpu_curve::gen_muls(s, &g1_check) {
            return v;
        }
        if crate::ct::constant_time_enabled() {
            return crate::ct::g1_gen_muls_ct(s);
        }
        gen_muls(s, table(&G1_TABLE))
    }
    fn g2_gen_muls(s: &[Fr]) -> Vec<G2Affine> {
        #[cfg(target_os = "macos")]
        if let Some(v) = crate::gpu_curve::gen_muls(s, &g2_check) {
            return v;
        }
        if crate::ct::constant_time_enabled() {
            return crate::ct::g2_gen_muls_ct(s);
        }
        gen_muls(s, table(&G2_TABLE))
    }
    fn gt_gen_mul(s: Fr) -> Gt254 {
        Gt254::generator() * s
    }
    fn g1_msm(b: &[G1Affine], s: &[Fr]) -> G1Affine {
        #[cfg(target_os = "macos")]
        if let Some(p) = crate::gpu_curve::msm(b, s) {
            return p.into_affine();
        }
        G1Projective::msm(b, s).expect("lengths").into_affine()
    }
    fn g2_msm(b: &[G2Affine], s: &[Fr]) -> G2Affine {
        #[cfg(target_os = "macos")]
        if let Some(p) = crate::gpu_curve::msm(b, s) {
            return p.into_affine();
        }
        G2Projective::msm(b, s).expect("lengths").into_affine()
    }
    fn g1_select_sums(rows: &[G1Affine], len: usize, bits: &[bool]) -> Vec<G1Affine> {
        #[cfg(target_os = "macos")]
        if let Some(v) = crate::gpu_curve::select_sums(rows, len, bits) {
            return v;
        }
        rows.par_chunks(len).map(|r| select_sum::<G1Projective>(r, bits)).collect()
    }
    fn g2_select_sums(rows: &[G2Affine], len: usize, bits: &[bool]) -> Vec<G2Affine> {
        #[cfg(target_os = "macos")]
        if let Some(v) = crate::gpu_curve::select_sums(rows, len, bits) {
            return v;
        }
        rows.par_chunks(len).map(|r| select_sum::<G2Projective>(r, bits)).collect()
    }
    fn g1_select_sum(b: &[G1Affine], bits: &[bool]) -> G1Affine {
        #[cfg(target_os = "macos")]
        if let Some(p) = crate::gpu_curve::select_sum(b, bits) {
            return p;
        }
        select_sum::<G1Projective>(b, bits)
    }
    fn g2_select_sum(b: &[G2Affine], bits: &[bool]) -> G2Affine {
        #[cfg(target_os = "macos")]
        if let Some(p) = crate::gpu_curve::select_sum(b, bits) {
            return p;
        }
        select_sum::<G2Projective>(b, bits)
    }
    fn g1_mul(p: G1Affine, s: Fr) -> G1Affine {
        (p * s).into_affine()
    }
    fn g2_mul(p: G2Affine, s: Fr) -> G2Affine {
        (p * s).into_affine()
    }
    fn pairing_sum(a: &[G1Affine], b: &[G2Affine]) -> Gt254 {
        // Skip pairs with an identity; the Miller loop of arkworks handles them, but this is faster.
        let (aa, bb): (Vec<_>, Vec<_>) =
            a.iter().zip(b).filter(|(x, y)| !x.is_zero() && !y.is_zero()).map(|(x, y)| (*x, *y)).unzip();
        if aa.is_empty() {
            return Gt254::zero();
        }
        // Several Miller loops in parallel, one final exponentiation.
        let chunk = aa.len().div_ceil(rayon::current_num_threads()).max(1);
        let ml: Fq12 = aa
            .par_chunks(chunk)
            .zip(bb.par_chunks(chunk))
            .map(|(x, y)| Bn254::multi_miller_loop(x.iter().copied(), y.iter().copied()).0)
            .reduce(|| Fq12::from(1u64), |x, y| x * y);
        Bn254::final_exponentiation(ark_ec::pairing::MillerLoopOutput(ml)).expect("nonzero")
    }
    fn gt_zero() -> Gt254 {
        Gt254::zero()
    }
    fn gt_add(a: &Gt254, b: &Gt254) -> Gt254 {
        *a + b
    }
    fn gt_neg(a: &Gt254) -> Gt254 {
        -*a
    }
    fn gt_mul(a: &Gt254, s: Fr) -> Gt254 {
        *a * s
    }
    fn gt_name(a: &Gt254) -> Fq6 {
        // -V is the conjugate of V over F_p6: the shared F_p6 part names the class.
        a.0.c0
    }
    /// `G_T` elements are unitary, so `V + (-V) = 2 c0(V)` and the names
    /// `N_j = c0(start step^j)` (multiplicative notation) satisfy the trace
    /// recurrence `N_{j+1} = N_j sigma - N_{j-1}` with `sigma = 2 c0(step)`.
    /// One step costs one multiplication in F_p6, not one in F_p12.
    fn name_walk(start: &Gt254, step: &Gt254, count: u64, f: &mut dyn FnMut(u64, &Fq6)) {
        if count == 0 {
            return;
        }
        let mut prev = start.0.c0;
        f(0, &prev);
        if count == 1 {
            return;
        }
        let mut cur = (*start + step).0.c0;
        f(1, &cur);
        let sigma = step.0.c0.double();
        for j in 2..count {
            let next = cur * sigma - prev;
            prev = cur;
            cur = next;
            f(j, &cur);
        }
    }
    fn fp_key<R: Rng>(rng: &mut R) -> [Fq; 6] {
        std::array::from_fn(|_| Fq::rand(rng))
    }
    fn fingerprint(n: &Fq6, key: &[Fq; 6]) -> u64 {
        let c = [n.c0.c0, n.c0.c1, n.c1.c0, n.c1.c1, n.c2.c0, n.c2.c1];
        let s: Fq = c.iter().zip(key).map(|(x, k)| *x * k).sum();
        s.into_bigint().0[0]
    }
    fn g1_write(p: &G1Affine, out: &mut Vec<u8>) {
        p.serialize_compressed(out).unwrap();
    }
    fn g2_write(p: &G2Affine, out: &mut Vec<u8>) {
        p.serialize_compressed(out).unwrap();
    }
    fn gt_write(p: &Gt254, out: &mut Vec<u8>) {
        p.serialize_compressed(out).unwrap();
    }
    fn g1_read(b: &[u8]) -> Option<G1Affine> {
        G1Affine::deserialize_with_mode(b, Compress::Yes, Validate::Yes).ok()
    }
    fn g2_read(b: &[u8]) -> Option<G2Affine> {
        G2Affine::deserialize_with_mode(b, Compress::Yes, Validate::Yes).ok()
    }
    fn g2_read_no_subgroup_check(b: &[u8]) -> Option<G2Affine> {
        G2Affine::deserialize_with_mode(b, Compress::Yes, Validate::No).ok().filter(|p| p.is_on_curve())
    }
    fn gt_read(b: &[u8]) -> Option<Gt254> {
        Gt254::deserialize_with_mode(b, Compress::Yes, Validate::Yes).ok()
    }
}

/// The bytes of a `G_T` element, for `H_key`.
pub fn gt_bytes<B: Backend>(x: &B::Gt) -> Vec<u8> {
    let mut v = Vec::with_capacity(B::GT_BYTES);
    B::gt_write(x, &mut v);
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::Field;
    use ark_std::test_rng;

    #[test]
    fn bn254_basics() {
        let mut rng = test_rng();
        let s: Vec<Fr> = (0..5).map(|_| Fr::rand(&mut rng)).collect();
        let g1 = Bn254Backend::g1_gen_muls(&s);
        let g2 = Bn254Backend::g2_gen_muls(&s);
        for i in 0..5 {
            assert_eq!(g1[i], (G1Projective::generator() * s[i]).into_affine());
            assert_eq!(g2[i], (G2Projective::generator() * s[i]).into_affine());
        }
        let ps = Bn254Backend::pairing_sum(&g1, &g2);
        let want: Fr = s.iter().map(|x| x.square()).sum();
        assert_eq!(ps, Bn254Backend::gt_gen_mul(want));
        let x = Bn254Backend::gt_gen_mul(Fr::rand(&mut rng));
        assert_eq!(Bn254Backend::gt_name(&x), Bn254Backend::gt_name(&-x));
        assert_ne!(Bn254Backend::gt_name(&x), Bn254Backend::gt_name(&(x + x)));
        let mut buf = Vec::new();
        Bn254Backend::gt_write(&x, &mut buf);
        assert_eq!(buf.len(), Bn254Backend::GT_BYTES);
        assert_eq!(Bn254Backend::gt_read(&buf).unwrap(), x);
        let mut b1 = Vec::new();
        Bn254Backend::g1_write(&g1[0], &mut b1);
        let mut b2 = Vec::new();
        Bn254Backend::g2_write(&g2[0], &mut b2);
        assert_eq!((b1.len(), b2.len()), (32, 64));
    }

    #[test]
    fn select_sum_works() {
        let mut rng = test_rng();
        let s: Vec<Fr> = (0..10000).map(|_| Fr::rand(&mut rng)).collect();
        let bits: Vec<bool> = (0..10000).map(|_| rng.gen()).collect();
        let g = Bn254Backend::g1_gen_muls(&s);
        let want: Fr = s.iter().zip(&bits).filter(|(_, b)| **b).map(|(x, _)| *x).sum();
        assert_eq!(Bn254Backend::g1_select_sum(&g, &bits), Bn254Backend::g1_gen_muls(&[want])[0]);
    }
}
