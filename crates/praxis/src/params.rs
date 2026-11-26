//! Parameters of Praxis (Sections 5.1, 5.2 and Table 4) and their checks.

use crate::error::{Error, Result};
use ark_bn254::Fr;
use ark_ff::{BigInteger, Field, One, PrimeField};
use praxis_bqs::Shape;

/// The values that a parameter set fixes. The shape of the system gives
/// the rest (see [`Params::new`]).
#[derive(Clone, Debug)]
pub struct Preset {
    /// Degree `d_R` of the ring `R_q = F_q[Y]/(Y^{d_R} + 1)`. A power of two.
    pub d_r: usize,
    /// Rows `k` of the MSIS matrix. The number of forms is `n = (k+1) d_R`.
    pub k: usize,
    /// Constant `c_0` of `P(T) = T^n - c_0`.
    pub c0: u64,
    /// Left legs `K_1`.
    pub k1: usize,
    /// Right legs of each kind `K_2`. `K_1 K_2 = n/2`.
    pub k2: usize,
    /// Range `g` of each secret integer.
    pub g: u64,
    /// Number `J` of chunks of the quotient powers.
    pub j: usize,
    /// Number `J'` of chunks of the remainder powers. It must divide `n_c`.
    pub j2: usize,
    /// Length of the seed of the MSIS matrix, in bytes.
    pub seed_bytes: usize,
}

impl Preset {
    /// Small parameters for tests. They give no security.
    pub fn toy() -> Self {
        Self { d_r: 4, k: 1, c0: 5, k1: 2, k2: 2, g: 1001, j: 2, j2: 1, seed_bytes: 32 }
    }

    /// The parameters of Table 4, at lambda = 100.
    pub fn lambda100() -> Self {
        Self { d_r: 64, k: 71, c0: 5, k1: 192, k2: 12, g: 1_736_375_024_658_487, j: 11, j2: 11, seed_bytes: 32 }
    }
}

/// All parameters of one instance of Praxis.
#[derive(Clone, Debug)]
pub struct Params {
    pub shape: Shape,
    /// Coset size `nu`: the least power of two above `F_max`.
    pub nu: usize,
    /// Number of evaluation points `D = N + 2 + nu n_c`.
    pub d: usize,
    /// `log2 |H|`, with `|H| = 2^ceil(log2 D)`.
    pub log_h: u32,
    pub j: usize,
    /// Chunk length `Delta = ceil(D / J)`.
    pub delta: usize,
    pub j2: usize,
    /// Chunk length `Delta' = nu n_c / J'`.
    pub delta2: usize,
    pub n: usize,
    pub c0: Fr,
    /// `omega = c0^{(q-1)/n}`, of order `n`.
    pub omega: Fr,
    pub d_r: usize,
    pub k: usize,
    /// Columns `ell = ceil(N / d_R)` of the MSIS matrix (column 0 not counted).
    pub ell: usize,
    pub k1: usize,
    pub k2: usize,
    pub g: u64,
    pub seed_bytes: usize,
}

/// `q - 1` as a big integer.
fn q_minus_one() -> <Fr as PrimeField>::BigInt {
    let mut m = Fr::MODULUS;
    m.sub_with_borrow(&<Fr as PrimeField>::BigInt::from(1u64));
    m
}

/// `(q - 1) / d` if `d` divides `q - 1`.
pub(crate) fn q_minus_one_div(d: u64) -> Option<<Fr as PrimeField>::BigInt> {
    let limbs = q_minus_one().0;
    let d = d as u128;
    // Long division by a small integer, limb by limb (64-bit limbs, little endian).
    let mut out = [0u64; 4];
    let mut rem: u128 = 0;
    for i in (0..4).rev() {
        let cur = (rem << 64) | limbs[i] as u128;
        out[i] = (cur / d) as u64;
        rem = cur % d;
    }
    (rem == 0).then_some(ark_ff::BigInt(out))
}

/// The distinct prime factors of `n`.
fn prime_factors(mut n: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut p = 2;
    while p * p <= n {
        if n % p == 0 {
            out.push(p);
            while n % p == 0 {
                n /= p;
            }
        }
        p += 1;
    }
    if n > 1 {
        out.push(n);
    }
    out
}

impl Params {
    /// Derive and check all parameters for systems of shape `shape`.
    pub fn new(shape: Shape, p: &Preset) -> Result<Self> {
        let bad = |m: String| Err(Error::BadParams(m));
        if shape.n_vars == 0 || shape.n_constraints == 0 || shape.max_products == 0 {
            return bad("shape needs N, n_c, F_max >= 1".into());
        }
        let nu = (shape.max_products + 1).next_power_of_two();
        let d = shape.n_vars + 2 + nu * shape.n_constraints;
        let log_h = d.next_power_of_two().trailing_zeros();
        if log_h > <Fr as ark_ff::FftField>::TWO_ADICITY {
            return bad(format!("|H| = 2^{log_h} exceeds the 2-adicity of F_q"));
        }
        if !p.d_r.is_power_of_two() || 2 * p.d_r > (1 << <Fr as ark_ff::FftField>::TWO_ADICITY) {
            return bad("d_R must be a power of two with 2 d_R | q - 1".into());
        }
        let n = (p.k + 1) * p.d_r;
        if n % 2 != 0 {
            return bad("n must be even".into());
        }
        let Some(e) = q_minus_one_div(n as u64) else {
            return bad(format!("n = {n} does not divide q - 1"));
        };
        let c0 = Fr::from(p.c0);
        // T^n - c0 is irreducible over F_q (n | q - 1, q = 1 mod 4) exactly when
        // c0 is not a p-th power for every prime p dividing n.
        for pf in prime_factors(n as u64) {
            let e_p = q_minus_one_div(pf).unwrap();
            if c0.pow(e_p) == Fr::one() {
                return bad(format!("T^n - {} is reducible: c0 is a {pf}-th power", p.c0));
            }
        }
        let omega = c0.pow(e);
        if p.k1 * p.k2 * 2 != n {
            return bad(format!("K1 K2 = {} must equal n/2 = {}", p.k1 * p.k2, n / 2));
        }
        if p.g < 1 || p.g % 2 == 0 {
            // Lean's Params.Valid needs an odd g (SPEC_ALIGNMENT.md, item 13).
            return bad("g must be odd and >= 1".into());
        }
        if praxis_vcore::cap::search_cap(p.g, shape.n_vars as u64, 0).is_none() {
            return bad("100 g^2 (N + 4) must fit in 128 bits".into());
        }
        // 2B + 1 < q with B = (N+1)(g+1). Both sides fit in 256 bits; q > 2^253.
        let b = (shape.n_vars as u128 + 1) * (p.g as u128 + 1);
        if b.leading_zeros() < 2 {
            return bad("2B + 1 >= q".into());
        }
        if n > d {
            return bad(format!("(P1) needs n = {n} <= D = {d}"));
        }
        if p.j == 0 || p.j2 == 0 {
            return bad("J, J' must be >= 1".into());
        }
        let delta = d.div_ceil(p.j);
        if p.j * delta > d + n {
            return bad("(P1) needs J Delta <= D + n".into());
        }
        if shape.n_constraints % p.j2 != 0 {
            return bad(format!("J' = {} must divide n_c = {}", p.j2, shape.n_constraints));
        }
        let delta2 = nu * shape.n_constraints / p.j2;
        let ell = shape.n_vars.div_ceil(p.d_r);
        Ok(Self {
            shape,
            nu,
            d,
            log_h,
            j: p.j,
            delta,
            j2: p.j2,
            delta2,
            n,
            c0,
            omega,
            d_r: p.d_r,
            k: p.k,
            ell,
            k1: p.k1,
            k2: p.k2,
            g: p.g,
            seed_bytes: p.seed_bytes,
        })
    }

    pub fn n_vars(&self) -> usize {
        self.shape.n_vars
    }
    pub fn n_constraints(&self) -> usize {
        self.shape.n_constraints
    }
    /// Search bound `B = (N + 1)(g + 1)`.
    pub fn search_bound(&self) -> u128 {
        (self.shape.n_vars as u128 + 1) * (self.g as u128 + 1)
    }
    /// Number of right legs, `3 K_2`.
    pub fn n_legs(&self) -> usize {
        3 * self.k2
    }
    /// Number of cells (copies), `3n/2 = K_1 * 3 K_2`.
    pub fn n_cells(&self) -> usize {
        self.k1 * self.n_legs()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lambda100_matches_table4() {
        let shape = Shape { n_vars: 391_693, n_constraints: 1_694, max_products: 2_047 };
        let p = Params::new(shape, &Preset::lambda100()).unwrap();
        assert_eq!(p.nu, 2048);
        assert_eq!(p.d, 3_861_007);
        assert_eq!(p.log_h, 22);
        assert_eq!(p.delta, 351_001);
        assert_eq!(p.delta2, 315_392);
        assert_eq!(p.n, 4_608);
        assert_eq!(p.ell, 6_121);
        assert_eq!(p.n_cells(), 6_912);
        assert_eq!(p.omega.pow([p.n as u64]), Fr::one());
        assert_eq!(p.omega.pow([(p.n / 2) as u64]), -Fr::one());
    }

    #[test]
    fn toy_is_valid() {
        let shape = Shape { n_vars: 10, n_constraints: 4, max_products: 2 };
        let p = Params::new(shape, &Preset::toy()).unwrap();
        assert_eq!(p.n, 8);
        assert_eq!(p.omega.pow([8u64]), Fr::one());
        assert_ne!(p.omega.pow([4u64]), Fr::one());
    }

    #[test]
    fn rejects_reducible() {
        let shape = Shape { n_vars: 10, n_constraints: 4, max_products: 2 };
        let mut pr = Preset::toy();
        pr.c0 = 4; // a square
        assert!(Params::new(shape, &pr).is_err());
    }
}
