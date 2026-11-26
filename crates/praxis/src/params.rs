//! Parameters of Praxis (Sections 5.1, 5.2 and Table 4) and their checks.

use crate::error::{Error, Result};
use crate::vbridge::from_v;
use ark_bn254::Fr;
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
    /// `praxis_vcore::params_exec::lemma_derive_toy` proves that they are valid.
    pub fn toy() -> Self {
        Self::of(praxis_vcore::params_exec::toy())
    }

    /// The parameters of Table 4, at lambda = 100.
    /// `praxis_vcore::params_exec::lemma_derive_table4` proves the Table 4 values.
    pub fn lambda100() -> Self {
        Self::of(praxis_vcore::params_exec::lambda100())
    }

    fn of(v: praxis_vcore::params_exec::PresetV) -> Self {
        Self {
            d_r: v.d_r as usize,
            k: v.k as usize,
            c0: v.c0,
            k1: v.k1 as usize,
            k2: v.k2 as usize,
            g: v.g,
            j: v.j as usize,
            j2: v.j2 as usize,
            seed_bytes: 32,
        }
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

impl Params {
    /// Derive and check all parameters for systems of shape `shape`.
    ///
    /// `praxis_vcore::params_exec::derive` (verified) does all the work.
    /// `usize` and `u64` have the same size on the 64-bit targets we build for.
    pub fn new(shape: Shape, p: &Preset) -> Result<Self> {
        use praxis_vcore::params_exec::{derive, ParamError as E, PresetV, ShapeV};
        let s = ShapeV {
            n_vars: shape.n_vars as u64,
            n_c: shape.n_constraints as u64,
            f_max: shape.max_products as u64,
        };
        let pv = PresetV {
            d_r: p.d_r as u64,
            k: p.k as u64,
            c0: p.c0,
            k1: p.k1 as u64,
            k2: p.k2 as u64,
            g: p.g,
            j: p.j as u64,
            j2: p.j2 as u64,
        };
        let r = derive(s, pv).map_err(|e| {
            Error::BadParams(match e {
                E::EmptyShape => "shape needs N, n_c, F_max >= 1".into(),
                E::ShapeTooLarge => "|H| exceeds the 2-adicity of F_q".into(),
                E::TwoAdicity { log_h } => format!("|H| = 2^{log_h} exceeds the 2-adicity of F_q"),
                E::BadDr => "d_R must be a power of two with 2 d_R | q - 1".into(),
                E::NAboveD { n_wide, d } => format!("(P1) needs n = {n_wide} <= D = {d}"),
                E::NOdd { .. } => "n must be even".into(),
                E::NNotDivQ { n } => format!("n = {n} does not divide q - 1"),
                E::C0Zero => "c0 must be nonzero".into(),
                E::Reducible { pf } => format!("T^n - {} is reducible: c0 is a {pf}-th power", p.c0),
                E::Legs { k1, k2, n } => {
                    format!("K1 K2 = {} must equal n/2 = {}", k1 as u128 * k2 as u128, n / 2)
                }
                E::BadG => "g must be odd and >= 1".into(),
                E::CapFit => "100 g^2 (N + 4) must fit in 128 bits".into(),
                E::BTooLarge => "2B + 1 >= q".into(),
                E::JZero => "J, J' must be >= 1".into(),
                E::JDelta => "(P1) needs J Delta <= D + n".into(),
                E::BadJ2 { j2, n_c } => format!("J' = {j2} must divide n_c = {n_c}"),
            })
        })?;
        Ok(Self {
            shape,
            nu: r.nu as usize,
            d: r.d as usize,
            log_h: r.log_h,
            j: r.j as usize,
            delta: r.delta as usize,
            j2: r.j2 as usize,
            delta2: r.delta2 as usize,
            n: r.n as usize,
            c0: from_v(&r.c0),
            omega: from_v(&r.omega),
            d_r: r.d_r as usize,
            k: r.k as usize,
            ell: r.ell as usize,
            k1: r.k1 as usize,
            k2: r.k2 as usize,
            g: r.g,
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
