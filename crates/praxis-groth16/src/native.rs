//! Native (out-of-circuit) pairing arithmetic.
//!
//! The encoder uses the same formulas in the BQS. This module gives the
//! fixed line constants, the constant `g0`, and the residue witness `c`.

use crate::consts::*;
use ark_bn254::{Fq, Fq12, Fq2, Fq6, Fr, G1Affine, G2Affine};
use ark_ec::AffineRepr;
use ark_ff::{AdditiveGroup, Field, One, PrimeField, Zero};
use num_bigint::BigUint;
use std::sync::OnceLock;

/// An affine point of the twist `E'(F_p2)`. It is never the point at infinity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pt {
    pub x: Fq2,
    pub y: Fq2,
}

impl Pt {
    pub fn from_affine(q: &G2Affine) -> Self {
        let (x, y) = q.xy().expect("finite point");
        Pt { x, y }
    }
    pub fn to_affine(self) -> G2Affine {
        G2Affine::new_unchecked(self.x, self.y)
    }
    pub fn neg(self) -> Self {
        Pt { x: self.x, y: -self.y }
    }
}

/// `2T` and the slope of the tangent at `T`.
pub fn dbl(t: Pt) -> (Fq2, Pt) {
    let l = (t.x.square() * Fq2::from(3u64)) * (t.y.double()).inverse().unwrap_or_default();
    let x = l.square() - t.x.double();
    let y = l * (t.x - x) - t.y;
    (l, Pt { x, y })
}

/// `T + Q` and the slope of the chord through `T` and `Q`.
pub fn add(t: Pt, q: Pt) -> (Fq2, Pt) {
    let l = (t.y - q.y) * (t.x - q.x).inverse().unwrap_or_default();
    let x = l.square() - t.x - q.x;
    let y = l * (t.x - x) - t.y;
    (l, Pt { x, y })
}

/// The endomorphism `psi = twist^-1 . Frobenius . twist` of `E'`.
pub fn psi(t: Pt) -> Pt {
    let (cx, cy) = psi_consts();
    let mut x = t.x;
    let mut y = t.y;
    x.frobenius_map_in_place(1);
    y.frobenius_map_in_place(1);
    Pt { x: x * cx, y: y * cy }
}

/// A line `y - y_T - lambda (x - x_T)` of `E'`, mapped to `E` and
/// evaluated at `P = (x_P, y_P)`: `y_P - lambda x_P w + mu v w` with
/// `mu = lambda x_T - y_T`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Line {
    pub lambda: Fq2,
    pub mu: Fq2,
}

pub fn line_val(l: &Line, px: Fq, py: Fq) -> Fq12 {
    Fq12::new(
        Fq6::new(Fq2::new(py, Fq::zero()), Fq2::zero(), Fq2::zero()),
        Fq6::new(-(l.lambda * Fq2::new(px, Fq::zero())), l.mu, Fq2::zero()),
    )
}

/// Big-endian NAF of `6x + 2`. The first digit is 1.
pub fn ate_naf() -> Vec<i8> {
    let n = bn_x() * 6u32 + 2u32;
    let mut d = naf(&n);
    d.reverse();
    d
}

/// The kind of each Miller-loop step, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Dbl,
    /// Add `d Q` with `d = +-1`.
    Add(i8),
    /// Add `psi(Q)`.
    Frob1,
    /// Add `-psi^2(Q)`.
    Frob2,
}

pub fn steps() -> Vec<Step> {
    let mut s = Vec::new();
    for &d in &ate_naf()[1..] {
        s.push(Step::Dbl);
        if d != 0 {
            s.push(Step::Add(d));
        }
    }
    s.push(Step::Frob1);
    s.push(Step::Frob2);
    s
}

/// The lines of the optimal ate Miller loop of `Q`, in step order.
pub fn lines(q: Pt) -> Vec<Line> {
    let mut t = q;
    let mut out = Vec::new();
    for st in steps() {
        let (l, nt) = match st {
            Step::Dbl => dbl(t),
            Step::Add(d) => add(t, if d > 0 { q } else { q.neg() }),
            Step::Frob1 => add(t, psi(q)),
            Step::Frob2 => add(t, psi(psi(q)).neg()),
        };
        out.push(Line { lambda: l, mu: l * t.x - t.y });
        t = nt;
    }
    out
}

/// The Miller function of the given lines at `P`.
pub fn miller_lines(ls: &[Line], px: Fq, py: Fq) -> Fq12 {
    let mut f = Fq12::one();
    for (st, l) in steps().iter().zip(ls) {
        if *st == Step::Dbl {
            f.square_in_place();
        }
        f *= line_val(l, px, py);
    }
    f
}

/// The optimal ate Miller loop `f(P, Q)` with affine lines.
/// `final_exponentiation(f)` is the arkworks pairing (see the tests).
pub fn miller(p: &G1Affine, q: &G2Affine) -> Fq12 {
    let (px, py) = p.xy().expect("finite point");
    miller_lines(&lines(Pt::from_affine(q)), px, py)
}

/// Constants of the residue-witness method of Novakovic and Eagen.
pub struct Residue {
    /// `n = p^12 - 1`.
    pub n: BigUint,
    /// `h = n / r`.
    pub h: BigUint,
    /// `lambda = 6x + 2 + p - p^2 + p^3`, a multiple of `r`.
    pub lambda: BigUint,
    e_r: BigUint,
    e_m: BigUint,
    n3: BigUint,
    /// `n = 3^s t` with `3` not dividing `t`.
    pub s: u32,
    exp_t: BigUint,
    exp_3: BigUint,
    inv3_t: BigUint,
    /// A generator of the 3-Sylow subgroup of `F_p12^*`, of order `3^s`.
    pub g: Fq12,
    g_pows: Vec<Fq12>,
}

pub fn pow(x: &Fq12, e: &BigUint) -> Fq12 {
    x.pow(e.to_u64_digits())
}

pub fn residue() -> &'static Residue {
    static R: OnceLock<Residue> = OnceLock::new();
    R.get_or_init(|| {
        let p = p_big();
        let r: BigUint = Fr::MODULUS.into();
        let n = p.pow(12) - 1u32;
        assert!((&n % &r).is_zero());
        let h = &n / &r;
        assert!(!(&h % &r).is_zero(), "r^2 must not divide p^12 - 1");
        let lambda = bn_x() * 6u32 + 2u32 + &p + p.pow(3) - p.pow(2);
        assert!((&lambda % &r).is_zero(), "lambda must be a multiple of r");
        let m = &lambda / &r;
        assert!((&m % 3u32).is_zero());
        let m1 = &m / 3u32;
        let e_r = r.modinv(&h).expect("gcd(r, h) = 1");
        let e_m = m1.modinv(&h).expect("gcd(m/3, h) = 1");
        let mut s = 0u32;
        let mut t = n.clone();
        while (&t % 3u32).is_zero() {
            t /= 3u32;
            s += 1;
        }
        let three_s = BigUint::from(3u32).pow(s);
        let beta = t.modinv(&three_s).unwrap();
        let exp_3 = (&beta * &t) % &n;
        let exp_t = (&n + 1u32 - &exp_3) % &n;
        let inv3_t = BigUint::from(3u32).modinv(&t).unwrap();
        let mut g = Fq12::one();
        for z in 2u64.. {
            let mut zc = [Fq::zero(); 12];
            zc[0] = Fq::from(z);
            zc[1] = Fq::from(1u64);
            zc[6] = Fq::from(1u64);
            g = pow(&fq12_from(&zc), &t);
            if !pow(&g, &BigUint::from(3u32).pow(s - 1)).is_one() {
                break;
            }
        }
        let mut g_pows = vec![Fq12::one()];
        for _ in 1..3u64.pow(s) {
            g_pows.push(*g_pows.last().unwrap() * g);
        }
        // g is an r-th residue: its order divides 3^s, which divides h.
        assert!(pow(&g, &h).is_one());
        let n3 = &n / 3u32;
        Residue { n, h, lambda, e_r, e_m, n3, s, exp_t, exp_3, inv3_t, g, g_pows }
    })
}

fn cube_root(y: &Fq12) -> Option<Fq12> {
    let rs = residue();
    let u = pow(y, &rs.exp_t);
    let v = pow(y, &rs.exp_3);
    let ru = pow(&u, &rs.inv3_t);
    let i = rs.g_pows.iter().position(|x| x == &v)?;
    if i % 3 != 0 {
        return None;
    }
    let c = ru * rs.g_pows[i / 3];
    (c.square() * c == *y).then_some(c)
}

/// Find `c` and `j in {0, 1, 2}` with `c^lambda = x g^j`. This exists
/// exactly when `x` is an `r`-th power, that is, when the final
/// exponentiation of `x` is 1.
pub fn residue_witness(x: &Fq12) -> Option<(Fq12, usize)> {
    let rs = residue();
    if x.is_zero() || !pow(x, &rs.h).is_one() {
        return None;
    }
    let j = (0..3).find(|&j| pow(&(*x * rs.g_pows[j]), &rs.n3).is_one())?;
    let f = *x * rs.g_pows[j];
    let c1 = pow(&f, &rs.e_r);
    let c2 = pow(&c1, &rs.e_m);
    let c = cube_root(&c2)?;
    (pow(&c, &rs.lambda) == f).then_some((c, j))
}

/// Constants of the residue witness in the quotient `F_p12^* / F_p6^*`.
pub struct ClassResidue {
    /// `h_Q = (p^6 + 1) / r`.
    pub h_q: BigUint,
    /// `e = lambda^-1 mod h_Q`.
    pub e: BigUint,
}

pub fn class_residue() -> &'static ClassResidue {
    static R: OnceLock<ClassResidue> = OnceLock::new();
    R.get_or_init(|| {
        let p = p_big();
        let r: BigUint = Fr::MODULUS.into();
        let nq = p.pow(6) + 1u32;
        assert!((&nq % &r).is_zero());
        let h_q = &nq / &r;
        let e = residue().lambda.modinv(&h_q).expect("gcd(lambda, h_Q) = 1");
        ClassResidue { h_q, e }
    })
}

/// Find `c` with `c^lambda = X s` for some `s` in `F_p6^*`. It exists
/// exactly when the final exponentiation of `X` is 1. The quotient group
/// has order `p^6 + 1 = r h_Q` and `gcd(lambda, h_Q) = 1`, so
/// `c = X^(lambda^-1 mod h_Q)` works.
pub fn residue_class(x: &Fq12) -> Option<Fq12> {
    if x.is_zero() || !pow(x, &residue().h).is_one() {
        return None;
    }
    let c = pow(x, &class_residue().e);
    let d = pow(&c, &residue().lambda) * x.inverse()?;
    d.c1.is_zero().then_some(c)
}
