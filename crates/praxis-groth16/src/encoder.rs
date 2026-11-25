//! The Groth16 verifier for a fixed key and fixed public inputs as a BQS.

use crate::builder::{Atom, Builder, Circuit, Lin, QExpr};
use crate::consts::*;
use crate::gadgets::*;
use crate::native::{self, Line, Pt, Step};
use ark_bn254::{Bn254, Fq, Fq12, Fr, G1Affine, G2Affine};
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{Field, One, PrimeField, Zero};
use ark_groth16::{Proof, VerifyingKey};
use num_bigint::BigUint;
use praxis_bqs::{Constraint, Shape, System};

/// Constants fixed by the key and the public inputs.
#[derive(Clone, Debug)]
struct Fixed {
    /// `g0 = f(-alpha, beta) f(-L, gamma)`, Miller loops of the fixed pairs.
    g0: Fq12,
    /// Lines of the Miller loop of `-delta`.
    dlines: Vec<Line>,
    /// The 3-Sylow generator `g`; the witness picks `w in {1, g, g^2}`.
    g: Fq12,
}

/// Proof-dependent inputs of the builder.
struct Inputs {
    a: (Fq, Fq),
    b: Pt,
    c: (Fq, Fq),
    /// The residue witness `c` with `c^lambda = X g^j`.
    res: Fq12,
    j: usize,
}

/// `F_p` variable ids of the proof coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Layout {
    xa: u32,
    ya: u32,
    xb: [u32; 2],
    yb: [u32; 2],
    xc: u32,
    yc: u32,
}

fn var_id(l: &Lin) -> u32 {
    match l.terms[0].0 {
        Atom::Fp(v) => v,
        Atom::Bit(_) => unreachable!(),
    }
}

/// The verifier equation `e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta)`,
/// encoded as a BQS for one verifying key and one public input vector.
pub struct Groth16Bqs {
    pub circuit: Circuit,
    fixed: Fixed,
    layout: Layout,
}

/// Build all relations. The structure does not depend on the values in `inp`.
fn build(b: &mut Builder, fx: &Fixed, inp: &Inputs) -> Layout {
    let one = Fq::one();
    // Proof coordinates.
    let xa = b.fp(inp.a.0);
    let ya = b.fp(inp.a.1);
    let xc = b.fp(inp.c.0);
    let yc = b.fp(inp.c.1);
    let bv = G2Var { x: b.alloc(&fq2_to(&inp.b.x)), y: b.alloc(&fq2_to(&inp.b.y)) };
    let layout = Layout {
        xa: var_id(&xa),
        ya: var_id(&ya),
        xb: [var_id(&bv.x[0]), var_id(&bv.x[1])],
        yb: [var_id(&bv.y[0]), var_id(&bv.y[1])],
        xc: var_id(&xc),
        yc: var_id(&yc),
    };

    // A, C in E(F_p) = G1. B in E'(F_p2) and in G2.
    g1_on_curve(b, &xa, &ya);
    g1_on_curve(b, &xc, &yc);
    g2_on_curve(b, &bv);
    g2_subgroup_check(b, &bv);

    // Residue witness c and its inverse.
    let c = b.alloc(&fq12_to(&inp.res));
    let cinv = b.alloc(&fq12_to(&inp.res.inverse().unwrap_or_default()));
    b.enforce_mul(fp12(), &c, &cinv, &ext_const(&fq12_to(&Fq12::one())));

    // Miller loop of (A, B) and (C, -delta), times c^-(6x+2).
    // Invariant: h = f_e(A, B) f_e(C, -delta) c^-e after the prefix e of 6x+2.
    let mut h = cinv.clone();
    let mut t = bv.clone();
    for (st, dl) in native::steps().into_iter().zip(&fx.dlines) {
        let q = match st {
            Step::Dbl => None,
            Step::Add(d) => Some(if d > 0 { bv.clone() } else { bv.neg() }),
            Step::Frob1 => Some(psi(&bv)),
            Step::Frob2 => Some(psi(&psi(&bv)).neg()),
        };
        let (lam, nt) = match (&q, st) {
            (None, _) => {
                let (l, n) = g2_double(b, &t);
                (l, Some(n))
            }
            (Some(q), Step::Frob2) => (g2_chord(b, &t, q), None),
            (Some(q), _) => {
                let (l, n) = g2_add(b, &t, q);
                (l, Some(n))
            }
        };
        let (mu, nu) = line_coeffs(b, &lam, &t, &xa);
        if st == Step::Dbl {
            h = b.mul(fp12(), &h, &h);
        }
        h = b.mul(fp12(), &line_at_a(&ya, &nu, &mu), &h);
        h = b.mul(fp12(), &line_at_c(dl, &xc, &yc), &h);
        match st {
            Step::Add(1) => h = b.mul(fp12(), &cinv, &h),
            Step::Add(_) => h = b.mul(fp12(), &c, &h),
            _ => {}
        }
        if let Some(n) = nt {
            t = n;
        }
    }

    // Final check: h g0 w = c^(p - p^2 + p^3), with w = 1, g or g^2.
    let r1 = b.mul(fp12(), &apply_map(frobenius(1), &c), &apply_map(frobenius(3), &c));
    let b1 = b.bit(inp.j == 1);
    let b2 = b.bit(inp.j == 2);
    bits_exclusive(b, &b1, &b2);
    let g0 = fq12_to(&fx.g0);
    let d1 = fq12_to(&(fx.g0 * (fx.g - Fq12::one())));
    let d2 = fq12_to(&(fx.g0 * (fx.g.square() - Fq12::one())));
    let gw: Ext = (0..12).map(|k| Lin::constant(g0[k]).add(&b1.scale(d1[k])).add(&b2.scale(d2[k]))).collect();
    let f2 = apply_map(frobenius(2), &cinv);
    for k in 0..12 {
        let mut q = QExpr::default();
        q.add_alg(fp12(), &gw, &h, k, one);
        q.add_alg(fp12(), &r1, &f2, k, -one);
        b.enforce(q);
    }
    layout
}

/// Assert the group facts that the soundness argument uses (`DESIGN.md`).
fn assert_group_facts() {
    let (p, r) = (p_big(), r_big());
    assert!(p.bits() as usize <= NBITS, "p < 2^254");
    // #E(F_p) = r = p + 1 - t with t - 1 = 6x^2.
    assert_eq!(&p - &r, six_x_sq());
    // #E'(F_p2) = r (2p - r). It is odd (no point with y = 0), and r^2
    // does not divide it (so E'(F_p2)[r] = G2).
    let h2 = BigUint::from(2u32) * &p - &r;
    assert!(h2.bit(0) && r.bit(0));
    assert!(!(&h2 % &r).is_zero());
    // lambda = 6x + 2 + p - p^2 + p^3 is a multiple of r, and w is an r-th power.
    let rs = native::residue();
    assert!((&rs.lambda % &r).is_zero());
    assert!(native::pow(&rs.g, &rs.h).is_one());
}

/// The point `[k] Q` multiples reached by the Miller loop, as integers mod r.
/// Assert that no chord is vertical, so honest provers always succeed.
fn assert_miller_nondegenerate() {
    let r = r_big();
    let p = p_big() % &r;
    let neg = |x: &BigUint| (&r - x % &r) % &r;
    let mut k = BigUint::one();
    for st in native::steps() {
        let kq = match st {
            Step::Dbl => {
                k = (&k * 2u32) % &r;
                assert!(!k.is_zero());
                continue;
            }
            Step::Add(d) => {
                if d > 0 {
                    BigUint::one()
                } else {
                    &r - 1u32
                }
            }
            Step::Frob1 => p.clone(),
            Step::Frob2 => neg(&(&p * &p)),
        };
        assert!(k != kq && k != neg(&kq), "degenerate Miller chord");
        k = (&k + &kq) % &r;
    }
    // The NAF prefixes of 6x^2 in the subgroup check never meet +-1.
    let mut d = naf(&six_x_sq());
    d.reverse();
    let mut k = BigUint::one();
    for &di in &d[1..] {
        k = (&k * 2u32) % &r;
        if di != 0 {
            assert!(k != BigUint::one() && k != &r - 1u32);
            k = if di > 0 { (&k + 1u32) % &r } else { (&k + &r - 1u32) % &r };
        }
    }
}

impl Groth16Bqs {
    /// Encode the verifier for `vk` and `public_inputs`.
    pub fn new(vk: &VerifyingKey<Bn254>, public_inputs: &[Fr]) -> Self {
        assert_eq!(public_inputs.len() + 1, vk.gamma_abc_g1.len(), "wrong number of public inputs");
        for q in [vk.beta_g2, vk.gamma_g2, vk.delta_g2] {
            assert!(!q.is_zero() && q.is_on_curve() && q.is_in_correct_subgroup_assuming_on_curve());
        }
        assert!(!vk.alpha_g1.is_zero());
        assert_group_facts();
        assert_miller_nondegenerate();
        let mut l = vk.gamma_abc_g1[0].into_group();
        for (x, ic) in public_inputs.iter().zip(&vk.gamma_abc_g1[1..]) {
            l += ic.mul_bigint(x.into_bigint());
        }
        let l = l.into_affine();
        let mut g0 = native::miller(&(-vk.alpha_g1), &vk.beta_g2);
        if !l.is_zero() {
            g0 *= native::miller(&(-l), &vk.gamma_g2);
        }
        let dlines = native::lines(Pt::from_affine(&(-vk.delta_g2)));
        let fixed = Fixed { g0, dlines, g: native::residue().g };

        // Build the structure with placeholder values.
        let (g1, g2) = (G1Affine::generator(), G2Affine::generator());
        let inp = Inputs { a: g1.xy().unwrap(), b: Pt::from_affine(&g2), c: g1.xy().unwrap(), res: Fq12::one(), j: 0 };
        let mut b = Builder::new();
        let layout = build(&mut b, &fixed, &inp);
        let (circuit, _) = b.finish();
        Self { circuit, fixed, layout }
    }

    /// The witness for `proof`, or `None` if the verifier rejects it.
    /// It also returns `None` if `A`, `B` or `C` is the point at infinity.
    pub fn witness(&self, proof: &Proof<Bn254>) -> Option<Vec<bool>> {
        let (a, b, c) = (proof.a, proof.b, proof.c);
        if a.is_zero() || b.is_zero() || c.is_zero() {
            return None;
        }
        if !a.is_on_curve() || !c.is_on_curve() || !b.is_on_curve() || !b.is_in_correct_subgroup_assuming_on_curve() {
            return None;
        }
        let (cx, cy) = c.xy().unwrap();
        let x = native::miller(&a, &b) * native::miller_lines(&self.fixed.dlines, cx, cy) * self.fixed.g0;
        let (res, j) = native::residue_witness(&x)?;
        let (w, ok) = self.assignment(proof, res, j);
        ok.then_some(w)
    }

    /// The assignment for `proof` with a given residue witness `(res, j)`,
    /// and whether it satisfies every relation. For tests.
    #[doc(hidden)]
    pub fn assignment(&self, proof: &Proof<Bn254>, res: Fq12, j: usize) -> (Vec<bool>, bool) {
        let inp = Inputs { a: proof.a.xy().unwrap(), b: Pt::from_affine(&proof.b), c: proof.c.xy().unwrap(), res, j };
        let mut b = Builder::new();
        let layout = build(&mut b, &self.fixed, &inp);
        assert_eq!(layout, self.layout);
        let bad = b.bad.is_empty();
        let (circuit, wit) = b.finish();
        assert!(circuit.rels == self.circuit.rels && circuit.n_bits == self.circuit.n_bits, "structure changed");
        let (w, ok) = self.circuit.assign(&wit);
        (w, ok && bad)
    }

    /// Read the proof from a witness. Coordinates are reduced modulo `p`.
    pub fn decode(&self, w: &[bool]) -> Proof<Bn254> {
        let rd = |v: u32| fq_from_big(&self.circuit.read_fp(w, v));
        let ly = &self.layout;
        let a = G1Affine::new_unchecked(rd(ly.xa), rd(ly.ya));
        let c = G1Affine::new_unchecked(rd(ly.xc), rd(ly.yc));
        let bx = ark_bn254::Fq2::new(rd(ly.xb[0]), rd(ly.xb[1]));
        let by = ark_bn254::Fq2::new(rd(ly.yb[0]), rd(ly.yb[1]));
        Proof { a, b: G2Affine::new_unchecked(bx, by), c }
    }

    /// Exact count of nonzero coefficients over all constraints (slow).
    pub fn count_nonzeros(&self) -> u64 {
        self.circuit.count_nonzeros()
    }
}

impl System for Groth16Bqs {
    fn shape(&self) -> Shape {
        self.circuit.shape()
    }
    fn constraint(&self, t: usize) -> Constraint {
        self.circuit.constraint(t)
    }
}
