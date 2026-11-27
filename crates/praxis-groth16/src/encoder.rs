//! The Groth16 verifier for a fixed key and fixed public inputs as a BQS.

use crate::builder::{Atom, Builder, Circuit, Lin};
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
    /// The class of `g0 = f(-alpha, beta) f(-L, gamma)`, or `None` if
    /// `g0` lies in `F_p6` (then its class is trivial).
    omega: Option<[Fq; 6]>,
    /// Lines of the Miller loop of `-delta`.
    dlines: Vec<Line>,
}

/// Proof-dependent inputs of the builder.
struct Inputs {
    a: (Fq, Fq),
    b: Pt,
    c: (Fq, Fq),
    /// The class `gamma` of the residue witness `c ~ gamma + w`.
    gamma: [Fq; 6],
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

    // A, C in E(F_p) = G1. B in E'(F_p2); the Miller loop end checks B in G2.
    g1_on_curve(b, &xa, &ya);
    g1_on_curve(b, &xc, &yc);
    g2_on_curve(b, &bv);
    // Line scalings: a = x_A / y_A, a_C = x_C / y_C, c' = 1 / y_C.
    let one = Lin::constant(crate::builder::vq(Fq::one()));
    let a = fp_div(b, &xa, &ya);
    let ac = fp_div(b, &xc, &yc);
    let cc = fp_div(b, &one, &yc);

    // Class of the residue witness c, and of c^-1 (it is -gamma).
    let gamma = b.alloc(&inp.gamma);
    let ngamma = ext_neg(&gamma);

    // Miller loop of (A, B) and (C, -delta), times c^-(6x+2), as classes.
    // Invariant: tau + w ~ f_e(A, B) f_e(C, -delta) c^-e after the prefix e.
    let mut tau = ngamma.clone();
    let mut t = bv.clone();
    for (st, dl) in native::steps().into_iter().zip(&fx.dlines) {
        let (lam, nt) = match st {
            Step::Dbl => g2_double(b, &t),
            Step::Add(d) => g2_add(b, &t, &if d > 0 { bv.clone() } else { bv.neg() }),
            Step::Frob1 => g2_add(b, &t, &psi(&bv)),
            Step::Frob2 => g2_add(b, &t, &psi(&psi(&bv)).neg()),
        };
        let (mu, nu) = line_coeffs_scaled(b, &lam, &t, &ya, &a);
        let sigma = cls_line_pair(b, &beta_a(&mu, &nu), &beta_c(dl, &ac, &cc));
        if st == Step::Dbl {
            tau = cls_sq(b, &tau);
        }
        tau = cls_mul(b, &tau, &sigma);
        match st {
            Step::Add(1) => tau = cls_mul(b, &tau, &ngamma),
            Step::Add(_) => tau = cls_mul(b, &tau, &gamma),
            _ => {}
        }
        t = nt;
    }
    // Subgroup check: [6x+2] B + psi(B) - psi^2(B) = -psi^3(B).
    let p3 = psi(&psi(&psi(&bv))).neg();
    b.enforce_eq(&t.x, &p3.x);
    b.enforce_eq(&t.y, &p3.y);

    // Final check: (tau + w) g0 ~ Frob_1(c) Frob_3(c) Frob_2(c^-1).
    let f1 = apply_map(frobenius_class(1), &gamma);
    let f3 = apply_map(frobenius_class(3), &gamma);
    let f2 = apply_map(frobenius_class(2), &ngamma);
    let r1 = cls_mul(b, &f1, &f3);
    let r2 = cls_mul(b, &r1, &f2);
    match &fx.omega {
        Some(om) => cls_enforce_mul(b, &tau, &ext_const(om), &r2),
        None => b.enforce_eq(&tau, &r2),
    }
    layout
}

/// Assert the group facts that the soundness argument uses (`DESIGN.md`).
fn assert_group_facts() {
    let (p, r) = (p_big(), r_big());
    assert!(p.bits() as usize <= NBITS, "p < 2^254");
    // #E(F_p) = r = p + 1 - t with t - 1 = 6x^2.
    let t = six_x_sq() + 1u32;
    assert_eq!(&p + 1u32 - &t, r);
    // #E'(F_p2) = r (2p - r) is odd, so no point has y = 0.
    let n2 = &r * (BigUint::from(2u32) * &p - &r);
    assert!(n2.bit(0));
    // The end of the Miller loop checks (a + b psi) B = O with
    // a + b psi = [6x + 2] + psi - psi^2 + psi^3 reduced by psi^2 = t psi - p.
    // Then [N] B = O with N = a^2 + a b t + b^2 p, and gcd(N, n2) = r.
    let x = bn_x();
    let (pi, ti) = (num_bigint::BigInt::from(p.clone()), num_bigint::BigInt::from(t.clone()));
    let a = num_bigint::BigInt::from(&x * 6u32 + 2u32) + &pi - &ti * &pi;
    let bb = num_bigint::BigInt::from(1) - &ti + &ti * &ti - &pi;
    let nn = &a * &a + &a * &bb * &ti + &bb * &bb * &pi;
    let nn = nn.to_biguint().expect("N > 0");
    assert_eq!(num_integer_gcd(&nn, &n2), r, "gcd(N, #E'(F_p2)) = r");
    // lambda = 6x + 2 + p - p^2 + p^3 is a multiple of r.
    assert!((&native::residue().lambda % &r).is_zero());
    let _ = native::class_residue();
}

fn num_integer_gcd(a: &BigUint, b: &BigUint) -> BigUint {
    let (mut a, mut b) = (a.clone(), b.clone());
    while !b.is_zero() {
        let t = &a % &b;
        a = b;
        b = t;
    }
    a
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
        let omega = (!g0.c1.is_zero()).then(|| fq6_to(&(g0.c0 * g0.c1.inverse().unwrap())));
        let fixed = Fixed { g0, omega, dlines };

        // Build the structure with placeholder values.
        let (g1, g2) = (G1Affine::generator(), G2Affine::generator());
        let inp = Inputs { a: g1.xy().unwrap(), b: Pt::from_affine(&g2), c: g1.xy().unwrap(), gamma: [Fq::one(); 6] };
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
        let res = native::residue_class(&x)?;
        let (w, ok) = self.assignment(proof, res, 0);
        ok.then_some(w)
    }

    /// The assignment for `proof` with a given residue witness `res`, and
    /// whether it satisfies every relation. For tests. `_j` is unused (the
    /// class encoding needs no selector); it stays for API stability.
    #[doc(hidden)]
    pub fn assignment(&self, proof: &Proof<Bn254>, res: Fq12, _j: usize) -> (Vec<bool>, bool) {
        let gamma = fq6_to(&(res.c0 * res.c1.inverse().unwrap_or_default()));
        let inp = Inputs { a: proof.a.xy().unwrap(), b: Pt::from_affine(&proof.b), c: proof.c.xy().unwrap(), gamma };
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
