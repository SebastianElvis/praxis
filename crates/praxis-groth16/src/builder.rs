//! A builder for `F_p` relations and their encoding as BQS constraints.
//!
//! An `F_p` relation is `R(X) = sum g X_a X_b + sum g X_a + g_0 = 0 (mod p)`.
//! Each unknown `X_a` is an `F_p` variable (254 bits) or one bit.
//! The builder turns each relation into two `F_q` constraints:
//!
//! 1. The integer `S` replaces each constant `g 2^e` by its representative
//!    in `[0, p)`. Then `S = R (mod p)` and `0 <= S <= S_max`. The prover
//!    gives `k = S / p` in `K` bits. The first constraint reads
//!    `E = S - k p = 0 (mod q)`.
//! 2. The second constraint reads `E = 0 (mod m)` with `m = 2^mu`. It
//!    replaces each constant by its residue modulo `m` and adds `j m` with
//!    `j` in `J` bits. All its terms are small, so it is an exact integer
//!    equation.
//!
//! The builder asserts `|E| < q m / 2`. Then both constraints give `E = 0`,
//! so `R = 0 (mod p)`. See `DESIGN.md`.

use crate::consts::*;
use ark_bn254::{Fq, Fr};
use ark_ff::{AdditiveGroup, BigInt, BigInteger, PrimeField, Zero};
use num_bigint::BigUint;
use praxis_bqs::{Constraint, LinComb, Product, Shape, System};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::sync::OnceLock;

/// An unknown of a relation: an `F_p` variable (by id) or one bit (by BQS index).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Atom {
    Fp(u32),
    Bit(u32),
}

/// An affine form `sum g_a X_a + c` over `F_p`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Lin {
    pub terms: Vec<(Atom, Fq)>,
    pub c: Fq,
}

impl Lin {
    pub fn zero() -> Self {
        Self::default()
    }
    pub fn constant(c: Fq) -> Self {
        Self { terms: Vec::new(), c }
    }
    pub fn atom(a: Atom) -> Self {
        Self { terms: vec![(a, Fq::from(1u64))], c: Fq::zero() }
    }
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty() && self.c.is_zero()
    }
    pub fn add(&self, o: &Lin) -> Lin {
        let mut terms = self.terms.clone();
        terms.extend_from_slice(&o.terms);
        Lin { terms, c: self.c + o.c }
    }
    pub fn scale(&self, s: Fq) -> Lin {
        if s.is_zero() {
            return Lin::zero();
        }
        Lin { terms: self.terms.iter().map(|&(a, g)| (a, g * s)).collect(), c: self.c * s }
    }
    pub fn neg(&self) -> Lin {
        self.scale(-Fq::from(1u64))
    }
    pub fn sub(&self, o: &Lin) -> Lin {
        self.add(&o.neg())
    }
}

/// A quadratic form over `F_p`. Key `(a, b)` of `quad` is the product
/// `X_a X_b`; `a` is the left factor (see [`Rel`]).
#[derive(Clone, Debug, Default)]
pub struct QExpr {
    pub quad: BTreeMap<(Atom, Atom), Fq>,
    pub lin: BTreeMap<Atom, Fq>,
    pub c: Fq,
}

impl QExpr {
    /// Add `g x y`. The atoms of `x` become left factors.
    pub fn add_prod(&mut self, x: &Lin, y: &Lin, g: Fq) {
        if g.is_zero() {
            return;
        }
        for &(a, ga) in &x.terms {
            for &(b, gb) in &y.terms {
                *self.quad.entry((a, b)).or_insert(Fq::zero()) += g * ga * gb;
            }
            if !y.c.is_zero() {
                *self.lin.entry(a).or_insert(Fq::zero()) += g * ga * y.c;
            }
        }
        if !x.c.is_zero() {
            for &(b, gb) in &y.terms {
                *self.lin.entry(b).or_insert(Fq::zero()) += g * x.c * gb;
            }
            self.c += g * x.c * y.c;
        }
    }
    /// Add `g x`.
    pub fn add_lin(&mut self, x: &Lin, g: Fq) {
        for &(a, ga) in &x.terms {
            *self.lin.entry(a).or_insert(Fq::zero()) += g * ga;
        }
        self.c += g * x.c;
    }
    /// Add `g (x y)_k` in the algebra `alg`.
    pub fn add_alg(&mut self, alg: &Algebra, x: &[Lin], y: &[Lin], k: usize, g: Fq) {
        for &(i, j, m) in &alg.by_k[k] {
            if !x[i].is_zero() && !y[j].is_zero() {
                self.add_prod(&x[i], &y[j], g * m);
            }
        }
    }
}

/// One `F_p` relation in normal form, with its carry bits.
///
/// It reads `sum_(L, rs) X_L * (sum_(R, g) g X_R) + sum g X_a + c = 0 (mod p)`.
/// The left factor `X_L` is split into limbs of [`LIMB`] bits. Each limb
/// times the right linear form is one BQS product.
#[derive(Clone, Debug, PartialEq)]
pub struct Rel {
    pub prods: Vec<(Atom, Vec<(Atom, Fq)>)>,
    pub lin: Vec<(Atom, Fq)>,
    pub c: Fq,
    /// Bits of `k`: indices `k_start .. k_start + k_len`.
    pub k_start: u32,
    pub k_len: u32,
    /// `m = 2^mu`.
    pub mu: u32,
    /// Bits of `j`: indices `j_start .. j_start + j_len`.
    pub j_start: u32,
    pub j_len: u32,
}

struct Tables {
    p: BigInt<4>,
    p_mod_q: Fr,
    pow2_fq: Vec<Fq>,
    pow2_fr: Vec<Fr>,
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let mut p_mod_q = Fq::MODULUS;
        p_mod_q.sub_with_borrow(&Fr::MODULUS);
        let two_q = Fq::from(2u64);
        let two_r = Fr::from(2u64);
        let mut pow2_fq = vec![Fq::from(1u64)];
        let mut pow2_fr = vec![Fr::from(1u64)];
        for _ in 1..512 {
            pow2_fq.push(*pow2_fq.last().unwrap() * two_q);
            pow2_fr.push(*pow2_fr.last().unwrap() * two_r);
        }
        Tables { p: Fq::MODULUS, p_mod_q: Fr::from_bigint(p_mod_q).unwrap(), pow2_fq, pow2_fr }
    })
}

fn bits_of(x: &BigUint) -> u32 {
    x.bits() as u32
}

/// `(-(2^t p)) mod 2^mu`, the coefficient of carry bit `k_t` modulo `m`.
fn kappa(t: u32, mu: u32) -> u64 {
    let mask = (1u128 << mu) - 1;
    let p0 = tables().p.0[0] as u128;
    let v = (p0 << t) & mask;
    (((1u128 << mu) - v) & mask) as u64
}

/// The integer value of a set of carry bits.
fn read_bits(w: &[bool], start: u32, len: u32) -> BigUint {
    let mut v = BigUint::zero();
    for t in (0..len).rev() {
        v <<= 1;
        if w[(start + t) as usize] {
            v += 1u32;
        }
    }
    v
}

/// Add a little-endian integer `v` into `acc`.
fn add_into(acc: &mut [u64], v: &[u64]) {
    let mut carry = 0u128;
    for i in 0..acc.len() {
        let x = if i < v.len() { v[i] } else { 0 };
        if i >= v.len() && carry == 0 {
            return;
        }
        let s = acc[i] as u128 + x as u128 + carry;
        acc[i] = s as u64;
        carry = s >> 64;
    }
    assert_eq!(carry, 0, "accumulator overflow");
}

/// The BQS: all relations, raw constraints, and the bit layout.
#[derive(Clone, Debug)]
pub struct Circuit {
    /// Number of unknown bits `N`. Bit indices are `1..=N`; index 0 is `w_0 = 1`.
    pub n_bits: u32,
    /// First bit index of each `F_p` variable.
    pub fp_start: Vec<u32>,
    pub rels: Vec<Rel>,
    /// Constraints that are not `F_p` relations (for example `b_1 b_2 = 0`).
    pub raw: Vec<Constraint>,
    pub max_products: usize,
}

/// Values of the builder: one `F_p` value per variable, and all bits.
#[derive(Clone, Debug)]
pub struct Witness {
    pub vals: Vec<Fq>,
    pub bitvals: Vec<bool>,
}

impl Circuit {
    fn atom_bits(&self, a: Atom) -> (u32, u32) {
        match a {
            Atom::Fp(v) => (self.fp_start[v as usize], NBITS as u32),
            Atom::Bit(b) => (b, 1),
        }
    }

    /// Limbs `(start, len, shift)` of a left factor.
    fn limbs(&self, a: Atom) -> Vec<(u32, u32, usize)> {
        match a {
            Atom::Fp(v) => {
                let s = self.fp_start[v as usize];
                (0..NBITS.div_ceil(LIMB))
                    .map(|l| (s + (l * LIMB) as u32, LIMB.min(NBITS - l * LIMB) as u32, l * LIMB))
                    .collect()
            }
            Atom::Bit(b) => vec![(b, 1, 0)],
        }
    }

    /// Call `f(index, v)` for each bit of `atom`, with `v = [g 2^(shift+s)] mod p`.
    #[inline]
    fn stream(&self, atom: Atom, g: Fq, shift: usize, mut f: impl FnMut(u32, &BigInt<4>)) {
        let t = tables();
        let (start, len) = self.atom_bits(atom);
        let mut v = (g * t.pow2_fq[shift]).into_bigint();
        for s in 0..len {
            f(start + s, &v);
            v.mul2();
            if v >= t.p {
                v.sub_with_borrow(&t.p);
            }
        }
    }

    /// As [`Self::stream`], but give `v mod q` as an element of `F_q`.
    #[inline]
    fn stream_fr(&self, atom: Atom, g: Fq, shift: usize, mut f: impl FnMut(u32, Fr)) {
        let t = tables();
        let (start, len) = self.atom_bits(atom);
        let mut v = (g * t.pow2_fq[shift]).into_bigint();
        let mut vr = fr_of_int(&v);
        for s in 0..len {
            f(start + s, vr);
            v.mul2();
            vr.double_in_place();
            if v >= t.p {
                v.sub_with_borrow(&t.p);
                vr -= t.p_mod_q;
            }
        }
    }

    /// The BQS constraint of relation `r`: modulo `q` if `modq`, else modulo `m`.
    pub fn rel_constraint(&self, r: &Rel, modq: bool) -> Constraint {
        let t = tables();
        let mask = (1u64 << r.mu) - 1;
        let mut products = Vec::new();
        for (left, rights) in &r.prods {
            for (start, len, shift) in self.limbs(*left) {
                let a = LinComb((0..len).map(|i| (start + i, t.pow2_fr[i as usize])).collect());
                let mut b = LinComb(Vec::new());
                for &(ra, g) in rights {
                    if modq {
                        self.stream_fr(ra, g, shift, |idx, c| b.push(idx, c));
                    } else {
                        self.stream(ra, g, shift, |idx, v| {
                            let m = v.0[0] & mask;
                            if m != 0 {
                                b.push(idx, Fr::from(m));
                            }
                        });
                    }
                }
                products.push(Product { a, b });
            }
        }
        if products.is_empty() {
            products.push(Product::default());
        }
        // c(w) = -(linear terms) - constant + carry terms.
        let mut c = LinComb(Vec::new());
        for &(atom, g) in &r.lin {
            if modq {
                self.stream_fr(atom, g, 0, |idx, v| c.push(idx, -v));
            } else {
                self.stream(atom, g, 0, |idx, v| {
                    let m = v.0[0] & mask;
                    if m != 0 {
                        c.push(idx, -Fr::from(m));
                    }
                });
            }
        }
        let cv = r.c.into_bigint();
        if modq {
            if !r.c.is_zero() {
                c.push(0, -fr_of_int(&cv));
            }
            for i in 0..r.k_len {
                c.push(r.k_start + i, t.pow2_fr[i as usize] * t.p_mod_q);
            }
        } else {
            if cv.0[0] & mask != 0 {
                c.push(0, -Fr::from(cv.0[0] & mask));
            }
            for i in 0..r.k_len {
                let kp = kappa(i, r.mu);
                if kp != 0 {
                    c.push(r.k_start + i, -Fr::from(kp));
                }
            }
            for u in 0..r.j_len {
                c.push(r.j_start + u, t.pow2_fr[(u + r.mu) as usize]);
            }
        }
        Constraint { products, c }
    }

    /// The integers `S` and `S mod m` (before carries) of relation `r` at `w`.
    fn rel_sums(&self, r: &Rel, w: &[bool]) -> (BigUint, u128) {
        let mask = (1u64 << r.mu) - 1;
        let mut s = [0u64; 7];
        let mut em: u128 = 0;
        for (left, rights) in &r.prods {
            for (start, len, shift) in self.limbs(*left) {
                let mut a = 0u64;
                for i in 0..len {
                    if w[(start + i) as usize] {
                        a |= 1 << i;
                    }
                }
                if a == 0 {
                    continue;
                }
                let mut bs = [0u64; 5];
                let mut bm: u128 = 0;
                for &(ra, g) in rights {
                    self.stream(ra, g, shift, |idx, v| {
                        if w[idx as usize] {
                            add_into(&mut bs, &v.0);
                            bm += (v.0[0] & mask) as u128;
                        }
                    });
                }
                // s += a * bs
                let mut prod = [0u64; 6];
                let mut carry = 0u128;
                for i in 0..5 {
                    let x = bs[i] as u128 * a as u128 + carry;
                    prod[i] = x as u64;
                    carry = x >> 64;
                }
                prod[5] = carry as u64;
                add_into(&mut s, &prod);
                em = em.checked_add((a as u128).checked_mul(bm).unwrap()).unwrap();
            }
        }
        for &(atom, g) in &r.lin {
            self.stream(atom, g, 0, |idx, v| {
                if w[idx as usize] {
                    add_into(&mut s, &v.0);
                    em += (v.0[0] & mask) as u128;
                }
            });
        }
        let cv = r.c.into_bigint();
        add_into(&mut s, &cv.0);
        em += (cv.0[0] & mask) as u128;
        let digits: Vec<u32> = s.iter().flat_map(|&x| [x as u32, (x >> 32) as u32]).collect();
        (BigUint::new(digits), em)
    }

    /// Carries `(k, j)` of relation `r` at `w`, and whether `S = k p` and
    /// `E'' = j m` hold exactly. Wrong values give the nearest carries.
    pub fn rel_carries(&self, r: &Rel, w: &[bool]) -> (BigUint, BigUint, bool) {
        let p = p_big();
        let (s, em0) = self.rel_sums(r, w);
        let kmax = (BigUint::from(1u32) << r.k_len) - 1u32;
        let k = (&s / &p).min(kmax);
        let exact_s = &k * &p == s;
        let mut em = em0;
        for i in 0..r.k_len {
            if k.bit(i as u64) {
                em += kappa(i, r.mu) as u128;
            }
        }
        let jmax = (1u128 << r.j_len) - 1;
        let j = (em >> r.mu).min(jmax);
        let exact_m = j << r.mu == em;
        (k, BigUint::from(j), exact_s && exact_m)
    }

    /// Write the carries of every relation into `w`. Return whether every
    /// relation holds exactly.
    pub fn fill_carries(&self, w: &mut [bool]) -> bool {
        let res: Vec<(BigUint, BigUint, bool)> = self.rels.par_iter().map(|r| self.rel_carries(r, w)).collect();
        let mut ok = true;
        for (r, (k, j, e)) in self.rels.iter().zip(res) {
            ok &= e;
            for i in 0..r.k_len {
                w[(r.k_start + i) as usize] = k.bit(i as u64);
            }
            for u in 0..r.j_len {
                w[(r.j_start + u) as usize] = j.bit(u as u64);
            }
        }
        ok
    }

    /// Write the bits of an `F_p` variable (any integer below `2^254`).
    pub fn set_fp_bits(&self, w: &mut [bool], var: u32, x: &BigUint) {
        assert!(x.bits() <= NBITS as u64);
        let s = self.fp_start[var as usize] as usize;
        for i in 0..NBITS {
            w[s + i] = x.bit(i as u64);
        }
    }

    /// Read an `F_p` variable as an integer in `[0, 2^254)`.
    pub fn read_fp(&self, w: &[bool], var: u32) -> BigUint {
        read_bits(w, self.fp_start[var as usize], NBITS as u32)
    }

    /// The full assignment for the builder values `wit`, with carries.
    pub fn assign(&self, wit: &Witness) -> (Vec<bool>, bool) {
        let mut w = wit.bitvals.clone();
        assert_eq!(w.len(), self.n_bits as usize + 1);
        w[0] = true;
        for (v, x) in wit.vals.iter().enumerate() {
            self.set_fp_bits(&mut w, v as u32, &fq_big(*x));
        }
        let ok = self.fill_carries(&mut w);
        (w, ok)
    }

    /// Number of products of relation `r` (at least 1).
    pub fn rel_products(&self, r: &Rel) -> usize {
        r.prods.iter().map(|(l, _)| self.limbs(*l).len()).sum::<usize>().max(1)
    }

    /// Count nonzero coefficients of all constraints (exact, slow).
    pub fn count_nonzeros(&self) -> u64 {
        let n = self.shape().n_constraints;
        (0..n)
            .into_par_iter()
            .map(|t| {
                let c = self.constraint(t);
                let p: usize = c.products.iter().map(|p| p.a.len() + p.b.len()).sum();
                (p + c.c.len()) as u64
            })
            .sum()
    }
}

impl System for Circuit {
    fn shape(&self) -> Shape {
        Shape { n_vars: self.n_bits as usize, n_constraints: 2 * self.rels.len() + self.raw.len(), max_products: self.max_products }
    }
    fn constraint(&self, t: usize) -> Constraint {
        let nr = self.rels.len();
        if t < 2 * nr {
            self.rel_constraint(&self.rels[t / 2], t.is_multiple_of(2))
        } else if t - 2 * nr < self.raw.len() {
            self.raw[t - 2 * nr].clone()
        } else {
            Constraint::padding()
        }
    }
}

/// Builds relations and, at the same time, the honest values.
#[derive(Clone, Debug)]
pub struct Builder {
    pub n_bits: u32,
    pub fp_start: Vec<u32>,
    pub vals: Vec<Fq>,
    pub bitvals: Vec<bool>,
    pub rels: Vec<Rel>,
    pub raw: Vec<Constraint>,
    /// Indices of relations that the builder values do not satisfy.
    pub bad: Vec<usize>,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    pub fn new() -> Self {
        Self { n_bits: 0, fp_start: Vec::new(), vals: Vec::new(), bitvals: vec![true], rels: Vec::new(), raw: Vec::new(), bad: Vec::new() }
    }

    fn alloc_bits(&mut self, n: u32) -> u32 {
        let s = self.n_bits + 1;
        self.n_bits = self.n_bits.checked_add(n).unwrap();
        self.bitvals.resize(self.n_bits as usize + 1, false);
        s
    }

    /// A new `F_p` variable with value `v`.
    pub fn fp(&mut self, v: Fq) -> Lin {
        let s = self.alloc_bits(NBITS as u32);
        self.fp_start.push(s);
        self.vals.push(v);
        Lin::atom(Atom::Fp(self.fp_start.len() as u32 - 1))
    }

    /// A new free bit with value `b`.
    pub fn bit(&mut self, b: bool) -> Lin {
        let s = self.alloc_bits(1);
        self.bitvals[s as usize] = b;
        Lin::atom(Atom::Bit(s))
    }

    pub fn atom_val(&self, a: Atom) -> Fq {
        match a {
            Atom::Fp(v) => self.vals[v as usize],
            Atom::Bit(b) => Fq::from(self.bitvals[b as usize] as u64),
        }
    }

    pub fn val(&self, l: &Lin) -> Fq {
        l.terms.iter().map(|&(a, g)| g * self.atom_val(a)).sum::<Fq>() + l.c
    }

    pub fn vals_of(&self, x: &[Lin]) -> Vec<Fq> {
        x.iter().map(|l| self.val(l)).collect()
    }

    /// New `F_p` variables with values `v`.
    pub fn alloc(&mut self, v: &[Fq]) -> Vec<Lin> {
        v.iter().map(|&x| self.fp(x)).collect()
    }

    /// Enforce `q = 0 (mod p)`. Allocate its carries and assert its bounds.
    pub fn enforce(&mut self, q: QExpr) {
        // Check the builder values (useful to catch gadget bugs).
        let mut res = q.c;
        for (&(a, b), &g) in &q.quad {
            res += g * self.atom_val(a) * self.atom_val(b);
        }
        for (&a, &g) in &q.lin {
            res += g * self.atom_val(a);
        }
        if !res.is_zero() {
            self.bad.push(self.rels.len());
        }

        // Merge `X_a X_b` and `X_b X_a`, then group by left atom.
        let mut quad = q.quad;
        let keys: Vec<(Atom, Atom)> = quad.keys().copied().filter(|(a, b)| a > b).collect();
        for (a, b) in keys {
            if let Some(&g2) = quad.get(&(b, a)) {
                let g1 = quad.remove(&(a, b)).unwrap();
                quad.insert((b, a), g1 + g2);
            }
        }
        let mut prods: Vec<(Atom, Vec<(Atom, Fq)>)> = Vec::new();
        for ((a, b), g) in quad {
            if g.is_zero() {
                continue;
            }
            match prods.last_mut() {
                Some((l, rs)) if *l == a => rs.push((b, g)),
                _ => prods.push((a, vec![(b, g)])),
            }
        }
        let lin: Vec<(Atom, Fq)> = q.lin.into_iter().filter(|(_, g)| !g.is_zero()).collect();

        // Bounds. Every coefficient representative lies in [0, p).
        let nb = |a: &Atom| -> u64 {
            match a {
                Atom::Fp(_) => NBITS as u64,
                Atom::Bit(_) => 1,
            }
        };
        let p = p_big();
        let qq = q_big();
        let pm1 = &p - 1u32;
        let mut smax = BigUint::zero();
        // `em_mult (m - 1)` bounds the residue-side sum.
        let mut em_mult = BigUint::zero();
        for (left, rights) in &prods {
            let rb: u64 = rights.iter().map(|(r, _)| nb(r)).sum();
            let lens: Vec<u64> = match left {
                Atom::Fp(_) => (0..NBITS.div_ceil(LIMB)).map(|l| LIMB.min(NBITS - l * LIMB) as u64).collect(),
                Atom::Bit(_) => vec![1],
            };
            for len in lens {
                let amax = (BigUint::from(1u32) << len) - 1u32;
                smax += &amax * rb * &pm1;
                em_mult += &amax * rb;
            }
        }
        for (a, _) in &lin {
            smax += nb(a) * &pm1;
            em_mult += nb(a);
        }
        smax += &pm1;
        em_mult += 1u32;
        let k_len = bits_of(&(&smax / &p)).max(1);
        assert!(k_len < 64, "carry k too long");
        let kp_max = ((BigUint::from(1u32) << k_len) - 1u32) * &p;
        let e_abs = smax.clone().max(kp_max);
        // Smallest mu with q 2^mu > 2 |E|.
        let mut mu = 1u32;
        while (&qq << mu) <= (&e_abs << 1) {
            mu += 1;
        }
        assert!(mu <= 63, "modulus m too large");
        assert!((&qq << mu) > (&e_abs << 1), "CRT bound |E| < q m / 2");
        em_mult += k_len;
        let m = BigUint::from(1u32) << mu;
        let emmax = &em_mult * (&m - 1u32);
        let j_len = bits_of(&(&emmax >> mu)).max(1);
        let jm_max = ((BigUint::from(1u32) << j_len) - 1u32) * &m;
        assert!(emmax < qq && jm_max < qq, "mod-m equation must be exact over the integers");
        assert!(emmax.bits() < 127, "u128 accumulator bound");
        assert!(smax.bits() < 448, "accumulator bound");

        let k_start = self.alloc_bits(k_len);
        let j_start = self.alloc_bits(j_len);
        self.rels.push(Rel { prods, lin, c: q.c, k_start, k_len, mu, j_start, j_len });
    }

    /// Enforce `x y = z` in `alg`. The atoms of `x` are left factors, so pass
    /// the factor with fewer atoms as `x`.
    pub fn enforce_mul(&mut self, alg: &Algebra, x: &[Lin], y: &[Lin], z: &[Lin]) {
        let one = Fq::from(1u64);
        for k in 0..alg.dim {
            let mut q = QExpr::default();
            q.add_alg(alg, x, y, k, one);
            q.add_lin(&z[k], -one);
            self.enforce(q);
        }
    }

    /// A new value `z = x y` in `alg`.
    pub fn mul(&mut self, alg: &Algebra, x: &[Lin], y: &[Lin]) -> Vec<Lin> {
        let zv = alg.mul_vals(&self.vals_of(x), &self.vals_of(y));
        let z = self.alloc(&zv);
        self.enforce_mul(alg, x, y, &z);
        z
    }

    /// Enforce `x = y` coordinate by coordinate.
    pub fn enforce_eq(&mut self, x: &[Lin], y: &[Lin]) {
        for (a, b) in x.iter().zip(y) {
            let mut q = QExpr::default();
            q.add_lin(a, Fq::from(1u64));
            q.add_lin(b, -Fq::from(1u64));
            self.enforce(q);
        }
    }

    pub fn raw(&mut self, c: Constraint) {
        self.raw.push(c);
    }

    pub fn finish(self) -> (Circuit, Witness) {
        let mut c = Circuit { n_bits: self.n_bits, fp_start: self.fp_start, rels: self.rels, raw: self.raw, max_products: 1 };
        let mp = c.rels.iter().map(|r| c.rel_products(r)).max().unwrap_or(1);
        let mr = c.raw.iter().map(|r| r.products.len()).max().unwrap_or(1);
        c.max_products = mp.max(mr);
        (c, Witness { vals: self.vals, bitvals: self.bitvals })
    }
}
