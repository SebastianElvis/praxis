//! A builder for `F_p` relations and their encoding as BQS constraints.
//!
//! An `F_p` relation is `R(X) = sum g X_a X_b + sum g X_a + g_0 = 0 (mod p)`.
//! Each unknown `X_a` is an `F_p` variable (254 bits) or one bit.
//!
//! 1. The integer `S` replaces each constant `g 2^e` by its representative
//!    in `[0, p)`. Then `S = R (mod p)` and `0 <= S <= S_max`. The prover
//!    gives `k = S / p` in `K` bits. One constraint per relation reads
//!    `E = S - k p = 0 (mod q)`. Then `E = l q` with `|l| <= Lambda`.
//! 2. One constraint per group of relations reads
//!    `sum_i 2^(s_i) E_i = 0 (mod M)`, `M = 2^mu`. It replaces each constant
//!    by its residue modulo `M` and adds `j M` with `j` in `J` bits. All its
//!    terms are small, so it is an exact integer equation. The shifts make
//!    `sum_i 2^(s_i) l_i = 0` force every `l_i = 0`.
//!
//! The builder asserts every bound. See `DESIGN.md`.

use crate::consts::*;
use ark_bn254::{Fq, Fr};
use ark_ff::{BigInt, BigInteger, PrimeField, Zero};
use num_bigint::BigUint;
use praxis_bqs::{Constraint, LinComb, Product, Shape, System};
use praxis_vcore::field::fr::Fr as VFr;
use praxis_vcore::groth16::encode::{VAtom, VRel};
use praxis_vcore::groth16::{encode_cons, encode_grp};
use praxis_vcore::qap::VConstraint;
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};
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
    /// `Lambda`: the bound `|E| <= Lambda q + (q - 1)`, so `|E / q| <= Lambda`
    /// when `q` divides `E`. If `Lambda = 0`, the mod-q constraint alone gives `E = 0`.
    pub lam: u128,
    /// `em`: the sum of all term bounds, without the factor of the coefficient.
    /// A residue-side sum is at most `em (M - 1)`.
    pub em: u128,
}

/// A group of relations that share one exact constraint modulo `M = 2^mu`.
/// Relation `i` enters with the weight `2^shift`.
#[derive(Clone, Debug, PartialEq)]
pub struct Group {
    pub rels: Vec<(u32, u32)>,
    pub mu: u32,
    pub j_start: u32,
    pub j_len: u32,
}

struct Tables {
    p: BigInt<4>,
    pow2_fq: Vec<Fq>,
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let two_q = Fq::from(2u64);
        let mut pow2_fq = vec![Fq::from(1u64)];
        for _ in 1..512 {
            pow2_fq.push(*pow2_fq.last().unwrap() * two_q);
        }
        Tables { p: Fq::MODULUS, pow2_fq }
    })
}

fn bits_of(x: &BigUint) -> u32 {
    x.bits() as u32
}

/// `(v mod 2^keep) * 2^shift` for `v < 2^256`. The caller ensures `keep + shift <= 256`.
#[inline]
fn mask_shift(v: &BigInt<4>, keep: u32, shift: u32) -> BigInt<4> {
    let mut m = [0u64; 4];
    for (i, mi) in m.iter_mut().enumerate() {
        let lo = 64 * i as u32;
        *mi = if keep >= lo + 64 {
            v.0[i]
        } else if keep <= lo {
            0
        } else {
            v.0[i] & ((1u64 << (keep - lo)) - 1)
        };
    }
    let (ls, bs) = ((shift / 64) as usize, shift % 64);
    let mut o = [0u64; 4];
    for i in (0..4).rev() {
        if i < ls {
            continue;
        }
        let src = i - ls;
        let mut x = m[src] << bs;
        if bs > 0 && src > 0 {
            x |= m[src - 1] >> (64 - bs);
        }
        o[i] = x;
    }
    BigInt(o)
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

fn limbs_to_big(s: &[u64]) -> BigUint {
    BigUint::new(s.iter().flat_map(|&x| [x as u32, (x >> 32) as u32]).collect())
}

/// Shifts, `mu` and `J` of a group, or `None` if the bounds fail.
/// Members are `(Lambda, em)` of each relation. The Verus-verified checker
/// computes them. `Some` gives the hypotheses of Lemma 1 (`DESIGN.md`).
fn group_params(members: &[(u128, u128)]) -> Option<(Vec<u32>, u32, u32)> {
    praxis_vcore::groth16::bounds::group_params(members)
}

/// The bits of an atom as a verified-encoder atom.
fn vatom(fp_start: &[u32], a: Atom) -> VAtom {
    match a {
        Atom::Fp(v) => VAtom { start: fp_start[v as usize], len: NBITS as u32 },
        Atom::Bit(b) => VAtom { start: b, len: 1 },
    }
}

/// A relation as input of the verified encoder: atoms as bit ranges,
/// coefficients as canonical limbs below `p`.
fn vrel_of(fp_start: &[u32], prods: &[(Atom, Vec<(Atom, Fq)>)], lin: &[(Atom, Fq)], c: Fq, k_start: u32, k_len: u32) -> VRel {
    let terms = |ts: &[(Atom, Fq)]| ts.iter().map(|&(a, g)| (vatom(fp_start, a), g.into_bigint().0)).collect();
    VRel {
        prods: prods.iter().map(|(l, rs)| (vatom(fp_start, *l), terms(rs))).collect(),
        lin: terms(lin),
        c: c.into_bigint().0,
        k_start,
        k_len,
    }
}

/// The verified constraint as a `praxis_bqs` constraint. Both `Fr` types
/// store the same Montgomery limbs.
fn constraint_of(c: VConstraint) -> Constraint {
    let lc = |v: Vec<(u32, VFr)>| LinComb(v.into_iter().map(|(i, x)| (i, Fr::new_unchecked(BigInt(x.l)))).collect());
    Constraint { products: c.products.into_iter().map(|p| Product { a: lc(p.a), b: lc(p.b) }).collect(), c: lc(c.c) }
}

/// The BQS: all relations, groups, raw constraints, and the bit layout.
///
/// Constraint order: one mod-q constraint per relation, then one mod-M
/// constraint per group, then the raw constraints.
#[derive(Clone, Debug)]
pub struct Circuit {
    /// Number of unknown bits `N`. Bit indices are `1..=N`; index 0 is `w_0 = 1`.
    pub n_bits: u32,
    /// First bit index of each `F_p` variable.
    pub fp_start: Vec<u32>,
    pub rels: Vec<Rel>,
    pub groups: Vec<Group>,
    /// Constraints that are not `F_p` relations.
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

    /// Relation `r` as input of the verified encoder.
    pub fn vrel(&self, r: &Rel) -> VRel {
        vrel_of(&self.fp_start, &r.prods, &r.lin, r.c, r.k_start, r.k_len)
    }

    /// The mod-q constraint of relation `r`: `E = S - k p = 0` in `F_q`.
    /// The Verus-verified encoder `rel_cons` builds it (DESIGN 2.3, 9).
    pub fn rel_constraint(&self, r: &Rel) -> Constraint {
        constraint_of(encode_cons::rel_cons(&self.vrel(r)).expect("verified encoder"))
    }

    /// `kappa = (-2^(shift + t) p) mod 2^mu`, the weight of carry bit `k_t`.
    fn kappa(shift: u32, t: u32, mu: u32) -> BigUint {
        let m = BigUint::from(1u32) << mu;
        let v = (p_big() << (shift + t)) % &m;
        (&m - v) % &m
    }

    /// The mod-M constraint of a group: `sum_i 2^(s_i) E_i = 0 (mod M)`,
    /// written with residues modulo `M` and the carry `j`. The
    /// Verus-verified encoder `group_cons` builds it (DESIGN 2.4, 9).
    /// Products of the same left limb share one BQS product (`slots`).
    pub fn group_constraint(&self, g: &Group) -> Constraint {
        let mut index: HashMap<(Atom, usize), u32> = HashMap::new();
        let mut slots = Vec::new();
        let mut rels = Vec::new();
        for &(ri, _) in &g.rels {
            let r = &self.rels[ri as usize];
            for (left, _) in &r.prods {
                for li in 0..self.limbs(*left).len() {
                    let n = index.len() as u32;
                    slots.push(*index.entry((*left, li)).or_insert(n));
                }
            }
            rels.push(self.vrel(r));
        }
        let shifts: Vec<u32> = g.rels.iter().map(|&(_, s)| s).collect();
        constraint_of(encode_grp::group_cons(&rels, &shifts, g.mu, g.j_start, g.j_len, &slots).expect("verified encoder"))
    }

    /// The integer `sum_terms f(coefficient) * term` of relation `r` at `w`
    /// (carries excluded).
    fn rel_integer(&self, r: &Rel, w: &[bool], f: impl Fn(&BigInt<4>) -> BigInt<4>) -> BigUint {
        let mut s = [0u64; 8];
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
                for &(ra, g) in rights {
                    self.stream(ra, g, shift, |idx, v| {
                        if w[idx as usize] {
                            add_into(&mut bs, &f(v).0);
                        }
                    });
                }
                let mut prod = [0u64; 6];
                let mut carry = 0u128;
                for i in 0..5 {
                    let x = bs[i] as u128 * a as u128 + carry;
                    prod[i] = x as u64;
                    carry = x >> 64;
                }
                prod[5] = carry as u64;
                add_into(&mut s, &prod);
            }
        }
        for &(atom, g) in &r.lin {
            self.stream(atom, g, 0, |idx, v| {
                if w[idx as usize] {
                    add_into(&mut s, &f(v).0);
                }
            });
        }
        add_into(&mut s, &f(&r.c.into_bigint()).0);
        limbs_to_big(&s)
    }

    /// The carry `k` of relation `r` at `w`, and whether `S = k p` exactly.
    /// Wrong values give the nearest carry.
    pub fn rel_carry(&self, r: &Rel, w: &[bool]) -> (BigUint, bool) {
        let p = p_big();
        let s = self.rel_integer(r, w, |v| *v);
        let kmax = (BigUint::from(1u32) << r.k_len) - 1u32;
        let k = (&s / &p).min(kmax);
        let exact = &k * &p == s;
        (k, exact)
    }

    /// The carry `j` of group `g` at `w` (the `k` bits must be set), and
    /// whether the group sum is exactly `j M`.
    pub fn group_carry(&self, g: &Group, w: &[bool]) -> (BigUint, bool) {
        let mut total = BigUint::zero();
        for &(ri, s) in &g.rels {
            let r = &self.rels[ri as usize];
            total += self.rel_integer(r, w, |v| mask_shift(v, g.mu - s, s));
            for i in 0..r.k_len {
                if w[(r.k_start + i) as usize] {
                    total += Self::kappa(s, i, g.mu);
                }
            }
        }
        let jmax = (BigUint::from(1u32) << g.j_len) - 1u32;
        let j = (&total >> g.mu).min(jmax);
        let exact = (&j << g.mu) == total;
        (j, exact)
    }

    /// Write all carries into `w`. Return whether every constraint holds exactly.
    pub fn fill_carries(&self, w: &mut [bool]) -> bool {
        let ks: Vec<(BigUint, bool)> = self.rels.par_iter().map(|r| self.rel_carry(r, w)).collect();
        let mut ok = true;
        for (r, (k, e)) in self.rels.iter().zip(ks) {
            ok &= e;
            for i in 0..r.k_len {
                w[(r.k_start + i) as usize] = k.bit(i as u64);
            }
        }
        let js: Vec<(BigUint, bool)> = self.groups.par_iter().map(|g| self.group_carry(g, w)).collect();
        for (g, (j, e)) in self.groups.iter().zip(js) {
            ok &= e;
            for u in 0..g.j_len {
                w[(g.j_start + u) as usize] = j.bit(u as u64);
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

    /// Number of products of group `g` (shared left limbs merge).
    pub fn group_products(&self, g: &Group) -> usize {
        let mut keys = std::collections::HashSet::new();
        for &(ri, _) in &g.rels {
            for (l, _) in &self.rels[ri as usize].prods {
                for li in 0..self.limbs(*l).len() {
                    keys.insert((*l, li));
                }
            }
        }
        keys.len().max(1)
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
        Shape {
            n_vars: self.n_bits as usize,
            n_constraints: self.rels.len() + self.groups.len() + self.raw.len(),
            max_products: self.max_products,
        }
    }
    fn constraint(&self, t: usize) -> Constraint {
        let (nr, ng) = (self.rels.len(), self.groups.len());
        if t < nr {
            self.rel_constraint(&self.rels[t])
        } else if t < nr + ng {
            self.group_constraint(&self.groups[t - nr])
        } else if t - nr - ng < self.raw.len() {
            self.raw[t - nr - ng].clone()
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
    pub groups: Vec<Group>,
    /// Relations of the open group.
    open: Vec<u32>,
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
        Self {
            n_bits: 0,
            fp_start: Vec::new(),
            vals: Vec::new(),
            bitvals: vec![true],
            rels: Vec::new(),
            groups: Vec::new(),
            open: Vec::new(),
            raw: Vec::new(),
            bad: Vec::new(),
        }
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

    fn members(&self, idx: &[u32]) -> Vec<(u128, u128)> {
        idx.iter().map(|&i| (self.rels[i as usize].lam, self.rels[i as usize].em)).collect()
    }

    /// Close the open group: allocate its carry `j`.
    pub fn flush(&mut self) {
        if self.open.is_empty() {
            return;
        }
        let (shifts, mu, j_len) = group_params(&self.members(&self.open)).expect("group bounds");
        let j_start = self.alloc_bits(j_len);
        let rels = self.open.iter().copied().zip(shifts).collect();
        self.groups.push(Group { rels, mu, j_start, j_len });
        self.open.clear();
    }

    /// Enforce `q = 0 (mod p)`. Allocate its carry and assert its bounds.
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

        // Bounds (verified, DESIGN 2.2 - 2.4): S_max = tcount (p - 1),
        // K = bitlen(S_max / p), Lambda = floor(max(S_max, (2^K - 1) p) / q).
        let mut vr = vrel_of(&self.fp_start, &prods, &lin, q.c, 0, 0);
        let t = encode_cons::rel_tcount(&vr).expect("bound too large");
        let p = p_big();
        let smax = BigUint::from(t) * (&p - 1u32);
        let k_len = bits_of(&(&smax / &p)).max(1);
        assert!(k_len < 64, "carry k too long");
        let kp_max = ((BigUint::from(1u32) << k_len) - 1u32) * &p;
        let lam = u128::try_from(smax.max(kp_max) / q_big()).expect("bound too large");
        let k_start = self.alloc_bits(k_len);
        (vr.k_start, vr.k_len) = (k_start, k_len);
        // The checker gives E_abs < (Lambda + 1) q, S_max < 2^K p and em = tcount + K.
        let em = encode_cons::rel_check(&vr, lam).expect("relation bounds");
        let idx = self.rels.len() as u32;
        self.rels.push(Rel { prods, lin, c: q.c, k_start, k_len, lam, em });
        if lam > 0 {
            let mut cand = self.open.clone();
            cand.push(idx);
            if group_params(&self.members(&cand)).is_none() {
                self.flush();
            }
            assert!(group_params(&self.members(&[idx])).is_some(), "relation too large for one group");
            self.open.push(idx);
        }
    }

    /// Enforce `x y = z` in `alg`. The atoms of `x` are left factors.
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

    pub fn finish(mut self) -> (Circuit, Witness) {
        self.flush();
        let mut c = Circuit {
            n_bits: self.n_bits,
            fp_start: self.fp_start,
            rels: self.rels,
            groups: self.groups,
            raw: self.raw,
            max_products: 1,
        };
        let mp = c.rels.iter().map(|r| c.rel_products(r)).max().unwrap_or(1);
        let mg = c.groups.iter().map(|g| c.group_products(g)).max().unwrap_or(1);
        let mr = c.raw.iter().map(|r| r.products.len()).max().unwrap_or(1);
        c.max_products = mp.max(mg).max(mr);
        (c, Witness { vals: self.vals, bitvals: self.bitvals })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng};

/// `x < 2^384` as three little-endian `u128` limbs.
fn limbs3(x: &BigUint) -> (u128, u128, u128) {
    let d = x.to_u64_digits();
    assert!(d.len() <= 6, "accumulator bound");
    let l = |i: usize| d.get(i).copied().unwrap_or(0) as u128;
    (l(0) | l(1) << 64, l(2) | l(3) << 64, l(4) | l(5) << 64)
}


    /// The old `num-bigint` version of `group_params`.
    fn group_params_big(members: &[(u128, u128)]) -> Option<(Vec<u32>, u32, u32)> {
        let (mut shifts, mut s, mut pmax, mut em) = (Vec::new(), 0u32, BigUint::zero(), BigUint::zero());
        for &(lam, e) in members {
            shifts.push(s);
            pmax += BigUint::from(lam) << s;
            em += e;
            s += bits_of(&BigUint::from(lam));
        }
        let mu = bits_of(&(&pmax << 1u32)).max(1);
        let m = BigUint::from(1u32) << mu;
        let gmax = &em * (&m - 1u32);
        let j_len = bits_of(&(&gmax >> mu)).max(1);
        let jm = ((BigUint::from(1u32) << j_len) - 1u32) * &m;
        let q = q_big();
        (gmax < q && jm < q).then_some((shifts, mu, j_len))
    }

    #[test]
    fn verified_group_params_match_bigint() {
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(7);
        let mut some = 0;
        for _ in 0..20_000 {
            let n = rng.gen_range(0..12);
            let lb = rng.gen_range(0..64);
            let eb = rng.gen_range(1..120);
            let m: Vec<(u128, u128)> =
                (0..n).map(|_| (rng.gen::<u128>() >> (128 - lb).min(127), rng.gen::<u128>() >> (128 - eb))).collect();
            let r = group_params(&m);
            assert_eq!(r, group_params_big(&m), "{m:?}");
            some += r.is_some() as u32;
        }
        // Both outcomes occur.
        assert!(some > 1000 && some < 19_000, "{some}");
    }

    #[test]
    fn verified_rel_bound_is_tight() {
        use praxis_vcore::groth16::bounds::rel_bound_ok;
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(8);
        let (p, q) = (p_big(), q_big());
        for _ in 0..2_000 {
            let smax = BigUint::from(rng.gen::<u128>()) << rng.gen_range(0..190u32);
            let k_len = bits_of(&(&smax / &p)).max(1);
            let e_abs = smax.clone().max(((BigUint::from(1u32) << k_len) - 1u32) * &p);
            let lam = u128::try_from(&e_abs / &q).unwrap();
            assert!(rel_bound_ok(limbs3(&smax), k_len, lam));
            assert!(lam == 0 || !rel_bound_ok(limbs3(&smax), k_len, lam - 1));
        }
    }

    // The old `num-bigint` encoder, as an oracle for the verified encoder.

    fn fr_big(x: &BigUint) -> Fr {
        Fr::from(x.clone())
    }

    fn limb_lc(start: u32, len: u32) -> LinComb {
        LinComb((0..len).map(|i| (start + i, Fr::from(1u64 << i))).collect())
    }

    fn old_rel(c: &Circuit, r: &Rel) -> Constraint {
        let (p, q) = (p_big(), q_big());
        let coef = |g: Fq, e: u32| (fq_big(g) << e) % &p;
        let mut products = Vec::new();
        for (left, rights) in &r.prods {
            for (start, len, shift) in c.limbs(*left) {
                let mut b = LinComb(Vec::new());
                for &(ra, g) in rights {
                    let (st, ln) = c.atom_bits(ra);
                    (0..ln).for_each(|s| b.push(st + s, fr_big(&coef(g, shift as u32 + s))));
                }
                products.push(Product { a: limb_lc(start, len), b });
            }
        }
        if products.is_empty() {
            products.push(Product::default());
        }
        let mut cc = LinComb(Vec::new());
        for &(atom, g) in &r.lin {
            let (st, ln) = c.atom_bits(atom);
            (0..ln).for_each(|s| cc.push(st + s, -fr_big(&coef(g, s))));
        }
        if !r.c.is_zero() {
            cc.push(0, -fr_big(&fq_big(r.c)));
        }
        (0..r.k_len).for_each(|i| cc.push(r.k_start + i, fr_big(&((&p << i) % &q))));
        Constraint { products, c: cc }
    }

    fn old_group(c: &Circuit, g: &Group) -> Constraint {
        let p = p_big();
        let m = BigUint::from(1u32) << g.mu;
        let (mut products, mut index, mut cc) = (Vec::<Product>::new(), HashMap::new(), LinComb(Vec::new()));
        for &(ri, s) in &g.rels {
            let r = &c.rels[ri as usize];
            let res = |gg: Fq, e: u32| (((fq_big(gg) << e) % &p) << s) % &m;
            for (left, rights) in &r.prods {
                for (li, (start, len, shift)) in c.limbs(*left).into_iter().enumerate() {
                    let pi = *index.entry((*left, li)).or_insert_with(|| {
                        products.push(Product { a: limb_lc(start, len), b: LinComb(Vec::new()) });
                        products.len() - 1
                    });
                    for &(ra, gg) in rights {
                        let (st, ln) = c.atom_bits(ra);
                        for t in 0..ln {
                            let x = res(gg, shift as u32 + t);
                            if !x.is_zero() {
                                products[pi].b.push(st + t, fr_big(&x));
                            }
                        }
                    }
                }
            }
            for &(atom, gg) in &r.lin {
                let (st, ln) = c.atom_bits(atom);
                for t in 0..ln {
                    let x = res(gg, t);
                    if !x.is_zero() {
                        cc.push(st + t, -fr_big(&x));
                    }
                }
            }
            let x = res(r.c, 0);
            if !x.is_zero() {
                cc.push(0, -fr_big(&x));
            }
            for i in 0..r.k_len {
                let kp = Circuit::kappa(s, i, g.mu);
                if !kp.is_zero() {
                    cc.push(r.k_start + i, -fr_big(&kp));
                }
            }
        }
        (0..g.j_len).for_each(|u| cc.push(g.j_start + u, fr_big(&(BigUint::from(1u32) << (u + g.mu)))));
        if products.is_empty() {
            products.push(Product::default());
        }
        Constraint { products, c: cc }
    }

    #[test]
    fn verified_encoder_matches_bigint() {
        use crate::gadgets::*;
        let mut rng = rand_chacha::ChaCha8Rng::seed_from_u64(9);
        let mut f = || Fq::from(rng.gen::<u64>()) * Fq::from(rng.gen::<u128>());
        let mut b = Builder::new();
        let x = b.alloc(&[f(), f()]);
        let y = b.alloc(&[f(), f()]);
        b.mul(fp2(), &x, &y);
        let t = b.alloc(&[f(), f(), f(), f(), f(), f()]);
        let u = b.alloc(&[f(), f(), f(), f(), f(), f()]);
        cls_mul(&mut b, &t, &u);
        let bit = b.bit(true);
        let mut q = QExpr::default();
        q.add_prod(&bit, &x[0], f());
        q.add_lin(&bit, f());
        q.c = f();
        b.enforce(q);
        g1_on_curve(&mut b, &x[0], &x[1]);
        let (c, _) = b.finish();
        for r in &c.rels {
            assert_eq!(c.rel_constraint(r), old_rel(&c, r));
        }
        assert!(!c.groups.is_empty());
        for g in &c.groups {
            assert_eq!(c.group_constraint(g), old_group(&c, g));
        }
    }
}
