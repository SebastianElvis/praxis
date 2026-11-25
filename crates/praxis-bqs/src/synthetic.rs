//! Random satisfiable systems for tests and benchmarks.

use crate::{Bqs, Constraint, LinComb, Product, Shape, System};
use ark_bn254::Fr;
use ark_ff::{One, UniformRand};
use ark_std::rand::Rng;

/// A random system of the given shape and a witness of it.
///
/// Each constraint has between 1 and `F_max` products. Each linear form has
/// `terms` random nonzero terms. The constant term of `c_t` makes the
/// constraint hold at the chosen witness.
pub fn random_satisfiable<R: Rng>(rng: &mut R, shape: Shape, terms: usize) -> (Bqs, Vec<bool>) {
    let n = shape.n_vars;
    let mut w = vec![false; n + 1];
    w[0] = true;
    for b in w.iter_mut().skip(1) {
        *b = rng.gen();
    }
    let rand_lc = |rng: &mut R| {
        let mut lc = LinComb::zero();
        for _ in 0..terms {
            lc.push(rng.gen_range(0..=n as u32), Fr::rand(rng));
        }
        lc
    };
    let mut s = Bqs::new(n);
    for t in 0..shape.n_constraints {
        // The last constraint uses all F_max products, so the shape is exact.
        let f = if t + 1 == shape.n_constraints { shape.max_products } else { rng.gen_range(1..=shape.max_products) };
        let products: Vec<Product> = (0..f).map(|_| Product { a: rand_lc(rng), b: rand_lc(rng) }).collect();
        let mut c = rand_lc(rng);
        let lhs: Fr = products.iter().map(|p| p.a.eval_bool(&w) * p.b.eval_bool(&w)).sum();
        let fix = lhs - c.eval_bool(&w);
        c.push(0, fix);
        s.push(Constraint { products, c });
    }
    debug_assert!(s.is_witness(&w));
    (s, w)
}

/// A random system of the given shape that has no witness.
///
/// It is a random satisfiable system with its last two constraints
/// replaced by `w_1 * w_0 = 0` and `w_1 * w_0 = w_0`.
pub fn random_false<R: Rng>(rng: &mut R, shape: Shape, terms: usize) -> Bqs {
    assert!(shape.n_constraints >= 2 && shape.n_vars >= 1);
    let (mut s, _) = random_satisfiable(rng, shape, terms);
    let k = s.constraints.len();
    let p = Product { a: LinComb::unit(1), b: LinComb::unit(0) };
    s.constraints[k - 2] = Constraint { products: vec![p.clone()], c: LinComb::zero() };
    s.constraints[k - 1] = Constraint { products: vec![p], c: LinComb::constant(Fr::one()) };
    // Keep F_max exact.
    if shape.max_products > 1 {
        s.constraints[k - 3.min(k)].products.resize(shape.max_products, Product::default());
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::Zero;
    use ark_std::test_rng;

    #[test]
    fn satisfiable_has_witness() {
        let mut rng = test_rng();
        let shape = Shape { n_vars: 20, n_constraints: 7, max_products: 3 };
        let (s, w) = random_satisfiable(&mut rng, shape, 3);
        assert_eq!(s.shape(), shape);
        assert!(s.is_witness(&w));
        let mut bad = w.clone();
        bad[0] = false;
        assert!(!s.is_witness(&bad));
    }

    #[test]
    fn false_has_no_witness_small() {
        let mut rng = test_rng();
        let shape = Shape { n_vars: 6, n_constraints: 5, max_products: 2 };
        let s = random_false(&mut rng, shape, 2);
        for bits in 0u32..(1 << 6) {
            let mut w = vec![true];
            w.extend((0..6).map(|i| bits >> i & 1 == 1));
            assert!(!s.is_witness(&w));
        }
    }

    #[test]
    fn residual_zero_for_padding() {
        let c = Constraint::padding();
        assert!(c.residual_bool(&[true, false]).is_zero());
    }
}
