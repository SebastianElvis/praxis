//! The main statements of W6: the mask identity with the honest ties
//! (Eq. (7)), Lemma 5.4 (honest combination), Lemma 5.5 (search range), and
//! Theorem 5.6 (correctness, the deterministic part), with Rust's capped search.
//! Paper: Section 5.3, Appendix B.1. Lean: Praxis/Proofs/Decryption/Correct.lean.
use crate::math::modq::*;
use crate::math::poly::*;
use crate::proofs::correct::*;
use crate::proofs::field::*;
use crate::proofs::honest::*;
use crate::proofs::lambda::*;
use crate::proofs::lambda_alg::*;
use crate::proofs::mask::*;
use crate::proofs::range::*;
use crate::proofs::sums::*;
use crate::proofs::ties::*;
use crate::spec::alg::*;
use crate::spec::dec::*;
use crate::spec::enc::*;
use crate::spec::forms::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::sampler::*;
use crate::spec::ties::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `isum(s) = sum_i s_i` mod q.
pub proof fn lemma_isum_fsum(s: Seq<int>)
    ensures isum(s) % Q() == fsum(s.len(), |i: int| s[i]),
    decreases s.len(),
{
    lemma_q_pos();
    if s.len() == 0 {
        lemma_small_mod(0, Q() as nat);
    } else {
        let d = s.drop_last();
        lemma_isum_fsum(d);
        lemma_fsum_ext(d.len(), |i: int| d[i], |i: int| s[i]);
        lemma_mod_noops(isum(d), s.last());
        lemma_add_mod_noop(isum(d), s.last(), Q());
        lemma_mod_twice(s.last(), Q());
    }
}

/// `r(x)` in `F_q` is the integer `r(x)` mod q.
pub proof fn lemma_rx_rof(p: SpecParams, x: Seq<int>, cc: SpecCoins)
    requires x.len() == p.n_vars + 1, cc.r.len() == p.n_vars + 1,
    ensures rx(p, x, cc) == r_of(x, cc.r) % Q(),
{
    let sq = Seq::new(x.len(), |i: int| x[i] * cc.r[i]);
    lemma_isum_fsum(sq);
    let f = |i: int| sq[i];
    let g = |i: int| fmul(coef(x, i), r_field(cc)[i]);
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] f(i) % Q() == g(i) % Q() by {
        lemma_mod_noops(x[i], cc.r[i]);
        lemma_eqm_mod(x[i] * cc.r[i]);
    }
    lemma_fsum_mod(x.len(), f, g);
}

/// The forms of a matrix have length `N + 1` (`forms_ok`).
pub proof fn lemma_forms_of_ok(p: SpecParams, a: FormMat)
    ensures forms_ok(p, forms_of(p, a)),
{
}

/// Item 1. The honest stack satisfies the ties (`P(T)` divides `t_1, t_2, t_3`), and
/// the mask identity (Eq. (7)): the masks' term along the honest stack is `pi` times
/// the term of the tie quotients `x^0_a` (with `P(ups)`) and the cross polynomials `x^iota_a`.
pub proof fn theorem_mask_identity(p: SpecParams, v: Forms, x: Seq<int>, cc: SpecCoins)
    requires lean_valid(p), beta_laws(p), forms_ok(p, v), cc.eps % Q() != 0,
    ensures
        ties(p, v, honest_stack(p, v, x)),
        mask_term(p, v, x, cc) == fmul(cc.pi, fadd(tie_term(p, v, x, cc), cross_term(p, v, x, cc))),
{
    lemma_honest_ties(p, v, x);
    lemma_mask_identity(p, v, x, cc);
}

/// Item 2. Lemma 5.4 (honest combination): for a witness `x` with the quotients of
/// Eq. (4) and any valid coins, `Comb` on the honest ciphertext gives
/// `Lambda = xi_key(x) kappa + r(x) Psi`, `Psi = y(x) sum_c gamma_c xi_c(x)`,
/// `Lambda^alpha = alpha Lambda`, `Psi^alpha = alpha Psi`.
/// Lean: `Praxis.Proofs.DecryptionAlgebra.decryption_lambda`, `decryption_psi`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn theorem_honest_combination(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins)
    requires
        lean_valid(p), beta_laws(p), valid_qap(p, dm, s), forms_ok(p, v),
        is_witness(p, s, x), has_quot(p, dm, x), valid_coins(p, dm, cc),
    ensures ({
        let ct = enc_exp(p, dm, v, cc);
        &&& lambda(p, dm, v, ct, x, false)
            == fadd(fmul(w_key_of(p, v, x), kappa(p, dm, cc)), fmul(r_of(x, cc.r) % Q(), psi(p, ct, v, x, false)))
        &&& psi(p, ct, v, x, false) == fmul(yx(p, x, cc), cg(p, v, x, cc))
        &&& lambda(p, dm, v, ct, x, true) == fmul(cc.alpha, lambda(p, dm, v, ct, x, false))
        &&& psi(p, ct, v, x, true) == fmul(cc.alpha, psi(p, ct, v, x, false))
        &&& ct.gt == fmul(cc.alpha, kappa(p, dm, cc))
    }),
{
    hide(lambda);
    hide(psi);
    hide(valid_qap);
    hide(lean_valid);
    hide(is_witness);
    hide(has_quot);
    lemma_coins_ok(p, dm, cc);
    lemma_lambda_formula(p, dm, s, v, x, cc, false);
    lemma_lambda_formula(p, dm, s, v, x, cc, true);
    assert(x.len() == p.n_vars + 1) by { reveal(is_witness); }
    lemma_rx_rof(p, x, cc);
    let y = yx(p, x, cc);
    lemma_fsum_canon(p.n_vars + 1, |i: int| fmul(coef(x, i), cc.y[i]));
    let kk = fmul(w_key_of(p, v, x), kappa(p, dm, cc));
    lemma_canon_ops(w_key_of(p, v, x), kappa(p, dm, cc));
    lemma_sector_alg(y, rx(p, x, cc), cg(p, v, x, cc), kk, cc.alpha);
}

/// The two sectors of Lemma 5.4 from the formula of `lemma_lambda_formula`.
proof fn lemma_sector_alg(y: int, r: int, c: int, kk: int, a: int)
    requires canon(kk), canon(y),
    ensures
        fadd(fmul(fmul(1, fmul(y, r)), c), fmul(1, kk)) == fadd(kk, fmul(r, fmul(fmul(1, y), c))),
        fadd(fmul(fmul(a % Q(), fmul(y, r)), c), fmul(a % Q(), kk)) == fmul(a, fadd(fmul(fmul(1, fmul(y, r)), c), fmul(1, kk))),
        fmul(fmul(a % Q(), y), c) == fmul(a, fmul(fmul(1, y), c)),
{
    let a2 = a % Q();
    lemma_q_pos();
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    lemma_mod_twice(a, Q());
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    let l0 = ea(em(em(ev(1), em(ev(y), ev(r))), ev(c)), em(ev(1), ev(kk)));
    let r0 = ea(ev(kk), em(ev(r), em(em(ev(1), ev(y)), ev(c))));
    lemma_canon_mod(kk);
    assert(1 * (y * r) == y * r);
    assert(1 * y == y);
    assert(1 * kk == kk);
    assert((y * r) * c == r * (y * c)) by (nonlinear_arith);
    assert(ie(l0) == ie(r0));
    lemma_fe_eq(l0, r0);
    let l1 = ea(em(em(ev(a2), em(ev(y), ev(r))), ev(c)), em(ev(a2), ev(kk)));
    let r1 = em(ev(a), l0);
    lemma_m3(a2, y * r, c);
    lemma_m3(a, y * r, c);
    lemma_d(a, (y * r) * c, kk);
    lemma_d(((y * r) * c) + kk, a2, a);
    lemma_d(a2, (y * r) * c, kk);
    assert(ie(l1) == ie(r1) + (a2 - a) * (((y * r) * c) + kk));
    lemma_sub_mod_noop(a2, a, Q());
    lemma_fe_eq_mod(l1, r1, a2 - a, ((y * r) * c) + kk);
    let pl = em(em(ev(a2), ev(y)), ev(c));
    let pr = em(ev(a), em(em(ev(1), ev(y)), ev(c)));
    lemma_m3(a2, y, c);
    lemma_m3(a, y, c);
    lemma_d(y * c, a2, a);
    assert(ie(pl) == ie(pr) + (a2 - a) * (y * c));
    lemma_fe_eq_mod(pl, pr, a2 - a, y * c);
}

/// Item 3. Lemma 5.5 (search range): `|r(x) - c_x| <= B` for every draw of the
/// centered sampler. Lean: Praxis/Proofs/Decryption/Range.lean.
pub proof fn theorem_search_range(p: SpecParams, s: SpecSystem, x: Seq<int>, w1: int, w2: Seq<int>)
    requires lean_valid(p), is_witness(p, s, x), grid_sample_wf(p, w1, w2),
    ensures abs(search_target(p, x, centered_z(p, w1, w2))) <= t_bound(p),
{
    lemma_search_range_witness(p, s, x, w1, w2);
}

/// Item 4. Theorem 5.6 (correctness, deterministic part): for a witness with the
/// quotients of Eq. (4), valid coins, and a search target within `B`, `Dec` returns
/// `kappa` exactly when `xi_key(x) != 0`, and `None` otherwise.
/// Lean: `Praxis.Proofs.Decryption.correct`.
pub proof fn theorem_correctness(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins)
    requires
        lean_valid(p), beta_laws(p), valid_qap(p, dm, s), forms_ok(p, v),
        is_witness(p, s, x), has_quot(p, dm, x), valid_coins(p, dm, cc),
        abs(search_target(p, x, cc.r)) <= t_bound(p),
    ensures
        w_key_of(p, v, x) % Q() != 0 ==> dec_key_exp(p, dm, v, enc_exp(p, dm, v, cc), x) == Some(kappa(p, dm, cc)),
        w_key_of(p, v, x) % Q() == 0 ==> dec_key_exp(p, dm, v, enc_exp(p, dm, v, cc), x) is None,
{
    if w_key_of(p, v, x) % Q() != 0 {
        theorem_honest_combination(p, dm, s, v, x, cc);
        lemma_coins_ok(p, dm, cc);
        lemma_canon_ops(gamma_key(p, cc), peval(dm.lrho, cc.tau));
        lemma_dec_from_comb(p, dm, v, enc_exp(p, dm, v, cc), x, cc.r, cc.alpha, kappa(p, dm, cc));
    }
}

/// Theorem 5.6 with the centered sampler: the search target is within `B` by Lemma 5.5.
pub proof fn theorem_correctness_sampler(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins,
    w1: int, w2: Seq<int>)
    requires
        lean_valid(p), beta_laws(p), valid_qap(p, dm, s), forms_ok(p, v),
        is_witness(p, s, x), has_quot(p, dm, x), valid_coins(p, dm, cc),
        grid_sample_wf(p, w1, w2), cc.r == centered_z(p, w1, w2),
        w_key_of(p, v, x) % Q() != 0,
    ensures dec_key_exp(p, dm, v, enc_exp(p, dm, v, cc), x) == Some(kappa(p, dm, cc)),
{
    theorem_search_range(p, s, x, w1, w2);
    theorem_correctness(p, dm, s, v, x, cc);
}

/// Theorem 5.6 for Rust's `Dec`: with the search capped at `cap = min(B, ceil(10 g sqrt(N+4)))`,
/// `Dec` returns `kappa` when `|r(x) - c_x| <= cap` and `xi_key(x) != 0`.
pub proof fn theorem_correctness_rust(p: SpecParams, dm: SpecQap, s: SpecSystem, v: Forms, x: Seq<int>, cc: SpecCoins, cap: int)
    requires
        lean_valid(p), beta_laws(p), valid_qap(p, dm, s), forms_ok(p, v),
        is_witness(p, s, x), has_quot(p, dm, x), valid_coins(p, dm, cc),
        is_search_cap(p, cap),
        abs(search_target(p, x, cc.r)) <= cap,
        w_key_of(p, v, x) % Q() != 0,
    ensures rust_dec_key_exp(p, dm, v, enc_exp(p, dm, v, cc), x, cap) == Some(kappa(p, dm, cc)),
{
    let b = t_bound(p) as int;
    let ss = 100 * p.g * p.g * (p.n_vars + 4);
    let c = choose|c: int| #![trigger c * c] 0 <= c && c * c >= ss && (c == 0 || (c - 1) * (c - 1) < ss)
        && cap == if b <= c { b } else { c };
    assert(0 <= cap <= b);
    theorem_honest_combination(p, dm, s, v, x, cc);
    lemma_coins_ok(p, dm, cc);
    lemma_canon_ops(gamma_key(p, cc), peval(dm.lrho, cc.tau));
    lemma_rust_dec_from_comb(p, dm, v, enc_exp(p, dm, v, cc), x, cc.r, cc.alpha, kappa(p, dm, cc), cap);
}

} // verus!
