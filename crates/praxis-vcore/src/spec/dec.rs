//! `Comb` (`Lambda`, `Psi`), the search, and `Dec` up to the key derivation,
//! over the exponent model.
//! Lean: Praxis/Dec.lean, Praxis/Setting.lean (`expGroups`).
//! Paper: Figure 10, Lemma 5.4, Theorem 5.6, Section 5.2 ("A faster search").
//! Rust: scheme.rs (`comb`, `decrypt_from`, `search_cap`), search.rs (`search`).
use crate::math::modq::*;
use crate::math::poly::*;
use crate::spec::alg::*;
use crate::spec::enc::*;
use crate::spec::ext::*;
use crate::spec::forms::*;
use crate::spec::grid::*;
use crate::spec::params::*;
use crate::spec::qap::*;
use crate::spec::sampler::*;
use crate::spec::ties::*;
use vstd::prelude::*;

verus! {

/// A ciphertext over the exponent model: each group element is its
/// exponent, and the pairing is the product.
/// Lean: `Praxis.Ciphertext (expGroups q)` without the header
/// (Praxis/Enc.lean, Praxis/Setting.lean). Paper: `(ct_1, ct_2, ct_2^alpha, K^alpha)`.
/// Rust: `scheme::Ciphertext` (with `B = Clear`, the backend in the clear).
pub struct ExpCt {
    pub g1: spec_fn(G1Idx) -> int,
    pub g2: spec_fn(G2Idx) -> int,
    pub gt: int,
}

/// The honest ciphertext of `Enc` with coins `c` and forms `v`.
/// Lean: `Praxis.encrypt` (Praxis/Enc.lean) at `expGroups`, without the header.
/// Paper: Figure 9. Rust: `encrypt_into`.
pub open spec fn enc_exp(p: SpecParams, dm: SpecQap, v: Forms, c: SpecCoins) -> ExpCt {
    ExpCt {
        g1: |i: G1Idx| g1_exp(p, dm, c, i),
        g2: |i: G2Idx| g2_exp(p, dm, v, c, i),
        gt: gt_exp(p, dm, c),
    }
}

/// The coefficients of a combination of the ciphertext.
/// Lean: `Praxis.CombCoeffs` (Praxis/Dec.lean). `q` and `x` take the tie
/// `s` in `{1, 2, 3}` and Lean's `CrossIdx` index.
pub struct CombCoeffs {
    pub w: Stack,
    pub sc: spec_fn(LCell) -> Seq<int>,
    pub h: spec_fn(LCell) -> Seq<int>,
    pub r: spec_fn(LCell) -> Seq<int>,
    pub q: spec_fn(int) -> VPoly,
    pub x: spec_fn(int) -> VPoly,
    pub key: int,
}

/// The pairing `e(a, b)` in the exponent model.
/// Lean: `(expGroups q).pair` = `LinearMap.mul` (Praxis/Setting.lean).
pub open spec fn pair(a: int, b: int) -> int {
    fmul(a, b)
}

/// The value of a combination in `G_T` (sector `sg`):
/// `sum_c sum_ij W_c,ij (e(F1, H1) + e(F2, H2)) - sum sc e(F1, S) - sum h e(P^quo, B^quo)
///  - sum R e(P^rem, B^rem) - sum Q e(Y, B^0) - sum X e(Y, B^iota) - [alpha] key K^alpha`.
/// Lean: `Praxis.evalComb` (Praxis/Dec.lean). Paper: `Comb` (Figure 10).
/// Rust: `comb` computes `Lambda` of `lambdaCoeffs` in factored form.
pub open spec fn eval_comb(p: SpecParams, ct: ExpCt, sg: bool, k: CombCoeffs) -> int {
    let n1 = p.n_vars + 1;
    let t_main = cell_sum(p, |cl: LCell| fsum(n1, |i: int| fsum(n1, |j: int|
        fmul((k.w)(cl)(i, j), fadd(
            pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::ZeroCoordinate(sg, cl.leg, j))),
            pair((ct.g1)(G1Idx::L2(cl.k1, i)), (ct.g2)(G2Idx::R2(sg, cl.leg, j))))))));
    let t_sc = cell_sum(p, |cl: LCell| fsum(n1, |i: int|
        fmul(coef((k.sc)(cl), i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg))))));
    let t_quo = cell_sum(p, |cl: LCell| fsum(p.delta, |a: int| fsum(p.j, |jj: int|
        fmul(coef((k.h)(cl), a + p.delta * jj), pair((ct.g1)(G1Idx::QP(a)), (ct.g2)(G2Idx::QB(sg, cl, jj)))))));
    let t_rem = cell_sum(p, |cl: LCell| fsum(p.delta2, |a: int| fsum(p.j2, |jj: int|
        if a % (p.nu as int) == 0 { 0int } else {
            fmul(coef((k.r)(cl), a + p.delta2 * jj), pair((ct.g1)(G1Idx::RP(a)), (ct.g2)(G2Idx::RB(sg, cl, jj))))
        })));
    let t_tie = fsum(3, |s: int| fsum((p.n - 1) as nat, |e: int| fsum(n1, |i: int|
        fmul((k.q)(s + 1)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GM(sg, s + 1, e)))))));
    let t_cross = fsum(5, |g: int| fsum((2 * p.n - 1) as nat, |e: int| fsum(n1, |i: int|
        fmul((k.x)(g)(e, i), pair((ct.g1)(G1Idx::GY(i)), (ct.g2)(G2Idx::GB(sg, g, e)))))));
    let t_key = if sg { fmul(k.key, ct.gt) } else { 0 };
    fsub(fsub(fsub(fsub(fsub(fsub(t_main, t_sc), t_quo), t_rem), t_tie), t_cross), t_key)
}

/// The coefficients of a general stack `W` with search vector `r`.
/// Lean: `Praxis.stackComb` (Praxis/Dec.lean). Paper: the combination of a
/// stack (Section 5.1, Lemma B.4).
pub open spec fn stack_comb(p: SpecParams, dm: SpecQap, v: Forms, r: Seq<int>, w: Stack) -> CombCoeffs {
    CombCoeffs {
        w,
        sc: |cl: LCell| mat_mulvec(w(cl), r),
        h: |cl: LCell| cell_quot(p, dm, w, cl).0,
        r: |cl: LCell| cell_quot(p, dm, w, cl).1,
        q: |s: int| tie_quot(p, v, w, s),
        x: |g: int| cross_poly(p, v, w, g),
        key: key_coeff(w),
    }
}

/// The coefficients of a witness `x`: the honest stack, `h_c = xi_key h_key`
/// for the key cell and `xi_c h_oth` otherwise, `R_c = xi_c R_w`.
/// Lean: `Praxis.lambdaCoeffs` (Praxis/Dec.lean). Paper: `Comb` (Figure 10).
/// Rust: the inputs of `comb` (`xi`, `h_key`, `h_oth`, `r_w`, `b_w_scalars`).
pub open spec fn lambda_coeffs(p: SpecParams, dm: SpecQap, v: Forms, x: Seq<int>) -> CombCoeffs {
    let w = honest_stack(p, v, x);
    let hq = honest_quot(p, dm, x);
    CombCoeffs {
        w,
        sc: |cl: LCell| vzero(p.n_vars + 1),
        h: |cl: LCell| if is_key_cell(cl) { pscale(w_key_of(p, v, x), hq.0) } else { pscale(weight(p, v, x, cl), hq.1) },
        r: |cl: LCell| pscale(weight(p, v, x, cl), hq.2),
        q: |s: int| tie_quot(p, v, w, s),
        x: |g: int| cross_poly(p, v, w, g),
        key: 0,
    }
}

/// `Lambda` of `Comb` for a witness. Lean: `evalComb ct σ (lambdaCoeffs pp v x)`
/// (Praxis/Dec.lean). Paper: `Lambda`, `Lambda^alpha` (Figure 10).
/// Rust: `comb(...).0`.
pub open spec fn lambda(p: SpecParams, dm: SpecQap, v: Forms, ct: ExpCt, x: Seq<int>, sg: bool) -> int {
    eval_comb(p, ct, sg, lambda_coeffs(p, dm, v, x))
}

/// `Psi = sum_c xi_c sum_i x_i e(F^k1_i,1, S^leg)`.
/// Lean: `Praxis.psi` (Praxis/Dec.lean). Paper: `Psi`, `Psi^alpha` (Figure 10).
/// Rust: `comb(...).1` (`pairing_sum(f_leg.0, s)`).
pub open spec fn psi(p: SpecParams, ct: ExpCt, v: Forms, x: Seq<int>, sg: bool) -> int {
    cell_sum(p, |cl: LCell| fmul(weight(p, v, x, cl), fsum(p.n_vars + 1, |i: int|
        fmul(coef(x, i), pair((ct.g1)(G1Idx::L1(cl.k1, i)), (ct.g2)(G2Idx::SC(sg, cl.leg)))))))
}

/// `t` solves the search: `H' = t Psi` in `F_q`.
pub open spec fn solves(h: int, ps: int, t: int) -> bool {
    h % Q() == fmul(t % Q(), ps)
}

/// The least `t` in `[-B, B]` with `H' = t Psi`, if any.
/// Lean: `Praxis.findT` (Praxis/Dec.lean; it scans `-B, ..., B` in order).
/// Paper: Figure 10, Line 9 (Lean returns the least `t`, not the least `|t|`).
pub open spec fn find_t(p: SpecParams, h: int, ps: int) -> Option<int> {
    let b = t_bound(p) as int;
    if exists|t: int| -b <= t <= b && #[trigger] solves(h, ps, t) {
        Some(choose|t: int| -b <= t <= b && #[trigger] solves(h, ps, t)
            && forall|t2: int| -b <= t2 < t ==> !#[trigger] solves(h, ps, t2))
    } else {
        None
    }
}

/// `Dec` up to the key derivation: the exponent of `K`, or `None` for `⊥`.
/// `wk = xi_key(x)`; `H' = Lambda^alpha - wk K^alpha - c_x Psi^alpha`;
/// `t` from the search (0 if `Psi^alpha = 0 = H'`); `K = wk^(-1) (Lambda - (c_x + t) Psi)`.
/// Lean: `Praxis.decRef` (Praxis/Dec.lean) before `maskMsg kdf (name K)`.
/// Paper: Figure 10, Lines 2 and 7 to 11.
pub open spec fn dec_key_exp(p: SpecParams, dm: SpecQap, v: Forms, ct: ExpCt, x: Seq<int>) -> Option<int> {
    let wk = w_key_of(p, v, x);
    if wk % Q() == 0 {
        None
    } else {
        let l0 = lambda(p, dm, v, ct, x, false);
        let l1 = lambda(p, dm, v, ct, x, true);
        let p0 = psi(p, ct, v, x, false);
        let p1 = psi(p, ct, v, x, true);
        let cx = c_x(p, x);
        let hh = fsub(fsub(l1, fmul(wk, ct.gt)), fmul(cx % Q(), p1));
        let tt = if p1 % Q() != 0 { find_t(p, hh, p1) } else if hh % Q() == 0 { Some(0int) } else { None };
        match tt {
            None => None,
            Some(t) => Some(fmul(finv(wk), fsub(l0, fmul((cx + t) % Q(), p0)))),
        }
    }
}

// ---- Rust's search and cap ----

/// Rust's cap: `cap = min(B, ceil(10 g sqrt(N + 4)))`, with the ceiling
/// taken exactly (Rust computes it in `f64`).
/// Rust: `scheme::search_cap`. Paper: "capping it at a fixed number of
/// steps" (Section 5.2). Lean: no cap (`findT` scans `[-B, B]`).
pub open spec fn is_search_cap(p: SpecParams, cap: int) -> bool {
    let b = t_bound(p) as int;
    let s = 100 * p.g * p.g * (p.n_vars + 4);
    exists|c: int| #![trigger c * c] 0 <= c && c * c >= s && (c == 0 || (c - 1) * (c - 1) < s)
        && cap == if b <= c { b } else { c }
}

/// The integer of least absolute value with `|t| <= bound` and `H' = t Psi`;
/// 0 if `Psi = 0 = H'`; `None` if there is none.
/// Rust: `search::search` (baby-step giant-step, outward from 0).
/// Paper: Figure 10, Line 9, Section 5.2 ("A faster search").
pub open spec fn rust_search(h: int, ps: int, bound: int) -> Option<int> {
    if ps % Q() == 0 {
        if h % Q() == 0 { Some(0int) } else { None }
    } else if exists|t: int| -bound <= t <= bound && #[trigger] solves(h, ps, t) {
        Some(choose|t: int| -bound <= t <= bound && #[trigger] solves(h, ps, t)
            && forall|t2: int| -bound <= t2 <= bound && #[trigger] solves(h, ps, t2) ==> abs(t) <= abs(t2))
    } else {
        None
    }
}

/// `|t|`.
pub open spec fn abs(t: int) -> int {
    if t < 0 { -t } else { t }
}

/// Rust's `Dec` up to `H_key`: as `dec_key_exp`, with `rust_search` up to
/// the cap. Rust: `decrypt_from` (Lines 8 to 11). The Rust `comb` gives the
/// same `Lambda` and `Psi` by bilinearity (`proofs::comb::theorem_rust_comb`).
pub open spec fn rust_dec_key_exp(p: SpecParams, dm: SpecQap, v: Forms, ct: ExpCt, x: Seq<int>, cap: int) -> Option<int> {
    let wk = w_key_of(p, v, x);
    if wk % Q() == 0 {
        None
    } else {
        let l0 = lambda(p, dm, v, ct, x, false);
        let l1 = lambda(p, dm, v, ct, x, true);
        let p0 = psi(p, ct, v, x, false);
        let p1 = psi(p, ct, v, x, true);
        let cw = rust_center(p, wt(x));
        let hh = fsub(fsub(l1, fmul(ct.gt, wk)), fmul(p1, cw % Q()));
        match rust_search(hh, p1, cap) {
            None => None,
            Some(t) => Some(fmul(fsub(l0, fmul(p0, (cw + t) % Q())), finv(wk))),
        }
    }
}

} // verus!
