# Verification with Verus

## Commands

```sh
# Verus 0.2026.11.22 (release asset verus-*-arm64-macos.zip), Rust 1.100.0.
export PATH=/path/to/verus-arm64-macos:$PATH
cd crates/praxis-vcore
cargo verus verify            # checks every proof in this crate
cargo build --release         # normal build (ghost code is erased)
```

## Conventions

- All code sits inside `verus! { }`. Each exec function has `requires` and `ensures`.
- Spec values are `int`. Field values are canonical: `0 <= x < Q()` (see `math/modq.rs`).
- Exec field elements are `field::fr::Fr` (`v()` is the value, `wf()` the invariant) and `field::fq::Fq`.
- Sequences of field elements map to `Seq<int>` with `Seq::new(s.len(), |i| s[i].v())`.
- `#[verifier::external_body]` marks a trusted body. Every one is listed in the table below.
  Milestones remove them; the goal is that only the trusted base keeps them.
- `axiom fn` marks a trusted fact. Every one is listed below.

## Ciphertext framing (`framing.rs`, W6)

- `encode(layout, values)` is the spec of the byte format: the magic, then each field
  as `Raw` (u64 LE length + bytes), `Elems { size }` (u64 LE count + count*size bytes),
  or `Fixed { size }` (size bytes). `math/le.rs` holds the little-endian lemmas.
- `parse` is proved free of panics and overflow for any input.
- Soundness: if `parse` returns `Ok(r)`, then the input equals `encode` of the payloads at `r`.
- Completeness: `parse(encode(layout, v))` returns `Ok(ranges(layout, v))` when the counts match.
- `write_header`, `put_len`, `is_magic`, `read_u64`, and `check_len` have specs that match `encode`.
- `praxis::io::from_bytes` and `praxis::stream` call these functions.
  The decoding of group elements (arkworks) stays outside Verus.

## The decryption search (`search.rs`, W6)

- `SearchGroup` is a group with `dlog` mod q, exec `add`, `neg`, `sub`, `scalar_mul`, `eq`, `name`,
  and `fingerprint`. Two elements have the same name if and only if `dlog(a) == ±dlog(b)`.
  The fingerprint is any function of the name and the key.
- `search` builds the baby table (`merge_sort`, proved sorted and a permutation), finds candidates
  by `lower_bound`, and checks each candidate in full. Giant steps run outward from `j = 0`.
- Theorem: `opt_int(search(lambda, psi, key, bound, b_bar)) == rust_search(lambda.dlog(), psi.dlog(), bound)`
  for every `b_bar <= 2^32 - 1` (0 acts as 1) and `bound <= 2^100`. `lemma_unique` gives one
  solution in `[-bound, bound]` when `2 bound + 1 < q`, so the first match is the least `|t|`.
- `ClearElem` is the instance for the exponent model (name: `a^2`). `praxis::backend::Clear`
  calls `search` through `Backend::search_override`. BN254 keeps the fast path (trace recurrence,
  parallel rounds), which tests check.

## The QAP (`qap.rs`, `qap_wit.rs`, W4)

- `Qap::new(log_h, gen, N, n_c, nu)` checks the shape (`nu = 2^s`, `n_c > 0`, `log_h = ceil(log2 D) <= 28`),
  checks that `gen` is a primitive `2^log_h`-th root, and builds the blocks, `rho`, `Z(rho)`, and the coset
  shift `g = 5` (it checks `g^{|H|} != 1`). `wf()` holds for the result.
- `lemma_rust_points_admissible` (`math/qap_pts.rs`): for every shape with `nu = 2^s`, `n_c > 0`,
  `F_t <= nu - 1`, and a generator `h` of `H` with `|H| = 2^ceil(log2 D)`,
  `admissible(p, rust_row_points(p, h, s))`. `lemma_qap_valid`: `valid_qap(sp, spec_qap(s), s)`.
- `z_p`, `z0`, `z`, `l_rho`: values of `Z_P`, `Z0`, `Z`, `L_rho` of `spec_qap(s)` at a point (via blocks).
- `lagrange_at(tau)`: `L_k(tau)` for every position, with one batch inversion (`batch_inverse`, Montgomery's trick).
- `ab_at(get, sys, tau)`: `a[i] == A_i(tau)`, `b[i] == B_i(tau)` for the interpolants of `to_qap`.
  `get(t)` gives constraint `t` (`gives(get, sys, ...)`), so the system streams.
- `witness_values`, `witness_polys(get, sys, w)`: `Some` exactly when `w` is a witness of a system in shape;
  then `honest_quotient` (Equation (4)) holds. The proof counts roots on `[0, D - 1)` and the coset `g H`.
- `lemma_qap_honest_criterion` (Lemma 4.7 for the honest stack): a Boolean `x` with `x_0 = 1` is a witness
  exactly when quotients with an allowed remainder satisfy Equation (4).
- `praxis::qap` and `praxis::domain` call these functions; `praxis::vbridge` copies the limbs of `Fr`.

## The check of GPU quotients (`qcheck.rs`, G3)

The GPU computes `h_key`, `h_oth`, `R_w` (`praxis::gpu_qap`). The GPU code is not verified.
`qcheck` checks its output at one point `y`. All functions are verified, with no
`assume`, `admit`, `external_body`, or new axiom.

- `quot_at(p, dm, x, hk, ho, r, y)`: both identities of Equation (4) hold at `y` as `peval`
  values, and `allowed_rem(p, r)`. `honest_quotient` is the same statement with `peq`.
- `check_quotients(q, sys, w, hk, ho, r, y, a, b)` takes `a[i] = A_i(y)`, `b[i] = B_i(y)`
  (the ensures of `Qap::ab_at`). It computes `A_w(y) = sum_i w_i A_i(y)` (`lemma_axbx_lin`),
  `B_w(y)`, `Z(y)`, `Z_0(y)`, `L_rho(y)` (`Qap::z`, `z0`, `l_rho`), and `hk(y)`, `ho(y)`, `r(y)`
  (Horner, `ext::eval`). It checks `y != rho`, the lengths, `allowed_check(r)`, and both identities.
- `check_quotients_vals(q, sys, w, hk, ho, r, y, av, bv, rv, lag)` takes the values `av`, `bv`
  of `Qap::witness_values` (`wv_upto`) and `lag[k] = L_k(y)` (the ensures of `Qap::lagrange_at`).
  It computes `A_w(y) = sum_k av[k] L_k(y)` (`lemma_aw_lag`: `lag_comb` interpolates `av`, so
  `lemma_ax_eval` applies). It skips the constraints, so it is faster than `ab_at`.
  `praxis::gpu_qap` calls this function.
- Ensures of both: `ok ==> w.len() == N + 1 && w[0] && hk.len() == D - 1 && ho.len() == D &&
  r.len() == nu n_c && quot_at(q.sp(), q.spec_qap(sys), bvec(w), hk, ho, r, y)`.

From a pass to the polynomial identities (a paper argument, not checked by Verus):

- Let `E_1 = A_w B_w - L_rho - (h_key Z (X - rho) + Z_0 R_w)` and `E_2 = A_w B_w - (h_oth Z + Z_0 R_w)`.
  With the checked lengths, `deg E_1, deg E_2 <= 2D - 2`.
- `praxis::gpu_qap` draws `y` uniformly from `F_q` (ChaCha20 seeded from the OS entropy)
  and draws it again while `y` is a point of `P`. The GPU never gets `y`, so `y` is independent of
  `hk`, `ho`, `r`.
- Schwartz-Zippel: if `E_1 != 0` or `E_2 != 0`, then a pass has probability at most
  `(2D - 2) / (q - D) <= 2D / q` (about `2^-230` at the paper shape).
- If `E_1 = E_2 = 0`, then `honest_quotient(p, dm, bvec(w), hk, ho, r)` holds, because
  `quot_at` has the allowed condition. `proofs/quniq.rs` (`lemma_quot_unique`) then gives
  `peq` with the quotients of the verified `Qap::witness_polys`. So `Dec` gets the same `Lambda`.
- On a failed check, `praxis` runs the verified `Qap::witness_polys`.

## Modules

- `math/ntt_spec.rs`: field laws, sums, `peval` lemmas, roots of unity, the recursive DFT `dft` (`lemma_dft_eval`, `lemma_dft_inv`), and bit reversal.
- `ntt.rs`: `fft`, `ifft`, `coset_fft`, `coset_ifft`, `bitrev`. The root `w` must satisfy `is_root(w, k)`.
- `domain.rs`: `Domain` (the caller supplies the root `h`), `blocks`, `vanishing_eval`, `vanishing_coeffs`, `eval_on_block`, `interp_on_block`, `interpolate_prefix`, `evaluate_prefix`, `mul_binomial`.
- `math/interp.rs`: products, `peval` of products and of `vanish`, division by `X - a`, root counting,
  factoring, linear combinations, uniqueness and existence of interpolants, sums in bit-reversed order.
- `math/qap_pts.rs`: products over positions and blocks, the maps between Lean indices and Rust positions, admissibility.
- `math/qap_vals.rs`: `Z0`, `Z` as products, the Lagrange polynomials, the table of `A_i`, `B_i` in position order.
- `qap.rs`: the exec QAP (`Qap`, sparse constraints `VConstraint`, `ab_at`, `witness_values`).
- `qap_wit.rs`: `witness_polys` and the proofs of Equation (4) and Lemma 4.7.
- `examples/ntt_speed.rs`: times `fft` and `ifft` on `2^20` elements.
- `e2e.rs`: `enc_exponents`, `dec_exponents`, and `roundtrip` over the exponent model (W6).
- `proofs/full.rs`, `proofs/canc.rs`, `proofs/quniq.rs`, `proofs/comb*.rs`: the closing proofs of W6.

## Modules

- `math`, `field`: arithmetic mod q and mod p.
- `groth16`: Lemma 1 of `praxis-groth16/DESIGN.md` (`exact.rs`), the exec
  bound checkers that the Groth16 builder calls (`bounds.rs`), and the gadget
  identities and group facts (`algebra.rs`). DESIGN.md section 9 lists what
  stays a paper argument.

## Bridge lemmas (`math/bridge.rs`, W5)

The specs of the exec code (W3a, `math/ext_spec.rs`) equal the Lean specs (W1, `spec/`):

- `lemma_emul_ext_mul`: `emul == ext_mul`. `lemma_emul_kmul`: `emul == kmul` for inputs of length `n` (alignment item 16).
- `lemma_psubst_eq`: `psubst == subst_scale`. `lemma_psubst_sigma`: `psubst(a, omega^s) == sigma(p, s, a) == rust_sigma(p, a, s)`.
- `lemma_weights_eq`: `rust_u == u_elem`, `rust_v == v_elem`. `lemma_rust_xi_weight`: `rust_xi(u, v)[c] == cell_weight(cell_of_rust(c))`.
- `lemma_div_exact_iff`: `pdivides == div_p_exact` and `dquot == div_p_quot`.
- `lemma_peval_xminus`: `(a (X - r))(x) = a(x) (x - r)`, so `Z_key(tau) = Z(tau) (tau - rho)`.
- `lemma_zforms_z_w`: `zforms == z_w` for the Rust matrix layout (`rust_layout`, the map `rust_entry`).
- `lemma_z_w_z_of`: `z_w == z_of(forms_of)`. The forms are linear (`lemma_zrow_lin`).
- `lemma_zsubst_lam`: `zsubst == lam(forms_of)`.

## Scheme algebra (`scheme_alg.rs`, W5)

Every function is verified. Randomness, group operations, rayon, and I/O stay in `praxis`.
`Prm::sp()` is the `SpecParams` of the exec parameters. `EncCoins::sv()` is the `SpecCoins`.
The `Enc` ensures hold for every QAP `dm` and forms `v` with `EncAlg::ok(dm, v)`
(the public inputs `A_j(tau)`, `B_j(tau)`, `z[x]`, `L_rho(tau)`, `Z(tau)`, `Z_0(tau)`, `rho` match them).

| Function | Ensures |
|---|---|
| `Grid::{n_legs, n_cells, kind, k_leg, cell, split, k_c, is_u}` | equal to `n_legs`, `n_cells`, `rust_kind`, `rust_k_leg`, `rust_cell`, `rust_split_*`, `rust_k_c`, `rust_is_u` |
| `weights(z, n, c0, omega)` | `(rust_u, rust_v)` and `(u_elem, v_elem)` of `z` |
| `xi(grid, u, v)` | `rust_xi(p, u, v)` |
| `grid_sums`, `z_shifts` | `cu, cv, cu1, cv1, cu2`; `z_circ, z_minus, z_plus` |
| `cancellation(prm, xi, z)` | `Some` exactly when `cancel_exact`; `Some` for the weights of `z`; then `x0[a] == x0(a + 1)`, `cross[i] == x_cross(i)` |
| `sample_r(r_raw, r_star, n_vars, g)` | `rust_sample_r(p, r_star, r_raw)` (and the draws meet `rust_draws_wf`) |
| `center(n_vars, g, wt)` | `rust_center(p, wt)` |
| `subst_points` | `omega^(m-1) ups`, `-ups`, `-omega ups` (the points of `leg_mask`) |
| `pi_k1`, `s_leg`, `EncAlg::gamma`, `EncAlg::kappa` | `pi_at`, `leg_scale`, `gamma`, `kappa` |
| `EncAlg::left_elem`, `left_row` | `g1_exp(L1(k1, i))`, `g1_exp(L2(k1, i))` |
| `EncAlg::h_ctx`, `h_elem`, `h_row` | `r1_exp`, `r2_exp`, `g2_exp(ZeroCoordinate)`, `g2_exp(R2)` |
| `tau_powers`, `EncAlg::p_quo`, `p_rem` | `g1_exp(QP(k))`; `g1_exp(RP(rem_k(nu, i)))`, all `k < Delta'` with `nu` not dividing `k` |
| `EncAlg::y_col` | `g1_exp(GY(i))` |
| `EncAlg::b_quo`, `b_rem` | `g2_exp(QB(cell_of_rust(c), j))`, `g2_exp(RB(cell_of_rust(c), j))` at `c J + j` |
| `EncAlg::b_tie`, `b_cross` | `g2_exp(GM(a + 1, e))`; `g2_exp(GB(rust_cross_to_lean(i), e))` |
| `f_leg_scalars`, `chunk`, `rem_chunk` | `xi[rust_cell(k1, leg)]`; `coef(h, base + k)`; `coef(r_w, j Delta' + rem_k(nu, i))` |
| `b_w_scalars(cc)` | the spec `b_w_scalars(p, xi, z)` when `canc_ok` |

`lemma_rem_k` and `lemma_rem_index` prove that `rem_k(nu, i) = i + 1 + i / (nu - 1)` is an
increasing bijection from `i >= 0` onto the `k >= 1` with `nu` not dividing `k`, with inverse
`k - k / nu - 1` (`rem_index`).

`cancellation` returns `None` exactly when a division by `P(T)` is not exact. For valid
parameters and the weights `xi` of `z`, it returns `Some` (its second ensures; the proof is
`proofs::canc::lemma_cancellation_some`, see below).

`praxis::weights` and the scalar parts of `praxis::scheme` call these functions
(`praxis::vbridge` copies the Montgomery limbs). The ciphertext bytes are unchanged.

## Main theorem (`e2e.rs`, W6)

`e2e::roundtrip` is the machine-checked statement that the Rust algorithm is correct.
It runs `enc_exponents` and then `dec_exponents` over the exponent model.
A group element is its exponent, a scalar multiplication is a product, and a pairing is a product.
Both functions compose the verified pieces as `crates/praxis/src/scheme.rs` does:
`Qap::ab_at`, `l_rho`, `z`, `z0`, `witness_polys` (W4); `forms_subst`, `forms_eval_bool` (W3a);
`subst_points`, `EncAlg` and its builders, `weights`, `xi`, `cancellation`, `b_w_scalars`,
`f_leg_scalars`, `chunk`, `rem_chunk`, `center` (W5); `cap::search_cap`; and `search::search`
on `ClearElem`. `Comb` is Rust's factored form (`F^leg_w`, `H^leg_w`, `P_j`, `Y_w`).
All coins are inputs. The module is not used by `praxis`.

```rust
pub fn roundtrip<F: Fn(usize) -> VConstraint>(prm: &Prm, q: &Qap, get: &F, Ghost(sys): Ghost<SpecSystem>,
    mat: &Matrix, Ghost(a): Ghost<FormMat>, c: EncCoins, w: &Vec<bool>) -> (r: (Fr, Option<Fr>))
    requires
        inst_ok(*prm, *q, *mat, a), gives(get, sys, q.n_c as nat, (q.n_vars + 1) as nat), c.wf(prm.n_vars + 1),
        lean_valid(prm.sp()), beta_laws(prm.sp()), cap_fits(prm.sp()),
        in_shape(prm.sp(), sys), is_witness(prm.sp(), sys, bvec(w@)),
        valid_coins(prm.sp(), q.spec_qap(sys), c.sv()),
        abs(search_target(prm.sp(), bvec(w@), c.sv().r)) <= the_cap(prm.sp()),
        w_key_of(prm.sp(), forms_of(prm.sp(), a), bvec(w@)) % Q() != 0,
    ensures
        r.0.wf() && r.0.v() == kappa(prm.sp(), q.spec_qap(sys), c.sv()),
        r.1 is Some && r.1.unwrap().v() == r.0.v(),
```

`r.0` is the `kappa` of `enc_exponents`, and `r.1` is the output of `dec_exponents`.
The two parts also have their own statements:

- `enc_exponents` returns `Some((ct, kappa))` for a system in shape and valid coins.
  Then `ct_ok(p, ct, enc_exp(p, q.spec_qap(sys), forms_of(p, a), c.sv()))`: every element of the
  Rust layout is the exponent of Lean's `encrypt` (Figure 9), and `kappa` is Lean's `kappa`.
- `dec_exponents` returns `None` if `w` is not a witness. For a witness, its result equals
  `rust_dec_key_exp(p, q.spec_qap(sys), forms_of(p, a), ect, w, the_cap(p))` for every `ect`
  that the input ciphertext holds (`ct_ok`).

### Hypotheses

- `inst_ok`: `Prm::wf`, `Qap::wf`, `Matrix::wf`; the shapes `(N, n_c, nu)` of `Prm` and `Qap`
  agree (`same_shape`); the matrix has `k`, `ell`, `d_R` of `Prm`, `n = (k + 1) d_R`,
  `N <= ell d_R`; `rust_layout(p, a, mat.mv())` (the matrix holds the forms `a`);
  `J Delta + 1 < 2^28` and `J' Delta' + 2 n_rem + 1 < 2^28` (the index bounds of `chunk`, `rem_chunk`).
- `gives(get, sys, ...)`: the constraint oracle gives the constraints of the spec system `sys`.
- `lean_valid(p)` and `beta_laws(p)`: Lean's `Params.Valid` and `BetaLaws` (`g` odd; see D13).
- `cap_fits(p)`: `100 g^2 (N + 4) <= 2^128 - 1` (`Params::new` checks it).
- `in_shape(p, sys)` and `is_witness(p, sys, w)`: a Boolean witness with `w_0 = 1`.
- `valid_coins`: `tau` is no point of the QAP, the unit coins are nonzero, `eps` avoids
  `-omega^(-2 k1)`. Rust's draw loops give these.
- `|r(w) - c_w| <= cap`, with `cap = min(B, ceil(10 g sqrt(N + 4)))` (`the_cap`). Lemma 5.5
  gives `|r(w) - c_w| <= B`; the cap adds the failure probability `2 exp(-800)` (paper, Section 5.2).
- `xi_key(w) != 0`. If `xi_key(w) = 0`, `Dec` returns `None` (`theorem_correctness_full`).

### Trusted base

- `axiom_fermat_q`, `axiom_fermat_p` (`math/modq.rs`).
- arkworks: the groups `G_1`, `G_2`, `G_T`, the pairing, the MSMs, the generator
  multiplications, and the (de)serialization of group elements. The exponent model replaces them.
- SHAKE256: `H_seed` (the matrix of the forms, as a random oracle) and `H_key`.
- rayon: the parallel loops of `praxis`.
- The `praxis` glue: `vbridge` copies the Montgomery limbs of `Fr`, and `scheme.rs`, `weights.rs`,
  `qap.rs`, `domain.rs`, `ring.rs`, `io.rs`, `stream.rs`, `backend.rs` call the verified functions.
  The glue is not verified. `e2e.rs` checks the same composition over exponents.
- Timing: constant-time behavior is not verified.
- The Verus toolchain and Z3.

## Correctness of the scheme (`proofs/`, W6)

The statements are in `proofs/theorems.rs`. They hold for every `SpecParams`
with `lean_valid(p)` and `beta_laws(p)`, every valid QAP (`valid_qap`), and
forms of length `N + 1` (`forms_ok`; `lemma_forms_of_ok` shows it for `forms_of`).

- `theorem_mask_identity`: the honest stack satisfies the ties (`ties`), and the
  masks' term equals `pi` times the tie and cross cancellation term at `ups` (Eq. (7)).
- `theorem_honest_combination` (Lemma 5.4): for a witness with the quotients of
  Eq. (4) (`has_quot`) and valid coins, `lambda = xi_key kappa + r(x) psi`,
  `psi = y(x) sum_c xi_c gamma_c`, and the alpha copies are `alpha` times these.
- `theorem_search_range` (Lemma 5.5): `|r(x) - c_x| <= B` for the centered sampler.
- `theorem_correctness`, `theorem_correctness_sampler` (Theorem 5.6): `dec_key_exp`
  returns `Some(kappa)` if `xi_key(x) != 0`, and `None` otherwise.
- `theorem_correctness_rust`: `rust_dec_key_exp` returns `Some(kappa)` if
  `|r(x) - c_x| <= cap` for the cap of `is_search_cap`.
- These four theorems take `has_quot` as a hypothesis; `proofs/full.rs` removes it.

Closed (W6): the hypothesis `has_quot` and the cancellation.

- `proofs/full.rs`: `lemma_has_quot` gives `has_quot(p, dm, x)` for every witness and every
  valid QAP `dm` on the Rust points (`dm.pts == q.pts(s)`, `q.wf()`). It uses W4's
  `lemma_witness_quotients`; `lemma_shape_bridge` moves the QAP predicates between
  parameters of the same shape, and `lemma_quot_transfer` moves the quotients between
  valid QAPs on the same points (the interpolants agree up to `peq`).
- `theorem_correctness_full`, `theorem_correctness_full_rust`: Theorem 5.6 without `has_quot`.
- `proofs/canc.rs`: `theorem_cancel_exact` (`cancel_exact(p, hxi(p, v, x), z_of(p, v, x))` for
  every `x`: the Rust tie numerators `x0_num` are the scalar tie polynomials `tau` of the honest
  stack, and the honest stack satisfies the ties). `lemma_cancellation_some` states it for
  every `z` of length `n`. `lemma_x0_tie_quot` and `lemma_cross_poly_rust` connect Rust's
  `x0` and `x_cross` to Lean's `tie_quot` and `cross_poly`:
  `tie_quot(a)(e, i) = x_i x0(a)[e]`, `cross_poly(g)(e, i) = x_i x_cross(lean_cross_to_rust(g))[e]`.
- `proofs/quniq.rs`: `lemma_quot_unique` (the solutions of Eq. (4) are unique up to `peq`).
- `proofs/comb.rs` (with `comb_main.rs`, `comb_quo.rs`, `comb_canc.rs`): `theorem_rust_comb`
  (alignment item D18). Rust's factored `Comb` (`rc_lambda`, `rc_psi`, with the quotients of any
  solution of Eq. (4), Rust's `xi`, and Rust's `b_w_scalars`) equals Lean's `lambda` and `psi`
  for every ciphertext `ct`.

Field identities use reflection (`proofs/field.rs`): an expression tree has a
field value and an integer value, and they agree mod q. Large identities are
split into small steps, because `nonlinear_arith` fails on sums with many variables.

## Trusted items

| Item | File | Why trusted |
|---|---|---|
| `axiom_fermat_q`, `axiom_fermat_p` | `math/modq.rs` | Fermat's little theorem for the primes q and p. |

## Status of external bodies

| Function | File | Milestone that proves it |
|---|---|---|
| (none) | | |

W2 proved every body in `field/`:

- `field/limbs.rs`: `add_mod`, `sub_mod`, `reduce_once`, and `mont_mul` (CIOS).
  The invariant of the outer loop of `mont_mul` is `2^{64 i} t == a (b mod 2^{64 i}) + K m` and `t < 2m`.
- `field/fr.rs`, `field/fq.rs`: all field operations. `pow` uses the invariant `acc == a^(bits of e above the next bit)`.
- `field/recode.rs`: `recode` gives signed digits in `[-8, 8]` with `sum_i d_i 16^i == lval(l)`.
- `math/powlemmas.rs`: general lemmas on `a^e mod m` and on the bits of a limb.
