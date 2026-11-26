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
| `cancellation(prm, xi, z)` | `Some` exactly when `cancel_exact`; then `x0[a] == x0(a + 1)`, `cross[i] == x_cross(i)` |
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

`cancellation` returns `None` exactly when a division by `P(T)` is not exact. The proof that
`cancel_exact` holds for the weights of every `z` (Lemma 5.4) is not done here.

`praxis::weights` and the scalar parts of `praxis::scheme` call these functions
(`praxis::vbridge` copies the Montgomery limbs). The ciphertext bytes are unchanged.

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

Open: `has_quot` (the quotients of Eq. (4) exist for a witness) is a hypothesis.
It is Lemma 4.7 (QAP criterion), a later milestone.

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
