# Spec alignment (milestone W1)

The module `src/spec/` transcribes the Lean definitions of
[praxis-lean](https://github.com/psivesely/praxis-lean) into Verus spec
functions. This file maps each spec item to Lean, to the paper, and to the
Rust code in `crates/praxis/src/`. The last section lists the semantic
differences between Lean and Rust.

Conventions:

- Lean paths are under `Praxis/`. Rust paths are under `crates/praxis/src/`.
- "Paper" names the item in the paper (Figures 9 and 10 are Appendix A).
- "—" means no difference. "D*n*" points to item *n* of "Differences to close".
- Parameters are generic (`SpecParams`). Lean fixes them to `Params.main`; `table4()` gives these values.
- Field values are taken mod `Q()`. The ciphertext is modelled by its exponents, as Lean's `expGroups`.

## `spec/alg.rs`: helpers

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `Mat` | `Algebra.Mat` (Algebra/Definitions/Relation.lean) | matrix with `N+1` columns | `Vec<Vec<Fr>>` (tests) | — |
| `finv` | `Inv (ZMod q)` (Mathlib) | inverse in `F_q` | `Field::inverse` | Lean and spec give `0⁻¹ = 0`; Rust returns `None` and the callers `unwrap` on nonzero values. |
| `fdiv` | `HDiv (ZMod q)` | division | `a * b.inverse()` | as `finv` |
| `fprod` | `Finset.prod` | product | `iter().product()` | — |
| `isum` | `Finset.sum` over `ℤ` | integer sum | `u128`/`i128` sums | Rust sums in `u128`; no overflow at `rust_valid` (B < 2^126). |
| `dot` | `Algebra.dot` (Algebra/Definitions/Relation.lean) | `<u, x>` | `LinComb::eval_bool` | — |
| `vzero`, `unit_vec`, `e0` | `0`, `Pi.single`, `Algebra.e0` (Algebra/Definitions/Stack.lean) | `e_0` | `LinComb::unit(0)` | — |
| `vscale`, `vadd`, `vsub`, `mat_mulvec` | `•`, `+`, `-`, `Matrix.mulVec` | vector algebra | loops | — |
| `max_len`, `padd`, `psub`, `pneg`, `pscale`, `peq` | `Polynomial` `+`, `-`, `C c *`, `=` | polynomial algebra | loops on `Vec<Fr>` | Spec `peq` ignores trailing zeros, as `Polynomial` equality. |
| `x_minus`, `vanish` | `X - C r`, `∏ p ∈ s, (X - C p)` | vanishing polynomials | `BitRevDomain::vanishing_coeffs` | Spec multiplies in sequence order; the product is the same. |
| `distinct`, `has_order` | `Function.Injective`, `orderOf` | distinct points, order | — | — |

## `spec/params.rs`: parameters

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `SpecParams` | `Params` (Params.lean) | Table 4 | `params::Params` | Field map in the doc comment. Lean also has `labelBits`, `nameBits`, `reserved`, `seedBits`, `messageBits`, `theta`, `eta`; Rust has `seed_bytes`, `shape`, `log_h`. D2, D13. |
| `table4` | `Params.main` (Params.lean, Constants.lean) | Table 4 | `Preset::lambda100` with shape `(391693, 1694, 2047)` | `omega` = Lean `beta` = `5^((q-1)/4608)` (checked outside Verus). D2. |
| `m` | `Params.m` | `n/2` | `n / 2` | — |
| `d_pts` | `Params.D` (`D_eq`) | `D = N + 2 + nu n_c` (Def. 4.6) | `Params::d` | — |
| `products_max` | `Params.productsMax` | `F_max` bound | none (`shape.max_products < nu`) | D13 |
| `e1p` | `Params.E1p` | `Delta' / nu` | `delta2 / nu` | — |
| `t_bound` | `Params.tBound` | `B = (N+1)(g+1)` (Sec. 5.2) | `Params::search_bound` | — |
| `n_legs`, `n_cells` | `legCount`, `cellCount` (Published.lean) | `3 K2`, `3n/2` | `Params::n_legs`, `Params::n_cells` | — |
| `beta_laws` | `BetaLaws` (Kummer.lean) | `omega = c0^((q-1)/n)` (Sec. 5.1) | `Params::new` (`omega = c0.pow(e)`) | — |
| `is_prime`, `kummer_irreducible` | `KummerIrreducible` (Kummer.lean, KummerIrr.lean) | `T^n - c0` irreducible | `prime_factors` loop in `Params::new` | Lean proves it for `Params.main` only; Rust checks it at run time. |
| `lean_valid` | `Params.Valid` (Params.lean) | conditions of Sec. 5 | — | D13 |
| `is_pow2`, `clog2`, `log_h` | — | `|H| = 2^ceil(log2 D)` (Sec. 4.4) | `next_power_of_two`, `Params::log_h` | Lean has no domain `H` (D3). |
| `rust_valid` | — | — | `Params::new` | D13 |
| `lemma_table4_arith` | the `decide` facts on `Params.main` | Table 4 | `params_exec::lemma_derive_table4` | — |

## `spec/grid.rs`: legs and cells

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `KIND_E`, `KIND_O`, `KIND_V` | `LegKind` (Grid.lean) | kinds E, O, V | `KIND_E`, `KIND_O`, `KIND_V` | — |
| `LLeg`, `LCell`, `leg_wf`, `cell_wf` | `Leg`, `Cell` (Grid.lean) | legs, copies `c = (k1, leg)` (Sec. 5.1) | `usize` ids | D10 |
| `kind_base` | `LegKind.base` (Grid.lean) | `+1` for O | `usize::from(kind == KIND_O)` | — |
| `leg_exp` | `legExp` (Grid.lean) | `k_leg` | `Grid::k_leg` | — |
| `cell_exp` | `cellExp` (Grid.lean) | `k_c = 2 k1 + k_leg` | `Grid::k_c` | — |
| `is_u_cell` | `IsUCell` (Grid.lean) | copies of `U` | `Grid::is_u` | — |
| `is_key_cell`, `key_cell` | `IsKeyCell`, `keyCell` (Grid.lean) | `c_key` | cell id 0 | — |
| `leg_id`, `leg_of_id` | position in `legList` (Published.lean) | — | leg id `kind K2 + k2`, `Grid::kind` | Same order in Lean and Rust. |
| `lean_cell_id`, `lean_cell_of_id` | position in `cellList` (Published.lean) | — | — | Lean order: `k1` first. D10 |
| `rust_kind`, `rust_k_leg`, `rust_cell`, `rust_split_k1`, `rust_split_leg`, `rust_k_c`, `rust_is_u` | — | — | `Grid::kind`, `k_leg`, `cell`, `split`, `k_c`, `is_u` | Rust order: leg first. D10 |
| `rust_cell_of`, `cell_of_rust` | — | — | `Grid::cell`, `Grid::split` | The map between the layouts. |
| `lemma_leg_id_bij`, `lemma_rust_cell_bij`, `lemma_lean_cell_bij` | — | — | test `every_copy_is_one_cell` | Proved: both layouts are bijections; the map keeps `k_c`, the kind, and the key cell. |

## `spec/ext.rs`: the extension field and the weights

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `raw_mul_at` | `rawMul` (Kummer.lean) | product before reduction | `Ext::mul_full` (`pmul`) | Lean sums over `Fin n`; Rust uses the input lengths. Same for length-`n` inputs. |
| `reduce_p` | `reduceP` (Kummer.lean) | reduction mod `P(T)` | `Ext::reduce` | Lean folds two chunks; Rust folds all. D16 |
| `quot_p` | `quotP` (Kummer.lean) | quotient by `P` | `Ext::div_exact_p` | — |
| `frob`, `sigma` | `frob`, `sigma` (Kummer.lean) | `sigma^j(a)(T) = a(omega^j T)` | `Ext::sigma` | — |
| `kmul` | `kmul` (Kummer.lean) | product in `F_{q^n}` | `Ext::mul` | D16 |
| `kummer_poly` | `KummerPoly` (Kummer.lean) | `P(T) = T^n - c0` | `p` in test `exact_division` | — |
| `ext_reduce`, `ext_mul` | — | — | `Ext::reduce`, `Ext::mul` | D16 |
| `subst_scale`, `rust_sigma` | `frob x 1` | `a(xT)` | `Ext::subst_scale`, `Ext::sigma` | — |
| `div_p_quot`, `div_p_exact` | `quotP`, `reduceP ... = 0` | exact division by `P` (Eq. (6)) | `Ext::div_exact_p` | — |
| `u_elem`, `v_elem` | `Uw`, `Vw` as elements (Kummer.lean) | `U = z sigma^(n/2-1)(z)`, `V = z sigma^(n/2)(z)` | `weights::weights` | — |
| `uw`, `vw` | `Uw`, `Vw` (Kummer.lean) | coefficients of `U`, `V` | `u[k]`, `v[2j]` | — |
| `cell_weight` | `cellWeight`, `weight` (Grid.lean) | `xi_c(w)` | `weights::xi` | — |
| `w_key`, `lemma_key_weight` | `wKey` (Grid.lean) | `xi_key(w) = U_0` | `xi[0]` | Proved: the key cell has weight `U_0`, and Rust cell 0 is a `U` cell with `k_c = 0`. |
| `rust_u`, `rust_v`, `rust_xi` | — | — | `weights::weights`, `weights::xi` | — |

## `spec/forms.rs`: the forms

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `FormMat` | `FormMatrix` (Forms.lean) | matrix `M` (Def. 5.1) | `ring::Matrix` | Index map: Lean `(rho, None)` is Rust `(rho+1, 0)`; Lean `(rho, Some j)` is Rust `(rho+1, j+1)`. D11 |
| `Forms` | `Fin n → Vec` | `(phi_e)_e` | not stored | — |
| `rust_entry` | — | `M_{i,j} = H_seed(seed, i, j)` | `Matrix::entry`, `Matrix::from_seed` | D11 |
| `rq_coeff` | `rqCoeff` (Forms.lean) | coefficients in `R_q` | slice index | — |
| `rq_mul` | `rqMul` (Forms.lean) | product in `R_q = F_q[Y]/(Y^d+1)` | negacyclic loop in `forms_eval` | — |
| `slot_poly` | `slotPoly` (Forms.lean) | `w_hat_j` (Def. 5.1) | `idx = (j-1) d + t + 1` | Rust `j` is Lean `j + 1`. |
| `phi` | `phi` (Forms.lean) | `phi_e` (Def. 5.1) | `Matrix::forms_eval` | — |
| `form_vec`, `forms_of` | `formVec` (Forms.lean), `formsOf` (Enc.lean) | `Forms(M)` (Fig. 9, Line 1) | not stored | — |
| `z_of` | `zOf` (Kummer.lean) | `z(w) = sum_e phi_e(w) T^e` | `Matrix::forms_eval` | — |
| `z_w` | `phi A e x` | `z(w)` | `Matrix::forms_eval`, `forms_eval_bool` | Proved (W5, `math/bridge.rs`): `zforms == z_w` (`lemma_zforms_z_w`) and `z_w == z_of (forms_of A)` (`lemma_z_w_z_of`). |
| `lam` | `lam` (Kummer.lean) | `z[x] = sum_e x^e phi_e` (Fig. 9, Line 6) | `Matrix::forms_subst` | — |
| `weight`, `w_key_of` | `weight`, `wKey` (Grid.lean) | `xi_c(w)`, `xi_key(w)` | `xi`, `xi[0]` | — |

## `spec/ties.rs`: stacks and the tie polynomials

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `Stack`, `VPoly`, `MPoly` | `Stack` (Stack.lean), `ℕ → Vec`, `KPoly Mat n` | stack `W` | — | — |
| `cell_sum` | `∑ c : Cell P` | sum over `C` | `for c in 0..n_cells` | Spec runs over Lean's `cellList` order. |
| `mat_zero` | `0` | — | — | — |
| `stack_u`, `stack_v` | `stackU`, `stackV` (Stack.lean) | `W_U`, `W_V` (Sec. 5.1) | `u`, `v` in `cancellation` (honest only) | — |
| `poly_u`, `poly_v` | `polyU`, `polyV` (Stack.lean) | `W_U(T)`, `W_V(T)` | `u`, `v` | — |
| `sigma_forms`, `sigma_mpoly` | `sigma P s` on `Vec`, `Mat` | `sigma^j` | `Ext::subst_scale` | — |
| `raw_mul_mv`, `vpoly_sub` | `rawMulMV` (Stack.lean), `-` | product before reduction | `Ext::mul_full` | Rust contracts with `w` first (D18). |
| `tie_poly` | `tiePoly` (Stack.lean) | `t_1, t_2, t_3` (Eq. (5)) | numerators in `cancellation` | D18 |
| `ties` | `Ties` (Stack.lean) | the ties (Sec. 5.1) | `cancellation` returns `Some` | — |
| `tie_quot` | `tieQuot` (Stack.lean) | `x^0_a` (Eq. (6)) | `Cancellation::x0` | D18 |
| `honest_stack` | `honestStack` (Stack.lean) | `W_c = xi_c(w) w w^T` | implicit | — |
| `key_coeff` | `keyCoeff` (Stack.lean) | corner `W_{c_key,00}` | — | — |
| `shift_lam` | `shiftLam` (Dec.lean) | `T^k (W v)(aT)` | `Ext::subst_scale`, `mul_full` | — |
| `cell_theta`, `cell_beta_leg` | `cellTheta`, `cellBetaLeg` (Dec.lean) | `omega^(2k1)`, `(-omega)^k_leg` | `w2k1`, `(-w).pow(k_leg)` | — |
| `cross_sum`, `cross_poly` | `crossPoly` (Dec.lean) | `x^±_a` (Eq. (6)) | `Cancellation::cross` | Order differs (D9); Rust contracts with `w` (D18). |

## `spec/cancel.rs`: cancellation polynomials, Rust form

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `rust_grid_sum`, `cu`, `cv`, `cu1`, `cv1`, `cu2` | `polyU`, `polyV` of `honestStack` (scaled) | `U_w, V_w, U'_w, V'_w, U''_w` (App. B.1) | `u, v, u1, v1, u2` in `cancellation` | Scalars, not matrices (D18). |
| `z_minus`, `z_circ`, `z_plus` | `sigma^(m-1)`, `sigma^m`, `sigma^(m+1)` of `z` | `z^-_w, z^o_w, z^+_w` | `z_m, z_o, z_p` | — |
| `x0_num`, `x0`, `cancel_exact` | `tiePoly`, `tieQuot`, `Ties` of `honestStack` | `x^0_a` (Eq. (6)), Lemma 5.4 | `cancellation`, `div_exact_p` | D18 |
| `x_cross` | `crossPoly` of `honestStack` | `x^±_a` (Eq. (6)) | `Cancellation::cross` | D9, D18 |
| `rust_cross_to_lean`, `lean_cross_to_rust`, `lemma_cross_perm` | `CrossIdx` (Published.lean) | the set `ℐ` | `weights::CROSS` | Proved: the two orders are inverse permutations. D9 |
| `b_w_scalars` | `Q`, `X` of `lambdaCoeffs` | `B_w` (Fig. 10, Comb) | `b_w_scalars` in `decrypt_from` | D18 |

## `spec/qap.rs`: the QAP

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `SpecGate`, `SpecSystem` | `Algebra.Gate`, `Relation` (Relation.lean) | a BQS (Sec. 4.1) | `praxis_bqs::Constraint`, `System` | Rust forms are sparse; Lean forms are dense (Lean `sparseOf` maps them). |
| `in_shape` | `InShape` (Relation.lean) | shape `(N, n_c, F_max)` | `Shape` | D13 |
| `is_witness` | `Algebra.Sat` (Algebra/Definitions/Relation.lean) | witness | `System::is_witness` | D12 |
| `QapIndex` | `QAPIndex` (QAP.lean) | points `d_i`, `rho`, `p_{t,f}`, `p'_t` | positions | D3 |
| `RowPoints` | `RowPoints` (Domain.lean) | evaluation points (Def. 4.6) | `Qap` + `BitRevDomain` | D3 |
| `gate_point`, `point`, `qap_index_of`, `point_seq` | `RowPoints.gatePoint`, `RowPoints.point` (Domain.lean) | `delta_t mu^j` | `BitRevDomain::elem` | D3 |
| `place_ok` | the type `Fin U ≃ Option (Fin productsMax)` | roles in a coset | `pos_prod` | D3 |
| `admissible` | `RowPoints.Admissible` (Domain.lean) | admissible points (Def. 4.6) | the bit-reversed domain | D3 |
| `z0_poly` | `z0Poly`, `RowPoints.Z0` (QAP.lean, Domain.lean) | `Z_0` | `Qap::z0` | Rust evaluates; spec has coefficients. |
| `z_poly` | `zPoly`, `RowPoints.Z` | `Z` | `Qap::z`, `Qap::z_p` | Lean takes the image set minus `rho`; equal under `admissible`. |
| `gate_vals`, `a_val`, `b_val`, `a_vals`, `b_vals`, `lrho_vals` | `gateVals` (QAP.lean), `aVal`, `bVal` (Domain.lean) | the table of Def. 4.6 | `Qap::ab_at`, `Qap::witness_values` | D3 |
| `is_interp`, `interp` | `Lagrange.interpolate`, `ValidQAP` eval fields | interpolation through the values | `BitRevDomain::interpolate_prefix`, `Qap::lagrange_at` | Spec states it by `peval` constraints. |
| `SpecQap`, `to_qap` | `QAPData` (QAP.lean), `RowPoints.toQAP` (Domain.lean) | `pp` of `Setup` (Fig. 9) | `qap::Qap`, `scheme::setup` | Rust keeps no coefficients of `A_i`, `B_i`. |
| `valid_qap` | `ValidQAP` (QAP.lean) | Def. 4.6 | — | — |
| `z_cell` | `QAPData.zCell` (QAP.lean) | `Z_c` (Fig. 9) | `zc` in `encrypt_into` | — |
| `qap_poly`, `a_x`, `b_x` | `qapPoly`, `Ax`, `Bx` (QAP.lean) | `P_W`, `A_w`, `B_w` (Lemma 4.7) | `witness_polys` | — |
| `allowed_rem` | `AllowedRem` (QAP.lean) | allowed polynomials (Sec. 4.3) | `step_by(nu)` check | — |
| `qap_criterion`, `qap_criterion_at` | `QAPCriterion` (QAP.lean) | Lemma 4.7 (b) | test `criterion_c` | — |
| `cell_quotient`, `cell_quot` | `CellQuotient`, `cellQuot` (QAP.lean) | Eq. (4) per cell | — | — |
| `honest_quotient`, `honest_quot` | `HonestQuotient`, `honestQuot` (QAP.lean) | Eq. (4) | `Qap::witness_polys` | Rust returns `NotWitness` if no quotient exists; Lean takes zeros (D12). |
| `bitrev`, `rust_elem` | — | bit-reversed `H` (Sec. 4.4) | `domain::bitrev`, `BitRevDomain::elem` | D3 |
| `rust_role` | — | — | `pos_prod(t, f)`, `pos_prod(t, F_t)` | D3 |
| `rust_row_points`, `is_domain_gen` | an instance of `RowPoints` | — | `Qap::new`, `BitRevDomain::new` | D3 (closed: `lemma_rust_points_admissible`) |

## `spec/enc.rs`: the exponents of `Enc`

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `SpecCoins` | `Coins`, `ScalarCoin` (Enc.lean) | coins (Fig. 9, Lines 2–4) | `scheme::Coins` | D6, D7 |
| `valid_coins` | `ValidCoins` (Enc.lean) | `tau ∉ P`, units, `eps ≠ -omega^(-2k1)` | loops in `encrypt_into` | — |
| `r_field` | `rField` (Search.lean) | `r` mod q | `Fr::from(u128)` | — |
| `theta_at`, `pi_at` | `thetaAt`, `piAt` (Enc.lean) | `pi_k1` (Fig. 9, Line 5) | `pi_k1` | — |
| `b_of`, `leg_scale_at`, `leg_scale` | `bOf`, `legScaleAt`, `legScale` (Enc.lean) | `s_leg = s_X ups^k_leg` | `s_leg` | — |
| `gamma`, `gamma_key` | `gamma`, `gammaKey` (Enc.lean) | `gamma_c` | `gamma` | — |
| `leg_mask` | `legMask` (Enc.lean) | `theta_leg` (Fig. 9, Line 7) | `theta` in `EncState::h_row` | — |
| `a_tau`, `b_tau` | `(A j).eval tau`, `(B j).eval tau` | `A_j(tau)`, `B_j(tau)` | `Qap::ab_at` | — |
| `h1`, `h2` | `H1`, `H2` (Enc.lean) | `H^leg_j` (Fig. 9, Line 8) | `a`, `b` in `h_row` | — |
| `kappa` | `kappa` (Enc.lean) | `kappa = gamma_c_key L_rho(tau)` | `c.kappa` | — |
| `sector_scale` | `sectorScale` (Enc.lean) | `ct_2^alpha = alpha ct_2` | `mult` in `emit_ct2` | — |
| `cross_val`, `c_tie` | `crossVal`, `cTie` (Enc.lean) | `eta_a eps^iota`, `eta_a` | `b_cross`, `b_tie` loops | D9 |
| `kummer_at_u` | `kummerAtU` (Enc.lean) | `P(ups)` | `p_ups` | — |
| `G1Idx`, `g1_exp` | `G1Idx` (Published.lean), `g1Exp` (Enc.lean) | `ct_1`: `F^k1_i`, `P^quo_k`, `P^rem_k`, `Y_i` | `f0`, `f1`, `p_quo`, `p_rem`, `y` | `TotL1`, `TotL2` are Lean-only (D8). Rust `p_rem` is indexed by `rem_index(k)`; Lean `RP` by `k`. |
| `r1_exp`, `r2_exp` | `r1Exp`, `r2Exp` (Enc.lean) | `Omega^(-1) H^leg_j` | `h0`, `h1` of `h_row` | — |
| `G2Idx`, `g2_exp` | `G2Idx` (Published.lean), `g2Exp` (Enc.lean) | `ct_2`: `H`, `S`, `B^quo`, `B^rem`, `B^0`, `B^iota` | `Ct2` | `TotR1`, `TotR2` are Lean-only (D8). Element order differs (D9, D10). |
| `gt_exp` | `gtExp` (Enc.lean) | `K^alpha = [alpha kappa]_T` | `gt_gen_mul(alpha * kappa)` | — |
| `rust_pi_k1`, `rust_s_leg`, `rust_gamma`, `lemma_rust_gamma_eq` | — | — | `pi_k1`, `s_leg`, `gamma` | Proved: equal to the Lean forms under the cell map. |

## `spec/sampler.rs`: the sampler and the center

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `center_a` | `Algebra.centerA` (Algebra/Definitions/Sampler.lean) | `ceil(N(g+1)/2)` (Def. 5.3) | `c` in `sample_r`, `center` | — |
| `grid_sample_wf` | `GridSample`, `SearchSample` (Sampler.lean, Search.lean) | draws of `D_g` | — | D7 |
| `centered_z` | `centeredZ` (Sampler.lean), `rInt` (Search.lean) | `D_g` (Def. 5.3) | — | D7 |
| `rust_sample_r`, `rust_draws_wf` | — | `D_g` | `sample_r` | D7 |
| `lemma_sampler_map` | — | — | — | Proved: `r_star = 2 + w1`, `r_i = 2 + w2[i-1]` maps Lean draws to Rust draws with the same `r`. |
| `r_of` | `rOf` (Search.lean) | `r(w)` | `rw` in test `sampler_and_center` | — |
| `wt` | the sum in `muX` (Search.lean) | `wt(w)` | `weight` in `decrypt_from` | — |
| `c_x` | `cX`, `muX` (Search.lean) | `c_w` (Sec. 5.2) | `center` | Lean computes `floor` over `ℚ`; spec uses the equal integer form. |
| `rust_center`, `lemma_center_eq` | — | `c_w` | `scheme::center` | Proved: equal to `c_x`. |
| `search_target` | `rOf ... - cX ...` (Proofs/Decryption/Correct.lean) | `t_0 = r(w) - c_w` (Thm. 5.6) | the `t` of `search` | — |

## `spec/dec.rs`: `Comb` and `Dec`

| Verus | Lean | Paper | Rust | Differences |
|---|---|---|---|---|
| `ExpCt`, `enc_exp` | `Ciphertext (expGroups q)`, `encrypt` (Enc.lean, Setting.lean) | `ct` (Fig. 9) | `Ciphertext<Clear>`, `encrypt_into` | Header (seed, masked message) left out (D1, D2). |
| `CombCoeffs` | `CombCoeffs` (Dec.lean) | coefficients of a combination | — | — |
| `pair` | `(expGroups q).pair` (Setting.lean) | `e` | `Backend::pairing_sum` | — |
| `eval_comb` | `evalComb` (Dec.lean) | `Comb` (Fig. 10) | `comb` | Rust factors the sums (D18). |
| `stack_comb` | `stackComb` (Dec.lean) | combination of a stack | — | — |
| `lambda_coeffs`, `lambda` | `lambdaCoeffs` (Dec.lean), `evalComb` of it | `Lambda`, `Lambda^alpha` | `comb(...).0` | D18 |
| `psi` | `psi` (Dec.lean) | `Psi`, `Psi^alpha` | `comb(...).1` | — |
| `solves`, `find_t` | `findT` (Dec.lean) | Fig. 10, Line 9 | — | D4, D5 |
| `dec_key_exp` | `decRef` (Dec.lean) up to `maskMsg` | Fig. 10, Lines 2, 7–11 | `decrypt_from` | D1, D4, D12 |
| `is_search_cap` | — | capped search (Sec. 5.2) | `search_cap` | D4 |
| `rust_search`, `abs` | — | least `|t|` (Fig. 10, Line 9) | `search::search` | D5 |
| `rust_dec_key_exp` | — | Fig. 10 | `decrypt_from` | D4. W6: `e2e::dec_exponents` computes it (D18 closed). |

## W5: the verified scheme algebra (`scheme_alg.rs`, `math/bridge.rs`)

| Verus | Spec | Rust | Notes |
|---|---|---|---|
| `Grid` methods | `rust_kind`, `rust_k_leg`, `rust_cell`, `rust_split_*`, `rust_k_c`, `rust_is_u` | `weights::Grid` | `praxis::weights::Grid` calls them. |
| `weights`, `xi` | `rust_u`, `rust_v`, `u_elem`, `v_elem`, `rust_xi` | `weights::weights`, `weights::xi` | Schoolbook products (no FFT). |
| `cancellation`, `grid_sums`, `z_shifts` | `cancel_exact`, `x0`, `x_cross`, `cu`..`cu2`, `z_circ`, `z_minus`, `z_plus` | `weights::cancellation` | `Some` exactly when `cancel_exact`. Closed (W6): `Some` for the weights of every `z` (`proofs::canc::lemma_cancellation_some`, Lemma 5.4). |
| `sample_r`, `center` | `rust_sample_r`, `rust_center` | `scheme::sample_r`, `scheme::center` | The draws stay in Rust, in the same order. |
| `EncAlg` and its methods | `pi_at`, `leg_scale`, `gamma`, `kappa`, `g1_exp`, `g2_exp`, `r1_exp`, `r2_exp` | `encrypt_into`, `EncState::h_row` | Hold for every `dm`, `v` that the public inputs match (`EncAlg::ok`). |
| `subst_points` | the points `omega^(m-1) ups`, `-ups`, `-omega ups` of `leg_mask` | `forms_subst(-ups / omega)` | Rust now uses `omega^(m-1) ups`; it equals `-ups/omega` as `omega^m = -1`. Same bytes. |
| `f_leg_scalars`, `chunk`, `rem_chunk`, `b_w_scalars` | `rust_cell`, `coef`, `rem_k`, `b_w_scalars` | `decrypt_from` | `rem_k(nu, i) = i + 1 + i / (nu - 1)` is a bijection onto the `k` with `nu` not dividing `k`. |
| `div_exact_p` (`ext.rs`) | `dquot` | `Ext::div_exact_p` | W5 adds `vals(q) == dquot(f, n)` to the ensures. |

No inconsistency in `spec/` showed up in W5. The W5 proofs close the open
notes on `z_w` and item 16. `EncPub::matches` asks `cseq(dm.z)` (it holds for
`to_qap`, a product of linear factors; W6 proves it for `q.spec_qap(s)` in `e2e::lemma_pub_matches`) and `rho == dm.pts.rho mod q`.

## W6: the closed correctness chain (`proofs/`, `e2e.rs`)

| Verus | Spec | Rust | Notes |
|---|---|---|---|
| `lemma_has_quot`, `theorem_correctness_full`, `theorem_correctness_full_rust` | `has_quot`, Theorem 5.6 | `Qap::witness_polys` | `has_quot` is no longer a hypothesis. |
| `theorem_cancel_exact`, `lemma_cancellation_some` | `cancel_exact` | `weights::cancellation` | Lemma 5.4: the divisions by `P(T)` are exact. |
| `lemma_x0_tie_quot`, `lemma_cross_poly_rust` | `tie_quot`, `cross_poly` | `Cancellation::x0`, `cross` | Rust's scalars times `x_i` are Lean's vectors (D18). |
| `lemma_quot_unique` | `honest_quot` | `Qap::witness_polys` | The quotients are unique up to `peq` (D12). |
| `theorem_rust_comb` | `lambda`, `psi` | `comb` | Rust's factored `Comb` (D18). |
| `enc_exponents`, `dec_exponents`, `roundtrip` | `enc_exp`, `rust_dec_key_exp` | `encrypt_into`, `decrypt_from` | Over exponents; see VERIFICATION.md, "Main theorem". |

## Differences to close

Each item states the difference, the side that should change, and why.
"Spec" means this Verus layer; it changes no code.

1. **Key derivation.** Lean derives the key from the name of `[kappa]_T`:
   the unordered pair of the labels of `[kappa]_T` and `[-kappa]_T`
   (`ClassName`, `labelName`, `maskMsg` in Keys.lean). Rust hashes the bytes
   of `K` (`h_key(gt_bytes(K), len)` in kdf.rs). The paper uses `H_key([kappa]_T)`.
   **Change Lean.** Rust follows the paper. The Lean README says the
   formalization predates the paper's derivation, and correctness does not
   depend on it. The spec stops at the exponent of `K` (`dec_key_exp`) and
   treats the key derivation as an opaque function of `K`.

2. **Message and seed lengths.** Lean fixes 256-bit messages and seeds;
   Table 4 has 100. Rust uses a 32-byte (256-bit) seed in `lambda100` and
   messages of any length (`h_key` is an XOF). **Change Rust, at the API
   only:** give the verified path a fixed 32-byte message (a KEM key), and
   keep the 32-byte seed. Then Rust is inside Lean's theorems. Long messages
   should be sent under that key by a symmetric cipher.

3. **QAP point layout.** Lean places gate point `j` of coset `t` at
   `delta_t mu^j` and assigns roles by a permutation `place_t`. Rust puts all
   points in the bit-reversed domain `H` (qap.rs header). With `s = log2 nu`,
   Rust position `t nu + f` holds `delta_t mu^(bitrev_s(f))`, with
   `delta_t = h^(bitrev_(L-s)(t))` and `mu = h^(2^(L-s))`. So Rust is the
   Lean instance `rust_row_points` with `place_t(j) = rust_role(F_t, bitrev_s(j))`.
   **Change neither code; the spec closes it.** Closed in W4:
   `lemma_rust_points_admissible` (`math/qap_pts.rs`) proves
   `admissible(rust_row_points(...))`, and `lemma_point_seq` proves that the
   point at Rust position `lean_pos(k)` is the Lean point `k` (for a gate,
   position `t nu + bitrev_s(j)` holds `gate_point(t, j)`).

4. **Search cap.** Rust searches `|t| <= min(B, ceil(10 g sqrt(N+4)))`
   (`search_cap`); Lean's `findT` scans all of `[-B, B]`. The paper allows a
   cap and adds its failure probability (Hoeffding: at most `2 exp(-800)`) to
   the error. Rust also computes the cap in `f64`, so the exact value is not
   specified. **Change Rust:** compute the cap with an integer square root,
   so that `is_search_cap` fixes it. **Change the spec:** the
   Verus correctness statement assumes `|r(w) - c_w| <= cap`; the probability
   bound stays a paper result. Lean keeps the uncapped search. Closed (W6):
   `theorem_correctness_full_rust` and `e2e::roundtrip` assume `|r(w) - c_w| <= cap`.

5. **Search order.** Lean returns the least `t` in `[-B, B]`; Rust returns
   the `t` of least `|t|`. When `Psi != 0`, `2B + 1 < q` makes the solution
   unique, so both return it. When `Psi = 0`, both return 0 if `H' = 0` and
   fail otherwise. **Change neither;** the spec proves the agreement later.

6. **Coin names.** Lean: `c.1` (y), `rField c.2.1` (r), `tau`, `Om12`, `Om22`,
   `alpha`, `pi`, `bE`, `bO`, `bV`, `u`, `zeta`, `zeta'`, `zeta4`, `c1`, `c2`,
   `c3`, `eps`. Rust: `y`, `r`, `tau`, `o12`, `o22`, `alpha`, `pi`, `s_x[0..3]`,
   `ups`, `zeta[0..3]`, `eta[0..3]`, `eps`. Paper: `y, r, τ, Ω12, Ω22, α, π,
   s_E, s_O, s_V, υ, ζ, ζ′, ζ″, η1, η2, η3, ε`. **The spec uses the paper's
   names** (`SpecCoins` lists the map). Optionally rename Lean's `u`, `zeta4`,
   `c1..c3` to `ups`, `zeta''`, `eta1..3`; it is cosmetic.

7. **Sampler encoding.** Lean draws `(w1, w2) ∈ Fin g × (Fin N → Fin g)`
   and sets `r_i = 2 + w2[i-1]`, `r_star = 2 + w1`. Rust draws `r_i` and
   `r_star` directly from `[2, g+1]` (`gen_range`) and keeps `r` in `u128`.
   The map is a bijection that keeps `r` (`lemma_sampler_map`), so the laws
   are equal if `gen_range` is uniform. Rust also draws `r` before `y` and
   `tau`; the order of independent draws does not matter. **Change neither.**

8. **Totals in the ciphertext.** Lean publishes `totL1`, `totL2` in `G_1`
   and `totR1`, `totR2` in `G_2` (sums over `i` of the factors). Figure 9 and
   Rust do not. They are sums of published elements, so they change neither
   correctness nor security. **Change Lean** (drop them) to match the paper,
   or keep them and let the spec compare Rust's ciphertext with Lean's
   ciphertext minus the totals. Rust should not add them.

9. **Order of the cross bases.** Lean's `CrossIdx` is `c1eps, c2eps, c3eps,
   c2div, c3div`; Rust's `CROSS` is `(1,+), (2,+), (2,-), (3,+), (3,-)`, that is
   `c1eps, c2eps, c2div, c3eps, c3div`. Only the serialization differs.
   **Change neither;** the spec maps them (`rust_cross_to_lean`, `lemma_cross_perm`).

10. **Order of the cells.** Lean's `cellList` puts `k1` first
    (`k1 (3 K2) + leg`); Rust's cell id puts the leg first (`leg K1 + k1`).
    This changes the order of `B^quo` and `B^rem` in the ciphertext and of
    `xi`. **Change neither;** the spec maps them (`lemma_rust_cell_bij`,
    `lemma_lean_cell_bij`). The leg order is the same on both sides.

11. **The seed oracle.** Lean's `H_seed` is a uniform function from a seed
    and `(row, Option col)` to `R_q`. Rust computes `H_seed(seed, i, j)` with
    SHAKE256, a domain tag, and 48 bytes reduced mod `q` for each coefficient
    (bias below `2^-130`). **Change neither.** This is the random-oracle
    model; the spec treats `FormMat` as an arbitrary function. The index map
    is `rust_entry`.

12. **Inputs of `Dec`.** Lean's `decRef` takes any field vector `x`, does not
    check that `x` is a witness, and uses zero quotients when Eq. (4) has no
    solution. Rust requires a Boolean `w` with `w_0 = 1`, checks
    `is_witness`, and fails with `NotWitness` when a division is not exact.
    For a witness both compute the same value. **Change neither;** the
    correctness statements assume a witness. W6: `e2e::dec_exponents` returns `None`
    for a `w` that is no witness, and `lemma_quot_unique` shows that the quotients of
    Eq. (4) are unique up to `peq`, so Rust's quotients and Lean's `honestQuot` give the same `Lambda`.

13. **Parameter conditions.** Lean's `Params.Valid` requires `g` odd and
    `U = productsMax + 1`. Rust accepts any `g >= 1` (the toy preset has
    `g = 1000`) and sets `nu` to the next power of two above `F_max`. Rust
    adds `J Delta <= D + n`, `n <= D`, `B < 2^126` (stronger than
    `2B + 1 < q`), `d_R` a power of two, `log_h <= 28`, and the
    irreducibility of `T^n - c0`. The `nu` difference closes by setting Lean's
    `productsMax = nu - 1` (`products_max`). **Change Rust:** reject even `g`
    in `Params::new` and use an odd `g` in the toy presets, so that every Rust
    instance meets `lean_valid`. The extra Rust checks are harmless.

14. **Fixed parameters in Lean.** Lean proves correctness and extraction at
    `Params.main` only. Rust and the spec are generic. **Change neither.**
    The Verus proofs hold for every `SpecParams` that meets `lean_valid` and
    `rust_valid`; at other parameters they rest on the paper, not on Lean.

15. **Mask length.** Lean masks a 256-bit message with `kdf : ClassName → Msg`.
    Rust stretches `H_key` to the message length. With D2 closed, both mask
    256 bits. **Covered by D1 and D2.**

16. **Reduction mod `P(T)`.** Lean's `reduceP` folds two chunks
    (`p_e + c0 p_{e+n}`), which is exact only for degree below `2n`. Rust's
    `Ext::reduce` folds all chunks with `c0^m`. Every product has degree at
    most `2n - 2`, so they agree. **Change neither.** Closed (W5):
    `lemma_emul_kmul` proves `emul == kmul` for inputs of length `n`, and
    `lemma_emul_ext_mul` proves `emul == ext_mul` (`math/bridge.rs`).

17. **Draw of `tau`.** Lean excludes `tau` in the point set; Rust redraws
    while `Z_P(tau) = 0`, where `Z_P` vanishes exactly on the `D` points. Same
    set. **Change neither.**

18. **Rank-one factoring in Rust.** For the honest stack, Lean's
    `tieQuot` and `crossPoly` are vectors `x · (scalar)`, paired with each
    `Y_i`. Rust keeps only the scalars (`b_w_scalars`, from `z(w)`) and
    pairs them once with `Y_w = sum_i w_i Y_i`. Rust also sums the quotient
    and remainder terms into `P^{key,j}_w`, `P^{oth,j}_w`, `P^{rem,j}_w` first.
    Both give the same `Lambda` by bilinearity. **Change neither.** Closed (W6):
    `proofs::comb::theorem_rust_comb` proves Rust's factored `Comb` (`rc_lambda`, `rc_psi`)
    equal to `lambda` and `psi`, and `e2e.rs` computes it over exponents.
