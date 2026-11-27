# praxis-groth16: the BN254 Groth16 verifier as a BQS

This crate encodes the Groth16 verifier as a Boolean quadratic system
(BQS, Definition 4.1 of the paper). The verifying key and the public
inputs are fixed. The unknowns are the bits of a proof `(A, B, C)` and the
bits of the intermediate values of the verifier. The paper does not give
the encoding. This document gives our encoding and its soundness argument.

## 1. Notation

- `p`: the BN254 base field modulus (254 bits). `F_p = ark_bn254::Fq`.
- `q = r`: the BN254 group order and scalar field modulus. `F_q = Fr`.
  The BQS is over `F_q`. Note that `p > q`.
- `E: y^2 = x^3 + 3` over `F_p`. `G1 = E(F_p)`, of prime order `r`.
- `E': y^2 = x^3 + b'` over `F_p2` with `b' = 3 / xi`, `xi = 9 + u`.
  `G2` is the subgroup of order `r` of `E'(F_p2)`.
- `F_p6 = F_p2[v]/(v^3 - xi)` and `F_p12 = F_p6[w]/(w^2 - v)` (the
  arkworks tower). Coordinate `2b + c` of `F_p6` is `c_b.c_c`.
- `x = 4965661367192848881`, the BN parameter. `t - 1 = 6x^2 = p - r`.
- `lambda = 6x + 2 + p - p^2 + p^3`. The code asserts `r | lambda`.

## 2. From `F_p` relations to BQS constraints

### 2.1 Variables

Each `F_p` variable `X` has 254 unknown bits `x_0..x_253`. Its value is
the integer `X = sum_s 2^s x_s` in `[0, 2^254)`. The value need not be
below `p`. Every check is modulo `p`. `decode` reduces each coordinate
modulo `p`.

### 2.2 Relations

A relation is a quadratic form over `F_p` in the variables:

    R = sum_(L, R') g_(L,R') X_L X_R' + sum_a g_a X_a + g_0 = 0 (mod p).

The builder (`builder.rs`) groups the quadratic terms by the left factor
`X_L`. It splits `X_L` into limbs of `LIMB = 8` bits:
`X_L = sum_l 2^(8 l) A_l`. Let `[g 2^e]` be the representative of
`g 2^e mod p` in `[0, p)`. Define the integer

    S = sum_(L, l) A_l * ( sum_(R', s) [g_(L,R') 2^(8 l + s)] y_(R',s) )
        + sum_(a, s) [g_a 2^s] x_(a,s) + [g_0].

Each limb `A_l` times its parenthesis is one BQS product. Then
`S = R (mod p)`, and `0 <= S <= S_max`, where `S_max` is the sum of the
largest values of all terms (a limb is at most `2^8 - 1`, a bit at most
1, a representative at most `p - 1`).

### 2.3 One constraint per relation (mod q)

The prover gives the carry `k = S / p` in `K = bitlen(floor(S_max / p))`
bits. Let `E = S - k p`. The constraint `E = 0` in `F_q` holds exactly
when `q | E`. Let `E_abs = max(S_max, (2^K - 1) p)`. Then `|E| <= E_abs`,
so `E = l q` with `|l| <= Lambda := floor(E_abs / q)`.

This constraint alone is not sound. Example: set the product to
`z' = x y - q (mod p)`. Then `S = k p + q` for some `k`, and `E = q`. This
cheat satisfies the mod-q constraint. The group constraint rejects it
(`theorem_group_sound`, section 9).

### 2.4 One constraint per group of relations (mod M)

Consecutive relations `i = 0..n-1` form a group. Relation `i` gets the
shift `s_i`: `s_0 = 0` and `s_(i+1) = s_i + bitlen(Lambda_i)`. So
`2^(s_(i+1) - s_i) > Lambda_i`. Let `P_max = sum_i 2^(s_i) Lambda_i` and
`M = 2^mu` with `mu = bitlen(2 P_max)`, so `M > 2 P_max`.

The group constraint replaces each constant `c` of relation `i` by
`(2^(s_i) c) mod M`, and the carry term `-k_i p` by
`sum_t k_(i,t) ((-2^(s_i + t) p) mod M)`. Call the sum `G`. Then
`G = sum_i 2^(s_i) E_i (mod M)`. The prover gives `j` in `J` bits, and
the constraint reads `G - j M = 0` in `F_q`. Products of different
relations with the same left limb share one BQS product.

Bounds (the builder checks each one with the Verus-verified checkers
`group_params` and `rel_check` of `praxis-vcore`, see section 9):

- (B1) `0 <= G <= G_max := em (M - 1)`, where `em` counts all terms of
  the group (each residue is at most `M - 1`).
- (B2) `G_max < q` and `(2^J - 1) M < q`.

Lemma 1. If the mod-q constraint of each relation and the group
constraint hold, then `R_i(X) = 0 (mod p)` for each relation `i`.

Proof. By 2.3, `E_i = l_i q` with `|l_i| <= Lambda_i`. By (B1) and (B2),
`|G - j M| < q`. The constraint gives `G - j M = 0 (mod q)`, so
`G = j M` over the integers, and `sum_i 2^(s_i) E_i = 0 (mod M)`. So
`q P = 0 (mod M)` with `P = sum_i 2^(s_i) l_i`. As `q` is odd and `M` is
a power of 2, `P = 0 (mod M)`. As `|P| <= P_max < M / 2`, `P = 0`. Now
`l_0 = -sum_(i >= 1) 2^(s_i) l_i` is a multiple of `2^(s_1)`, and
`|l_0| <= Lambda_0 < 2^(s_1)`. So `l_0 = 0`. The same step gives
`l_1 = 0`, and so on. So every `E_i = 0`, `S_i = k_i p`, and
`R_i = S_i = 0 (mod p)`.

The builder adds a relation to the open group while (B2) holds. A group
holds about 8 to 9 relations. Each relation costs about 24 bits of `k`,
and each group about 28 bits of `j`.

## 3. The verifier circuit

Arkworks accepts a proof exactly when

    e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta),   L = IC_0 + sum_i x_i IC_i.

Let `f(P, Q)` be the optimal ate Miller loop with affine lines
(`native::miller`). The test `miller_matches_arkworks_pairing` checks
`FE(f(P, Q)) = e(P, Q)`, with `FE` the final exponentiation. The encoder
computes `g0 = f(-alpha, beta) f(-L, gamma)` at setup. The verifier
accepts exactly when `X := f(A, B) f(C, -delta) g0` is an `r`-th power
in `F_p12^*`.

### 3.1 Classes modulo `F_p6^*`

`(p^12 - 1) / r` is a multiple of `p^6 - 1` (because `r | p^6 + 1`). So
every element of `F_p6^*` is an `r`-th power, and `X` is an `r`-th power
exactly when `X s` is one, for any `s` in `F_p6^*`. The circuit works in
the quotient group `Q = F_p12^* / F_p6^*`. An element `h0 + h1 w` with
`h1 != 0` has the class of `tau + w`, `tau = h0 / h1`. A class costs 6
`F_p` variables (an `F_p12` value costs 12).

Class relations (`gadgets.rs`). Here `v` is not a square in `F_p6`
(`w` is not in `F_p6`), so `z^2 = v` has no solution `z` in `F_p6`.

- Product: `t3 (t1 + t2) = t1 t2 + v`. If `t1 + t2 = 0`, the relation
  gives `t1^2 = v`, which is impossible. So
  `(t1 + w)(t2 + w) = (t1 + t2)(t3 + w)` with `t1 + t2` in `F_p6^*`.
- Square: `t' (2 t) = t^2 + v`. In the same way, `t != 0` and
  `(t + w)^2 = 2t (t' + w)`.
- Line pair: `sigma (ba + bc) = 1 + ba bc v`. If `ba + bc = 0`, then
  `ba^2 v = 1`, so `v` is a square. That is impossible. So
  `(1 + ba w)(1 + bc w) = (ba + bc)(sigma + w)`.
- Inverse: `(g + w)^-1 = (g - w) / (g^2 - v)`, so the class of `c^-1` is
  `-g`. It is linear and costs nothing.
- Frobenius: `Frob_k(g + w) = Frob_k(g) + kappa_k w` with `kappa_k` in
  `F_p6^*`. So the class map is `g -> Frob_k(g) / kappa_k`. It is linear
  (`consts::frobenius_class`).

### 3.2 Points and scalings

`A = (x_A, y_A)`, `C = (x_C, y_C)` and `B = (x_B, y_B)` are variables.
The encoding has no point at infinity.

- `A`, `C`: `xx = x^2` and `y^2 = x xx + 3`.
- `B`: the same over `F_p2` with `b'`.
- `a = x_A / y_A`, `a_C = x_C / y_C`, `c' = 1 / y_C`, each by one
  relation `z y = x`. The relation forces `y != 0`.

### 3.3 Miller loop

The loop runs over the NAF of `6x + 2` (65 doublings, 21 additions), then
adds `psi(B)` and `-psi^2(B)`. It keeps `T` (a multiple of `B`) and the
class `tau`. Invariant: after the prefix `e` of `6x + 2`,
`tau + w ~ f_e(A, B) f_e(C, -delta) c^-e` (equal up to a factor in
`F_p6^*`). The start is `tau = -g`, the class of `c^-1`.

Each step:

1. The tangent or chord of `T` gives `lambda`. A doubling enforces
   `lambda (2 y_T) = 3 x_T^2`. An addition enforces
   `lambda (x_T - x_Q) = y_T - y_Q` and `z (x_T - x_Q) = 1`. Both enforce
   `x' = lambda^2 - x_T - x_Q` and `y' = lambda (x_T - x') - y_T`.
2. Scaled line at `A`: `l_A / y_A = 1 + ba w` with `ba = mu' v - nu'`,
   `mu' y_A = lambda x_T - y_T` and `nu' = lambda a`.
3. Scaled fixed line of `-delta` at `C`: `l_C / y_C = 1 + bc w` with
   `bc = mu_d c' v - lambda_d a_C`. It is linear in `a_C` and `c'`.
4. `sigma` = class of the line pair. Then `tau <- tau^2` (doublings),
   `tau <- tau * sigma`, and `tau <- tau * (-+ g)` for an addition of
   `+-B` (the class of `c^-+1`).

### 3.4 Subgroup check of `B`, merged into the loop

After the last step, `T = [6x + 2] B + psi(B) - psi^2(B)`. The circuit
enforces `T = -psi^3(B)`. Here `psi(x, y) = (conj(x) xi^((p-1)/3),
conj(y) xi^((p-1)/2))`, which is linear in the coordinates. The old
subgroup check (`[6x^2] B = psi(B)`, 1,074 variables) is gone. Section
4 gives the proof.

### 3.5 Residue witness and final check

The prover gives the class `g` of `c` in `F_p12` with
`c^lambda = X s`, `s` in `F_p6^*`. In `Q` (order `p^6 + 1 = r h_Q`), the
code asserts `gcd(lambda, h_Q) = 1`. So `c = X^(lambda^-1 mod h_Q)`
works for every `X` with `FE(X) = 1` (`native::residue_class`). No
selector `w` is necessary (the full group needs one, because there
`gcd(lambda / r, h) = 3`).

The final relations read `(tau + w)(omega + w) ~ R_2 + w`, with `omega`
the class of `g0` (or `tau = R_2` if `g0` is in `F_p6`):
`R_1` = class of `Frob_1(c) Frob_3(c)`, `R_2` = class of
`R_1 Frob_2(c^-1)`, and the last 6 relations are the class product
relation `R_2 (tau + omega) = tau omega + v`.

## 4. Soundness

Theorem. Let `w` be a Boolean assignment that satisfies every constraint.
Then `decode(w)` is a proof that the arkworks verifier accepts for this
key and these inputs. Also, `A` and `C` are on `E`, and `B` is on `E'`
and in `G2`.

Proof.

1. By Lemma 1, every relation holds modulo `p` for the decoded values.
   From here on, all values are in `F_p`.
2. `A` and `C` satisfy `y^2 = x^3 + 3`, so they are finite points of
   `E(F_p) = G1` (cofactor 1). The scalings give `y_A, y_C != 0`.
3. `B` is a finite point of `E'(F_p2)`. Its group has order
   `n2 = r (2p - r)`, which is odd (asserted). So no point has `y = 0`.
4. Points of the loop. By induction, each `T` is a finite point of
   `E'(F_p2)` and the correct group-law result. A doubling has
   `y_T != 0` (step 3), so `lambda` is unique. An addition has
   `z (x_T - x_Q) = 1`, so `x_T != x_Q`, `lambda` is unique, and the sum is
   finite. Each `Q` is `+-B`, `psi(B)` or `-psi^2(B)`, a point of `E'`
   (`psi` maps `E'(F_p2)` to itself). So the last `T` is
   `[6x + 2] B + psi(B) - psi^2(B)`.
5. Subgroup. The final equality gives `phi(B) = O` with
   `phi = [6x + 2] + psi - psi^2 + psi^3`. The map `psi` is
   `phi_tw^-1 . pi_p . phi_tw` (twist map, Frobenius of `E`), so it
   satisfies `psi^2 - t psi + p = 0` on `E'`. With `psi^2 = t psi - p` and
   `psi^3 = (t^2 - p) psi - t p`, `phi = a + b psi` with
   `a = 6x + 2 + p - t p` and `b = 1 - t + t^2 - p`. Multiply by
   `a + b t - b psi`: `(a + b t - b psi)(a + b psi) = a^2 + a b t + b^2 p
   =: N`. So `[N] B = O`. The order of `B` divides `n2` and `N`. The code
   asserts `gcd(N, n2) = r` (`assert_group_facts`). As `B != O`, `B` has
   order `r`, so `B` is in `G2`. The test `merged_subgroup_identity`
   checks both directions on points.
6. Miller loop. As `B` is in `G2`, every `lambda`, `mu'` and `nu'` has the
   value of the native loop. The scaled lines are the native lines times
   `1 / y_A` or `1 / y_C`, which lie in `F_p^*`. By 3.1, each class
   relation is an exact identity in `F_p12^*` up to a factor in
   `F_p6^*`. So after the loop,
   `tau + w = s f(A, B) f(C, -delta) c^-(6x+2)` for some `s` in `F_p6^*`,
   with `c = g + w` (nonzero).
7. Final check. The final relations and 3.1 give
   `(tau + w)(omega + w) = s' c^(p - p^2 + p^3)` with `s'` in `F_p6^*`.
   With `g0 = s'' (omega + w)`, this gives `X s''' = c^lambda` for some
   `s'''` in `F_p6^*`. As `r | lambda`, `X s'''` is an `r`-th power. As
   `s'''` is an `r`-th power, so is `X`. So `FE(X) = 1`.
8. `FE` is a group homomorphism, and `FE(f(P, Q)) = e(P, Q)`. So
   `e(A, B) e(C, -delta) e(-alpha, beta) e(-L, gamma) = 1`. This is the
   arkworks verifier equation.

## 5. Completeness

`witness(proof)` returns `Some` for each valid proof with no point at
infinity, except with negligible probability. The steps:

- Check `A, B, C` (finite, on the curve, `B` in `G2`).
- Compute `X` natively. Return `None` if `FE(X) != 1`.
- `c = X^(lambda^-1 mod h_Q)`. Check `c^lambda X^-1` lies in `F_p6`.
- Run the builder and compute all carries. Return `None` if a relation
  fails.

`assert_miller_nondegenerate` checks, modulo `r`, that no chord of an
honest loop has `x_T = x_Q`. Completeness loss: (1) no point at infinity
(an honest `A`, `B` or `C` is `O` with negligible probability); (2) a
class needs `h1 != 0`. An honest loop value or `c` lies in `F_p6` with
negligible probability (the classes are spread over a group of order
about `p^6`).

## 6. Shape (test circuit `x^3 + x + 5 = y`, one public input)

| Quantity | Before | Now |
| --- | --- | --- |
| `N` (unknown bits) | 1,788,160 | 712,447 |
| `F_p` variables | 5,188 | 2,531 (642,874 bits) |
| carry bits | 470,408 | 69,573 (61,370 `k`, 8,203 `j`) |
| `n_c` | 10,377 | 2,825 (2,531 mod-q, 294 groups) |
| `F_max` | 98 | 768 |
| `n_c * nextpow2(F_max + 1)` | about 2^20.3 | 2,892,800 (about 2^21.5) |
| nonzero coefficients | about 2^26.7 | 443,887,634 (about 2^28.7) |

Variable budget now: 21 for the proof, scalings and `g`; 28 per doubling
step (`lambda` 2, `T` 4, `mu'` 2, `nu'` 2, `sigma` 6, square 6, product 6);
30 per addition step (also `z` 2 and the `c` product 6, no square); 24
for each Frobenius step; 12 for `R_1` and `R_2`.

The limb width trades nonzeros against carry bits (measured):

| `LIMB` | `N` | `F_max` | nonzeros |
| --- | --- | --- | --- |
| 4 | 702,873 | 1,664 | about 2^29.7 |
| 8 | 712,447 | 768 | about 2^28.7 |
| 16 | 735,457 | 320 | about 2^27.7 |

The key and the public inputs change only constants (`omega` and the
lines of `-delta`). Other keys give the same variables and relations. `N`
and the nonzero count can change slightly, because a zero constant
removes terms.

## 7. Public API

- `Groth16Bqs::new(vk, public_inputs) -> Groth16Bqs`. It implements
  `praxis_bqs::System`. `constraint(t)` builds constraint `t` on demand:
  `t < R` is the mod-q constraint of relation `t`, and the next ones are
  the group constraints.
- `Groth16Bqs::witness(&proof) -> Option<Vec<bool>>`: length `N + 1`,
  `w[0] = true`.
- `Groth16Bqs::decode(&w) -> Proof<Bn254>`.
- `Groth16Bqs::count_nonzeros() -> u64` (exact, by expansion).
- `builder`, `gadgets`, `native` and `consts` are public for tests.
  `g2_subgroup_check` and `bits_exclusive` are not used by the encoder;
  the gadget tests and the proofs still cover them.

## 8. Limits

- The structure is built once in `new` with placeholder values. The
  witness builder runs the same code and asserts that it gives the same
  relations.
- The soundness argument relies on standard facts: `psi` is
  `phi_tw^-1 pi_p phi_tw` (its constants come from `xi` and match
  arkworks), `#E'(F_p2) = r (2p - r)`, and `FE . f` is the arkworks
  pairing. Tests check each fact numerically. The code asserts the
  integer facts (`r | lambda`, `gcd(N, n2) = r`, `gcd(lambda, h_Q) = 1`,
  `n2` odd, `6x^2 = p - r`, and every carry bound). Verus also checks
  these facts and Lemma 1 (section 9).

## 9. Machine-checked parts

Verus checks these parts (`crates/praxis-vcore/src/groth16/`, no
`external_body`, no new axiom):

- `exact.rs`, Lemma 1 over `int`. `lemma_rel_carry` (2.3): `q | E`,
  `|E| <= E_abs` and `E_abs < (Lambda + 1) q` give `E = l q` with
  `|l| <= Lambda`. `lemma_group_exact` (2.4): the hypotheses of the
  proof above give every `E_i = 0`. `lemma_rel_holds`: `E = 0` and
  `S = R (mod p)` give `R = 0 (mod p)`. The proof needs only `|P| < M`;
  `M > 2 P_max` is stronger.
- `bounds.rs`, exec checkers that the builder calls (it panics if a
  check fails). `group_params` computes `s_i`, `mu` and `J` as before
  and returns `Some` only if the hypotheses of Lemma 1 hold
  (`group_ok`); it also proves `G_max / M < 2^J`. `rel_bound_ok` checks
  `E_abs < (Lambda + 1) q` and `S_max < 2^K p`. A test compares
  `group_params` with the old `num-bigint` code.
- `algebra.rs`, in a model of the tower over `int` (relations mod `p`):
  `u^2 = -1` and the ring laws of `F_p2`; the conjugate is
  multiplicative and `p = 3 (mod 4)`; commutativity and bilinearity of
  `F_p6` and `x (v y) = v (x y)`; the class product, square (with
  `t != 0`), line pair and inverse identities of 3.1, and their
  degenerate cases (`t1^2 = v`, `ba^2 v = 1`); in
  `Z[psi]/(psi^2 - t psi + p)` the formulas for `psi^3`, `a`, `b` and
  `N` of section 4; by `compute` on the BN254 constants:
  `t - 1 = 6x^2`, `n2` odd, `gcd(N, n2) = r`, `r | lambda`,
  `r | p^6 + 1`, `gcd(lambda, (p^6 + 1) / r) = 1`; a common divisor of
  `N` and `n2` divides `r`.

### 9.1 The encoding of a relation (W7)

The builder calls verified exec code for every constraint and every
bound. `Circuit::rel_constraint` calls `encode_cons::rel_cons`,
`Circuit::group_constraint` calls `encode_grp::group_cons`, and
`Builder::enforce` calls `encode_cons::rel_tcount` and
`encode_cons::rel_check`. The builder gives a relation as a `VRel`: atoms
as bit ranges, coefficients as canonical limbs (`into_bigint`). The
output `Fr` limbs are copied into arkworks `Fr` (the same Montgomery form).
The encoder rejects a coefficient that is not below `p` and an index that
overflows (`None`, so the builder panics).

- `encode_spec.rs`: `S` (`sval`), `R` (`rval`) and `S_max = tcount (p - 1)`
  as integers of a Boolean `w`, through one sum family with a coefficient
  map. `lemma_s_cong_r`: `S = R (mod p)`. `lemma_tsum_bound`:
  `0 <= S <= S_max`. `theorem_rel_value`: with `w_0 = 1`, the value of
  the emitted mod-q constraint is `E = S - k p (mod q)`.
- `encode.rs`, `encode_cons.rs`: the streams `[g 2^(e+s)]` (double `v`
  modulo `p`, keep `v mod q` or `2^s v mod M` next to it). `rel_cons`
  emits exactly the entries `rel_prods`, `rel_c` of the spec.
  `rel_check` gives `E_abs < (Lambda + 1) q`, `S_max < 2^K p` and
  `em = tcount + K`.
- `encode_grp.rs`, `encode_thm.rs`: `group_cons` emits exactly
  `group_prods`, `group_c`. Contributions with the same left limb merge
  into one product (`merge`; the builder gives the slots, the encoder
  checks that the limbs agree). `lemma_merge`: the merge keeps the value.
  `theorem_group_value`: the value is `G - j M (mod q)`.
  `lemma_gval_mod`: `G = sum_i 2^(s_i) E_i (mod M)`. `lemma_gval_bound`:
  (B1) `0 <= G <= em (M - 1)`.
- `theorem_group_sound` (Lemma 1 for the emitted constraints): if the
  mod-q constraint of each relation of a group and the group constraint
  vanish at a Boolean `w` with `w_0 = 1`, and the checks of
  `group_params` and `rel_check` hold, then `R_i = 0 (mod p)` for every
  relation. `theorem_rel_sound`: the same for `Lambda = 0`.
- The test `verified_encoder_matches_bigint` compares the output with the
  old `num-bigint` encoder. The nonzero count of the test circuit is
  unchanged (443,887,634).

Trusted glue: the conversion `Rel -> VRel` and `VConstraint ->
Constraint`, the slot table, and `em` and `Lambda` passed to
`group_params` (the values that `rel_check` returns and checks).
`rel_carry`, `group_carry` and `assign` (witness generation) stay
`num-bigint` code. They affect completeness only: a wrong carry fails
`is_witness`.

### 9.2 Tower tables, constants and gadgets (W7)

The gadgets of this crate call verified exec code for every relation.
`gadgets.rs` here only computes the native values of the new variables
(completeness) and allocates them.

- `lin.rs`: `Lin` is `VLin` (terms `(VAt, Fq)` and a constant; `Atom`
  is `VAt`). The value `lv` at an assignment `a` is the integer
  `sum g a(X) + c`. `add`, `sub`, `neg`, `scale`, `constant`, `atom`,
  `ext_add`, `ext_sub`, `ext_neg`, `ext_scale`, `fp2_mul_const` and
  `fp2_conj` keep the value modulo `p`. `apply_map` (a matrix of `Fq`)
  gives `mapk`: coordinate `k` is `sum_i M[i][k] x_i`.
- `qexpr.rs`: `QExpr` is `VQExpr` (sorted lists, as the old `BTreeMap`).
  `add_prod` adds `g x y`, `add_lin` adds `g x`, `add_alg` adds
  `g sum m x_i y_j` over one table row, `sub_c` subtracts a constant.
  `normal` is the normal form of `Builder::enforce`: it merges
  `X_a X_b` into `X_b X_a`, drops zero coefficients and groups the
  products by left atom. Its value (`nfv`) is the value of the input
  (`qv`) modulo `p`. The proofs do not use the sort order; the order only
  fixes the shape.
- `tower.rs`: `fp2_table`, `fp6_table` (`lemma_fp2_table`,
  `lemma_fp6_table`); `emit.rs` adds `fp1_table`.
- `gconst.rs`, the constants from verified `Fq` and `Fq2` arithmetic:
  `fq2_pow` gives `pw2(a, e)` (`lemma_pw2_add`); `psi_consts` gives
  `xi^((p-1)/3)` and `xi^((p-1)/2)`; `twist_b` gives `b' = 3 / xi`
  (`lemma_twb`: `b' xi = 3`); `frob_class_map(k)` gives the matrix of
  `fck(k)`, the `k`-th power of `tau -> (conj(t_j) c_j)_j` with
  `c = (1 / kappa, kappa, kappa^3)`, `kappa = xi^((p-1)/6)`
  (`lemma_frob_map`); `vmul_map` gives `x -> x v` (`lemma_vmul_map`).
- `emit.rs`: one function per gadget. It returns the relations, and its
  ensures give, at every assignment, relation `i` congruent to relation
  `i` of the spec set of `gadgets.rs`, and `hold` (all relations vanish
  modulo `p`) equal to the statement of the gadget:

| Function (spec) | Statement (lemma of `gadgets.rs`) |
| --- | --- |
| `mul1_rel`, `mul2_rels` (`mul2_at`), `mul6_rels` | `x y = z` (`lemma_t2`, `lemma_t6`) |
| `eq_rels` | `x = y` |
| `g1_on_curve` (`g1_at`) | `lemma_g1_on_curve` |
| `g2_on_curve` (`g2c_at`) | `lemma_g2_on_curve` with `b = b'` |
| `g2_double` (`g2d_at`) | `lemma_g2_double` |
| `g2_chord` (`g2ch_at`) | `lemma_g2_chord`, also `x_T != x_Q` |
| `finish_point` (`fin_at`) | `lemma_finish_point` |
| `line_coeffs_mu`, `line_coeffs_nu` (`lcs_at`, `lcn_at`) | `lemma_line_coeffs` |
| `fp_div` (`fpd_at`) | `lemma_fp_div` |
| `cls_enforce_mul` (`cem_at`) | `lemma_cls_enforce_mul` |
| `cls_sq` (`csq_at`) | `lemma_cls_sq_rel` |
| `cls_line_pair` (`clp_at`) | `lemma_cls_line_pair` with `ba v` from `vmul_map` |
| `psi` (`psi_at`) | `lemma_psi_coord` with `psi_cx`, `psi_cy` |
| `beta_a` (`ba_at`), `beta_c` (`bc_at`) | `lemma_beta_a`, `lemma_beta_c` |
| `bits_exclusive` | `lemma_bits_exclusive` (a raw `VConstraint`) |

The emitters check their inputs at run time (coefficients below `p`,
lengths) and return `None` on a bad input. `normal_checked` does the same
for `Builder::enforce`. The encoding is unchanged: the test circuit has
the same shape and 443,887,634 nonzeros.

Trusted-boundary tests: `verified_tables_match_arkworks` and
`verified_consts_match_arkworks` compare the tables, `psi_consts`,
`twist_b`, the Frobenius class maps and `vmul_map` with arkworks.

Retired tests (`tests/gadgets.rs`) and the proof that replaces each:

- `g1_on_curve_gadget`, the point off the curve: `g1_at`.
- `g2_chord_rejects_equal_x`: `g2ch_at` (`hold` gives `x_T != x_Q`).
- `exclusive_bits`: the ensures of `emit::bits_exclusive`.
- The forged values in `fp_mul`, `fp2_mul_and_square`,
  `g2_double_add_psi`, `class_mul_sq_and_line_pair` and
  `line_pair_class_matches_native_lines`: `mul1_rel`, `mul2_at`,
  `fin_at`, `cem_at`, `csq_at`, `lcs_at`, with `theorem_rel_sound` and
  `theorem_group_sound`.
- `fp12_mul_square_frobenius`, `fp12_sparse_line_products` and
  `miller_step_line_coeffs`: the code is removed (`fp12()`, `frobenius`,
  `fp12_mul_const`, `line_at_a`, `line_at_c`, `line_coeffs`). The encoder
  did not use it.

The other tests check native values against arkworks and completeness.
They stay.

Earlier retired tests: `bounds_hold_for_all_relations` (`rel_check` and
`group_params` check every relation and group at build time) and
`grouped_mod_m_rejects_q_shift_cheat` (`theorem_group_sound`).

### 9.3 What stays paper-only

These parts stay paper arguments or trusted glue (tests check some of
them):

- The boundary conversions. A normal form becomes a `Rel` and a `VRel`:
  atoms become bit ranges (`vatom`), and coefficients become canonical
  limbs (`into_bigint`). Coefficients move between arkworks and vcore
  `Fq` by a copy of the Montgomery limbs (`vq`, `aq`). `VConstraint`
  becomes `Constraint`. The requires of the `Lin` helpers that this crate
  calls (coefficients below `p`) hold because every `Lin` comes from a
  vcore constructor; the emitters check them again.
- The wiring in `encoder.rs` and `gadgets.rs`: which variables enter
  which gadget, the order of the gadgets, and the native witness values.
- `v` is not a square in `F_p6`; `p` and `r` are prime.
- `psi` is an endomorphism of `E'` with `psi^2 - t psi + p = 0`, and
  `#E'(F_p2) = r (2p - r)`.
- `fck(k)` is the Frobenius class map `tau -> Frob_k(tau) / kappa_k`.
- The Miller loop with these lines and `FE` give the pairing, and the
  residue argument of 3.5 past its integer facts.
