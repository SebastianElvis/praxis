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
- `F_p12` uses the arkworks tower `F_p2[v]/(v^3 - xi)[w]/(w^2 - v)`.
  Coordinate `6a + 2b + c` is `c_a.c_b.c_c` of `Fq12 { c0, c1 }`.
- `x = 4965661367192848881`, the BN parameter. `t - 1 = 6x^2 = p - r`.

## 2. From `F_p` relations to BQS constraints

### 2.1 Variables

Each `F_p` variable `X` has 254 unknown bits `x_0..x_253`. Its value is
the integer `X = sum_s 2^s x_s` in `[0, 2^254)`. The value need not be
below `p`. Every check is modulo `p`, so the encoding never needs a
canonical form. `decode` reduces each coordinate modulo `p`.

Some unknowns are single bits (the selector bits `b_1, b_2`, section 3.6).

### 2.2 Relations

A relation is a quadratic form over `F_p` in the variables:

    R = sum_(L, R') g_(L,R') X_L X_R' + sum_a g_a X_a + g_0 = 0 (mod p).

The builder (`builder.rs`) groups the quadratic terms by the left factor
`X_L`. It splits `X_L` into limbs of `LIMB = 32` bits:
`X_L = sum_l 2^(32 l) A_l`, with `A_l = sum_(i < 32) 2^i x_(32 l + i)`.

For each constant `g` and each shift `e`, let `[g 2^e]` be the
representative of `g 2^e mod p` in `[0, p)`. Define the integer

    S = sum_(L, l) A_l * ( sum_(R', s) [g_(L,R') 2^(32 l + s)] y_(R',s) )
        + sum_(a, s) [g_a 2^s] x_(a,s) + [g_0].

Each limb `A_l` times its parenthesis is one BQS product. Then:

- `S = R (mod p)`, because `sum_l 2^(32 l) A_l = X_L` and `sum_s 2^s y_s = Y`.
- `0 <= S <= S_max`, where `S_max` is the sum, over all terms, of the
  largest value of the term. A limb is at most `2^32 - 1`, a bit is at
  most 1, and each representative is at most `p - 1`.

### 2.3 Two constraints per relation

The prover gives the carry `k = S / p` in `K` bits, with
`K = bitlen(floor(S_max / p))`. Let `E = S - k p`.

1. Constraint "mod q": `E = 0` in `F_q`. Every constant is an integer
   below `p`. The constraint maps it to `F_q`. So the constraint holds
   exactly when `E = 0 (mod q)`.
2. Constraint "mod m", with `m = 2^mu`: replace each constant `c` of `S`
   by `c mod m`, and replace `-k p` by `sum_t k_t kappa_t` with
   `kappa_t = (-2^t p) mod m`. Call the result `E''`. Then
   `E'' = E (mod m)`. The prover gives `j` in `J` bits, and the
   constraint reads `E'' - j m = 0` in `F_q`.

Bounds (the builder asserts each one for each relation, in
`Builder::enforce`):

- (B1) `|E| <= E_abs := max(S_max, (2^K - 1) p)` and `q m > 2 E_abs`.
  The builder picks the least such `mu` and asserts `mu <= 63`.
- (B2) `0 <= E'' <= E''_max` and `0 <= j m <= (2^J - 1) m`. The builder
  asserts `E''_max < q` and `(2^J - 1) m < q`.

Lemma 1. If both constraints hold at a Boolean assignment, then
`R(X) = 0 (mod p)` for the integer values `X` of the variables.

Proof. By (B2), `|E'' - j m| < q`. The mod-m constraint says
`E'' - j m = 0 (mod q)`. So `E'' = j m` over the integers. As
`E = E'' (mod m)`, this gives `E = 0 (mod m)`. The mod-q constraint gives `E = 0 (mod q)`. As
`q` is an odd prime and `m` is a power of 2, `E = 0 (mod q m)`. By (B1),
`|E| < q m / 2`, so `E = 0`. Then `S = k p`, so `R = S = 0 (mod p)`.

For our system, `K` is about 50 bits, `mu` about 52, and `J` about 50.
A product has a left limb of 32 bits and a right linear form of about
254 terms per right variable.

### 2.4 Raw constraints

The only constraint that is not an `F_p` relation is `b_1 b_2 = 0` on two
bits.

## 3. The verifier circuit

Arkworks accepts a proof exactly when

    e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta),   L = IC_0 + sum_i x_i IC_i.

`L` is a constant. Let `f(P, Q)` be the optimal ate Miller loop with
affine lines (`native::miller`). The test
`miller_matches_arkworks_pairing` checks
`final_exponentiation(f(P, Q)) = e(P, Q)` against arkworks. The encoder
computes `g0 = f(-alpha, beta) f(-L, gamma)` at setup (`g0` omits the
`L` factor if `L = O`). Then the verifier accepts exactly when

    X := f(A, B) f(C, -delta) g0   has final exponentiation 1,

that is, when `X` is an `r`-th power in `F_p12^*`.

### 3.1 Points

`A = (x_A, y_A)`, `C = (x_C, y_C)` and `B = (x_B, y_B)` are variables.
The encoding has no point at infinity.

- `A`, `C`: `xx = x^2` and `y^2 = x xx + 3` (two relations each).
- `B`: the same over `F_p2` with `b'` (four relations).

### 3.2 Subgroup check of `B`

The circuit computes `T = [6x^2] B` by signed double-and-add on the NAF
of `6x^2` (127 doublings, 39 additions). Then it enforces `T = psi(B)`.
Here `psi(x, y) = (conj(x) xi^((p-1)/3), conj(y) xi^((p-1)/2))`, which is
`F_p`-linear in the coordinates.

- Doubling: `lambda (2 y_T) = 3 x_T^2`, `x' = lambda^2 - 2 x_T`,
  `y' = lambda (x_T - x') - y_T`.
- Addition: `lambda (x_T - x_Q) = y_T - y_Q` and
  `z (x_T - x_Q) = 1`, then `x' = lambda^2 - x_T - x_Q`,
  `y' = lambda (x_T - x') - y_T`.

### 3.3 Residue witness

The encoding does not compute the final exponentiation. It uses the
residue witness of Novakovic and Eagen ("On Proving Pairings", 2024). Let
`lambda = 6x + 2 + p - p^2 + p^3`. The code asserts `r | lambda`. The
prover gives `c` in `F_p12` and `j in {0, 1, 2}` with
`c^lambda = X g^j`, where `g` generates the 3-Sylow subgroup of
`F_p12^*` (order `3^3 = 27`). The prover also gives `c^-1`, and the
circuit enforces `c c^-1 = 1`.

### 3.4 Miller loop

The loop runs over the NAF of `6x + 2` (65 doublings, 21 additions), then
adds `psi(B)` and `-psi^2(B)`. It keeps `T` (a multiple of `B`) and the
accumulator `h`. Invariant: after the prefix `e` of `6x + 2`,
`h = f_e(A, B) f_e(C, -delta) c^-e`. The start is `h = c^-1`.

Each step:

1. The chord or tangent of `T` gives `lambda`. Additions also enforce the
   inverse `z`, as in 3.2. The circuit enforces `mu = lambda x_T - y_T`
   and `nu = lambda x_A`.
2. The line at `A` is `y_A - nu w + mu v w`. It is linear in variables.
3. The line of `-delta` at `C` is `y_C - lambda_d x_C w + mu_d v w` with
   constants `lambda_d`, `mu_d`. It is linear in `x_C, y_C`.
4. `h <- h^2` (doubling steps), `h <- l_A h`, `h <- l_C h`, and
   `h <- c^-d h` for an addition of `d B` (`d = +1` or `-1`).

Each product is a new `F_p12` variable with 12 relations. The left factor
of each product is the factor with fewer variables (the line, `c^-1`, or
`h` for squares).

### 3.5 Final check

With `h` after the loop, the circuit enforces

    h * g0 * w = Frob_1(c) Frob_3(c) Frob_2(c^-1),   w = 1 + b_1 (g - 1) + b_2 (g^2 - 1),

with `b_1 b_2 = 0`. Frobenius maps are `F_p`-linear, so they cost
nothing. The circuit computes `R_1 = Frob_1(c) Frob_3(c)` as a variable,
and the final 12 relations read `(g0 w) h - R_1 Frob_2(c^-1) = 0`.

## 4. Soundness

Theorem. Let `w` be a Boolean assignment that satisfies every constraint.
Then `decode(w)` is a proof that the arkworks verifier accepts for this
key and these inputs. Also, `A` and `C` are on `E`, and `B` is on `E'`
and in `G2`.

Proof.

1. By Lemma 1, every relation holds modulo `p` for the decoded values.
   From here on, all values are in `F_p`.
2. `A` and `C` satisfy `y^2 = x^3 + 3`. So they are finite points of
   `E(F_p)`. `#E(F_p) = r` (cofactor 1), so `A, C` are in `G1`.
3. `B` is a finite point of `E'(F_p2)`. The code asserts
   `#E'(F_p2) = r (2p - r)` is odd (the test
   `psi_char_poly_on_whole_twist` also checks this order on a point
   outside `G2`). So no point of `E'(F_p2)` has `y = 0`.
4. Subgroup check. By induction, each `T` in 3.2 is a finite point
   `[k] B`. A doubling has `y_T != 0` (step 3), so `lambda` is unique
   and `2T` is correct. An addition has `z (x_T - x_Q) = 1`, so
   `x_T != x_Q`, `lambda` is unique, and `T + Q` is a correct finite
   point. So `psi(B) = [6x^2] B`. The map `psi` is the endomorphism
   `phi^-1 . pi_p . phi` of `E'` (`phi` is the twist map, `pi_p` the
   Frobenius of `E`). So `psi^2 - [t] psi + [p] = 0` on `E'`. Apply it to
   `B` with `psi(B) = [t - 1] B`: `[(t-1)^2 - t (t-1) + p] B = [p + 1 - t] B = [r] B = O`.
   The code asserts `6x^2 = p - r`, which gives `t - 1 = p - r`. The code
   also asserts that `r` does not divide `2p - r`. So the `r`-torsion of
   `E'(F_p2)` is `G2`, and `B` is in `G2`.
5. Miller loop. By the argument of step 4, each `T` is the correct
   multiple of `B`, and each `lambda` is the true slope. So `mu`, `nu`,
   both lines, and each product `h` have the values of the native loop.
   After the loop and the two Frobenius steps,
   `h = f(A, B) f(C, -delta) c^-(6x+2)`. (`c` is invertible, because
   `c c^-1 = 1`.)
6. Final check. With `X = f(A, B) f(C, -delta) g0`, the final relations
   give `X w = c^(6x+2) c^(p - p^2 + p^3) = c^lambda`, with
   `w in {1, g, g^2}`. So `X w` is a `lambda`-th power, and so an `r`-th
   power (`r | lambda`). The code asserts `g^h = 1` for `h = (p^12 - 1) / r`,
   so `w` is an `r`-th power, and `X` is an `r`-th power. So
   `X^((p^12 - 1)/r) = 1`, that is, `final_exponentiation(X) = 1`.
7. The final exponentiation is a group homomorphism. With
   `FE(f(P, Q)) = e(P, Q)`, step 6 gives
   `e(A, B) e(C, -delta) e(-alpha, beta) e(-L, gamma) = 1`. This is the
   arkworks verifier equation. (If `FE . f` were `e^k` for some `k`,
   bilinearity would give the same result for every `k` coprime to `r`.
   The test shows `k = 1`.)

The test `forged_assignments_are_rejected` flips bits of an honest
witness and also recomputes the carries for the forged values. The
system rejects each forgery. The test `non_canonical_coordinate_still_decodes`
shows that a coordinate `x_A + p` is accepted and decodes to the same
proof.

## 5. Completeness

`witness(proof)` returns `Some` exactly when the proof is valid and has no
point at infinity. The steps:

- It checks `A, B, C` (finite, on the curve, `B` in `G2`).
- It computes `X` natively and returns `None` if `X^h != 1`.
- It finds `j` and `c` (`native::residue_witness`): `X g^j` is a cube;
  `c_1 = (X g^j)^(r^-1 mod h)`; `c_2 = c_1^((m/3)^-1 mod h)` with
  `m = lambda / r`; `c` is a cube root of `c_2` (the 3-Sylow part by
  search over 27 elements). It checks `c^lambda = X g^j`.
- It runs the builder with these values and computes all carries.

The honest prover never meets a degenerate step. `assert_miller_nondegenerate`
checks, modulo `r`, that no chord in the Miller loop or in the subgroup
check has `T = +-Q`.

Completeness loss: the encoding has no point at infinity. An honest
proof has `A = O`, `B = O` or `C = O` with negligible probability
(`A` and `B` contain the random terms `r delta` and `s delta`). Such a
proof has no witness.

## 6. Shape (test circuit `x^3 + x + 5 = y`, one public input)

The key and the public inputs change only constants (`g0` and the lines
of `-delta`). So other keys give the same `F_p` variables and relations.
`N` and the nonzero count can change slightly, because a zero constant
removes terms and can shorten a carry.

| Quantity | Value |
| --- | --- |
| `N` (unknown bits) | 1,788,160 |
| `F_p` variables | 5,188 (1,317,752 bits) |
| carry bits (`k`, `j`) | 470,408 |
| `F_p` relations | 5,188 |
| `n_c` (2 per relation + 1 raw) | 10,377 |
| `F_max` | 98 |
| `n_c * nextpow2(F_max + 1)` | 1,328,256 (about 2^20.3) |
| nonzero coefficients | 111,285,478 (about 2^26.7) |

Variable budget: 262 `F_p12` products in the Miller loop (3,144 `F_p`
variables), 922 for the line and point values of the loop, 1,074 for the
subgroup check, and 48 for the inputs, `c`, `c^-1` and `R_1`.

Main trade-off: `LIMB` sets the left limb width. A wider limb gives fewer
products and fewer nonzeros, but longer carries (more bits in `N`).
`LIMB = 32` keeps `mu <= 63`.

## 7. Public API

- `Groth16Bqs::new(vk, public_inputs) -> Groth16Bqs`. It implements
  `praxis_bqs::System`. `constraint(t)` builds constraint `t` on demand:
  `2i` is relation `i` modulo `q`, `2i + 1` is relation `i` modulo `m`,
  and the last one is `b_1 b_2 = 0`.
- `Groth16Bqs::witness(&proof) -> Option<Vec<bool>>`: length `N + 1`,
  `w[0] = true`.
- `Groth16Bqs::decode(&w) -> Proof<Bn254>`.
- `Groth16Bqs::count_nonzeros() -> u64` (exact, by expansion).
- `builder::Builder`, `gadgets::*` and `native::*` are public for tests
  and for other encodings.

## 8. Limits

- The structure is built once in `new` with placeholder values. The
  witness builder runs the same code and asserts that it gives the same
  relations.
- The soundness argument relies on standard facts: `psi` is
  `phi^-1 pi_p phi` (its constants are computed from `xi` and match
  arkworks), `#E'(F_p2) = r (2p - r)`, and `FE . f` is the arkworks
  pairing. Tests check each fact numerically. The code asserts the
  integer facts.
