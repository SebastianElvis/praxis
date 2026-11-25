# Praxis in Rust

This repository implements Praxis, the witness encryption scheme of
"Praxis: Practical Witness Encryption for NP" (Tse, Vanjani, Vesely), on BN254.

Warning: this code is a research prototype. No one has audited it.

## Crates

| Crate | Content |
|---|---|
| `praxis-bqs` | Boolean quadratic systems (Definition 4.1), lazy constraint access, random test systems. |
| `praxis` | The scheme of Appendix A (Figures 9 and 10): parameters, QAP, forms, weights, Enc, Dec, search, serialization. |
| `praxis-groth16` | An encoding of the BN254 Groth16 verifier as a Boolean quadratic system (Section 6.1). |

## Modules of `praxis`

| Module | Paper | Content |
|---|---|---|
| `params` | Sec. 5.1, 5.2, Table 4 | `Params`, admissibility checks, presets `toy()` and `lambda100()`. |
| `ext` | Sec. 5.1 | `F_{q^n} = F_q[T]/(T^n - c0)`, Frobenius `sigma^j`. |
| `ring` | Def. 5.1, Sec. 5.2 | MSIS matrix from a seed, forms `z(w)` and `z[x]` without the dense form matrix. |
| `domain` | Sec. 4.4 | Bit-reversed domain, vanishing polynomials of ranges, fast interpolation on prefixes. |
| `qap` | Def. 4.6, Lemma 4.7, Eq. (4) | Evaluation points, `A_i(tau)`, `B_i(tau)`, witness quotients and remainder. |
| `weights` | Sec. 5.1, Eq. (6) | The `K1 x 3K2` grid, weights `U`, `V`, `xi_c`, cancellation polynomials. |
| `scheme` | Fig. 9, Fig. 10 | `setup`, `encrypt`, `decrypt`, `Comb`, centered sampler, search center. |
| `search` | Sec. 5.2 | Baby-step giant-step on sign classes with 64-bit fingerprints and a trace recurrence. |
| `backend` | Sec. 3.2 | `Bn254Backend` (arkworks) and `Clear` (scalars only, for tests). |
| `kdf` | Sec. 3.3 | `H_seed` and `H_key` on SHAKE256 with domain tags. |
| `ct` | — | Fixed-base scalar multiplication with a uniform schedule and complete formulas. |
| `io` | — | Ciphertext format and a parser that rejects malformed input. |

## Use

```rust
use praxis::{setup, encrypt, decrypt, Bn254Backend, Preset};

let pp = setup(&system, &Preset::lambda100())?;          // system: impl praxis_bqs::System
let ct = encrypt::<Bn254Backend, _, _>(&pp, b"msg", &mut rng);
let msg = decrypt(&pp, &ct, &witness)?;                  // witness: Vec<bool>, w[0] = true
```

## Tests and benchmarks

```sh
cargo test --release --workspace
PRAXIS_TRACE=1 cargo run --release --example bench -- toy 2000 20 31
PRAXIS_TRACE=1 cargo run --release --example bench -- lambda100 391693 1694 2047
```

`PRAXIS_TRACE=1` prints the time of each phase. The benchmark uses a random
satisfiable system of the given shape. Add `--ct` to turn on the uniform-schedule
scalar multiplication. The benchmark turns it off by default; the library turns it on by default.

## Witness encryption to a Groth16 statement

`praxis-groth16` encodes the BN254 Groth16 verifier, for a fixed key and fixed
public inputs, as a Boolean quadratic system. `crates/praxis-groth16/DESIGN.md`
gives the encoding and its soundness argument. The example below encrypts a
message to the statement "I know x with x^3 + x + 5 = y". Then it decrypts with
a Groth16 proof.

```sh
PRAXIS_TRACE=1 cargo run --release -p praxis-groth16 --example encrypt_to_groth16 -- toy
```

| Quantity | This encoding | Paper (Section 6.1, SP1 key) |
|---|---|---|
| Unknowns N | 1,788,160 | 391,693 |
| Constraints n_c | 10,377 | 1,694 |
| F_max | 98 | 2,047 |
| Nonzero coefficients | about 2^26.7 | about 2^30 |

At `toy()` parameters the example encrypts in 42 s and decrypts in 7.5 s.
At `lambda100()` parameters this encoding needs about 95 GB of memory for `Enc`,
because N is 4.6 times the paper's. The paper does not give its encoding.

## Differences from the paper

- The paper does not fix the hash functions. This code uses SHAKE256.
- The ciphertext uses standard point compression (32 bytes in G1, 64 in G2), not Koshelev's batch compression.
- `Dec` caps the search at `min(B, 10 g sqrt(N+4))`. An honest `t` exceeds the cap with probability below `2 exp(-800)`.
- The search uses the trace recurrence over F_p6 for the names. Each step costs one F_p6 multiplication. The paper's recurrence costs 6 F_p multiplications.
- `Enc` holds the whole ciphertext in memory. `io::write_file` writes it after `Enc` ends. The paper's `Enc` streams each element to disk.

## Measured costs

Machine: Apple Silicon, 16 cores, 128 GB RAM. Random satisfiable system of the
paper's shape (N = 391,693, n_c = 1,694, F_max = 2,047), preset `lambda100()` (Table 4),
fast scalar multiplication (`--ct` off).

| Quantity | This code | Paper (Section 6.3) |
|---|---|---|
| Ciphertext elements | 151,468,429 G1 + 56,827,928 G2 + 1 GT | about 2^27.2 G1 + 2^25.8 G2 + 1 GT |
| Ciphertext size | 8.48 GB (standard compression) | 8.46 GB as sent, 7.88 GiB with batch compression |
| Encryption | 112 s wall (58 s G1, 48 s G2) | 2^34.2 field multiplications |
| Decryption | 102 s wall (87 s search) | 2^33.0 field multiplications in expectation |
| Search steps | 3.96e8 baby, 1.07e9 giant | about 2^28.7 baby, 2^29.4 steps in expectation |
| Peak memory | 43.6 GB | Enc tables 12.35 GB, Dec search table 5.28 GB |

The uniform-schedule (`--ct`) mode makes G1 multiplications about 8 times
slower and G2 multiplications about 10 times slower.
