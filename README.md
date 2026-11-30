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
| `praxis-metal` | Metal GPU kernels (field, curve, NTT, search) for `GpuMode::All` on Apple Silicon. |
| `praxis-vcore` | The Verus-verified core: field arithmetic, the scheme algebra, the QAP, the search, the parser, and the correctness proofs. |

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
| `ct` | — | Constant-time fixed-base scalar multiplication: masked table selection, complete formulas, constant-time normalization. |
| `ctfield` | — | Constant-time BN254 `F_p` and `F_p2` Montgomery arithmetic and scalar decoding. |
| `io` | — | Ciphertext format and a parser that rejects malformed input. |
| `stream` | Sec. 6.3 | Streamed `Enc` (writes each part as it computes it) and streamed `Dec` (reads each part once). |

## Use

```rust
use praxis::{setup, encrypt, decrypt, Bn254Backend, Preset};

let pp = setup(&system, &Preset::lambda100())?;          // system: impl praxis_bqs::System
let ct = encrypt::<Bn254Backend, _, _>(&pp, b"msg", &mut rng);
let msg = decrypt(&pp, &ct, &witness)?;                  // witness: Vec<bool>, w[0] = true

// Streamed: neither side holds the whole ciphertext.
let file = encrypt_to_writer::<Bn254Backend, _, _, _>(&pp, b"msg", &mut rng, BufWriter::new(File::create(path)?))?;
let (msg, _) = decrypt_from_reader::<Bn254Backend, _, _>(&pp, BufReader::new(File::open(path)?), &witness)?;
```

## GPU mode (Metal)

On Apple Silicon, `praxis` runs the hot paths on the GPU (`crates/praxis-metal`):
the fixed-base multiplications of `Enc`, and the select-sums, MSMs, QAP quotients,
and search of `Dec`. `PRAXIS_GPU=off|dec|all` (or `praxis::gpu::set_mode`) selects
the mode; the default is `all` when a Metal device exists. `--gpu off|dec|all` sets it
in the benchmark. `crates/praxis-metal/README.md` lists the checks of each GPU result.

Mac Studio (M4 Max, 16 CPU cores, 40-core GPU, 128 GB), paper shape, `lambda100()`:

| Mode | `Enc` | `Dec` | Peak memory |
|---|---|---|---|
| CPU, fast | 123.0 s | 138.9 s | 39.4 GB |
| GPU, fast | 31.3 s | 26.4 s | 26.8 GB |
| CPU, constant-time | 564.7 s | 139.2 s | 39.7 GB |
| GPU, constant-time | 69.7 s | 26.5 s | 26.6 GB |

Phases with the GPU (fast): G1 and G2 multiplications 8.7 s and 10.0 s (CPU: 57.7 s and
53.0 s); search 9.4 s (88.4 s); quotients and cancellation 8.2 s (37.8 s); sums and MSMs 2.5 s (6.4 s).

## Formal verification

`crates/praxis-vcore` is verified with [Verus](https://github.com/verus-lang/verus)
(release 0.2026.11.22, Rust 1.100.0). `praxis` calls its functions for every
computation outside the group operations. See `crates/praxis-vcore/VERIFICATION.md`
for the main theorem, its hypotheses, and the trusted base, and
`crates/praxis-vcore/SPEC_ALIGNMENT.md` for the map to the Lean formalization
(psivesely/praxis-lean).

```sh
cd crates/praxis-vcore && cargo verus verify   # 2278 verified, 0 errors
```

- Main theorem (`e2e::roundtrip`): for every system in shape, every witness `w`,
  and all valid coins with the search target inside the cap, if `xi_key(w) != 0`,
  the Rust `Enc` and `Dec` algorithms over the exponent model recover `kappa`.
- `Enc` produces, element by element, the exponents of Lean's `encrypt` (Figure 9).
- Lemma 4.7 (for the honest stack), Lemma 5.4, Lemma 5.5, Theorem 5.6, Equation (7),
  and the admissibility of the bit-reversed evaluation points are proved.
- The field arithmetic (Montgomery, constant-time masks, `F_p2`), the NTT, the
  search, the parameter derivation, and the ciphertext parser (no panic, sound,
  complete) are proved.
- The Groth16 encoder: Lemma 1 (exactness), the bound checks, the constraint encoding of each
  relation, the tower tables and constants, and the relations each gadget emits
  (`crates/praxis-groth16/DESIGN.md` section 9 lists what stays a paper argument).
- Trusted base: Fermat's little theorem for q and p; arkworks groups, pairings,
  MSMs, and serialization; SHAKE256; rayon; the glue in `praxis` that copies limbs
  and calls the verified functions; timing; Verus and Z3.
- The extraction (security) theorem is proved in Lean only (praxis-lean).

Cost of the verified code at the paper's shape and `lambda100()` (in memory,
fast scalar multiplication): `Enc` 121 s (112 s before), `Dec` 134 s (102 s before).
The verified QAP quotients take 36 s of `Dec`; they are single-threaded.

The remaining tests cover only the trusted base (arkworks, timing, the Groth16
prover) and end-to-end smoke runs.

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
| Unknowns N | 712,447 | 391,693 |
| Constraints n_c | 2,825 | 1,694 |
| F_max | 768 | 2,047 |
| Nonzero coefficients | about 2^28.7 | about 2^30 |

The paper does not give its encoding. This encoding tracks `F_p12` values
modulo `F_p6*` (which the final exponentiation removes), folds the `G_2`
subgroup check into the Miller loop, and shares one exactness check among
groups of relations. It is 1.8 times the paper's N.

At `toy()` parameters the example encrypts in 21 s and decrypts in 149 s
(streamed, with `G_2` subgroup checks on read).

## Scope against the paper

- The scheme of Appendix A (Figures 9 and 10) is complete. Its theorems hold for every Boolean quadratic system of a given shape (Sections 5.3, 5.4, 6.4).
- At the paper's shape (N = 391,693, n_c = 1,694, F_max = 2,047) and Table 4 parameters, the ciphertext has the paper's element counts and size (8.48 GB against 8.46 GB as sent).
- The paper gives only the size of its Groth16 encoding (Section 6.1): "N = 391,693 Boolean unknowns and 1,692 constraints in our encoding". It does not give the encoding itself.
- `praxis-groth16` is an independent encoding with N = 712,447. Its soundness argument is in `crates/praxis-groth16/DESIGN.md`.

## Differences from the paper

- The paper does not fix the hash functions. This code uses SHAKE256.
- The ciphertext uses standard point compression (32 bytes in G1, 64 in G2), not Koshelev's batch compression.
- `Dec` caps the search at `min(B, 10 g sqrt(N+4))`. An honest `t` exceeds the cap with probability below `2 exp(-800)`.
- The search uses the trace recurrence over F_p6 for the names. Each step costs one F_p6 multiplication. The paper's recurrence costs 6 F_p multiplications.
- The streamed reader checks that every `G_2` point is in the prime-order subgroup (about 73 us per point). `ReaderSource::without_subgroup_checks` skips this check. Use it only when the decryptor keeps its output secret.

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
| Peak memory | 43.6 GB in memory; 17.5 GB streamed | Enc tables 12.35 GB, Dec search table 5.28 GB |

Streamed (`--stream`), the same system encrypts to a file in 115 s. Decryption
from the file takes 650 s, of which 488 s reads `ct_2` with `G_2` subgroup checks.

The constant-time mode (`--ct`, the library default) makes G1 multiplications
about 3.9 times slower and G2 multiplications about 6.4 times slower
(measured on N = 20,000). At 4,096 scalars per class, one G1 multiplication
takes 15.50 to 15.52 us for the scalars 0, 1, -1, and random scalars
(test `ct::tests::timing_does_not_depend_on_scalar`).

### Groth16 statement at `lambda100()`

The `encrypt_to_groth16` example at `lambda100()` (system padded to n_c = 2,827
so that J' = 11 divides it), streamed:

| Quantity | Value |
|---|---|
| Ciphertext | 15.4 GB |
| Encryption | 197 s |
| Decryption | 991 s (822 s reads `ct_2` with subgroup checks, 39 s search) |
| Peak memory | 21.1 GB |
