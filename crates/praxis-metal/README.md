# praxis-metal

Metal GPU kernels for Praxis on Apple Silicon (tested on an M4 Max with a
40-core GPU and 128 GB of unified memory). Kernels compile at run time from
the sources in `src/shaders/`, so the offline Metal toolchain is not needed.

| Kernel file | Content | Used by |
|---|---|---|
| `field.metal` | BN254 `F_q`, `F_p` (Montgomery, 32-bit limbs, branch-free), `F_p2` | all |
| `curve.metal` | G1 and G2: complete addition, fixed-base multiplication (constant-time and fast modes), select-sums, Pippenger MSM, batch affine conversion | `Enc`, `Dec` |
| `ntt.metal` | radix-2 NTT over `F_q` (forward, inverse, coset), up to `2^23` | `Dec` quotients |
| `search.metal` | `F_p6`, the trace-recurrence name walk, fingerprints, bucket sort, giant-step lookup | `Dec` search |

## Trust

The GPU code is outside the Verus proofs of `praxis-vcore`. It is part of the
trusted base, like arkworks. Each GPU result is checked where a cheap check exists:

| GPU result | Check | On failure |
|---|---|---|
| Fixed-base multiplications | the CPU recomputes 64 random outputs of each batch | CPU path for the batch |
| QAP quotients | the verified `praxis_vcore::qcheck` checks Equation (4) at a random point (false pass at most `2D/q`) | verified CPU path |
| Search | the CPU checks each candidate `t` in `G_T` | CPU search |
| Batched select-sums | the CPU recomputes one random row | CPU path |
| MSMs | none per call; a wrong value makes the search fail, and an in-memory `Dec` then runs again on the CPU | CPU retry |

## Secrets

`GpuMode::All` sends the secret coins of `Enc` and the witness of `Dec` to the
GPU. The constant-time mode uses branch-free code and full table scans on the
GPU too, but GPU timing is not proved or measured. Use `GpuMode::DecOnly` or
`PRAXIS_GPU=dec` to keep `Enc` on the CPU.

## Tests

```sh
cargo test --release -p praxis-metal -p praxis       # GPU results equal arkworks and the CPU paths
cargo run --release -p praxis-metal --example throughput
```
