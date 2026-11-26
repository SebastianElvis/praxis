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
