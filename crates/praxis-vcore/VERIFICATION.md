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

## Modules

- `math/ntt_spec.rs`: field laws, sums, `peval` lemmas, roots of unity, the recursive DFT `dft` (`lemma_dft_eval`, `lemma_dft_inv`), and bit reversal.
- `ntt.rs`: `fft`, `ifft`, `coset_fft`, `coset_ifft`, `bitrev`. The root `w` must satisfy `is_root(w, k)`.
- `domain.rs`: `Domain` (the caller supplies the root `h`), `blocks`, `vanishing_eval`, `vanishing_coeffs`, `eval_on_block`, `interp_on_block`, `interpolate_prefix`, `evaluate_prefix`, `mul_binomial`.
- `examples/ntt_speed.rs`: times `fft` and `ifft` on `2^20` elements.

## Modules

- `math`, `field`: arithmetic mod q and mod p.
- `groth16`: Lemma 1 of `praxis-groth16/DESIGN.md` (`exact.rs`), the exec
  bound checkers that the Groth16 builder calls (`bounds.rs`), and the gadget
  identities and group facts (`algebra.rs`). DESIGN.md section 9 lists what
  stays a paper argument.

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
