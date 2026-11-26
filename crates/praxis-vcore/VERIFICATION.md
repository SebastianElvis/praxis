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
