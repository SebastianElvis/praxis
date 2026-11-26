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
| `add_mod`, `sub_mod`, `reduce_once`, `mont_mul` | `field/limbs.rs` | W2 |
| `zero`, `one`, `from_u64`, `add`, `sub`, `neg`, `mul`, `pow`, `lemma_v_inj` | `field/fr.rs`, `field/fq.rs` | W2 |
