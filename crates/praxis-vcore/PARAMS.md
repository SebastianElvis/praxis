# The parameter derivation (`src/params_exec.rs`, W8)

`praxis::params::Params::new` calls `params_exec::derive` and copies the result.
Every function in `params_exec.rs` is verified. The file has no `external_body`.
The only trusted item is `axiom_fermat_q` (`math/modq.rs`).

## Functions

| Function | Ensures |
|---|---|
| `derive(s, p)` | `Ok` exactly when `ok_spec(s, p)`. For `Ok(r)`: `r.sp() == spec_of(s, p)`, `rust_valid(r.sp(), F_max)`, `r.d == d_pts`, `r.log_h == log_h`, `omega^n == 1`, `omega^(n/2) == q - 1`. |
| `prime_factors(n)` | Each element is prime and divides `n`. The elements increase strictly. Each prime that divides `n` occurs. |
| `qm1_div(d)` | `Some` exactly when `d` divides `q - 1`. Then `lval(e) == (q - 1) / d`. |
| `kummer_check(n, c0)` | `None` exactly when `kum(n, c0)`: `c0^((q-1)/pf) != 1` for each prime `pf` that divides `n`. |
| `shape_stage`, `ring_stage`, `rest_stage` | `Ok` exactly when `conds_a`, `conds_b`, `conds_c`. They give `nu`, `D`, `log_h`; `n`, `c0`, `omega`; `Delta`, `Delta'`, `ell`. |
| `clog2_exec(x)`, `pow2_exec(e)` | `clog2(x)`, `pow2(e)`. |
| `lambda100()`, `toy()` | `lambda100_spec()`, `toy_spec()`. `Preset::lambda100` and `Preset::toy` use them. |

`spec_of(s, p)` gives the values of `Params::new`:

- `nu = next_pow2(F_max + 1) = pow2(clog2(F_max + 1))`. `lemma_nu`: `nu` is the least power of two above `F_max`.
- `D = N + 2 + nu n_c`, `n = (k + 1) d_R`, `c0 = p.c0`, `omega = fpow(c0, (q - 1) / n)`.
- `Delta = ceil(D / J)`, `Delta' = nu n_c / J'`, `ell = ceil(N / d_R)`.

`ok_spec(s, p)` is `rust_valid(spec_of(s, p), F_max)`, `c0 != 0`, `g` odd, and `cap_fits`
(`100 g^2 (N + 4)` fits in 128 bits). `lemma_ok_iff` splits it into the checks of the three stages.

`lemma_beta` proves `omega^n = 1` from Fermat. It proves `omega^(n/2) = -1` because
`x = c0^((q-1)/2)` has `x^2 = 1`, and the Kummer test at the prime 2 gives `x != 1`.

## The deleted tests

| Test in `praxis/src/params.rs` | Lemma that replaces it |
|---|---|
| `lambda100_matches_table4` | `lemma_derive_table4`: `ok_spec` holds and `spec_of(table4_shape(), lambda100_spec()) == table4()`, `D = 3861007`, `log_h = 22`. The ensures of `derive` give `omega^n = 1` and `omega^(n/2) = -1`. `lemma_table4_arith` gives `n_cells = 6912`. |
| `toy_is_valid` | `lemma_derive_toy`: `ok_spec` holds for `(10, 4, 2)` and `toy_spec()`, with `n = 8`. `derive` gives `omega^8 = 1` and `omega^4 = -1 != 1`. |
| `rejects_reducible` | `lemma_derive_toy_c0_square`: with `c0 = 4`, `ok_spec` is false, so `derive` returns `Err`. |

The large powers use `spow` (square and multiply) and `by (compute_only)`.
`lemma_spow` proves `spow == fpow`. `lemma_smooth23` proves that 2 and 3 are the
only primes that divide `4608` and `8`.

## Changes in the behavior of `Params::new`

- `c0 = 0` is rejected. Before, the Kummer test accepted it, but `T^n` is reducible.
- Too large inputs give an error. Before, some products could overflow `usize`.
  `N`, `n_c`, or `F_max` at `2^28` or more give "|H| exceeds the 2-adicity of F_q".
- The check `n <= D` comes before the checks on `n` and `c0`. A bad input can now give a different message.
- `derive` uses `u64`. `Params::new` casts `usize` to `u64` and back. This is exact on 64-bit targets.
