> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-519758-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 519758 (`google-deepmind/formal-conjectures#12788`: `n` prime `<-> (n - phi n)^k === 1 (mod n * phi n)`).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow519758`)

- `phi_prime` (std-3): `phi p = p - 1` for every prime `p`.
- `forward_direction` (std-3): for every prime `n` and every `k : Nat`, `(n - phi n)^k % (n * phi n) = 1 % (n * phi n)`.
- `congruence_implies_coprime` (std-3): for any `k >= 1` and `n > 1`, `Congr k n` implies `Nat.Coprime n (phi n)`.
- `no_common_prime_factor` (std-3): if any prime `p` divides both `n` and `phi n`, then `Congr k n` is false for all `k >= 1` (immediately ruling out non-squarefree `n` and even composite `n`).
- `prime_not_dvd_pred_sq_sub1` (std-3): for primes `3 <= p < q`, `!(q | (p - 1)^2 - 1)`.
- `k2_no_semiprime` (std-3): for `k = 2` and ANY two primes `p < q`, `n = p * q` fails `(n - phi n)^2 === 1 (mod n * phi n)` unconditionally.
- `check_k2_2_to_60` (`0` axioms): kernel-verified check confirming `n` is prime iff `(n - phi n)^2 === 1 (mod n * phi n)` for all `2 <= n <= 60`.

Notes on docstrings: header comments at `L17-26` mention `no_prime_sq_dvd` / `no_even_composite` (corollaries of `no_common_prime_factor`) and `small_primality_check_k2 (<= 120)` whereas the actual proved theorem is `check_k2_2_to_60` covering `2 <= n <= 60`. The file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `MO519758.lean` (`297` lines, `12,220` bytes, zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, `-DautoImplicit=false`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO519758.lean
shasum -a 256 -c SHA256SUMS.txt
```

`check_k2_2_to_60` uses `0` axioms; the remaining `6/7` headline theorems depend only on `[propext, Classical.choice, Quot.sound]`.
The general converse for composite `n` and prime `k` remains open.
