# great-work-lean v0.5.9

## Overview (+2 Content Modules, +15 Audited User Theorems)

Expands `great-work-lean` from `v0.5.8` (`76` content modules, `702` user theorems, Zenodo `10.5281/zenodo.25308494`) to **`78` content modules** (`82` `.lean` files) and **`717` user theorems** (`BAD 0`, `1:1` parity with `AXIOMS.txt`):

1. **The Cardinal-Poles Lock (`NivenCardinalPoles.lean`, `7` theorems):**
   - [`GreatWorkLean/NivenCardinalPoles.lean`](GreatWorkLean/NivenCardinalPoles.lean): Unifies `NivenCosineTheorem`, `NivenSineTheorem`, and `NivenTangentTheorem` into `niven_cardinal_poles_iff`, proving that only the four quadrature poles `{(1, 0), (0, 1), (-1, 0), (0, -1)}` simultaneously have rational angle `jπ/n` and rational circle coordinates `(p, q) ∈ ℚ²`.
   - Proves general prime square irrationality `rat_sq_ne_prime` (`q² ≠ p`), `two_mul_rat_sq_ne_one`, and the Pythagorean `(3/5, 4/5)` irrational-angle corollary (`pythagorean_345_angle_irrat`).
2. **Multi-Key CUSUM Dilution vs. Aggregate L1 Flux (`MultiKeyCusumDilution.lean`, `8` theorems):**
   - [`GreatWorkLean/MultiKeyCusumDilution.lean`](GreatWorkLean/MultiKeyCusumDilution.lean): Formalizes `perKeyFold` vs. aggregate L1 `aggFold` across `Fin d → ℚ`, proving `perKeyFold_zero_of_le` vs. `dilution_escapes_per_key`, single-hot dominance (`agg_catches_single_hot`), the concrete 4-key witness (`dilution_witness_4d`: `0` per-key vs. `9 > 8` aggregate), and `.formal`/`.hypothesis` ledger gates.
3. **Extended Parity Fixtures & Ledger Sync:**
   - [`scripts/verify_parity_fixtures.py`](scripts/verify_parity_fixtures.py): Expanded to `9/9` exact-rational tests adding `test_multi_key_cusum_dilution_vs_aggregate_l1` and `test_cardinal_poles_pythagorean_345_nonpole`.
   - [`README.md`](README.md): Backfilled live Zenodo DOI `10.5281/zenodo.25308494` for `v0.5.8`.

## Verification Counts

- `lake build` (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`): `5370` jobs, `0` errors, `0` `sorry`, `0` custom axioms.
- `scripts/check_axioms.lean`: **717** theorems audited (`BAD=0`).
- `scripts/check_all_env_axioms.lean` + `scripts/check_signflip.lean`: exact `1:1` parity (`PARITY_DIFF_COUNT=0`), `SignFlip` `101` theorems (`BAD 0`).
- `scripts/check_repo_counts.py`: `modules=78, imports=78, lean_files=82, axioms=717`.
- `scripts/verify_parity_fixtures.py`: `9/9 OK`.

## Honest Scope

All statements certify exact mathematical theorems under their stated hypotheses cleanly inside `[FORMAL]`. Empirical hypotheses and runtime multi-key policies live outside the Lean kernel in [`BRIDGE.md`](BRIDGE.md).
