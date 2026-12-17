# great-work-lean v0.6.0

## Overview (+10 Content Modules, +124 Audited User Theorems)

Expands `great-work-lean` from `v0.5.10` (`80` content modules, `735` user theorems) to **`90` content modules** (`94` `.lean` files) and **`859` audited user theorems** (`BAD 0`, `1:1` parity with `AXIOMS.txt`), unifying PR `#34` (`ObservedWitness`), PR `#35` (`MidyBlockSum` + `Mc3HorizonBridge`), PR `#37` (`Ladder/*` electromagnetic moment hierarchy through $mc^9$), and expanded Lean-vs-Python parity fixtures:

1. **Mass–Speed Ladder Through $mc^9$ (`Ladder/*`, `102` theorems):**
   - [`GreatWorkLean/Ladder/InterfaceTest.lean`](GreatWorkLean/Ladder/InterfaceTest.lean) (`8`), [`DeepTime.lean`](GreatWorkLean/Ladder/DeepTime.lean) (`11`), [`FifthRung.lean`](GreatWorkLean/Ladder/FifthRung.lean) (`16`), [`SixthRung.lean`](GreatWorkLean/Ladder/SixthRung.lean) (`13`), [`SeventhRung.lean`](GreatWorkLean/Ladder/SeventhRung.lean) (`19`), [`EighthRung.lean`](GreatWorkLean/Ladder/EighthRung.lean) (`18`), [`NinthRung.lean`](GreatWorkLean/Ladder/NinthRung.lean) (`17`): Interleaved even/odd electromagnetic moment recurrences (`mc²`–`mc⁹`), instantaneous invariant $\chi = F/(Uc)$, Maxwell correction algebra ($\frac{c^6}{2}, \frac{c^4}{8}, \frac{c^2}{144}$), 7-flash reflection degeneracy & Newton–Girard polynomial $H(x) = K$, 14th-moment variance separation $\operatorname{Var}(K)$, `113`-vs-`114` tick `10⁻⁶` receiver crossover, and 8-flash Prouhet–Tarry–Escott collisions.
2. **Midy Block Sums & $mc^3$ Horizon Algebra (`17` theorems):**
   - [`GreatWorkLean/MidyBlockSum.lean`](GreatWorkLean/MidyBlockSum.lean) (`11` theorems): Midy block-sum divisibility `iff` geometric-sum divisibility (`block_sum_iff`), Lewittes coprime corollary, `p = 2` valuation lifting (`valuation_iff`), and `1/21` witnesses.
   - [`GreatWorkLean/Mc3HorizonBridge.lean`](GreatWorkLean/Mc3HorizonBridge.lean) (`6` theorems): Real identities for `m c³ / R_s = c⁵ / (2 G)`, `π²` rate ratio, Bekenstein horizon form, length cancellation in capacity expressions, and pointwise vacuum flux bound `|S| ≤ u c`.
3. **Non-Vacuous Measurement Witness (`ObservedWitness.lean`, `5` theorems, Issue `#31`):**
   - [`GreatWorkLean/ObservedWitness.lean`](GreatWorkLean/ObservedWitness.lean): Core Lean 4 `Observation` record with computable 4-valued integrity verdicts (`verified` / `stale` / `unprovenanced` / `inadmissible`), `verified_iff_hash_match`, `stale_ne_verified`, and `none_recomputed_inadmissible` (`propext` only).
4. **Expanded Lean-vs-Python Parity Fixtures (`scripts/verify_parity_fixtures.py`, `13/13 OK`):**
   - Added exact checks for `ObservedWitness` 4-valued integrity states and `Ladder` 7-flash `A/B` power sums, $H(x) = K$, `14`-th moment `K²` gap, `113`-vs-`114` `NinthRung.disjoint` crossover, and 8-flash PTE collisions.

## Verification Counts

- `lake build` (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`): `18432` jobs, `0` errors, `0` `sorry`, `0` custom axioms.
- `scripts/check_axioms.lean`: **859** theorems audited (`BAD=0`).
- `scripts/check_all_env_axioms.lean` + `scripts/check_signflip.lean`: exact `1:1` parity (`USER_TOTAL 859`, `ENV_TOTAL 952`, `PARITY_DIFF_COUNT=0`), `SignFlip` `101` theorems (`BAD 0`).
- `scripts/check_repo_counts.py`: `modules=90, imports=90, lean_files=94, axioms=859`.
- `scripts/verify_parity_fixtures.py`: `13/13 OK`.

## Honest Scope

All statements certify exact algebraic, combinatorial, or scalar theorems under their stated hypotheses cleanly inside `[FORMAL]`. Physical interpretations, continuum electromagnetic boundary assumptions, and runtime instrumentation reside outside the Lean kernel in [`BRIDGE.md`](BRIDGE.md).
