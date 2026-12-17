# great-work-lean v0.5.10

## Overview (+2 Content Modules, +18 Audited User Theorems)

Expands `great-work-lean` from `v0.5.9` (`78` content modules, `717` user theorems, Zenodo `10.5281/zenodo.25309191`) to **`80` content modules** (`84` `.lean` files) and **`735` user theorems** (`BAD 0`, `1:1` parity with `AXIOMS.txt`):

1. **Chebyshev-Cyclotomic Niven Bridge (`NivenChebyshevBridge.lean`, `9` theorems):**
   - [`GreatWorkLean/NivenChebyshevBridge.lean`](GreatWorkLean/NivenChebyshevBridge.lean): Defines monic integer Lucas-Chebyshev polynomials `twiceCheb m : ℤ[X]` (`C₀ = 2`, `C₁ = X`, `C_{m+2} = X * C_{m+1} - C_m`), proves `twiceCheb_natDegree` (`m`) and `twiceCheb_monic` (`m ≥ 1`), proves `C_m(2 cos θ) = 2 cos(m θ)`, and exhibits the explicit monic algebraic-integer root polynomial `twiceCheb n - (-1)^j * 2` for `2 cos (jπ/n)`—closing the Chebyshev extension in `OPEN_PROBLEMS.md` Item `#2`.
2. **Polymorphic Audit Hash-Chain & Trace-Wide Nonce Ledger (`AuditChainAndNonceSoundness.lean`, `9` theorems):**
   - [`GreatWorkLean/AuditChainAndNonceSoundness.lean`](GreatWorkLean/AuditChainAndNonceSoundness.lean): Proves arbitrary-index hash-chain tamper detection (`chainFold_tamper_at`), length-anchored truncation resistance (`taggedChain_tamper`), monotonic `Finset` nonce cardinality (`accept_strict_mono_card`), global replay uniqueness across arbitrary traces (`accept_unique_trace_idx`), and permanent revocation (`revoke_blocks_trace`).
3. **Extended Parity Fixtures (`verify_parity_fixtures.py`):**
   - [`scripts/verify_parity_fixtures.py`](scripts/verify_parity_fixtures.py): Expanded to `11/11` exact-rational tests adding `test_twice_chebyshev_recurrence_identities` and `test_tagged_chain_tamper_and_truncation`.

## Verification Counts

- `lake build` (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`): `5374` jobs, `0` errors, `0` `sorry`, `0` custom axioms.
- `scripts/check_axioms.lean`: **735** theorems audited (`BAD=0`).
- `scripts/check_all_env_axioms.lean` + `scripts/check_signflip.lean`: exact `1:1` parity (`PARITY_DIFF_COUNT=0`), `SignFlip` `101` theorems (`BAD 0`).
- `scripts/check_repo_counts.py`: `modules=80, imports=80, lean_files=84, axioms=735`.
- `scripts/verify_parity_fixtures.py`: `11/11 OK`.

## Honest Scope

All statements certify exact mathematical theorems under their stated hypotheses cleanly inside `[FORMAL]`. Empirical hypotheses and concrete SHA-256 runtime commitments stay outside the Lean kernel in [`BRIDGE.md`](BRIDGE.md).
