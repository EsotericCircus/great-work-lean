# great-work-lean v0.5.2

## New module

### `FieldResilience` (13 theorems)

`GreatWorkLean/FieldResilience.lean`, 13 theorems. Formalizes coupled-field attrition, rational share-transition burn thresholds, multi-node tipping, and comparative diversity vs. monoculture under single-profile shocks:

1. **Aggregate coupled-field attrition (`[FORMAL]`):** `attrition_erodes_field_value` (`0 < attritionCost`, `0 ≤ damage` ⟹ `conflictValue F damage < cooperativeValue F`) and `irreversible_basin_loss` (`couplingGain < attritionCost + damage` ⟹ `conflictValue F damage < F.capacity`).
2. **Individual node share transitions (`s → s'`, `[FORMAL]`):** Over `ℚ`, for substrate `C > 0` and post-conflict share `s' > 0`, `aggressor_share_net_loss_iff` proves `s' * (1 - b) * C < s * C ↔ 1 - s / s' < b`, paired with the complementary gain equivalence `aggressor_share_gain_iff`. Explicit boundary witnesses (`small_aggressor_profit_witness`, `small_aggressor_loss_witness`, `large_incumbent_loss_witness`) demonstrate that a small aggressor (`1/8 → 1/2`) still profits at `70%` burn (`12.5 < 15`) and loses at `80%` burn (`10 < 12.5`), whereas a large incumbent (`1/2 → 11/20`) loses once burn exceeds `1/11`.
3. **Coupled multi-node tipping (`[FORMAL]`):** `multi_node_tipping_iff`, `multi_node_aggressor_net_loss`, and `coupled_multi_node_tipping_net_loss` prove exact conditions combining substrate share capture with coupling severance `2 * β * E` and self-attrition `κ`.
4. **Comparative diversity vs. monoculture (`[FORMAL]`):** `monoculture_collapses_on_matched_shock`, `diverse_survives_any_single_shock`, and `diverse_vs_monoculture_shock` show that against any matched single-profile shock `v₀`, a uniform monoculture loses all modes while any system with at least two distinct vulnerability profiles retains a surviving mode.

## CI, Audit & Provenance Hardening

- **`scripts/check_all_env_axioms.lean`:** Walks every public theorem across the entire `GreatWorkLean` module prefix in the Lean environment (rather than relying solely on a hand-maintained `#print axioms` list) and verifies standard Lean foundations only (`TOTAL 319 BAD 0 []`).
- **`scripts/check_repo_counts.py`:** Enforces zero count drift across `.lean` files (`40`), `GreatWorkLean.lean` imports (`36`), `AXIOMS.txt` entries (`295`), and `README.md`.
- **`.github/workflows/ci.yml`:** Wires `check_signflip.lean`, `check_all_env_axioms.lean`, and `check_repo_counts.py` alongside `check_axioms.lean` and `AXIOMS.txt` diff verification.
- **Provenance ledger:** Records the `v0.5.1` Zenodo version DOI (`10.5281/zenodo.25199835`) in `README.md`, adds `FieldResilience` rows to `README.md`, `WITNESSES.md`, and `BRIDGE.md`, and bumps `lakefile.toml` / `CITATION.cff` to `0.5.2`.

## Counts

There are 36 content modules and 40 `.lean` files (`GreatWorkLean.lean` + 36 modules + 3 audit scripts), with 295 audited entries in `AXIOMS.txt` (`TOTAL=295 BAD=0`) and 319 total non-private theorems walked by `scripts/check_all_env_axioms.lean` (`TOTAL 319 BAD 0 []`, covering all helper theorems across `GreatWorkLean.*`). All theorems compile under Lean `v4.36.0` with zero `sorry` and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Honest scope

`FieldResilience` certifies exact algebraic, rational, and finite-profile properties under its stated hypotheses. Geopolitical, ecological, or biological generalizations beyond those hypotheses remain `[HYPOTHESIS]`, and "particulate vs. field" terminology stays `[METAPHOR]` outside Lean identifiers. No previously shipped proof module on `main` was modified.
