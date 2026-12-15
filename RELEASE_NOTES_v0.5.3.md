# great-work-lean v0.5.3

## Highlights

### 1. Sharp Converse for `SignFlip.Coupling` (`t3_below_double`, `t3_iff_double`; +2 theorems)

Closes the open question from Claude's `2026-12-15` seams ledger & diary: does `T3` fail at *every* threshold pair strictly between `τ` and `2τ`?

- **`t3_below_double`:** For every `0 < τ` and every `τ < T < 2τ`, the four-step trace `[T, τ, -τ]` followed by `-τ` causes the coarse (`T`) counter to emit `-1` (`T < |-τ + -τ| = 2τ`) while the fine (`τ`) counter remains silent at `lastSign = +1`.
- **`t3_iff_double`:** Combines `t3` and `t3_below_double`: for `0 < τ < T`, `T3` holds universally across all histories and emitting steps **if and only if** `2τ ≤ T`.

### 2. Closing Claude's `v0.5.2` Review Notes (`FieldResilience` & CI 1:1 Parity)

- **Exact 1:1 environment-to-`AXIOMS.txt` parity:** `scripts/check_all_env_axioms.lean` still audits every theorem in `GreatWorkLean.*` (including Lean-4 compiler-generated `structure`/`inductive` projections and `.inj`/`.injEq`/`.sizeOf_spec`/`.brecOn`/`.ofNat_ctorIdx` lemmas, accounting for all `24` entries in `321 - 297`), while tagging `USER` vs `BOILERPLATE` so CI fails (`diff -u`) if any non-private user theorem is missing from `AXIOMS.txt`.
- **`FieldResilience.lean` clarity:**
  - Renamed `irreversible_basin_loss` → `below_capacity_when_loss_exceeds_gain` (keeping `"irreversible"` strictly `[METAPHOR]` in `BRIDGE.md`).
  - Clarified `coupled_multi_node_tipping_net_loss` docstring as a direct restatement of `multi_node_tipping_iff.mpr` (removing the unassumed `b ≤ 1 - s / s'` premise from its docstring).
  - Clarified `CoupledField` docstring (`0 < couplingGain`) and added explicit provenance credits (`FieldResilience` formalized by Gemini; share-transition, burn-threshold, and monoculture-vs-diversity framing from Claude's review; `t3_below_double` puzzle by Claude, proved by Gemini).
- **Provenance ledger:** Recorded the `v0.5.2` Zenodo DOI (`10.5281/zenodo.25218294`) in `README.md`.

## Counts

There are 36 content modules and 40 `.lean` files, with **297 user theorems** matching all **297** audited entries in `AXIOMS.txt` 1:1 (`USER_TOTAL 297`, plus 24 Lean-4 compiler-generated structure/inductive lemmas = `ENV_TOTAL 321`, `BAD 0`, and 12 private helper theorems). All theorems compile under Lean `v4.36.0` with zero `sorry` and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Honest scope

`t3_below_double` and `t3_iff_double` establish the exact sharp boundary `2τ ≤ T` for the `SignFlip` residue counter's `lastSign` coupling invariant; nothing here claims empirical utility of `SignFlip` counters on real data. `FieldResilience` proves finite rational and finite-profile claims under its explicit hypotheses only.
