# great-work-lean v0.5.1

## New module

`GreatWorkLean/MassSpeedPowerEpistemicBridge.lean`, 20 theorems. It extends the `m cⁿ` power ladder of v0.4.0 with three layers:

1. **Tombstone walls** (`[FORMAL]`). No rung `m cⁿ` is dimensionless, and no rung is a time. `m c³` minus an energy leaves exactly one speed.
2. **Constitutive quotients** (`[FORMAL]` dimensions and algebra):
   - `ρ c³ / ε` is a number flux (the Landauer erasure-budget flux).
   - `c³ A / (4 G ℏ)` is dimensionless (horizon nats).
   - `c⁴ / G` is a force.
   - `κ G² m³ / (ℏ c⁴)` and `G m / c³` are times.
   - Over `ℝ`, `5120 κ G² m³ / (ℏ c⁴) = 1280 · τ · I` is proven for every `κ`.
   - The trap is proven too: if `τ` is read as the Schwarzschild crossing time, the factor is `640`.
3. **Customs gate.** The physical evaporation law is a model, so it is never `.formal`. What Lean checks is the conditional `law → bridge`.

## Docs

- `docs/MC3_ONE_WHOLE_COMPREHENSION_2026-12-13.md` builds the bridge from `E = mc²` upward, one premise at a time, with four demonstrations and a ledger of what is closed and what is open.
- The `EpistemicDerivation` docstring now matches its constructors. `.formal` and `.observed` need a Lean proof. `.observed` does not check that anything was measured. The other three tiers can be asserted for any `P`.
- The README opens with a "read this first" note, adds the cold-rebuild flag, and shows the v0.5.0 version DOI.

## Counts

There are 32 content modules and 35 `.lean` files, with 251 non-private theorems and 12 private ones. The axioms used are `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. `AXIOMS.txt` matches the build output.

## Honest scope

This release proves dimensions and algebra. It does **not** prove that `mc³` measures information or that `mc⁴` is deep time. Those readings stay `[HYPOTHESIS]` until a defined information variable beats controls on held-out data. No `.lean` proof changed from `main` except docstrings.
