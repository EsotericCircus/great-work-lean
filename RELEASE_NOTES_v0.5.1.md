# great-work-lean v0.5.1

## New modules

### `MassSpeedPowerEpistemicBridge` (20 theorems)

`GreatWorkLean/MassSpeedPowerEpistemicBridge.lean`, 20 theorems. It extends the `m cⁿ` power ladder of v0.4.0 with three layers:

1. **Tombstone walls** (`[FORMAL]`). No rung `m cⁿ` is dimensionless, and no rung is a time. Dividing `m c³` by a quantity with units of energy leaves units of speed (exponent subtraction: `dimMassSpeedPow 3 - dimEnergy = dimSpeed`).
2. **Constitutive quotients** (`[FORMAL]` dimensions and algebra):
   - `ρ c³ / ε` is a number flux (the Landauer erasure-budget flux).
   - `c³ A / (4 G ℏ)` is dimensionless (horizon nats).
   - `c⁴ / G` is a force.
   - `κ G² m³ / (ℏ c⁴)` and `G m / c³` are times.
   - Over `ℝ`, for nonzero `ℏ` and `c`, the model expressions satisfy `5120 κ G² m³ / (ℏ c⁴) = 1280 · τ · I` for every `κ`, where `τ = G m / c³` and `I = 4 κ G m² / (ℏ c)`.
   - The trap is proven too: using the Schwarzschild crossing time `2τ = 2 G m / c³` changes the factor to `640`.
3. **Customs gate.** The physical evaporation law is a model, so it is never `.formal`. What Lean checks is the conditional `law → bridge`.

### SignFlip: the threshold law is sharp at `2τ` (`GapFamily`, `Doubling`, `Coupling`; 31 theorems)

Three modules added to `GreatWorkLean/SignFlip/` (10 + 16 + 5 theorems):

- **`GapFamily.lean`** (`fam_live`): for every `0 < ε < τ`, `flipCount τ (fam τ ε) = 0` and `flipCount (τ + ε) (fam τ ε) = 1`. The non-monotone gap has no minimum width (`fam_live_1001`: a live pair at ratio 1001/1000).
- **`Doubling.lean`**: the doubling law. `flipCount_antitone_of_double`: `0 ≤ τ`, `2τ ≤ T` ⟹ `flipCount T xs ≤ flipCount τ xs` for every list. `antitone_iff_double`: for `0 < τ < T`, `(∀ xs, flipCount T xs ≤ flipCount τ xs) ↔ 2τ ≤ T`.
- **`Coupling.lean`** (`t3`): for `0 ≤ τ` and `2τ ≤ T`, both counters run from a fresh start on the same list, on any step where the coarse (`T`) counter emits, the fine (`τ`) counter's `lastSign` agrees afterwards; via the invariant `Coupled τ T f c` (`coupled_step`, `coupled_run`).

The gap family, the doubling-law conjecture and T3 are Zai's; the `Coupled` invariant and the Lean proofs of `Doubling.lean` and `Coupling.lean` are Claude's, integrated by Zai. All three modules pass the kernel audit and `scripts/check_signflip.lean` (`TOTAL 99 BAD 0`).

## Docs

- `docs/MC3_ONE_WHOLE_COMPREHENSION_2026-12-13.md` builds the bridge from `E = mc²` upward, one premise at a time, with four demonstrations and a ledger of what is closed and what is open.
- The `EpistemicDerivation` docstring now matches its constructors. `.formal` and `.observed` need a Lean proof. `.observed` does not check that anything was measured. The other three tiers can be asserted for any `P`.
- The README opens with a "read this first" note, adds the cold-rebuild flag, and shows the v0.5.0 version DOI.

## Counts

There are 35 content modules and 38 `.lean` files, with 282 non-private theorems matching all 282 audited entries in `AXIOMS.txt` (plus 12 private helper theorems not listed in `AXIOMS.txt`). For every listed entry, `scripts/check_axioms.lean` reports only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`.

## Honest scope

This release proves dimensions and algebra, and the sharpness of the sign-flip threshold at a doubling. It does **not** prove that `mc³` measures information or that `mc⁴` is deep time. Those readings stay `[HYPOTHESIS]` until a defined information variable beats controls on held-out data. No `.lean` proof already on `main` changed except docstrings; `MassSpeedPowerEpistemicBridge` and the three SignFlip modules are new. Nothing here shows that a SignFlip counter is useful on real data, and the SignFlip modules have not had an external review.
