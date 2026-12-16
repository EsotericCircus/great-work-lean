# great-work-lean v0.5.7

## Overview (+9 Content Modules, +111 Audited User Theorems)

Expands `great-work-lean` from `v0.5.6` (`60` content modules, `518` user theorems) to **`69` content modules** (`73` `.lean` files) and **`629` user theorems** (`BAD 0`, `1:1` parity with `AXIOMS.txt`), closing Issue `#16` momentum-delay monotonicity, the negative-momentum even-delay parity bifurcation, the 6-module `postman-shoebox` verification batch, and `OPEN_PROBLEMS.md` Target #3 (KL data-processing equality):

1. **General $d$-Step Momentum-Delay Monotonicity & Negative-`m` Parity Bifurcation:**
   - [`GreatWorkLean/MomentumDelayMonotonicity.lean`](GreatWorkLean/MomentumDelayMonotonicity.lean) (`15` theorems): Proves `momDelayEdge_strictAnti` (`momDelayEdge d₂ m < momDelayEdge d₁ m`) for all `1 ≤ d₁ < d₂` and `0 ≤ m < 1`, exact `d = 1` (`1 - m`) and `m = 0` specializations, `O(1/d)` decay, and complex characteristic root `P_d(e^{i θ}) = 0` (Issue `#16`).
   - [`GreatWorkLean/NegativeMomentumFlip.lean`](GreatWorkLean/NegativeMomentumFlip.lean) (`9` theorems): Proves the exact `z = -1` parity split (`g - 2(1 + m)` for even `d = 2k` vs. `2(1 + m) + g > 0` for odd `d = 2k + 1`), `2(1 + m) < 1 - m ↔ m < -1/3`, universal IVT existence of an unstable real root `z < -1` when `2(1 + m) < g`, and the `(d = 2, m = -9/10, g = 3/10)` Jury-insufficiency witness.
2. **Signal Integrity, Provenance Gates & Matched-Pair Control:**
   - [`GreatWorkLean/TailRatioAndSeamGuard.lean`](GreatWorkLean/TailRatioAndSeamGuard.lean) (`12` theorems): Pointwise tail-ratio drift gate rejecting `(piDist, xDist)` for `τ < 4`, clamped seam-flux singularity vs. `guardedFlux`, and epoch disjoint-subset quenching (`k ≤ U.card`).
   - [`GreatWorkLean/ProvenanceGateAndBellBounds.lean`](GreatWorkLean/ProvenanceGateAndBellBounds.lean) (`18` theorems): Typed provenance promotion contract blocking unbacked `.metaphor`/`.unknown` upgrades, 4-valued zero-silent-failure verdicts, synthetic weight lock, and exact Stirling / `Bell(9) = 21147` Bonferroni bounds.
   - [`GreatWorkLean/MatchedPairLiftControl.lean`](GreatWorkLean/MatchedPairLiftControl.lean) (`15` theorems): Rational matched-pair `totalLift`/`meanLift` algebra, clone zero-lift rejection under `0 < δ`, antisymmetry, telescopic transitivity, sign-flip cancellation, shift/permutation invariances, and uniform margin ceiling.
3. **Conformal Eikonal Optics, Spectral Concentration & Gauge-Invariant Subcriticality:**
   - [`GreatWorkLean/ConformalEikonalInvariants.lean`](GreatWorkLean/ConformalEikonalInvariants.lean) (`12` theorems): Conformal metric group action & ratio invariance, radial Eikonal turning-point barrier (`b = n * r`), monotone index envelope, and refractive switching contrast.
   - [`GreatWorkLean/SpectralConcentrationBounds.lean`](GreatWorkLean/SpectralConcentrationBounds.lean) (`11` theorems): Two-region spectral concentration/leakage partition (`concRatio + leakRatio = 1`), exact `4/5` floor equivalence (`λ₀ = 0.8`), `1/5` leakage cap, energy-transfer monotonicity, and scale invariance.
   - [`GreatWorkLean/GaugeInvariantRatioAndSubcriticality.lean`](GreatWorkLean/GaugeInvariantRatioAndSubcriticality.lean) (`10` theorems): Closed-loop discrete coboundary gauge invariance (`∑ (φ (σ i) - φ i) = 0`), coordinate scale-drift invariance, `2:1` intrinsic split, and subcritical Froude gate (`Fr = 6/100`).
4. **KL Data-Processing Equality Characterization (`OPEN_PROBLEMS.md` Target #3):**
   - [`GreatWorkLean/KlDataProcessingEquality.lean`](GreatWorkLean/KlDataProcessingEquality.lean) (`9` theorems): Exact Bayesian posterior KL chain-rule deficit (`klDiv_markov_gap_eq`), necessary-and-sufficient proportionality equality `iff` (`klDiv_markov_eq_iff_prop`), normalized strict contraction (`klDiv_markov_eq_iff_norm`, `klDiv_markov_strict_of_ne`), and `I₂` / `U₂` boundary witnesses.

## Verification Counts

- `lake build` (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`): `4758` jobs, `0` errors, `0` `sorry`, `0` custom axioms.
- `scripts/check_axioms.lean`: **629** theorems audited (`BAD=0`).
- `scripts/check_all_env_axioms.lean` + `scripts/check_signflip.lean`: exact `1:1` parity (`PARITY_DIFF=0`), `SignFlip` `101` theorems (`BAD 0`).
- `scripts/check_repo_counts.py`: `modules=69, imports=69, lean_files=73, axioms=629`.

## Honest Scope

All statements certify exact mathematical theorems under their stated hypotheses cleanly inside `[FORMAL]`. Empirical hypotheses, physical analogies, and conceptual bridges reside outside the Lean kernel in [`BRIDGE.md`](BRIDGE.md).
