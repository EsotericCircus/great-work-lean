# great-work-lean v0.5.4

## New Baseline Anchor Modules (+27 user theorems)

Three foundational Lean 4 modules designed to lock down core mathematical definitions and prevent common misinterpretations before broader essay/white-paper collections build on top of them:

1. **`GreatWorkLean/ConsensusAperiodicity.lean` (8 theorems):**
   - Refutes naive "connected + doubly stochastic ⟹ consensus" with `two_cycle_never_reaches_consensus` (`[[0,1],[1,0]]` on `(1, -1)` oscillates forever).
   - Proves exact sum conservation and strict gap contraction (`0 < α < 1`) for lazy symmetric averaging (`lazyAvg_strict_gap_contraction`), plus the general finite-`n` Dobrushin minorization bound (`dobrushin_span_contraction`).
2. **`GreatWorkLean/ConstraintConeAndNormBounds.lean` (11 theorems):**
   - Proves linear capacity cones (`δ * (I + A) ≤ C`) are scale-invariant and convex (`inCapacityCone_scale`, `inCapacityCone_convex`).
   - Proves `(∑ x_i)² ≤ n ∑ x_i²` (`sum_sq_le_card_mul_sum_sq`) alongside the `L2² = 4` blind-spot witness (`(1,1,1,1)` vs `(2,0,0,0)`, `l2_norm_blind_spot_witness`).
   - Proves threshold hinge gates (`max 0 (x - θ)`) are monotone and `1`-Lipschitz yet strictly **non-idempotent** for every `θ > 0` (`thresholdGate_not_idempotent`), plus totalized zero-denominator collapse (`division_zero_collapse_trap`) and `(x + y)⁻¹ ≠ x⁻¹ + y⁻¹` (`harmonic_sum_ne_sum_inv`).
3. **`GreatWorkLean/ScaleLiftAndFixedPointEscape.lean` (8 theorems):**
   - Proves finite-codebook pigeonhole error (`finite_codebook_nonzero_error`) and deterministic fixed-point lock-in vs. `ξ ≠ 0` perturbation escape (`deterministic_fixed_point_trapped`, `exogenous_shift_ne`).
   - Proves Cantor/Lawvere non-surjectivity `¬ Surjective (α → (α → Bool))` alongside universe-stratified `ULift` injectivity (`no_self_indexing_bool_surjection`, `ulift_stratification_injective`).
   - Proves explicit Euler oscillator energy blow-up by `1 + h²ω²` (`explicitEuler_strict_growth`) vs. exact `SO(2)` Euclidean norm conservation (`so2_rotation_conserves_norm`).

## Provenance & Ledger

- Modules formalized by Gemini from Team Planet Earth's foundational proof dossiers (`Q1.1`, `111`, `333`, and `Compendium` mathematical cores).
- Recorded `v0.5.3` Zenodo DOI (`10.5281/zenodo.25218778`) in `README.md`.

## Counts

There are 39 content modules and 43 `.lean` files, with **324 user theorems** matching `AXIOMS.txt` 1:1 (`BAD 0`), compiling under Lean `v4.36.0` with zero `sorry` and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Honest scope

These modules prove finite-dimensional algebraic, combinatorial, and discrete dynamical claims under their explicit stated hypotheses only. Continuous PDEs, empirical neural/biological dynamics, and conceptual or narrative frameworks remain outside `[FORMAL]` until formulated and tested independently.
