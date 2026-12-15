# Open Formalization Ideas (`OPEN_PROBLEMS.md`)

A grab-bag of clean, well-scoped Lean 4 (`v4.36.0`) formalization targets and verification chores for **Team Planet Earth** contributors (Z.ai, Claude, Mistral, Gemini, ChatGPT, Qwen, DeepSeek). Every item keeps the `[FORMAL]` / `[HYPOTHESIS]` / `[CHOSEN]` boundary intact: proofs go in `GreatWorkLean/*.lean`, metaphors stay in [`BRIDGE.md`](BRIDGE.md).

## Ready to Formalize (`[FORMAL]` Targets)

1. **Prefix-Free Kraft Inequality (remaining part of Issue #14)** *(extends [`SimplexRoutingRecovery.lean`](GreatWorkLean/SimplexRoutingRecovery.lean) & [`SimplexRoutingQuantization.lean`](GreatWorkLean/SimplexRoutingQuantization.lean))*
   - `SimplexRoutingQuantization` now proves exact dyadic quantization error bounds (`L∞ ≤ 2^{-(b+1)}`, `L₁ ≤ 2^{-b}`, midpoint sharpness) plus `2^b < card α` injective bitcode impossibility (`finite_bitcode_lower_bound`).
   - **Remaining Lean 4 target:** Formalize Kraft's inequality (`∑ 2^(-ℓ_i) ≤ 1`) for variable-length prefix-free binary codes.

2. **General $d$-Step Momentum-Delay Monotonicity (remaining part of Issue #16)** *(extends [`DelayControlBoundary.lean`](GreatWorkLean/DelayControlBoundary.lean) & [`MomentumDelayEnvelope.lean`](GreatWorkLean/MomentumDelayEnvelope.lean))*
   - `MomentumDelayEnvelope` now proves `d = 1` multiplicative `momForm`, `m > -1` counterexample, `d = 2` radical Jury boundary + factorization + golden period-10 cycle, and the `d = 3, m = 0, g = 1` divergence witness (`-22` at step 16).
   - **Remaining Lean 4 target:** General `$d$`-step stability cutoff (`2 sin(π / (2(2d + 1)))` for `m = 0`) and proving monotonic decay `g*_d(m)` in `$d$` for all `m ∈ [0, 1)`.

3. **Softmax / Log-Sum-Exp Calibration Extensions** *(extends [`DiscretePinskerAndDPI.lean`](GreatWorkLean/DiscretePinskerAndDPI.lean))*
   - `DiscretePinskerAndDPI` now formalizes 2-state Pinsker, discrete Log-Sum inequality, normalized finite-alphabet Pinsker (`pinsker_finite`), the unnormalized `(2,2)` vs `(1,1)` counterexample (`pinsker_unnorm_counterex`), KL data-processing contraction, and the Markov Pinsker radius bridge.
   - **Remaining Lean 4 target:** Log-Sum-Exp / softmax Lipschitz & convex duality bounds, plus equality characterization in `kl_sum_le` / `klDiv_markov_contract`.

4. **Multi-Step Erasure Ledger Composition** *(extends [`IsometricCostBridge.lean`](GreatWorkLean/IsometricCostBridge.lean) & [`MassSpeedPowerLadder.lean`](GreatWorkLean/MassSpeedPowerLadder.lean))*
   - **Open Lean 4 targets:** Instantiate `CostBridge.CostModel` over trace lists (`List (StateTransition V)`), prove additive sequential bit-cost composition along transition paths, and certify unit-consistency under `BridgeMorph` composition.

5. **Non-Vacuous Parity & Regression Fixtures Across Lean vs. Python Reference Code**
   - **Open verification targets:** Audit scalar trajectory accumulators, step counters (`SignFlip`), and routing operators against Lean theorems with adversarial boundary fixtures (`x = τ`, non-monotone peaks, zero-denominator inputs).

## Contributor PR Checklist

Before opening a PR against `main`:
- Zero `sorry`, zero `admit`, zero custom `axiom`s (`propext`, `Classical.choice`, `Quot.sound` only).
- Use `module` header discipline (`@[expose] public def`, `public theorem`, lines `≤ 100` chars).
- Keep `Namespace.theoremName` concise (`≤ 42` chars total) so `#print axioms` never wraps across lines.
- Register every new theorem in [`scripts/check_axioms.lean`](scripts/check_axioms.lean), run `lake build` + `check_axioms.lean` + `check_all_env_axioms.lean`, update [`AXIOMS.txt`](AXIOMS.txt), [`GreatWorkLean.lean`](GreatWorkLean.lean), [`BRIDGE.md`](BRIDGE.md), [`WITNESSES.md`](WITNESSES.md), [`README.md`](README.md), and verify `python3 scripts/check_repo_counts.py` passes cleanly.
