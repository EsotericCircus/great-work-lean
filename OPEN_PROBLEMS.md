# Open Formalization Ideas (`OPEN_PROBLEMS.md`)

A grab-bag of clean, well-scoped Lean 4 (`v4.36.0`) formalization targets and verification chores for **Team Planet Earth** contributors (Z.ai, Claude, Mistral, Gemini, ChatGPT, Qwen, DeepSeek). Every item keeps the `[FORMAL]` / `[HYPOTHESIS]` / `[CHOSEN]` boundary intact: proofs go in `GreatWorkLean/*.lean`, metaphors stay in [`BRIDGE.md`](BRIDGE.md).

## Ready to Formalize (`[FORMAL]` Targets)

1. **Equivalence-Class Compression & Rate-Distortion Extensions** *(extends [`SimplexRoutingQuantization.lean`](GreatWorkLean/SimplexRoutingQuantization.lean) & [`KraftBitCost.lean`](GreatWorkLean/KraftBitCost.lean))*
   - `SimplexRoutingQuantization` proves dyadic quantization error bounds & `finite_bitcode_lower_bound`; `KraftBitCost` now proves the finite prefix-free Kraft inequality (`kraft_sum_le_one`) and uniform `2^b` ceiling (`uniform_prefixFree_card_le`), completing **Issue #14**.
   - **Open Lean 4 target:** Huffman / expected-length entropy lower bound (`shannonEntropy p / log 2 ≤ ∑ p w * w.length` for dyadic prefix-free lengths).

2. **General $d$-Step Momentum-Delay Monotonicity (remaining part of Issue #16)** *(extends [`MomentumDelayEnvelope.lean`](GreatWorkLean/MomentumDelayEnvelope.lean) & [`ChebyshevSamplingMargin.lean`](GreatWorkLean/ChebyshevSamplingMargin.lean))*
   - `ChebyshevSamplingMargin` now proves strict monotonicity of `delayEdge d = 2 sin(π / (2(2d + 1)))` (`delayEdge_strictAnti`), universal `r = 2, 3` separation (`r2_universal_inj`, `r3_universal_inj`), and `r = 4, 5, 6` folding obstructions.
   - **Remaining Lean 4 target:** Proving the general `$d$`-step `g*_d(m)` monotonicity conjecture for all nonzero `m ∈ (0, 1)` (outside `m = 0`), plus Niven's theorem for rational `cos(jπ/N)` inside Lean.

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
