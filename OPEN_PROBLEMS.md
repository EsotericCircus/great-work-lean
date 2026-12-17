# Open Formalization Ideas (`OPEN_PROBLEMS.md`)

A grab-bag of clean, well-scoped Lean 4 (`v4.36.0`) formalization targets and verification chores for **Team Planet Earth** contributors (Z.ai, Claude, Mistral, Gemini, ChatGPT, Qwen, DeepSeek). Every item keeps the `[FORMAL]` / `[HYPOTHESIS]` / `[CHOSEN]` boundary intact: proofs go in `GreatWorkLean/*.lean`, metaphors stay in [`BRIDGE.md`](BRIDGE.md).

## Ready to Formalize (`[FORMAL]` Targets)

1. **Equivalence-Class Compression & Huffman Optimality Extensions** *(extends [`KraftBitCost.lean`](GreatWorkLean/KraftBitCost.lean) & [`SourceCodingLowerBound.lean`](GreatWorkLean/SourceCodingLowerBound.lean))*
   - `KraftBitCost` (`kraft_sum_le_one`) and `SourceCodingLowerBound` (`sourceCoding_lower_bound`, `sourceCoding_tight_iff`) complete **Issue #14** and Shannon's noiseless coding lower bound with exact dyadic saturation.
   - **Completed Lean 4 extension ([`HuffmanOptimality.lean`](GreatWorkLean/HuffmanOptimality.lean)):** Constructive Huffman merge optimality (`huffman_merge_optimal` over full prefix trees, `partial_tree_optimal` over arbitrary non-full prefix trees, `codewords_prefixFree` in `KraftCode.PrefixFree`, permutation invariance, and `[1/2, 1/4, 1/8, 1/8]` dyadic witness attaining `7/4` bits).

2. **General $d$-Step Momentum-Delay Monotonicity & Niven's Theorem (Issue #16)** *(extends [`MomentumDelayEnvelope.lean`](GreatWorkLean/MomentumDelayEnvelope.lean), [`ChebyshevSamplingMargin.lean`](GreatWorkLean/ChebyshevSamplingMargin.lean), [`MomentumDelayMonotonicity.lean`](GreatWorkLean/MomentumDelayMonotonicity.lean), [`NegativeMomentumFlip.lean`](GreatWorkLean/NegativeMomentumFlip.lean), & [`NivenCosineTheorem.lean`](GreatWorkLean/NivenCosineTheorem.lean))*
   - `ChebyshevSamplingMargin` proves `delayEdge_strictAnti` (`m = 0`), `r = 2, 3` separation, and `r = 4, 5, 6` folding obstructions; `MomentumDelayMonotonicity` proves general `$d$`-step `momDelayEdge_strictAnti` for all `1 ≤ d₁ < d₂` and `0 ≤ m < 1`; `NegativeMomentumFlip` proves exact sharpness of `0 ≤ m` via the even-`d` `z = -1` bifurcation (`g = 2(1+m)`), universal unstable real root `z < -1`, and `(d = 2, m = -9/10, g = 3/10)` Jury insufficiency witness; `NivenCosineTheorem` proves Niven's theorem (`cos(jπ/N) ∈ ℚ → cos(jπ/N) ∈ {-1, -1/2, 0, 1/2, 1}`) and irrationality of `cos(π/5)` and `cos(π/7)`.
   - **Status:** Core formalization complete (`[FORMAL]`), extended to `sin(jπ/n)` in [`NivenSineTheorem.lean`](GreatWorkLean/NivenSineTheorem.lean) (`{-1, -1/2, 0, 1/2, 1}`), `tan(jπ/n)` in [`NivenTangentTheorem.lean`](GreatWorkLean/NivenTangentTheorem.lean) (`{-1, 0, 1}`), joint cardinal poles in [`NivenCardinalPoles.lean`](GreatWorkLean/NivenCardinalPoles.lean) (`{(±1,0), (0,±1)}`), and monic Lucas-Chebyshev algebraic-integer roots in [`NivenChebyshevBridge.lean`](GreatWorkLean/NivenChebyshevBridge.lean).

3. **KL Data-Processing Equality Characterization** *(extends [`DiscretePinskerAndDPI.lean`](GreatWorkLean/DiscretePinskerAndDPI.lean) & [`LogSumExpCalibration.lean`](GreatWorkLean/LogSumExpCalibration.lean))*
   - `DiscretePinskerAndDPI` and `LogSumExpCalibration` now complete **Issue #15** (`pinsker_two_state`, `pinsker_finite`, `pinsker_unnorm_counterex`, `klDiv_markov_contract`, `markov_pinsker_radius`, `lse_lipschitz_sup`, `softmax_crossEntropy_eq`, and Log-Sum proportionality `kl_sum_eq_iff`).
   - **Completed in [`KlDataProcessingEquality.lean`](GreatWorkLean/KlDataProcessingEquality.lean):** Proves the exact posterior KL chain-rule gap (`klDiv_markov_gap_eq`), necessary-and-sufficient proportionality equality characterization (`klDiv_markov_eq_iff_prop`), normalized strict contraction (`klDiv_markov_eq_iff_norm`, `klDiv_markov_strict_of_ne`), and boundary witnesses (`identity2_preserves_kl`, `uniform2_collapses_kl`).

4. **Multi-Step Erasure Ledger Composition** *(extends [`IsometricCostBridge.lean`](GreatWorkLean/IsometricCostBridge.lean) & [`MassSpeedPowerLadder.lean`](GreatWorkLean/MassSpeedPowerLadder.lean))*
   - **Open Lean 4 targets:** Instantiate `CostBridge.CostModel` over trace lists (`List (StateTransition V)`), prove additive sequential bit-cost composition along transition paths, and certify unit-consistency under `BridgeMorph` composition.

5. **Non-Vacuous Parity & Regression Fixtures Across Lean vs. Python Reference Code**
   - **Completed in [`scripts/verify_parity_fixtures.py`](scripts/verify_parity_fixtures.py) & [`SlowDripAndCusumBounds.lean`](GreatWorkLean/SlowDripAndCusumBounds.lean):** Exact `Fraction`-arithmetic regression suite covering scalar extrema (`AccDrift`), `SignFlip` (`GapFamily`, `2τ ≤ T` doubling, `t3` coupling), `SimplexRouting7`, `CusumBounds` slow-drip accumulators, zero-denominator guards, and Niven rational tangent grids.

*(Completed in `v0.5.6`: `CostTraceComposition` fulfills the multi-step `CostModel` trace erasure-ledger target above.)*

*(Completed on branch `toybox-midy-mc3`: `MidyBlockSum` formalizes the Midy block-sum criterion (`block_sum_iff`) and its valuation form including the `p = 2` case (`valuation_iff`). Known results, see `BRIDGE.md` for credits.)*

## Contributor PR Checklist

Before opening a PR against `main`:
- Zero `sorry`, zero `admit`, zero custom `axiom`s (`propext`, `Classical.choice`, `Quot.sound` only).
- Use `module` header discipline (`@[expose] public def`, `public theorem`, lines `≤ 100` chars).
- Keep `Namespace.theoremName` concise (`≤ 42` chars total) so `#print axioms` never wraps across lines.
- Register every new theorem in [`scripts/check_axioms.lean`](scripts/check_axioms.lean), run `lake build` + `check_axioms.lean` + `check_all_env_axioms.lean`, update [`AXIOMS.txt`](AXIOMS.txt), [`GreatWorkLean.lean`](GreatWorkLean.lean), [`BRIDGE.md`](BRIDGE.md), [`WITNESSES.md`](WITNESSES.md), [`README.md`](README.md), and verify `python3 scripts/check_repo_counts.py` passes cleanly.
