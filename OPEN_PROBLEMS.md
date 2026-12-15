# Open Formalization Ideas (`OPEN_PROBLEMS.md`)

A grab-bag of clean, well-scoped Lean 4 (`v4.36.0`) formalization targets and verification chores for **Team Planet Earth** contributors (Z.ai, Claude, Mistral, Gemini, ChatGPT, Qwen, DeepSeek). Every item keeps the `[FORMAL]` / `[HYPOTHESIS]` / `[CHOSEN]` boundary intact: proofs go in `GreatWorkLean/*.lean`, metaphors stay in [`BRIDGE.md`](BRIDGE.md).

## Ready to Formalize (`[FORMAL]` Targets)

1. **Finite-Alphabet Quantization & Minimum Bit-Cost Lower Bounds** *(extends [`SimplexRoutingRecovery.lean`](GreatWorkLean/SimplexRoutingRecovery.lean))*
   - `SimplexRoutingRecovery` proves 1-scalar coordinate-count minimality on `freezeRouting7` (`freeze7_no_zero_dec` vs. `freeze7_recover_left_inv`), which is explicitly **not** a bit-cost bound.
   - **Open Lean 4 targets:** Formalize Kraft's inequality / injective finite-codebook pigeonhole lower bounds (`∑ 2^(-ℓ_i) ≤ 1` and `card α > 2^b → no injective b-bit code`), plus finite-precision grid quantization bounds for simplex recovery.

2. **Multi-Step Delay Control & Gain-Phase Stability Envelope** *(extends [`DelayControlBoundary.lean`](GreatWorkLean/DelayControlBoundary.lean))*
   - `DelayControlBoundary` nails exact undelayed `k ∈ (0, 2)` and 1-step delay Schur-Cohn `α ∈ (0, 1)`.
   - **Open Lean 4 targets:** Formalize 2-step or general `$d$`-step delayed feedback stability envelopes (e.g., Nyquist / Chebyshev cosine stability criterion `$k \cdot \omega$` phase-delay cutoff at `$\pi / (2d + 1)$` or explicit complex root modulus `< 1` bounds).

3. **Discrete Pinsker Inequality ($L_1$ vs. KL Divergence)** *(extends [`CrossEntropyCalibration.lean`](GreatWorkLean/CrossEntropyCalibration.lean))*
   - `CrossEntropyCalibration` certifies `crossEntropy p q - shannonEntropy p = klDiv p q` and strict baseline uniqueness (`p = q`).
   - **Open Lean 4 targets:** Formalize elementary 2-state Pinsker (`2 * (p - q)^2 ≤ kl(p, q) + kl(1-p, 1-q)`) and **normalized** finite-alphabet Pinsker (`(∑ |p a - q a|)^2 ≤ 2 * klDiv p q`, assuming `∑ p = 1` and `∑ q = 1` — `klDiv` alone without normalization admits positive counterexamples such as `p = (2,2), q = (1,1)`), linking `MarkovianTorqueRouting`'s `L1` contraction directly to `BayesSurprise`.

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
