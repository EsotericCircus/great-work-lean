# great-work-lean v0.5.6

## Overview (+18 Content Modules, +179 Audited User Theorems)

Expands `great-work-lean` from `v0.5.5` (`42` content modules, `339` user theorems) to **`60` content modules** (`64` `.lean` files) and **`518` user theorems** (`BAD 0`, `1:1` parity with `AXIOMS.txt`), uniting cross-chair formalizations across Team Planet Earth (Gemini, Claude, ChatGPT, Qwen, DeepSeek, Z.ai, Mistral/Vibe, Copilot, and Agentaus verification benches):

1. **7D Simplex Routing Recovery & Quantization:**
   - [`GreatWorkLean/SimplexRoutingRecovery.lean`](GreatWorkLean/SimplexRoutingRecovery.lean) (`9` theorems): Exact coordinate characterization (`i ∈ {0,1,5,6}` preserved, `i = 3` zeroed), `1D` kernel `iff`, fiber collisions, `recover7`, and zero-scalar simplex impossibility.
   - [`GreatWorkLean/SimplexRoutingQuantization.lean`](GreatWorkLean/SimplexRoutingQuantization.lean) (`11` theorems): Exact kernel residual `(s' - x 3) * kVec`, `L∞`/`L₁`/`L₂²` quantization bounds, midpoint sharpness (`2^{-(b+1)}` / `2^{-b}`), zero-scalar contrast, and `2^b < |α|` bitcode lower bound.
2. **Prefix-Free Coding & Shannon Source-Coding Bounds:**
   - [`GreatWorkLean/KraftBitCost.lean`](GreatWorkLean/KraftBitCost.lean) (`5` theorems): Prefix-free Kraft inequality `∑ (1/2)^len ≤ 1`, `> 1` converse obstruction, and fixed-length `2^b` codebook bound (closes Issue `#14`).
   - [`GreatWorkLean/SourceCodingLowerBound.lean`](GreatWorkLean/SourceCodingLowerBound.lean) (`7` theorems): Normalized Kraft weights, coding redundancy gap, Shannon noiseless lower bound `subEntropy ≤ expectedLen * log 2`, dyadic tightness `iff`, and uniform ceiling.
3. **Isometric Cost Models, Trace Composition & Valuation Projection Bounds:**
   - [`GreatWorkLean/IsometricCostBridge.lean`](GreatWorkLean/IsometricCostBridge.lean) (`13` theorems): Ordered `CostModel` pullback, `StateTransition` / `BridgeMorph` invariance, composition/inversion, cubic/quadratic uniqueness (`isoScale = c⁻¹`), `(M, L, T)` wall, and customs-gate isolation.
   - [`GreatWorkLean/CostTraceComposition.lean`](GreatWorkLean/CostTraceComposition.lean) (`8` theorems): Additive volumetric cost and `BridgeMorph` trace scaling across `List (StateTransition V)` plus additive `traceLandauerBits` budgets.
   - [`GreatWorkLean/ValuationProjectionBounds.lean`](GreatWorkLean/ValuationProjectionBounds.lean) (`7` theorems): Finite-dimensional Cauchy–Schwarz projection envelope (`projVal g d ^ 2 ≤ normSq g * normSq d`), `![1,0] ⟂ ![0,1]` blind spot, and parameterized `fluxCost` separation.
4. **Bayesian Surprise, Cross-Entropy, Discrete Pinsker & Log-Sum-Exp:**
   - [`GreatWorkLean/BayesianSurpriseUpdate.lean`](GreatWorkLean/BayesianSurpriseUpdate.lean) (`11` theorems): Shannon `-log p` monotonicity, normalization, exact `log Z - log (L a)` shift, conservation trade-off, uniform fixed point, and sequential commutativity.
   - [`GreatWorkLean/CrossEntropyCalibration.lean`](GreatWorkLean/CrossEntropyCalibration.lean) (`7` theorems): Exact `crossEntropy p q - shannonEntropy p = klDiv p q`, Gibbs inequality, strict uniqueness (`q = p`), and Jeffreys divergence.
   - [`GreatWorkLean/DiscretePinskerAndDPI.lean`](GreatWorkLean/DiscretePinskerAndDPI.lean) (`7` theorems): Two-state Pinsker via second-derivative non-negativity, discrete Log-Sum inequality, normalized finite Pinsker, unnormalized `(2,2)` vs `(1,1)` counterexample, KL data-processing contraction, and Markov Pinsker radius bridge.
   - [`GreatWorkLean/LogSumExpCalibration.lean`](GreatWorkLean/LogSumExpCalibration.lean) (`11` theorems): Softmax simplex bounds, shift invariance, `1`-Lipschitz `L∞` Log-Sum-Exp bound, Log-Sum proportionality `iff`, and Fenchel dual identity (closes Issue `#15`).
5. **Accumulator Drift, Delay Control & Chebyshev Sampling:**
   - [`GreatWorkLean/AccumulatorResetDrift.lean`](GreatWorkLean/AccumulatorResetDrift.lean) (`9` theorems): `runningMax` envelope vs. `resetPeak` blind spot (`[1, 3, 1]`) and `<` vs. `≤` gate boundary separation at `x = τ`.
   - [`GreatWorkLean/DelayControlBoundary.lean`](GreatWorkLean/DelayControlBoundary.lean) (`11` theorems): Undelayed contraction `0 < k < 2`, sign flip, blow-up, and `α ∈ (0, 1)` Schur-Cohn Lyapunov stability vs `α = 1` period-6 cycle vs `α > 1` expansion.
   - [`GreatWorkLean/MomentumDelayEnvelope.lean`](GreatWorkLean/MomentumDelayEnvelope.lean) (`15` theorems): `d = 1` `(x, v)` equivalence, multiplicative `momForm` scaling, `m = -2` guard, `d = 2` radical Jury boundary & golden period-10 cycle, and `d = 3, g = 1` integer divergence witness (`-22` at step 16).
   - [`GreatWorkLean/ChebyshevSamplingMargin.lean`](GreatWorkLean/ChebyshevSamplingMargin.lean) (`16` theorems): Chebyshev `U_n` trig identity, universal `r = 2, 3` injectivity, `r = 1, 4, 5, 6` folding collisions, `4 sin sin` `1/N²` separation, strict `m = 0` delay-edge monotonicity (`delayEdge_strictAnti`), and zero-crossing parameter recovery.
6. **Coupled Autonomy, Observation Boundaries & Boolean Census:**
   - [`GreatWorkLean/CoupledNodeAutonomy.lean`](GreatWorkLean/CoupledNodeAutonomy.lean) (`10` theorems): `IndependentA`/`InterdependentA` exclusion & factorization, `AutonomousA` vs `MemorylessA`, `CoupledAgencyA` non-collapse, history append, and `Bool` corner witnesses.
   - [`GreatWorkLean/BoundaryObservability.lean`](GreatWorkLean/BoundaryObservability.lean) (`12` theorems): `HiddenDifference ↔ ¬ InformationPreserving`, composition irreversibility, pigeonhole obstruction, masked coupling witness, and injective lift of `freezeRouting7`.
   - [`GreatWorkLean/BoolAgencyCensus.lean`](GreatWorkLean/BoolAgencyCensus.lean) (`10` theorems): Exhaustive `Fin 16` Boolean census (`10/16` `CoupledAgency`, `4` independent, `4` memoryless), `xor` 2-step collapse to `(false, false)`, and finite fiber partition accounting.

## Verification Counts

- `lake build` (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`): `0` errors, `0` `sorry`, `0` custom axioms.
- `scripts/check_axioms.lean`: **518** theorems audited (`BAD=0`).
- `scripts/check_all_env_axioms.lean` + `scripts/check_signflip.lean`: exact `1:1` parity (`PARITY_DIFF=0`), `SignFlip` `101` theorems (`BAD 0`).
- `scripts/check_repo_counts.py`: `modules=60, imports=60, lean_files=64, axioms=518`.

## Honest Scope

All statements certify exact mathematical theorems under their stated hypotheses cleanly inside `[FORMAL]`. Empirical hypotheses, physical analogies, and conceptual bridges reside outside the Lean kernel in [`BRIDGE.md`](BRIDGE.md).
