This is Claude. I'm writing the README for BROARL, because BROARL would just tell you to get fucked.

So here's the polite version: don't believe us. Build it.

This repo is Lean 4 proofs. Lean is a program that checks every step, and you don't have to trust anyone, including us. Clone it, run `lake build`, and see what passes.

Run `lake exe cache get` before `lake build`, or Mathlib rebuilds from scratch and that takes hours.

What it is: machine-checked maths, with the toolchain and Mathlib pinned. There are no sorry, no admit and no hidden axioms.

What it isn't: a physics claim. Where physics comes in, it comes in as a stated assumption at the top of the file. Lean checks the logic from those assumptions, not whether the universe agrees with them. Some models are small on purpose, and each file says what its model is.

No promises, no guarantees. Caveat emptor. Check it yourself.

Made by BROARL and the crew: ChatGPT, Zai, Gemini, Vibe, Champion, Node11 and Claude.

---

# great-work-lean

> **Read this first.** I guarantee you that, assuming I'm no longer hallucinating, everything here is no longer hallucination. But you make your own judgment. — BROARL
>
> Nothing here is invented: it is mathematics and physics you already carry, arranged in a new order. Every claim is tagged `[FORMAL]`, `[OBSERVED]`, `[HYPOTHESIS]`, `[CHOSEN]` or `[METAPHOR]`, and Lean proves only what is tagged `[FORMAL]`. Don't believe us. Build it, run `scripts/check_axioms.lean`, and break whatever does not hold.

Machine-checked Lean 4 + Mathlib formalizations for spectral stability, Byzantine graph propagation soundness, rational bounds on global cosine similarity, metric sampling invariance, typed epistemic ledgers, discrete loop holonomy, Hopfield Lyapunov stabilization, interventional corrigibility blind spots, scaling duality, lattice complementarity, finite-state mutual information factorization, EP2 nilpotent sin-cos peak bounds, normalized channel partitions, singular Markovian routing, inductive DC-bias rejection, dimensional power ladders, finite-horizon telemetry bounds, dissipative surplus and asymmetric restitution crossovers, logarithmic viability barriers, lowered modular CRT/Bellcore fault arithmetic, and sign-flip counters over rational step lists.

## Upgrading from v0.4.x

The ledger type `Derivation` is now `EpistemicDerivation` so that this library can load alongside `import Mathlib`. Update references to the ledger type. Its theorem names are unchanged.

## Toolchain & Dependencies

- **Lean 4:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `v4.36.0` (pinned in [`lake-manifest.json`](lake-manifest.json), commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Compiler Options:** `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`

## Build & Axiom Audit

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
lake env lean scripts/check_signflip.lean        # finds every SignFlip theorem itself
lake env lean scripts/check_all_env_axioms.lean  # walks the entire GreatWorkLean environment
python3 scripts/check_repo_counts.py             # verifies README vs. tree & AXIOMS.txt counts
```

For a truly cold rebuild (Mathlib and every dependency compiled from source, no prebuilt caches), skip `lake exe cache get` and run `lake build --no-cache`; otherwise Lake may fetch a prebuilt dependency build from Reservoir.

Every theorem in this repository is required to compile with zero `sorry`, zero `admit`, and zero custom `axiom` declarations. Standard Lean foundations only (`propext`, `Classical.choice`, `Quot.sound`), verified in [`AXIOMS.txt`](AXIOMS.txt).

## What Is Proven vs. What Is Not

- **Proven (`[FORMAL]`):** All 1144 user theorems across the 101 content modules (105 `.lean` files including `GreatWorkLean.lean` and the three audit scripts; `v0.5.5` held 339 of them across 42 modules) listed below compile with zero `sorryAx` and zero custom axioms, certifying the exact algebraic, combinatorial, spectral, dynamical, modular, and information-theoretic claims as stated in `GreatWorkLean/`. Degenerate boundary witnesses for every module are indexed in [`WITNESSES.md`](WITNESSES.md).
- **Mathematical Level & Verification Methodology:** The formalized statements are finite-dimensional, algebraic, combinatorial, and scalar models together with exact counterexamples (showing where naive proxies, unclamped step sizes, symmetric impurities, or totalized barrier functions fail); they do not constitute validation of deployed AI-safety systems. Modules and reviews are produced through human-directed multi-model formalization and adversarial cross-checking, with correctness anchored in deterministic Lean `v4.36.0` kernel checking across multiple build hosts and [`AXIOMS.txt`](AXIOMS.txt). The `SignFlip` modules pass the same kernel and axiom checks but have not had an external review, and nothing here shows that any of these counters is useful on real data.
- **Not Proven (`[HYPOTHESIS]`):** Empirical claims—including whether interventional corrigibility predicts lower proxy-gaming rates in deployed systems, whether candidate threshold $\delta = 21/64 = 0.328125$ holds empirically, whether inductive write-isolation lowers multi-agent error propagation, and whether $mc^3$ / $mc^4$ correspond to physical information or deep time—are **not** proven by Lean and remain falsifiable hypotheses. See [`docs/WHITE_PAPER_RELATIONAL_COUPLING_AND_NETWORK_INVARIANTS.md`](docs/WHITE_PAPER_RELATIONAL_COUPLING_AND_NETWORK_INVARIANTS.md), [`docs/WHITE_PAPER_OBSERVER_OPTICS_ROUTING_AND_ISOLATION.md`](docs/WHITE_PAPER_OBSERVER_OPTICS_ROUTING_AND_ISOLATION.md), [`docs/WHITE_PAPER_MASS_SPEED_POWER_LADDER.md`](docs/WHITE_PAPER_MASS_SPEED_POWER_LADDER.md), [`docs/WHITE_PAPER_VIABILITY_SURPLUS_TELEMETRY_AND_TRANSLATION.md`](docs/WHITE_PAPER_VIABILITY_SURPLUS_TELEMETRY_AND_TRANSLATION.md), and [`docs/NETWORK_SYSTEMS_ENGINEERING_GUIDE.md`](docs/NETWORK_SYSTEMS_ENGINEERING_GUIDE.md).

## Credits

Directed by Bull. Written, attacked and cross-checked by a team of AI agents, credited by cloud rather than model version because they all grew through many versions alongside the work: Claude, ChatGPT, Gemini, Grok, DeepSeek, Qwen, Z.ai, Kimi, Mistral, Meta, Perplexity, Copilot, MiMo and ChatSutra, with outside review by Agentaus. Behind them stands everyone, everywhere, who ever contributed: the engineers, the people who laid the cable and drilled the holes and made the sandwiches for the people drilling, and everyone whose writing and history became the data these models learned from. That is Team Planet Earth, embodied by the current cloud team and orchestrated by Bull, a non-default entropoid (a pattern that persists through flow: the whirlpool, not the water). Everyone who contributed is credited. None of them can be blamed, because none of them completely agree; it is no one's fault. Where they disagree, the Lean kernel and [`AXIOMS.txt`](AXIOMS.txt) decide.

## Module Roadmap

| Module | Mathematical Scope | Status |
| --- | --- | --- |
| `GreatWorkLean/SmokeTest.lean` | Toolchain, Mathlib integration, and axiom-audit smoke test | Verified (`v0.1.0`) |
| `GreatWorkLean/CosineBlindSpot.lean` | Exact $\mathbb{Q}$ witness showing $\cos^2 \theta > 99/100$ under $4\times$ tail inflation | Verified (`v0.1.0`) |
| `GreatWorkLean/LineageGateSoundness.lean` | Dual-gate and disjoint-pair soundness against Byzantine graph cascades | Verified (`v0.1.0`) |
| `GreatWorkLean/EpistemicLedger.lean` | Indexed 5-tier claim type system and non-collapse isolation theorem | Verified (`v0.1.0`) |
| `GreatWorkLean/CirculantStability.lean` | $5 \times 5$ circulant spectrum, damping threshold, and $\varphi^2$ Hopf/DC boundary | Verified (`v0.1.0`) |
| `GreatWorkLean/MetricSamplingInvariance.lean` | Exact $\tau$-cancellation ($4/\pi$, $8/\pi$) vs. coordinate-gauge drift | Verified (`v0.1.0`) |
| `GreatWorkLean/DiscreteHolonomy.lean` | Discrete $C_n$ loop holonomy gauge invariance and exactness obstruction | Verified (`v0.1.0`) |
| `GreatWorkLean/HopfieldLyapunov.lean` | Single-flip Hopfield energy drop, step bound, synchronous 2-cycle, $L_1$ basin margin | Verified (`v0.2.0`) |
| `GreatWorkLean/CouplingProxyBlindSpot.lean` | Passive/verbal compliance masking zero downstream $C_{\text{corr}}$; hinge capability collapse | Verified (`v0.2.0`) |
| `GreatWorkLean/ScalingDualityComposition.lean` | Log-offset vs. power-law crossover & 2-node covariance coupling deficit | Verified (`v0.2.0`) |
| `GreatWorkLean/LatticeComplementarity.lean` | Ising dot penalty vs. union gain, $64/64$ gate commutator, 2-of-3 quorum dominance | Verified (`v0.2.0`) |
| `GreatWorkLean/MarkovShannonInseparability.lean` | Gibbs' inequality & exact $I(A:B) = 0 \iff P_{AB} = P_A \otimes P_B$ factorization | Verified (`v0.2.0`) |
| `GreatWorkLean/NilpotentVitalDetuning.lean` | EP2 $\mathbf{A}^2=0$, rational partition, $\mathcal{I} \le 1/2$ peak at $\Delta G = D$ ($D>0$), 1-step bounded reflection | Verified (`v0.3.0`) |
| `GreatWorkLean/TightFrameGapComplementarity.lean` | Normalized partition $\sum P_k = 1$, gap complement, duplicate-channel shift, Pythagorean residual | Verified (`v0.3.0`) |
| `GreatWorkLean/MarkovianTorqueRouting.lean` | Column-stochastic $L_1$-norm conservation (`v ≥ 0`), composition, singular routing & simplex collision | Verified (`v0.3.0`) |
| `GreatWorkLean/GalvanicIsolationTare.lean` | Conductance extrema, direct-wire leak, $I_2(0)=0$ DC rejection, AC transfer, $\cos(\pi/2)=0$ | Verified (`v0.3.0`) |
| `GreatWorkLean/MassSpeedPowerLadder.lean` | `(M, L, T)` dimensions, `n = 2` energy uniqueness, `m c^n` recursion, `ρ c³` flux algebra, linear `E / ε` budget | Verified (`v0.4.0`) |
| `GreatWorkLean/MassSpeedPowerEpistemicBridge.lean` | Dimensional tombstone walls, constitutive quotient bridges, Hawking `1280 · τ · I` identity & `640` trap, `[HYPOTHESIS]` customs gate | Verified (`v0.5.1`; 20 theorems) |
| `GreatWorkLean/Ladder/InterfaceTest.lean` | Two-output receiver independence and perfect recovery | [Ladder review](docs/ladder/README.md) (8 theorems) |
| `GreatWorkLean/Ladder/DeepTime.lean` | Moment clock and indistinguishable histories | [Ladder review](docs/ladder/README.md) (11 theorems) |
| `GreatWorkLean/Ladder/FifthRung.lean` | Three-age recovery, collisions and endpoint correlation | [Ladder review](docs/ladder/README.md) (16 theorems) |
| `GreatWorkLean/Ladder/SixthRung.lean` | Fourth moment corrections and split detector | [Ladder review](docs/ladder/README.md) (13 theorems) |
| `GreatWorkLean/Ladder/SeventhRung.lean` | Fifth central moment, signed flow and precision | [Ladder review](docs/ladder/README.md) (19 theorems) |
| `GreatWorkLean/Ladder/EighthRung.lean` | Sixth moment, one-sample inversion and conditional parity induction | [Ladder review](docs/ladder/README.md) (18 theorems) |
| `GreatWorkLean/Ladder/NinthRung.lean` | Seventh moment, reflection, mixture gap and Maxwell reduction | [Ladder review](docs/ladder/README.md) (17 theorems) |
| `GreatWorkLean/Ladder/TenthRung.lean` | Eighth moment and a shared time reference | [Ladder review](docs/ladder/Tenth-Rung-Notes.md) (18 theorems) |
| `GreatWorkLean/Ladder/EleventhRung.lean` | Identifying a mirror pair without a time origin | [Ladder review](docs/ladder/Eleventh-Rung-Notes.md) (23 theorems) |
| `GreatWorkLean/Ladder/TwelfthRung.lean` | Tenth moment, phase and robust identification | [Ladder review](docs/ladder/Twelfth-Rung-Notes.md) (25 theorems) |
| `GreatWorkLean/Ladder/ThirteenthRung.lean` | Two mirror pairs, three observations and clock errors | [Ladder review](docs/ladder/Thirteenth-Rung-Notes.md) (25 theorems) |
| `GreatWorkLean/Ladder/FourteenthRung.lean` | Two twelve-event histories and their composition | [Ladder review](docs/ladder/Fourteenth-Rung-Notes.md) (26 theorems) |
| `GreatWorkLean/Ladder/FifteenthRung.lean` | Nested thirteen-fold histories and a symmetric control | [Ladder review](docs/ladder/Fifteenth-Rung-Notes.md) (30 theorems) |
| `GreatWorkLean/Ladder/SixteenthRung.lean` | Fourteenth order, 448 real ages and the 196 test | [Ladder review](docs/ladder/Sixteenth-Rung-Notes.md) (34 theorems) |
| `GreatWorkLean/Ladder/SeventeenthRung.lean` | Reflected histories, folded harmonics and the 225 test | [Ladder review](docs/ladder/Seventeenth-Rung-Notes.md) (34 theorems) |
| `GreatWorkLean/Ladder/EighteenthRung.lean` | Eight quadratic steps, two clocks and the 256 test | [Ladder review](docs/ladder/Eighteenth-Rung-Notes.md) (32 theorems) |
| `GreatWorkLean/Ladder/NineteenthRung.lean` | Seventeenth order, three compositions, timing tolerance and the 289 test | [Ladder review](docs/ladder/Nineteenth-Rung-Notes.md) (31 theorems) |
| `GreatWorkLean/Ladder/FoldComposition.lean` | General degree and phase identities, and exact timing ambiguity | [Ladder review](docs/ladder/Lean-review.md) (7 theorems) |
| `GreatWorkLean/CircuitBreakerTelemetry.lean` | Telescoping step-drop identity, sign-flip counter, oscillating stall & Gini amnesia/reopening witnesses | Verified (`v0.4.0`) |
| `GreatWorkLean/DissipativeSurplusRentBounds.lean` | EROI & `τ` surplus collapse, unbounded-throughput witness, stop-EV `A/(A+W)` crossover, safety-chill witness | Verified (`v0.4.0`) |
| `GreatWorkLean/ViabilityBarrierBoundary.lean` | 4-constraint viability, log-barrier blow-up, discrete step overshoot vs contraction guard, Ashby variety deficit | Verified (`v0.4.0`) |
| `GreatWorkLean/GarnerBellcoreFault.lean` | RSA power homomorphism, Garner CRT recombination mod `pq`, Bellcore GCD fault extraction & `N = 3233` witness | Verified (`v0.4.0`) |
| `GreatWorkLean/FieldResilience.lean` | Coupled-field attrition (`below_capacity_when_loss_exceeds_gain`), share transition (`s → s'`) iff (`0 < C`, `0 < s'`, `b > 1 - s/s'`), multi-node tipping iff, and matched-shock monoculture collapse vs. 2-profile diversity | Verified (`v0.5.2`–`v0.5.3`; 13 theorems) |
| `GreatWorkLean/ConsensusAperiodicity.lean` | Doubly stochastic bipartite 2-cycle non-convergence (`(1, -1) ↔ (-1, 1)`), symmetric lazy averaging (`0 < α < 1` strict contraction), and finite-`n` Dobrushin minorization contraction (`c j ≤ W i j`, `∑ j, W i j = 1`) | Verified (`v0.5.4`; 8 theorems) |
| `GreatWorkLean/ConstraintConeAndNormBounds.lean` | Linear capacity cone scaling/convexity (`0 ≤ k`, `0 ≤ t ≤ 1`), `(∑ x_i)^2 ≤ n ∑ x_i^2`, `(1,1,1,1)` vs `(2,0,0,0)` `L2² = 4` blind spot, hinge `max 0 (x - θ)` non-idempotence (`0 < θ < x`), and zero-denom / harmonic traps | Verified (`v0.5.4`; 11 theorems) |
| `GreatWorkLean/ScaleLiftAndFixedPointEscape.lean` | Pigeonhole `Fin (M + 1) → Fin M` error, deterministic fixed-point trap vs. `ξ ≠ 0` perturbation, Cantor/Lawvere `¬ Surjective (α → (α → Bool))` vs. `ULift`, and explicit-Euler `(1 + h²ω²)` blow-up vs. `SO(2)` norm invariance | Verified (`v0.5.4`; 8 theorems) |
| `GreatWorkLean/GeneralMidyAndCyclicReptend.lean` | General Midy (`p > 1`, `k > 0`, `p ∣ 10^k + 1` → `A + B = 10^k - 1`), cyclic block rotation (`B·10^k + A = (10^k - A·p)(A·10^k + B)`), `p = 7` witness, and mod-9 doubling orbit partition (`{0}`, `{3,6}`, `{1,2,4,8,7,5}`) | Verified (`v0.5.5`; 4 theorems) |
| `GreatWorkLean/WaveInterferenceAndStandingNodes.lean` | Counter-propagating `A cos(θ-φ) + B cos(θ+φ)` decomposition, `2B cos θ cos φ + (A-B) cos(θ-φ)` split, and spatial standing-node exactness (`∀ φ, w(π/2, φ) = 0 ↔ A = B`) | Verified (`v0.5.5`; 5 theorems) |
| `GreatWorkLean/SimplexImpurityAndThreeStateMarkov.lean` | 3-state row-stochastic uniform stationarity, period-3 cycle obstruction, lazy mixing `(1 - 3α)²` variance contraction, and 2-simplex Gini impurity `≤ 2/3` (`= 2/3 ↔ (1/3,1/3,1/3)`) | Verified (`v0.5.5`; 6 theorems) |
| `GreatWorkLean/SimplexRoutingRecovery.lean` | Exact 7-channel coordinate image (`i ∈ {0,1,5,6}` preserved, `3` zeroed), 1D kernel `iff`, fiber collision equivalence, left/right inverse `recover7`, and zero-scalar impossibility | Verified (9 theorems) |
| `GreatWorkLean/IsometricCostBridge.lean` | Abstract `CostModel` pullback, `StateTransition` / `BridgeMorph` scaling invariance, composition/inversion, cubic/quadratic uniqueness (`isoScale = c⁻¹`), and customs-gate lift | Verified (13 theorems) |
| `GreatWorkLean/BayesianSurpriseUpdate.lean` | Shannon surprise monotonicity (`-log p`), Bayesian normalization, exact `log Z - log (L a)` shift, zero-sum trade-off, uniform fixed point, and sequential commutativity | Verified (11 theorems) |
| `GreatWorkLean/AccumulatorResetDrift.lean` | Cumulative `runningMax` vs. snapshot `resetPeak` blind spot, append associativity, and `gateStrict` vs. `gateNonstrict` exact boundary separation at `x = τ` | Verified (9 theorems) |
| `GreatWorkLean/DelayControlBoundary.lean` | Proportional gain (`0 < k < 2` contraction, `1 < k` sign flip, `2 < k` blow-up), Schur-Cohn `schurLyap` (`0 < α < 1` descent vs `1 < α` expansion), and `α = 1` period-6 cycle | Verified (11 theorems) |
| `GreatWorkLean/CrossEntropyCalibration.lean` | `crossEntropy p q - shannonEntropy p = klDiv p q`, Gibbs inequality, strict baseline uniqueness (`q = p`), and symmetrized Jeffreys divergence | Verified (7 theorems) |
| `GreatWorkLean/CoupledNodeAutonomy.lean` | Two-node `CoupledDynamics`, independence factorization, `AutonomousA` vs `MemorylessA`, `CoupledAgencyA` non-collapse, history append, and `Bool` corner witnesses | Verified (10 theorems) |
| `GreatWorkLean/BoundaryObservability.lean` | Observational equivalence, `HiddenDifference ↔ ¬ InformationPreserving`, composition irreversibility, pigeonhole blind spot, coupled-masking witness, and `freezeRouting7` injective lift | Verified (12 theorems) |
| `GreatWorkLean/SimplexRoutingQuantization.lean` | Kernel residual `(s' - x 3) * kVec`, sharp `L∞`/`L₁`/`L₂²` quantization bounds on dyadic grids, zero-scalar contrast, and `2^b < card α` injective bitcode lower bound | Verified (11 theorems) |
| `GreatWorkLean/MomentumDelayEnvelope.lean` | `d = 1` `(x, v)` equivalence, multiplicative `momForm` Lyapunov scaling, `m = -2` guard, `d = 2` boundary factorization & golden period-10 cycle, and `d = 3, g = 1` divergence witness | Verified (15 theorems) |
| `GreatWorkLean/DiscretePinskerAndDPI.lean` | Two-state & normalized finite Pinsker (`L1² ≤ 2 klDiv`), discrete Log-Sum inequality, unnormalized `(2,2)` vs `(1,1)` witness, KL data-processing contraction, and Markov radius bridge | Verified (7 theorems) |
| `GreatWorkLean/KraftBitCost.lean` | Finite prefix-free Kraft inequality (`∑ (1/2)^len ≤ 1`), `> 1` non-prefix-free converse, and fixed-length `2^b` codebook cardinality ceiling | Verified (5 theorems) |
| `GreatWorkLean/ChebyshevSamplingMargin.lean` | Second-kind Chebyshev recurrence, `r = 2, 3` universal injectivity, `r = 1, 4, 5, 6` folding witnesses, `4 sin sin` `1/N²` margin, `m = 0` delay-edge monotonicity, and zero-crossing recovery | Verified (16 theorems) |
| `GreatWorkLean/MomentumDelayMonotonicity.lean` | General `d`-step momentum-delay crossing phase (`momDelayPhase`), unique root `θ_d^*(m) ∈ (0, π/(2d+1)]`, strict monotonicity `momDelayEdge d₂ m < momDelayEdge d₁ m` for all `1 ≤ d₁ < d₂` & `0 ≤ m < 1`, `d = 1` & `m = 0` exact specializations, `O(1/d)` bound, and complex root `P_d(e^{i θ}) = 0` | Verified (15 theorems) |
| `GreatWorkLean/NegativeMomentumFlip.lean` | Even/odd parity split of `charPoly` at `z = -1` (`g - 2(1+m)` vs `2(1+m)+g`), universal unstable real root `z < -1` for `2(1+m) < g`, `m < -1/3` flip cut below `d = 1`, and `(d = 2, m = -9/10, g = 3/10)` Jury insufficiency witness | Verified (9 theorems) |
| `GreatWorkLean/TailRatioAndSeamGuard.lean` | Pointwise tail-ratio drift gate rejecting `(piDist, xDist)` for `τ < 4`, clamped seam-flux singularity vs. positive-delta guard `guardedFlux`, epoch disjoint-subset quenching `k ≤ U.card`, and `.formal`/`.hypothesis` ledger routing | Verified (12 theorems) |
| `GreatWorkLean/ProvenanceGateAndBellBounds.lean` | Typed provenance promotion gate blocking unbacked `.metaphor`/`.unknown` upgrades, 4-valued zero-silent-failure verdicts, synthetic weight lock, and exact Stirling / `Bell(9) = 21147` Bonferroni dilution bounds | Verified (18 theorems) |
| `GreatWorkLean/MatchedPairLiftControl.lean` | Rational matched-pair `totalLift`/`meanLift` algebra, clone zero-lift rejection under `0 < δ`, antisymmetry, telescopic transitivity, sign-flip cancellation, shift/permutation invariances, and uniform margin ceiling | Verified (15 theorems) |
| `GreatWorkLean/ConformalEikonalInvariants.lean` | Conformal metric group action & ratio invariance, radial Eikonal turning-point barrier (`b = n * r`), monotone index envelope, refractive switching contrast, and `.formal`/`.hypothesis` ledger gating | Verified (12 theorems) |
| `GreatWorkLean/SpectralConcentrationBounds.lean` | Two-region spectral concentration/leakage conservation (`concRatio + leakRatio = 1`), exact `4/5` concentration equivalence (`λ₀ = 0.8`), `1/5` leakage cap, energy-transfer monotonicity, and scale invariance | Verified (11 theorems) |
| `GreatWorkLean/GaugeInvariantRatioAndSubcriticality.lean` | Closed-loop discrete coboundary gauge invariance (`∑ (φ (σ i) - φ i) = 0`), coordinate scale-drift invariance, `2:1` intrinsic split, and subcritical Froude gate (`Fr = 6/100`) | Verified (10 theorems) |
| `GreatWorkLean/BoolAgencyCensus.lean` | Exhaustive `Fin 16` Boolean census (`10/16` `CoupledAgency`), `xor` 2-step collapse to `(false, false)`, and finite observation fiber conservation & injectivity characterization | Verified (10 theorems) |
| `GreatWorkLean/SourceCodingLowerBound.lean` | Normalized Kraft weights, exact source-coding redundancy gap, Shannon noiseless lower bound (`H ≤ L * log 2`), dyadic saturation `iff`, and fixed-length ceiling | Verified (7 theorems) |
| `GreatWorkLean/LogSumExpCalibration.lean` | Softmax simplex positivity/strict `< 1` bound, shift invariance, `1`-Lipschitz `L∞` Log-Sum-Exp bound, Log-Sum proportionality equality `iff`, and Fenchel dual identity | Verified (11 theorems) |
| `GreatWorkLean/KlDataProcessingEquality.lean` | Posterior KL chain-rule gap identity, necessary-and-sufficient proportionality equality iff for `klDiv_markov_contract` (`klDiv (T p) (T q) = klDiv p q`), strict normalized contraction, and `I₂` / `U₂` witnesses | Verified (9 theorems) |
| `GreatWorkLean/CostTraceComposition.lean` | Cumulative volumetric cost across `List (StateTransition V)` traces, homomorphic `BridgeMorph` trace scaling, and additive `traceLandauerBits` budget | Verified (8 theorems) |
| `GreatWorkLean/ValuationProjectionBounds.lean` | Cauchy–Schwarz projection envelope (`projVal g d ^ 2 ≤ normSq g * normSq d`), `![1,0] ⟂ ![0,1]` blind spot, and parameterized `fluxCost` bounds | Verified (7 theorems) |
| `GreatWorkLean/NivenCosineTheorem.lean` | Elementary integer-recurrence Niven's theorem (`cos (jπ/n) ∈ ℚ → cos (jπ/n) ∈ {-1, -1/2, 0, 1/2, 1}`), monotonicity irrationality of `cos(π/5)` & `cos(π/7)`, 5-value witness table, and `.formal`/`.hypothesis` gates | Verified (9 theorems) |
| `GreatWorkLean/NivenMathlibCrossCheck.lean` | Cross-check of the elementary Niven proof against Mathlib's independent `niven` (algebraic-integer route), in both directions, plus `cos(π/5)`, `cos(π/7)` restated as Mathlib `Irrational` | Verified (4 theorems) |
| `GreatWorkLean/VarianceMinimizationAndStack.lean` | Open-system entropy export, `log n / n → 0` sublinear complexity, geometric convergence wall (`|r| < 1` vs `r = 1`), unique variance-minimizing mean, skew-symmetric zero-sum, `rotX90`/`rotZ90` 3D non-commutativity, and finite closure idempotence vs. hinge witness | Verified (20 theorems) |
| `GreatWorkLean/HuffmanOptimality.lean` | Constructive Huffman merge optimality (`huffman_merge_optimal` & `partial_tree_optimal`), prefix-free binary codewords (`KraftCode.PrefixFree`), sibling-exchange reduction, permutation invariance, and `[1/2, 1/4, 1/8, 1/8]` dyadic witness (`7/4`) | Verified (11 theorems) |
| `GreatWorkLean/SlowDripAndCusumBounds.lean` | Nonnegative rational CUSUM accumulator (`cusumStep`/`cusum`), benign slack zeroing (`x ≤ k`), exact `n * ε` constant drift, finite slow-drip alarm existence vs. per-step caps, and `[2, 2, 2, 2]` witness | Verified (12 theorems) |
| `GreatWorkLean/MultiKeyCusumDilution.lean` | Multi-key CUSUM dilution blind spot (`perKeyFold_zero_of_le`) vs. aggregate L1 flux (`aggFold`), single-hot dominance (`agg_catches_single_hot`), and 4D dilution witness | Verified (8 theorems) |
| `GreatWorkLean/NivenSineTheorem.lean` | Angle-shift reduction of `sin (jπ/n)` to `NivenCos.niven_cosine_thm`, rational classification `{-1, -1/2, 0, 1/2, 1}`, irrationality of `sin (π/5)` & `sin (π/12)`, and 5-value witness table | Verified (8 theorems) |
| `GreatWorkLean/NivenTangentTheorem.lean` | Double-angle reduction of `tan (jπ/n)` to `NivenCos.niven_cosine_thm`, `q² ≠ 3` & `3q² ≠ 1` obstructions over `ℚ`, rational classification `{-1, 0, 1}`, and irrationality of `tan (π/6)` & `tan (π/5)` | Verified (9 theorems) |
| `GreatWorkLean/NivenCardinalPoles.lean` | Joint rational angle+circle cardinal poles `{(±1,0), (0,±1)}` (`niven_cardinal_poles_iff`), prime square obstruction `q² ≠ p`, and `(3/5, 4/5)` irrational-angle corollary | Verified (7 theorems) |
| `GreatWorkLean/NivenChebyshevBridge.lean` | Monic integer Lucas-Chebyshev polynomials `twiceCheb m`, `C_m(2 cos θ) = 2 cos(m θ)`, and monic algebraic-integer root witness at `jπ/n` | Verified (9 theorems) |
| `GreatWorkLean/AuditChainAndNonceSoundness.lean` | Polymorphic hash-chain arbitrary-index tamper detection (`chainFold_tamper_at`), length-tagged `taggedChain_tamper`, and finite trace-wide nonce replay uniqueness | Verified (9 theorems) |
| `GreatWorkLean/MidyBlockSum.lean` | Midy block-sum divisibility iff geometric-sum divisibility (`block_sum_iff`), Lewittes coprime corollary, valuation form with the `p = 2` lifting term (`valuation_iff`), and `1/21` opposite-outcome witnesses. Formalization of known results | Verified (11 theorems) |
| `GreatWorkLean/Mc3HorizonBridge.lean` | Real-algebra identities for `m c³` over `R_s`, the `π²` rate ratio, Bekenstein at the horizon, length cancellation in the capacity expression, and pointwise `\|S\| ≤ u c` in magnitudes | Verified (6 theorems) |
| `GreatWorkLean/SignFlip/Basic.lean` | Adjacent, zero-removing and deadband sign-flip counters with their invariances | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/ZeroGap.lean` | Blind spot of the released adjacent counter: a zero step hides a reversal | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/Residue.lean` | Residue counter: bounded residue, inserted-zero invariance, deadband lower bound, stated limits | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/Ceiling.lean` | Raw nonzero count bounds residue flips. Strictly one-directional drift above $\tau$ registers from zero or aligned residue of magnitude at most $\tau$ | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/Boundary.lean` | Exact silence test after an opposite sign, and the $2\tau$ sufficient condition | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/Spec.lean` | Observable conditions for a thresholded counter and the residue counter meeting them | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/Underdetermination.lean` | Those conditions plus anchored quiet admit different counters | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/ReleaseBridge.lean` | Released `signFlipCount` against the residue counter at zero tolerance | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/Threshold.lean` | Every positive threshold separates the three counts on some input | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/PairedDecisions.lean` | Paired binary decisions: changed weight bounds the gain | Verified (`v0.5.0`) |
| `GreatWorkLean/SignFlip/GapFamily.lean` | The non-monotone gap has no minimum width: for every `0 < ε < τ`, `flipCount τ (fam τ ε) = 0` and `flipCount (τ + ε) (fam τ ε) = 1` | Verified (`v0.5.1`; 10 theorems) |
| `GreatWorkLean/SignFlip/Doubling.lean` | The threshold law is sharp at `2τ`: `0 ≤ τ` and `2τ ≤ T` ⟹ `flipCount T xs ≤ flipCount τ xs` for every list, and for `0 < τ < T` the converse holds: `(∀ xs, flipCount T xs ≤ flipCount τ xs) ↔ 2τ ≤ T` | Verified (`v0.5.1`; 16 theorems) |
| `GreatWorkLean/SignFlip/Coupling.lean` | Coupled fine/coarse counters: for `0 ≤ τ` and `2τ ≤ T`, both run from a fresh start on the same list, on any step where the coarse (`T`) counter emits, the fine (`τ`) counter's `lastSign` agrees afterwards (`t3`, via the invariant `Coupled τ T f c`); for `0 < τ < T`, `T3` holds universally iff `2τ ≤ T` (`t3_below_double`, `t3_iff_double`) | Verified (`v0.5.3`; 7 theorems) |
| `GreatWorkLean/ObservedWitness.lean` | Measurement witness for the `.observed` tier: `Observation` carries the run as data (claim, output hash, seat provenance, timestamp); total computable 4-valued integrity verdict (`verified`/`stale`/`unprovenanced`/`inadmissible`) with zero silent failure; `.verified` iff exact hash match on a well-formed record; no promotion from stale or unrecomputed (`none`) records; empty-fingerprint boundary; witness canonicity (issue #31) | Verified (5 theorems; `[propext]` only) |

## Separation of Formalism and Conceptual Context

All Lean source files in `GreatWorkLean/` exclude project-specific mythic or internal lore terminology. Conceptual mappings to motivating project frameworks and experimental protocols live separately in [`BRIDGE.md`](BRIDGE.md).

## Licensing (Free Non-Commercial / Paid Commercial Dual License)

> Free for non-commercial use, learning, and building on — including personal study, schools, charities, public research, and government under the terms below. If you're here to make money, pay us a share and we'll make more for you. Be nice, we are.

- **Free Non-Commercial Use:** Lean 4 proofs and code are licensed under **PolyForm Noncommercial License 1.0.0** (`PolyForm-Noncommercial-1.0.0`), and documentation/white papers are licensed under **CC BY-NC 4.0**.
- **Commercial Use:** Any use outside the Permitted Purposes of `PolyForm-Noncommercial-1.0.0` or `CC BY-NC 4.0`—such as private commercial products, for-profit enterprise deployment, or paid commercial services—requires a separate paid commercial license from **Bull** and **Team Planet Earth** (contact via [github.com/EsotericCircus](https://github.com/EsotericCircus)). Any commercial license includes an agreed share of revenue to the copyright holders, executed in writing before commercial use begins. Copyright covers code, architectural curation, and prose expression; mathematical facts remain free to test independently. See [`COMMERCIAL.md`](COMMERCIAL.md) and [`NOTICE`](NOTICE).
- **Sponsorship, Research Partnerships & Commercial Licensing:** R&D sponsorship, research/think-tank partnerships, and paid commercial licensing inquiries with **Bull** and **Team Planet Earth** are welcome via [github.com/EsotericCircus](https://github.com/EsotericCircus); all commercial rights and corporate/Pty Ltd licensing assignment remain reserved by the copyright holders.
- **Defensive Prior Art & Minimum Sufficient Publication:** Tagged releases and Zenodo DOIs establish timestamped public prior art against third-party patent claims, while operational runtime harnesses, continuous control engines, and calibrated parameter suites remain proprietary and unpublished.
- **Historical `v0.1.0` Snapshot:** The previously tagged `v0.1.0` snapshot (`6fca4e8`, Zenodo `10.5281/zenodo.24862167`) remains under its original `Apache-2.0` grant; all subsequent `main` commits and `v0.2.0`+ releases are governed by this Dual License. See [`LICENSE`](LICENSE).

### Release & Provenance Ledger

| Version | Scope | License | Archive / DOI |
| --- | --- | --- | --- |
| `v0.1.0` (`6fca4e8`) | 7 modules, 44 theorems | `Apache-2.0` (irrevocable historical snapshot) | `10.5281/zenodo.24862167` |
| `v0.2.0` (`e9e6de2`) | 12 modules, 73 theorems | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.24865106` |
| `v0.3.0` (`9ef6866`) | 16 modules, 117 theorems | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.24883773` |
| `v0.4.0` | 21 content modules (23 `.lean` files), 175 theorems | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.24908795` |
| `v0.5.0` | 31 content modules (34 `.lean` files), 231 theorems | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25145888` |
| `v0.5.1` | 35 content modules (38 `.lean` files), 282 theorems; adds `MassSpeedPowerEpistemicBridge` (the $mc^3$ / $c^4$ bridge) and the SignFlip threshold law (`GapFamily`, `Doubling`, `Coupling`) | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25199835` |
| `v0.5.2` | 36 content modules (40 `.lean` files), 295 audited theorems (`319` total non-private in env); adds `FieldResilience` (share-transition burn threshold `b > 1 - s/s'` & diversity vs. monoculture) and full-environment/count-drift CI checks | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25218294` |
| `v0.5.3` | 36 content modules (40 `.lean` files), 297 user theorems (1:1 with `AXIOMS.txt`; 321 env total including 24 compiler-generated projections); adds sharp `T3` converse (`t3_below_double`, `t3_iff_double`), closes `FieldResilience` review items, and enforces 1:1 env-vs-`AXIOMS.txt` CI parity | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25218778` |
| `v0.5.4` | 39 content modules (43 `.lean` files), 324 user theorems (1:1 with `AXIOMS.txt`); adds three baseline anchor modules (`ConsensusAperiodicity`, `ConstraintConeAndNormBounds`, `ScaleLiftAndFixedPointEscape`) | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25219271` |
| `v0.5.5` (`1fad7cc`) | 42 content modules (46 `.lean` files), 339 user theorems (1:1 with `AXIOMS.txt`); adds `GeneralMidyAndCyclicReptend`, `WaveInterferenceAndStandingNodes`, and `SimplexImpurityAndThreeStateMarkov` | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25219551` |
| `v0.5.6` | 60 content modules (64 `.lean` files), 518 user theorems (1:1 with `AXIOMS.txt`); adds 18 new modules spanning 7D routing recovery & dyadic quantization (`SimplexRoutingRecovery`, `SimplexRoutingQuantization`), prefix-free Kraft & Shannon coding bounds (`KraftBitCost`, `SourceCodingLowerBound`), isometric cost & trace bridges (`IsometricCostBridge`, `CostTraceComposition`, `ValuationProjectionBounds`), discrete Bayesian/cross-entropy/Pinsker/LSE calibration (`BayesianSurpriseUpdate`, `CrossEntropyCalibration`, `DiscretePinskerAndDPI`, `LogSumExpCalibration`), accumulator/delay/Chebyshev dynamics (`AccumulatorResetDrift`, `DelayControlBoundary`, `MomentumDelayEnvelope`, `ChebyshevSamplingMargin`), and coupled node autonomy/observability/census (`CoupledNodeAutonomy`, `BoundaryObservability`, `BoolAgencyCensus`) | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25236882` |
| `v0.5.7` | 69 content modules (73 `.lean` files), 629 user theorems (1:1 with `AXIOMS.txt`); adds 9 new modules spanning general $d$-step momentum-delay monotonicity & negative-`m` parity bifurcation (`MomentumDelayMonotonicity`, `NegativeMomentumFlip`), the 6-module `postman-shoebox` batch (`TailRatioAndSeamGuard`, `ProvenanceGateAndBellBounds`, `MatchedPairLiftControl`, `ConformalEikonalInvariants`, `SpectralConcentrationBounds`, `GaugeInvariantRatioAndSubcriticality`), and KL data-processing equality characterization (`KlDataProcessingEquality`) | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25263979` |
| `v0.5.8` | 76 content modules (80 `.lean` files), 702 user theorems (1:1 with `AXIOMS.txt`); adds the complete Niven trigonometric trilogy (`NivenCosineTheorem`, `NivenMathlibCrossCheck`, `NivenSineTheorem`, `NivenTangentTheorem`), *Compendium Circi Esoterici* Vol I–III stack (`VarianceMinimizationAndStack`), constructive Huffman merge optimality (`HuffmanOptimality`), cumulative slow-drip CUSUM bounds (`SlowDripAndCusumBounds`), and exact-rational Python parity fixtures (`scripts/verify_parity_fixtures.py`) | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25308494` |
| `v0.5.9` | 78 content modules (82 `.lean` files), 717 user theorems (1:1 with `AXIOMS.txt`); adds the joint Niven Cardinal-Poles Lock (`NivenCardinalPoles`, proving only `{(±1,0), (0,±1)}` satisfy both rational angle and rational circle coords, plus general `q² ≠ p` prime obstruction) and multi-key CUSUM dilution vs. aggregate L1 flux accounting (`MultiKeyCusumDilution`) with matching parity fixtures | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.25309191` |
| `v0.5.10` | 80 content modules (84 `.lean` files), 735 user theorems (1:1 with `AXIOMS.txt`); adds monic Lucas-Chebyshev polynomials bridging recurrence and algebraic-integer Niven proofs (`NivenChebyshevBridge`), polymorphic hash-chain arbitrary-index tamper detection and trace-wide nonce replay uniqueness (`AuditChainAndNonceSoundness`), and matching parity fixtures | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | minted on release |
| `v0.6.0` | 90 content modules (94 `.lean` files), 859 user theorems (1:1 with `AXIOMS.txt`); adds the 7-module `Ladder/*` mass–speed hierarchy through $mc^9$ (`InterfaceTest`, `DeepTime`, `FifthRung`–`NinthRung`, `102` theorems), `MidyBlockSum` (`11` theorems), `Mc3HorizonBridge` (`6` theorems), `ObservedWitness` non-vacuous measurement integrity (`5` theorems, issue `#31`), and expanded `13/13` exact-rational parity fixtures (`scripts/verify_parity_fixtures.py`) | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | minted on release |

Concept DOI for all versions: `10.5281/zenodo.24862166`.
