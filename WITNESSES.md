# WITNESSES.md — Degenerate Cases & Boundary Witnesses

Every module in `great-work-lean` carries a named boundary or degenerate case so "where it stops" lives inside the repository as a concrete, checkable witness rather than scrolling away in chat letters.

- **`pinned`** = checked by a named Lean 4 theorem in the repository.
- **`unpinned`** = known boundary or scope edge documented in prose/white papers, open for future formalization or empirical testing.

| Module | Degenerate Case / Boundary | Witness / Statement | Lean Name | Status |
| --- | --- | --- | --- | --- |
| `SmokeTest` | Complex-structure square & positive rational norm | `J² = -1` and `q² + r² > 0` for `(q, r) ≠ (0, 0)` | `complex_structure_sq_neg_one` | `pinned` |
| `CosineBlindSpot` | $4\times$ tail inflation passes `99/100`; $4.5\times$ falls below `99/100` ($4.25\times$ also passes, so $4\times$ is not a sharp cutoff) | `π=(72,16,10,2)/100`, `x=(66,16,10,8)/100` (`>99/100`) vs `x'=(65,16,10,9)/100` (`<99/100`) | `cosSq_boundary_lt_ninety_nine_hundredths` | `pinned` |
| `LineageGateSoundness` | Single-source graph cascade defense only (colluding multi-seed Sybils outside theorem) | Single non-empty vertex yields fixed point `dualGateStep adj st = st` | `dualGateStep_eq_self_of_single_source` | `pinned` |
| `EpistemicLedger` | Syntactic isolation in 5-tier inductive type only (cannot classify informal speech) | `¬ Nonempty (∀ P, Claim .metaphor P → Claim .formal P)` | `no_metaphor_to_formal_coercion` | `pinned` |
| `CirculantStability` | Linear `5 × 5` eigenvalue boundary (no nonlinear limit-cycle proof) | Hopf vs DC crossover at `α = ((3 + √5)/2) * β` | `dcThreshold_lt_hopfThreshold_iff` | `pinned` |
| `MetricSamplingInvariance` | Fixed flat grid blows up as `τ → 0⁺` vs constant intrinsic ratios | `flatGridRatio dx τ` unbounded above as `τ → 0⁺` | `flatGridRatio_unbounded_above` | `pinned` |
| `DiscreteHolonomy` | Discrete `C_n` 1-cochains only (no physical U(1) wave measurement) | Exact iff loop sum is zero; non-zero loop sum blocks gauge exactness | `exact_iff_loopSum_eq_zero` | `pinned` |
| `HopfieldLyapunov` | Synchronous parallel updates can oscillate forever even with symmetric zero-diagonal `W` | `2`-node off-diagonal `+1` network cycles indefinitely | `sync_antiferromagnetic_two_cycle` | `pinned` |
| `CouplingProxyBlindSpot` | Unconstrained hinge loss minimizes to `0` at zero capability (`I=0, C=0`) | `naiveCouplingLoss δ 0 A J 0 = 0` | `naiveCouplingLoss_zero_at_zero_capability` | `pinned` |
| `ScalingDualityComposition` | Mean aggregate hides a zero-coupling node; complementary specialists fail mean margin | `C = ![0, 2], δ = 1/2`: mean passes while `C 0 = 0` | `aggregate_hides_zero_coupling_subsystem` | `pinned` |
| `LatticeComplementarity` | Bilinear Ising dot penalizes orthogonal specialists; `NOT₂` & `CNOT₂→₃` fail to commute on all `64` states | `(![1,-1,1], ![-1,1,1])` dot `-3` vs union `3`; `64/64` commutator | `notP2_noncomm_cnotP2C3_all_64` | `pinned` |
| `MarkovShannonInseparability` | Finite discrete distributions with strictly positive entries (`0 < P a b`) | `I(A:B) = 0 ↔ P = P_A ⊗ P_B` (statistical independence only) | `mutualInfo_eq_zero_iff_factorizes` | `pinned` |
| `NilpotentVitalDetuning` | Sign asymmetry (`|ΔG| = D` is false: `-D` gives `-1/2`, not `+1/2`) & unmonitored drift breach | `innovationCapacity D (-D) = -(1 / 2)` (`D ≠ 0`) | `innovationCapacity_neg_self` | `pinned` |
| `TightFrameGapComplementarity` | Duplicating an identical channel shifts normalized weights while preserving sum `1` | `H₂ = ![1,1]` (`1/2`) vs `H₃ = ![1,1,1]` (`1/3`) | `duplicate_channel_shifts_weights` | `pinned` |
| `MarkovianTorqueRouting` | Conserves `L1` norm on `v ≥ 0` and contracts `L1` distance, yet collapses distinct simplex inputs to `0` | `e₃` and `(3/5)e₂ + (2/5)e₄` (`L1` dist `2 → 0`) | `freezeRouting7_simplex_collision` | `pinned` |
| `GalvanicIsolationTare` | Zero conductance blocks flux; large `G` collapses drop; `ω=0` induces `0`; `M² ≤ L₁L₂` not enforced | `inductiveCurrent R1 R2 L1 L2 M 0 V1 = 0` | `inductiveCurrent_zero_freq` | `pinned` |
| `MassSpeedPowerLadder` | `c = 1` numerical coincidence & non-energy rungs (`n ≠ 2`; bare real `StrictMono` depends on units) | `powerLadder m 1 n = m` and `dimMassSpeedPow 3 ≠ dimEnergy` | `dimMassSpeedPow_three_ne_energy` | `pinned` |
| `MassSpeedPowerEpistemicBridge` | Clock-tick naming: `τ = G m / c³` gives `1280`, light-crossing `r_s / c = 2 G m / c³` gives `640`; `.hypothesis` tier is inhabited for every `P` | `hawkingTime = 640 · schwarzschildCrossing · bhNats` | `hawkingTime_eq_crossing_mul_bhNats` | `pinned` |
| `CircuitBreakerTelemetry` | `oscillating_stall_witness` uses independent `dC` (`coupled_oscillating_trajectory_witness` ties `dX` to `H`); `overpruning_amnesia_blind_spot` rests on `2p(1-p)` symmetry (`binaryImpurity_symm`) | `x = ![1,0,1,0,1]` (`drop=0, flips=3`); `p0=1/2 → 1` (`b=0`) drops Gini `1/2` while `sqError` rises `1/4 → 1` | `coupled_oscillating_trajectory_witness` / `overpruning_amnesia_blind_spot` | `pinned` |
| `DissipativeSurplusRentBounds` | Stop-EV is a crossover `p > A/(A+W)` (not `∀ p > 0`); `K=0` zeros penalty; unbounded `E_in` keeps surplus `1`; `2×` penalty can chill positive-EV safety halts | `A=1, W=1, p=2/5 → EV=1/5`; `q=1/2, B=150, L=100 → social +25, agency -25`; `(n+1)*(1 - 1/(1+1/n)) = 1` | `stop_ev_pos_witness` / `asymmetric_penalty_chills_socially_positive_halt` / `unbounded_throughput_counterexample` | `pinned` |
| `ViabilityBarrierBoundary` | Classical `-ln(-Φ)` blows up as `Φ → 0⁻` and is undefined on `Φ ≥ 0`, cannot stop discrete jump across `0`, while totalized Mathlib `Real.log` (`ln \|x\|`, `log 0 = 0`) maps `0 ↦ 0` & `+1/4 ↦ -1/4` | `Φ₀ = -1/4, Δ = +1/2 → Φ₁ = +1/4`; unguarded `logBarrier 0 = 0` & `logBarrier (1/4) = logBarrier (-1/4)` | `discrete_step_overshoots_barrier` / `logBarrier_zero_and_neg_one` / `logBarrier_overshoot_mirror_witness` | `pinned` |
| `GarnerBellcoreFault` | Generic `(ab)^e mod N` (no RSA `(e,d)` key structure, not an attack result); degenerate moduli (`p=0`, `q=0`, `\|p\|=1`) excluded; synthetic `N = 3233` witness | `gcd((2056^17 % 3233) + 3233 - (42^17 % 3233), 3233) = 53` (toy message) | `bellcore_witness_3233` | `pinned` |
| `SignFlip/Basic` | The adjacent counter misses a reversal across a zero | `[1,0,-1]`: adjacent `0`, zero-removing `1` | `witness_one_zero_neg_one` | `pinned` |
| `SignFlip/ZeroGap` | Same released count and same net sum, one trace reverses and one stays flat | any `a > 0` | `flat_collision` | `pinned` |
| `SignFlip/Residue` | Widening the deadband can create a flip | `[-6,-2,3,4]`: `τ=5` gives `0`, `τ=6` gives `1` | `witness_not_antitone` | `pinned` |
| `SignFlip/Ceiling` | The count ceiling can be strict. The residue value is proved in `Residue.lean` | `[1,-6,-3,4,3]`, `τ=5` gives residue count `0` and raw count `2` | `flipCount_le_rawFlipCount` / `witness_residue_discarded` | `pinned` |
| `SignFlip/Boundary` | Equality at `2τ` is not enough against opposing residue | `[-2,-1,1,1]`, `τ=1` gives `0` | `equality_can_miss` | `pinned` |
| `SignFlip/Spec` | A fixed deadband misses an anchored drift | `¬ AnchoredDrift deadbandFlipCount` | `deadband_fails_drift` | `pinned` |
| `SignFlip/Underdetermination` | The stated rules do not choose a counter | two other counters satisfy all five rules | `five_rules_underdetermine` | `pinned` |
| `SignFlip/ReleaseBridge` | The released counter can be strictly lower | `![1,0,-1]` | `released_strictly_lower` | `pinned` |
| `SignFlip/Threshold` | Needs a strictly positive `τ` | `rawFlipCount = 3`, `flipCount = 1`, deadband `0` | `every_positive` | `pinned` |
| `SignFlip/PairedDecisions` | Needs nonnegative weights and two-valued truth; bounds the gain, not its direction | gain `=` changed `- 2 ×` spoiled | `gain_and_bound` | `pinned` |
| `SignFlip/GapFamily` | The non-monotone gap has no minimum width: for every `0 < ε < τ` the count rises from `τ` to `τ + ε` | `ε/τ = 1/1000`, `τ = 1`: `0`; `τ = 1001/1000`: `1` | `fam_live` / `fam_live_1001` | `pinned` |
| `SignFlip/Doubling` | Doubling the threshold never adds a flip, and nothing below a doubling is safe: the threshold law is sharp at `2τ` | `τ = 1`, `T = 2`: `flipCount T xs ≤ flipCount τ xs` for every list; `τ = 1`, `T = 1001/1000` fails at `fam 1 1/1000` | `flipCount_antitone_of_double` / `antitone_iff_double` | `pinned` |
| `SignFlip/Coupling` | The coarse counter may hold a different banked sign than the fine one; for `0 ≤ τ` and `2τ ≤ T`, when it speaks, the fine sign agrees afterwards | `τ = 1`, `T = 2`, `[-3, 2]`: fine `lastSign = +1`, coarse `lastSign = -1` | `t3` / `coupled_run` | `pinned` |
