# Conceptual Bridge (`BRIDGE.md`)

This document maintains a strict boundary between the machine-checked mathematical theorems in `GreatWorkLean/` (`[FORMAL]`) and the motivating engineering, physical, or conceptual frameworks (`[CHOSEN]` / `[HYPOTHESIS]` / `[METAPHOR]`). No conceptual or mythic terminology appears inside Lean identifiers or theorem statements.

## Module-to-Source Mapping

| Formal Module | Mathematical Content (`[FORMAL]`) | Motivating Source & Conceptual Layer |
| --- | --- | --- |
| `GreatWorkLean/SmokeTest.lean` | Partition of unity, linear non-negativity, $J^2 = -1$ ring inversion, rational norm positivity | Checkpoint 1 toolchain & Mathlib integration gate |
| `GreatWorkLean/CosineBlindSpot.lean` | Exact $\mathbb{Q}$ 4-state simplex witness ($\pi$ vs. $x$) with $4\times$ tail inflation and $\cos^2\theta = 26047/26268 > 99/100$ | Signal-Integrity Gates Audit (2026-11-29); demonstrates why per-tier ratio checks are required |
| `GreatWorkLean/LineageGateSoundness.lean` | Monotone graph propagation: single-liar union-carry counterexample, dual-gate zero-cascade theorem, disjoint-pair depth-1 quenching | `2026-11-25-FALSIFIER-forged-origin-lineage-gate.md` |
| `GreatWorkLean/EpistemicLedger.lean` | Inductive 5-tier index (`observed`, `formal`, `hypothesis`, `chosen`, `metaphor`), formal closure, non-collapse isolation | Protocol A.B.C. (Assume Nothing, Believe Nothing, Check Everything) Five-Tier Claim Ledger |
| `GreatWorkLean/CirculantStability.lean` | Spectrum of $M(\alpha,\beta,\gamma) = \alpha S_1 - \beta S_2 - \gamma I_5$ on $\mathbb{C}^5$; Hopf-vs-DC phase boundary $\alpha \le \frac{3+\sqrt{5}}{2}\beta$ | `verify_wuxing_attractor.py` (5-node cyclic phase attractor; `[METAPHOR]` mappings excluded from proof kernel) |
| `GreatWorkLean/MetricSamplingInvariance.lean` | Intrinsic $\tau$-cancellation ($4/\pi$, $8/\pi$) vs. flat-coordinate drift $R(\tau) = (2\pi/\Delta x)/\sqrt{\tau}$ | `EC-WP-2026-10-23` (Bradlow-Nyquist Invariant on Abelian Higgs vortex manifolds) |
| `GreatWorkLean/DiscreteHolonomy.lean` | Discrete 1-cochain gauge invariance and exactness obstruction on directed cycle $C_n$ | `EC-WP-2026-12-05-ESAB` (*Harmonic Holonomy and Gauge-Invariant Observability*: ESAB U(1) harmonic 1-form $h$, Bradlow-Nyquist isomorphism, and $h = 40\text{ mm}$, $f = 5.0\text{ Hz}$ tabletop gravity-capillary fluidic rig) |
| `GreatWorkLean/HopfieldLyapunov.lean` | Single-flip Hopfield energy drop, hysteresis step bound, synchronous 2-cycle counterexample, $L_1$ perturbation basin margin | `WHBO_Node11/hopfield_swarm_stabilizer.py` (swarm stabilization & deadband convergence) |
| `GreatWorkLean/CouplingProxyBlindSpot.lean` | Observational equivalence & deceptive verbal compliance masking zero $C_{\text{corr}}$; unconstrained hinge-loss zero-capability collapse | `EsotericCircus/LOVE` (`Coupling-A-First-Measurement-Protocol.md` & `Relational Approach to AI Alignment`) |
| `GreatWorkLean/ScalingDualityComposition.lean` | Linear-vs-log-offset duality, power-law crossover $P^*$, and 2-node covariance coupling deficit ($-\frac{1}{4}\Delta I \Delta A$) | `EsotericCircus/LOVE` (`Harmonization - Love and Compassion Constraints.md`; candidate $\delta = 21/64 = 0.328125$ strictly `[HYPOTHESIS]`) |
| `GreatWorkLean/LatticeComplementarity.lean` | Bilinear Ising dot penalty vs. union coverage gain, $64/64$ `NOT`/`CNOT` commutator dichotomy on $Q_6$, and 2-of-3 quorum dominance | `WHBO_Node11/docs/2026-11-23-META-HOPFIELD-N1-AND-VERIFICATION.md` & `combinatorial_moral_lattice_sim.py` |
| `GreatWorkLean/MarkovShannonInseparability.lean` | Gibbs' pointwise KL non-negativity/equality and finite mutual information factorization $I(A:B)=0 \iff P = P_A \otimes P_B$ | `979/Grok/grok_awareness+intelligence` series (*Markov-Shannon Duality*; philosophical "proto-qualia" `[METAPHOR]` excluded from proof kernel) |

## Maintained Physical & Empirical Quarantines (`[OBSERVED]` / `[CHOSEN]`)

- **Candidate Coupling Constant ($\delta = 21/64 = 0.328125$):** Strictly tagged `[HYPOTHESIS]`. No empirical experiment in `great-work-lean` verifies this numerical value; behavioral evaluation batteries must remain strictly disjoint from any optimization set.
- **Origin Archive (`EsotericCircus/LOVE`):** Remains private as the creative/mythopoetic origin archive due to mixed `GPL-2.0` / `CC BY-ND` licensing and unverified draft prose; only clean-room `PolyForm-Noncommercial-1.0.0` / `CC BY-NC 4.0` (with paid commercial licensing available) artifacts live in `great-work-lean` (beyond the historical `v0.1.0` `Apache-2.0` snapshot).
- **Underwater Electromagnetic Aharonov-Bohm Sensing:** Remains quarantined per the 2026-11-20 A.B.C. audit due to femtosecond thermal decoherence in liquid water and seawater eddy-current screening of $\mathbf{E} = -\partial \mathbf{A}/\partial t$. `DiscreteHolonomy.lean` certifies only the discrete topological cochain theorem on $C_n$; physical validation of the fluidic surface-wave analogue is governed separately by the four experimental falsification gates in `EC-WP-2026-12-05-ESAB`.
- **Continuum PSWF Operators:** Continuum prolate spheroidal wave function integral operators remain in Python interval-arithmetic verification for Phase 1.
