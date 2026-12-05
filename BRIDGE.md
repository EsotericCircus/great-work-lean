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

## Maintained Physical Quarantines (`[OBSERVED]` / `[CHOSEN]`)

- **Underwater Electromagnetic Aharonov-Bohm Sensing:** Remains quarantined per the 2026-11-20 A.B.C. audit due to femtosecond thermal decoherence in liquid water and seawater eddy-current screening of $\mathbf{E} = -\partial \mathbf{A}/\partial t$. `DiscreteHolonomy.lean` certifies only the discrete topological cochain theorem on $C_n$; physical validation of the fluidic surface-wave analogue is governed separately by the four experimental falsification gates in `EC-WP-2026-12-05-ESAB`.
- **Continuum PSWF Operators:** Continuum prolate spheroidal wave function integral operators remain in Python interval-arithmetic verification for Phase 1.
