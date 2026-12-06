# great-work-lean

Machine-checked Lean 4 + Mathlib formalizations for spectral stability, Byzantine graph propagation soundness, rational bounds on global cosine similarity, metric sampling invariance, typed epistemic ledgers, discrete loop holonomy, Hopfield Lyapunov stabilization, interventional corrigibility blind spots, scaling duality, lattice complementarity, finite-state mutual information factorization, EP2 nilpotent sin-cos peak bounds, normalized channel partitions, singular Markovian routing, and inductive DC-bias rejection.

## Toolchain & Dependencies

- **Lean 4:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `v4.36.0` (pinned in [`lake-manifest.json`](lake-manifest.json), commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Compiler Options:** `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`

## Build & Axiom Audit

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```

Every theorem in this repository is required to compile with zero `sorry`, zero `admit`, and zero custom `axiom` declarations. Standard Lean foundations only (`propext`, `Classical.choice`, `Quot.sound`), verified in [`AXIOMS.txt`](AXIOMS.txt).

## What Is Proven vs. What Is Not

- **Proven (`[FORMAL]`):** All 117 theorems across the 16 Lean 4 modules listed below compile with zero `sorryAx` and zero custom axioms, certifying the exact algebraic, combinatorial, spectral, dynamical, and information-theoretic claims as stated in `GreatWorkLean/`.
- **Not Proven (`[HYPOTHESIS]`):** Empirical claims—including whether interventional corrigibility predicts lower proxy-gaming rates in deployed systems, whether candidate threshold $\delta = 21/64 = 0.328125$ holds empirically, and whether inductive write-isolation with blind receipt-first checking lowers multi-agent error propagation—are **not** proven by Lean and remain unrun hypotheses. See [`docs/WHITE_PAPER_RELATIONAL_COUPLING_AND_NETWORK_INVARIANTS.md`](docs/WHITE_PAPER_RELATIONAL_COUPLING_AND_NETWORK_INVARIANTS.md), [`docs/WHITE_PAPER_OBSERVER_OPTICS_ROUTING_AND_ISOLATION.md`](docs/WHITE_PAPER_OBSERVER_OPTICS_ROUTING_AND_ISOLATION.md), and [`docs/NETWORK_SYSTEMS_ENGINEERING_GUIDE.md`](docs/NETWORK_SYSTEMS_ENGINEERING_GUIDE.md).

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

## Separation of Formalism and Conceptual Context

All Lean source files in `GreatWorkLean/` exclude project-specific mythic or internal lore terminology. Conceptual mappings to motivating project frameworks and experimental protocols live separately in [`BRIDGE.md`](BRIDGE.md).

## Licensing (Free Non-Commercial / Paid Commercial Dual License)

- **Free Non-Commercial Use:** Lean 4 proofs and code are licensed under **PolyForm Noncommercial License 1.0.0** (`PolyForm-Noncommercial-1.0.0`), and documentation/white papers are licensed under **CC BY-NC 4.0**.
- **Commercial Use:** Any use outside the Permitted Purposes of `PolyForm-Noncommercial-1.0.0` or `CC BY-NC 4.0`—such as private commercial products, for-profit enterprise deployment, or paid commercial services—requires a separate paid commercial license from **Bull** and **Team Planet Earth** (contact via [github.com/EsotericCircus](https://github.com/EsotericCircus)). Copyright covers code and prose expression; mathematical facts remain free to test independently.
- **Sponsorship, Research Partnerships & Commercial Licensing:** R&D sponsorship, research/think-tank partnerships, and paid commercial licensing inquiries with **Bull** and **Team Planet Earth** are welcome via [github.com/EsotericCircus](https://github.com/EsotericCircus); all commercial rights and corporate/Pty Ltd licensing assignment remain reserved by the copyright holders.
- **Historical `v0.1.0` Snapshot:** The previously tagged `v0.1.0` snapshot (`6fca4e8`, Zenodo `10.5281/zenodo.24862167`) remains under its original `Apache-2.0` grant; all subsequent `main` commits and `v0.2.0`+ releases are governed by this Dual License. See [`LICENSE`](LICENSE).

### Release & Provenance Ledger

| Version | Scope | License | Archive / DOI |
| --- | --- | --- | --- |
| `v0.1.0` (`6fca4e8`) | 7 modules, 44 theorems | `Apache-2.0` (irrevocable historical snapshot) | `10.5281/zenodo.24862167` |
| `v0.2.0` (`e9e6de2`) | 12 modules, 73 theorems | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | `10.5281/zenodo.24865106` |
| `v0.3.0` | 16 modules, 117 theorems | `PolyForm-Noncommercial-1.0.0` (code) · `CC BY-NC 4.0` (docs) | Concept DOI `10.5281/zenodo.24862166` |
