# great-work-lean

Machine-checked Lean 4 + Mathlib formalizations for spectral stability, Byzantine graph propagation soundness, rational bounds on global cosine similarity, metric sampling invariance, typed epistemic ledgers, and discrete loop holonomy.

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

## Module Roadmap

| Module | Mathematical Scope | Status |
| --- | --- | --- |
| `GreatWorkLean/SmokeTest.lean` | Toolchain, Mathlib integration, and axiom-audit smoke test | Checkpoint 1 (Verified) |
| `GreatWorkLean/CosineBlindSpot.lean` | Exact $\mathbb{Q}$ witness showing $\cos^2 \theta > 99/100$ under $4\times$ tail inflation | Verified (Checkpoint 2) |
| `GreatWorkLean/LineageGateSoundness.lean` | Dual-gate and disjoint-pair soundness against Byzantine graph cascades | Verified (Checkpoint 2) |
| `GreatWorkLean/EpistemicLedger.lean` | Indexed 5-tier claim type system and non-collapse isolation theorem | Verified (Checkpoint 2) |
| `GreatWorkLean/CirculantStability.lean` | $5 \times 5$ circulant spectrum, damping threshold, and $\varphi^2$ Hopf/DC boundary | Verified (Checkpoint 3) |
| `GreatWorkLean/MetricSamplingInvariance.lean` | Exact $\tau$-cancellation ($4/\pi$, $8/\pi$) vs. coordinate-gauge drift | Verified (Checkpoint 3) |
| `GreatWorkLean/DiscreteHolonomy.lean` | Discrete $C_n$ loop holonomy gauge invariance and exactness obstruction | Verified (Checkpoint 2) |

## Separation of Formalism and Conceptual Context

All Lean source files in `GreatWorkLean/` use strictly standard mathematical terminology. Conceptual mappings to motivating project frameworks and experimental protocols live separately in [`BRIDGE.md`](BRIDGE.md).
