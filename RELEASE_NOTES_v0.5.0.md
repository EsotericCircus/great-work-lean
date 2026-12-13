# great-work-lean v0.5.0

## Breaking change
`Derivation` in `GreatWorkLean/EpistemicLedger.lean` is renamed to `EpistemicDerivation`. In v0.4.0 the old name
clashed with Mathlib, so `import Mathlib` together with `import GreatWorkLean` failed. They now load together.
If your code used `Derivation` from this library, rename it. Theorem names in that module are unchanged.

## New SignFlip modules
10 modules, 56 public theorems, in namespace `SignFlip`: counting sign reversals in a list of rational steps.
- `Basic`, `ZeroGap`: the counters, and where the released adjacent counter misses a reversal.
- `Residue`, `Ceiling`, `Boundary`: a counter that accumulates small steps, its bounds, and its limits.
- `Spec`, `Underdetermination`: conditions a counter can be asked to meet, and why they do not pick one out.
- `ReleaseBridge`, `Threshold`: how it compares with the released counter and the deadband counter.
- `PairedDecisions`: a bound on the gain from changed binary decisions.

Total: 231 theorems across 31 content modules. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Honest scope
The proofs cover rational step lists and paired binary decisions. Utility on real training traces remains open.
The three synthetic designs in PREREG-001 left counter utility unresolved because generator and comparator
choices could predetermine the comparison. We retired PREREG-001 before a confirmatory run and make no empirical performance claim.
