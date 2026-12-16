/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Provenance Promotion Gate, Zero-Silent-Failure Verdicts, and Bell(9) Partition-Null Bounds

Formalizes three verification invariants for benchmark and bridge-gate pipelines:
1. **Typed Provenance Promotion Gate (`SourceTag`, `promotionAllowed`):**
   Blocks unauthorized upward promotion of `.metaphor` or `.unknown` inputs into `.observed`
   (requiring `hasEmpirical = true`) or `.formal` (requiring `hasFormal = true`), and proves
   general necessity of those flags for any source tag.
2. **Zero-Silent-Failure 4-Valued Verdict Contract (`GateVerdict`, `GateRecord`, `noSilentFailure`)
   & Synthetic Mode Weight Lock (`effectiveEmpiricalWeight`):**
   Enforces that every non-`.pass` verdict carries a non-empty reason code and that synthetic
   consistency runs lock `effectiveEmpiricalWeight` to `0`.
3. **Exact Stirling & Bell(9) Partition-Null Cardinality (`stirling2`, `bellNumber`):**
   Proves `stirling2_of_lt`, `stirling2_self`, `stirling2_one`, exact kernel evaluation
   `bellNumber 9 = 21147`, and the Bonferroni partition-null dilution ceiling over `Bell(9)`
   (`bonferroni_bell_nine_exact`, `bonferroni_bell9_bound`).
4. **Epistemic Customs Gate (`EpistemicLedger`):**
   Routes exact combinatorial identities into `.formal` while keeping empirical partition-search
   hypotheses quarantined in `.hypothesis` via `EpistemicDerivation.liftHypothesis`.
-/

namespace ProvBell

/-- Six-valued source provenance tag used at pipeline ingress. -/
public inductive SourceTag where
  | observed
  | formal
  | hypothesis
  | chosen
  | metaphor
  | unknown
  deriving DecidableEq, Repr

/-- Four-valued gate verdict enum for contract evaluations. -/
public inductive GateVerdict where
  | pass
  | fail
  | cantTell
  | tombstoned
  deriving DecidableEq, Repr

/-- Decidable provenance promotion predicate:
`.observed` requires `hasEmpirical = true`; `.formal` requires `hasFormal = true`. -/
@[expose] public def promotionAllowed (_src dst : SourceTag)
    (hasEmpirical hasFormal : Bool) : Bool :=
  match dst with
  | .observed => hasEmpirical
  | .formal => hasFormal
  | _ => true

/-- Gate record pairing a 4-valued verdict with whether a non-empty reason code was attached. -/
public structure GateRecord where
  verdict : GateVerdict
  reasonNonempty : Bool
  deriving DecidableEq, Repr

/-- Zero-silent-failure invariant: every non-`.pass` verdict must carry a non-empty reason. -/
@[expose] public def noSilentFailure (r : GateRecord) : Prop :=
  r.verdict ≠ .pass → r.reasonNonempty = true

/-- Effective empirical weight locked to `0` whenever running in synthetic consistency mode. -/
@[expose] public def effectiveEmpiricalWeight (isSynthetic : Bool) (rawWeight : ℚ) : ℚ :=
  if isSynthetic then 0 else rawWeight

/-- Exact Stirling numbers of the second kind `S(n, k)` via structural recursion. -/
@[expose] public def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- Partial row sum `∑_{j=0}^{k} S(n, j)` for kernel-computable Bell numbers. -/
@[expose] public def stirlingRowSum (n : ℕ) : ℕ → ℕ
  | 0 => stirling2 n 0
  | k + 1 => stirling2 n (k + 1) + stirlingRowSum n k

/-- Exact Bell number `B(n) = ∑_{k=0}^{n} S(n, k)`. -/
@[expose] public def bellNumber (n : ℕ) : ℕ :=
  stirlingRowSum n n

/-- `.metaphor` cannot promote to `.observed` without an empirical run. -/
public theorem no_metaphor_to_obs_no_emp (hasFormal : Bool) :
    promotionAllowed .metaphor .observed false hasFormal = false := rfl

/-- `.unknown` cannot promote to `.observed` without an empirical run. -/
public theorem no_unknown_to_obs_no_emp (hasFormal : Bool) :
    promotionAllowed .unknown .observed false hasFormal = false := rfl

/-- `.metaphor` cannot promote to `.formal` without a formal proof. -/
public theorem no_metaphor_to_form_no_pf (hasEmpirical : Bool) :
    promotionAllowed .metaphor .formal hasEmpirical false = false := rfl

/-- `.unknown` cannot promote to `.formal` without a formal proof. -/
public theorem no_unknown_to_form_no_pf (hasEmpirical : Bool) :
    promotionAllowed .unknown .formal hasEmpirical false = false := rfl

/-- Any allowed promotion to `.observed` requires `hasEmpirical = true`. -/
public theorem promo_obs_implies_emp (src : SourceTag)
    (hasEmpirical hasFormal : Bool)
    (h : promotionAllowed src .observed hasEmpirical hasFormal = true) :
    hasEmpirical = true := h

/-- Any allowed promotion to `.formal` requires `hasFormal = true`. -/
public theorem promotion_to_formal_implies_proof (src : SourceTag)
    (hasEmpirical hasFormal : Bool)
    (h : promotionAllowed src .formal hasEmpirical hasFormal = true) :
    hasFormal = true := h

/-- Under `noSilentFailure`, a `.fail` verdict requires a non-empty reason. -/
public theorem fail_requires_reason {r : GateRecord}
    (hns : noSilentFailure r) (hfail : r.verdict = .fail) :
    r.reasonNonempty = true :=
  hns (by rw [hfail]; decide)

/-- Under `noSilentFailure`, a `.tombstoned` verdict requires a non-empty reason. -/
public theorem tombstoned_requires_reason {r : GateRecord}
    (hns : noSilentFailure r) (htomb : r.verdict = .tombstoned) :
    r.reasonNonempty = true :=
  hns (by rw [htomb]; decide)

/-- Under `noSilentFailure`, an empty reason forces the verdict to be `.pass`. -/
public theorem empty_reason_forces_pass {r : GateRecord}
    (hns : noSilentFailure r) (hempty : r.reasonNonempty = false) :
    r.verdict = .pass := by
  by_cases hp : r.verdict = .pass
  · exact hp
  · have ht : r.reasonNonempty = true := hns hp
    rw [hempty] at ht
    cases ht

/-- Synthetic consistency mode locks `effectiveEmpiricalWeight` to `0` for every raw weight. -/
public theorem synthetic_mode_locks_weight_zero (rawWeight : ℚ) :
    effectiveEmpiricalWeight true rawWeight = 0 := rfl

/-- Stirling numbers of the second kind vanish whenever `n < k`. -/
public theorem stirling2_of_lt : ∀ n k : ℕ, n < k → stirling2 n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    have h1 : n < k + 1 := by omega
    have h2 : n < k := by omega
    simp [stirling2, stirling2_of_lt n (k + 1) h1, stirling2_of_lt n k h2]

/-- Diagonal identity: `S(n, n) = 1` for all `n`. -/
public theorem stirling2_self : ∀ n : ℕ, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by
    have hlt : n < n + 1 := Nat.lt_succ_self n
    simp [stirling2, stirling2_of_lt n (n + 1) hlt, stirling2_self n]

/-- First-column identity: `S(n + 1, 1) = 1` for all `n`. -/
public theorem stirling2_one : ∀ n : ℕ, stirling2 (n + 1) 1 = 1
  | 0 => rfl
  | n + 1 => by
    change 1 * stirling2 (n + 1) 1 + stirling2 (n + 1) 0 = 1
    rw [stirling2_one n]
    rfl

/-- Exact kernel evaluation of `Bell(9) = 21147`. -/
public theorem bellNumber_nine : bellNumber 9 = 21147 := rfl

/-- Exact Bonferroni threshold at `α = 0.05` across all `Bell(9)` partitions is `1 / 422940`. -/
public theorem bonferroni_bell_nine_exact :
    ((5 : ℚ) / 100) / (bellNumber 9 : ℚ) = 1 / 422940 := by
  rw [bellNumber_nine]
  norm_num

/-- General Bonferroni dilution bound: for any `α > 0`, `α / Bell(9) < α / 20000`. -/
public theorem bonferroni_bell9_bound {α : ℚ} (hα : 0 < α) :
    α / (bellNumber 9 : ℚ) < α / 20000 := by
  rw [bellNumber_nine]
  norm_num
  linarith

/-- Epistemic customs gate: exact `Bell(9) = 21147` sits in `.formal`. -/
public theorem bell_nine_formal :
    EpistemicDerivation .formal (bellNumber 9 = 21147) :=
  EpistemicDerivation.formalProof bellNumber_nine

/-- Epistemic customs gate: an empirical partition-null hypothesis combined with the formal
Bonferroni dilution bound remains quarantined in `.hypothesis`. -/
public theorem partition_null_bound_hypothesis {H : Prop} {α : ℚ}
    (hH : EpistemicDerivation .hypothesis H)
    (hα : H → 0 < α) :
    EpistemicDerivation .hypothesis (α / (bellNumber 9 : ℚ) < α / 20000) :=
  EpistemicDerivation.liftHypothesis hH fun h =>
    EpistemicDerivation.formalProof (bonferroni_bell9_bound (hα h))

end ProvBell
