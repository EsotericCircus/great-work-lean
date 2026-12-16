/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matched-Pair Predictive Lift and Stateless Control Separation

Formalizes the finite-sample matched-pair evaluation algebra over exact rationals (`ℚ`) on
`Fin n → ℚ`, separating a stateless/baseline control (`base`) from a candidate model (`cand`):
1. **Zero-Lift Clone Identity (`totalLift_self_zero`, `meanLift_self_zero`):**
   Any baseline clone (`cand = base`) achieves identically zero total and mean lift.
2. **Antisymmetry, Transitivity, and Sign-Flip Cancellation (`totalLift_antisymm`,
   `totalLift_trans`, `paired_sign_flip_cancels`):**
   Swapping baseline and candidate negates total lift; chaining three models adds lifts
   telescopically; paired swap controls sum identically to zero.
3. **Dominance, Shift Invariance, and Permutation Invariance (`totalLift_nonneg_of_pointwise`,
   `meanLift_pos_of_strict_dominance`, `totalLift_shift_invariant`, `meanLift_shift_invariant`,
   `totalLift_perm_invariant`):**
   Per-item difficulty offsets cancel identically, item relabelings preserve total lift, and
   pointwise dominance with one strict improvement guarantees strictly positive mean lift.
4. **Hard Gate Margin & Uniform Ceiling (`passesLiftGate`, `clone_fails_positive_gate`,
   `gate_monotone_threshold`, `meanLift_le_max_margin`):**
   Every positive threshold `δ > 0` rejects a baseline clone, and mean lift never exceeds the
   uniform per-item margin ceiling `M`.
5. **Epistemic Customs Gate (`EpistemicLedger`):**
   Places baseline-clone rejection in `.formal` while keeping empirical evaluation hypotheses
   quarantined in `.hypothesis` via `EpistemicDerivation.liftHypothesis`.
-/

namespace PredLift

/-- Per-item matched-pair predictive lift `base i - cand i` (positive when loss drops). -/
@[expose] public def pairLift {n : ℕ} (base cand : Fin n → ℚ) (i : Fin n) : ℚ :=
  base i - cand i

/-- Cumulative matched-pair lift across all `n` evaluation items. -/
@[expose] public def totalLift {n : ℕ} (base cand : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, pairLift base cand i

/-- Mean matched-pair lift across `n` evaluation items. -/
@[expose] public def meanLift {n : ℕ} (base cand : Fin n → ℚ) : ℚ :=
  totalLift base cand / (n : ℚ)

/-- Hard lift gate requiring mean matched-pair lift to reach or exceed threshold `δ`. -/
@[expose] public def passesLiftGate {n : ℕ} (base cand : Fin n → ℚ) (δ : ℚ) : Prop :=
  δ ≤ meanLift base cand

/-- A baseline clone (`cand = base`) has identically zero total lift. -/
public theorem totalLift_self_zero {n : ℕ} (base : Fin n → ℚ) :
    totalLift base base = 0 := by
  simp [totalLift, pairLift]

/-- A baseline clone (`cand = base`) has identically zero mean lift. -/
public theorem meanLift_self_zero {n : ℕ} (base : Fin n → ℚ) :
    meanLift base base = 0 := by
  simp [meanLift, totalLift_self_zero]

/-- Swapping baseline and candidate negates total lift. -/
public theorem totalLift_antisymm {n : ℕ} (base cand : Fin n → ℚ) :
    totalLift cand base = -totalLift base cand := by
  unfold totalLift pairLift
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Telescopic transitivity of total lift across three models `m₁`, `m₂`, `m₃`. -/
public theorem totalLift_trans {n : ℕ} (m₁ m₂ m₃ : Fin n → ℚ) :
    totalLift m₁ m₃ = totalLift m₁ m₂ + totalLift m₂ m₃ := by
  unfold totalLift pairLift
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Paired sign-flip control: summing `(base, cand)` and `(cand, base)` cancels to `0`. -/
public theorem paired_sign_flip_cancels {n : ℕ} (base cand : Fin n → ℚ) :
    totalLift base cand + totalLift cand base = 0 := by
  rw [totalLift_antisymm base cand]
  ring

/-- Pointwise dominance (`cand i ≤ base i`) implies non-negative total lift. -/
public theorem totalLift_nonneg_of_pointwise {n : ℕ} (base cand : Fin n → ℚ)
    (hle : ∀ i : Fin n, cand i ≤ base i) :
    0 ≤ totalLift base cand := by
  unfold totalLift pairLift
  exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hle i)

/-- Strict dominance on at least one item guarantees strictly positive mean lift for `0 < n`. -/
public theorem meanLift_pos_of_strict_dominance {n : ℕ} (hn : 0 < n)
    (base cand : Fin n → ℚ)
    (hle : ∀ i : Fin n, cand i ≤ base i)
    (hlt : ∃ j : Fin n, cand j < base j) :
    0 < meanLift base cand := by
  unfold meanLift
  have hnq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have htot : 0 < totalLift base cand := by
    rcases hlt with ⟨j, hj⟩
    unfold totalLift pairLift
    have h0 : (0 : ℚ) = ∑ _i : Fin n, (0 : ℚ) := by simp
    rw [h0]
    exact Finset.sum_lt_sum (fun i _ => sub_nonneg.mpr (hle i))
      ⟨j, Finset.mem_univ j, sub_pos.mpr hj⟩
  exact div_pos htot hnq

/-- Common per-item difficulty offsets cancel identically from total lift. -/
public theorem totalLift_shift_invariant {n : ℕ} (base cand offset : Fin n → ℚ) :
    totalLift (fun i => base i + offset i) (fun i => cand i + offset i) =
      totalLift base cand := by
  unfold totalLift pairLift
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Common per-item difficulty offsets cancel identically from mean lift. -/
public theorem meanLift_shift_invariant {n : ℕ} (base cand offset : Fin n → ℚ) :
    meanLift (fun i => base i + offset i) (fun i => cand i + offset i) =
      meanLift base cand := by
  unfold meanLift
  rw [totalLift_shift_invariant]

/-- Permutation invariance: reindexing evaluation items by any bijection preserves total lift. -/
public theorem totalLift_perm_invariant {n : ℕ} (base cand : Fin n → ℚ) (e : Fin n ≃ Fin n) :
    totalLift (fun i => base (e i)) (fun i => cand (e i)) = totalLift base cand := by
  unfold totalLift pairLift
  exact Finset.sum_equiv e (fun _ => by simp) (fun _ _ => rfl)

/-- Every strictly positive lift gate `0 < δ` rejects a baseline clone (`cand = base`). -/
public theorem clone_fails_positive_gate {n : ℕ} (base : Fin n → ℚ) {δ : ℚ} (hδ : 0 < δ) :
    ¬ passesLiftGate base base δ := by
  unfold passesLiftGate
  rw [meanLift_self_zero]
  linarith

/-- Passing a tighter lift gate `δ₂` implies passing every looser gate `δ₁ ≤ δ₂`. -/
public theorem gate_monotone_threshold {n : ℕ} {base cand : Fin n → ℚ} {δ₁ δ₂ : ℚ}
    (hle : δ₁ ≤ δ₂) (hpass : passesLiftGate base cand δ₂) :
    passesLiftGate base cand δ₁ :=
  le_trans hle hpass

/-- Uniform ceiling: if every item has lift `≤ M` and `0 < n`, then `meanLift ≤ M`. -/
public theorem meanLift_le_max_margin {n : ℕ} (hn : 0 < n)
    (base cand : Fin n → ℚ) (M : ℚ)
    (hle : ∀ i : Fin n, pairLift base cand i ≤ M) :
    meanLift base cand ≤ M := by
  unfold meanLift
  have hnq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hsum : totalLift base cand ≤ M * (n : ℚ) := by
    unfold totalLift
    calc
      ∑ i : Fin n, pairLift base cand i ≤ ∑ _i : Fin n, M :=
        Finset.sum_le_sum fun i _ => hle i
      _ = (n : ℚ) * M := by simp [nsmul_eq_mul]
      _ = M * (n : ℚ) := mul_comm (n : ℚ) M
  exact (div_le_iff₀ hnq).mpr hsum

/-- Epistemic customs gate: baseline-clone rejection under any `0 < δ` sits in `.formal`. -/
public theorem clone_rejection_formal {n : ℕ} (base : Fin n → ℚ) {δ : ℚ} (hδ : 0 < δ) :
    EpistemicDerivation .formal (¬ passesLiftGate base base δ) :=
  EpistemicDerivation.formalProof (clone_fails_positive_gate base hδ)

/-- Epistemic customs gate: an empirical evaluation hypothesis lifted through the uniform lift
ceiling remains quarantined in `.hypothesis`. -/
public theorem empirical_lift_ceiling_hypothesis {H : Prop} {n : ℕ} (hn : 0 < n)
    (base cand : Fin n → ℚ) (M : ℚ)
    (hH : EpistemicDerivation .hypothesis H)
    (hbound : H → ∀ i : Fin n, pairLift base cand i ≤ M) :
    EpistemicDerivation .hypothesis (meanLift base cand ≤ M) :=
  EpistemicDerivation.liftHypothesis hH fun h =>
    EpistemicDerivation.formalProof (meanLift_le_max_margin hn base cand M (hbound h))

end PredLift
