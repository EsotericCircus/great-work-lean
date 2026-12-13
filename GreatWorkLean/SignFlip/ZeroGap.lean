/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import GreatWorkLean.CircuitBreakerTelemetry
import all GreatWorkLean.CircuitBreakerTelemetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A blind spot in the released adjacent counter

A zero step between two opposite steps hides the reversal from `signFlipCount`.
-/

@[expose] public section

namespace SignFlip

/-- Zero reports exactly the absence of a strictly negative adjacent product. -/
theorem count_zero_iff {T : ℕ} (d : Fin (T + 1) → ℚ) :
    signFlipCount d = 0 ↔ ∀ i : Fin T, 0 ≤ d i.castSucc * d i.succ := by
  simp [signFlipCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

/-- Any two endpoints become invisible to the counter when separated by a zero. -/
theorem gap_masks (a b : ℚ) : signFlipCount ![a, 0, b] = 0 := by
  rw [count_zero_iff]
  intro i
  fin_cases i <;> simp

/-- Two traces agree on net change and count, even at arbitrary positive amplitude.
The first trace reverses direction. The second stays flat. -/
theorem flat_collision (a : ℚ) (ha : 0 < a) :
    ∃ d e : Fin 3 → ℚ, signFlipCount d = signFlipCount e ∧
      d 0 + d 1 + d 2 = e 0 + e 1 + e 2 ∧
      0 < d 0 ∧ d 2 < 0 ∧ (∀ i, e i = 0) := by
  refine ⟨![a, 0, -a], ![0, 0, 0], (gap_masks a (-a)).trans (gap_masks 0 0).symm,
    ?_, ha, neg_neg_of_pos ha, ?_⟩
  · simp
  · intro i
    fin_cases i <;> rfl

end SignFlip
