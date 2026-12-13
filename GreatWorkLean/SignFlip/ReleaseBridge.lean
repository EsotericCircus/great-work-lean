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
public import GreatWorkLean.SignFlip.Residue
public import GreatWorkLean.CircuitBreakerTelemetry
import all GreatWorkLean.CircuitBreakerTelemetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The released adjacent counter against the residue counter at zero tolerance
-/

@[expose] public section

namespace SignFlip

theorem signFlipCount_eq_adj : ∀ (T : ℕ) (dC : Fin (T + 1) → ℚ),
    signFlipCount dC = adj (List.ofFn dC) := by
  intro T
  induction T with
  | zero => intro dC; simp [signFlipCount, adj]
  | succ T ih =>
    intro dC
    have h := ih (fun i => dC i.succ)
    unfold signFlipCount at h ⊢
    rw [Finset.card_filter] at h ⊢
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.ofFn_succ, adj]
    rw [List.ofFn_succ] at h
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc]
    rw [h]
    rfl

/-- The released counter is a lower bound for the residue counter at zero tolerance. -/
theorem released_le_residue_zero {T : ℕ} (dC : Fin (T + 1) → ℚ) :
    signFlipCount dC ≤ flipCount 0 (List.ofFn dC) := by
  rw [signFlipCount_eq_adj, flipCount_zero_eq_rawFlipCount]
  exact adj_le_rawFlipCount _

/-- It can be strictly lower: a zero in the middle hides a reversal. -/
theorem released_strictly_lower :
    signFlipCount ![(1 : ℚ), 0, -1] < flipCount 0 (List.ofFn ![(1 : ℚ), 0, -1]) := by
  rw [signFlipCount_eq_adj]
  norm_num [adj, flipCount, run, init, step, emit, sgnZ, List.ofFn_succ]

end SignFlip
