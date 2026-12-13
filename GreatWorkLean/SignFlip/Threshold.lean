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
public import GreatWorkLean.SignFlip.Spec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Every positive threshold separates the three counts on some input
-/

@[expose] public section

namespace SignFlip

/-- Even strictly sub-threshold differences can separate all three counts. -/
theorem three_counts (τ x : ℚ) (h : x ≤ τ) (hh : τ < x + x) :
    let xs := [x, -x, x, x, -x, -x]
    rawFlipCount xs = 3 ∧ flipCount τ xs = 1 ∧ deadbandFlipCount τ xs = 0 := by
  have hx : 0 < x := by linarith
  have ht : 0 ≤ τ := by linarith
  have hp : 0 < x + x := by linarith
  have hn : -x + -x < 0 := by linarith
  have ha : |-x + -x| = x + x := by rw [abs_of_neg hn]; ring
  have hm : ¬ x * x < 0 := not_lt.mpr (mul_self_nonneg x)
  dsimp only
  constructor
  · norm_num [rawFlipCount, nonzeroOnly, adj, hx.ne', mul_pos hx hx, hm]
  constructor
  · simp [flipCount, run, step, init, emit, sgnZ, abs_of_pos hx, not_lt.mpr h,
      not_lt.mpr ht, abs_of_pos hp, hh, ha, hp, hp.ne', hn.ne, not_lt_of_gt hn]
  · simp [deadbandFlipCount, big, abs_of_pos hx, not_lt.mpr h, adj]

/-- No strictly positive threshold forces the algorithms to coincide on all inputs. -/
theorem every_positive (τ : ℚ) (ht : 0 < τ) :
    ∃ xs : List ℚ, rawFlipCount xs = 3 ∧ flipCount τ xs = 1 ∧ deadbandFlipCount τ xs = 0 :=
  ⟨_, three_counts τ (3 * τ / 4) (by linarith) (by linarith)⟩

end SignFlip
