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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paired binary decisions

A changed decision either fixes an error or spoils a correct answer, so the changed weight bounds
the gain. Rows share one truth value and a nonnegative weight.
-/

@[expose] public section

namespace SignFlip

variable {ι : Type*} [Fintype ι]

def score (w : ι → ℚ) (truth predict : ι → Bool) : ℚ :=
  ∑ i, if predict i = truth i then w i else 0

def changed (w : ι → ℚ) (base candidate : ι → Bool) : ℚ :=
  ∑ i, if candidate i = base i then 0 else w i

def spoiled (w : ι → ℚ) (truth base candidate : ι → Bool) : ℚ :=
  ∑ i, if base i = truth i ∧ candidate i ≠ truth i then w i else 0

/-- A changed binary decision either fixes an error or spoils a correct
answer. The changed weight alone bounds the possible gain and loss. -/
theorem gain_and_bound (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (truth base candidate : ι → Bool) :
    score w truth candidate - score w truth base =
      changed w base candidate - 2 * spoiled w truth base candidate ∧
    |score w truth candidate - score w truth base| ≤ changed w base candidate := by
  have eq : score w truth candidate - score w truth base =
      changed w base candidate - 2 * spoiled w truth base candidate := by
    unfold score changed spoiled
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases truth i <;> cases base i <;> cases candidate i <;> norm_num <;> ring
  have lo : 0 ≤ spoiled w truth base candidate := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact hw i
    · exact le_rfl
  have hi : spoiled w truth base candidate ≤ changed w base candidate := by
    apply Finset.sum_le_sum
    intro i _
    split
    · next h => rw [ite_eq_right (show candidate i ≠ base i by rw [h.1]; exact h.2)]
    · split
      · exact le_rfl
      · exact hw i
  refine ⟨eq, ?_⟩
  rw [eq, abs_le]
  constructor <;> linarith

end SignFlip
