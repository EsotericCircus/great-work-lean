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
# Sign-flip counting over rational step lists

Shared definitions: the adjacent counter, the zero-removing counter, the deadband counter and
their basic invariances.
-/

@[expose] public section

namespace SignFlip

/-- Adjacent-product sign-flip count over a list. -/
def adj : List ℚ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x * y < 0 then 1 else 0) + adj (y :: rest)

/-- Remove zero steps, preserving order. -/
def nonzeroOnly (xs : List ℚ) : List ℚ := xs.filter (fun x => decide (x ≠ 0))

/-- Adjacent count after removing zeros. -/
def rawFlipCount (xs : List ℚ) : ℕ := adj (nonzeroOnly xs)

/-- Keep only steps strictly larger than `τ` in magnitude. -/
def big (τ : ℚ) (xs : List ℚ) : List ℚ := xs.filter (fun x => decide (τ < |x|))

/-- Adjacent count after removing steps inside the deadband. -/
def deadbandFlipCount (τ : ℚ) (xs : List ℚ) : ℕ := adj (big τ xs)

/-- The sign of a rational as an integer. -/
def sgnZ (q : ℚ) : ℤ := if q = 0 then 0 else if 0 < q then 1 else -1

theorem sgnZ_cases (q : ℚ) :
    (q = 0 ∧ sgnZ q = 0) ∨ (0 < q ∧ sgnZ q = 1) ∨ (q < 0 ∧ sgnZ q = -1) := by
  rcases lt_trichotomy q 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h, by simp [sgnZ, h.ne, not_lt_of_gt h]⟩)
  · exact Or.inl ⟨h, by simp [sgnZ, h]⟩
  · exact Or.inr (Or.inl ⟨h, by simp [sgnZ, h.ne', h]⟩)

theorem mul_neg_iff_sgnZ (q x : ℚ) : q * x < 0 ↔ sgnZ q * sgnZ x < 0 := by
  rcases sgnZ_cases q with ⟨hq, sq⟩ | ⟨hq, sq⟩ | ⟨hq, sq⟩ <;>
    rcases sgnZ_cases x with ⟨hx, sx⟩ | ⟨hx, sx⟩ | ⟨hx, sx⟩ <;>
    rw [sq, sx] <;> simp [mul_neg_iff, hq, hx, not_lt_of_gt]

theorem adj_zero_cons (l : List ℚ) : adj (0 :: l) = adj l := by
  cases l <;> simp [adj]

theorem adj_le_cons (x : ℚ) (l : List ℚ) : adj l ≤ adj (x :: l) := by
  cases l <;> simp [adj]

/-- Removing zeros never loses an adjacent flip. -/
theorem adj_le_rawFlipCount : ∀ l : List ℚ, adj l ≤ rawFlipCount l
  | [] => by simp [adj]
  | [_] => by simp [adj]
  | x :: y :: rest => by
    have ih := adj_le_rawFlipCount (y :: rest)
    unfold rawFlipCount at ih ⊢
    by_cases hx : x = 0
    · have h1 : nonzeroOnly (x :: y :: rest) = nonzeroOnly (y :: rest) := by
        simp [nonzeroOnly, hx]
      rw [h1, hx, adj_zero_cons]
      exact ih
    · by_cases hy : y = 0
      · have h1 : nonzeroOnly (x :: y :: rest) = x :: nonzeroOnly rest := by
          simp [nonzeroOnly, hx, hy]
        have h2 : nonzeroOnly (y :: rest) = nonzeroOnly rest := by simp [nonzeroOnly, hy]
        have h3 : adj (y :: rest) ≤ adj (nonzeroOnly rest) := h2 ▸ ih
        have h4 : adj (x :: y :: rest) = adj (y :: rest) := by simp [adj, hy]
        rw [h1, h4]
        exact le_trans h3 (adj_le_cons x (nonzeroOnly rest))
      · have h1 : nonzeroOnly (x :: y :: rest) = x :: y :: nonzeroOnly rest := by
          simp [nonzeroOnly, hx, hy]
        have h2 : nonzeroOnly (y :: rest) = y :: nonzeroOnly rest := by simp [nonzeroOnly, hy]
        rw [h2] at ih
        rw [h1, adj, adj]
        exact Nat.add_le_add_left ih _

theorem nonzeroOnly_insert_zero (xs ys : List ℚ) :
    nonzeroOnly (xs ++ [0] ++ ys) = nonzeroOnly (xs ++ ys) := by
  simp [nonzeroOnly, List.filter_append]

/-- Inserted zeros do not change the zero-removing count. -/
theorem rawFlipCount_insert_zero (xs ys : List ℚ) :
    rawFlipCount (xs ++ [0] ++ ys) = rawFlipCount (xs ++ ys) := by
  unfold rawFlipCount
  rw [nonzeroOnly_insert_zero]

/-- A reversal across a zero is counted once. -/
theorem rawFlipCount_masked_reversal (a : ℚ) (ha : 0 < a) : rawFlipCount [a, 0, -a] = 1 := by
  have h1 : a ≠ 0 := ne_of_gt ha
  have h2 : a * -a < 0 := mul_neg_of_pos_of_neg ha (neg_neg_of_pos ha)
  have h3 : nonzeroOnly [a, 0, -a] = [a, -a] := by simp [nonzeroOnly, h1]
  unfold rawFlipCount
  rw [h3, adj, adj, ite_eq_left h2]

theorem rawFlipCount_flat_zero : rawFlipCount [0, 0, 0] = 0 := by
  simp [rawFlipCount, nonzeroOnly, adj]

/-- Inserting any step inside the deadband leaves the filtered list unchanged. -/
theorem big_insert_noise (τ z : ℚ) (hz : |z| ≤ τ) (xs ys : List ℚ) :
    big τ (xs ++ [z] ++ ys) = big τ (xs ++ ys) := by
  have h : ¬ τ < |z| := not_lt_of_ge hz
  simp [big, List.filter_append, h]

theorem deadbandFlipCount_insert_noise (τ z : ℚ) (hz : |z| ≤ τ) (xs ys : List ℚ) :
    deadbandFlipCount τ (xs ++ [z] ++ ys) = deadbandFlipCount τ (xs ++ ys) := by
  unfold deadbandFlipCount
  rw [big_insert_noise τ z hz]

theorem big_zero (xs : List ℚ) : big 0 xs = nonzeroOnly xs := by
  unfold big nonzeroOnly
  congr 1
  ext x
  simp [abs_pos]

theorem deadbandFlipCount_zero (xs : List ℚ) : deadbandFlipCount 0 xs = rawFlipCount xs := by
  unfold deadbandFlipCount rawFlipCount
  rw [big_zero]

/-- The adjacent counter misses a reversal across a zero; the zero-removing counter sees it. -/
theorem witness_one_zero_neg_one : adj [1, 0, -1] = 0 ∧ rawFlipCount [1, 0, -1] = 1 := by
  refine ⟨by simp [adj], ?_⟩
  exact rawFlipCount_masked_reversal 1 one_pos

/-- With `τ = 10⁻⁶` a `10⁻⁹` step is suppressed while a unit step still counts. -/
theorem witness_noise_suppressed_vs_signal :
    deadbandFlipCount (1 / 1000000) [1, 0, -1 / 1000000000] = 0 ∧
    deadbandFlipCount (1 / 1000000) [1, 0, -1] = 1 := by
  constructor <;>
    norm_num [deadbandFlipCount, big, List.filter_cons, adj, abs_of_nonneg, abs_of_nonpos]

end SignFlip
