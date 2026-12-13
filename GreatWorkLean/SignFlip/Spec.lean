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
public import GreatWorkLean.SignFlip.Ceiling
public import GreatWorkLean.SignFlip.Boundary
public import GreatWorkLean.SignFlip.ZeroGap
import all GreatWorkLean.CircuitBreakerTelemetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Observable conditions for a thresholded counter
-/

@[expose] public section

namespace SignFlip

abbrev Counter := ℚ → List ℚ → ℕ

def CountCeiling (c : Counter) : Prop :=
  ∀ τ : ℚ, 0 ≤ τ → ∀ xs, c τ xs ≤ rawFlipCount xs

/-- An opposite, above-threshold anchor provides a public way to clear the state. -/
def AnchoredDrift (c : Counter) : Prop :=
  ∀ (τ : ℚ), 0 ≤ τ → ∀ (up : Bool) (xs : List ℚ) (a : ℚ) (ys : List ℚ),
    τ < |a| → sgnZ a = prior up →
    (∀ y ∈ ys, 0 ≤ orient up y) → τ < orient up ys.sum →
    c τ (xs ++ [a]) < c τ ((xs ++ [a]) ++ ys)

structure CounterSpec (c : Counter) : Prop where
  ceiling : CountCeiling c
  coverage : ∀ τ : ℚ, 0 ≤ τ → ∀ xs, deadbandFlipCount τ xs ≤ c τ xs
  zero : ∀ τ : ℚ, 0 ≤ τ → ∀ xs ys, c τ (xs ++ [0] ++ ys) = c τ (xs ++ ys)
  drift : AnchoredDrift c

/-- At zero tolerance the two bounds already coincide. -/
theorem calibration {c : Counter} (h : CounterSpec c) (xs : List ℚ) :
    c 0 xs = rawFlipCount xs := by
  apply le_antisymm (h.ceiling 0 le_rfl xs)
  simpa [deadbandFlipCount_zero] using h.coverage 0 le_rfl xs

/-- Direct bridge between the released adjacent counter and the count bounds. -/
theorem separates_gap {c : Counter} (h : CounterSpec c)
    (τ a : ℚ) (hτ : 0 ≤ τ) (ha : τ < a) :
    signFlipCount ![a, 0, -a] = signFlipCount ![(0 : ℚ), 0, 0] ∧
    c τ [a,0,-a] = 1 ∧ c τ [0,0,0] = 0 := by
  have hp := lt_of_le_of_lt hτ ha
  have hm := mul_pos hp hp
  have lower := h.coverage τ hτ [a,0,-a]
  have upper := h.ceiling τ hτ [a,0,-a]
  have flat := h.ceiling τ hτ [0,0,0]
  have hm' : a * -a < 0 := mul_neg_of_pos_of_neg hp (neg_neg_of_pos hp)
  have hb : big τ [a,0,-a] = [a,-a] := by simp [big, abs_of_pos hp, ha, not_lt.mpr hτ]
  have hd : deadbandFlipCount τ [a,0,-a] = 1 := by
    rw [deadbandFlipCount, hb, adj, adj, ite_eq_left hm']
  rw [hd] at lower
  rw [rawFlipCount_masked_reversal a hp] at upper
  rw [rawFlipCount_flat_zero, Nat.le_zero] at flat
  exact ⟨(gap_masks a (-a)).trans (gap_masks 0 0).symm, le_antisymm upper lower, flat⟩

theorem residue_drift : AnchoredDrift flipCount := by
  intro τ hτ up xs a ys ha hsign hy hsum
  let s := run τ init (xs ++ [a])
  have hstart : s = step τ (run τ init xs) a := by simp [s, run]
  have hstate := big_sample_sets_sign τ a (run τ init xs) ha
  have hs : s.lastSign = prior up := by rw [hstart, hstate.1, hsign]
  have ha0 : s.acc = 0 := by rw [hstart, hstate.2]
  have hb : |s.acc| ≤ τ := by simpa [ha0] using hτ
  have hrun : run τ init ((xs ++ [a]) ++ ys) = run τ s ys := by
    simp only [s, run, List.foldl_append]
  unfold flipCount
  rw [hrun]
  refine lt_of_le_of_ne (flips_never_decrease τ ys s) (fun h => ?_)
  have bad := ((quiet_iff τ hτ up ys s hs hb hy).mp h.symm).2
  rw [ha0, zero_add] at bad
  exact (not_le.mpr hsum) bad

/-- Conditional assembly, explicitly leaving the ceiling as the integration point. -/
theorem residue_spec_of_ceiling (upper : CountCeiling flipCount) : CounterSpec flipCount :=
  ⟨upper, deadband_le_flipCount, flipCount_insert_zero, residue_drift⟩

/-- A fixed deadband alone misses this anchored drift even though each step is allowed. -/
theorem deadband_fails_drift : ¬ AnchoredDrift deadbandFlipCount := by
  intro h
  have bad := h 1 (by norm_num) false [] 2 [-1,-1] (by norm_num)
    (by norm_num [sgnZ, prior]) (by simp [orient]) (by norm_num [orient])
  norm_num [deadbandFlipCount, big, adj] at bad

/-- The four conditions admit the unfiltered counter whenever they admit any counter. -/
theorem raw_also_qualifies {c : Counter} (h : CounterSpec c) :
    CounterSpec (fun _ xs => rawFlipCount xs) where
  ceiling := fun _ _ _ => le_rfl
  coverage := fun τ hτ xs => le_trans (h.coverage τ hτ xs) (h.ceiling τ hτ xs)
  zero := by
    intro _ _ xs ys
    simpa only [calibration h] using h.zero 0 le_rfl xs ys
  drift := by
    intro τ hτ up xs a ys ha hs hy hsum
    simpa only [calibration h] using h.drift 0 le_rfl up xs a ys
      (lt_of_le_of_lt hτ ha) hs hy (lt_of_le_of_lt hτ hsum)

/-- A proposed extra condition. A small reversal from a cleared state stays quiet. -/
def AnchoredQuiet (c : Counter) : Prop :=
  ∀ (τ : ℚ), 0 ≤ τ → ∀ (xs : List ℚ) (a y : ℚ),
    τ < |a| → |y| ≤ τ → c τ (xs ++ [a,y]) = c τ (xs ++ [a])

theorem residue_quiet : AnchoredQuiet flipCount := by
  intro τ _ xs a y ha hy
  have hb : ¬ τ < |y| := not_lt.mpr hy
  simp [flipCount, run, step, ha, hb, emit]

theorem raw_fails_quiet : ¬ AnchoredQuiet (fun _ xs => rawFlipCount xs) := by
  intro h
  have bad := h 1 (by norm_num) [] 2 (-1) (by norm_num) (by norm_num)
  norm_num [rawFlipCount, nonzeroOnly, adj] at bad


/-- The residue counter meets the four conditions. -/
theorem residue_spec : CounterSpec flipCount :=
  residue_spec_of_ceiling flipCount_le_rawFlipCount

end SignFlip
