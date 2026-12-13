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
# The five conditions bound a counter without choosing it
-/

@[expose] public section

namespace SignFlip

def HasBig (τ : ℚ) (xs : List ℚ) : Prop := ∃ x ∈ xs, τ < |x|

instance (τ : ℚ) (xs : List ℚ) : Decidable (HasBig τ xs) := by
  unfold HasBig; infer_instance

/-- Residue counter when something loud has been seen, otherwise `quietValue`. -/
def patched (quietValue : List ℚ → ℕ) : Counter :=
  fun τ xs => if HasBig τ xs then flipCount τ xs else quietValue xs

def blind : Counter := patched (fun _ => 0)
def loud : Counter := patched rawFlipCount

theorem hasBig_insert_zero (τ : ℚ) (hτ : 0 ≤ τ) (xs ys : List ℚ) :
    HasBig τ (xs ++ [0] ++ ys) ↔ HasBig τ (xs ++ ys) := by
  have h0 : ¬ τ < |(0 : ℚ)| := by simpa using hτ
  simp only [HasBig, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨x, (hx | hx) | hx, h⟩
    · exact ⟨x, Or.inl hx, h⟩
    · exact absurd (hx ▸ h) h0
    · exact ⟨x, Or.inr hx, h⟩
  · rintro ⟨x, hx | hx, h⟩
    · exact ⟨x, Or.inl (Or.inl hx), h⟩
    · exact ⟨x, Or.inr hx, h⟩

theorem patched_spec (q : List ℚ → ℕ) (base : CounterSpec flipCount)
    (hq : ∀ xs, q xs ≤ rawFlipCount xs)
    (hz : ∀ xs ys, q (xs ++ [0] ++ ys) = q (xs ++ ys)) :
    CounterSpec (patched q) ∧ AnchoredQuiet (patched q) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro τ hτ xs
    unfold patched
    split
    · exact base.ceiling τ hτ xs
    · exact hq xs
  · intro τ hτ xs
    unfold patched
    split
    · exact base.coverage τ hτ xs
    · rename_i h
      have : big τ xs = [] := by
        unfold big
        rw [List.filter_eq_nil_iff]
        intro x hx hb
        exact h ⟨x, hx, of_decide_eq_true hb⟩
      simp [deadbandFlipCount, this, adj]
  · intro τ hτ xs ys
    unfold patched
    rw [base.zero τ hτ, hz]
    exact if_congr (hasBig_insert_zero τ hτ xs ys) rfl rfl
  · intro τ hτ up xs a ys ha hs hy hsum
    have h1 : HasBig τ (xs ++ [a]) := ⟨a, by simp, ha⟩
    have h2 : HasBig τ (xs ++ [a] ++ ys) := ⟨a, by simp, ha⟩
    unfold patched
    rw [ite_eq_left h1, ite_eq_left h2]
    exact base.drift τ hτ up xs a ys ha hs hy hsum
  · intro τ hτ xs a y ha hy
    have h1 : HasBig τ (xs ++ [a, y]) := ⟨a, by simp, ha⟩
    have h2 : HasBig τ (xs ++ [a]) := ⟨a, by simp, ha⟩
    unfold patched
    rw [ite_eq_left h1, ite_eq_left h2]
    exact residue_quiet τ hτ xs a y ha hy

/-- A slow reversal with no loud sample: three different answers, all allowed. -/
theorem slow_reversal_values :
    blind 2 [1,1,1,-1,-1,-1] = 0 ∧ flipCount 2 [1,1,1,-1,-1,-1] = 1 ∧
    loud 2 [1,-1,1,-1] = 3 ∧ flipCount 2 [1,-1,1,-1] = 0 := by
  have h1 : ¬ HasBig 2 [1,1,1,-1,-1,-1] := by norm_num [HasBig]
  have h2 : ¬ HasBig 2 [1,-1,1,-1] := by norm_num [HasBig]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [blind, patched, h1]
  · norm_num [flipCount, run, init, step, emit, sgnZ]
  · simp only [loud, patched, ite_eq_right h2]
    norm_num [rawFlipCount, nonzeroOnly, adj]
  · norm_num [flipCount, run, init, step, emit, sgnZ]

/-- Given that the residue counter meets the four rules (`residue_verified`), the five rules
admit at least three different counters, one of them blind to the slow reversal. -/
theorem five_rules_underdetermine :
    (CounterSpec blind ∧ AnchoredQuiet blind) ∧
    (CounterSpec loud ∧ AnchoredQuiet loud) ∧
    blind 2 [1,1,1,-1,-1,-1] ≠ flipCount 2 [1,1,1,-1,-1,-1] ∧
    loud 2 [1,-1,1,-1] ≠ flipCount 2 [1,-1,1,-1] := by
  have base : CounterSpec flipCount := residue_spec
  have v := slow_reversal_values
  refine ⟨patched_spec _ base (fun _ => Nat.zero_le _) (fun _ _ => rfl),
    patched_spec _ base (fun _ => le_rfl) rawFlipCount_insert_zero, ?_, ?_⟩
  · rw [v.1, v.2.1]; decide
  · rw [v.2.2.1, v.2.2.2]; decide

end SignFlip
