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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact silence test after an opposite sign
-/

@[expose] public section

namespace SignFlip

def orient (up : Bool) (x : ℚ) : ℚ := if up then x else -x
def prior (up : Bool) : ℤ := if up then -1 else 1

theorem no_sign_yet_can_store_residue :
    (step 1 init 1).lastSign = 0 ∧ (step 1 init 1).acc = 1 := by
  norm_num [step, init]

theorem flips_never_decrease (τ : ℚ) (xs : List ℚ) (s : State) :
    s.flips ≤ (run τ s xs).flips := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons x xs ih =>
    refine le_trans ?_ (ih (step τ s x))
    unfold step
    split
    · simp [emit]
    · split <;> simp [emit]

private theorem crossing (up : Bool) (τ a x : ℚ) (ha : |a| ≤ τ)
    (hx : 0 ≤ orient up x) (h : τ < |a + x|) : τ < orient up (a + x) := by
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  rcases lt_abs.mp h with hp | hn <;> cases up <;> simp [orient] at hx ⊢ <;> linarith

private theorem register {up : Bool} {s : State} {e : ℚ}
    (hs : s.lastSign = prior up) (he : 0 < orient up e) :
    (emit s e).flips = s.flips + 1 := by
  cases up <;> simp [orient, prior] at he hs
  · have hn : e < 0 := by linarith
    simp [emit, hs, sgnZ, hn.ne, not_lt_of_gt hn]
  · simp [emit, hs, sgnZ, he.ne', he]

/-- Exact test for no new reversal, valid in both directions.
The strict one-sample override and the cumulative test are separate. -/
theorem quiet_iff (τ : ℚ) (hτ : 0 ≤ τ) (up : Bool) (ys : List ℚ) (s : State)
    (hs : s.lastSign = prior up) (hb : |s.acc| ≤ τ)
    (hy : ∀ y ∈ ys, 0 ≤ orient up y) :
    (run τ s ys).flips = s.flips ↔
      (∀ y ∈ ys, |y| ≤ τ) ∧ orient up (s.acc + ys.sum) ≤ τ := by
  induction ys generalizing s with
  | nil =>
    have hh := abs_le.mp hb
    cases up <;> simp [run, orient] <;> linarith
  | cons x xs ih =>
    have hx := hy x (by simp)
    have hr : ∀ y ∈ xs, 0 ≤ orient up y := fun y h => hy y (by simp [h])
    have hsum : 0 ≤ orient up xs.sum := by
      clear ih hy
      induction xs with
      | nil => simp [orient]
      | cons y ys ih' =>
        have h1 := hr y (by simp)
        have h2 := ih' (fun z hz => hr z (by simp [hz]))
        cases up <;> simp [orient] at h1 h2 ⊢ <;> linarith
    change (run τ (step τ s x) xs).flips = s.flips ↔ _
    by_cases bigx : τ < |x|
    · have xpos : 0 < orient up x := by
        have hh := crossing up τ 0 x (by simpa using hτ) hx (by simpa using bigx)
        simpa using lt_of_le_of_lt hτ hh
      have hf := flips_never_decrease τ xs (emit s x)
      rw [register hs xpos] at hf
      rw [show step τ s x = emit s x by simp [step, bigx]]
      exact iff_of_false (by omega) (fun h => (not_le.mpr bigx) (h.1 x (by simp)))
    · by_cases large : τ < |s.acc + x|
      · have hp := crossing up τ s.acc x hb hx large
        have hf := flips_never_decrease τ xs (emit s (s.acc + x))
        rw [register hs (lt_of_le_of_lt hτ hp)] at hf
        rw [show step τ s x = emit s (s.acc + x) by simp [step, bigx, large]]
        refine iff_of_false (by omega) (fun h => ?_)
        have hu := h.2
        cases up <;> simp [orient] at hp hsum hu <;> linarith
      · let s' := {s with acc := s.acc + x}
        have hstep : step τ s x = s' := by simp [step, bigx, large, s']
        rw [hstep]
        change (run τ s' xs).flips = s'.flips ↔ _
        rw [ih s' hs (le_of_not_gt large) hr]
        simp [s', le_of_not_gt bigx, add_assoc]

/-- The uniform 2τ sufficient condition allows adversarial initial residue. -/
theorem detects_beyond_twice (τ : ℚ) (hτ : 0 ≤ τ) (up : Bool) (ys : List ℚ) (s : State)
    (hs : s.lastSign = prior up) (hb : |s.acc| ≤ τ)
    (hy : ∀ y ∈ ys, 0 ≤ orient up y) (h : 2 * τ < orient up ys.sum) :
    s.flips < (run τ s ys).flips := by
  refine lt_of_le_of_ne (flips_never_decrease τ ys s) (fun he => ?_)
  have hl := ((quiet_iff τ hτ up ys s hs hb hy).mp he.symm).2
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  cases up <;> simp [orient] at h hl <;> linarith

/-- A reachable prefix builds the opposing residue. Equality at 2τ is insufficient. -/
theorem equality_can_miss : (run 1 init [-2,-1]).lastSign = -1 ∧
    (run 1 init [-2,-1]).acc = -1 ∧ flipCount 1 [-2,-1,1,1] = 0 ∧
    flipCount 1 [-2,-1,1,1,1/1000] = 1 := by
  norm_num [flipCount, run, init, step, emit, sgnZ]

end SignFlip
