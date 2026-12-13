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
public import GreatWorkLean.SignFlip.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The residue counter

A step larger than `τ` registers its own sign and clears the residue. Smaller steps accumulate
and register when their sum passes `τ`.
-/

@[expose] public section

namespace SignFlip

/-- Counter state: residue, last registered sign, flips so far. -/
structure State where
  acc : ℚ
  lastSign : ℤ
  flips : ℕ

/-- Register the sign of `e` and clear the residue. -/
def emit (st : State) (e : ℚ) : State :=
  { acc := 0, lastSign := sgnZ e,
    flips := st.flips + (if st.lastSign * sgnZ e < 0 then 1 else 0) }

def step (τ : ℚ) (st : State) (x : ℚ) : State :=
  if τ < |x| then emit st x
  else if τ < |st.acc + x| then emit st (st.acc + x)
  else { st with acc := st.acc + x }

def run (τ : ℚ) (st : State) (xs : List ℚ) : State := xs.foldl (step τ) st

def init : State := { acc := 0, lastSign := 0, flips := 0 }

def flipCount (τ : ℚ) (xs : List ℚ) : ℕ := (run τ init xs).flips

/-- Property 1: a sample above `τ` always becomes the current sign. -/
theorem big_sample_sets_sign (τ x : ℚ) (st : State) (h : τ < |x|) :
    (step τ st x).lastSign = sgnZ x ∧ (step τ st x).acc = 0 := by
  unfold step
  rw [ite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem step_acc_bounded (τ : ℚ) (hτ : 0 ≤ τ) (st : State) (x : ℚ) :
    |(step τ st x).acc| ≤ τ := by
  unfold step
  by_cases h1 : τ < |x|
  · rw [ite_eq_left h1]; simpa [emit] using hτ
  · rw [ite_eq_right h1]
    by_cases h2 : τ < |st.acc + x|
    · rw [ite_eq_left h2]; simpa [emit] using hτ
    · rw [ite_eq_right h2]; exact le_of_not_gt h2

theorem run_acc_bounded (τ : ℚ) (hτ : 0 ≤ τ) (xs : List ℚ) :
    ∀ st : State, |st.acc| ≤ τ → |(run τ st xs).acc| ≤ τ := by
  induction xs with
  | nil => intro st h; exact h
  | cons x rest ih =>
    intro st _
    exact ih (step τ st x) (step_acc_bounded τ hτ st x)

theorem step_zero (τ : ℚ) (hτ : 0 ≤ τ) (st : State) (h : |st.acc| ≤ τ) :
    step τ st 0 = st := by
  have h1 : ¬ τ < |(0 : ℚ)| := by simpa using hτ
  have h2 : ¬ τ < |st.acc + 0| := by simpa using h
  unfold step
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

/-- Property 3: inserted zeros change nothing. -/
theorem flipCount_insert_zero (τ : ℚ) (hτ : 0 ≤ τ) (xs ys : List ℚ) :
    flipCount τ (xs ++ [0] ++ ys) = flipCount τ (xs ++ ys) := by
  have hb : |(run τ init xs).acc| ≤ τ :=
    run_acc_bounded τ hτ xs init (by simpa [init] using hτ)
  have hz := step_zero τ hτ _ hb
  unfold run at hz
  unfold flipCount run
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hz]

/-- Main invariant. `q` is the last above-threshold sample (0 if none). The counter may
    already have banked one flip that the deadband counter has not reached yet. -/
private theorem banked (τ : ℚ) (hτ : 0 ≤ τ) (xs : List ℚ) : ∀ (st : State) (q : ℚ),
    (st.lastSign = 0 ∨ st.lastSign = 1 ∨ st.lastSign = -1) →
    (q ≠ 0 → st.lastSign ≠ 0) →
    st.flips + adj (q :: big τ xs)
      ≤ (run τ st xs).flips + (if sgnZ q * st.lastSign < 0 then 1 else 0) := by
  induction xs with
  | nil => intro st q _ _; simp [run, big, adj]
  | cons x rest ih =>
    intro st q hl hq
    have hrun : run τ st (x :: rest) = run τ (step τ st x) rest := rfl
    rw [hrun]
    by_cases h1 : τ < |x|
    · have hx : x ≠ 0 := by
        intro h0; rw [h0, abs_zero] at h1; exact absurd hτ (not_le_of_gt h1)
      have hs : sgnZ x = 1 ∨ sgnZ x = -1 := by
        rcases sgnZ_cases x with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h hx
        · exact Or.inl h
        · exact Or.inr h
      have hstep : step τ st x = emit st x := by unfold step; rw [ite_eq_left h1]
      have hbig : big τ (x :: rest) = x :: big τ rest := by simp [big, h1]
      have H := ih (emit st x) x (Or.inr hs)
        (fun _ => by simp only [emit]; rcases hs with h | h <;> rw [h] <;> decide)
      have hzero : ¬ (sgnZ x * (emit st x).lastSign < 0) := by
        simp only [emit]; rcases hs with h | h <;> rw [h] <;> decide
      rw [ite_eq_right hzero] at H
      rw [hstep, hbig, adj]
      have key : (if q * x < 0 then 1 else 0) + st.flips
          ≤ (emit st x).flips + (if sgnZ q * st.lastSign < 0 then 1 else 0) := by
        simp only [emit, mul_neg_iff_sgnZ q x]
        have hql : sgnZ q ≠ 0 → st.lastSign ≠ 0 := by
          intro h; apply hq; intro h0; exact h (by simp [sgnZ, h0])
        have hsq : sgnZ q = 0 ∨ sgnZ q = 1 ∨ sgnZ q = -1 := by
          rcases sgnZ_cases q with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
        rcases hs with h | h <;> rcases hsq with h' | h' | h' <;>
          rcases hl with l | l | l <;> simp [h, h', l] at hql ⊢ <;> omega
      omega
    · have hbig : big τ (x :: rest) = big τ rest := by simp [big, h1]
      rw [hbig]
      by_cases h2 : τ < |st.acc + x|
      · have he : st.acc + x ≠ 0 := by
          intro h0; rw [h0, abs_zero] at h2; exact absurd hτ (not_le_of_gt h2)
        have hs : sgnZ (st.acc + x) = 1 ∨ sgnZ (st.acc + x) = -1 := by
          rcases sgnZ_cases (st.acc + x) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd h he
          · exact Or.inl h
          · exact Or.inr h
        have hstep : step τ st x = emit st (st.acc + x) := by
          unfold step; rw [ite_eq_right h1, ite_eq_left h2]
        have H := ih (emit st (st.acc + x)) q (Or.inr hs)
          (fun _ => by simp only [emit]; rcases hs with h | h <;> rw [h] <;> decide)
        rw [hstep]
        have key : st.flips + (if sgnZ q * (emit st (st.acc + x)).lastSign < 0 then 1 else 0)
            ≤ (emit st (st.acc + x)).flips
              + (if sgnZ q * st.lastSign < 0 then 1 else 0) := by
          simp only [emit]
          have hql : sgnZ q ≠ 0 → st.lastSign ≠ 0 := by
            intro h; apply hq; intro h0; exact h (by simp [sgnZ, h0])
          have hsq : sgnZ q = 0 ∨ sgnZ q = 1 ∨ sgnZ q = -1 := by
            rcases sgnZ_cases q with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
          rcases hs with h | h <;> rcases hsq with h' | h' | h' <;>
            rcases hl with l | l | l <;> simp [h, h', l] at hql ⊢ <;> omega
        omega
      · have hstep : step τ st x = { st with acc := st.acc + x } := by
          unfold step; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hstep]
        exact ih { st with acc := st.acc + x } q hl hq

/-- Property 2: never fewer flips than the deadband counter. -/
theorem deadband_le_flipCount (τ : ℚ) (hτ : 0 ≤ τ) (xs : List ℚ) :
    deadbandFlipCount τ xs ≤ flipCount τ xs := by
  have H := banked τ hτ xs init 0 (Or.inl rfl) (fun h => absurd rfl h)
  have h0 : adj (0 :: big τ xs) = adj (big τ xs) := adj_zero_cons _
  rw [h0] at H
  simpa [init, deadbandFlipCount, flipCount, sgnZ] using H

/-- Property 4: at `τ = 0` this is exactly the last-nonzero-sign (ZERO) counter. -/
theorem flipCount_zero_eq_rawFlipCount (xs : List ℚ) :
    flipCount 0 xs = rawFlipCount xs := by
  unfold rawFlipCount nonzeroOnly
  have key : ∀ (xs : List ℚ) (q : ℚ) (f : ℕ),
      (run 0 { acc := 0, lastSign := sgnZ q, flips := f } xs).flips
        = f + adj (q :: xs.filter (fun x => decide (x ≠ 0))) := by
    intro xs
    induction xs with
    | nil => intro q f; simp [run, adj]
    | cons x rest ih =>
      intro q f
      have hrun : ∀ st, run 0 st (x :: rest) = run 0 (step 0 st x) rest := fun _ => rfl
      rw [hrun]
      by_cases hx : x = 0
      · subst hx
        rw [step_zero 0 le_rfl _ (by simp)]
        simpa using ih q f
      · have hstep : step 0 { acc := 0, lastSign := sgnZ q, flips := f } x
            = { acc := 0, lastSign := sgnZ x, flips := f + (if q * x < 0 then 1 else 0) } := by
          unfold step
          rw [ite_eq_left (abs_pos.mpr hx)]
          simp only [emit, mul_neg_iff_sgnZ q x]
        rw [hstep, ih x]
        have hf : (x :: rest).filter (fun y => decide (y ≠ 0))
            = x :: rest.filter (fun y => decide (y ≠ 0)) := by simp [hx]
        rw [hf, adj]
        omega
  have h := key xs 0 0
  have h0 : sgnZ 0 = 0 := by simp [sgnZ]
  rw [h0] at h
  unfold flipCount init
  rw [h]
  cases xs.filter (fun x => decide (x ≠ 0)) <;> simp [adj]

/-- Property 5 and the two failures of the previous counter. -/
theorem witness_drift_and_reversal :
    flipCount 1 [2, -1, -1, -1, -1, -1] = 1 ∧ flipCount 1 [2, 1, -2] = 1 := by
  constructor <;> norm_num [flipCount, run, init, step, emit, sgnZ]

/-- Limit: widening the deadband can still create a flip. -/
theorem witness_not_antitone :
    flipCount 5 [-6, -2, 3, 4] = 0 ∧ flipCount 6 [-6, -2, 3, 4] = 1 := by
  constructor <;> norm_num [flipCount, run, init, step, emit, sgnZ]

/-- Limit: discarding residue can lose a flip the pure accumulator would report. -/
theorem witness_residue_discarded :
    flipCount 5 [1, -6, -3, 4, 3] = 0 := by
  norm_num [flipCount, run, init, step, emit, sgnZ]


/-- A smaller non-antitone example. -/
theorem witness_minimal_not_antitone :
    flipCount 2 [-3, -2, 2, 2] = 0 ∧ flipCount 3 [-3, -2, 2, 2] = 1 := by
  constructor <;> norm_num [flipCount, run, init, step, emit, sgnZ]

end SignFlip
