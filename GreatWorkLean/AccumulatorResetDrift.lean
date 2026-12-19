/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cumulative Extrema vs. Per-Step Reset Drift and Threshold Boundary Separation

Formalizes two recurring implementation-drift mechanisms on real scalar trajectories:
1. **Cumulative peak vs. reset tracker:** Folding `max` across a list `xs` starting from `acc`
   (`runningMax acc xs`) upper-bounds the initial accumulator, every visited element, and the
   final value (`resetPeak acc xs ≤ runningMax acc xs`), whereas snapshot reset loses
   intermediate peaks (`resetPeak_blind_spot`).
2. **Strict vs. non-strict threshold gate:** `gateStrict τ x` (`τ < x`) and
   `gateNonstrict τ x` (`τ ≤ x`) coincide on `x ≠ τ` and separate at `x = τ`
   (`gate_eq_iff_ne`, `gate_boundary_witness`).
-/

namespace AccDrift

/-- Cumulative running maximum starting from `acc` over a real step list. -/
@[expose] public def runningMax (acc : ℝ) : List ℝ → ℝ
  | [] => acc
  | x :: xs => runningMax (max acc x) xs

/-- Snapshot / reset tracker retaining only the most recent sample (or `acc` if empty). -/
@[expose] public def resetPeak (acc : ℝ) : List ℝ → ℝ
  | [] => acc
  | [x] => x
  | _ :: x :: xs => resetPeak acc (x :: xs)

/-- Strict upper-threshold gate `τ < x`. -/
@[expose] public def gateStrict (τ x : ℝ) : Prop := τ < x

/-- Non-strict upper-threshold gate `τ ≤ x`. -/
@[expose] public def gateNonstrict (τ x : ℝ) : Prop := τ ≤ x

/-- `runningMax` never drops below its initial accumulator `acc`. -/
public theorem runningMax_ge_init (acc : ℝ) (xs : List ℝ) : acc ≤ runningMax acc xs := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left acc x) (ih (max acc x))

/-- `runningMax` upper-bounds every sample appearing in the trajectory. -/
public theorem runningMax_ge_mem {acc x : ℝ} {xs : List ℝ} (hx : x ∈ xs) :
    x ≤ runningMax acc xs := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact le_trans (le_max_right acc x) (runningMax_ge_init (max acc x) ys)
    · exact ih hys

/-- Folding `runningMax` over an appended suffix composes associatively. -/
public theorem runningMax_append (acc : ℝ) (xs ys : List ℝ) :
    runningMax acc (xs ++ ys) = runningMax (runningMax acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (max acc x)

/-- For any non-empty trajectory, `resetPeak` returns an element of the trajectory. -/
public theorem resetPeak_mem (acc : ℝ) {xs : List ℝ} (hne : xs ≠ []) :
    resetPeak acc xs ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x ys ih =>
    cases ys with
    | nil => simp [resetPeak]
    | cons z zs =>
      simp only [resetPeak]
      exact List.mem_cons_of_mem x (ih (List.cons_ne_nil z zs))

/-- A per-step reset/snapshot tracker never exceeds the true cumulative `runningMax`. -/
public theorem resetPeak_le_runningMax (acc : ℝ) (xs : List ℝ) :
    resetPeak acc xs ≤ runningMax acc xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x ys => exact runningMax_ge_mem (resetPeak_mem acc (List.cons_ne_nil x ys))

/-- Resetting peak trackers erases prior spikes once subsequent samples drop. -/
public theorem resetPeak_blind_spot :
    resetPeak 0 [1, 3, 1] < runningMax 0 [1, 3, 1] := by
  norm_num [resetPeak, runningMax, max_def]

/-- Exact values on `[1, 3, 1]`: the snapshot tracker ends at `1`, the running maximum
at `3`. -/
public theorem resetPeak_blind_spot_values :
    resetPeak 0 [1, 3, 1] = 1 ∧ runningMax 0 [1, 3, 1] = 3 := by
  norm_num [resetPeak, runningMax, max_def]

/-- Strict and non-strict threshold gates agree if and only if the sample differs from `τ`. -/
public theorem gate_eq_iff_ne (τ x : ℝ) :
    (gateStrict τ x ↔ gateNonstrict τ x) ↔ x ≠ τ := by
  unfold gateStrict gateNonstrict
  constructor
  · intro h hEq
    subst hEq
    exact absurd (h.mpr le_rfl) (lt_irrefl _)
  · intro hNe
    exact ⟨le_of_lt, fun hLe => lt_of_le_of_ne hLe hNe.symm⟩

/-- Tightening threshold `τ₁ → τ₂ ≤ τ₁` preserves acceptance under `gateStrict`. -/
public theorem gateStrict_antitone {τ₁ τ₂ x : ℝ} (hτ : τ₂ ≤ τ₁) (h : gateStrict τ₁ x) :
    gateStrict τ₂ x :=
  lt_of_le_of_lt hτ h

/-- Every threshold `τ` separates `gateNonstrict` (accepts `τ`) from `gateStrict` (rejects `τ`). -/
public theorem gate_boundary_witness (τ : ℝ) :
    gateNonstrict τ τ ∧ ¬ gateStrict τ τ :=
  ⟨le_rfl, lt_irrefl τ⟩

end AccDrift
