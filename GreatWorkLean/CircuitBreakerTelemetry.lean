/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Circuit-Breaker Telemetry, Telescoping Step Drops, and Overpruning Blind Spots

Formalizes finite scalar trajectory telemetry and compression-vs-amnesia witnesses:
1. One-step trajectory drops `stepDrop H t = H t.castSucc - H t.succ` telescope exactly over
   `Fin T`: `∑ t : Fin T, stepDrop H t = H 0 - H (Fin.last T)`, which is strictly positive if
   and only if `H (Fin.last T) < H 0`.
2. Consecutive sign-flip count `signFlipCount dC` vanishes for any non-negative sequence
   `dC ≥ 0`. `oscillating_stall_witness` pairs a flat trace `H = ![1, 1, 1]` with an independent
   alternating controller-step sequence `dC = ![1, -1, 1]`, while
   `coupled_oscillating_trajectory_witness` ties increments `dX` directly to an oscillating scalar
   trajectory `x = ![1, 0, 1, 0, 1]` (`0` net drop, `3` self-increment sign flips).
3. Under symmetric binary impurity `2 * p * (1 - p)` (`binaryImpurity_symm`) and squared error
   `(p - b) ^ 2`, collapsing `p0 = 1 / 2` to `p_wrong = 1` vs `p_right = 0` at target `b = 0`
   produces identical impurity drop `1 / 2` while raising squared error from `1 / 4` to `1`
   (`overpruning_amnesia_blind_spot`); reopening `p_wrong = 1` to `p_open = 1 / 2` raises impurity
   while lowering error.

The blind-spot results in items 2 and 3 are small worked examples with fixed numbers (short
traces and one probability). They show that each failure can happen, not how often it happens
in real systems.
-/

/-- One-step trajectory drop `H(t) - H(t + 1)` along a finite scalar sequence
`H : Fin (T + 1) → ℝ`. -/
public def stepDrop {T : ℕ} (H : Fin (T + 1) → ℝ) (t : Fin T) : ℝ :=
  H t.castSucc - H t.succ

/-- Exact telescoping sum of one-step drops: `∑ t, (H(t) - H(t + 1)) = H 0 - H (Fin.last T)`. -/
public theorem sum_stepDrop_eq {T : ℕ} (H : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, stepDrop H t = H 0 - H (Fin.last T) := by
  induction T with
  | zero =>
    have hlast : (Fin.last 0 : Fin 1) = 0 := by ext; simp
    simp [hlast]
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    have hprefix :
        (∑ t : Fin T, stepDrop H t.castSucc) =
          ∑ t : Fin T, stepDrop (fun i : Fin (T + 1) => H i.castSucc) t := by
      refine Finset.sum_congr rfl ?_
      intro t _
      unfold stepDrop
      have hsucc : t.castSucc.succ = t.succ.castSucc := by ext; simp
      rw [hsucc]
    rw [hprefix, ih (fun i : Fin (T + 1) => H i.castSucc)]
    have h0 : ((0 : Fin (T + 1)).castSucc : Fin (T + 1 + 1)) = 0 := by ext; simp
    have hlast : (Fin.last T).succ = Fin.last (T + 1) := by ext; simp
    unfold stepDrop
    rw [h0, hlast]
    ring

/-- Total drop `∑ t, stepDrop H t` is strictly positive if and only if the final value is
strictly below the initial value (`H (Fin.last T) < H 0`). -/
public theorem sum_stepDrop_pos_iff {T : ℕ} (H : Fin (T + 1) → ℝ) :
    0 < ∑ t : Fin T, stepDrop H t ↔ H (Fin.last T) < H 0 := by
  rw [sum_stepDrop_eq]
  constructor <;> intro h <;> linarith

/-- Number of consecutive sign flips `dC(t) * dC(t + 1) < 0` in a finite step sequence
`dC : Fin (T + 1) → ℚ`. -/
public def signFlipCount {T : ℕ} (dC : Fin (T + 1) → ℚ) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => dC t.castSucc * dC t.succ < 0)).card

/-- Any non-negative step sequence has zero sign flips. -/
public theorem signFlipCount_eq_zero_of_nonneg {T : ℕ} {dC : Fin (T + 1) → ℚ}
    (h : ∀ i, 0 ≤ dC i) :
    signFlipCount dC = 0 := by
  unfold signFlipCount
  by_contra hne
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [Finset.mem_filter] at ht
  have hprod : 0 ≤ dC t.castSucc * dC t.succ := mul_nonneg (h t.castSucc) (h t.succ)
  linarith [ht.2]

/-- Decoupled stall/oscillation witness: constant trajectory `H = ![1, 1, 1]` has zero net step
drop while an independent alternating controller-step sequence `dC = ![1, -1, 1]` exhibits two
consecutive sign flips. -/
public theorem oscillating_stall_witness :
    let H : Fin 3 → ℝ := ![1, 1, 1]
    let dC : Fin 3 → ℚ := ![1, -1, 1]
    ∑ t : Fin 2, stepDrop H t = 0 ∧ signFlipCount dC = 2 := by
  intro H dC
  constructor
  · rw [sum_stepDrop_eq]
    have hlast : (Fin.last 2 : Fin 3) = 2 := by ext; simp
    rw [hlast]
    norm_num [H]
  · have hfilt :
        Finset.univ.filter (fun t : Fin 2 => dC t.castSucc * dC t.succ < 0) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases t <;> norm_num [dC]
    simp [signFlipCount, hfilt]

/-- Self-coupled oscillating trajectory witness: for `x = ![1, 0, 1, 0, 1]`, the scalar trace
`H i = (x i : ℝ)` has zero net telescoping drop (`H 0 = H 4 = 1`), while its own step increments
`dX t = x (t + 1) - x t` (`![-1, 1, -1, 1]`) exhibit `3` consecutive sign flips. -/
public theorem coupled_oscillating_trajectory_witness :
    let x : Fin 5 → ℚ := ![1, 0, 1, 0, 1]
    let H : Fin 5 → ℝ := fun i => (x i : ℝ)
    let dX : Fin 4 → ℚ := fun t => x t.succ - x t.castSucc
    ∑ t : Fin 4, stepDrop H t = 0 ∧ signFlipCount dX = 3 := by
  intro x H dX
  constructor
  · rw [sum_stepDrop_eq]
    have hlast : (Fin.last 4 : Fin 5) = 4 := by ext; simp
    rw [hlast]
    simp [H, x]
  · have hfilt :
        Finset.univ.filter (fun t : Fin 3 => dX t.castSucc * dX t.succ < 0) =
          Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases t <;> simp [dX, x]
    simp [signFlipCount, hfilt]

/-- Binary Gini-type impurity `2 * p * (1 - p)` for probability `p : ℚ`. -/
public def binaryImpurity (p : ℚ) : ℚ :=
  2 * p * (1 - p)

/-- Binary impurity `2 * p * (1 - p)` is symmetric under `p ↦ 1 - p`. -/
public theorem binaryImpurity_symm (p : ℚ) :
    binaryImpurity (1 - p) = binaryImpurity p := by
  unfold binaryImpurity
  ring

/-- Squared error `(p - b) ^ 2` relative to target `b : ℚ`. -/
public def sqError (p b : ℚ) : ℚ :=
  (p - b) ^ 2

/-- Overpruning amnesia blind spot: pruning from `p0 = 1 / 2` to either `p_wrong = 1` or
`p_right = 0` yields identical impurity drop `1 / 2`, while at target `b = 0` the wrong
collapse raises squared error to `1` (`sqError p0 b < sqError p_wrong b`) and the right collapse
reduces squared error to `0`. -/
public theorem overpruning_amnesia_blind_spot :
    let p0 : ℚ := 1 / 2
    let p_wrong : ℚ := 1
    let p_right : ℚ := 0
    let b : ℚ := 0
    binaryImpurity p0 - binaryImpurity p_wrong = 1 / 2 ∧
      binaryImpurity p0 - binaryImpurity p_right = 1 / 2 ∧
      sqError p_wrong b = 1 ∧
      sqError p0 b < sqError p_wrong b ∧
      sqError p_right b = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [binaryImpurity, sqError]

/-- Reopening a wrongly pruned state (`p_wrong = 1` → `p_open = 1 / 2`) raises binary impurity
while lowering squared error at `b = 0`. -/
public theorem reopening_raises_impurity_lowers_error :
    let p_wrong : ℚ := 1
    let p_open : ℚ := 1 / 2
    let b : ℚ := 0
    binaryImpurity p_wrong < binaryImpurity p_open ∧
      sqError p_open b < sqError p_wrong b := by
  refine ⟨?_, ?_⟩ <;> norm_num [binaryImpurity, sqError]
