/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.MarkovianTorqueRouting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Inversion, Kernel Characterization, and One-Scalar Minimality for 7-Channel Freeze Routing

Extends `GreatWorkLean.MarkovianTorqueRouting` (`freezeRouting7`) by formalizing:
1. Exact coordinate-wise action of `applyMat freezeRouting7 x`, showing that precisely
   coordinates `i ∈ {0, 1, 5, 6}` are preserved while channel `3` is zeroed (`0`) and
   channels `2`, `4` receive `3/5` and `2/5` of `x 3`.
2. Concrete simplex counterexample showing coordinate `3` is not preserved.
3. Exact one-dimensional kernel characterization (`applyMat freezeRouting7 u = 0` iff `u` is a
   scalar multiple of `kVec = ![0, 0, -3/5, 1, -2/5, 0, 0]`) and collision fiber iff.
4. Explicit recovery operator `recover7 y s` using the single auxiliary scalar `s = x 3`,
   with both left-inverse (`recover7 (F x) (x 3) = x`) and range right-inverse properties.
5. Impossibility of zero-scalar decoding on the 7-simplex (`freeze7_no_zero_dec`), proving
   that one auxiliary scalar coordinate is minimal in coordinate count.
-/

namespace SimplexRouting7

/-- Basis generator of the 1-dimensional kernel of `freezeRouting7`. -/
@[expose] public noncomputable def kVec : Fin 7 → ℝ :=
  ![0, 0, -(3 / 5), 1, -(2 / 5), 0, 0]

/-- Explicit recovery map from a routed vector `y` and auxiliary scalar `s = x 3`. -/
@[expose] public noncomputable def recover7 (y : Fin 7 → ℝ) (s : ℝ) : Fin 7 → ℝ :=
  ![y 0, y 1, y 2 - (3 / 5) * s, s, y 4 - (2 / 5) * s, y 5, y 6]

/-- Exact coordinate representation of `applyMat freezeRouting7 x`. -/
public theorem freeze7_explicit (x : Fin 7 → ℝ) :
    applyMat freezeRouting7 x =
      ![x 0, x 1, x 2 + (3 / 5) * x 3, 0, x 4 + (2 / 5) * x 3, x 5, x 6] := by
  ext i
  (fin_cases i <;> simp [applyMat, freezeRouting7, Fin.sum_univ_seven]); ring

/-- Precisely coordinates `0, 1, 5, 6` are identically preserved by `freezeRouting7`. -/
public theorem freeze7_unchanged_coords (x : Fin 7 → ℝ) {i : Fin 7}
    (hi : i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6) :
    applyMat freezeRouting7 x i = x i := by
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [applyMat, freezeRouting7, Fin.sum_univ_seven]

/-- Coordinate `3` is not preserved on the simplex (`e_3 ↦ 0` at index `3`). -/
public theorem freeze7_three_not_preserved :
    let e3 : Fin 7 → ℝ := ![0, 0, 0, 1, 0, 0, 0]
    (∀ i, 0 ≤ e3 i) ∧ (∑ i : Fin 7, e3 i = 1) ∧ applyMat freezeRouting7 e3 3 ≠ e3 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_seven]
  · rw [freezeRouting7_zeros_frozen]
    norm_num

/-- `kVec` is non-zero. -/
public theorem kVec_ne_zero : kVec ≠ (fun _ => 0) := by
  intro h
  have h3 : kVec 3 = 0 := congrFun h 3
  simp [kVec] at h3

/-- Exact kernel characterization: `applyMat freezeRouting7 u = 0` iff `u = t • kVec`. -/
public theorem freeze7_ker_iff (u : Fin 7 → ℝ) :
    applyMat freezeRouting7 u = (fun _ => 0) ↔ ∃ t : ℝ, ∀ i : Fin 7, u i = t * kVec i := by
  constructor
  · intro h
    refine ⟨u 3, ?_⟩
    have h0 : applyMat freezeRouting7 u 0 = 0 := congrFun h 0
    have h1 : applyMat freezeRouting7 u 1 = 0 := congrFun h 1
    have h2 : applyMat freezeRouting7 u 2 = 0 := congrFun h 2
    have h4 : applyMat freezeRouting7 u 4 = 0 := congrFun h 4
    have h5 : applyMat freezeRouting7 u 5 = 0 := congrFun h 5
    have h6 : applyMat freezeRouting7 u 6 = 0 := congrFun h 6
    simp only [freeze7_explicit] at h0 h1 h2 h4 h5 h6
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h4 h5 h6
    intro i
    fin_cases i <;> simp [kVec] <;> linarith
  · rintro ⟨t, ht⟩
    rw [freeze7_explicit]
    ext i
    fin_cases i
    · simpa [kVec] using ht 0
    · simpa [kVec] using ht 1
    · have h2 := ht 2
      have h3 := ht 3
      simp [kVec] at h2 h3
      simp [h2, h3]
      ring
    · rfl
    · have h3 := ht 3
      have h4 := ht 4
      simp [kVec] at h3 h4
      simp [h3, h4]
      ring
    · simpa [kVec] using ht 5
    · simpa [kVec] using ht 6

/-- Exact collision fiber characterization: `F x = F x'` iff `x' - x` is a scalar
multiple of `kVec`. -/
public theorem freeze7_eq_iff (x x' : Fin 7 → ℝ) :
    applyMat freezeRouting7 x = applyMat freezeRouting7 x' ↔
      ∃ t : ℝ, ∀ i : Fin 7, x' i = x i + t * kVec i := by
  have hdiff : applyMat freezeRouting7 (fun i => x' i - x i) =
      (fun i => applyMat freezeRouting7 x' i - applyMat freezeRouting7 x i) := by
    ext i
    unfold applyMat
    simp only [mul_sub, Finset.sum_sub_distrib]
  constructor
  · intro heq
    have hker : applyMat freezeRouting7 (fun i => x' i - x i) = (fun _ => 0) := by
      rw [hdiff, heq]
      ext i
      ring
    obtain ⟨t, ht⟩ := (freeze7_ker_iff (fun i => x' i - x i)).mp hker
    refine ⟨t, fun i => ?_⟩
    linarith [ht i]
  · rintro ⟨t, ht⟩
    have hker : applyMat freezeRouting7 (fun i => x' i - x i) = (fun _ => 0) := by
      rw [freeze7_ker_iff]
      exact ⟨t, fun i => by linarith [ht i]⟩
    rw [hdiff] at hker
    ext i
    have hi := congrFun hker i
    linarith

/-- Exact left-inverse recovery over `Fin 7 → ℝ` using the single side scalar `x 3`. -/
public theorem freeze7_recover_left_inv (x : Fin 7 → ℝ) :
    recover7 (applyMat freezeRouting7 x) (x 3) = x := by
  rw [freeze7_explicit]
  ext i
  fin_cases i <;> simp [recover7]

/-- Exact range right-inverse: for any routed vector `y` with `y 3 = 0` and any scalar `s`,
re-applying `freezeRouting7` to `recover7 y s` returns `y`. -/
public theorem freeze7_recover_right_inv {y : Fin 7 → ℝ} (hy : y 3 = 0) (s : ℝ) :
    applyMat freezeRouting7 (recover7 y s) = y := by
  rw [freeze7_explicit]
  ext i
  fin_cases i <;> simp [recover7, hy]

/-- Zero auxiliary scalars cannot recover a simplex vector from its `freezeRouting7` image:
no total decoder `dec` agrees on the two colliding simplex witnesses. -/
public theorem freeze7_no_zero_dec :
    ¬ ∃ dec : (Fin 7 → ℝ) → (Fin 7 → ℝ),
      ∀ x : Fin 7 → ℝ, (∀ i, 0 ≤ x i) → (∑ i : Fin 7, x i = 1) →
        dec (applyMat freezeRouting7 x) = x := by
  rintro ⟨dec, hdec⟩
  have hcol := freezeRouting7_simplex_collision
  dsimp only at hcol
  rcases hcol with ⟨he3_nn, he3_sum, hp_nn, hp_sum, _, heq⟩
  have h1 := hdec ![0, 0, 0, 1, 0, 0, 0] he3_nn he3_sum
  have h2 := hdec ![0, 0, 3 / 5, 0, 2 / 5, 0, 0] hp_nn hp_sum
  rw [heq] at h1
  have h3 : (1 : ℝ) = 0 := by
    have := congrFun (h1.symm.trans h2) 3
    norm_num at this
  norm_num at h3

end SimplexRouting7
