/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valuation Projection Bounds, Orthogonal Blind Spots, and Parameterized Flux Separation

Formalizes the finite-dimensional linear algebra and weighted flux accounting for scalar valuation
projections over `Fin n → ℝ`:
1. **Zero displacement collapses projection (`projVal_zero_disp`).**
2. **Cauchy–Schwarz response envelope (`projVal_cauchy_schwarz`):**
   `(projVal g d)^2 ≤ normSq g * normSq d`.
3. **Orthogonal projection blind spot (`projVal_orthogonal_blind`):** Exhibiting concrete nonzero
   vectors `g, d : Fin 2 → ℝ` with `projVal g d = 0`, showing that zero scalar valuation
   projection does not imply vanishing internal state displacement.
4. **Parameterized flux (`fluxCost w₁ w₂ errSq surp = w₁ * errSq + w₂ * surp`):**
   Non-negativity (`fluxCost_nonneg`), persistent surprisal at zero prediction error
   (`fluxCost_zero_prediction`), componentwise monotonicity (`fluxCost_monotone`), and explicit
   dependence on scale weights (`fluxCost_scale_distinct`).
-/

namespace ValProj

/-- Squared Euclidean norm `∑ i, v i ^ 2` on `Fin n → ℝ`. -/
@[expose] public def normSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i ^ 2

/-- Scalar valuation projection `∑ i, g i * d i` of displacement `d` against gradient `g`. -/
@[expose] public def projVal {n : ℕ} (g d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, g i * d i

/-- Parameterized two-term flux combining weighted squared prediction error and surprisal. -/
@[expose] public def fluxCost (w₁ w₂ errSq surp : ℝ) : ℝ :=
  w₁ * errSq + w₂ * surp

/-- Zero state displacement yields zero valuation projection. -/
public theorem projVal_zero_disp {n : ℕ} (g : Fin n → ℝ) :
    projVal g (fun _ => 0) = 0 := by
  simp [projVal]

/-- Cauchy–Schwarz projection ceiling: `(projVal g d)^2 ≤ normSq g * normSq d`. -/
public theorem projVal_cauchy_schwarz {n : ℕ} (g d : Fin n → ℝ) :
    projVal g d ^ 2 ≤ normSq g * normSq d := by
  by_cases hg : normSq g = 0
  · have hgi : ∀ i : Fin n, g i = 0 := by
      intro i
      have hsq : g i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j))).mp hg i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hp0 : projVal g d = 0 := Finset.sum_eq_zero fun i _ => by simp [hgi i]
    rw [hp0, hg, zero_mul]
    norm_num
  · have hgPos : 0 < normSq g :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (g i)) (Ne.symm hg)
    have hsum : 0 ≤ ∑ i : Fin n, (normSq g * d i - projVal g d * g i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin n, (normSq g * d i - projVal g d * g i) ^ 2 =
        normSq g * (normSq g * normSq d - projVal g d ^ 2) := by
      have hpt : ∀ i : Fin n, (normSq g * d i - projVal g d * g i) ^ 2 =
          normSq g ^ 2 * d i ^ 2 - 2 * normSq g * projVal g d * (g i * d i) +
            projVal g d ^ 2 * g i ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => hpt i]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change normSq g ^ 2 * normSq d - 2 * normSq g * projVal g d * projVal g d +
          projVal g d ^ 2 * normSq g =
        normSq g * (normSq g * normSq d - projVal g d ^ 2)
      ring
    rw [hexp] at hsum
    have hdiff : 0 ≤ normSq g * normSq d - projVal g d ^ 2 := by
      by_contra hneg
      push Not at hneg
      have hmul : normSq g * (normSq g * normSq d - projVal g d ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hgPos hneg
      linarith
    linarith

/-- Orthogonal projection blind spot: nonzero gradient `![1, 0]` and nonzero displacement
`![0, 1]` produce zero scalar projection (`projVal g d = 0`). -/
public theorem projVal_orthogonal_blind :
    let g : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := ![0, 1]
    0 < normSq g ∧ 0 < normSq d ∧ projVal g d = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [normSq, Fin.sum_univ_two]
  · simp [normSq, Fin.sum_univ_two]
  · simp [projVal, Fin.sum_univ_two]

/-- Non-negative weights and non-negative residual/surprisal yield non-negative flux. -/
public theorem fluxCost_nonneg {w₁ w₂ errSq surp : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (he : 0 ≤ errSq) (hs : 0 ≤ surp) :
    0 ≤ fluxCost w₁ w₂ errSq surp := by
  unfold fluxCost
  exact add_nonneg (mul_nonneg hw₁ he) (mul_nonneg hw₂ hs)

/-- Zero prediction error leaves weighted surprisal contribution `w₂ * surp`. -/
public theorem fluxCost_zero_prediction (w₁ w₂ surp : ℝ) :
    fluxCost w₁ w₂ 0 surp = w₂ * surp := by
  unfold fluxCost
  ring

/-- `fluxCost` is monotone in both prediction error and surprisal under non-negative weights. -/
public theorem fluxCost_monotone {w₁ w₂ e₁ e₂ s₁ s₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (he : e₁ ≤ e₂) (hs : s₁ ≤ s₂) :
    fluxCost w₁ w₂ e₁ s₁ ≤ fluxCost w₁ w₂ e₂ s₂ := by
  unfold fluxCost
  have h1 : w₁ * e₁ ≤ w₁ * e₂ := mul_le_mul_of_nonneg_left he hw₁
  have h2 : w₂ * s₁ ≤ w₂ * s₂ := mul_le_mul_of_nonneg_left hs hw₂
  linarith

/-- Weighted flux matches unit-summed components `(1, 1)` on `(1, 1)` iff `w₁ + w₂ = 2`. -/
public theorem fluxCost_scale_distinct (w₁ w₂ : ℝ) :
    fluxCost w₁ w₂ 1 1 = fluxCost 1 1 1 1 ↔ w₁ + w₂ = 2 := by
  unfold fluxCost
  simp only [mul_one]
  constructor <;> intro h <;> linarith

end ValProj
