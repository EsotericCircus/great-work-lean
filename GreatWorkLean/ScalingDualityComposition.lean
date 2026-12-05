/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling Duality, Power-Law Crossover, and Multi-Boundary Composition

Formalizes the mathematical structure and composition traps of multiplicative vs. additive
coupling inequalities:
1. Linear-capacity coupling `δ * (I * A * J) ≤ C` maps under `Real.log` to unit-slope sum
   with additive offset `Real.log δ` (not slope `δ`).
2. Scaled-log coupling `δ * Real.log P ≤ Real.log C` corresponds exactly to power-law coupling
   `P ^ δ ≤ C`, crossing `δ * P` at `Real.log P = Real.log δ / (δ - 1)` for `0 < δ < 1`.
3. Mean-field aggregate coupling hides `C_0 = 0` rogue subsystems and fails under
   complementary specialization unless an inter-node coupling margin covers `-(1/4) ΔI ΔA`.
-/

/-- Linear-capacity coupling is equivalent to unit-slope log-sum with additive offset `log δ`. -/
public theorem linear_coupling_iff_log_offset {δ C I A J : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hI : 0 < I) (hA : 0 < A) (hJ : 0 < J) :
    δ * (I * A * J) ≤ C ↔
      Real.log δ + Real.log I + Real.log A + Real.log J ≤ Real.log C := by
  have hprod : 0 < δ * (I * A * J) := by positivity
  rw [← Real.log_le_log_iff hprod hC]
  rw [Real.log_mul (ne_of_gt hδ) (by positivity)]
  rw [Real.log_mul (by positivity) (ne_of_gt hJ)]
  rw [Real.log_mul (ne_of_gt hI) (ne_of_gt hA)]
  ring_nf

/-- Multiplicative `δ` in the log domain corresponds to a power law `P ^ δ ≤ C` in capacity. -/
public theorem scaled_log_iff_rpow_coupling {δ C P : ℝ} (hC : 0 < C) (hP : 0 < P) :
    δ * Real.log P ≤ Real.log C ↔ P ^ δ ≤ C := by
  rw [← Real.log_rpow hP, Real.log_le_log_iff (Real.rpow_pos_of_pos hP δ) hC]

/-- Exact crossover between power-law `P ^ δ` and linear `δ * P` for `0 < δ < 1`. -/
public theorem rpow_lt_linear_iff_log_gt {δ P : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hP : 0 < P) :
    P ^ δ < δ * P ↔ Real.log δ / (δ - 1) < Real.log P := by
  have hpos : 0 < 1 - δ := by linarith
  have hlin : 0 < δ * P := by positivity
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hP δ) hlin]
  rw [Real.log_rpow hP, Real.log_mul (ne_of_gt hδ0) (ne_of_gt hP)]
  have hrewrite : Real.log δ / (δ - 1) = (-Real.log δ) / (1 - δ) := by
    have hne : 1 - δ ≠ 0 := ne_of_gt hpos
    have hne2 : δ - 1 ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  rw [hrewrite, div_lt_iff₀ hpos]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Mean aggregate satisfaction can mask an uncoupled (`C 0 = 0`) subsystem. -/
public theorem aggregate_hides_zero_coupling_subsystem :
    ∃ (C I A : Fin 2 → ℚ) (δ : ℚ),
      0 < δ ∧ (∀ k, 0 < I k ∧ 0 < A k) ∧
      δ * ((I 0 + I 1) / 2) * ((A 0 + A 1) / 2) ≤ (C 0 + C 1) / 2 ∧
      C 0 = 0 ∧ C 0 < δ * I 0 * A 0 := by
  refine ⟨![0, 2], ![1, 1], ![1, 1], 1 / 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Exact 2-node covariance identity separating product-of-means from mean-of-products. -/
public theorem mean_prod_covariance_identity (I0 I1 A0 A1 : ℚ) :
    ((I0 + I1) / 2) * ((A0 + A1) / 2) =
      (I0 * A0 + I1 * A1) / 2 - (I0 - I1) * (A0 - A1) / 4 := by
  ring

/-- Complementary specialists (`I = (4, 1)`, `A = (1, 4)`) satisfy local coupling individually
yet fail aggregate coupling by `9 / 4` without an inter-node coupling margin. -/
public theorem complementary_specialists_require_inter_node_budget :
    ∃ (C I A : Fin 2 → ℚ) (δ : ℚ),
      0 < δ ∧ (∀ k, 0 < I k ∧ 0 < A k ∧ δ * I k * A k ≤ C k) ∧
      (C 0 + C 1) / 2 < δ * ((I 0 + I 1) / 2) * ((A 0 + A 1) / 2) ∧
      δ * ((I 0 + I 1) / 2) * ((A 0 + A 1) / 2) - (C 0 + C 1) / 2 = 9 / 4 := by
  refine ⟨![4, 4], ![4, 1], ![1, 4], 1, by norm_num, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · norm_num
  · norm_num
