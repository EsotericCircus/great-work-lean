/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.SimplexRoutingRecovery
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Side-Scalar Quantization Error Bounds and Finite-Codebook Bit Lower Bounds

Extends `GreatWorkLean.SimplexRoutingRecovery` (`recover7`, `kVec`) with exact rational and real
perturbation bounds for a quantized side scalar `s'`:
1. **Exact kernel error identity (`quantErr_eq`):** For every `x : Fin 7 → ℝ` and `s' : ℝ`,
   `recover7 (applyMat freezeRouting7 x) s' i - x i = (s' - x 3) * kVec i`.
2. **Exact kernel vector norms:** `‖kVec‖∞ ≤ 1`, `‖kVec‖₁ = 2`, `‖kVec‖₂² = 38 / 25`.
3. **Worst-case recovery error bounds (`quantErr_linf_le`, `quantErr_l1_le`,
   `quantErr_l2_sq_eq`):** If `|s' - x 3| ≤ h`, then `L∞` error `≤ h`, `L₁` error `≤ 2 * h`, and
   `L₂²` error equals `(38 / 25) * (s' - x 3)^2`.
4. **Simplex sharpness & zero-scalar contrast (`quantErr_midpoint_sharp`,
   `quantErr_zero_scalar_worst`, `bit_budget_l1_bound`):** On `h = (1 / 2) ^ b` grids with midpoint
   `x 3 = h / 2`, `L∞ = h / 2`, `L₁ = h`, and `L₂² = (19 / 50) * h^2` are attained exactly,
   whereas zero side information incurs `L₁ = 2` on `e₃`.
5. **Finite-bit codebook pigeonhole obstruction (`finite_bitcode_lower_bound`):** Any alphabet
   `α` with `2 ^ b < Fintype.card α` admits no injective `b`-bit binary encoding.
-/

namespace QuantRoute

open SimplexRouting7

/-- Exact recovery residual lies along the kernel generator `kVec`. -/
public theorem quantErr_eq (x : Fin 7 → ℝ) (s' : ℝ) (i : Fin 7) :
    recover7 (applyMat freezeRouting7 x) s' i - x i = (s' - x 3) * kVec i := by
  rw [freeze7_explicit]
  fin_cases i <;> simp [recover7, kVec] <;> ring

/-- Every coordinate of `kVec` has absolute value at most `1`. -/
public theorem kVec_linf_le_one (i : Fin 7) : |kVec i| ≤ 1 := by
  fin_cases i <;> simp [kVec] <;> norm_num

/-- The `L₁` norm of `kVec` is exactly `2`. -/
public theorem kVec_l1_eq_two : (∑ i : Fin 7, |kVec i|) = 2 := by
  simp [Fin.sum_univ_seven, kVec]
  norm_num

/-- The squared `L₂` norm of `kVec` is `38 / 25`. -/
public theorem kVec_l2_sq_eq : (∑ i : Fin 7, kVec i ^ 2) = 38 / 25 := by
  simp [Fin.sum_univ_seven, kVec]
  norm_num

/-- Pointwise `L∞` quantization error bound: `|s' - x 3| ≤ h` implies coordinatewise error `≤ h`. -/
public theorem quantErr_linf_le (x : Fin 7 → ℝ) {s' h : ℝ} (hs : |s' - x 3| ≤ h) (i : Fin 7) :
    |recover7 (applyMat freezeRouting7 x) s' i - x i| ≤ h := by
  rw [quantErr_eq, abs_mul]
  have hk : |kVec i| ≤ 1 := kVec_linf_le_one i
  calc
    |s' - x 3| * |kVec i| ≤ h * 1 := mul_le_mul hs hk (abs_nonneg _) (le_trans (abs_nonneg _) hs)
    _ = h := mul_one h

/-- `L₁` quantization error bound: `|s' - x 3| ≤ h` implies total `L₁` error `≤ 2 * h`. -/
public theorem quantErr_l1_le (x : Fin 7 → ℝ) {s' h : ℝ} (hs : |s' - x 3| ≤ h) :
    ∑ i : Fin 7, |recover7 (applyMat freezeRouting7 x) s' i - x i| ≤ 2 * h := by
  simp_rw [quantErr_eq, abs_mul, ← Finset.mul_sum, kVec_l1_eq_two]
  linarith

/-- Exact `L₂²` quantization error formula: `(38 / 25) * (s' - x 3)^2`. -/
public theorem quantErr_l2_sq_eq (x : Fin 7 → ℝ) (s' : ℝ) :
    ∑ i : Fin 7, (recover7 (applyMat freezeRouting7 x) s' i - x i) ^ 2 =
      (38 / 25) * (s' - x 3) ^ 2 := by
  have hterm : ∀ i : Fin 7,
      (recover7 (applyMat freezeRouting7 x) s' i - x i) ^ 2 =
        (s' - x 3) ^ 2 * kVec i ^ 2 := by
    intro i
    rw [quantErr_eq, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, kVec_l2_sq_eq]
  ring

/-- Sharpness attainment at a grid midpoint on the 7-simplex (`0 ≤ h ≤ 2`). -/
public theorem quantErr_midpoint_sharp {h : ℝ} (hh₀ : 0 ≤ h) (hh₂ : h ≤ 2) :
    let x : Fin 7 → ℝ := ![1 - h / 2, 0, 0, h / 2, 0, 0, 0]
    let s' : ℝ := x 3 + h / 2
    (∀ i, 0 ≤ x i) ∧ (∑ i : Fin 7, x i = 1) ∧
      |recover7 (applyMat freezeRouting7 x) s' 3 - x 3| = h / 2 ∧
      (∑ i : Fin 7, |recover7 (applyMat freezeRouting7 x) s' i - x i|) = h ∧
      (∑ i : Fin 7, (recover7 (applyMat freezeRouting7 x) s' i - x i) ^ 2) =
        (19 / 50) * h ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp <;> linarith
  · simp [Fin.sum_univ_seven]
  · have hk3 : kVec 3 = 1 := by simp [kVec]
    rw [quantErr_eq, add_sub_cancel_left, hk3, mul_one, abs_of_nonneg (by linarith)]
  · simp_rw [quantErr_eq, abs_mul, ← Finset.mul_sum, kVec_l1_eq_two, add_sub_cancel_left]
    rw [abs_of_nonneg (by linarith)]
    ring
  · rw [quantErr_l2_sq_eq]
    simp
    ring

/-- Zero-scalar fallback (`s' = 0`) on `e_3` incurs `L∞ = 1` and `L₁ = 2`. -/
public theorem quantErr_zero_scalar_worst :
    let e3 : Fin 7 → ℝ := ![0, 0, 0, 1, 0, 0, 0]
    |recover7 (applyMat freezeRouting7 e3) 0 3 - e3 3| = 1 ∧
      (∑ i : Fin 7, |recover7 (applyMat freezeRouting7 e3) 0 i - e3 i|) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [quantErr_eq]; simp [kVec]
  · simp_rw [quantErr_eq, abs_mul, ← Finset.mul_sum, kVec_l1_eq_two]
    norm_num

/-- Dyadic `b`-bit round-to-nearest budget bound (`|s' - x 3| ≤ (1 / 2) ^ (b + 1)` gives
`L₁` recovery error `≤ (1 / 2) ^ b`). -/
public theorem bit_budget_l1_bound (x : Fin 7 → ℝ) (s' : ℝ) (b : ℕ)
    (hs : |s' - x 3| ≤ (1 / 2 : ℝ) ^ (b + 1)) :
    ∑ i : Fin 7, |recover7 (applyMat freezeRouting7 x) s' i - x i| ≤ (1 / 2 : ℝ) ^ b := by
  have hle := quantErr_l1_le x hs
  have hpow : (2 : ℝ) * (1 / 2 : ℝ) ^ (b + 1) = (1 / 2 : ℝ) ^ b := by
    rw [pow_succ']
    ring
  linarith

/-- Finite-codebook bit lower bound: if `2 ^ b < Fintype.card α`, no injective `b`-bit
binary encoding of `α` exists. -/
public theorem finite_bitcode_lower_bound {α : Type*} [Fintype α] (b : ℕ)
    (hcard : 2 ^ b < Fintype.card α) (enc : α → (Fin b → Bool)) :
    ¬ Function.Injective enc := by
  intro hinj
  have hle : Fintype.card α ≤ Fintype.card (Fin b → Bool) :=
    Fintype.card_le_of_injective enc hinj
  simp [Fintype.card_bool, Fintype.card_fin] at hle
  omega

end QuantRoute
