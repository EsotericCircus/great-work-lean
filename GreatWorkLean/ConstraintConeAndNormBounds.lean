/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constraint Cones, Norm Blind Spots, Threshold Gates, and Zero-Denominator Traps

Establishes foundational algebraic bounds and counterexamples preventing misinterpretation of
capacity cones, vector norms, hinge gates, and structural ratios:
1. **Linear capacity cones (`δ * (I + A) ≤ C`):** Closed under non-negative scaling (`0 ≤ k`)
   and convex combinations (`0 ≤ t ≤ 1`).
2. **Sum-vs-L2 inequality & norm blind spot:** Over `Fin n → ℚ`, `(∑ i, x i)^2 ≤ n * ∑ i, (x i)^2`
   and `(x k)^2 ≤ ∑ i, (x i)^2`; however, fixing `∑ i, (x i)^2 = 4` on `Fin 4` admits both
   `(1, 1, 1, 1)` and `(2, 0, 0, 0)` (total norm cannot prevent 3-channel collapse).
3. **Threshold hinge gate (`max 0 (x - θ)`):** Monotone and `1`-Lipschitz for all `θ`, idempotent
   at `θ = 0`, and **strictly non-idempotent** for every `θ > 0` whenever `θ < x`.
4. **Denominator collapse & harmonic-mean traps:** Over totalized `ℚ` division (`x / 0 = 0`), a
   single zero factor in a product denominator silently collapses the quotient to `0`; and for
   all `0 < x, y`, `(x + y)⁻¹ ≠ x⁻¹ + y⁻¹`.
-/

namespace ConstraintConeAndNormBounds

open scoped BigOperators

/-- Linear capacity cone predicate: coherence/capacity `C` covers `δ * (I + A)`. -/
public def InCapacityCone (δ I A C : ℚ) : Prop :=
  δ * (I + A) ≤ C

/-- Scaling invariance: any non-negative scalar multiple `k ≥ 0` preserves cone membership. -/
public theorem inCapacityCone_scale {δ I A C k : ℚ} (hk : 0 ≤ k)
    (h : InCapacityCone δ I A C) :
    InCapacityCone δ (k * I) (k * A) (k * C) := by
  unfold InCapacityCone at h ⊢
  have h1 : δ * (k * I + k * A) = k * (δ * (I + A)) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left h hk

/-- Convexity: any convex blend `t * p₁ + (1 - t) * p₂` (`0 ≤ t ≤ 1`) stays in the cone. -/
public theorem inCapacityCone_convex {δ I₁ A₁ C₁ I₂ A₂ C₂ t : ℚ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ : InCapacityCone δ I₁ A₁ C₁) (h₂ : InCapacityCone δ I₂ A₂ C₂) :
    InCapacityCone δ (t * I₁ + (1 - t) * I₂) (t * A₁ + (1 - t) * A₂)
      (t * C₁ + (1 - t) * C₂) := by
  unfold InCapacityCone at h₁ h₂ ⊢
  have h1m : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have m₁ : t * (δ * (I₁ + A₁)) ≤ t * C₁ := mul_le_mul_of_nonneg_left h₁ ht0
  have m₂ : (1 - t) * (δ * (I₂ + A₂)) ≤ (1 - t) * C₂ := mul_le_mul_of_nonneg_left h₂ h1m
  have hcomb :
      δ * (t * I₁ + (1 - t) * I₂ + (t * A₁ + (1 - t) * A₂)) =
      t * (δ * (I₁ + A₁)) + (1 - t) * (δ * (I₂ + A₂)) := by ring
  linarith

/-- Any single coordinate square is bounded above by the total squared L2 norm. -/
public theorem coord_sq_le_sum_sq {n : ℕ} (x : Fin n → ℚ) (k : Fin n) :
    (x k) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 :=
  Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg (x i)) (Finset.mem_univ k)

/-- Discrete Cauchy–Schwarz sum bound: `(∑ i : Fin n, x i)^2 ≤ n * ∑ i : Fin n, (x i)^2`. -/
public theorem sum_sq_le_card_mul_sum_sq {n : ℕ} (x : Fin n → ℚ) :
    (∑ i : Fin n, x i) ^ 2 ≤ (n : ℚ) * ∑ i : Fin n, (x i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (x i - x j)
  have hexp :
      ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
      2 * ((n : ℚ) * ∑ i : Fin n, (x i) ^ 2 - (∑ i : Fin n, x i) ^ 2) := by
    have step1 : ∀ i : Fin n,
        ∑ j : Fin n, (x i - x j) ^ 2 =
        (n : ℚ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin n, x j) + ∑ j : Fin n, (x j) ^ 2 := by
      intro i
      have hid : ∀ j : Fin n, (x i - x j) ^ 2 = (x i) ^ 2 - 2 * x i * x j + (x j) ^ 2 := by
        intro j; ring
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have step2 : ∑ i : Fin n, 2 * x i * (∑ j : Fin n, x j) = 2 * (∑ i : Fin n, x i) ^ 2 := by
      rw [← Finset.sum_mul]
      have hmul : ∑ i : Fin n, 2 * x i = 2 * ∑ i : Fin n, x i := by rw [← Finset.mul_sum]
      rw [hmul]
      ring
    have step3 : ∑ i : Fin n, (n : ℚ) * (x i) ^ 2 = (n : ℚ) * ∑ i : Fin n, (x i) ^ 2 := by
      rw [← Finset.mul_sum]
    simp_rw [step1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, step2, step3]
    ring
  linarith

/-- Norm blind-spot witness: `(1, 1, 1, 1)` and `(2, 0, 0, 0)` share identical `L2² = 4`, yet
    three channels collapse to zero in `(2, 0, 0, 0)`. -/
public theorem l2_norm_blind_spot_witness :
    let u : Fin 4 → ℚ := ![1, 1, 1, 1]
    let v : Fin 4 → ℚ := ![2, 0, 0, 0]
    (∑ i : Fin 4, (u i) ^ 2 = ∑ i : Fin 4, (v i) ^ 2) ∧
      (v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  norm_num [Fin.sum_univ_four]

/-- Threshold hinge gate `max 0 (x - θ)`. -/
public def thresholdGate (θ x : ℚ) : ℚ :=
  max 0 (x - θ)

/-- `thresholdGate θ` is monotone in `x`. -/
public theorem thresholdGate_monotone {θ x y : ℚ} (hxy : x ≤ y) :
    thresholdGate θ x ≤ thresholdGate θ y :=
  max_le_max (le_refl 0) (sub_le_sub_right hxy θ)

/-- `thresholdGate θ` is `1`-Lipschitz for every threshold `θ`. -/
public theorem thresholdGate_one_lipschitz (θ x y : ℚ) :
    |thresholdGate θ x - thresholdGate θ y| ≤ |x - y| := by
  unfold thresholdGate
  rw [abs_le]
  have h1 : x - y ≤ |x - y| := le_abs_self (x - y)
  have h2 : y - x ≤ |x - y| := by rw [← abs_neg, neg_sub]; exact le_abs_self (y - x)
  constructor <;> simp only [max_def] <;> split_ifs <;> linarith

/-- At `θ = 0`, `thresholdGate 0` is idempotent. -/
public theorem thresholdGate_zero_idempotent (x : ℚ) :
    thresholdGate 0 (thresholdGate 0 x) = thresholdGate 0 x := by
  unfold thresholdGate
  simp only [sub_zero, max_def]
  split_ifs <;> linarith

/-- For every strictly positive threshold `θ > 0`, `thresholdGate θ` fails idempotence on every
    input `x > θ` (repeated application keeps eroding signal). -/
public theorem thresholdGate_not_idempotent {θ x : ℚ} (hθ : 0 < θ) (hx : θ < x) :
    thresholdGate θ (thresholdGate θ x) ≠ thresholdGate θ x := by
  unfold thresholdGate
  have h1 : max 0 (x - θ) = x - θ := max_eq_right (by linarith)
  rw [h1]
  have hlt : max 0 (x - θ - θ) < x - θ := by
    rw [max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  exact ne_of_lt hlt

/-- Zero-denominator trap under totalized `ℚ` division (`x / 0 = 0`): a zero channel factor in
    a product denominator silently evaluates any numerator to `0`. -/
public theorem division_zero_collapse_trap (num a b : ℚ) (hb : b = 0) :
    num / (a * b) = 0 := by
  rw [hb, mul_zero, div_zero]

/-- Harmonic-mean / additive-inverse trap: for all `0 < x, y`, `(x + y)⁻¹ ≠ x⁻¹ + y⁻¹`. -/
public theorem harmonic_sum_ne_sum_inv {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    (x + y)⁻¹ ≠ x⁻¹ + y⁻¹ := by
  intro heq
  have hxy : 0 < x + y := by linarith
  have h1 : (x + y)⁻¹ < x⁻¹ := (inv_lt_inv₀ hxy hx).mpr (by linarith)
  have h2 : (0 : ℚ) < y⁻¹ := inv_pos.mpr hy
  linarith

end ConstraintConeAndNormBounds
