/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic Metric Sampling Invariance vs. Coordinate-Gauge Drift

Formalizes the scale-cancellation identities for vortex-manifold sampling:
1. Under the intrinsic arc-length scale `Δs = π / √τ`, both the linear diameter ratio
   `D_crit / Δs` and the area cell ratio `(A_crit / N) / Δs²` equal `4 / π`, strictly
   independent of `τ > 0`.
2. At twice the critical area (`A = 2 A_crit`), the area cell ratio equals `8 / π` and
   the scaled linear ratio equals `4 √2 / π`, again strictly independent of `τ > 0`.
3. Under a fixed flat coordinate ruler `Δx > 0`, the apparent oversampling ratio
   `(2 π / Δx) / √τ` is strictly decreasing in `τ` and unbounded above as `τ → 0⁺`.
-/

/-- Bradlow critical area `A_crit = 4 π N / τ`. -/
public noncomputable def bradlowCriticalArea (N τ : ℝ) : ℝ :=
  4 * Real.pi * N / τ

/-- Bradlow critical diameter `D_crit = 4 / √τ`. -/
public noncomputable def bradlowCriticalDiameter (τ : ℝ) : ℝ :=
  4 / Real.sqrt τ

/-- Intrinsic Nyquist arc-length spacing `Δs = π / √τ`. -/
public noncomputable def nyquistSpacing (τ : ℝ) : ℝ :=
  Real.pi / Real.sqrt τ

/-- Apparent oversampling ratio measured against a static flat coordinate step `dx`. -/
public noncomputable def flatGridRatio (dx τ : ℝ) : ℝ :=
  (2 * Real.pi / dx) / Real.sqrt τ

/-- Linear diameter oversampling at the critical bound equals `4 / π` for all `τ > 0`. -/
public theorem linear_oversampling_invariant {τ : ℝ} (hτ : 0 < τ) :
    bradlowCriticalDiameter τ / nyquistSpacing τ = 4 / Real.pi := by
  unfold bradlowCriticalDiameter nyquistSpacing
  have hsq : Real.sqrt τ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hτ)
  field_simp [hsq, Real.pi_ne_zero]

/-- Area cell count per vortex at the critical bound equals `4 / π` for all `N, τ > 0`. -/
public theorem area_cell_count_invariant {N τ : ℝ} (hN : 0 < N) (hτ : 0 < τ) :
    (bradlowCriticalArea N τ / N) / (nyquistSpacing τ) ^ 2 = 4 / Real.pi := by
  unfold bradlowCriticalArea nyquistSpacing
  have hN0 : N ≠ 0 := ne_of_gt hN
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hsq : Real.sqrt τ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hτ)
  rw [div_pow, Real.sq_sqrt (le_of_lt hτ)]
  field_simp [hN0, hτ0, hsq, Real.pi_ne_zero]

/-- Area cell count at `2 A_crit` equals `8 / π` for all `N, τ > 0`. -/
public theorem double_area_cell_count_invariant {N τ : ℝ} (hN : 0 < N) (hτ : 0 < τ) :
    (2 * bradlowCriticalArea N τ / N) / (nyquistSpacing τ) ^ 2 = 8 / Real.pi := by
  have hbase := area_cell_count_invariant hN hτ
  have hmul :
      (2 * bradlowCriticalArea N τ / N) / (nyquistSpacing τ) ^ 2 =
      2 * ((bradlowCriticalArea N τ / N) / (nyquistSpacing τ) ^ 2) := by
    ring
  rw [hmul, hbase]
  ring

/-- Linear diameter oversampling at `2 A_crit` equals `4 √2 / π` for all `τ > 0`. -/
public theorem double_linear_oversampling_invariant {τ : ℝ} (hτ : 0 < τ) :
    (Real.sqrt 2 * bradlowCriticalDiameter τ) / nyquistSpacing τ =
      4 * Real.sqrt 2 / Real.pi := by
  have hbase := linear_oversampling_invariant hτ
  have hmul :
      (Real.sqrt 2 * bradlowCriticalDiameter τ) / nyquistSpacing τ =
      Real.sqrt 2 * (bradlowCriticalDiameter τ / nyquistSpacing τ) := by
    ring
  rw [hmul, hbase]
  ring

/-- Under a fixed flat ruler `dx > 0`, `flatGridRatio` is strictly decreasing in `τ > 0`. -/
public theorem flatGridRatio_strictAnti {dx τ₁ τ₂ : ℝ}
    (hdx : 0 < dx) (hτ₁ : 0 < τ₁) (hlt : τ₁ < τ₂) :
    flatGridRatio dx τ₂ < flatGridRatio dx τ₁ := by
  unfold flatGridRatio
  have hnum : 0 < 2 * Real.pi / dx := by positivity
  have hsq₁ : 0 < Real.sqrt τ₁ := Real.sqrt_pos.mpr hτ₁
  have hsq_lt : Real.sqrt τ₁ < Real.sqrt τ₂ := Real.sqrt_lt_sqrt (le_of_lt hτ₁) hlt
  exact div_lt_div_of_pos_left hnum hsq₁ hsq_lt

/-- Coordinate-gauge drift is unbounded above as `τ → 0⁺` for any fixed flat ruler `dx > 0`. -/
public theorem flatGridRatio_unbounded_above {dx : ℝ} (hdx : 0 < dx) (M : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ M < flatGridRatio dx τ := by
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by positivity
  let s : ℝ := 2 * Real.pi / (dx * B)
  have hs : 0 < s := by positivity
  refine ⟨s ^ 2, by positivity, ?_⟩
  unfold flatGridRatio
  rw [Real.sqrt_sq (le_of_lt hs)]
  have hval : (2 * Real.pi / dx) / s = B := by
    dsimp only [s]
    have hdx0 : dx ≠ 0 := ne_of_gt hdx
    have hB0 : B ≠ 0 := ne_of_gt hB
    field_simp [hdx0, hB0, Real.pi_ne_zero]
  rw [hval]
  have hMB : M ≤ max M 0 := le_max_left M 0
  linarith
