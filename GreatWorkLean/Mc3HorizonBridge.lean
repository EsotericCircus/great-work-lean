/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib

/-!
# `m c³` horizon-crossing and capacity algebra

Real-number identities only. The physical readings (Schwarzschild radius, Bekenstein-Hawking
entropy, Margolus-Levitin rate, the bosonic capacity formula of Giovannetti et al. 2004) are
interpretation and are not proved here. `c⁵ / G` as a maximum luminosity is a conjectured
scale; entropy per crossing time is a rate scale and not a recoverable rate.
-/

open Real

namespace Mc3Horizon

/-- `m c³` divided by `2 G m / c²`: the mass cancels. -/
public theorem power_scale {m c G : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hG : G ≠ 0) :
    (m * c ^ 3) / (2 * G * m / c ^ 2) = c ^ 5 / (2 * G) := by
  field_simp

/-- `4π G m² / (ħ c)` divided by `2 G m / c³`. -/
public theorem entropy_per_crossing {m c G ℏ : ℝ}
    (hm : m ≠ 0) (hc : c ≠ 0) (hG : G ≠ 0) (hh : ℏ ≠ 0) :
    (4 * π * G * m ^ 2 / (ℏ * c)) / (2 * G * m / c ^ 3) = 2 * π * (m * c ^ 2) / ℏ := by
  field_simp
  ring

/-- The two rate expressions differ by exactly `π²`. -/
public theorem rate_ratio {E ℏ : ℝ} (hE : E ≠ 0) (hh : ℏ ≠ 0) :
    (2 * π * E / ℏ) / (2 * E / (π * ℏ)) = π ^ 2 := by
  field_simp

/-- The Bekenstein expression evaluated at `R = 2 G m / c²`. -/
public theorem bekenstein_at_horizon {m c G ℏ : ℝ} (hc : c ≠ 0) :
    2 * π * (2 * G * m / c ^ 2) * m * c / (ℏ * log 2) =
      4 * π * G * m ^ 2 / (ℏ * c * log 2) := by
  field_simp
  ring

/-- With `m = P L / c³` the length cancels: the capacity expression depends on `P` only. -/
public theorem capacity_length_cancels {P L c η ℏ : ℝ} (hL : L ≠ 0) (hc : c ≠ 0) :
    √(π * η * (P * L / c ^ 3) * c ^ 3 / (3 * ℏ * L)) = √(π * η * P / (3 * ℏ)) := by
  congr 1
  field_simp

/-- Pointwise vacuum bound `|S| ≤ u c`, in magnitudes, given `ε μ c² = 1`. -/
public theorem flux_le_density_mul_c {e B ε μ c : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (h : ε * μ * c ^ 2 = 1) :
    e * B / μ ≤ (ε * e ^ 2 + B ^ 2 / μ) / 2 * c := by
  have hε : ε = 1 / (μ * c ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  have key : (ε * e ^ 2 + B ^ 2 / μ) / 2 * c - e * B / μ = (e - c * B) ^ 2 / (2 * μ * c) := by
    subst hε; field_simp; ring
  have : 0 ≤ (e - c * B) ^ 2 / (2 * μ * c) := by positivity
  linarith

end Mc3Horizon
