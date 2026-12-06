/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dissipative Surplus Bounds, Capital-Throughput Traps, and Asymmetric Stop-Order EV

Formalizes the dimensionless dissipative power-surplus model and asymmetric halt-decision
expected value:
1. Normalized EROI gross efficiency `1 - 1 / eroi` vanishes at `eroi = 1`, is non-positive on
   `(0, 1]`, and bounds `Ein * (1 - 1 / eroi)` by `Emax * (1 - 1 / eroi)` when throughput is
   bounded (`Ein ≤ Emax`), while unbounded throughput `(n + 1)` maintains unit surplus as
   `eroi = 1 + 1 / n → 1`.
2. Zero physical capital (`Kpow = 0`) eliminates the `Kpow / τ` friction term; for `0 < Kpow`,
   `0 < τ`, `0 ≤ Ein`, and `τ * Ein < Kpow`, net surplus is strictly negative for any `eroi ≥ 1`
   and `Cinfra ≥ 0`.
3. Asymmetric stop-order EV `(1 - p) * A - p * W` turns negative iff `A / (A + W) < p`, and
   doubling the asymmetric penalty converts a socially positive halt into negative EV.
-/

/-- Normalized dimensionless gross efficiency `1 - 1 / eroi`. -/
public noncomputable def grossEfficiency (eroi : ℝ) : ℝ :=
  1 - 1 / eroi

/-- Dimensionless net surplus `Ein * (1 - 1 / eroi) - Cinfra - Kpow / τ`. -/
public noncomputable def netSurplus (Ein eroi Cinfra Kpow τ : ℝ) : ℝ :=
  Ein * grossEfficiency eroi - Cinfra - Kpow / τ

/-- Break-even EROI (`eroi = 1`) yields zero gross efficiency. -/
public theorem grossEfficiency_one : grossEfficiency 1 = 0 := by
  simp [grossEfficiency]

/-- Any EROI in `(0, 1]` yields non-positive gross efficiency. -/
public theorem grossEfficiency_nonpos_of_le_one {eroi : ℝ}
    (h0 : 0 < eroi) (h1 : eroi ≤ 1) : grossEfficiency eroi ≤ 0 := by
  unfold grossEfficiency
  have h : 1 ≤ 1 / eroi := by
    rw [le_div_iff₀ h0]
    linarith
  linarith

/-- Bounded throughput `Ein ≤ Emax` with `1 ≤ eroi` bounds gross surplus by
`Emax * (1 - 1 / eroi)`. -/
public theorem grossSurplus_le_of_bounded_throughput {Ein Emax eroi : ℝ}
    (_hEin0 : 0 ≤ Ein) (hEin : Ein ≤ Emax) (heroi : 1 ≤ eroi) :
    Ein * grossEfficiency eroi ≤ Emax * (1 - 1 / eroi) := by
  unfold grossEfficiency
  have hpos : 0 < eroi := by linarith
  have hdiv : 1 / eroi ≤ 1 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hge : 0 ≤ 1 - 1 / eroi := by linarith
  exact mul_le_mul_of_nonneg_right hEin hge

/-- Unbounded-throughput counterexample: `(n + 1) * grossEfficiency (1 + 1 / n) = 1`
for `n > 0`. -/
public theorem unbounded_throughput_counterexample {n : ℝ} (hn : 0 < n) :
    (n + 1) * grossEfficiency (1 + 1 / n) = 1 := by
  unfold grossEfficiency
  have hn0 : n ≠ 0 := ne_of_gt hn
  have h1 : 1 + 1 / n ≠ 0 := by positivity
  have h2 : n + 1 ≠ 0 := by positivity
  field_simp [hn0, h1, h2]
  ring

/-- Zero capital incurs zero friction regardless of horizon `τ`. -/
public theorem friction_zero_at_zero_capital (τ : ℝ) : (0 : ℝ) / τ = 0 := by
  simp

/-- At `Kpow = 0`, net surplus reduces to `Ein * (1 - 1 / eroi) - Cinfra`. -/
public theorem netSurplus_zero_capital (Ein eroi Cinfra τ : ℝ) :
    netSurplus Ein eroi Cinfra 0 τ = Ein * (1 - 1 / eroi) - Cinfra := by
  unfold netSurplus grossEfficiency
  simp

/-- When `τ * Ein < Kpow` with `0 < τ`, `0 ≤ Ein`, `1 ≤ eroi`, `0 ≤ Cinfra`, and `0 < Kpow`,
net surplus is strictly negative. -/
public theorem netSurplus_neg_of_small_tau {Ein eroi Cinfra Kpow τ : ℝ}
    (hEin : 0 ≤ Ein) (heroi : 1 ≤ eroi) (hC : 0 ≤ Cinfra) (_hK : 0 < Kpow)
    (hτ0 : 0 < τ) (hτ : τ * Ein < Kpow) :
    netSurplus Ein eroi Cinfra Kpow τ < 0 := by
  unfold netSurplus grossEfficiency
  have heroi0 : 0 < eroi := by linarith
  have hinv : 0 < 1 / eroi := by positivity
  have hge : 1 - 1 / eroi ≤ 1 := by linarith
  have hmul : Ein * (1 - 1 / eroi) ≤ Ein := by
    calc
      Ein * (1 - 1 / eroi) ≤ Ein * 1 := mul_le_mul_of_nonneg_left hge hEin
      _ = Ein := mul_one Ein
  have hEin_lt : Ein < Kpow / τ := by
    rw [lt_div_iff₀ hτ0]
    linarith
  linarith

/-- Expected value of issuing a halt/stop order with upside `A`, downside penalty `W`, and
false-alarm probability `p`. -/
public def stopOrderEV (A W p : ℝ) : ℝ :=
  (1 - p) * A - p * W

/-- For `A, W > 0`, `stopOrderEV A W p < 0` iff `A / (A + W) < p`. -/
public theorem stop_ev_neg_iff {A W p : ℝ} (hA : 0 < A) (hW : 0 < W) :
    stopOrderEV A W p < 0 ↔ A / (A + W) < p := by
  unfold stopOrderEV
  have hAW : 0 < A + W := by linarith
  have hid : (1 - p) * A - p * W = A - p * (A + W) := by ring
  rw [hid, sub_lt_zero, div_lt_iff₀ hAW]

/-- Explicit positive stop-order witness (`A = 1`, `W = 1`, `p = 2 / 5` gives
`EV = 1 / 5 > 0`). -/
public theorem stop_ev_pos_witness :
    stopOrderEV (1 : ℝ) 1 (2 / 5) = 1 / 5 ∧ (0 : ℝ) < stopOrderEV 1 1 (2 / 5) := by
  unfold stopOrderEV
  constructor <;> norm_num

/-- Doubling an asymmetric penalty (`2 * L` vs `L`) chills a socially positive halt (`q = 1 / 2`,
`B = 150`, `L = 100`) into negative expected value. -/
public theorem asymmetric_penalty_chills_socially_positive_halt :
    let q : ℚ := 1 / 2
    let B : ℚ := 150
    let L : ℚ := 100
    0 < q * B - (1 - q) * L ∧ q * B - (1 - q) * (2 * L) < 0 := by
  dsimp only
  constructor <;> norm_num
