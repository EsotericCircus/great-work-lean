/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Stability of a 5-Node Cyclic Generator-Inhibitor System

Analyzes the linear circulant operator on `Fin 5 → ℂ`:
`M v i = α * v (i - 1) - β * v (i - 2) - γ * v i`
for `α, β > 0`. Proves:
1. Each discrete Fourier mode `v_k j = ζ^(k * j)` (`ζ = exp(2 π i / 5)`) is an exact
   eigenvector with eigenvalue `λ_k = α ζ^(-k) - β ζ^(-2k) - γ`.
2. Exact closed-form real parts of all 5 eigenvalues via `cos(2π/5) = (√5 - 1)/4` and
   `cos(4π/5) = -(√5 + 1)/4`.
3. Unconditional critical damping threshold:
   `γ_c(α, β) = max (α - β) (α * (√5 - 1) / 4 + β * (√5 + 1) / 4)`.
4. Exact golden-ratio-squared phase boundary: the oscillatory Hopf mode dominates the
   uniform DC mode if and only if `α ≤ ((3 + √5) / 2) * β`.
-/

/-- Primitive 5th root of unity `ζ = exp(2 π i / 5)`. -/
public noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The 5-node circulant operator `α S₁ - β S₂ - γ I` acting on `Fin 5 → ℂ`. -/
public noncomputable def circulantOp (α β γ : ℝ) (v : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  (α : ℂ) * v (i - 1) - (β : ℂ) * v (i - 2) - (γ : ℂ) * v i

/-- Discrete Fourier mode `v_k(j) = ζ^(k * j)` on `Fin 5`. -/
public noncomputable def fourierMode (k : Fin 5) (j : Fin 5) : ℂ :=
  zeta5 ^ (k.val * j.val)

/-- Exact circulant eigenvalue for mode `k : Fin 5`. -/
public noncomputable def eigVal (α β γ : ℝ) (k : Fin 5) : ℂ :=
  (α : ℂ) * zeta5 ^ ((5 - k.val) % 5) - (β : ℂ) * zeta5 ^ ((10 - 2 * k.val) % 5) - (γ : ℂ)

/-- Real-part threshold of the oscillatory Hopf pair (`k = 1, 4`). -/
public noncomputable def hopfThreshold (α β : ℝ) : ℝ :=
  α * ((Real.sqrt 5 - 1) / 4) + β * ((Real.sqrt 5 + 1) / 4)

/-- Real-part threshold of the uniform DC mode (`k = 0`). -/
public noncomputable def dcThreshold (α β : ℝ) : ℝ :=
  α - β

/-- Real-part threshold of the fast-damped pair (`k = 2, 3`). -/
public noncomputable def dampedModeThreshold (α β : ℝ) : ℝ :=
  -(α * ((Real.sqrt 5 + 1) / 4) + β * ((Real.sqrt 5 - 1) / 4))

/-- Exact unconditional critical damping threshold `γ_c(α, β)`. -/
public noncomputable def criticalDamping (α β : ℝ) : ℝ :=
  max (dcThreshold α β) (hopfThreshold α β)

/-- `ζ^5 = 1`. -/
public theorem zeta5_pow_five : zeta5 ^ 5 = 1 := by
  unfold zeta5
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- Periodic exponent reduction modulo 5 for `zeta5`. -/
public theorem zeta5_pow_mod_five (m : ℕ) : zeta5 ^ (m % 5) = zeta5 ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 5]
  rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]

/-- Every discrete Fourier mode `fourierMode k` is an exact eigenvector of `circulantOp`. -/
public theorem circulantOp_fourierMode (α β γ : ℝ) (k : Fin 5) :
    circulantOp α β γ (fourierMode k) = fun i => eigVal α β γ k * fourierMode k i := by
  funext i
  unfold circulantOp eigVal fourierMode
  have h1 : zeta5 ^ (k.val * (i - 1).val) =
      zeta5 ^ ((5 - k.val) % 5) * zeta5 ^ (k.val * i.val) := by
    rw [← pow_add, ← zeta5_pow_mod_five (k.val * (i - 1).val),
      ← zeta5_pow_mod_five ((5 - k.val) % 5 + k.val * i.val)]
    congr 1
    fin_cases k <;> fin_cases i <;> decide
  have h2 : zeta5 ^ (k.val * (i - 2).val) =
      zeta5 ^ ((10 - 2 * k.val) % 5) * zeta5 ^ (k.val * i.val) := by
    rw [← pow_add, ← zeta5_pow_mod_five (k.val * (i - 2).val),
      ← zeta5_pow_mod_five ((10 - 2 * k.val) % 5 + k.val * i.val)]
    congr 1
    fin_cases k <;> fin_cases i <;> decide
  rw [h1, h2]
  ring

/-- Closed form for `cos(2π/5)` derived from `Real.cos_pi_div_five` and double-angle identity. -/
public theorem cos_two_pi_div_five :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Closed form for `cos(4π/5)` derived from `Real.cos_pi_sub` and `Real.cos_pi_div_five`. -/
public theorem cos_four_pi_div_five :
    Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  have h4 : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h4, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

/-- Real part of `ζ^m` equals `cos(m * 2π / 5)`. -/
public theorem zeta5_pow_re (m : ℕ) :
    (zeta5 ^ m).re = Real.cos (m * (2 * Real.pi / 5)) := by
  unfold zeta5
  rw [← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (2 * Real.pi * Complex.I / 5) =
      ((m * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  have hc : (Complex.cos ((m * (2 * Real.pi / 5) : ℝ) : ℂ)).re =
      Real.cos (m * (2 * Real.pi / 5)) := by
    rw [← Complex.ofReal_cos, Complex.ofReal_re]
  have hs : (Complex.sin ((m * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I).re = 0 := by
    rw [← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [Complex.add_re, hc, hs, add_zero]

/-- Closed-form real part for the uniform DC mode `k = 0`. -/
public theorem eigVal_re_zero (α β γ : ℝ) :
    (eigVal α β γ 0).re = dcThreshold α β - γ := by
  unfold eigVal dcThreshold
  simp

/-- Closed-form real part for the Hopf mode `k = 1`. -/
public theorem eigVal_re_one (α β γ : ℝ) :
    (eigVal α β γ 1).re = hopfThreshold α β - γ := by
  unfold eigVal hopfThreshold
  have hr4 : (zeta5 ^ 4).re = (Real.sqrt 5 - 1) / 4 := by
    rw [zeta5_pow_re 4]
    have hp : (4 : ℕ) * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 := by
      push_cast; ring
    rw [hp, Real.cos_two_pi_sub, cos_two_pi_div_five]
  have hr3 : (zeta5 ^ 3).re = -(Real.sqrt 5 + 1) / 4 := by
    rw [zeta5_pow_re 3]
    have hp : (3 : ℕ) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 := by
      push_cast; ring
    rw [hp, Real.cos_two_pi_sub, cos_four_pi_div_five]
  simp only [Fin.val_one, Nat.reduceSub, Nat.reduceMod, Nat.mul_one,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hr4, hr3]
  ring

/-- Closed-form real part for the damped mode `k = 2`. -/
public theorem eigVal_re_two (α β γ : ℝ) :
    (eigVal α β γ 2).re = dampedModeThreshold α β - γ := by
  unfold eigVal dampedModeThreshold
  have hr3 : (zeta5 ^ 3).re = -(Real.sqrt 5 + 1) / 4 := by
    rw [zeta5_pow_re 3]
    have hp : (3 : ℕ) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 := by
      push_cast; ring
    rw [hp, Real.cos_two_pi_sub, cos_four_pi_div_five]
  have hr1 : (zeta5 ^ 1).re = (Real.sqrt 5 - 1) / 4 := by
    rw [zeta5_pow_re 1]
    have hp : (1 : ℕ) * (2 * Real.pi / 5) = 2 * Real.pi / 5 := by push_cast; ring
    rw [hp, cos_two_pi_div_five]
  have hv : (2 : Fin 5).val = 2 := rfl
  simp only [hv, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hr3, hr1]
  ring

/-- Closed-form real part for the damped mode `k = 3`. -/
public theorem eigVal_re_three (α β γ : ℝ) :
    (eigVal α β γ 3).re = dampedModeThreshold α β - γ := by
  unfold eigVal dampedModeThreshold
  have hr2 : (zeta5 ^ 2).re = -(Real.sqrt 5 + 1) / 4 := by
    rw [zeta5_pow_re 2]
    have hp : (2 : ℕ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by push_cast; ring
    rw [hp, cos_four_pi_div_five]
  have hr4 : (zeta5 ^ 4).re = (Real.sqrt 5 - 1) / 4 := by
    rw [zeta5_pow_re 4]
    have hp : (4 : ℕ) * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 := by
      push_cast; ring
    rw [hp, Real.cos_two_pi_sub, cos_two_pi_div_five]
  have hv : (3 : Fin 5).val = 3 := rfl
  simp only [hv, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hr2, hr4]
  ring

/-- Closed-form real part for the conjugate Hopf mode `k = 4`. -/
public theorem eigVal_re_four (α β γ : ℝ) :
    (eigVal α β γ 4).re = hopfThreshold α β - γ := by
  unfold eigVal hopfThreshold
  have hr1 : (zeta5 ^ 1).re = (Real.sqrt 5 - 1) / 4 := by
    rw [zeta5_pow_re 1]
    have hp : (1 : ℕ) * (2 * Real.pi / 5) = 2 * Real.pi / 5 := by push_cast; ring
    rw [hp, cos_two_pi_div_five]
  have hr2 : (zeta5 ^ 2).re = -(Real.sqrt 5 + 1) / 4 := by
    rw [zeta5_pow_re 2]
    have hp : (2 : ℕ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by push_cast; ring
    rw [hp, cos_four_pi_div_five]
  have hv : (4 : Fin 5).val = 4 := rfl
  simp only [hv, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hr1, hr2]
  ring

/-- Golden-ratio-squared phase boundary (`≤`): Hopf threshold dominates DC threshold
if and only if `α ≤ ((3 + √5) / 2) * β`. -/
public theorem dcThreshold_le_hopfThreshold_iff {α β : ℝ} :
    dcThreshold α β ≤ hopfThreshold α β ↔ α ≤ ((3 + Real.sqrt 5) / 2) * β := by
  unfold dcThreshold hopfThreshold
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 5 + Real.sqrt 5 := by positivity
  have hid1 : (5 - Real.sqrt 5) * (5 + Real.sqrt 5) = 20 := by nlinarith
  have hid2 : (5 + Real.sqrt 5) * (5 + Real.sqrt 5) = 20 * ((3 + Real.sqrt 5) / 2) := by
    nlinarith
  constructor
  · intro h
    have h1 : α * (5 - Real.sqrt 5) ≤ β * (5 + Real.sqrt 5) := by linarith
    have h2 : α * (5 - Real.sqrt 5) * (5 + Real.sqrt 5) ≤
        β * (5 + Real.sqrt 5) * (5 + Real.sqrt 5) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [mul_assoc, mul_assoc, hid1, hid2] at h2
    linarith
  · intro h
    have h2 : α * ((5 - Real.sqrt 5) * (5 + Real.sqrt 5)) ≤
        β * ((5 + Real.sqrt 5) * (5 + Real.sqrt 5)) := by
      rw [hid1, hid2]
      linarith
    rw [← mul_assoc, ← mul_assoc] at h2
    have h1 : α * (5 - Real.sqrt 5) ≤ β * (5 + Real.sqrt 5) :=
      le_of_mul_le_mul_right h2 hpos
    linarith

/-- Symmetric `≤` boundary: `hopfThreshold α β ≤ dcThreshold α β` iff `((3 + √5)/2) * β ≤ α`. -/
public theorem hopfThreshold_le_dcThreshold_iff {α β : ℝ} :
    hopfThreshold α β ≤ dcThreshold α β ↔ ((3 + Real.sqrt 5) / 2) * β ≤ α := by
  unfold dcThreshold hopfThreshold
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 5 + Real.sqrt 5 := by positivity
  have hid1 : (5 - Real.sqrt 5) * (5 + Real.sqrt 5) = 20 := by nlinarith
  have hid2 : (5 + Real.sqrt 5) * (5 + Real.sqrt 5) = 20 * ((3 + Real.sqrt 5) / 2) := by
    nlinarith
  constructor
  · intro h
    have h1 : β * (5 + Real.sqrt 5) ≤ α * (5 - Real.sqrt 5) := by linarith
    have h2 : β * (5 + Real.sqrt 5) * (5 + Real.sqrt 5) ≤
        α * (5 - Real.sqrt 5) * (5 + Real.sqrt 5) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [mul_assoc, mul_assoc, hid1, hid2] at h2
    linarith
  · intro h
    have h2 : β * ((5 + Real.sqrt 5) * (5 + Real.sqrt 5)) ≤
        α * ((5 - Real.sqrt 5) * (5 + Real.sqrt 5)) := by
      rw [hid1, hid2]
      linarith
    rw [← mul_assoc, ← mul_assoc] at h2
    have h1 : β * (5 + Real.sqrt 5) ≤ α * (5 - Real.sqrt 5) :=
      le_of_mul_le_mul_right h2 hpos
    linarith

/-- Strict golden-ratio-squared phase boundary: Hopf mode strictly dominates DC mode
if and only if `α < ((3 + √5) / 2) * β`. -/
public theorem dcThreshold_lt_hopfThreshold_iff {α β : ℝ} :
    dcThreshold α β < hopfThreshold α β ↔ α < ((3 + Real.sqrt 5) / 2) * β := by
  rw [← not_le, ← not_le, hopfThreshold_le_dcThreshold_iff]

/-- Unconditional spectral stability across all 5 Fourier modes iff `criticalDamping α β < γ`. -/
public theorem all_modes_stable_iff_criticalDamping_lt {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (∀ k : Fin 5, (eigVal α β γ k).re < 0) ↔ criticalDamping α β < γ := by
  constructor
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    rw [eigVal_re_zero] at h0
    rw [eigVal_re_one] at h1
    unfold criticalDamping
    exact max_lt (by linarith) (by linarith)
  · intro hcrit k
    unfold criticalDamping at hcrit
    rcases max_lt_iff.mp hcrit with ⟨hdc, hhopf⟩
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hnn5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hgt1 : 1 < Real.sqrt 5 := by nlinarith
    have hdamp_lt : dampedModeThreshold α β < hopfThreshold α β := by
      unfold dampedModeThreshold hopfThreshold
      nlinarith
    fin_cases k
    · change (eigVal α β γ 0).re < 0; rw [eigVal_re_zero]; linarith
    · change (eigVal α β γ 1).re < 0; rw [eigVal_re_one]; linarith
    · change (eigVal α β γ 2).re < 0; rw [eigVal_re_two]; linarith
    · change (eigVal α β γ 3).re < 0; rw [eigVal_re_three]; linarith
    · change (eigVal α β γ 4).re < 0; rw [eigVal_re_four]; linarith
