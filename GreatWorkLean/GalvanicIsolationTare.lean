/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conductance Boundaries, Inductive DC Rejection, and Quadrature Cancellation

Formalizes the two-port lumped RL coupling model and conductance boundaries:
1. Conductance extrema: zero conductance (`G = 0`) yields zero flux, while large conductance
   drives steady boundary drop `I / G` below any `ε > 0`; positive `G, dV, I` yield positive flux
   and positive drop.
2. Direct-wire coupling leaks a non-zero fraction `(R_load / (R_1 + R_load)) * V_DC` of any
   non-zero bias `V_DC ≠ 0`.
3. Transformer-coupled inductive transfer
   `I_2(ω) = (-i ω M V_1) / ((R_1 + i ω L_1)(R_2 + i ω L_2) + ω² M²)` has strictly non-zero
   denominator for all `ω ≥ 0` (when `R_1, R_2, L_1, L_2 > 0`; `M² ≤ L_1 L_2` is not required by
   the algebra), gives `I_2(0) = 0`, and delivers positive load power for `ω > 0`, `M ≠ 0`,
   `R_load > 0`, `V_1 ≠ 0`.
4. At `φ = π / 2`, `(1 / 2) * A * B * cos φ` vanishes (`cos (π / 2) = 0`).
-/

/-- Steady-state flux `G * dV` across a conductance boundary `G`. -/
public def boundaryFlux (G dV : ℝ) : ℝ :=
  G * dV

/-- Steady-state boundary potential drop `I / G` for current load `I` and conductance `G`. -/
public noncomputable def boundaryDrop (I G : ℝ) : ℝ :=
  I / G

/-- Zero conductance (`G = 0`) permits zero flux; positive `G > 0` with `dV > 0` yields `flux > 0`
and `drop > 0`. -/
public theorem boundaryFlux_zero_conductance (dV : ℝ) :
    boundaryFlux 0 dV = 0 := by
  simp [boundaryFlux]

public theorem boundaryDrop_lt_of_large_conductance {I G ε : ℝ}
    (hI : 0 ≤ I) (hε : 0 < ε) (hG : I / ε < G) :
    boundaryDrop I G < ε := by
  unfold boundaryDrop
  have hGpos : 0 < G := lt_of_le_of_lt (div_nonneg hI (le_of_lt hε)) hG
  rw [div_lt_iff₀ hGpos]
  have hmul : (I / ε) * ε < G * ε := mul_lt_mul_of_pos_right hG hε
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hcancel : (I / ε) * ε = I := by field_simp [hεne]
  linarith

public theorem regulated_conductance_viable {G dV I : ℝ}
    (hG : 0 < G) (hdV : 0 < dV) (hI : 0 < I) :
    0 < boundaryFlux G dV ∧ 0 < boundaryDrop I G :=
  ⟨mul_pos hG hdV, div_pos hI hG⟩

/-- Direct-wire resistive voltage-divider leak `(R_load / (R_1 + R_load)) * V_DC`. -/
public noncomputable def directWireBiasLeak (R1 Rload Vdc : ℝ) : ℝ :=
  (Rload / (R1 + Rload)) * Vdc

/-- Under direct-wire coupling (`R_1 ≥ 0`, `R_load > 0`), any non-zero DC bias `V_DC ≠ 0` leaks
non-zero voltage across the boundary. -/
public theorem directWireBiasLeak_ne_zero {R1 Rload Vdc : ℝ}
    (hR1 : 0 ≤ R1) (hRload : 0 < Rload) (hVdc : Vdc ≠ 0) :
    directWireBiasLeak R1 Rload Vdc ≠ 0 := by
  unfold directWireBiasLeak
  have hden : 0 < R1 + Rload := by linarith
  have hfrac : Rload / (R1 + Rload) ≠ 0 := ne_of_gt (div_pos hRload hden)
  exact mul_ne_zero hfrac hVdc

/-- Complex phasor denominator `(R_1 + i ω L_1)(R_2 + i ω L_2) + ω² M²` for coupled RL ports. -/
public noncomputable def inductiveDenom (R1 R2 L1 L2 M ω : ℝ) : ℂ :=
  ((R1 : ℂ) + Complex.I * ((ω * L1 : ℝ) : ℂ)) *
      ((R2 : ℂ) + Complex.I * ((ω * L2 : ℝ) : ℂ)) +
    ((ω ^ 2 * M ^ 2 : ℝ) : ℂ)

/-- Real and imaginary parts of `inductiveDenom`. -/
public theorem inductiveDenom_re (R1 R2 L1 L2 M ω : ℝ) :
    (inductiveDenom R1 R2 L1 L2 M ω).re = R1 * R2 - ω ^ 2 * L1 * L2 + ω ^ 2 * M ^ 2 := by
  unfold inductiveDenom
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

public theorem inductiveDenom_im (R1 R2 L1 L2 M ω : ℝ) :
    (inductiveDenom R1 R2 L1 L2 M ω).im = ω * (R1 * L2 + R2 * L1) := by
  unfold inductiveDenom
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `inductiveDenom` is non-zero for all `ω ≥ 0` whenever `R_1, R_2, L_1, L_2 > 0`. -/
public theorem inductiveDenom_ne_zero {R1 R2 L1 L2 M ω : ℝ}
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hL1 : 0 < L1) (hL2 : 0 < L2) (hω : 0 ≤ ω) :
    inductiveDenom R1 R2 L1 L2 M ω ≠ 0 := by
  intro hzero
  rcases eq_or_lt_of_le hω with rfl | hωpos
  · have hre := congrArg Complex.re hzero
    rw [inductiveDenom_re, Complex.zero_re] at hre
    have hpos : 0 < R1 * R2 := mul_pos hR1 hR2
    linarith
  · have him := congrArg Complex.im hzero
    rw [inductiveDenom_im, Complex.zero_im] at him
    have hpos : 0 < ω * (R1 * L2 + R2 * L1) := by positivity
    linarith

/-- Secondary induced phasor current `I_2(ω) = (-i ω M V_1) / inductiveDenom`. -/
public noncomputable def inductiveCurrent (R1 R2 L1 L2 M ω : ℝ) (V1 : ℂ) : ℂ :=
  (-Complex.I * ((ω * M : ℝ) : ℂ) * V1) / inductiveDenom R1 R2 L1 L2 M ω

/-- Active average load power `(1 / 2) * ‖I_2‖² * R_load`. -/
public noncomputable def inductiveLoadPower (R1 R2 L1 L2 M ω Rload : ℝ) (V1 : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Complex.normSq (inductiveCurrent R1 R2 L1 L2 M ω V1) * Rload

/-- Galvanic Isolation DC-Blocking Theorem: static DC input (`ω = 0`) induces identically zero
secondary current and zero load power. -/
public theorem inductiveCurrent_zero_freq (R1 R2 L1 L2 M : ℝ) (V1 : ℂ) :
    inductiveCurrent R1 R2 L1 L2 M 0 V1 = 0 := by
  simp [inductiveCurrent]

public theorem inductiveLoadPower_zero_freq (R1 R2 L1 L2 M Rload : ℝ) (V1 : ℂ) :
    inductiveLoadPower R1 R2 L1 L2 M 0 Rload V1 = 0 := by
  simp [inductiveLoadPower, inductiveCurrent_zero_freq]

/-- Oscillatory drive (`ω > 0`) with mutual coupling (`M ≠ 0`) and non-zero source (`V_1 ≠ 0`)
transfers strictly positive active power across galvanic isolation. -/
public theorem inductiveLoadPower_pos_of_ac {R1 R2 L1 L2 M ω Rload : ℝ} {V1 : ℂ}
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hω : 0 < ω) (hM : M ≠ 0) (hRload : 0 < Rload) (hV1 : V1 ≠ 0) :
    0 < inductiveLoadPower R1 R2 L1 L2 M ω Rload V1 := by
  have hden : inductiveDenom R1 R2 L1 L2 M ω ≠ 0 :=
    inductiveDenom_ne_zero hR1 hR2 hL1 hL2 (le_of_lt hω)
  have hωM : ((ω * M : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact mul_ne_zero (ne_of_gt hω) hM
  have hnum : -Complex.I * ((ω * M : ℝ) : ℂ) * V1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hωM) hV1
  have hcur : inductiveCurrent R1 R2 L1 L2 M ω V1 ≠ 0 :=
    div_ne_zero hnum hden
  have hnsq : 0 < Complex.normSq (inductiveCurrent R1 R2 L1 L2 M ω V1) :=
    Complex.normSq_pos.mpr hcur
  unfold inductiveLoadPower
  positivity

/-- Time-averaged AC cross-coupling `(1 / 2) * A * B * cos φ` vanishes at quadrature (`φ = π / 2`),
eliminating coherent passband echo when channels are phase-decorrelated. -/
public noncomputable def acCrossCoupling (A B φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * A * B * Real.cos φ

public theorem acCrossCoupling_quadrature_zero (A B : ℝ) :
    acCrossCoupling A B (Real.pi / 2) = 0 := by
  simp [acCrossCoupling, Real.cos_pi_div_two]
