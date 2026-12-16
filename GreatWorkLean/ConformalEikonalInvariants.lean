/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conformal Metric Scaling, Radial Eikonal Turning Barriers, and Refractive Contrast

Formalizes exact rational invariants of conformal metric rescaling and radial Eikonal ray optics:
1. **Conformal Rescaling (`conformalMetric`):**
   Preserves strict positivity (`conformalMetric_pos`), forms a multiplicative group action under
   composition (`conformalMetric_comp`, `conformalMetric_one`), inverts via `Ω⁻¹`
   (`conformalMetric_inv_cancel`), and leaves pairwise metric ratios invariant
   (`conformalMetric_ratio_invariant`).
2. **Radial Eikonal Turning-Point Barrier (`centrifugalPotential`, `radiallyAllowed`):**
   Equivalence between `b ^ 2 / r ^ 2 ≤ n ^ 2` and `b ^ 2 ≤ (n * r) ^ 2` (`radiallyAllowed_iff`),
   exact turning-point saturation at `b = n * r` (`turning_point_saturation`), and strict
   monotonicity of the allowed impact-parameter envelope in refractive index `n`
   (`radiallyAllowed_mono_index`).
3. **Refractive Phase-Switch Contrast (`refractiveContrast`):**
   Positivity iff `nLow < nHigh` for positive indices (`refractiveContrast_pos_of_lt`), zero
   contrast on identical indices (`refractiveContrast_self`), and exact witness verification.
4. **Epistemic Customs Gate (`EpistemicLedger`):**
   Places conformal ratio invariance in `.formal` while keeping empirical refractive-profile
   hypotheses quarantined in `.hypothesis` via `EpistemicDerivation.liftHypothesis`.
-/

namespace ConfEik

/-- Conformal metric rescaling `g̃ = Ω^2 * g` over exact rationals. -/
@[expose] public def conformalMetric (Ω g : ℚ) : ℚ :=
  Ω ^ 2 * g

/-- Effective centrifugal barrier `b^2 / r^2` for impact parameter `b` at radius `r`. -/
@[expose] public def centrifugalBarrier (b r : ℚ) : ℚ :=
  b ^ 2 / r ^ 2

/-- Radial Eikonal propagation condition `b^2 / r^2 ≤ n^2`. -/
@[expose] public def radiallyAllowed (b r n : ℚ) : Prop :=
  centrifugalBarrier b r ≤ n ^ 2

/-- Relative squared-index switching contrast `(nHigh^2 - nLow^2) / nLow^2`. -/
@[expose] public def refractiveContrast (nLow nHigh : ℚ) : ℚ :=
  (nHigh ^ 2 - nLow ^ 2) / nLow ^ 2

/-- Nonzero conformal factor preserves strict metric positivity. -/
public theorem conformalMetric_pos {Ω g : ℚ} (hΩ : Ω ≠ 0) (hg : 0 < g) :
    0 < conformalMetric Ω g := by
  unfold conformalMetric
  have hsq : 0 < Ω ^ 2 := sq_pos_of_ne_zero hΩ
  exact mul_pos hsq hg

/-- Unit conformal factor acts as the identity. -/
public theorem conformalMetric_one (g : ℚ) :
    conformalMetric 1 g = g := by
  unfold conformalMetric
  ring

/-- Conformal rescaling composes multiplicatively. -/
public theorem conformalMetric_comp (Ω₁ Ω₂ g : ℚ) :
    conformalMetric Ω₁ (conformalMetric Ω₂ g) = conformalMetric (Ω₁ * Ω₂) g := by
  unfold conformalMetric
  ring

/-- Inverse conformal factor restores the base metric identically. -/
public theorem conformalMetric_inv_cancel {Ω : ℚ} (hΩ : Ω ≠ 0) (g : ℚ) :
    conformalMetric Ω⁻¹ (conformalMetric Ω g) = g := by
  rw [conformalMetric_comp, inv_mul_cancel₀ hΩ, conformalMetric_one]

/-- Pairwise metric ratios are strictly invariant under nonzero conformal rescaling. -/
public theorem conformalMetric_ratio_invariant {Ω : ℚ} (hΩ : Ω ≠ 0) (g₁ g₂ : ℚ) :
    conformalMetric Ω g₁ / conformalMetric Ω g₂ = g₁ / g₂ := by
  unfold conformalMetric
  exact mul_div_mul_left g₁ g₂ (pow_ne_zero 2 hΩ)

/-- For nonzero radius `r`, the Eikonal radial condition `b^2 / r^2 ≤ n^2` is equivalent to
`b^2 ≤ (n * r)^2`. -/
public theorem radiallyAllowed_iff {b r n : ℚ} (hr : r ≠ 0) :
    radiallyAllowed b r n ↔ b ^ 2 ≤ (n * r) ^ 2 := by
  unfold radiallyAllowed centrifugalBarrier
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  rw [div_le_iff₀ hr2, mul_pow]

/-- Exact turning-point saturation: at `b = n * r` (`r ≠ 0`), `centrifugalBarrier b r = n^2`. -/
public theorem turning_point_saturation {r n : ℚ} (hr : r ≠ 0) :
    centrifugalBarrier (n * r) r = n ^ 2 := by
  unfold centrifugalBarrier
  rw [mul_pow, mul_div_cancel_right₀ (n ^ 2) (pow_ne_zero 2 hr)]

/-- Increasing a non-negative refractive index widens the allowed impact-parameter envelope. -/
public theorem radiallyAllowed_mono_index {b r n₁ n₂ : ℚ}
    (hn₁ : 0 ≤ n₁) (hle : n₁ ≤ n₂) (hallow : radiallyAllowed b r n₁) :
    radiallyAllowed b r n₂ := by
  unfold radiallyAllowed at hallow ⊢
  have hsq : n₁ ^ 2 ≤ n₂ ^ 2 := by nlinarith
  exact le_trans hallow hsq

/-- Identical refractive indices produce zero switching contrast. -/
public theorem refractiveContrast_self (n : ℚ) :
    refractiveContrast n n = 0 := by
  unfold refractiveContrast
  ring

/-- Strictly higher positive index produces strictly positive switching contrast. -/
public theorem refractiveContrast_pos_of_lt {nLow nHigh : ℚ}
    (hLow : 0 < nLow) (hlt : nLow < nHigh) :
    0 < refractiveContrast nLow nHigh := by
  unfold refractiveContrast
  have hnum : 0 < nHigh ^ 2 - nLow ^ 2 := by nlinarith
  have hden : 0 < nLow ^ 2 := sq_pos_of_pos hLow
  exact div_pos hnum hden

/-- Epistemic customs gate: conformal ratio invariance sits in `.formal`. -/
public theorem conformal_ratio_formal {Ω : ℚ} (hΩ : Ω ≠ 0) (g₁ g₂ : ℚ) :
    EpistemicDerivation .formal
      (conformalMetric Ω g₁ / conformalMetric Ω g₂ = g₁ / g₂) :=
  EpistemicDerivation.formalProof (conformalMetric_ratio_invariant hΩ g₁ g₂)

/-- Epistemic customs gate: an empirical index-contrast hypothesis lifted through
`refractiveContrast_pos_of_lt` stays quarantined in `.hypothesis`. -/
public theorem refractive_contrast_hypothesis {H : Prop} {nLow nHigh : ℚ}
    (hH : EpistemicDerivation .hypothesis H)
    (hbridge : H → 0 < nLow ∧ nLow < nHigh) :
    EpistemicDerivation .hypothesis (0 < refractiveContrast nLow nHigh) :=
  EpistemicDerivation.liftHypothesis hH fun h =>
    EpistemicDerivation.formalProof (refractiveContrast_pos_of_lt (hbridge h).1 (hbridge h).2)

end ConfEik
