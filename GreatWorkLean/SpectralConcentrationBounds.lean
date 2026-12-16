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
import Mathlib.Tactic.Ring

/-!
# Spectral Energy Concentration and Leakage Exchange Bounds

Formalizes exact rational energy-concentration invariants for a two-region spectral energy split
`eIn + eOut` (in-band energy `eIn ≥ 0`, out-of-band leakage `eOut ≥ 0`, `0 < eIn + eOut`):
1. **Concentration & Leakage Partition (`concRatio`, `leakRatio`):**
   Boundedness `0 ≤ concRatio ≤ 1` (`concRatio_nonneg`, `concRatio_le_one`), exact conservation
   `concRatio + leakRatio = 1` (`concRatio_add_leakRatio`), and boundary extremes
   (`concRatio_zero_leak`, `concRatio_zero_in`).
2. **Exact Four-Fifths Concentration Threshold (`concRatio_ge_four_fifths_iff`,
   `leakRatio_le_one_fifth_of_conc`):**
   Proves the exact algebraic equivalence `4 / 5 ≤ concRatio eIn eOut ↔ 4 * eOut ≤ eIn` and
   deduces `leakRatio eIn eOut ≤ 1 / 5` (matching the `λ₀ = 0.8` spectral concentration floor).
3. **Energy-Transfer Monotonicity (`concRatio_mono_transfer`):**
   Transferring energy `Δ ≥ 0` from out-of-band to in-band strictly preserves total energy and
   monotonically raises concentration.
4. **Scale Invariance (`concRatio_scale_invariant`):**
   Multiplying both `eIn` and `eOut` by any `c > 0` leaves `concRatio` unchanged.
5. **Epistemic Customs Gate (`EpistemicLedger`):**
   Places the exact `4 / 5` equivalence in `.formal` while quarantining empirical filter-design
   hypotheses in `.hypothesis` via `EpistemicDerivation.liftHypothesis`.
-/

namespace SpecConc

/-- In-band spectral energy concentration ratio `eIn / (eIn + eOut)`. -/
@[expose] public def concRatio (eIn eOut : ℚ) : ℚ :=
  eIn / (eIn + eOut)

/-- Out-of-band spectral energy leakage ratio `eOut / (eIn + eOut)`. -/
@[expose] public def leakRatio (eIn eOut : ℚ) : ℚ :=
  eOut / (eIn + eOut)

/-- Concentration ratio is non-negative when `0 ≤ eIn` and `0 < eIn + eOut`. -/
public theorem concRatio_nonneg {eIn eOut : ℚ}
    (hIn : 0 ≤ eIn) (hTot : 0 < eIn + eOut) :
    0 ≤ concRatio eIn eOut :=
  div_nonneg hIn (le_of_lt hTot)

/-- Concentration ratio is bounded above by `1` when `0 ≤ eOut` and `0 < eIn + eOut`. -/
public theorem concRatio_le_one {eIn eOut : ℚ}
    (hOut : 0 ≤ eOut) (hTot : 0 < eIn + eOut) :
    concRatio eIn eOut ≤ 1 := by
  unfold concRatio
  rw [div_le_iff₀ hTot]
  linarith

/-- Exact energy partition: `concRatio + leakRatio = 1` whenever `eIn + eOut ≠ 0`. -/
public theorem concRatio_add_leakRatio {eIn eOut : ℚ} (hTot : eIn + eOut ≠ 0) :
    concRatio eIn eOut + leakRatio eIn eOut = 1 := by
  unfold concRatio leakRatio
  rw [← add_div, div_self hTot]

/-- Zero out-of-band leakage yields unit concentration for `eIn ≠ 0`. -/
public theorem concRatio_zero_leak {eIn : ℚ} (hIn : eIn ≠ 0) :
    concRatio eIn 0 = 1 := by
  unfold concRatio
  rw [add_zero, div_self hIn]

/-- Zero in-band energy yields zero concentration. -/
public theorem concRatio_zero_in (eOut : ℚ) :
    concRatio 0 eOut = 0 := by
  unfold concRatio
  simp

/-- Exact `4 / 5` concentration floor equivalence:
`4 / 5 ≤ concRatio eIn eOut ↔ 4 * eOut ≤ eIn` whenever `0 < eIn + eOut`. -/
public theorem concRatio_ge_four_fifths_iff {eIn eOut : ℚ} (hTot : 0 < eIn + eOut) :
    (4 : ℚ) / 5 ≤ concRatio eIn eOut ↔ 4 * eOut ≤ eIn := by
  unfold concRatio
  rw [le_div_iff₀ hTot]
  constructor <;> intro h <;> linarith

/-- Reaching the `4 / 5` concentration floor caps out-of-band leakage at `1 / 5`. -/
public theorem leakRatio_le_one_fifth_of_conc {eIn eOut : ℚ}
    (hTot : 0 < eIn + eOut) (hConc : (4 : ℚ) / 5 ≤ concRatio eIn eOut) :
    leakRatio eIn eOut ≤ (1 : ℚ) / 5 := by
  have hsum := concRatio_add_leakRatio (ne_of_gt hTot)
  linarith

/-- Transferring energy `Δ ≥ 0` from out-of-band to in-band raises `concRatio` monotonically. -/
public theorem concRatio_mono_transfer {eIn eOut Δ : ℚ}
    (hΔ : 0 ≤ Δ) (hTot : 0 < eIn + eOut) :
    concRatio eIn eOut ≤ concRatio (eIn + Δ) (eOut - Δ) := by
  unfold concRatio
  have hEq : (eIn + Δ) + (eOut - Δ) = eIn + eOut := by ring
  rw [hEq]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hTot)

/-- Concentration ratio is invariant under uniform positive power rescaling `c > 0`. -/
public theorem concRatio_scale_invariant {c : ℚ} (hc : c ≠ 0) (eIn eOut : ℚ) :
    concRatio (c * eIn) (c * eOut) = concRatio eIn eOut := by
  unfold concRatio
  rw [← mul_add, mul_div_mul_left eIn (eIn + eOut) hc]

/-- Epistemic customs gate: the `4 / 5` concentration-leakage equivalence sits in `.formal`. -/
public theorem four_fifths_floor_formal {eIn eOut : ℚ} (hTot : 0 < eIn + eOut) :
    EpistemicDerivation .formal ((4 : ℚ) / 5 ≤ concRatio eIn eOut ↔ 4 * eOut ≤ eIn) :=
  EpistemicDerivation.formalProof (concRatio_ge_four_fifths_iff hTot)

/-- Epistemic customs gate: an empirical filter measurement lifted through the `1 / 5` leakage
bound stays quarantined in `.hypothesis`. -/
public theorem empirical_leakage_cap_hypothesis {H : Prop} {eIn eOut : ℚ}
    (hH : EpistemicDerivation .hypothesis H)
    (hbridge : H → 0 < eIn + eOut ∧ (4 : ℚ) / 5 ≤ concRatio eIn eOut) :
    EpistemicDerivation .hypothesis (leakRatio eIn eOut ≤ (1 : ℚ) / 5) :=
  EpistemicDerivation.liftHypothesis hH fun h =>
    EpistemicDerivation.formalProof (leakRatio_le_one_fifth_of_conc (hbridge h).1 (hbridge h).2)

end SpecConc
