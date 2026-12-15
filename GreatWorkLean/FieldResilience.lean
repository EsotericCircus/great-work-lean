/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Field Resilience, Aggressor Share Transitions, and Diversity vs. Monoculture

Formalizes finite-state and rational models of conflict vs. cooperative coupling:
1. Aggregate coupled-field attrition and below-capacity loss when attrition plus damage exceeds
   cooperative coupling (`conflictValue < capacity`).
2. Individual node share transitions (`s → s'`) under burnt substrate fraction `b`:
   an aggressor strictly loses on the substrate pie iff `b > 1 - s / s'` (`0 < C`, `0 < s'`).
   Includes explicit boundary witnesses showing a small aggressor (`1/8 → 1/2`) profits at
   `70%` burn (`12.5 < 15`) and loses at `80%` burn (`10 < 12.5`), whereas a large incumbent
   (`1/2 → 11/20`) loses once more than `1/11` burns.
3. Coupled multi-node tipping law combining share capture `(s' * (1 - b) - s) * C` with
   coupling severance `2 * β * E` and self-attrition `κ`.
4. Comparative diversity vs. monoculture theorem under any single-vulnerability shock:
   a monoculture with uniform vulnerability loses all modes, whereas a system with at least
   two distinct vulnerability profiles always retains a surviving mode.

## Provenance

Module formalized by Gemini; share-transition (`s → s'`), burn-threshold (`b > 1 - s/s'`),
and comparative monoculture-vs-diversity framing from Claude's review (2026-12-15).
-/

namespace FieldResilience

/-- Aggregate coupled-field budget with positive baseline coupling gain (`0 < couplingGain`)
    and non-negative conflict attrition. -/
public structure CoupledField where
  capacity : ℤ
  couplingGain : ℤ
  attritionCost : ℤ
  h_pos_gain : 0 < couplingGain
  h_nonneg_attrition : 0 ≤ attritionCost

/-- Total field value under zero-attrition cooperation. -/
public def cooperativeValue (F : CoupledField) : ℤ :=
  F.capacity + F.couplingGain

/-- Total field value under active conflict with external substrate damage. -/
public def conflictValue (F : CoupledField) (damage : ℤ) : ℤ :=
  F.capacity + F.couplingGain - F.attritionCost - damage

/-- Any positive attrition with non-negative damage strictly reduces aggregate field value. -/
public theorem attrition_erodes_field_value (F : CoupledField) (damage : ℤ)
    (h_att : 0 < F.attritionCost) (h_dmg : 0 ≤ damage) :
    conflictValue F damage < cooperativeValue F := by
  unfold conflictValue cooperativeValue
  linarith

/-- If attrition plus damage exceeds the cooperative coupling dividend, the field drops strictly
    below its baseline capacity. -/
public theorem below_capacity_when_loss_exceeds_gain (F : CoupledField) (damage : ℤ)
    (h_over : F.couplingGain < F.attritionCost + damage) :
    conflictValue F damage < F.capacity := by
  unfold conflictValue
  linarith

/-- Exact burn-threshold condition for an aggressor moving from share `s` to `s'` when conflict
    burns fraction `b` of substrate `C > 0`: post-conflict share `s' * (1 - b) * C` is strictly
    below `s * C` if and only if `b > 1 - s / s'`. -/
public theorem aggressor_share_net_loss_iff (C s s' b : ℚ)
    (hC : 0 < C) (hs' : 0 < s') :
    s' * (1 - b) * C < s * C ↔ 1 - s / s' < b := by
  have hs'_ne : s' ≠ 0 := ne_of_gt hs'
  have h1 : s' * (1 - b) * C < s * C ↔ s' * (1 - b) < s := by
    constructor
    · intro h
      nlinarith
    · intro h
      exact mul_lt_mul_of_pos_right h hC
  rw [h1]
  constructor
  · intro h
    have hdiv : 1 - b < s / s' := (lt_div_iff₀ hs').mpr (by linarith)
    linarith
  · intro h
    have hdiv : 1 - b < s / s' := by linarith
    have hmul : (1 - b) * s' < s := (lt_div_iff₀ hs').mp hdiv
    linarith

/-- Complementary regime: when `b < 1 - s / s'`, a shrinking pie still yields a net gain for
    the aggressor capturing share `s'`. -/
public theorem aggressor_share_gain_iff (C s s' b : ℚ)
    (hC : 0 < C) (hs' : 0 < s') :
    s * C < s' * (1 - b) * C ↔ b < 1 - s / s' := by
  have h1 : s * C < s' * (1 - b) * C ↔ s < s' * (1 - b) := by
    constructor
    · intro h
      nlinarith
    · intro h
      exact mul_lt_mul_of_pos_right h hC
  rw [h1]
  constructor
  · intro h
    have hdiv : s / s' < 1 - b := (div_lt_iff₀ hs').mpr (by linarith)
    linarith
  · intro h
    have hdiv : s / s' < 1 - b := by linarith
    have hmul : s < (1 - b) * s' := (div_lt_iff₀ hs').mp hdiv
    linarith

/-- Witness: a small aggressor (`1/8 → 1/2`) grabbing half a pie that burns `70%` profits
    (`15 > 12.5`), because `7/10 ≤ 1 - (1/8)/(1/2) = 3/4`. -/
public theorem small_aggressor_profit_witness :
    (1 / 8 : ℚ) * 100 < (1 / 2 : ℚ) * (1 - 7 / 10) * 100 := by
  norm_num

/-- Witness: the same share capture (`1/8 → 1/2`) suffers a strict net loss once `80%` burns
    (`10 < 12.5`), because `4/5 > 3/4`. -/
public theorem small_aggressor_loss_witness :
    (1 / 2 : ℚ) * (1 - 4 / 5) * 100 < (1 / 8 : ℚ) * 100 := by
  norm_num

/-- Witness: a large incumbent (`1/2 → 11/20`) loses once `10%` burns (`49.5 < 50`), because
    `1/10 > 1 - (1/2)/(11/20) = 1/11`. -/
public theorem large_incumbent_loss_witness :
    (11 / 20 : ℚ) * (1 - 1 / 10) * 100 < (1 / 2 : ℚ) * 100 := by
  norm_num

/-- Exact multi-node coupled tipping biconditional over `ℚ`:
    an aggressor moving from share `s` to `s'` on substrate `C` with burnt fraction `b`,
    cooperative coupling payoff `2 * E`, severance fraction `β`, and self-attrition `κ`
    suffers a strict net loss iff `(s' * (1 - b) - s) * C < 2 * β * E + κ`. -/
public theorem multi_node_tipping_iff (C s s' b E β κ : ℚ) :
    s' * (1 - b) * C + (1 - β) * (2 * E) - κ < s * C + 2 * E ↔
      (s' * (1 - b) - s) * C < 2 * β * E + κ := by
  constructor <;> intro h <;> linarith

/-- Multi-node aggressor net loss under the burn-threshold bound `b > 1 - s / s'` together
    with non-negative coupling severance (`0 ≤ β * E`) and non-negative attrition (`0 ≤ κ`). -/
public theorem multi_node_aggressor_net_loss (C s s' b E β κ : ℚ)
    (hC : 0 < C) (hs' : 0 < s')
    (h_burn : 1 - s / s' < b)
    (h_sev : 0 ≤ β * E) (h_kap : 0 ≤ κ) :
    s' * (1 - b) * C + (1 - β) * (2 * E) - κ < s * C + 2 * E := by
  have hsub : s' * (1 - b) * C < s * C :=
    (aggressor_share_net_loss_iff C s s' b hC hs').mpr h_burn
  rw [multi_node_tipping_iff]
  linarith

/-- Direct restatement of `multi_node_tipping_iff.mpr`: whenever coupling severance plus
    self-attrition exceeds any substrate capture delta (`(s' * (1 - b) - s) * C < 2 * β * E + κ`),
    the aggressor suffers a strict net loss. -/
public theorem coupled_multi_node_tipping_net_loss (C s s' b E β κ : ℚ)
    (h_tip : (s' * (1 - b) - s) * C < 2 * β * E + κ) :
    s' * (1 - b) * C + (1 - β) * (2 * E) - κ < s * C + 2 * E :=
  (multi_node_tipping_iff C s s' b E β κ).mpr h_tip

/-- A node system has a surviving mode under a single-target vulnerability shock `target` iff some
    mode carries a vulnerability profile distinct from `target`. -/
public def hasSurvivor {ι V : Type*} (vuln : ι → V) (target : V) : Prop :=
  ∃ i : ι, vuln i ≠ target

/-- In a monoculture where every mode shares the same vulnerability `v₀`, a shock matched to `v₀`
    leaves zero surviving modes. -/
public theorem monoculture_collapses_on_matched_shock {ι V : Type*}
    (vuln : ι → V) (v₀ : V) (h_mono : ∀ i, vuln i = v₀) :
    ¬ hasSurvivor vuln v₀ := by
  intro ⟨i, hi⟩
  exact hi (h_mono i)

/-- In a diverse system containing at least two modes with distinct vulnerability profiles, every
    single-profile shock leaves at least one surviving mode. -/
public theorem diverse_survives_any_single_shock {ι V : Type*}
    (vuln : ι → V) (h_div : ∃ i j : ι, vuln i ≠ vuln j) (target : V) :
    hasSurvivor vuln target := by
  rcases h_div with ⟨i, j, hij⟩
  by_cases hi : vuln i = target
  · refine ⟨j, ?_⟩
    intro hj
    apply hij
    rw [hi, hj]
  · exact ⟨i, hi⟩

/-- Comparative diversity vs. monoculture theorem: against a matched single-profile shock `v₀`,
    a uniform monoculture collapses completely while any system with at least two distinct
    vulnerability profiles retains a surviving mode. -/
public theorem diverse_vs_monoculture_shock {ι₁ ι₂ V : Type*}
    (monoVuln : ι₁ → V) (divVuln : ι₂ → V) (v₀ : V)
    (h_mono : ∀ i, monoVuln i = v₀)
    (h_div : ∃ i j : ι₂, divVuln i ≠ divVuln j) :
    ¬ hasSurvivor monoVuln v₀ ∧ hasSurvivor divVuln v₀ :=
  ⟨monoculture_collapses_on_matched_shock monoVuln v₀ h_mono,
   diverse_survives_any_single_shock divVuln h_div v₀⟩

end FieldResilience
