/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Viability Barrier Boundaries, Discrete Overshoot, and Variety Surplus

Formalizes 4-channel viability constraints, logarithmic barrier geometry, contractive vs.
discrete-step boundary crossing, and Ashby-style variety surplus:
1. Strict 4-channel viability (`Φ k < 0`) implies viability (`Φ k ≤ 0`), and a single positive
   breach refutes `IsViable4 Φ`.
2. The logarithmic barrier `-Real.log (-φ)` is strictly monotone on `(-∞, 0)` and unbounded
   above as `φ → 0⁻`.
3. Unclamped discrete steps can jump across the `φ = 0` boundary, whereas a contractive step
   `Δ ≤ η * (-φ)` (`0 ≤ η < 1`) preserves strict viability `φ + Δ ≤ (1 - η) * φ < 0`.
4. Variety surplus `Hxi - Hu - ∑ j, cap j` is non-positive iff aggregate capacity plus
   control variety covers disturbance `Hxi`.
5. Classical `-ln(-φ)` is partial (defined only on `φ < 0`), whereas Mathlib defines totalized
   `Real.log x` via `|x|` with `Real.log 0 = 0`. Evaluating `logBarrier` without enforcing `φ < 0`
   maps the `φ = 0` singularity to `0` (`= logBarrier (-1)`) and mirrors violated states `+φ`
   onto safe interior states `-φ`.
-/

/-- Four-channel viability predicate (`Φ k ≤ 0` for all `k : Fin 4`). -/
public def IsViable4 (Φ : Fin 4 → ℝ) : Prop :=
  ∀ k, Φ k ≤ 0

/-- Strict four-channel viability predicate (`Φ k < 0` for all `k : Fin 4`). -/
public def IsStrictlyViable4 (Φ : Fin 4 → ℝ) : Prop :=
  ∀ k, Φ k < 0

/-- Logarithmic barrier function `-Real.log (-φ)` on the strictly viable half-line `φ < 0`. -/
public noncomputable def logBarrier (φ : ℝ) : ℝ :=
  -Real.log (-φ)

/-- Strict viability implies viability. -/
public theorem strictlyViable_implies_viable {Φ : Fin 4 → ℝ}
    (h : IsStrictlyViable4 Φ) : IsViable4 Φ :=
  fun k => le_of_lt (h k)

/-- A single positive coordinate refutes 4-channel viability. -/
public theorem not_isViable4_of_single_breach {Φ : Fin 4 → ℝ}
    (k : Fin 4) (hk : 0 < Φ k) : ¬ IsViable4 Φ := by
  intro h
  have hle := h k
  linarith

/-- `logBarrier` is strictly increasing on `(-∞, 0)`. -/
public theorem logBarrier_strictMonoOn {φ₁ φ₂ : ℝ}
    (h12 : φ₁ < φ₂) (h2 : φ₂ < 0) : logBarrier φ₁ < logBarrier φ₂ := by
  unfold logBarrier
  have hneg2 : 0 < -φ₂ := by linarith
  have hneg1 : 0 < -φ₁ := by linarith
  have hlt : -φ₂ < -φ₁ := by linarith
  have hlog : Real.log (-φ₂) < Real.log (-φ₁) :=
    (Real.log_lt_log_iff hneg2 hneg1).mpr hlt
  linarith

/-- `logBarrier` is unbounded above as `φ → 0⁻`. -/
public theorem logBarrier_unbounded_above (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ℝ, -δ < φ → φ < 0 → M < logBarrier φ := by
  refine ⟨Real.exp (-M), Real.exp_pos (-M), ?_⟩
  intro φ hlo hhi
  unfold logBarrier
  have hneg : 0 < -φ := by linarith
  have hlt : -φ < Real.exp (-M) := by linarith
  have hlog : Real.log (-φ) < Real.log (Real.exp (-M)) :=
    (Real.log_lt_log_iff hneg (Real.exp_pos (-M))).mpr hlt
  rw [Real.log_exp] at hlog
  linarith

/-- Explicit rational witnesses showing unclamped discrete steps overshooting
the `0` barrier. -/
public theorem discrete_step_overshoots_barrier :
    ((-1 / 4 : ℚ) < 0 ∧ (0 : ℚ) < (-1 / 4 : ℚ) + 1 / 2) ∧
      ((-1 / 10 : ℚ) < 0 ∧ (0 : ℚ) < (-1 / 10 : ℚ) + 1 / 5) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- A contractive step `Δ ≤ η * (-φ)` with `0 ≤ η < 1` preserves strict viability `φ < 0`. -/
public theorem contractive_step_preserves_strict_viability {φ Δ η : ℝ}
    (hφ : φ < 0) (_hη0 : 0 ≤ η) (hη1 : η < 1) (hΔ : Δ ≤ η * (-φ)) :
    φ + Δ ≤ (1 - η) * φ ∧ (1 - η) * φ < 0 := by
  constructor
  · have hid : φ + η * (-φ) = (1 - η) * φ := by ring
    linarith
  · have h1 : 0 < 1 - η := by linarith
    have h2 : 0 < -φ := by linarith
    have hprod : 0 < (1 - η) * (-φ) := mul_pos h1 h2
    have hid : (1 - η) * (-φ) = -((1 - η) * φ) := by ring
    linarith

/-- Ashby variety surplus `Hxi - Hu - ∑ j, cap j`. -/
public def varietySurplus {m : ℕ} (Hxi Hu : ℝ) (cap : Fin m → ℝ) : ℝ :=
  Hxi - Hu - ∑ j : Fin m, cap j

/-- Variety surplus is non-positive iff `Hxi ≤ Hu + ∑ j, cap j`. -/
public theorem varietySurplus_le_zero_iff {m : ℕ} (Hxi Hu : ℝ) (cap : Fin m → ℝ) :
    varietySurplus Hxi Hu cap ≤ 0 ↔ Hxi ≤ Hu + ∑ j : Fin m, cap j := by
  unfold varietySurplus
  constructor <;> intro h <;> linarith

/-- Strictly positive variety surplus whenever disturbance exceeds `Hu + ∑ j, cap j`. -/
public theorem varietySurplus_pos_of_deficit {m : ℕ} {Hxi Hu : ℝ} {cap : Fin m → ℝ}
    (h : Hu + ∑ j : Fin m, cap j < Hxi) :
    0 < varietySurplus Hxi Hu cap := by
  unfold varietySurplus
  linarith

/-- Totalization artifact at the boundary: because Mathlib sets `Real.log 0 = 0`, unguarded
`logBarrier 0` evaluates to `0` (matching safe interior `logBarrier (-1) = 0`), even though
classical `-ln(-φ)` diverges as `φ → 0⁻`. -/
public theorem logBarrier_zero_and_neg_one :
    logBarrier 0 = 0 ∧ logBarrier (-1) = 0 := by
  unfold logBarrier
  simp

/-- Totalization parity of unguarded `logBarrier`: because Mathlib defines `Real.log x` via `|x|`,
`logBarrier (-φ) = logBarrier φ` for all `φ : ℝ` (whereas classical `-ln(-φ)` is undefined on
`φ ≥ 0`). -/
public theorem logBarrier_neg_eq (φ : ℝ) : logBarrier (-φ) = logBarrier φ := by
  unfold logBarrier
  rw [neg_neg, Real.log_neg_eq_log]

/-- Mirror blind-spot witness for unguarded/totalized `logBarrier` (or `abs`-wrapped software):
after overshooting from `-(1 / 4)` to `1 / 4`, the unguarded expression returns the identical
finite value without signaling a breach. -/
public theorem logBarrier_overshoot_mirror_witness :
    logBarrier (1 / 4) = logBarrier (-(1 / 4)) := by
  have h := logBarrier_neg_eq (-1 / 4 : ℝ)
  norm_num at h
  exact h
