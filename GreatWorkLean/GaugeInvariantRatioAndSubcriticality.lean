/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Gauge Invariance, Dimensionless Ratio Splits, and Subcritical Froude Bounds

Formalizes three exact rational invariants for discrete holonomy and shallow-water wave tests:
1. **Closed-Loop Discrete Gauge Invariance (`sum_gauge_coboundary_zero`,
   `loop_holonomy_gauge_invariant`):**
   For any bijection `σ : Fin n ≃ Fin n` (including cyclic shifts), any discrete coboundary
   `φ (σ i) - φ i` sums identically to `0`, leaving closed-loop holonomy `∑ A i` strictly
   invariant under additive gauge transforms `A i ↦ A i + (φ (σ i) - φ i)`.
2. **Coordinate Scale Drift vs. Intrinsic Dimensionless Ratios (`scale_ratio_invariant`,
   `invariant_split_ratio_two`):**
   Proves `(s * x) / (s * y) = x / y` for any nonzero coordinate rescaling `s`, and proves the
   exact `2 : 1` intrinsic ratio `(8 / p) / (4 / p) = 2` for any nonzero `p`.
3. **Subcritical Shallow-Water Froude Gate (`froudeSq`, `subcritical_iff`,
   `protocol_froude_subcritical`):**
   Proves `v^2 / (g * h) < 1 ↔ v^2 < g * h` for `0 < g * h` and verifies exact subcriticality
   of the rational witness `Fr = 6 / 100` (`Fr^2 = 9 / 2500 < 1`).
4. **Epistemic Customs Gate (`EpistemicLedger`):**
   Places closed-loop holonomy gauge invariance in `.formal` while quarantining empirical
   shallow-water flow hypotheses in `.hypothesis` via `EpistemicDerivation.liftHypothesis`.
-/

namespace GaugeRatio

/-- Closed-loop holonomy sum `∑ i, A i` over a finite discrete loop `Fin n`. -/
@[expose] public def loopHolonomy {n : ℕ} (A : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, A i

/-- Discrete additive gauge transform `A' i = A i + (φ (σ i) - φ i)` along bijection `σ`. -/
@[expose] public def gaugeShift {n : ℕ} (σ : Fin n ≃ Fin n) (A φ : Fin n → ℚ) (i : Fin n) : ℚ :=
  A i + (φ (σ i) - φ i)

/-- Squared Froude number `v^2 / (g * h)` for flow speed `v`, gravity `g`, and depth `h`. -/
@[expose] public def froudeSq (v g h : ℚ) : ℚ :=
  v ^ 2 / (g * h)

/-- Any discrete coboundary `φ (σ i) - φ i` along a bijection `σ : Fin n ≃ Fin n` sums to `0`. -/
public theorem sum_gauge_coboundary_zero {n : ℕ} (σ : Fin n ≃ Fin n) (φ : Fin n → ℚ) :
    ∑ i : Fin n, (φ (σ i) - φ i) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hperm : ∑ i : Fin n, φ (σ i) = ∑ i : Fin n, φ i :=
    Finset.sum_equiv σ (fun _ => by simp) (fun _ _ => rfl)
  rw [hperm, sub_self]

/-- Exact discrete gauge invariance: adding any coboundary `φ (σ i) - φ i` preserves closed-loop
holonomy identically. -/
public theorem loop_holonomy_gauge_invariant {n : ℕ} (σ : Fin n ≃ Fin n) (A φ : Fin n → ℚ) :
    loopHolonomy (gaugeShift σ A φ) = loopHolonomy A := by
  unfold loopHolonomy gaugeShift
  rw [Finset.sum_add_distrib, sum_gauge_coboundary_zero σ φ, add_zero]

/-- Zero-potential gauge shift is the identity on holonomy. -/
public theorem loop_holonomy_zero_gauge {n : ℕ} (σ : Fin n ≃ Fin n) (A : Fin n → ℚ) :
    loopHolonomy (gaugeShift σ A (fun _ => 0)) = loopHolonomy A :=
  loop_holonomy_gauge_invariant σ A (fun _ => 0)

/-- Dimensionless ratio invariance under nonzero coordinate scale drift `s ≠ 0`. -/
public theorem scale_ratio_invariant {s : ℚ} (hs : s ≠ 0) (x y : ℚ) :
    (s * x) / (s * y) = x / y :=
  mul_div_mul_left x y hs

/-- Exact `2 : 1` intrinsic ratio split: `(8 / p) / (4 / p) = 2` for any `p ≠ 0`. -/
public theorem invariant_split_ratio_two {p : ℚ} (hp : p ≠ 0) :
    ((8 : ℚ) / p) / ((4 : ℚ) / p) = 2 := by
  have h1 : ((8 : ℚ) / p) = 2 * ((4 : ℚ) / p) := by ring
  have hne : (4 : ℚ) / p ≠ 0 := div_ne_zero (by norm_num) hp
  rw [h1, mul_div_cancel_right₀ 2 hne]

/-- Squared Froude number is non-negative whenever `0 < g * h`. -/
public theorem froudeSq_nonneg {v g h : ℚ} (hgh : 0 < g * h) :
    0 ≤ froudeSq v g h :=
  div_nonneg (sq_nonneg v) (le_of_lt hgh)

/-- Subcriticality equivalence: `froudeSq v g h < 1 ↔ v^2 < g * h` for `0 < g * h`. -/
public theorem subcritical_iff {v g h : ℚ} (hgh : 0 < g * h) :
    froudeSq v g h < 1 ↔ v ^ 2 < g * h := by
  unfold froudeSq
  rw [div_lt_iff₀ hgh, one_mul]

/-- Exact rational witness: `Fr = 6 / 100` satisfies `Fr^2 = 9 / 2500 < 1`. -/
public theorem protocol_froude_subcritical :
    ((6 : ℚ) / 100) ^ 2 = 9 / 2500 ∧ ((6 : ℚ) / 100) ^ 2 < 1 := by
  constructor <;> norm_num

/-- Epistemic customs gate: closed-loop holonomy gauge invariance sits in `.formal`. -/
public theorem holonomy_gauge_formal {n : ℕ} (σ : Fin n ≃ Fin n) (A φ : Fin n → ℚ) :
    EpistemicDerivation .formal (loopHolonomy (gaugeShift σ A φ) = loopHolonomy A) :=
  EpistemicDerivation.formalProof (loop_holonomy_gauge_invariant σ A φ)

/-- Epistemic customs gate: an empirical shallow-water flow hypothesis lifted through
`subcritical_iff` remains quarantined in `.hypothesis`. -/
public theorem empirical_subcritical_hypothesis {H : Prop} {v g h : ℚ}
    (hH : EpistemicDerivation .hypothesis H)
    (hbridge : H → 0 < g * h ∧ v ^ 2 < g * h) :
    EpistemicDerivation .hypothesis (froudeSq v g h < 1) :=
  EpistemicDerivation.liftHypothesis hH fun h' =>
    EpistemicDerivation.formalProof ((subcritical_iff (hbridge h').1).mpr (hbridge h').2)

end GaugeRatio
