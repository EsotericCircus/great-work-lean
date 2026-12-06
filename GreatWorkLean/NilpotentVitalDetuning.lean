/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nilpotent Second-Order Exceptional Point, Rational Sin-Cos Peak, and Bounded Reflection

Formalizes the algebraic and geometric structure of an antisymmetric 2-mode system near a
second-order exceptional point (EP2):
1. Pure symmetry produces a rank-1 nilpotent matrix `A` with `A² = 0`, collapsing the kernel
   to the diagonal ray `v 0 = v 1` and yielding `(I + t A)(I - t A) = I`.
2. Parameters `D > 0` and `dG` induce an exact partition of unity
   `D² / (D² + dG²) + dG² / (D² + dG²) = 1`.
3. The cross-ratio `I(D, dG) = (D * dG) / (D² + dG²)` vanishes at `dG = 0`, satisfies
   `I(D, dG) ≤ 1 / 2` everywhere, and for `D > 0` attains `1 / 2` if and only if `dG = D`
   (matching the trigonometric identity `sin θ * cos θ = (1 / 2) * sin (2 θ) ≤ 1 / 2`, which
   attains `1 / 2` at `θ = π / 4`).
4. Constant drift `L * (dG / D)` exceeds any half-width `W / 2` for sufficiently large `L`,
   whereas a boundary chirality-flip step keeps trajectories bounded within `thresh + step` when
   started inside `|y| ≤ thresh + step` with `0 ≤ step ≤ thresh`.
-/

/-- Canonical `2 × 2` nilpotent EP2 matrix `![![-a, a], ![-a, a]]`. -/
public def ep2Mat (a : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![-a, a], ![-a, a]]

/-- `2 × 2` matrix multiplication on `Fin 2 → Fin 2 → ℝ`. -/
public def mat2Mul (A B : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  A i 0 * B 0 j + A i 1 * B 1 j

/-- `2 × 2` matrix-vector product on `Fin 2 → ℝ`. -/
public def mat2Vec (A : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  A i 0 * v 0 + A i 1 * v 1

/-- The EP2 matrix satisfies `A² = 0` for all `a : ℝ`. -/
public theorem ep2Mat_sq_zero (a : ℝ) :
    mat2Mul (ep2Mat a) (ep2Mat a) = fun _ _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2Mul, ep2Mat]

/-- For `a ≠ 0`, the kernel of `ep2Mat a` collapses to the diagonal ray `v 0 = v 1`. -/
public theorem ep2Mat_kernel_collapse {a : ℝ} (ha : a ≠ 0) (v : Fin 2 → ℝ)
    (hv : mat2Vec (ep2Mat a) v = fun _ => 0) : v 0 = v 1 := by
  have h0 : mat2Vec (ep2Mat a) v 0 = 0 := congrFun hv 0
  simp only [mat2Vec, ep2Mat, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  have hdiff : a * (v 1 - v 0) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hzero | hsub
  · exact absurd hzero ha
  · linarith

/-- Truncated nilpotent exponential `(I + t A)(I - t A) = I` for `A = ep2Mat a`. -/
public theorem ep2Mat_exp_inverse (a t : ℝ) :
    mat2Mul
      (fun i j => (if i = j then (1 : ℝ) else 0) + t * ep2Mat a i j)
      (fun i j => (if i = j then (1 : ℝ) else 0) - t * ep2Mat a i j) =
      fun i j => if i = j then (1 : ℝ) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2Mul, ep2Mat] <;> ring

/-- Grounding (prior coherence) fraction `D² / (D² + dG²)`. -/
public noncomputable def groundingFraction (D dG : ℝ) : ℝ :=
  D ^ 2 / (D ^ 2 + dG ^ 2)

/-- Exploration (transverse variance) fraction `dG² / (D² + dG²)`. -/
public noncomputable def explorationFraction (D dG : ℝ) : ℝ :=
  dG ^ 2 / (D ^ 2 + dG ^ 2)

/-- Innovation functional `I(D, dG) = (D * dG) / (D² + dG²)`. -/
public noncomputable def innovationCapacity (D dG : ℝ) : ℝ :=
  (D * dG) / (D ^ 2 + dG ^ 2)

/-- Exact partition of unity `groundingFraction + explorationFraction = 1` for `D > 0`. -/
public theorem hodge_partition_sum_one {D : ℝ} (hD : 0 < D) (dG : ℝ) :
    groundingFraction D dG + explorationFraction D dG = 1 := by
  unfold groundingFraction explorationFraction
  have hden : 0 < D ^ 2 + dG ^ 2 := by positivity
  have hne : D ^ 2 + dG ^ 2 ≠ 0 := ne_of_gt hden
  field_simp [hne]

/-- Zero detuning (`dG = 0`) locks innovation capacity at `0`. -/
public theorem innovationCapacity_zero (D : ℝ) :
    innovationCapacity D 0 = 0 := by
  simp [innovationCapacity]

/-- Innovation capacity is bounded above by `1 / 2` everywhere. -/
public theorem innovationCapacity_le_half (D dG : ℝ) :
    innovationCapacity D dG ≤ 1 / 2 := by
  unfold innovationCapacity
  by_cases h : D ^ 2 + dG ^ 2 = 0
  · rw [h, div_zero]
    norm_num
  · have hpos : 0 < D ^ 2 + dG ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_iff₀ hpos]
    have hsq : 0 ≤ (D - dG) ^ 2 := sq_nonneg (D - dG)
    linarith

/-- For `D > 0`, peak innovation `1 / 2` is attained if and only if `dG = D`. -/
public theorem innovationCapacity_eq_half_iff {D dG : ℝ} (hD : 0 < D) :
    innovationCapacity D dG = 1 / 2 ↔ dG = D := by
  unfold innovationCapacity
  have hpos : 0 < D ^ 2 + dG ^ 2 := by positivity
  have hne : D ^ 2 + dG ^ 2 ≠ 0 := ne_of_gt hpos
  rw [div_eq_iff hne]
  constructor
  · intro heq
    have hsq : (D - dG) ^ 2 = 0 := by linarith
    have hsub : D - dG = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hdG
    subst hdG
    ring

/-- Trigonometric innovation identity `sin θ * cos θ = (1 / 2) * sin (2 * θ)`. -/
public theorem innovationCapacity_trig_eq (θ : ℝ) :
    Real.sin θ * Real.cos θ = (1 / 2) * Real.sin (2 * θ) := by
  rw [Real.sin_two_mul]
  ring

/-- Trigonometric innovation capacity never exceeds `1 / 2` and attains `1 / 2` at `π / 4`. -/
public theorem innovationCapacity_trig_le_half (θ : ℝ) :
    Real.sin θ * Real.cos θ ≤ 1 / 2 := by
  rw [innovationCapacity_trig_eq]
  have h := Real.sin_le_one (2 * θ)
  linarith

public theorem innovationCapacity_trig_at_pi_div_four :
    Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
  rw [innovationCapacity_trig_eq]
  have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.sin_pi_div_two]
  ring

/-- Secular transverse drift along longitudinal distance `L` under unmonitored detuning `dG`. -/
public noncomputable def driftDisplacement (D dG L : ℝ) : ℝ :=
  L * (dG / D)

/-- Any positive unmonitored detuning breaches corridor half-width `W / 2` for large `L`. -/
public theorem unobserved_drift_breaches_wall {D dG W L : ℝ}
    (hD : 0 < D) (hdG : 0 < dG) (hL : (W / 2) * (D / dG) < L) :
    W / 2 < driftDisplacement D dG L := by
  unfold driftDisplacement
  have hratio : 0 < dG / D := div_pos hdG hD
  have hmul : ((W / 2) * (D / dG)) * (dG / D) < L * (dG / D) :=
    mul_lt_mul_of_pos_right hL hratio
  have hDne : D ≠ 0 := ne_of_gt hD
  have hdGne : dG ≠ 0 := ne_of_gt hdG
  have hcancel : ((W / 2) * (D / dG)) * (dG / D) = W / 2 := by
    field_simp [hDne, hdGne]
  linarith

/-- One-step boundary chirality-reflection update with threshold `thresh` and step `step`. -/
public noncomputable def observerReflectedStep (thresh y step : ℝ) : ℝ :=
  if thresh < |y| then y - (if 0 ≤ y then step else -step) else y + step

/-- Bounded corridor invariance: starting inside `[-(thresh + step), thresh + step]` with
`0 ≤ step ≤ thresh` preserves the corridor `|y'| ≤ thresh + step`. -/
public theorem observerReflectedStep_bounded {thresh y step : ℝ}
    (hstep0 : 0 ≤ step) (hstep : step ≤ thresh) (hy : |y| ≤ thresh + step) :
    |observerReflectedStep thresh y step| ≤ thresh + step := by
  unfold observerReflectedStep
  split_ifs with hgt hnonneg
  · have hypos : thresh < y := by
      rwa [abs_of_nonneg hnonneg] at hgt
    have hyupper : y ≤ thresh + step := (abs_le.mp hy).2
    rw [abs_le]
    constructor <;> linarith
  · have hneg : y < 0 := lt_of_not_ge hnonneg
    have hyneg : thresh < -y := by
      rwa [abs_of_neg hneg] at hgt
    have hylower : -(thresh + step) ≤ y := (abs_le.mp hy).1
    rw [abs_le]
    constructor <;> linarith
  · have hle : |y| ≤ thresh := le_of_not_gt hgt
    have hbounds := abs_le.mp hle
    rw [abs_le]
    constructor <;> linarith

/-- Opposite-sign detuning (`dG = -D`, `D ≠ 0`) attains the symmetric negative extremum
`-(1 / 2)`. -/
public theorem innovationCapacity_neg_self {D : ℝ} (hD : D ≠ 0) :
    innovationCapacity D (-D) = -(1 / 2) := by
  unfold innovationCapacity
  have hsq : D ^ 2 ≠ 0 := by
    intro h0
    exact hD (sq_eq_zero_iff.mp h0)
  have hpos : D ^ 2 + (-D) ^ 2 ≠ 0 := by
    have hnonneg : 0 ≤ D ^ 2 := sq_nonneg D
    have hpos' : 0 < D ^ 2 := lt_of_le_of_ne hnonneg (Ne.symm hsq)
    have hneg_nonneg : 0 ≤ (-D) ^ 2 := sq_nonneg (-D)
    linarith
  field_simp [hpos]
  ring
