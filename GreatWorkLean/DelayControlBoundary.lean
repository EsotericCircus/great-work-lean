/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Over-Control Stability Boundaries for Undelayed and One-Step Delayed Linear Feedback

Formalizes exact discrete stability, sign-reversal, period-6 critical oscillation, and blow-up
boundaries for scalar linear feedback without external dynamics imports:
1. **Undelayed proportional control `x ↦ (1 - k) * x`:** exact trajectory `(1 - k)^n * x`,
   strict amplitude contraction iff `0 < k < 2` (`propStep_contraction_iff`), alternating sign
   flip for `1 < k` (`propStep_alternating`), and amplitude blow-up for `2 < k`
   (`propStep_overcontrol_blowup`).
2. **One-step delayed proportional control `(x, y) ↦ (y, y - α * x)`:**
   via the quadratic Schur-Cohn form
   `schurLyap α x y = α * (2 + α + α^2) * x^2 - 4 * α * x * y + 2 * (1 + α) * y^2`,
   proves positive definiteness for every `0 < α` (`schurLyap_pos`), exact single-step difference
   `α * (1 - α) * (2 + α) * (x^2 + y^2)` (`schurLyap_step_sub`), strict contraction throughout
   `0 < α < 1` (`delayStep_strict_descent`), exact quadratic conservation & period-6 orbit at
   critical gain `α = 1` (`delayStep_unit_conserved`, `delayStep_unit_period6`), and strict
   Lyapunov expansion across `1 < α` (`delayStep_overcontrol_grow`).
-/

namespace DelayCtrl

/-- Undelayed proportional feedback step `x ↦ (1 - k) * x`. -/
@[expose] public def propStep (k x : ℝ) : ℝ :=
  (1 - k) * x

/-- Exact `n`-step closed form for `propStep k`. -/
public theorem propStep_iterate (k x : ℝ) (n : ℕ) :
    (propStep k)^[n] x = (1 - k) ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, propStep]
    ring

/-- Undelayed feedback contracts amplitude strictly iff `0 < k < 2`. -/
public theorem propStep_contraction_iff (k : ℝ) :
    |1 - k| < 1 ↔ 0 < k ∧ k < 2 := by
  rw [abs_lt]
  constructor
  · intro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hk₀, hk₂⟩
    exact ⟨by linarith, by linarith⟩

/-- Exceeding unit gain (`1 < k`) reverses state sign on every non-zero step. -/
public theorem propStep_alternating {k x : ℝ} (hk : 1 < k) (hx : x ≠ 0) :
    propStep k x * x < 0 := by
  unfold propStep
  have hmul : propStep k x * x = (1 - k) * x ^ 2 := by
    unfold propStep; ring
  have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hneg : 1 - k < 0 := by linarith
  have hres : (1 - k) * x ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hsq
  linarith

/-- Crossing `2 < k` strictly amplifies state magnitude on every non-zero step. -/
public theorem propStep_overcontrol_blowup {k x : ℝ} (hk : 2 < k) (hx : x ≠ 0) :
    |x| < |propStep k x| := by
  unfold propStep
  rw [abs_mul]
  have habs : 1 < |1 - k| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hxabs : 0 < |x| := abs_pos.mpr hx
  nlinarith

/-- One-step delayed feedback `(x, y) ↦ (y, y - α * x)` (`y_{n+1} = y_n - α y_{n-1}`). -/
@[expose] public def delayStep (α : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.2, s.2 - α * s.1)

/-- Parametric quadratic Schur-Cohn Lyapunov form for `delayStep α`. -/
@[expose] public def schurLyap (α x y : ℝ) : ℝ :=
  α * (2 + α + α ^ 2) * x ^ 2 - 4 * α * x * y + 2 * (1 + α) * y ^ 2

/-- Completion-of-squares identity establishing positive definiteness of `schurLyap α`. -/
public theorem schurLyap_sq_identity (α x y : ℝ) :
    2 * (1 + α) * schurLyap α x y =
      (2 * (1 + α) * y - 2 * α * x) ^ 2 + 2 * α * (2 + α + 2 * α ^ 2 + α ^ 3) * x ^ 2 := by
  unfold schurLyap
  ring

/-- `schurLyap α x y` is strictly positive on every non-zero state whenever `0 < α`. -/
public theorem schurLyap_pos {α x y : ℝ} (hα : 0 < α) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < schurLyap α x y := by
  have hId := schurLyap_sq_identity α x y
  have hDen : 0 < 2 * (1 + α) := by linarith
  have hPosRhs :
      0 < (2 * (1 + α) * y - 2 * α * x) ^ 2 + 2 * α * (2 + α + 2 * α ^ 2 + α ^ 3) * x ^ 2 := by
    rcases hne with hx | hy
    · have h1 : 0 ≤ (2 * (1 + α) * y - 2 * α * x) ^ 2 := sq_nonneg _
      have h2 : 0 < 2 * α * (2 + α + 2 * α ^ 2 + α ^ 3) * x ^ 2 := by positivity
      linarith
    · by_cases hx : x = 0
      · subst hx
        have h1 : 0 < (2 * (1 + α) * y - 2 * α * 0) ^ 2 := by
          refine sq_pos_of_ne_zero ?_
          intro h0
          have hyz : 2 * (1 + α) * y = 0 := by linarith
          rcases mul_eq_zero.mp hyz with h21 | hy0
          · linarith
          · exact hy hy0
        have h2 : 0 ≤ 2 * α * (2 + α + 2 * α ^ 2 + α ^ 3) * 0 ^ 2 := by norm_num
        linarith
      · have h1 : 0 ≤ (2 * (1 + α) * y - 2 * α * x) ^ 2 := sq_nonneg _
        have h2 : 0 < 2 * α * (2 + α + 2 * α ^ 2 + α ^ 3) * x ^ 2 := by positivity
        linarith
  nlinarith

/-- Exact single-step identity for `schurLyap α` under `delayStep α`. -/
public theorem schurLyap_step_sub (α : ℝ) (s : ℝ × ℝ) :
    schurLyap α s.1 s.2 - schurLyap α (delayStep α s).1 (delayStep α s).2 =
      α * (1 - α) * (2 + α) * (s.1 ^ 2 + s.2 ^ 2) := by
  unfold schurLyap delayStep
  ring

private theorem sq_sum_pos {s : ℝ × ℝ} (hne : s.1 ≠ 0 ∨ s.2 ≠ 0) :
    0 < s.1 ^ 2 + s.2 ^ 2 := by
  rcases hne with hx | hy
  · have : 0 < s.1 ^ 2 := sq_pos_of_ne_zero hx
    have : 0 ≤ s.2 ^ 2 := sq_nonneg s.2
    linarith
  · have : 0 ≤ s.1 ^ 2 := sq_nonneg s.1
    have : 0 < s.2 ^ 2 := sq_pos_of_ne_zero hy
    linarith

/-- Delayed proportional control contracts `schurLyap α` strictly for every `0 < α < 1`. -/
public theorem delayStep_strict_descent {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {s : ℝ × ℝ} (hne : s.1 ≠ 0 ∨ s.2 ≠ 0) :
    schurLyap α (delayStep α s).1 (delayStep α s).2 < schurLyap α s.1 s.2 := by
  have hDiff := schurLyap_step_sub α s
  have hSq := sq_sum_pos hne
  have hCoeff : 0 < α * (1 - α) * (2 + α) := by
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 2 + α := by linarith
    positivity
  have hRhs : 0 < α * (1 - α) * (2 + α) * (s.1 ^ 2 + s.2 ^ 2) := mul_pos hCoeff hSq
  linarith

/-- Over-control instability: for `1 < α`, `schurLyap α` strictly expands on non-zero states. -/
public theorem delayStep_overcontrol_grow {α : ℝ} (hα : 1 < α)
    {s : ℝ × ℝ} (hne : s.1 ≠ 0 ∨ s.2 ≠ 0) :
    schurLyap α s.1 s.2 < schurLyap α (delayStep α s).1 (delayStep α s).2 := by
  have hDiff := schurLyap_step_sub α s
  have hSq := sq_sum_pos hne
  have hNeg : α * (1 - α) * (2 + α) < 0 := by
    have h1 : 1 - α < 0 := by linarith
    have h2 : 0 < α * (2 + α) := by nlinarith
    have heq : α * (1 - α) * (2 + α) = α * (2 + α) * (1 - α) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg h2 h1
  have hRhs : α * (1 - α) * (2 + α) * (s.1 ^ 2 + s.2 ^ 2) < 0 := mul_neg_of_neg_of_pos hNeg hSq
  linarith

/-- At critical delay gain `α = 1`, `x^2 - x*y + y^2` is an exact conserved invariant. -/
public theorem delayStep_unit_conserved (s : ℝ × ℝ) :
    (delayStep 1 s).1 ^ 2 - (delayStep 1 s).1 * (delayStep 1 s).2 + (delayStep 1 s).2 ^ 2 =
      s.1 ^ 2 - s.1 * s.2 + s.2 ^ 2 := by
  unfold delayStep
  ring

/-- At critical delay gain `α = 1`, every orbit is periodic of period `6` (neutral oscillation). -/
public theorem delayStep_unit_period6 (s : ℝ × ℝ) :
    (delayStep 1)^[6] s = s := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, delayStep]
  ext <;> ring

end DelayCtrl
