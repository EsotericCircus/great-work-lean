/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Toolchain Smoke Test (Checkpoint 1)

Minimal verification lemmas confirming Lean 4 + Mathlib compilation and axiom hygiene.
-/

namespace GreatWorkLean.SmokeTest

public theorem partition_of_unity_two (p : ℝ) : p + (1 - p) = 1 := by
  ring

public theorem linear_nonneg_combination {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ a * x + b * y := by
  positivity

public theorem complex_structure_sq_neg_one {R : Type*} [Ring R] (J x : R)
    (hJ : J * J = -1) : J * (J * x) = -x := by
  calc
    J * (J * x) = (J * J) * x := by rw [mul_assoc]
    _ = (-1) * x := by rw [hJ]
    _ = -x := by simp

public theorem rational_norm_pos : (0 : ℚ) < (72 / 100 : ℚ) ^ 2 + (2 / 100 : ℚ) ^ 2 := by
  norm_num

end GreatWorkLean.SmokeTest
