/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.NivenCosineTheorem
public import Mathlib.NumberTheory.Niven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Niven's Theorem for Rational Sines (`[FORMAL]`)

Extends `GreatWorkLean.NivenCosineTheorem` (`OPEN_PROBLEMS.md` Item #2) to `Real.sin`:
using `sin (j * π / n) = cos ((n - 2 * j) * π / (2 * n))`, any rational value
`sin (j * π / n) = q` forces `q ∈ {-1, -1/2, 0, 1/2, 1}`.

Also derives strict-monotonicity irrationality witnesses for `sin (π / 5)` and `sin (π / 12)`
plus a five-value realization table and `.formal` ledger gate.
-/

namespace NivenSin

/-- Angle-shift identity expressing `sin (j * π / n)` as a rational multiple cosine. -/
public theorem sin_eq_cos_shifted (j : ℤ) (n : ℕ) (hn : 0 < n) :
    Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) =
      Real.cos ((((n : ℤ) - 2 * j : ℤ) : ℝ) * Real.pi / ((2 * n : ℕ) : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.cos_pi_div_two_sub]
  congr 1
  push_cast
  field_simp [hn0]

/-- Niven's theorem for `Real.sin`: if `sin (j * π / n) = q` (`q : ℚ`, `0 < n`),
then `q ∈ {-1, -1/2, 0, 1/2, 1}`. -/
public theorem niven_sine_thm (j : ℤ) (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq : Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) :
    q = -1 ∨ q = -1 / 2 ∨ q = 0 ∨ q = 1 / 2 ∨ q = 1 := by
  rw [sin_eq_cos_shifted j n hn] at hq
  exact NivenCos.niven_cosine_thm ((n : ℤ) - 2 * j) (2 * n) (by omega) q hq

/-- Irrationality corollary: `sin (π / 5) ∉ ℚ` (`1/2 < sin (π / 5) < 1`). -/
public theorem niven_sin_pi_fifth_irrat :
    ¬ ∃ q : ℚ, Real.sin (Real.pi / 5) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hangle : Real.sin ((1 : ℤ) * Real.pi / (5 : ℕ)) = (q : ℝ) := by
    simpa using hq
  have hfive := niven_sine_thm 1 5 (by omega) q hangle
  have hlt1 : Real.sin (Real.pi / 6) < Real.sin (Real.pi / 5) := by
    apply Real.strictMonoOn_sin
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hlt2 : Real.sin (Real.pi / 5) < Real.sin (Real.pi / 2) := by
    apply Real.strictMonoOn_sin
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  rw [Real.sin_pi_div_six] at hlt1
  rw [Real.sin_pi_div_two] at hlt2
  rw [hq] at hlt1 hlt2
  rcases hfive with rfl | rfl | rfl | rfl | rfl <;>
    (push_cast at hlt1 hlt2; linarith)

/-- Irrationality corollary: `sin (π / 12) ∉ ℚ` (`0 < sin (π / 12) < 1/2`). -/
public theorem niven_sin_pi_twelfth_irrat :
    ¬ ∃ q : ℚ, Real.sin (Real.pi / 12) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hangle : Real.sin ((1 : ℤ) * Real.pi / (12 : ℕ)) = (q : ℝ) := by
    simpa using hq
  have hfive := niven_sine_thm 1 12 (by omega) q hangle
  have hlt1 : Real.sin 0 < Real.sin (Real.pi / 12) := by
    apply Real.strictMonoOn_sin
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · positivity
  have hlt2 : Real.sin (Real.pi / 12) < Real.sin (Real.pi / 6) := by
    apply Real.strictMonoOn_sin
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  rw [Real.sin_zero] at hlt1
  rw [Real.sin_pi_div_six] at hlt2
  rw [hq] at hlt1 hlt2
  rcases hfive with rfl | rfl | rfl | rfl | rfl <;>
    (push_cast at hlt1 hlt2; linarith)

/-- `sin (π / 5)` is irrational in Mathlib's `Irrational` predicate. -/
public theorem sin_pi_fifth_irrational : Irrational (Real.sin (Real.pi / 5)) := by
  rintro ⟨q, hq⟩
  exact niven_sin_pi_fifth_irrat ⟨q, hq.symm⟩

/-- `sin (π / 12)` is irrational in Mathlib's `Irrational` predicate. -/
public theorem sin_pi_twelfth_irrational : Irrational (Real.sin (Real.pi / 12)) := by
  rintro ⟨q, hq⟩
  exact niven_sin_pi_twelfth_irrat ⟨q, hq.symm⟩

/-- Realization witness table showing all five Niven sine values are attained. -/
public theorem niven_sin_witness_table :
    Real.sin ((-1 : ℤ) * Real.pi / (2 : ℕ)) = ((-1 : ℚ) : ℝ) ∧
    Real.sin ((-1 : ℤ) * Real.pi / (6 : ℕ)) = ((-1 / 2 : ℚ) : ℝ) ∧
    Real.sin ((0 : ℤ) * Real.pi / (1 : ℕ)) = ((0 : ℚ) : ℝ) ∧
    Real.sin ((1 : ℤ) * Real.pi / (6 : ℕ)) = ((1 / 2 : ℚ) : ℝ) ∧
    Real.sin ((1 : ℤ) * Real.pi / (2 : ℕ)) = ((1 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (-1 : ℤ) * Real.pi / (2 : ℕ) = -(Real.pi / 2) := by push_cast; ring
    rw [h, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  · have h : (-1 : ℤ) * Real.pi / (6 : ℕ) = -(Real.pi / 6) := by push_cast; ring
    rw [h, Real.sin_neg, Real.sin_pi_div_six]
    norm_num
  · simp [Real.sin_zero]
  · simp [Real.sin_pi_div_six]
  · simp [Real.sin_pi_div_two]

/-! ### Epistemic Ledger Gate -/

/-- Formal theorem certificate wrapping `niven_sine_thm`. -/
public theorem niven_sin_formal_gate :
    EpistemicDerivation .formal
      (∀ (j : ℤ) (n : ℕ), 0 < n → ∀ q : ℚ,
        Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ) →
        q = -1 ∨ q = -1 / 2 ∨ q = 0 ∨ q = 1 / 2 ∨ q = 1) :=
  EpistemicDerivation.formalProof niven_sine_thm

end NivenSin
