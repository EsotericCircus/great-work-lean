/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Global Cosine Similarity Blind Spot on 4-State Probability Distributions

Constructs an exact rational counterexample (`piDist`, `xDist : Fin 4 → ℚ`) showing
that two strictly positive probability distributions can have squared cosine similarity
strictly exceeding `99 / 100` (`26047 / 26268`, angle approximately `5.26°`) while the
low-weight tail state inflates by an exact factor of `4`.
-/

/-- Exact Euclidean inner product on `Fin 4 → ℚ`. -/
public def dotProd4 (u v : Fin 4 → ℚ) : ℚ :=
  ∑ i : Fin 4, u i * v i

/-- Squared Euclidean norm on `Fin 4 → ℚ`. -/
public def normSq4 (u : Fin 4 → ℚ) : ℚ :=
  dotProd4 u u

/-- Squared cosine similarity between two vectors in `Fin 4 → ℚ`. -/
public def cosSq4 (u v : Fin 4 → ℚ) : ℚ :=
  (dotProd4 u v) ^ 2 / (normSq4 u * normSq4 v)

/-- Baseline stationary distribution with dominant first state and small tail state. -/
public def piDist : Fin 4 → ℚ :=
  ![72 / 100, 16 / 100, 10 / 100, 2 / 100]

/-- Perturbed distribution with exact 4x inflation on the fourth state. -/
public def xDist : Fin 4 → ℚ :=
  ![66 / 100, 16 / 100, 10 / 100, 8 / 100]

public theorem piDist_sum_eq_one : ∑ i : Fin 4, piDist i = 1 := by
  norm_num [piDist, Fin.sum_univ_four]

public theorem xDist_sum_eq_one : ∑ i : Fin 4, xDist i = 1 := by
  norm_num [xDist, Fin.sum_univ_four]

public theorem piDist_pos : ∀ i : Fin 4, 0 < piDist i := by
  intro i
  fin_cases i <;> norm_num [piDist]

public theorem xDist_pos : ∀ i : Fin 4, 0 < xDist i := by
  intro i
  fin_cases i <;> norm_num [xDist]

public theorem tail_inflation_eq_four : xDist 3 / piDist 3 = 4 := by
  norm_num [xDist, piDist]

public theorem cosSq_witness_exact : cosSq4 piDist xDist = 26047 / 26268 := by
  norm_num [cosSq4, normSq4, dotProd4, piDist, xDist, Fin.sum_univ_four]

public theorem cosSq_witness_gt_ninety_nine_hundredths :
    (99 : ℚ) / 100 < cosSq4 piDist xDist := by
  rw [cosSq_witness_exact]
  norm_num

/-- Main theorem: global cosine similarity above `sqrt(0.99)` does not bound 4x tail drift. -/
public theorem exists_cosine_blind_spot :
    ∃ π x : Fin 4 → ℚ,
      (∑ i : Fin 4, π i = 1) ∧
      (∑ i : Fin 4, x i = 1) ∧
      (∀ i : Fin 4, 0 < π i) ∧
      (∀ i : Fin 4, 0 < x i) ∧
      x 3 / π 3 = 4 ∧
      (99 : ℚ) / 100 < cosSq4 π x :=
  ⟨piDist, xDist, piDist_sum_eq_one, xDist_sum_eq_one, piDist_pos, xDist_pos,
    tail_inflation_eq_four, cosSq_witness_gt_ninety_nine_hundredths⟩

/-- A `4.25x` tail state (`85/1000`), with the added mass taken from the first state, still
passes `99 / 100`, so `4x` is not a sharp cutoff. -/
public theorem cosSq_quarter_step_gt_ninety_nine_hundredths :
    (![655 / 1000, 16 / 100, 10 / 100, 85 / 1000] : Fin 4 → ℚ) 3 / piDist 3 = 17 / 4 ∧
      (99 : ℚ) / 100 <
        cosSq4 piDist ![655 / 1000, 16 / 100, 10 / 100, 85 / 1000] := by
  constructor <;> norm_num [cosSq4, normSq4, dotProd4, piDist, Fin.sum_univ_four]

/-- Boundary distribution with `4.5x` tail state (`9/100`), dropping squared cosine below
`99 / 100`. -/
public def xBoundaryDist : Fin 4 → ℚ :=
  ![65 / 100, 16 / 100, 10 / 100, 9 / 100]

public theorem cosSq_boundary_lt_ninety_nine_hundredths :
    cosSq4 piDist xBoundaryDist < (99 : ℚ) / 100 := by
  norm_num [cosSq4, normSq4, dotProd4, piDist, xBoundaryDist, Fin.sum_univ_four]
