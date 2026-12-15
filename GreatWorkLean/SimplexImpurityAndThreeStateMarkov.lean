/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2-Simplex Quadratic Impurity and Three-State Doubly-Stochastic Markov Chains

Formalizes two finite-probability invariants on 3 states:
1. **Period-3 cyclic obstruction & uniform stationarity:** For any `3×3` doubly-stochastic
   matrix `P`, the uniform vector `(1/3, 1/3, 1/3)` is strictly stationary; however, the
   3-cycle permutation `e₀ → e₁ → e₂ → e₀` is doubly stochastic yet never mixes `(1, 0, 0)`.
2. **Symmetric lazy 3-state mixing contraction:** Under `P_α = (1 - 3α) I + α J` (`J` all-ones),
   centered L2 variance `∑ (p_i - 1/3)² = ∑ p_i² - 1/3` scales by `(1 - 3α)²`, giving strict
   convergence toward `(1/3, 1/3, 1/3)` for all `0 < α < 2/3`.
3. **2-Simplex quadratic Gini impurity:** On `a + b + c = 1` (`0 ≤ a, b, c`),
   `giniSimplex3 a b c = 1 - (a² + b² + c²)` satisfies `0 ≤ giniSimplex3 a b c ≤ 2/3`, equals
   `0` at every vertex, and attains `2/3` **if and only if** `(a, b, c) = (1/3, 1/3, 1/3)`.
-/

namespace SimplexMarkov3

open scoped BigOperators

/-- Uniform 3-state distribution `(1/3, 1/3, 1/3)`. -/
public def uniform3 : Fin 3 → ℚ :=
  fun _ => 1 / 3

/-- Every `3×3` row-stochastic matrix (`∑ j, P i j = 1`) preserves the uniform distribution. -/
public theorem rowStochastic3_preserves_uniform (P : Fin 3 → Fin 3 → ℚ)
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, P i j = 1) (i : Fin 3) :
    ∑ j : Fin 3, P i j * uniform3 j = uniform3 i := by
  unfold uniform3
  rw [← Finset.sum_mul, hrow i, one_mul]

/-- Cyclic 3-state shift `(a, b, c) ↦ (c, a, b)`. -/
public def cycle3 (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 2, p 0, p 1]

/-- The 3-cycle repeats `(1, 0, 0)` every 3 steps (`cycle3^[3] e₀ = e₀`) and never stabilizes. -/
public theorem cycle3_period_three_witness :
    let e0 : Fin 3 → ℚ := ![1, 0, 0]
    (cycle3 e0 1 = 1 ∧ cycle3 e0 ≠ e0) ∧
    (cycle3^[2] e0 2 = 1 ∧ cycle3^[2] e0 ≠ e0) ∧
    (cycle3^[3] e0 = e0) := by
  have h1 : cycle3 ![1, 0, 0] = ![0, 1, 0] := by ext i; fin_cases i <;> rfl
  have h2 : cycle3 ![0, 1, 0] = ![0, 0, 1] := by ext i; fin_cases i <;> rfl
  have h3 : cycle3 ![0, 0, 1] = ![1, 0, 0] := by ext i; fin_cases i <;> rfl
  refine ⟨⟨by simp [h1], ?_⟩, ⟨by simp [Function.iterate_succ_apply', h1, h2], ?_⟩, ?_⟩
  · intro heq
    have := congrFun heq 0
    simp [h1] at this
  · intro heq
    have := congrFun heq 0
    simp [Function.iterate_succ_apply', h1, h2] at this
  · ext i
    simp [Function.iterate_succ_apply', h1, h2, h3]

/-- Lazy symmetric 3-state mixing step: `(1 - 3α) p_i + α ∑ j, p_j`. -/
public def lazyMix3 (α : ℚ) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => (1 - 3 * α) * p i + α * ∑ j : Fin 3, p j

/-- For any probability vector on `Fin 3` (`∑ p = 1`), centered L2 variance equals `∑ p² - 1/3`. -/
public theorem centered_l2_sq_identity (p : Fin 3 → ℚ) (hsum : ∑ i : Fin 3, p i = 1) :
    ∑ i : Fin 3, (p i - 1 / 3) ^ 2 = (∑ i : Fin 3, p i ^ 2) - 1 / 3 := by
  have hs : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  simp only [Fin.sum_univ_three]
  linarith [show (p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2 + (p 2 - 1 / 3) ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - 2 / 3 * (p 0 + p 1 + p 2) + 1 / 3 by ring]

/-- Lazy symmetric mixing preserves total sum `1` and contracts centered L2 variance by
    `(1 - 3α)²`. -/
public theorem lazyMix3_contracts_variance (α : ℚ) (p : Fin 3 → ℚ)
    (hsum : ∑ i : Fin 3, p i = 1) :
    ∑ i : Fin 3, lazyMix3 α p i = 1 ∧
    ∑ i : Fin 3, (lazyMix3 α p i - 1 / 3) ^ 2 =
      (1 - 3 * α) ^ 2 * ∑ i : Fin 3, (p i - 1 / 3) ^ 2 := by
  have hdev : ∀ i : Fin 3, lazyMix3 α p i - 1 / 3 = (1 - 3 * α) * (p i - 1 / 3) := by
    intro i
    unfold lazyMix3
    rw [hsum]
    ring
  constructor
  · have hs : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hsum
    simp only [Fin.sum_univ_three, lazyMix3, hsum]
    calc
      (1 - 3 * α) * p 0 + α * 1 + ((1 - 3 * α) * p 1 + α * 1) + ((1 - 3 * α) * p 2 + α * 1)
          = (1 - 3 * α) * (p 0 + p 1 + p 2) + 3 * α := by ring
      _ = 1 := by rw [hs]; ring
  · simp_rw [hdev, mul_pow, ← Finset.mul_sum]

/-- Quadratic Gini impurity `1 - (a² + b² + c²)` on a 3-element simplex vector. -/
public def giniSimplex3 (a b c : ℚ) : ℚ :=
  1 - (a ^ 2 + b ^ 2 + c ^ 2)

/-- Gini impurity on `a + b + c = 1` (`0 ≤ a, b, c`) is non-negative and zero at every vertex. -/
public theorem giniSimplex3_nonneg_and_vertices {a b c : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    0 ≤ giniSimplex3 a b c ∧
    giniSimplex3 1 0 0 = 0 ∧ giniSimplex3 0 1 0 = 0 ∧ giniSimplex3 0 0 1 = 0 := by
  refine ⟨?_, by norm_num [giniSimplex3], by norm_num [giniSimplex3], by norm_num [giniSimplex3]⟩
  unfold giniSimplex3
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hbc : 0 ≤ b * c := mul_nonneg hb hc
  have hca : 0 ≤ c * a := mul_nonneg hc ha
  nlinarith [sq (a + b + c)]

/-- Upper bound: `giniSimplex3 a b c ≤ 2 / 3` on `a + b + c = 1`, with equality iff
    `(1/3, 1/3, 1/3)`. -/
public theorem giniSimplex3_max_iff {a b c : ℚ} (hsum : a + b + c = 1) :
    giniSimplex3 a b c ≤ 2 / 3 ∧
    (giniSimplex3 a b c = 2 / 3 ↔ a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3) := by
  have hid :
      2 / 3 - giniSimplex3 a b c =
      (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 := by
    unfold giniSimplex3
    nlinarith [sq (a + b + c)]
  have hsq : 0 ≤ (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hz : (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 = 0 := by linarith
    have ha0 : (a - 1 / 3) ^ 2 = 0 := by nlinarith [sq_nonneg (b - 1 / 3), sq_nonneg (c - 1 / 3)]
    have hb0 : (b - 1 / 3) ^ 2 = 0 := by nlinarith [sq_nonneg (a - 1 / 3), sq_nonneg (c - 1 / 3)]
    have hc0 : (c - 1 / 3) ^ 2 = 0 := by nlinarith [sq_nonneg (a - 1 / 3), sq_nonneg (b - 1 / 3)]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [giniSimplex3]

end SimplexMarkov3
