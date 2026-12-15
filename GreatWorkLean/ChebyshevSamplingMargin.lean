/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chebyshev Sampling Universality, Folding Obstructions, and Delay Edge Monotonicity

Formalizes the third-chair verification of the harmonic sampling puzzle and `m = 0` delay edge:
1. Second-kind Chebyshev sequence `chebU c n` (`U₀ = 1`, `U₁ = 2c`,
   `U_{n+2} = 2c U_{n+1} - U_n`), explicit formulas, and `chebU (cos θ) n * sin θ = sin ((n+1) θ)`.
2. Sampling offset separation on `[1/2, 1)`: `r = 1` (`U₀`) is constant (`r1_constant_one`), while
   `r = 2` (`U₁`) and `r = 3` (`U₂`) are strictly injective in magnitude (`r2_universal_inj`,
   `r3_universal_inj`).
3. Explicit folding collisions (`r4_folding_witness`, `r5_folding_witness`, `r6_folding_witness`)
   confirming `|U₃(1/2)| = |U₃((1 + √5)/4)| = 1` (`N = 15`), `|U₄(1/2)| = |U₄(√3/2)| = 1`
   (`N = 6`), and `U₅(1/2) = U₅(√3/2) = 0` (`N = 6`).
4. Product-to-sum margin `|U₁(cos θ₁) - U₁(cos θ₂)| = 4 |sin((θ₁ + θ₂)/2) * sin((θ₁ - θ₂)/2)|`
   (`cheb_r2_gap_trig`), `m = 0` strict delay-edge monotonicity (`delayEdge_strictAnti`), and
   exact parameter recovery at a zero crossing (`zero_crossing_recovers_c`).
-/

namespace ChebSample

/-- Chebyshev polynomial of the second kind evaluated recursively:
`U₀ = 1`, `U₁ = 2c`, `U_{n+2} = 2c U_{n+1} - U_n`. -/
@[expose] public def chebU (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * c
  | n + 2 => 2 * c * chebU c (n + 1) - chebU c n

/-- `U₀(c) = 1`. -/
public theorem chebU_zero (c : ℝ) : chebU c 0 = 1 := rfl

/-- `U₁(c) = 2 * c`. -/
public theorem chebU_one (c : ℝ) : chebU c 1 = 2 * c := rfl

/-- `U₂(c) = 4 * c^2 - 1`. -/
public theorem chebU_two (c : ℝ) : chebU c 2 = 4 * c ^ 2 - 1 := by
  simp only [chebU]; ring

/-- `U₃(c) = 8 * c^3 - 4 * c`. -/
public theorem chebU_three (c : ℝ) : chebU c 3 = 8 * c ^ 3 - 4 * c := by
  simp only [chebU]; ring

/-- `U₄(c) = 16 * c^4 - 12 * c^2 + 1`. -/
public theorem chebU_four (c : ℝ) : chebU c 4 = 16 * c ^ 4 - 12 * c ^ 2 + 1 := by
  simp only [chebU]; ring

/-- `U₅(c) = 32 * c^5 - 32 * c^3 + 6 * c`. -/
public theorem chebU_five (c : ℝ) : chebU c 5 = 32 * c ^ 5 - 32 * c ^ 3 + 6 * c := by
  simp only [chebU]; ring

/-- Exact trigonometric bridge: `U_n(cos θ) * sin θ = sin ((n + 1) * θ)`. -/
public theorem chebU_cos_mul_sin (θ : ℝ) :
    ∀ n : ℕ, chebU (Real.cos θ) n * Real.sin θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  | 0 => by simp [chebU_zero]
  | 1 => by
    rw [chebU_one]
    have h2 : (((1 + 1 : ℕ) : ℝ) * θ) = θ + θ := by push_cast; ring
    rw [h2, Real.sin_add]
    ring
  | n + 2 => by
    have ih1 := chebU_cos_mul_sin θ (n + 1)
    have ih0 := chebU_cos_mul_sin θ n
    have hstep : chebU (Real.cos θ) (n + 2) * Real.sin θ =
        2 * Real.cos θ * (chebU (Real.cos θ) (n + 1) * Real.sin θ) -
          (chebU (Real.cos θ) n * Real.sin θ) := by
      simp only [chebU]; ring
    rw [hstep, ih1, ih0]
    have hp : (((n + 2 + 1 : ℕ) : ℝ) * θ) = ((n + 1 + 1 : ℕ) : ℝ) * θ + θ := by
      push_cast; ring
    have hm : (((n + 1 : ℕ) : ℝ) * θ) = ((n + 1 + 1 : ℕ) : ℝ) * θ - θ := by
      push_cast; ring
    rw [hp, hm, Real.sin_add, Real.sin_sub]
    ring

/-- Offset `r = 1` gives `|U₀(c)| = 1` uniformly, separating no candidates. -/
public theorem r1_constant_one (c : ℝ) : |chebU c 0| = 1 := by
  simp [chebU_zero]

/-- Offset `r = 2` is strictly injective in magnitude across all `0 ≤ c₁ < c₂`. -/
public theorem r2_universal_inj {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) :
    |chebU c₁ 1| < |chebU c₂ 1| := by
  rw [chebU_one, chebU_one, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- Offset `r = 3` is strictly injective in magnitude across `[1 / 2, ∞)`. -/
public theorem r3_universal_inj {c₁ c₂ : ℝ} (hc₁ : 1 / 2 ≤ c₁) (hlt : c₁ < c₂) :
    |chebU c₁ 2| < |chebU c₂ 2| := by
  rw [chebU_two, chebU_two]
  have h1 : 0 ≤ 4 * c₁ ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ 4 * c₂ ^ 2 - 1 := by nlinarith
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  nlinarith

/-- Offset `r = 4` fails injectivity at `N = 15`: `1/2` and `(1 + √5)/4` satisfy `1/2 < c₂ < 1`
and `|U₃(1/2)| = |U₃((1 + √5)/4)| = 1`. -/
public theorem r4_folding_witness :
    let c₁ : ℝ := 1 / 2
    let c₂ : ℝ := (1 + Real.sqrt 5) / 4
    1 / 2 < c₂ ∧ c₂ < 1 ∧ c₁ ≠ c₂ ∧ |chebU c₁ 3| = 1 ∧ |chebU c₂ 3| = 1 := by
  dsimp only
  have hsq5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt9 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [chebU_three]; norm_num
  · rw [chebU_three]
    have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      calc
        Real.sqrt 5 ^ 3 = Real.sqrt 5 * Real.sqrt 5 ^ 2 := by ring
        _ = Real.sqrt 5 * 5 := by rw [h5]
        _ = 5 * Real.sqrt 5 := by ring
    have hval : 8 * ((1 + Real.sqrt 5) / 4) ^ 3 - 4 * ((1 + Real.sqrt 5) / 4) = 1 := by
      ring_nf
      rw [h5, h5_3]
      ring
    rw [hval]
    norm_num

/-- Offset `r = 5` fails injectivity at `N = 6`: `|U₄(1/2)| = |U₄(√3/2)| = 1`. -/
public theorem r5_folding_witness :
    let c₁ : ℝ := 1 / 2
    let c₂ : ℝ := Real.sqrt 3 / 2
    c₁ ≠ c₂ ∧ |chebU c₁ 4| = 1 ∧ |chebU c₂ 4| = 1 := by
  dsimp only
  have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [chebU_four]; norm_num
  · rw [chebU_four]
    have hval : 16 * (Real.sqrt 3 / 2) ^ 4 - 12 * (Real.sqrt 3 / 2) ^ 2 + 1 = 1 := by
      linear_combination (Real.sqrt 3 ^ 2) * h3
    rw [hval]
    norm_num

/-- Offset `r = 6` collapses both `N = 6` candidates identically to `0`:
`U₅(1/2) = U₅(√3/2) = 0`. -/
public theorem r6_folding_witness :
    chebU (1 / 2) 5 = 0 ∧ chebU (Real.sqrt 3 / 2) 5 = 0 := by
  constructor
  · rw [chebU_five]; norm_num
  · rw [chebU_five]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc
        Real.sqrt 3 ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 := by ring
        _ = 3 * Real.sqrt 3 := by rw [h3]; ring
    have h3_5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
      calc
        Real.sqrt 3 ^ 5 = Real.sqrt 3 * (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 * Real.sqrt 3 := by rw [h3]; ring
    ring_nf
    rw [h3_5, h3_3]
    ring

/-- Exact `r = 2` candidate separation equals `4 * |sin((θ₁ + θ₂)/2) * sin((θ₁ - θ₂)/2)|`. -/
public theorem cheb_r2_gap_trig (θ₁ θ₂ : ℝ) :
    |chebU (Real.cos θ₁) 1 - chebU (Real.cos θ₂) 1| =
      4 * |Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2)| := by
  rw [chebU_one, chebU_one, ← mul_sub]
  rw [Real.cos_sub_cos]
  have h4 : (2 : ℝ) * (-2 * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2)) =
      (-4) * (Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2)) := by ring
  rw [h4, abs_mul]
  norm_num

/-- Classical `m = 0` delay-map stability edge `2 * sin (π / (2 * (2 * d + 1)))`. -/
@[expose] public noncomputable def delayEdge (d : ℕ) : ℝ :=
  2 * Real.sin (Real.pi / (2 * (2 * (d : ℝ) + 1)))

/-- For zero momentum (`m = 0`), the critical gain `delayEdge d` decreases strictly in `d ≥ 1`. -/
public theorem delayEdge_strictAnti {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) :
    delayEdge d₂ < delayEdge d₁ := by
  unfold delayEdge
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd1R : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hd2R : (d₁ : ℝ) < d₂ := by exact_mod_cast hlt
  have hden1 : 0 < 2 * (2 * (d₁ : ℝ) + 1) := by linarith
  have hden2 : 0 < 2 * (2 * (d₂ : ℝ) + 1) := by linarith
  have hden_lt : 2 * (2 * (d₁ : ℝ) + 1) < 2 * (2 * (d₂ : ℝ) + 1) := by linarith
  have harg_lt : Real.pi / (2 * (2 * (d₂ : ℝ) + 1)) < Real.pi / (2 * (2 * (d₁ : ℝ) + 1)) :=
    div_lt_div_of_pos_left hpi hden1 hden_lt
  have h2_ge : -(Real.pi / 2) ≤ Real.pi / (2 * (2 * (d₂ : ℝ) + 1)) := by
    have hp : 0 ≤ Real.pi / (2 * (2 * (d₂ : ℝ) + 1)) := div_nonneg (le_of_lt hpi) (le_of_lt hden2)
    linarith
  have h1_le : Real.pi / (2 * (2 * (d₁ : ℝ) + 1)) ≤ Real.pi / 2 := by
    refine div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num) ?_
    linarith
  have hsin := Real.strictMonoOn_sin
    ⟨h2_ge, le_trans (le_of_lt harg_lt) h1_le⟩
    ⟨le_trans h2_ge (le_of_lt harg_lt), h1_le⟩
    harg_lt
  linarith

/-- At any non-degenerate zero crossing `eN = 0` with `eN1 ≠ 0`, observing `eN2 = 2*c*eN1 - eN`
uniquely recovers the parameter `c = eN2 / (2 * eN1)`. -/
public theorem zero_crossing_recovers_c {c eN eN1 eN2 : ℝ}
    (hzero : eN = 0) (hne : eN1 ≠ 0) (hstep : eN2 = 2 * c * eN1 - eN) :
    c = eN2 / (2 * eN1) := by
  rw [hzero, sub_zero] at hstep
  field_simp [hne]
  linarith

end ChebSample
