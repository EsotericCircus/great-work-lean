/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.NivenCosineTheorem
public import Mathlib.NumberTheory.Niven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Prime.Basic

/-!
# Niven's Theorem for Rational Tangents (`[FORMAL]`)

Completes the Niven trigonometric classification (`cos`, `sin`, `tan`) extending
`GreatWorkLean.NivenCosineTheorem`:
if `tan (j * π / n) = q` for `q : ℚ`, `j : ℤ`, and `0 < n`, then `q ∈ {-1, 0, 1}`.

Proof route:
1. Over `ℚ`, neither `q ^ 2 = 3` nor `3 * q ^ 2 = 1` admits a rational solution
   (`rat_sq_ne_three`, `three_mul_rat_sq_ne_one`).
2. When `cos θ ≠ 0`, `cos (2 * θ) = (1 - tan θ ^ 2) / (1 + tan θ ^ 2)` (`cos_two_mul_eq_tan`),
   so applying `NivenCos.niven_cosine_thm` at `2 * θ = (2 * j) * π / n` rules out `-1`, `-1/2`,
   and `1/2`, leaving `q ∈ {-1, 0, 1}` (while `cos θ = 0` falls in Mathlib's `tan θ = 0` case).
3. Strict monotonicity of `tan` on `(-π / 2, π / 2)` yields `tan (π / 6) ∉ ℚ` and
   `tan (π / 5) ∉ ℚ`.
-/

namespace NivenTan

/-- Over `ℚ`, no rational satisfies `q ^ 2 = 3`. -/
public theorem rat_sq_ne_three (q : ℚ) : q ^ 2 ≠ 3 := by
  intro hq
  have hcast : (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by
    have hqdef : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden0 : (q.den : ℚ) ≠ 0 := by positivity
    rw [hqdef, div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq
    exact hq
  have hnat : q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
    have hqint : ((q.num ^ 2 : ℤ) : ℚ) = ((3 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; exact hcast
    have hz : q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := Rat.intCast_inj.mp hqint
    have h1 : (q.num.natAbs ^ 2 : ℤ) = 3 * (q.den : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact hz
    exact_mod_cast h1
  have hp3 : Nat.Prime 3 := by decide
  have hdvd_a : 3 ∣ q.num.natAbs :=
    hp3.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases hdvd_a with ⟨k, hk⟩
  have hb2 : q.den ^ 2 = 3 * k ^ 2 := by
    rw [hk] at hnat
    linarith
  have hdvd_b : 3 ∣ q.den :=
    hp3.dvd_of_dvd_pow ⟨k ^ 2, hb2⟩
  have hg : 3 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_b
  rw [q.reduced] at hg
  omega

/-- Over `ℚ`, no rational satisfies `3 * q ^ 2 = 1`. -/
public theorem three_mul_rat_sq_ne_one (q : ℚ) : 3 * q ^ 2 ≠ 1 := by
  intro hq
  apply rat_sq_ne_three (3 * q)
  linarith

/-- Double-angle cosine identity in terms of `tan θ` away from `cos θ = 0`. -/
public theorem cos_two_mul_eq_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Real.cos (2 * θ) = (1 - Real.tan θ ^ 2) / (1 + Real.tan θ ^ 2) := by
  have htan : Real.tan θ = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hpos : 1 + Real.tan θ ^ 2 ≠ 0 := by positivity
  rw [Real.cos_two_mul, htan]
  field_simp [hcos, hpos]
  nlinarith [hpyth]

/-- Niven's theorem for `Real.tan`: if `tan (j * π / n) = q` (`q : ℚ`, `0 < n`),
then `q ∈ {-1, 0, 1}`. -/
public theorem niven_tangent_thm (j : ℤ) (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq : Real.tan ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) :
    q = -1 ∨ q = 0 ∨ q = 1 := by
  by_cases hcos : Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = 0
  · have htan0 : Real.tan ((j : ℝ) * Real.pi / (n : ℝ)) = 0 := by
      rw [Real.tan_eq_sin_div_cos, hcos, div_zero]
    rw [htan0] at hq
    have hq0 : q = 0 := Rat.cast_injective (α := ℝ) (by simpa using hq.symm)
    right; left; exact hq0
  · set r : ℚ := (1 - q ^ 2) / (1 + q ^ 2)
    have hden_pos : (0 : ℚ) < 1 + q ^ 2 := by positivity
    have hden_ne : (1 + q ^ 2 : ℚ) ≠ 0 := ne_of_gt hden_pos
    have hcos2 : Real.cos ((2 * j : ℤ) * Real.pi / (n : ℝ)) = (r : ℝ) := by
      have h2 : (2 * j : ℤ) * Real.pi / (n : ℝ) =
          2 * ((j : ℝ) * Real.pi / (n : ℝ)) := by
        push_cast; ring
      rw [h2, cos_two_mul_eq_tan hcos, hq]
      simp only [r]
      push_cast
      rfl
    have hfive := NivenCos.niven_cosine_thm (2 * j) n hn r hcos2
    rcases hfive with hr | hr | hr | hr | hr
    · exfalso
      have heq : 1 - q ^ 2 = -(1 + q ^ 2) := by
        have h := congrArg (fun x => x * (1 + q ^ 2)) hr
        simp only [r] at h
        rw [div_mul_cancel₀ _ hden_ne] at h
        linarith
      linarith
    · exfalso
      have heq : 2 * (1 - q ^ 2) = -(1 + q ^ 2) := by
        have h := congrArg (fun x => 2 * (x * (1 + q ^ 2))) hr
        simp only [r] at h
        rw [div_mul_cancel₀ _ hden_ne] at h
        linarith
      exact rat_sq_ne_three q (by linarith)
    · have hsq : q ^ 2 = 1 := by
        have h := congrArg (fun x => x * (1 + q ^ 2)) hr
        simp only [r] at h
        rw [div_mul_cancel₀ _ hden_ne] at h
        linarith
      have hfac : (q - 1) * (q + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · right; right; linarith
      · left; linarith
    · exfalso
      have heq : 2 * (1 - q ^ 2) = 1 + q ^ 2 := by
        have h := congrArg (fun x => 2 * (x * (1 + q ^ 2))) hr
        simp only [r] at h
        rw [div_mul_cancel₀ _ hden_ne] at h
        linarith
      exact three_mul_rat_sq_ne_one q (by linarith)
    · have hsq : q ^ 2 = 0 := by
        have h := congrArg (fun x => x * (1 + q ^ 2)) hr
        simp only [r] at h
        rw [div_mul_cancel₀ _ hden_ne] at h
        linarith
      right; left; exact sq_eq_zero_iff.mp hsq

/-- Irrationality corollary: `tan (π / 6) ∉ ℚ` (`0 < tan (π / 6) < 1`). -/
public theorem niven_tan_pi_sixth_irrat :
    ¬ ∃ q : ℚ, Real.tan (Real.pi / 6) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hangle : Real.tan ((1 : ℤ) * Real.pi / (6 : ℕ)) = (q : ℝ) := by
    simpa using hq
  have htri := niven_tangent_thm 1 6 (by omega) q hangle
  have hlt1 : Real.tan 0 < Real.tan (Real.pi / 6) := by
    apply Real.strictMonoOn_tan
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · positivity
  have hlt2 : Real.tan (Real.pi / 6) < Real.tan (Real.pi / 4) := by
    apply Real.strictMonoOn_tan
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  rw [Real.tan_zero] at hlt1
  rw [Real.tan_pi_div_four] at hlt2
  rw [hq] at hlt1 hlt2
  rcases htri with rfl | rfl | rfl <;>
    (push_cast at hlt1 hlt2; linarith)

/-- Irrationality corollary: `tan (π / 5) ∉ ℚ` (`0 < tan (π / 5) < 1`). -/
public theorem niven_tan_pi_fifth_irrat :
    ¬ ∃ q : ℚ, Real.tan (Real.pi / 5) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hangle : Real.tan ((1 : ℤ) * Real.pi / (5 : ℕ)) = (q : ℝ) := by
    simpa using hq
  have htri := niven_tangent_thm 1 5 (by omega) q hangle
  have hlt1 : Real.tan 0 < Real.tan (Real.pi / 5) := by
    apply Real.strictMonoOn_tan
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · positivity
  have hlt2 : Real.tan (Real.pi / 5) < Real.tan (Real.pi / 4) := by
    apply Real.strictMonoOn_tan
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  rw [Real.tan_zero] at hlt1
  rw [Real.tan_pi_div_four] at hlt2
  rw [hq] at hlt1 hlt2
  rcases htri with rfl | rfl | rfl <;>
    (push_cast at hlt1 hlt2; linarith)

/-- `tan (π / 6)` is irrational in Mathlib's `Irrational` predicate. -/
public theorem tan_pi_sixth_irrational : Irrational (Real.tan (Real.pi / 6)) := by
  rintro ⟨q, hq⟩
  exact niven_tan_pi_sixth_irrat ⟨q, hq.symm⟩

/-- Realization witness table showing all three Niven tangent values are attained. -/
public theorem niven_tan_witness_table :
    Real.tan ((-1 : ℤ) * Real.pi / (4 : ℕ)) = ((-1 : ℚ) : ℝ) ∧
    Real.tan ((0 : ℤ) * Real.pi / (1 : ℕ)) = ((0 : ℚ) : ℝ) ∧
    Real.tan ((1 : ℤ) * Real.pi / (4 : ℕ)) = ((1 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (-1 : ℤ) * Real.pi / (4 : ℕ) = -(Real.pi / 4) := by push_cast; ring
    rw [h, Real.tan_neg, Real.tan_pi_div_four]
    norm_num
  · simp [Real.tan_zero]
  · simp [Real.tan_pi_div_four]

/-! ### Epistemic Ledger Gate -/

/-- Formal theorem certificate wrapping `niven_tangent_thm`. -/
public theorem niven_tan_formal_gate :
    EpistemicDerivation .formal
      (∀ (j : ℤ) (n : ℕ), 0 < n → ∀ q : ℚ,
        Real.tan ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ) →
        q = -1 ∨ q = 0 ∨ q = 1) :=
  EpistemicDerivation.formalProof niven_tangent_thm

end NivenTan
