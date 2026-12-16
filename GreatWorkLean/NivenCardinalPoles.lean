/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.NivenTangentTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Cardinal-Poles Lock for Rational Angles and Projections (`[FORMAL]`)

Unifies `NivenCosineTheorem`, `NivenSineTheorem`, and `NivenTangentTheorem` into an
exact joint classification on the unit circle:

If an angle `θ = (j : ℝ) * π / n` (`0 < n`) simultaneously has **rational** cosine
`cos θ = p` and **rational** sine `sin θ = q` (`p, q : ℚ`), then `(p, q)` must be one
of the four quadrature cardinal poles `{(1, 0), (0, 1), (-1, 0), (0, -1)}`.

Consequences:
1. No rational point `(p, q)` on `S¹` with `p ≠ 0` and `q ≠ 0` (such as `(3/5, 4/5)`)
   can occur at a rational multiple of `π` (`nonpole_circle_angle_irrat`).
2. General rational square obstruction `q ^ 2 ≠ p` for any prime `p : ℕ`
   (`rat_sq_ne_prime`, yielding `2 * q ^ 2 ≠ 1` alongside `NivenTan.rat_sq_ne_three`).
-/

namespace NivenPoles

/-- Over `ℚ`, no rational square equals a prime natural number (`q ^ 2 ≠ p`). -/
public theorem rat_sq_ne_prime (p : ℕ) (hp : Nat.Prime p) (q : ℚ) :
    q ^ 2 ≠ (p : ℚ) := by
  intro hq
  have hcast : (q.num : ℚ) ^ 2 = (p : ℚ) * (q.den : ℚ) ^ 2 := by
    have hqdef : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden0 : (q.den : ℚ) ≠ 0 := by positivity
    rw [hqdef, div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq
    exact hq
  have hnat : q.num.natAbs ^ 2 = p * q.den ^ 2 := by
    have hqint : ((q.num ^ 2 : ℤ) : ℚ) = (((p : ℤ) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; exact hcast
    have hz : q.num ^ 2 = (p : ℤ) * (q.den : ℤ) ^ 2 := Rat.intCast_inj.mp hqint
    have h1 : (q.num.natAbs ^ 2 : ℤ) = (p : ℤ) * (q.den : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact hz
    exact_mod_cast h1
  have hdvd_a : p ∣ q.num.natAbs :=
    hp.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases hdvd_a with ⟨k, hk⟩
  have hb2 : p * q.den ^ 2 = p * (p * k ^ 2) := by
    calc
      p * q.den ^ 2 = q.num.natAbs ^ 2 := hnat.symm
      _ = (p * k) ^ 2 := by rw [hk]
      _ = p * (p * k ^ 2) := by ring
  have hcancel : q.den ^ 2 = p * k ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hp.pos hb2
  have hdvd_b : p ∣ q.den :=
    hp.dvd_of_dvd_pow ⟨k ^ 2, hcancel⟩
  have hg : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_b
  rw [q.reduced] at hg
  exact hp.not_dvd_one hg

/-- Over `ℚ`, no rational satisfies `2 * q ^ 2 = 1`. -/
public theorem two_mul_rat_sq_ne_one (q : ℚ) : 2 * q ^ 2 ≠ 1 := by
  intro hq
  apply rat_sq_ne_prime 2 Nat.prime_two (2 * q)
  push_cast
  linarith

/-- Joint Niven classification: if `cos (jπ/n) = p` and `sin (jπ/n) = q` (`p, q : ℚ`),
then `(p, q)` is one of the four cardinal poles `{(1,0), (0,1), (-1,0), (0,-1)}`. -/
public theorem niven_cardinal_poles (j : ℤ) (n : ℕ) (hn : 0 < n) (p q : ℚ)
    (hcos : Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (p : ℝ))
    (hsin : Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) :
    (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = -1) := by
  have hpyth_real : Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) ^ 2 +
      Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [hsin, hcos] at hpyth_real
  have hpyth : q ^ 2 + p ^ 2 = 1 := by
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact hpyth_real)
  by_cases hp0 : p = 0
  · rw [hp0] at hpyth
    have hq2 : q ^ 2 = 1 := by linarith
    have hfac : (q - 1) * (q + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hq1 | hqm1
    · right; left; exact ⟨hp0, by linarith⟩
    · right; right; right; exact ⟨hp0, by linarith⟩
  · have hcos_ne : Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) ≠ 0 := by
      rw [hcos]
      exact Rat.cast_ne_zero.mpr hp0
    have htan : Real.tan ((j : ℝ) * Real.pi / (n : ℝ)) = ((q / p : ℚ) : ℝ) := by
      rw [Real.tan_eq_sin_div_cos, hsin, hcos]
      push_cast
      rfl
    have htri := NivenTan.niven_tangent_thm j n hn (q / p) htan
    rcases htri with h | h | h
    · exfalso
      have hqp : q = -p := by
        have hm := congrArg (fun x => x * p) h
        rw [div_mul_cancel₀ _ hp0] at hm
        linarith
      rw [hqp] at hpyth
      exact two_mul_rat_sq_ne_one p (by linarith)
    · have hq0 : q = 0 := by
        have hm := congrArg (fun x => x * p) h
        rw [div_mul_cancel₀ _ hp0, zero_mul] at hm
        exact hm
      rw [hq0] at hpyth
      have hfac : (p - 1) * (p + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hp1 | hpm1
      · left; exact ⟨by linarith, hq0⟩
      · right; right; left; exact ⟨by linarith, hq0⟩
    · exfalso
      have hqp : q = p := by
        have hm := congrArg (fun x => x * p) h
        rw [div_mul_cancel₀ _ hp0, one_mul] at hm
        exact hm
      rw [hqp] at hpyth
      exact two_mul_rat_sq_ne_one p (by linarith)

/-- Exact iff characterization: a rational pair `(p, q)` matches `(cos θ, sin θ)` at
some rational angle `θ = j * π / n` (`0 < n`) iff `(p, q)` is a cardinal pole. -/
public theorem niven_cardinal_poles_iff (p q : ℚ) :
    (∃ (j : ℤ) (n : ℕ), 0 < n ∧
      Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (p : ℝ) ∧
      Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) ↔
    (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = -1) := by
  constructor
  · rintro ⟨j, n, hn, hc, hs⟩
    exact niven_cardinal_poles j n hn p q hc hs
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨0, 1, by omega, ?_, ?_⟩ <;> simp
    · refine ⟨1, 2, by omega, ?_, ?_⟩ <;> simp
    · refine ⟨1, 1, by omega, ?_, ?_⟩ <;> simp
    · refine ⟨-1, 2, by omega, ?_, ?_⟩
      · have h : (-1 : ℤ) * Real.pi / (2 : ℕ) = -(Real.pi / 2) := by push_cast; ring
        rw [h, Real.cos_neg, Real.cos_pi_div_two]
        norm_num
      · have h : (-1 : ℤ) * Real.pi / (2 : ℕ) = -(Real.pi / 2) := by push_cast; ring
        rw [h, Real.sin_neg, Real.sin_pi_div_two]
        norm_num

/-- Any rational circle point with both coordinates nonzero has an irrational angle `θ / π`. -/
public theorem nonpole_circle_angle_irrat (p q : ℚ) (hp : p ≠ 0) (hq : q ≠ 0)
    (j : ℤ) (n : ℕ) (hn : 0 < n) :
    ¬ (Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (p : ℝ) ∧
       Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) := by
  rintro ⟨hc, hs⟩
  rcases niven_cardinal_poles j n hn p q hc hs with
    ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> contradiction

/-- Concrete `(3/5, 4/5)` corollary: `arctan(4/3)` is not a rational multiple of `π`. -/
public theorem pythagorean_345_angle_irrat (j : ℤ) (n : ℕ) (hn : 0 < n) :
    ¬ (Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = ((3 / 5 : ℚ) : ℝ) ∧
       Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) = ((4 / 5 : ℚ) : ℝ)) :=
  nonpole_circle_angle_irrat (3 / 5) (4 / 5) (by norm_num) (by norm_num) j n hn

/-! ### Epistemic Ledger Gate -/

/-- Formal theorem certificate wrapping `niven_cardinal_poles`. -/
public theorem niven_poles_formal_gate :
    EpistemicDerivation .formal
      (∀ (j : ℤ) (n : ℕ), 0 < n → ∀ p q : ℚ,
        Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (p : ℝ) →
        Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ) →
        (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = -1)) :=
  EpistemicDerivation.formalProof niven_cardinal_poles

end NivenPoles
