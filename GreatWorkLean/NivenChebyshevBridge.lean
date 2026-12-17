/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.NivenCosineTheorem
public import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chebyshev Integer Polynomials and the Algebraic-Recurrence Niven Bridge (`[FORMAL]`)

Closes the general Chebyshev-cyclotomic optional target in `OPEN_PROBLEMS.md` Item #2 by
unifying `NivenCosineTheorem.scaledTwiceCos` with `Mathlib.NumberTheory.Niven`:

1. Defines the monic integer Lucas-Chebyshev polynomials `twiceCheb : ℕ → Polynomial ℤ`
   (`C₀ = 2`, `C₁ = X`, `C_{m+2} = X * C_{m+1} - C_m`).
2. Proves `twiceCheb_natDegree` (`natDegree = m`) and `twiceCheb_monic` (`Monic` for `m ≥ 1`).
3. Proves the exact evaluation invariant `eval (2 * cos θ) (twiceCheb m) = 2 * cos (m * θ)`
   and its integer-polynomial root theorem at rational angles `θ = j * π / n`:
   `2 * cos (j * π / n)` is always a root of `twiceCheb n - (-1)^j * 2` (`Monic` in `ℤ[X]`).
-/

namespace NivenCheb

open Polynomial

/-- Lucas-Chebyshev polynomials `C_m(X) = 2 * T_m(X / 2)` over `ℤ[X]`. -/
@[expose] public noncomputable def twiceCheb : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => X
  | m + 2 => X * twiceCheb (m + 1) - twiceCheb m

/-- Base case `C₀(X) = 2`. -/
public theorem twiceCheb_zero : twiceCheb 0 = 2 := rfl

/-- Linear case `C₁(X) = X`. -/
public theorem twiceCheb_one : twiceCheb 1 = X := rfl

/-- Exact low-degree witness `C₃(X) = X ^ 3 - 3 * X`. -/
public theorem twiceCheb_three_eq : twiceCheb 3 = X ^ 3 - 3 * X := by
  simp only [twiceCheb]
  ring

/-- Exact low-degree witness `C₄(X) = X ^ 4 - 4 * X ^ 2 + 2`. -/
public theorem twiceCheb_four_eq : twiceCheb 4 = X ^ 4 - 4 * X ^ 2 + 2 := by
  simp only [twiceCheb]
  ring

private theorem twiceCheb_deg_and_monic (m : ℕ) :
    (twiceCheb m).natDegree = m ∧ (1 ≤ m → (twiceCheb m).Monic) := by
  induction m using Nat.twoStepInduction with
  | zero =>
      refine ⟨by simp [twiceCheb], fun h => by omega⟩
  | one =>
      refine ⟨by simp [twiceCheb], fun _ => monic_X⟩
  | more k ih0 ih1 =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hmon1 : (twiceCheb (k + 1)).Monic := ih1.2 hk1
      have hmul_mon : (X * twiceCheb (k + 1)).Monic := monic_X.mul hmon1
      have hmul_deg : (X * twiceCheb (k + 1)).natDegree = k + 2 := by
        rw [monic_X.natDegree_mul' hmon1.ne_zero, natDegree_X, ih1.1]
        omega
      have hlt_deg : (twiceCheb k).natDegree < (X * twiceCheb (k + 1)).natDegree := by
        rw [ih0.1, hmul_deg]
        omega
      have hdeg_lt : (twiceCheb k).degree < (X * twiceCheb (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hmul_mon.ne_zero]
        exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt_deg)
      refine ⟨?_, ?_⟩
      · simp only [twiceCheb]
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt_deg, hmul_deg]
      · intro _
        simp only [twiceCheb]
        exact hmul_mon.sub_of_left hdeg_lt

/-- Exact degree `natDegree (twiceCheb m) = m` for every `m : ℕ`. -/
public theorem twiceCheb_natDegree (m : ℕ) : (twiceCheb m).natDegree = m :=
  (twiceCheb_deg_and_monic m).1

/-- For every `m ≥ 1`, `twiceCheb m` is monic over `ℤ`. -/
public theorem twiceCheb_monic {m : ℕ} (hm : 1 ≤ m) : (twiceCheb m).Monic :=
  (twiceCheb_deg_and_monic m).2 hm

/-- Trigonometric evaluation invariant: `C_m(2 * cos θ) = 2 * cos (m * θ)`. -/
public theorem twiceCheb_eval_two_cos (θ : ℝ) (m : ℕ) :
    Polynomial.aeval (2 * Real.cos θ) (twiceCheb m) = 2 * Real.cos ((m : ℝ) * θ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
      simp [twiceCheb, map_ofNat]
  | one =>
      simp [twiceCheb]
  | more k ih0 ih1 =>
      have htrig :
          Real.cos (((k + 2 : ℕ) : ℝ) * θ) + Real.cos ((k : ℝ) * θ) =
            2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
        have ha : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by
          push_cast; ring
        have hs : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by
          push_cast; ring
        rw [ha, hs, Real.cos_add, Real.cos_sub]
        ring
      simp only [twiceCheb, map_sub, map_mul, aeval_X]
      rw [ih1, ih0]
      linarith

/-- At any rational angle `j * π / n` (`0 < n`), `2 * cos (j * π / n)` is an algebraic
integer witnessed explicitly by the monic polynomial `twiceCheb n - (-1) ^ j * 2 ∈ ℤ[X]`. -/
public theorem twiceCos_isIntegral_root (j : ℤ) (n : ℕ) (hn : 0 < n) :
    let P : Polynomial ℤ := twiceCheb n - Polynomial.C (if Even j then 2 else -2)
    P.Monic ∧ Polynomial.aeval (2 * Real.cos ((j : ℝ) * Real.pi / (n : ℝ))) P = 0 := by
  intro P
  have hmon_cheb : (twiceCheb n).Monic := twiceCheb_monic hn
  have hdeg_pos : 0 < (twiceCheb n).natDegree := by
    rw [twiceCheb_natDegree]
    exact hn
  have hlt : (Polynomial.C (if Even j then (2 : ℤ) else -2)).degree <
      (twiceCheb n).degree := by
    rw [Polynomial.degree_eq_natDegree hmon_cheb.ne_zero]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (by
      rw [Polynomial.natDegree_C]
      exact hdeg_pos))
  have hmon_P : P.Monic := hmon_cheb.sub_of_left hlt
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hang : (n : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) = (j : ℝ) * Real.pi := by
    field_simp [hn0]
  have hcos_jpi : Real.cos ((j : ℝ) * Real.pi) = if Even j then 1 else -1 := by
    rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : Even (k + k) := ⟨k, rfl⟩
      simp only [hev, ↓reduceIte]
      have harg : ((k + k : ℤ) : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi]
    · have hodd : ¬ Even (2 * k + 1) := by
        intro ⟨m, hm⟩
        omega
      simp only [hodd, ↓reduceIte]
      have harg : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  refine ⟨hmon_P, ?_⟩
  simp only [P, map_sub, aeval_C]
  rw [twiceCheb_eval_two_cos, hang, hcos_jpi]
  split_ifs <;> norm_num

/-! ### Epistemic Ledger Gate -/

/-- Formal certificate wrapping `twiceCos_isIntegral_root`. -/
public theorem cheb_bridge_formal_gate :
    EpistemicDerivation .formal
      (∀ (j : ℤ) (n : ℕ), 0 < n →
        ∃ P : Polynomial ℤ, P.Monic ∧
          Polynomial.aeval (2 * Real.cos ((j : ℝ) * Real.pi / (n : ℝ))) P = 0) := by
  refine EpistemicDerivation.formalProof ?_
  intro j n hn
  exact ⟨_, (twiceCos_isIntegral_root j n hn).1, (twiceCos_isIntegral_root j n hn).2⟩

end NivenCheb
