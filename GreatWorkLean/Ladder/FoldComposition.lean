/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module
public import GreatWorkLean.NivenChebyshevBridge
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-!
# Composition and the surviving harmonics

The degree calculation applies to a common inner map. For distinct monic
polynomials of equal degree, the degree drop is the first different coefficient
index. Converting that index into a power-sum statement uses Newton's identities.
The finite sum result assumes the full orbit and the exact order of its phase.
-/
namespace GreatWorkLean.Ladder.FoldComposition
open Polynomial NivenCheb

public theorem degree_drop (P Q H : Polynomial ℤ) :
    (P.comp H).natDegree - (P.comp H - Q.comp H).natDegree =
    (P.natDegree - (P - Q).natDegree) * H.natDegree := by
  rw [← sub_comp, natDegree_comp, natDegree_comp, Nat.sub_mul]

public theorem fold_degree (P Q : Polynomial ℤ) (d : ℕ) :
    (P.comp (twiceCheb d)).natDegree -
      (P.comp (twiceCheb d) - Q.comp (twiceCheb d)).natDegree =
    (P.natDegree - (P - Q).natDegree) * d := by
  rw [degree_drop, twiceCheb_natDegree]

public theorem order289 (P Q H : Polynomial ℤ) (hp : P.natDegree = 150)
    (hq : (P - Q).natDegree = 133) (hh : H.natDegree = 17) :
    (P.comp H).natDegree - (P.comp H - Q.comp H).natDegree = 289 := by
  rw [degree_drop, hp, hq, hh]

public theorem two_folds (m n : ℕ) (θ : ℝ) :
    aeval (aeval (2 * Real.cos θ) (twiceCheb n)) (twiceCheb m) =
    aeval (2 * Real.cos θ) (twiceCheb (m * n)) := by
  rw [twiceCheb_eval_two_cos, twiceCheb_eval_two_cos, twiceCheb_eval_two_cos,
      Nat.cast_mul, mul_assoc]

public theorem rejected_mode {K : Type} [Field K] (q : K) (n : ℕ)
    (hn : q ^ n = 1) (hq : q ≠ 1) : (∑ i ∈ Finset.range n, q ^ i) = 0 := by
  have eq := geom_sum_mul q n
  rw [hn, sub_self] at eq
  exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hq)

public theorem phase_sum {K : Type} [Field K] (z w : K) (d k : ℕ)
    (cycle : w ^ d = 1) (order : w ^ k = 1 ↔ d ∣ k) :
    (∑ j ∈ Finset.range d, (z * w ^ j) ^ k) = if d ∣ k then (d : K) * z ^ k else 0 := by
  have swap (j : ℕ) : (z * w ^ j) ^ k = z ^ k * (w ^ k) ^ j := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j k]
  simp only [swap, ← Finset.mul_sum]
  split
  · next h => simp [order.mpr h, mul_comm]
  · next h =>
    have cyc : (w ^ k) ^ d = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, cycle, one_pow]
    rw [rejected_mode _ _ cyc (mt order.mp h), mul_zero]

/-- For a fixed pairing with attained extreme differences, this is the exact
threshold where one record can fit both templates after a relative shift.
The one-dimensional sorting argument that chooses the pairing is separate. -/
public theorem timing_ambiguity {ι : Type} (a b : ι → ℝ) (u v : ι) (ε : ℝ)
    (lo : ∀ i, a u - b u ≤ a i - b i) (hi : ∀ i, a i - b i ≤ a v - b v) :
    (∃ (t : ℝ) (y : ι → ℝ), ∀ i, |y i - a i| ≤ ε ∧ |y i - (b i + t)| ≤ ε) ↔
      (a v - b v) - (a u - b u) ≤ 4 * ε := by
  constructor
  · rintro ⟨t, y, h⟩
    have hu := h u
    have hv := h v
    simp only [abs_le] at hu hv
    linarith
  · intro h
    let t := ((a v - b v) + (a u - b u)) / 2
    refine ⟨t, fun i => (a i + (b i + t)) / 2, ?_⟩
    intro i
    dsimp [t]
    simp only [abs_le]
    constructor <;> constructor <;> linarith [lo i, hi i]

end GreatWorkLean.Ladder.FoldComposition
