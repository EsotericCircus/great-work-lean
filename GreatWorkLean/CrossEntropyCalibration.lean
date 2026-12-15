/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.MarkovShannonInseparability
public import GreatWorkLean.BayesianSurpriseUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-Entropy Calibration, Gibbs Inequality, and Symmetrized Divergence

Unifies `GreatWorkLean.MarkovShannonInseparability` (`klPointwise`) and
`GreatWorkLean.BayesianSurpriseUpdate` (`BayesSurprise.surprise`) over finite state spaces:
1. Total Bregman / KL divergence `klDiv p q = ∑ a, klPointwise (p a) (q a)` is non-negative for
   strictly positive weight assignments and vanishes iff `∀ a, p a = q a`.
2. For normalized strictly positive distributions `p, q`, expected surprise splits exactly as
   `crossEntropy p q - shannonEntropy p = klDiv p q` (`crossEntropy_sub_entropy`).
3. Gibbs source-coding / proper-scoring bound: `shannonEntropy p ≤ crossEntropy p q`, with
   equality if and only if the baseline model matches `p` identically
   (`crossEntropy_ge_entropy`, `crossEntropy_eq_entropy_iff`).
4. Symmetrized Jeffreys divergence `jeffreysDiv p q = klDiv p q + klDiv q p` is non-negative
   and vanishes iff `∀ a, p a = q a`.
-/

namespace CrossEnt

/-- Shannon entropy `∑ a, p a * (-log (p a))`. -/
@[expose] public noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, p a * BayesSurprise.surprise (p a)

/-- Cross-entropy (expected surprise under predictor `q` relative to `p`). -/
@[expose] public noncomputable def crossEntropy {α : Type*} [Fintype α]
    (p q : α → ℝ) : ℝ :=
  ∑ a : α, p a * BayesSurprise.surprise (q a)

/-- Total discrete Bregman/KL divergence `∑ a, klPointwise (p a) (q a)`. -/
@[expose] public noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, klPointwise (p a) (q a)

/-- Symmetrized Jeffreys divergence `klDiv p q + klDiv q p`. -/
@[expose] public noncomputable def jeffreysDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  klDiv p q + klDiv q p

/-- `klDiv p q` is non-negative for all strictly positive assignments. -/
public theorem klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    0 ≤ klDiv p q := by
  unfold klDiv
  refine Finset.sum_nonneg ?_
  intro a _
  exact klPointwise_nonneg (hp a) (hq a)

/-- `klDiv p q = 0` iff `p` and `q` agree pointwise on strictly positive assignments. -/
public theorem klDiv_eq_zero_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    klDiv p q = 0 ↔ ∀ a, p a = q a := by
  unfold klDiv
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => klPointwise_nonneg (hp a) (hq a))]
  refine ⟨fun h a => (klPointwise_eq_zero_iff (hp a) (hq a)).mp (h a (Finset.mem_univ a)),
    fun h a _ => (klPointwise_eq_zero_iff (hp a) (hq a)).mpr (h a)⟩

/-- Exact identity `crossEntropy p q - shannonEntropy p = klDiv p q` for normalized
strictly positive distributions. -/
public theorem crossEntropy_sub_entropy {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hpSum : ∑ a : α, p a = 1) (hqSum : ∑ a : α, q a = 1) :
    crossEntropy p q - shannonEntropy p = klDiv p q := by
  unfold crossEntropy shannonEntropy klDiv BayesSurprise.surprise
  rw [← Finset.sum_sub_distrib]
  have hpoint : ∑ a : α, (p a * (-Real.log (q a)) - p a * (-Real.log (p a))) =
      ∑ a : α, (p a * Real.log (p a / q a)) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Real.log_div (ne_of_gt (hp a)) (ne_of_gt (hq a))]
    ring
  rw [hpoint]
  have htel : ∑ a : α, klPointwise (p a) (q a) =
      (∑ a : α, p a * Real.log (p a / q a)) - ∑ a : α, (p a - q a) := by
    unfold klPointwise
    rw [Finset.sum_sub_distrib]
  have hdiff0 : ∑ a : α, (p a - q a) = 0 := by
    rw [Finset.sum_sub_distrib, hpSum, hqSum, sub_self]
  linarith

/-- Gibbs / proper-scoring bound: no baseline model `q` achieves lower expected surprise than
the true distribution `p`. -/
public theorem crossEntropy_ge_entropy {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hpSum : ∑ a : α, p a = 1) (hqSum : ∑ a : α, q a = 1) :
    shannonEntropy p ≤ crossEntropy p q := by
  have hsub := crossEntropy_sub_entropy hp hq hpSum hqSum
  have hkl := klDiv_nonneg hp hq
  linarith

/-- Calibration uniqueness: `crossEntropy p q = shannonEntropy p` iff `p = q` everywhere. -/
public theorem crossEntropy_eq_entropy_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hpSum : ∑ a : α, p a = 1) (hqSum : ∑ a : α, q a = 1) :
    crossEntropy p q = shannonEntropy p ↔ ∀ a, p a = q a := by
  have hsub := crossEntropy_sub_entropy hp hq hpSum hqSum
  rw [← sub_eq_zero, hsub]
  exact klDiv_eq_zero_iff hp hq

/-- Symmetrized Jeffreys divergence is always non-negative on positive distributions. -/
public theorem jeffreysDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    0 ≤ jeffreysDiv p q := by
  unfold jeffreysDiv
  exact add_nonneg (klDiv_nonneg hp hq) (klDiv_nonneg hq hp)

/-- Symmetrized Jeffreys divergence vanishes if and only if `p` and `q` match pointwise. -/
public theorem jeffreysDiv_eq_zero_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    jeffreysDiv p q = 0 ↔ ∀ a, p a = q a := by
  unfold jeffreysDiv
  constructor
  · intro h
    have h1 := klDiv_nonneg hp hq
    have h2 := klDiv_nonneg hq hp
    have hk : klDiv p q = 0 := by linarith
    exact (klDiv_eq_zero_iff hp hq).mp hk
  · intro h
    have hk1 := (klDiv_eq_zero_iff hp hq).mpr h
    have hk2 := (klDiv_eq_zero_iff hq hp).mpr (fun a => (h a).symm)
    linarith

end CrossEnt
