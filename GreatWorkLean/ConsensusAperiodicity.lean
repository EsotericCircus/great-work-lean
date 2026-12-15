/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consensus Aperiodicity, Two-Cycle Obstruction, and Dobrushin Contraction

Separates valid consensus convergence from the false claim that connectivity plus double
stochasticity alone implies convergence:
1. Bipartite two-cycle counterexample (`[[0, 1], [1, 0]]`): symmetric and doubly stochastic, yet
   `(1, -1)` alternates forever as `(1, -1) ↔ (-1, 1)` (`two_cycle_even`, `two_cycle_odd`).
2. Symmetric two-node lazy averaging `((1 - α)x + αy, αx + (1 - α)y)` preserves the mean
   `(x + y) / 2` and scales the difference by `1 - 2α`, giving strict contraction iff `0 < α < 1`
   (failing at both endpoints `α = 0` and `α = 1`).
3. General finite-`n` Dobrushin minorization theorem: if a row-stochastic matrix `W` on `Fin n`
   dominates a non-negative column minorizer `c j ≤ W i j` with total mass `δ = ∑ j, c j`, then
   every pair of updated coordinates is bounded in difference by `(1 - δ) * (M - m)` whenever
   all inputs lie in `[m, M]`.
-/

namespace ConsensusAperiodicity

open scoped BigOperators

/-- One step of the symmetric `2×2` bipartite swap `[[0, 1], [1, 0]]`. -/
public def swapStep (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.2, p.1)

/-- Repeated swap steps on `(1, -1)` stay `(1, -1)` on even counts and `(-1, 1)` on odd counts. -/
public theorem swapStep_iterate_parity (n : ℕ) :
    (swapStep^[2 * n] (1, -1) = (1, -1)) ∧
    (swapStep^[2 * n + 1] (1, -1) = (-1, 1)) := by
  induction n with
  | zero => simp [swapStep]
  | succ k ih =>
    have heven : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hodd : 2 * (k + 1) + 1 = 2 * (k + 1) + 1 := rfl
    constructor
    · rw [heven, Function.iterate_succ_apply', ih.2]
      simp [swapStep]
    · rw [hodd, Function.iterate_succ_apply', show swapStep^[2 * (k + 1)] (1, -1) = (1, -1) from by
        rw [heven, Function.iterate_succ_apply', ih.2]; simp [swapStep]]
      simp [swapStep]

/-- The symmetric doubly-stochastic two-cycle never equalizes `(1, -1)` at any finite horizon. -/
public theorem two_cycle_never_reaches_consensus (n : ℕ) :
    (swapStep^[n] (1, -1)).1 ≠ (swapStep^[n] (1, -1)).2 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h : swapStep^[n] (1, -1) = (1, -1) := by
      rw [hk, ← two_mul]
      exact (swapStep_iterate_parity k).1
    rw [h]
    norm_num
  · have h : swapStep^[n] (1, -1) = (-1, 1) := by
      rw [hk]
      exact (swapStep_iterate_parity k).2
    rw [h]
    norm_num

/-- One step of lazy symmetric two-node averaging with weight `α`. -/
public def lazyAvg (α : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  ((1 - α) * p.1 + α * p.2, α * p.1 + (1 - α) * p.2)

/-- Lazy symmetric averaging conserves the two-node sum (and mean) identically. -/
public theorem lazyAvg_sum_invariant (α : ℚ) (p : ℚ × ℚ) :
    (lazyAvg α p).1 + (lazyAvg α p).2 = p.1 + p.2 := by
  unfold lazyAvg
  ring

/-- Lazy symmetric averaging scales the two-node gap by `1 - 2α`. -/
public theorem lazyAvg_gap_scale (α : ℚ) (p : ℚ × ℚ) :
    (lazyAvg α p).1 - (lazyAvg α p).2 = (1 - 2 * α) * (p.1 - p.2) := by
  unfold lazyAvg
  ring

/-- After `n` steps of lazy symmetric averaging, the gap equals `(1 - 2α)^n * (p.1 - p.2)`. -/
public theorem lazyAvg_iterate_gap (α : ℚ) (n : ℕ) (p : ℚ × ℚ) :
    ((lazyAvg α)^[n] p).1 - ((lazyAvg α)^[n] p).2 = (1 - 2 * α) ^ n * (p.1 - p.2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', lazyAvg_gap_scale, ih]
    ring

/-- Strict contraction factor `|1 - 2α| < 1` holds on the open interior `0 < α < 1`. -/
public theorem abs_one_sub_two_mul_lt_one {α : ℚ} (h0 : 0 < α) (h1 : α < 1) :
    |1 - 2 * α| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

/-- Under `0 < α < 1`, every non-consensus pair shrinks strictly in `|x - y|` in one step. -/
public theorem lazyAvg_strict_gap_contraction {α : ℚ} (h0 : 0 < α) (h1 : α < 1)
    {p : ℚ × ℚ} (hne : p.1 ≠ p.2) :
    |(lazyAvg α p).1 - (lazyAvg α p).2| < |p.1 - p.2| := by
  rw [lazyAvg_gap_scale, abs_lt]
  rcases lt_trichotomy (p.1 - p.2) 0 with hlt | heq | hgt
  · rw [abs_of_neg hlt]
    constructor <;> nlinarith
  · exact absurd (sub_eq_zero.mp heq) hne
  · rw [abs_of_pos hgt]
    constructor <;> nlinarith

/-- One step of finite-dimensional linear averaging `(W * x)_i = ∑ j, W i j * x j`. -/
public def matrixAvg {n : ℕ} (W : Fin n → Fin n → ℚ) (x : Fin n → ℚ) : Fin n → ℚ :=
  fun i => ∑ j : Fin n, W i j * x j

/-- Dobrushin minorization contraction: if every row of `W` is stochastic (`0 ≤ W i j`,
    `∑ j, W i j = 1`) and dominates a minorizing vector `c j ≥ 0` (`∀ i j, c j ≤ W i j`)
    with total minorization mass `δ = ∑ j, c j`, then any two output coordinates differ by
    at most `(1 - δ) * (M - m)` whenever all input coordinates lie in `[m, M]`. -/
public theorem dobrushin_span_contraction {n : ℕ}
    (W : Fin n → Fin n → ℚ) (c : Fin n → ℚ) (x : Fin n → ℚ)
    (m M : ℚ) (hm : ∀ j, m ≤ x j) (hM : ∀ j, x j ≤ M)
    (hrow_sum : ∀ i, ∑ j : Fin n, W i j = 1)
    (hmin : ∀ i j, c j ≤ W i j) :
    ∀ i₁ i₂ : Fin n,
      matrixAvg W x i₁ - matrixAvg W x i₂ ≤ (1 - ∑ j : Fin n, c j) * (M - m) := by
  intro i₁ i₂
  unfold matrixAvg
  have h1 : ∑ j : Fin n, W i₁ j * x j - ∑ j : Fin n, c j * x j ≤
      (1 - ∑ j : Fin n, c j) * M := by
    have hdiff : ∑ j : Fin n, W i₁ j * x j - ∑ j : Fin n, c j * x j =
        ∑ j : Fin n, (W i₁ j - c j) * x j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hle : ∑ j : Fin n, (W i₁ j - c j) * x j ≤ ∑ j : Fin n, (W i₁ j - c j) * M := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hnn : 0 ≤ W i₁ j - c j := sub_nonneg.mpr (hmin i₁ j)
      exact mul_le_mul_of_nonneg_left (hM j) hnn
    have hsum : ∑ j : Fin n, (W i₁ j - c j) * M = (1 - ∑ j : Fin n, c j) * M := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hrow_sum i₁]
    linarith
  have h2 : (1 - ∑ j : Fin n, c j) * m ≤
      ∑ j : Fin n, W i₂ j * x j - ∑ j : Fin n, c j * x j := by
    have hdiff : ∑ j : Fin n, W i₂ j * x j - ∑ j : Fin n, c j * x j =
        ∑ j : Fin n, (W i₂ j - c j) * x j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hge : ∑ j : Fin n, (W i₂ j - c j) * m ≤ ∑ j : Fin n, (W i₂ j - c j) * x j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hnn : 0 ≤ W i₂ j - c j := sub_nonneg.mpr (hmin i₂ j)
      exact mul_le_mul_of_nonneg_left (hm j) hnn
    have hsum : ∑ j : Fin n, (W i₂ j - c j) * m = (1 - ∑ j : Fin n, c j) * m := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hrow_sum i₂]
    linarith
  linarith

end ConsensusAperiodicity
