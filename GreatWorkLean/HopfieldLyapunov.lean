/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hopfield Lyapunov Descent, Synchronous Oscillation, and Margin Stability

Formalizes discrete-time Hopfield network stability on `Fin n → ℝ`:
1. Exact single-flip energy change identity under symmetric weights.
2. Strict energy descent `ΔE ≤ -2θ` under asynchronous hysteresis deadband `θ` with `W k k ≥ 0`,
   bounding total state transitions by `(E 0 - E_min) / (2θ)`.
3. Explicit 2-node symmetric zero-diagonal counterexample exhibiting a persistent 2-cycle under
   synchronous parallel updates.
4. Weight-perturbation basin stability when local field margins exceed the row L1 perturbation norm.
-/

/-- Symmetry predicate on a finite weight matrix `W : Fin n → Fin n → ℝ`. -/
public def IsSymmMatrix {n : ℕ} (W : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, W i j = W j i

/-- Binary spin-state constraint `s i ∈ {-1, 1}` represented algebraically as `(s i)^2 = 1`. -/
public def IsSpinState {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ i, s i ^ 2 = 1

/-- Local field at node `i` induced by weight matrix `W` and state `s`. -/
public def localField {n : ℕ} (W : Fin n → Fin n → ℝ) (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, W i j * s j

/-- Classical Hopfield Lyapunov energy `E(s) = -1/2 ∑_{i,j} W_{ij} s_i s_j`. -/
public noncomputable def hopfieldEnergy {n : ℕ} (W : Fin n → Fin n → ℝ) (s : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * s i * s j

/-- State obtained by flipping coordinate `k` of `s`. -/
public def flipAt {n : ℕ} (s : Fin n → ℝ) (k : Fin n) (i : Fin n) : ℝ :=
  s i + if i = k then -2 * s k else 0

public theorem flipAt_self {n : ℕ} (s : Fin n → ℝ) (k : Fin n) :
    flipAt s k k = -s k := by
  simp only [flipAt, ↓reduceIte]
  ring

public theorem flipAt_ne {n : ℕ} (s : Fin n → ℝ) {k i : Fin n} (h : i ≠ k) :
    flipAt s k i = s i := by
  simp [flipAt, h]

/-- Exact single-flip energy difference for a symmetric weight matrix `W`. -/
public theorem hopfieldEnergy_flipAt_sub {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : IsSymmMatrix W) (s : Fin n → ℝ) (k : Fin n) :
    hopfieldEnergy W (flipAt s k) - hopfieldEnergy W s =
      2 * s k * localField W s k - 2 * W k k * s k ^ 2 := by
  unfold hopfieldEnergy localField flipAt
  let δ : Fin n → ℝ := fun i => if i = k then -2 * s k else 0
  have hexp : ∀ i j, W i j * (s i + δ i) * (s j + δ j) - W i j * s i * s j =
      δ i * (W i j * s j) + δ j * (W i j * s i) + δ i * (δ j * W i j) := by
    intro i j
    ring
  have hdiff :
      (∑ i : Fin n, ∑ j : Fin n, W i j * (s i + δ i) * (s j + δ j)) -
        (∑ i : Fin n, ∑ j : Fin n, W i j * s i * s j) =
      (∑ i : Fin n, ∑ j : Fin n, δ i * (W i j * s j)) +
        (∑ i : Fin n, ∑ j : Fin n, δ j * (W i j * s i)) +
        (∑ i : Fin n, ∑ j : Fin n, δ i * (δ j * W i j)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, ∑ j : Fin n, δ i * (W i j * s j)) =
      (-2 * s k) * ∑ j : Fin n, W k j * s j := by
    simp_rw [← Finset.mul_sum]
    simp [δ]
  have hs2 : (∑ i : Fin n, ∑ j : Fin n, δ j * (W i j * s i)) =
      (-2 * s k) * ∑ i : Fin n, W k i * s i := by
    rw [Finset.sum_comm]
    have hsym : ∀ j i, δ j * (W i j * s i) = δ j * (W j i * s i) := by
      intro j i
      rw [hW i j]
    simp_rw [hsym, ← Finset.mul_sum]
    simp [δ]
  have hs3 : (∑ i : Fin n, ∑ j : Fin n, δ i * (δ j * W i j)) =
      4 * W k k * s k ^ 2 := by
    simp_rw [← Finset.mul_sum]
    simp only [δ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have htop : -(1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j * (s i + δ i) * (s j + δ j)) -
      -(1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j * s i * s j) =
      -(1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, W i j * (s i + δ i) * (s j + δ j)) -
        (∑ i : Fin n, ∑ j : Fin n, W i j * s i * s j)) := by
    ring
  change -(1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j * (s i + δ i) * (s j + δ j)) -
      -(1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j * s i * s j) =
      2 * s k * (∑ j : Fin n, W k j * s j) - 2 * W k k * s k ^ 2
  rw [htop, hdiff, hs1, hs2, hs3]
  ring

/-- Strict Lyapunov energy drop `ΔE ≤ -2θ` under hysteresis threshold `θ` and `0 ≤ W k k`. -/
public theorem hopfieldEnergy_strict_descent_of_hysteresis {n : ℕ} {W : Fin n → Fin n → ℝ}
    {s : Fin n → ℝ} {k : Fin n} {θ : ℝ}
    (hW : IsSymmMatrix W) (hs : IsSpinState s) (hdiag : 0 ≤ W k k)
    (hθ : s k * localField W s k ≤ -θ) :
    hopfieldEnergy W (flipAt s k) ≤ hopfieldEnergy W s - 2 * θ := by
  have hsub := hopfieldEnergy_flipAt_sub hW s k
  have hsk : s k ^ 2 = 1 := hs k
  rw [hsk, mul_one] at hsub
  linarith

/-- Finite-step bound: any trajectory dropping by at least `2θ` per step is bounded in length. -/
public theorem hysteresis_trajectory_step_bound {E : ℕ → ℝ} {θ E_min : ℝ}
    (hstep : ∀ t, E (t + 1) ≤ E t - 2 * θ) (T : ℕ) (hmin : E_min ≤ E T) :
    2 * θ * (T : ℝ) ≤ E 0 - E_min := by
  have hind : ∀ t : ℕ, E t ≤ E 0 - 2 * θ * (t : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
      have hm := hstep m
      push_cast
      linarith
  have hT := hind T
  linarith

/-- 2-node symmetric zero-diagonal antiferromagnetic weight matrix. -/
public def antiFerroW (i j : Fin 2) : ℝ :=
  if i = j then 0 else -1

/-- Synchronous parallel sign-update operator for `antiFerroW`. -/
public noncomputable def syncSignStep (s : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if 0 ≤ localField antiFerroW s i then 1 else -1

/-- Counterexample: synchronous parallel updates on a symmetric zero-diagonal Hopfield network
can lock into a persistent 2-cycle `(+1, +1) ↔ (-1, -1)`. -/
public theorem sync_antiferromagnetic_two_cycle :
    IsSymmMatrix antiFerroW ∧ (∀ i, antiFerroW i i = 0) ∧
      syncSignStep (fun _ => 1) = (fun _ => -1) ∧
      syncSignStep (fun _ => -1) = (fun _ => 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    simp [antiFerroW]
  · funext i
    fin_cases i <;> norm_num [syncSignStep, localField, antiFerroW, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [syncSignStep, localField, antiFerroW, Fin.sum_univ_two]

/-- Basin stability: if every node's aligned field exceeds `m` and each row's perturbation L1
norm is at most `m`, then `s` remains strictly aligned under `W + ΔW`. -/
public theorem attractor_margin_perturbation_stability {n : ℕ} {W ΔW : Fin n → Fin n → ℝ}
    {s : Fin n → ℝ} {m : ℝ} (hs : ∀ i, |s i| = 1)
    (hmargin : ∀ i, m < s i * localField W s i)
    (hpert : ∀ i, (∑ j : Fin n, |ΔW i j|) ≤ m) (i : Fin n) :
    0 < s i * localField (fun a b => W a b + ΔW a b) s i := by
  have hexp : s i * localField (fun a b => W a b + ΔW a b) s i =
      s i * localField W s i + ∑ j : Fin n, s i * ΔW i j * s j := by
    unfold localField
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    ext j
    ring
  have hterm : ∀ j : Fin n, -|ΔW i j| ≤ s i * ΔW i j * s j := by
    intro j
    have habs : |s i * ΔW i j * s j| = |ΔW i j| := by
      rw [abs_mul, abs_mul, hs i, hs j, one_mul, mul_one]
    have hle := neg_abs_le (s i * ΔW i j * s j)
    rw [habs] at hle
    exact hle
  have hsum : -(∑ j : Fin n, |ΔW i j|) ≤ ∑ j : Fin n, s i * ΔW i j * s j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun j _ => hterm j)
  have hm := hmargin i
  have hp := hpert i
  linarith
