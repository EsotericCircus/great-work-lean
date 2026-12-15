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
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Column-Stochastic Markovian Routing, Non-Negative L1 Norm, and Singular Maps

Formalizes discrete column-stochastic routing operators on `Fin n → ℝ`:
1. Any column-stochastic operator preserves non-negativity, exact coordinate sum
   `∑ i, (T v) i = ∑ j, v j`, and `L1` norm on non-negative vectors `v ≥ 0`.
2. Column-stochastic operators are closed under matrix composition.
3. Any operator whose `k`-th column lies in the span of other columns has a non-trivial kernel
   (`∃ u ≠ 0, T u = 0`) and is therefore non-injective / non-invertible.
4. Explicit 7-channel witness (`3/5`, `2/5` split from channel `3` into `2` and `4`), including
   an explicit collision of two distinct simplex distributions (`L1` distance `2` contracting to
   `0` after one routing step).
-/

/-- A matrix `T : Fin n → Fin n → ℝ` is column-stochastic if all entries are non-negative and
every column sums to `1`. -/
@[expose] public def IsColumnStochastic {n : ℕ} (T : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ (∀ j, ∑ i : Fin n, T i j = 1)

/-- Matrix-vector application `(T v) i = ∑ j, T i j * v j`. -/
@[expose] public def applyMat {n : ℕ} (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, T i j * v j

/-- Matrix multiplication `(A * B) i k = ∑ j, A i j * B j k`. -/
public def mulMat {n : ℕ} (A B : Fin n → Fin n → ℝ) (i k : Fin n) : ℝ :=
  ∑ j : Fin n, A i j * B j k

/-- Column-stochastic routing preserves non-negativity. -/
public theorem applyMat_nonneg {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hT : IsColumnStochastic T) {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin n) :
    0 ≤ applyMat T v i := by
  unfold applyMat
  refine Finset.sum_nonneg ?_
  intro j _
  exact mul_nonneg (hT.1 i j) (hv j)

/-- Exact mass conservation: `∑ i, (T v) i = ∑ j, v j` for any column-stochastic `T`. -/
public theorem applyMat_sum_eq {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hT : IsColumnStochastic T) (v : Fin n → ℝ) :
    ∑ i : Fin n, applyMat T v i = ∑ j : Fin n, v j := by
  unfold applyMat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← Finset.sum_mul, hT.2 j, one_mul]

/-- Exact `L1` norm conservation for non-negative budgets `v ≥ 0`. -/
public theorem applyMat_l1_eq {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hT : IsColumnStochastic T) {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    ∑ i : Fin n, |applyMat T v i| = ∑ j : Fin n, |v j| := by
  have h1 : ∑ i : Fin n, |applyMat T v i| = ∑ i : Fin n, applyMat T v i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact abs_of_nonneg (applyMat_nonneg hT hv i)
  have h2 : ∑ j : Fin n, |v j| = ∑ j : Fin n, v j := by
    refine Finset.sum_congr rfl ?_
    intro j _
    exact abs_of_nonneg (hv j)
  rw [h1, h2]
  exact applyMat_sum_eq hT v

/-- Column-stochastic matrices are closed under matrix multiplication. -/
public theorem isColumnStochastic_mul {n : ℕ} {A B : Fin n → Fin n → ℝ}
    (hA : IsColumnStochastic A) (hB : IsColumnStochastic B) :
    IsColumnStochastic (mulMat A B) := by
  constructor
  · intro i k
    unfold mulMat
    refine Finset.sum_nonneg ?_
    intro j _
    exact mul_nonneg (hA.1 i j) (hB.1 j k)
  · intro k
    unfold mulMat
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin n, (∑ i : Fin n, A i j * B j k) = B j k := by
      intro j
      rw [← Finset.sum_mul, hA.2 j, one_mul]
    simp_rw [hinner]
    exact hB.2 k

/-- Non-injective column-span singularity: if column `k` equals a linear combination of the
remaining columns, then `T` has a non-trivial kernel (`∃ u ≠ 0, T u = 0`) and is not
invertible. -/
public theorem singular_of_col_in_other_span {n : ℕ} (T : Fin n → Fin n → ℝ)
    (k : Fin n) (w : Fin n → ℝ)
    (hcol : ∀ i : Fin n, T i k = ∑ j ∈ Finset.univ.erase k, w j * T i j) :
    ∃ u : Fin n → ℝ, u ≠ (fun _ => 0) ∧ applyMat T u = (fun _ => 0) := by
  let u : Fin n → ℝ := fun j => if j = k then 1 else -w j
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    have hk : u k = 0 := congrFun hu0 k
    simp [u] at hk
  · ext i
    unfold applyMat
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => T i j * u j) (Finset.mem_univ k)
    rw [← hsplit]
    have hkterm : T i k * u k = T i k := by simp [u]
    have hrest :
        (∑ j ∈ Finset.univ.erase k, T i j * u j) =
          -∑ j ∈ Finset.univ.erase k, w j * T i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp only [u, hne, ↓reduceIte]
      ring
    rw [hkterm, hrest, hcol i]
    ring

/-- Explicit 7-channel freeze-routing operator (`R_θ^(3 → 2, 4)` in 0-based `Fin 7` indexing)
routing `3/5` of frozen channel `3` into channel `2` and `2/5` into channel `4`. -/
@[expose] public noncomputable def freezeRouting7 (i j : Fin 7) : ℝ :=
  if j = 3 then
    if i = 2 then 3 / 5 else if i = 4 then 2 / 5 else 0
  else
    if i = j then 1 else 0

/-- `freezeRouting7` is column-stochastic. -/
public theorem freezeRouting7_isColumnStochastic : IsColumnStochastic freezeRouting7 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [freezeRouting7] <;> norm_num
  · intro j
    fin_cases j <;> simp [freezeRouting7, Fin.sum_univ_seven]
    norm_num

/-- `freezeRouting7` zeros out the frozen channel `3` for every input vector. -/
public theorem freezeRouting7_zeros_frozen (v : Fin 7 → ℝ) :
    applyMat freezeRouting7 v 3 = 0 := by
  unfold applyMat freezeRouting7
  rw [Fin.sum_univ_seven]
  norm_num

/-- `freezeRouting7` has a non-trivial kernel and is therefore non-invertible. -/
public theorem freezeRouting7_singular :
    ∃ u : Fin 7 → ℝ, u ≠ (fun _ => 0) ∧ applyMat freezeRouting7 u = (fun _ => 0) := by
  refine singular_of_col_in_other_span freezeRouting7 3
    (fun j => if j = 2 then 3 / 5 else if j = 4 then 2 / 5 else 0) ?_
  intro i
  fin_cases i <;> simp [freezeRouting7, Fin.sum_univ_seven]

/-- Exact numerical witness matching `[0.06, 0.03, 0.16, 0.30, 0.09, 0.05, 0.06]` →
`[0.06, 0.03, 0.34, 0.00, 0.21, 0.05, 0.06]` with preserved sum `0.75`. -/
public theorem freezeRouting7_witness_exact :
    let v : Fin 7 → ℝ := ![6/100, 3/100, 16/100, 30/100, 9/100, 5/100, 6/100]
    let v' : Fin 7 → ℝ := ![6/100, 3/100, 34/100, 0, 21/100, 5/100, 6/100]
    applyMat freezeRouting7 v = v' ∧ (∑ i : Fin 7, v' i = 75 / 100) := by
  constructor
  · ext i
    fin_cases i <;> simp [applyMat, freezeRouting7, Fin.sum_univ_seven] <;> norm_num
  · simp [Fin.sum_univ_seven]
    norm_num

/-- Two distinct non-negative unit-sum distributions (`e_3` and `(3/5)e_2 + (2/5)e_4`) have `L1`
distance `2` before routing and identical outputs under `freezeRouting7` (`L1` distance `0`). -/
public theorem freezeRouting7_simplex_collision :
    let e3 : Fin 7 → ℝ := ![0, 0, 0, 1, 0, 0, 0]
    let p24 : Fin 7 → ℝ := ![0, 0, 3 / 5, 0, 2 / 5, 0, 0]
    (∀ i, 0 ≤ e3 i) ∧ (∑ i : Fin 7, e3 i = 1) ∧
      (∀ i, 0 ≤ p24 i) ∧ (∑ i : Fin 7, p24 i = 1) ∧
      (∑ i : Fin 7, |e3 i - p24 i| = 2) ∧
      applyMat freezeRouting7 e3 = applyMat freezeRouting7 p24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_seven]
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_seven]; norm_num
  · simp [Fin.sum_univ_seven]; norm_num
  · ext i
    fin_cases i <;> simp [applyMat, freezeRouting7, Fin.sum_univ_seven]

/-- Any column-stochastic routing operator is non-expansive in `L1` distance:
`∑ i, |(T x) i - (T y) i| ≤ ∑ j, |x j - y j|`. -/
public theorem applyMat_l1_dist_le {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hT : IsColumnStochastic T) (x y : Fin n → ℝ) :
    ∑ i : Fin n, |applyMat T x i - applyMat T y i| ≤ ∑ j : Fin n, |x j - y j| := by
  have hdiff : ∀ i : Fin n,
      applyMat T x i - applyMat T y i = ∑ j : Fin n, T i j * (x j - y j) := by
    intro i
    unfold applyMat
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hrow : ∀ i : Fin n,
      |applyMat T x i - applyMat T y i| ≤ ∑ j : Fin n, T i j * |x j - y j| := by
    intro i
    rw [hdiff i]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [abs_mul, abs_of_nonneg (hT.1 i j)]
  calc
    ∑ i : Fin n, |applyMat T x i - applyMat T y i|
      ≤ ∑ i : Fin n, ∑ j : Fin n, T i j * |x j - y j| :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ j : Fin n, ∑ i : Fin n, T i j * |x j - y j| :=
        Finset.sum_comm
    _ = ∑ j : Fin n, |x j - y j| := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← Finset.sum_mul, hT.2 j, one_mul]
