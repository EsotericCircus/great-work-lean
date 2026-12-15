/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Inseparability and Mutual Information Factorization

Formalizes Gibbs' inequality and exact independence characterization over finite joint
probability distributions `P : α × β → ℝ`:
1. Pointwise KL divergence term `p * log (p / q) - (p - q)` is non-negative for `p, q > 0`
   and vanishes if and only if `p = q`.
2. Mutual information `I(A : B) = ∑ a b, P (a, b) * log (P (a, b) / (P_A a * P_B b))` is
   non-negative on strictly positive normalized joint distributions.
3. Zero mutual information holds if and only if the joint kernel factorizes exactly as the
   product of its marginals (`P (a, b) = P_A a * P_B b` for all `a, b`).
-/

/-- Non-negative Bregman/KL generator `p * log (p / q) - (p - q)`. -/
@[expose] public noncomputable def klPointwise (p q : ℝ) : ℝ :=
  p * Real.log (p / q) - (p - q)

/-- Gibbs pointwise non-negativity: `0 ≤ p * log (p / q) - (p - q)` for `p, q > 0`. -/
public theorem klPointwise_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ klPointwise p q := by
  unfold klPointwise
  have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hinv : Real.log (q / p) = -Real.log (p / q) := by
    rw [← inv_div, Real.log_inv]
  have hmul : p * (-Real.log (p / q)) ≤ p * (q / p - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp)
  have hpq : p * (q / p - 1) = q - p := by
    field_simp [ne_of_gt hp]
  linarith

/-- Strict convexity equality case: `klPointwise p q = 0 ↔ p = q` for `p, q > 0`. -/
public theorem klPointwise_eq_zero_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    klPointwise p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    unfold klPointwise at hzero
    have hlog_inv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← inv_div, Real.log_inv]
    have hpq : p * (q / p - 1) = q - p := by
      field_simp [ne_of_gt hp]
    have hmul_inv : p * Real.log (q / p) = -(p * Real.log (p / q)) := by
      rw [hlog_inv]
      ring
    have heq_mul : p * Real.log (q / p) = p * (q / p - 1) := by
      linarith
    have hlog_eq : Real.log (q / p) = q / p - 1 :=
      mul_left_cancel₀ (ne_of_gt hp) heq_mul
    let y : ℝ := Real.log (q / p)
    have hexp_y : Real.exp y = q / p := Real.exp_log (div_pos hq hp)
    have hy_eq : y + 1 = Real.exp y := by
      change Real.log (q / p) + 1 = Real.exp (Real.log (q / p))
      rw [Real.exp_log (div_pos hq hp)]
      linarith
    have hy0 : y = 0 := by
      by_contra hne
      have hlt : y + 1 < Real.exp y := Real.add_one_lt_exp hne
      linarith
    have hdiv1 : q / p = 1 := by
      rw [← hexp_y, hy0, Real.exp_zero]
    exact ((div_eq_one_iff_eq (ne_of_gt hp)).mp hdiv1).symm
  · rintro rfl
    unfold klPointwise
    simp [ne_of_gt hp]

/-- First marginal distribution `P_A a = ∑ b, P (a, b)`. -/
public def margFst {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (a : α) : ℝ :=
  ∑ b : β, P (a, b)

/-- Second marginal distribution `P_B b = ∑ a, P (a, b)`. -/
public def margSnd {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (b : β) : ℝ :=
  ∑ a : α, P (a, b)

/-- Mutual information `I(A : B)` of a finite joint distribution `P : α × β → ℝ`. -/
public noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) : ℝ :=
  ∑ a : α, ∑ b : β, P (a, b) * Real.log (P (a, b) / (margFst P a * margSnd P b))

private theorem margFst_pos {α β : Type*} [Fintype α] [Fintype β]
    {P : α × β → ℝ} (hpos : ∀ ab, 0 < P ab) (a : α) (b : β) :
    0 < margFst P a := by
  unfold margFst
  have hle : P (a, b) ≤ ∑ b' : β, P (a, b') :=
    Finset.single_le_sum (fun b' _ => (hpos (a, b')).le) (Finset.mem_univ b)
  linarith [hpos (a, b)]

private theorem margSnd_pos {α β : Type*} [Fintype α] [Fintype β]
    {P : α × β → ℝ} (hpos : ∀ ab, 0 < P ab) (a : α) (b : β) :
    0 < margSnd P b := by
  unfold margSnd
  have hle : P (a, b) ≤ ∑ a' : α, P (a', b) :=
    Finset.single_le_sum (fun a' _ => (hpos (a', b)).le) (Finset.mem_univ a)
  linarith [hpos (a, b)]

private theorem mutualInfo_eq_sum_klPointwise {α β : Type*} [Fintype α] [Fintype β]
    {P : α × β → ℝ} (hsum : (∑ ab : α × β, P ab) = 1) :
    mutualInfo P =
      ∑ a : α, ∑ b : β, klPointwise (P (a, b)) (margFst P a * margSnd P b) := by
  have hsum_ab : (∑ a : α, ∑ b : β, P (a, b)) = 1 := by
    rw [← Fintype.sum_prod_type (fun ab : α × β => P ab)]
    exact hsum
  have hsum_fst : (∑ a : α, margFst P a) = 1 := by
    unfold margFst
    exact hsum_ab
  have hsum_snd : (∑ b : β, margSnd P b) = 1 := by
    unfold margSnd
    rw [Finset.sum_comm]
    exact hsum_ab
  have hsum_prod : (∑ a : α, ∑ b : β, margFst P a * margSnd P b) = 1 := by
    rw [← Finset.sum_mul_sum, hsum_fst, hsum_snd, mul_one]
  unfold mutualInfo klPointwise
  simp_rw [Finset.sum_sub_distrib]
  linarith

/-- Non-negativity of mutual information (`0 ≤ I(A : B)`) on positive distributions. -/
public theorem mutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {P : α × β → ℝ} (hpos : ∀ ab, 0 < P ab) (hsum : (∑ ab : α × β, P ab) = 1) :
    0 ≤ mutualInfo P := by
  rw [mutualInfo_eq_sum_klPointwise hsum]
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
  exact klPointwise_nonneg (hpos (a, b))
    (mul_pos (margFst_pos hpos a b) (margSnd_pos hpos a b))

/-- Exact statistical inseparability theorem: `I(A : B) = 0` iff `P` factorizes as
`P (a, b) = P_A a * P_B b` everywhere. -/
public theorem mutualInfo_eq_zero_iff_factorizes {α β : Type*} [Fintype α] [Fintype β]
    {P : α × β → ℝ} (hpos : ∀ ab, 0 < P ab) (hsum : (∑ ab : α × β, P ab) = 1) :
    mutualInfo P = 0 ↔ ∀ a b, P (a, b) = margFst P a * margSnd P b := by
  rw [mutualInfo_eq_sum_klPointwise hsum]
  have hnn_inner : ∀ a : α,
      0 ≤ ∑ b : β, klPointwise (P (a, b)) (margFst P a * margSnd P b) := by
    intro a
    refine Finset.sum_nonneg (fun b _ => ?_)
    exact klPointwise_nonneg (hpos (a, b))
      (mul_pos (margFst_pos hpos a b) (margSnd_pos hpos a b))
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn_inner a)]
  constructor
  · intro hall a b
    have ha := hall a (Finset.mem_univ a)
    have hnn_pt : ∀ b' : β,
        0 ≤ klPointwise (P (a, b')) (margFst P a * margSnd P b') := by
      intro b'
      exact klPointwise_nonneg (hpos (a, b'))
        (mul_pos (margFst_pos hpos a b') (margSnd_pos hpos a b'))
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hnn_pt b')] at ha
    have hb := ha b (Finset.mem_univ b)
    exact (klPointwise_eq_zero_iff (hpos (a, b))
      (mul_pos (margFst_pos hpos a b) (margSnd_pos hpos a b))).mp hb
  · intro hfac a _
    refine Finset.sum_eq_zero (fun b _ => ?_)
    exact (klPointwise_eq_zero_iff (hpos (a, b))
      (mul_pos (margFst_pos hpos a b) (margSnd_pos hpos a b))).mpr (hfac a b)
