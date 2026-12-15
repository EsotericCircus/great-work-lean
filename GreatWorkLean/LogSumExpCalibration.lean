/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.DiscretePinskerAndDPI
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Sum-Exp Bounds, Softmax Shift-Invariance, and Log-Sum Equality Characterization

Formalizes convex-analytic properties of Log-Sum-Exp and Softmax over nonempty finite alphabets
together with the exact proportionality condition for `kl_sum_le` equality (Issue `#15` closure):
1. **Softmax normalization & positivity (`softmax_pos`, `softmax_sum_one`, `softmax_lt_one`):**
   Every coordinate strictly lies in `(0, 1]` and sums to `1`, and `< 1` whenever `2 ≤ card α`.
2. **Shift-invariance & monotonicity (`lse_shift_invariance`, `softmax_shift_invariant`,
   `lse_monotone`):** Adding constant `c` shifts `lse` by `c` while leaving `softmax` invariant.
3. **Max-sandwich & `1`-Lipschitz sup bound (`lse_ge_coord`, `lse_le_max_add_log_card`,
   `lse_lipschitz_sup`):** `x a ≤ lse x ≤ M + log |α|` and `|lse x - lse y| ≤ δ` whenever
   `|x a - y a| ≤ δ`.
4. **Log-Sum equality iff (`kl_sum_eq_iff`):** Equality holds in `PinskerDPI.kl_sum_le` if and
   only if `p` and `q` are proportional on `s` (`∀ a ∈ s, p a * Q = q a * P`).
5. **Dual conjugate identity (`softmax_crossEntropy_eq`):** For normalized `p`,
   `∑ p a * (-log (softmax x a)) = lse x - ∑ p a * x a`.
-/

namespace LogSumExp

/-- Total partition function `∑ a, exp (x a)`. -/
@[expose] public noncomputable def partZ {α : Type*} [Fintype α] (x : α → ℝ) : ℝ :=
  ∑ a : α, Real.exp (x a)

/-- Smooth maximum / Log-Sum-Exp `log (∑ a, exp (x a))`. -/
@[expose] public noncomputable def lse {α : Type*} [Fintype α] (x : α → ℝ) : ℝ :=
  Real.log (partZ x)

/-- Softmax probability distribution `exp (x a) / ∑ b, exp (x b)`. -/
@[expose] public noncomputable def softmax {α : Type*} [Fintype α] (x : α → ℝ) (a : α) : ℝ :=
  Real.exp (x a) / partZ x

private theorem partZ_pos {α : Type*} [Fintype α] [Nonempty α] (x : α → ℝ) : 0 < partZ x := by
  unfold partZ
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact Finset.sum_pos (fun a _ => Real.exp_pos (x a)) ⟨a₀, Finset.mem_univ a₀⟩

/-- Every softmax probability coordinate is strictly positive. -/
public theorem softmax_pos {α : Type*} [Fintype α] [Nonempty α] (x : α → ℝ) (a : α) :
    0 < softmax x a := by
  unfold softmax
  exact div_pos (Real.exp_pos (x a)) (partZ_pos x)

/-- Softmax probabilities sum identically to `1`. -/
public theorem softmax_sum_one {α : Type*} [Fintype α] [Nonempty α] (x : α → ℝ) :
    ∑ a : α, softmax x a = 1 := by
  unfold softmax
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  change partZ x * (partZ x)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (partZ_pos x))

/-- Whenever another state `b ≠ a` exists, `softmax x a < 1`. -/
public theorem softmax_lt_one {α : Type*} [Fintype α] (x : α → ℝ) {a b : α} (hne : b ≠ a) :
    softmax x a < 1 := by
  classical
  have hlt : Real.exp (x a) < partZ x := by
    unfold partZ
    have hsplit := Finset.add_sum_erase Finset.univ (fun c => Real.exp (x c)) (Finset.mem_univ a)
    have hrem : 0 < ∑ c ∈ Finset.univ.erase a, Real.exp (x c) :=
      Finset.sum_pos (fun c _ => Real.exp_pos (x c))
        ⟨b, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩⟩
    linarith
  have hpos : 0 < partZ x := lt_trans (Real.exp_pos (x a)) hlt
  unfold softmax
  exact (div_lt_one hpos).mpr hlt

/-- Constant translation invariance of Log-Sum-Exp: `lse (fun a => x a + c) = lse x + c`. -/
public theorem lse_shift_invariance {α : Type*} [Fintype α] [Nonempty α]
    (x : α → ℝ) (c : ℝ) :
    lse (fun a => x a + c) = lse x + c := by
  unfold lse partZ
  have hpt : ∀ a : α, Real.exp (x a + c) = Real.exp (x a) * Real.exp c := fun a =>
    Real.exp_add (x a) c
  simp_rw [hpt, ← Finset.sum_mul]
  have hz : 0 < ∑ a : α, Real.exp (x a) := partZ_pos x
  rw [Real.log_mul (ne_of_gt hz) (ne_of_gt (Real.exp_pos c)), Real.log_exp]

/-- Adding constant `c` to every logit leaves the softmax distribution unchanged. -/
public theorem softmax_shift_invariant {α : Type*} [Fintype α] (x : α → ℝ) (c : ℝ) :
    softmax (fun a => x a + c) = softmax x := by
  ext a
  unfold softmax partZ
  have hpt : ∀ b : α, Real.exp (x b + c) = Real.exp (x b) * Real.exp c := fun b =>
    Real.exp_add (x b) c
  simp_rw [hpt, ← Finset.sum_mul]
  have he : Real.exp c ≠ 0 := ne_of_gt (Real.exp_pos c)
  field_simp [he]

/-- Log-Sum-Exp upper-bounds every coordinate logit: `x a ≤ lse x`. -/
public theorem lse_ge_coord {α : Type*} [Fintype α] (x : α → ℝ) (a : α) :
    x a ≤ lse x := by
  unfold lse
  have hle : Real.exp (x a) ≤ partZ x :=
    Finset.single_le_sum (fun b _ => le_of_lt (Real.exp_pos (x b))) (Finset.mem_univ a)
  rw [← Real.log_exp (x a)]
  exact Real.log_le_log (Real.exp_pos (x a)) hle

/-- Log-Sum-Exp upper bound: if `∀ a, x a ≤ M`, then `lse x ≤ M + log (Fintype.card α)`. -/
public theorem lse_le_max_add_log_card {α : Type*} [Fintype α] [Nonempty α]
    (x : α → ℝ) {M : ℝ} (hx : ∀ a : α, x a ≤ M) :
    lse x ≤ M + Real.log (Fintype.card α : ℝ) := by
  unfold lse partZ
  have hle : ∑ a : α, Real.exp (x a) ≤ (Fintype.card α : ℝ) * Real.exp M := by
    calc
      ∑ a : α, Real.exp (x a) ≤ ∑ _a : α, Real.exp M :=
          Finset.sum_le_sum fun a _ => Real.exp_le_exp.mpr (hx a)
      _ = (Fintype.card α : ℝ) * Real.exp M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hz : 0 < ∑ a : α, Real.exp (x a) := partZ_pos x
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  calc
    Real.log (∑ a : α, Real.exp (x a)) ≤ Real.log ((Fintype.card α : ℝ) * Real.exp M) :=
        Real.log_le_log hz hle
    _ = Real.log (Fintype.card α : ℝ) + M := by
        rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (Real.exp_pos M)), Real.log_exp]
    _ = M + Real.log (Fintype.card α : ℝ) := add_comm _ _

/-- Coordinatewise logit ordering lifts monotonically to `lse`. -/
public theorem lse_monotone {α : Type*} [Fintype α] [Nonempty α]
    {x y : α → ℝ} (hxy : ∀ a : α, x a ≤ y a) :
    lse x ≤ lse y := by
  unfold lse
  have hle : partZ x ≤ partZ y :=
    Finset.sum_le_sum fun a _ => Real.exp_le_exp.mpr (hxy a)
  exact Real.log_le_log (partZ_pos x) hle

/-- Log-Sum-Exp is `1`-Lipschitz with respect to the `L∞` sup norm. -/
public theorem lse_lipschitz_sup {α : Type*} [Fintype α] [Nonempty α]
    {x y : α → ℝ} {δ : ℝ} (hδ : ∀ a : α, |x a - y a| ≤ δ) :
    |lse x - lse y| ≤ δ := by
  have h1 : ∀ a : α, x a ≤ y a + δ := fun a => by
    have := (abs_sub_le_iff.mp (hδ a)).1
    linarith
  have h2 : ∀ a : α, y a ≤ x a + δ := fun a => by
    have := (abs_sub_le_iff.mp (hδ a)).2
    linarith
  have hl1 : lse x ≤ lse y + δ := by
    calc
      lse x ≤ lse (fun a => y a + δ) := lse_monotone h1
      _ = lse y + δ := lse_shift_invariance y δ
  have hl2 : lse y ≤ lse x + δ := by
    calc
      lse y ≤ lse (fun a => x a + δ) := lse_monotone h2
      _ = lse x + δ := lse_shift_invariance x δ
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Equality characterization in the discrete Log-Sum Inequality: `klPointwise P_s Q_s = ∑ kl(p, q)`
holds iff `p` and `q` are proportional on `s` (`∀ a ∈ s, p a * Q_s = q a * P_s`). -/
public theorem kl_sum_eq_iff {α : Type*} (s : Finset α) {p q : α → ℝ}
    (hp : ∀ a ∈ s, 0 < p a) (hq : ∀ a ∈ s, 0 < q a)
    (hP : 0 < ∑ a ∈ s, p a) (hQ : 0 < ∑ a ∈ s, q a) :
    klPointwise (∑ a ∈ s, p a) (∑ a ∈ s, q a) = ∑ a ∈ s, klPointwise (p a) (q a) ↔
      ∀ a ∈ s, p a * (∑ b ∈ s, q b) = q a * (∑ b ∈ s, p b) := by
  set P : ℝ := ∑ a ∈ s, p a
  set Q : ℝ := ∑ a ∈ s, q a
  have hsplit : ∀ a ∈ s, P * klPointwise (p a / P) (q a / Q) =
      p a * Real.log (p a / q a) - p a * Real.log (P / Q) - (p a - (P / Q) * q a) := by
    intro a ha
    unfold klPointwise
    have hpa := ne_of_gt (hp a ha)
    have hqa := ne_of_gt (hq a ha)
    have hP0 := ne_of_gt hP
    have hQ0 := ne_of_gt hQ
    rw [Real.log_div (ne_of_gt (div_pos (hp a ha) hP)) (ne_of_gt (div_pos (hq a ha) hQ))]
    rw [Real.log_div hpa hP0, Real.log_div hqa hQ0, Real.log_div hpa hqa, Real.log_div hP0 hQ0]
    field_simp [hP0, hQ0]
    ring
  have hscaled : P * (∑ a ∈ s, klPointwise (p a / P) (q a / Q)) =
      (∑ a ∈ s, klPointwise (p a) (q a)) - klPointwise P Q := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hsplit]
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hPQ : ∑ a ∈ s, p a - (P / Q) * ∑ a ∈ s, q a = 0 := by
      change P - (P / Q) * Q = 0
      field_simp [ne_of_gt hQ]
      ring
    rw [hPQ, sub_zero]
    unfold klPointwise
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    change (∑ a ∈ s, p a * Real.log (p a / q a)) - P * Real.log (P / Q) =
      ((∑ a ∈ s, p a * Real.log (p a / q a)) - (P - Q)) - (P * Real.log (P / Q) - (P - Q))
    ring
  have hnonneg : ∀ a ∈ s, 0 ≤ klPointwise (p a / P) (q a / Q) := fun a ha =>
    klPointwise_nonneg (div_pos (hp a ha) hP) (div_pos (hq a ha) hQ)
  constructor
  · intro heq a ha
    have hsum0 : ∑ b ∈ s, klPointwise (p b / P) (q b / Q) = 0 := by
      have h0 : P * (∑ b ∈ s, klPointwise (p b / P) (q b / Q)) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hP)
    have hpt0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 a ha
    have hdivEq := (klPointwise_eq_zero_iff (div_pos (hp a ha) hP) (div_pos (hq a ha) hQ)).mp hpt0
    field_simp [ne_of_gt hP, ne_of_gt hQ] at hdivEq
    exact hdivEq.trans (mul_comm P (q a))
  · intro hprop
    have hsum0 : ∑ b ∈ s, klPointwise (p b / P) (q b / Q) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hpaQ : p a * Q = q a * P := hprop a ha
      have hdivEq : p a / P = q a / Q := by
        field_simp [ne_of_gt hP, ne_of_gt hQ]
        exact hpaQ.trans (mul_comm (q a) P)
      exact (klPointwise_eq_zero_iff (div_pos (hp a ha) hP) (div_pos (hq a ha) hQ)).mpr hdivEq
    rw [hsum0, mul_zero] at hscaled
    linarith

/-- Fenchel-Legendre dual identity: cross-entropy of `p` against `softmax x` equals
`lse x - ∑ a, p a * x a` for every normalized `p`. -/
public theorem softmax_crossEntropy_eq {α : Type*} [Fintype α] [Nonempty α]
    (x p : α → ℝ) (hpSum : ∑ a : α, p a = 1) :
    ∑ a : α, p a * (-Real.log (softmax x a)) = lse x - ∑ a : α, p a * x a := by
  have hz : 0 < partZ x := partZ_pos x
  have hpt : ∀ a : α, p a * (-Real.log (softmax x a)) = p a * lse x - p a * x a := fun a => by
    unfold softmax lse
    rw [Real.log_div (ne_of_gt (Real.exp_pos (x a))) (ne_of_gt hz), Real.log_exp]
    ring
  rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_sub_distrib, ← Finset.sum_mul, hpSum,
    one_mul]

end LogSumExp
