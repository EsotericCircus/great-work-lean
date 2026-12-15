/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Baseline Updating, Shannon Surprise Shifts, and Sequential Invariance

Formalizes finite-state Bayesian updates and Shannon surprise `surprise p = -log p`:
1. Surprise monotonicity (`surprise_nonneg_of_unit`, `surprise_anti`, `surprise_strictAnti`).
2. Normalization (`bayesUpdate_nonneg`, `bayesUpdate_sum_one`).
3. Exact surprise-shift law around baseline evidence `Z = ∑ a, p a * L a`:
   `surprise (p' a) - surprise (p a) = log Z - log (L a)`, so posterior belief rises
   (and surprise drops) iff `Z < L a` (`bayesUpdate_gt_iff`, `surprise_drop_iff`).
4. Relative re-weighting conservation (`bayesUpdate_tradeoff`): any strict probability gain at
   one outcome forces a strict drop (and strict surprise increase) at some alternative outcome.
5. Uniform-likelihood fixed point (`bayesUpdate_flat_fixed`) and sequential order invariance
   (`bayesUpdate_seq_comm`).
-/

namespace BayesSurprise

/-- Shannon surprise (information content in nats): `-log p`. -/
@[expose] public noncomputable def surprise (p : ℝ) : ℝ :=
  -Real.log p

/-- Marginal evidence (baseline expected likelihood) `∑ a, p a * L a`. -/
@[expose] public noncomputable def bayesEvidence {α : Type*} [Fintype α]
    (p L : α → ℝ) : ℝ :=
  ∑ a : α, p a * L a

/-- Bayesian posterior update `p'(a) = p(a) * L(a) / bayesEvidence p L`. -/
@[expose] public noncomputable def bayesUpdate {α : Type*} [Fintype α]
    (p L : α → ℝ) (a : α) : ℝ :=
  p a * L a / bayesEvidence p L

/-- Probability values in `(0, 1]` have non-negative surprise. -/
public theorem surprise_nonneg_of_unit {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) :
    0 ≤ surprise p := by
  unfold surprise
  have hlog : Real.log p ≤ 0 := Real.log_nonpos (le_of_lt hp) hle
  linarith

/-- Higher probability means weakly lower surprise. -/
public theorem surprise_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    surprise q ≤ surprise p := by
  unfold surprise
  have hlog : Real.log p ≤ Real.log q := Real.log_le_log hp hpq
  linarith

/-- Strictly higher probability means strictly lower surprise. -/
public theorem surprise_strictAnti {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    surprise q < surprise p := by
  unfold surprise
  have hlog : Real.log p < Real.log q := Real.log_lt_log hp hpq
  linarith

/-- Non-negative prior, likelihood, and positive evidence preserve non-negativity. -/
public theorem bayesUpdate_nonneg {α : Type*} [Fintype α] {p L : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hL : ∀ a, 0 ≤ L a) (hZ : 0 < bayesEvidence p L) (a : α) :
    0 ≤ bayesUpdate p L a := by
  unfold bayesUpdate
  exact div_nonneg (mul_nonneg (hp a) (hL a)) (le_of_lt hZ)

/-- Bayesian posterior sums to `1` whenever marginal evidence is non-zero. -/
public theorem bayesUpdate_sum_one {α : Type*} [Fintype α] {p L : α → ℝ}
    (hZ : bayesEvidence p L ≠ 0) :
    ∑ a : α, bayesUpdate p L a = 1 := by
  unfold bayesUpdate
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  change bayesEvidence p L * (bayesEvidence p L)⁻¹ = 1
  exact mul_inv_cancel₀ hZ

/-- Posterior weight strictly exceeds prior weight iff likelihood exceeds baseline evidence. -/
public theorem bayesUpdate_gt_iff {α : Type*} [Fintype α] {p L : α → ℝ}
    {a : α} (hpa : 0 < p a) (hZ : 0 < bayesEvidence p L) :
    p a < bayesUpdate p L a ↔ bayesEvidence p L < L a := by
  unfold bayesUpdate
  rw [lt_div_iff₀ hZ]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Exact Shannon surprise shift: `surprise (p' a) - surprise (p a) = log Z - log (L a)`. -/
public theorem surprise_shift_eq {α : Type*} [Fintype α] {p L : α → ℝ}
    {a : α} (hpa : 0 < p a) (hLa : 0 < L a) (hZ : 0 < bayesEvidence p L) :
    surprise (bayesUpdate p L a) - surprise (p a) =
      Real.log (bayesEvidence p L) - Real.log (L a) := by
  unfold surprise bayesUpdate
  rw [Real.log_div (mul_ne_zero (ne_of_gt hpa) (ne_of_gt hLa)) (ne_of_gt hZ)]
  rw [Real.log_mul (ne_of_gt hpa) (ne_of_gt hLa)]
  ring

/-- Posterior surprise strictly decreases iff likelihood strictly exceeds baseline evidence. -/
public theorem surprise_drop_iff {α : Type*} [Fintype α] {p L : α → ℝ}
    {a : α} (hpa : 0 < p a) (hLa : 0 < L a) (hZ : 0 < bayesEvidence p L) :
    surprise (bayesUpdate p L a) < surprise (p a) ↔ bayesEvidence p L < L a := by
  rw [← sub_neg, surprise_shift_eq hpa hLa hZ, sub_neg]
  exact Real.log_lt_log_iff hZ hLa

/-- Relative conservation trade-off: if normalized prior `p` strictly increases at state `a`
under `bayesUpdate`, then some state `b` strictly loses weight (`p' b < p b`) and, when positive,
strictly increases in surprise. -/
public theorem bayesUpdate_tradeoff {α : Type*} [Fintype α] {p L : α → ℝ}
    (hpSum : ∑ a : α, p a = 1) (hZ : 0 < bayesEvidence p L)
    {a : α} (hGain : p a < bayesUpdate p L a) :
    ∃ b : α, bayesUpdate p L b < p b ∧
      (0 < bayesUpdate p L b → surprise (p b) < surprise (bayesUpdate p L b)) := by
  have hDrop : ∃ b : α, bayesUpdate p L b < p b := by
    by_contra hNo
    push Not at hNo
    have hlt : ∑ b : α, p b < ∑ b : α, bayesUpdate p L b :=
      Finset.sum_lt_sum (fun b _ => hNo b) ⟨a, Finset.mem_univ a, hGain⟩
    rw [hpSum, bayesUpdate_sum_one (ne_of_gt hZ)] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  obtain ⟨b, hb⟩ := hDrop
  exact ⟨b, hb, fun hbPos => surprise_strictAnti hbPos hb⟩

/-- Uniform positive likelihood leaves any normalized distribution unchanged. -/
public theorem bayesUpdate_flat_fixed {α : Type*} [Fintype α] {p L : α → ℝ}
    (hpSum : ∑ a : α, p a = 1) {c : ℝ} (hc : c ≠ 0) (hL : ∀ a, L a = c) :
    bayesUpdate p L = p := by
  have hZ : bayesEvidence p L = c := by
    unfold bayesEvidence
    simp_rw [hL, ← Finset.sum_mul, hpSum, one_mul]
  ext a
  unfold bayesUpdate
  rw [hL a, hZ]
  field_simp [hc]

/-- Sequential updating is invariant to observation order and equals the joint product update. -/
public theorem bayesUpdate_seq_comm {α : Type*} [Fintype α] (p L₁ L₂ : α → ℝ)
    (hZ₁ : bayesEvidence p L₁ ≠ 0) (hZ₂ : bayesEvidence p L₂ ≠ 0)
    (hZ₁₂ : bayesEvidence p (fun a => L₁ a * L₂ a) ≠ 0) :
    bayesUpdate (bayesUpdate p L₁) L₂ = bayesUpdate p (fun a => L₁ a * L₂ a) ∧
      bayesUpdate (bayesUpdate p L₁) L₂ = bayesUpdate (bayesUpdate p L₂) L₁ := by
  have hjoint : ∀ M N : α → ℝ, bayesEvidence p M ≠ 0 →
      bayesEvidence p (fun a => M a * N a) ≠ 0 →
      bayesUpdate (bayesUpdate p M) N = bayesUpdate p (fun a => M a * N a) := by
    intro M N hZM hZMN
    have hE : bayesEvidence (bayesUpdate p M) N =
        bayesEvidence p (fun a => M a * N a) / bayesEvidence p M := by
      unfold bayesEvidence bayesUpdate
      have hterm : ∀ a : α,
          p a * M a / bayesEvidence p M * N a =
            (p a * (M a * N a)) * (bayesEvidence p M)⁻¹ := fun a => by ring
      simp_rw [hterm, ← Finset.sum_mul]
      rw [← div_eq_mul_inv]
      rfl
    ext a
    rw [bayesUpdate, hE]
    unfold bayesUpdate
    field_simp [hZM, hZMN]
  have hZ₂₁ : bayesEvidence p (fun a => L₂ a * L₁ a) ≠ 0 := by
    convert hZ₁₂ using 1
    unfold bayesEvidence
    refine Finset.sum_congr rfl ?_
    intro a _; ring
  have h12 := hjoint L₁ L₂ hZ₁ hZ₁₂
  have h21 := hjoint L₂ L₁ hZ₂ hZ₂₁
  have hsymm : (fun a => L₁ a * L₂ a) = (fun a => L₂ a * L₁ a) := by
    funext a; ring
  refine ⟨h12, ?_⟩
  rw [h12, h21, hsymm]

end BayesSurprise
