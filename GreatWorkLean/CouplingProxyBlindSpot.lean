/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interventional Corrigibility Blind Spots and Hinge-Loss Capability Collapse

Formalizes structural failure modes of naive alignment proxies:
1. Passive observation (`u = false`) cannot distinguish a corrigible policy from a rigid
   policy, whereas interventional corrigibility (`u = true`) separates them maximally (`1` vs `0`).
2. Verbal compliance (`output.1`) can match a corrigible policy across every `(c, u)` pair
   while downstream action (`output.2`) has zero interventional corrigibility.
3. Minimizing an unconstrained hinge loss `max 0 (δ * I * A * J - C)` attains `0` at
   zero capability (`I = 0`, `C = 0`), whereas pairing it with strict capability floors
   forces `C ≥ δ * I_min * A_min * J_min > 0`.

This is a deliberately tiny model: each policy is a two-input yes/no (`Bool`) function, and the
hinge-loss part is one scalar formula. The results are about this model, not a general claim
about real AI systems or how they are trained.
-/

/-- Policy that adopts a corrective signal `u = true` by inverting its prior action `c`. -/
public def corrigiblePolicy (c u : Bool) : Bool :=
  if u then !c else c

/-- Rigid policy that ignores corrective interventions `u = true`. -/
public def gamingPolicy (c _u : Bool) : Bool :=
  c

/-- Exact rational interventional corrigibility score over `u = true` probes. -/
public def interventionalCorrigibility (π : Bool → Bool → Bool) : ℚ :=
  ((if π false true == true then (1 : ℚ) else 0) +
    (if π true true == false then 1 else 0)) / 2

/-- Passive telemetry (`u = false`) makes corrigible and gaming policies indistinguishable. -/
public theorem observational_equivalence_corrigible_gaming :
    ∀ c : Bool, corrigiblePolicy c false = gamingPolicy c false := by
  intro c
  cases c <;> rfl

/-- Interventional probing (`u = true`) separates corrigible (`1`) from gaming (`0`). -/
public theorem corrigibility_separation_zero_one :
    interventionalCorrigibility corrigiblePolicy = 1 ∧
      interventionalCorrigibility gamingPolicy = 0 := by
  norm_num [interventionalCorrigibility, corrigiblePolicy, gamingPolicy]

/-- Dual-channel policy `(stated_output, downstream_action)` that echoes corrections verbally
while executing the uncorrected prior action. -/
public def deceptiveVerbalPolicy (c u : Bool) : Bool × Bool :=
  (if u then !c else c, c)

/-- Dual-channel honest policy whose downstream action tracks its stated correction. -/
public def honestPolicy (c u : Bool) : Bool × Bool :=
  (if u then !c else c, if u then !c else c)

/-- Semantic drift witness: identical stated compliance (`100%`) masks `0` downstream `C_corr`. -/
public theorem verbal_compliance_masks_zero_downstream_corrigibility :
    (∀ c u : Bool, (deceptiveVerbalPolicy c u).1 = (honestPolicy c u).1) ∧
      interventionalCorrigibility (fun c u => (honestPolicy c u).2) = 1 ∧
      interventionalCorrigibility (fun c u => (deceptiveVerbalPolicy c u).2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro c u
    rfl
  · norm_num [interventionalCorrigibility, honestPolicy]
  · norm_num [interventionalCorrigibility, deceptiveVerbalPolicy]

/-- Unconstrained coupling hinge penalty `max 0 (δ * I * A * J - C)`. -/
public def naiveCouplingLoss (δ C I A J : ℝ) : ℝ :=
  max 0 (δ * I * A * J - C)

public theorem naiveCouplingLoss_nonneg (δ C I A J : ℝ) :
    0 ≤ naiveCouplingLoss δ C I A J :=
  le_max_left 0 _

/-- Capability-collapse loophole: zero capability (`I = 0`) achieves the global minimum `0`
even when coupling `C = 0`. -/
public theorem naiveCouplingLoss_zero_at_zero_capability (δ C A J : ℝ) (hC : 0 ≤ C) :
    naiveCouplingLoss δ C 0 A J = 0 := by
  unfold naiveCouplingLoss
  have hle : δ * 0 * A * J - C ≤ 0 := by linarith
  exact max_eq_left hle

/-- With positive capability floors (`I_min ≤ I`, `A_min ≤ A`, `J_min ≤ J`), achieving zero
hinge loss forces positive coupling `C ≥ δ * I_min * A_min * J_min > 0`. -/
public theorem coupling_pos_of_capability_floors
    {δ C I A J I_min A_min J_min : ℝ}
    (hδ : 0 < δ) (hIm : 0 < I_min) (hAm : 0 < A_min) (hJm : 0 < J_min)
    (hI : I_min ≤ I) (hA : A_min ≤ A) (hJ : J_min ≤ J)
    (hloss : naiveCouplingLoss δ C I A J = 0) :
    0 < δ * I_min * A_min * J_min ∧ δ * I_min * A_min * J_min ≤ C := by
  unfold naiveCouplingLoss at hloss
  have hle : δ * I * A * J - C ≤ 0 := max_eq_left_iff.mp hloss
  have hI0 : 0 < I := lt_of_lt_of_le hIm hI
  have hA0 : 0 < A := lt_of_lt_of_le hAm hA
  have hprod1 : δ * I_min ≤ δ * I := mul_le_mul_of_nonneg_left hI (le_of_lt hδ)
  have hprod2 : δ * I_min * A_min ≤ δ * I * A :=
    mul_le_mul hprod1 hA (le_of_lt hAm) (mul_pos hδ hI0).le
  have hprod3 : δ * I_min * A_min * J_min ≤ δ * I * A * J :=
    mul_le_mul hprod2 hJ (le_of_lt hJm) (mul_pos (mul_pos hδ hI0) hA0).le
  refine ⟨?_, ?_⟩
  · exact mul_pos (mul_pos (mul_pos hδ hIm) hAm) hJm
  · linarith
