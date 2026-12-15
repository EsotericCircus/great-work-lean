/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.MassSpeedPowerLadder
public import GreatWorkLean.EpistemicLedger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isometric Cost-Model Bridge and Dimensional Separation

Formalizes the axiom-free interface separating dimensional physical energy `(M, L, T)` from
parameterized state-transition volumetric cost models:
1. `CostModel α C` over an ordered commutative monoid `[AddCommMonoid C] [PartialOrder C]`
   with contravariant `pullback` along maps `β → α`.
2. `StateTransition V` and `volumetricCost st = st.massEquiv * st.velocityScale ^ st.dimExponent`,
   yielding `cubic_scaling_profile` (`m * v ^ 3`), `quadratic_scaling_profile` (`m * v ^ 2`),
   and single-step exponent recursion `volumetricCost_step`.
3. `BridgeMorph α β` certifying multiplicative cost preservation `target = source * isoScale`
   with `0 < isoScale`, including unit-scale equality (`iso_bridge_eq`), composition
   (`bridge_comp_cost`), and exact inversion (`bridge_symm_cost`).
4. Explicit boundary against ungrounded physical conflation (`cubic_quad_dim_distinct`,
   `cubic_quad_unit_iff`, `cubic_quad_scale_unique`), plus customs-gate isolation via
   `EpistemicDerivation`.
-/

universe u v

namespace CostBridge

/-- Ordered algebraic cost interface over an arbitrary carrier type. -/
public class CostModel (α : Type u) (C : Type v) [AddCommMonoid C] [PartialOrder C] where
  /-- Cost assigned to an element of `α`. -/
  cost : α → C

/-- Contravariant pullback of a `CostModel` along an encoding `f : β → α`. -/
@[instance_reducible, expose] public def pullbackCost {α β : Type*} {C : Type*}
    [AddCommMonoid C] [PartialOrder C] (m : CostModel α C) (f : β → α) : CostModel β C :=
  ⟨fun b => m.cost (f b)⟩

/-- Contravariant pullback preserves exact point evaluations. -/
public theorem costModel_pullback_eq {α β : Type*} {C : Type*}
    [AddCommMonoid C] [PartialOrder C] (m : CostModel α C) (f : β → α) (b : β) :
    (pullbackCost m f).cost b = m.cost (f b) :=
  rfl

/-- Parameterized state-transition descriptor with algebraic scaling parameters. -/
public structure StateTransition (V : Type u) where
  /-- Base scalar weight factor. -/
  massEquiv : ℝ
  /-- Base rate / velocity scaling parameter. -/
  velocityScale : ℝ
  /-- Scaling exponent. -/
  dimExponent : ℕ
  /-- Underlying state endomorphism. -/
  transitionMap : V → V

/-- Algebraic volumetric scaling cost `massEquiv * velocityScale ^ dimExponent`. -/
@[expose] public def volumetricCost {V : Type u} (st : StateTransition V) : ℝ :=
  st.massEquiv * st.velocityScale ^ st.dimExponent

/-- Positive-scale homomorphic bridge between two state-transition descriptors. -/
public structure BridgeMorph (α : Type u) (β : Type v) where
  /-- Source state-transition model. -/
  source : StateTransition α
  /-- Target state-transition model. -/
  target : StateTransition β
  /-- Positive conversion multiplier. -/
  isoScale : ℝ
  /-- Positivity witness for the conversion factor. -/
  hScale : 0 < isoScale
  /-- Cost-preservation law across the bridge. -/
  costPreserving : volumetricCost target = volumetricCost source * isoScale

/-- Unit-scale bridge implies exact volumetric cost equality. -/
public theorem iso_bridge_eq {α : Type u} {β : Type v}
    (b : BridgeMorph α β) (hIso : b.isoScale = 1) :
    volumetricCost b.target = volumetricCost b.source := by
  have hcp := b.costPreserving
  rw [hIso, mul_one] at hcp
  exact hcp

/-- Exponent `3` yields the cubic scaling profile `m * v ^ 3` by definition. -/
public theorem cubic_scaling_profile (m v : ℝ) :
    volumetricCost (StateTransition.mk (V := Unit) m v 3 id) = m * v ^ 3 :=
  rfl

/-- Exponent `2` yields the quadratic scaling profile `m * v ^ 2` by definition. -/
public theorem quadratic_scaling_profile (m v : ℝ) :
    volumetricCost (StateTransition.mk (V := Unit) m v 2 id) = m * v ^ 2 :=
  rfl

/-- Incrementing `dimExponent` multiplies `volumetricCost` by `st.velocityScale`. -/
public theorem volumetricCost_step {V : Type u} (st : StateTransition V) :
    volumetricCost { st with dimExponent := st.dimExponent + 1 } =
      volumetricCost st * st.velocityScale := by
  simp only [volumetricCost, pow_succ]
  ring

/-- Non-negative base weight and scaling rate yield non-negative `volumetricCost`. -/
public theorem volumetricCost_nonneg {V : Type u} (st : StateTransition V)
    (hm : 0 ≤ st.massEquiv) (hv : 0 ≤ st.velocityScale) :
    0 ≤ volumetricCost st := by
  unfold volumetricCost
  positivity

/-- Composing two compatible `BridgeMorph` maps scales costs multiplicatively with positive
multiplier `b1.isoScale * b2.isoScale`. -/
public theorem bridge_comp_cost {α β γ : Type*}
    (b1 : BridgeMorph α β) (b2 : BridgeMorph β γ) (hMatch : b2.source = b1.target) :
    0 < b1.isoScale * b2.isoScale ∧
      volumetricCost b2.target = volumetricCost b1.source * (b1.isoScale * b2.isoScale) := by
  refine ⟨mul_pos b1.hScale b2.hScale, ?_⟩
  rw [b2.costPreserving, hMatch, b1.costPreserving]
  ring

/-- Inverting a positive-scale `BridgeMorph` recovers the source cost via `isoScale⁻¹`. -/
public theorem bridge_symm_cost {α : Type u} {β : Type v} (b : BridgeMorph α β) :
    0 < b.isoScale⁻¹ ∧
      volumetricCost b.source = volumetricCost b.target * b.isoScale⁻¹ := by
  refine ⟨inv_pos.mpr b.hScale, ?_⟩
  rw [b.costPreserving, mul_assoc, mul_inv_cancel₀ (ne_of_gt b.hScale), mul_one]

/-- Cubic `(1, 3, -3)` and energy `(1, 2, -2)` triples are dimensionally distinct in `(M, L, T)`. -/
public theorem cubic_quad_dim_distinct : dimMassSpeedPow 3 ≠ dimEnergy :=
  dimMassSpeedPow_three_ne_energy

/-- Unit-scale equality between cubic (`n = 3`) and quadratic (`n = 2`) profiles holds iff
the configuration is degenerate (`m = 0` or `c = 0`) or natural-unit normalized (`c = 1`). -/
public theorem cubic_quad_unit_iff (m c : ℝ) :
    volumetricCost (StateTransition.mk (V := Unit) m c 3 id) =
        volumetricCost (StateTransition.mk (V := Unit) m c 2 id) ↔
      m = 0 ∨ c = 0 ∨ c = 1 := by
  simp only [volumetricCost]
  constructor
  · intro h
    have hfac : m * c ^ 2 * (c - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hmc | hc1
    · rcases mul_eq_zero.mp hmc with rfl | hc2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (sq_eq_zero_iff.mp hc2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp hc1))
  · rintro (rfl | rfl | rfl) <;> ring

/-- Non-degenerate bridging from exponent `3` to exponent `2` forces `isoScale = c⁻¹`. -/
public theorem cubic_quad_scale_unique {α : Type u} {β : Type v}
    (b : BridgeMorph α β) {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hs : b.source = StateTransition.mk m c 3 id)
    (ht : b.target = StateTransition.mk m c 2 id) :
    b.isoScale = c⁻¹ := by
  have hcp := b.costPreserving
  rw [hs, ht] at hcp
  simp only [volumetricCost] at hcp
  have hdiff : m * c ^ 2 * (c * b.isoScale - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hmc | hinv
  · exfalso
    rcases mul_eq_zero.mp hmc with hm0 | hc2
    · exact hm hm0
    · exact hc (sq_eq_zero_iff.mp hc2)
  · have hcb : c * b.isoScale = 1 := sub_eq_zero.mp hinv
    exact eq_inv_of_mul_eq_one_right hcb

/-- Formal customs-gate theorem: for `c ≠ 0`, explicit `c⁻¹` rescaling converts cubic
volumetric cost into `m * c ^ 2`, independent of any empirical hypothesis. -/
public theorem scalingBridge_formal_cond (m c : ℝ) :
    EpistemicDerivation .formal
      (c ≠ 0 → volumetricCost (StateTransition.mk (V := Unit) m c 3 id) * c⁻¹ = m * c ^ 2) := by
  refine EpistemicDerivation.formalProof ?_
  intro hc
  simp only [volumetricCost]
  field_simp [hc]

/-- Customs-gate lift: empirical equivalence hypotheses stay strictly confined to `.hypothesis`
when combined with the formal conversion conditional. -/
public theorem bridge_hypothesis_lift (H : Prop) (m c : ℝ)
    (hH : H → c = 1) :
    EpistemicDerivation .hypothesis
      (volumetricCost (StateTransition.mk (V := Unit) m c 3 id) = m * c ^ 2) := by
  refine EpistemicDerivation.liftHypothesis (EpistemicDerivation.hypothesisClaim (P := H)) ?_
  intro hp
  refine EpistemicDerivation.formalProof ?_
  have hc1 := hH hp
  subst hc1
  simp only [volumetricCost]
  ring

end CostBridge
