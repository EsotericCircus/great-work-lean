/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.CoupledNodeAutonomy
public import GreatWorkLean.SimplexRoutingRecovery
public import Mathlib.Data.Fintype.Card

/-!
# Observational Boundaries, Hidden Differences, and Injective Lift Conditions

Formalizes partial observation interfaces `Boundary A O` over internal state spaces `A` and
observation alphabets `O`:
1. Equivalence relation properties of `ObsEquiv B` (`obsEquiv_refl`, `obsEquiv_symm`,
   `obsEquiv_trans`).
2. Exact dichotomy `HiddenDifference B ↔ ¬ InformationPreserving B` (`hiddenDiff_iff_not_inj`,
   `inj_no_hiddenDiff`).
3. Composition irreversibility: `comp` preserves injectivity (`comp_inj`), while any inner
   `HiddenDifference` propagates permanently through arbitrary post-processing
   (`hiddenDiff_comp_left`).
4. Finite pigeonhole obstruction (`pigeonhole_hiddenDiff`): compressing strictly more internal
   states than available observation symbols guarantees a `HiddenDifference`.
5. Coupled-dynamics masking (`masked_interdep_witness`): a lossy projection boundary can hide
   genuine `InterdependentA` transitions from external observers.
6. Explicit routing bridge (`routing_has_hiddenDiff`, `augmented_info_preserving`,
   `augmented_no_hiddenDiff`): `freezeRouting7` fails injectivity via simplex collision, while
   augmenting the boundary with its single kernel coordinate `x 3` eliminates all hidden
   differences.
-/

namespace BoundaryObs

/-- An observation boundary exposing `observe : A → O` from internal state `A`. -/
public structure Boundary (A : Type*) (O : Type*) where
  /-- Projection from internal state to observable symbol. -/
  observe : A → O

/-- Sequential boundary composition: observe `A` through `B₁`, then post-process via `B₂`. -/
@[expose] public def comp {A B C : Type*} (b₂ : Boundary B C) (b₁ : Boundary A B) :
    Boundary A C :=
  ⟨fun a => b₂.observe (b₁.observe a)⟩

/-- Two internal states are observationally equivalent under `b` iff their projections match. -/
@[expose] public def ObsEquiv {A O : Type*} (b : Boundary A O) (a₁ a₂ : A) : Prop :=
  b.observe a₁ = b.observe a₂

/-- A boundary hides a distinction iff two distinct internal states share the same observation. -/
@[expose] public def HiddenDifference {A O : Type*} (b : Boundary A O) : Prop :=
  ∃ a₁ a₂ : A, a₁ ≠ a₂ ∧ ObsEquiv b a₁ a₂

/-- A boundary is information-preserving iff `b.observe` is injective. -/
@[expose] public def InformationPreserving {A O : Type*} (b : Boundary A O) : Prop :=
  Function.Injective b.observe

/-- Observational equivalence is reflexive. -/
public theorem obsEquiv_refl {A O : Type*} (b : Boundary A O) (a : A) :
    ObsEquiv b a a :=
  rfl

/-- Observational equivalence is symmetric. -/
public theorem obsEquiv_symm {A O : Type*} (b : Boundary A O) {a₁ a₂ : A} :
    ObsEquiv b a₁ a₂ → ObsEquiv b a₂ a₁ :=
  Eq.symm

/-- Observational equivalence is transitive. -/
public theorem obsEquiv_trans {A O : Type*} (b : Boundary A O) {a₁ a₂ a₃ : A} :
    ObsEquiv b a₁ a₂ → ObsEquiv b a₂ a₃ → ObsEquiv b a₁ a₃ :=
  Eq.trans

/-- A boundary hides distinctions if and only if its observation map fails injectivity. -/
public theorem hiddenDiff_iff_not_inj {A O : Type*} (b : Boundary A O) :
    HiddenDifference b ↔ ¬ InformationPreserving b := by
  unfold HiddenDifference InformationPreserving ObsEquiv Function.Injective
  constructor
  · rintro ⟨a₁, a₂, hne, heq⟩ hinj
    exact hne (hinj heq)
  · intro hnot
    by_contra hnone
    apply hnot
    intro a₁ a₂ heq
    by_contra hne
    exact hnone ⟨a₁, a₂, hne, heq⟩

/-- Any information-preserving boundary eliminates all hidden distinctions. -/
public theorem inj_no_hiddenDiff {A O : Type*} (b : Boundary A O)
    (h : InformationPreserving b) : ¬ HiddenDifference b :=
  fun hhd => (hiddenDiff_iff_not_inj b).mp hhd h

/-- Composing two information-preserving boundaries yields an information-preserving boundary. -/
public theorem comp_inj {A B C : Type*} {b₂ : Boundary B C} {b₁ : Boundary A B}
    (h₂ : InformationPreserving b₂) (h₁ : InformationPreserving b₁) :
    InformationPreserving (comp b₂ b₁) :=
  fun _ _ h => h₁ (h₂ h)

/-- Data-processing irreversibility: any inner `HiddenDifference` persists after outer
post-processing `b₂`. -/
public theorem hiddenDiff_comp_left {A B C : Type*} (b₂ : Boundary B C) {b₁ : Boundary A B}
    (h : HiddenDifference b₁) : HiddenDifference (comp b₂ b₁) := by
  rcases h with ⟨a₁, a₂, hne, heq⟩
  exact ⟨a₁, a₂, hne, congrArg b₂.observe heq⟩

/-- Finite pigeonhole bound: mapping `A` into a strictly smaller finite observation alphabet `O`
forces a `HiddenDifference`. -/
public theorem pigeonhole_hiddenDiff {A O : Type*} [Fintype A] [Fintype O]
    (b : Boundary A O) (hcard : Fintype.card O < Fintype.card A) :
    HiddenDifference b := by
  rw [hiddenDiff_iff_not_inj]
  intro hinj
  exact absurd (Fintype.card_le_of_injective b.observe hinj) (not_le_of_gt hcard)

/-- Concrete masked-coupling witness: a two-bit system `(A = Bool × Bool, B = Bool)` has
genuine `InterdependentA` dynamics while the first-coordinate boundary renders neighbor-induced
changes completely indistinguishable (`ObsEquiv`). -/
public theorem masked_interdep_witness :
    let D : CoupledNode.CoupledDynamics (Bool × Bool) Bool Unit :=
      { stepA := fun a b _ => (a.1, xor a.2 b)
        stepB := fun b _ _ => b }
    let proj : Boundary (Bool × Bool) Bool := ⟨Prod.fst⟩
    CoupledNode.InterdependentA D ∧
      HiddenDifference proj ∧
      ∀ a b₁ b₂ i, ObsEquiv proj (D.stepA a b₁ i) (D.stepA a b₂ i) := by
  refine ⟨⟨(false, false), false, true, (), by decide⟩, ⟨(false, false), (false, true),
    by decide, rfl⟩, fun _ _ _ _ => rfl⟩

/-- The bare 7-channel freeze routing boundary admits a hidden distinction on the simplex. -/
@[expose] public noncomputable def routingBoundary : Boundary (Fin 7 → ℝ) (Fin 7 → ℝ) :=
  ⟨applyMat freezeRouting7⟩

/-- `routingBoundary` hides the collision between `e₃` and `(3/5)e₂ + (2/5)e₄`. -/
public theorem routing_has_hiddenDiff : HiddenDifference routingBoundary := by
  have hcol := freezeRouting7_simplex_collision
  dsimp only at hcol
  refine ⟨![0, 0, 0, 1, 0, 0, 0], ![0, 0, 3 / 5, 0, 2 / 5, 0, 0], ?_, hcol.2.2.2.2.2⟩
  intro hEq
  have h3 := congrFun hEq 3
  norm_num at h3

/-- Augmenting `routingBoundary` with the single coordinate `x 3` eliminates lossiness. -/
@[expose] public noncomputable def augRoutingBoundary :
    Boundary (Fin 7 → ℝ) ((Fin 7 → ℝ) × ℝ) :=
  ⟨fun x => (applyMat freezeRouting7 x, x 3)⟩

/-- Augmenting `freezeRouting7` with `x 3` renders the boundary globally injective. -/
public theorem augmented_info_preserving : InformationPreserving augRoutingBoundary := by
  intro x₁ x₂ h
  have hF : applyMat freezeRouting7 x₁ = applyMat freezeRouting7 x₂ := congrArg Prod.fst h
  have h3 : x₁ 3 = x₂ 3 := congrArg Prod.snd h
  calc
    x₁ = SimplexRouting7.recover7 (applyMat freezeRouting7 x₁) (x₁ 3) :=
        (SimplexRouting7.freeze7_recover_left_inv x₁).symm
    _ = SimplexRouting7.recover7 (applyMat freezeRouting7 x₂) (x₂ 3) := by rw [hF, h3]
    _ = x₂ := SimplexRouting7.freeze7_recover_left_inv x₂

/-- Consequently, `augRoutingBoundary` has zero hidden differences across `Fin 7 → ℝ`. -/
public theorem augmented_no_hiddenDiff : ¬ HiddenDifference augRoutingBoundary :=
  inj_no_hiddenDiff augRoutingBoundary augmented_info_preserving

end BoundaryObs
