/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

import Mathlib.Data.Bool.Basic

/-!
# Coupled Node Autonomy, Interdependence, and Non-Collapse Regimes

Formalizes two-node coupled transition systems `(stepA, stepB)` over `(A, B, I)`:
1. Mutual exclusion between neighbor independence (`IndependentA`) and interdependence
   (`InterdependentA`), plus exact local factorization (`indep_iff_factors`).
2. Mutual exclusion between own-state autonomy (`AutonomousA`) and memorylessness
   (`MemorylessA`).
3. Non-collapse coupled agency (`CoupledAgencyA := AutonomousA ∧ InterdependentA`), proving
   that neither degenerate regime satisfies it while concrete `Bool` systems realize all three
   regimes cleanly (`isolated_witness`, `collapsed_witness`, `xor_coupled_agency`).
4. Associative composition of coupled input histories (`evolveCoupled_append`).
-/

namespace CoupledNode

/-- Coupled state transition system over node spaces `A`, `B` and shared input `I`. -/
public structure CoupledDynamics (A : Type*) (B : Type*) (I : Type*) where
  /-- Update rule for node `A` given `(a, b, i)`. -/
  stepA : A → B → I → A
  /-- Update rule for node `B` given `(b, a, i)`. -/
  stepB : B → A → I → B

/-- Node `A` evolves identically regardless of neighbor state `b`. -/
@[expose] public def IndependentA {A B I : Type*} (D : CoupledDynamics A B I) : Prop :=
  ∀ a b₁ b₂ i, D.stepA a b₁ i = D.stepA a b₂ i

/-- Node `B` evolves identically regardless of neighbor state `a`. -/
@[expose] public def IndependentB {A B I : Type*} (D : CoupledDynamics A B I) : Prop :=
  ∀ b a₁ a₂ i, D.stepB b a₁ i = D.stepB b a₂ i

/-- Changing neighbor `B` changes at least one transition of node `A`. -/
@[expose] public def InterdependentA {A B I : Type*} (D : CoupledDynamics A B I) : Prop :=
  ∃ a b₁ b₂ i, D.stepA a b₁ i ≠ D.stepA a b₂ i

/-- Changing neighbor `A` changes at least one transition of node `B`. -/
@[expose] public def InterdependentB {A B I : Type*} (D : CoupledDynamics A B I) : Prop :=
  ∃ b a₁ a₂ i, D.stepB b a₁ i ≠ D.stepB b a₂ i

/-- Changing node `A`'s own state changes at least one transition (`Own-state sensitivity`). -/
@[expose] public def AutonomousA {A B I : Type*} (D : CoupledDynamics A B I) : Prop :=
  ∃ a₁ a₂ b i, D.stepA a₁ b i ≠ D.stepA a₂ b i

/-- Node `A` completely forgets its own prior state (`stepA` depends only on `(b, i)`). -/
@[expose] public def MemorylessA {A B I : Type*} (D : CoupledDynamics A B I) : Prop :=
  ∀ a₁ a₂ b i, D.stepA a₁ b i = D.stepA a₂ b i

/-- Non-collapse coupled agency: node `A` has both own-state autonomy and neighbor coupling. -/
@[expose] public def CoupledAgencyA {A B I : Type*} (D : CoupledDynamics A B I) : Prop :=
  AutonomousA D ∧ InterdependentA D

/-- Multi-step synchronous evolution along a shared input history. -/
@[expose] public def evolveCoupled {A B I : Type*} (D : CoupledDynamics A B I)
    (s : A × B) (h : List I) : A × B :=
  h.foldl (fun p i => (D.stepA p.1 p.2 i, D.stepB p.2 p.1 i)) s

/-- Independence excludes interdependence on node `A`. -/
public theorem indep_not_interdep {A B I : Type*} (D : CoupledDynamics A B I) :
    IndependentA D → ¬ InterdependentA D := by
  intro hInd ⟨a, b₁, b₂, i, hNe⟩
  exact hNe (hInd a b₁ b₂ i)

/-- Interdependence excludes independence on node `A`. -/
public theorem interdep_not_indep {A B I : Type*} (D : CoupledDynamics A B I) :
    InterdependentA D → ¬ IndependentA D := by
  intro ⟨a, b₁, b₂, i, hNe⟩ hInd
  exact hNe (hInd a b₁ b₂ i)

/-- Own-state autonomy excludes single-step state erasure (`MemorylessA`). -/
public theorem auto_not_memoryless {A B I : Type*} (D : CoupledDynamics A B I) :
    AutonomousA D → ¬ MemorylessA D := by
  intro ⟨a₁, a₂, b, i, hNe⟩ hMem
  exact hNe (hMem a₁ a₂ b i)

/-- Coupled agency strictly rules out neighbor independence. -/
public theorem agency_not_indep {A B I : Type*} (D : CoupledDynamics A B I) :
    CoupledAgencyA D → ¬ IndependentA D :=
  fun hAg => interdep_not_indep D hAg.2

/-- Coupled agency strictly rules out own-state erasure (`MemorylessA`). -/
public theorem agency_not_memoryless {A B I : Type*} (D : CoupledDynamics A B I) :
    CoupledAgencyA D → ¬ MemorylessA D :=
  fun hAg => auto_not_memoryless D hAg.1

/-- `IndependentA D` holds iff node `A`'s step factors through a purely local map `A → I → A`. -/
public theorem indep_iff_factors {A B I : Type*} [Nonempty B] (D : CoupledDynamics A B I) :
    IndependentA D ↔ ∃ f : A → I → A, ∀ a b i, D.stepA a b i = f a i := by
  constructor
  · intro hInd
    obtain ⟨b₀⟩ := ‹Nonempty B›
    refine ⟨fun a i => D.stepA a b₀ i, ?_⟩
    intro a b i
    exact hInd a b b₀ i
  · rintro ⟨f, hf⟩ a b₁ b₂ i
    rw [hf a b₁ i, hf a b₂ i]

/-- Synchronous coupled history evolution composes associatively over list concatenation. -/
public theorem evolveCoupled_append {A B I : Type*} (D : CoupledDynamics A B I)
    (s : A × B) (h₁ h₂ : List I) :
    evolveCoupled D s (h₁ ++ h₂) = evolveCoupled D (evolveCoupled D s h₁) h₂ := by
  unfold evolveCoupled
  exact List.foldl_append

/-- Concrete decoupled witness: each node preserves only its own Boolean state. -/
@[expose] public def isolatedDyn : CoupledDynamics Bool Bool Unit where
  stepA a _ _ := a
  stepB b _ _ := b

/-- Concrete collapsed witness: each node blindly overwrites itself with its neighbor's state. -/
@[expose] public def collapsedDyn : CoupledDynamics Bool Bool Unit where
  stepA _ b _ := b
  stepB _ a _ := a

/-- Concrete coupled-agency witness: mutual Boolean `xor` dependence. -/
@[expose] public def xorCoupledDyn : CoupledDynamics Bool Bool Unit where
  stepA a b _ := xor a b
  stepB b a _ := xor b a

/-- `isolatedDyn` is autonomous and independent, so it lacks coupled agency. -/
public theorem isolated_witness :
    AutonomousA isolatedDyn ∧ IndependentA isolatedDyn ∧ ¬ CoupledAgencyA isolatedDyn := by
  refine ⟨⟨false, true, false, (), by decide⟩, fun a b₁ b₂ i => rfl, ?_⟩
  intro hAg
  exact agency_not_indep isolatedDyn hAg (fun a b₁ b₂ i => rfl)

/-- `collapsedDyn` is interdependent yet memoryless, lacking own-state autonomy. -/
public theorem collapsed_witness :
    InterdependentA collapsedDyn ∧ MemorylessA collapsedDyn ∧ ¬ CoupledAgencyA collapsedDyn := by
  refine ⟨⟨false, false, true, (), by decide⟩, fun a₁ a₂ b i => rfl, ?_⟩
  intro hAg
  exact agency_not_memoryless collapsedDyn hAg (fun a₁ a₂ b i => rfl)

/-- `xorCoupledDyn` realizes genuine `CoupledAgencyA` and neighbor coupling on `B`. -/
public theorem xor_coupled_agency :
    CoupledAgencyA xorCoupledDyn ∧ InterdependentB xorCoupledDyn :=
  ⟨⟨⟨false, true, false, (), by decide⟩, ⟨false, false, true, (), by decide⟩⟩,
    ⟨false, false, true, (), by decide⟩⟩

end CoupledNode
