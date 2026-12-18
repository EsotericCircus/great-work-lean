/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.CoupledNodeAutonomy
public import GreatWorkLean.BoundaryObservability
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Boolean Coupled-Agency Census, Two-Step XOR Collapse, and Boundary Fiber Accounting

Formalizes the exhaustive `Fin 16` enumeration of two-input Boolean rules (`Bool → Bool → Bool`)
and discrete fiber-partition identities underlying `GreatWorkLean.CoupledNodeAutonomy` and
`GreatWorkLean.BoundaryObservability`:
1. **Exact `10 / 16` Boolean census:** Across all `16` Boolean update rules for node `A`,
   precisely `4` are neighbor-independent, `12` are interdependent, `4` are memoryless, `12` are
   autonomous, and **`10` satisfy coupled agency (`Autonomous ∧ Interdependent`)**.
2. **Equivalence with `CoupledNode`:** Links computable `Fin 16` rules cleanly to
   `CoupledNode.IndependentA`, `InterdependentA`, `AutonomousA`, and `CoupledAgencyA`.
3. **Global `xor` 2-step collapse:** Every `(a, b) : Bool × Bool` evolves under `xorCoupledDyn`
   to `(false, false)` in two steps and remains fixed thereafter (`xor_two_step_collapse`).
4. **Finite fiber conservation:** `∑ o : O, fiberCard b o = Fintype.card A` (`fiber_card_sum_eq`),
   and injectivity holds iff every fiber has cardinality at most `1` (`inj_iff_fiber_le_one`).

This is a deliberately small model: a node is a two-input yes/no (`Bool`) rule, so the `10 / 16`
count is about those 16 rules, not a general claim about agency in larger systems.
-/

namespace BoolCensus

/-- Decode `mask : Fin 16` as a two-input Boolean transition `Bool → Bool → Bool`. -/
@[expose] public def maskRule (mask : Fin 16) (a b : Bool) : Bool :=
  Nat.testBit mask.val (2 * a.toNat + b.toNat)

/-- Build a `CoupledDynamics` whose `A` rule is given by `mask : Fin 16`. -/
@[expose] public def boolDyn (mask : Fin 16) : CoupledNode.CoupledDynamics Bool Bool Unit where
  stepA a b _ := maskRule mask a b
  stepB b _ _ := b

/-- Decidable independence predicate for `maskRule`. -/
@[expose] public def isIndepMask (mask : Fin 16) : Bool :=
  maskRule mask false false == maskRule mask false true &&
    maskRule mask true false == maskRule mask true true

/-- Decidable memorylessness predicate for `maskRule`. -/
@[expose] public def isMemlessMask (mask : Fin 16) : Bool :=
  maskRule mask false false == maskRule mask true false &&
    maskRule mask false true == maskRule mask true true

/-- Exactly `4` of the `16` two-input Boolean transition rules are neighbor-independent. -/
public theorem census_indep_count :
    (Finset.univ.filter fun m : Fin 16 => isIndepMask m = true).card = 4 := by
  decide

/-- Exactly `12` of the `16` two-input Boolean transition rules are neighbor-interdependent. -/
public theorem census_interdep_count :
    (Finset.univ.filter fun m : Fin 16 => isIndepMask m = false).card = 12 := by
  decide

/-- Exactly `4` of the `16` two-input Boolean transition rules are memoryless. -/
public theorem census_memoryless_count :
    (Finset.univ.filter fun m : Fin 16 => isMemlessMask m = true).card = 4 := by
  decide

/-- Exactly `12` of the `16` two-input Boolean transition rules are own-state autonomous. -/
public theorem census_autonomous_count :
    (Finset.univ.filter fun m : Fin 16 => isMemlessMask m = false).card = 12 := by
  decide

/-- Exactly `10` of the `16` Boolean rules realize simultaneous autonomy and interdependence. -/
public theorem census_agency_count :
    (Finset.univ.filter fun m : Fin 16 =>
      isMemlessMask m = false && isIndepMask m = false).card = 10 := by
  decide

/-- `isIndepMask m = true` iff `boolDyn m` satisfies `CoupledNode.IndependentA`. -/
public theorem boolDyn_indep_iff (m : Fin 16) :
    isIndepMask m = true ↔ CoupledNode.IndependentA (boolDyn m) := by
  unfold CoupledNode.IndependentA boolDyn
  revert m
  decide

/-- `isMemlessMask m = false && isIndepMask m = false` iff `boolDyn m` satisfies
`CoupledNode.CoupledAgencyA`. -/
public theorem boolDyn_agency_iff (m : Fin 16) :
    (isMemlessMask m = false && isIndepMask m = false) = true ↔
      CoupledNode.CoupledAgencyA (boolDyn m) := by
  unfold CoupledNode.CoupledAgencyA CoupledNode.AutonomousA CoupledNode.InterdependentA boolDyn
  revert m
  decide

/-- Every Boolean initial pair `(a, b)` settles to `(false, false)` after two steps of
`xorCoupledDyn` and stays fixed at `(false, false)`. -/
public theorem xor_two_step_collapse (s : Bool × Bool) :
    CoupledNode.evolveCoupled CoupledNode.xorCoupledDyn s [(), ()] = (false, false) ∧
      CoupledNode.evolveCoupled CoupledNode.xorCoupledDyn (false, false) [()] = (false, false) := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- Finite fiber cardinality invariant: the sizes of all observation fibers partition `A`. -/
public theorem fiber_card_sum_eq {A O : Type*} [Fintype A] [Fintype O] [DecidableEq O]
    (b : BoundaryObs.Boundary A O) :
    (∑ o : O, (Finset.univ.filter fun a : A => b.observe a = o).card) = Fintype.card A := by
  simpa using (Finset.card_eq_sum_card_fiberwise (f := b.observe)
    (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset O))
    (fun a _ => Finset.mem_univ (b.observe a))).symm

/-- A finite boundary is information-preserving iff every observation fiber has size `≤ 1`. -/
public theorem inj_iff_fiber_le_one {A O : Type*} [Fintype A] [DecidableEq O]
    (b : BoundaryObs.Boundary A O) :
    BoundaryObs.InformationPreserving b ↔
      ∀ o : O, (Finset.univ.filter fun a : A => b.observe a = o).card ≤ 1 := by
  unfold BoundaryObs.InformationPreserving Function.Injective
  constructor
  · intro hinj o
    rw [Finset.card_le_one]
    intro a₁ ha₁ a₂ ha₂
    simp only [Finset.mem_filter] at ha₁ ha₂
    exact hinj (ha₁.2.trans ha₂.2.symm)
  · intro hle a₁ a₂ heq
    have hcard := Finset.card_le_one.mp (hle (b.observe a₁))
    exact hcard a₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, rfl⟩)
      a₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, heq.symm⟩)

end BoolCensus
