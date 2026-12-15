/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.IsometricCostBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Cost-Model Trace Composition and Multi-Step Landauer Budgets

Extends `GreatWorkLean.IsometricCostBridge` (`CostBridge.StateTransition`, `volumetricCost`,
`BridgeMorph`) and `GreatWorkLean.MassSpeedPowerLadder` (`landauerBits`) from single transitions
to finite execution traces `xs : List (StateTransition V)`:
1. Trace volumetric cost (`traceCost xs`) is additive across concatenated paths
   (`traceCost_nil`, `traceCost_cons`, `traceCost_append`) and non-negative on non-negative traces
   (`traceCost_nonneg`).
2. Homomorphic bridge scaling commutes cleanly with trace summation
   (`traceCost_bridge_scale`, `traceCost_bridge_unit`).
3. Multi-step Landauer bit budgets divide trace cost cleanly by `ε` and add associatively across
   trace concatenation (`traceLandauer_eq_div`, `traceLandauer_append`).
-/

namespace CostTrace

open CostBridge

/-- Cumulative volumetric cost summed across a sequence of state transitions. -/
@[expose] public noncomputable def traceCost {V : Type*} (xs : List (StateTransition V)) : ℝ :=
  (xs.map volumetricCost).sum

/-- Cumulative Landauer bit budget `∑ (volumetricCost st / ε)` along a transition trace. -/
@[expose] public noncomputable def traceLandauerBits {V : Type*} (ε : ℝ)
    (xs : List (StateTransition V)) : ℝ :=
  (xs.map fun st => landauerBits ε (volumetricCost st)).sum

/-- Empty trace has zero cost. -/
public theorem traceCost_nil {V : Type*} : traceCost ([] : List (StateTransition V)) = 0 := by
  simp [traceCost]

/-- Single-step trace prepend identity. -/
public theorem traceCost_cons {V : Type*} (st : StateTransition V)
    (xs : List (StateTransition V)) :
    traceCost (st :: xs) = volumetricCost st + traceCost xs := by
  simp [traceCost]

/-- Path concatenation adds volumetric trace costs cleanly. -/
public theorem traceCost_append {V : Type*} (xs ys : List (StateTransition V)) :
    traceCost (xs ++ ys) = traceCost xs + traceCost ys := by
  simp [traceCost]

/-- Traces with pointwise non-negative weights and rates accumulate non-negative cost. -/
public theorem traceCost_nonneg {V : Type*} (xs : List (StateTransition V))
    (hnn : ∀ st ∈ xs, 0 ≤ st.massEquiv ∧ 0 ≤ st.velocityScale) :
    0 ≤ traceCost xs := by
  induction xs with
  | nil => simp [traceCost]
  | cons st xs ih =>
    rw [traceCost_cons]
    have hst := hnn st (List.mem_cons_self)
    have hrest := ih fun s hs => hnn s (List.mem_cons_of_mem st hs)
    exact add_nonneg (volumetricCost_nonneg st hst.1 hst.2) hrest

/-- Homomorphic trace scaling: if every transition morphism in `bs` carries scale factor `κ`,
target trace cost equals source trace cost multiplied by `κ`. -/
public theorem traceCost_bridge_scale {α β : Type*} (bs : List (BridgeMorph α β)) (κ : ℝ)
    (hκ : ∀ b ∈ bs, b.isoScale = κ) :
    traceCost (bs.map BridgeMorph.target) = traceCost (bs.map BridgeMorph.source) * κ := by
  induction bs with
  | nil => simp [traceCost]
  | cons b bs ih =>
    have hhead : b.isoScale = κ := hκ b List.mem_cons_self
    have htail : traceCost (bs.map BridgeMorph.target) =
        traceCost (bs.map BridgeMorph.source) * κ :=
      ih fun b' hb' => hκ b' (List.mem_cons_of_mem b hb')
    simp only [List.map_cons, traceCost_cons]
    rw [b.costPreserving, hhead, htail]
    ring

/-- Unit-scale bridges preserve cumulative trace costs identically. -/
public theorem traceCost_bridge_unit {α β : Type*} (bs : List (BridgeMorph α β))
    (hunit : ∀ b ∈ bs, b.isoScale = 1) :
    traceCost (bs.map BridgeMorph.target) = traceCost (bs.map BridgeMorph.source) := by
  rw [traceCost_bridge_scale bs 1 hunit, mul_one]

/-- Cumulative Landauer bit budget along `xs` equals `traceCost xs / ε`. -/
public theorem traceLandauer_eq_div {V : Type*} (ε : ℝ) (xs : List (StateTransition V)) :
    traceLandauerBits ε xs = traceCost xs / ε := by
  induction xs with
  | nil => simp [traceLandauerBits, traceCost]
  | cons st xs ih =>
    simp only [traceLandauerBits, List.map_cons, List.sum_cons, traceCost_cons] at ih ⊢
    rw [ih]
    unfold landauerBits
    ring

/-- Path concatenation adds multi-step Landauer bit budgets associatively. -/
public theorem traceLandauer_append {V : Type*} (ε : ℝ)
    (xs ys : List (StateTransition V)) :
    traceLandauerBits ε (xs ++ ys) = traceLandauerBits ε xs + traceLandauerBits ε ys := by
  simp [traceLandauerBits]

end CostTrace
