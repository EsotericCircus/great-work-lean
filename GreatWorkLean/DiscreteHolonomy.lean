/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Discrete Gauge Invariance and Exactness Obstruction on Cyclic Graphs

Formalizes the discrete 1-cochain core of the Ehrenberg-Siday-Aharonov-Bohm effect
on a directed cycle `ZMod n` (`[NeZero n]`):
1. The closed-loop holonomy sum `∑ i, A i` is strictly invariant under all discrete
   gauge transformations `A i ↦ A i + (χ (i + 1) - χ i)`.
2. A discrete potential `A` is globally exact (`∃ χ, ∀ i, A i = χ (i + 1) - χ i`)
   if and only if its loop holonomy vanishes (`∑ i, A i = 0`).
-/

/-- Discrete coboundary (pure gauge potential) of a 0-cochain `χ` on `ZMod n`. -/
public def discreteGauge {n : ℕ} [NeZero n] (χ : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  χ (i + 1) - χ i

/-- Closed-loop holonomy sum of a discrete 1-cochain `A` around `ZMod n`. -/
public def loopSum {n : ℕ} [NeZero n] (A : ZMod n → ℝ) : ℝ :=
  ∑ i : ZMod n, A i

/-- The loop sum of any pure gauge coboundary vanishes identically. -/
public theorem loopSum_discreteGauge {n : ℕ} [NeZero n] (χ : ZMod n → ℝ) :
    loopSum (discreteGauge χ) = 0 := by
  unfold loopSum discreteGauge
  rw [Finset.sum_sub_distrib]
  have hshift : (∑ i : ZMod n, χ (i + 1)) = ∑ i : ZMod n, χ i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) χ
  rw [hshift, sub_self]

/-- Discrete Gauge Invariance: shifting `A` by any coboundary preserves `loopSum A`. -/
public theorem loopSum_gauge_invariant {n : ℕ} [NeZero n]
    (A χ : ZMod n → ℝ) :
    loopSum (fun i => A i + discreteGauge χ i) = loopSum A := by
  unfold loopSum
  rw [Finset.sum_add_distrib]
  change loopSum A + loopSum (discreteGauge χ) = loopSum A
  rw [loopSum_discreteGauge, add_zero]

/-- Prefix-sum 0-cochain used to witness exactness when `loopSum A = 0`. -/
public def prefixPotential {n : ℕ} [NeZero n] (A : ZMod n → ℝ) (k : ZMod n) : ℝ :=
  ∑ j ∈ Finset.range k.val, A (j : ZMod n)

/-- Exactness Obstruction: a discrete potential on `ZMod n` is globally exact if and
only if its closed-loop holonomy vanishes. -/
public theorem exact_iff_loopSum_eq_zero {n : ℕ} [NeZero n] (A : ZMod n → ℝ) :
    (∃ χ : ZMod n → ℝ, ∀ i : ZMod n, A i = discreteGauge χ i) ↔ loopSum A = 0 := by
  constructor
  · rintro ⟨χ, hχ⟩
    have hfun : A = discreteGauge χ := funext hχ
    rw [hfun]
    exact loopSum_discreteGauge χ
  · intro hzero
    refine ⟨prefixPotential A, fun i => ?_⟩
    unfold discreteGauge prefixPotential
    have hn : 0 < n := NeZero.pos n
    by_cases hlast : i.val + 1 < n
    · have hval : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
        have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_eq_of_lt hlast]
      rw [hval, Finset.sum_range_succ, add_sub_cancel_left]
      simp
    · have hi_eq : i.val + 1 = n := by
        have hlt : i.val < n := i.val_lt
        omega
      have hval0 : (i + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
        by_cases hn1 : n = 1
        · subst hn1; omega
        · have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, hi_eq, Nat.mod_self]
      rw [hval0, Finset.range_zero, Finset.sum_empty, zero_sub]
      have hfull : (∑ j ∈ Finset.range n, A (j : ZMod n)) = loopSum A := by
        refine Finset.sum_bij (fun j _ => (j : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_
          (fun _ _ => rfl)
        · intro a₁ ha₁ a₂ ha₂ h
          have hval : (a₁ : ZMod n).val = (a₂ : ZMod n).val := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (Finset.mem_range.mp ha₁),
            Nat.mod_eq_of_lt (Finset.mem_range.mp ha₂)] at hval
          exact hval
        · intro b _
          exact ⟨b.val, Finset.mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
      have hsplit :
          (∑ j ∈ Finset.range n, A (j : ZMod n)) =
          (∑ j ∈ Finset.range i.val, A (j : ZMod n)) + A i := by
        have hr : Finset.range n = Finset.range (i.val + 1) :=
          congrArg Finset.range hi_eq.symm
        rw [hr, Finset.sum_range_succ]
        simp
      linarith
