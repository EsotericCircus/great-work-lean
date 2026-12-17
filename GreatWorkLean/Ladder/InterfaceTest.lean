/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# What can the transmitter alone tell us?

The physical input is a *chosen* model. A uniform bit selects one of two
orthogonal photon polarizations. An ideal two-output analyzer is either
aligned or turned by 45 degrees. Both outputs count and there is no loss.

The entries below are exact joint probability weights in quarters.
The proofs check their consequences. They do not derive the Born rule,
formalize logarithms, or measure any device.
-/
namespace GreatWorkLean.Ladder.InterfaceTest

inductive Basis where
  | aligned
  | diagonal
  deriving DecidableEq

open Basis

def joint : Basis → Bool → Bool → Nat
  | aligned, x, y => if x = y then 2 else 0
  | diagonal, _, _ => 1

def row (b : Basis) (x : Bool) := joint b x false + joint b x true
def col (b : Basis) (y : Bool) := joint b false y + joint b true y

theorem same_marginals (b : Basis) (z : Bool) :
    row b z = 2 ∧ col b z = 2 := by
  cases b <;> cases z <;> decide

theorem normalized (b : Basis) : row b false + row b true = 4 := by
  cases b <;> decide

-- P(X,Y) = P(X) P(Y), with denominators cleared.
def Independent (b : Basis) : Prop :=
  ∀ x y, 4 * joint b x y = row b x * col b y

theorem diagonal_independent : Independent diagonal := by
  intro x y
  cases x <;> cases y <;> decide

theorem aligned_dependent : ¬ Independent aligned := by
  intro h
  have bad := h false false
  revert bad
  decide

theorem aligned_recovers (x y : Bool) (h : joint aligned x y > 0) :
    x = y := by
  revert h
  cases x <;> cases y <;> decide

-- The probability of guessing the input correctly is hits / 4.
def hits (b : Basis) (guess : Bool → Bool) :=
  joint b (guess false) false + joint b (guess true) true

theorem aligned_perfect : hits aligned id = 4 := by decide

theorem diagonal_chance (guess : Bool → Bool) :
    hits diagonal guess = 2 := by rfl

-- A reading may include energy, speed, pulse duration, or a whole record.
-- If identical for both settings it cannot even decide independence.
-- This also excludes any predictor of exact mutual information from
-- such a reading alone, using the standard equivalence I = 0 iff independent.
theorem shared_reading_insufficient {A : Type} (reading : Basis → A)
    (same : reading aligned = reading diagonal) :
    ¬ ∃ test : A → Prop, ∀ b, test (reading b) ↔ Independent b := by
  rintro ⟨test, correct⟩
  have h := (correct diagonal).mpr diagonal_independent
  rw [← same] at h
  exact aligned_dependent ((correct aligned).mp h)

end GreatWorkLean.Ladder.InterfaceTest
