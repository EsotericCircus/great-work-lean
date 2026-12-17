/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Light in flight and the age of a readable record


Part 1 checks the algebra of a quadratic moment in integer units.
Part 2 models equal-energy rays emitted from one origin at different times.
Part 3 compares two readers of the very same pair of records.
No theorem here asserts a law of electromagnetism or a theory of time.
-/
namespace GreatWorkLean.Ladder.DeepTime

-- Q(t) = Q(0) + 2 D(0) t + U c² t², with U = m c².
def moment (m c q d t : Int) := q + 2*d*t + m*c^4*t^2
def radial (m c d t : Int) := d + m*c^4*t

theorem second_difference (m c q d t h : Int) :
    moment m c q d (t+h) - 2*moment m c q d t + moment m c q d (t-h)
      = 2*m*c^4*h^2 := by
  unfold moment
  grind

theorem clock_increment (m c d t h : Int) :
    radial m c d (t+h) - radial m c d t = m*c^4*h := by
  unfold radial
  grind

-- A signed displacement from a reference time s with D(s) = 0.
theorem time_from_minimum (m c d t s : Int) (hs : radial m c d s = 0) :
    radial m c d t = m*c^4*(t-s) := by
  have h := clock_increment m c d s (t-s)
  rw [show s + (t-s) = t by omega, hs, Int.sub_zero] at h
  exact h

theorem opposite_times_same_size (m c q t : Int) :
    moment m c q 0 t = moment m c q 0 (-t) := by
  unfold moment
  grind

-- All rays have energy e. Ages are in ticks from their own emissions.
-- h is a common subsequent time step, with all three rays still in flight.
structure Ages where
  a : Int
  b : Int
  z : Int

def Q (e c h : Int) (r : Ages) :=
  e*((c*(r.a+h))^2 + (c*(r.b+h))^2 + (c*(r.z+h))^2)

def D (e c h : Int) (r : Ages) :=
  e*c^2*((r.a+h) + (r.b+h) + (r.z+h))

def oldest (r : Ages) := max r.a (max r.b r.z)
def positive (r : Ages) := 0 < r.a ∧ 0 < r.b ∧ 0 < r.z
def historyA : Ages := ⟨1,4,4⟩
def historyB : Ages := ⟨2,2,5⟩

theorem same_curves (e c h : Int) :
    Q e c h historyA = Q e c h historyB ∧
    D e c h historyA = D e c h historyB := by
  unfold Q D historyA historyB
  constructor <;> grind

theorem different_oldest : oldest historyA = 4 ∧ oldest historyB = 5 := by
  decide

theorem no_oldest_from_curves (e c : Int) :
    ¬ ∃ f : (Int → Int × Int) → Int,
      ∀ r : Ages, positive r → f (fun h => (Q e c h r, D e c h r)) = oldest r := by
  rintro ⟨f, good⟩
  have eq : (fun h => (Q e c h historyA, D e c h historyA)) =
            (fun h => (Q e c h historyB, D e c h historyB)) := by
    funext h
    rw [(same_curves e c h).1, (same_curves e c h).2]
  have bad := congrArg f eq
  rw [good historyA (by unfold positive; decide), good historyB (by unfold positive; decide),
      different_oldest.1, different_oldest.2] at bad
  contradiction

-- A third moment of the individual ages distinguishes this pair even
-- though arbitrarily many samples of the second moment cannot.
def cubes (h : Int) (r : Ages) := (r.a+h)^3 + (r.b+h)^3 + (r.z+h)^3

theorem extra_observable (h : Int) :
    cubes h historyB - cubes h historyA = 12 := by
  unfold cubes historyA historyB
  grind

-- A receiver records one of two labeled input bits.
-- The young and old bits can vary independently.
def readBit (selectOld young old : Bool) := if selectOld then old else young

theorem old_readable (young old : Bool) : readBit true young old = old := rfl

theorem young_only_cannot_recover_old :
    ¬ ∃ decode : Bool → Bool, ∀ young old, decode (readBit false young old) = old := by
  rintro ⟨decode, correct⟩
  have a : decode false = false := correct false false
  have b : decode false = true := correct false true
  rw [a] at b
  contradiction

-- Exact lagged correlation on the four equally likely bit pairs.
def sign (b : Bool) : Int := if b then 1 else -1
def product (s y o : Bool) := sign o * sign (readBit s y o)
def corrTimesFour (s : Bool) :=
  product s false false + product s false true +
  product s true false + product s true true

theorem correlation_switch :
    corrTimesFour true = 4 ∧ corrTimesFour false = 0 := by decide

end GreatWorkLean.Ladder.DeepTime
