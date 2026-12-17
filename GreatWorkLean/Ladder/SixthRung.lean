/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Fourth spatial moments and the sixth rung

Discrete polynomial algebra and conditional Maxwell reductions only.
The continuum equations, integration by parts and Gaussian integrals
are outside this file. See docs/ladder/Sixth-Rung-Notes.md and scripts/ladder/check_sixth.py.
-/
namespace GreatWorkLean.Ladder.SixthRung

-- b is the squared distance at closest approach. a is the time offset.
def ray (m c b a t : Int) := m*c^2 * (b+c^2*(t+a)^2)^2

theorem quartic_difference (m c b a t h : Int) :
    ray m c b a (t+4*h) - 4*ray m c b a (t+3*h) +
    6*ray m c b a (t+2*h) - 4*ray m c b a (t+h) + ray m c b a t
      = 24*m*c^6*h^4 := by
  unfold ray
  grind

-- Contraction of the Hessian of r^4 with the momentum flux.
-- r2 is radius squared, radial is the local integrand of J.
theorem contraction (r2 u trace xFluxX radial : Int)
    (ht : trace = u) (hx : xFluxX = r2*u - radial) :
    4*r2*trace + 8*xFluxX = 12*r2*u - 8*radial := by
  rw [ht,hx]
  grind

-- q2 is M2'', q4 is M4'''', j2 is J''. Assume the continuum inputs.
theorem corrected (m c q2 q4 j2 : Int)
    (second : q2 = 2*m*c^4)
    (fourth : q4 = c^2*(12*q2 - 8*j2)) :
    q4 + 8*c^2*j2 = 24*m*c^6 := by
  rw [fourth,second]
  grind

theorem raw_iff (m c q4 j2 : Int) (hc : c ≠ 0)
    (identity : q4 + 8*c^2*j2 = 24*m*c^6) :
    q4 = 24*m*c^6 ↔ j2 = 0 := by
  constructor
  · intro h
    have hz : 8*c^2*j2 = 0 := by omega
    have hn : 8*c^2 ≠ 0 := by
      rw [Int.pow_succ, Int.pow_one]
      simp [Int.mul_eq_zero, hc]
    exact (Int.mul_eq_zero.mp hz).resolve_left hn
  · intro h
    rw [h, Int.mul_zero, Int.add_zero] at identity
    exact identity

-- For the initial swirl, J'' = 8 c^2 U. Cross multiply the ratio -5/3.
theorem swirl (m c q4 j2 : Int)
    (identity : q4 + 8*c^2*j2 = 24*m*c^6) (j : j2 = 8*m*c^4) :
    3*q4 = -5*(24*m*c^6) := by
  rw [j] at identity
  grind

def historyA : List Int := [1,5,9,17,18]
def historyB : List Int := [2,3,11,15,19]
def moment (xs : List Int) (n : Nat) (origin : Int) :=
  (xs.map fun x => (x-origin)^n).sum

theorem raw_fourth : moment historyA 4 0 = 195684 ∧
    moment historyB 4 0 = 195684 := by decide

-- This covers every common shift of the histories and any common center.
theorem common_origin (k : Int) :
    moment historyA 4 k = moment historyB 4 k := by
  simp [moment,historyA,historyB]
  grind

theorem central : moment historyA 2 10 = 220 ∧
    moment historyB 2 10 = 220 ∧ moment historyA 4 10 = 13684 ∧
    moment historyB 4 10 = 13684 := by decide

theorem kurtosis_ratio :
    (5 : Int)*13684*220 = 311*220^2 := by decide

def split (xs : List Int) (k : Int) :=
  (moment (xs.filter (fun x => decide (x < k))) 4 k,
   moment (xs.filter (fun x => decide (k < x))) 4 k)

theorem two_channels :
    split historyA 10 = (7187,6497) ∧ split historyB 10 = (6497,7187) := by
  decide

theorem split_distinguishes : split historyA 10 ≠ split historyB 10 := by
  decide

-- Polynomial for centered roots with first four sums 0, 220, 0, 13684.
def f (x : Int) := x^5-110*x^3+2629*x

theorem factors_A (x : Int) :
    (x+9)*(x+5)*(x+1)*(x-7)*(x-8) = f x + 2520 := by
  unfold f
  grind

theorem factors_B (x : Int) :
    (x+8)*(x+7)*(x-1)*(x-5)*(x-9) = f x - 2520 := by
  unfold f
  grind

end GreatWorkLean.Ladder.SixthRung
