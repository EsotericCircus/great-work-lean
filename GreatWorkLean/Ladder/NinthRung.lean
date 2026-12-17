/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Seventh spatial moment, reflection and mixture ambiguity

These results are algebraic. The Maxwell recurrence and the seven equal
weights are model inputs. No PDE solution or instrument is certified.
-/
namespace GreatWorkLean.Ladder.NinthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

def H (x : R) := x^7 - 4214*x^5 + 4716649*x^3 - 1218798036*x

theorem reflection (x : R) : H (-x) = -H x := by unfold H; grind

theorem factor_A (x : R) :
    (x+51)*(x+33)*(x+24)*(x-7)*(x-13)*(x-38)*(x-50) =
      H x + 6983776800 := by unfold H; grind

theorem factor_B (x : R) :
    (x+50)*(x+38)*(x+13)*(x+7)*(x-24)*(x-33)*(x-51) =
      H x - 6983776800 := by unfold H; grind

-- p7 - 4214 p5 + 4716649 p3 - 1218798036 p1 = 7K follows by summing H.
theorem seventh_sum (p1 p3 p5 p7 K : R)
    (a : p1 = 0) (b : p3 = 0) (c : p5 = 0)
    (s : p7 - 4214*p5 + 4716649*p3 - 1218798036*p1 = 7*K) :
    p7 = 7*K := by rw [a,b,c] at s; grind

-- The first nonlinear term in the root power sums arises at order 14.
-- Here a,b,c denote the common sums p12, p10, p8.
def fourteenth (a b c K : R) := 4214*a - 4716649*b + 1218798036*c + K*(7*K)

theorem mixture_gap (a b c k : R) :
    fourteenth a b c k + fourteenth a b c (-k) -
      2*fourteenth a b c 0 = 14*k^2 := by unfold fourteenth; grind

theorem affine_blend (a b k : R) :
    (a+b*k)+(a+b*(-k)) = 2*a := by grind

def midpoint (s : R) :=
  7*s^7 + 21*8428*s^5 + 35*16648996*s^3 + 7*37719739588*s

theorem signal_A (s : R) :
    (s-51)^7+(s-33)^7+(s-24)^7+(s+7)^7+(s+13)^7+(s+38)^7+(s+50)^7 =
      midpoint s - 48886437600 := by unfold midpoint; grind

theorem signal_B (s : R) :
    (s-50)^7+(s-38)^7+(s-13)^7+(s-7)^7+(s+24)^7+(s+33)^7+(s+51)^7 =
      midpoint s + 48886437600 := by unfold midpoint; grind

-- The normalized ray factor is g(v)/16, where v is signed radial speed / c.
def g (v : R) := 35*v-35*v^3+21*v^5-5*v^7
theorem ray_reversal (v : R) : g (-v) = -g v := by unfold g; grind
theorem ray_endpoints : g (1 : R) = 16 ∧ g (-1 : R) = -16 := by unfold g; grind

theorem seventh_contraction (r u rho : R) :
    7*r^5*u+35*r^3*(r^2*u-rho) = 42*r^5*u-35*r^3*rho := by grind

-- qj = j-th time derivative of Mj. dj = j-th time derivative of Rj.
theorem corrected (q7 q5 q3 d1 d3 d5 flow c : R)
    (h3 : q3 = c^2*(6*flow-3*d1))
    (h5 : q5 = c^2*(20*q3-15*d3))
    (h7 : q7 = c^2*(42*q5-35*d5)) :
    q7 + 2520*c^6*d1 + 630*c^4*d3 + 35*c^2*d5 = 5040*c^6*flow := by
  rw [h7,h5,h3]
  grind

-- Cross-multiplied adjacent-rung ratio, with no division at zero energy.
theorem adjacent (c u flow : R) :
    (c^6*flow)*(c*u) = flow*(c*(c^6*u)) := by grind
end Algebra

def disjoint (t : Int) : Bool :=
  decide (1000001 * (midpoint (52+t) - 48886437600) <
          999999 * (midpoint (52+t) + 48886437600))

theorem ppm_transition : disjoint 113 = true ∧ disjoint 114 = false := by decide

def sums (xs : List Int) (n : Nat) := (xs.map fun a => a^n).sum
def A : List Int := [-51,-33,-24,7,13,38,50]
def B : List Int := [-50,-38,-13,-7,24,33,51]

theorem centered_mirrors : B = (A.map fun x => -x).reverse := by decide
theorem seventh_separates : sums A 7 = -48886437600 ∧ sums B 7 = 48886437600 := by
  decide

def eightA : List Int := [2,3,12,21,31,40,49,50]
def eightB : List Int := [1,5,10,24,28,42,47,51]
theorem eight_collision :
    sums eightA 1 = sums eightB 1 ∧ sums eightA 2 = sums eightB 2 ∧
    sums eightA 3 = sums eightB 3 ∧ sums eightA 4 = sums eightB 4 ∧
    sums eightA 5 = sums eightB 5 ∧ sums eightA 6 = sums eightB 6 ∧
    sums eightA 7 = sums eightB 7 ∧ sums eightB 8 - sums eightA 8 = 9686476800 := by
  decide
end GreatWorkLean.Ladder.NinthRung
