/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Rung seven

Algebra only. The variables in the ring results may be interpreted over
the reals with a compatible Lean.Grind.CommRing instance. No continuum
calculus, electromagnetic evolution or claim of empirical validation here.
-/
namespace GreatWorkLean.Ladder.SeventhRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

-- Each of five centered ages solves f(x) = K. Sum the equations.
def f (x : R) := x^5 - 110*x^3 + 2629*x

def ps (a b c d e : R) (n : Nat) := a^n+b^n+c^n+d^n+e^n

-- Newton's identities, without division. For a real interpretation
-- the nonzero common factor 120 can be cancelled.
set_option maxHeartbeats 3000000 in
theorem centered_polynomial (a b c d e x : R) (h : a+b+c+d+e = 0) :
    120*(x-a)*(x-b)*(x-c)*(x-d)*(x-e) =
      120*x^5 - 60*ps a b c d e 2*x^3 - 40*ps a b c d e 3*x^2
      + 15*((ps a b c d e 2)^2-2*ps a b c d e 4)*x
      - 24*ps a b c d e 5 + 20*ps a b c d e 2*ps a b c d e 3 := by
  have he : e = -(a+b+c+d) := by grind
  rw [he]
  unfold ps
  grind

theorem resolve_family (a b c d e x : R) (h : a+b+c+d+e = 0)
    (h2 : ps a b c d e 2 = 220) (h3 : ps a b c d e 3 = 0)
    (h4 : ps a b c d e 4 = 13684) :
    120*(x-a)*(x-b)*(x-c)*(x-d)*(x-e) =
      120*f x - 24*ps a b c d e 5 := by
  rw [centered_polynomial a b c d e x h,h2,h3,h4]
  unfold f
  grind

theorem sum_identity (a b c d e : R) :
    f a + f b + f c + f d + f e =
    (a^5+b^5+c^5+d^5+e^5) - 110*(a^3+b^3+c^3+d^3+e^3)
      + 2629*(a+b+c+d+e) := by
  unfold f
  grind

theorem fifth_sum (a b c d e K : R)
    (ha : f a = K) (hb : f b = K) (hc : f c = K)
    (hd : f d = K) (he : f e = K)
    (h1 : a+b+c+d+e = 0) (h3 : a^3+b^3+c^3+d^3+e^3 = 0) :
    a^5+b^5+c^5+d^5+e^5 = 5*K := by
  have h := sum_identity a b c d e
  rw [ha,hb,hc,hd,he,h1,h3] at h
  grind

theorem translate (x : R) :
    (x+10)^5 = x^5 + 50*x^4 + 1000*x^3 + 10000*x^2 + 50000*x + 100000 := by
  grind

def midpoint (s : R) := 5*s^5 + 2200*s^3 + 68420*s

theorem signal_A (s : R) :
    (s-9)^5+(s-5)^5+(s-1)^5+(s+7)^5+(s+8)^5 =
      midpoint s - 12600 := by unfold midpoint; grind

theorem signal_B (s : R) :
    (s-8)^5+(s-7)^5+(s+1)^5+(s+5)^5+(s+9)^5 =
      midpoint s + 12600 := by unfold midpoint; grind

theorem raw_fifth (p1 p2 p3 p4 p5 K : R)
    (h1 : p1 = 0) (h2 : p2 = 220) (h3 : p3 = 0)
    (h4 : p4 = 13684) (h5 : p5 = 5*K) :
    p5 + 50*p4 + 1000*p3 + 10000*p2 + 50000*p1 + 500000 = 3384200 + 5*K := by
  rw [h1,h2,h3,h4,h5]
  grind

-- SI tensor decomposition. w is epsilon_0, z is c^2.
-- The momentum-flux contraction along x is checked componentwise.
theorem stress_projection (x y z ex ey ez bx byy bz w c2 u : R) :
    x^2*(u-w*(ex^2+c2*bx^2)) +
    y^2*(u-w*(ey^2+c2*byy^2)) +
    z^2*(u-w*(ez^2+c2*bz^2)) -
    2*w*(x*y*(ex*ey+c2*bx*byy) + x*z*(ex*ez+c2*bx*bz)
           + y*z*(ey*ez+c2*byy*bz)) =
    (x^2+y^2+z^2)*u -
      w*((x*ex+y*ey+z*ez)^2 + c2*(x*bx+y*byy+z*bz)^2) := by
  grind

theorem stress_trace (ex ey ez bx byy bz w c2 u : R)
    (energy : 2*u = w*(ex^2+ey^2+ez^2+c2*(bx^2+byy^2+bz^2))) :
    (u-w*(ex^2+c2*bx^2)) + (u-w*(ey^2+c2*byy^2)) +
    (u-w*(ez^2+c2*bz^2)) = u := by
  grind

-- rho = epsilon_0*((x.E)^2 + c^2*(x.B)^2).
theorem fourth_contraction (r u rho : R) :
    4*r^2*u + 8*(r^2*u-rho) = 12*r^2*u - 8*rho := by grind

theorem fifth_contraction (r u rho : R) :
    5*r^3*u + 15*r*(r^2*u-rho) = 20*r^3*u - 15*r*rho := by grind

-- q5=M5^(5), q3=M3''' and flow=M1'. d1=R1', d3=R3'''.
theorem corrected_flow (q5 q3 d1 d3 flow c : R)
    (h3 : q3 = c^2*(6*flow-3*d1))
    (h5 : q5 = c^2*(20*q3-15*d3)) :
    q5 + 60*c^4*d1 + 15*c^2*d3 = 120*c^4*flow := by
  rw [h5,h3]
  grind

-- A sum-of-nonnegative-terms certificate for the late-time estimate.
-- t here is c*|time|; p is the signed radial fraction with time sign included.
theorem deficit_certificate (r t p : R) :
    2*(r^2+t^2-2*r*t*p)-t^2*(1-p) =
      (1+p)*(r-t)^2 + (1-p)*(r^2+2*r*t) := by grind

theorem conformal_constant (t c q d u : R) :
    (q+2*d*t+c^2*u*t^2) - 2*t*(d+c^2*u*t) + c^2*t^2*u = q := by grind

-- Fifth finite difference of the fifth radial moment of one outgoing packet.
def packet (m c a t : R) := m*c^7*(a+t)^5
theorem forward_difference (m c a t h : R) :
    packet m c a (t+5*h) - 5*packet m c a (t+4*h) +
    10*packet m c a (t+3*h) - 10*packet m c a (t+2*h) +
    5*packet m c a (t+h) - packet m c a t = 120*m*c^7*h^5 := by
  unfold packet
  grind
end Algebra

def sums (xs : List Int) (k : Nat) := (xs.map fun a => a^k).sum
def A : List Int := [-9,-5,-1,7,8]
def B : List Int := [-8,-7,1,5,9]

theorem fifth_separates : sums A 5 = -12600 ∧ sums B 5 = 12600 := by decide

-- Compare the upper end of A with the lower end of B in parts per million.
def disjoint (t : Int) : Bool :=
  decide (1000001 * (midpoint (10+t) - 12600) <
          999999 * (midpoint (10+t) + 12600))

theorem ppm_transition : disjoint 64 = true ∧ disjoint 65 = false := by decide

def sixA : List Int := [2,3,11,13,21,22]
def sixB : List Int := [1,6,7,17,18,23]
theorem six_collision :
    sums sixA 1 = sums sixB 1 ∧ sums sixA 2 = sums sixB 2 ∧
    sums sixA 3 = sums sixB 3 ∧ sums sixA 4 = sums sixB 4 ∧
    sums sixA 5 = sums sixB 5 ∧ sums sixB 6 - sums sixA 6 = 604800 := by decide

end GreatWorkLean.Ladder.SeventhRung
