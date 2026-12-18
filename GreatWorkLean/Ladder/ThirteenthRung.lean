/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Eleventh spatial moment, mirror histories and paired clocks
Finite examples and algebraic consequences. The field recurrence is an input.
-/
namespace GreatWorkLean.Ladder.ThirteenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

theorem contraction (r u rho : R) :
    11*r^9*u+99*r^7*(r^2*u-rho) = 110*r^9*u-99*r^7*rho := by grind

theorem corrected (q11 q9 q7 q5 q3 d9 d7 d5 d3 d1 c f : R)
    (h3 : q3 = c^2*(6*f-3*d1))
    (h5 : q5 = c^2*(20*q3-15*d3))
    (h7 : q7 = c^2*(42*q5-35*d5))
    (h9 : q9 = c^2*(72*q7-63*d7))
    (h11 : q11 = c^2*(110*q9-99*d9)) :
    q11+19958400*c^10*d1+4989600*c^8*d3+277200*c^6*d5+
      6930*c^4*d7+99*c^2*d9 = 39916800*c^10*f := by
  rw [h11,h9,h7,h5,h3]
  grind

def ray (v : R) := 693*v-1155*v^3+1386*v^5-990*v^7+385*v^9-63*v^11
theorem reversal (v : R) : ray (-v) = -ray v := by unfold ray; grind
theorem endpoints : ray (1 : R) = 256 ∧ ray (-1 : R) = -256 := by unfold ray; grind

def H (x : R) := x^11-11*x^9+44*x^7-77*x^5+55*x^3-11*x
theorem odd_H (x : R) : H (-x) = -H x := by unfold H; grind

theorem shift (a b c t : R) : 2*(a+t)-(b+t)-(c+t) = 2*a-b-c := by grind
theorem reflect (a b c t : R) : 2*(t-a)-(t-b)-(t-c) = -(2*a-b-c) := by grind
theorem pair_weight (v : R) : (1^11+(-1)^11)*v = 0 := by grind
theorem triple_weight (v : R) : (2^11+(-1)^11+(-1)^11)*v = 2046*v := by grind
theorem common_sum (a b t u : R) (h : a+t = 6-b+u) : a+b = 6+u-t := by grind
theorem quadratic_gap (a b k : R) : (a+b*k+k^2)+(a+b*(-k)+(-k)^2)-2*a = 2*k^2 := by grind
end Algebra

def G : List Nat := [6,7,134,183,203,243,328,416,417,494,616,621,622,704,817,829]
def J : List Nat := [1,13,126,208,209,214,336,413,414,502,587,627,647,696,823,824]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem mirrors : J = (G.map fun a => 830-a).reverse := by decide
theorem collision :
    ((List.range 10).all fun i => sums G (i+1) == sums J (i+1)) = true ∧
    sums G 11 = sums J 11 + 126371199474169962504192000 := by decide

def phases (xs : List Nat) (m : Nat) (t : Nat := 0) := xs.map fun a => (a+t)%m
def hist (xs : List Nat) (m : Nat) (t : Nat := 0) :=
  (List.range m).map fun i => (phases xs m t).count i

theorem blind : hist G 7 = hist J 7 ∧ hist G 9 = hist J 9 ∧
    hist G 8 = hist J 8 ∧ hist G 10 = hist J 10 := by decide
theorem hidden14 : hist G 14 = hist J 14 7 := by decide

def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => ((phases xs 63).count ((a+i)%63)) *
    ((phases xs 63).count ((a+j)%63))).sum

theorem consecutive : triples G 1 2 = 3 ∧ triples J 1 2 = 3 := by decide
theorem orientation :
    triples G 1 4 = 5 ∧ triples G 3 4 = 2 ∧
    triples J 1 4 = 2 ∧ triples J 3 4 = 5 := by decide
theorem witness :
    triples G 5 8 = 3 ∧ triples G 3 8 = 0 ∧
    triples J 5 8 = 0 ∧ triples J 3 8 = 3 := by decide

-- Erase each matched phase to respect multiplicities.
def matchCount : List Nat → List Nat → Nat
  | [], _ => 0
  | a::as, bs => if bs.contains a then 1 + matchCount as (bs.erase a) else matchCount as bs

def common (m t : Nat) := matchCount (phases G m) (phases J m t)
theorem calibrated : common 63 0 = 2 ∧ common 72 0 = 0 ∧ common 90 0 = 0 := by decide

set_option maxHeartbeats 4000000 in
theorem max63 :
    ((List.range 63).all fun t => common 63 t <= 8) = true ∧ common 63 57 = 8 := by decide

set_option maxHeartbeats 4000000 in
theorem max72 :
    ((List.range 72).all fun t => common 72 t <= 9) = true ∧ common 72 8 = 9 := by decide

set_option maxHeartbeats 4000000 in
theorem max90 :
    ((List.range 90).all fun t => common 90 t <= 6) = true ∧ common 90 80 = 6 := by decide

theorem error_bound (e k b : Nat) (h : k > b+2*e) : k-2*e > b := by omega

-- Exact root isolation giving the rounded input is outside Lean.
def halfTicks : List Nat := [2,2,3,4,5,6,7,8,9,10,10]
theorem rounded_mirror : halfTicks = (halfTicks.map fun i => 12-i).reverse := by decide

def U : List Nat := [1,12,25,66,91,130,174,213,238,279,292,303]
def V : List Nat := [4,6,31,58,105,117,187,199,246,273,298,300]
theorem successor :
    ((List.range 11).all fun i => sums U (i+1) == sums V (i+1)) = true ∧
    sums U 12 = sums V 12 + 809283534716112648192000 := by decide
end GreatWorkLean.Ladder.ThirteenthRung
