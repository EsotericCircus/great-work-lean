/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Ninth spatial moment, mirror histories and clocks
Algebraic consequences and finite witnesses. The field recurrence is an input.
-/
namespace GreatWorkLean.Ladder.EleventhRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

def H (x : R) :=
  x^9-20730*x^7+139725633*x^5-336534863320*x^3+182883894939216*x

theorem reflection (x : R) : H (-x) = -H x := by unfold H; grind

theorem factor_C (x : R) :
    (x+98)*(x+82)*(x+58)*(x+34)*(x-13)*(x-16)*(x-69)*(x-75)*(x-99) =
    H x - 1688712516691200 := by unfold H; grind

theorem factor_D (x : R) :
    (x+99)*(x+75)*(x+69)*(x+16)*(x+13)*(x-34)*(x-58)*(x-82)*(x-98) =
    H x + 1688712516691200 := by unfold H; grind

def midpoint (s : R) :=
  9*s^9 + 1492560*s^7 + 37870971768*s^5 + 206376322435920*s^3 + 192815995859030052*s

theorem profile_C (s : R) :
    (s-98)^9+(s-82)^9+(s-58)^9+(s-34)^9+(s+13)^9+(s+16)^9+(s+69)^9+(s+75)^9+(s+99)^9 =
      midpoint s + 15198412650220800 := by unfold midpoint; grind

theorem profile_D (s : R) :
    (s-99)^9+(s-75)^9+(s-69)^9+(s-16)^9+(s-13)^9+(s+34)^9+(s+58)^9+(s+82)^9+(s+98)^9 =
      midpoint s - 15198412650220800 := by unfold midpoint; grind

theorem triple_shift (a b c t : R) :
    2*(a+t)-(b+t)-(c+t) = 2*a-b-c := by grind

theorem triple_reflect (a b c t : R) :
    2*(t-a)-(t-b)-(t-c) = -(2*a-b-c) := by grind

theorem triple_weight (m : R) : (2^9+(-1)^9+(-1)^9)*m = 510*m := by grind

theorem blend (a b k : R) :
    (a+b*k+k^2)+(a+b*(-k)+(-k)^2)-2*a = 2*k^2 := by grind

def g (v : R) := 315*v-420*v^3+378*v^5-180*v^7+35*v^9
theorem ray_reverse (v : R) : g (-v) = -g v := by unfold g; grind
theorem endpoints : g (1 : R) = 128 ∧ g (-1 : R) = -128 := by unfold g; grind

theorem contraction (r u rho : R) :
    9*r^7*u+63*r^5*(r^2*u-rho) = 72*r^7*u-63*r^5*rho := by grind

theorem corrected (q9 q7 q5 q3 d7 d5 d3 d1 c flow : R)
    (h3 : q3 = c^2*(6*flow-3*d1))
    (h5 : q5 = c^2*(20*q3-15*d3))
    (h7 : q7 = c^2*(42*q5-35*d5))
    (h9 : q9 = c^2*(72*q7-63*d7)) :
    q9+181440*c^8*d1+45360*c^6*d3+2520*c^4*d5+63*c^2*d7 = 362880*c^8*flow := by
  rw [h9,h7,h5,h3]
  grind
end Algebra

def C : List Nat := [2,18,42,66,113,116,169,175,199]
def D : List Nat := [1,25,31,84,87,134,158,182,198]
def phases (xs : List Nat) (m : Nat) := xs.map fun a => a % m
def hist (xs : List Nat) (m : Nat) :=
  (List.range m).map fun i => (phases xs m).count i

theorem mirror : D = (C.map fun t => 200-t).reverse := by decide
theorem blind : hist C 2 = hist D 2 ∧ hist C 7 = hist D 7 ∧ hist C 9 = hist D 9 := by
  decide

def shared (m : Nat) := ((List.range m).map fun i =>
  min ((phases C m).count i) ((phases D m).count i)).sum

theorem old_overlap : shared 14 = 5 := by decide
theorem new_unique : (phases (C ++ D) 63).Nodup := by decide

def overlap (p : Nat) : Bool := C.any fun a => D.any fun b => a % p == b % p
theorem first_perfect :
    ((List.range 18).all fun i => overlap (i+1)) = true ∧ overlap 19 = false := by decide

def patternCount (xs : List Nat) (m i : Nat) :=
  (xs.map fun a => ((phases xs m).count ((a+i)%m)) *
    ((phases xs m).count ((a+4)%m))).sum

theorem old_orientation :
    patternCount C 14 1 = 6 ∧ patternCount C 14 3 = 2 ∧
    patternCount D 14 1 = 2 ∧ patternCount D 14 3 = 6 := by decide

theorem new_orientation :
    patternCount C 63 1 = 1 ∧ patternCount C 63 3 = 0 ∧
    patternCount D 63 1 = 0 ∧ patternCount D 63 3 = 1 := by decide

def disjoint (t : Int) : Bool :=
  decide (1000001 * (midpoint (100+t) - 15198412650220800) <
          999999 * (midpoint (100+t) + 15198412650220800))
theorem ppm_transition : disjoint 73 = true ∧ disjoint 74 = false := by decide

def E : List Nat := [6,7,134,183,243,385,445,494,621,622]
def F : List Nat := [1,13,126,214,215,413,414,502,615,627]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum

theorem nine_collision :
    ((List.range 8).all fun i => sums C (i+1) == sums D (i+1)) = true ∧
    sums C 9 = sums D 9 + 30396825300441600 := by decide

theorem ten_collision :
    ((List.range 9).all fun i => sums E (i+1) == sums F (i+1)) = true ∧
    sums F 10 = sums E 10 + 56872727036080091136000 := by decide
end GreatWorkLean.Ladder.EleventhRung
