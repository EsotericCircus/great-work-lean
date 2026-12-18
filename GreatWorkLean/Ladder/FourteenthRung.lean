/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Twelfth spatial moment, clock overlaps, and polynomial composition
Theorems on algebraic inputs and finite data. Analysis and real-root checks are external.
-/
namespace GreatWorkLean.Ladder.FourteenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

theorem contraction (r u rho : R) :
    12*r^10*u+120*r^8*(r^2*u-rho) = 132*r^10*u-120*r^8*rho := by grind

-- qj, dj denote the jth time derivatives of Mj, Rj respectively.
theorem corrected (q12 q10 q8 q6 q4 q2 d10 d8 d6 d4 d2 c u : R)
    (h2 : q2 = 2*c^2*u)
    (h4 : q4 = c^2*(12*q2-8*d2))
    (h6 : q6 = c^2*(30*q4-24*d4))
    (h8 : q8 = c^2*(56*q6-48*d6))
    (h10 : q10 = c^2*(90*q8-80*d8))
    (h12 : q12 = c^2*(132*q10-120*d10)) :
    q12+159667200*c^10*d2+15966720*c^8*d4+570240*c^6*d6+
      10560*c^4*d8+120*c^2*d10 = 479001600*c^12*u := by
  rw [h12,h10,h8,h6,h4,h2]
  grind

def H (x : R) :=
  x^12 - 70131*x^10 + 1842693003*x^8 - 22265308138193*x^6 +
    121604260795521096*x^4 - 252214863172119695376*x^2

def P (x : R) := H x + 96010634988373438009600
def Q (x : R) := H x + 163450929548049492025600
def C (x : R) := x^12 - 12*x^10 + 54*x^8 - 112*x^6 + 105*x^4 - 36*x^2 + 2

theorem factor_U (x : R) :
    (x^2-151^2)*(x^2-140^2)*(x^2-127^2)*(x^2-86^2)*(x^2-61^2)*(x^2-22^2) =
    P x := by unfold P H; grind

theorem factor_V (x : R) :
    (x^2-148^2)*(x^2-146^2)*(x^2-121^2)*(x^2-94^2)*(x^2-47^2)*(x^2-35^2) =
    Q x := by unfold Q H; grind

theorem even_inner (x : R) : C (-x) = C x := by unfold C; grind
theorem even_outer (x : R) : H (-x) = H x := by unfold H; grind
theorem constant_gap (x : R) : Q x - P x = 67440294559676054016000 := by
  unfold P Q
  grind

theorem composed_gap (x : R) :
    Q (100*C x) - P (100*C x) = 67440294559676054016000 :=
  constant_gap (100*C x)

theorem blend (a b k d : R) :
    (a+b*(k+d)+(k+d)^2)+(a+b*(k-d)+(k-d)^2)-2*(a+b*k+k^2) = 2*d^2 := by grind

theorem pair_weight (v : R) : (1^12+(-1)^12)*v = 2*v := by grind
theorem triple_weight (v : R) : (2^12+(-1)^12+(-1)^12)*v = 4098*v := by grind
theorem common_shift (a b d e t u : R) (h : a+t = b+u) (k : d+t = e+u) :
    a-b = d-e := by grind
end Algebra

def U : List Nat := [1,12,25,66,91,130,174,213,238,279,292,303]
def V : List Nat := [4,6,31,58,105,117,187,199,246,273,298,300]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem symmetric :
    U = (U.map fun t => 304-t).reverse ∧ V = (V.map fun t => 304-t).reverse := by decide
theorem collision :
    ((List.range 11).all fun i => sums U (i+1) == sums V (i+1)) = true ∧
    sums U 12 = sums V 12 + 809283534716112648192000 := by decide

theorem midpoint_bounds :
    360181596237^2 < (129730782268211465017600 : Nat) ∧
    (129730782268211465017600 : Nat) < 360181596238^2 := by decide

def phases (xs : List Nat) (m : Nat) (t : Nat := 0) := xs.map fun a => (a+t)%m
def hist (xs : List Nat) (m : Nat) (t : Nat := 0) :=
  (List.range m).map fun i => (phases xs m t).count i
theorem blind : hist U 7 = hist V 7 ∧ hist U 9 = hist V 9 ∧
    hist U 19 = hist V 19 ∧ hist U 23 = hist V 23 ∧ hist U 10 ≠ hist V 10 := by decide
theorem hidden38 : hist U 38 = hist V 38 19 := by decide

def lag (xs : List Nat) (i : Nat) :=
  (xs.map fun a => (phases xs 63).count ((a+i)%63)).sum
def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => ((phases xs 63).count ((a+i)%63)) *
    ((phases xs 63).count ((a+j)%63))).sum
theorem common_lags :
    lag U 1 = 4 ∧ lag U 2 = 3 ∧ lag U 3 = 4 ∧
    lag V 1 = 1 ∧ lag V 2 = 2 ∧ lag V 3 = 2 := by decide
theorem triple_witness :
    triples U 1 3 = 2 ∧ triples U 2 3 = 2 ∧
    triples V 1 3 = 0 ∧ triples V 2 3 = 0 := by decide

def matchCount : List Nat → List Nat → Nat
  | [], _ => 0
  | a::as, bs => if bs.contains a then 1 + matchCount as (bs.erase a) else matchCount as bs

def common (m t : Nat) := matchCount (phases U m) (phases V m t)
theorem calibrated :
    common 38 0 = 0 ∧ common 63 0 = 2 ∧ common 90 0 = 2 ∧ common 437 0 = 0 := by decide

set_option maxHeartbeats 4000000 in
theorem max63 :
    ((List.range 63).all fun t => common 63 t <= 6) = true ∧ common 63 18 = 6 := by decide

set_option maxHeartbeats 4000000 in
theorem max90 :
    ((List.range 90).all fun t => common 90 t <= 4) = true ∧ common 90 6 = 4 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem max437 :
    ((List.range 437).all fun t => common 437 t <= 2) = true ∧ common 437 6 = 2 := by decide

theorem error_bound (e k b : Nat) (h : k > b+2*e) : k-2*e > b := by omega
def A : List Nat := [1,12,25,33,66,85,91,130,132,144,174,213,214,226,238,279,292,303,325,327]
def B : List Nat := [4,6,28,39,52,93,105,117,118,157,187,199,201,240,246,265,298,306,319,330]
theorem successor_mirror : B = (A.map fun t => 331-t).reverse := by decide
theorem successor :
    ((List.range 12).all fun i => sums A (i+1) == sums B (i+1)) = true ∧
    sums B 13 = sums A 13 + 284058520685355539515392000 := by decide
end GreatWorkLean.Ladder.FourteenthRung
