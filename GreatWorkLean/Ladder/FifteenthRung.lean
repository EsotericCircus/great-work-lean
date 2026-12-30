/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Thirteenth spatial order and two nested experiments
Standalone algebra and finite witnesses. Field equations and root isolation are external.
-/
namespace GreatWorkLean.Ladder.FifteenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

theorem contraction (r u rho : R) :
    13*r^11*u+143*r^9*(r^2*u-rho) = 156*r^11*u-143*r^9*rho := by grind

-- qj and dj are the j-th time derivatives of Mj and Rj.
theorem corrected (q13 q11 q9 q7 q5 q3 d11 d9 d7 d5 d3 d1 c f : R)
    (h3 : q3 = c^2*(6*f-3*d1))
    (h5 : q5 = c^2*(20*q3-15*d3))
    (h7 : q7 = c^2*(42*q5-35*d5))
    (h9 : q9 = c^2*(72*q7-63*d7))
    (h11 : q11 = c^2*(110*q9-99*d9))
    (h13 : q13 = c^2*(156*q11-143*d11)) :
    q13+3113510400*c^12*d1+778377600*c^10*d3+43243200*c^8*d5+
      1081080*c^6*d7+15444*c^4*d9+143*c^2*d11 = 6227020800*c^12*f := by
  rw [h13,h11,h9,h7,h5,h3]
  grind

def ray (v : R) :=
  3003*v-6006*v^3+9009*v^5-8580*v^7+5005*v^9-1638*v^11+231*v^13
theorem ray_reversal (v : R) : ray (-v) = -ray v := by unfold ray; grind
theorem endpoints : ray (1 : R) = 1024 ∧ ray (-1 : R) = -1024 := by unfold ray; grind

def C (x : R) := x^13-13*x^11+65*x^9-156*x^7+182*x^5-91*x^3+13*x
theorem odd_C (x : R) : C (-x) = -C x := by unfold C; grind
theorem inside_mirror (x a : R) (h : 200*C x = 2*a-331) :
    200*C (-x) = 2*(331-a)-331 := by rw [odd_C]; grind

def M (x : R) :=
  x^20 - 451210*x^18 + 84523925421*x^16 - 8528957073446520*x^14 +
    503873290067087633106*x^12 - 17793628607859730994550780*x^10 +
    370035185572605182953421512146*x^8 - 4331746440947773891775190146066040*x^6 +
    26074086045396427808199431331031558701*x^4 -
    67761575304636832495189485075411605965450*x^2 + 32849079648947324512286537948768793068490625

def D (x : R) :=
    89500284671324329988849664000*x^7 - 9112829484949571955134683938816000*x^5 +
    199250189450610541041498811967471616000*x^3 - 959277646197005231884034356146396463104000*x

theorem M_even (x : R) : M (-x) = M x := by unfold M; grind
theorem D_odd (x : R) : D (-x) = -D x := by unfold D; grind

set_option maxHeartbeats 3000000 in
theorem integer_factors (x : R) :
    (x+329)*(x+307)*(x+281)*(x+265)*(x+199)*(x+161)*(x+149)*(x+71)*(x+67)*(x+43)*
    (x-17)*(x-95)*(x-97)*(x-121)*(x-145)*(x-227)*(x-253)*(x-275)*(x-319)*(x-323) =
    M x + D x := by unfold M D; grind

theorem composition_mirror (x : R) :
    M (200*C (-x)) + D (200*C (-x)) = M (200*C x) - D (200*C x) := by
  rw [odd_C, show 200*(-C x) = -(200*C x) by grind, M_even, D_odd]
  grind

theorem shared_inner (x : R) : M (-x)+10^43 = M x+10^43 := by rw [M_even]
theorem translation (x y z t : R) : 2*(x+t)-(y+t)-(z+t) = 2*x-y-z := by grind
theorem reflection (x y z t : R) : 2*(t-x)-(t-y)-(t-z) = -(2*x-y-z) := by grind
theorem pair_weight (v : R) : (1^13+(-1)^13)*v = 0 := by grind
theorem triple_weight (v : R) : (2^13+(-1)^13+(-1)^13)*v = 8190*v := by grind
theorem common_sum (a b t u : R) (h : a+t = 6-b+u) : a+b = 6+u-t := by grind
theorem common_difference (a b t u : R) (h : a+t = b+u) : a-b = u-t := by grind
end Algebra

-- The premises express uniqueness of the unordered pair for a shared sum.
theorem at_most_two {T : Type} (a b c d e f : T)
    (ac : a ≠ c) (ae : a ≠ e) (ce : c ≠ e)
    (one : (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    (two : (a=e ∧ b=f) ∨ (a=f ∧ b=e)) : False := by grind

-- Endpoints for 20 intervals. Consecutive values straddle all levels in [-2,2].
def pivots : List Int := [0,49,82,117,145,194,240,270,301,322,331]
theorem real_brackets :
    ((List.range 11).all fun i =>
      decide (2*(10:Int)^42 < (-1:Int)^i * (M (pivots[i]!) + 10^43))) = true := by decide

def A : List Nat := [1,12,25,33,66,85,91,130,132,144,174,213,214,226,238,279,292,303,325,327]
def B : List Nat := [4,6,28,39,52,93,105,117,118,157,187,199,201,240,246,265,298,306,319,330]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem mirrors : B = (A.map fun a => 331-a).reverse := by decide
theorem collision :
    ((List.range 12).all fun i => sums A (i+1) == sums B (i+1)) = true ∧
    sums B 13 = sums A 13 + 284058520685355539515392000 := by decide
def phases (xs : List Nat) (m : Nat) (t : Nat := 0) := xs.map fun a => (a+t)%m
def hist (xs : List Nat) (m : Nat) := (List.range m).map fun i => (phases xs m).count i
theorem blind : hist A 7 = hist B 7 ∧ hist A 9 = hist B 9 ∧
    hist A 19 = hist B 19 ∧ hist A 23 = hist B 23 := by decide
def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => ((phases xs 437).count ((a+i)%437)) *
    ((phases xs 437).count ((a+j)%437))).sum
theorem oriented :
    triples A 1 13 = 1 ∧ triples A 12 13 = 0 ∧
    triples B 1 13 = 0 ∧ triples B 12 13 = 1 := by decide

def shared (t : Nat) :=
  (B.filter fun a => (phases A 437).contains ((a+t)%437)).length
theorem no_duplicate_phases : (phases A 437).Nodup ∧ (phases B 437).Nodup := by decide
theorem calibrated : shared 0 = 0 := by decide
theorem exact_shift :
    (B.filter fun b => A.contains (b-27) && 27 ≤ b).length = 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem max437 :
    ((List.range 437).all fun t => shared t <= 12) = true ∧ shared 410 = 12 := by decide
theorem error_bound (e k b : Nat) (h : k > b+2*e) : k-2*e > b := by omega

def U : List Nat := [1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,211,213,214,223,225,226,264,270,279,289,292,322,325,343,354]
def V : List Nat := [4,6,36,39,49,57,90,93,105,109,115,118,154,156,157,168,187,198,199,201,237,240,246,250,262,265,298,306,316,319,349,351]
theorem successor_symmetry :
    U = (U.map fun t => 355-t).reverse ∧ V = (V.map fun t => 355-t).reverse := by decide
theorem successor :
    ((List.range 13).all fun i => sums U (i+1) == sums V (i+1)) = true ∧
    sums U 14 = sums V 14 + 95443662950279461277171712000 := by decide
end GreatWorkLean.Ladder.FifteenthRung
