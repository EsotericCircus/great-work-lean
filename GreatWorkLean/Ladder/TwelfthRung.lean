/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Tenth spatial moment and relative clock readings
Finite examples and algebraic consequences. The Maxwell recurrence is an input.
-/
namespace GreatWorkLean.Ladder.TwelfthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

theorem contraction (r u rho : R) :
    10*r^8*u+80*r^6*(r^2*u-rho) = 90*r^8*u-80*r^6*rho := by grind

-- qj and dj stand for the j-th derivatives of Mj and Rj.
theorem corrected (q10 q8 q6 q4 q2 d8 d6 d4 d2 c u : R)
    (h2 : q2 = 2*c^2*u)
    (h4 : q4 = c^2*(12*q2-8*d2))
    (h6 : q6 = c^2*(30*q4-24*d4))
    (h8 : q8 = c^2*(56*q6-48*d6))
    (h10 : q10 = c^2*(90*q8-80*d8)) :
    q10+1209600*c^8*d2+120960*c^6*d4+4320*c^4*d6+80*c^2*d8 = 3628800*c^10*u := by
  rw [h10,h8,h6,h4,h2]
  grind

def H (x : R) :=
  x^10-243715*x^8+20072638563*x^6-643387822195585*x^4+7735064808206280736*x^2

theorem reflection (x : R) : H (-x) = H x := by unfold H; grind

theorem factor_E (x : R) :
    (x^2-71^2)*(x^2-131^2)*(x^2-180^2)*(x^2-307^2)*(x^2-308^2) =
    H x - 25060081721896298246400 := by unfold H; grind

theorem factor_F (x : R) :
    (x^2-99^2)*(x^2-100^2)*(x^2-188^2)*(x^2-301^2)*(x^2-313^2) =
    H x - 30747354425504307360000 := by unfold H; grind

def mid (s : R) :=
  10*s^10 + 21934350*s^8 + 8085724121580*s^6 + 726639605157057900*s^4 +
    14497203252159973981710*s^2 + 30341511190700615375678150

set_option maxHeartbeats 1000000 in
theorem profile_E (s : R) :
    (s-308)^10+(s-307)^10+(s-180)^10+(s-131)^10+(s-71)^10+
    (s+71)^10+(s+131)^10+(s+180)^10+(s+307)^10+(s+308)^10 =
    mid s - 28436363518040045568000 := by unfold mid; grind

set_option maxHeartbeats 1000000 in
theorem profile_F (s : R) :
    (s-313)^10+(s-301)^10+(s-188)^10+(s-100)^10+(s-99)^10+
    (s+99)^10+(s+100)^10+(s+188)^10+(s+301)^10+(s+313)^10 =
    mid s + 28436363518040045568000 := by unfold mid; grind

theorem triple_shift (a b c t : R) :
    2*(a+t)-(b+t)-(c+t) = 2*a-b-c := by grind

theorem triple_reverse (a b c t : R) :
    (2*(t-a)-(t-b)-(t-c))^10 = (2*a-b-c)^10 := by
  have h : 2*(t-a)-(t-b)-(t-c) = -(2*a-b-c) := by grind
  rw [h]
  grind

-- After the mixed multinomial terms cancel in each difference.
theorem pair_weight (m : R) : (1^10+(-1)^10)*m = 2*m := by grind
theorem triple_weight (m : R) : (2^10+(-1)^10+(-1)^10)*m = 1026*m := by grind

theorem blend (a b k d : R) :
    (a+b*(k+d)+(k+d)^2)+(a+b*(k-d)+(k-d)^2)-2*(a+b*k+k^2) = 2*d^2 := by grind
end Algebra

def E : List Nat := [6,7,134,183,243,385,445,494,621,622]
def F : List Nat := [1,13,126,214,215,413,414,502,615,627]
def phases (xs : List Nat) (m : Nat) := xs.map fun a => a % m
def hist (xs : List Nat) (m : Nat) :=
  (List.range m).map fun i => (phases xs m).count i

theorem both_symmetric :
    E = (E.map fun t => 628-t).reverse ∧ F = (F.map fun t => 628-t).reverse := by decide
theorem blind : hist E 7 = hist F 7 ∧ hist E 9 = hist F 9 := by decide
def overlap (m : Nat) := E.any fun a => F.any fun b => a % m == b % m
theorem calibrated : overlap 63 = false := by decide
theorem first_perfect :
    ((List.range 24).all fun i => overlap (i+1)) = true ∧ overlap 25 = false := by decide

def lag (xs : List Nat) (i : Nat) :=
  (xs.map fun a => (phases xs 63).count ((a+i)%63)).sum
def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => ((phases xs 63).count ((a+i)%63)) *
    ((phases xs 63).count ((a+j)%63))).sum

theorem gaps :
    lag E 1 = 8 ∧ lag F 1 = 4 ∧ lag E 2 = 4 ∧ lag F 2 = 1 ∧
    lag E 17 = 4 ∧ lag F 17 = 0 ∧ lag E 9 = 0 ∧ lag F 9 = 1 := by decide
theorem old_test :
    triples E 1 4 = 2 ∧ triples E 3 4 = 2 ∧
    triples F 1 4 = 1 ∧ triples F 3 4 = 1 := by decide
theorem consecutive : triples E 1 2 = 4 ∧ triples F 1 2 = 0 := by decide

-- F has no duplicated phases. Each shifted F entry present in E counts once.
theorem F_unique : (phases F 63).Nodup := by decide
def common (offset : Nat) :=
  (F.filter fun a => (phases E 63).contains ((a+offset)%63)).length

set_option maxHeartbeats 2000000 in
theorem sharp_overlap :
    ((List.range 63).all fun t => common t <= 4) = true ∧ common 57 = 4 := by decide

def disjoint (t : Int) : Bool :=
  decide (1000001 * (mid (314+t) - 28436363518040045568000) <
          999999 * (mid (314+t) + 28436363518040045568000))
theorem ppm_transition : disjoint 26 = true ∧ disjoint 27 = false := by decide

def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem ten_collision :
    ((List.range 9).all fun i => sums E (i+1) == sums F (i+1)) = true ∧
    sums F 10 = sums E 10 + 56872727036080091136000 := by decide

def G : List Nat := [6,7,134,183,203,243,328,416,417,494,616,621,622,704,817,829]
def J : List Nat := [1,13,126,208,209,214,336,413,414,502,587,627,647,696,823,824]
theorem lifted_mirrors : J = (G.map fun a => 830-a).reverse := by decide
theorem lifted_collision :
    ((List.range 10).all fun i => sums G (i+1) == sums J (i+1)) = true ∧
    sums G 11 = sums J 11 + 126371199474169962504192000 := by decide
end GreatWorkLean.Ladder.TwelfthRung
