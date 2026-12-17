/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Eighth spatial moment and paired phases
Algebra and finite witnesses. The differential recurrence is a hypothesis.
The real-root argument and the probability model appear in the notes.
-/
namespace GreatWorkLean.Ladder.TenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

def H (x : R) := x^8 - 1326*x^6 + 553809*x^4 - 72754084*x^2

theorem reflection (x : R) : H (-x) = H x := by unfold H; grind

theorem factor_A (x : R) :
    (x^2-25)*(x^2-196)*(x^2-529)*(x^2-576) = H x + 1493049600 := by
  unfold H
  grind

theorem factor_B (x : R) :
    (x^2-4)*(x^2-256)*(x^2-441)*(x^2-625) = H x + 282240000 := by
  unfold H
  grind

theorem one_age (x k : R) (h : H x + k = 0) : k = -H x := by grind

theorem eighth_sum (p k : R)
    (h : p-1326*693368052+553809*1301316-72754084*2652+8*k = 0) :
    p = 391669355076-8*k := by grind

-- At order 16 the normalized moment has the form a+b*k+k^2.
def quad (a b k : R) := a+b*k+k^2

theorem blend (a b k d : R) :
    quad a b (k+d) + quad a b (k-d) - 2*quad a b k = 2*d^2 := by
  unfold quad
  grind

def midpoint (s : R) :=
  8*s^8 + 74256*s^6 + 91092120*s^4 + 19414305456*s^2 + 384568196676

theorem signal_A (s : R) :
    (s-24)^8+(s-23)^8+(s-14)^8+(s-5)^8+(s+5)^8+(s+14)^8+(s+23)^8+(s+24)^8 =
      midpoint s - 4843238400 := by unfold midpoint; grind

theorem signal_B (s : R) :
    (s-25)^8+(s-21)^8+(s-16)^8+(s-2)^8+(s+2)^8+(s+16)^8+(s+21)^8+(s+25)^8 =
      midpoint s + 4843238400 := by unfold midpoint; grind

set_option maxHeartbeats 4000000 in
theorem generating (z : R) :
    (z+z^5+z^10+z^24+z^28+z^42+z^47+z^51) -
    (z^2+z^3+z^12+z^21+z^31+z^40+z^49+z^50) =
    z*(1-z)*(1-z^2)*(1-z^3)*(1-z^5)*(1-z^7)*(1-z^8)*(1-z^11)*(1-z^13) := by
  grind

theorem eighth_contraction (r u rho : R) :
    8*r^6*u+48*r^4*(r^2*u-rho) = 56*r^6*u-48*r^4*rho := by grind

-- qj, dj are the order j time derivatives of Mj, Rj, respectively.
theorem corrected (q8 q6 q4 q2 d6 d4 d2 c u : R)
    (h2 : q2 = 2*c^2*u)
    (h4 : q4 = c^2*(12*q2-8*d2))
    (h6 : q6 = c^2*(30*q4-24*d4))
    (h8 : q8 = c^2*(56*q6-48*d6)) :
    q8+13440*c^6*d2+1344*c^4*d4+48*c^2*d6 = 40320*c^8*u := by
  rw [h8,h6,h4,h2]
  grind
end Algebra

def A : List Nat := [2,3,12,21,31,40,49,50]
def B : List Nat := [1,5,10,24,28,42,47,51]

def hist (xs : List Nat) (period : Nat) (offset : Nat := 0) :=
  (List.range period).map fun r => (xs.map fun x => (x + offset) % period).count r

theorem marginals : hist A 2 = hist B 2 ∧ hist A 7 = hist B 7 := by decide
theorem swap : hist A 14 7 = hist B 14 ∧ hist B 14 7 = hist A 14 := by decide

def readsA (x : Nat) : Bool := (x % 2 == 1) == (x % 7 == 0 || x % 7 == 3)

theorem decode : A.all readsA = true ∧ B.all (fun t => !(readsA t)) = true := by
  decide

def overlap (p : Nat) : Bool := A.any fun a => B.any fun b => a % p == b % p

theorem first_perfect :
    ((List.range 13).all fun i => overlap (i+1)) = true ∧ overlap 14 = false := by
  decide

def disjoint (t : Int) : Bool :=
  decide (1000001 * (midpoint (26+t) - 4843238400) <
          999999 * (midpoint (26+t) + 4843238400))

theorem ppm_transition : disjoint 31 = true ∧ disjoint 32 = false := by decide

def C : List Nat := [2,18,42,66,113,116,169,175,199]
def D : List Nat := [1,25,31,84,87,134,158,182,198]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum

theorem next_mirror : D = (C.map fun t => 200-t).reverse := by decide
theorem nine_collision :
    sums C 1 = sums D 1 ∧ sums C 2 = sums D 2 ∧ sums C 3 = sums D 3 ∧
    sums C 4 = sums D 4 ∧ sums C 5 = sums D 5 ∧ sums C 6 = sums D 6 ∧
    sums C 7 = sums D 7 ∧ sums C 8 = sums D 8 ∧
    sums C 9 = sums D 9 + 30396825300441600 := by decide
end GreatWorkLean.Ladder.TenthRung
