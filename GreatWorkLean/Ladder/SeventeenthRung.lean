/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Fifteenth spatial moment and folded harmonics
Conditional field algebra and finite calculations. Continuum arguments are in the notes.
-/
namespace GreatWorkLean.Ladder.SeventeenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

theorem contraction (r u rho : R) :
    15*r^13*u+195*r^11*(r^2*u-rho) = 210*r^13*u-195*r^11*rho := by grind

theorem corrected (q15 q13 q11 q9 q7 q5 q3 d13 d11 d9 d7 d5 d3 d1 c f : R)
    (h3 : q3=c^2*(6*f-3*d1))
    (h5 : q5=c^2*(20*q3-15*d3))
    (h7 : q7=c^2*(42*q5-35*d5))
    (h9 : q9=c^2*(72*q7-63*d7))
    (h11 : q11=c^2*(110*q9-99*d9))
    (h13 : q13=c^2*(156*q11-143*d11))
    (h15 : q15=c^2*(210*q13-195*d13)) :
    q15+653837184000*c^14*d1+163459296000*c^12*d3+9081072000*c^10*d5+
      227026800*c^8*d7+3243240*c^6*d9+30030*c^4*d11+195*c^2*d13 =
      1307674368000*c^14*f := by
  rw [h15,h13,h11,h9,h7,h5,h3]
  grind

def C (x : R) := x^15-15*x^13+90*x^11-275*x^9+450*x^7-378*x^5+140*x^3-15*x
def C3 (x : R) := x^3-3*x
def C5 (x : R) := x^5-5*x^3+5*x
theorem three_inside_five (x : R) : C5 (C3 x)=C x := by unfold C C5 C3; grind
theorem five_inside_three (x : R) : C3 (C5 x)=C x := by unfold C C3 C5; grind
theorem odd_C (x : R) : C (-x) = -C x := by unfold C; grind
theorem reflection (x t : R) (h : 300*C x=2*t-505) :
    300*C (-x)=2*(505-t)-505 := by rw [odd_C]; grind
theorem score_reversal (x : R) : C (C (-x)) = -C (C x) := by rw [odd_C, odd_C]
theorem common_sum (a b t u : R) (h : a+t=6-b+u) : a+b=6+u-t := by grind
theorem bispectral_shift (a b c t : R) :
    23*(a+t)+19*(b+t)-42*(c+t)=23*a+19*b-42*c := by grind
theorem bispectral_reversal (a b c t : R) :
    23*(t-a)+19*(t-b)-42*(t-c)= -(23*a+19*b-42*c) := by grind
theorem two_flashes (t : R) : (1^15+(-1)^15)*t=0 := by grind
theorem three_flashes (t : R) : (2^15+(-1)^15+(-1)^15)*t=32766*t := by grind

def P (t : R) :=
    (t+503)*(t+481)*(t+445)*(t+439)*(t+379)*(t+373)*(t+353)*(t+335)*(t+323)*(t+247)*(t+245)*(t+241)*(t+223)*(t+221)*(t+217)*(t+157)*(t+143)*(t+133)*(t+127)*(t+91)*(t+83)*(t+77)*(t+59)*(t+55)*(t+19)*(t-5)*(t-13)*(t-23)*(t-31)*(t-35)*(t-73)*(t-103)*(t-109)*(t-131)*(t-139)*(t-145)*(t-169)*(t-181)*(t-191)*(t-203)*(t-269)*(t-275)*(t-287)*(t-295)*(t-319)*(t-325)*(t-391)*(t-407)*(t-427)*(t-433)*(t-493)*(t-497)
def Q (t : R) := P (-t)
theorem direct_mirror (x : R) : P (300*C (-x)) = Q (300*C x) := by
  rw [odd_C,show 300*(-C x)= -(300*C x) by grind]
  rfl
theorem control_mirror (x : R) : C (Q (-x))=C (P x) := by
  unfold Q
  rw [show - -x=x by grind]
end Algebra
theorem degree_shift (n d k : Nat) : n*k-d*k=(n-d)*k := (Nat.sub_mul n d k).symm
theorem index225 : 52*15-37*15=225 ∧ 52*15=780 ∧ 225=15*15 := by decide
theorem gap225 : 225*469124692133213608069554398822400000*59604644775390625 =
    780*300^15*562130941736364 := by decide
def A : List Nat := [1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,186,189,207,211,214,223,225,243,255,259,264,268,270,289,304,307,318,322,325,337,343,348,354,387,390,396,400,412,415,448,456,466,469,499,501]
def B : List Nat := [4,6,36,39,49,57,90,93,105,109,115,118,151,157,162,168,180,183,187,198,201,216,235,237,241,246,250,262,280,282,291,294,298,316,319,324,331,361,363,364,373,375,376,414,420,429,439,442,472,475,493,504]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem mirrors : B=(A.map fun a => 505-a).reverse := by decide
theorem collision :
    ((List.range 14).all fun i => sums A (i+1)==sums B (i+1)) = true ∧
    sums B 15 = sums A 15 + 214748241638128787873636352000000 := by decide

-- Scaled harmonic pair 300^j C_j(y/300), 300^(j+1) C_(j+1)(y/300).
def modes (y : Int) : Nat → Int × Int
  | 0 => (2,y)
  | k+1 => let p := modes y k; (p.2, y*p.2-90000*p.1)
def signal (xs : List Nat) (k : Nat) :=
    (xs.map fun (t : Nat) => (modes (2*(Int.ofNat t)-505) k).1).sum
def diff (k : Nat) := signal B k - signal A k
def folded (k : Nat) : Int := if k%15 = 0 then diff (k/15) else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem low_modes : ((List.range 15).all fun i => diff i == 0) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem mode225 : folded 225 = 7036870381998204121043315982336000000 := by decide

theorem before225 (k : Nat) (h : k < 225) : folded k = 0 := by
  unfold folded
  split
  · have lt : k / 15 < 15 := by omega
    have h0 := List.all_eq_true.mp low_modes (k/15) (List.mem_range.mpr lt)
    simpa using h0
  · rfl

-- A dimension-free finite obstruction for integer-scaled weights and offsets.
-- Each pair contains a square weight and the signed contribution at its age.
theorem certificate (xs : List (Nat × Int)) (limit : Nat)
    (small : (xs.map Prod.fst).sum < limit)
    (rule : ∀ p ∈ xs, 0 < p.2 → limit ≤ p.1) :
    (xs.map Prod.snd).sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons] at small ⊢
    have hp : p.2 ≤ 0 := by
      have hh := rule p (by simp)
      omega
    have ht := ih (by omega) (fun q hq => rule q (by simp [hq]))
    omega

def phases (xs : List Nat) (m : Nat) := xs.map fun a => a%m
def hist (xs : List Nat) (m : Nat) := (List.range m).map fun i => (phases xs m).count i
theorem blind : hist A 19=hist B 19 ∧ hist A 23=hist B 23 ∧ hist A 24=hist B 24 := by decide
def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => ((phases xs 437).count ((a+i)%437)) *
    ((phases xs 437).count ((a+j)%437))).sum
theorem triangle : triples A 4 6=1 ∧ triples A 2 6=0 ∧
    triples B 4 6=0 ∧ triples B 2 6=1 := by decide
def shared (m t : Nat) := (B.filter fun b => (phases A m).contains ((b+t)%m)).length
theorem unique : (phases (A++B) 437).Nodup ∧ (phases (A++B) 552).Nodup := by decide
theorem calibrated : shared 437 0=0 ∧ shared 552 0=0 := by decide
theorem exact_shift : (B.filter fun b => (A.map (·+150)).contains b).length=24 := by decide
theorem alias_witness : 109 ∈ B ∧ 396 ∈ A ∧ (109+287)%437=396 ∧
    (109+402)%552=511 ∧ 511 ∉ A := by decide
theorem overlap_witness : shared 437 287=25 ∧ shared 552 402=24 := by decide

def pivots : List Int := [-505,-492,-463,-442,-409,-376,-363,-344,-329,-285,-246,-243,-232,-222,-219,-187,-150,-138,-130,-109,-87,-80,-68,-57,-37,-7,9,18,27,33,54,88,106,120,135,142,157,175,186,197,236,272,281,291,307,322,358,399,417,430,463,495,505]
set_option maxHeartbeats 4000000 in
theorem reverse_brackets :
    ((List.range 53).all fun i => decide (2*(10:Int)^112 < (-1:Int)^i*P (pivots[i]!)))=true := by decide

theorem max_two {T : Type} (a b c d e f : T)
    (ac : a ≠ c) (ae : a ≠ e) (ce : c ≠ e)
    (one : (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    (two : (a=e ∧ b=f) ∨ (a=f ∧ b=e)) : False := by grind
theorem error_bound (e k b : Nat) (h : k>b+2*e) : k-2*e>b := by omega
theorem tolerances : 25+2*13<52 ∧ 52≤25+2*14 ∧ 2+2*388<780 ∧ 780≤2+2*389 ∧
    1+2*389<780 ∧ 780≤1+2*390 := by decide
end GreatWorkLean.Ladder.SeventeenthRung
