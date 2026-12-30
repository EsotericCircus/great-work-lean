/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Fourteenth spatial order
Finite algebra only. The Maxwell evolution, real-root counts, gap enclosures,
moment equivalence and polynomial certificate analysis are in the notes and Python.
-/
namespace GreatWorkLean.Ladder.SixteenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]
theorem contraction (r u rho : R) :
    14*r^12*u+168*r^10*(r^2*u-rho) = 182*r^12*u-168*r^10*rho := by grind

theorem corrected (q14 q12 q10 q8 q6 q4 q2 d12 d10 d8 d6 d4 d2 c u : R)
    (h2 : q2=2*c^2*u)
    (h4 : q4=c^2*(12*q2-8*d2))
    (h6 : q6=c^2*(30*q4-24*d4))
    (h8 : q8=c^2*(56*q6-48*d6))
    (h10 : q10=c^2*(90*q8-80*d8))
    (h12 : q12=c^2*(132*q10-120*d10))
    (h14 : q14=c^2*(182*q12-168*d12)) :
    q14+29059430400*c^12*d2+2905943040*c^10*d4+103783680*c^8*d6+
    1921920*c^6*d8+21840*c^4*d10+168*c^2*d12=87178291200*c^14*u := by
  rw [h14,h12,h10,h8,h6,h4,h2]
  grind

def C (x : R) := x^14-14*x^12+77*x^10-210*x^8+294*x^6-196*x^4+49*x^2-2
def C7 (x : R) := x^7-7*x^5+14*x^3-7*x
theorem even_C (x : R) : C (-x) = C x := by unfold C; grind
theorem two_then_seven (x : R) : C7 (x^2-2) = C x := by unfold C C7; grind
theorem seven_then_two (x : R) : (C7 x)^2-2 = C x := by unfold C C7; grind
theorem reflected_age (x : R) : C (6-x-3)=C (x-3) := by
  rw [show 6-x-3= -(x-3) by grind, even_C]

def P (t : R) := (t^2-49)*(t^2-4489)*(t^2-5041)*(t^2-5329)*(t^2-8281)*(t^2-9025)*(t^2-9409)*(t^2-29929)*(t^2-34225)*(t^2-41209)*(t^2-49729)*(t^2-52441)*(t^2-83521)*(t^2-87025)*(t^2-109561)*(t^2-124609)
def Q (t : R) := (t^2-361)*(t^2-1681)*(t^2-1849)*(t^2-2209)*(t^2-14161)*(t^2-15625)*(t^2-18769)*(t^2-21025)*(t^2-28561)*(t^2-30625)*(t^2-58081)*(t^2-66049)*(t^2-76729)*(t^2-80089)*(t^2-117649)*(t^2-120409)
def delta (x : R) :=
    -111696355269812763826084380672000*x^18
    + 25753665386041488459802375989755904000*x^16
    - 2291821784924035212503727402280248410112000*x^14
    + 101608097275958731665176320954314995993149440000*x^12
    - 2420484421493570806135611061697072180059554447360000*x^10
    + 31092693599881125353773600137928153858418151153205248000*x^8
    - 205558775668648784089781864053257809258305750109798793216000*x^6
    + 616556273490774014936813633427920983499689916562183246839808000*x^4
    - 677393457066909865829158492539177760062512505776935161550602240000*x^2
    - 17828773691214097217422096187303057123195221698713546951491584000000
set_option maxHeartbeats 4000000 in
theorem factor_difference (t : R) : P t-Q t=delta t := by unfold P Q delta; grind
theorem nested (x : R) : P (200*C x) - Q (200*C x)=delta (200*C x) :=
  factor_difference _
theorem level_score (x t : R) (h : C x=t) : C (C x)=C t := by rw [h]
theorem pair_invariant (x y t : R) : (x+t)-(y+t)=x-y := by grind
theorem triple_invariant (x y z t : R) : 2*(x+t)-(y+t)-(z+t)=2*x-y-z := by grind
theorem pair_weight (v : R) : (1^14+(-1)^14)*v=2*v := by grind
theorem triple_weight (v : R) : (2^14+(-1)^14+(-1)^14)*v=16386*v := by grind
theorem common_difference (a b t u : R) (h : a+t=b+u) : a-b=u-t := by grind
end Algebra

theorem degree_shift (n d k : Nat) : n*k-d*k=(n-d)*k := (Nat.sub_mul n d k).symm
theorem first_index : 32*14-18*14=196 ∧ 32*14=448 ∧ 196=14*14 := by decide
theorem gap_scale :
    196*111696355269812763826084380672000*9765625000000000000000 =
    448*200^14*2912709440621321450109 := by decide

def U : List Nat := [1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,211,213,214,223,225,226,264,270,279,289,292,322,325,343,354]
def V : List Nat := [4,6,36,39,49,57,90,93,105,109,115,118,154,156,157,168,187,198,199,201,237,240,246,250,262,265,298,306,316,319,349,351]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem symmetry :
    U=(U.map fun t => 355-t).reverse ∧ V=(V.map fun t => 355-t).reverse := by decide
theorem collision :
    ((List.range 13).all fun i => sums U (i+1)==sums V (i+1)) = true ∧
    sums U 14 = sums V 14 + 95443662950279461277171712000 := by decide

def phases (xs : List Nat) (m : Nat) := xs.map fun a => a%m
def hist (xs : List Nat) (m : Nat) := (List.range m).map fun i => (phases xs m).count i
theorem blind : hist U 7=hist V 7 ∧ hist U 9=hist V 9 ∧
    hist U 19=hist V 19 ∧ hist U 23=hist V 23 := by decide
def pairs (xs : List Nat) (i : Nat) :=
  (xs.map fun a => (phases xs 437).count ((a+i)%437)).sum
def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => ((phases xs 437).count ((a+i)%437)) *
    ((phases xs 437).count ((a+j)%437))).sum
theorem gaps : [18,112,130].map (pairs U) = [2,2,2] ∧
    [18,112,130].map (pairs V) = [2,2,2] := by decide
theorem triangle : triples U 18 130=1 ∧ triples V 18 130=0 := by decide
def shared (t : Nat) := (V.filter fun b => U.contains ((b+t)%437)).length
theorem unique_phases : (phases U 437).Nodup ∧ (phases V 437).Nodup := by decide
theorem calibrated : shared 0=0 := by decide
theorem exact_shift : (V.filter fun b => U.contains (b+27)).length = 15 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem max437 :
    ((List.range 437).all fun t => shared t <= 15) = true ∧
    shared 27=15 ∧ shared 410=15 := by decide

def pivP : List Int := [0,37,69,72,82,93,96,135,179,194,213,226,259,292,313,342,355]
def pivQ : List Int := [0,30,42,45,83,122,131,141,157,172,208,249,267,280,313,345,355]
theorem brackets_P :
    ((List.range 17).all fun i => decide (2*(10:Int)^63 < (-1:Int)^i*P (pivP[i]!)))=true := by decide
theorem brackets_Q :
    ((List.range 17).all fun i => decide (2*(10:Int)^63 < (-1:Int)^i*Q (pivQ[i]!)))=true := by decide

-- Scaled harmonic pair 200^j C_j(y/200), 200^(j+1) C_(j+1)(y/200).
def modes (y : Int) : Nat → Int × Int
  | 0 => (2,y)
  | k+1 => let p := modes y k; (p.2, y*p.2-40000*p.1)
def signal (xs : List Nat) (k : Nat) :=
    (xs.map fun (t : Nat) => (modes (2*(Int.ofNat t)-355) k).1).sum
def diff (k : Nat) := signal U k - signal V k
def folded (k : Nat) : Int := if k%14 = 0 then diff (k/14) else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem low_modes : ((List.range 14).all fun i => diff i == 0) = true := by decide

theorem mode196 : folded 196 = 1563748973777378693565181329408000 := by decide

theorem before196 (k : Nat) (h : k < 196) : folded k = 0 := by
  unfold folded
  split
  · have lt : k / 14 < 14 := by omega
    have h0 := List.all_eq_true.mp low_modes (k/14) (List.mem_range.mpr lt)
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

theorem error_bound (e k b : Nat) (h : k>b+2*e) : k-2*e>b := by omega
theorem tolerances : 15+2*8<32 ∧ 32≤15+2*9 ∧ 1+2*223<448 ∧ 448≤1+2*224 := by decide
end GreatWorkLean.Ladder.SixteenthRung
