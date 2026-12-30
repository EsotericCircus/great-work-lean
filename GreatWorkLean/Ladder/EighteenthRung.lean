/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Sixteenth spatial order
Finite algebra only. The Maxwell evolution, real-root counts, gap enclosures,
moment equivalence and polynomial certificate analysis are in the notes and Python.
-/
namespace GreatWorkLean.Ladder.EighteenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]
theorem contraction (r u rho : R) :
    16*r^14*u+224*r^12*(r^2*u-rho) = 240*r^14*u-224*r^12*rho := by grind

theorem corrected (q16 q14 q12 q10 q8 q6 q4 q2 d14 d12 d10 d8 d6 d4 d2 c u : R)
    (h2 : q2=2*c^2*u)
    (h4 : q4=c^2*(12*q2-8*d2))
    (h6 : q6=c^2*(30*q4-24*d4))
    (h8 : q8=c^2*(56*q6-48*d6))
    (h10 : q10=c^2*(90*q8-80*d8))
    (h12 : q12=c^2*(132*q10-120*d10))
    (h14 : q14=c^2*(182*q12-168*d12))
    (h16 : q16=c^2*(240*q14-224*d14)) :
    q16+6974263296000*c^14*d2+697426329600*c^12*d4+24908083200*c^10*d6+
    461260800*c^8*d8+5241600*c^6*d10+40320*c^4*d12+224*c^2*d14=20922789888000*c^16*u := by
  rw [h16,h14,h12,h10,h8,h6,h4,h2]
  grind

def f (t : R) := t^2-2
def C16 (t : R) := t^16-16*t^14+104*t^12-352*t^10+660*t^8-672*t^6+336*t^4-64*t^2+2
theorem four_maps (t : R) : f (f (f (f t)))=C16 t := by unfold f C16; grind
theorem eight_maps (t : R) : f (f (f (f (f (f (f (f t)))))))=C16 (C16 t) := by
  rw [four_maps, four_maps]
theorem even_C (t : R) : C16 (-t)=C16 t := by unfold C16; grind
theorem even_receiver (t : R) : C16 (C16 (-t))=C16 (C16 t) := by rw [even_C]
theorem difference_sq (x y : R) : f x-f y=(x-y)*(x+y) := by unfold f; grind
theorem pair (a b t : R) : a+t-(b+t)=a-b := by grind
theorem shift (a b c t : R) :
    264*(a+t)-92*(b+t)-172*(c+t)=264*a-92*b-172*c := by grind
theorem reversal (a b c t : R) :
    264*(t-a)-92*(t-b)-172*(t-c)= -(264*a-92*b-172*c) := by grind
theorem inner_constant (v s : R) : (v+s)-(v-s)=2*s := by grind
end Algebra

theorem nested_order (n d k : Nat) : n*k-d*k=(n-d)*k := (Nat.sub_mul n d k).symm
theorem order256 : 88*16-72*16=256 ∧ 88*16=1408 ∧ 256=2^8 := by decide
theorem reverse_order : 1408-(15*88+72)=16 := by decide
theorem exact_gap : 256*619244593615841962651811806445568000000*1490116119384765625 =
    1408*300^16*38974411960387904 := by decide
def U : List Nat := [1,12,30,33,48,50,63,66,76,80,83,85,91,101,130,132,134,137,141,142,144,149,153,159,181,189,195,206,207,211,212,214,223,224,227,231,242,243,245,259,260,264,268,270,279,281,285,289,290,304,306,307,318,322,325,326,335,337,338,342,343,354,360,368,390,396,400,405,407,408,412,415,417,419,448,458,464,466,469,473,483,486,499,501,516,519,537,548]
def V : List Nat := [4,6,36,39,45,49,56,57,74,77,90,105,107,109,110,115,118,120,135,151,157,168,173,176,180,183,185,187,188,198,216,218,230,233,235,237,241,246,250,251,258,262,267,269,280,282,287,291,298,299,303,308,312,314,316,319,331,333,351,361,362,364,366,369,373,376,381,392,398,414,429,431,434,439,440,442,444,459,472,475,492,493,500,504,510,513,543,545]
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem symmetric :
    U=(U.map fun t => 549-t).reverse ∧ V=(V.map fun t => 549-t).reverse := by decide
theorem collision :
    ((List.range 15).all fun i => sums U (i+1)==sums V (i+1)) = true ∧
    sums U 16=sums V 16+151182762113242666663039991808000000 := by decide
-- Scaled harmonic pair 300^j C_j(y/300), 300^(j+1) C_(j+1)(y/300).
def modes (y : Int) : Nat → Int × Int
  | 0 => (2,y)
  | k+1 => let p := modes y k; (p.2, y*p.2-90000*p.1)
def signal (xs : List Nat) (k : Nat) :=
    (xs.map fun (t : Nat) => (modes (2*(Int.ofNat t)-549) k).1).sum
def diff (k : Nat) := signal U k - signal V k
def folded (k : Nat) : Int := if k%16 = 0 then diff (k/16) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem low_modes : ((List.range 16).all fun i => diff i == 0) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem mode256 : folded 256 = 9907913497853471402428988903129088000000 := by decide

theorem before256 (k : Nat) (h : k < 256) : folded k = 0 := by
  unfold folded
  split
  · have lt : k / 16 < 16 := by omega
    have h0 := List.all_eq_true.mp low_modes (k/16) (List.mem_range.mpr lt)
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
set_option maxRecDepth 4096 in
theorem blind : hist U 19=hist V 19 ∧ hist U 23=hist V 23 ∧ hist U 24=hist V 24 := by decide
def pairs (xs : List Nat) (i : Nat) := (xs.map fun a => xs.count ((a+i)%552)).sum
def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => (xs.count ((a+i)%552))*(xs.count ((a+j)%552))).sum
set_option maxRecDepth 4096 in
theorem gap_counts : [44,96,140].map (pairs U) = [6,14,16] ∧
    [44,96,140].map (pairs V) = [6,14,16] := by decide
set_option maxRecDepth 4096 in
theorem triangle : triples U 44 140=1 ∧ triples V 44 140=0 := by decide
set_option maxRecDepth 4096 in
theorem joint : (phases (U++V) 552).Nodup := by decide
set_option maxRecDepth 4096 in
theorem wrap : ((phases U 437).filter (phases V 437).contains).length=4 ∧
    (phases V 437).count 56=2 := by decide
set_option maxRecDepth 4096 in
theorem unwrapped : (V.filter fun v => U.contains (v+27)).length=39 := by decide
theorem harmonic_choice : 11*24=264 ∧ 4*23=92 ∧ 264-92=172 ∧ 6*92=552 := by decide
def P (x : Int) :=
  (x^2-81)*(x^2-169)*(x^2-441)*(x^2-841)*(x^2-961)*(x^2-3481)*(x^2-3969)*(x^2-4225)*(x^2-7569)*(x^2-9025)*(x^2-10201)*(x^2-10609)*(x^2-14641)*(x^2-15625)*(x^2-16129)*(x^2-18225)*(x^2-18769)*(x^2-25281)*(x^2-29241)*(x^2-34969)*(x^2-53361)*(x^2-59049)*(x^2-63001)*(x^2-68121)*(x^2-70225)*(x^2-71289)*(x^2-75625)*(x^2-78961)*(x^2-81225)*(x^2-83521)*(x^2-120409)*(x^2-134689)*(x^2-143641)*(x^2-146689)*(x^2-151321)*(x^2-157609)*(x^2-173889)*(x^2-178929)*(x^2-201601)*(x^2-205209)*(x^2-233289)*(x^2-239121)*(x^2-275625)*(x^2-299209)
def pivP : List Int := [0,11,17,25,30,45,61,64,76,91,98,102,112,123,126,131,136,148,165,179,209,237,247,256,263,266,271,278,283,287,318,357,373,381,386,393,407,420,436,451,468,486,507,536,549]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem bracketsP :
    ((List.range 45).all fun i => decide (2*(10:Int)^192 < (-1:Int)^i*P (pivP[i]!)))=true := by decide

def Q (x : Int) :=
  (x^2-121)*(x^2-225)*(x^2-625)*(x^2-1089)*(x^2-2209)*(x^2-2401)*(x^2-3249)*(x^2-4489)*(x^2-5625)*(x^2-6241)*(x^2-6889)*(x^2-7921)*(x^2-12769)*(x^2-13689)*(x^2-23409)*(x^2-29929)*(x^2-30625)*(x^2-32041)*(x^2-33489)*(x^2-35721)*(x^2-38809)*(x^2-41209)*(x^2-45369)*(x^2-55225)*(x^2-61009)*(x^2-77841)*(x^2-95481)*(x^2-97969)*(x^2-101761)*(x^2-108241)*(x^2-109561)*(x^2-112225)*(x^2-114921)*(x^2-136161)*(x^2-156025)*(x^2-160801)*(x^2-189225)*(x^2-190969)*(x^2-203401)*(x^2-210681)*(x^2-221841)*(x^2-227529)*(x^2-288369)*(x^2-292681)
def pivQ : List Int := [0,13,20,29,40,48,53,62,71,77,81,86,101,115,135,163,174,177,181,186,193,200,208,224,241,263,294,311,316,324,330,333,337,354,382,398,418,436,444,455,465,474,507,539,549]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem bracketsQ :
    ((List.range 45).all fun i => decide (2*(10:Int)^192 < (-1:Int)^i*Q (pivQ[i]!)))=true := by decide

theorem error_bound (e k b : Nat) (h : k>b+2*e) : k-2*e>b := by omega
theorem tolerances : 39+2*24<88 ∧ 88≤39+2*25 ∧ 1+2*703<1408 ∧ 1408≤1+2*704 := by decide
end GreatWorkLean.Ladder.EighteenthRung
