/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Seventeenth spatial moment and folded harmonics
Conditional field algebra and finite calculations. Continuum arguments are in the notes.
-/
namespace GreatWorkLean.Ladder.NineteenthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

theorem contraction (r u rho : R) :
    17*r^15*u+255*r^13*(r^2*u-rho) = 272*r^15*u-255*r^13*rho := by grind

theorem corrected (q17 q15 q13 q11 q9 q7 q5 q3 d15 d13 d11 d9 d7 d5 d3 d1 c f : R)
    (h3 : q3=c^2*(6*f-3*d1))
    (h5 : q5=c^2*(20*q3-15*d3))
    (h7 : q7=c^2*(42*q5-35*d5))
    (h9 : q9=c^2*(72*q7-63*d7))
    (h11 : q11=c^2*(110*q9-99*d9))
    (h13 : q13=c^2*(156*q11-143*d11))
    (h15 : q15=c^2*(210*q13-195*d13))
    (h17 : q17=c^2*(272*q15-255*d15)) :
    q17+177843714048000*c^16*d1+44460928512000*c^14*d3+2470051584000*c^12*d5+
      61751289600*c^10*d7+882161280*c^8*d9+8168160*c^6*d11+53040*c^4*d13+255*c^2*d15 =
      355687428096000*c^16*f := by
  rw [h17,h15,h13,h11,h9,h7,h5,h3]
  grind

def C (x : R) := x^17-17*x^15+119*x^13-442*x^11+935*x^9-1122*x^7+714*x^5-204*x^3+17*x
theorem odd_C (x : R) : C (-x) = -C x := by unfold C; grind
theorem reflection (x t : R) (h : 450*C x=2*t-823) :
    450*C (-x)=2*(823-t)-823 := by rw [odd_C]; grind
theorem score_reversal (x : R) : C (C (-x)) = -C (C x) := by rw [odd_C, odd_C]
theorem common_sum (a b t u : R) (h : a+t=6-b+u) : a+b=6+u-t := by grind
theorem bispectral_shift (a b c t : R) :
    120*(a+t)+406*(b+t)-526*(c+t)=120*a+406*b-526*c := by grind
theorem bispectral_reversal (a b c t : R) :
    120*(t-a)+406*(t-b)-526*(t-c)= -(120*a+406*b-526*c) := by grind
theorem two_flashes (t : R) : (1^17+(-1)^17)*t=0 := by grind
theorem three_flashes (t : R) : (2^17+(-1)^17+(-1)^17)*t=131070*t := by grind

def P (t : R) :=
    (t+821)*(t+799)*(t+763)*(t+757)*(t+727)*(t+723)*(t+697)*(t+691)*(t+671)*(t+663)*(t+657)*(t+653)*(t+641)*(t+621)*(t+563)*(t+559)*(t+555)*(t+549)*(t+541)*(t+539)*(t+535)*(t+525)*(t+517)*(t+505)*(t+461)*(t+445)*(t+433)*(t+411)*(t+409)*(t+401)*(t+399)*(t+395)*(t+377)*(t+375)*(t+369)*(t+361)*(t+339)*(t+337)*(t+333)*(t+305)*(t+303)*(t+295)*(t+287)*(t+283)*(t+267)*(t+265)*(t+261)*(t+253)*(t+245)*(t+243)*(t+211)*(t+203)*(t+197)*(t+187)*(t+177)*(t+173)*(t+171)*(t+163)*(t+153)*(t+147)*(t+139)*(t+137)*(t+127)*(t+103)*(t+87)*(t+65)*(t+57)*(t+55)*(t+45)*(t+43)*(t+35)*(t+31)*(t+23)*(t+13)*(t+9)*(t+5)*(t-1)*(t-11)*(t-15)*(t-27)*(t-71)*(t-73)*(t-77)*(t-85)*(t-91)*(t-93)*(t-99)*(t-101)*(t-105)*(t-109)*(t-123)*(t-143)*(t-157)*(t-175)*(t-191)*(t-195)*(t-199)*(t-207)*(t-217)*(t-225)*(t-227)*(t-241)*(t-249)*(t-251)*(t-259)*(t-273)*(t-285)*(t-289)*(t-299)*(t-307)*(t-321)*(t-323)*(t-331)*(t-341)*(t-349)*(t-353)*(t-357)*(t-363)*(t-387)*(t-391)*(t-427)*(t-447)*(t-449)*(t-453)*(t-457)*(t-463)*(t-471)*(t-477)*(t-487)*(t-509)*(t-521)*(t-553)*(t-583)*(t-587)*(t-593)*(t-603)*(t-605)*(t-609)*(t-613)*(t-643)*(t-669)*(t-675)*(t-709)*(t-711)*(t-725)*(t-733)*(t-745)*(t-751)*(t-811)*(t-815)
def Q (t : R) := P (-t)
theorem direct_mirror (x : R) : P (450*C (-x)) = Q (450*C x) := by
  rw [odd_C,show 450*(-C x)= -(450*C x) by grind]
  rfl
theorem control_mirror (x : R) : C (Q (-x))=C (P x) := by
  unfold Q
  rw [show - -x=x by grind]
end Algebra
theorem degree_shift (n d k : Nat) : n*k-d*k=(n-d)*k := (Nat.sub_mul n d k).symm
theorem index289 : 150*17-133*17=289 ∧ 150*17=2550 ∧ 289=17*17 := by decide
theorem gap289 : 704209305923484341316440281841664000000*1082440341822803020477294921875 =
    150*225^17*523493944859388916571045888 := by decide

def A : List Nat := [1,12,30,33,48,50,63,66,76,80,83,85,91,101,130,132,134,137,141,142,144,149,153,159,181,189,195,206,207,211,212,214,223,224,227,231,242,243,245,259,260,264,268,270,278,279,281,285,289,290,306,310,313,318,323,325,326,330,335,338,342,343,348,360,368,379,383,384,389,390,394,396,400,405,407,409,412,417,419,425,447,448,450,454,457,458,461,462,464,466,473,483,490,499,507,509,511,515,520,524,525,532,536,537,541,548,554,556,561,565,572,573,577,582,586,588,590,593,605,607,625,635,636,638,640,643,647,650,655,666,672,688,703,705,708,713,714,716,718,733,746,749,766,767,774,778,784,787,817,819]
def B : List Nat := [4,6,36,39,45,49,56,57,74,77,90,105,107,109,110,115,118,120,135,151,157,168,173,176,180,183,185,187,188,198,216,218,230,233,235,237,241,246,250,251,258,262,267,269,275,282,286,287,291,298,299,303,308,312,314,316,324,333,340,350,357,359,361,362,365,366,369,373,375,376,398,404,406,411,414,416,418,423,427,429,433,434,439,440,444,455,463,475,480,481,485,488,493,497,498,500,505,510,513,517,533,534,538,542,544,545,553,555,559,563,564,578,580,581,592,596,599,600,609,611,612,616,617,628,634,642,664,670,674,679,681,682,686,689,691,693,722,732,738,740,743,747,757,760,773,775,790,793,811,822]
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def sums (xs : List Nat) (n : Nat) := (xs.map fun a => a^n).sum
theorem mirrors : B=(A.map fun a => 823-a).reverse := by decide
theorem collision :
    ((List.range 16).all fun i => sums A (i+1)==sums B (i+1)) = true ∧
    sums B 17 = sums A 17 + 704209305923484341316440281841664000000 := by decide

-- Scaled harmonic pair 450^j C_j(y/450), 450^(j+1) C_(j+1)(y/450).
def modes (y : Int) : Nat → Int × Int
  | 0 => (2,y)
  | k+1 => let p := modes y k; (p.2, y*p.2-202500*p.1)
def signal (xs : List Nat) (k : Nat) :=
    (xs.map fun (t : Nat) => (modes (2*(Int.ofNat t)-823) k).1).sum
def diff (k : Nat) := signal B k - signal A k
def folded (k : Nat) : Int := if k%17 = 0 then diff (k/17) else 0

theorem low_modes : ((List.range 17).all fun i => diff i == 0) = true := by decide

theorem mode289 : folded 289 = 92302122146002939585028460621550583808000000 := by decide

theorem before289 (k : Nat) (h : k < 289) : folded k = 0 := by
  unfold folded
  split
  · have lt : k / 17 < 17 := by omega
    have h0 := List.all_eq_true.mp low_modes (k/17) (List.mem_range.mpr lt)
    simpa using h0
  · rfl


-- The first nonzero index multiplies for any two positive fold orders.
-- Identification of this sparse sequence with root averages is a separate step.
def stretch (d : Nat) (f : Nat → Int) (k : Nat) := if k%d=0 then f (k/d) else 0
theorem first_stretched (d n : Nat) (f : Nat → Int) (hd : 0<d)
    (lo : ∀ k, k<n → f k=0) (hi : f n ≠ 0) :
    (∀ k, k<n*d → stretch d f k=0) ∧ stretch d f (n*d) ≠ 0 := by
  constructor
  · intro k hk
    have h := lo (k/d) ((Nat.div_lt_iff_lt_mul hd).mpr hk)
    simp [stretch,h]
  · simp [stretch,Nat.mul_div_cancel _ hd,hi]

def phases (xs : List Nat) (m : Nat) := xs.map fun a => a%m
def hist (xs : List Nat) (m : Nat) := (List.range m).map fun i => (phases xs m).count i
theorem blind : hist A 29=hist B 29 ∧ hist A 30=hist B 30 := by decide
def triples (xs : List Nat) (i j : Nat) :=
  (xs.map fun a => ((phases xs 870).count ((a+i)%870)) *
    ((phases xs 870).count ((a+j)%870))).sum
theorem triangle : triples A 6 19=1 ∧ triples A 13 19=0 ∧
    triples B 6 19=0 ∧ triples B 13 19=1 := by decide
def shared (m t : Nat) := (B.filter fun b => (phases A m).contains ((b+t)%m)).length
theorem unique : (phases (A++B) 870).Nodup := by decide
theorem calibrated : shared 870 0=0 := by decide
theorem exact_shift : (B.filter fun b => (A.map (·+27)).contains b).length=72 := by decide
theorem overlap_witness : shared 870 843=72 := by decide

def pivots : List Int := [-823,-810,-781,-760,-742,-725,-710,-694,-681,-667,-660,-655,-647,-631,-592,-561,-557,-552,-545,-540,-537,-530,-521,-511,-483,-453,-439,-422,-410,-405,-400,-397,-386,-376,-372,-365,-350,-338,-335,-319,-304,-299,-291,-285,-275,-266,-263,-257,-249,-244,-227,-207,-200,-192,-182,-175,-172,-167,-158,-150,-143,-138,-132,-115,-95,-76,-61,-56,-50,-44,-39,-33,-27,-18,-11,-7,-2,6,13,21,49,72,75,81,88,92,96,100,103,107,116,133,150,166,183,193,197,203,212,221,226,234,245,250,255,266,279,287,294,303,314,322,327,336,345,351,355,360,375,389,409,437,448,451,455,460,467,474,482,498,515,537,568,585,590,598,604,607,611,628,656,672,692,710,718,729,739,748,781,813,823]
set_option exponentiation.threshold 512 in
theorem reverse_brackets :
    ((List.range 151).all fun i => decide (2*(10:Int)^356 < (-1:Int)^i*P (pivots[i]!)))=true := by decide

theorem max_two {T : Type} (a b c d e f : T)
    (ac : a ≠ c) (ae : a ≠ e) (ce : c ≠ e)
    (one : (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    (two : (a=e ∧ b=f) ∨ (a=f ∧ b=e)) : False := by grind
theorem error_bound (e k b : Nat) (h : k>b+2*e) : k-2*e>b := by omega
theorem tolerances : 72+2*38<150 ∧ 150≤72+2*39 ∧ 2+2*1273<2550 ∧ 2550≤2+2*1274 ∧
    1+2*1274<2550 ∧ 2550≤1+2*1275 := by decide
end GreatWorkLean.Ladder.NineteenthRung
