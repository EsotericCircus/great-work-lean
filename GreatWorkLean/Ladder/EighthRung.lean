/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Sixth moments, a six-packet family, and conditional two-step recurrence

Lean 4.36.0, core only. All continuum and physics assumptions are external.
The ring identities use cleared denominators. Cancellation of positive
integer factors in real arithmetic is left to the interpretation.
-/
namespace GreatWorkLean.Ladder.EighthRung
section Algebra
variable {R : Type} [Lean.Grind.CommRing R]

def key (x : R) := (x^3-91*x)^2
def ps (a b c d e f : R) (k : Nat) :=
  a^k+b^k+c^k+d^k+e^k+f^k

-- Centered Newton identities to degree six. Multiplication by 720
-- keeps the result valid as a polynomial over a commutative ring.
set_option maxHeartbeats 8000000 in
theorem centered_polynomial (a b c d e f x : R) (h : a+b+c+d+e+f = 0) :
    720*(x-a)*(x-b)*(x-c)*(x-d)*(x-e)*(x-f) =
      720*x^6 - 360*ps a b c d e f 2*x^4 - 240*ps a b c d e f 3*x^3
      + 90*((ps a b c d e f 2)^2-2*ps a b c d e f 4)*x^2
      + (120*ps a b c d e f 2*ps a b c d e f 3 - 144*ps a b c d e f 5)*x
      - 120*ps a b c d e f 6 + 90*ps a b c d e f 2*ps a b c d e f 4
      + 40*(ps a b c d e f 3)^2 - 15*(ps a b c d e f 2)^3 := by
  have hf : f = -(a+b+c+d+e) := by grind
  rw [hf]
  unfold ps
  grind

theorem family (a b c d e f x : R) (h : a+b+c+d+e+f = 0)
    (h2 : ps a b c d e f 2 = 364) (h3 : ps a b c d e f 3 = 0)
    (h4 : ps a b c d e f 4 = 33124) (h5 : ps a b c d e f 5 = 0) :
    720*(x-a)*(x-b)*(x-c)*(x-d)*(x-e)*(x-f) =
      120*(6*key x + 3014284 - ps a b c d e f 6) := by
  rw [centered_polynomial a b c d e f x h,h2,h3,h4,h5]
  unfold key
  grind

theorem one_sample (a b c d e f : R) (h : a+b+c+d+e+f = 0)
    (h2 : ps a b c d e f 2 = 364) (h3 : ps a b c d e f 3 = 0)
    (h4 : ps a b c d e f 4 = 33124) (h5 : ps a b c d e f 5 = 0) :
    120*ps a b c d e f 6 = 120*(6*key a + 3014284) := by
  have ha := family a b c d e f a h h2 h3 h4 h5
  grind

theorem mirror_invariant (x : R) : key (-x) = key x := by unfold key; grind

-- Once x is measured, the five other centered roots come from
-- reflection and the roots of a single quadratic.
theorem one_flash_factor (x y : R) :
    key y - key x = (y-x)*(y+x)*(y^2+x*y+x^2-91)*(y^2-x*y+x^2-91) := by
  unfold key
  grind

theorem quadratic_discriminant (x y : R) :
    4*(y^2+x*y+x^2-91) = (2*y+x)^2 - (364-3*x^2) := by grind

theorem factor_A (x : R) :
    (x^2-1)*(x^2-81)*(x^2-100) = key x - 8100 := by unfold key; grind

theorem factor_B (x : R) :
    (x^2-25)*(x^2-36)*(x^2-121) = key x - 108900 := by unfold key; grind

theorem endpoint_factorization (x : R) :
    27*key x - 4*91^3 = (3*x^2-91)^2*(3*x^2-364) := by unfold key; grind

def midpoint (s : R) := 6*s^6+5460*s^4+496860*s^2+3365284

theorem signal_A (s : R) :
    (s-10)^6+(s-9)^6+(s-1)^6+(s+1)^6+(s+9)^6+(s+10)^6 =
      midpoint s - 302400 := by unfold midpoint; grind

theorem signal_B (s : R) :
    (s-11)^6+(s-6)^6+(s-5)^6+(s+5)^6+(s+6)^6+(s+11)^6 =
      midpoint s + 302400 := by unfold midpoint; grind

-- b is the squared closest distance. c sets speed and m*c^2 is packet energy.
def ray (m c b a t : R) := m*c^2*(b+c^2*(t+a)^2)^3

set_option maxHeartbeats 3000000 in
theorem sixth_difference (m c b a t h : R) :
    ray m c b a (t+6*h) - 6*ray m c b a (t+5*h) +
    15*ray m c b a (t+4*h) - 20*ray m c b a (t+3*h) +
    15*ray m c b a (t+2*h) - 6*ray m c b a (t+h) +
    ray m c b a t = 720*m*c^8*h^6 := by unfold ray; grind

-- rho = epsilon_0[(x.E)^2+c^2(x.B)^2].
theorem sixth_contraction (r u rho : R) :
    6*r^4*u+24*r^2*(r^2*u-rho) = 30*r^4*u-24*r^2*rho := by grind

-- qk is the k-th time derivative of Mk. d2 = R2'', d4 = R4^(4).
theorem corrected (c u q2 q4 q6 d2 d4 : R)
    (h2 : q2 = 2*c^2*u)
    (h4 : q4 = c^2*(12*q2-8*d2))
    (h6 : q6 = c^2*(30*q4-24*d4)) :
    q6 + 240*c^4*d2 + 24*c^2*d4 = 720*c^6*u := by
  rw [h6,h4,h2]
  grind

-- A n is the normalized raw derivative. T n is one local correction.
-- q = c^2. Start at j = 0 for the energy chain or j = 1 for radial flow.
def accumulated (T : Nat → R) (q : R) (j : Nat) : Nat → R
  | 0 => 0
  | k+1 => T (j+2*k+2) + q * accumulated T q j k

theorem all_orders (A T : Nat → R) (q : R)
    (step : ∀ n, A (n+2) + T (n+2) = q * A n)
    (j k : Nat) :
    A (j+2*k) + accumulated T q j k = q^k * A j := by
  induction k with
  | zero => simp only [accumulated, Nat.mul_zero, Nat.add_zero]; grind
  | succ k ih =>
    rw [accumulated, show j+2*(k+1) = j+2*k+2 by omega]
    have h := step (j+2*k)
    rw [Lean.Grind.Semiring.pow_succ]
    grind
end Algebra

def disjoint (t : Int) : Bool :=
  decide (1000001 * (midpoint (12+t) - 302400) <
          999999 * (midpoint (12+t) + 302400))

theorem ppm_transition : disjoint 46 = true ∧ disjoint 47 = false := by decide

def sums (xs : List Int) (k : Nat) := (xs.map fun t => t^k).sum
def A : List Int := [2,3,11,13,21,22]
def B : List Int := [1,6,7,17,18,23]

theorem sixth_separates : sums A 6 = 205745188 ∧ sums B 6 = 206349988 := by decide

def sevenA : List Int := [1,19,28,59,65,90,102]
def sevenB : List Int := [2,14,39,45,76,85,103]
theorem seven_collision :
    sums sevenA 1 = sums sevenB 1 ∧ sums sevenA 2 = sums sevenB 2 ∧
    sums sevenA 3 = sums sevenB 3 ∧ sums sevenA 4 = sums sevenB 4 ∧
    sums sevenA 5 = sums sevenB 5 ∧ sums sevenA 6 = sums sevenB 6 ∧
    sums sevenB 7 - sums sevenA 7 = 97772875200 := by decide
end GreatWorkLean.Ladder.EighthRung
