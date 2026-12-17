/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
/-!
# Rung five, radial light packets and distinguishability

The discrete units and equal-energy, constant-speed radial model are inputs.
No physical laws or detector performance are proved here.
-/
namespace GreatWorkLean.Ladder.FifthRung

-- A single radial packet with energy m*c^2 and age a+t.
def shell (m c a t : Int) := m*c^2 * (c*(a+t))^3

theorem third_difference (m c a t h : Int) :
    shell m c a (t+3*h) - 3*shell m c a (t+2*h) +
    3*shell m c a (t+h) - shell m c a t = 6*m*c^5*h^3 := by
  unfold shell
  grind

-- A, B are (1,4,4) and (2,2,5) at t=0. m refers to EACH packet.
theorem gap (m c t : Int) :
    (2*shell m c 2 t + shell m c 5 t) -
    (shell m c 1 t + 2*shell m c 4 t) = 12*m*c^5 := by
  unfold shell
  grind

-- Nine times the sum of cubed deviations from the mean.
def asym (a b c : Int) :=
  2*(a+b+c)^3 - 9*(a+b+c)*(a^2+b^2+c^2) + 9*(a^3+b^3+c^3)

theorem shift_invariant (a b c t : Int) :
    asym (a+t) (b+t) (c+t) = asym a b c := by
  unfold asym
  grind

theorem reflection_odd (a b c k : Int) :
    asym (k-a) (k-b) (k-c) = -asym a b c := by
  unfold asym
  grind

theorem signed_pair : asym 1 4 4 = -54 ∧ asym 2 2 5 = 54 := by decide

-- Newton's identities in a form without division.
def poly6 (p q r x : Int) :=
  6*x^3 - 6*p*x^2 + 3*(p^2-q)*x - (p^3-3*p*q+2*r)

theorem reconstruct (a b c x : Int) :
    poly6 (a+b+c) (a^2+b^2+c^2) (a^3+b^3+c^3) x =
      6*(x-a)*(x-b)*(x-c) := by
  unfold poly6
  grind

theorem root (a b c x : Int)
    (h : poly6 (a+b+c) (a^2+b^2+c^2) (a^3+b^3+c^3) x = 0) :
    x = a ∨ x = b ∨ x = c := by
  rw [reconstruct] at h
  simp only [Int.mul_eq_zero] at h
  omega

-- Smallest and largest agree by the root test. The sum fixes the middle.
theorem unique_three (a b c d e f : Int)
    (ab : a ≤ b) (bc : b ≤ c) (de : d ≤ e) (ef : e ≤ f)
    (p : a+b+c = d+e+f) (q : a^2+b^2+c^2 = d^2+e^2+f^2)
    (r : a^3+b^3+c^3 = d^3+e^3+f^3) : a = d ∧ b = e ∧ c = f := by
  have ha := root d e f a (by rw [← p, ← q, ← r, reconstruct]; simp)
  have hc := root d e f c (by rw [← p, ← q, ← r, reconstruct]; simp)
  have hd := root a b c d (by rw [p, q, r, reconstruct]; simp)
  have hf := root a b c f (by rw [p, q, r, reconstruct]; simp)
  omega

def four (a b c d t : Int) (n : Nat) :=
  (a+t)^n + (b+t)^n + (c+t)^n + (d+t)^n

theorem four_collision (t : Int) :
    four 1 5 8 12 t 1 = four 2 3 10 11 t 1 ∧
    four 1 5 8 12 t 2 = four 2 3 10 11 t 2 ∧
    four 1 5 8 12 t 3 = four 2 3 10 11 t 3 ∧
    four 1 5 8 12 t 4 - four 2 3 10 11 t 4 = 720 := by
  unfold four
  grind

def left (n : Nat) := four 1 5 9 17 0 n + (18 : Int)^n
def right (n : Nat) := four 2 3 11 15 0 n + (19 : Int)^n

theorem five_collision :
    left 1 = right 1 ∧ left 2 = right 2 ∧ left 3 = right 3 ∧
    left 4 = right 4 ∧ right 5 - left 5 = 25200 := by decide

-- The observations are lists of packet ages. Differences use ordered pairs,
-- so multiplicities matter. Equality of sorted lag lists checks every lag.
def insertLag (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertLag x ys

def lags (xs : List Int) :=
  (xs.flatMap fun i => xs.map fun j => j-i).foldr insertLag []

theorem pairs_blind_three : lags [1,4,4] = lags [2,2,5] := by decide
theorem pairs_blind_five :
    lags [1,5,9,17,18] = lags [2,3,11,15,19] := by decide

-- Three-point count at offsets (i,j), including repeated sample positions.
def triples (xs : List Int) (i j : Int) : Nat :=
  (xs.map fun a => xs.count (a+i) * xs.count (a+j)).sum

theorem triple_reads_three :
    triples [1,4,4] 0 3 = 2 ∧ triples [2,2,5] 0 3 = 4 := by decide

theorem triple_reads_five :
    triples [1,5,9,17,18] 1 9 = 0 ∧ triples [2,3,11,15,19] 1 9 = 1 := by decide

-- Place the first occupied bin at zero and the last at L.
-- An arbitrary finite histogram n has no samples beyond L.
def pairsAt (n : Nat → Int) (L : Nat) (bins : List Nat) :=
  (bins.map fun x => n x * n (x+L)).sum

def triplesAt (n : Nat → Int) (i L : Nat) (bins : List Nat) :=
  (bins.map fun x => n x * n (x+i) * n (x+L)).sum

-- At full span only x=0 contributes. bins can be List.range (L+1).
theorem endpoint_identity (n : Nat → Int) (i L : Nat)
    (finite : ∀ x, L < x → n x = 0) (bins : List Nat) :
    triplesAt n i L bins = pairsAt n L bins * n i := by
  induction bins with
  | nil => simp [triplesAt, pairsAt]
  | cons a rest ih =>
    change n a * n (a+i) * n (a+L) + triplesAt n i L rest =
      (n a * n (a+L) + pairsAt n L rest) * n i
    rw [ih]
    by_cases ha : a = 0
    · subst a
      simp only [Nat.zero_add]
      grind
    · rw [finite (a+L) (by omega)]
      grind

-- For two aligned supports, a nonzero span pair and its triple slice
-- determine all bin weights, with no limit on the number of packets.
theorem recover_profile (n m : Nat → Int) (L : Nat) (bins : List Nat)
    (hn : ∀ x, L < x → n x = 0) (hm : ∀ x, L < x → m x = 0)
    (nz : pairsAt n L bins ≠ 0)
    (pair : pairsAt n L bins = pairsAt m L bins)
    (trace : ∀ i, triplesAt n i L bins = triplesAt m i L bins) :
    ∀ i, n i = m i := by
  intro i
  have e := trace i
  rw [endpoint_identity n i L hn, endpoint_identity m i L hm, ← pair] at e
  have z : pairsAt n L bins * (n i - m i) = 0 := by
    rw [Int.mul_sub, e, Int.sub_self]
  have sub := (Int.mul_eq_zero.mp z).resolve_left nz
  omega

end GreatWorkLean.Ladder.FifthRung
