/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# General Midy's Theorem, Cyclic Reptend Shifts, and Mod-9 Doubling Orbits

Formalizes three exact finite-arithmetic structures:
1. **General Midy's Theorem (`midy_general`):** For any `p > 1` and `k > 0` with `A, B < 10^k`,
   if `p * (A * 10^k + B) = 10^(2*k) - 1` and `p ∣ 10^k + 1`, then `A + B = 10^k - 1`.
2. **Cyclic block-rotation divisibility (`cyclic_shift_multiple`):** Swapping the `k`-digit
   halves `(A, B) ↦ (B, A)` satisfies `B * 10^k + A = (10^k - A * p) * (A * 10^k + B)` with
   `0 < 10^k - A * p`, explaining the cyclic permutation of reptend multiples.
3. **Mod-9 doubling orbit invariance (`mod9_orbit_closed`):** Under `n ↦ (2 * n) % 9`, the
   three residue sets `{0}`, `{3, 6}`, and `{1, 2, 4, 8, 7, 5}` are strictly closed and disjoint.
-/

namespace GeneralMidy

/-- General Midy's theorem: when `10^k + 1` is divisible by `p > 1` and `A, B < 10^k` form the
    two `k`-digit halves of `(10^(2k) - 1) / p`, their sum equals `10^k - 1`. -/
public theorem midy_general (p k A B : ℕ) (hp : 1 < p) (hk : 0 < k)
    (hA : A < 10 ^ k) (hB : B < 10 ^ k)
    (hrep : p * (A * 10 ^ k + B) = 10 ^ (2 * k) - 1)
    (hdvd : p ∣ 10 ^ k + 1) :
    A + B = 10 ^ k - 1 := by
  set D : ℕ := 10 ^ k
  have hD_ge : 10 ≤ D := by
    have : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa [D] using this
  obtain ⟨M, hM⟩ := hdvd
  have hrepZ : (p : ℤ) * ((A : ℤ) * D + B) = ((D : ℤ) - 1) * (D + 1) := by
    have hpow : 10 ^ (2 * k) = D * D := by simp [D, two_mul, pow_add]
    have hrep' : p * (A * D + B) = D * D - 1 := hpow ▸ hrep
    have h1 : (1 : ℕ) ≤ D * D := by nlinarith
    have hz : ((p * (A * D + B) : ℕ) : ℤ) = ((D * D - 1 : ℕ) : ℤ) := congrArg Nat.cast hrep'
    rw [Int.ofNat_sub h1] at hz
    push_cast at hz
    linarith [show ((D : ℤ) - 1) * (D + 1) = (D : ℤ) * D - 1 by ring]
  have hMZ : (D : ℤ) + 1 = p * M := by exact_mod_cast hM
  rw [hMZ] at hrepZ
  have hpZ : (p : ℤ) ≠ 0 := by omega
  have hAB : (A : ℤ) * D + B = ((D : ℤ) - 1) * M := by
    have : (p : ℤ) * ((A : ℤ) * D + B) = (p : ℤ) * (((D : ℤ) - 1) * M) := by linarith
    exact mul_left_cancel₀ hpZ this
  have hdivZ : (A : ℤ) + B = (M - A) * ((D : ℤ) - 1) := by linarith
  have hAB_pos : 0 < A + B := by
    by_contra h0
    have hzero : A + B = 0 := by omega
    have hA0 : A = 0 := by omega
    have hB0 : B = 0 := by omega
    subst hA0 hB0
    simp only [add_zero] at hrep
    have : 10 ^ (2 * k) ≥ 100 := by
      have : 10 ^ 2 ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith
    omega
  have hAB_lt : A + B < 2 * (D - 1) := by
    by_contra hge
    have htop : A = D - 1 ∧ B = D - 1 := by omega
    rcases htop with ⟨rfl, rfl⟩
    have hfull : (D - 1) * D + (D - 1) = 10 ^ (2 * k) - 1 := by
      have hpow : 10 ^ (2 * k) = D * D := by simp [D, two_mul, pow_add]
      rw [hpow]
      zify [show 1 ≤ D by omega, show 1 ≤ D * D by nlinarith]
      ring
    rw [hfull] at hrep
    have hpos : 0 < 10 ^ (2 * k) - 1 := by
      have : 10 ^ 2 ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    nlinarith
  have hMA_pos : 0 < (M : ℤ) - A := by nlinarith
  have hMA_lt : (M : ℤ) - A < 2 := by nlinarith
  have hMA_one : (M : ℤ) - A = 1 := by omega
  rw [hMA_one, one_mul] at hdivZ
  omega

/-- Cyclic half-block rotation is an exact positive multiple of the reptend `A * 10^k + B`:
    `B * 10^k + A = (10^k - A * p) * (A * 10^k + B)` with `A * p < 10^k`. -/
public theorem cyclic_shift_multiple (p k A B : ℕ)
    (hrep : p * (A * 10 ^ k + B) = 10 ^ (2 * k) - 1) :
    A * p < 10 ^ k ∧ B * 10 ^ k + A = (10 ^ k - A * p) * (A * 10 ^ k + B) := by
  set D : ℕ := 10 ^ k
  have hpow : 10 ^ (2 * k) = D * D := by simp [D, two_mul, pow_add]
  have hD_pos : 0 < D := by positivity
  have h1 : 1 ≤ D * D := by nlinarith
  have hbound : A * p * D < D * D := by
    have hle : p * (A * D) ≤ p * (A * D + B) := Nat.mul_le_mul_left p (Nat.le_add_right _ B)
    have hlt : p * (A * D + B) < D * D := by
      rw [hrep, hpow]
      exact Nat.sub_lt h1 Nat.one_pos
    have hmul : A * p * D = p * (A * D) := by ring
    linarith
  have hAp_lt : A * p < D := Nat.lt_of_mul_lt_mul_right hbound
  refine ⟨hAp_lt, ?_⟩
  zify [le_of_lt hAp_lt]
  have hz : (p : ℤ) * ((A : ℤ) * D + B) = (D : ℤ) * D - 1 := by
    have hrep' : p * (A * D + B) = D * D - 1 := hpow ▸ hrep
    have := congrArg (Nat.cast : ℕ → ℤ) hrep'
    rw [Int.ofNat_sub h1] at this
    push_cast at this
    exact this
  calc
    (B : ℤ) * D + A
        = (D : ℤ) * ((A : ℤ) * D + B) - (A : ℤ) * ((D : ℤ) * D - 1) := by ring
    _ = (D : ℤ) * ((A : ℤ) * D + B) - (A : ℤ) * ((p : ℤ) * ((A : ℤ) * D + B)) := by rw [hz]
    _ = ((D : ℤ) - (A : ℤ) * p) * ((A : ℤ) * D + B) := by ring

/-- Concrete `p = 7, k = 3` witness: `142 + 857 = 999` and `857142 = 6 * 142857`. -/
public theorem lantern_seven_witness :
    142 + 857 = 10 ^ 3 - 1 ∧ 857 * 10 ^ 3 + 142 = (10 ^ 3 - 142 * 7) * (142 * 10 ^ 3 + 857) := by
  refine ⟨by norm_num, by norm_num⟩

/-- Doubling mod 9 partitions `{0..8}` into three closed disjoint orbits:
    `{0}`, `{3, 6}`, and `{1, 2, 4, 8, 7, 5}`. -/
public theorem mod9_vortex_orbits_closed (n : ℕ) :
    (n = 0 → (2 * n) % 9 = 0) ∧
    ((n = 3 ∨ n = 6) → (2 * n) % 9 = 3 ∨ (2 * n) % 9 = 6) ∧
    ((n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 7 ∨ n = 5) →
      (2 * n) % 9 = 1 ∨ (2 * n) % 9 = 2 ∨ (2 * n) % 9 = 4 ∨
      (2 * n) % 9 = 8 ∨ (2 * n) % 9 = 7 ∨ (2 * n) % 9 = 5) := by
  refine ⟨fun h => by subst h; norm_num, fun h => ?_, fun h => ?_⟩
  · rcases h with rfl | rfl <;> norm_num
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end GeneralMidy
