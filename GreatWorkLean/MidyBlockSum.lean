/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib

/-!
# Midy block sums: the exact divisibility criterion and its valuation form

For `b ≥ 2`, `k > 0` and `n ∣ b^(h*k) - 1`, the sum of the base-`b^k` digits of
`(b^(h*k) - 1) / n` is divisible by `b^k - 1` iff `n ∣ ∑ i < h, b^(i*k)`.
`h * k` need not be the exact period.

This formalizes known results: Lewittes, *Integers* 7 (2007) A02 (coprime case) and
García-Pulgarín & Giraldo, *Integers* 9 (2009) (valuation characterization). No novelty is
claimed. `valuation_iff` states the `p = 2`, even `h` case with the lifting-the-exponent
correction term; `naive_valuation_fails` shows the term cannot be dropped as stated here.
-/

open Finset

namespace MidyBlock

/-- The block sum is divisible by `b^k - 1` iff `n` divides the geometric sum. -/
public theorem block_sum_iff {b n h k : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hn : 0 < n)
    (hdvd : n ∣ b ^ (h * k) - 1) :
    b ^ k - 1 ∣ (Nat.digits (b ^ k) ((b ^ (h * k) - 1) / n)).sum ↔
      n ∣ ∑ i ∈ range h, b ^ (i * k) := by
  have hB : 2 ≤ b ^ k := le_trans hb (Nat.le_self_pow hk.ne' b)
  set N := (b ^ (h * k) - 1) / n with hN
  set R := ∑ i ∈ range h, b ^ (i * k) with hR
  have hgeo : (b ^ k - 1) * R = b ^ (h * k) - 1 := by
    have := Nat.geomSum_eq hB h
    have hR' : R = ∑ i ∈ range h, (b ^ k) ^ i := by
      simp only [hR, ← pow_mul, mul_comm k]
    rw [hR', this, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one _ _),
      ← pow_mul, mul_comm k]
  have hNn : N * n = (b ^ k - 1) * R := by rw [hgeo, hN, Nat.div_mul_cancel hdvd]
  have hS : b ^ k - 1 ∣ (Nat.digits (b ^ k) N).sum ↔ b ^ k - 1 ∣ N := by
    by_cases h1 : b ^ k - 1 = 1
    · simp [h1]
    · have hmod : b ^ k % (b ^ k - 1) = 1 := by
        rw [Nat.mod_eq_sub_mod (by omega), show b ^ k - (b ^ k - 1) = 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      exact ((Nat.modEq_digits_sum _ _ hmod N).dvd_iff dvd_rfl).symm
  rw [hS, ← Nat.mul_dvd_mul_iff_right hn, hNn, Nat.mul_dvd_mul_iff_left (by omega)]

/-- Lewittes: coprimality of `n` and `b^k - 1` is sufficient. -/
public theorem block_sum_of_coprime {b n h k : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hn : 0 < n)
    (hdvd : n ∣ b ^ (h * k) - 1) (hc : Nat.Coprime n (b ^ k - 1)) :
    b ^ k - 1 ∣ (Nat.digits (b ^ k) ((b ^ (h * k) - 1) / n)).sum := by
  rw [block_sum_iff hb hk hn hdvd]
  have hB : 2 ≤ b ^ k := le_trans hb (Nat.le_self_pow hk.ne' b)
  have hR : ∑ i ∈ range h, b ^ (i * k) = ∑ i ∈ range h, (b ^ k) ^ i := by
    simp only [← pow_mul, mul_comm k]
  have hgeo : (b ^ k - 1) * ∑ i ∈ range h, b ^ (i * k) = b ^ (h * k) - 1 := by
    rw [hR, Nat.geomSum_eq hB h, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one _ _),
      ← pow_mul, mul_comm k]
  exact hc.dvd_of_dvd_mul_left (hgeo ▸ hdvd)

/-- Valuation form, with the lifting-the-exponent term at `p = 2` for even `h`. -/
public theorem valuation_iff {b n h k : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hh : 0 < h) (hn : 0 < n)
    (hdvd : n ∣ b ^ (h * k) - 1) :
    (n ∣ ∑ i ∈ range h, b ^ (i * k)) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → p ∣ b ^ k - 1 →
        multiplicity p n ≤ if p = 2 ∧ Even h then
          multiplicity 2 (b ^ k + 1) + multiplicity 2 h - 1 else multiplicity p h := by
  have hB : 2 ≤ b ^ k := le_trans hb (Nat.le_self_pow hk.ne' b)
  set R := ∑ i ∈ range h, b ^ (i * k) with hR
  have hR' : R = ∑ i ∈ range h, (b ^ k) ^ i := by
    simp only [hR, ← pow_mul, mul_comm k]
  have hgeo : (b ^ k - 1) * R = (b ^ k) ^ h - 1 := by
    rw [hR', Nat.geomSum_eq hB h, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one _ _)]
  have hpow : b ^ (h * k) = (b ^ k) ^ h := by rw [← pow_mul, mul_comm k]
  rw [hpow, ← hgeo] at hdvd
  have hR0 : R ≠ 0 := by
    rw [hR']
    have : (b ^ k) ^ 0 ≤ ∑ i ∈ range h, (b ^ k) ^ i :=
      single_le_sum (fun i _ => Nat.zero_le _) (mem_range.2 hh)
    simp only [pow_zero] at this; omega
  have hx0 : b ^ k - 1 ≠ 0 := by omega
  have key : ∀ p : ℕ, p.Prime → p ∣ b ^ k - 1 →
      multiplicity p R = if p = 2 ∧ Even h then
          multiplicity 2 (b ^ k + 1) + multiplicity 2 h - 1 else multiplicity p h := by
    intro p hp hpx
    have := Fact.mk hp
    have hmul := Nat.multiplicity_mul (p := p) hx0 hR0
    rw [hgeo] at hmul
    have hndvd : ¬ p ∣ b ^ k := by
      intro hc
      have : p ∣ b ^ k - (b ^ k - 1) := Nat.dvd_sub hc hpx
      rw [show b ^ k - (b ^ k - 1) = 1 by omega] at this
      exact hp.not_dvd_one this
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rcases Nat.even_or_odd h with he | ho
      · have := Nat.multiplicity_pow_two_sub_pow (x := b ^ k) (y := 1)
          (by omega) hpx hndvd hh.ne' he
        rw [one_pow] at this
        rw [ite_eq_left ⟨rfl, he⟩]; omega
      · rw [ite_eq_right (fun c => Nat.not_even_iff_odd.2 ho c.2)]
        have hbo : b ^ k % 2 = 1 := by omega
        have hRo : R % 2 = 1 := by
          rw [hR', sum_nat_mod]
          simp only [Nat.pow_mod, hbo, one_pow, Nat.one_mod, sum_const, card_range,
            smul_eq_mul, mul_one]
          exact Nat.odd_iff.1 ho
        rw [multiplicity_eq_zero_of_not_dvd (by omega),
          multiplicity_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 ho))]
    · have hne : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
      rw [ite_eq_right (fun c => hne c.1)]
      have := Nat.multiplicity_pow_sub_pow (x := b ^ k) (y := 1) hodd (by omega) hpx hndvd hh.ne'
      rw [one_pow] at this
      omega
  constructor
  · intro hnR p hp _ hpx
    have := Fact.mk hp
    rw [← key p hp hpx]
    exact (multiplicity_dvd_iff_le hR0).1 ((pow_multiplicity_dvd _ _).trans hnR)
  · intro H
    rw [← Nat.factorization_le_iff_dvd hn.ne' hR0]
    intro p
    by_cases hp : p.Prime
    · have := Fact.mk hp
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      by_cases hpn : p ∣ n
      · by_cases hpx : p ∣ b ^ k - 1
        · rw [key p hp hpx]; exact H p hp hpn hpx
        · apply (multiplicity_dvd_iff_le hR0).1
          have hc : Nat.Coprime (p ^ multiplicity p n) (b ^ k - 1) :=
            Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd).2 hpx)
          exact hc.dvd_of_dvd_mul_left ((pow_multiplicity_dvd _ _).trans hdvd)
      · rw [multiplicity_eq_zero_of_not_dvd hpn]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- `1/21` in two blocks: `047 + 619 = 666`. -/
public theorem halves_21_sum :
    (Nat.digits (10 ^ 3) ((10 ^ (2 * 3) - 1) / 21)).sum = 666 := by norm_num

/-- `1/21` in two blocks fails. -/
public theorem halves_21_fails :
    ¬ 10 ^ 3 - 1 ∣ (Nat.digits (10 ^ 3) ((10 ^ (2 * 3) - 1) / 21)).sum := by
  rw [halves_21_sum]; norm_num

/-- `1/21` in three blocks: `04 + 76 + 19 = 99`. -/
public theorem thirds_21_sum :
    (Nat.digits (10 ^ 2) ((10 ^ (3 * 2) - 1) / 21)).sum = 99 := by norm_num

/-- `1/21` in three blocks passes, although `gcd 21 99 = 3`. -/
public theorem thirds_21_passes :
    10 ^ 2 - 1 ∣ (Nat.digits (10 ^ 2) ((10 ^ (3 * 2) - 1) / 21)).sum ∧
      Nat.gcd 21 (10 ^ 2 - 1) = 3 := by
  rw [thirds_21_sum]; norm_num

/-- `1/4` in base 3 is `0.(02)`, and the block sum is `2 = 3^1 - 1`. -/
public theorem base3_4_sum :
    (Nat.digits (3 ^ 1) ((3 ^ (2 * 1) - 1) / 4)).sum = 2 := by norm_num

/-- `b = 3`, `n = 4`, `h = 2`: Midy holds although `ν₂ 4 > ν₂ 2`. -/
public theorem naive_valuation_fails :
    4 ∣ ∑ i ∈ range 2, 3 ^ (i * 1) ∧ ¬ multiplicity 2 4 ≤ multiplicity 2 2 := by
  have h4 : multiplicity 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact multiplicity_pow_self_of_prime Nat.prime_two.prime 2
  have h2 : multiplicity 2 2 = 1 := by
    simp
  rw [h4, h2]; decide

/-- `1/7` in six blocks: digit sum `27`. -/
public theorem sixths_7_sum :
    (Nat.digits (10 ^ 1) ((10 ^ (6 * 1) - 1) / 7)).sum = 27 := by norm_num

/-- `1/73` in four blocks: `01 + 36 + 98 + 63 = 198 = 2 * 99`. -/
public theorem quarters_73_sum :
    (Nat.digits (10 ^ 2) ((10 ^ (4 * 2) - 1) / 73)).sum = 2 * (10 ^ 2 - 1) := by norm_num

end MidyBlock
