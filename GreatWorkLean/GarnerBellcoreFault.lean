/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-!
# Garner CRT Recombination, RSA Multiplicative Homomorphism, and Bellcore Fault GCD

Formalizes the modular-arithmetic and fault-isolation identities behind CRT-RSA
lowering and Bellcore fault diagnostics:
1. Generic modular power multiplicativity modulo `N`: `((m₁ * m₂) ^ e) % N` factors as
   `((m₁ ^ e % N) * (m₂ ^ e % N)) % N` (`rsa_mul_pow_mod` and `rsa_mul_pow_modEq`); no RSA key
   structure `(e, d)` is modeled.
2. Garner CRT recombination `garnerRecomb p q qInv mp mq := mq + ((qInv * (mp - mq)) % p) * q`
   satisfies `≡ mq [ZMOD q]`, `≡ mp [ZMOD p]` when `q * qInv ≡ 1 [ZMOD p]`, and
   `≡ m [ZMOD (p * q)]` when `IsCoprime p q`, `m ≡ mp [ZMOD p]`, and `m ≡ mq [ZMOD q]`.
3. Bellcore fault-isolation divisor lemma: if `p` is prime, `q ∣ d`, and `¬ (p ∣ d)`, then
   `Nat.gcd d (p * q) = q`, illustrated by synthetic toy-message witnesses on `N = 61 * 53 = 3233`
   (not private-key extraction or an operational attack result).
-/

/-- Generic modular power multiplicativity modulo `N`: `((m₁ * m₂) ^ e) % N` factors as the
modular product of individual `e`-th powers modulo `N` (no RSA key structure modeled). -/
public theorem rsa_mul_pow_mod (m₁ m₂ : ℤ) (e : ℕ) (N : ℤ) :
    ((m₁ * m₂) ^ e) % N = ((m₁ ^ e % N) * (m₂ ^ e % N)) % N := by
  rw [mul_pow, Int.mul_emod]

/-- Modular-congruence form of generic power multiplicativity
`(m₁ * m₂) ^ e ≡ m₁ ^ e * m₂ ^ e [ZMOD N]`. -/
public theorem rsa_mul_pow_modEq {m₁ m₂ N : ℤ} (e : ℕ) :
    ((m₁ * m₂) ^ e) ≡ (m₁ ^ e * m₂ ^ e) [ZMOD N] := by
  rw [mul_pow]

/-- Garner CRT recombination formula modulo `p * q`, given `q * qInv ≡ 1 [ZMOD p]`. -/
public def garnerRecomb (p q qInv mp mq : ℤ) : ℤ :=
  mq + ((qInv * (mp - mq)) % p) * q

/-- Garner recombination recovers `mq` modulo `q`. -/
public theorem garnerRecomb_modEq_q (p q qInv mp mq : ℤ) :
    garnerRecomb p q qInv mp mq ≡ mq [ZMOD q] := by
  unfold garnerRecomb Int.ModEq
  rw [Int.add_emod, mul_comm ((qInv * (mp - mq)) % p) q,
    Int.mul_emod_right, Int.add_zero, Int.emod_emod]

/-- Garner recombination recovers `mp` modulo `p` when `q * qInv ≡ 1 [ZMOD p]`. -/
public theorem garnerRecomb_modEq_p {p q qInv mp mq : ℤ}
    (hinv : q * qInv ≡ 1 [ZMOD p]) :
    garnerRecomb p q qInv mp mq ≡ mp [ZMOD p] := by
  unfold garnerRecomb
  have hmod : ((qInv * (mp - mq)) % p) ≡ qInv * (mp - mq) [ZMOD p] := by
    unfold Int.ModEq
    exact Int.emod_emod _ p
  have h1 : mq + ((qInv * (mp - mq)) % p) * q ≡ mq + (qInv * (mp - mq)) * q [ZMOD p] :=
    (hmod.mul_right q).add_left mq
  have hring : mq + (qInv * (mp - mq)) * q = mq + (q * qInv) * (mp - mq) := by ring
  have h2 : mq + (q * qInv) * (mp - mq) ≡ mq + 1 * (mp - mq) [ZMOD p] :=
    (hinv.mul_right (mp - mq)).add_left mq
  have hring2 : mq + 1 * (mp - mq) = mp := by ring
  rw [hring] at h1
  rw [hring2] at h2
  exact h1.trans h2

/-- CRT correctness of Garner recombination: if `IsCoprime p q`, `m ≡ mp [ZMOD p]`,
`m ≡ mq [ZMOD q]`, and `q * qInv ≡ 1 [ZMOD p]`, then
`garnerRecomb p q qInv mp mq ≡ m [ZMOD (p * q)]`. -/
public theorem garner_crt_equiv {p q qInv m mp mq : ℤ}
    (hcop : IsCoprime p q)
    (hp : m ≡ mp [ZMOD p]) (hq : m ≡ mq [ZMOD q])
    (hinv : q * qInv ≡ 1 [ZMOD p]) :
    garnerRecomb p q qInv mp mq ≡ m [ZMOD (p * q)] := by
  have hp_m : garnerRecomb p q qInv mp mq ≡ m [ZMOD p] :=
    (garnerRecomb_modEq_p hinv).trans hp.symm
  have hq_m : garnerRecomb p q qInv mp mq ≡ m [ZMOD q] :=
    (garnerRecomb_modEq_q p q qInv mp mq).trans hq.symm
  exact Int.modEq_iff_dvd.mpr
    (hcop.mul_dvd (Int.modEq_iff_dvd.mp hp_m) (Int.modEq_iff_dvd.mp hq_m))

/-- Bellcore fault-isolation divisor lemma: if `p` is prime, `q ∣ d`, and `¬ (p ∣ d)`, then
`Nat.gcd d (p * q) = q`. -/
public theorem bellcore_fault_gcd_eq_q {p q d : ℕ}
    (hp : Nat.Prime p) (hq : q ∣ d) (hnp : ¬ (p ∣ d)) :
    Nat.gcd d (p * q) = q := by
  rcases hq with ⟨k, rfl⟩
  have hnk : ¬ p ∣ k := fun ⟨m, hm⟩ => hnp ⟨q * m, by rw [hm]; ring⟩
  have hgcd : Nat.gcd k p = 1 := (hp.coprime_iff_not_dvd.mpr hnk).symm
  rw [Nat.mul_comm q k, Nat.gcd_mul_right, hgcd, Nat.one_mul]

/-- Synthetic toy-message Bellcore witness on `N = 61 * 53 = 3233`, `e = 17`, `m_orig = 42`, and
`m_fault = 2056` (`2056 ≡ 42 [MOD 53]`, `2056 ≡ 43 [MOD 61]`): the faulted modular difference shares
exact GCD `53` with `N` (toy arithmetic demonstration; no key extraction modeled). -/
public theorem bellcore_witness_3233 :
    Nat.gcd ((2056 ^ 17) % 3233 + 3233 - (42 ^ 17) % 3233) 3233 = 53 := by
  have hsq : ∀ x n : ℕ, x ^ 2 % n = (x % n) ^ 2 % n := by
    intro x n
    have h1 : x ^ 2 = x * x := by ring
    have h2 : (x % n) ^ 2 = x % n * (x % n) := by ring
    rw [h1, Nat.mul_mod, ← h2]
  have hpow17 : ∀ a n : ℕ,
      a ^ 17 % n = ((((a ^ 2 % n) ^ 2 % n) ^ 2 % n) ^ 2 % n * (a % n)) % n := by
    intro a n
    have hpow : a ^ 17 = (((a ^ 2) ^ 2) ^ 2) ^ 2 * a := by ring
    rw [hpow, Nat.mul_mod]
    rw [hsq (((a ^ 2) ^ 2) ^ 2) n]
    rw [hsq ((a ^ 2) ^ 2) n]
    rw [hsq (a ^ 2) n]
  rw [hpow17 2056 3233, hpow17 42 3233]
  decide

/-- Direct pre-exponentiation fault-differential witness on `N = 61 * 53 = 3233`:
`2056 ≡ 42 [MOD 53]`, `2056 ≢ 42 [MOD 61]`, and `Nat.gcd (2056 - 42) 3233 = 53`. -/
public theorem bellcore_fault_diff_witness_3233 :
    Nat.gcd (2056 - 42) 3233 = 53 ∧ 42 % 53 = 2056 % 53 ∧ 42 % 61 ≠ 2056 % 61 := by
  decide
