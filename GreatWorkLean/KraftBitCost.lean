/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Prefix-Free Kraft Inequality and Binary Codebook Budget Bounds

Extends `GreatWorkLean.SimplexRoutingQuantization` with exact variable-length prefix-free coding
bounds over binary codewords `List Bool`:
1. `PrefixFree C` holds when no distinct pair `u, v ∈ C` satisfies `u <+: v`.
2. **Kraft Inequality (`kraft_sum_le_one`):** Every finite prefix-free set `C : Finset (List Bool)`
   satisfies `∑ w ∈ C, (1 / 2 : ℝ) ^ w.length ≤ 1`, proved by structural induction on an upper
   bound `L` of codeword lengths via first-bit branch splitting (`branchTails`).
3. **Converse obstruction (`no_prefixFree_of_sum_gt_one`):** Any finite set of binary words whose
   dyadic weight sum exceeds `1` cannot be prefix-free.
4. **Uniform length specialization (`uniform_prefixFree_card_le`):** Any prefix-free codebook of
   fixed length `b` contains at most `2 ^ b` codewords.
-/

namespace KraftCode

/-- A finite binary codebook is prefix-free if no codeword is a prefix of another distinct word. -/
@[expose] public def PrefixFree (C : Finset (List Bool)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v

/-- Dyadic Kraft weight `(1 / 2) ^ w.length`. -/
@[expose] public noncomputable def kraftSum (C : Finset (List Bool)) : ℝ :=
  ∑ w ∈ C, (1 / 2 : ℝ) ^ w.length

/-- Empty codebook has zero Kraft weight. -/
public theorem kraft_empty : kraftSum ∅ = 0 := by
  simp [kraftSum]

/-- Codebook `{[]}` has exact Kraft weight `1`. -/
public theorem kraft_singleton_nil : kraftSum {([] : List Bool)} = 1 := by
  simp [kraftSum]

private def branchWords (b : Bool) (C : Finset (List Bool)) : Finset (List Bool) :=
  C.filter (fun w => w.head? = some b)

private def branchTails (b : Bool) (C : Finset (List Bool)) : Finset (List Bool) :=
  (branchWords b C).image List.tail

private theorem branchTails_prefixFree (b : Bool) {C : Finset (List Bool)} (hpf : PrefixFree C) :
    PrefixFree (branchTails b C) := by
  intro u hu v hv huv
  simp only [branchTails, branchWords, Finset.mem_image, Finset.mem_filter] at hu hv
  rcases hu with ⟨u0, ⟨hu0C, hu0h⟩, rfl⟩
  rcases hv with ⟨v0, ⟨hv0C, hv0h⟩, rfl⟩
  cases u0 with
  | nil => simp at hu0h
  | cons bu ut =>
    cases v0 with
    | nil => simp at hv0h
    | cons bv vt =>
      simp only [List.head?_cons, Option.some.injEq] at hu0h hv0h
      have hpref : (bu :: ut) <+: (bv :: vt) :=
        List.cons_prefix_cons.mpr ⟨hu0h.trans hv0h.symm, huv⟩
      exact congrArg List.tail (hpf (bu :: ut) hu0C (bv :: vt) hv0C hpref)

private theorem branchTails_len_le (b : Bool) {L : ℕ} {C : Finset (List Bool)}
    (hlen : ∀ w ∈ C, w.length ≤ L + 1) :
    ∀ w ∈ branchTails b C, w.length ≤ L := by
  intro w hw
  simp only [branchTails, branchWords, Finset.mem_image, Finset.mem_filter] at hw
  rcases hw with ⟨w0, ⟨hw0C, hw0h⟩, rfl⟩
  cases w0 with
  | nil => simp at hw0h
  | cons _ wt => simpa using hlen _ hw0C

private theorem branchWords_kraftSum (b : Bool) (C : Finset (List Bool)) :
    kraftSum (branchWords b C) = (1 / 2 : ℝ) * kraftSum (branchTails b C) := by
  unfold kraftSum branchTails branchWords
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w hw
    simp only [Finset.mem_filter] at hw
    cases w with
    | nil => simp at hw
    | cons _ _ =>
      simp only [List.tail_cons, List.length_cons, pow_succ']
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_filter] at hu hv
    cases u with
    | nil => simp at hu
    | cons bu ut =>
      cases v with
      | nil => simp at hv
      | cons bv vt =>
        simp only [List.head?_cons, Option.some.injEq] at hu hv
        simp only [List.tail_cons] at huv
        exact List.cons.injEq bu ut bv vt |>.mpr ⟨hu.2.trans hv.2.symm, huv⟩

private theorem kraft_bounded_aux :
    ∀ L : ℕ, ∀ C : Finset (List Bool),
      PrefixFree C → (∀ w ∈ C, w.length ≤ L) → kraftSum C ≤ 1
  | 0, C, _hpf, hlen => by
    by_cases hne : C = ∅
    · subst hne; simp [kraftSum]
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hlen w hw))
      subst hnil
      have hEq : C = {([] : List Bool)} := by
        ext u
        simp only [Finset.mem_singleton]
        exact ⟨fun hu => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hlen u hu)),
          fun h => h ▸ hw⟩
      subst hEq
      norm_num [kraftSum]
  | L + 1, C, hpf, hlen => by
    by_cases hnil : ([] : List Bool) ∈ C
    · have hC : C = {([] : List Bool)} := by
        ext w
        simp only [Finset.mem_singleton]
        exact ⟨fun hw => (hpf [] hnil w hw List.nil_prefix).symm, fun h => h ▸ hnil⟩
      subst hC
      norm_num [kraftSum]
    · have ih0 := kraft_bounded_aux L (branchTails false C)
        (branchTails_prefixFree false hpf) (branchTails_len_le false hlen)
      have ih1 := kraft_bounded_aux L (branchTails true C)
        (branchTails_prefixFree true hpf) (branchTails_len_le true hlen)
      have hC_split : C = branchWords false C ∪ branchWords true C := by
        ext w
        simp only [Finset.mem_union, branchWords, Finset.mem_filter]
        constructor
        · intro hw
          cases w with
          | nil => exact absurd hw hnil
          | cons b _ => cases b <;> simp [hw]
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hdisj : Disjoint (branchWords false C) (branchWords true C) := by
        rw [Finset.disjoint_left]
        intro w h0 h1
        simp only [branchWords, Finset.mem_filter] at h0 h1
        rw [h0.2] at h1
        cases h1.2
      have hsumSplit : kraftSum C =
          kraftSum (branchWords false C) + kraftSum (branchWords true C) := by
        conv_lhs => rw [hC_split]
        exact Finset.sum_union hdisj
      rw [hsumSplit, branchWords_kraftSum false C, branchWords_kraftSum true C]
      linarith

/-- Kraft's Inequality: every finite prefix-free binary codebook satisfies `kraftSum C ≤ 1`. -/
public theorem kraft_sum_le_one {C : Finset (List Bool)} (hpf : PrefixFree C) :
    kraftSum C ≤ 1 :=
  kraft_bounded_aux (C.sup List.length) C hpf (fun _ hw => Finset.le_sup hw)

/-- Converse obstruction: any binary codebook with `1 < kraftSum C` violates `PrefixFree`. -/
public theorem no_prefixFree_of_sum_gt_one {C : Finset (List Bool)} (hgt : 1 < kraftSum C) :
    ¬ PrefixFree C :=
  fun hpf => absurd (kraft_sum_le_one hpf) (not_le_of_gt hgt)

/-- Fixed-length specialization: a prefix-free codebook whose words all have length `b` has
cardinality at most `2 ^ b`. -/
public theorem uniform_prefixFree_card_le {C : Finset (List Bool)} (b : ℕ)
    (hpf : PrefixFree C) (hlen : ∀ w ∈ C, w.length = b) :
    C.card ≤ 2 ^ b := by
  have hkraft := kraft_sum_le_one hpf
  have hsum : kraftSum C = (C.card : ℝ) * (1 / 2 : ℝ) ^ b := by
    unfold kraftSum
    have hconst : ∀ w ∈ C, (1 / 2 : ℝ) ^ w.length = (1 / 2 : ℝ) ^ b := fun w hw => by
      rw [hlen w hw]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hkraft
  have hpow : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hdiv : (1 / 2 : ℝ) ^ b = ((2 : ℝ) ^ b)⁻¹ := by
    rw [one_div, inv_pow]
  rw [hdiv] at hkraft
  have hcardR : (C.card : ℝ) ≤ (2 : ℝ) ^ b := by
    have hmul := mul_le_mul_of_nonneg_right hkraft (le_of_lt hpow)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow), mul_one, one_mul] at hmul
    exact hmul
  exact_mod_cast hcardR

end KraftCode
