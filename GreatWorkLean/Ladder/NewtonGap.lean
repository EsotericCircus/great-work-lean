/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
import GreatWorkLean.Ladder.NineteenthRung
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Where two root records first differ

For two monic split polynomials of equal degree `n` whose difference has degree
`d`, the power sums of the roots agree below order `n - d` and differ at order
`n - d` by `-(n - d)` times the leading coefficient of the difference.
The rung 19 specialization is over the complex roots, with multiplicity. It does
not say that the roots are real.
-/
namespace GreatWorkLean.Ladder.NewtonGap
open Polynomial Finset

variable {K : Type} [Field K]

/-- Newton's identity, read as a first-difference statement. -/
theorem psum_first_difference {σ : Type} [Fintype σ] (a b : σ → K) (m : ℕ)
    (hm : 0 < m)
    (low : ∀ k, k < m → (univ.val.map a).esymm k = (univ.val.map b).esymm k) :
    (∀ k, 0 < k → k < m → ∑ i, a i ^ k = ∑ i, b i ^ k) ∧
    ∑ i, a i ^ m - ∑ i, b i ^ m =
      (-1) ^ (m + 1) * m * ((univ.val.map a).esymm m - (univ.val.map b).esymm m) := by
  classical
  have newton (f : σ → K) (k : ℕ) (hk : 0 < k) :
      ∑ i, f i ^ k = (-1) ^ (k + 1) * k * (univ.val.map f).esymm k -
        ∑ p ∈ antidiagonal k with p.1 ∈ Set.Ioo 0 k,
          (-1) ^ p.1 * (univ.val.map f).esymm p.1 * ∑ i, f i ^ p.2 := by
    have h := congrArg (MvPolynomial.aeval f) (MvPolynomial.psum_eq_mul_esymm_sub_sum σ K k hk)
    have e (j : ℕ) : MvPolynomial.eval f (MvPolynomial.esymm σ K j) = (univ.val.map f).esymm j :=
      MvPolynomial.aeval_esymm_eq_multiset_esymm σ K j f
    simpa [MvPolynomial.psum, e] using h
  have below : ∀ k, 0 < k → k < m → ∑ i, a i ^ k = ∑ i, b i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hkm
      rw [newton a k hk, newton b k hk, low k hkm]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      simp only [mem_filter, mem_antidiagonal, Set.mem_Ioo] at hp
      rw [low p.1 (by omega), ih p.2 (by omega) (by omega) (by omega)]
  refine ⟨below, ?_⟩
  have rest : (∑ p ∈ antidiagonal m with p.1 ∈ Set.Ioo 0 m,
        (-1) ^ p.1 * (univ.val.map a).esymm p.1 * ∑ i, a i ^ p.2) =
      ∑ p ∈ antidiagonal m with p.1 ∈ Set.Ioo 0 m,
        (-1) ^ p.1 * (univ.val.map b).esymm p.1 * ∑ i, b i ^ p.2 := by
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter, mem_antidiagonal, Set.mem_Ioo] at hp
    rw [low p.1 (by omega), below p.2 (by omega) (by omega)]
  rw [newton a m hm, newton b m hm, rest]
  ring

omit [Field K] in
/-- A multiset listed as a function on `Fin`. -/
private theorem as_fin (s : Multiset K) (n : ℕ) (h : s.card = n) :
    ∃ f : Fin n → K, univ.val.map f = s := by
  subst h
  induction s using Quotient.inductionOn with
  | h l =>
    refine ⟨fun i => l[i.val]'(by simpa using i.isLt), ?_⟩
    rw [Fin.univ_val_map]
    exact congrArg _ List.ofFn_getElem

/-- Monic case, stated on the root multisets. -/
theorem gap_of_roots (s t : Multiset K) (n : ℕ) (hs : s.card = n) (ht : t.card = n)
    (ne : (s.map fun r => X - C r).prod ≠ (t.map fun r => X - C r).prod) :
    let D := (s.map fun r => X - C r).prod - (t.map fun r => X - C r).prod
    let m := n - D.natDegree
    0 < m ∧ (∀ k, 0 < k → k < m → (s.map (· ^ k)).sum = (t.map (· ^ k)).sum) ∧
      (s.map (· ^ m)).sum - (t.map (· ^ m)).sum = -(m : K) * D.leadingCoeff := by
  intro D m
  have D0 : D ≠ 0 := sub_ne_zero.mpr ne
  have top : ∀ j, n ≤ j → D.coeff j = 0 := by
    intro j hj
    have mon (u : Multiset K) : (u.map fun r => X - C r).prod.Monic :=
      monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
    have deg (u : Multiset K) (hu : u.card = n) : (u.map fun r => X - C r).prod.natDegree = n := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, hu]
    rcases eq_or_lt_of_le hj with rfl | lt
    · have a := (mon s).coeff_natDegree
      have b := (mon t).coeff_natDegree
      rw [deg s hs] at a
      rw [deg t ht] at b
      simp [D, a, b]
    · simp [D, coeff_eq_zero_of_natDegree_lt ((deg s hs).trans_lt lt),
        coeff_eq_zero_of_natDegree_lt ((deg t ht).trans_lt lt)]
  have lt : D.natDegree < n := by
    by_contra h
    exact leadingCoeff_ne_zero.mpr D0 (top _ (by omega))
  have mpos : 0 < m := by omega
  have coeffs : ∀ k, k ≤ n → D.coeff (n - k) = (-1) ^ k * (s.esymm k - t.esymm k) := by
    intro k hk
    have a := Multiset.prod_X_sub_C_coeff s (k := n - k) (by omega)
    have b := Multiset.prod_X_sub_C_coeff t (k := n - k) (by omega)
    rw [hs, Nat.sub_sub_self hk] at a
    rw [ht, Nat.sub_sub_self hk] at b
    simp only [D, coeff_sub, a, b]
    ring
  have low : ∀ k, k < m → s.esymm k = t.esymm k := by
    intro k hk
    have z : D.coeff (n - k) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeffs k (by omega)] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (by norm_num)))
  have lead : D.leadingCoeff = (-1) ^ m * (s.esymm m - t.esymm m) := by
    rw [← coeffs m (by omega), leadingCoeff]
    congr 1
    omega
  obtain ⟨a, ha⟩ := as_fin s n hs
  obtain ⟨b, hb⟩ := as_fin t n ht
  have sums (f : Fin n → K) (k : ℕ) : ((univ.val.map f).map (· ^ k)).sum = ∑ i, f i ^ k := by
    rw [Multiset.map_map]; rfl
  have key := psum_first_difference a b m mpos (by rw [ha, hb]; exact low)
  rw [ha, hb] at key
  refine ⟨mpos, ?_, ?_⟩
  · intro k hk hkm
    rw [← ha, ← hb, sums, sums]
    exact key.1 k hk hkm
  · rw [← ha, ← hb, sums, sums, key.2, lead]
    ring

/-- Polynomials with a common leading coefficient, which need not be one. -/
theorem gap_of_polynomials [CharZero K] (P Q : K[X]) (n : ℕ)
    (hp : P.natDegree = n) (hq : Q.natDegree = n) (lc : P.leadingCoeff = Q.leadingCoeff)
    (sp : P.roots.card = n) (sq : Q.roots.card = n) (ne : P ≠ Q) :
    let m := n - (P - Q).natDegree
    0 < m ∧ (∀ k, 0 < k → k < m → (P.roots.map (· ^ k)).sum = (Q.roots.map (· ^ k)).sum) ∧
      (P.roots.map (· ^ m)).sum - (Q.roots.map (· ^ m)).sum =
        -(m : K) * ((P - Q).leadingCoeff / P.leadingCoeff) := by
  intro m
  have P0 : P ≠ 0 := by
    rintro rfl
    exact ne (leadingCoeff_eq_zero.mp (lc.symm.trans leadingCoeff_zero)).symm
  have c0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr P0
  have eP : C P.leadingCoeff * (P.roots.map fun r => X - C r).prod = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (sp.trans hp.symm)
  have eQ : C P.leadingCoeff * (Q.roots.map fun r => X - C r).prod = Q := by
    rw [lc]; exact C_leadingCoeff_mul_prod_multiset_X_sub_C (sq.trans hq.symm)
  have diff : P - Q = C P.leadingCoeff *
      ((P.roots.map fun r => X - C r).prod - (Q.roots.map fun r => X - C r).prod) := by
    rw [mul_sub, eP, eQ]
  have ne' : (P.roots.map fun r => X - C r).prod ≠ (Q.roots.map fun r => X - C r).prod := by
    intro h
    exact ne (sub_eq_zero.mp (by rw [diff, h, sub_self, mul_zero]))
  have h := gap_of_roots P.roots Q.roots n sp sq ne'
  have deg : (P - Q).natDegree =
      ((P.roots.map fun r => X - C r).prod - (Q.roots.map fun r => X - C r).prod).natDegree := by
    rw [diff, natDegree_C_mul c0]
  have lead : (P - Q).leadingCoeff / P.leadingCoeff =
      ((P.roots.map fun r => X - C r).prod - (Q.roots.map fun r => X - C r).prod).leadingCoeff := by
    conv_lhs => arg 1; rw [diff]
    rw [leadingCoeff_mul, leadingCoeff_C, mul_div_cancel_left₀ _ c0]
  simp only [m, deg, lead]
  exact h

/-- Converse: the first unequal power sum fixes the degree of the difference. -/
theorem degree_of_first_difference [CharZero K] (s t : Multiset K) (n m : ℕ)
    (hs : s.card = n) (ht : t.card = n) (hm : 0 < m)
    (low : ∀ k, 0 < k → k < m → (s.map (· ^ k)).sum = (t.map (· ^ k)).sum)
    (hit : (s.map (· ^ m)).sum ≠ (t.map (· ^ m)).sum) :
    let D := (s.map fun r => X - C r).prod - (t.map fun r => X - C r).prod
    n - D.natDegree = m ∧ D.leadingCoeff = -((s.map (· ^ m)).sum - (t.map (· ^ m)).sum) / m := by
  intro D
  have ne : (s.map fun r => X - C r).prod ≠ (t.map fun r => X - C r).prod := by
    intro h
    have := congrArg roots h
    rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
    exact hit (by rw [this])
  obtain ⟨pos, eq, gap⟩ := gap_of_roots s t n hs ht ne
  have D0 : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr ne)
  have idx : n - D.natDegree = m := by
    rcases lt_trichotomy (n - D.natDegree) m with h | h | h
    · have z := low _ pos h
      rw [z, sub_self] at gap
      exact absurd gap.symm (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne')) D0)
    · exact h
    · exact absurd (eq m hm h) hit
  refine ⟨idx, ?_⟩
  change _ = -(((n - D.natDegree : ℕ) : K)) * D.leadingCoeff at gap
  rw [idx] at gap
  rw [gap, eq_div_iff (Nat.cast_ne_zero.mpr hm.ne')]
  ring

/-! ## Rung 19 -/

/-- The roots of `NineteenthRung.P`, read off the age list. -/
def rootsA : Multiset ℂ := Multiset.ofList (NineteenthRung.A.map fun (a : ℕ) => 2 * (a : ℂ) - 823)
def rootsB : Multiset ℂ := Multiset.ofList (NineteenthRung.A.map fun (a : ℕ) => 823 - 2 * (a : ℂ))

noncomputable def P : ℂ[X] := NineteenthRung.P X
noncomputable def Q : ℂ[X] := NineteenthRung.Q X
noncomputable def H : ℂ[X] := 450 * NineteenthRung.C X

set_option maxRecDepth 16384 in
private theorem cardA : rootsA.card = 150 := by simp [rootsA, NineteenthRung.A]

private theorem cardB : rootsB.card = 150 := by
  rw [← cardA]; simp [rootsA, rootsB]

def intSum (k : ℕ) : ℤ := (NineteenthRung.A.map fun (a : ℕ) => (2 * (a : ℤ) - 823) ^ k).sum
def intSum' (k : ℕ) : ℤ := (NineteenthRung.A.map fun (a : ℕ) => (823 - 2 * (a : ℤ)) ^ k).sum

private theorem castA (k : ℕ) : (rootsA.map (· ^ k)).sum = (intSum k : ℂ) := by
  simp [rootsA, intSum, Int.cast_list_sum, Function.comp_def]

private theorem castB (k : ℕ) : (rootsB.map (· ^ k)).sum = (intSum' k : ℂ) := by
  simp [rootsB, intSum', Int.cast_list_sum, Function.comp_def]

set_option maxRecDepth 16384 in
private theorem int_low :
    ((List.range 16).all fun i => intSum (i + 1) == intSum' (i + 1)) = true := by
  decide

set_option maxRecDepth 16384 in
private theorem int_hit : intSum 17 - intSum' 17 =
    -(2 ^ 17 * 704209305923484341316440281841664000000) := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
-- 150 literal factors: normalising the product needs a larger limit.
theorem P_eq : P = (rootsA.map fun r => X - C r).prod := by
  simp only [P, NineteenthRung.P, rootsA, NineteenthRung.A, List.map_cons, List.map_nil,
    Multiset.map_coe, Multiset.prod_coe, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  norm_num [map_sub, map_mul, map_ofNat, sub_eq_add_neg]

/-- The template polynomial commutes with ring maps. -/
private theorem map_P {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) :
    φ (NineteenthRung.P t) = NineteenthRung.P (φ t) := by
  unfold NineteenthRung.P
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one]

theorem Q_eq : Q = (rootsB.map fun r => X - C r).prod := by
  have h : Q = P.comp (-X) := by
    have nat := map_P (compRingHom (-X : ℂ[X])) X
    simp only [coe_compRingHom_apply, X_comp] at nat
    exact nat.symm
  have flip : rootsB = rootsA.map Neg.neg := by
    simp [rootsA, rootsB, Function.comp_def]
  rw [h, P_eq, multiset_prod_comp, flip, Multiset.map_map, Multiset.map_map]
  have each : (rootsA.map ((fun p => p.comp (-X)) ∘ fun r => X - C r)) =
      (rootsA.map ((fun r => X - C r) ∘ Neg.neg)).map Neg.neg := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp, map_neg]
    ring
  rw [each, Multiset.prod_map_neg, Multiset.card_map, cardA, Even.neg_one_pow (by decide), one_mul]

theorem difference :
    (P - Q).natDegree = 133 ∧
      (P - Q).leadingCoeff = 2 ^ 17 * 704209305923484341316440281841664000000 / 17 := by
  have hit : (rootsA.map (· ^ 17)).sum - (rootsB.map (· ^ 17)).sum =
      -(2 ^ 17 * 704209305923484341316440281841664000000) := by
    rw [castA, castB, ← Int.cast_sub, int_hit]
    norm_num
  have h := degree_of_first_difference rootsA rootsB 150 17 cardA cardB (by norm_num)
    (fun k hk hk17 => by
      have := List.all_eq_true.mp int_low (k - 1) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hk] at this
      rw [castA, castB, beq_iff_eq.mp this])
    (fun e => by
      rw [e, sub_self] at hit
      exact absurd hit.symm (neg_ne_zero.mpr (by norm_num)))
  rw [← P_eq, ← Q_eq, hit] at h
  refine ⟨?_, by rw [h.2, neg_neg]; norm_num⟩
  have deg : (P - Q).natDegree < 150 := by
    have := h.1
    omega
  have := h.1
  omega

private theorem H_natDegree : H.natDegree = 17 := by
  unfold H NineteenthRung.C
  compute_degree!

private theorem H_leadingCoeff : H.leadingCoeff = 450 := by
  rw [leadingCoeff, H_natDegree]
  unfold H NineteenthRung.C
  compute_degree!

/-- The two composed polynomials of degree 2550: their complex roots, with
multiplicity, have equal power sums through order 288 and differ at order 289. -/
theorem rung19_gap :
    let F := (NineteenthRung.P X : ℂ[X]).comp (450 * NineteenthRung.C X)
    let G := (NineteenthRung.Q X : ℂ[X]).comp (450 * NineteenthRung.C X)
    F.natDegree = 2550 ∧ G.natDegree = 2550 ∧
    (∀ k, 0 < k → k < 289 → (F.roots.map (· ^ k)).sum = (G.roots.map (· ^ k)).sum) ∧
    (F.roots.map (· ^ 289)).sum - (G.roots.map (· ^ 289)).sum =
      -(17 * 704209305923484341316440281841664000000) / 225 ^ 17 := by
  change (P.comp H).natDegree = 2550 ∧ (Q.comp H).natDegree = 2550 ∧
    (∀ k, 0 < k → k < 289 →
      ((P.comp H).roots.map (· ^ k)).sum = ((Q.comp H).roots.map (· ^ k)).sum) ∧
    ((P.comp H).roots.map (· ^ 289)).sum - ((Q.comp H).roots.map (· ^ 289)).sum = _
  have monic (u : Multiset ℂ) : (u.map fun r => X - C r).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have mP : P.Monic := P_eq ▸ monic _
  have mQ : Q.Monic := Q_eq ▸ monic _
  have dP : P.natDegree = 150 := by
    rw [P_eq, natDegree_multiset_prod_X_sub_C_eq_card, cardA]
  have dQ : Q.natDegree = 150 := by
    rw [Q_eq, natDegree_multiset_prod_X_sub_C_eq_card, cardB]
  have H0 : H.natDegree ≠ 0 := by rw [H_natDegree]; norm_num
  have dF : (P.comp H).natDegree = 2550 := by rw [natDegree_comp, dP, H_natDegree]
  have dG : (Q.comp H).natDegree = 2550 := by rw [natDegree_comp, dQ, H_natDegree]
  have lF : (P.comp H).leadingCoeff = 450 ^ 150 := by
    rw [leadingCoeff_comp H0, mP.leadingCoeff, one_mul, H_leadingCoeff, dP]
  have lG : (Q.comp H).leadingCoeff = 450 ^ 150 := by
    rw [leadingCoeff_comp H0, mQ.leadingCoeff, one_mul, H_leadingCoeff, dQ]
  have dD : (P.comp H - Q.comp H).natDegree = 2261 := by
    rw [← sub_comp, natDegree_comp, difference.1, H_natDegree]
  have lD : (P.comp H - Q.comp H).leadingCoeff =
      2 ^ 17 * 704209305923484341316440281841664000000 / 17 * 450 ^ 133 := by
    rw [← sub_comp, leadingCoeff_comp H0, difference.2, H_leadingCoeff, difference.1]
  have ne : P.comp H ≠ Q.comp H := by
    intro h
    rw [h, sub_self, natDegree_zero] at dD
    omega
  have h := gap_of_polynomials (P.comp H) (Q.comp H) 2550 dF dG (lF.trans lG.symm)
    (by rw [IsAlgClosed.card_roots_eq_natDegree, dF])
    (by rw [IsAlgClosed.card_roots_eq_natDegree, dG]) ne
  simp only [dD, lD, lF, show 2550 - 2261 = 289 from rfl] at h
  refine ⟨dF, dG, h.2.1, h.2.2.trans ?_⟩
  norm_num

end GreatWorkLean.Ladder.NewtonGap
