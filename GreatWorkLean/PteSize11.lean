/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib

/-!
# Size-11 Prouhet–Tarry–Escott Polynomial Scaffold (`[FORMAL]`)

This module records the elementary polynomial part of the asymmetric size-11 research
addendum. It defines difference polynomials for integer multisets after a common
translation to nonnegative exponents, defines the displayed forced cyclotomic factor,
and proves its degree and the resulting conditional span and height bounds. It also
derives a constant split-polynomial difference from equal power sums via Newton's
identities and Vieta's formula, proves the generic modular root-multiset consequence,
and turns equal residue multisets into roots-of-unity sum identities and cyclotomic
divisibility.

The prime-power norm argument remains outside this formalization.
Accordingly, no theorem in this file asserts
an unconditional bound for an ideal PTE pair. The explicit divisibility and geometric
hypotheses below are part of the proved statements, not hidden assumptions.
-/

namespace PteSize11

open Polynomial Finset

/-- Difference polynomial of two multisets with nonnegative translated exponents.
Repeated entries are retained by `Multiset.map` and `Multiset.sum`. -/
@[expose] public noncomputable def differencePolynomial (A B : Multiset ℕ) : ℤ[X] :=
  (A.map fun a => X ^ a).sum - (B.map fun b => X ^ b).sum

/-- Reversing the two sides negates their difference polynomial. -/
public theorem differencePolynomial_swap (A B : Multiset ℕ) :
    differencePolynomial B A = -differencePolynomial A B := by
  simp [differencePolynomial]

/-- Monic split polynomial with root multiset `A`, retaining repeated entries. -/
@[expose] public noncomputable def splitPolynomial (A : Multiset ℤ) : ℤ[X] :=
  (A.map fun a => X - C a).prod

/-- The split polynomial of `A` after reducing every root modulo `p`. -/
@[expose] public noncomputable def splitPolynomialMod (A : Multiset ℤ) (p : ℕ) : (ZMod p)[X] :=
  (A.map fun a => X - C (a : ZMod p)).prod

/-- Integer coefficient reduction commutes with forming the split polynomial. -/
public theorem map_splitPolynomial (A : Multiset ℤ) (p : ℕ) :
    (splitPolynomial A).map (Int.castRingHom (ZMod p)) = splitPolynomialMod A p := by
  unfold splitPolynomial splitPolynomialMod
  rw [Polynomial.map_multiset_prod]
  apply congrArg (fun s : Multiset ((ZMod p)[X]) => s.prod)
  rw [Multiset.map_map]
  have hbind : (do let a ← A; pure (a : ZMod p)) = A.map fun a : ℤ => (a : ZMod p) := by
    simp only [← map_eq_pure_bind, Multiset.fmap_def]
  rw [hbind]
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a ha
  simp

/-- Over a prime field, the roots of the displayed split polynomial are its residue multiset. -/
public theorem roots_splitPolynomialMod (A : Multiset ℤ) (p : ℕ) [Fact p.Prime] :
    (splitPolynomialMod A p).roots = A.map fun a => (a : ZMod p) := by
  simpa only [splitPolynomialMod, Multiset.map_map, Function.comp_apply]
    using (roots_multiset_prod_X_sub_C (A.map fun a => (a : ZMod p)))

/-- If two split polynomials differ by a constant divisible by `p`, they agree modulo `p`. -/
public theorem splitPolynomialMod_eq_of_dvd {A B : Multiset ℤ} {c : ℤ} {p : ℕ}
    (hconstant : splitPolynomial A - splitPolynomial B = C c)
    (hc : (p : ℤ) ∣ c) :
    splitPolynomialMod A p = splitPolynomialMod B p := by
  have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hconstant
  have hzero : (c : ZMod p) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hc
  have hmap' :
      (splitPolynomial A).map (Int.castRingHom (ZMod p)) -
          (splitPolynomial B).map (Int.castRingHom (ZMod p)) = C (c : ZMod p) := by
    simpa only [Polynomial.map_sub, Polynomial.map_C, Int.coe_castRingHom] using hmap
  rw [hzero, C_0, sub_eq_zero] at hmap'
  rw [← map_splitPolynomial A p, ← map_splitPolynomial B p]
  exact hmap'

/-- A constant difference divisible by a prime forces equality of the root multisets modulo it. -/
public theorem residue_eq_of_dvd_constant {A B : Multiset ℤ} {c : ℤ} {p : ℕ}
    [Fact p.Prime]
    (hconstant : splitPolynomial A - splitPolynomial B = C c)
    (hc : (p : ℤ) ∣ c) :
    A.map (fun a => (a : ZMod p)) = B.map fun b => (b : ZMod p) := by
  rw [← roots_splitPolynomialMod A p, ← roots_splitPolynomialMod B p]
  exact congrArg roots (splitPolynomialMod_eq_of_dvd hconstant hc)

/-- The split polynomial associated to an enumeration of `n` integer roots. -/
private noncomputable def splitPolynomialEnum {n : ℕ} (a : Fin n → ℤ) : ℤ[X] :=
  ((Finset.univ.val.map a).map fun x => X - C x).prod

private lemma psumEval {n : ℕ} (a : Fin n → ℤ) (k : ℕ) :
    MvPolynomial.aeval a (MvPolynomial.psum (Fin n) ℤ k) = ∑ i, a i ^ k := by
  simp [MvPolynomial.psum]

/-- Newton's identities evaluated at an enumerated integer root multiset. -/
private lemma newtonEval {n : ℕ} (a : Fin n → ℤ) (k : ℕ) :
    (k : ℤ) * (Finset.univ.val.map a).esymm k =
      (-1) ^ (k + 1) *
        ∑ x ∈ HasAntidiagonal.antidiagonal k with x.1 < k,
          (-1) ^ x.1 * (Finset.univ.val.map a).esymm x.1 * ∑ i, a i ^ x.2 := by
  have h := congrArg (fun p : MvPolynomial (Fin n) ℤ => MvPolynomial.aeval a p)
    (MvPolynomial.mul_esymm_eq_sum (Fin n) ℤ k)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, psumEval] using h

private lemma esymmEval_eq_of_pow_eq {n : ℕ} (a b : Fin n → ℤ)
    (hpow : ∀ k, 1 ≤ k → k < n → (∑ i, a i ^ k) = ∑ i, b i ^ k) :
    ∀ k, k < n → (Finset.univ.val.map a).esymm k = (Finset.univ.val.map b).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn
    by_cases hk0 : k = 0
    · subst k
      simp only [Multiset.esymm_zero]
    · apply mul_left_cancel₀ (show (k : ℤ) ≠ 0 by exact_mod_cast hk0)
      have hsum :
          (∑ x ∈ HasAntidiagonal.antidiagonal k with x.1 < k,
            (-1 : ℤ) ^ x.1 * (Finset.univ.val.map a).esymm x.1 * ∑ i, a i ^ x.2) =
          ∑ x ∈ HasAntidiagonal.antidiagonal k with x.1 < k,
            (-1 : ℤ) ^ x.1 * (Finset.univ.val.map b).esymm x.1 * ∑ i, b i ^ x.2 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxanti := (Finset.mem_filter.mp hx).1
        have hxk := (Finset.mem_filter.mp hx).2
        have hxadd : x.1 + x.2 = k := HasAntidiagonal.mem_antidiagonal.mp hxanti
        have hesymm : (Finset.univ.val.map a).esymm x.1 =
            (Finset.univ.val.map b).esymm x.1 := by
          by_cases hx0 : x.1 = 0
          · simp only [hx0, Multiset.esymm_zero]
          · exact ih x.1 (by omega) (by omega)
        have hpow' : (∑ i, a i ^ x.2) = ∑ i, b i ^ x.2 :=
          hpow x.2 (by omega) (by omega)
        rw [hesymm, hpow']
      rw [newtonEval a k, newtonEval b k, hsum]

private lemma splitPolynomialEnum_natDegree {n : ℕ} (a : Fin n → ℤ) :
    (splitPolynomialEnum a).natDegree = n := by
  unfold splitPolynomialEnum
  rw [natDegree_multiset_prod_X_sub_C_eq_card]
  simp

private lemma splitPolynomialEnum_coeff_eq_of_pow_eq {n : ℕ} (a b : Fin n → ℤ)
    (hpow : ∀ k, 1 ≤ k → k < n → (∑ i, a i ^ k) = ∑ i, b i ^ k)
    {k : ℕ} (hkpos : 0 < k) (hkn : k ≤ n) :
    (splitPolynomialEnum a).coeff k = (splitPolynomialEnum b).coeff k := by
  unfold splitPolynomialEnum
  rw [Multiset.prod_X_sub_C_coeff _ (by simpa using hkn),
    Multiset.prod_X_sub_C_coeff _ (by simpa using hkn)]
  have h := esymmEval_eq_of_pow_eq a b hpow (n - k) (by omega)
  simpa using congrArg (fun z : ℤ => (-1) ^ (n - k) * z) h

private lemma splitPolynomialEnum_eq_coe {n : ℕ} (a : Fin n → ℤ) :
    splitPolynomialEnum a = splitPolynomial (List.ofFn a : Multiset ℤ) := by
  unfold splitPolynomialEnum splitPolynomial
  rw [List.ofFn_eq_map]
  rfl

private lemma splitPolynomialEnum_sub_eq_C_of_pow_eq {n : ℕ} (a b : Fin n → ℤ)
    (hpow : ∀ k, 1 ≤ k → k < n → (∑ i, a i ^ k) = ∑ i, b i ^ k) :
    splitPolynomialEnum a - splitPolynomialEnum b =
      C ((splitPolynomialEnum a).coeff 0 - (splitPolynomialEnum b).coeff 0) := by
  ext k
  rw [Polynomial.coeff_sub, Polynomial.coeff_C]
  by_cases hk0 : k = 0
  · subst k
    simp
  · simp only [hk0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · rw [splitPolynomialEnum_coeff_eq_of_pow_eq a b hpow (Nat.pos_of_ne_zero hk0) hkn]
      exact sub_self _
    · have hlt : n < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [splitPolynomialEnum_natDegree]; exact hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [splitPolynomialEnum_natDegree]; exact hlt)]
      exact sub_self _

private lemma splitPolynomial_coe_sub_eq_C_of_list {la lb : List ℤ}
    (hcard : la.length = lb.length)
    (hpow : ∀ k, 1 ≤ k → k < la.length →
      (la.map fun a => a ^ k).sum = (lb.map fun b => b ^ k).sum) :
    splitPolynomial (la : Multiset ℤ) - splitPolynomial (lb : Multiset ℤ) =
      C ((splitPolynomial (la : Multiset ℤ)).coeff 0 -
        (splitPolynomial (lb : Multiset ℤ)).coeff 0) := by
  induction la using List.ofFnRec with
  | _ n a =>
    induction lb using List.ofFnRec with
    | _ m b =>
      simp only [List.length_ofFn] at hcard
      subst m
      have hpow' : ∀ k, 1 ≤ k → k < n → (∑ i, a i ^ k) = ∑ i, b i ^ k := by
        intro k hk hkn
        have h := hpow k hk (by simpa only [List.length_ofFn] using hkn)
        simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h
      simpa only [← splitPolynomialEnum_eq_coe] using
        splitPolynomialEnum_sub_eq_C_of_pow_eq a b hpow'

/-- Equal power sums below the common cardinality make two split polynomials differ by exactly
the difference of their constant coefficients. -/
public theorem splitPolynomial_sub_eq_C_of_pow_eq {A B : Multiset ℤ}
    (hcard : A.card = B.card)
    (hpow : ∀ k, 1 ≤ k → k < A.card →
      (A.map fun a => a ^ k).sum = (B.map fun b => b ^ k).sum) :
    splitPolynomial A - splitPolynomial B =
      C ((splitPolynomial A).coeff 0 - (splitPolynomial B).coeff 0) := by
  let la := A.toList
  let lb := B.toList
  have hcard' : la.length = lb.length := by
    simpa only [la, lb, Multiset.length_toList] using hcard
  have hpow' : ∀ k, 1 ≤ k → k < la.length →
      (la.map fun a => a ^ k).sum = (lb.map fun b => b ^ k).sum := by
    intro k hk hkn
    have h := hpow k hk (by simpa only [la, Multiset.length_toList] using hkn)
    simpa only [la, lb, ← Multiset.map_coe, ← Multiset.sum_coe, Multiset.coe_toList] using h
  simpa only [la, lb, Multiset.coe_toList] using splitPolynomial_coe_sub_eq_C_of_list hcard' hpow'

/-- Equal lower power sums and divisibility of the constant-coefficient difference force
equality of the integer root multisets modulo a prime. -/
public theorem residue_eq_of_pow_eq_of_dvd {A B : Multiset ℤ} {p : ℕ} [Fact p.Prime]
    (hcard : A.card = B.card)
    (hpow : ∀ k, 1 ≤ k → k < A.card →
      (A.map fun a => a ^ k).sum = (B.map fun b => b ^ k).sum)
    (hc : (p : ℤ) ∣ (splitPolynomial A).coeff 0 - (splitPolynomial B).coeff 0) :
    A.map (fun a => (a : ZMod p)) = B.map fun b => (b : ZMod p) := by
  exact residue_eq_of_dvd_constant (splitPolynomial_sub_eq_C_of_pow_eq hcard hpow) hc

/-- Equal residue multisets induce equal sums of powers of any `p`-th root of unity. -/
public theorem sum_pow_eq_of_residue_eq {R : Type*} [CommSemiring R] {ζ : R} {p : ℕ}
    (hζ : ζ ^ p = 1) {A B : Multiset ℕ}
    (hres : A.map (fun a => (a : ZMod p)) = B.map fun b => (b : ZMod p)) :
    (A.map fun a => ζ ^ a).sum = (B.map fun b => ζ ^ b).sum := by
  have hmod : A.map (fun a => a % p) = B.map fun b => b % p := by
    have hval := congrArg (Multiset.map ZMod.val) hres
    simpa only [← map_eq_pure_bind, Multiset.fmap_def, Multiset.map_map,
      Function.comp_apply, ZMod.val_natCast] using hval
  calc
    (A.map fun a => ζ ^ a).sum = (A.map fun a => ζ ^ (a % p)).sum := by
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro a ha
      exact pow_eq_pow_mod a hζ
    _ = (B.map fun b => ζ ^ (b % p)).sum := by
      have hsum := congrArg (fun s : Multiset ℕ => (s.map fun a => ζ ^ a).sum) hmod
      simpa only [Multiset.map_map, Function.comp_apply] using hsum
    _ = (B.map fun b => ζ ^ b).sum := by
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro b hb
      exact (pow_eq_pow_mod b hζ).symm

/-- Equal residue multisets modulo a prime force cyclotomic divisibility of the
difference polynomial. -/
public theorem cyclotomic_dvd_differencePolynomial_of_residue_eq {A B : Multiset ℕ} {p : ℕ}
    (hp : p.Prime)
    (hres : A.map (fun a => (a : ZMod p)) = B.map fun b => (b : ZMod p)) :
    cyclotomic p ℤ ∣ differencePolynomial A B := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := by
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  rw [cyclotomic_eq_minpoly hζ hp.pos]
  apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos)
  simp only [differencePolynomial, map_sub, map_multiset_sum, Multiset.map_map,
    Function.comp_apply, aeval_X_pow]
  exact sub_eq_zero.mpr (sum_pow_eq_of_residue_eq hζ.pow_eq_one hres)

/-- The product of the prime and prime-power cyclotomic factors in the size-11 addendum. -/
@[expose] public noncomputable def forcedPolynomial11 : ℤ[X] :=
  (X - 1) ^ 11 * ([2, 3, 4, 5, 7, 11, 13, 17, 19].map fun n => cyclotomic n ℤ).prod

private theorem cyclotomicList_monic (ns : List ℕ) :
    (ns.map fun n => cyclotomic n ℤ).prod.Monic := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (cyclotomic.monic n ℤ).mul ih

private theorem cyclotomicList_natDegree (ns : List ℕ) :
    (ns.map fun n => cyclotomic n ℤ).prod.natDegree = (ns.map Nat.totient).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [(cyclotomic.monic n ℤ).natDegree_mul' (cyclotomicList_monic ns).ne_zero,
        natDegree_cyclotomic, ih]

/-- Every factor in `forcedPolynomial11` is monic, hence the product is monic. -/
public theorem forcedPolynomial11_monic : forcedPolynomial11.Monic := by
  exact ((monic_X_sub_C (1 : ℤ)).pow 11).mul
    (cyclotomicList_monic [2, 3, 4, 5, 7, 11, 13, 17, 19])

/-- The forced size-11 polynomial has degree `11 + φ(2) + ... + φ(19) = 82`. -/
public theorem forcedPolynomial11_natDegree : forcedPolynomial11.natDegree = 82 := by
  have hmon : ((X - 1 : ℤ[X]) ^ 11).Monic := (monic_X_sub_C (1 : ℤ)).pow 11
  have hdeg : (X - 1 : ℤ[X]).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ℤ)
  rw [forcedPolynomial11, hmon.natDegree_mul'
      (cyclotomicList_monic [2, 3, 4, 5, 7, 11, 13, 17, 19]).ne_zero]
  rw [natDegree_pow, hdeg, cyclotomicList_natDegree]
  decide

/-- A nonzero integer polynomial divisible by the forced factor has degree at least 82. -/
public theorem degree_ge_of_forced_dvd {P : ℤ[X]} (hP : P ≠ 0)
    (hdvd : forcedPolynomial11 ∣ P) : 82 ≤ P.natDegree := by
  rw [← forcedPolynomial11_natDegree]
  exact natDegree_le_of_dvd hdvd hP

/-- Conditional degree-to-span bridge for a polynomial whose normalized degree is `span`. -/
public theorem span_ge_of_forced_dvd {P : ℤ[X]} (hP : P ≠ 0)
    (hdvd : forcedPolynomial11 ∣ P) {span : ℕ} (hspan : span = P.natDegree) :
    82 ≤ span := by
  rw [hspan]
  exact degree_ge_of_forced_dvd hP hdvd

/-- The elementary arithmetic step from `span ≤ 2 * height` and `82 ≤ span` to `41 ≤ height`. -/
public theorem height_ge_of_span_bound {span height : ℕ}
    (hspan : 82 ≤ span) (hgeometry : span ≤ 2 * height) : 41 ≤ height := by
  omega

/-- Conditional size-11 height bound. Divisibility and both geometric
identifications are explicit hypotheses. -/
public theorem height_ge_of_forced_dvd {P : ℤ[X]} (hP : P ≠ 0)
    (hdvd : forcedPolynomial11 ∣ P) {span height : ℕ}
    (hspan : span = P.natDegree) (hgeometry : span ≤ 2 * height) : 41 ≤ height :=
  height_ge_of_span_bound (span_ge_of_forced_dvd hP hdvd hspan) hgeometry

end PteSize11
