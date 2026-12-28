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
and proves its degree and the resulting conditional span and height bounds.

The residue-multiset theorem and prime-power norm argument that justify divisibility by
`forcedPolynomial11` are **not** formalized here. Accordingly, no theorem in this file
asserts an unconditional bound for an ideal PTE pair. The explicit divisibility and
geometric hypotheses below are part of the proved statements, not hidden assumptions.
-/

namespace PteSize11

open Polynomial

/-- Difference polynomial of two multisets with nonnegative translated exponents.
Repeated entries are retained by `Multiset.map` and `Multiset.sum`. -/
@[expose] public noncomputable def differencePolynomial (A B : Multiset ℕ) : ℤ[X] :=
  (A.map fun a => X ^ a).sum - (B.map fun b => X ^ b).sum

/-- Reversing the two sides negates their difference polynomial. -/
public theorem differencePolynomial_swap (A B : Multiset ℕ) :
    differencePolynomial B A = -differencePolynomial A B := by
  simp [differencePolynomial]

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
  norm_num [Nat.totient]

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
