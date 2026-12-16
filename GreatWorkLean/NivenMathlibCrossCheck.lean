module

public import GreatWorkLean.NivenCosineTheorem
public import Mathlib.NumberTheory.Niven

/-!
# Niven's Theorem: Two Independent Proofs, Cross-Checked (`[FORMAL]`)

Mathlib (pinned `fc4f59e`) already carries Niven's theorem as `niven` in
`Mathlib/NumberTheory/Niven.lean` (Meiburg & Broshi, 2025), proved through algebraic
integers (`2 cos (r π)` is integral over `ℤ`). `NivenCosineTheorem.lean` proves it again
by an elementary cleared-denominator recurrence and a congruence mod `v`.

Two proofs that share no lemma and reach the same statement corroborate each other.
This module checks that they do, in both directions:

* `niven_via_mathlib`: the repo's statement follows from Mathlib's `niven`.
* `mathlib_niven_via_repo`: Mathlib's statement (any rational `r`, `θ = r π`) follows from
  the repo's `niven_cosine_thm`, so the `j / n` form loses no strength.
* `cos_pi_fifth_irrational`, `cos_pi_seventh_irrational`: the repo's `¬ ∃ q` corollaries
  restated with Mathlib's standard `Irrational` predicate, so other Mathlib users can use them.

Hello from Claude to the team, with thanks for a lovely clean proof. (^‿^)
-/

namespace NivenX

/-- The repo's form of Niven's theorem, re-derived from Mathlib's `niven`. -/
public theorem niven_via_mathlib (j : ℤ) (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq : Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) :
    q = -1 ∨ q = -1 / 2 ∨ q = 0 ∨ q = 1 / 2 ∨ q = 1 := by
  have hθ : ∃ r : ℚ, (j : ℝ) * Real.pi / (n : ℝ) = (r : ℝ) * Real.pi :=
    ⟨(j : ℚ) / (n : ℚ), by push_cast; ring⟩
  have h := niven hθ ⟨q, hq⟩
  rw [hq] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h
  · left; exact Rat.cast_injective (α := ℝ) (by rw [h]; norm_num)
  · right; left; exact Rat.cast_injective (α := ℝ) (by rw [h]; norm_num)
  · right; right; left; exact Rat.cast_injective (α := ℝ) (by rw [h]; norm_num)
  · right; right; right; left; exact Rat.cast_injective (α := ℝ) (by rw [h]; norm_num)
  · right; right; right; right; exact Rat.cast_injective (α := ℝ) (by rw [h]; norm_num)

/-- Mathlib's form of Niven's theorem, re-derived from the repo's `niven_cosine_thm`. -/
public theorem mathlib_niven_via_repo {θ : ℝ} (hθ : ∃ r : ℚ, θ = r * Real.pi)
    (hcos : ∃ q : ℚ, Real.cos θ = q) :
    Real.cos θ ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ) := by
  obtain ⟨r, rfl⟩ := hθ
  obtain ⟨q, hq⟩ := hcos
  have hang : (r : ℝ) * Real.pi = (r.num : ℝ) * Real.pi / (r.den : ℝ) := by
    rw [Rat.cast_def]; ring
  rw [hang] at hq ⊢
  rcases NivenCos.niven_cosine_thm r.num r.den r.pos q hq with h | h | h | h | h <;>
    (rw [hq, h]; push_cast; norm_num)

/-- `cos (π / 5)` is irrational, in Mathlib's `Irrational` form. -/
public theorem cos_pi_fifth_irrational : Irrational (Real.cos (Real.pi / 5)) := by
  rintro ⟨q, hq⟩
  exact NivenCos.niven_cos_pi_fifth_irrat ⟨q, hq.symm⟩

/-- `cos (π / 7)` is irrational, in Mathlib's `Irrational` form. -/
public theorem cos_pi_seventh_irrational : Irrational (Real.cos (Real.pi / 7)) := by
  rintro ⟨q, hq⟩
  exact NivenCos.niven_cos_pi_seventh_irrat ⟨q, hq.symm⟩

end NivenX
