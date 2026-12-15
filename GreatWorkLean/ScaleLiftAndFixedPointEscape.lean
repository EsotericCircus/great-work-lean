/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Codebooks, Fixed-Point Traps, Type-Level Scale Lifts, and Symplectic Invariance

Formalizes four structural invariants preventing misinterpretation of discrete encodings,
self-reference, and numerical integrators:
1. **Finite codebook pigeonhole error:** Any encoder-decoder pair `(Q : Fin (M + 1) → Fin M,
   D : Fin M → Fin (M + 1))` fails to reconstruct at least one state (`∃ x, D (Q x) ≠ x`).
2. **Deterministic fixed-point trap vs. exogenous perturbation:** If `f s = s`, then `f^[n] s = s`
   for every `n : ℕ`; escaping `s` requires an explicit perturbation `ξ ≠ 0` (so `s + ξ ≠ s`).
3. **Self-referential collapse vs. universe-stratified scale lift:** No type `α` admits a
   surjection `α → (α → Bool)` (Cantor/Lawvere diagonalization), whereas universe-stratified
   lifting `ULift.{v, u} α` preserves consistency across levels.
4. **Explicit Euler blow-up vs. `SO(2)` symplectic invariance:** For a harmonic oscillator with
   frequency `ω`, one explicit Euler step `(x + h * v, v - h * ω^2 * x)` scales energy by
   `1 + h^2 * ω^2` (strictly > 1 whenever `h ≠ 0` and `ω ≠ 0`), whereas a discrete rotation
   `(c * x - s * y, s * x + c * y)` with `c^2 + s^2 = 1` preserves `x^2 + y^2` identically.
-/

namespace ScaleLiftAndFixedPointEscape

/-- Finite-codebook pigeonhole obstruction: compressing `M + 1` states through `M` codewords
    guarantees at least one reconstruction failure `D (Q x) ≠ x`. -/
public theorem finite_codebook_nonzero_error {M : ℕ}
    (Q : Fin (M + 1) → Fin M) (D : Fin M → Fin (M + 1)) :
    ∃ x : Fin (M + 1), D (Q x) ≠ x := by
  by_contra h
  push Not at h
  have hcard : Fintype.card (Fin (M + 1)) ≤ Fintype.card (Fin M) := by
    refine Fintype.card_le_of_injective Q fun x y hxy => ?_
    calc
      x = D (Q x) := (h x).symm
      _ = D (Q y) := congrArg D hxy
      _ = y := h y
  simp only [Fintype.card_fin] at hcard
  omega

/-- Deterministic fixed-point trap: once `f s = s`, iterating `f` stays at `s` forever. -/
public theorem deterministic_fixed_point_trapped {α : Type*} (f : α → α) (s : α)
    (hfix : f s = s) (n : ℕ) :
    f^[n] s = s := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]

/-- Exogenous perturbation escape: shifting a fixed point `s : ℚ` by `ξ ≠ 0` moves off `s`. -/
public theorem exogenous_shift_ne (s ξ : ℚ) (hξ : ξ ≠ 0) :
    s + ξ ≠ s := by
  intro h
  apply hξ
  linarith

/-- Cantor/Lawvere diagonalization: no type `α` admits a surjection onto `α → Bool`
    (unrestricted self-indexing collapses to contradiction). -/
public theorem no_self_indexing_bool_surjection {α : Type*} (f : α → (α → Bool)) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (fun x => !f x x)
  have hpt : f a a = !f a a := congrFun ha a
  cases hval : f a a <;> simp [hval] at hpt

/-- Universe-stratified lift preserves cardinality and injectivity (`ULift.up` is injective). -/
public theorem ulift_stratification_injective {α : Type u} :
    Function.Injective (ULift.up : α → ULift.{v, u} α) :=
  fun _ _ h => ULift.up.inj h

/-- One explicit Euler step for the linear oscillator `x' = x + h v`, `v' = v - h ω² x`. -/
public def explicitEulerStep (h ω x v : ℚ) : ℚ × ℚ :=
  (x + h * v, v - h * ω ^ 2 * x)

/-- Exact energy identity under explicit Euler:
    `ω² x'² + v'² = (1 + h² ω²) * (ω² x² + v²)`. -/
public theorem explicitEuler_energy_identity (h ω x v : ℚ) :
    let p := explicitEulerStep h ω x v
    ω ^ 2 * p.1 ^ 2 + p.2 ^ 2 = (1 + h ^ 2 * ω ^ 2) * (ω ^ 2 * x ^ 2 + v ^ 2) := by
  simp only [explicitEulerStep]
  ring

/-- Explicit Euler strictly inflates positive oscillator energy whenever `h ≠ 0` and `ω ≠ 0`. -/
public theorem explicitEuler_strict_growth {h ω x v : ℚ}
    (hh : h ≠ 0) (hω : ω ≠ 0) (hE : 0 < ω ^ 2 * x ^ 2 + v ^ 2) :
    let p := explicitEulerStep h ω x v
    ω ^ 2 * x ^ 2 + v ^ 2 < ω ^ 2 * p.1 ^ 2 + p.2 ^ 2 := by
  dsimp only
  rw [explicitEuler_energy_identity]
  have hsq : 0 < h ^ 2 * ω ^ 2 := mul_pos (sq_pos_of_ne_zero hh) (sq_pos_of_ne_zero hω)
  nlinarith

/-- Discrete `SO(2)` rotation preserves Euclidean squared norm identically when `c² + s² = 1`. -/
public theorem so2_rotation_conserves_norm {c s x y : ℚ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2
        = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = 1 * (x ^ 2 + y ^ 2) := by rw [hcs]
    _ = x ^ 2 + y ^ 2 := one_mul _

end ScaleLiftAndFixedPointEscape
