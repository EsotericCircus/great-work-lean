/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Tick Momentum-Delay Stability Boundaries (`d = 1, 2, 3`)

Formalizes the three-chair algebraic stability analysis extending
`GreatWorkLean.DelayControlBoundary` to momentum-delay feedback `v_{t+1} = m v_t - g e_{t-d}`:
1. **`d = 1` recurrence & quadratic Lyapunov form:** equivalence with `(x, v)` updates
   (`mom_pv_equiv`), multiplicative invariant `Q(M s) = (m + g) * Q(s)` (`momForm_step_scale`,
   `momForm_iterate`), positive definiteness above `(1 + m)^2 < 4 * (m + g)` (`momForm_pos`),
   exact Jury stability band `0 < g < 1 - m` for `-1 < m < 1` (`d1_jury_band_iff`), and why
   `-1 < m` is essential (`d1_neg2_counterexample` at `m = -2, g = 1/2`).
2. **`d = 2` two-tick lag boundary:** equivalence of `g^2 + (1 + m)*g + m < 1` with the
   radical bound `(√(m^2 - 2m + 5) - (1 + m)) / 2` (`d2_jury_iff_sqrt`), exact boundary
   factorization `z^3 - (1+m)z^2 + m z + g = (z + g)(z^2 - ((1-m)/g)z + 1)`
   (`d2_boundary_factor`), golden-ratio boundary `m = 0, g = (√5 - 1)/2` (`d2_golden_boundary`),
   and exact period-10 planar recurrence whenever `k^2 = k + 1` (`d2_plane_period10`).
3. **`d = 3` refutation at `m = 0, g = 1`:** explicit integer witness reaching `-22` in `19` steps
   (`d3_unit_diverges_witness`) and algebraic separation between `λ^4 - λ^3 + g` and
   `λ^4 - λ^2 + g` (`d3_char_poly_diff`).
-/

namespace MomDelay

/-- Equivalence between position-velocity updates and `e2 = (1 + m) * e1 - (m + g) * e0`. -/
public theorem mom_pv_equiv {m g e0 e1 v0 v1 e2 : ℝ}
    (hv0 : v0 = e1 - e0) (hv1 : v1 = m * v0 - g * e0) (he2 : e2 = e1 + v1) :
    e2 = (1 + m) * e1 - (m + g) * e0 := by
  rw [he2, hv1, hv0]
  ring

/-- Companion matrix step `momStep m g (x, y) = ((1 + m) * x - (m + g) * y, x)`. -/
@[expose] public def momStep (m g : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + m) * s.1 - (m + g) * s.2, s.1)

/-- Parametric quadratic form `x^2 - (1 + m) * x * y + (m + g) * y^2`. -/
@[expose] public def momForm (m g x y : ℝ) : ℝ :=
  x ^ 2 - (1 + m) * x * y + (m + g) * y ^ 2

/-- `momForm` scales by exactly `(m + g)` at every step of `momStep m g`. -/
public theorem momForm_step_scale (m g : ℝ) (s : ℝ × ℝ) :
    momForm m g (momStep m g s).1 (momStep m g s).2 = (m + g) * momForm m g s.1 s.2 := by
  unfold momForm momStep
  ring

/-- Iterating `momStep m g` for `n` ticks scales `momForm` by `(m + g) ^ n`. -/
public theorem momForm_iterate (m g : ℝ) (s : ℝ × ℝ) (n : ℕ) :
    momForm m g ((momStep m g)^[n] s).1 ((momStep m g)^[n] s).2 =
      (m + g) ^ n * momForm m g s.1 s.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', momForm_step_scale, ih, pow_succ']
    ring

/-- Completion-of-squares identity for `momForm`. -/
public theorem momForm_sq_identity (m g x y : ℝ) :
    4 * (m + g) * momForm m g x y =
      (2 * (m + g) * y - (1 + m) * x) ^ 2 + (4 * (m + g) - (1 + m) ^ 2) * x ^ 2 := by
  unfold momForm
  ring

/-- `momForm` is strictly positive on every non-zero state whenever `4 * (m + g) > (1 + m)^2`. -/
public theorem momForm_pos {m g x y : ℝ} (hdisc : (1 + m) ^ 2 < 4 * (m + g))
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < momForm m g x y := by
  have hmg : 0 < m + g := by nlinarith [sq_nonneg (1 + m)]
  have hId := momForm_sq_identity m g x y
  have hPos : 0 < (2 * (m + g) * y - (1 + m) * x) ^ 2 +
      (4 * (m + g) - (1 + m) ^ 2) * x ^ 2 := by
    rcases hne with hx | hy
    · have h1 : 0 ≤ (2 * (m + g) * y - (1 + m) * x) ^ 2 := sq_nonneg _
      have h2 : 0 < (4 * (m + g) - (1 + m) ^ 2) * x ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero hx)
      linarith
    · by_cases hx : x = 0
      · subst hx
        have h1 : 0 < (2 * (m + g) * y - (1 + m) * 0) ^ 2 := by
          refine sq_pos_of_ne_zero ?_
          intro h0
          have hyz : 2 * (m + g) * y = 0 := by linarith
          rcases mul_eq_zero.mp hyz with h2m | hy0
          · linarith
          · exact hy hy0
        have h2 : 0 ≤ (4 * (m + g) - (1 + m) ^ 2) * (0 : ℝ) ^ 2 := by norm_num
        linarith
      · have h1 : 0 ≤ (2 * (m + g) * y - (1 + m) * x) ^ 2 := sq_nonneg _
        have h2 : 0 < (4 * (m + g) - (1 + m) ^ 2) * x ^ 2 :=
          mul_pos (by linarith) (sq_pos_of_ne_zero hx)
        linarith
  nlinarith

/-- On `-1 < m` with `0 < g`, the 2D Jury inequalities reduce to `g < 1 - m`. -/
public theorem d1_jury_band_iff {m g : ℝ} (hm₀ : -1 < m) (hg : 0 < g) :
    (|m + g| < 1 ∧ 0 < g ∧ 0 < 2 + 2 * m + g) ↔ g < 1 - m := by
  constructor
  · intro ⟨habs, _, _⟩
    rw [abs_lt] at habs
    linarith
  · intro hlt
    refine ⟨?_, hg, by linarith⟩
    rw [abs_lt]
    constructor <;> linarith

/-- Inside the complex-root zone `(1 + m)^2 < 4 * (m + g)`, `g < 1 - m` contracts `momForm`. -/
public theorem d1_complex_contract {m g : ℝ} (hdisc : (1 + m) ^ 2 < 4 * (m + g))
    (hlt : g < 1 - m) {s : ℝ × ℝ} (hne : s.1 ≠ 0 ∨ s.2 ≠ 0) :
    momForm m g (momStep m g s).1 (momStep m g s).2 < momForm m g s.1 s.2 := by
  rw [momForm_step_scale]
  have hpos := momForm_pos hdisc hne
  have hmg : m + g < 1 := by linarith
  nlinarith

/-- At the critical line `g = 1 - m`, `momForm` is preserved identically at every step. -/
public theorem d1_critical_conserved {m g : ℝ} (hcrit : g = 1 - m) (s : ℝ × ℝ) :
    momForm m g (momStep m g s).1 (momStep m g s).2 = momForm m g s.1 s.2 := by
  rw [momForm_step_scale, hcrit]
  ring

/-- Counterexample showing `-1 < m` is essential: `m = -2, g = 1/2` obeys `g < 1 - m` yet fails
both `|m + g| < 1` and `0 < 2 + 2 * m + g`. -/
public theorem d1_neg2_counterexample :
    (1 / 2 : ℝ) < 1 - (-2) ∧
      ¬ (|(-2 : ℝ) + 1 / 2| < 1 ∧ (0 : ℝ) < 2 + 2 * (-2) + 1 / 2) := by
  constructor
  · norm_num
  · rintro ⟨_, h2⟩
    norm_num at h2

/-- Equivalence between the `d = 2` cubic Jury condition `g^2 + (1 + m) * g + m < 1` and the
explicit square-root bound `(√(m^2 - 2m + 5) - (1 + m)) / 2` (`-1 < m < 1`, `0 < g`). -/
public theorem d2_jury_iff_sqrt {m g : ℝ} (hm₀ : -1 < m) (hm₁ : m < 1) (hg : 0 < g) :
    g ^ 2 + (1 + m) * g + m < 1 ↔
      g < (Real.sqrt (m ^ 2 - 2 * m + 5) - (1 + m)) / 2 := by
  have hrad : 0 < m ^ 2 - 2 * m + 5 := by nlinarith [sq_nonneg (m - 1)]
  have hposSum : 0 < 2 * g + (1 + m) := by linarith
  constructor
  · intro hlt
    have hsq : (2 * g + (1 + m)) ^ 2 < m ^ 2 - 2 * m + 5 := by linarith
    have hsqrt : 2 * g + (1 + m) < Real.sqrt (m ^ 2 - 2 * m + 5) := by
      rw [← Real.sqrt_sq (le_of_lt hposSum)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith
  · intro hlt
    have hsqrt : 2 * g + (1 + m) < Real.sqrt (m ^ 2 - 2 * m + 5) := by linarith
    have hsq : (2 * g + (1 + m)) ^ 2 < (Real.sqrt (m ^ 2 - 2 * m + 5)) ^ 2 :=
      pow_lt_pow_left₀ hsqrt (le_of_lt hposSum) (by norm_num)
    rw [Real.sq_sqrt (le_of_lt hrad)] at hsq
    linarith

/-- Exact `d = 2` boundary factorization on `g^2 + (1 + m) * g + m = 1` (`g ≠ 0`). -/
public theorem d2_boundary_factor {m g : ℝ} (hg : g ≠ 0)
    (hb : g ^ 2 + (1 + m) * g + m = 1) (z : ℝ) :
    z ^ 3 - (1 + m) * z ^ 2 + m * z + g =
      (z + g) * (z ^ 2 - ((1 - m) / g) * z + 1) := by
  field_simp [hg]
  linear_combination -(z ^ 2) * hb

/-- Golden-ratio `m = 0` critical value `g = (√5 - 1) / 2` satisfies `0 < g < 1` and
`g^2 + g = 1`. -/
public theorem d2_golden_boundary :
    let g := (Real.sqrt 5 - 1) / 2
    0 < g ∧ g < 1 ∧ g ^ 2 + g = 1 := by
  dsimp only
  have hsq5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt9 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- On the unit-circle factor `λ^2 - k λ + 1 = 0` with `k^2 = k + 1` (covering `k = 1 / φ⁻¹ = φ`),
the companion step `(a, b) ↦ (b, k * b - a)` is exact anti-periodic at `5` and periodic at `10`. -/
public theorem d2_plane_period10 {k : ℝ} (hk : k ^ 2 = k + 1) (s : ℝ × ℝ) :
    let step : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, k * p.2 - p.1)
    step^[5] s = (-s.1, -s.2) ∧ step^[10] s = s := by
  intro step
  have h5 : ∀ p : ℝ × ℝ, step^[5] p = (-p.1, -p.2) := by
    intro p
    have hs1 : step p = (p.2, k * p.2 - p.1) := rfl
    have hs2 : step (step p) = (k * p.2 - p.1, k * p.2 - k * p.1) := by
      rw [hs1]
      dsimp only [step]
      ext <;> [rfl; linear_combination p.2 * hk]
    have hs3 : step (step (step p)) = (k * p.2 - k * p.1, p.2 - k * p.1) := by
      rw [hs2]
      dsimp only [step]
      ext <;> [rfl; linear_combination (p.2 - p.1) * hk]
    have hs4 : step (step (step (step p))) = (p.2 - k * p.1, -p.1) := by
      rw [hs3]
      dsimp only [step]
      ext <;> [rfl; linear_combination (-p.1) * hk]
    have hs5 : step (step (step (step (step p)))) = (-p.1, -p.2) := by
      rw [hs4]
      dsimp only [step]
      ext <;> [rfl; ring]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using hs5
  have h10 : step^[10] s = s := by
    have hsplit : (10 : ℕ) = 5 + 5 := rfl
    rw [hsplit, Function.iterate_add_apply, h5 s, h5 (-s.1, -s.2)]
    ext <;> ring
  exact ⟨h5 s, h10⟩

/-- Three-tick lag step at `m = 0, g = 1`: `(e0, e1, e2, e3) ↦ (e1, e2, e3, e3 - e0)`. -/
@[expose] public def d3UnitStep (s : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (s.2.1, s.2.2.1, s.2.2.2, s.2.2.2 - s.1)

/-- Explicit `d = 3, m = 0, g = 1` divergence witness: starting from `(1, 1, 1, 1)`, step `16`
already reaches `-22` (amplitude `22 > 1`), refuting critical stability at `g = 1`. -/
public theorem d3_unit_diverges_witness :
    (d3UnitStep^[16] (1, 1, 1, 1)).2.2.2 = -22 := by
  decide

/-- Algebraic gap between the true `d = 3, m = 0` polynomial `λ^4 - λ^3 + g` and the
mistranscribed `λ^4 - λ^2 + g`. -/
public theorem d3_char_poly_diff (z g : ℝ) :
    (z ^ 4 - z ^ 3 + g) - (z ^ 4 - z ^ 2 + g) = z ^ 2 * (1 - z) := by
  ring

end MomDelay
