/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counter-Propagating Wave Superposition and Standing-Node Exactness

Formalizes the exact decomposition of two counter-propagating harmonic waves
`A cos(θ - φ) + B cos(θ + φ)` (`θ = k x`, `φ = ω t`):
1. `counterWave_decomp`: `A cos(θ - φ) + B cos(θ + φ) = (A + B) cos θ cos φ + (A - B) sin θ sin φ`.
2. `traveling_plus_standing`: `counterWave A B θ φ = 2 B cos θ cos φ + (A - B) cos(θ - φ)`.
3. `standing_wave_equal_amp`: equal amplitudes (`A = B`) give pure separable standing wave
   `2 A cos θ cos φ`.
4. `standing_node_iff_equal_amp`: the spatial node at `θ = π / 2` stays zero for all `φ`
   **if and only if** `A = B` (witnessed at `φ = π / 2`, where
   `counterWave A B (π/2) (π/2) = A - B`).
-/

namespace WaveNodes

/-- Superposition of right-moving `A cos(θ - φ)` and left-moving `B cos(θ + φ)` waves. -/
public noncomputable def counterWave (A B θ φ : ℝ) : ℝ :=
  A * Real.cos (θ - φ) + B * Real.cos (θ + φ)

/-- Exact standing-plus-antisymmetric decomposition of counter-propagating waves. -/
public theorem counterWave_decomp (A B θ φ : ℝ) :
    counterWave A B θ φ =
      (A + B) * Real.cos θ * Real.cos φ + (A - B) * Real.sin θ * Real.sin φ := by
  unfold counterWave
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- Every unequal-amplitude superposition splits into a pure standing wave of amplitude `2B`
    plus a residual traveling wave of amplitude `A - B`. -/
public theorem traveling_plus_standing (A B θ φ : ℝ) :
    counterWave A B θ φ = 2 * B * Real.cos θ * Real.cos φ + (A - B) * Real.cos (θ - φ) := by
  unfold counterWave
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- Equal-amplitude counter-propagating waves collapse to a pure separable standing wave. -/
public theorem standing_wave_equal_amp (A θ φ : ℝ) :
    counterWave A A θ φ = 2 * A * Real.cos θ * Real.cos φ := by
  rw [counterWave_decomp, sub_self, zero_mul, zero_mul, add_zero]
  ring

/-- At `θ = π / 2` and `φ = π / 2`, the wave evaluates to `A - B`. -/
public theorem counterWave_half_pi (A B : ℝ) :
    counterWave A B (Real.pi / 2) (Real.pi / 2) = A - B := by
  rw [counterWave_decomp, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Exact standing-node condition: the spatial node `θ = π / 2` vanishes for all phases `φ`
    if and only if the opposing wave amplitudes are strictly equal (`A = B`). -/
public theorem standing_node_iff_equal_amp (A B : ℝ) :
    (∀ φ : ℝ, counterWave A B (Real.pi / 2) φ = 0) ↔ A = B := by
  constructor
  · intro h
    have h0 := h (Real.pi / 2)
    rw [counterWave_half_pi] at h0
    linarith
  · intro heq φ
    subst heq
    rw [standing_wave_equal_amp, Real.cos_pi_div_two]
    ring

end WaveNodes
