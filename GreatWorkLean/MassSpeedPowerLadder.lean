/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Mass-Speed Power Ladder `m * c ^ n` and Landauer Bit Counts

Formalizes the arithmetic and dimensional skeleton of the ladder `m c², m c³, m c⁴, …`:

1. **Dimensions.** A physical dimension is an exponent triple `(M, L, T)` in `ℤ × ℤ × ℤ`.
   The rung `m * c ^ n` has dimension `(1, n, -n)`. It has the dimension of energy
   `(1, 2, -2)` exactly when `n = 2`; distinct rungs have distinct dimensions; and each rung
   is the one below it plus one speed. In particular `m c³` has the dimension of
   energy × speed: the same unit check that rules `m c³` out as an energy rules it in as a
   different quantity.
2. **The ladder over `ℝ`.** `powerLadder m c n = m * c ^ n`; each rung is the previous one
   times `c`; for `c = 1` (natural units) every rung equals `m`; for `m > 0` and `c > 1`
   the ladder is strictly increasing.
3. **Landauer bit counts.** With a Landauer cost `ε > 0` per bit (physically
   `ε = k_B T ln 2`, taken here as a parameter), an energy `E` corresponds to `E / ε` bits.
   This count is additive in `E`, round-trips exactly, halves when the per-bit cost doubles,
   and the bit count of rung 3 is exactly `c` times the bit count of rung 2.

What is NOT proven here (`[HYPOTHESIS]`): that nature uses `m c³` as a measure of information,
or `m c⁴` as a measure of time. See `BRIDGE.md`.
-/

/-! ## 1. Dimensional analysis on exponent triples `(M, L, T)` -/

/-- Dimension of mass: `M¹ L⁰ T⁰`. -/
@[expose] public def dimMass : ℤ × ℤ × ℤ := (1, 0, 0)

/-- Dimension of a speed: `M⁰ L¹ T⁻¹`. -/
@[expose] public def dimSpeed : ℤ × ℤ × ℤ := (0, 1, -1)

/-- Dimension of energy: `M¹ L² T⁻²`. -/
@[expose] public def dimEnergy : ℤ × ℤ × ℤ := (1, 2, -2)

/-- Dimension of `m * c ^ n`: `M¹ Lⁿ T⁻ⁿ`. -/
@[expose] public def dimMassSpeedPow (n : ℕ) : ℤ × ℤ × ℤ := (1, (n : ℤ), -(n : ℤ))

/-- Multiplying quantities adds dimension exponents: `dim (m c ⁿ) = dim m + n • dim c`. -/
public theorem dimMassSpeedPow_eq_add_smul (n : ℕ) :
    dimMassSpeedPow n = dimMass + (n : ℤ) • dimSpeed := by
  simp [dimMassSpeedPow, dimMass, dimSpeed]

/-- Each rung is the rung below plus one speed. -/
public theorem dimMassSpeedPow_succ (n : ℕ) :
    dimMassSpeedPow (n + 1) = dimMassSpeedPow n + dimSpeed := by
  simp only [dimMassSpeedPow, dimSpeed, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

/-- Rung 2, `m c²`, has the dimension of energy. -/
public theorem dimMassSpeedPow_two : dimMassSpeedPow 2 = dimEnergy := by
  simp [dimMassSpeedPow, dimEnergy]

/-- Rung `n` has the dimension of energy if and only if `n = 2`. -/
public theorem dimMassSpeedPow_eq_energy_iff (n : ℕ) :
    dimMassSpeedPow n = dimEnergy ↔ n = 2 := by
  constructor
  · intro h
    simp only [dimMassSpeedPow, dimEnergy, Prod.mk.injEq] at h
    omega
  · rintro rfl
    exact dimMassSpeedPow_two

/-- Distinct rungs are distinct physical quantities. -/
public theorem dimMassSpeedPow_injective : Function.Injective dimMassSpeedPow := by
  intro a b h
  simp only [dimMassSpeedPow, Prod.mk.injEq] at h
  omega

/-- Rung 3, `m c³`, has the dimension of energy times speed. -/
public theorem dimMassSpeedPow_three : dimMassSpeedPow 3 = dimEnergy + dimSpeed := by
  rw [dimMassSpeedPow_succ, dimMassSpeedPow_two]

/-- Rung 3 is not an energy. -/
public theorem dimMassSpeedPow_three_ne_energy : dimMassSpeedPow 3 ≠ dimEnergy := by
  rw [Ne, dimMassSpeedPow_eq_energy_iff]
  omega

/-! ## 2. The ladder `m * c ^ n` over `ℝ` -/

/-- The `n`-th rung `m * c ^ n`. -/
@[expose] public def powerLadder (m c : ℝ) (n : ℕ) : ℝ := m * c ^ n

/-- Each rung is the previous rung times `c`. -/
public theorem powerLadder_succ (m c : ℝ) (n : ℕ) :
    powerLadder m c (n + 1) = powerLadder m c n * c := by
  simp only [powerLadder, pow_succ]
  ring

/-- Rung 4 is rung 2 times `c²`. -/
public theorem powerLadder_four (m c : ℝ) :
    powerLadder m c 4 = powerLadder m c 2 * c ^ 2 := by
  simp only [powerLadder]
  ring

/-- In the `c = 1` unit convention, the numerical expressions coincide with `m`. -/
public theorem powerLadder_one (m : ℝ) (n : ℕ) : powerLadder m 1 n = m := by
  simp [powerLadder]

/-- For `m > 0` and `c > 0`, every rung is positive. -/
public theorem powerLadder_pos {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (n : ℕ) :
    0 < powerLadder m c n := by
  unfold powerLadder
  positivity

/-- For `m > 0` and `c > 1`, the bare real values `m * c ^ n` strictly increase; since rungs
carry different physical dimensions, this ordering depends on the chosen units. -/
public theorem powerLadder_strictMono {m c : ℝ} (hm : 0 < m) (hc : 1 < c) :
    StrictMono (powerLadder m c) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [powerLadder_succ]
  have hpos : 0 < powerLadder m c n := powerLadder_pos hm (by linarith) n
  exact lt_mul_of_one_lt_right hpos hc

/-- Directed energy flux identity: energy density `ρ * c ^ 2` transported at speed `c` equals
`ρ * c ^ 3`. -/
public theorem directedBeamFlux_eq (ρ c : ℝ) : (ρ * c ^ 2) * c = ρ * c ^ 3 := by
  ring

/-! ## 3. Landauer bit counts -/

/-- Ideal Landauer erasure budget `E / ε` at per-bit cost `ε` (physically `ε = k_B T ln 2`);
computes an erasure budget, not stored information. -/
@[expose] public noncomputable def landauerBits (ε E : ℝ) : ℝ := E / ε

/-- Positive energy at positive cost pays for a positive number of bits. -/
public theorem landauerBits_pos {ε E : ℝ} (hε : 0 < ε) (hE : 0 < E) :
    0 < landauerBits ε E := by
  unfold landauerBits
  positivity

/-- Bit counts add when energies add. -/
public theorem landauerBits_add (ε E₁ E₂ : ℝ) :
    landauerBits ε (E₁ + E₂) = landauerBits ε E₁ + landauerBits ε E₂ := by
  simp only [landauerBits, add_div]

/-- Energy → bits → energy is exact. -/
public theorem landauerBits_mul_cost {ε : ℝ} (hε : ε ≠ 0) (E : ℝ) :
    landauerBits ε E * ε = E := by
  simp only [landauerBits]
  field_simp

/-- Doubling the per-bit cost (e.g. doubling temperature) halves the bit count. -/
public theorem landauerBits_two_mul_cost (ε E : ℝ) :
    landauerBits (2 * ε) E = landauerBits ε E / 2 := by
  simp only [landauerBits]
  ring

/-- The bit count of rung 3 is exactly `c` times the bit count of rung 2. -/
public theorem landauerBits_powerLadder_three (ε m c : ℝ) :
    landauerBits ε (powerLadder m c 3) = c * landauerBits ε (powerLadder m c 2) := by
  simp only [landauerBits, powerLadder]
  ring

/-- More generally, the bit count of rung `n + 1` is `c` times that of rung `n`. -/
public theorem landauerBits_powerLadder_succ (ε m c : ℝ) (n : ℕ) :
    landauerBits ε (powerLadder m c (n + 1)) = c * landauerBits ε (powerLadder m c n) := by
  rw [powerLadder_succ]
  simp only [landauerBits]
  ring
