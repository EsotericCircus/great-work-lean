/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.MassSpeedPowerLadder
public import GreatWorkLean.EpistemicLedger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass-Speed Power Ladder: Epistemic Bridge (Tombstone → Constitutive Quotient → Customs Gate)

Extends `MassSpeedPowerLadder` with the three-layer "Science Benches Math" pattern.

1. **Tombstone exclusion walls** (`[FORMAL]`). On `(M, L, T)` exponent triples:
   no rung `m c ⁿ` is dimensionless, no rung is a time, and `m c³ / ε` (ε an energy)
   leaves exactly one speed.
2. **Constitutive quotient bridges** (`[FORMAL]` dimensions and algebra).
   Dividing by established constants cancels the leftover dimensions cleanly:
   * `ρ c³ / ε`            : number flux `L⁻² T⁻¹` (Landauer erasure-budget flux),
   * `c³ A / (4 G ℏ)`      : dimensionless (Bekenstein–Hawking horizon nats),
   * `c⁴ / G`              : force `M L T⁻²` (spacetime stiffness; GR uses `c⁴ / (8πG)`),
   * `κ G² m³ / (ℏ c⁴)`    : time (Hawking evaporation scale),
   * `G m / c³`            : time.
   Over `ℝ` the algebraic identity `5120 κ G² m³ / (ℏ c⁴) = 1280 · τ · I` is proven, with
   `τ = G m / c³` and `I = 4 κ G m² / (ℏ c)`. The constant `κ` is arbitrary (physically
   `κ = π`); proving it for every `κ` keeps the file free of trigonometry imports and is a
   strictly stronger statement. **Trap, proven:** if `τ` is read as the Schwarzschild
   light-crossing time `r_s / c = 2 G m / c³`, the factor is `640`, not `1280`.
3. **Customs gate** (`[HYPOTHESIS]` payload). The physical law "a black hole of mass `m`
   evaporates in time `5120 π G² m³ / (ℏ c⁴)`" is a *model* (photon-only, no greybody or
   species factors), so it is never `.formal`. The content that *is* machine-checked is the
   `.formal` conditional `law → bridge`. `EpistemicDerivation.liftHypothesis` then carries
   the bridge into `.hypothesis`. NOTE: `hypothesisClaim` inhabits `.hypothesis P` for every
   `P`, so a `.hypothesis` derivation by itself certifies nothing; the formal conditional
   `hawking_bridge_conditional_formal` is the actual proof, the lift is the label.

What is NOT proven here: that nature obeys any of these constitutive laws, or that `m c³`
is information / `m c⁴` is deep time. See `BRIDGE.md`.
-/

/-! ## 0. Extra dimensions on `(M, L, T)` -/

/-- Dimensionless: `M⁰ L⁰ T⁰`. -/
@[expose] public def dimNone : ℤ × ℤ × ℤ := (0, 0, 0)

/-- Time: `T¹`. -/
@[expose] public def dimTime : ℤ × ℤ × ℤ := (0, 0, 1)

/-- Length: `L¹`. -/
@[expose] public def dimLength : ℤ × ℤ × ℤ := (0, 1, 0)

/-- Area: `L²`. -/
@[expose] public def dimArea : ℤ × ℤ × ℤ := (0, 2, 0)

/-- Mass density: `M L⁻³`. -/
@[expose] public def dimDensity : ℤ × ℤ × ℤ := (1, -3, 0)

/-- Newton's constant `G`: `M⁻¹ L³ T⁻²`. -/
@[expose] public def dimG : ℤ × ℤ × ℤ := (-1, 3, -2)

/-- Reduced Planck constant `ℏ`: `M L² T⁻¹`. -/
@[expose] public def dimHbar : ℤ × ℤ × ℤ := (1, 2, -1)

/-- Force: `M L T⁻²`. -/
@[expose] public def dimForce : ℤ × ℤ × ℤ := (1, 1, -2)

/-- Number flux (counts per area per time): `L⁻² T⁻¹`. -/
@[expose] public def dimNumberFlux : ℤ × ℤ × ℤ := (0, -2, -1)

/-! ## 1. Tombstone exclusion walls -/

/-- No rung `m c ⁿ` is dimensionless (the mass exponent is always `1`). -/
public theorem dimMassSpeedPow_ne_none (n : ℕ) : dimMassSpeedPow n ≠ dimNone := by
  simp [dimMassSpeedPow, dimNone]

/-- `m c³` is not dimensionless. -/
public theorem dimMassSpeedPow_three_ne_none : dimMassSpeedPow 3 ≠ dimNone :=
  dimMassSpeedPow_ne_none 3

/-- No rung `m c ⁿ` is a time. -/
public theorem dimMassSpeedPow_ne_time (n : ℕ) : dimMassSpeedPow n ≠ dimTime := by
  simp [dimMassSpeedPow, dimTime]

/-- `m c⁴` is not a time. -/
public theorem dimMassSpeedPow_four_ne_time : dimMassSpeedPow 4 ≠ dimTime :=
  dimMassSpeedPow_ne_time 4

/-- `m c³ / ε` with `ε` an energy leaves exactly one speed. -/
public theorem dimMassSpeedPow_three_sub_energy : dimMassSpeedPow 3 - dimEnergy = dimSpeed := by
  simp [dimMassSpeedPow, dimEnergy, dimSpeed]

/-- ... and that leftover speed is not dimensionless, so `m c³ / ε` is not a bit count. -/
public theorem dimSpeed_ne_none : dimSpeed ≠ dimNone := by
  simp [dimSpeed, dimNone]

/-! ## 2. Constitutive quotient bridges: dimensions -/

/-- `ρ c³ / ε` is a number flux `L⁻² T⁻¹` (Landauer erasure-budget flux). -/
public theorem dim_landauerFlux :
    dimDensity + (3 : ℤ) • dimSpeed - dimEnergy = dimNumberFlux := by
  simp [dimDensity, dimSpeed, dimEnergy, dimNumberFlux]

/-- `c³ A / (G ℏ)` is dimensionless (Bekenstein–Hawking horizon nats). -/
public theorem dim_bekensteinHawking :
    (3 : ℤ) • dimSpeed + dimArea - (dimG + dimHbar) = dimNone := by
  simp [dimSpeed, dimArea, dimG, dimHbar, dimNone]
  rfl

/-- `c⁴ / G` is a force (spacetime stiffness). -/
public theorem dim_spacetimeStiffness : (4 : ℤ) • dimSpeed - dimG = dimForce := by
  simp [dimSpeed, dimG, dimForce]

/-- `G² m³ / (ℏ c⁴)` is a time (Hawking evaporation scale). -/
public theorem dim_hawkingTime :
    (2 : ℤ) • dimG + (3 : ℤ) • dimMass - (dimHbar + (4 : ℤ) • dimSpeed) = dimTime := by
  simp [dimG, dimMass, dimHbar, dimSpeed, dimTime]

/-- `G m / c³` is a time. -/
public theorem dim_gravTime : dimG + dimMass - (3 : ℤ) • dimSpeed = dimTime := by
  simp [dimG, dimMass, dimSpeed, dimTime]

/-- `G m / c²` is a length (half the Schwarzschild radius). -/
public theorem dim_gravLength : dimG + dimMass - (2 : ℤ) • dimSpeed = dimLength := by
  simp [dimG, dimMass, dimSpeed, dimLength]

/-! ## 2b. Constitutive quotient bridges: algebra over `ℝ` -/

/-- Landauer erasure-budget flux of a directed beam: `ρ c³ / ε`. -/
@[expose] public noncomputable def landauerFlux (ε ρ c : ℝ) : ℝ := landauerBits ε (ρ * c ^ 3)

/-- The flux is `c` times the erasure budget of the energy density `ρ c²`. -/
public theorem landauerFlux_eq (ε ρ c : ℝ) :
    landauerFlux ε ρ c = c * landauerBits ε (ρ * c ^ 2) := by
  simp only [landauerFlux, landauerBits]
  ring

/-- Gravitational time scale `G m / c³`. -/
@[expose] public noncomputable def gravTime (G m c : ℝ) : ℝ := G * m / c ^ 3

/-- Schwarzschild light-crossing time `r_s / c = 2 G m / c³`. -/
@[expose] public noncomputable def schwarzschildCrossing (G m c : ℝ) : ℝ := 2 * G * m / c ^ 3

/-- Horizon area `4 κ r_s²` with `r_s = 2 G m / c²` (physically `κ = π`). -/
@[expose] public noncomputable def horizonArea (κ G m c : ℝ) : ℝ := 4 * κ * (2 * G * m / c ^ 2) ^ 2

/-- Bekenstein–Hawking entropy in nats from area: `c³ A / (4 G ℏ)`. -/
@[expose] public noncomputable def bhNatsOfArea (G ℏ c A : ℝ) : ℝ := c ^ 3 * A / (4 * G * ℏ)

/-- Bekenstein–Hawking entropy in nats from mass: `4 κ G m² / (ℏ c)`. -/
@[expose] public noncomputable def bhNats (κ G ℏ c m : ℝ) : ℝ := 4 * κ * G * m ^ 2 / (ℏ * c)

/-- Hawking evaporation time `5120 κ G² m³ / (ℏ c⁴)` (physically `κ = π`). -/
@[expose] public noncomputable def hawkingTime (κ G ℏ c m : ℝ) : ℝ :=
  5120 * κ * G ^ 2 * m ^ 3 / (ℏ * c ^ 4)

/-- Spacetime stiffness `c⁴ / G`. -/
@[expose] public noncomputable def spacetimeStiffness (G c : ℝ) : ℝ := c ^ 4 / G

/-- The area form and the mass form of Bekenstein–Hawking nats agree. -/
public theorem bhNatsOfArea_horizonArea {G ℏ c : ℝ} (hG : G ≠ 0) (hℏ : ℏ ≠ 0) (hc : c ≠ 0)
    (κ m : ℝ) : bhNatsOfArea G ℏ c (horizonArea κ G m c) = bhNats κ G ℏ c m := by
  simp only [bhNatsOfArea, horizonArea, bhNats]
  field_simp
  ring

/-- Hawking deep-time identity: `t_H = 1280 · (G m / c³) · I_BH`. -/
public theorem hawkingTime_eq_gravTime_mul_bhNats {ℏ c : ℝ} (hℏ : ℏ ≠ 0) (hc : c ≠ 0)
    (κ G m : ℝ) : hawkingTime κ G ℏ c m = 1280 * gravTime G m c * bhNats κ G ℏ c m := by
  simp only [hawkingTime, gravTime, bhNats]
  field_simp
  ring

/-- The `640` trap: with the light-crossing time `2 G m / c³` the factor halves. -/
public theorem hawkingTime_eq_crossing_mul_bhNats {ℏ c : ℝ} (hℏ : ℏ ≠ 0) (hc : c ≠ 0)
    (κ G m : ℝ) :
    hawkingTime κ G ℏ c m = 640 * schwarzschildCrossing G m c * bhNats κ G ℏ c m := by
  simp only [hawkingTime, schwarzschildCrossing, bhNats]
  field_simp
  ring

/-- Stiffness times the gravitational length gives back the rest energy: `(c⁴/G)(G m/c²) = m c²`. -/
public theorem spacetimeStiffness_mul_gravLength {G c : ℝ} (hG : G ≠ 0) (hc : c ≠ 0) (m : ℝ) :
    spacetimeStiffness G c * (G * m / c ^ 2) = powerLadder m c 2 := by
  simp only [spacetimeStiffness, powerLadder]
  field_simp

/-! ## 3. Customs gate -/

/-- `[HYPOTHESIS]` payload: an evaporation-lifetime function obeys the (photon-only)
Hawking formula for every positive mass. Physical content; never `.formal`. -/
@[expose] public def HawkingEvaporationLaw (life : ℝ → ℝ) (κ G ℏ c : ℝ) : Prop :=
  ∀ m, 0 < m → life m = hawkingTime κ G ℏ c m

/-- The bridge statement for a lifetime function. -/
@[expose] public def HawkingDeepTimeBridge (life : ℝ → ℝ) (κ G ℏ c : ℝ) : Prop :=
  ∀ m, 0 < m → life m = 1280 * gravTime G m c * bhNats κ G ℏ c m

/-- `[FORMAL]`, the real content: IF the law holds THEN the bridge holds. -/
public theorem hawking_bridge_conditional {life : ℝ → ℝ} {κ G ℏ c : ℝ}
    (hℏ : ℏ ≠ 0) (hc : c ≠ 0) (law : HawkingEvaporationLaw life κ G ℏ c) :
    HawkingDeepTimeBridge life κ G ℏ c := by
  intro m hm
  rw [law m hm, hawkingTime_eq_gravTime_mul_bhNats hℏ hc]

/-- The conditional, registered in the `.formal` tier. -/
public theorem hawking_bridge_conditional_formal {life : ℝ → ℝ} {κ G ℏ c : ℝ}
    (hℏ : ℏ ≠ 0) (hc : c ≠ 0) :
    EpistemicDerivation .formal
      (HawkingEvaporationLaw life κ G ℏ c → HawkingDeepTimeBridge life κ G ℏ c) :=
  .formalProof (hawking_bridge_conditional hℏ hc)

/-- Customs gate promotion: given the law as a `.hypothesis`, the bridge is a `.hypothesis`,
routed through the formal conditional. Stays out of `.formal` by
`no_hypothesis_to_formal_coercion`. -/
public theorem hawking_bridge_hypothesis {life : ℝ → ℝ} {κ G ℏ c : ℝ}
    (hℏ : ℏ ≠ 0) (hc : c ≠ 0)
    (lawClaim : EpistemicDerivation .hypothesis (HawkingEvaporationLaw life κ G ℏ c)) :
    EpistemicDerivation .hypothesis (HawkingDeepTimeBridge life κ G ℏ c) :=
  .liftHypothesis lawClaim fun law => .formalProof (hawking_bridge_conditional hℏ hc law)
