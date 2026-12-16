/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import GreatWorkLean.MomentumDelayEnvelope
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Negative-Momentum Even-Delay Parity Flip Bifurcation and Jury Sharpness

Formalizes the parity bifurcation explaining why `0 ≤ m < 1` is sharp in
`MomDelayMono.momDelayEdge_strictAnti` (`MomentumDelayMonotonicity.lean`):
1. **Characteristic Polynomial (`charPoly`):**
   `charPoly d m g z = z^(d + 1) - (1 + m) * z^d + m * z^(d - 1) + g`.
2. **Even/Odd Parity Split at `z = -1` (`charPoly_even_neg_one`, `charPoly_odd_neg_one`):**
   - For every even delay `d = 2 * k` (`1 ≤ k`), `charPoly (2 * k) m g (-1) = g - 2 * (1 + m)`,
     triggering an exact `z = -1` flip bifurcation at `g = 2 * (1 + m)` independent of `k`.
   - For every odd delay `d = 2 * k + 1`, `charPoly (2 * k + 1) m g (-1) = 2 * (1 + m) + g > 0`
     whenever `-1 < m` and `0 < g` (`charPoly_odd_neg_one_pos`).
3. **Universal Unstable Real Root (`even_flip_unstable_root`):**
   Whenever `1 ≤ k` and `2 * (1 + m) < g`, `charPoly (2 * k) m g` admits an unstable real root
   `z < -1` by intermediate value theorem on `[R, -1]`.
4. **Monotonicity Break & `d = 2` Jury Witness (`flip_below_d1_iff`, `d2_jury_insufficient`):**
   Proves `2 * (1 + m) < 1 - m ↔ m < -1 / 3` and gives the exact witness `(d = 2, m = -9/10,
   g = 3/10)` satisfying `d2_jury_iff_sqrt` (`g^2 + (1+m)g + m = -39/50 < 1`) while still
   carrying an unstable real root `z < -1`.
5. **Epistemic Customs Gate (`EpistemicLedger`):**
   Certifies `charPoly_even_flip_root` in `.formal` while quarantining empirical stability
   hypotheses in `.hypothesis`.
-/

namespace NegMomFlip

/-- Characteristic polynomial `z^(d + 1) - (1 + m) * z^d + m * z^(d - 1) + g`. -/
@[expose] public def charPoly (d : ℕ) (m g z : ℝ) : ℝ :=
  z ^ (d + 1) - (1 + m) * z ^ d + m * z ^ (d - 1) + g

/-- Exact evaluation at `z = -1` for even delay `d = 2 * k` (`1 ≤ k`):
`charPoly (2 * k) m g (-1) = g - 2 * (1 + m)`. -/
public theorem charPoly_even_neg_one {k : ℕ} (hk : 1 ≤ k) (m g : ℝ) :
    charPoly (2 * k) m g (-1) = g - 2 * (1 + m) := by
  unfold charPoly
  have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have hpow0 : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  have hk_sub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hpowm : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
    rw [hk_sub, pow_add, pow_mul]
    norm_num
  rw [hpow1, hpow0, hpowm]
  ring

/-- Period-2 flip bifurcation root: for every `1 ≤ k`, `g = 2 * (1 + m)` forces
`charPoly (2 * k) m (2 * (1 + m)) (-1) = 0`, independent of `k`. -/
public theorem charPoly_even_flip_root {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    charPoly (2 * k) m (2 * (1 + m)) (-1) = 0 := by
  rw [charPoly_even_neg_one hk m (2 * (1 + m))]
  ring

/-- Exact evaluation at `z = -1` for odd delay `d = 2 * k + 1`:
`charPoly (2 * k + 1) m g (-1) = 2 * (1 + m) + g`. -/
public theorem charPoly_odd_neg_one (k : ℕ) (m g : ℝ) :
    charPoly (2 * k + 1) m g (-1) = 2 * (1 + m) + g := by
  unfold charPoly
  have hpow1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    have he : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [he, pow_mul]
    norm_num
  have hpow0 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have hpowm : (-1 : ℝ) ^ (2 * k + 1 - 1) = 1 := by
    have he : 2 * k + 1 - 1 = 2 * k := by omega
    rw [he, pow_mul]
    norm_num
  rw [hpow1, hpow0, hpowm]
  ring

/-- Odd delays admit no `z = -1` flip root for `-1 < m` and `0 < g`. -/
public theorem charPoly_odd_neg_one_pos (k : ℕ) {m g : ℝ} (hm : -1 < m) (hg : 0 < g) :
    0 < charPoly (2 * k + 1) m g (-1) := by
  rw [charPoly_odd_neg_one k m g]
  linarith

/-- The even-delay `z = -1` flip threshold `2 * (1 + m)` drops strictly below the `d = 1` gain
threshold `1 - m` if and only if `m < -1 / 3`. -/
public theorem flip_below_d1_iff (m : ℝ) :
    2 * (1 + m) < 1 - m ↔ m < -(1 : ℝ) / 3 := by
  constructor <;> intro h <;> linarith

/-- Universal unstable real root for even delay `d = 2 * k` (`1 ≤ k`): whenever `2 * (1 + m) < g`,
`charPoly (2 * k) m g` has an unstable real root `z < -1`. -/
public theorem even_flip_unstable_root {k : ℕ} (hk : 1 ≤ k) {m g : ℝ}
    (hg : 2 * (1 + m) < g) :
    ∃ z : ℝ, z < -1 ∧ charPoly (2 * k) m g z = 0 := by
  let A : ℝ := |1 + m| + |m| + |g| + 3
  let R : ℝ := -A
  have hA : 3 ≤ A := by
    dsimp [A]
    linarith [abs_nonneg (1 + m), abs_nonneg m, abs_nonneg g]
  have hR_le : R ≤ -3 := by
    dsimp [R]
    linarith
  have hR_lt : R < -1 := by linarith
  have hk_sub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hquad : 2 + |g| ≤ R ^ 2 - (1 + m) * R + m := by
    have h1 : (1 + m) * R ≤ |1 + m| * A := by
      calc
        (1 + m) * R ≤ |(1 + m) * R| := le_abs_self _
        _ = |1 + m| * |R| := abs_mul _ _
        _ = |1 + m| * A := by
            dsimp [R]
            have hA_nn : 0 ≤ A := by linarith
            rw [abs_neg, abs_of_nonneg hA_nn]
    have h2 : -m ≤ |m| := neg_le_abs m
    have hR2 : R ^ 2 = A ^ 2 := by dsimp [R]; ring
    have hA2 : A * (A - |1 + m|) = A ^ 2 - |1 + m| * A := by ring
    have hgap : |m| + |g| + 3 ≤ A - |1 + m| := by dsimp [A]; linarith
    have hnn1 : 0 ≤ |m| + |g| + 3 := by
      linarith [abs_nonneg m, abs_nonneg g]
    have hmul : 3 * (|m| + |g| + 3) ≤ A * (A - |1 + m|) :=
      mul_le_mul hA hgap hnn1 (by linarith)
    linarith [abs_nonneg m, abs_nonneg g]
  have hpow_neg : R ^ (2 * k - 1) ≤ -3 := by
    rw [hk_sub, pow_add, pow_mul, pow_one]
    have hsq_ge : (1 : ℝ) ≤ (R ^ 2) ^ (k - 1) := by
      have hRsq : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      exact one_le_pow₀ hRsq
    have hRsq_pos : 0 ≤ (R ^ 2) ^ (k - 1) := by linarith
    nlinarith
  have hfact : charPoly (2 * k) m g R =
      R ^ (2 * k - 1) * (R ^ 2 - (1 + m) * R + m) + g := by
    unfold charPoly
    let d : ℕ := 2 * k - 1
    have hpow2 : R ^ (2 * k) = R ^ d * R := by
      rw [show 2 * k = d + 1 from by omega, pow_add, pow_one]
    have hpow3 : R ^ (2 * k + 1) = R ^ d * R ^ 2 := by
      rw [show 2 * k + 1 = d + 2 from by omega, pow_add]
    change R ^ (2 * k + 1) - (1 + m) * R ^ (2 * k) + m * R ^ d + g =
      R ^ d * (R ^ 2 - (1 + m) * R + m) + g
    rw [hpow3, hpow2]
    ring
  have hR_neg : charPoly (2 * k) m g R < 0 := by
    rw [hfact]
    have hg_le : g ≤ |g| := le_abs_self g
    nlinarith [abs_nonneg g]
  have hneg1_pos : 0 < charPoly (2 * k) m g (-1) := by
    rw [charPoly_even_neg_one hk m g]
    linarith
  have hcont : ContinuousOn (charPoly (2 * k) m g) (Set.Icc R (-1)) := by
    unfold charPoly
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (charPoly (2 * k) m g R) (charPoly (2 * k) m g (-1)) :=
    ⟨le_of_lt hR_neg, le_of_lt hneg1_pos⟩
  obtain ⟨z, hzIcc, hz0⟩ :=
    intermediate_value_Icc (le_of_lt hR_lt) hcont hmem
  have hzne : z ≠ -1 := by
    intro hzeq
    rw [hzeq] at hz0
    linarith
  exact ⟨z, lt_of_le_of_ne hzIcc.2 hzne, hz0⟩

/-- Exact `d = 2` Jury-inequality insufficiency witness at `m = -9 / 10, g = 3 / 10`:
the quadratic Jury bound (`g^2 + (1 + m) g + m < 1` and `d2_jury_iff_sqrt`) holds, yet
`charPoly 2 m g (-1) = 1 / 10 > 0` and an unstable real root `z < -1` exists. -/
public theorem d2_jury_insufficient :
    let m : ℝ := -(9 : ℝ) / 10
    let g : ℝ := (3 : ℝ) / 10
    g ^ 2 + (1 + m) * g + m < 1 ∧
      g < (Real.sqrt (m ^ 2 - 2 * m + 5) - (1 + m)) / 2 ∧
      charPoly 2 m g (-1) = 1 / 10 ∧
      ∃ z : ℝ, z < -1 ∧ charPoly 2 m g z = 0 := by
  dsimp only
  have hm0 : (-1 : ℝ) < -(9 : ℝ) / 10 := by norm_num
  have hm1 : (-(9 : ℝ) / 10 : ℝ) < 1 := by norm_num
  have hg0 : (0 : ℝ) < (3 : ℝ) / 10 := by norm_num
  have hjury : ((3 : ℝ) / 10) ^ 2 + (1 + -(9 : ℝ) / 10) * ((3 : ℝ) / 10) +
      (-(9 : ℝ) / 10) < 1 := by
    norm_num
  have hsqrt := (MomDelay.d2_jury_iff_sqrt hm0 hm1 hg0).mp hjury
  have hev : charPoly 2 (-(9 : ℝ) / 10) ((3 : ℝ) / 10) (-1) = 1 / 10 := by
    have h1 := charPoly_even_neg_one (k := 1) (by decide) (-(9 : ℝ) / 10) ((3 : ℝ) / 10)
    norm_num at h1 ⊢
    exact h1
  have hroot := even_flip_unstable_root (k := 1) (by decide)
    (by norm_num : 2 * (1 + (-(9 : ℝ) / 10)) < (3 : ℝ) / 10)
  exact ⟨hjury, hsqrt, hev, hroot⟩

/-- Epistemic customs gate: the parity flip root law sits in `.formal`. -/
public theorem neg_mom_flip_formal {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    EpistemicDerivation .formal (charPoly (2 * k) m (2 * (1 + m)) (-1) = 0) :=
  EpistemicDerivation.formalProof (charPoly_even_flip_root hk m)

/-- Epistemic customs gate: an empirical negative-momentum gain excursion hypothesis lifted through
`even_flip_unstable_root` remains quarantined in `.hypothesis`. -/
public theorem empirical_flip_hyp {H : Prop} {k : ℕ} (hk : 1 ≤ k) {m g : ℝ}
    (hH : EpistemicDerivation .hypothesis H)
    (hbridge : H → 2 * (1 + m) < g) :
    EpistemicDerivation .hypothesis (∃ z : ℝ, z < -1 ∧ charPoly (2 * k) m g z = 0) :=
  EpistemicDerivation.liftHypothesis hH fun h =>
    EpistemicDerivation.formalProof (even_flip_unstable_root hk (hbridge h))

end NegMomFlip
