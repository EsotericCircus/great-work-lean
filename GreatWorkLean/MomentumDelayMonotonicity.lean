/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.ChebyshevSamplingMargin
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# General `d`-Step Momentum-Delay Edge Monotonicity (Issue #16)

Proves the general `d`-step critical gain monotonicity conjecture for the momentum-delay
recurrence `v_{t+1} = m v_t - g e_{t-d}`, `e_{t+1} = e_t + v_{t+1}` with characteristic
polynomial `P_d(λ) = λ^{d+1} - (1 + m) λ^d + m λ^{d-1} + g` across ALL `d ≥ 1` and ALL
`0 ≤ m < 1`:
1. Exact first-crossing phase equation `momDelayPhase d m θ = cos((d + 1/2)θ) - m cos((d - 1/2)θ)`:
   strictly decreasing on `[0, π / (2d + 1)]`, admitting a unique root `momDelayTheta d m` in
   `(0, π / (2d + 1)]` (strictly `< π / (2d + 1)` for `0 < m`, equal at `m = 0`).
2. Strict angle contraction `momDelayTheta d₂ m < momDelayTheta d₁ m` for `1 ≤ d₁ < d₂`.
3. Strict gain monotonicity `momDelayGain m θ₁ < momDelayGain m θ₂` on `[0, π]`.
4. **Main theorem (`momDelayEdge_strictAnti`):** `momDelayEdge d₂ m < momDelayEdge d₁ m` for all
   `1 ≤ d₁ < d₂` and `0 ≤ m < 1`, specializing at `m = 0` to `ChebSample.delayEdge d`, at `d = 1`
   to `1 - m`, giving `momDelayEdge d m < 1 - m` for `d ≥ 2`, vanishing `P_d(e^{i θ}) = 0` in `ℂ`,
   and decaying to `0` (`momDelayEdge d m ≤ 2 * (1 + m) * sin(π / (2 * (2d + 1)))`).
-/

namespace MomDelayMono

/-- First-crossing phase residual `cos ((d + 1/2) * θ) - m * cos ((d - 1/2) * θ)`. -/
@[expose] public noncomputable def momDelayPhase (d : ℕ) (m θ : ℝ) : ℝ :=
  Real.cos (((d : ℝ) + 1 / 2) * θ) - m * Real.cos (((d : ℝ) - 1 / 2) * θ)

/-- Critical gain magnitude `2 * sin (θ / 2) * √(1 - 2 * m * cos θ + m^2)`. -/
@[expose] public noncomputable def momDelayGain (m θ : ℝ) : ℝ :=
  2 * Real.sin (θ / 2) * Real.sqrt (1 - 2 * m * Real.cos θ + m ^ 2)

/-- Classical `m = 0` critical angle upper bound `π / (2d + 1)`. -/
@[expose] public noncomputable def momDelayEdgeBound (d : ℕ) : ℝ :=
  Real.pi / (2 * (d : ℝ) + 1)

private lemma momDelayEdgeBound_pos (d : ℕ) : 0 < momDelayEdgeBound d := by
  unfold momDelayEdgeBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  exact div_pos hpi hd

private lemma momDelayEdgeBound_strictAnti {d₁ d₂ : ℕ} (hlt : d₁ < d₂) :
    momDelayEdgeBound d₂ < momDelayEdgeBound d₁ := by
  unfold momDelayEdgeBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd : (d₁ : ℝ) < d₂ := by exact_mod_cast hlt
  have hden1 : (0 : ℝ) < 2 * (d₁ : ℝ) + 1 := by positivity
  have hden_lt : 2 * (d₁ : ℝ) + 1 < 2 * (d₂ : ℝ) + 1 := by linarith
  exact div_lt_div_of_pos_left hpi hden1 hden_lt

private lemma momDelayEdgeBound_le_pi_div_three {d : ℕ} (hd : 1 ≤ d) :
    momDelayEdgeBound d ≤ Real.pi / 3 := by
  unfold momDelayEdgeBound
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_le_div_of_nonneg_left hpi (by norm_num) (by linarith)

/-- `cos x - cos y = 2 * sin ((x + y) / 2) * sin ((y - x) / 2)`. -/
private lemma cos_sub_cos_pos_form (x y : ℝ) :
    Real.cos x - Real.cos y = 2 * Real.sin ((x + y) / 2) * Real.sin ((y - x) / 2) := by
  rw [Real.cos_sub_cos]
  have hneg : (x - y) / 2 = -((y - x) / 2) := by ring
  rw [hneg, Real.sin_neg]
  ring

/-- `momDelayPhase d m` is strictly decreasing on `[0, π / (2d + 1)]` for `1 ≤ d`, `0 ≤ m < 1`. -/
public theorem momDelayPhase_strictAnti {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m < 1) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (hlt : θ₁ < θ₂)
    (hhi : θ₂ ≤ momDelayEdgeBound d) :
    momDelayPhase d m θ₂ < momDelayPhase d m θ₁ := by
  unfold momDelayPhase
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := (d : ℝ) + 1 / 2
  set b : ℝ := (d : ℝ) - 1 / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [a, b]; linarith
  have ha_mul : a * momDelayEdgeBound d = Real.pi / 2 := by
    unfold momDelayEdgeBound
    dsimp [a]
    have hden : 2 * (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  set s : ℝ := (θ₁ + θ₂) / 2
  set δ : ℝ := (θ₂ - θ₁) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt : s < momDelayEdgeBound d := by dsimp [s]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < momDelayEdgeBound d := by dsimp [δ]; linarith
  have has_lt : a * s < Real.pi / 2 := by
    have : a * s < a * momDelayEdgeBound d := mul_lt_mul_of_pos_left hs_lt (by linarith)
    linarith [ha_mul]
  have haδ_lt : a * δ < Real.pi / 2 := by
    have : a * δ < a * momDelayEdgeBound d := mul_lt_mul_of_pos_left hδ_lt (by linarith)
    linarith [ha_mul]
  have hbs_pos : 0 < b * s := mul_pos hb_pos hs_pos
  have hbδ_pos : 0 < b * δ := mul_pos hb_pos hδ_pos
  have hbs_lt : b * s < a * s := mul_lt_mul_of_pos_right hba hs_pos
  have hbδ_lt : b * δ < a * δ := mul_lt_mul_of_pos_right hba hδ_pos
  have hpi2 : -(Real.pi / 2) ≤ 0 := by linarith [Real.pi_pos]
  have hsin_s : Real.sin (b * s) < Real.sin (a * s) :=
    Real.strictMonoOn_sin
      ⟨le_trans hpi2 (le_of_lt hbs_pos), le_of_lt (lt_trans hbs_lt has_lt)⟩
      ⟨le_trans hpi2 (le_of_lt (lt_trans hbs_pos hbs_lt)), le_of_lt has_lt⟩
      hbs_lt
  have hsin_δ : Real.sin (b * δ) < Real.sin (a * δ) :=
    Real.strictMonoOn_sin
      ⟨le_trans hpi2 (le_of_lt hbδ_pos), le_of_lt (lt_trans hbδ_lt haδ_lt)⟩
      ⟨le_trans hpi2 (le_of_lt (lt_trans hbδ_pos hbδ_lt)), le_of_lt haδ_lt⟩
      hbδ_lt
  have hsin_bs_pos : 0 < Real.sin (b * s) :=
    Real.sin_pos_of_pos_of_lt_pi hbs_pos (by linarith [Real.pi_pos])
  have hsin_bδ_pos : 0 < Real.sin (b * δ) :=
    Real.sin_pos_of_pos_of_lt_pi hbδ_pos (by linarith [Real.pi_pos])
  have hsin_as_pos : 0 < Real.sin (a * s) := lt_trans hsin_bs_pos hsin_s
  have hsin_aδ_pos : 0 < Real.sin (a * δ) := lt_trans hsin_bδ_pos hsin_δ
  have hprod_b :
      Real.sin (b * s) * Real.sin (b * δ) < Real.sin (a * s) * Real.sin (a * δ) := by
    have h1 : Real.sin (b * s) * Real.sin (b * δ) ≤ Real.sin (a * s) * Real.sin (b * δ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hsin_s) (le_of_lt hsin_bδ_pos)
    have h2 : Real.sin (a * s) * Real.sin (b * δ) < Real.sin (a * s) * Real.sin (a * δ) :=
      mul_lt_mul_of_pos_left hsin_δ hsin_as_pos
    exact lt_of_le_of_lt h1 h2
  have hm_prod :
      m * (2 * Real.sin (b * s) * Real.sin (b * δ)) <
        2 * Real.sin (a * s) * Real.sin (a * δ) := by
    have hmul :
        m * (2 * Real.sin (b * s) * Real.sin (b * δ)) ≤
          m * (2 * Real.sin (a * s) * Real.sin (a * δ)) := by
      nlinarith
    have hlt_a :
        m * (2 * Real.sin (a * s) * Real.sin (a * δ)) <
          2 * Real.sin (a * s) * Real.sin (a * δ) := by
      have hp : 0 < 2 * Real.sin (a * s) * Real.sin (a * δ) := by positivity
      nlinarith
    exact lt_of_le_of_lt hmul hlt_a
  have hdiff_a :
      Real.cos (a * θ₁) - Real.cos (a * θ₂) = 2 * Real.sin (a * s) * Real.sin (a * δ) := by
    rw [cos_sub_cos_pos_form]
    have hs_eq : (a * θ₁ + a * θ₂) / 2 = a * s := by dsimp [s]; ring
    have hδ_eq : (a * θ₂ - a * θ₁) / 2 = a * δ := by dsimp [δ]; ring
    rw [hs_eq, hδ_eq]
  have hdiff_b :
      Real.cos (b * θ₁) - Real.cos (b * θ₂) = 2 * Real.sin (b * s) * Real.sin (b * δ) := by
    rw [cos_sub_cos_pos_form]
    have hs_eq : (b * θ₁ + b * θ₂) / 2 = b * s := by dsimp [s]; ring
    have hδ_eq : (b * θ₂ - b * θ₁) / 2 = b * δ := by dsimp [δ]; ring
    rw [hs_eq, hδ_eq]
  have hrearr :
      (Real.cos (a * θ₁) - m * Real.cos (b * θ₁)) -
          (Real.cos (a * θ₂) - m * Real.cos (b * θ₂)) =
        (Real.cos (a * θ₁) - Real.cos (a * θ₂)) -
          m * (Real.cos (b * θ₁) - Real.cos (b * θ₂)) := by
    ring
  change Real.cos (a * θ₂) - m * Real.cos (b * θ₂) <
    Real.cos (a * θ₁) - m * Real.cos (b * θ₁)
  rw [← sub_pos, hrearr, hdiff_a, hdiff_b]
  linarith

@[simp]
public theorem momDelayPhase_zero (d : ℕ) (m : ℝ) :
    momDelayPhase d m 0 = 1 - m := by
  unfold momDelayPhase
  simp

private theorem momDelayPhase_at_bound {d : ℕ} (hd : 1 ≤ d) (m : ℝ) :
    momDelayPhase d m (momDelayEdgeBound d) =
      -m * Real.cos (((d : ℝ) - 1 / 2) * momDelayEdgeBound d) := by
  unfold momDelayPhase momDelayEdgeBound
  have hden : 2 * (d : ℝ) + 1 ≠ 0 := by positivity
  have hpi2 : ((d : ℝ) + 1 / 2) * (Real.pi / (2 * (d : ℝ) + 1)) = Real.pi / 2 := by
    field_simp [hden]
  rw [hpi2, Real.cos_pi_div_two]
  ring

private lemma cos_sub_bound_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < Real.cos (((d : ℝ) - 1 / 2) * momDelayEdgeBound d) := by
  unfold momDelayEdgeBound
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * (d : ℝ) + 1 := by positivity
  have hlo : -(Real.pi / 2) < ((d : ℝ) - 1 / 2) * (Real.pi / (2 * (d : ℝ) + 1)) := by
    have hp : 0 < ((d : ℝ) - 1 / 2) * (Real.pi / (2 * (d : ℝ) + 1)) := by
      exact mul_pos (by linarith) (div_pos hpi hden)
    linarith
  have hhi : ((d : ℝ) - 1 / 2) * (Real.pi / (2 * (d : ℝ) + 1)) < Real.pi / 2 := by
    have hratio : ((d : ℝ) - 1 / 2) / (2 * (d : ℝ) + 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden (by norm_num)]
      linarith
    have hmul :
        (((d : ℝ) - 1 / 2) / (2 * (d : ℝ) + 1)) * Real.pi < (1 / 2) * Real.pi :=
      mul_lt_mul_of_pos_right hratio hpi
    linarith [show ((d : ℝ) - 1 / 2) * (Real.pi / (2 * (d : ℝ) + 1)) =
      (((d : ℝ) - 1 / 2) / (2 * (d : ℝ) + 1)) * Real.pi by ring]
  exact Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩

/-- Existence and uniqueness of the first unit-circle crossing angle in `(0, π / (2d + 1)]`. -/
public theorem momDelayPhase_unique_root {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m < 1) :
    ∃! θ, 0 < θ ∧ θ ≤ momDelayEdgeBound d ∧ momDelayPhase d m θ = 0 := by
  have hcont : Continuous (fun θ => momDelayPhase d m θ) := by
    unfold momDelayPhase
    fun_prop
  have hle0 : (0 : ℝ) ≤ momDelayEdgeBound d := le_of_lt (momDelayEdgeBound_pos d)
  have h0_pos : 0 < momDelayPhase d m 0 := by rw [momDelayPhase_zero]; linarith
  have hhi_nonpos : momDelayPhase d m (momDelayEdgeBound d) ≤ 0 := by
    rw [momDelayPhase_at_bound hd m]
    have hc := le_of_lt (cos_sub_bound_pos hd)
    nlinarith
  have hivt : (0 : ℝ) ∈ Set.Icc (momDelayPhase d m (momDelayEdgeBound d)) (momDelayPhase d m 0) :=
    ⟨hhi_nonpos, le_of_lt h0_pos⟩
  obtain ⟨θ, hmem, hroot⟩ :=
    intermediate_value_Icc' hle0 hcont.continuousOn hivt
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le hmem.1 with hzero | hlt
    · dsimp only at hroot
      rw [← hzero, momDelayPhase_zero] at hroot
      linarith
    · exact hlt
  refine ⟨θ, ⟨hθ_pos, hmem.2, hroot⟩, ?_⟩
  intro θ' ⟨hθ'0, hθ'hi, hθ'root⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := momDelayPhase_strictAnti hd hm0 hm1 (le_of_lt hθ'0) hlt hmem.2
    linarith
  · have := momDelayPhase_strictAnti hd hm0 hm1 (le_of_lt hθ_pos) hgt hθ'hi
    linarith

/-- Unique first-crossing phase angle `θ_d^*(m) ∈ (0, π / (2d + 1)]`. -/
@[expose] public noncomputable def momDelayTheta (d : ℕ) (m : ℝ) : ℝ :=
  if h : 1 ≤ d ∧ 0 ≤ m ∧ m < 1 then
    Classical.choose (momDelayPhase_unique_root h.1 h.2.1 h.2.2)
  else 0

/-- Critical stability gain `g_d^*(m) = momDelayGain m (momDelayTheta d m)`. -/
@[expose] public noncomputable def momDelayEdge (d : ℕ) (m : ℝ) : ℝ :=
  momDelayGain m (momDelayTheta d m)

/-- Specification of `momDelayTheta d m`: `0 < θ ≤ π / (2d + 1)` and `momDelayPhase d m θ = 0`. -/
public theorem momDelayTheta_spec {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    0 < momDelayTheta d m ∧
      momDelayTheta d m ≤ momDelayEdgeBound d ∧
      momDelayPhase d m (momDelayTheta d m) = 0 := by
  have h : 1 ≤ d ∧ 0 ≤ m ∧ m < 1 := ⟨hd, hm0, hm1⟩
  unfold momDelayTheta
  split_ifs
  exact (Classical.choose_spec (momDelayPhase_unique_root hd hm0 hm1)).1

/-- Any `θ ∈ (0, π / (2d + 1)]` solving `momDelayPhase d m θ = 0` equals `momDelayTheta d m`. -/
public theorem momDelayTheta_eq_of_root {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    {θ : ℝ} (hpos : 0 < θ) (hhi : θ ≤ momDelayEdgeBound d) (hroot : momDelayPhase d m θ = 0) :
    momDelayTheta d m = θ := by
  have hspec := momDelayTheta_spec hd hm0 hm1
  exact (momDelayPhase_unique_root hd hm0 hm1).unique hspec ⟨hpos, hhi, hroot⟩

/-- For positive momentum `0 < m < 1`, the root lies strictly inside `(0, π / (2d + 1))`. -/
public theorem momDelayTheta_lt_bound {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 < m)
    (hm1 : m < 1) :
    momDelayTheta d m < momDelayEdgeBound d := by
  have hspec := momDelayTheta_spec hd (le_of_lt hm0) hm1
  rcases eq_or_lt_of_le hspec.2.1 with heq | hlt
  · exfalso
    have hval := hspec.2.2
    rw [heq, momDelayPhase_at_bound hd m] at hval
    have hc := cos_sub_bound_pos hd
    nlinarith
  · exact hlt

/-- At `m = 0`, `momDelayTheta d 0 = π / (2d + 1)`. -/
public theorem momDelayTheta_m0 {d : ℕ} (hd : 1 ≤ d) :
    momDelayTheta d 0 = momDelayEdgeBound d := by
  apply momDelayTheta_eq_of_root hd le_rfl (by norm_num) (momDelayEdgeBound_pos d) le_rfl
  rw [momDelayPhase_at_bound hd 0]
  ring

/-- Helper: one-step strict angle contraction `momDelayTheta (d + 1) m < momDelayTheta d m`. -/
private lemma momDelayTheta_step_lt {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    momDelayTheta (d + 1) m < momDelayTheta d m := by
  have hd1 : 1 ≤ d + 1 := Nat.le_add_left 1 d
  have hspec1 := momDelayTheta_spec hd hm0 hm1
  have hspec2 := momDelayTheta_spec hd1 hm0 hm1
  set θ₁ := momDelayTheta d m
  set θ₂ := momDelayTheta (d + 1) m
  by_cases hcmp : momDelayEdgeBound (d + 1) ≤ θ₁
  · rcases eq_or_lt_of_le hcmp with heq | hlt
    · rcases eq_or_lt_of_le hm0 with hm_zero | hm_pos
      · subst hm_zero
        dsimp [θ₁] at heq
        rw [momDelayTheta_m0 hd] at heq
        have hstrict := momDelayEdgeBound_strictAnti (Nat.lt_succ_self d)
        linarith
      · have hlt2 := momDelayTheta_lt_bound hd1 hm_pos hm1
        linarith
    · exact lt_of_le_of_lt hspec2.2.1 hlt
  · push Not at hcmp
    have hd_cast1 : ((↑(d + 1) : ℝ)) = (d : ℝ) + 1 := by push_cast; ring
    have hphase_diff :
        momDelayPhase d m θ₁ - momDelayPhase (d + 1) m θ₁ =
          2 * Real.sin (θ₁ / 2) *
            (Real.sin (((d : ℝ) + 1) * θ₁) - m * Real.sin ((d : ℝ) * θ₁)) := by
      unfold momDelayPhase
      rw [hd_cast1]
      have ha :
          Real.cos (((d : ℝ) + 1 / 2) * θ₁) - Real.cos (((d : ℝ) + 1 + 1 / 2) * θ₁) =
            2 * Real.sin (θ₁ / 2) * Real.sin (((d : ℝ) + 1) * θ₁) := by
        rw [cos_sub_cos_pos_form]
        have hs : ((((d : ℝ) + 1 / 2) * θ₁ + ((d : ℝ) + 1 + 1 / 2) * θ₁) / 2) =
            ((d : ℝ) + 1) * θ₁ := by ring
        have hd_eq : ((((d : ℝ) + 1 + 1 / 2) * θ₁ - ((d : ℝ) + 1 / 2) * θ₁) / 2) =
            θ₁ / 2 := by ring
        rw [hs, hd_eq]; ring
      have hb :
          Real.cos (((d : ℝ) - 1 / 2) * θ₁) - Real.cos (((d : ℝ) + 1 - 1 / 2) * θ₁) =
            2 * Real.sin (θ₁ / 2) * Real.sin ((d : ℝ) * θ₁) := by
        rw [cos_sub_cos_pos_form]
        have hs : ((((d : ℝ) - 1 / 2) * θ₁ + ((d : ℝ) + 1 - 1 / 2) * θ₁) / 2) =
            (d : ℝ) * θ₁ := by ring
        have hd_eq : ((((d : ℝ) + 1 - 1 / 2) * θ₁ - ((d : ℝ) - 1 / 2) * θ₁) / 2) =
            θ₁ / 2 := by ring
        rw [hs, hd_eq]; ring
      have hsplit :
          (Real.cos (((d : ℝ) + 1 / 2) * θ₁) - m * Real.cos (((d : ℝ) - 1 / 2) * θ₁)) -
              (Real.cos (((d : ℝ) + 1 + 1 / 2) * θ₁) -
                m * Real.cos (((d : ℝ) + 1 - 1 / 2) * θ₁)) =
            (Real.cos (((d : ℝ) + 1 / 2) * θ₁) - Real.cos (((d : ℝ) + 1 + 1 / 2) * θ₁)) -
              m * (Real.cos (((d : ℝ) - 1 / 2) * θ₁) -
                Real.cos (((d : ℝ) + 1 - 1 / 2) * θ₁)) := by
        ring
      rw [hsplit, ha, hb]
      ring
    have hθ₁_pos : 0 < θ₁ := hspec1.1
    have hθ₁_lt_pi : θ₁ < Real.pi / 2 := by
      have hb3 := momDelayEdgeBound_le_pi_div_three hd
      linarith [hspec1.2.1, Real.pi_pos]
    have hsin_half_pos : 0 < Real.sin (θ₁ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hden_pos : (0 : ℝ) < 2 * (↑(d + 1) : ℝ) + 1 := by positivity
    have hd_mul_lt : ((d : ℝ) + 1) * θ₁ < Real.pi / 2 := by
      have hmul :
          ((d : ℝ) + 1) * θ₁ < ((d : ℝ) + 1) * momDelayEdgeBound (d + 1) :=
        mul_lt_mul_of_pos_left hcmp (by positivity)
      have hbd : ((d : ℝ) + 1) * momDelayEdgeBound (d + 1) < Real.pi / 2 := by
        unfold momDelayEdgeBound
        have hratio : ((d : ℝ) + 1) / (2 * (↑(d + 1) : ℝ) + 1) < 1 / 2 := by
          rw [div_lt_div_iff₀ hden_pos (by norm_num)]
          push_cast
          linarith
        have hpi := Real.pi_pos
        have hm2 := mul_lt_mul_of_pos_right hratio hpi
        linarith [show ((d : ℝ) + 1) * (Real.pi / (2 * (↑(d + 1) : ℝ) + 1)) =
          (((d : ℝ) + 1) / (2 * (↑(d + 1) : ℝ) + 1)) * Real.pi by ring]
      exact lt_trans hmul hbd
    have hd_pos : 0 < (d : ℝ) * θ₁ := mul_pos (by exact_mod_cast hd) hθ₁_pos
    have hd_lt_d1 : (d : ℝ) * θ₁ < ((d : ℝ) + 1) * θ₁ := by nlinarith
    have hpi2 : -(Real.pi / 2) ≤ 0 := by linarith [Real.pi_pos]
    have hsin_lt : Real.sin ((d : ℝ) * θ₁) < Real.sin (((d : ℝ) + 1) * θ₁) :=
      Real.strictMonoOn_sin
        ⟨le_trans hpi2 (le_of_lt hd_pos), le_of_lt (lt_trans hd_lt_d1 hd_mul_lt)⟩
        ⟨le_trans hpi2 (le_of_lt (lt_trans hd_pos hd_lt_d1)), le_of_lt hd_mul_lt⟩
        hd_lt_d1
    have hsin_d_pos : 0 < Real.sin ((d : ℝ) * θ₁) :=
      Real.sin_pos_of_pos_of_lt_pi hd_pos (by linarith [Real.pi_pos])
    have hsin_d1_pos : 0 < Real.sin (((d : ℝ) + 1) * θ₁) := lt_trans hsin_d_pos hsin_lt
    have hsin_gap : m * Real.sin ((d : ℝ) * θ₁) < Real.sin (((d : ℝ) + 1) * θ₁) := by
      have hm_le : m * Real.sin ((d : ℝ) * θ₁) ≤ m * Real.sin (((d : ℝ) + 1) * θ₁) :=
        mul_le_mul_of_nonneg_left (le_of_lt hsin_lt) hm0
      have hm_lt : m * Real.sin (((d : ℝ) + 1) * θ₁) < Real.sin (((d : ℝ) + 1) * θ₁) := by
        nlinarith
      exact lt_of_le_of_lt hm_le hm_lt
    have hnext_neg : momDelayPhase (d + 1) m θ₁ < 0 := by
      have hdiff_pos : 0 < momDelayPhase d m θ₁ - momDelayPhase (d + 1) m θ₁ := by
        rw [hphase_diff]
        exact mul_pos (by linarith) (by linarith)
      linarith [hspec1.2.2]
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hlt
    · rw [heq] at hnext_neg
      linarith [hspec2.2.2]
    · have hmono :=
        momDelayPhase_strictAnti hd1 hm0 hm1 (le_of_lt hspec1.1) hlt hspec2.2.1
      linarith [hspec2.2.2]

/-- General strict angle contraction:
`momDelayTheta d₂ m < momDelayTheta d₁ m` for `1 ≤ d₁ < d₂`. -/
public theorem momDelayTheta_strictAnti {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) :
    momDelayTheta d₂ m < momDelayTheta d₁ m := by
  induction d₂, hlt using Nat.le_induction with
  | base => exact momDelayTheta_step_lt hd₁ hm0 hm1
  | succ k hle ih =>
    have hk : 1 ≤ k := le_trans hd₁ (Nat.le_of_lt hle)
    exact lt_trans (momDelayTheta_step_lt hk hm0 hm1) ih

/-- Radical identity `1 - 2 m cos θ + m^2 = (1 - m)^2 + 4 m sin(θ / 2)^2`. -/
private lemma gain_radicand_eq (m θ : ℝ) :
    1 - 2 * m * Real.cos θ + m ^ 2 = (1 - m) ^ 2 + 4 * m * Real.sin (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [hcos]
  ring

/-- `momDelayGain m` is strictly increasing on `[0, π]` for all `0 ≤ m < 1`. -/
public theorem momDelayGain_strictMono {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) {θ₁ θ₂ : ℝ}
    (h0 : 0 ≤ θ₁) (hlt : θ₁ < θ₂) (hpi : θ₂ ≤ Real.pi) :
    momDelayGain m θ₁ < momDelayGain m θ₂ := by
  unfold momDelayGain
  have hpi2 : -(Real.pi / 2) ≤ 0 := by linarith [Real.pi_pos]
  have hsin_lt : Real.sin (θ₁ / 2) < Real.sin (θ₂ / 2) :=
    Real.strictMonoOn_sin
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
      (by linarith)
  have hsin1_nonneg : 0 ≤ Real.sin (θ₁ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin2_pos : 0 < Real.sin (θ₂ / 2) := lt_of_le_of_lt hsin1_nonneg hsin_lt
  have hsq_le : Real.sin (θ₁ / 2) ^ 2 ≤ Real.sin (θ₂ / 2) ^ 2 := by
    nlinarith
  have hrad1_pos : 0 < 1 - 2 * m * Real.cos θ₁ + m ^ 2 := by
    rw [gain_radicand_eq]
    have h1m : 0 < (1 - m) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have h4m : 0 ≤ 4 * m * Real.sin (θ₁ / 2) ^ 2 := by positivity
    linarith
  have hrad_le : 1 - 2 * m * Real.cos θ₁ + m ^ 2 ≤ 1 - 2 * m * Real.cos θ₂ + m ^ 2 := by
    rw [gain_radicand_eq, gain_radicand_eq]
    nlinarith
  have hsqrt1_pos : 0 < Real.sqrt (1 - 2 * m * Real.cos θ₁ + m ^ 2) :=
    Real.sqrt_pos.mpr hrad1_pos
  have hsqrt_le :
      Real.sqrt (1 - 2 * m * Real.cos θ₁ + m ^ 2) ≤
        Real.sqrt (1 - 2 * m * Real.cos θ₂ + m ^ 2) :=
    Real.sqrt_le_sqrt hrad_le
  have hstep1 :
      2 * Real.sin (θ₁ / 2) * Real.sqrt (1 - 2 * m * Real.cos θ₁ + m ^ 2) <
        2 * Real.sin (θ₂ / 2) * Real.sqrt (1 - 2 * m * Real.cos θ₁ + m ^ 2) :=
    mul_lt_mul_of_pos_right (by linarith) hsqrt1_pos
  have hstep2 :
      2 * Real.sin (θ₂ / 2) * Real.sqrt (1 - 2 * m * Real.cos θ₁ + m ^ 2) ≤
        2 * Real.sin (θ₂ / 2) * Real.sqrt (1 - 2 * m * Real.cos θ₂ + m ^ 2) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
  exact lt_of_lt_of_le hstep1 hstep2

/-- **Main Issue #16 theorem:** for ALL `0 ≤ m < 1` and ALL `1 ≤ d₁ < d₂`, the critical stability
gain `momDelayEdge d m` decreases strictly in `d`. -/
public theorem momDelayEdge_strictAnti {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) :
    momDelayEdge d₂ m < momDelayEdge d₁ m := by
  unfold momDelayEdge
  have hd₂ : 1 ≤ d₂ := le_trans hd₁ (Nat.le_of_lt hlt)
  have h1 := momDelayTheta_spec hd₁ hm0 hm1
  have h2 := momDelayTheta_spec hd₂ hm0 hm1
  have hθ_lt := momDelayTheta_strictAnti hd₁ hlt hm0 hm1
  have hθ₁_pi : momDelayTheta d₁ m ≤ Real.pi := by
    have hb := momDelayEdgeBound_le_pi_div_three hd₁
    linarith [h1.2.1, Real.pi_pos]
  exact momDelayGain_strictMono hm0 hm1 (le_of_lt h2.1) hθ_lt hθ₁_pi

/-- Specialization at `m = 0`: `momDelayEdge d 0` equals `ChebSample.delayEdge d`. -/
public theorem momDelayEdge_m0 {d : ℕ} (hd : 1 ≤ d) :
    momDelayEdge d 0 = ChebSample.delayEdge d := by
  unfold momDelayEdge ChebSample.delayEdge momDelayGain
  rw [momDelayTheta_m0 hd]
  unfold momDelayEdgeBound
  have hdiv : Real.pi / (2 * (d : ℝ) + 1) / 2 = Real.pi / (2 * (2 * (d : ℝ) + 1)) := by
    field_simp
  rw [hdiv]
  simp

/-- At `d = 1`, `momDelayEdge 1 m = 1 - m` for all `0 ≤ m < 1`. -/
public theorem momDelayEdge_d1 {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    momDelayEdge 1 m = 1 - m := by
  have hspec := momDelayTheta_spec le_rfl hm0 hm1
  set θ := momDelayTheta 1 m
  have hphase := hspec.2.2
  unfold momDelayPhase at hphase
  have ha : ((1 : ℕ) : ℝ) + 1 / 2 = 3 * (1 / 2 : ℝ) := by norm_num
  have hb : ((1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) := by norm_num
  rw [ha, hb] at hphase
  have hcos3 : Real.cos (3 * (1 / 2 : ℝ) * θ) =
      Real.cos (θ / 2) * (2 * Real.cos θ - 1) := by
    have h1 : 3 * (1 / 2 : ℝ) * θ = θ / 2 + θ := by ring
    rw [h1, Real.cos_add]
    have hsin : Real.sin (θ / 2) * Real.sin θ =
        Real.cos (θ / 2) * (1 - Real.cos θ) := by
      have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
      have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have hc2 := Real.cos_two_mul (θ / 2)
        have h2t : 2 * (θ / 2) = θ := by ring
        rw [h2t] at hc2
        have hid := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      rw [hs, hc]
      ring
    linarith
  have hhalf_pos : 0 < Real.cos (θ / 2) := by
    have hbd := momDelayEdgeBound_le_pi_div_three le_rfl
    have hθ_lo : -(Real.pi / 2) < θ / 2 := by linarith [hspec.1, Real.pi_pos]
    have hθ_hi : θ / 2 < Real.pi / 2 := by linarith [hspec.2.1, Real.pi_pos]
    exact Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have hfac : Real.cos (θ / 2) * (2 * Real.cos θ - 1 - m) = 0 := by
    have : Real.cos (θ / 2) * (2 * Real.cos θ - 1) - m * Real.cos (1 / 2 * θ) =
        Real.cos (θ / 2) * (2 * Real.cos θ - 1 - m) := by
      rw [show (1 / 2 : ℝ) * θ = θ / 2 by ring]
      ring
    linarith
  have hcosθ : Real.cos θ = (1 + m) / 2 := by
    rcases mul_eq_zero.mp hfac with hc0 | hlin
    · linarith
    · linarith
  have hsin_sq : Real.sin (θ / 2) ^ 2 = (1 - m) / 4 := by
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2t : 2 * (θ / 2) = θ := by ring
      rw [h2t] at h
      have hid := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) := by
    have hbd := momDelayEdgeBound_le_pi_div_three le_rfl
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hspec.1])
      (by linarith [hspec.2.1, Real.pi_pos])
  have hrad : 1 - 2 * m * Real.cos θ + m ^ 2 = 1 - m := by
    rw [hcosθ]; ring
  unfold momDelayEdge momDelayGain
  change 2 * Real.sin (θ / 2) * Real.sqrt (1 - 2 * m * Real.cos θ + m ^ 2) = 1 - m
  rw [hrad]
  have hsqrt_sin : Real.sin (θ / 2) = Real.sqrt ((1 - m) / 4) := by
    rw [← hsin_sq, Real.sqrt_sq hsin_nonneg]
  have h4 : 2 * Real.sin (θ / 2) = Real.sqrt (1 - m) := by
    rw [hsqrt_sin]
    calc
      2 * Real.sqrt ((1 - m) / 4)
          = Real.sqrt (2 ^ 2) * Real.sqrt ((1 - m) / 4) := by rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * ((1 - m) / 4)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (1 - m) := by congr 1; ring
  rw [h4, Real.mul_self_sqrt (by linarith)]

/-- For every `d ≥ 2` and `0 ≤ m < 1`, the stability gain obeys `momDelayEdge d m < 1 - m`. -/
public theorem momDelayEdge_lt_one_sub_m {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m < 1) :
    momDelayEdge d m < 1 - m := by
  have hlt := momDelayEdge_strictAnti le_rfl (by omega : 1 < d) hm0 hm1
  rwa [momDelayEdge_d1 hm0 hm1] at hlt

/-- Explicit upper bound `momDelayEdge d m ≤ 2 * (1 + m) * sin (π / (2 * (2d + 1)))`, showing
`O(1 / d)` collapse to `0` as delay `d` grows. -/
public theorem momDelayEdge_upper_bound {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m < 1) :
    momDelayEdge d m ≤ 2 * (1 + m) * Real.sin (Real.pi / (2 * (2 * (d : ℝ) + 1))) := by
  have hspec := momDelayTheta_spec hd hm0 hm1
  unfold momDelayEdge
  have hgain_le : momDelayGain m (momDelayTheta d m) ≤ momDelayGain m (momDelayEdgeBound d) := by
    rcases eq_or_lt_of_le hspec.2.1 with heq | hlt
    · rw [heq]
    · have hpi : momDelayEdgeBound d ≤ Real.pi := by
        have hb := momDelayEdgeBound_le_pi_div_three hd
        linarith [Real.pi_pos]
      exact le_of_lt (momDelayGain_strictMono hm0 hm1 (le_of_lt hspec.1) hlt hpi)
  refine le_trans hgain_le ?_
  unfold momDelayGain momDelayEdgeBound
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (2 * (d : ℝ) + 1) / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have := Real.pi_pos; positivity
    · have hden : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
      have hdiv : Real.pi / (2 * (d : ℝ) + 1) / 2 ≤ Real.pi / 2 := by
        have : Real.pi / (2 * (d : ℝ) + 1) ≤ Real.pi :=
          div_le_self (le_of_lt Real.pi_pos) (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
        linarith
      linarith [Real.pi_pos]
  have hrad_le :
      Real.sqrt (1 - 2 * m * Real.cos (Real.pi / (2 * (d : ℝ) + 1)) + m ^ 2) ≤ 1 + m := by
    have hcos_ge : -1 ≤ Real.cos (Real.pi / (2 * (d : ℝ) + 1)) := Real.neg_one_le_cos _
    have hle : 1 - 2 * m * Real.cos (Real.pi / (2 * (d : ℝ) + 1)) + m ^ 2 ≤ (1 + m) ^ 2 := by
      nlinarith
    calc
      Real.sqrt (1 - 2 * m * Real.cos (Real.pi / (2 * (d : ℝ) + 1)) + m ^ 2)
          ≤ Real.sqrt ((1 + m) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 + m := Real.sqrt_sq (by linarith)
  have harg : Real.pi / (2 * (d : ℝ) + 1) / 2 = Real.pi / (2 * (2 * (d : ℝ) + 1)) := by
    field_simp
  rw [harg] at hsin_nonneg ⊢
  nlinarith

/-- Characteristic root certificate: at `θ = momDelayTheta d m` and `g = momDelayEdge d m`,
`z = e^{i θ}` satisfies `z^{d+1} - (1 + m) z^d + m z^{d-1} + g = 0` in `ℂ` with `0 < g`. -/
public theorem momDelayEdge_char_poly_zero {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m < 1) :
    let θ := momDelayTheta d m
    let g := momDelayEdge d m
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    0 < g ∧ z ^ (d + 1) - ((1 + m : ℝ) : ℂ) * z ^ d + (m : ℂ) * z ^ (d - 1) + (g : ℂ) = 0 := by
  intro θ g z
  have hspec := momDelayTheta_spec hd hm0 hm1
  have hθ_pos : 0 < θ := hspec.1
  have hθ_le : θ ≤ momDelayEdgeBound d := hspec.2.1
  have hphase : momDelayPhase d m θ = 0 := hspec.2.2
  have hbd_pi3 := momDelayEdgeBound_le_pi_div_three hd
  have hθ_pi : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hrad_pos : 0 < 1 - 2 * m * Real.cos θ + m ^ 2 := by
    rw [gain_radicand_eq]
    have h1m : 0 < (1 - m) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have h4m : 0 ≤ 4 * m * Real.sin (θ / 2) ^ 2 := by positivity
    linarith
  have hg_pos : 0 < g := by
    change 0 < momDelayGain m θ
    unfold momDelayGain
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr hrad_pos)
  refine ⟨hg_pos, ?_⟩
  have hpow : ∀ k : ℕ, z ^ k = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    intro k
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow_re : ∀ k : ℕ, (z ^ k).re = Real.cos ((k : ℝ) * θ) := by
    intro k
    rw [hpow k, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpow_im : ∀ k : ℕ, (z ^ k).im = Real.sin ((k : ℝ) * θ) := by
    intro k
    rw [hpow k, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  set S : ℝ := Real.sin (((d : ℝ) + 1 / 2) * θ) - m * Real.sin (((d : ℝ) - 1 / 2) * θ)
  have hS_sq : S ^ 2 + momDelayPhase d m θ ^ 2 = 1 - 2 * m * Real.cos θ + m ^ 2 := by
    unfold momDelayPhase
    dsimp [S]
    have hsub : (((d : ℝ) + 1 / 2) * θ) - (((d : ℝ) - 1 / 2) * θ) = θ := by ring
    have h1 := Real.sin_sq_add_cos_sq (((d : ℝ) + 1 / 2) * θ)
    have h2 := Real.sin_sq_add_cos_sq (((d : ℝ) - 1 / 2) * θ)
    have hcos := Real.cos_sub (((d : ℝ) + 1 / 2) * θ) (((d : ℝ) - 1 / 2) * θ)
    rw [hsub] at hcos
    nlinarith
  have hS_pos : 0 < S := by
    dsimp [S]
    have ha_le : ((d : ℝ) + 1 / 2) * θ ≤ Real.pi / 2 := by
      have hmul : ((d : ℝ) + 1 / 2) * θ ≤ ((d : ℝ) + 1 / 2) * momDelayEdgeBound d :=
        mul_le_mul_of_nonneg_left hθ_le (by positivity)
      have heq : ((d : ℝ) + 1 / 2) * momDelayEdgeBound d = Real.pi / 2 := by
        unfold momDelayEdgeBound
        have hden : 2 * (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]
      linarith
    have hb_pos : 0 < ((d : ℝ) - 1 / 2) * θ :=
      mul_pos (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]) hθ_pos
    have hba : ((d : ℝ) - 1 / 2) * θ < ((d : ℝ) + 1 / 2) * θ := by nlinarith
    have hpi2 : -(Real.pi / 2) ≤ 0 := by linarith [Real.pi_pos]
    have hsin_lt :
        Real.sin (((d : ℝ) - 1 / 2) * θ) < Real.sin (((d : ℝ) + 1 / 2) * θ) :=
      Real.strictMonoOn_sin
        ⟨le_trans hpi2 (le_of_lt hb_pos), le_trans (le_of_lt hba) ha_le⟩
        ⟨le_trans hpi2 (le_of_lt (lt_trans hb_pos hba)), ha_le⟩
        hba
    have hsin_b_pos : 0 < Real.sin (((d : ℝ) - 1 / 2) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hb_pos (by linarith [Real.pi_pos])
    nlinarith
  have hS_sqrt : S = Real.sqrt (1 - 2 * m * Real.cos θ + m ^ 2) := by
    rw [hphase] at hS_sq
    have hsq : S ^ 2 = 1 - 2 * m * Real.cos θ + m ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (le_of_lt hS_pos)]
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : 1 ≤ d := hd
    rw [Nat.cast_sub this]
    norm_num
  have hd_cast1 : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero]
    rw [hpow_re (d + 1), hpow_re d, hpow_re (d - 1), hd_cast, hd_cast1]
    have hc1 : Real.cos (((d : ℝ) + 1) * θ) - Real.cos ((d : ℝ) * θ) =
        -2 * Real.sin (θ / 2) * Real.sin (((d : ℝ) + 1 / 2) * θ) := by
      rw [Real.cos_sub_cos]
      have hs : ((((d : ℝ) + 1) * θ + (d : ℝ) * θ) / 2) = ((d : ℝ) + 1 / 2) * θ := by ring
      have hd_eq : ((((d : ℝ) + 1) * θ - (d : ℝ) * θ) / 2) = θ / 2 := by ring
      rw [hs, hd_eq]; ring
    have hc2 : Real.cos ((d : ℝ) * θ) - Real.cos (((d : ℝ) - 1) * θ) =
        -2 * Real.sin (θ / 2) * Real.sin (((d : ℝ) - 1 / 2) * θ) := by
      rw [Real.cos_sub_cos]
      have hs : (((d : ℝ) * θ + ((d : ℝ) - 1) * θ) / 2) = ((d : ℝ) - 1 / 2) * θ := by ring
      have hd_eq : (((d : ℝ) * θ - ((d : ℝ) - 1) * θ) / 2) = θ / 2 := by ring
      rw [hs, hd_eq]; ring
    have hg_val : g = 2 * Real.sin (θ / 2) * S := by
      change momDelayGain m θ = 2 * Real.sin (θ / 2) * S
      unfold momDelayGain
      rw [hS_sqrt]
    have hsplit :
        Real.cos (((d : ℝ) + 1) * θ) - (1 + m) * Real.cos ((d : ℝ) * θ) +
            m * Real.cos (((d : ℝ) - 1) * θ) + g =
          (Real.cos (((d : ℝ) + 1) * θ) - Real.cos ((d : ℝ) * θ)) -
            m * (Real.cos ((d : ℝ) * θ) - Real.cos (((d : ℝ) - 1) * θ)) + g := by
      ring
    rw [hsplit, hc1, hc2, hg_val]
    dsimp [S]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
    rw [hpow_im (d + 1), hpow_im d, hpow_im (d - 1), hd_cast, hd_cast1]
    have hs1 : Real.sin (((d : ℝ) + 1) * θ) - Real.sin ((d : ℝ) * θ) =
        2 * Real.sin (θ / 2) * Real.cos (((d : ℝ) + 1 / 2) * θ) := by
      rw [Real.sin_sub_sin]
      have hs : ((((d : ℝ) + 1) * θ + (d : ℝ) * θ) / 2) = ((d : ℝ) + 1 / 2) * θ := by ring
      have hd_eq : ((((d : ℝ) + 1) * θ - (d : ℝ) * θ) / 2) = θ / 2 := by ring
      rw [hs, hd_eq]
    have hs2 : Real.sin ((d : ℝ) * θ) - Real.sin (((d : ℝ) - 1) * θ) =
        2 * Real.sin (θ / 2) * Real.cos (((d : ℝ) - 1 / 2) * θ) := by
      rw [Real.sin_sub_sin]
      have hs : (((d : ℝ) * θ + ((d : ℝ) - 1) * θ) / 2) = ((d : ℝ) - 1 / 2) * θ := by ring
      have hd_eq : (((d : ℝ) * θ - ((d : ℝ) - 1) * θ) / 2) = θ / 2 := by ring
      rw [hs, hd_eq]
    have hph : Real.cos (((d : ℝ) + 1 / 2) * θ) - m * Real.cos (((d : ℝ) - 1 / 2) * θ) = 0 :=
      hphase
    have hsplit :
        Real.sin (((d : ℝ) + 1) * θ) - (1 + m) * Real.sin ((d : ℝ) * θ) +
            m * Real.sin (((d : ℝ) - 1) * θ) =
          (Real.sin (((d : ℝ) + 1) * θ) - Real.sin ((d : ℝ) * θ)) -
            m * (Real.sin ((d : ℝ) * θ) - Real.sin (((d : ℝ) - 1) * θ)) := by
      ring
    rw [hsplit, hs1, hs2]
    nlinarith

end MomDelayMono
