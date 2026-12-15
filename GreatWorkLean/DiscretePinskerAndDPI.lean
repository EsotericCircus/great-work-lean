/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.CrossEntropyCalibration
public import GreatWorkLean.MarkovianTorqueRouting
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Pinsker Inequality, KL Data-Processing Contraction, and Markov Radius Bound

Formalizes the finite-alphabet Pinsker and data-processing bounds bridging
`GreatWorkLean.CrossEntropyCalibration` (`klDiv`) and
`GreatWorkLean.MarkovianTorqueRouting` (`applyMat`, `IsColumnStochastic`):
1. **Two-state Pinsker (`pinsker_two_state`):** For all `p, q ∈ (0, 1)`,
   `2 * (p - q)^2 ≤ klPointwise p q + klPointwise (1 - p) (1 - q)`, proven cleanly on `(0, 1)`
   via second-derivative non-negativity (`1 / t + 1 / (1 - t) - 4 ≥ 0`) without integration.
2. **Discrete Log-Sum Inequality (`kl_sum_le`):** Over any finite set `s` with positive `p, q`
   and positive sums `P_s, Q_s`, `klPointwise P_s Q_s ≤ ∑ a ∈ s, klPointwise (p a) (q a)`.
3. **Finite-alphabet normalized Pinsker (`pinsker_finite`):** On strictly positive normalized
   distributions (`∑ p = 1`, `∑ q = 1`), `(∑ a, |p a - q a|)^2 ≤ 2 * klDiv p q` via the
   sign-partition collapse `{a | q a < p a}` and `kl_sum_le`.
4. **Normalization counterexample (`pinsker_unnorm_counterex`):** Shows why normalization cannot
   be dropped from `pinsker_finite` via the positive witness `p = (2, 2)`, `q = (1, 1)`.
5. **KL Data-Processing Inequality & Bridge (`klDiv_markov_contract`, `markov_pinsker_radius`):**
   Every strictly positive column-stochastic operator contracts `klDiv` (`klDiv (T p) (T q) ≤
   klDiv p q`) and shrinks the squared `L₁` Pinsker radius bounded by `2 * klDiv p q`.
-/

namespace PinskerDPI

private noncomputable def pinskerGap (q t : ℝ) : ℝ :=
  t * Real.log (t / q) + (1 - t) * Real.log ((1 - t) / (1 - q)) - 2 * (t - q) ^ 2

private noncomputable def pinskerDeriv (q t : ℝ) : ℝ :=
  Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q)

private theorem hasDerivAt_log_div_const {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => Real.log (x / c)) t⁻¹ t := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log x - Real.log c) t⁻¹ t :=
    (Real.hasDerivAt_log (ne_of_gt ht)).sub_const (Real.log c)
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact Real.log_div (ne_of_gt hx) (ne_of_gt hc)

private theorem hasDerivAt_log_one_sub_div_const {c t : ℝ} (hc : 0 < 1 - c) (ht : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - c))) (-(1 - t)⁻¹) t := by
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun x : ℝ => Real.log (1 - x) - Real.log (1 - c))
      ((1 - t)⁻¹ * (-1)) t :=
    ((Real.hasDerivAt_log (ne_of_gt (sub_pos.mpr ht))).comp t hsub).sub_const
      (Real.log (1 - c))
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact Real.log_div (ne_of_gt (sub_pos.mpr hx)) (ne_of_gt hc)

private theorem hasDerivAt_pinskerGap {q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (pinskerGap q) (pinskerDeriv q t) t := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hd1 := (hasDerivAt_id' t).fun_mul (hasDerivAt_log_div_const hq₀ ht₀)
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hd2 := hsub.fun_mul (hasDerivAt_log_one_sub_div_const h1q ht₁)
  have hdq : HasDerivAt (fun x : ℝ => 2 * (x - q) ^ 2) (4 * (t - q)) t := by
    have h1 : HasDerivAt (fun x : ℝ => (x - q) ^ 2) (2 * (t - q) ^ 1 * 1) t :=
      ((hasDerivAt_id' t).sub_const q).fun_pow 2
    exact (h1.const_mul 2).congr_deriv (by ring)
  have hcomb := (hd1.fun_add hd2).fun_sub hdq
  refine hcomb.congr_deriv ?_
  unfold pinskerDeriv
  have ht_ne : t ≠ 0 := ne_of_gt ht₀
  have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
  field_simp [ht_ne, h1t_ne]
  ring

private theorem hasDerivAt_pinskerDeriv {q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (pinskerDeriv q) (t⁻¹ + (1 - t)⁻¹ - 4) t := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hd1 := hasDerivAt_log_div_const hq₀ ht₀
  have hd2 := hasDerivAt_log_one_sub_div_const h1q ht₁
  have hdl : HasDerivAt (fun x : ℝ => 4 * (x - q)) 4 t :=
    ((((hasDerivAt_id' t).sub_const q).const_mul 4).congr_deriv (by ring))
  have hcomb := (hd1.fun_sub hd2).fun_sub hdl
  refine hcomb.congr_deriv ?_
  ring

/-- Two-state Pinsker inequality: `2 * (p - q)^2 ≤ klPointwise p q + klPointwise (1 - p) (1 - q)`
for every `p, q ∈ (0, 1)`. -/
public theorem pinsker_two_state {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    2 * (p - q) ^ 2 ≤ klPointwise p q + klPointwise (1 - p) (1 - q) := by
  have hklEq :
      klPointwise p q + klPointwise (1 - p) (1 - q) - 2 * (p - q) ^ 2 = pinskerGap q p := by
    unfold klPointwise pinskerGap
    ring
  suffices hnonneg : 0 ≤ pinskerGap q p by linarith
  have hderiv_mono : MonotoneOn (pinskerDeriv q) (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro x hx
      exact (hasDerivAt_pinskerDeriv hq₀ hq₁ hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_pinskerDeriv hq₀ hq₁ hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_pinskerDeriv hq₀ hq₁ hx.1 hx.2).deriv]
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      have h1x0 : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2])
      have hid : x⁻¹ + (1 - x)⁻¹ - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
        field_simp [hx0, h1x0]
        ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hx.1 (by linarith [hx.2])))
  have hqIoo : q ∈ Set.Ioo 0 1 := ⟨hq₀, hq₁⟩
  have hgap_q : pinskerGap q q = 0 := by
    unfold pinskerGap
    simp [div_self (ne_of_gt hq₀), div_self (ne_of_gt (sub_pos.mpr hq₁))]
  have hderiv_q : pinskerDeriv q q = 0 := by
    unfold pinskerDeriv
    simp [div_self (ne_of_gt hq₀), div_self (ne_of_gt (sub_pos.mpr hq₁))]
  rcases le_total q p with hqp | hpq
  · have hmono : MonotoneOn (pinskerGap q) (Set.Ico q 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico q 1)
      · intro x hx
        have hx0 := lt_of_lt_of_le hq₀ hx.1
        exact (hasDerivAt_pinskerGap hq₀ hq₁ hx0 hx.2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        have hx0 := lt_trans hq₀ hx.1
        exact (hasDerivAt_pinskerGap hq₀ hq₁ hx0 hx.2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        have hx₀ : 0 < x := lt_trans hq₀ hx.1
        rw [(hasDerivAt_pinskerGap hq₀ hq₁ hx₀ hx.2).deriv, ← hderiv_q]
        exact hderiv_mono hqIoo ⟨hx₀, hx.2⟩ (le_of_lt hx.1)
    rw [← hgap_q]
    exact hmono ⟨le_rfl, hq₁⟩ ⟨hqp, hp₁⟩ hqp
  · have hanti : AntitoneOn (pinskerGap q) (Set.Ioc 0 q) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 q)
      · intro x hx
        have hx1 := lt_of_le_of_lt hx.2 hq₁
        exact (hasDerivAt_pinskerGap hq₀ hq₁ hx.1 hx1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        have hx1 := lt_trans hx.2 hq₁
        exact (hasDerivAt_pinskerGap hq₀ hq₁ hx.1 hx1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        have hx₁ : x < 1 := lt_trans hx.2 hq₁
        rw [(hasDerivAt_pinskerGap hq₀ hq₁ hx.1 hx₁).deriv, ← hderiv_q]
        exact hderiv_mono ⟨hx.1, hx₁⟩ hqIoo (le_of_lt hx.2)
    rw [← hgap_q]
    exact hanti ⟨hp₀, hpq⟩ ⟨hq₀, le_rfl⟩ hpq

/-- Discrete Log-Sum Inequality: on any finite set `s` with positive terms and positive sums,
`klPointwise (∑ a ∈ s, p a) (∑ a ∈ s, q a) ≤ ∑ a ∈ s, klPointwise (p a) (q a)`. -/
public theorem kl_sum_le {α : Type*} (s : Finset α) {p q : α → ℝ}
    (hp : ∀ a ∈ s, 0 < p a) (hq : ∀ a ∈ s, 0 < q a)
    (hP : 0 < ∑ a ∈ s, p a) (hQ : 0 < ∑ a ∈ s, q a) :
    klPointwise (∑ a ∈ s, p a) (∑ a ∈ s, q a) ≤ ∑ a ∈ s, klPointwise (p a) (q a) := by
  set P : ℝ := ∑ a ∈ s, p a
  set Q : ℝ := ∑ a ∈ s, q a
  have hsum : 0 ≤ ∑ a ∈ s, klPointwise (p a / P) (q a / Q) :=
    Finset.sum_nonneg fun a ha =>
      klPointwise_nonneg (div_pos (hp a ha) hP) (div_pos (hq a ha) hQ)
  have hsplit : ∀ a ∈ s, P * klPointwise (p a / P) (q a / Q) =
      p a * Real.log (p a / q a) - p a * Real.log (P / Q) - (p a - (P / Q) * q a) := by
    intro a ha
    unfold klPointwise
    have hpa := ne_of_gt (hp a ha)
    have hqa := ne_of_gt (hq a ha)
    have hP0 := ne_of_gt hP
    have hQ0 := ne_of_gt hQ
    rw [Real.log_div (ne_of_gt (div_pos (hp a ha) hP)) (ne_of_gt (div_pos (hq a ha) hQ))]
    rw [Real.log_div hpa hP0, Real.log_div hqa hQ0, Real.log_div hpa hqa, Real.log_div hP0 hQ0]
    field_simp [hP0, hQ0]
    ring
  have hscaled : 0 ≤ ∑ a ∈ s, P * klPointwise (p a / P) (q a / Q) := by
    rw [← Finset.mul_sum]
    exact mul_nonneg (le_of_lt hP) hsum
  rw [Finset.sum_congr rfl hsplit] at hscaled
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hscaled
  have hPQ : ∑ a ∈ s, p a - (P / Q) * ∑ a ∈ s, q a = 0 := by
    change P - (P / Q) * Q = 0
    field_simp [ne_of_gt hQ]
    ring
  rw [hPQ, sub_zero] at hscaled
  have hlog : P * Real.log (P / Q) ≤ ∑ a ∈ s, p a * Real.log (p a / q a) := by
    change 0 ≤ (∑ a ∈ s, p a * Real.log (p a / q a)) - P * Real.log (P / Q) at hscaled
    linarith
  have hrhs : ∑ a ∈ s, klPointwise (p a) (q a) =
      (∑ a ∈ s, p a * Real.log (p a / q a)) - (P - Q) := by
    unfold klPointwise
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  change P * Real.log (P / Q) - (P - Q) ≤ ∑ a ∈ s, klPointwise (p a) (q a)
  linarith

/-- Finite-alphabet normalized Pinsker inequality: for strictly positive normalized distributions
`p, q : α → ℝ` (`∑ p = 1`, `∑ q = 1`), `(∑ a, |p a - q a|)^2 ≤ 2 * CrossEnt.klDiv p q`. -/
public theorem pinsker_finite {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hpSum : ∑ a : α, p a = 1) (hqSum : ∑ a : α, q a = 1) :
    (∑ a : α, |p a - q a|) ^ 2 ≤ 2 * CrossEnt.klDiv p q := by
  let S : Finset α := Finset.univ.filter (fun a => q a < p a)
  let Sc : Finset α := Finset.univ.filter (fun a => ¬ q a < p a)
  have hpart : ∀ f : α → ℝ, ∑ a ∈ S, f a + ∑ a ∈ Sc, f a = ∑ a : α, f a := fun f =>
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => q a < p a) f
  by_cases hS : S = ∅
  · have hle : ∀ a : α, p a ≤ q a := by
      intro a
      by_contra hlt
      push Not at hlt
      have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
      rw [hS] at ha
      exact Finset.notMem_empty a ha
    have heq : ∀ a : α, p a = q a := by
      intro a
      by_contra hne
      have hlt : p a < q a := lt_of_le_of_ne (hle a) hne
      have hsum : ∑ b : α, p b < ∑ b : α, q b :=
        Finset.sum_lt_sum (fun b _ => hle b) ⟨a, Finset.mem_univ a, hlt⟩
      linarith
    have hL1 : ∑ a : α, |p a - q a| = 0 := Finset.sum_eq_zero fun a _ => by simp [heq a]
    rw [hL1]
    have hkl := CrossEnt.klDiv_nonneg hp hq
    linarith
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    by_cases hSc : Sc = ∅
    · exfalso
      have hgt : ∀ a : α, q a < p a := by
        intro a
        by_contra hle
        have ha : a ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hle⟩
        rw [hSc] at ha
        exact Finset.notMem_empty a ha
      obtain ⟨a₀⟩ := hSne
      have hsum : ∑ b : α, q b < ∑ b : α, p b :=
        Finset.sum_lt_sum (fun b _ => le_of_lt (hgt b))
          ⟨a₀, Finset.mem_univ a₀, hgt a₀⟩
      linarith
    · have hScne : Sc.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSc
      let Pplus := ∑ a ∈ S, p a
      let Qplus := ∑ a ∈ S, q a
      let Pminus := ∑ a ∈ Sc, p a
      let Qminus := ∑ a ∈ Sc, q a
      have hPpos : 0 < Pplus := Finset.sum_pos (fun a _ => hp a) hSne
      have hQpos : 0 < Qplus := Finset.sum_pos (fun a _ => hq a) hSne
      have hPmpos : 0 < Pminus := Finset.sum_pos (fun a _ => hp a) hScne
      have hQmpos : 0 < Qminus := Finset.sum_pos (fun a _ => hq a) hScne
      have hPsum : Pplus + Pminus = 1 := by
        simpa [Pplus, Pminus, hpSum] using hpart p
      have hQsum : Qplus + Qminus = 1 := by
        simpa [Qplus, Qminus, hqSum] using hpart q
      have hP1 : Pplus < 1 := by linarith
      have hQ1 : Qplus < 1 := by linarith
      have hPmEq : Pminus = 1 - Pplus := by linarith
      have hQmEq : Qminus = 1 - Qplus := by linarith
      have hL1 : ∑ a : α, |p a - q a| = 2 * (Pplus - Qplus) := by
        rw [← hpart (fun a => |p a - q a|)]
        have h1 : ∑ a ∈ S, |p a - q a| = Pplus - Qplus := by
          have hpt : ∀ a ∈ S, |p a - q a| = p a - q a := fun a ha =>
            abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp ha).2)
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
        have h2 : ∑ a ∈ Sc, |p a - q a| = Qminus - Pminus := by
          have hpt : ∀ a ∈ Sc, |p a - q a| = q a - p a := fun a ha => by
            rw [abs_sub_comm]
            exact abs_of_nonneg (sub_nonneg.mpr (not_lt.mp (Finset.mem_filter.mp ha).2))
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
        rw [h1, h2]
        linarith
      have h2state := pinsker_two_state hPpos hP1 hQpos hQ1
      rw [← hPmEq, ← hQmEq] at h2state
      have hLS1 := kl_sum_le S (fun a _ => hp a) (fun a _ => hq a) hPpos hQpos
      have hLS2 := kl_sum_le Sc (fun a _ => hp a) (fun a _ => hq a) hPmpos hQmpos
      have hKLsplit : CrossEnt.klDiv p q =
          (∑ a ∈ S, klPointwise (p a) (q a)) + (∑ a ∈ Sc, klPointwise (p a) (q a)) := by
        unfold CrossEnt.klDiv
        exact (hpart (fun a => klPointwise (p a) (q a))).symm
      have hsq : (∑ a : α, |p a - q a|) ^ 2 = 4 * (Pplus - Qplus) ^ 2 := by
        rw [hL1]; ring
      linarith

/-- Normalization counterexample (per issue `#15`): without `∑ p = 1, ∑ q = 1`, positive
`p = ![2, 2], q = ![1, 1]` violates `(∑ |p - q|)^2 ≤ 2 * klDiv p q`. -/
public theorem pinsker_unnorm_counterex :
    let p : Fin 2 → ℝ := ![2, 2]
    let q : Fin 2 → ℝ := ![1, 1]
    2 * CrossEnt.klDiv p q < (∑ i : Fin 2, |p i - q i|) ^ 2 := by
  dsimp only
  have h2exp : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hlog2 : Real.log 2 < 1 := by
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2exp
    simpa [Real.log_exp] using hlt
  have hkl : CrossEnt.klDiv (![2, 2] : Fin 2 → ℝ) ![1, 1] = 4 * Real.log 2 - 2 := by
    unfold CrossEnt.klDiv klPointwise
    simp [Fin.sum_univ_two]
    ring
  have hl1 : ∑ i : Fin 2, |(![2, 2] : Fin 2 → ℝ) i - ![1, 1] i| = 2 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [hkl, hl1]
  linarith

/-- KL Data-Processing Inequality: strictly positive column-stochastic routing contracts `klDiv`. -/
public theorem klDiv_markov_contract {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hTpos : ∀ i j, 0 < T i j) (hTcol : ∀ j, ∑ i : Fin n, T i j = 1)
    {p q : Fin n → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    CrossEnt.klDiv (applyMat T p) (applyMat T q) ≤ CrossEnt.klDiv p q := by
  have hrow : ∀ i : Fin n,
      klPointwise (applyMat T p i) (applyMat T q i) ≤
        ∑ j : Fin n, T i j * klPointwise (p j) (q j) := by
    intro i
    let u : Fin n → ℝ := fun j => T i j * p j
    let v : Fin n → ℝ := fun j => T i j * q j
    have hu : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 < u j := fun j _ =>
      mul_pos (hTpos i j) (hp j)
    have hv : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 < v j := fun j _ =>
      mul_pos (hTpos i j) (hq j)
    let j₀ : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hU : 0 < ∑ j : Fin n, u j := Finset.sum_pos hu ⟨j₀, Finset.mem_univ j₀⟩
    have hV : 0 < ∑ j : Fin n, v j := Finset.sum_pos hv ⟨j₀, Finset.mem_univ j₀⟩
    have hls := kl_sum_le Finset.univ hu hv hU hV
    have hpt : ∀ j : Fin n, klPointwise (u j) (v j) = T i j * klPointwise (p j) (q j) := by
      intro j
      unfold klPointwise u v
      have hdiv : (T i j * p j) / (T i j * q j) = p j / q j := by
        field_simp [ne_of_gt (hTpos i j), ne_of_gt (hq j)]
      rw [hdiv]
      ring
    simp_rw [hpt] at hls
    exact hls
  calc
    CrossEnt.klDiv (applyMat T p) (applyMat T q)
      = ∑ i : Fin n, klPointwise (applyMat T p i) (applyMat T q i) := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, T i j * klPointwise (p j) (q j) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ j : Fin n, ∑ i : Fin n, T i j * klPointwise (p j) (q j) := Finset.sum_comm
    _ = ∑ j : Fin n, klPointwise (p j) (q j) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← Finset.sum_mul, hTcol j, one_mul]
    _ = CrossEnt.klDiv p q := rfl

/-- Unifying bridge corollary: squared `L₁` distance after column-stochastic routing is
bounded above by the initial `2 * klDiv p q` Pinsker radius. -/
public theorem markov_pinsker_radius {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hT : IsColumnStochastic T) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (hpSum : ∑ j : Fin n, p j = 1) (hqSum : ∑ j : Fin n, q j = 1) :
    (∑ i : Fin n, |applyMat T p i - applyMat T q i|) ^ 2 ≤ 2 * CrossEnt.klDiv p q := by
  have hcontr := applyMat_l1_dist_le hT p q
  have hnn : 0 ≤ ∑ i : Fin n, |applyMat T p i - applyMat T q i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsq : (∑ i : Fin n, |applyMat T p i - applyMat T q i|) ^ 2 ≤
      (∑ j : Fin n, |p j - q j|) ^ 2 :=
    pow_le_pow_left₀ hnn hcontr 2
  exact le_trans hsq (pinsker_finite hp hq hpSum hqSum)

/-- Elementary rational fixture `p = 1/2, q = 1/4` verifying
`2 * (1/2 - 1/4)^2 ≤ kl(1/2, 1/4) + kl(1/2, 3/4)`. -/
public theorem pinsker_sharp_two_point :
    2 * (1 / 2 - 1 / 4 : ℝ) ^ 2 ≤ klPointwise (1 / 2) (1 / 4) + klPointwise (1 / 2) (3 / 4) := by
  have h := pinsker_two_state (p := (1 / 2 : ℝ)) (q := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end PinskerDPI
