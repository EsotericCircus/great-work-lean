/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import GreatWorkLean.LogSumExpCalibration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KL Data-Processing Equality Characterization and Posterior Chain Rule

Closes Target #3 of `OPEN_PROBLEMS.md` by proving the exact necessary-and-sufficient equality
characterization for `PinskerDPI.klDiv_markov_contract` over strictly positive column-stochastic
routing operators `T : Fin n → Fin n → ℝ`:
1. **Posterior KL Chain-Rule Deficit (`klDiv_markov_gap_eq`):**
   `klDiv p q - klDiv (applyMat T p) (applyMat T q) =
     ∑ i, (applyMat T p i) * ∑ j, klPointwise (T i j * p j / Tp_i) (T i j * q j / Tq_i)`.
2. **Rowwise Posterior Proportionality (`klDiv_markov_eq_iff_rowwise`):**
   `klDiv (applyMat T p) (applyMat T q) = klDiv p q` iff
   `∀ i j, p j * applyMat T q i = q j * applyMat T p i`.
3. **Global Proportionality Characterization (`klDiv_markov_eq_iff_prop`):**
   For strictly positive `T` (`0 < T i j`), `klDiv (applyMat T p) (applyMat T q) = klDiv p q`
   if and only if `p` and `q` are proportional (`∀ j, p j * ∑ k, q k = q j * ∑ k, p k`).
4. **Normalized Strict Contraction (`klDiv_markov_eq_iff_norm`, `klDiv_markov_strict_of_ne`):**
   When `∑ p = 1` and `∑ q = 1`, `klDiv (T p) (T q) = klDiv p q ↔ ∀ j, p j = q j`; any
   distinct pair `p ≠ q` strictly contracts KL divergence under `T`.
5. **Boundary Witnesses (`identity2_preserves_kl`, `uniform2_collapses_kl`):**
   Shows strict positivity `0 < T i j` is essential (`I₂` preserves `klDiv` for `p ≠ q`), while
   rank-1 uniform routing collapses positive `klDiv` to `0`.
6. **Epistemic Customs Gate (`EpistemicLedger`):**
   Certifies `klDiv_markov_eq_iff_prop` in `.formal` while quarantining empirical channel
   contraction hypotheses in `.hypothesis`.
-/

namespace KlDpiEq

/-- Exact posterior KL chain-rule gap for any strictly positive column-stochastic channel `T`. -/
public theorem klDiv_markov_gap_eq {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hTpos : ∀ i j, 0 < T i j) (hTcol : ∀ j, ∑ i : Fin n, T i j = 1)
    {p q : Fin n → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    CrossEnt.klDiv p q - CrossEnt.klDiv (applyMat T p) (applyMat T q) =
      ∑ i : Fin n, applyMat T p i *
        ∑ j : Fin n,
          klPointwise ((T i j * p j) / applyMat T p i) ((T i j * q j) / applyMat T q i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold CrossEnt.klDiv
    simp
  · let j₀ : Fin n := ⟨0, hn⟩
    have hsplitRow : ∀ i : Fin n,
        applyMat T p i *
          ∑ j : Fin n,
            klPointwise ((T i j * p j) / applyMat T p i) ((T i j * q j) / applyMat T q i) =
          (∑ j : Fin n, T i j * klPointwise (p j) (q j)) -
            klPointwise (applyMat T p i) (applyMat T q i) := by
      intro i
      let u : Fin n → ℝ := fun j => T i j * p j
      let v : Fin n → ℝ := fun j => T i j * q j
      have hu : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 < u j := fun j _ =>
        mul_pos (hTpos i j) (hp j)
      have hv : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 < v j := fun j _ =>
        mul_pos (hTpos i j) (hq j)
      have hU : 0 < applyMat T p i := Finset.sum_pos hu ⟨j₀, Finset.mem_univ j₀⟩
      have hV : 0 < applyMat T q i := Finset.sum_pos hv ⟨j₀, Finset.mem_univ j₀⟩
      have hU0 := ne_of_gt hU
      have hV0 := ne_of_gt hV
      have hinner : ∀ j : Fin n,
          applyMat T p i * klPointwise (u j / applyMat T p i) (v j / applyMat T q i) =
            u j * Real.log (u j / v j) - u j * Real.log (applyMat T p i / applyMat T q i) -
              (u j - (applyMat T p i / applyMat T q i) * v j) := by
        intro j
        unfold klPointwise
        have huj : 0 < u j := hu j (Finset.mem_univ j)
        have hvj : 0 < v j := hv j (Finset.mem_univ j)
        rw [Real.log_div (ne_of_gt (div_pos huj hU)) (ne_of_gt (div_pos hvj hV))]
        rw [Real.log_div (ne_of_gt huj) hU0, Real.log_div (ne_of_gt hvj) hV0]
        rw [Real.log_div (ne_of_gt huj) (ne_of_gt hvj), Real.log_div hU0 hV0]
        field_simp [hU0, hV0]
        ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hinner j]
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hUV :
          ∑ j : Fin n, u j - (applyMat T p i / applyMat T q i) * ∑ j : Fin n, v j = 0 := by
        change applyMat T p i - (applyMat T p i / applyMat T q i) * applyMat T q i = 0
        field_simp [hV0]
        ring
      rw [hUV, sub_zero]
      have hklu : ∑ j : Fin n, klPointwise (u j) (v j) =
          ∑ j : Fin n, T i j * klPointwise (p j) (q j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold klPointwise u v
        have hdiv : (T i j * p j) / (T i j * q j) = p j / q j := by
          field_simp [ne_of_gt (hTpos i j), ne_of_gt (hq j)]
        rw [hdiv]
        ring
      have hklSum : ∑ j : Fin n, klPointwise (u j) (v j) =
          (∑ j : Fin n, u j * Real.log (u j / v j)) - (applyMat T p i - applyMat T q i) := by
        unfold klPointwise
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        rfl
      unfold klPointwise
      change (∑ j : Fin n, u j * Real.log (u j / v j)) -
          applyMat T p i * Real.log (applyMat T p i / applyMat T q i) =
        (∑ j : Fin n, T i j * klPointwise (p j) (q j)) -
          (applyMat T p i * Real.log (applyMat T p i / applyMat T q i) -
            (applyMat T p i - applyMat T q i))
      linarith
    rw [Finset.sum_congr rfl fun i _ => hsplitRow i, Finset.sum_sub_distrib]
    have hfirst : (∑ i : Fin n, ∑ j : Fin n, T i j * klPointwise (p j) (q j)) =
        CrossEnt.klDiv p q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_mul, hTcol j, one_mul]
    rw [hfirst]
    rfl

/-- Rowwise posterior proportionality equivalence for KL data-processing equality. -/
public theorem klDiv_markov_eq_iff_rowwise {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hTpos : ∀ i j, 0 < T i j) (hTcol : ∀ j, ∑ i : Fin n, T i j = 1)
    {p q : Fin n → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    CrossEnt.klDiv (applyMat T p) (applyMat T q) = CrossEnt.klDiv p q ↔
      ∀ i j : Fin n, p j * applyMat T q i = q j * applyMat T p i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _ i
      exact i.elim0
    · intro _
      rfl
  · let j₀ : Fin n := ⟨0, hn⟩
    have hgap := klDiv_markov_gap_eq hTpos hTcol hp hq
    have hTp : ∀ i : Fin n, 0 < applyMat T p i := fun i =>
      Finset.sum_pos (fun j _ => mul_pos (hTpos i j) (hp j)) ⟨j₀, Finset.mem_univ j₀⟩
    have hTq : ∀ i : Fin n, 0 < applyMat T q i := fun i =>
      Finset.sum_pos (fun j _ => mul_pos (hTpos i j) (hq j)) ⟨j₀, Finset.mem_univ j₀⟩
    have hterm_nn : ∀ i : Fin n,
        0 ≤ applyMat T p i *
          ∑ j : Fin n,
            klPointwise ((T i j * p j) / applyMat T p i) ((T i j * q j) / applyMat T q i) := by
      intro i
      refine mul_nonneg (le_of_lt (hTp i)) (Finset.sum_nonneg fun j _ => ?_)
      exact klPointwise_nonneg
        (div_pos (mul_pos (hTpos i j) (hp j)) (hTp i))
        (div_pos (mul_pos (hTpos i j) (hq j)) (hTq i))
    constructor
    · intro heq i j
      have hsum0 :
          (∑ a : Fin n, applyMat T p a *
            ∑ b : Fin n,
              klPointwise ((T a b * p b) / applyMat T p a)
                ((T a b * q b) / applyMat T q a)) = 0 := by
        linarith
      have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm_nn a).mp hsum0 i
        (Finset.mem_univ i)
      have hinner0 :
          (∑ b : Fin n,
            klPointwise ((T i b * p b) / applyMat T p i)
              ((T i b * q b) / applyMat T q i)) = 0 :=
        (mul_eq_zero.mp hrow0).resolve_left (ne_of_gt (hTp i))
      have hpt0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        klPointwise_nonneg
          (div_pos (mul_pos (hTpos i b) (hp b)) (hTp i))
          (div_pos (mul_pos (hTpos i b) (hq b)) (hTq i))).mp hinner0 j (Finset.mem_univ j)
      have hdivEq := (klPointwise_eq_zero_iff
        (div_pos (mul_pos (hTpos i j) (hp j)) (hTp i))
        (div_pos (mul_pos (hTpos i j) (hq j)) (hTq i))).mp hpt0
      have hTp0 := ne_of_gt (hTp i)
      have hTq0 := ne_of_gt (hTq i)
      field_simp [hTp0, hTq0] at hdivEq
      have hmul : T i j * (p j * applyMat T q i) = T i j * (q j * applyMat T p i) := by
        calc
          T i j * (p j * applyMat T q i) = T i j * p j * applyMat T q i := by ring
          _ = T i j * applyMat T p i * q j := hdivEq
          _ = T i j * (q j * applyMat T p i) := by ring
      exact mul_left_cancel₀ (ne_of_gt (hTpos i j)) hmul
    · intro hprop
      have hsum0 :
          (∑ i : Fin n, applyMat T p i *
            ∑ j : Fin n,
              klPointwise ((T i j * p j) / applyMat T p i)
                ((T i j * q j) / applyMat T q i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hinner0 :
            (∑ j : Fin n,
              klPointwise ((T i j * p j) / applyMat T p i)
                ((T i j * q j) / applyMat T q i)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hdivEq : (T i j * p j) / applyMat T p i = (T i j * q j) / applyMat T q i := by
            field_simp [ne_of_gt (hTp i), ne_of_gt (hTq i)]
            have hij := hprop i j
            calc
              T i j * p j * applyMat T q i = T i j * (p j * applyMat T q i) := by ring
              _ = T i j * (q j * applyMat T p i) := by rw [hij]
              _ = T i j * applyMat T p i * q j := by ring
          exact (klPointwise_eq_zero_iff
            (div_pos (mul_pos (hTpos i j) (hp j)) (hTp i))
            (div_pos (mul_pos (hTpos i j) (hq j)) (hTq i))).mpr hdivEq
        rw [hinner0, mul_zero]
      linarith

/-- Necessary-and-sufficient equality characterization for KL data-processing contraction:
for strictly positive column-stochastic `T`, `klDiv (T p) (T q) = klDiv p q` iff `p` and `q`
are proportional (`∀ j, p j * ∑ k, q k = q j * ∑ k, p k`). -/
public theorem klDiv_markov_eq_iff_prop {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hTpos : ∀ i j, 0 < T i j) (hTcol : ∀ j, ∑ i : Fin n, T i j = 1)
    {p q : Fin n → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    CrossEnt.klDiv (applyMat T p) (applyMat T q) = CrossEnt.klDiv p q ↔
      ∀ j : Fin n, p j * (∑ k : Fin n, q k) = q j * (∑ k : Fin n, p k) := by
  rw [klDiv_markov_eq_iff_rowwise hTpos hTcol hp hq]
  have hTst : IsColumnStochastic T := ⟨fun i j => le_of_lt (hTpos i j), hTcol⟩
  have hsumP : ∑ i : Fin n, applyMat T p i = ∑ k : Fin n, p k := applyMat_sum_eq hTst p
  have hsumQ : ∑ i : Fin n, applyMat T q i = ∑ k : Fin n, q k := applyMat_sum_eq hTst q
  constructor
  · intro hrow j
    have hsum : ∑ i : Fin n, p j * applyMat T q i = ∑ i : Fin n, q j * applyMat T p i :=
      Finset.sum_congr rfl fun i _ => hrow i j
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsumQ, hsumP] at hsum
    exact hsum
  · intro hprop i j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact i.elim0
    · let k₀ : Fin n := ⟨0, hn⟩
      have hQpos : 0 < ∑ k : Fin n, q k :=
        Finset.sum_pos (fun k _ => hq k) ⟨k₀, Finset.mem_univ k₀⟩
      have hTq_out : applyMat T q i * (∑ k : Fin n, p k) =
          applyMat T p i * (∑ k : Fin n, q k) := by
        unfold applyMat
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc
          T i k * q k * (∑ m : Fin n, p m) = T i k * (q k * ∑ m : Fin n, p m) := by ring
          _ = T i k * (p k * ∑ m : Fin n, q m) := by rw [(hprop k).symm]
          _ = T i k * p k * (∑ m : Fin n, q m) := by ring
      have hscaled : p j * applyMat T q i * (∑ k : Fin n, q k) =
          q j * applyMat T p i * (∑ k : Fin n, q k) := by
        calc
          p j * applyMat T q i * (∑ k : Fin n, q k)
            = (p j * ∑ k : Fin n, q k) * applyMat T q i := by ring
          _ = (q j * ∑ k : Fin n, p k) * applyMat T q i := by rw [hprop j]
          _ = q j * (applyMat T q i * ∑ k : Fin n, p k) := by ring
          _ = q j * (applyMat T p i * ∑ k : Fin n, q k) := by rw [hTq_out]
          _ = q j * applyMat T p i * (∑ k : Fin n, q k) := by ring
      exact mul_right_cancel₀ (ne_of_gt hQpos) hscaled

/-- On normalized strictly positive distributions (`∑ p = 1`, `∑ q = 1`), equality in KL
data-processing contraction holds if and only if `p = q` pointwise. -/
public theorem klDiv_markov_eq_iff_norm {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hTpos : ∀ i j, 0 < T i j) (hTcol : ∀ j, ∑ i : Fin n, T i j = 1)
    {p q : Fin n → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (hpSum : ∑ j : Fin n, p j = 1) (hqSum : ∑ j : Fin n, q j = 1) :
    CrossEnt.klDiv (applyMat T p) (applyMat T q) = CrossEnt.klDiv p q ↔
      ∀ j : Fin n, p j = q j := by
  rw [klDiv_markov_eq_iff_prop hTpos hTcol hp hq, hpSum, hqSum]
  simp_rw [mul_one]

/-- Strict KL contraction: any pair of distinct normalized positive distributions strictly
contracts under a strictly positive column-stochastic channel `T`. -/
public theorem klDiv_markov_strict_of_ne {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hTpos : ∀ i j, 0 < T i j) (hTcol : ∀ j, ∑ i : Fin n, T i j = 1)
    {p q : Fin n → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (hpSum : ∑ j : Fin n, p j = 1) (hqSum : ∑ j : Fin n, q j = 1)
    (hne : ∃ j : Fin n, p j ≠ q j) :
    CrossEnt.klDiv (applyMat T p) (applyMat T q) < CrossEnt.klDiv p q := by
  have hle := PinskerDPI.klDiv_markov_contract hTpos hTcol hp hq
  have hneEq : CrossEnt.klDiv (applyMat T p) (applyMat T q) ≠ CrossEnt.klDiv p q := by
    intro heq
    have hall := (klDiv_markov_eq_iff_norm hTpos hTcol hp hq hpSum hqSum).mp heq
    obtain ⟨j, hj⟩ := hne
    exact hj (hall j)
  exact lt_of_le_of_ne hle hneEq

/-- Boundary witness: without `0 < T i j`, the `2 × 2` identity channel preserves `klDiv` even on
distinct non-proportional normalized distributions `p = ![1/3, 2/3]` and `q = ![1/2, 1/2]`. -/
public theorem identity2_preserves_kl :
    let I₂ : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    CrossEnt.klDiv (applyMat I₂ p) (applyMat I₂ q) = CrossEnt.klDiv p q ∧ p 0 ≠ q 0 := by
  dsimp only
  have happly :
      ∀ v : Fin 2 → ℝ, applyMat (fun i j : Fin 2 => if i = j then (1 : ℝ) else 0) v = v :=
    fun v => by
      ext i
      unfold applyMat
      fin_cases i <;> simp
  rw [happly, happly]
  exact ⟨rfl, by norm_num⟩

/-- Boundary witness: the strictly positive rank-1 uniform `2 × 2` channel collapses distinct
normalized distributions `p = ![1/3, 2/3]` and `q = ![1/2, 1/2]` to `klDiv = 0 < klDiv p q`. -/
public theorem uniform2_collapses_kl :
    let U₂ : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    CrossEnt.klDiv (applyMat U₂ p) (applyMat U₂ q) = 0 ∧
      CrossEnt.klDiv (applyMat U₂ p) (applyMat U₂ q) < CrossEnt.klDiv p q := by
  dsimp only
  have hUpos : ∀ i j : Fin 2, 0 < (1 / 2 : ℝ) := fun _ _ => by norm_num
  have hUcol : ∀ j : Fin 2, ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := fun _ => by
    simp
  have hp : ∀ j : Fin 2, 0 < (![1 / 3, 2 / 3] : Fin 2 → ℝ) j := fun j => by
    fin_cases j <;> norm_num
  have hq : ∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) j := fun j => by
    fin_cases j <;> norm_num
  have hpSum : ∑ j : Fin 2, (![1 / 3, 2 / 3] : Fin 2 → ℝ) j = 1 := by
    simp [Fin.sum_univ_two]
    norm_num
  have hqSum : ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by
    simp [Fin.sum_univ_two]
    norm_num
  have hstrict := klDiv_markov_strict_of_ne hUpos hUcol hp hq hpSum hqSum
    ⟨0, by norm_num⟩
  have hTp : applyMat (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 3, 2 / 3] = ![1 / 2, 1 / 2] := by
    ext i
    unfold applyMat
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hTq : applyMat (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2] := by
    ext i
    unfold applyMat
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hzero :
      CrossEnt.klDiv (applyMat (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 3, 2 / 3])
        (applyMat (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2]) = 0 := by
    rw [hTp, hTq]
    exact (CrossEnt.klDiv_eq_zero_iff hq hq).mpr fun _ => rfl
  exact ⟨hzero, hstrict⟩

/-- Epistemic customs gate: the KL data-processing equality characterization sits in `.formal`. -/
public theorem kl_dpi_eq_formal {n : ℕ} {T : Fin n → Fin n → ℝ}
    (hTpos : ∀ i j, 0 < T i j) (hTcol : ∀ j, ∑ i : Fin n, T i j = 1)
    {p q : Fin n → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    EpistemicDerivation .formal
      (CrossEnt.klDiv (applyMat T p) (applyMat T q) = CrossEnt.klDiv p q ↔
        ∀ j : Fin n, p j * (∑ k : Fin n, q k) = q j * (∑ k : Fin n, p k)) :=
  EpistemicDerivation.formalProof (klDiv_markov_eq_iff_prop hTpos hTcol hp hq)

/-- Epistemic customs gate: an empirical channel-mixing hypothesis lifted through
`klDiv_markov_strict_of_ne` remains quarantined in `.hypothesis`. -/
public theorem empirical_kl_strict_hyp {H : Prop} {n : ℕ} {T : Fin n → Fin n → ℝ}
    {p q : Fin n → ℝ}
    (hH : EpistemicDerivation .hypothesis H)
    (hbridge : H → (∀ i j, 0 < T i j) ∧ (∀ j, ∑ i : Fin n, T i j = 1) ∧
      (∀ j, 0 < p j) ∧ (∀ j, 0 < q j) ∧
      (∑ j : Fin n, p j = 1) ∧ (∑ j : Fin n, q j = 1) ∧ (∃ j : Fin n, p j ≠ q j)) :
    EpistemicDerivation .hypothesis
      (CrossEnt.klDiv (applyMat T p) (applyMat T q) < CrossEnt.klDiv p q) :=
  EpistemicDerivation.liftHypothesis hH fun h =>
    let ⟨hTpos, hTcol, hp, hq, hpSum, hqSum, hne⟩ := hbridge h
    EpistemicDerivation.formalProof
      (klDiv_markov_strict_of_ne hTpos hTcol hp hq hpSum hqSum hne)

end KlDpiEq
