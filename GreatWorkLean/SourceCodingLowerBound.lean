/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.KraftBitCost
public import GreatWorkLean.MarkovShannonInseparability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shannon Noiseless Source-Coding Lower Bound and Prefix-Free Tightness

Unifies `GreatWorkLean.KraftBitCost` (`PrefixFree`, `kraftSum`, `kraft_sum_le_one`) and
`GreatWorkLean.MarkovShannonInseparability` (`klPointwise`) to prove the finite-alphabet source
coding lower bound for prefix-free binary codes `C : Finset (List Bool)`:
1. Normalized Kraft distribution `kraftWeight C w = (1 / 2) ^ w.length / kraftSum C` is
   strictly positive (`kraftWeight_pos`) and sums to `1` (`kraftWeight_sum_one`) on nonempty `C`.
2. **Exact coding redundancy gap (`sourceCoding_gap_eq`):**
   `expectedLen p C * log 2 - subEntropy p C` equals `∑ kl - log (kraftSum C)`.
3. **Shannon Source-Coding Bound (`sourceCoding_lower_bound`):** For any nonempty prefix-free
   code `C` and positive normalized distribution `p` on `C`,
   `subEntropy p C ≤ expectedLen p C * log 2`.
4. **Tightness Characterization (`sourceCoding_tight_iff`):** Equality holds if and only if the
   code saturates Kraft's inequality (`kraftSum C = 1`) and matches exact dyadic weights
   (`∀ w ∈ C, p w = (1 / 2) ^ w.length`).
5. Corollaries: strict positivity of expected length on non-degenerate priors
   (`sourceCoding_bits_pos`) and uniform length entropy bound (`uniform_entropy_le`).
-/

namespace SourceCode

open KraftCode

/-- Normalized Kraft reference distribution `(1 / 2)^w.length / kraftSum C`. -/
@[expose] public noncomputable def kraftWeight (C : Finset (List Bool)) (w : List Bool) : ℝ :=
  (1 / 2 : ℝ) ^ w.length / kraftSum C

/-- Expected binary codeword length `∑ w ∈ C, p w * w.length`. -/
@[expose] public noncomputable def expectedLen (p : List Bool → ℝ) (C : Finset (List Bool)) : ℝ :=
  ∑ w ∈ C, p w * (w.length : ℝ)

/-- Subset Shannon entropy `∑ w ∈ C, (-p w * Real.log (p w))`. -/
@[expose] public noncomputable def subEntropy (p : List Bool → ℝ) (C : Finset (List Bool)) : ℝ :=
  ∑ w ∈ C, (-p w * Real.log (p w))

private theorem kraftSum_pos {C : Finset (List Bool)} (hC : C.Nonempty) : 0 < kraftSum C := by
  unfold kraftSum
  refine Finset.sum_pos (fun w _ => ?_) hC
  positivity

/-- Normalized Kraft weights are strictly positive on any nonempty codebook. -/
public theorem kraftWeight_pos {C : Finset (List Bool)} (hC : C.Nonempty) (w : List Bool) :
    0 < kraftWeight C w := by
  unfold kraftWeight
  exact div_pos (by positivity) (kraftSum_pos hC)

/-- Normalized Kraft weights sum to `1` over any nonempty codebook. -/
public theorem kraftWeight_sum_one {C : Finset (List Bool)} (hC : C.Nonempty) :
    ∑ w ∈ C, kraftWeight C w = 1 := by
  unfold kraftWeight
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  change kraftSum C * (kraftSum C)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (kraftSum_pos hC))

/-- Exact source-coding gap identity:
`expectedLen p C * log 2 - subEntropy p C` equals
`∑ klPointwise (p w) (kraftWeight C w) - log (kraftSum C)`. -/
public theorem sourceCoding_gap_eq {C : Finset (List Bool)} (hC : C.Nonempty)
    {p : List Bool → ℝ} (hp : ∀ w ∈ C, 0 < p w) (hpSum : ∑ w ∈ C, p w = 1) :
    expectedLen p C * Real.log 2 - subEntropy p C =
      (∑ w ∈ C, klPointwise (p w) (kraftWeight C w)) - Real.log (kraftSum C) := by
  have hZ : 0 < kraftSum C := kraftSum_pos hC
  have hpt : ∀ w ∈ C, klPointwise (p w) (kraftWeight C w) =
      p w * Real.log (p w) + p w * (w.length : ℝ) * Real.log 2 + p w * Real.log (kraftSum C) -
        (p w - kraftWeight C w) := by
    intro w hw
    unfold klPointwise kraftWeight
    have hpw : 0 < p w := hp w hw
    have hkw : 0 < (1 / 2 : ℝ) ^ w.length / kraftSum C := div_pos (by positivity) hZ
    rw [Real.log_div (ne_of_gt hpw) (ne_of_gt hkw)]
    rw [Real.log_div (by positivity) (ne_of_gt hZ)]
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  rw [Finset.sum_congr rfl hpt]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsumL : ∑ w ∈ C, p w * (w.length : ℝ) * Real.log 2 = expectedLen p C * Real.log 2 := by
    unfold expectedLen
    rw [Finset.sum_mul]
  have hsumZ : ∑ w ∈ C, p w * Real.log (kraftSum C) = Real.log (kraftSum C) := by
    rw [← Finset.sum_mul, hpSum, one_mul]
  have hsumH : ∑ w ∈ C, p w * Real.log (p w) = -subEntropy p C := by
    unfold subEntropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro w _
    ring
  rw [hsumL, hsumZ, hpSum, kraftWeight_sum_one hC, hsumH]
  ring

/-- Shannon Source-Coding Lower Bound: for every nonempty prefix-free binary code `C` and positive
normalized distribution `p`, `subEntropy p C ≤ expectedLen p C * Real.log 2`. -/
public theorem sourceCoding_lower_bound {C : Finset (List Bool)} (hC : C.Nonempty)
    (hpf : PrefixFree C) {p : List Bool → ℝ} (hp : ∀ w ∈ C, 0 < p w)
    (hpSum : ∑ w ∈ C, p w = 1) :
    subEntropy p C ≤ expectedLen p C * Real.log 2 := by
  have hgap := sourceCoding_gap_eq hC hp hpSum
  have hkl : 0 ≤ ∑ w ∈ C, klPointwise (p w) (kraftWeight C w) :=
    Finset.sum_nonneg fun w hw => klPointwise_nonneg (hp w hw) (kraftWeight_pos hC w)
  have hkraft : kraftSum C ≤ 1 := kraft_sum_le_one hpf
  have hlogZ : Real.log (kraftSum C) ≤ 0 := Real.log_nonpos (le_of_lt (kraftSum_pos hC)) hkraft
  linarith

/-- Tightness iff: `subEntropy p C = expectedLen p C * log 2` holds iff `C` saturates Kraft's
inequality (`kraftSum C = 1`) and `p` assigns exact dyadic weights `(1 / 2) ^ w.length`. -/
public theorem sourceCoding_tight_iff {C : Finset (List Bool)} (hC : C.Nonempty)
    (hpf : PrefixFree C) {p : List Bool → ℝ} (hp : ∀ w ∈ C, 0 < p w)
    (hpSum : ∑ w ∈ C, p w = 1) :
    subEntropy p C = expectedLen p C * Real.log 2 ↔
      kraftSum C = 1 ∧ ∀ w ∈ C, p w = (1 / 2 : ℝ) ^ w.length := by
  have hgap := sourceCoding_gap_eq hC hp hpSum
  have hkl : 0 ≤ ∑ w ∈ C, klPointwise (p w) (kraftWeight C w) :=
    Finset.sum_nonneg fun w hw => klPointwise_nonneg (hp w hw) (kraftWeight_pos hC w)
  have hZpos : 0 < kraftSum C := kraftSum_pos hC
  have hkraft : kraftSum C ≤ 1 := kraft_sum_le_one hpf
  have hlogZ : Real.log (kraftSum C) ≤ 0 := Real.log_nonpos (le_of_lt hZpos) hkraft
  constructor
  · intro heq
    have hkl0 : ∑ w ∈ C, klPointwise (p w) (kraftWeight C w) = 0 := by linarith
    have hlog0 : Real.log (kraftSum C) = 0 := by linarith
    have hZ1 : kraftSum C = 1 := by
      rcases (Real.log_eq_zero.mp hlog0) with h | h | h
      · linarith
      · exact h
      · linarith
    refine ⟨hZ1, fun w hw => ?_⟩
    have hklw := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu =>
      klPointwise_nonneg (hp u hu) (kraftWeight_pos hC u))).mp hkl0 w hw
    have hpkw := (klPointwise_eq_zero_iff (hp w hw) (kraftWeight_pos hC w)).mp hklw
    unfold kraftWeight at hpkw
    simpa [hZ1] using hpkw
  · rintro ⟨hZ1, hdyad⟩
    have hlog0 : Real.log (kraftSum C) = 0 := by rw [hZ1, Real.log_one]
    have hkl0 : ∑ w ∈ C, klPointwise (p w) (kraftWeight C w) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hpw := hdyad w hw
      have hkw : kraftWeight C w = p w := by
        unfold kraftWeight
        rw [hZ1, div_one, hpw]
      rw [hkw]
      exact (klPointwise_eq_zero_iff (hp w hw) (hp w hw)).mpr rfl
    linarith

/-- Non-trivial distributions on prefix-free codes require strictly positive expected length. -/
public theorem sourceCoding_bits_pos {C : Finset (List Bool)} (hC : C.Nonempty)
    (hpf : PrefixFree C) {p : List Bool → ℝ} (hp : ∀ w ∈ C, 0 < p w)
    (hpSum : ∑ w ∈ C, p w = 1) (hNontriv : ∃ w ∈ C, p w < 1) :
    0 < expectedLen p C := by
  have hbd := sourceCoding_lower_bound hC hpf hp hpSum
  rcases hNontriv with ⟨w₀, hw₀C, hw₀lt⟩
  have hpt_pos : ∀ w ∈ C, 0 ≤ -p w * Real.log (p w) := fun w hw => by
    have hle : p w ≤ 1 := by
      have h1 : p w ≤ ∑ u ∈ C, p u :=
        Finset.single_le_sum (fun u hu => le_of_lt (hp u hu)) hw
      linarith
    have hlog := Real.log_nonpos (le_of_lt (hp w hw)) hle
    nlinarith [hp w hw]
  have hw₀_pos : 0 < -p w₀ * Real.log (p w₀) := by
    have hlog := Real.log_neg (hp w₀ hw₀C) hw₀lt
    nlinarith [hp w₀ hw₀C]
  have hHpos : 0 < subEntropy p C := by
    unfold subEntropy
    refine Finset.sum_pos' hpt_pos ⟨w₀, hw₀C, hw₀_pos⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- Uniform length specialization: any distribution over fixed-length `b` prefix-free words has
Shannon entropy at most `b * log 2`. -/
public theorem uniform_entropy_le {C : Finset (List Bool)} (hC : C.Nonempty)
    (hpf : PrefixFree C) (b : ℕ) (hlen : ∀ w ∈ C, w.length = b)
    {p : List Bool → ℝ} (hp : ∀ w ∈ C, 0 < p w) (hpSum : ∑ w ∈ C, p w = 1) :
    subEntropy p C ≤ (b : ℝ) * Real.log 2 := by
  have hbd := sourceCoding_lower_bound hC hpf hp hpSum
  have hexp : expectedLen p C = b := by
    unfold expectedLen
    have hpt : ∀ w ∈ C, p w * (w.length : ℝ) = p w * (b : ℝ) := fun w hw => by
      rw [hlen w hw]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hpSum, one_mul]
  rwa [hexp] at hbd

end SourceCode
