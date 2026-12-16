/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.SlowDripAndCusumBounds
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Key CUSUM Dilution vs. Aggregate L1 Flux Accounting (`[FORMAL]`)

Extends `GreatWorkLean.SlowDripAndCusumBounds` to multi-channel observation streams
`xs : Fin d → ℚ`:
1. **Per-key CUSUM blind spot (`perKeyFold_zero_of_le`):** Running an independent slack-`k`
   CUSUM on each coordinate keeps every single coordinate's accumulator at `0` forever whenever
   every coordinate stays `≤ k`.
2. **Aggregate L1 flux escapes dilution (`dilution_escapes_per_key`):** When `d ≥ 2` and each
   coordinate carries `k > 0`, the aggregate sum `∑ i, xs i = d * k` exceeds `k` by `(d - 1) * k`,
   so an aggregate CUSUM crosses any alarm threshold `H ≥ 0` in finitely many steps while every
   per-key CUSUM stays identically `0`.
3. **Single-hot dominance (`agg_catches_single_hot`):** For nonnegative coordinate fluxes, the
   aggregate step dominates any single coordinate step (`cusumStep k 0 (xs j) ≤ aggStep k 0 xs`).
-/

namespace MultiCusum

open scoped BigOperators
open CusumBounds

/-- Independent per-coordinate CUSUM fold for coordinate `i : Fin d`. -/
@[expose] public def perKeyFold {d : ℕ} (k : ℚ) (i : Fin d) (acc : ℚ) :
    List (Fin d → ℚ) → ℚ
  | [] => acc
  | v :: vs => perKeyFold k i (cusumStep k acc (v i)) vs

/-- Aggregate L1 CUSUM step summing across all `d` coordinates before applying slack `k`. -/
@[expose] public def aggStep {d : ℕ} (k acc : ℚ) (v : Fin d → ℚ) : ℚ :=
  cusumStep k acc (∑ i : Fin d, v i)

/-- Aggregate L1 CUSUM fold over a multi-channel trace. -/
@[expose] public def aggFold {d : ℕ} (k acc : ℚ) : List (Fin d → ℚ) → ℚ
  | [] => acc
  | v :: vs => aggFold k (aggStep k acc v) vs

/-- Single-step zero property when coordinate `i` stays at or below slack `k`. -/
public theorem perKeyStep_zero_of_le {k x : ℚ} (hx : x ≤ k) :
    cusumStep k 0 x = 0 := by
  unfold cusumStep
  exact max_eq_left (by linarith)

/-- If every coordinate sample stays `≤ k`, every per-key CUSUM stays `0` forever. -/
public theorem perKeyFold_zero_of_le {d : ℕ} (k : ℚ) (tr : List (Fin d → ℚ))
    (hle : ∀ v ∈ tr, ∀ i : Fin d, v i ≤ k) (i : Fin d) :
    perKeyFold k i 0 tr = 0 := by
  induction tr with
  | nil => rfl
  | cons v vs ih =>
      have hv : v i ≤ k := hle v (by simp) i
      simp only [perKeyFold, perKeyStep_zero_of_le hv]
      exact ih (fun w hw j => hle w (by simp [hw]) j)

/-- Constant aggregate vector `v` with sum `k + ε` (`0 ≤ ε`) drives `aggFold` to `n * ε`. -/
public theorem aggFold_const_drift {d : ℕ} (k ε : ℚ) (hε : 0 ≤ ε)
    (v : Fin d → ℚ) (hv : (∑ i : Fin d, v i) = k + ε) (n : ℕ) :
    aggFold k 0 (List.replicate n v) = (n : ℚ) * ε := by
  have hfold : ∀ (m : ℕ) (acc : ℚ), 0 ≤ acc →
      aggFold k acc (List.replicate m v) = acc + (m : ℚ) * ε := by
    intro m
    induction m with
    | zero => intro acc _; simp [aggFold]
    | succ r ih =>
        intro acc hacc
        have hnonneg : (0 : ℚ) ≤ acc + (∑ i : Fin d, v i) - k := by linarith
        have hstep : aggStep k acc v = acc + ε := by
          unfold aggStep cusumStep
          rw [max_eq_right hnonneg, hv]
          ring
        simp only [List.replicate_succ, aggFold, hstep]
        rw [ih (acc + ε) (by linarith)]
        push_cast
        ring
  rw [hfold n 0 le_rfl, zero_add]

/-- Multi-key dilution theorem: for `d ≥ 2`, `0 < k`, and any threshold `H ≥ 0`,
splitting `k` across all `d` keys keeps every per-key CUSUM at `0` while `aggFold` exceeds `H`. -/
public theorem dilution_escapes_per_key {d : ℕ} (hd : 2 ≤ d) (k H : ℚ)
    (hk : 0 < k) (hH : 0 ≤ H) :
    ∃ tr : List (Fin d → ℚ),
      (∀ i : Fin d, perKeyFold k i 0 tr = 0) ∧ H < aggFold k 0 tr := by
  set v : Fin d → ℚ := fun _ => k
  have hsum : (∑ _i : Fin d, v _i) = (d : ℚ) * k := by
    simp [v]
  have hd_rat : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hε : 0 < ((d : ℚ) - 1) * k := by nlinarith
  set ε : ℚ := ((d : ℚ) - 1) * k
  have hv_split : (∑ i : Fin d, v i) = k + ε := by
    rw [hsum]
    simp only [ε]
    ring
  set q : ℚ := H / ε
  have hq0 : 0 ≤ q := div_nonneg hH (le_of_lt hε)
  have hqnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
  have hqnum0 : (0 : ℚ) ≤ (q.num : ℚ) := by exact_mod_cast hqnum_nonneg
  have hq_le_num : q ≤ (q.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [div_le_iff₀ hden_pos]
    exact le_mul_of_one_le_right hqnum0 hden1
  have hm_int : q.num = (q.num.toNat : ℤ) := (Int.toNat_of_nonneg hqnum_nonneg).symm
  have hm_rat : (q.num : ℚ) = (q.num.toNat : ℚ) := by exact_mod_cast hm_int
  set n : ℕ := q.num.toNat + 1
  have hn : q < (n : ℚ) := by
    have hstep : (q.num.toNat : ℚ) < ((q.num.toNat + 1 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact lt_of_le_of_lt (hq_le_num.trans_eq hm_rat) hstep
  refine ⟨List.replicate n v, ?_, ?_⟩
  · intro i
    apply perKeyFold_zero_of_le
    intro w hw j
    rw [List.mem_replicate] at hw
    rw [hw.2]
  · rw [aggFold_const_drift k ε (le_of_lt hε) v hv_split n]
    have hmul := mul_lt_mul_of_pos_right hn hε
    change (H / ε) * ε < (n : ℚ) * ε at hmul
    rwa [div_mul_cancel₀ H (ne_of_gt hε)] at hmul

/-- On nonnegative coordinate payloads, `aggStep` captures any single hot coordinate as well. -/
public theorem agg_catches_single_hot {d : ℕ} (k acc : ℚ) (v : Fin d → ℚ)
    (hnonneg : ∀ i : Fin d, 0 ≤ v i) (j : Fin d) :
    cusumStep k acc (v j) ≤ aggStep k acc v := by
  unfold aggStep cusumStep
  apply max_le_max_left 0
  have hle : v j ≤ ∑ i : Fin d, v i :=
    Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)
  linarith

/-- Concrete 4-key witness: `![1, 1, 1, 1]` over 3 steps leaves all 4 per-key CUSUMs at `0`
while `aggFold 1 0` hits `9 > 8`. -/
public theorem dilution_witness_4d :
    let v : Fin 4 → ℚ := ![1, 1, 1, 1]
    let tr : List (Fin 4 → ℚ) := [v, v, v]
    (∀ i : Fin 4, perKeyFold 1 i 0 tr = 0) ∧ (8 : ℚ) < aggFold 1 0 tr := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [perKeyFold, cusumStep]
  · norm_num [aggFold, aggStep, cusumStep, Fin.sum_univ_four]

/-! ### Epistemic Ledger Gates -/

/-- Formal certificate wrapping `dilution_escapes_per_key`. -/
public theorem multi_cusum_formal_gate :
    EpistemicDerivation .formal
      (∀ (d : ℕ), 2 ≤ d → ∀ k H : ℚ, 0 < k → 0 ≤ H →
        ∃ tr : List (Fin d → ℚ),
          (∀ i : Fin d, perKeyFold k i 0 tr = 0) ∧ H < aggFold k 0 tr) :=
  EpistemicDerivation.formalProof (fun _ hd k H hk hH => dilution_escapes_per_key hd k H hk hH)

/-- Deployed multi-key slack choices remain explicitly quarantined as `[HYPOTHESIS]`. -/
public theorem multi_cusum_hyp_gate {d : ℕ} (hd : 2 ≤ d) (k H : ℚ) (hH : 0 ≤ H) :
    EpistemicDerivation .hypothesis
      (∃ tr : List (Fin d → ℚ),
        (∀ i : Fin d, perKeyFold k i 0 tr = 0) ∧ H < aggFold k 0 tr) := by
  refine EpistemicDerivation.liftHypothesis
    (EpistemicDerivation.hypothesisClaim (P := 0 < k)) ?_
  intro hk
  exact EpistemicDerivation.formalProof (dilution_escapes_per_key hd k H hk hH)

end MultiCusum
