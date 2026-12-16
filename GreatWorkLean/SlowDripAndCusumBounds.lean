/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cumulative Slow-Drip Drift and Nonnegative CUSUM Bounds (`[FORMAL]`)

Formalizes exact rational Page-Hinkley / nonnegative CUSUM accumulator bounds over `ℚ`:
1. **Nonnegativity & append composition:** `cusumStep k acc x = max 0 (acc + x - k)` preserves
   `0 ≤ acc` across arbitrary trace folds and composes associatively under list append.
2. **Benign slack invariance:** Whenever every sample satisfies `x ≤ k`, `cusum k 0 xs = 0`.
3. **Linear drift accumulation & alarm guarantee:** Under constant bias `x = k + ε` (`0 ≤ ε`),
   `cusum k 0 (replicate n (k + ε)) = (n : ℚ) * ε`, guaranteeing that for any positive slack
   excess (`k < s`) and any alarm threshold `H ≥ 0`, there exists a finite step horizon `n`
   whose trajectory passes every per-step ceiling `≤ s` while tripping `H < cusum k 0 xs`.
4. **Epistemic ledger gating:** `cusum_formal_gate` and `cusum_hyp_gate` enforce `.formal` vs.
   `.hypothesis` separation.
-/

namespace CusumBounds

/-- Single nonnegative CUSUM accumulator step with slack reference `k`. -/
@[expose] public def cusumStep (k acc x : ℚ) : ℚ :=
  max 0 (acc + x - k)

/-- Folded nonnegative CUSUM statistic over a rational observation trace. -/
@[expose] public def cusum (k acc : ℚ) : List ℚ → ℚ
  | [] => acc
  | x :: xs => cusum k (cusumStep k acc x) xs

/-- Single CUSUM step is always nonnegative. -/
public theorem cusum_step_nonneg (k acc x : ℚ) : 0 ≤ cusumStep k acc x :=
  le_max_left 0 (acc + x - k)

/-- Starting from `0 ≤ acc`, the folded CUSUM statistic remains nonnegative. -/
public theorem cusum_nonneg (k : ℚ) {acc : ℚ} (hacc : 0 ≤ acc) (xs : List ℚ) :
    0 ≤ cusum k acc xs := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih => exact ih (cusum_step_nonneg k acc x)

/-- Folding CUSUM over a concatenated trace composes sequentially. -/
public theorem cusum_append (k acc : ℚ) (xs ys : List ℚ) :
    cusum k acc (xs ++ ys) = cusum k (cusum k acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (cusumStep k acc x)

/-- Single-step monotonicity in the accumulator argument. -/
public theorem cusum_step_mono {k a b x : ℚ} (hab : a ≤ b) :
    cusumStep k a x ≤ cusumStep k b x :=
  max_le_max_left 0 (by linarith)

/-- Folded CUSUM is monotone in its initial accumulator. -/
public theorem cusum_monotone_acc (k : ℚ) {a b : ℚ} (hab : a ≤ b) (xs : List ℚ) :
    cusum k a xs ≤ cusum k b xs := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x xs ih => exact ih (cusum_step_mono hab)

/-- If every sample stays at or below slack `k`, starting at `0` keeps CUSUM at `0`. -/
public theorem cusum_zero_of_le_slack (k : ℚ) (xs : List ℚ) (hle : ∀ x ∈ xs, x ≤ k) :
    cusum k 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x ≤ k := hle x (by simp)
      have hstep : cusumStep k 0 x = 0 := by
        unfold cusumStep
        exact max_eq_left (by linarith)
      simp only [cusum, hstep]
      exact ih (fun y hy => hle y (by simp [hy]))

/-- Constant positive drift `k + ε` (`0 ≤ ε`) starting at `acc ≥ 0` adds `n * ε`. -/
public theorem cusum_const_add (k acc ε : ℚ) (hacc : 0 ≤ acc) (hε : 0 ≤ ε) (n : ℕ) :
    cusum k acc (List.replicate n (k + ε)) = acc + (n : ℚ) * ε := by
  induction n generalizing acc with
  | zero => simp [cusum]
  | succ m ih =>
      have hnonneg : (0 : ℚ) ≤ acc + (k + ε) - k := by linarith
      have hstep : cusumStep k acc (k + ε) = acc + ε := by
        unfold cusumStep
        rw [max_eq_right hnonneg]
        ring
      simp only [List.replicate_succ, cusum, hstep]
      rw [ih (acc + ε) (by linarith)]
      push_cast
      ring

/-- Exact zero-init constant drift formula: `cusum k 0 (replicate n (k + ε)) = n * ε`. -/
public theorem cusum_const_drift (k ε : ℚ) (hε : 0 ≤ ε) (n : ℕ) :
    cusum k 0 (List.replicate n (k + ε)) = (n : ℚ) * ε := by
  rw [cusum_const_add k 0 ε le_rfl hε n, zero_add]

/-- Any per-step cap `s > k` admits a finite slow-drip trace exceeding alarm threshold `H`. -/
public theorem slow_drip_alarm_exists (k s H : ℚ) (hks : k < s) (hH : 0 ≤ H) :
    ∃ xs : List ℚ, (∀ x ∈ xs, x ≤ s) ∧ H < cusum k 0 xs := by
  have hε : 0 < s - k := sub_pos.mpr hks
  set q : ℚ := H / (s - k)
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
  refine ⟨List.replicate n s, ?_, ?_⟩
  · intro x hx
    rw [List.mem_replicate] at hx
    exact le_of_eq hx.2
  · have hs : s = k + (s - k) := by ring
    conv_rhs => rw [hs]
    rw [cusum_const_drift k (s - k) (le_of_lt hε) n]
    have hmul := mul_lt_mul_of_pos_right hn hε
    change (H / (s - k)) * (s - k) < (n : ℚ) * (s - k) at hmul
    rwa [div_mul_cancel₀ H (ne_of_gt hε)] at hmul

/-- Concrete rational witness: step cap `s = 2` with slack `k = 1` trips `H = 3` in 4 steps. -/
public theorem per_step_vs_cusum_witness :
    let xs : List ℚ := [2, 2, 2, 2]
    (∀ x ∈ xs, x ≤ (2 : ℚ)) ∧ (3 : ℚ) < cusum 1 0 xs := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [cusum, cusumStep]

/-! ### Epistemic Ledger Gates -/

/-- Formal certificate wrapping the slow-drip CUSUM alarm guarantee. -/
public theorem cusum_formal_gate :
    EpistemicDerivation .formal
      (∀ k s H : ℚ, k < s → 0 ≤ H →
        ∃ xs : List ℚ, (∀ x ∈ xs, x ≤ s) ∧ H < cusum k 0 xs) :=
  EpistemicDerivation.formalProof slow_drip_alarm_exists

/-- Empirical telemetry calibration threshold stays explicitly quarantined as `[HYPOTHESIS]`. -/
public theorem cusum_hyp_gate (k s H : ℚ) (hH : 0 ≤ H) :
    EpistemicDerivation .hypothesis
      (∃ xs : List ℚ, (∀ x ∈ xs, x ≤ s) ∧ H < cusum k 0 xs) := by
  refine EpistemicDerivation.liftHypothesis
    (EpistemicDerivation.hypothesisClaim (P := k < s)) ?_
  intro hks
  exact EpistemicDerivation.formalProof (slow_drip_alarm_exists k s H hks hH)

end CusumBounds
