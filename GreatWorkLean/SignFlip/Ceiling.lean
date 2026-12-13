/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import GreatWorkLean.SignFlip.Residue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# No invented flips, and slow drift is registered

The residue counter never exceeds the zero-removing counter. A one-directional run that sums past
`τ` is registered when the residue already points the same way.
-/

@[expose] public section

namespace SignFlip

/-! ## 1. Safety Ceiling: No False Positives (`flipCount τ xs ≤ rawFlipCount xs`) -/

private theorem sgnZ_add_eq_of_small {τ acc x : ℚ}
    (hacc : |acc| ≤ τ) (_hx : |x| ≤ τ) (hsum : τ < |acc + x|) :
    sgnZ (acc + x) = sgnZ x := by
  rcases sgnZ_cases x with ⟨hx0, _⟩ | ⟨hx0, sx⟩ | ⟨hx0, sx⟩
  · exfalso; rw [hx0, add_zero] at hsum; exact absurd hacc (not_le_of_gt hsum)
  · have hpos : 0 < acc + x := by
      by_contra hle
      push Not at hle
      have h1 : |acc + x| = -(acc + x) := abs_of_nonpos hle
      have h2 : |acc| = -acc := abs_of_nonpos (by linarith)
      linarith
    rcases sgnZ_cases (acc + x) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h hpos.ne'
    · rw [h, sx]
    · exact absurd hpos (not_lt_of_gt h)
  · have hneg : acc + x < 0 := by
      by_contra hge
      push Not at hge
      have h1 : |acc + x| = acc + x := abs_of_nonneg hge
      have h2 : |acc| = acc := abs_of_nonneg (by linarith)
      linarith
    rcases sgnZ_cases (acc + x) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h hneg.ne
    · exact absurd hneg (not_lt_of_gt h)
    · rw [h, sx]

private theorem nfp_inv (τ : ℚ) (hτ : 0 ≤ τ) (xs : List ℚ) :
    ∀ (st : State) (p : ℚ),
      |st.acc| ≤ τ →
      (st.lastSign = 0 ∨ st.lastSign = 1 ∨ st.lastSign = -1) →
      (st.lastSign ≠ 0 → p ≠ 0) →
      (run τ st xs).flips
        ≤ st.flips
          + (if st.lastSign * sgnZ p < 0 then 1 else 0)
          + adj (p :: xs.filter (fun x => decide (x ≠ 0))) := by
  induction xs with
  | nil =>
    intro st p _ _ _
    simp [run, adj]
  | cons x rest ih =>
    intro st p hacc hl hlp
    have hrun : run τ st (x :: rest) = run τ (step τ st x) rest := rfl
    rw [hrun]
    by_cases hx0 : x = 0
    · subst hx0
      rw [step_zero τ hτ st hacc]
      have hf : ((0 : ℚ) :: rest).filter (fun y => decide (y ≠ 0))
          = rest.filter (fun y => decide (y ≠ 0)) := by simp
      rw [hf]
      exact ih st p hacc hl hlp
    · have hf : (x :: rest).filter (fun y => decide (y ≠ 0))
          = x :: rest.filter (fun y => decide (y ≠ 0)) := by simp [hx0]
      rw [hf, adj]
      have hsx : sgnZ x = 1 ∨ sgnZ x = -1 := by
        rcases sgnZ_cases x with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h hx0
        · exact Or.inl h
        · exact Or.inr h
      by_cases h1 : τ < |x|
      · have hstep : step τ st x = emit st x := by unfold step; rw [ite_eq_left h1]
        rw [hstep]
        have H := ih (emit st x) x (by simpa [emit] using hτ) (Or.inr hsx) (fun _ => hx0)
        have hzero : ¬ ((emit st x).lastSign * sgnZ x < 0) := by
          simp only [emit]; rcases hsx with s | s <;> rw [s] <;> decide
        rw [ite_eq_right hzero] at H
        have key : (emit st x).flips
            ≤ st.flips
              + (if st.lastSign * sgnZ p < 0 then 1 else 0)
              + (if p * x < 0 then 1 else 0) := by
          simp only [emit, mul_neg_iff_sgnZ p x]
          rcases sgnZ_cases p with ⟨hp, sp⟩ | ⟨_, sp⟩ | ⟨_, sp⟩
          · have hl0 : st.lastSign = 0 := by
              by_contra hne
              exact hlp hne hp
            rw [hl0, sp]; simp
          · rcases hl with l | l | l <;> rcases hsx with s | s <;> simp [l, sp, s]
            omega
          · rcases hl with l | l | l <;> rcases hsx with s | s <;> simp [l, sp, s]
            omega
        omega
      · by_cases h2 : τ < |st.acc + x|
        · have hstep : step τ st x = emit st (st.acc + x) := by
            unfold step; rw [ite_eq_right h1, ite_eq_left h2]
          rw [hstep]
          have hse : sgnZ (st.acc + x) = sgnZ x :=
            sgnZ_add_eq_of_small hacc (le_of_not_gt h1) h2
          have H := ih (emit st (st.acc + x)) x (by simpa [emit] using hτ)
            (Or.inr (by simp only [emit, hse]; exact hsx)) (fun _ => hx0)
          have hzero : ¬ ((emit st (st.acc + x)).lastSign * sgnZ x < 0) := by
            simp only [emit, hse]; rcases hsx with s | s <;> rw [s] <;> decide
          rw [ite_eq_right hzero] at H
          have key : (emit st (st.acc + x)).flips
              ≤ st.flips
                + (if st.lastSign * sgnZ p < 0 then 1 else 0)
                + (if p * x < 0 then 1 else 0) := by
            simp only [emit, hse, mul_neg_iff_sgnZ p x]
            rcases sgnZ_cases p with ⟨hp, sp⟩ | ⟨_, sp⟩ | ⟨_, sp⟩
            · have hl0 : st.lastSign = 0 := by
                by_contra hne
                exact hlp hne hp
              rw [hl0, sp]; simp
            · rcases hl with l | l | l <;> rcases hsx with s | s <;> simp [l, sp, s]
              omega
            · rcases hl with l | l | l <;> rcases hsx with s | s <;> simp [l, sp, s]
              omega
          omega
        · have hstep : step τ st x = { st with acc := st.acc + x } := by
            unfold step; rw [ite_eq_right h1, ite_eq_right h2]
          rw [hstep]
          have hacc' : |st.acc + x| ≤ τ := le_of_not_gt h2
          have H := ih { st with acc := st.acc + x } x hacc' hl (fun _ => hx0)
          have H' : (run τ { st with acc := st.acc + x } rest).flips
              ≤ st.flips + (if st.lastSign * sgnZ x < 0 then 1 else 0)
                + adj (x :: rest.filter (fun y => decide (y ≠ 0))) := H
          have key : (if st.lastSign * sgnZ x < 0 then 1 else 0)
              ≤ (if st.lastSign * sgnZ p < 0 then 1 else 0)
                + (if p * x < 0 then 1 else 0) := by
            simp only [mul_neg_iff_sgnZ p x]
            rcases hl with l | l | l
            · simp [l]
            · rcases sgnZ_cases p with ⟨hp, _⟩ | ⟨_, sp⟩ | ⟨_, sp⟩
              · exact absurd hp (hlp (by omega))
              · rcases hsx with s | s <;> simp [l, sp, s]
              · rcases hsx with s | s <;> simp [l, sp, s]
            · rcases sgnZ_cases p with ⟨hp, _⟩ | ⟨_, sp⟩ | ⟨_, sp⟩
              · exact absurd hp (hlp (by omega))
              · rcases hsx with s | s <;> simp [l, sp, s]
              · rcases hsx with s | s <;> simp [l, sp, s]
          omega

/-- Safety ceiling: `flipCount` never invents a flip beyond raw nonzero sign changes. -/
theorem flipCount_le_rawFlipCount (τ : ℚ) (hτ : 0 ≤ τ) (xs : List ℚ) :
    flipCount τ xs ≤ rawFlipCount xs := by
  unfold rawFlipCount nonzeroOnly
  have H := nfp_inv τ hτ xs init 0 (by simpa [init] using hτ)
    (Or.inl rfl) (fun h => absurd rfl h)
  have h0 : adj (0 :: xs.filter (fun x => decide (x ≠ 0)))
      = adj (xs.filter (fun x => decide (x ≠ 0))) := by
    cases xs.filter (fun x => decide (x ≠ 0)) <;> simp [adj]
  rw [h0] at H
  simpa [init, flipCount, sgnZ] using H

/-! ## 2. General Drift Theorem (ZERO-DRIFT-GENERAL) -/

private theorem run_pos_preserves (τ : ℚ) (_hτ : 0 ≤ τ) (ys : List ℚ)
    (hy : ∀ y ∈ ys, 0 < y) :
    ∀ st : State, 0 ≤ st.acc →
      0 ≤ (run τ st ys).acc
      ∧ st.flips ≤ (run τ st ys).flips
      ∧ (st.lastSign = 1 → (run τ st ys).lastSign = 1)
      ∧ ((run τ st ys).lastSign ≠ 1 →
          (run τ st ys).acc = st.acc + ys.sum ∧ (run τ st ys).lastSign = st.lastSign) := by
  induction ys with
  | nil =>
    intro st hacc
    simp [run, hacc]
  | cons y rest ih =>
    intro st hacc
    have hy0 : 0 < y := hy y (by simp)
    have hrest : ∀ z ∈ rest, 0 < z := fun z hz => hy z (by simp [hz])
    have hrun : run τ st (y :: rest) = run τ (step τ st y) rest := rfl
    rw [hrun]
    have hsgn : ∀ q : ℚ, 0 < q → sgnZ q = 1 := by
      intro q hq
      rcases sgnZ_cases q with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
      · linarith
    by_cases h1 : τ < |y|
    · have hstep : step τ st y = emit st y := by unfold step; rw [ite_eq_left h1]
      rw [hstep]
      have hsy : sgnZ y = 1 := hsgn y hy0
      have H := ih hrest (emit st y) (by simp [emit])
      have hls : (emit st y).lastSign = 1 := by simp [emit, hsy]
      have hfin : (run τ (emit st y) rest).lastSign = 1 := H.2.2.1 hls
      refine ⟨H.1, ?_, fun _ => hfin, fun hne => absurd hfin hne⟩
      have hf : st.flips ≤ (emit st y).flips := by simp [emit]
      omega
    · by_cases h2 : τ < |st.acc + y|
      · have hstep : step τ st y = emit st (st.acc + y) := by
          unfold step; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hstep]
        have hsy : sgnZ (st.acc + y) = 1 := hsgn (st.acc + y) (by linarith)
        have H := ih hrest (emit st (st.acc + y)) (by simp [emit])
        have hls : (emit st (st.acc + y)).lastSign = 1 := by simp [emit, hsy]
        have hfin : (run τ (emit st (st.acc + y)) rest).lastSign = 1 := H.2.2.1 hls
        refine ⟨H.1, ?_, fun _ => hfin, fun hne => absurd hfin hne⟩
        have hf : st.flips ≤ (emit st (st.acc + y)).flips := by simp [emit]
        omega
      · have hstep : step τ st y = { st with acc := st.acc + y } := by
          unfold step; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hstep]
        have H := ih hrest { st with acc := st.acc + y } (by linarith)
        refine ⟨H.1, H.2.1, H.2.2.1, ?_⟩
        intro hne
        have hne' := H.2.2.2 hne
        refine ⟨?_, hne'.2⟩
        rw [hne'.1, List.sum_cons]
        ring

private theorem run_pos_flip_of_neg (τ : ℚ) (hτ : 0 ≤ τ) (ys : List ℚ)
    (hy : ∀ y ∈ ys, 0 < y) :
    ∀ st : State, 0 ≤ st.acc → st.lastSign = -1 →
      (run τ st ys).lastSign = 1 → st.flips + 1 ≤ (run τ st ys).flips := by
  induction ys with
  | nil =>
    intro st _ hls hfin
    simp [run] at hfin
    omega
  | cons y rest ih =>
    intro st hacc hls hfin
    have hy0 : 0 < y := hy y (by simp)
    have hrest : ∀ z ∈ rest, 0 < z := fun z hz => hy z (by simp [hz])
    have hrun : run τ st (y :: rest) = run τ (step τ st y) rest := rfl
    rw [hrun] at hfin ⊢
    have hsgn : ∀ q : ℚ, 0 < q → sgnZ q = 1 := by
      intro q hq
      rcases sgnZ_cases q with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
      · linarith
    by_cases h1 : τ < |y|
    · have hstep : step τ st y = emit st y := by unfold step; rw [ite_eq_left h1]
      rw [hstep] at hfin ⊢
      have H := run_pos_preserves τ hτ rest hrest (emit st y) (by simp [emit])
      have hf : (emit st y).flips = st.flips + 1 := by
        simp [emit, hsgn y hy0, hls]
      omega
    · by_cases h2 : τ < |st.acc + y|
      · have hstep : step τ st y = emit st (st.acc + y) := by
          unfold step; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hstep] at hfin ⊢
        have H := run_pos_preserves τ hτ rest hrest (emit st (st.acc + y)) (by simp [emit])
        have hf : (emit st (st.acc + y)).flips = st.flips + 1 := by
          simp [emit, hsgn (st.acc + y) (by linarith), hls]
        omega
      · have hstep : step τ st y = { st with acc := st.acc + y } := by
          unfold step; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hstep] at hfin ⊢
        exact ih hrest { st with acc := st.acc + y } (by linarith) hls hfin

/-- General positive drift from `0 ≤ st.acc ≤ τ`: any run of positive samples summing past `τ`
    sets `lastSign = 1` and registers a flip if `st.lastSign = -1`. -/
theorem drift_pos_general (τ : ℚ) (hτ : 0 ≤ τ) (st : State)
    (hacc : 0 ≤ st.acc) (hb : st.acc ≤ τ)
    (ys : List ℚ) (hy : ∀ y ∈ ys, 0 < y) (hsum : τ < ys.sum) :
    (run τ st ys).lastSign = 1 ∧ (st.lastSign = -1 → st.flips + 1 ≤ (run τ st ys).flips) := by
  have H := run_pos_preserves τ hτ ys hy st hacc
  have hls : (run τ st ys).lastSign = 1 := by
    by_contra hne
    have heq := (H.2.2.2 hne).1
    have hbd := run_acc_bounded τ hτ ys st (by rw [abs_of_nonneg hacc]; exact hb)
    have hgt : τ < (run τ st ys).acc := by linarith
    have hle : (run τ st ys).acc ≤ τ := (abs_le.mp hbd).2
    linarith
  exact ⟨hls, fun hneg => run_pos_flip_of_neg τ hτ ys hy st hacc hneg hls⟩

private theorem run_neg_preserves (τ : ℚ) (_hτ : 0 ≤ τ) (ys : List ℚ)
    (hy : ∀ y ∈ ys, y < 0) :
    ∀ st : State, st.acc ≤ 0 →
      (run τ st ys).acc ≤ 0
      ∧ st.flips ≤ (run τ st ys).flips
      ∧ (st.lastSign = -1 → (run τ st ys).lastSign = -1)
      ∧ ((run τ st ys).lastSign ≠ -1 →
          (run τ st ys).acc = st.acc + ys.sum ∧ (run τ st ys).lastSign = st.lastSign) := by
  induction ys with
  | nil =>
    intro st hacc
    simp [run, hacc]
  | cons y rest ih =>
    intro st hacc
    have hy0 : y < 0 := hy y (by simp)
    have hrest : ∀ z ∈ rest, z < 0 := fun z hz => hy z (by simp [hz])
    have hrun : run τ st (y :: rest) = run τ (step τ st y) rest := rfl
    rw [hrun]
    have hsgn : ∀ q : ℚ, q < 0 → sgnZ q = -1 := by
      intro q hq
      rcases sgnZ_cases q with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
      · exact h
    by_cases h1 : τ < |y|
    · have hstep : step τ st y = emit st y := by unfold step; rw [ite_eq_left h1]
      rw [hstep]
      have hsy : sgnZ y = -1 := hsgn y hy0
      have H := ih hrest (emit st y) (by simp [emit])
      have hls : (emit st y).lastSign = -1 := by simp [emit, hsy]
      have hfin : (run τ (emit st y) rest).lastSign = -1 := H.2.2.1 hls
      refine ⟨H.1, ?_, fun _ => hfin, fun hne => absurd hfin hne⟩
      have hf : st.flips ≤ (emit st y).flips := by simp [emit]
      omega
    · by_cases h2 : τ < |st.acc + y|
      · have hstep : step τ st y = emit st (st.acc + y) := by
          unfold step; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hstep]
        have hsy : sgnZ (st.acc + y) = -1 := hsgn (st.acc + y) (by linarith)
        have H := ih hrest (emit st (st.acc + y)) (by simp [emit])
        have hls : (emit st (st.acc + y)).lastSign = -1 := by simp [emit, hsy]
        have hfin : (run τ (emit st (st.acc + y)) rest).lastSign = -1 := H.2.2.1 hls
        refine ⟨H.1, ?_, fun _ => hfin, fun hne => absurd hfin hne⟩
        have hf : st.flips ≤ (emit st (st.acc + y)).flips := by simp [emit]
        omega
      · have hstep : step τ st y = { st with acc := st.acc + y } := by
          unfold step; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hstep]
        have H := ih hrest { st with acc := st.acc + y } (by linarith)
        refine ⟨H.1, H.2.1, H.2.2.1, ?_⟩
        intro hne
        have hne' := H.2.2.2 hne
        refine ⟨?_, hne'.2⟩
        rw [hne'.1, List.sum_cons]
        ring

private theorem run_neg_flip_of_pos (τ : ℚ) (hτ : 0 ≤ τ) (ys : List ℚ)
    (hy : ∀ y ∈ ys, y < 0) :
    ∀ st : State, st.acc ≤ 0 → st.lastSign = 1 →
      (run τ st ys).lastSign = -1 → st.flips + 1 ≤ (run τ st ys).flips := by
  induction ys with
  | nil =>
    intro st _ hls hfin
    simp [run] at hfin
    omega
  | cons y rest ih =>
    intro st hacc hls hfin
    have hy0 : y < 0 := hy y (by simp)
    have hrest : ∀ z ∈ rest, z < 0 := fun z hz => hy z (by simp [hz])
    have hrun : run τ st (y :: rest) = run τ (step τ st y) rest := rfl
    rw [hrun] at hfin ⊢
    have hsgn : ∀ q : ℚ, q < 0 → sgnZ q = -1 := by
      intro q hq
      rcases sgnZ_cases q with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
      · exact h
    by_cases h1 : τ < |y|
    · have hstep : step τ st y = emit st y := by unfold step; rw [ite_eq_left h1]
      rw [hstep] at hfin ⊢
      have H := run_neg_preserves τ hτ rest hrest (emit st y) (by simp [emit])
      have hf : (emit st y).flips = st.flips + 1 := by
        simp [emit, hsgn y hy0, hls]
      omega
    · by_cases h2 : τ < |st.acc + y|
      · have hstep : step τ st y = emit st (st.acc + y) := by
          unfold step; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hstep] at hfin ⊢
        have H := run_neg_preserves τ hτ rest hrest (emit st (st.acc + y)) (by simp [emit])
        have hf : (emit st (st.acc + y)).flips = st.flips + 1 := by
          simp [emit, hsgn (st.acc + y) (by linarith), hls]
        omega
      · have hstep : step τ st y = { st with acc := st.acc + y } := by
          unfold step; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hstep] at hfin ⊢
        exact ih hrest { st with acc := st.acc + y } (by linarith) hls hfin

/-- General negative drift from `-τ ≤ st.acc ≤ 0`: any run of negative samples summing below `-τ`
    sets `lastSign = -1` and registers a flip if `st.lastSign = 1`. -/
theorem drift_neg_general (τ : ℚ) (hτ : 0 ≤ τ) (st : State)
    (hacc : st.acc ≤ 0) (hb : -τ ≤ st.acc)
    (ys : List ℚ) (hy : ∀ y ∈ ys, y < 0) (hsum : ys.sum < -τ) :
    (run τ st ys).lastSign = -1 ∧ (st.lastSign = 1 → st.flips + 1 ≤ (run τ st ys).flips) := by
  have H := run_neg_preserves τ hτ ys hy st hacc
  have hls : (run τ st ys).lastSign = -1 := by
    by_contra hne
    have heq := (H.2.2.2 hne).1
    have hbd := run_acc_bounded τ hτ ys st (by rw [abs_of_nonpos hacc]; linarith)
    have hlt : (run τ st ys).acc < -τ := by linarith
    have hge : -τ ≤ (run τ st ys).acc := (abs_le.mp hbd).1
    linarith
  exact ⟨hls, fun hpos => run_neg_flip_of_pos τ hτ ys hy st hacc hpos hls⟩

end SignFlip
