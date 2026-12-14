/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.SignFlip.Residue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The gap can be arbitrarily small: live pairs at every ratio below two

`witness_not_antitone` (`τ = 5 → 6`) and `witness_minimal_not_antitone` (`τ = 2 → 3`) show that
raising `τ` can add a flip at two particular pairs. This file shows the pairs are not special.

For every `0 < τ` and every `0 < ε < τ` there is a five-step list whose count is `0` at `τ` and
`1` at `τ + ε`. Taking `ε / τ` as small as we like, the ratio `(τ + ε) / τ` approaches `1`: the
non-monotonicity has no minimum width.

No threshold is safe. Because the pair `(τ', τ' + ε)` is live for every `0 < ε < τ'`, substituting
`τ' = τ - ε` shows that every `τ > 0` is the *upper* end of a live pair, with any lower threshold
in `(τ/2, τ)`: the live pairs are not bounded away from any `τ`, so there is no interval on which
the count is monotone in the threshold. This is `fam_live` with `ε` replaced by `τ - τ'`; it is
not restated as a separate theorem because it is the same statement reparametrised.

## The mechanism

No step of the family is louder than `τ`, so the single-step override never fires and the whole
difference between the two thresholds is the band test `τ < |acc + x|`. The coarser threshold
keeps the negative residue one step longer, so it banks the negative sign later; the positive tail
then registers against a sign the finer threshold had already overwritten. That is a *delayed
discharge*, not a merging of runs. At `τ` the fifth step lands exactly on the band, `acc = τ`, and
the test is strict.

## The other side of the law

That `τ' ≥ 2τ` admits no such list is proved in `Doubling.lean`: `flipCount_antitone_of_double`
gives `flipCount T xs ≤ flipCount τ xs` whenever `2 * τ ≤ T`, and `antitone_iff_double` combines
the two halves: for `0 < τ < T` the count is antitone in the threshold exactly at a doubling.
`2τ` is also this module's own constant (`detects_beyond_twice`, `equality_can_miss`).
-/

@[expose] public section

namespace SignFlip

/-- The five-step family. Every entry has magnitude at most `τ`. -/
def fam (τ ε : ℚ) : List ℚ :=
  [-((τ + ε / 2) / 2), -((τ + ε / 2) / 2), -((τ + ε) / 2), (3 * τ + ε) / 4, (3 * τ + ε) / 4]

/-- `emit` in component form, so state literals stay in one shape. -/
theorem emit_mk (st : State) (e : ℚ) :
    emit st e = ⟨0, sgnZ e, st.flips + (if st.lastSign * sgnZ e < 0 then 1 else 0)⟩ := rfl

theorem sgnZ_pos_of_pos {q : ℚ} (h : 0 < q) : sgnZ q = 1 := by
  simp [sgnZ, ne_of_gt h, h]

theorem sgnZ_neg_of_neg {q : ℚ} (h : q < 0) : sgnZ q = -1 := by
  simp [sgnZ, ne_of_lt h, not_lt_of_gt h]

/-- A step below the band whose residue stays below the band just accumulates. -/
theorem step_quiet {τ : ℚ} {st : State} {x : ℚ}
    (h1 : ¬ τ < |x|) (h2 : ¬ τ < |st.acc + x|) :
    step τ st x = ⟨st.acc + x, st.lastSign, st.flips⟩ := by
  unfold step
  rw [ite_eq_right h1, ite_eq_right h2]

/-- A step below the band whose residue crosses the band registers the residue. -/
theorem step_emit_acc {τ : ℚ} {st : State} {x : ℚ}
    (h1 : ¬ τ < |x|) (h2 : τ < |st.acc + x|) :
    step τ st x = ⟨0, sgnZ (st.acc + x),
      st.flips + (if st.lastSign * sgnZ (st.acc + x) < 0 then 1 else 0)⟩ := by
  unfold step
  rw [ite_eq_right h1, ite_eq_left h2, emit_mk]

set_option maxHeartbeats 1000000 in
-- The band arithmetic is linear over six rational expressions; the default budget is tight.
/-- At `τ` the early discharge clears the residue and the tail never overtakes it: no flip. -/
theorem fam_low (τ ε : ℚ) (hτ : 0 < τ) (h0 : 0 < ε) (h1 : ε < τ) :
    flipCount τ (fam τ ε) = 0 := by
  have ha : (0 : ℚ) < (τ + ε / 2) / 2 := by linarith [hτ, h0]
  have hc : (0 : ℚ) < (τ + ε) / 2 := by linarith
  have hd : (0 : ℚ) < (3 * τ + ε) / 4 := by linarith
  -- the bare forms, used by the single-step test `τ < |x|`
  have g1 : |-((τ + ε / 2) / 2)| = (τ + ε / 2) / 2 := by rw [abs_neg, abs_of_pos ha]
  have g3 : |-((τ + ε) / 2)| = (τ + ε) / 2 := by rw [abs_neg, abs_of_pos hc]
  -- absolute values, in the exact shapes the accumulator takes
  have f1 : |0 + -((τ + ε / 2) / 2)| = (τ + ε / 2) / 2 := by
    have h : (0 : ℚ) + -((τ + ε / 2) / 2) = -((τ + ε / 2) / 2) := by ring
    rw [h, abs_neg, abs_of_pos ha]
  have f2 : |(0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2)| = τ + ε / 2 := by
    rw [abs_of_neg (by linarith : (0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2) < 0)]
    ring
  have f4 : |(0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4| = (3 * τ + ε) / 4 - (τ + ε) / 2 := by
    rw [abs_of_pos (by linarith : (0 : ℚ) < (0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4)]
    ring
  have f5 : |((0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4) + (3 * τ + ε) / 4| = τ := by
    have hsum : ((0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4) + (3 * τ + ε) / 4 = τ := by ring
    rw [hsum, abs_of_pos hτ]
  have s1 : step τ init (-((τ + ε / 2) / 2)) = ⟨0 + -((τ + ε / 2) / 2), 0, 0⟩ :=
    step_quiet (by rw [g1]; linarith)
      (by rw [show init.acc = (0 : ℚ) from rfl, zero_add, g1]; linarith)
  have s2 : step τ ⟨0 + -((τ + ε / 2) / 2), 0, 0⟩ (-((τ + ε / 2) / 2)) = ⟨0, -1, 0⟩ := by
    rw [step_emit_acc (by rw [g1]; linarith) (by rw [f2]; linarith),
      sgnZ_neg_of_neg (by linarith : (0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2) < 0)]
    norm_num
  have s3 : step τ (⟨0, -1, 0⟩ : State) (-((τ + ε) / 2)) = ⟨0 + -((τ + ε) / 2), -1, 0⟩ :=
    step_quiet (by rw [g3]; linarith)
      (by rw [show (⟨0, -1, 0⟩ : State).acc = (0 : ℚ) from rfl, zero_add, g3]; linarith)
  have s4 : step τ ⟨0 + -((τ + ε) / 2), -1, 0⟩ ((3 * τ + ε) / 4) =
      ⟨(0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4, -1, 0⟩ :=
    step_quiet (by rw [show |(3 * τ + ε) / 4| = (3 * τ + ε) / 4 from abs_of_pos hd]; linarith)
      (by rw [f4]; linarith)
  have s5 : step τ ⟨(0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4, -1, 0⟩ ((3 * τ + ε) / 4) =
      ⟨((0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4) + (3 * τ + ε) / 4, -1, 0⟩ :=
    step_quiet (by rw [show |(3 * τ + ε) / 4| = (3 * τ + ε) / 4 from abs_of_pos hd]; linarith)
      (by rw [f5]; exact lt_irrefl τ)
  have hrun : run τ init (fam τ ε) = ⟨((0 + -((τ + ε) / 2)) + (3 * τ + ε) / 4)
      + (3 * τ + ε) / 4, -1, 0⟩ := by
    simp only [fam, run, List.foldl_cons, List.foldl_nil]
    rw [s1, s2, s3, s4, s5]
  unfold flipCount
  rw [hrun]

set_option maxHeartbeats 1000000 in
-- Same budget as `fam_low`: the same six expressions at the wider threshold.
/-- At `τ + ε` the same negative total is banked one step later, so the positive tail registers
against a banked sign instead of a residue: one flip. -/
theorem fam_high (τ ε : ℚ) (_hτ : 0 < τ) (h0 : 0 < ε) (h1 : ε < τ) :
    flipCount (τ + ε) (fam τ ε) = 1 := by
  have ha : (0 : ℚ) < (τ + ε / 2) / 2 := by linarith
  have hc : (0 : ℚ) < (τ + ε) / 2 := by linarith
  have hd : (0 : ℚ) < (3 * τ + ε) / 4 := by linarith
  have g1 : |-((τ + ε / 2) / 2)| = (τ + ε / 2) / 2 := by rw [abs_neg, abs_of_pos ha]
  have g3 : |-((τ + ε) / 2)| = (τ + ε) / 2 := by rw [abs_neg, abs_of_pos hc]
  have f1 : |0 + -((τ + ε / 2) / 2)| = (τ + ε / 2) / 2 := by
    have h : (0 : ℚ) + -((τ + ε / 2) / 2) = -((τ + ε / 2) / 2) := by ring
    rw [h, abs_neg, abs_of_pos ha]
  have f2 : |(0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2)| = τ + ε / 2 := by
    rw [abs_of_neg (by linarith : (0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2) < 0)]
    ring
  have f3 : |((0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2)) + -((τ + ε) / 2)| =
      3 * τ / 2 + ε := by
    rw [abs_of_neg (by linarith : ((0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2))
      + -((τ + ε) / 2) < 0)]
    ring
  have f4 : |0 + (3 * τ + ε) / 4| = (3 * τ + ε) / 4 := by
    have h : (0 : ℚ) + (3 * τ + ε) / 4 = (3 * τ + ε) / 4 := by ring
    rw [h, abs_of_pos hd]
  have f5 : |(0 + (3 * τ + ε) / 4) + (3 * τ + ε) / 4| = 3 * τ / 2 + ε / 2 := by
    rw [abs_of_pos (by linarith : (0 : ℚ) < (0 + (3 * τ + ε) / 4) + (3 * τ + ε) / 4)]
    ring
  have s1 : step (τ + ε) init (-((τ + ε / 2) / 2)) = ⟨0 + -((τ + ε / 2) / 2), 0, 0⟩ :=
    step_quiet (by rw [g1]; linarith)
      (by rw [show init.acc = (0 : ℚ) from rfl, zero_add, g1]; linarith)
  have s2 : step (τ + ε) ⟨0 + -((τ + ε / 2) / 2), 0, 0⟩ (-((τ + ε / 2) / 2)) =
      ⟨(0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2), 0, 0⟩ :=
    step_quiet (by rw [g1]; linarith) (by rw [f2]; linarith)
  have s3 : step (τ + ε) ⟨(0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2), 0, 0⟩
      (-((τ + ε) / 2)) = ⟨0, -1, 0⟩ := by
    rw [step_emit_acc (by rw [g3]; linarith) (by rw [f3]; linarith),
      sgnZ_neg_of_neg (by linarith : ((0 + -((τ + ε / 2) / 2)) + -((τ + ε / 2) / 2))
        + -((τ + ε) / 2) < 0)]
    norm_num
  have s4 : step (τ + ε) (⟨0, -1, 0⟩ : State) ((3 * τ + ε) / 4) =
      ⟨0 + (3 * τ + ε) / 4, -1, 0⟩ :=
    step_quiet (by rw [show |(3 * τ + ε) / 4| = (3 * τ + ε) / 4 from abs_of_pos hd]; linarith)
      (by rw [show (⟨0, -1, 0⟩ : State).acc = (0 : ℚ) from rfl, zero_add,
          show |(3 * τ + ε) / 4| = (3 * τ + ε) / 4 from abs_of_pos hd]; linarith)
  have hdτ : |(3 * τ + ε) / 4| = (3 * τ + ε) / 4 := abs_of_pos hd
  have s5 : step (τ + ε) ⟨0 + (3 * τ + ε) / 4, -1, 0⟩ ((3 * τ + ε) / 4) = ⟨0, 1, 1⟩ := by
    rw [step_emit_acc (by rw [hdτ]; linarith) (by rw [f5]; linarith),
      sgnZ_pos_of_pos (by linarith : (0 : ℚ) < (0 + (3 * τ + ε) / 4) + (3 * τ + ε) / 4)]
    norm_num
  have hrun : run (τ + ε) init (fam τ ε) = ⟨0, 1, 1⟩ := by
    simp only [fam, run, List.foldl_cons, List.foldl_nil]
    rw [s1, s2, s3, s4, s5]
  unfold flipCount
  rw [hrun]

/-- **Non-monotonicity at every pair of positive thresholds below a doubling.** -/
theorem fam_live (τ ε : ℚ) (hτ : 0 < τ) (h0 : 0 < ε) (h1 : ε < τ) :
    flipCount τ (fam τ ε) = 0 ∧ flipCount (τ + ε) (fam τ ε) = 1 :=
  ⟨fam_low τ ε hτ h0 h1, fam_high τ ε hτ h0 h1⟩

/-- There is a list whose count rises when `τ` is raised, at any two positive thresholds closer
than a doubling. -/
theorem exists_live_pair_below_double (τ ε : ℚ) (hτ : 0 < τ) (h0 : 0 < ε) (h1 : ε < τ) :
    ∃ xs : List ℚ, flipCount τ xs = 0 ∧ flipCount (τ + ε) xs = 1 :=
  ⟨fam τ ε, fam_live τ ε hτ h0 h1⟩

/-- The worked instance at ratio `1001/1000`, a smaller gap than the library's minimal witness
`witness_minimal_not_antitone` (which sits at ratio `3/2`). -/
theorem fam_live_1001 :
    flipCount 1 [-2001 / 4000, -2001 / 4000, -1001 / 2000, 3001 / 4000, 3001 / 4000] = 0 ∧
    flipCount (1001 / 1000) [-2001 / 4000, -2001 / 4000, -1001 / 2000, 3001 / 4000,
      3001 / 4000] = 1 := by
  constructor <;> norm_num [flipCount, run, init, step, emit, sgnZ]

/-- The general statement instantiates to the worked instance. -/
example : flipCount 1 (fam 1 (1 / 1000)) = 0 ∧
    flipCount (1 + 1 / 1000) (fam 1 (1 / 1000)) = 1 :=
  fam_live 1 (1 / 1000) one_pos (by norm_num) (by norm_num)

/-- Ratio `10001/10000`: a gap of `10⁻⁴`. -/
example : flipCount 1 (fam 1 (1 / 10000)) = 0 ∧
    flipCount (1 + 1 / 10000) (fam 1 (1 / 10000)) = 1 :=
  fam_live 1 (1 / 10000) one_pos (by norm_num) (by norm_num)

end SignFlip
