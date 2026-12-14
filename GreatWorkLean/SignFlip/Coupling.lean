/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.SignFlip.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The coupling invariant: when the coarse counter speaks, the fine counter agrees

`Coupled τ T f c` relates the residues of the fine (`τ`) counter and the coarse (`T`) counter,
with `2 * τ ≤ T`: the two leftovers stay within `T` of each other, and a banked sign of the fine
counter keeps its residue on the right side of the coarse one to within `T - τ`.

The invariant is preserved by every step (`coupled_step`), so it holds after every history from
`(init, init)` (`coupled_run`). On any step where the coarse counter emits, both counters finish
with the same `lastSign` (`coupled_speaks`, `t3`). That is the `lastSign` coupling the
subsequence argument of `Doubling.lean` runs on.

## Provenance

Conjecture (T3): Zai / R7. Invariant and proof: Claude I7 (bench file `T3-Coupling-2026-12-14.lean`,
2026-12-14), integrated into the library by Zai / R7.
-/

@[expose] public section

namespace SignFlip

/-- What stays true between the fine counter `f` and the coarse counter `c`. -/
structure Coupled (τ T : ℚ) (f c : State) : Prop where
  fb : -τ ≤ f.acc ∧ f.acc ≤ τ
  cb : -T ≤ c.acc ∧ c.acc ≤ T
  gap : -T ≤ f.acc - c.acc ∧ f.acc - c.acc ≤ T
  low : f.lastSign ≠ 1 → c.acc - (T - τ) ≤ f.acc
  high : f.lastSign ≠ -1 → f.acc ≤ c.acc + (T - τ)

/-- The three things one step can do. -/
theorem step_cases {τ : ℚ} (hτ : 0 ≤ τ) (s : State) (x : ℚ)
    (ha : -τ ≤ s.acc ∧ s.acc ≤ τ) :
    ((step τ s x).acc = 0 ∧ (step τ s x).lastSign = 1 ∧ 0 < s.acc + x ∧
        (τ < x ∨ τ < s.acc + x)) ∨
    ((step τ s x).acc = 0 ∧ (step τ s x).lastSign = -1 ∧ s.acc + x < 0 ∧
      (x < -τ ∨ s.acc + x < -τ)) ∨
    ((step τ s x).acc = s.acc + x ∧ (step τ s x).lastSign = s.lastSign ∧
      (-τ ≤ x ∧ x ≤ τ) ∧ (-τ ≤ s.acc + x ∧ s.acc + x ≤ τ)) := by
  have pos : ∀ q : ℚ, 0 < q → sgnZ q = 1 := fun q h => by simp [sgnZ, h, h.ne']
  have neg : ∀ q : ℚ, q < 0 → sgnZ q = -1 := fun q h => by simp [sgnZ, h.ne, not_lt_of_gt h]
  by_cases h1 : τ < |x|
  · have e : step τ s x = emit s x := by simp [step, h1]
    rcases lt_abs.1 h1 with h | h
    · refine Or.inl ⟨by simp [e, emit], by simp [e, emit, pos x (by linarith)],
        by linarith [ha.1], Or.inl h⟩
    · refine Or.inr (Or.inl ⟨by simp [e, emit], by simp [e, emit, neg x (by linarith)],
        by linarith [ha.2], Or.inl (by linarith)⟩)
  · by_cases h2 : τ < |s.acc + x|
    · have e : step τ s x = emit s (s.acc + x) := by simp [step, h1, h2]
      rcases lt_abs.1 h2 with h | h
      · refine Or.inl ⟨by simp [e, emit], by simp [e, emit, pos (s.acc + x) (by linarith)],
          by linarith, Or.inr h⟩
      · refine Or.inr (Or.inl ⟨by simp [e, emit],
          by simp [e, emit, neg (s.acc + x) (by linarith)], by linarith, Or.inr (by linarith)⟩)
    · have e : step τ s x = { s with acc := s.acc + x } := by simp [step, h1, h2]
      exact Or.inr (Or.inr ⟨by simp [e], by simp [e], abs_le.1 (le_of_not_gt h1),
        abs_le.1 (le_of_not_gt h2)⟩)

/-- One step preserves the coupling. -/
theorem coupled_step {τ T : ℚ} (hτ : 0 ≤ τ) (hT : 2 * τ ≤ T) {f c : State}
    (h : Coupled τ T f c) (x : ℚ) : Coupled τ T (step τ f x) (step T c x) := by
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨⟨f1, f2⟩, ⟨c1, c2⟩, ⟨g1, g2⟩, hl, hh⟩ := h
  have fc := step_cases hτ f x ⟨f1, f2⟩
  rcases step_cases hT0 c x ⟨c1, c2⟩ with
    ⟨ca, _, _, _⟩ | ⟨ca, _, _, _⟩ | ⟨ca, _, ⟨x1, x2⟩, ⟨s1, s2⟩⟩
  iterate 2
    · have fb : -τ ≤ (step τ f x).acc ∧ (step τ f x).acc ≤ τ := by
        rcases fc with ⟨fa, _, _, _⟩ | ⟨fa, _, _, _⟩ | ⟨fa, _, _, b⟩
        · rw [fa]; exact ⟨by linarith, hτ⟩
        · rw [fa]; exact ⟨by linarith, hτ⟩
        · rw [fa]; exact b
      exact ⟨fb, by rw [ca]; exact ⟨by linarith, hT0⟩,
        by rw [ca]; exact ⟨by linarith [fb.1], by linarith [fb.2]⟩,
        fun _ => by rw [ca]; linarith [fb.1], fun _ => by rw [ca]; linarith [fb.2]⟩
  · rcases fc with ⟨fa, fl, _, why⟩ | ⟨fa, fl, _, why⟩ | ⟨fa, fl, _, b⟩
    · have low : -(T - τ) ≤ c.acc + x := by
        rcases why with w | w <;> linarith
      exact ⟨by rw [fa]; exact ⟨by linarith, hτ⟩, by rw [ca]; exact ⟨s1, s2⟩,
        by rw [fa, ca]; exact ⟨by linarith, by linarith⟩,
        fun n => absurd fl n, fun _ => by rw [fa, ca]; linarith⟩
    · have high : c.acc + x ≤ T - τ := by
        rcases why with w | w <;> linarith
      exact ⟨by rw [fa]; exact ⟨by linarith, hτ⟩, by rw [ca]; exact ⟨s1, s2⟩,
        by rw [fa, ca]; exact ⟨by linarith, by linarith⟩,
        fun _ => by rw [fa, ca]; linarith, fun n => absurd fl n⟩
    · exact ⟨by rw [fa]; exact b, by rw [ca]; exact ⟨s1, s2⟩,
        by rw [fa, ca]; exact ⟨by linarith, by linarith⟩,
        fun n => by rw [fa, ca]; linarith [hl (fl ▸ n)],
        fun n => by rw [fa, ca]; linarith [hh (fl ▸ n)]⟩

/-- **T3.** If the coarse counter speaks on this step, the fine counter agrees afterwards. -/
theorem coupled_speaks {τ T : ℚ} (hτ : 0 ≤ τ) (hT : 2 * τ ≤ T) {f c : State}
    (h : Coupled τ T f c) (x : ℚ) (speaks : T < |x| ∨ T < |c.acc + x|) :
    (step τ f x).lastSign = (step T c x).lastSign := by
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨⟨f1, f2⟩, ⟨c1, c2⟩, ⟨g1, g2⟩, hl, hh⟩ := h
  have fc := step_cases hτ f x ⟨f1, f2⟩
  rcases step_cases hT0 c x ⟨c1, c2⟩ with
    ⟨_, cl, _, why⟩ | ⟨_, cl, _, why⟩ | ⟨_, _, ⟨x1, x2⟩, ⟨s1, s2⟩⟩
  · rw [cl]
    rcases fc with ⟨_, fl, _, _⟩ | ⟨_, fl, neg, _⟩ | ⟨_, fl, ⟨y1, y2⟩, ⟨b1, b2⟩⟩
    · exact fl
    · exfalso
      rcases why with w | w <;> linarith
    · rw [fl]
      by_contra n
      have := hl n
      rcases why with w | w <;> linarith
  · rw [cl]
    rcases fc with ⟨_, fl, pos, _⟩ | ⟨_, fl, _, _⟩ | ⟨_, fl, ⟨y1, y2⟩, ⟨b1, b2⟩⟩
    · exfalso
      rcases why with w | w <;> linarith
    · exact fl
    · rw [fl]
      by_contra n
      have := hh n
      rcases why with w | w <;> linarith
  · exfalso
    rcases speaks with w | w
    · exact absurd (abs_le.2 ⟨x1, x2⟩) (not_le.2 w)
    · exact absurd (abs_le.2 ⟨s1, s2⟩) (not_le.2 w)

/-- The coupling holds after any list. -/
theorem coupled_run {τ T : ℚ} (hτ : 0 ≤ τ) (hT : 2 * τ ≤ T) (ys : List ℚ) :
    ∀ f c : State, Coupled τ T f c → Coupled τ T (run τ f ys) (run T c ys) := by
  induction ys with
  | nil => intro f c h; exact h
  | cons y ys ih => intro f c h; exact ih _ _ (coupled_step hτ hT h y)

/-- T3 from a fresh start, after any history `ys`. -/
theorem t3 {τ T : ℚ} (hτ : 0 ≤ τ) (hT : 2 * τ ≤ T) (ys : List ℚ) (x : ℚ)
    (speaks : T < |x| ∨ T < |(run T init ys).acc + x|) :
    (step τ (run τ init ys) x).lastSign = (step T (run T init ys) x).lastSign := by
  have hT0 : 0 ≤ T := by linarith
  have start : Coupled τ T init init := by
    refine ⟨?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp [init] <;> linarith
  exact coupled_speaks hτ hT (coupled_run hτ hT ys _ _ start) x speaks

end SignFlip
