/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.SignFlip.Residue
public import GreatWorkLean.SignFlip.GapFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubling the threshold never adds flips

For `0 ≤ τ` and `2 * τ ≤ T`, every list counts at least as many flips at `τ` as at `T`:
`flipCount T xs ≤ flipCount τ xs`. Together with `GapFamily.fam_live` (below a doubling the count
can always rise) this pins the threshold law: for `0 < τ < T`, no list counts more flips at `T`
than at `τ` exactly when `2 * τ ≤ T` (`antitone_iff_double`).

## The argument

Whenever the coarse counter `T` emits a sign, the fine counter `τ` has emitted that sign since
the coarse counter's previous emission. The coarse emissions are therefore a subsequence of the
fine ones (`coarse_sublist`), and a subsequence never changes direction more often (`alt_mono`).

The invariant tracked through the run: while the coarse counter last said "up" (so the fine
counter has said "up" since then, or its residue is at least `c - τ`), the fine residue keeps
pace to within `τ`. If the accumulated coarse demand exceeded `2 * τ`, the fine residue would be
pushed past `τ` and the fine counter would be forced to speak first (`fine_up`, `fine_down`).

## Provenance

Conjecture: Zai / R7. Sharpness evidence: Ember (907). Proof: Claude I7 (bench file
`DoublingLaw-2026-12-14.lean`, 2026-12-14), integrated into the library by Zai / R7. The two
`sgnZ` sign lemmas are `GapFamily`'s (`sgnZ_pos_of_pos`, `sgnZ_neg_of_neg`), not duplicated here.
-/

@[expose] public section

namespace SignFlip

/-- What the counter emits at this step: its sign, or nothing. -/
def out (τ a x : ℚ) : List ℤ :=
  if τ < |x| then [sgnZ x] else if τ < |a + x| then [sgnZ (a + x)] else []

/-- The residue after this step. -/
def res (τ a x : ℚ) : ℚ :=
  if τ < |x| then 0 else if τ < |a + x| then 0 else a + x

/-- Every sign the counter emits along the list, in order. -/
def emissions (τ : ℚ) : ℚ → List ℚ → List ℤ
  | _, [] => []
  | a, x :: xs => out τ a x ++ emissions τ (res τ a x) xs

/-- Number of sign changes in a sign sequence (starting from `p`). -/
def alt : ℤ → List ℤ → ℕ
  | _, [] => 0
  | p, a :: l => (if p * a < 0 then 1 else 0) + alt a l

/-- `flips` is the alternation count of the emitted sign sequence. -/
theorem flips_eq (τ : ℚ) (xs : List ℚ) : ∀ st : State,
    (run τ st xs).flips = st.flips + alt st.lastSign (emissions τ st.acc xs) := by
  induction xs with
  | nil => intro st; simp [run, emissions, alt]
  | cons x xs ih =>
    intro st
    have hr : run τ st (x :: xs) = run τ (step τ st x) xs := rfl
    rw [hr, ih]
    by_cases h1 : τ < |x|
    · simp [step, emit, emissions, out, res, alt, h1, Nat.add_assoc]
    · by_cases h2 : τ < |st.acc + x|
      · simp [step, emit, emissions, out, res, alt, h1, h2, Nat.add_assoc]
      · simp [step, emissions, out, res, h1, h2]

/-- The residue never exceeds `τ` (for `τ ≥ 0`). -/
theorem res_bounded {τ a x : ℚ} (hτ : 0 ≤ τ) : |res τ a x| ≤ τ := by
  unfold res
  split_ifs with h1 h2
  · simpa using hτ
  · simpa using hτ
  · exact le_of_not_gt h2

/-- An emission is always `+1` or `-1`. -/
theorem out_sign {τ a x : ℚ} (hτ : 0 ≤ τ) : ∀ b ∈ out τ a x, b = 1 ∨ b = -1 := by
  have key : ∀ q : ℚ, τ < |q| → sgnZ q = 1 ∨ sgnZ q = -1 := by
    intro q hq
    rcases lt_trichotomy q 0 with h | h | h
    · exact Or.inr (sgnZ_neg_of_neg h)
    · subst h; rw [abs_zero] at hq; linarith
    · exact Or.inl (sgnZ_pos_of_pos h)
  intro b hb
  unfold out at hb
  split_ifs at hb with h1 h2
  · rw [List.mem_singleton] at hb; subst hb; exact key _ h1
  · rw [List.mem_singleton] at hb; subst hb; exact key _ h2
  · simp at hb

/-- Every emitted sign along a list is `+1` or `-1`. -/
theorem emissions_sign {τ : ℚ} (hτ : 0 ≤ τ) (xs : List ℚ) :
    ∀ a, ∀ b ∈ emissions τ a xs, b = 1 ∨ b = -1 := by
  induction xs with
  | nil => intro a b hb; simp [emissions] at hb
  | cons x xs ih =>
    intro a b hb
    rcases List.mem_append.1 hb with h | h
    · exact out_sign hτ b h
    · exact ih _ b h

/-- If the fine residue is at least `c - τ` and `c + x > 2τ`, the fine counter says "up" now. -/
theorem fine_up {τ a c x : ℚ} (hτ : 0 ≤ τ) (ha : a ≤ τ) (hinv : c - τ ≤ a)
    (h : 2 * τ < c + x) :
    (1 : ℤ) ∈ out τ a x := by
  have hax : τ < a + x := by linarith
  have hat : τ < |a + x| := lt_of_lt_of_le hax (le_abs_self _)
  unfold out
  by_cases h1 : τ < |x|
  · have hx : 0 < x := by
      by_contra hc
      rw [abs_of_nonpos (le_of_not_gt hc)] at h1
      linarith
    simp [h1, sgnZ_pos_of_pos hx]
  · simp [h1, hat, sgnZ_pos_of_pos (lt_of_le_of_lt hτ hax)]

/-- If the fine residue is at most `c + τ` and `c + x < -(2τ)`, the fine counter says "down". -/
theorem fine_down {τ a c x : ℚ} (hτ : 0 ≤ τ) (ha : -τ ≤ a) (hinv : a ≤ c + τ)
    (h : c + x < -(2 * τ)) : (-1 : ℤ) ∈ out τ a x := by
  have hax : a + x < -τ := by linarith
  have hn : a + x < 0 := by linarith
  have hat : τ < |a + x| := by rw [abs_of_neg hn]; linarith
  unfold out
  by_cases h1 : τ < |x|
  · have hx : x < 0 := by
      by_contra hc
      rw [abs_of_nonneg (le_of_not_gt hc)] at h1
      linarith
    simp [h1, sgnZ_neg_of_neg hx]
  · simp [h1, hat, sgnZ_neg_of_neg hn]

/-- If the fine counter did not say "up", its residue kept pace from below. -/
theorem keep_low {τ a c x : ℚ} (hτ : 0 ≤ τ) (ha : a ≤ τ) (hinv : c - τ ≤ a)
    (h : (1 : ℤ) ∉ out τ a x) : c + x - τ ≤ res τ a x := by
  unfold out at h
  unfold res
  split_ifs at h ⊢ with h1 h2
  · have hx : x < 0 := by
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact hx
      · subst hx; rw [abs_zero] at h1; linarith
      · exact absurd (by simp [sgnZ_pos_of_pos hx]) h
    rw [abs_of_neg hx] at h1
    linarith
  · have hn : a + x < 0 := by
      rcases lt_trichotomy (a + x) 0 with hx | hx | hx
      · exact hx
      · rw [hx, abs_zero] at h2; linarith
      · exact absurd (by simp [sgnZ_pos_of_pos hx]) h
    linarith
  · linarith

/-- If the fine counter did not say "down", its residue kept pace from above. -/
theorem keep_high {τ a c x : ℚ} (hτ : 0 ≤ τ) (ha : -τ ≤ a) (hinv : a ≤ c + τ)
    (h : (-1 : ℤ) ∉ out τ a x) : res τ a x ≤ c + x + τ := by
  unfold out at h
  unfold res
  split_ifs at h ⊢ with h1 h2
  · have hx : 0 < x := by
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact absurd (by simp [sgnZ_neg_of_neg hx]) h
      · subst hx; rw [abs_zero] at h1; linarith
      · exact hx
    rw [abs_of_pos hx] at h1
    linarith
  · have hp : 0 < a + x := by
      rcases lt_trichotomy (a + x) 0 with hx | hx | hx
      · exact absurd (by simp [sgnZ_neg_of_neg hx]) h
      · rw [hx, abs_zero] at h2; linarith
      · exact hx
    linarith
  · linarith

/-- The coarse emissions are a subsequence of the fine ones. `pre` holds what the fine counter
has said since the coarse counter last spoke. -/
theorem coarse_sublist {τ T : ℚ} (hτ : 0 ≤ τ) (hT : 2 * τ ≤ T) (xs : List ℚ) :
    ∀ (c a : ℚ) (pre : List ℤ), |a| ≤ τ →
      ((1 : ℤ) ∈ pre ∨ c - τ ≤ a) → ((-1 : ℤ) ∈ pre ∨ a ≤ c + τ) →
      List.Sublist (emissions T c xs) (pre ++ emissions τ a xs) := by
  induction xs with
  | nil => intro c a pre _ _ _; simp [emissions]
  | cons x xs ih =>
    intro c a pre ha hlo hhi
    have hab := abs_le.1 ha
    have hres : |res τ a x| ≤ τ := res_bounded hτ
    have hrb := abs_le.1 hres
    have hT0 : 0 ≤ T := by linarith
    have fresh : List.Sublist (emissions T 0 xs) (emissions τ (res τ a x) xs) := by
      have := ih 0 (res τ a x) [] hres (Or.inr (by linarith [hrb.1]))
        (Or.inr (by linarith [hrb.2]))
      simpa using this
    have speak : ∀ s : ℤ, s ∈ pre ++ out τ a x →
        List.Sublist (s :: emissions T 0 xs)
          (pre ++ (out τ a x ++ emissions τ (res τ a x) xs)) := by
      intro s hs
      rw [← List.append_assoc]
      exact (List.singleton_sublist.2 hs).append fresh
    change List.Sublist (out T c x ++ emissions T (res T c x) xs)
      (pre ++ (out τ a x ++ emissions τ (res τ a x) xs))
    by_cases h1 : T < |x|
    · have h1' : τ < |x| := by linarith
      have ho : out T c x = [sgnZ x] := by simp [out, h1]
      have hr : res T c x = 0 := by simp [res, h1]
      rw [ho, hr]
      exact speak _ (List.mem_append_right _ (by simp [out, h1']))
    · by_cases h2 : T < |c + x|
      · have ho : out T c x = [sgnZ (c + x)] := by simp [out, h1, h2]
        have hr : res T c x = 0 := by simp [res, h1, h2]
        rw [ho, hr]
        apply speak
        rcases le_total 0 (c + x) with hs | hs
        · rw [abs_of_nonneg hs] at h2
          rw [sgnZ_pos_of_pos (by linarith)]
          rcases hlo with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (fine_up hτ hab.2 h (by linarith))
        · rw [abs_of_nonpos hs] at h2
          rw [sgnZ_neg_of_neg (by linarith)]
          rcases hhi with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (fine_down hτ hab.1 h (by linarith))
      · have ho : out T c x = [] := by simp [out, h1, h2]
        have hr : res T c x = c + x := by simp [res, h1, h2]
        rw [ho, hr, List.nil_append, ← List.append_assoc]
        refine ih (c + x) (res τ a x) (pre ++ out τ a x) hres ?_ ?_
        · rcases hlo with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · by_cases hm : (1 : ℤ) ∈ out τ a x
            · exact Or.inl (List.mem_append_right _ hm)
            · exact Or.inr (keep_low hτ hab.2 h hm)
        · rcases hhi with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · by_cases hm : (-1 : ℤ) ∈ out τ a x
            · exact Or.inl (List.mem_append_right _ hm)
            · exact Or.inr (keep_high hτ hab.1 h hm)

/-- Inserting one sign (`±1`) into a sign sequence never decreases the alternation count. -/
theorem alt_le_cons (p a : ℤ) (l : List ℤ) (ha : a = 1 ∨ a = -1)
    (hl : ∀ b ∈ l, b = 1 ∨ b = -1) : alt p l ≤ alt p (a :: l) := by
  cases l with
  | nil => simp [alt]
  | cons b t =>
    have hb := hl b (by simp)
    have key : p * b < 0 → p * a < 0 ∨ a * b < 0 := by
      intro h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    simp only [alt]
    split_ifs with h1 h2 h3 <;> omega

/-- A subsequence has no more alternations: the alternation count is sublist-monotone. -/
theorem alt_mono {l₁ l₂ : List ℤ} (h : List.Sublist l₁ l₂) :
    (∀ b ∈ l₂, b = 1 ∨ b = -1) → ∀ p, alt p l₁ ≤ alt p l₂ := by
  induction h with
  | slnil => intro _ p; exact le_rfl
  | cons a _ ih =>
    intro hs p
    have ht := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    exact le_trans (ih ht p) (alt_le_cons p a _ (hs a (by simp)) ht)
  | cons_cons a _ ih =>
    intro hs p
    have ht := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    simp only [alt]
    exact Nat.add_le_add_left (ih ht a) _

/-- **At least double the threshold: never more flips.** -/
theorem flipCount_antitone_of_double {τ T : ℚ} (hτ : 0 ≤ τ) (hT : 2 * τ ≤ T)
    (xs : List ℚ) : flipCount T xs ≤ flipCount τ xs := by
  have hsub := coarse_sublist hτ hT xs 0 0 [] (by simpa using hτ)
    (Or.inr (by linarith)) (Or.inr (by linarith))
  rw [List.nil_append] at hsub
  unfold flipCount
  rw [flips_eq, flips_eq]
  simp only [init, Nat.zero_add]
  exact alt_mono hsub (emissions_sign hτ xs 0) 0

/-- A step that stays inside the band accumulates. -/
theorem step_quiet_of_bounds {T a x : ℚ} (l : ℤ) (f : ℕ) (hx : |x| ≤ T)
    (h1 : -T ≤ a + x) (h2 : a + x ≤ T) :
    step T ⟨a, l, f⟩ x = ⟨a + x, l, f⟩ := by
  have h : |a + x| ≤ T := abs_le.2 ⟨h1, h2⟩
  simp [step, not_lt.2 hx, not_lt.2 h]

/-- A step whose accumulated residue crosses the band banks the residue. -/
theorem step_bank {T a x : ℚ} (l : ℤ) (f : ℕ) (hx : |x| ≤ T) (h : T < |a + x|) :
    step T ⟨a, l, f⟩ x = emit ⟨a, l, f⟩ (a + x) := by
  simp [step, not_lt.2 hx, h]

/-- Zai's family: any coarser threshold short of double can report a flip the finer one does
not. -/
theorem flipCount_below_double {τ ε : ℚ} (hε : 0 < ε) (hlt : ε < τ) :
    ∃ xs : List ℚ, flipCount τ xs = 0 ∧ flipCount (τ + ε) xs = 1 := by
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = -(τ + ε / 2) / 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℚ, z = -(τ + ε) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = (3 * τ + ε) / 4 := ⟨_, rfl⟩
  have hτ : 0 < τ := lt_trans hε hlt
  have ay : ∀ T, τ ≤ T → |y| ≤ T := fun T h => abs_le.2 ⟨by linarith, by linarith⟩
  have az : ∀ T, τ ≤ T → |z| ≤ T := fun T h => abs_le.2 ⟨by linarith, by linarith⟩
  have aw : ∀ T, τ ≤ T → |w| ≤ T := fun T h => abs_le.2 ⟨by linarith, by linarith⟩
  have over : ∀ {q T : ℚ}, T < -q → T < |q| := fun h => lt_of_lt_of_le h (neg_le_abs _)
  have hr : ∀ T : ℚ, flipCount T [y, y, z, w, w] =
      (step T (step T (step T (step T (step T ⟨0, 0, 0⟩ y) y) z) w) w).flips := fun _ => by
    simp only [flipCount, run, init, List.foldl]
  refine ⟨[y, y, z, w, w], ?_, ?_⟩
  · have le : τ ≤ τ := le_rfl
    rw [hr, step_quiet_of_bounds 0 0 (ay τ le) (by linarith) (by linarith),
      step_bank 0 0 (ay τ le) (over (by linarith))]
    have n1 : sgnZ (0 + y + y) = -1 := sgnZ_neg_of_neg (by linarith)
    simp only [emit, n1]
    simp only [mul_neg, zero_mul, neg_zero, lt_self_iff_false, ite_false, Nat.add_zero]
    rw [step_quiet_of_bounds (-1) 0 (az τ le) (by linarith) (by linarith),
      step_quiet_of_bounds (-1) 0 (aw τ le) (by linarith) (by linarith),
      step_quiet_of_bounds (-1) 0 (aw τ le) (by linarith) (by linarith)]
  · have le : τ ≤ τ + ε := by linarith
    rw [hr, step_quiet_of_bounds 0 0 (ay _ le) (by linarith) (by linarith),
      step_quiet_of_bounds 0 0 (ay _ le) (by linarith) (by linarith),
      step_bank 0 0 (az _ le) (over (by linarith))]
    have n2 : sgnZ (0 + y + y + z) = -1 := sgnZ_neg_of_neg (by linarith)
    simp only [emit, n2]
    simp only [mul_neg, zero_mul, neg_zero, lt_self_iff_false, ite_false, Nat.add_zero]
    rw [step_quiet_of_bounds (-1) 0 (aw _ le) (by linarith) (by linarith),
      step_bank (-1) 0 (aw _ le)
        (lt_of_lt_of_le (show τ + ε < 0 + w + w by linarith) (le_abs_self _))]
    have p : sgnZ (w + w) = 1 := sgnZ_pos_of_pos (by linarith)
    simp [emit, p]

/-- **The sharp law:** for `0 < τ < T`, no list counts more at `T` than at `τ` exactly when
`2τ ≤ T`. -/
theorem antitone_iff_double {τ T : ℚ} (hτ : 0 < τ) (hlt : τ < T) :
    (∀ xs, flipCount T xs ≤ flipCount τ xs) ↔ 2 * τ ≤ T := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨xs, h0, h1⟩ := flipCount_below_double (τ := τ) (ε := T - τ) (by linarith)
      (by linarith [lt_of_not_ge hc])
    have hT : τ + (T - τ) = T := by ring
    rw [hT] at h1
    have := h xs
    omega
  · exact fun h xs => flipCount_antitone_of_double hτ.le h xs

end SignFlip
