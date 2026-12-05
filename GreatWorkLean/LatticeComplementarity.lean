/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Complementarity, Non-Abelian Lattice Gates, and Quorum Dominance

Formalizes three discrete distributed-system primitives over `Q_6` / `Fin 3 → Bool`:
1. Diagonal spin dot products penalize complementary specialization (`+3` for clones vs. `-3`
   for orthogonal specialists), whereas union coverage rewards complementarity (`3` vs. `2`).
2. On 6-bit states `(p1, p2, p3, c1, c2, c3)`, disjoint bit-flips `(NOT_1, NOT_2)` commute on
   all `64/64` states while coupled `(NOT_2, CNOT p2→c3)` diverge on all `64/64` states.
3. For independent node reliability `q ∈ (0, 1)`, 2-of-3 quorum voting strictly dominates
   3-of-3 conjunction (`allThreeRel q < majorityThreeRel q`) and strictly beats a single
   node whenever `1/2 < q`.
-/

/-- Bipolar spin encoding `true ↦ +1`, `false ↦ -1`. -/
public def spinVal (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Bilinear spin dot product over 3 capability strata. -/
public def isingDot3 (u v : Fin 3 → Bool) : ℤ :=
  ∑ m : Fin 3, spinVal (u m) * spinVal (v m)

/-- Union coverage count over 3 capability strata. -/
public def unionCount3 (u v : Fin 3 → Bool) : ℕ :=
  ∑ m : Fin 3, if u m || v m then 1 else 0

/-- Baseline node capability mask `(1, 1, 0)`. -/
public def clonePairA : Fin 3 → Bool :=
  ![true, true, false]

/-- Orthogonal complementary specialist mask `(0, 0, 1)`. -/
public def compSpecB : Fin 3 → Bool :=
  ![false, false, true]

/-- Bilinear spin dot product scores clones `+3` and complementary pairs `-3`. -/
public theorem isingDot3_penalizes_complementarity :
    isingDot3 clonePairA clonePairA = 3 ∧ isingDot3 clonePairA compSpecB = -3 := by
  decide

/-- Union coverage scores complementary pairs `3` vs. `2` for identical clones. -/
public theorem unionCount3_rewards_complementarity :
    unionCount3 clonePairA compSpecB = 3 ∧ unionCount3 clonePairA clonePairA = 2 := by
  decide

/-- Six-bit lattice state `(p1, p2, p3, c1, c2, c3)` representing polarity and capability. -/
public abbrev State6 : Type :=
  Bool × Bool × Bool × Bool × Bool × Bool

/-- Bit-flip gate on the first polarity bit `p1`. -/
public def notP1 (s : State6) : State6 :=
  (!s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)

/-- Bit-flip gate on the second polarity bit `p2`. -/
public def notP2 (s : State6) : State6 :=
  (s.1, !s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)

/-- Controlled-NOT gate flipping `c3` conditioned on `p2`. -/
public def cnotP2C3 (s : State6) : State6 :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, xor s.2.2.2.2.2 s.2.1)

/-- Disjoint single-bit polarity flips commute across all 64 states. -/
public theorem notP1_comm_notP2 :
    ∀ s : State6, notP1 (notP2 s) = notP2 (notP1 s) := by
  intro s
  rcases s with ⟨p1, p2, p3, c1, c2, c3⟩
  cases p1 <;> cases p2 <;> rfl

/-- Coupled `(NOT_2, CNOT p2→c3)` operators fail to commute on all 64/64 lattice states. -/
public theorem notP2_noncomm_cnotP2C3_all_64 :
    ∀ s : State6, notP2 (cnotP2C3 s) ≠ cnotP2C3 (notP2 s) := by
  intro s
  rcases s with ⟨p1, p2, p3, c1, c2, c3⟩
  cases p1 <;> cases p2 <;> cases p3 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide

/-- Exact reliability polynomial for 2-of-3 quorum agreement. -/
public def majorityThreeRel (q : ℝ) : ℝ :=
  3 * q ^ 2 * (1 - q) + q ^ 3

/-- Exact reliability polynomial for unanimous 3-of-3 conjunction. -/
public def allThreeRel (q : ℝ) : ℝ :=
  q ^ 3

/-- 2-of-3 quorum strictly dominates 3-of-3 unanimity for every `q ∈ (0, 1)`. -/
public theorem majorityThreeRel_gt_allThreeRel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    allThreeRel q < majorityThreeRel q := by
  unfold allThreeRel majorityThreeRel
  have hdiff : 0 < 3 * q ^ 2 * (1 - q) := by
    have h1 : 0 < 1 - q := by linarith
    positivity
  linarith

/-- Condorcet threshold: 2-of-3 quorum beats a single node iff `1/2 < q` (for `q ∈ (0, 1)`). -/
public theorem majorityThreeRel_gt_single_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q < majorityThreeRel q ↔ (1 / 2 : ℝ) < q := by
  unfold majorityThreeRel
  have hfac : 3 * q ^ 2 * (1 - q) + q ^ 3 - q = q * (1 - q) * (2 * q - 1) := by ring
  have hpos : 0 < q * (1 - q) := by
    have h1 : 0 < 1 - q := by linarith
    positivity
  constructor
  · intro h
    have hdiff : 0 < q * (1 - q) * (2 * q - 1) := by linarith
    have hlin : 0 < 2 * q - 1 := by nlinarith
    linarith
  · intro h
    have hlin : 0 < 2 * q - 1 := by linarith
    have hdiff : 0 < q * (1 - q) * (2 * q - 1) := mul_pos hpos hlin
    linarith
