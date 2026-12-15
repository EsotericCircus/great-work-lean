/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.CosineBlindSpot
public import GreatWorkLean.EpistemicLedger
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail-Ratio Drift Guards, Seam-Flux Singularity Bounds, and Epoch Disjoint Quenching

Formalizes three signal-integrity guard invariants over exact rationals (`ℚ`) and finite sets:
1. **Pointwise Tail-Ratio Gate (`tailRatioGate`):** Equivalent to `x i ≤ τ * π i` on strictly
   positive baselines (`tailRatioGate_iff_mul`), rejects the `CosineBlindSpot` 4x tail-drift witness
   for every `τ < 4` even when `cosSq4 piDist xDist > 99 / 100`
   (`tailRatio_rejects_cosine`), enforces `1 ≤ τ` on normalized distributions
   (`tailRatio_lower_bound_one`), and caps per-state excess mass (`tailRatioGate_excess_bound`).
2. **Clamped Seam-Flux Singularity & Positive-Delta Guard (`rawClampedFlux`, `guardedFlux`):**
   Proves that clamping non-positive denominators (`max 0 dx2 + ε`) exceeds any finite threshold
   `T` for sufficiently small `ε > 0` whenever `dx2 ≤ 0` and `0 < dx3`
   (`rawClampedFlux_unbounded`), while the positive-delta guard vanishes cleanly for
   `dx2 ≤ 0` (`guardedFlux_zero_of_nonpos`) and respects linear ceilings on positive handoffs
   (`guardedFlux_le_of_mul_le`, `guardedFlux_monotone_num`).
3. **Epoch-Bounded Disjoint-Subset Quenching (`disjoint_nonempty_card_le`):**
   Any family of `k` pairwise-disjoint nonempty subsets of a finite label universe `U` satisfies
   `k ≤ U.card`.
4. **Epistemic Customs Gate (`tailRatio_rejection_formal`, `guardedFlux_ceiling_hyp`):**
   Routes pure algebraic invariants into `.formal` while keeping empirical threshold hypotheses
   quarantined in `.hypothesis` via `EpistemicDerivation.liftHypothesis`.
-/

namespace TailSeamGuard

/-- Pointwise relative drift ratio `x i / π i` on `Fin n → ℚ`. -/
@[expose] public def tailRatio {n : ℕ} (π x : Fin n → ℚ) (i : Fin n) : ℚ :=
  x i / π i

/-- Pointwise tail-ratio gate requiring every coordinate ratio to stay at or below `τ`. -/
@[expose] public def tailRatioGate {n : ℕ} (π x : Fin n → ℚ) (τ : ℚ) : Prop :=
  ∀ i : Fin n, tailRatio π x i ≤ τ

/-- Raw clamped seam-flux ratio `dx3 / (max 0 dx2 + ε)`. -/
@[expose] public def rawClampedFlux (dx2 dx3 ε : ℚ) : ℚ :=
  dx3 / (max 0 dx2 + ε)

/-- Positive-delta guarded seam-flux ratio: `dx3 / dx2` when `0 < dx2`, else `0`. -/
@[expose] public def guardedFlux (dx2 dx3 : ℚ) : ℚ :=
  if 0 < dx2 then dx3 / dx2 else 0

/-- On strictly positive baselines, `tailRatioGate π x τ` is equivalent to `∀ i, x i ≤ τ * π i`. -/
public theorem tailRatioGate_iff_mul {n : ℕ} {π x : Fin n → ℚ} {τ : ℚ}
    (hπ : ∀ i : Fin n, 0 < π i) :
    tailRatioGate π x τ ↔ ∀ i : Fin n, x i ≤ τ * π i := by
  constructor
  · intro h i
    exact (div_le_iff₀ (hπ i)).mp (h i)
  · intro h i
    exact (div_le_iff₀ (hπ i)).mpr (h i)

/-- Every tail-ratio threshold `τ < 4` rejects the `CosineBlindSpot` witness `(piDist, xDist)`
even though its squared cosine similarity strictly exceeds `99 / 100`. -/
public theorem tailRatio_rejects_cosine {τ : ℚ} (hτ : τ < 4) :
    ¬ tailRatioGate piDist xDist τ ∧ (99 : ℚ) / 100 < cosSq4 piDist xDist := by
  refine ⟨?_, cosSq_witness_gt_ninety_nine_hundredths⟩
  intro hgate
  have h3 : tailRatio piDist xDist 3 ≤ τ := hgate 3
  have h4 : tailRatio piDist xDist 3 = 4 := tail_inflation_eq_four
  linarith

/-- Any satisfiable tail-ratio bound between two normalized distributions requires `1 ≤ τ`. -/
public theorem tailRatio_lower_bound_one {n : ℕ} {π x : Fin n → ℚ} {τ : ℚ}
    (hπ_pos : ∀ i : Fin n, 0 < π i)
    (hπ_sum : ∑ i : Fin n, π i = 1)
    (hx_sum : ∑ i : Fin n, x i = 1)
    (hgate : tailRatioGate π x τ) :
    1 ≤ τ := by
  have hmul : ∀ i : Fin n, x i ≤ τ * π i := (tailRatioGate_iff_mul hπ_pos).mp hgate
  have hsum : ∑ i : Fin n, x i ≤ ∑ i : Fin n, τ * π i :=
    Finset.sum_le_sum fun i _ => hmul i
  rw [hx_sum, ← Finset.mul_sum, hπ_sum, mul_one] at hsum
  exact hsum

/-- Pointwise excess mass bound under `tailRatioGate`. -/
public theorem tailRatioGate_excess_bound {n : ℕ} {π x : Fin n → ℚ} {τ : ℚ}
    (hπ_pos : ∀ i : Fin n, 0 < π i)
    (hgate : tailRatioGate π x τ) (i : Fin n) :
    x i - π i ≤ (τ - 1) * π i := by
  have hi : x i ≤ τ * π i := (tailRatioGate_iff_mul hπ_pos).mp hgate i
  linarith

/-- When `dx2 ≤ 0`, the clamped denominator collapses to `ε`. -/
public theorem rawClampedFlux_nonpos {dx2 dx3 ε : ℚ} (hdx2 : dx2 ≤ 0) :
    rawClampedFlux dx2 dx3 ε = dx3 / ε := by
  unfold rawClampedFlux
  rw [max_eq_left hdx2, zero_add]

/-- Clamped seam-flux singularity trap: for any threshold `T` and any `0 < dx3`, there exists
`0 < ε` such that `rawClampedFlux dx2 dx3 ε` strictly exceeds `T` for every `dx2 ≤ 0`. -/
public theorem rawClampedFlux_unbounded (T dx3 : ℚ) (hdx3 : 0 < dx3) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ dx2 : ℚ, dx2 ≤ 0 → T < rawClampedFlux dx2 dx3 ε := by
  let M : ℚ := max 0 T + 1
  have hM_pos : 0 < M := by
    have h0 : (0 : ℚ) ≤ max 0 T := le_max_left 0 T
    linarith
  have hε_pos : 0 < dx3 / M := div_pos hdx3 hM_pos
  refine ⟨dx3 / M, hε_pos, ?_⟩
  intro dx2 hdx2
  rw [rawClampedFlux_nonpos hdx2]
  have hTM : T < M := lt_of_le_of_lt (le_max_right 0 T) (lt_add_one (max 0 T))
  have h1 : T * (dx3 / M) < M * (dx3 / M) := mul_lt_mul_of_pos_right hTM hε_pos
  have h2 : M * (dx3 / M) = dx3 := mul_div_cancel₀ dx3 (ne_of_gt hM_pos)
  exact (lt_div_iff₀ hε_pos).mpr (lt_of_lt_of_eq h1 h2)

/-- The positive-delta guard eliminates the non-positive denominator singularity identically. -/
public theorem guardedFlux_zero_of_nonpos {dx2 dx3 : ℚ} (hdx2 : dx2 ≤ 0) :
    guardedFlux dx2 dx3 = 0 := by
  unfold guardedFlux
  have hnot : ¬ (0 < dx2) := not_lt.mpr hdx2
  simp [hnot]

/-- On positive handoffs (`0 < dx2`), a linear numerator bound `dx3 ≤ B * dx2` caps `guardedFlux`
at `B`. -/
public theorem guardedFlux_le_of_mul_le {dx2 dx3 B : ℚ}
    (hdx2 : 0 < dx2) (hle : dx3 ≤ B * dx2) :
    guardedFlux dx2 dx3 ≤ B := by
  simp only [guardedFlux, hdx2, ↓reduceIte]
  exact (div_le_iff₀ hdx2).mpr hle

/-- On positive handoffs (`0 < dx2`), `guardedFlux` is monotone in the numerator `dx3`. -/
public theorem guardedFlux_monotone_num {dx2 dx3 dx3' : ℚ}
    (hdx2 : 0 < dx2) (hle : dx3 ≤ dx3') :
    guardedFlux dx2 dx3 ≤ guardedFlux dx2 dx3' := by
  simp only [guardedFlux, hdx2, ↓reduceIte]
  exact div_le_div_of_nonneg_right hle (le_of_lt hdx2)

/-- Epoch-bounded disjoint-subset quenching: any `k` pairwise-disjoint nonempty subsets of a finite
universe `U` satisfy `k ≤ U.card`. -/
public theorem disjoint_nonempty_card_le {L : Type*}
    {k : ℕ} (U : Finset L) (f : Fin k → Finset L)
    (hne : ∀ i : Fin k, (f i).Nonempty)
    (hsub : ∀ i : Fin k, f i ⊆ U)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (f i) (f j)) :
    k ≤ U.card := by
  classical
  have hcard_one : ∀ i : Fin k, 1 ≤ (f i).card := fun i => Finset.one_le_card.mpr (hne i)
  have hbi_sub : (Finset.univ : Finset (Fin k)).biUnion f ⊆ U := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hxi⟩
    exact hsub i hxi
  have hbi_card : ((Finset.univ : Finset (Fin k)).biUnion f).card =
      ∑ i : Fin k, (f i).card := by
    apply Finset.card_biUnion
    intro i _ j _ hij
    exact hdisj i j hij
  have hsum_ge : k ≤ ∑ i : Fin k, (f i).card := by
    calc
      k = ∑ _i : Fin k, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin k, (f i).card := Finset.sum_le_sum fun i _ => hcard_one i
  calc
    k ≤ ∑ i : Fin k, (f i).card := hsum_ge
    _ = ((Finset.univ : Finset (Fin k)).biUnion f).card := hbi_card.symm
    _ ≤ U.card := Finset.card_le_card hbi_sub

/-- Epistemic customs gate: the tail-ratio rejection of the `CosineBlindSpot` witness sits in
`.formal`. -/
public theorem tailRatio_rejection_formal {τ : ℚ} (hτ : τ < 4) :
    EpistemicDerivation .formal
      (¬ tailRatioGate piDist xDist τ ∧ (99 : ℚ) / 100 < cosSq4 piDist xDist) :=
  EpistemicDerivation.formalProof (tailRatio_rejects_cosine hτ)

/-- Epistemic customs gate: combining an empirical hypothesis `H` with the formal `guardedFlux`
ceiling keeps the derived claim quarantined in `.hypothesis`. -/
public theorem guardedFlux_ceiling_hyp {H : Prop} {dx2 dx3 B : ℚ}
    (hH : EpistemicDerivation .hypothesis H)
    (hbridge : H → 0 < dx2 ∧ dx3 ≤ B * dx2) :
    EpistemicDerivation .hypothesis (guardedFlux dx2 dx3 ≤ B) :=
  EpistemicDerivation.liftHypothesis hH fun h =>
    EpistemicDerivation.formalProof (guardedFlux_le_of_mul_le (hbridge h).1 (hbridge h).2)

end TailSeamGuard
