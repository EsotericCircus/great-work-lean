module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Variance Minimization, Sublinear Complexity, Geometric Convergence, and Stack Invariants

Pure mathematical formalization (`[FORMAL]`) covering:
1. Two-partition entropy export balance (`ΔS_loc + ΔS_env ≥ 0`),
2. Multiplicative contraction & non-collapse of products (`a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0`),
3. Sublinear logarithmic growth (`C n ≤ K * log n → C n / n → 0`),
4. Geometric series convergence wall (`|r| < 1` vs. unbounded divergence at `r = 1`),
5. Unique variance minimization at the arithmetic mean (`sqDev x z` minimized iff `z = meanVec x`),
6. Skew-symmetric bilinear zero-sum cancellation (`∑ i, ∑ j, R i j * p i * p j = 0`),
7. 3D orthogonal norm preservation (`rotX90`, `rotZ90`) and explicit non-commutativity,
8. Finite Kuratowski closure idempotence vs. positive-threshold hinge non-idempotence.

Domain correspondences live separately in `BRIDGE.md` (`[CHOSEN]` / `[HYPOTHESIS]`).
-/

namespace StackBounds

/-! ### 1. Open-System Entropy Export Balance & Operator Product Non-Collapse -/

/-- If `dS_loc + dS_env ≥ 0` and local entropy drops (`dS_loc < 0`), then environmental
entropy export must be strictly positive (`0 < -dS_loc ≤ dS_env`). -/
public theorem export_entropy_pos (dS_loc dS_env : ℚ)
    (hbal : 0 ≤ dS_loc + dS_env) (hneg : dS_loc < 0) :
    0 < -dS_loc ∧ -dS_loc ≤ dS_env := by
  exact ⟨by linarith, by linarith⟩

/-- Repeated scaling by `|r| ≤ 1` never amplifies a non-negative norm bound. -/
public theorem scalar_norm_contract (r v : ℝ) (hv : 0 ≤ v) (hr : |r| ≤ 1) (n : ℕ) :
    |r| ^ n * v ≤ v := by
  have hpow : |r| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg r) hr
  nlinarith

/-- Product non-collapse over `ℚ`: `a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0`. -/
public theorem prod_nonzero_iff (a b : ℚ) :
    a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 :=
  mul_ne_zero_iff

/-! ### 2. Sublinear Logarithmic Complexity Decay (`C n / n → 0`) -/

/-- Canonical logarithmic ratio limit: `Real.log n / n → 0` along `Filter.atTop`. -/
public theorem log_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h_rpow : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h_real : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using h_rpow
  exact h_real.comp tendsto_natCast_atTop_atTop

/-- Sublinear logarithmic cost ceiling: any non-negative `C n ≤ K * log n`
has amortized cost `C n / n → 0` along `Filter.atTop`. -/
public theorem sublinear_cost_zero (C : ℕ → ℝ) (K : ℝ)
    (hC : ∀ n : ℕ, 1 ≤ n → 0 ≤ C n ∧ C n ≤ K * Real.log (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ => C n / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h_lim : Filter.Tendsto (fun n : ℕ => K * (Real.log (n : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (K * 0)) :=
    log_div_tendsto_zero.const_mul K
  rw [mul_zero] at h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    exact div_nonneg (hC n hn).1 (Nat.cast_nonneg n)
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul : C n ≤ K * Real.log (n : ℝ) := (hC n hn).2
    calc
      C n / (n : ℝ) ≤ (K * Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hmul (le_of_lt hn_pos)
      _ = K * (Real.log (n : ℝ) / (n : ℝ)) := by ring

/-! ### 3. Geometric Series Convergence Wall (`|r| < 1` vs. `r = 1`) -/

/-- Closed-form partial sum for geometric ratios `r ≠ 1`. -/
public theorem geom_partial_sum_eq (r : ℝ) (hr : r ≠ 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, r ^ k) = (1 - r ^ N) / (1 - r) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

/-- Convergence wall inside `|r| < 1`: partial sums converge to `(1 - r)⁻¹`. -/
public theorem geom_series_converges (r : ℝ) (hr : |r| < 1) :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, r ^ k)
      Filter.atTop (nhds (1 / (1 - r))) := by
  have hr_ne : r ≠ 1 := by
    intro h
    rw [h, abs_one] at hr
    exact lt_irrefl 1 hr
  have hcongr : (fun N : ℕ => ∑ k ∈ Finset.range N, r ^ k) =
      (fun N : ℕ => (1 - r ^ N) / (1 - r)) := by
    ext N
    exact geom_partial_sum_eq r hr_ne N
  rw [hcongr]
  have hpow : Filter.Tendsto (fun N : ℕ => r ^ N) Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [norm_pow, Real.norm_eq_abs] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr
  have hnum : Filter.Tendsto (fun N : ℕ => 1 - r ^ N) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  rw [sub_zero] at hnum
  exact hnum.div_const (1 - r)

/-- Unbounded divergence at `r = 1`: partial sums of unit terms exceed any `B : ℕ`. -/
public theorem unit_series_diverges (B : ℕ) :
    ∃ N : ℕ, B < ∑ _k ∈ Finset.range N, (1 : ℕ) := by
  refine ⟨B + 1, ?_⟩
  simp

/-! ### 4. Unique Variance-Minimizing Mean (`sqDev x z`) -/

/-- Arithmetic mean of a non-empty `n + 1`-element rational vector. -/
@[expose] public def meanVec {n : ℕ} (x : Fin (n + 1) → ℚ) : ℚ :=
  (∑ i, x i) / ((n + 1 : ℕ) : ℚ)

/-- Sum of squared deviations of `x` from reference point `z`. -/
@[expose] public def sqDev {n : ℕ} (x : Fin (n + 1) → ℚ) (z : ℚ) : ℚ :=
  ∑ i, (x i - z) ^ 2

/-- Parallel-axis decomposition: `sqDev x z = sqDev x (meanVec x) + (n + 1) * (z - meanVec x)^2`. -/
public theorem sqDev_parallel_axis {n : ℕ} (x : Fin (n + 1) → ℚ) (z : ℚ) :
    sqDev x z = sqDev x (meanVec x) + ((n + 1 : ℕ) : ℚ) * (z - meanVec x) ^ 2 := by
  set μ : ℚ := meanVec x
  have hn_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsum_mu : ∑ i : Fin (n + 1), (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [μ, meanVec]
    field_simp
    ring
  have hpoint : ∀ i : Fin (n + 1),
      (x i - z) ^ 2 =
        (x i - μ) ^ 2 - 2 * (z - μ) * (x i - μ) + (z - μ) ^ 2 := by
    intro i
    ring
  calc
    sqDev x z = ∑ i : Fin (n + 1), (x i - z) ^ 2 := rfl
    _ = ∑ i : Fin (n + 1),
          ((x i - μ) ^ 2 - 2 * (z - μ) * (x i - μ) + (z - μ) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => hpoint i
    _ = (∑ i : Fin (n + 1), (x i - μ) ^ 2) -
          (∑ i : Fin (n + 1), 2 * (z - μ) * (x i - μ)) +
          (∑ _i : Fin (n + 1), (z - μ) ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = sqDev x μ - 2 * (z - μ) * (∑ i : Fin (n + 1), (x i - μ)) +
          ((n + 1 : ℕ) : ℚ) * (z - μ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rfl
    _ = sqDev x (meanVec x) + ((n + 1 : ℕ) : ℚ) * (z - meanVec x) ^ 2 := by
        rw [hsum_mu]
        ring

/-- Global optimality: the arithmetic mean minimizes squared deviation across all `z : ℚ`. -/
public theorem mean_minimizes_sqDev {n : ℕ} (x : Fin (n + 1) → ℚ) (z : ℚ) :
    sqDev x (meanVec x) ≤ sqDev x z := by
  rw [sqDev_parallel_axis x z]
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℚ) * (z - meanVec x) ^ 2 := by positivity
  linarith

/-- Uniqueness: `sqDev x z = sqDev x (meanVec x)` holds iff `z = meanVec x`. -/
public theorem mean_unique_minimizer {n : ℕ} (x : Fin (n + 1) → ℚ) (z : ℚ) :
    sqDev x z = sqDev x (meanVec x) ↔ z = meanVec x := by
  rw [sqDev_parallel_axis x z]
  have hn_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  constructor
  · intro heq
    have hzero : ((n + 1 : ℕ) : ℚ) * (z - meanVec x) ^ 2 = 0 := by linarith
    have hsq : (z - meanVec x) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hn_pos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hz
    rw [hz]
    ring

/-! ### 5. Skew-Symmetric Bilinear Coupling Cancellation -/

/-- Any skew-symmetric coupling matrix `R i j = -R j i` induces zero net bilinear sum. -/
public theorem skew_bilinear_zero {n : ℕ} (R : Fin n → Fin n → ℚ) (p : Fin n → ℚ)
    (hskew : ∀ i j, R i j = -R j i) :
    ∑ i, ∑ j, R i j * p i * p j = 0 := by
  set S : ℚ := ∑ i, ∑ j, R i j * p i * p j
  have hswap : S = -S := by
    calc
      S = ∑ j, ∑ i, R i j * p i * p j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(R j i * p j * p i) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hskew i j]
          ring
      _ = -∑ j, ∑ i, R j i * p j * p i := by
          simp only [Finset.sum_neg_distrib]
      _ = -S := rfl
  linarith

/-! ### 6. 3D Orthogonal Preservation vs. Non-Commutativity -/

/-- Quarter-turn about the x-axis on `ℚ^3`: `(x, y, z) ↦ (x, -z, y)`. -/
@[expose] public def rotX90 (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![v 0, -v 2, v 1]

/-- Quarter-turn about the z-axis on `ℚ^3`: `(x, y, z) ↦ (-y, x, z)`. -/
@[expose] public def rotZ90 (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![-v 1, v 0, v 2]

/-- `rotX90` preserves exact Euclidean squared norm on `ℚ^3`. -/
public theorem rotX90_norm_sq (v : Fin 3 → ℚ) :
    ∑ i, (rotX90 v i) ^ 2 = ∑ i, (v i) ^ 2 := by
  simp [Fin.sum_univ_three, rotX90]
  ring

/-- `rotZ90` preserves exact Euclidean squared norm on `ℚ^3`. -/
public theorem rotZ90_norm_sq (v : Fin 3 → ℚ) :
    ∑ i, (rotZ90 v i) ^ 2 = ∑ i, (v i) ^ 2 := by
  simp [Fin.sum_univ_three, rotZ90]
  ring

/-- Explicit 3D non-commutativity witness: `rotX90 (rotZ90 e₀) ≠ rotZ90 (rotX90 e₀)`. -/
public theorem rot3d_noncomm :
    rotX90 (rotZ90 ![1, 0, 0]) ≠ rotZ90 (rotX90 ![1, 0, 0]) := by
  intro h
  have h1 := congrFun h 1
  norm_num [rotX90, rotZ90] at h1

/-! ### 7. Finite Closure Idempotence vs. Positive-Threshold Hinge Non-Idempotence -/

/-- Abstract finite closure operator satisfying Kuratowski axioms on `Finset α`. -/
public structure FinClosureOp (α : Type) where
  cl : Finset α → Finset α
  extensive : ∀ s, s ⊆ cl s
  monotone : ∀ {s t}, s ⊆ t → cl s ⊆ cl t
  idempotent : ∀ s, cl (cl s) = cl s

/-- Explicit closure idempotence theorem (`cl (cl s) = cl s`). -/
public theorem closure_idempotent {α : Type} (op : FinClosureOp α) (s : Finset α) :
    op.cl (op.cl s) = op.cl s :=
  op.idempotent s

/-- Union monotonicity: `cl a ∪ cl b ⊆ cl (a ∪ b)`. -/
public theorem closure_union_sub {α : Type} [DecidableEq α] (op : FinClosureOp α)
    (a b : Finset α) :
    op.cl a ∪ op.cl b ⊆ op.cl (a ∪ b) :=
  Finset.union_subset
    (op.monotone Finset.subset_union_left)
    (op.monotone Finset.subset_union_right)

/-- Contrast witness: thresholded hinge `max 0 (x - 1)` is NOT idempotent (`1 ≠ 2`). -/
public theorem hinge_not_idempotent :
    max (0 : ℚ) (max 0 (3 - 1) - 1) ≠ max 0 (3 - 1) := by
  norm_num

/-! ### 8. Epistemic Ledger Gates -/

/-- Formal theorem certificate wrapping unique variance minimization at the mean. -/
public theorem variance_min_formal :
    EpistemicDerivation .formal
      (∀ (n : ℕ) (x : Fin (n + 1) → ℚ) (z : ℚ),
        sqDev x (meanVec x) ≤ sqDev x z ∧ (sqDev x z = sqDev x (meanVec x) ↔ z = meanVec x)) :=
  EpistemicDerivation.formalProof fun _ x z =>
    ⟨mean_minimizes_sqDev x z, mean_unique_minimizer x z⟩

/-- Empirical telemetry-stack hypothesis remains strictly quarantined in `.hypothesis`. -/
public theorem empirical_stack_hyp (mse_obs mse_null : ℚ) :
    EpistemicDerivation .hypothesis (mse_obs < mse_null) :=
  EpistemicDerivation.hypothesisClaim

end StackBounds
