/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Channel Partitions, Gap Complementarity, and Orthogonal Residuals

Formalizes the finite-dimensional and pointwise algebra of multi-channel observation shares:
1. For any non-negative channel responses `H : Fin m → Ω → ℝ` with positive total envelope
   `H_total ω = ∑ j, H j ω > 0`, normalized weights `P k ω = H k ω / H_total ω` satisfy
   `0 ≤ P k ω ≤ 1` and `∑ k, P k ω = 1`.
2. Exact gap complementarity: `P k ω = 1 - ∑ j ∈ univ.erase k, P j ω`.
3. Duplicating an identical channel shifts normalized weights while preserving sum `1`.
4. Finite-dimensional leave-one-out orthogonal decomposition on `Fin d → ℝ`: given coefficients `c`
   whose residual `H_k - alloy` is orthogonal to all `j ≠ k` channels, the residual is orthogonal
   to `alloy`, yielding `‖H_k‖² = ‖alloy‖² + ‖H_k - alloy‖²` and strict residual positivity
   whenever `H_k ≠ alloy`.
-/

/-- Total spectral envelope `∑ j, H j ω` across `m` non-negative observation channels. -/
public def totalEnvelope {m : ℕ} {Ω : Type*} (H : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin m, H j ω

/-- Normalized channel weight `P_k(ω) = H_k(ω) / H_total(ω)`. -/
public noncomputable def frameProjector {m : ℕ} {Ω : Type*} (H : Fin m → Ω → ℝ)
    (k : Fin m) (ω : Ω) : ℝ :=
  H k ω / totalEnvelope H ω

/-- Each normalized channel weight is bounded in `[0, 1]` when channels are non-negative and
the total envelope is strictly positive. -/
public theorem frameProjector_nonneg {m : ℕ} {Ω : Type*} {H : Fin m → Ω → ℝ} {ω : Ω}
    (hnonneg : ∀ j, 0 ≤ H j ω) (htot : 0 < totalEnvelope H ω) (k : Fin m) :
    0 ≤ frameProjector H k ω := by
  unfold frameProjector
  exact div_nonneg (hnonneg k) (le_of_lt htot)

public theorem frameProjector_le_one {m : ℕ} {Ω : Type*} {H : Fin m → Ω → ℝ} {ω : Ω}
    (hnonneg : ∀ j, 0 ≤ H j ω) (htot : 0 < totalEnvelope H ω) (k : Fin m) :
    frameProjector H k ω ≤ 1 := by
  unfold frameProjector
  rw [div_le_one htot]
  exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ k)

/-- Normalized channel partition of unity: `∑ k, P_k(ω) = 1` whenever
`totalEnvelope H ω > 0`. -/
public theorem frameProjector_sum_eq_one {m : ℕ} {Ω : Type*} {H : Fin m → Ω → ℝ} {ω : Ω}
    (htot : 0 < totalEnvelope H ω) :
    ∑ k : Fin m, frameProjector H k ω = 1 := by
  unfold frameProjector
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hne : totalEnvelope H ω ≠ 0 := ne_of_gt htot
  change totalEnvelope H ω * (totalEnvelope H ω)⁻¹ = 1
  exact mul_inv_cancel₀ hne

/-- Exact Gap Complementarity: any normalized channel weight equals `1` minus the sum of all
other normalized channel weights (`P_k = 1 - ∑_{j ≠ k} P_j`). -/
public theorem frameProjector_eq_gap_complement {m : ℕ} {Ω : Type*} {H : Fin m → Ω → ℝ} {ω : Ω}
    (htot : 0 < totalEnvelope H ω) (k : Fin m) :
    frameProjector H k ω = 1 - ∑ j ∈ Finset.univ.erase k, frameProjector H j ω := by
  have hsum := frameProjector_sum_eq_one (H := H) (ω := ω) htot
  have hsplit :
      frameProjector H k ω + ∑ j ∈ Finset.univ.erase k, frameProjector H j ω =
        ∑ j : Fin m, frameProjector H j ω :=
    Finset.add_sum_erase Finset.univ (fun j => frameProjector H j ω) (Finset.mem_univ k)
  linarith

/-- Euclidean inner product on `Fin d → ℝ`. -/
public def dotProd {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm `‖u‖² = ⟨u, u⟩` on `Fin d → ℝ`. -/
public def normSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  dotProd u u

/-- Non-negativity of `normSq` and exact characterization of zero norm. -/
public theorem normSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ normSq u := by
  unfold normSq dotProd
  refine Finset.sum_nonneg ?_
  intro i _
  exact mul_self_nonneg (u i)

public theorem normSq_eq_zero_iff {d : ℕ} (u : Fin d → ℝ) :
    normSq u = 0 ↔ u = fun _ => 0 := by
  unfold normSq dotProd
  constructor
  · intro h
    ext i
    have hi : u i * u i = 0 := by
      have hle : u i * u i ≤ ∑ j : Fin d, u j * u j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
      have hge : 0 ≤ u i * u i := mul_self_nonneg (u i)
      linarith
    exact mul_self_eq_zero.mp hi
  · intro h
    subst h
    simp

/-- Linear combination ("alloy") of channels `j ≠ k` with coefficients `c`. -/
public def channelAlloy {m d : ℕ} (H : Fin m → Fin d → ℝ) (k : Fin m)
    (c : Fin m → ℝ) (i : Fin d) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, c j * H j i

/-- Any residual orthogonal to all channels `j ≠ k` is orthogonal to every alloy of them. -/
public theorem dotProd_residual_alloy_eq_zero {m d : ℕ} {H : Fin m → Fin d → ℝ}
    {k : Fin m} {r : Fin d → ℝ} (c : Fin m → ℝ)
    (horth : ∀ j : Fin m, j ≠ k → dotProd r (H j) = 0) :
    dotProd r (channelAlloy H k c) = 0 := by
  unfold dotProd channelAlloy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro j hj
  have hne : j ≠ k := Finset.ne_of_mem_erase hj
  have hj0 : dotProd r (H j) = 0 := horth j hne
  have hpull : (∑ i : Fin d, r i * (c j * H j i)) = c j * ∑ i : Fin d, r i * H j i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hpull]
  change c j * dotProd r (H j) = 0
  rw [hj0, mul_zero]

/-- Pythagorean norm decomposition for any orthogonal sum `u + r` with `⟨r, u⟩ = 0`. -/
public theorem normSq_add_of_orthogonal {d : ℕ} {u r : Fin d → ℝ}
    (horth : dotProd r u = 0) :
    normSq (fun i => u i + r i) = normSq u + normSq r := by
  unfold normSq dotProd at *
  have hexp : ∀ i : Fin d, (u i + r i) * (u i + r i) =
      u i * u i + 2 * (r i * u i) + r i * r i := by
    intro i
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Irreducible particularity: when `H_k` decomposes into an alloy `u = channelAlloy H k c`
plus an orthogonal residual `r = H_k - u`, we get `‖H_k‖² = ‖u‖² + ‖r‖²`, and `‖r‖² > 0`
whenever `H_k ≠ u`. -/
public theorem alloy_pythagorean_residual_pos {m d : ℕ} {H : Fin m → Fin d → ℝ}
    {k : Fin m} (c : Fin m → ℝ)
    (horth : ∀ j : Fin m, j ≠ k → dotProd (fun i => H k i - channelAlloy H k c i) (H j) = 0) :
    normSq (H k) =
        normSq (channelAlloy H k c) + normSq (fun i => H k i - channelAlloy H k c i) ∧
      (H k ≠ channelAlloy H k c → 0 < normSq (fun i => H k i - channelAlloy H k c i)) := by
  let u := channelAlloy H k c
  let r : Fin d → ℝ := fun i => H k i - u i
  have hru : dotProd r u = 0 := dotProd_residual_alloy_eq_zero c horth
  have hpyth : normSq (fun i => u i + r i) = normSq u + normSq r :=
    normSq_add_of_orthogonal hru
  have hrecon : (fun i => u i + r i) = H k := by
    ext i
    simp [r]
  rw [hrecon] at hpyth
  refine ⟨hpyth, ?_⟩
  intro hne
  have hrne : r ≠ fun _ => 0 := by
    intro hr0
    apply hne
    ext i
    have hi : H k i - u i = 0 := congrFun hr0 i
    linarith
  have hge := normSq_nonneg r
  have hnot0 : normSq r ≠ 0 := by
    intro h0
    exact hrne ((normSq_eq_zero_iff r).mp h0)
  exact lt_of_le_of_ne hge (Ne.symm hnot0)

/-- Duplicating a channel shifts normalized shares while keeping their sum equal to `1`. -/
public theorem duplicate_channel_shifts_weights :
    let H2 : Fin 2 → Unit → ℝ := fun _ _ => 1
    let H3 : Fin 3 → Unit → ℝ := fun _ _ => 1
    frameProjector H2 0 () = 1 / 2 ∧
      frameProjector H3 0 () = 1 / 3 ∧
      (∑ k : Fin 2, frameProjector H2 k () = 1) ∧
      (∑ k : Fin 3, frameProjector H3 k () = 1) := by
  norm_num [frameProjector, totalEnvelope, Fin.sum_univ_two, Fin.sum_univ_three]
