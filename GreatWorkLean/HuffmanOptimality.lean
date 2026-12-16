module

public import GreatWorkLean.EpistemicLedger
public import GreatWorkLean.KraftBitCost
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Constructive Huffman Merge Optimality

Pure mathematical formalization (`[FORMAL]`) completing the constructive Huffman
optimality target extending `KraftBitCost` and `SourceCodingLowerBound`:
1. Full binary prefix trees (`CodeTree`), weighted external path length (`cost`),
   and codeword extraction verified `KraftCode.PrefixFree`.
2. Partial (possibly non-full) prefix tree contraction preserving leaf multisets
   without increasing cost.
3. Sibling-exchange lemma: any tree with `≥ 2` leaves can be normalized to place
   two minimum-weight leaves as siblings at maximum depth without increasing cost.
4. Greedy minimum-pair construction (`huffForest` / `huffBuild`) and lifting identity.
5. Main optimality theorem (`huffman_merge_optimal` and `partial_tree_optimal`)
   for any non-empty multiset of non-negative rational weights, plus a dyadic witness.
-/

namespace HuffOpt

/-! ### 1. Binary Prefix Code Trees and Weight-Length Cost -/

/-- Full binary tree with rational weights at leaves. -/
public inductive CodeTree where
  | leaf (w : ℚ) : CodeTree
  | node (l r : CodeTree) : CodeTree
  deriving DecidableEq, Repr

/-- Total weight across all leaves of a `CodeTree`. -/
@[expose] public def weight : CodeTree → ℚ
  | .leaf w => w
  | .node l r => weight l + weight r

/-- Weighted external path length (`∑ wᵢ * depthᵢ`). -/
@[expose] public def cost : CodeTree → ℚ
  | .leaf _ => 0
  | .node l r => cost l + cost r + weight l + weight r

/-- Multiset of leaf weights of a `CodeTree`. -/
@[expose] public def leaves : CodeTree → Multiset ℚ
  | .leaf w => {w}
  | .node l r => leaves l + leaves r

/-- Maximum leaf depth in a `CodeTree`. -/
@[expose] public def depth : CodeTree → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max (depth l) (depth r)

/-- Prefix-free binary codeword list assigned to leaves (`false` = left, `true` = right). -/
@[expose] public def codewords : CodeTree → List (List Bool)
  | .leaf _ => [[]]
  | .node l r => (codewords l).map (false :: ·) ++ (codewords r).map (true :: ·)

/-- Weighted codeword lengths `(w, length)` paired across all leaves. -/
@[expose] public def weightedLens : CodeTree → List (ℚ × ℕ)
  | .leaf w => [(w, 0)]
  | .node l r =>
    (weightedLens l).map (fun p => (p.1, p.2 + 1)) ++
      (weightedLens r).map (fun p => (p.1, p.2 + 1))

private theorem sum_map_fst_weightedLens (t : CodeTree) :
    ((weightedLens t).map Prod.fst).sum = weight t := by
  induction t with
  | leaf w => simp [weightedLens, weight]
  | node l r ihl ihr =>
    simp [weightedLens, weight, Function.comp_def, ihl, ihr]

/-- Expected length sum `∑ wᵢ * lenᵢ` agrees identically with `cost t`. -/
public theorem expected_len_eq_cost (t : CodeTree) :
    ((weightedLens t).map (fun p => p.1 * (p.2 : ℚ))).sum = cost t := by
  induction t with
  | leaf w => simp [weightedLens, cost]
  | node l r ihl ihr =>
    have hl := sum_map_fst_weightedLens l
    have hr := sum_map_fst_weightedLens r
    have hmapL :
        (weightedLens l).map (fun x => x.1 * ((x.2 : ℚ) + 1)) =
          (weightedLens l).map (fun x => x.1 * (x.2 : ℚ) + x.1) := by
      apply List.map_congr_left
      intro x _
      ring
    have hmapR :
        (weightedLens r).map (fun x => x.1 * ((x.2 : ℚ) + 1)) =
          (weightedLens r).map (fun x => x.1 * (x.2 : ℚ) + x.1) := by
      apply List.map_congr_left
      intro x _
      ring
    have hsplitL :
        ((weightedLens l).map (fun x => x.1 * (x.2 : ℚ) + x.1)).sum =
          ((weightedLens l).map (fun x => x.1 * (x.2 : ℚ))).sum +
            ((weightedLens l).map Prod.fst).sum := by
      clear hmapL hmapR hl hr ihl ihr
      induction weightedLens l with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    have hsplitR :
        ((weightedLens r).map (fun x => x.1 * (x.2 : ℚ) + x.1)).sum =
          ((weightedLens r).map (fun x => x.1 * (x.2 : ℚ))).sum +
            ((weightedLens r).map Prod.fst).sum := by
      clear hmapL hmapR hl hr ihl ihr
      induction weightedLens r with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    simp only [weightedLens, List.map_append, List.map_map, Function.comp_def,
      List.sum_append, Nat.cast_add, Nat.cast_one]
    rw [hmapL, hmapR, hsplitL, hsplitR, hl, hr, ihl, ihr, cost]
    ring

/-- Every `CodeTree` generates a strictly prefix-free codeword set. -/
public theorem codewords_prefixFree (t : CodeTree) :
    KraftCode.PrefixFree (codewords t).toFinset := by
  induction t with
  | leaf w =>
    intro c₁ hc₁ c₂ hc₂ _
    simp only [codewords, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton] at hc₁ hc₂
    rw [hc₁, hc₂]
  | node l r ihl ihr =>
    intro c₁ hc₁ c₂ hc₂ hpref
    simp only [codewords, List.mem_toFinset, List.mem_append, List.mem_map] at hc₁ hc₂
    rcases hc₁ with ⟨a₁, ha₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩ <;>
      rcases hc₂ with ⟨a₂, ha₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩
    · have ha : a₁ <+: a₂ := by
        simpa [List.cons_prefix_cons] using hpref
      have heq := ihl a₁ (List.mem_toFinset.mpr ha₁) a₂ (List.mem_toFinset.mpr ha₂) ha
      rw [heq]
    · simp [List.prefix_iff_eq_append] at hpref
    · simp [List.prefix_iff_eq_append] at hpref
    · have ha : a₁ <+: a₂ := by
        simpa [List.cons_prefix_cons] using hpref
      have heq := ihr a₁ (List.mem_toFinset.mpr ha₁) a₂ (List.mem_toFinset.mpr ha₂) ha
      rw [heq]

/-! ### 2. Partial Prefix Trees and Contraction -/

/-- General binary prefix tree allowing empty (unused) branches. -/
public inductive PartialTree where
  | empty : PartialTree
  | leaf (w : ℚ) : PartialTree
  | node (l r : PartialTree) : PartialTree
  deriving DecidableEq, Repr

/-- Total weight of a `PartialTree`. -/
@[expose] public def PartialTree.weight : PartialTree → ℚ
  | .empty => 0
  | .leaf w => w
  | .node l r => PartialTree.weight l + PartialTree.weight r

/-- Weighted external path length of a `PartialTree`. -/
@[expose] public def PartialTree.cost : PartialTree → ℚ
  | .empty => 0
  | .leaf _ => 0
  | .node l r => PartialTree.cost l + PartialTree.cost r +
      PartialTree.weight l + PartialTree.weight r

/-- Multiset of leaf weights of a `PartialTree`. -/
@[expose] public def PartialTree.leaves : PartialTree → Multiset ℚ
  | .empty => 0
  | .leaf w => {w}
  | .node l r => PartialTree.leaves l + PartialTree.leaves r

/-- Contracts empty branches and redundant unary nodes into a full `CodeTree`. -/
@[expose] public def PartialTree.contract : PartialTree → Option CodeTree
  | .empty => none
  | .leaf w => some (.leaf w)
  | .node l r =>
    match PartialTree.contract l, PartialTree.contract r with
    | none, none => none
    | some cl, none => some cl
    | none, some cr => some cr
    | some cl, some cr => some (.node cl cr)

private theorem partial_weight_nonneg (P : PartialTree)
    (hnn : ∀ w ∈ P.leaves, 0 ≤ w) : 0 ≤ P.weight := by
  induction P with
  | empty => simp [PartialTree.weight]
  | leaf w =>
    exact hnn w (by simp [PartialTree.leaves])
  | node l r ihl ihr =>
    have hl : 0 ≤ l.weight := ihl (fun w hw => hnn w (by simp [PartialTree.leaves, hw]))
    have hr : 0 ≤ r.weight := ihr (fun w hw => hnn w (by simp [PartialTree.leaves, hw]))
    simp [PartialTree.weight]
    linarith

private theorem partial_cost_nonneg (P : PartialTree)
    (hnn : ∀ w ∈ P.leaves, 0 ≤ w) : 0 ≤ P.cost := by
  induction P with
  | empty => simp [PartialTree.cost]
  | leaf _ => simp [PartialTree.cost]
  | node l r ihl ihr =>
    have hwl := partial_weight_nonneg l (fun w hw => hnn w (by simp [PartialTree.leaves, hw]))
    have hwr := partial_weight_nonneg r (fun w hw => hnn w (by simp [PartialTree.leaves, hw]))
    have hcl := ihl (fun w hw => hnn w (by simp [PartialTree.leaves, hw]))
    have hcr := ihr (fun w hw => hnn w (by simp [PartialTree.leaves, hw]))
    simp [PartialTree.cost]
    linarith

private theorem partial_contract_none_leaves {P : PartialTree}
    (hc : P.contract = none) : P.leaves = 0 := by
  induction P with
  | empty => simp [PartialTree.leaves]
  | leaf _ => simp [PartialTree.contract] at hc
  | node l r ihl ihr =>
    simp only [PartialTree.contract] at hc
    cases hcl : l.contract <;> cases hcr : r.contract <;> simp [hcl, hcr] at hc
    simp [PartialTree.leaves, ihl hcl, ihr hcr]

private theorem partial_contract_none_weight {P : PartialTree}
    (hc : P.contract = none) : P.weight = 0 := by
  induction P with
  | empty => simp [PartialTree.weight]
  | leaf _ => simp [PartialTree.contract] at hc
  | node l r ihl ihr =>
    simp only [PartialTree.contract] at hc
    cases hcl : l.contract <;> cases hcr : r.contract <;> simp [hcl, hcr] at hc
    simp [PartialTree.weight, ihl hcl, ihr hcr]

/-- Contracting a non-empty `PartialTree` preserves leaves and weight without raising cost. -/
public theorem contract_cost_le (P : PartialTree) (T : CodeTree)
    (hnn : ∀ w ∈ P.leaves, 0 ≤ w) (hc : P.contract = some T) :
    leaves T = P.leaves ∧ weight T = P.weight ∧ cost T ≤ P.cost := by
  induction P generalizing T with
  | empty => simp [PartialTree.contract] at hc
  | leaf w =>
    simp only [PartialTree.contract, Option.some.injEq] at hc
    subst hc
    simp [leaves, weight, cost, PartialTree.leaves, PartialTree.weight, PartialTree.cost]
  | node l r ihl ihr =>
    have hnnL : ∀ w ∈ l.leaves, 0 ≤ w := fun w hw => hnn w (by simp [PartialTree.leaves, hw])
    have hnnR : ∀ w ∈ r.leaves, 0 ≤ w := fun w hw => hnn w (by simp [PartialTree.leaves, hw])
    simp only [PartialTree.contract] at hc
    cases hcl : l.contract with
    | none =>
      cases hcr : r.contract with
      | none => simp [hcl, hcr] at hc
      | some cr =>
        simp only [hcl, hcr, Option.some.injEq] at hc
        subst hc
        rcases ihr cr hnnR hcr with ⟨hlv, hwt, hct⟩
        have hln := partial_contract_none_leaves hcl
        have hwn := partial_contract_none_weight hcl
        have hcn := partial_cost_nonneg l hnnL
        have hwr := partial_weight_nonneg r hnnR
        refine ⟨by simp [PartialTree.leaves, hln, hlv],
          by simp [PartialTree.weight, hwn, hwt], ?_⟩
        simp only [PartialTree.cost]
        linarith
    | some cl =>
      cases hcr : r.contract with
      | none =>
        simp only [hcl, hcr, Option.some.injEq] at hc
        subst hc
        rcases ihl cl hnnL hcl with ⟨hlv, hwt, hct⟩
        have hrn := partial_contract_none_leaves hcr
        have hwn := partial_contract_none_weight hcr
        have hcrn := partial_cost_nonneg r hnnR
        have hwl := partial_weight_nonneg l hnnL
        refine ⟨by simp [PartialTree.leaves, hrn, hlv],
          by simp [PartialTree.weight, hwn, hwt], ?_⟩
        simp only [PartialTree.cost]
        linarith
      | some cr =>
        simp only [hcl, hcr, Option.some.injEq] at hc
        subst hc
        rcases ihl cl hnnL hcl with ⟨hlvL, hwtL, hctL⟩
        rcases ihr cr hnnR hcr with ⟨hlvR, hwtR, hctR⟩
        refine ⟨by simp [leaves, PartialTree.leaves, hlvL, hlvR],
          by simp [weight, PartialTree.weight, hwtL, hwtR], ?_⟩
        simp only [cost, PartialTree.cost]
        linarith

/-! ### 3. Path Operations, Sibling Swaps, and Merge Reduction -/

/-- Reads the leaf weight at path `p`, or `none` if `p` is not a leaf path. -/
private def leafAt : CodeTree → List Bool → Option ℚ
  | .leaf w, [] => some w
  | .node l _, false :: p => leafAt l p
  | .node _ r, true :: p => leafAt r p
  | _, _ => none

/-- Replaces the leaf value at path `p` with `v` without changing tree topology. -/
private def setLeaf : CodeTree → List Bool → ℚ → CodeTree
  | .leaf _, [], v => .leaf v
  | .node l r, false :: p, v => .node (setLeaf l p v) r
  | .node l r, true :: p, v => .node l (setLeaf r p v)
  | t, _, _ => t

/-- Reads the subtree rooted at path `q`. -/
private def subtreeAt : CodeTree → List Bool → Option CodeTree
  | t, [] => some t
  | .node l _, false :: q => subtreeAt l q
  | .node _ r, true :: q => subtreeAt r q
  | _, _ => none

/-- Collapses the sibling leaf pair `(leaf a, leaf b)` at path `q` into `leaf (a + b)`. -/
private def collapsePair : CodeTree → List Bool → CodeTree
  | .node (.leaf a) (.leaf b), [] => .leaf (a + b)
  | .node l r, false :: q => .node (collapsePair l q) r
  | .node l r, true :: q => .node l (collapsePair r q)
  | t, _ => t

private theorem leafAt_len_le_depth {t : CodeTree} {p : List Bool} {w : ℚ}
    (hp : leafAt t p = some w) : p.length ≤ depth t := by
  induction t generalizing p with
  | leaf u =>
    cases p <;> simp [leafAt] at hp
    simp [depth]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [leafAt] at hp
    | cons b bs =>
      cases b
      · have h := ihl hp
        simp only [List.length_cons, depth]
        omega
      · have h := ihr hp
        simp only [List.length_cons, depth]
        omega

private theorem leafAt_mem_leaves {t : CodeTree} {p : List Bool} {w : ℚ}
    (hp : leafAt t p = some w) : w ∈ leaves t := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp only [leafAt, Option.some.injEq] at hp
      subst hp
      simp [leaves]
    | cons _ _ => simp [leafAt] at hp
  | node l r ihl ihr =>
    cases p with
    | nil => simp [leafAt] at hp
    | cons b bs =>
      cases b
      · exact Multiset.mem_add.mpr (.inl (ihl hp))
      · exact Multiset.mem_add.mpr (.inr (ihr hp))

private theorem exists_leafAt_of_mem_leaves {t : CodeTree} {w : ℚ}
    (hw : w ∈ leaves t) : ∃ p, leafAt t p = some w := by
  induction t with
  | leaf u =>
    simp only [leaves, Multiset.mem_singleton] at hw
    subst hw
    exact ⟨[], rfl⟩
  | node l r ihl ihr =>
    simp only [leaves, Multiset.mem_add] at hw
    rcases hw with hl | hr
    · rcases ihl hl with ⟨p, hp⟩
      exact ⟨false :: p, hp⟩
    · rcases ihr hr with ⟨p, hp⟩
      exact ⟨true :: p, hp⟩

private theorem weight_setLeaf {t : CodeTree} {p : List Bool} {w v : ℚ}
    (hp : leafAt t p = some w) : weight (setLeaf t p v) = weight t + (v - w) := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp only [leafAt, Option.some.injEq] at hp
      subst hp
      simp [setLeaf, weight]
    | cons _ _ => simp [leafAt] at hp
  | node l r ihl ihr =>
    cases p with
    | nil => simp [leafAt] at hp
    | cons b bs =>
      cases b
      · simp only [setLeaf, weight]
        have h := ihl hp
        linarith
      · simp only [setLeaf, weight]
        have h := ihr hp
        linarith

private theorem cost_setLeaf {t : CodeTree} {p : List Bool} {w v : ℚ}
    (hp : leafAt t p = some w) :
    cost (setLeaf t p v) = cost t + (p.length : ℚ) * (v - w) := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp only [leafAt, Option.some.injEq] at hp
      subst hp
      simp [setLeaf, cost]
    | cons _ _ => simp [leafAt] at hp
  | node l r ihl ihr =>
    cases p with
    | nil => simp [leafAt] at hp
    | cons b bs =>
      cases b
      · have hw : weight (setLeaf l bs v) = weight l + (v - w) := weight_setLeaf hp
        have hc := ihl hp
        simp only [setLeaf, cost, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
      · have hw : weight (setLeaf r bs v) = weight r + (v - w) := weight_setLeaf hp
        have hc := ihr hp
        simp only [setLeaf, cost, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith

private theorem leaves_setLeaf {t : CodeTree} {p : List Bool} {w v : ℚ}
    (hp : leafAt t p = some w) : leaves (setLeaf t p v) + {w} = leaves t + {v} := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp only [leafAt, Option.some.injEq] at hp
      subst hp
      simp [setLeaf, leaves, Multiset.add_comm]
    | cons _ _ => simp [leafAt] at hp
  | node l r ihl ihr =>
    cases p with
    | nil => simp [leafAt] at hp
    | cons b bs =>
      cases b
      · have h := ihl hp
        simp only [setLeaf, leaves]
        calc
          leaves (setLeaf l bs v) + leaves r + {w} =
              (leaves (setLeaf l bs v) + {w}) + leaves r := by ac_rfl
          _ = (leaves l + {v}) + leaves r := by rw [h]
          _ = leaves l + leaves r + {v} := by ac_rfl
      · have h := ihr hp
        simp only [setLeaf, leaves]
        calc
          leaves l + leaves (setLeaf r bs v) + {w} =
              leaves l + (leaves (setLeaf r bs v) + {w}) := by ac_rfl
          _ = leaves l + (leaves r + {v}) := by rw [h]
          _ = leaves l + leaves r + {v} := by ac_rfl

private theorem leafAt_setLeaf_self {t : CodeTree} {p : List Bool} {w v : ℚ}
    (hp : leafAt t p = some w) : leafAt (setLeaf t p v) p = some v := by
  induction t generalizing p with
  | leaf u =>
    cases p <;> simp [leafAt] at hp
    simp [setLeaf, leafAt]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [leafAt] at hp
    | cons b bs =>
      cases b
      · exact ihl hp
      · exact ihr hp

private theorem leafAt_setLeaf_ne {t : CodeTree} {p₁ p₂ : List Bool} {w₁ w₂ v : ℚ}
    (hp₁ : leafAt t p₁ = some w₁) (hp₂ : leafAt t p₂ = some w₂) (hne : p₂ ≠ p₁) :
    leafAt (setLeaf t p₁ v) p₂ = some w₂ := by
  induction t generalizing p₁ p₂ with
  | leaf u =>
    cases p₁ <;> cases p₂ <;> simp [leafAt] at hp₁ hp₂
    exact (hne rfl).elim
  | node l r ihl ihr =>
    cases p₁ with
    | nil => simp [leafAt] at hp₁
    | cons b₁ bs₁ =>
      cases p₂ with
      | nil => simp [leafAt] at hp₂
      | cons b₂ bs₂ =>
        cases b₁ <;> cases b₂
        · exact ihl hp₁ hp₂ (fun h => hne (congrArg (false :: ·) h))
        · exact hp₂
        · exact hp₂
        · exact ihr hp₁ hp₂ (fun h => hne (congrArg (true :: ·) h))

private theorem depth_setLeaf {t : CodeTree} {p : List Bool} {w v : ℚ}
    (hp : leafAt t p = some w) : depth (setLeaf t p v) = depth t := by
  induction t generalizing p with
  | leaf u =>
    cases p <;> simp [leafAt] at hp
    simp [setLeaf, depth]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [leafAt] at hp
    | cons b bs =>
      cases b
      · simp [setLeaf, depth, ihl hp]
      · simp [setLeaf, depth, ihr hp]

private theorem leafAt_exists_other {t : CodeTree} {p₁ : List Bool} {w₁ w₂ : ℚ}
    {M : Multiset ℚ} (hp₁ : leafAt t p₁ = some w₁) (hle : leaves t = w₁ ::ₘ M)
    (hw₂ : w₂ ∈ M) : ∃ p₂, p₂ ≠ p₁ ∧ leafAt t p₂ = some w₂ := by
  induction t generalizing p₁ M with
  | leaf u =>
    cases p₁ with
    | nil =>
      simp only [leafAt, Option.some.injEq] at hp₁
      subst hp₁
      simp only [leaves] at hle
      have hM : M = 0 := (Multiset.cons_inj_right u).mp (hle.symm.trans rfl)
      subst hM
      simp at hw₂
    | cons _ _ => simp [leafAt] at hp₁
  | node l r ihl ihr =>
    cases p₁ with
    | nil => simp [leafAt] at hp₁
    | cons b bs =>
      cases b
      · have hw1L : w₁ ∈ leaves l := leafAt_mem_leaves hp₁
        rcases Multiset.exists_cons_of_mem hw1L with ⟨Ml, hMl⟩
        have hM : M = Ml + leaves r := by
          have h1 : w₁ ::ₘ (Ml + leaves r) = w₁ ::ₘ M := by
            calc
              w₁ ::ₘ (Ml + leaves r) = (w₁ ::ₘ Ml) + leaves r := (Multiset.cons_add _ _ _).symm
              _ = leaves l + leaves r := by rw [← hMl]
              _ = leaves (.node l r) := rfl
              _ = w₁ ::ₘ M := hle
          exact (Multiset.cons_inj_right w₁).mp h1.symm
        rw [hM, Multiset.mem_add] at hw₂
        rcases hw₂ with hwL | hwR
        · rcases ihl hp₁ hMl hwL with ⟨p₂, hne, hp₂⟩
          exact ⟨false :: p₂, fun h => hne (List.cons.inj h).2, hp₂⟩
        · rcases exists_leafAt_of_mem_leaves hwR with ⟨p₂, hp₂⟩
          exact ⟨true :: p₂, by simp, hp₂⟩
      · have hw1R : w₁ ∈ leaves r := leafAt_mem_leaves hp₁
        rcases Multiset.exists_cons_of_mem hw1R with ⟨Mr, hMr⟩
        have hM : M = leaves l + Mr := by
          have h1 : w₁ ::ₘ (leaves l + Mr) = w₁ ::ₘ M := by
            calc
              w₁ ::ₘ (leaves l + Mr) = leaves l + (w₁ ::ₘ Mr) := by
                simp only [← Multiset.singleton_add]
                ac_rfl
              _ = leaves l + leaves r := by rw [← hMr]
              _ = leaves (.node l r) := rfl
              _ = w₁ ::ₘ M := hle
          exact (Multiset.cons_inj_right w₁).mp h1.symm
        rw [hM, Multiset.mem_add] at hw₂
        rcases hw₂ with hwL | hwR
        · rcases exists_leafAt_of_mem_leaves hwL with ⟨p₂, hp₂⟩
          exact ⟨false :: p₂, by simp, hp₂⟩
        · rcases ihr hp₁ hMr hwR with ⟨p₂, hne, hp₂⟩
          exact ⟨true :: p₂, fun h => hne (List.cons.inj h).2, hp₂⟩

private theorem leafAt_mem_rest {t : CodeTree} {p₁ p₂ : List Bool} {w₁ w₂ : ℚ}
    {M : Multiset ℚ} (hp₁ : leafAt t p₁ = some w₁) (hp₂ : leafAt t p₂ = some w₂)
    (hne : p₂ ≠ p₁) (hle : leaves t = w₁ ::ₘ M) : w₂ ∈ M := by
  induction t generalizing p₁ p₂ M with
  | leaf u =>
    cases p₁ <;> cases p₂ <;> simp [leafAt] at hp₁ hp₂
    exact (hne rfl).elim
  | node l r ihl ihr =>
    cases p₁ with
    | nil => simp [leafAt] at hp₁
    | cons b₁ bs₁ =>
      cases p₂ with
      | nil => simp [leafAt] at hp₂
      | cons b₂ bs₂ =>
        cases b₁
        · have hw1L : w₁ ∈ leaves l := leafAt_mem_leaves hp₁
          rcases Multiset.exists_cons_of_mem hw1L with ⟨Ml, hMl⟩
          have hM : M = Ml + leaves r := by
            have h1 : w₁ ::ₘ (Ml + leaves r) = w₁ ::ₘ M := by
              calc
                w₁ ::ₘ (Ml + leaves r) = (w₁ ::ₘ Ml) + leaves r := (Multiset.cons_add _ _ _).symm
                _ = leaves l + leaves r := by rw [← hMl]
                _ = leaves (.node l r) := rfl
                _ = w₁ ::ₘ M := hle
            exact (Multiset.cons_inj_right w₁).mp h1.symm
          rw [hM, Multiset.mem_add]
          cases b₂
          · exact .inl (ihl hp₁ hp₂ (fun h => hne (congrArg (false :: ·) h)) hMl)
          · exact .inr (leafAt_mem_leaves hp₂)
        · have hw1R : w₁ ∈ leaves r := leafAt_mem_leaves hp₁
          rcases Multiset.exists_cons_of_mem hw1R with ⟨Mr, hMr⟩
          have hM : M = leaves l + Mr := by
            have h1 : w₁ ::ₘ (leaves l + Mr) = w₁ ::ₘ M := by
              calc
                w₁ ::ₘ (leaves l + Mr) = leaves l + (w₁ ::ₘ Mr) := by
                  simp only [← Multiset.singleton_add]
                  ac_rfl
                _ = leaves l + leaves r := by rw [← hMr]
                _ = leaves (.node l r) := rfl
                _ = w₁ ::ₘ M := hle
            exact (Multiset.cons_inj_right w₁).mp h1.symm
          rw [hM, Multiset.mem_add]
          cases b₂
          · exact .inl (leafAt_mem_leaves hp₂)
          · exact .inr (ihr hp₁ hp₂ (fun h => hne (congrArg (true :: ·) h)) hMr)

private theorem exists_deepest_siblings (t : CodeTree) (hd : 1 ≤ depth t) :
    ∃ q x y, subtreeAt t q = some (.node (.leaf x) (.leaf y)) ∧
      q.length + 1 = depth t := by
  induction t with
  | leaf _ => simp [depth] at hd
  | node l r ihl ihr =>
    by_cases h0 : depth l = 0 ∧ depth r = 0
    · cases l with
      | node ll lr => simp [depth] at h0
      | leaf x =>
        cases r with
        | node rl rr => simp [depth] at h0
        | leaf y =>
          exact ⟨[], x, y, rfl, by simp [depth]⟩
    · by_cases hlr : depth r ≤ depth l
      · have hdl : 1 ≤ depth l := by
          cases hlz : depth l with
          | zero =>
            rw [hlz] at hlr
            have hrz : depth r = 0 := Nat.le_zero.mp hlr
            exact (h0 ⟨hlz, hrz⟩).elim
          | succ k => omega
        rcases ihl hdl with ⟨q, x, y, hsub, hlen⟩
        refine ⟨false :: q, x, y, hsub, ?_⟩
        simp only [List.length_cons, depth]
        omega
      · have hdr : 1 ≤ depth r := by omega
        rcases ihr hdr with ⟨q, x, y, hsub, hlen⟩
        refine ⟨true :: q, x, y, hsub, ?_⟩
        simp only [List.length_cons, depth]
        omega

private theorem subtreeAt_leafAt {t : CodeTree} {q : List Bool} {x y : ℚ}
    (hsub : subtreeAt t q = some (.node (.leaf x) (.leaf y))) :
    leafAt t (q ++ [false]) = some x ∧ leafAt t (q ++ [true]) = some y := by
  induction t generalizing q with
  | leaf _ =>
    cases q <;> simp [subtreeAt] at hsub
  | node l r ihl ihr =>
    cases q with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | cons b bs =>
      cases b
      · exact ihl hsub
      · exact ihr hsub

private theorem setLeaf_pair_left {t : CodeTree} {q : List Bool} {x y v : ℚ}
    (hsub : subtreeAt t q = some (.node (.leaf x) (.leaf y))) :
    subtreeAt (setLeaf t (q ++ [false]) v) q = some (.node (.leaf v) (.leaf y)) := by
  induction t generalizing q with
  | leaf _ =>
    cases q <;> simp [subtreeAt] at hsub
  | node l r ihl ihr =>
    cases q with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      rfl
    | cons b bs =>
      cases b
      · exact ihl hsub
      · exact ihr hsub

private theorem setLeaf_pair_right {t : CodeTree} {q : List Bool} {x y v : ℚ}
    (hsub : subtreeAt t q = some (.node (.leaf x) (.leaf y))) :
    subtreeAt (setLeaf t (q ++ [true]) v) q = some (.node (.leaf x) (.leaf v)) := by
  induction t generalizing q with
  | leaf _ =>
    cases q <;> simp [subtreeAt] at hsub
  | node l r ihl ihr =>
    cases q with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      rfl
    | cons b bs =>
      cases b
      · exact ihl hsub
      · exact ihr hsub

private theorem setLeaf_pair_other {t : CodeTree} {q p : List Bool} {x y v : ℚ}
    (hsub : subtreeAt t q = some (.node (.leaf x) (.leaf y)))
    (hneL : p ≠ q ++ [false]) (hneR : p ≠ q ++ [true]) :
    subtreeAt (setLeaf t p v) q = some (.node (.leaf x) (.leaf y)) := by
  induction t generalizing q p with
  | leaf _ =>
    cases q <;> simp [subtreeAt] at hsub
  | node l r ihl ihr =>
    cases q with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      cases p with
      | nil => rfl
      | cons b bs =>
        cases b
        · cases bs with
          | nil => exact (hneL rfl).elim
          | cons _ _ => rfl
        · cases bs with
          | nil => exact (hneR rfl).elim
          | cons _ _ => rfl
    | cons bq bqs =>
      cases p with
      | nil => simp [setLeaf, hsub]
      | cons bp bps =>
        cases bq <;> cases bp
        · exact ihl hsub (fun h => hneL (congrArg (false :: ·) h))
            (fun h => hneR (congrArg (false :: ·) h))
        · exact hsub
        · exact hsub
        · exact ihr hsub (fun h => hneL (congrArg (true :: ·) h))
            (fun h => hneR (congrArg (true :: ·) h))

private theorem swap_leaves_cost_le {t : CodeTree} {p₁ p₂ : List Bool} {w₁ w₂ : ℚ}
    (hp₁ : leafAt t p₁ = some w₁) (hp₂ : leafAt t p₂ = some w₂) (hne : p₂ ≠ p₁)
    (hw : w₂ ≤ w₁) (hd : p₂.length ≤ p₁.length) :
    let t' := setLeaf (setLeaf t p₁ w₂) p₂ w₁
    cost t' ≤ cost t ∧ leaves t' = leaves t ∧ depth t' = depth t := by
  intro t'
  have hp₂' : leafAt (setLeaf t p₁ w₂) p₂ = some w₂ := leafAt_setLeaf_ne hp₁ hp₂ hne
  have hc1 := cost_setLeaf hp₁ (v := w₂)
  have hc2 := cost_setLeaf hp₂' (v := w₁)
  have hdiff : ((p₁.length : ℚ) - (p₂.length : ℚ)) * (w₂ - w₁) ≤ 0 := by
    have hlen : (p₂.length : ℚ) ≤ (p₁.length : ℚ) := Nat.cast_le.mpr hd
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hcost : cost t' ≤ cost t := by
    dsimp [t']
    rw [hc2, hc1]
    linarith
  have hl1 := leaves_setLeaf hp₁ (v := w₂)
  have hl2 := leaves_setLeaf hp₂' (v := w₁)
  have hleaves : leaves t' = leaves t := add_right_cancel (hl2.trans hl1)
  have hdep : depth t' = depth t := by
    dsimp [t']
    rw [depth_setLeaf hp₂', depth_setLeaf hp₁]
  exact ⟨hcost, hleaves, hdep⟩

private theorem weight_collapsePair {t : CodeTree} {q : List Bool} {a b : ℚ}
    (hsub : subtreeAt t q = some (.node (.leaf a) (.leaf b))) :
    weight (collapsePair t q) = weight t := by
  induction t generalizing q with
  | leaf _ => cases q <;> simp [subtreeAt] at hsub
  | node l r ihl ihr =>
    cases q with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      simp [collapsePair, weight]
    | cons b bs =>
      cases b
      · simp [collapsePair, weight, ihl hsub]
      · simp [collapsePair, weight, ihr hsub]

private theorem cost_collapsePair {t : CodeTree} {q : List Bool} {a b : ℚ}
    (hsub : subtreeAt t q = some (.node (.leaf a) (.leaf b))) :
    cost t = cost (collapsePair t q) + (a + b) := by
  induction t generalizing q with
  | leaf _ => cases q <;> simp [subtreeAt] at hsub
  | node l r ihl ihr =>
    cases q with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      simp [collapsePair, cost, weight]
    | cons b bs =>
      cases b
      · have hw : weight (collapsePair l bs) = weight l := weight_collapsePair hsub
        have hc := ihl hsub
        simp only [collapsePair, cost]
        linarith
      · have hw : weight (collapsePair r bs) = weight r := weight_collapsePair hsub
        have hc := ihr hsub
        simp only [collapsePair, cost]
        linarith

private theorem leaves_collapsePair {t : CodeTree} {q : List Bool} {a b : ℚ}
    (hsub : subtreeAt t q = some (.node (.leaf a) (.leaf b))) :
    leaves (collapsePair t q) + {a, b} = leaves t + {a + b} := by
  induction t generalizing q with
  | leaf _ => cases q <;> simp [subtreeAt] at hsub
  | node l r ihl ihr =>
    cases q with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      simp only [collapsePair, leaves, Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    | cons b bs =>
      cases b
      · have hl := ihl hsub
        simp only [collapsePair, leaves]
        calc
          leaves (collapsePair l bs) + leaves r + {a, b} =
              (leaves (collapsePair l bs) + {a, b}) + leaves r := by ac_rfl
          _ = (leaves l + {a + b}) + leaves r := by rw [hl]
          _ = leaves l + leaves r + {a + b} := by ac_rfl
      · have hr := ihr hsub
        simp only [collapsePair, leaves]
        calc
          leaves l + leaves (collapsePair r bs) + {a, b} =
              leaves l + (leaves (collapsePair r bs) + {a, b}) := by ac_rfl
          _ = leaves l + (leaves r + {a + b}) := by rw [hr]
          _ = leaves l + leaves r + {a + b} := by ac_rfl

/-- Sibling-exchange normalization: moves two minimal leaves `(a, b)` into deepest sibling
    positions without increasing `cost`. -/
private theorem sibling_exchange (t : CodeTree) (a b : ℚ) (M : Multiset ℚ)
    (hle : leaves t = a ::ₘ b ::ₘ M) (hab : a ≤ b) (hmin : ∀ z ∈ M, b ≤ z) :
    ∃ t' q, leaves t' = leaves t ∧ cost t' ≤ cost t ∧
      subtreeAt t' q = some (.node (.leaf a) (.leaf b)) := by
  have hdep : 1 ≤ depth t := by
    cases t with
    | leaf w =>
      have hcard : (leaves (.leaf w)).card = (a ::ₘ b ::ₘ M).card := congrArg Multiset.card hle
      simp [leaves] at hcard
    | node l r =>
      simp only [depth]
      omega
  rcases exists_deepest_siblings t hdep with ⟨q, x, y, hsub0, hqlen⟩
  have hxy0 := subtreeAt_leafAt hsub0
  let pL := q ++ [false]
  let pR := q ++ [true]
  have hpL_len : pL.length = depth t := by simp [pL, hqlen]
  have hpR_len : pR.length = depth t := by simp [pR, hqlen]
  have hpLR_ne : pR ≠ pL := by simp [pL, pR]
  -- Step 1: ensure `a` occupies `pL`
  have step1 : ∃ t₁ y₁, leaves t₁ = leaves t ∧ cost t₁ ≤ cost t ∧ depth t₁ = depth t ∧
      subtreeAt t₁ q = some (.node (.leaf a) (.leaf y₁)) := by
    by_cases hxa : x = a
    · have hsub' : subtreeAt t q = some (.node (.leaf a) (.leaf y)) := hxa ▸ hsub0
      exact ⟨t, y, rfl, le_rfl, rfl, hsub'⟩
    · by_cases hya : y = a
      · have hsub' : subtreeAt t q = some (.node (.leaf x) (.leaf a)) := hya ▸ hsub0
        have hxy' := subtreeAt_leafAt hsub'
        have hwa : a ≤ x := by
          have hxmem : x ∈ a ::ₘ (b ::ₘ M) := by
            rw [← hle]
            exact leafAt_mem_leaves hxy0.1
          rcases Multiset.mem_cons.mp hxmem with h1 | h1
          · exact h1.symm.le
          · rcases Multiset.mem_cons.mp h1 with h2 | h2
            · exact hab.trans h2.symm.le
            · exact hab.trans (hmin x h2)
        have hsw := swap_leaves_cost_le hxy'.1 hxy'.2 hpLR_ne hwa (by rw [hpL_len, hpR_len])
        have hsub1 : subtreeAt (setLeaf (setLeaf t pL a) pR x) q =
            some (.node (.leaf a) (.leaf x)) := by
          have hsL := setLeaf_pair_left hsub' (v := a)
          exact setLeaf_pair_right hsL (v := x)
        exact ⟨setLeaf (setLeaf t pL a) pR x, x, hsw.2.1, hsw.1, hsw.2.2, hsub1⟩
      · have hxa_mem : a ∈ leaves t := by rw [hle]; simp
        rcases exists_leafAt_of_mem_leaves hxa_mem with ⟨pa, hpa⟩
        have hpa_neL : pa ≠ pL := by
          intro h
          rw [h, hxy0.1] at hpa
          exact hxa (Option.some.inj hpa)
        have hpa_neR : pa ≠ pR := by
          intro h
          rw [h, hxy0.2] at hpa
          exact hya (Option.some.inj hpa)
        have hax : a ≤ x := by
          have hxmem : x ∈ a ::ₘ (b ::ₘ M) := by
            rw [← hle]
            exact leafAt_mem_leaves hxy0.1
          rcases Multiset.mem_cons.mp hxmem with h1 | h1
          · exact h1.symm.le
          · rcases Multiset.mem_cons.mp h1 with h2 | h2
            · exact hab.trans h2.symm.le
            · exact hab.trans (hmin x h2)
        have hpalen : pa.length ≤ pL.length := by
          rw [hpL_len]
          exact leafAt_len_le_depth hpa
        have hsw := swap_leaves_cost_le hxy0.1 hpa hpa_neL hax hpalen
        have hsL := setLeaf_pair_left hsub0 (v := a)
        have hsub1 := setLeaf_pair_other hsL hpa_neL hpa_neR (v := x)
        exact ⟨setLeaf (setLeaf t pL a) pa x, y, hsw.2.1, hsw.1, hsw.2.2, hsub1⟩
  rcases step1 with ⟨t₁, y₁, hl1, hc1, hd1, hsub1⟩
  have hxy1 := subtreeAt_leafAt hsub1
  -- Step 2: ensure `b` occupies `pR`
  by_cases hyb : y₁ = b
  · exact ⟨t₁, q, hl1, hc1, hyb ▸ hsub1⟩
  · have hbmem : b ∈ b ::ₘ M := Multiset.mem_cons_self _ _
    have hle1 : leaves t₁ = a ::ₘ (b ::ₘ M) := hl1.trans hle
    rcases leafAt_exists_other hxy1.1 hle1 hbmem with ⟨pb, hpb_neL, hpb⟩
    have hpb_neR : pb ≠ pR := by
      intro h
      rw [h, hxy1.2] at hpb
      exact hyb (Option.some.inj hpb)
    have hy1_mem : y₁ ∈ b ::ₘ M := leafAt_mem_rest hxy1.1 hxy1.2 hpLR_ne hle1
    have hby : b ≤ y₁ := by
      rcases Multiset.mem_cons.mp hy1_mem with h1 | h1
      · exact h1.symm.le
      · exact hmin y₁ h1
    have hpblen : pb.length ≤ pR.length := by
      rw [hpR_len, ← hd1]
      exact leafAt_len_le_depth hpb
    have hsw2 := swap_leaves_cost_le hxy1.2 hpb hpb_neR hby hpblen
    have hsR := setLeaf_pair_right hsub1 (v := b)
    have hsub2 := setLeaf_pair_other hsR hpb_neL hpb_neR (v := y₁)
    exact ⟨setLeaf (setLeaf t₁ pR b) pb y₁, q, hsw2.2.1.trans hl1, hsw2.1.trans hc1, hsub2⟩

/-! ### 4. Greedy Huffman Merge Builder and Lifting Identity -/

/-- Extracts one minimum-key element `(minElem, rest)` from a non-empty list. -/
@[expose] public def popMinBy {α : Type} (key : α → ℚ) : α → List α → α × List α
  | cur, [] => (cur, [])
  | cur, x :: xs =>
    if key x < key cur then
      let p := popMinBy key x xs
      (p.1, cur :: p.2)
    else
      let p := popMinBy key cur xs
      (p.1, x :: p.2)

private theorem popMinBy_length {α : Type} (key : α → ℚ) (cur : α) (xs : List α) :
    (popMinBy key cur xs).2.length = xs.length := by
  induction xs generalizing cur with
  | nil => simp [popMinBy]
  | cons x xs ih =>
    simp only [popMinBy]
    split_ifs <;> simp [ih]

private theorem popMinBy_perm {α : Type} (key : α → ℚ) (cur : α) (xs : List α) :
    ((popMinBy key cur xs).1 :: (popMinBy key cur xs).2).Perm (cur :: xs) := by
  induction xs generalizing cur with
  | nil => simp [popMinBy]
  | cons x xs ih =>
    simp only [popMinBy]
    split_ifs
    · exact (List.Perm.swap cur _ _).trans (List.Perm.cons cur (ih x))
    · exact ((List.Perm.swap x _ _).trans (List.Perm.cons x (ih cur))).trans
        (List.Perm.swap cur x xs)

private theorem popMinBy_min_all {α : Type} (key : α → ℚ) (cur : α) (xs : List α) :
    key (popMinBy key cur xs).1 ≤ key cur ∧
      ∀ y ∈ (popMinBy key cur xs).2, key (popMinBy key cur xs).1 ≤ key y := by
  induction xs generalizing cur with
  | nil => simp [popMinBy]
  | cons x xs ih =>
    simp only [popMinBy]
    split_ifs with hlt
    · rcases ih x with ⟨hx, hall⟩
      refine ⟨hx.trans hlt.le, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hx.trans hlt.le
      · exact hall y hy'
    · rcases ih cur with ⟨hcur, hall⟩
      refine ⟨hcur, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hcur.trans (not_lt.mp hlt)
      · exact hall y hy'

private theorem popMinBy_map {α β : Type} (keyA : α → ℚ) (keyB : β → ℚ) (f : α → β)
    (hkey : ∀ a, keyB (f a) = keyA a) (cur : α) (xs : List α) :
    popMinBy keyB (f cur) (xs.map f) =
      (f (popMinBy keyA cur xs).1, (popMinBy keyA cur xs).2.map f) := by
  induction xs generalizing cur with
  | nil => simp [popMinBy]
  | cons x xs ih =>
    simp only [List.map_cons, popMinBy, hkey]
    split_ifs
    · simp only [ih x, List.map_cons]
    · simp only [ih cur, List.map_cons]

/-- Greedy Huffman merge forest reducer. -/
@[expose] public def huffForest : List CodeTree → CodeTree
  | [] => .leaf 0
  | [t] => t
  | t₀ :: t₁ :: ts =>
    let p₁ := popMinBy weight t₀ (t₁ :: ts)
    match _h : p₁.2 with
    | [] => p₁.1
    | u₀ :: us =>
      let p₂ := popMinBy weight u₀ us
      huffForest (.node p₁.1 p₂.1 :: p₂.2)
termination_by ts => ts.length
decreasing_by
  simp_wf
  have h1 := popMinBy_length weight t₀ (t₁ :: ts)
  have h2 := popMinBy_length weight u₀ us
  rw [_h] at h1
  simp only [List.length_cons] at h1
  omega

/-- Constructive Huffman tree builder from a list of leaf weights. -/
@[expose] public def huffBuild (ws : List ℚ) : CodeTree :=
  huffForest (ws.map CodeTree.leaf)

private theorem huffForest_step (t₀ t₁ : CodeTree) (more : List CodeTree)
    {u₀ : CodeTree} {us : List CodeTree}
    (hr : (popMinBy weight t₀ (t₁ :: more)).2 = u₀ :: us) :
    huffForest (t₀ :: t₁ :: more) =
      huffForest (.node (popMinBy weight t₀ (t₁ :: more)).1 (popMinBy weight u₀ us).1 ::
        (popMinBy weight u₀ us).2) := by
  conv_lhs => unfold huffForest; dsimp only
  split
  · rename_i h
    rw [hr] at h
    cases h
  · rename_i u₀' us' h
    rw [hr] at h
    cases h
    rfl

private theorem leaves_huffForest (ts : List CodeTree) (hne : ts ≠ []) :
    leaves (huffForest ts) = (ts.map leaves).sum := by
  suffices h : ∀ n (ts : List CodeTree), ts.length = n → ts ≠ [] →
      leaves (huffForest ts) = (ts.map leaves).sum from h ts.length ts rfl hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts hlen hts
    cases ts with
    | nil => exact (hts rfl).elim
    | cons t₀ ts₀ =>
      cases ts₀ with
      | nil => simp [huffForest]
      | cons t₁ more =>
        have hlen1 := popMinBy_length weight t₀ (t₁ :: more)
        have hperm1 := popMinBy_perm weight t₀ (t₁ :: more)
        cases hr1 : (popMinBy weight t₀ (t₁ :: more)).2 with
        | nil =>
          rw [hr1] at hlen1
          simp at hlen1
        | cons u₀ us =>
          have hperm2 := popMinBy_perm weight u₀ us
          have hlt : (.node (popMinBy weight t₀ (t₁ :: more)).1
              (popMinBy weight u₀ us).1 :: (popMinBy weight u₀ us).2).length < n := by
            rw [hr1] at hlen1
            have hlen2 := popMinBy_length weight u₀ us
            simp only [List.length_cons] at hlen1 hlen ⊢
            omega
          have hrec := ih _ hlt _ rfl (by simp)
          have hsum1 : ((t₀ :: t₁ :: more).map leaves).sum =
              ((popMinBy weight t₀ (t₁ :: more)).1 :: u₀ :: us |>.map leaves).sum := by
            rw [← hr1]
            exact (hperm1.symm.map leaves).sum_eq
          have hsum2 : ((u₀ :: us).map leaves).sum =
              ((popMinBy weight u₀ us).1 :: (popMinBy weight u₀ us).2 |>.map leaves).sum :=
            hperm2.symm.map leaves |>.sum_eq
          rw [huffForest_step t₀ t₁ more hr1, hrec, hsum1]
          simp only [List.map_cons, List.sum_cons, leaves] at hsum2 ⊢
          rw [hsum2]
          ac_rfl

/-- `huffBuild` preserves the input weight multiset exactly. -/
public theorem huffBuild_leaves (ws : List ℚ) (hne : ws ≠ []) :
    leaves (huffBuild ws) = Multiset.ofList ws := by
  unfold huffBuild
  rw [leaves_huffForest _ (by simpa using hne)]
  clear hne
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, leaves]
    rw [ih]
    simp

/-- Flattening cost identity: the cost of `huffForest ts` splits cleanly into the
    outer merge cost of `ts.map (leaf ∘ weight)` plus internal costs of `ts`. -/
private theorem huffForest_cost_split (ts : List CodeTree) :
    cost (huffForest ts) =
      cost (huffForest (ts.map (fun t => CodeTree.leaf (weight t)))) + (ts.map cost).sum := by
  suffices h : ∀ n (ts : List CodeTree), ts.length = n →
      cost (huffForest ts) =
        cost (huffForest (ts.map (fun t => CodeTree.leaf (weight t)))) + (ts.map cost).sum
    from h ts.length ts rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts hlen
    cases ts with
    | nil => simp [huffForest, cost]
    | cons t₀ ts₀ =>
      cases ts₀ with
      | nil => simp [huffForest, cost]
      | cons t₁ more =>
        let f : CodeTree → CodeTree := fun t => CodeTree.leaf (weight t)
        have hlen1 := popMinBy_length weight t₀ (t₁ :: more)
        have hperm1 := popMinBy_perm weight t₀ (t₁ :: more)
        cases hr1 : (popMinBy weight t₀ (t₁ :: more)).2 with
        | nil =>
          rw [hr1] at hlen1
          simp at hlen1
        | cons u₀ us =>
          let m₁ := (popMinBy weight t₀ (t₁ :: more)).1
          let m₂ := (popMinBy weight u₀ us).1
          let r₂ := (popMinBy weight u₀ us).2
          have hlen2 := popMinBy_length weight u₀ us
          have hperm2 := popMinBy_perm weight u₀ us
          have hlt : (CodeTree.node m₁ m₂ :: r₂).length < n := by
            dsimp [r₂]
            rw [hr1] at hlen1
            simp only [List.length_cons] at hlen1 hlen ⊢
            omega
          have hstepL : huffForest (t₀ :: t₁ :: more) = huffForest (.node m₁ m₂ :: r₂) :=
            huffForest_step t₀ t₁ more hr1
          have hihL := ih _ hlt (.node m₁ m₂ :: r₂) rfl
          have hmap1 := popMinBy_map weight weight f (fun _ => rfl) t₀ (t₁ :: more)
          have hmap2 := popMinBy_map weight weight f (fun _ => rfl) u₀ us
          have hr1_map : (popMinBy weight (f t₀) ((t₁ :: more).map f)).2 =
              f u₀ :: us.map f := by
            rw [hmap1, hr1]
            rfl
          have hstepR : huffForest ((t₀ :: t₁ :: more).map f) =
              huffForest (.node (f m₁) (f m₂) :: r₂.map f) := by
            have hr1_cons : (popMinBy weight (f t₀) (f t₁ :: more.map f)).2 =
                f u₀ :: us.map f := hr1_map
            simp only [List.map_cons]
            rw [huffForest_step (f t₀) (f t₁) (more.map f) hr1_cons]
            have hfst : (popMinBy weight (f t₀) (f t₁ :: more.map f)).1 = f m₁ := by
              simpa only [List.map_cons] using congrArg Prod.fst hmap1
            have hsnd : popMinBy weight (f u₀) (us.map f) = (f m₂, r₂.map f) := hmap2
            rw [hfst, hsnd]
          have hltR : (CodeTree.node (f m₁) (f m₂) :: r₂.map f).length < n := by
            simpa using hlt
          have hihR := ih _ hltR (.node (f m₁) (f m₂) :: r₂.map f) rfl
          have hff : (r₂.map f).map f = r₂.map f := by
            simp [f, weight, List.map_map, Function.comp_def]
          have hzeroR : ((r₂.map f).map cost).sum = 0 := by
            clear hihL hihR hstepL hstepR hltR hmap1 hmap2 hr1_map hperm1 hperm2
            induction r₂ with
            | nil => simp
            | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons, f, cost, zero_add]
              exact ihz
          have hsum_cost : ((t₀ :: t₁ :: more).map cost).sum =
              cost m₁ + cost m₂ + (r₂.map cost).sum := by
            have h1 := (hperm1.symm.map cost).sum_eq
            have h2 := (hperm2.symm.map cost).sum_eq
            rw [hr1] at h1
            simp only [m₁, m₂, r₂, List.map_cons, List.sum_cons] at h1 h2 ⊢
            linarith
          rw [hstepL, hstepR, hihL, hihR]
          simp only [List.map_cons, List.sum_cons, cost, f, weight]
          dsimp only [f] at hff hzeroR
          rw [hff, hzeroR]
          simp only [List.map_cons, List.sum_cons] at hsum_cost
          linarith

private theorem leaves_card_pos (t : CodeTree) : 1 ≤ (leaves t).card := by
  induction t with
  | leaf _ => simp [leaves]
  | node l r ihl ihr =>
    simp only [leaves, Multiset.card_add]
    omega

/-! ### 5. Main Huffman Merge Optimality Theorems -/

/-- Constructive Huffman merge optimality over all full binary prefix trees (`CodeTree`). -/
public theorem huffman_merge_optimal (ws : List ℚ) (hne : ws ≠ [])
    (hnn : ∀ w ∈ ws, 0 ≤ w) (T : CodeTree)
    (hle : leaves T = Multiset.ofList ws) :
    cost (huffBuild ws) ≤ cost T := by
  suffices h : ∀ n (ws : List ℚ), ws.length = n → ws ≠ [] →
      (∀ w ∈ ws, 0 ≤ w) → ∀ T : CodeTree, leaves T = Multiset.ofList ws →
        cost (huffBuild ws) ≤ cost T
    from h ws.length ws rfl hne hnn T hle
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ws hlen hne hnn T hle
    cases ws with
    | nil => exact (hne rfl).elim
    | cons w₀ ws₀ =>
      cases ws₀ with
      | nil =>
        have hcard : (leaves T).card = 1 := by simp [hle]
        cases T with
        | leaf w => simp [huffBuild, huffForest, cost]
        | node l r =>
          have hcl := leaves_card_pos l
          have hcr := leaves_card_pos r
          simp only [leaves, Multiset.card_add] at hcard
          omega
      | cons w₁ more =>
        let p₁ := popMinBy id w₀ (w₁ :: more)
        have hlen1 := popMinBy_length id w₀ (w₁ :: more)
        have hperm1 := popMinBy_perm id w₀ (w₁ :: more)
        have hmin1 := popMinBy_min_all id w₀ (w₁ :: more)
        cases hr1 : p₁.2 with
        | nil =>
          rw [hr1] at hlen1
          simp at hlen1
        | cons u₀ us =>
          let a := p₁.1
          let p₂ := popMinBy id u₀ us
          let b := p₂.1
          let r₂ := p₂.2
          have hlen2 := popMinBy_length id u₀ us
          have hperm2 := popMinBy_perm id u₀ us
          have hmin2 := popMinBy_min_all id u₀ us
          have hbu0 : b ∈ p₁.2 := by
            rw [hr1]
            exact hperm2.subset List.mem_cons_self
          have hab : a ≤ b := hmin1.2 b hbu0
          have hperm_ws : (a :: b :: r₂).Perm (w₀ :: w₁ :: more) := by
            have h1 : (a :: u₀ :: us).Perm (w₀ :: w₁ :: more) := by
              rw [← hr1]
              exact hperm1
            exact (List.Perm.cons a hperm2).trans h1
          have hle_ab : leaves T = a ::ₘ b ::ₘ Multiset.ofList r₂ := by
            rw [hle, ← Multiset.coe_eq_coe.mpr hperm_ws]
            simp
          rcases sibling_exchange T a b (Multiset.ofList r₂) hle_ab hab
            (fun z hz => hmin2.2 z (Multiset.mem_coe.mp hz))
            with ⟨T', q, hlT', hcT', hsub⟩
          let Tm := collapsePair T' q
          have hcm := cost_collapsePair hsub
          have hlm := leaves_collapsePair hsub
          have hlm_eq : leaves Tm = Multiset.ofList ((a + b) :: r₂) := by
            have hsum : leaves Tm + ({a, b} : Multiset ℚ) =
                Multiset.ofList ((a + b) :: r₂) + ({a, b} : Multiset ℚ) := by
              calc
                leaves Tm + ({a, b} : Multiset ℚ) = leaves T' + {a + b} := hlm
                _ = leaves T + {a + b} := by rw [hlT']
                _ = (a ::ₘ b ::ₘ Multiset.ofList r₂) + {a + b} := by rw [hle_ab]
                _ = ((a + b) ::ₘ Multiset.ofList r₂) + ({a, b} : Multiset ℚ) := by
                  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
                  ac_rfl
                _ = Multiset.ofList ((a + b) :: r₂) + ({a, b} : Multiset ℚ) := by simp
            exact add_right_cancel hsum
          have ha_nn : 0 ≤ a := hnn a (hperm_ws.subset List.mem_cons_self)
          have hb_nn : 0 ≤ b :=
            hnn b (hperm_ws.subset (List.mem_cons_of_mem _ List.mem_cons_self))
          have hr2_nn : ∀ w ∈ (a + b) :: r₂, 0 ≤ w := by
            intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hmem
            · linarith
            · exact hnn w (hperm_ws.subset
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)))
          have hlt_len : ((a + b) :: r₂).length < n := by
            dsimp [r₂, p₂]
            rw [hr1] at hlen1
            simp only [List.length_cons] at hlen1 hlen2 hlen ⊢
            omega
          have hih := ih _ hlt_len ((a + b) :: r₂) rfl (by simp) hr2_nn Tm hlm_eq
          have hmap1 := popMinBy_map id weight CodeTree.leaf (fun _ => rfl) w₀ (w₁ :: more)
          have hmap2 := popMinBy_map id weight CodeTree.leaf (fun _ => rfl) u₀ us
          have hr1_map : (popMinBy weight (.leaf w₀) ((w₁ :: more).map .leaf)).2 =
              .leaf u₀ :: us.map .leaf := by
            rw [hmap1, show p₁.2 = u₀ :: us from hr1]
            rfl
          have hstep : huffBuild (w₀ :: w₁ :: more) =
              huffForest (.node (.leaf a) (.leaf b) :: r₂.map .leaf) := by
            unfold huffBuild
            have hr1_cons : (popMinBy weight (.leaf w₀) (.leaf w₁ :: more.map .leaf)).2 =
                .leaf u₀ :: us.map .leaf := hr1_map
            simp only [List.map_cons]
            rw [huffForest_step (.leaf w₀) (.leaf w₁) (more.map .leaf) hr1_cons]
            have hfst : (popMinBy weight (.leaf w₀) (.leaf w₁ :: more.map .leaf)).1 =
                .leaf a := by
              simpa only [List.map_cons] using congrArg Prod.fst hmap1
            have hsnd : popMinBy weight (.leaf u₀) (us.map .leaf) = (.leaf b, r₂.map .leaf) :=
              hmap2
            rw [hfst, hsnd]
          have hsplit := huffForest_cost_split (.node (.leaf a) (.leaf b) :: r₂.map .leaf)
          have hf_eq : (.node (.leaf a) (.leaf b) :: r₂.map .leaf).map
              (fun t => CodeTree.leaf (weight t)) = ((a + b) :: r₂).map .leaf := by
            simp [weight, List.map_map, Function.comp_def]
          have hzero : ((r₂.map CodeTree.leaf).map cost).sum = 0 := by
            clear hih hsplit hstep
            induction r₂ with
            | nil => simp
            | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons, cost, zero_add]
              exact ihz
          rw [hstep, hsplit, hf_eq]
          unfold huffBuild at hih
          simp only [List.map_cons, List.sum_cons, cost, weight] at hzero hih ⊢
          rw [hzero]
          linarith

/-- Optimality extends to all possibly non-full binary prefix trees (`PartialTree`). -/
public theorem partial_tree_optimal (ws : List ℚ) (hne : ws ≠ [])
    (hnn : ∀ w ∈ ws, 0 ≤ w) (P : PartialTree)
    (hle : P.leaves = Multiset.ofList ws) :
    cost (huffBuild ws) ≤ P.cost := by
  have hnnP : ∀ w ∈ P.leaves, 0 ≤ w := by
    intro w hw
    rw [hle] at hw
    exact hnn w (Multiset.mem_coe.mp hw)
  cases hcon : P.contract with
  | none =>
    have h0 := partial_contract_none_leaves hcon
    rw [hle] at h0
    have hcard : (Multiset.ofList ws).card = 0 := by rw [h0]; simp
    simp only [Multiset.coe_card, List.length_eq_zero_iff] at hcard
    exact (hne hcard).elim
  | some T =>
    rcases contract_cost_le P T hnnP hcon with ⟨hlv, _, hct⟩
    have hopt := huffman_merge_optimal ws hne hnn T (hlv.trans hle)
    linarith

/-- Optimal expected cost is invariant under arbitrary permutations of the weight list. -/
public theorem huffBuild_cost_perm {ws₁ ws₂ : List ℚ} (hne : ws₁ ≠ [])
    (hnn : ∀ w ∈ ws₁, 0 ≤ w) (hp : ws₁.Perm ws₂) :
    cost (huffBuild ws₁) = cost (huffBuild ws₂) := by
  have hne2 : ws₂ ≠ [] := by
    intro h
    subst h
    simp only [List.perm_nil] at hp
    exact hne hp
  have hnn2 : ∀ w ∈ ws₂, 0 ≤ w := fun w hw => hnn w (hp.symm.subset hw)
  have h1 := huffman_merge_optimal ws₁ hne hnn (huffBuild ws₂)
    ((huffBuild_leaves ws₂ hne2).trans (Multiset.coe_eq_coe.mpr hp.symm))
  have h2 := huffman_merge_optimal ws₂ hne2 hnn2 (huffBuild ws₁)
    ((huffBuild_leaves ws₁ hne).trans (Multiset.coe_eq_coe.mpr hp))
  linarith

/-- Every `huffBuild` codeword table satisfies `KraftCode.PrefixFree`. -/
public theorem huffBuild_prefixFree (ws : List ℚ) :
    KraftCode.PrefixFree (codewords (huffBuild ws)).toFinset :=
  codewords_prefixFree (huffBuild ws)

/-- Concrete dyadic witness matching Shannon entropy: `[1/2, 1/4, 1/8, 1/8]` achieves
    exact expected codeword length `7/4` bits. -/
public theorem dyadic_witness_cost :
    cost (huffBuild [1/2, 1/4, 1/8, 1/8]) = 7 / 4 := by
  unfold huffBuild
  simp only [List.map_cons, List.map_nil]
  have hr1 : (popMinBy weight (.leaf (1 / 2))
      [.leaf (1 / 4), .leaf (1 / 8), .leaf (1 / 8)]).2 =
      [.leaf (1 / 2), .leaf (1 / 4), .leaf (1 / 8)] := by
    norm_num [popMinBy, weight]
  rw [huffForest_step _ _ _ hr1]
  have hr1' : (popMinBy weight (.leaf (1 / 2))
      [.leaf (1 / 4), .leaf (1 / 8), .leaf (1 / 8)]).1 = .leaf (1 / 8) := by
    norm_num [popMinBy, weight]
  have hp2a : popMinBy weight (.leaf (1 / 2)) [.leaf (1 / 4), .leaf (1 / 8)] =
      (.leaf (1 / 8), [.leaf (1 / 2), .leaf (1 / 4)]) := by
    norm_num [popMinBy, weight]
  rw [hr1', hp2a]
  have hr2 : (popMinBy weight (.node (.leaf (1 / 8)) (.leaf (1 / 8)))
      [.leaf (1 / 2), .leaf (1 / 4)]).2 = [.leaf (1 / 2), .leaf (1 / 4)] := by
    norm_num [popMinBy, weight]
  rw [huffForest_step _ _ _ hr2]
  have hr2' : (popMinBy weight (.node (.leaf (1 / 8)) (.leaf (1 / 8)))
      [.leaf (1 / 2), .leaf (1 / 4)]).1 = .node (.leaf (1 / 8)) (.leaf (1 / 8)) := by
    norm_num [popMinBy, weight]
  have hp2b : popMinBy weight (.leaf (1 / 2)) [.leaf (1 / 4)] =
      (.leaf (1 / 4), [.leaf (1 / 2)]) := by
    norm_num [popMinBy, weight]
  rw [hr2', hp2b]
  have hr3 : (popMinBy weight (.node (.node (.leaf (1 / 8)) (.leaf (1 / 8))) (.leaf (1 / 4)))
      [.leaf (1 / 2)]).2 = [.leaf (1 / 2)] := by
    norm_num [popMinBy, weight]
  rw [huffForest_step _ _ _ hr3]
  have hr3' : (popMinBy weight (.node (.node (.leaf (1 / 8)) (.leaf (1 / 8))) (.leaf (1 / 4)))
      [.leaf (1 / 2)]).1 = .node (.node (.leaf (1 / 8)) (.leaf (1 / 8))) (.leaf (1 / 4)) := by
    norm_num [popMinBy, weight]
  rw [hr3']
  simp only [popMinBy]
  unfold huffForest
  norm_num [cost, weight]

/-! ### 6. Epistemic Ledger Tags -/

/-- Formal theorem certificate wrapping constructive Huffman merge optimality. -/
public theorem huff_opt_formal :
    EpistemicDerivation .formal
      (∀ (ws : List ℚ), ws ≠ [] → (∀ w ∈ ws, 0 ≤ w) →
        ∀ T : CodeTree, leaves T = Multiset.ofList ws → cost (huffBuild ws) ≤ cost T) :=
  EpistemicDerivation.formalProof huffman_merge_optimal

/-- Stationary source-model assumption for physical deployment belongs to `.hypothesis`. -/
public theorem huff_stationary_hyp :
    EpistemicDerivation .hypothesis
      (cost (huffBuild [1/2, 1/4, 1/8, 1/8]) = 7 / 4) :=
  EpistemicDerivation.hypothesisClaim

end HuffOpt
