/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

/-!
# Dual-Gate Soundness and Disjoint-Pair Pigeonhole Quenching

Formalizes two provenance-propagation defenses on finite graphs:
1. Under the Dual-Gate rule (`|seenOrigins| >= 2` and `|believingNeighbors| >= 2`),
   a single forged origin node cannot trigger any honest adoption regardless of how
   many origin labels it fabricates.
2. Under the Disjoint-Pair rule on a 2-label universe `{a, b}`, any two non-empty
   disjoint subsets of `{a, b}` have union `{a, b}`, which intersects every non-empty
   subset of `{a, b}` (pigeonhole self-quenching at depth 1).
-/

/-- Believing neighbors of `v` under adjacency `adj` and origin assignment `st`. -/
public def believingNeighbors {V L : Type*} (adj : V → Finset V) (st : V → Finset L)
    (v : V) : Finset V :=
  (adj v).filter (fun u => (st u).Nonempty)

/-- Union of origin labels carried by neighbors of `v`. -/
public def seenOrigins {V L : Type*} [DecidableEq L] (adj : V → Finset V)
    (st : V → Finset L) (v : V) : Finset L :=
  (adj v).biUnion st

/-- One synchronous step of the Dual-Gate propagation rule. -/
public def dualGateStep {V L : Type*} [DecidableEq L] (adj : V → Finset V)
    (st : V → Finset L) (v : V) : Finset L :=
  if (st v).Nonempty then
    st v
  else if 2 ≤ (seenOrigins adj st v).card ∧ 2 ≤ (believingNeighbors adj st v).card then
    seenOrigins adj st v
  else
    ∅

/-- If at most one vertex initially carries a non-empty origin set, then every vertex
has at most one believing neighbor. -/
public theorem believingNeighbors_card_le_one_of_single_source {V L : Type*}
    (adj : V → Finset V) (st : V → Finset L) (s : V)
    (hsingle : ∀ u : V, (st u).Nonempty → u = s) (v : V) :
    (believingNeighbors adj st v).card ≤ 1 := by
  classical
  have hsub : believingNeighbors adj st v ⊆ {s} := by
    intro u hu
    rw [believingNeighbors, Finset.mem_filter] at hu
    rw [Finset.mem_singleton]
    exact hsingle u hu.2
  calc
    (believingNeighbors adj st v).card ≤ ({s} : Finset V).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton s

/-- Dual-Gate Soundness: a single forged-origin source is a strict fixed point of
`dualGateStep` (zero cascade to honest vertices). -/
public theorem dualGateStep_eq_self_of_single_source {V L : Type*} [DecidableEq L]
    (adj : V → Finset V) (st : V → Finset L) (s : V)
    (hsingle : ∀ u : V, (st u).Nonempty → u = s) :
    dualGateStep adj st = st := by
  funext v
  unfold dualGateStep
  by_cases hv : (st v).Nonempty
  · simp [hv]
  · have hle : (believingNeighbors adj st v).card ≤ 1 :=
      believingNeighbors_card_le_one_of_single_source adj st s hsingle v
    have hnot : ¬ (2 ≤ (believingNeighbors adj st v).card) := by omega
    have hemp : st v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    simp [hnot, hemp]

/-- Pigeonhole lemma for the Disjoint-Pair Gate: two non-empty disjoint subsets of a
2-element universe `{a, b}` must cover `{a, b}` completely. -/
public theorem union_eq_pair_of_disjoint_nonempty {L : Type*} [DecidableEq L]
    {a b : L} {s t : Finset L}
    (hs : s.Nonempty) (ht : t.Nonempty) (hdisj : Disjoint s t)
    (hs_sub : s ⊆ {a, b}) (ht_sub : t ⊆ {a, b}) :
    s ∪ t = {a, b} := by
  have hsub : s ∪ t ⊆ {a, b} := Finset.union_subset hs_sub ht_sub
  have hcard_s : 1 ≤ s.card := Finset.one_le_card.mpr hs
  have hcard_t : 1 ≤ t.card := Finset.one_le_card.mpr ht
  have hcard_u : 2 ≤ (s ∪ t).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  have hcard_p : ({a, b} : Finset L).card ≤ 2 := Finset.card_le_two
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Depth-1 Self-Quenching: once an adopter carries `{a, b}`, it is not disjoint from
any non-empty subset of `{a, b}`, preventing any 2-hop disjoint-pair adoption. -/
public theorem not_disjoint_pair_of_nonempty_subset {L : Type*} [DecidableEq L]
    {a b : L} {r : Finset L}
    (hr : r.Nonempty) (hr_sub : r ⊆ {a, b}) :
    ¬ Disjoint ({a, b} : Finset L) r := by
  intro hdisj
  rcases hr with ⟨x, hx⟩
  exact Finset.disjoint_left.mp hdisj (hr_sub hx) hx
