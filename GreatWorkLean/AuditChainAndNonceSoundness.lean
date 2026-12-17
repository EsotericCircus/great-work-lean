/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Polymorphic Audit Hash-Chain and Monotonic Nonce-Ledger Soundness (`[FORMAL]`)

Generalizes cryptographic audit-log tamper detection and one-time capability nonce
uniqueness over arbitrary payload/digest types `{α H : Type}` (assuming only an abstract
collision-free step hash `Injective2 stepHash`):

1. **Full arbitrary-index tamper detection (`chainFold_tamper_at`):** If two equal-length
   payload lists differ at any index `k`, their terminal chain digests must differ.
2. **Length-tagged truncation defense (`taggedChain_tamper`):** Pairing `chainFold` with
   log length `(xs.length, chainFold stepHash init xs)` guarantees that any modification—value
   tamper, insertion, or dropped record—alters the final audit digest.
3. **One-time nonce ledger uniqueness (`accept_unique_trace_idx`):** Using `Finset α`,
   accepting a fresh non-revoked nonce strictly increments `used.card`, and no nonce can ever
   be accepted at two distinct steps in any trace.
-/

namespace AuditLedger

/-- Folded hash chain over payload list `xs` starting from anchor `acc`. -/
@[expose] public def chainFold {α H : Type*} (stepHash : H → α → H) : H → List α → H
  | acc, [] => acc
  | acc, x :: xs => chainFold stepHash (stepHash acc x) xs

/-- Collision-resistance predicate for a 2-argument step hash `stepHash(prev, payload)`. -/
@[expose] public def Injective2 {α H : Type*} (f : H → α → H) : Prop :=
  ∀ h₁ x₁ h₂ x₂, f h₁ x₁ = f h₂ x₂ → h₁ = h₂ ∧ x₁ = x₂

/-- Length-anchored chain summary `(xs.length, chainFold stepHash init xs)`. -/
@[expose] public def taggedChain {α H : Type*} (stepHash : H → α → H) (init : H)
    (xs : List α) : ℕ × H :=
  (xs.length, chainFold stepHash init xs)

/-- Totalized list lookup returning `Option α` cleanly without `GetElem?` casts. -/
@[expose] public def nthOpt {α : Type*} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthOpt xs k

/-- Concatenating two log segments composes `chainFold` sequentially. -/
public theorem chainFold_append {α H : Type*} (stepHash : H → α → H) (acc : H)
    (xs ys : List α) :
    chainFold stepHash acc (xs ++ ys) = chainFold stepHash (chainFold stepHash acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (stepHash acc x)

/-- Equal suffix digests force equal incoming anchors when `stepHash` is injective. -/
public theorem chainFold_inj_init {α H : Type*} {stepHash : H → α → H}
    (hinj : Injective2 stepHash) (xs : List α) :
    ∀ a₁ a₂, chainFold stepHash a₁ xs = chainFold stepHash a₂ xs → a₁ = a₂ := by
  induction xs with
  | nil =>
      intro a₁ a₂ h
      exact h
  | cons x xs ih =>
      intro a₁ a₂ h
      have hstep : stepHash a₁ x = stepHash a₂ x := ih (stepHash a₁ x) (stepHash a₂ x) h
      exact (hinj a₁ x a₂ x hstep).1

private theorem chainFold_agree_of_len_eq {α H : Type*} {stepHash : H → α → H}
    (hinj : Injective2 stepHash) :
    ∀ (u v : List α) (h₁ h₂ : H),
      u.length = v.length →
      chainFold stepHash h₁ u = chainFold stepHash h₂ v →
      h₁ = h₂ ∧ u = v := by
  intro u
  induction u with
  | nil =>
      intro v h₁ h₂ hlen hfold
      cases v with
      | nil => exact ⟨hfold, rfl⟩
      | cons _ _ => simp at hlen
  | cons u0 us ih =>
      intro v h₁ h₂ hlen hfold
      cases v with
      | nil => simp at hlen
      | cons v0 vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hpair := ih vs (stepHash h₁ u0) (stepHash h₂ v0) hlen hfold
          have h0 := hinj h₁ u0 h₂ v0 hpair.1
          exact ⟨h0.1, congrArg₂ List.cons h0.2 hpair.2⟩

/-- Arbitrary-index tamper detection: equal-length lists differing at any index `k`
yield distinct terminal digests. -/
public theorem chainFold_tamper_at {α H : Type*} {stepHash : H → α → H}
    (hinj : Injective2 stepHash) (xs ys : List α) (a : H) (k : ℕ)
    (hlen : xs.length = ys.length) (hdiff : nthOpt xs k ≠ nthOpt ys k) :
    chainFold stepHash a xs ≠ chainFold stepHash a ys := by
  intro heq
  have hagree := (chainFold_agree_of_len_eq hinj xs ys a a hlen heq).2
  subst hagree
  exact hdiff rfl

private theorem list_eq_of_nthOpt_eq {α : Type*} :
    ∀ (xs ys : List α), xs.length = ys.length →
      (∀ k, nthOpt xs k = nthOpt ys k) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hnth => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h0 := hnth 0
      simp only [nthOpt, Option.some.injEq] at h0
      have htail : xs = ys :=
        list_eq_of_nthOpt_eq xs ys hlen (fun k => by simpa [nthOpt] using hnth (k + 1))
      exact congrArg₂ List.cons h0 htail

/-- Length-anchored chain equality forces list equality (`taggedChain` is injective). -/
public theorem taggedChain_len_eq {α H : Type*} {stepHash : H → α → H}
    (hinj : Injective2 stepHash) (init : H) (xs ys : List α)
    (heq : taggedChain stepHash init xs = taggedChain stepHash init ys) :
    xs = ys := by
  have hlen : xs.length = ys.length := congrArg Prod.fst heq
  have hfold : chainFold stepHash init xs = chainFold stepHash init ys := congrArg Prod.snd heq
  exact (chainFold_agree_of_len_eq hinj xs ys init init hlen hfold).2

/-- Any difference between two logs (`xs ≠ ys`) alters `taggedChain`. -/
public theorem taggedChain_tamper {α H : Type*} {stepHash : H → α → H}
    (hinj : Injective2 stepHash) (init : H) {xs ys : List α} (hne : xs ≠ ys) :
    taggedChain stepHash init xs ≠ taggedChain stepHash init ys :=
  fun heq => hne (taggedChain_len_eq hinj init xs ys heq)

/-! ### Finite Monotonic Nonce Ledger -/

/-- Finite replay/revocation ledger over arbitrary nonce identifier type `α`. -/
public structure NonceLedger (α : Type*) where
  used : Finset α
  revoked : Finset α

/-- Accept a fresh, unrevoked nonce `n`, inserting it into `used`. -/
@[expose] public def accept {α : Type*} [DecidableEq α]
    (l : NonceLedger α) (n : α) : Option (NonceLedger α) :=
  if n ∈ l.revoked ∨ n ∈ l.used then none
  else some { l with used := insert n l.used }

/-- Revoke nonce `n` permanently. -/
@[expose] public def revoke {α : Type*} [DecidableEq α]
    (l : NonceLedger α) (n : α) : NonceLedger α :=
  { l with revoked := insert n l.revoked }

private theorem accept_eq_some {α : Type*} [DecidableEq α]
    {l l' : NonceLedger α} {n : α} (h : accept l n = some l') :
    n ∉ l.revoked ∧ n ∉ l.used ∧ l' = { l with used := insert n l.used } := by
  unfold accept at h
  by_cases hbad : n ∈ l.revoked ∨ n ∈ l.used
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at h
    rw [not_or] at hbad
    exact ⟨hbad.1, hbad.2, h.symm⟩

/-- Accepting a nonce strictly increments `used.card` by `1`. -/
public theorem accept_strict_mono_card {α : Type*} [DecidableEq α]
    {l l' : NonceLedger α} {n : α} (h : accept l n = some l') :
    l'.used.card = l.used.card + 1 := by
  rcases accept_eq_some h with ⟨_, hnot, rfl⟩
  exact Finset.card_insert_of_notMem hnot

/-- Trace step relation: each step either accepts a nonce or revokes one (`used` is monotone). -/
public inductive Step {α : Type*} [DecidableEq α] :
    NonceLedger α → Option α → NonceLedger α → Prop where
  | acceptStep {l l' : NonceLedger α} (n : α) : accept l n = some l' → Step l (some n) l'
  | revokeStep {l : NonceLedger α} (n : α) : Step l none (revoke l n)

private theorem step_preserves_used {α : Type*} [DecidableEq α]
    {l l' : NonceLedger α} {op : Option α} (h : Step l op l') :
    l.used ⊆ l'.used := by
  cases h with
  | acceptStep n ha =>
      rcases accept_eq_some ha with ⟨_, _, rfl⟩
      exact Finset.subset_insert n l.used
  | revokeStep _ =>
      exact Finset.Subset.rfl

private theorem step_preserves_revoked {α : Type*} [DecidableEq α]
    {l l' : NonceLedger α} {op : Option α} (h : Step l op l') :
    l.revoked ⊆ l'.revoked := by
  cases h with
  | acceptStep _ ha =>
      rcases accept_eq_some ha with ⟨_, _, rfl⟩
      exact Finset.Subset.rfl
  | revokeStep n =>
      exact Finset.subset_insert n l.revoked

/-- Multi-step ledger execution trace with explicit state chain. -/
public inductive Trace {α : Type*} [DecidableEq α] :
    NonceLedger α → List (Option α) → NonceLedger α → Prop where
  | nil (l : NonceLedger α) : Trace l [] l
  | cons {l₁ l₂ l₃ : NonceLedger α} {op : Option α} {ops : List (Option α)} :
      Step l₁ op l₂ → Trace l₂ ops l₃ → Trace l₁ (op :: ops) l₃

private theorem acceptStep_mem_used {α : Type*} [DecidableEq α]
    {l l' : NonceLedger α} {n : α} (h : accept l n = some l') : n ∈ l'.used := by
  rcases accept_eq_some h with ⟨_, _, rfl⟩
  exact Finset.mem_insert_self n l.used

private theorem trace_never_reaccepts_used {α : Type*} [DecidableEq α]
    {la lb : NonceLedger α} {os : List (Option α)} (htr : Trace la os lb)
    {n : α} (hmem : n ∈ la.used) : ∀ idx, nthOpt os idx ≠ some (some n) := by
  intro idx hget
  induction htr generalizing idx with
  | nil _ => simp [nthOpt] at hget
  | cons hs' _ ih' =>
      cases idx with
      | zero =>
          simp only [nthOpt, Option.some.injEq] at hget
          subst hget
          cases hs' with
          | acceptStep _ ha' =>
              unfold accept at ha'
              simp [hmem] at ha'
      | succ idx' =>
          exact ih' (step_preserves_used hs' hmem) idx' (by simpa [nthOpt] using hget)

/-- Global replay uniqueness across arbitrary traces: no nonce `n` can ever be accepted
at two distinct indices `i ≠ j` in a valid `Trace`. -/
public theorem accept_unique_trace_idx {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : NonceLedger α} {ops : List (Option α)},
      Trace l₁ ops l₂ →
      ∀ i j (n : α), nthOpt ops i = some (some n) →
        nthOpt ops j = some (some n) → i = j := by
  intro l₁ l₂ ops ht
  induction ht with
  | nil _ =>
      intro i _ _ hi _
      simp [nthOpt] at hi
  | cons hs htail ih =>
      intro i j n hi hj
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
              exfalso
              simp only [nthOpt, Option.some.injEq] at hi
              subst hi
              cases hs with
              | acceptStep _ ha =>
                  exact trace_never_reaccepts_used htail (acceptStep_mem_used ha) j'
                    (by simpa [nthOpt] using hj)
      | succ i' =>
          cases j with
          | zero =>
              exfalso
              simp only [nthOpt, Option.some.injEq] at hj
              subst hj
              cases hs with
              | acceptStep _ ha =>
                  exact trace_never_reaccepts_used htail (acceptStep_mem_used ha) i'
                    (by simpa [nthOpt] using hi)
          | succ j' =>
              congr 1
              exact ih i' j' n (by simpa [nthOpt] using hi) (by simpa [nthOpt] using hj)

/-- Once `n` is revoked (`n ∈ l₁.revoked`), no step in any subsequent `Trace` accepts `n`. -/
public theorem revoke_blocks_trace {α : Type*} [DecidableEq α]
    {l₁ l₂ : NonceLedger α} {ops : List (Option α)} (ht : Trace l₁ ops l₂)
    {n : α} (hrev : n ∈ l₁.revoked) :
    ∀ idx, nthOpt ops idx ≠ some (some n) := by
  induction ht with
  | nil _ =>
      intro idx
      simp [nthOpt]
  | cons hs htail ih =>
      intro idx
      cases idx with
      | zero =>
          simp only [nthOpt, ne_eq, Option.some.injEq]
          intro heq
          subst heq
          cases hs with
          | acceptStep _ ha =>
              unfold accept at ha
              simp [hrev] at ha
      | succ idx' =>
          simpa [nthOpt] using ih (step_preserves_revoked hs hrev) idx'

/-! ### Epistemic Ledger Gate -/

/-- Formal certificate wrapping `taggedChain_tamper`. -/
public theorem audit_ledger_formal_gate {α H : Type*} {stepHash : H → α → H}
    (hinj : Injective2 stepHash) (init : H) {xs ys : List α} (hne : xs ≠ ys) :
    EpistemicDerivation .formal
      (taggedChain stepHash init xs ≠ taggedChain stepHash init ys) :=
  EpistemicDerivation.formalProof (taggedChain_tamper hinj init hne)

end AuditLedger
