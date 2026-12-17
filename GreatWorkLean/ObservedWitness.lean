/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

/-!
# Measurement Witness for the `.observed` Tier

Addresses the vacuity of the Prop-indexed `.observed` tier (issue #31): a
measurement is not a `Prop` with a Lean proof, so a tier demanding `P →
EpistemicDerivation .observed P` cannot express "I ran the executable and it
printed X". This module carries the run as DATA — claim, output hash, seat
provenance, timestamp — with a total, computable, 4-valued integrity verdict
that is checkable separately from any proof of truth.

Design constraints: core Lean 4 only (no Mathlib import), every check total
and computable, zero silent failure (mirrors `ProvenanceGateAndBellBounds`),
and a degenerate boundary witness indexed per the repository discipline.
All five theorems depend on `propext` alone.
-/

/-- A measurement witness: the run as data, not a proof.
`claim` names what was measured; `outputHash` is the sha256 of the captured
output; `seat` is provenance (who/where ran it); `runAt` is a timestamp. -/
public structure Observation where
  claim : String
  outputHash : String
  seat : String
  runAt : String
  deriving DecidableEq, Repr

namespace Observation

/-- Well-formed provenance: no empty hash, seat, or timestamp. -/
@[expose] public def WellFormed (o : Observation) : Prop :=
  o.outputHash ≠ "" ∧ o.seat ≠ "" ∧ o.runAt ≠ ""

public instance instDecidableWellFormed (o : Observation) :
    Decidable (WellFormed o) := by
  by_cases h1 : o.outputHash = ""
  · exact isFalse fun hn => absurd h1 (And.left hn)
  · by_cases h2 : o.seat = ""
    · exact isFalse fun hn => absurd h2 (And.left (And.right hn))
    · by_cases h3 : o.runAt = ""
      · exact isFalse fun hn => absurd h3 (And.right (And.right hn))
      · exact isTrue (And.intro h1 (And.intro h2 h3))

/-- 4-valued integrity verdict. Zero silent failure:
every input lands in exactly one bucket. -/
public inductive Verdict where
  | verified
  | stale
  | unprovenanced
  | inadmissible
  deriving DecidableEq, Repr

/-- Structural integrity check: TOTAL and computable. `recomputed` is the
sha256 of the artifact re-derived at audit time; `none` means "nobody ran
the recomputation," which can never be promoted to `.verified`. -/
public def verify (o : Observation) (recomputed : Option String) : Verdict :=
  if o.outputHash = "" then .inadmissible
  else if o.seat = "" ∨ o.runAt = "" then .unprovenanced
  else match recomputed with
    | none => .inadmissible
    | some h => if h = o.outputHash then .verified else .stale

/-- Soundness of the gate: `.verified` forces an exact hash match on a
well-formed record — the non-vacuity statement the Prop-indexed
`EpistemicLedger.observedFact` could never make. -/
public theorem verified_iff_hash_match (o : Observation) (h : String) :
    verify o (some h) = .verified ↔
      (h = o.outputHash ∧ o.outputHash ≠ "" ∧ o.seat ≠ "" ∧ o.runAt ≠ "") := by
  by_cases e1 : o.outputHash = ""
  · simp [verify, e1]
  · by_cases e2 : o.seat = "" ∨ o.runAt = ""
    · obtain hs | ht := e2
      · simp [verify, e1, hs]
      · simp [verify, e1, ht]
    · simp only [not_or] at e2
      obtain ⟨hs, ht⟩ := e2
      by_cases e3 : h = o.outputHash
      · simp [verify, e1, e3, hs, ht]
      · simp [verify, e1, e3, hs, ht]

/-- No promotion from a stale record: a mismatched hash can never verify. -/
public theorem stale_ne_verified (o : Observation) (h : String)
    (hm : h ≠ o.outputHash) : verify o (some h) ≠ .verified := by
  unfold verify
  by_cases e1 : o.outputHash = ""
  · simp [e1]
  · by_cases e2 : o.seat = "" ∨ o.runAt = ""
    · simp [e1, e2]
    · simp [e1, e2, hm]

/-- Unrecomputed runs stay unverified: `none` is never `.verified`. -/
public theorem none_ne_verified (o : Observation) :
    verify o none ≠ .verified := by
  unfold verify
  by_cases e1 : o.outputHash = ""
  · simp [e1]
  · by_cases e2 : o.seat = "" ∨ o.runAt = ""
    · simp [e1, e2]
    · simp [e1, e2]

/-- Boundary witness: the empty-hash observation is inadmissible for EVERY
recomputation, including an exact match — an empty fingerprint binds nothing. -/
public theorem empty_hash_inadmissible (claim seat runAt : String)
    (recomputed : Option String) :
    verify ⟨claim, "", seat, runAt⟩ recomputed = .inadmissible := by
  unfold verify
  simp

/-- Two observations agreeing on all four fields are the same witness:
the record is canonical, not ad-hoc testimony. -/
public theorem witness_injective (o₁ o₂ : Observation)
    (h : o₁.claim = o₂.claim) (h1 : o₁.outputHash = o₂.outputHash)
    (h2 : o₁.seat = o₂.seat) (h3 : o₁.runAt = o₂.runAt) : o₁ = o₂ := by
  cases o₁; cases o₂
  simp_all

end Observation
