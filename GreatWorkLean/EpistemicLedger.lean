/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

/-!
# Epistemic Tier Ledger and Non-Collapse Soundness

Defines a five-tier epistemic classification (`EpistemicTier`) and an indexed
derivation relation (`Derivation`) enforcing that only formally justified premises
can inhabit the `.formal` tier. Proves kernel soundness for `.formal` derivations
and proves that no total coercion exists from `.hypothesis` or `.metaphor` into
`.formal`.
-/

/-- Five-tier epistemic classification for claims in a structured verification ledger. -/
public inductive EpistemicTier where
  | observed
  | formal
  | hypothesis
  | chosen
  | metaphor
  deriving DecidableEq, Repr

/-- Indexed derivation system separating verified formal proofs from empirical,
normative, and interpretive tiers. -/
public inductive Derivation : EpistemicTier → Prop → Prop where
  | formalProof {P : Prop} : P → Derivation .formal P
  | formalMP {P Q : Prop} :
      Derivation .formal (P → Q) → Derivation .formal P → Derivation .formal Q
  | observedFact {P : Prop} : P → Derivation .observed P
  | hypothesisClaim {P : Prop} : Derivation .hypothesis P
  | chosenRule {P : Prop} : Derivation .chosen P
  | metaphorFrame {P : Prop} : Derivation .metaphor P
  | liftHypothesis {H P : Prop} :
      Derivation .hypothesis H → (H → Derivation .formal P) → Derivation .hypothesis P
  | liftObserved {O P : Prop} :
      Derivation .observed O → (O → Derivation .formal P) → Derivation .observed P

/-- Every `.formal` derivation yields an actual Lean kernel proof of its proposition. -/
public theorem formal_soundness {P : Prop} (d : Derivation .formal P) : P := by
  generalize h : EpistemicTier.formal = t at d
  induction d with
  | formalProof hp => exact hp
  | formalMP _ _ ih₁ ih₂ => exact ih₁ h (ih₂ h)
  | observedFact _ => cases h
  | hypothesisClaim => cases h
  | chosenRule => cases h
  | metaphorFrame => cases h
  | liftHypothesis _ _ _ => cases h
  | liftObserved _ _ _ => cases h

/-- Consistency of the formal tier: `False` is not derivable in `.formal`. -/
public theorem not_derivation_formal_false : ¬ Derivation .formal False :=
  fun d => formal_soundness d

/-- Non-collapse theorem: no total coercion from `.metaphor` to `.formal` exists. -/
public theorem no_metaphor_to_formal_coercion :
    ¬ (∀ P : Prop, Derivation .metaphor P → Derivation .formal P) := by
  intro coerce
  exact not_derivation_formal_false (coerce False Derivation.metaphorFrame)

/-- Non-collapse theorem: no total coercion from `.hypothesis` to `.formal` exists. -/
public theorem no_hypothesis_to_formal_coercion :
    ¬ (∀ P : Prop, Derivation .hypothesis P → Derivation .formal P) := by
  intro coerce
  exact not_derivation_formal_false (coerce False Derivation.hypothesisClaim)
