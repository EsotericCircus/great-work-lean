/-
Copyright (c) 2026 Bull, Team Planet Earth. All rights reserved.
Released under PolyForm Noncommercial 1.0.0 as described in the file LICENSE.
Authors: Bull, Team Planet Earth
-/
module

/-!
# Epistemic Tier Ledger and Non-Collapse Soundness

Defines a five-tier epistemic classification (`EpistemicTier`) and an indexed
derivation relation (`EpistemicDerivation`) enforcing that only formally justified premises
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

/-- Indexed derivation system with five tiers. `.formal` and `.observed` can only be built
from a Lean proof of `P`; `.observed` does not record or check that anything was measured.
`.hypothesis`, `.chosen` and `.metaphor` can be asserted for any `P` without proof: the tier
says how a claim is held, not that it is true. -/
public inductive EpistemicDerivation : EpistemicTier → Prop → Prop where
  | formalProof {P : Prop} : P → EpistemicDerivation .formal P
  | formalMP {P Q : Prop} :
      EpistemicDerivation .formal (P → Q) → EpistemicDerivation .formal P → EpistemicDerivation .formal Q
  /-- Needs a proof of `P` in Lean's logic, not a measurement: `2 + 2 = 4` is accepted. -/
  | observedFact {P : Prop} : P → EpistemicDerivation .observed P
  | hypothesisClaim {P : Prop} : EpistemicDerivation .hypothesis P
  | chosenRule {P : Prop} : EpistemicDerivation .chosen P
  | metaphorFrame {P : Prop} : EpistemicDerivation .metaphor P
  | liftHypothesis {H P : Prop} :
      EpistemicDerivation .hypothesis H → (H → EpistemicDerivation .formal P) → EpistemicDerivation .hypothesis P
  | liftObserved {O P : Prop} :
      EpistemicDerivation .observed O → (O → EpistemicDerivation .formal P) → EpistemicDerivation .observed P

/-- Every `.formal` derivation yields an actual Lean kernel proof of its proposition. -/
public theorem formal_soundness {P : Prop} (d : EpistemicDerivation .formal P) : P := by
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
public theorem not_derivation_formal_false : ¬ EpistemicDerivation .formal False :=
  fun d => formal_soundness d

/-- Non-collapse theorem: no total coercion from `.metaphor` to `.formal` exists. -/
public theorem no_metaphor_to_formal_coercion :
    ¬ (∀ P : Prop, EpistemicDerivation .metaphor P → EpistemicDerivation .formal P) := by
  intro coerce
  exact not_derivation_formal_false (coerce False EpistemicDerivation.metaphorFrame)

/-- Non-collapse theorem: no total coercion from `.hypothesis` to `.formal` exists. -/
public theorem no_hypothesis_to_formal_coercion :
    ¬ (∀ P : Prop, EpistemicDerivation .hypothesis P → EpistemicDerivation .formal P) := by
  intro coerce
  exact not_derivation_formal_false (coerce False EpistemicDerivation.hypothesisClaim)
