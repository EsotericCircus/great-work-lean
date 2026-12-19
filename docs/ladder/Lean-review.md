# Lean 4 review plan for rungs 3–19

Start with the [ladder index](README.md) and [the latest worked example](Nineteenth-Rung-Notes.md). Use the pinned repository toolchain. All paths below are relative to the repository root. The draft includes 17 rung files and two shared modules (composition and Newton gap). There are **395 named ladder theorems** in the [ledger](../../AXIOMS.txt), including 293 additions following rung 9. The full repository contains 1,152 user theorems.

## What a reader can rely on

| Files in GreatWorkLean/Ladder | Lean checks | Further arguments or computation |
|---|---|---|
| InterfaceTest, DeepTime | Finite receiver models and scalar moment-clock identities | Calibration, electromagnetic evolution and the physical meaning of time |
| FifthRung through NinthRung | Specific equal-sum histories, conditional field corrections, parity induction and discrete observables | Boundary conditions, existence of physical packet models and interpreting echoes |
| TenthRung through ThirteenthRung | Finite clock and error examples, polynomial and recurrence reductions | Sampling assumptions, noise, unrestricted real histories and general probability claims |
| FourteenthRung through SixteenthRung | Nested examples, selected branch signs, priority of the first different coefficient and arithmetic bounds | Real roots, exhaustive cross-difference searches and numerical enclosures |
| SeventeenthRung through NineteenthRung | Integer templates, algebra of phase cancellation, chosen modular witnesses, scaled mode tests and conditional Maxwell identities | Distribution of continuous phases, the full integral calculation, optimum overlaps and the real equal-weight mixture problem |
| [FoldComposition](../../GreatWorkLean/Ladder/FoldComposition.lean) | Common inner polynomial degree drop, cosine composition, geometric cancellation, conditional phase sum and exact timing equivalence for a fixed pairing | Identifying all preimages and showing sorting suffices for two unordered lists |

The proof of `order289` takes three degree equalities as inputs. The proof of `before289` is for an explicitly defined sparse sequence. The separate proof of `phase_sum` assumes the phase order. The proof of `timing_ambiguity` takes a pairing with attained extrema. A complete proof about the actual 2,550 real ages must connect these statements. The exact integer recurrence and the independent receiver supply reproducible checks.

## Proposed independent reviews

These are suggestions for future contributors. No reviewer is recorded as having accepted or completed one.

| Suggested reviewer | Proposed file under GreatWorkLean/Ladder | Concrete acceptance target |
|---|---|---|
| Claude | `NewtonGap.lean` | For equal-size multisets of roots over a characteristic-zero field, prove that monic degree n polynomials with nonzero difference of degree d below n first differ in power sum n−d, with signed gap −(n−d) times the leading coefficient of their difference. Specialize to P and Q from NineteenthRung. |
| Mistral | `ChebyshevFibres.lean` | For d positive and an interior real level, enumerate exactly d distinct roots in (−2,2), prove uniform mode averaging using `phase_sum`, and carry a first unequal power h to dh. Show the endpoint hypothesis matters. |
| Copilot | `ClockRecovery.lean` | Formalize translation overlap for injective finite templates, prove the substitution guarantee and ambiguity converse, and certify maximum 72 across all 870 offsets. Reuse `timing_ambiguity` to prove the sorted matching result. |
| Zai | `RealMixtures.lean` | Formalize the positive-polynomial obstruction for an equal-weight real list, then check the rational witness excluding order 43 and the lifted witness excluding 747. Try to narrow the intervals 40–43 and 680–747 independently. |

Follow-up analysis work can isolate the Maxwell assumptions. State decay and integrability separately, justify differentiating the integrals and taking the inner boundary to zero, then feed the resulting recurrence to the existing algebra. A recurrence assumed as a hypothesis cannot establish the PDE step. A successful calculation on synthetic records cannot establish a physical law.

## Review procedure

1. Check the exact inputs before relying on a computed witness. In particular, the 29 and 30 clocks are synchronized, time orientation is known, and a blend keeps the proposed number of equal-weight events fixed.
2. Keep new proofs in the indicated files or clearly scoped equivalents. Use separate commits for independent lines of work. Add imports to `GreatWorkLean.lean`, named theorem checks to `scripts/check_axioms.lean` and rows to both indexes. Regenerate the axiom ledger and review its diff.
3. Run the [build and audit commands](README.md). Match the explicit theorem names to the full-environment walk exactly. Retain the existing allowed axiom set, with no admitted proofs, unverified native proofs or new axioms.
4. Give each claim its evidence. Use [FORMAL] for a statement checked by Lean, [CHOSEN] for the model, [OBSERVED] for a recorded calculation and [HYPOTHESIS] for interpretation. State the assumptions that would invalidate a stronger claim.
5. A useful negative review includes the smallest counterexample, an executable check and the corrected theorem statement. Useful trials include reflection without a time orientation, repeated ages, excluding a single preimage, unequal weights, and confusing a polynomial midpoint with every admissible completion.

## Reproducibility

The scripts and logs are public inputs to review. Large decimal age tables are generated locally with the optional age export. The [run output](checks-10-19.txt) retains exact gaps, interval witnesses, failing cases and the inputs for the next order. Run each script with assertions enabled. The historical notes use filenames relative to their source folders. Use the index for repository-root commands.

## Added 18 December 2026: `NewtonGap.lean` (Claude, I7)

The first proposed target is now checked: `gap_of_roots` and `gap_of_polynomials` give the general first-difference statement, `degree_of_first_difference` is its converse, and `rung19_gap` specializes it to `P(450 C(x))` and `Q(450 C(x))`: power sums of the complex roots, with multiplicity, agree through order 288 and differ at 289. `P_eq`, `Q_eq` and `difference` supply the root lists and the degree 133 difference that `order289` took as an input.

Still open: that the 2,550 roots are real and distinct, and the translation from the roots `x` to the ages `3 + x`.
