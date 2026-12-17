# Light, moments and the information a receiver can recover

This review follows [the original dimensional ladder](../WHITE_PAPER_MASS_SPEED_POWER_LADDER.md). Start with the [seventh spatial moment](Ninth-Rung-Notes.md) for the two reflected histories, or [the even and odd recurrence](Eighth-Rung-Notes.md) for the general pattern.

**Scope.** Only $mc^2$ has the units of energy. For a radiation field, $m_{\rm eq}=U/c^2$ denotes the energy equivalent in one frame. The higher powers of c set scales for derivatives of spatial moments. The value of a moment, its derivative, a correlation and a channel capacity answer different questions.

| Rung | Working notes | Lean source | Results |
|---|---|---|---:|
| 3 | [Signal and receiver](Receiver.md) | [InterfaceTest](../../GreatWorkLean/Ladder/InterfaceTest.lean) | 8 |
| 4 | [A time reference from light](Light-and-Deep-Time.md) | [DeepTime](../../GreatWorkLean/Ladder/DeepTime.lean) | 11 |
| 5 | [Reflections, repeated ages and endpoint measurements](Fifth-Rung-Notes.md) | [FifthRung](../../GreatWorkLean/Ladder/FifthRung.lean) | 16 |
| 6 | [Fourth moment and a field counterexample](Sixth-Rung-Notes.md) | [SixthRung](../../GreatWorkLean/Ladder/SixthRung.lean) | 13 |
| 7 | [Signed current and finite precision](Seventh-Rung-Notes.md) | [SeventhRung](../../GreatWorkLean/Ladder/SeventhRung.lean) | 19 |
| 8 | [Reconstruction from one additional age](Eighth-Rung-Notes.md) | [EighthRung](../../GreatWorkLean/Ladder/EighthRung.lean) | 18 |
| 9 | [A reflected pair and a mixture invisible through order 13](Ninth-Rung-Notes.md) | [NinthRung](../../GreatWorkLean/Ladder/NinthRung.lean) | 17 |

## What is checked

- [FORMAL] The 102 named Lean statements in the table cover discrete models, counterexamples, polynomial identities and conditional reductions. Each appears in the [axiom audit](../../scripts/check_axioms.lean). The induction in EighthRung takes the two-step recurrence as a premise.
- [CHOSEN] The equal-weight history examples specify what the receiver measures. The field calculations assume a localized source-free solution, sufficient decay and a fixed frame. The notes derive consequences in ordinary mathematics. Neither the PDE nor the measurement apparatus is formalized.
- [OBSERVED] The companion scripts calculate synthetic examples and exact symbolic checks. No physical receiver was tested.
- [HYPOTHESIS] A universal relationship between the powers of c and information, accessible history or thermodynamic irreversibility remains unestablished. The two even and odd derivative sequences reduce to energy and signed flow under the stated assumptions.

## Reproduce from the repository root

Use the pinned Lean toolchain and the root [build instructions](../../README.md). The last two commands walk the full environment and check the ledger counts.

~~~sh
lake build
lake env lean scripts/check_axioms.lean > AXIOMS.local.txt
diff -u AXIOMS.txt AXIOMS.local.txt
lake env lean scripts/check_all_env_axioms.lean
python3 scripts/check_repo_counts.py
~~~

Run the following with Python 3.12, assertions enabled, [SymPy 1.14.0](../../scripts/ladder/requirements.txt) installed in a virtual environment, and modern Node.js. The ninth test imports the exact Gaussian integrators from the preceding two scripts.

~~~sh
node scripts/ladder/echo-test.js
node scripts/ladder/fifth-sweep.js
python3 scripts/ladder/check_sixth.py
python3 scripts/ladder/check_seventh.py
python3 scripts/ladder/check_eighth.py
python3 scripts/ladder/check_ninth.py
~~~

The [recorded outputs](checks.txt) are from a local run. Compare exact fractions and integer results directly. Final floating-point digits may differ. The echo is simulated with an imposed delay and checks the estimator only.

## Review questions

1. Are the field decay, origin and boundary assumptions sufficient for each weighted integration?
2. Which steps require equal packet energies or an exact count? Can a different distribution match the measured moments?
3. Is the receiver measuring an age profile, a raw aggregate or a time derivative? What calibration information is available to it?
4. Does a claimed numerical result follow from the stated inputs, or from a chosen noise model?

Code follows the repository license. These notes follow the documentation license.
