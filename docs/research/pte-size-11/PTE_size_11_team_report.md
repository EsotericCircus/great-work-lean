# Prouhet–Tarry–Escott at Size 11

## Team Research Report: Open Frontier, Exact Checks, and Bounded Evidence

**Status:** Complete research note  
**Mathematical scope:** Ideal PTE solutions of size \(n=11\), hence degree \(m=n-1=10\)  
**Evidence standard:** Literature, observed exact arithmetic, and formal implications are labelled separately  
**Computational posture:** Small reproducible checks only; no attempt to reproduce or exceed the published large searches

## Executive Summary

The central finding is a boundary, not a solution: **no ideal integer PTE solution of size 11 is currently known, and its existence remains open**. Ideal integer solutions are known for sizes \(n\leq10\) and for \(n=12\), while the December 2026 paper by Michael J. Mossinghoff explicitly lists the size-11 existence question as unresolved. The strongest published integer computation examined here, by Coppersmith, Mossinghoff, Scheinerman, and VanderKam, found no **symmetric** size-11 solution with height at most **3500**. That computation is important negative evidence within its stated class, but it neither covers asymmetric solutions nor establishes nonexistence at larger heights. The correct team position is therefore “open existence problem with substantial bounded symmetric evidence,” not “the size-11 hole is empty.” [^joZn-Oz4iJ4J^][^NWwvfTTVYS4J^]

Our independent work adds reproducible arithmetic rather than a competing large search. Two published finite-field controls were checked modulo **23** and **29** for every moment from 1 through 10. A pre-registered tiny enumeration tested all **2,496,144** eleven-element subsets of \([-12,12]\setminus\{0\}\), paired with their negations; **53,252** passed the first odd moment, **252** passed moments 1 and 3, and **zero** passed moment 5. Two published real-quadratic size-11 witnesses were also verified exactly through order 10 using custom quadratic-ring arithmetic. Separately, two size-10 integer witnesses and one size-12 integer witness were verified exactly in the earlier harness check. These positive controls demonstrate that the instrumentation recognizes genuine solutions in several domains while preserving the limits of each result.

| Team question | Best available answer | Evidence type | Required caution |
|---|---|---|---|
| Is an ideal integer size-11 solution known? | **No**, as of Mossinghoff’s December 2026 paper. [^joZn-Oz4iJ4J^] | Current literature | Absence of a known example is not nonexistence. |
| Do symmetric integer solutions occur at small height? | None through height **3500** in the published search. [^NWwvfTTVYS4J^] | Published exhaustive computation | Symmetric and bounded only. |
| Is there a simple universal lower bound in the symmetric class? | **Height at least 31**, from required divisibility. [^NWwvfTTVYS4J^] | Formal implication | Not an asymmetric bound. |
| What did our tiny integer run find? | No solution among **2,496,144** distinct-entry candidates with height at most 12. | Observed exact arithmetic | Deliberately much weaker than the literature search. |
| Are there valid size-11 solutions outside the integers? | Yes; two real-quadratic witnesses verify exactly. | Observed exact arithmetic on published witnesses | These are not integer solutions. |

![Conceptual map of the size-11 evidence and its limits](figures/pte_m11_evidence_map.svg)

## 1. Problem Frame and Evidence Discipline

An ideal PTE solution of size \(n\) consists of two disjoint integer multisets \(A=\{a_1,\ldots,a_n\}\) and \(B=\{b_1,\ldots,b_n\}\) whose power sums agree through order \(n-1\). The defining equations are \(\sum_i a_i^k=\sum_i b_i^k\) for \(1\leq k\leq n-1\); at size 11 this means eleven elements on each side and ten matching moments. The polynomial formulation makes the “ideal” condition especially useful: \(\prod_i(x-a_i)-\prod_i(x-b_i)\) is a nonzero constant, conventionally denoted \(C_n(A,B)\). The height is the largest absolute value occurring in either multiset. These definitions matter because several superficially similar statements—equal lower moments, a nonzero next-moment gap, a modular solution, and a global integer solution—are not interchangeable. [^NWwvfTTVYS4J^][^7XT32KSnmPwJ^]

The symmetric subclass also changes with parity. For odd size 11, symmetry means \(B=-A\), so even moments match automatically and the remaining requirements are that the odd moments of \(A\) of orders **1, 3, 5, 7, and 9** vanish. For even sizes, both multisets are invariant under negation and the odd moments vanish automatically instead. This parity distinction explains why the size-10 and size-12 witnesses provide useful positive controls but cannot be transferred mechanically to size 11. Throughout this report, “observed” means directly computed here with exact Python integers, “literature” means reported by the cited authors, and “formal implication” means a consequence derived from cited results rather than a newly claimed theorem.

| Object | Size and domain | Conditions checked here | Interpretation |
|---|---|---|---|
| Integer symmetric candidate | \(A\subset\mathbb{Z}\), \(B=-A\) | Odd moments 1, 3, 5, 7, 9 of \(A\) | Potential global PTE solution only if \(A\) and \(B\) are disjoint. |
| Finite-field control | Multisets in \(\mathbb{F}_{23}\) or \(\mathbb{F}_{29}\) | All moment differences modulo \(p\), orders 1–10 | Valid local solution; does not lift automatically to \(\mathbb{Z}\). |
| Real-quadratic witness | Eleven elements in \(\mathbb{Q}(\alpha)\) or \(\mathbb{Q}(\beta)\), \(B=-A\) | All moment differences, orders 1–10 | Valid in its quadratic field, not an integer witness. |
| Classical integer witness | Published size-10 or size-12 sets | Exact lower-moment equality and first gap | Positive control for the verification instrument. |

## 2. Literature Boundary and Search Strength

The peer-reviewed Coppersmith–Mossinghoff–Scheinerman–VanderKam paper, published in *Mathematics of Computation* in 2024, reports a broad program of symmetric ideal PTE searches over the integers and several imaginary quadratic rings. Over the integers it significantly extended earlier searches at sizes 9 through 12 and explored sizes through 16, without finding new integral configurations beyond affine equivalents of known examples. For size 11, the paper recalls the earlier Borwein–Lisonek–Percival exclusion through height 2000 and then describes a new two-phase search using local obstructions modulo 29 and required divisors 31 and 29. The resulting size-11 computation reached height **3500**, with no symmetric ideal integer solution found. [^ZaaaUkSXAEUJ^][^NWwvfTTVYS4J^]

Mossinghoff’s December 2026 Eisenstein-integer paper supplies a useful current checkpoint because it does more than repeat a general survey: its future-research section singles out size 11 over \(\mathbb{Z}\) and states explicitly that no ideal solution is known there. The same paper illustrates how changing the ring can change the landscape, reporting many new Eisenstein solutions and an infinite family at size 12. That contrast is an important conceptual guardrail. Difficulty or bounded absence in the classical integer setting should not be generalized to every ring, just as a quadratic or finite-field solution should not be promoted to an integer one. The frontier is domain-specific, and the arithmetic structure of the ring is part of the problem rather than a technical footnote. [^joZn-Oz4iJ4J^]

| Size or setting | Positive knowledge | Negative or bounded knowledge | Evidence status |
|---|---|---|---|
| Integer \(n\leq10\) | Ideal solutions are known; infinite families exist except at size 9. | Size 9 has only two known solutions up to affine equivalence. | Literature. [^joZn-Oz4iJ4J^] |
| Integer \(n=11\) | **No ideal solution is known.** | No symmetric solution with height at most 3500. | Literature, with open question explicit in 2026. [^NWwvfTTVYS4J^][^joZn-Oz4iJ4J^] |
| Integer \(n=12\) | Ideal solutions and an infinite family are known. | Earlier bounded searches exclude only their covered ranges. | Literature. [^NWwvfTTVYS4J^] |
| Real-quadratic \(n=11\) | Two symmetric configurations with nine integers and two quadratic-field elements are reported. | They do not answer the integer existence question. | Literature; independently checked in Section 5. [^NWwvfTTVYS4J^] |
| Eisenstein integers | New size-9 solutions and infinite size-12 families are reported in 2026. | No implication for classical integer size 11. | Literature. [^joZn-Oz4iJ4J^] |

## 3. Required Divisibility and the Height-31 Implication

For any ideal size-11 solution, the paper’s Table 1 lists the known required divisor product
\[
2^8\cdot3^4\cdot5^3\cdot7^2\cdot11\cdot13\cdot17\cdot19\mid C_{11},
\]
with an additional **31** dividing the constant \(C'_{11}\) associated with symmetric ideal solutions. These are required divisors, not a claim that the displayed product equals the constant or that no further factors exist. The distinction between the general constant \(C_{11}\) and the symmetric constant \(C'_{11}\) is essential: the factor 31 is available only after imposing symmetry, whereas factors such as 17 and 19 belong to the general ideal setting. Proposition 2.1 and the subsequent symmetric-local analysis provide the cited foundation for these statements. [^NWwvfTTVYS4J^]

For an odd symmetric pair \((A,-A)\), evaluation at zero gives the exact identity
\[
C_{11}(A,-A)=\prod_{a\in A}(-a)-\prod_{a\in A}(a)=-2\prod_{a\in A}a.
\]
Because an ideal solution requires disjoint multisets, zero cannot occur in only one side of \((A,-A)\); an overlap would collapse the constant and contradict ideality. Since 31 divides the symmetric constant and is odd, it must divide the product of the elements of \(A\), and therefore at least one nonzero element is divisible by 31. **Every symmetric ideal integer solution of size 11 consequently has height at least 31.** This covers repeated entries and is stronger than the tiny height-12 enumeration, but it does not apply to asymmetric solutions and is properly labelled a formal implication of the cited divisibility theorem, not a new result.

| Input | Symmetry required? | Consequence used here | Scope label |
|---|---|---|---|
| \(17\cdot19\mid C_{11}\) | No | General required divisors for every ideal integer size-11 solution. | Literature. [^NWwvfTTVYS4J^] |
| \(31\mid C'_{11}\) | Yes | Additional divisor for symmetric ideal integer solutions. | Literature. [^NWwvfTTVYS4J^] |
| \(C_{11}(A,-A)=-2\prod_{a\in A}a\) | Yes | Converts constant divisibility into divisibility of an element. | Exact polynomial evaluation. |
| Height \(\geq31\) | Yes | Excludes all symmetric solutions below height 31, including multisets. | Formal implication; no asymmetric claim. |

## 4. Independent Checks in the Bounded Integer Model

The bounded checker fixed its scope before execution: enumerate every eleven-element subset \(A\) of the 24 nonzero integers from \(-12\) through \(12\), construct \(B=-A\), and test the five odd moments using exact integer arithmetic. The candidate count is therefore \(\binom{24}{11}=2,496,144\), which was asserted at runtime. Powers were precomputed for each allowed integer, and candidates were rejected at the first failing moment. A final disjointness test distinguished actual PTE pairs from moment-matching configurations in which \(A\) and \(-A\) overlap. No candidate survived through moment 5, so the overlapping-case count was also zero and no final disjoint candidate survived. The implementation and raw result are available as [the bounded checker](verify_pte_m11_bounded.py) and [its JSON receipt](pte_m11_bounded_results.json).

The observed sequence was **2,496,144 → 53,252 → 252 → 0** after all candidates, moment 1, moments 1 and 3, and moments 1, 3, and 5, respectively. Moments 7 and 9 necessarily retained zero survivors. This is a useful instrument check because it exercises exact big-integer powers, combination coverage, early rejection, and the final PTE disjointness condition, while remaining small enough to audit line by line. It is not mathematically additive to the published height-3500 search and is even subsumed by the height-31 implication for symmetric multisets. Its legitimate value is reproducibility and calibration: a null result with an explicit finite scope, known-answer controls, and no inflated interpretation.

| Filter stage | Survivors | Meaning of the count |
|---|---:|---|
| All combinations | **2,496,144** | Every eleven-element subset of the specified 24 nonzero integers. |
| Moment 1 vanishes | **53,252** | First exact arithmetic filter. |
| Moments 1 and 3 vanish | **252** | Cumulative survivors through the second filter. |
| Moments 1, 3, and 5 vanish | **0** | No candidate reaches the seventh- or ninth-moment tests. |
| Disjoint global PTE solutions | **0** | Null result only for distinct entries and height at most 12. |

![Observed survivor counts in the tiny symmetric size-11 enumeration](figures/pte_m11_survivor_funnel.svg)

## 5. Positive Controls: Local, Quadratic, and Classical Integer Witnesses

The modulo-23 control is generated by powers of 2, because 2 has order 11 modulo 23. Its elements are \(\{2^i\bmod23\mid0\leq i\leq10\}\), which sorted gives \(\{1,2,3,4,6,8,9,12,13,16,18\}\); the other side is its negation modulo 23. The modulo-29 control is the sporadic multiset \(\{1,1,1,15,19,21,21,22,23,25,25\}\), again paired with its negation. Both pairs are disjoint in their respective fields, all ten moment differences reduce to zero, and the symmetric constant \(-2\prod A\) is nonzero modulo the prime: **21 modulo 23** and **10 modulo 29**. These are direct observations from [the bounded checker’s receipt](pte_m11_bounded_results.json), using the configurations reported in the literature. [^NWwvfTTVYS4J^]

These local examples perform two jobs. Practically, they are known-answer tests that would expose a broken moment implementation before a null integer enumeration could be trusted. Structurally, they show why the primes 23 and 29 cannot simply be added as universal required divisors of the size-11 constant: a local ideal solution with nonzero constant exists, obstructing that inference. The modulo-29 example also contains repeated entries, making it a useful reminder that local classification must handle multisets rather than only sets. Neither configuration is claimed to lift to an integer solution; its value lies precisely in the modular arithmetic and in the constraints it supplies to a more sophisticated search.

| Local control | \(A\) used | \(B\) | Orders passing | \(C\bmod p\) | Evidence |
|---|---|---|---|---:|---|
| \(p=23\) | Powers of 2, generated exactly: \(1,2,4,8,16,9,18,13,3,6,12\) | \(-A\bmod23\) | **1–10** | **21** | Observed exact modular arithmetic. |
| \(p=29\) | \(1,1,1,15,19,21,21,22,23,25,25\) | \(-A\bmod29\) | **1–10** | **10** | Observed exact modular arithmetic; repeated entries retained. |

The two real-quadratic configurations provide a different positive control. The paper reports
\[
\begin{aligned}
A_1={}&\{-95,-68-\alpha,-52,-48,-13,-9,30,34,61,65,95+\alpha\},\\
A_2={}&\{-589,-546+\beta,-363,-185,-170,41,87-\beta,234,355,548,588\},
\end{aligned}
\]
with \(B_i=-A_i\), where \(\alpha^2+163\alpha-8=0\) and \(\beta^2-633\beta+30=0\). We represented each element as a coordinate pair \((r,s)\) for \(r+s\theta\), using \(\theta^2=u\theta+v\), and multiplied by the exact rule \((r+s\theta)(x+y\theta)=(rx+vsy)+(ry+sx+usy)\theta\). This avoided floating-point approximations and avoided choosing a numerical root branch. All moment differences \(A_i-B_i\) for orders **1 through 10** were exactly \((0,0)\), and each \(A_i\) was disjoint from \(-A_i\). See [the quadratic checker](verify_pte_m11_quadratic.py) and [its raw result](pte_m11_quadratic_results.json). [^NWwvfTTVYS4J^]

This verification is not evidence that an integer size-11 solution exists; it is evidence that the size-11 polynomial system has meaningful solutions in nearby algebraic domains and that our arithmetic can recognize them. Because every coefficient calculation remains integral in the \((r,s)\) representation, either conjugate root choice gives the same zero-moment conclusion. The witnesses also suggest a healthy research direction: understand how the nine integer coordinates interact with the two quadratic coordinates, rather than discarding the examples as irrelevant to the classical problem. Algebraic near misses can reveal parameterizations or obstructions invisible to a purely enumerative null search, but transferring structure back to \(\mathbb{Z}\) would require additional integrality arguments.

Finally, the earlier harness run independently verified three classical integer witnesses with exact Python integers. The two size-10 examples agreed through order 9 and separated at order 10; the size-12 example agreed through order 11 and separated at order 12. The first size-10 gap was **56,872,727,036,080,091,136,000**, the second was **26,287,688,834,105,979,151,872,000**, and the size-12 gap was **809,283,534,716,112,648,192,000**. These are observed arithmetic results from [the classical witness checker](verify_pte_latest.py), and the published configurations are recorded in Coppersmith et al. Their role is control coverage at neighboring even sizes, not evidence about the unresolved odd size 11. [^NWwvfTTVYS4J^]

| Classical witness | \(A\) | \(B\) | Exact observed result |
|---|---|---|---|
| Size 10, Letac/Smyth | \(\pm\{99,100,188,301,313\}\) | \(\pm\{71,131,180,307,308\}\) | Agreement 1–9; order-10 gap **56,872,727,036,080,091,136,000**. |
| Size 10, second classic | \(\pm\{103,189,366,452,515\}\) | \(\pm\{18,245,331,471,508\}\) | Agreement 1–9; order-10 gap **26,287,688,834,105,979,151,872,000**. |
| Size 12, Kuosa–Meyrignac–Shuwen | \(\pm\{22,61,86,127,140,151\}\) | \(\pm\{35,47,94,121,146,148\}\) | Agreement 1–11; order-12 gap **809,283,534,716,112,648,192,000**. |

## 6. Insights and Recommended Research Directions

The strongest insight is methodological: **scope is part of the theorem**. A bounded symmetric null search, a finite-field positive control, a quadratic-field witness, and a general integer existence question can coexist without contradiction as long as their domains remain explicit. The tiny run is useful because it tests an instrument, while the published height-3500 computation supplies the meaningful negative evidence and the height-31 implication supplies an elegant necessary condition. Treating those different contributions according to their actual strength prevents both compute theatre and accidental overclaiming. For team reporting, every future result should carry the same labels: domain, symmetry, height or norm, multiplicity policy, exact arithmetic method, and whether the statement was observed, cited, or formally derived.

A second insight is that local structure is not merely a computational filter; it is part of the conceptual geography. The powers-of-2 construction modulo 23, the sporadic repeated-entry configuration modulo 29, and the real-quadratic examples show several ways the size-11 moment system can be satisfied outside the classical integer setting. Those solutions explain why certain divisibility shortcuts fail and where more subtle lift obstructions must live. The quadratic examples are especially intriguing because they contain mostly integers, yet “mostly integral” is still infinitely far from a proof of an integer solution. Their structure deserves algebraic analysis before anyone proposes simply enlarging the brute-force box.

| Priority | Direction | Why it is promising | Guardrail |
|---:|---|---|---|
| 1 | **Asymmetric size-11 formulations** | The open question is general, while the strongest searches cited here impose symmetry. | Do not reuse symmetric-only divisors such as 31 without justification. |
| 2 | **Local-obstruction classification and lifting** | Modular controls expose exactly which required-divisor arguments fail and constrain possible global reductions. | A local solution is not an integer lift. |
| 3 | **Analyze the two quadratic witnesses** | Exact mostly-integer configurations may reveal parameterizations or hidden integrality obstructions. | Algebraic proximity is not integer existence. |
| 4 | **Reproduce the published symmetric algorithm before scaling** | The \(F_{11}\) identity, local pruning, and Gröbner completion are the serious computational route in the cited work. | No large run until independent known-answer tests cover every pruning stage. |
| 5 | **Maintain a witness and null-result ledger** | A shared catalogue prevents repeated searches and accidental promotion of bounded nulls into universal claims. | Record scope metadata and code receipts with every entry. |

For an immediate research step, the most defensible path is a small asymmetric literature-and-formulation pass: collect the general divisibility requirements, identify which local obstructions survive without \(B=-A\), and determine whether existing polynomial or elliptic-curve methods can represent asymmetric size-11 candidates. In parallel, a mathematical analysis of the quadratic witnesses could ask whether their integer coordinates satisfy a smaller derived system that exposes an integrality obstruction. A serious attempt to extend the symmetric height-3500 computation should come only after reproducing its necessary-condition filters on known size-9 and size-12 controls. Simply increasing the present height-12 enumeration would add cost while contributing no meaningful competitive evidence.

## 7. Reproducibility and Team Handoff

The report is self-contained mathematically, but its evidentiary value depends on keeping the scripts and receipts beside it. The bounded script contains the fixed candidate universe, exact candidate-count assertion, moment filters, and disjointness test. The quadratic script contains its own exact quadratic-ring multiplication rather than depending on numerical algebraic-number approximations. The classical checker independently computes lower moments and the first nonzero gap for the three neighboring integer witnesses. Figure generation reads the bounded JSON result rather than retyping its counts, reducing the risk of a transcription mismatch between data and visualization. None of these scripts launches a scheduled or background search, and no external process is required to inspect the outputs.

The commands below reproduce the arithmetic and figures from the workspace root. A fresh run overwrites the generated JSON receipts and figures but does not modify any source paper or external repository. Team members should preserve the raw output from any future run and record the code version before drawing conclusions. If a candidate ever survives all relevant moments, the next step is not celebration but independent verification of disjointness, primitivity where required, domain, height, and polynomial constant, followed by a second implementation. The same discipline applies to a null result: inspect the search space and controls before treating it as evidence.

```bash
python docs/research/pte-size-11/verify_pte_m11_bounded.py
python docs/research/pte-size-11/verify_pte_m11_quadratic.py
python docs/research/pte-size-11/verify_pte_latest.py
python docs/research/pte-size-11/make_pte_report_figures.py
```

| Artifact | Role |
|---|---|
| [Bounded symmetric checker](verify_pte_m11_bounded.py) | Exact local controls and the height-12 distinct-entry enumeration. |
| [Bounded raw results](pte_m11_bounded_results.json) | Candidate totals, survivor counts, modular controls, and explicit exclusions. |
| [Real-quadratic checker](verify_pte_m11_quadratic.py) | Independent exact verification of both published quadratic-field witnesses. |
| [Real-quadratic raw results](pte_m11_quadratic_results.json) | Coordinate representations and all ten zero moment differences for each witness. |
| [Classical integer checker](verify_pte_latest.py) | Two size-10 and one size-12 positive integer controls. |
| [Evidence map](figures/pte_m11_evidence_map.svg) | Visual distinction between open, cited, formal, and observed claims. |
| [Survivor chart](figures/pte_m11_survivor_funnel.svg) | Exact observed counts in the tiny symmetric enumeration. |

**Bottom line for the team:** size 11 remains a real open problem. Our contribution here is a clean evidence pack—exact positive controls, a bounded null run, an independently checked pair of quadratic witnesses, and a formal symmetric lower bound—without confusing any of those things with a solution or a universal nonexistence proof.
