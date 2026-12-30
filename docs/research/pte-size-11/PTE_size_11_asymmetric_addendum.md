# Asymmetric Size-11 Addendum

## Residue Classes, Forced Cyclotomic Factors, and Small-Span Controls

**Status:** Research addendum; no integer size-11 solution found  
**Scope:** General ideal PTE pairs, without symmetry and with repeated entries admitted  
**Evidence labels:** Literature, formal implication, unverified external report, and observed local execution are kept separate  
**Companion artifacts:** [Standalone checker](verify_pte_m11_asymmetric.py) and [exact JSON receipt](pte_m11_asymmetric_results.json)

## 1. Boundary and Main Results

No ideal integer PTE solution of size 11 is known. This addendum does not change that existence boundary and does not prove universal nonexistence. It adds four scoped results:

1. **[FORMAL IMPLICATION]** Every ideal integer size-11 solution has **span at least 82**, whether symmetric or asymmetric and whether entries repeat or not.
2. **[FORMAL IMPLICATION]** Consequently every such solution has **height at least 41**. This strengthens the elementary modulo-19 height bound and the earlier symmetric-only height-31 implication, while remaining vastly weaker than the published symmetric search through height 3500.
3. **[OBSERVED]** A standalone exact suffix walk reproduced all 16 known-path controls and five brute-force comparison cells, recovered the known size-8 span-50 witness, and found no size-11 solution through **span 107**. Its five size-11 node counts match the external implementation's published record exactly.
4. **[UNVERIFIED EXTERNAL REPORT]** Anton Lebed's online research report claims exhaustive asymmetric coverage through **span 249**, including repeated entries, using a second, differently pruned implementation as a cross-check. The source and derivations were inspected here, but the full run was not reproduced and the report has not been treated as peer-reviewed literature.

The new height and span statements are elementary consequences of cited divisibility results and a norm argument, not newly claimed theorems. The companion `GreatWorkLean/PteSize11.lean` module records the final conditional degree, span, and height steps in Lean. It derives the constant split-polynomial difference from equal lower power sums using Newton's identities and Vieta's formula, proves the generic residue-multiset step when that constant difference is divisible by `p`, then proves the roots-of-unity sum identity and cyclotomic divisibility from an explicit residue-multiset equality. The prime-power norm argument and full forced-factor assembly remain outside the formalization.

## 2. General Polynomial Formulation

Let \(A\) and \(B\) be disjoint integer multisets of size 11 with equal power sums of orders 1 through 10. Define

\[
P_{A,B}(x)=\sum_{a\in A}x^a-\sum_{b\in B}x^b,
\]

after translating both sides so that all exponents are nonnegative. A common translation preserves the power-sum equalities and the span; height is evaluated in whatever coordinates are being considered, with \(s(A,B)\leq2h(A,B)\) in every coordinate system. The polynomial has the following properties:

\[
(x-1)^{11}\mid P_{A,B},\qquad \|P_{A,B}\|_1=22.
\]

Conversely, a nonzero integer polynomial with those two properties describes an ideal size-11 pair: vanishing at 1 makes the positive and negative coefficient masses equal, and the \(\ell_1\) norm makes each mass 11. The **span** is

\[
s(A,B)=\max(A\cup B)-\min(A\cup B)=\deg P_{A,B},
\]

where the last equality uses the translation that puts the least exponent at zero. The **height** is \(h(A,B)=\max_{a\in A\cup B}|a|\), so \(s(A,B)\leq 2h(A,B)\).

The two monic split polynomials

\[
f(x)=\prod_{a\in A}(x-a),\qquad g(x)=\prod_{b\in B}(x-b)
\]

differ only in their constant terms. Their difference is the nonzero PTE constant \(C_{11}=f-g\). For each fixed \(j\), evaluation of \(f-g\) at \(b_j\) and \(a_j\) gives

\[
C_{11}=\prod_{i=1}^{11}(b_j-a_i)
      =-\prod_{i=1}^{11}(a_j-b_i).
\]

No condition \(B=-A\) is imposed anywhere in this formulation. In particular, symmetric-only devices such as the additional factor 31 are not used.

## 3. Residue-Multiset and Cyclotomic Obstructions

### 3.1 Prime divisors of the constant — [LITERATURE]

Coppersmith, Mossinghoff, Scheinerman, and VanderKam give the general required divisibility

\[
2^8\,3^4\,5^3\,7^2\cdot11\cdot13\cdot17\cdot19
 =5{,}866{,}372{,}512{,}000\mid C_{11}.
\]

The additional factor 31 belongs to the symmetric setting and is deliberately excluded here. [^cmsv]

For any prime \(p\mid C_{11}\), the split polynomials \(f\) and \(g\) are congruent in \(\mathbb F_p[x]\). Since both are monic of degree 11 and completely split, their root multisets agree modulo \(p\):

\[
A\equiv B\pmod p.
\]

Therefore \(P_{A,B}(\zeta)=0\) at every \(p\)-th root of unity \(\zeta\), so \(\Phi_p\mid P_{A,B}\). This gives a direct translation from constant divisibility to polynomial factors, without assuming symmetry.

### 3.2 Forced prime-power factors — [FORMAL IMPLICATION]

A separate norm argument forces further cyclotomic factors using only \((x-1)^{11}\mid P\) and \(\|P\|_1=22\). Let \(q=p^u\) and let \(\zeta_q\) be a primitive \(q\)-th root of unity. If \(\Phi_q\nmid P\), then \(P(\zeta_q)\neq0\), so its algebraic norm is a nonzero rational integer. Because \((x-1)^{11}\mid P\),

\[
p^{11}=N(\zeta_q-1)^{11}\mid N(P(\zeta_q)).
\]

Every conjugate of \(P(\zeta_q)\) has absolute value at most \(\|P\|_1=22\), hence

\[
|N(P(\zeta_q))|\leq22^{\varphi(q)}.
\]

Thus the strict inequality

\[
p^{11}>22^{\varphi(q)}
\]

forces \(\Phi_q\mid P\). Evaluation on the complete finite candidate set gives

\[
q\in\{2,3,4,5,7\}.
\]

No prime above 11 can pass the inequality, and for a fixed prime at most 11 the condition \(\varphi(q)>11\) already makes it impossible, so the candidate check is finite and complete. The standalone checker recomputes these prime powers exactly.

### 3.3 General span and height bounds — [FORMAL IMPLICATION]

Combining the prime divisors from Section 3.1 with the prime powers from Section 3.2 shows that every ideal size-11 difference polynomial is divisible by

\[
\mathcal F_{11}(x)=(x-1)^{11}
 \Phi_2\Phi_3\Phi_4\Phi_5\Phi_7\Phi_{11}\Phi_{13}\Phi_{17}\Phi_{19}.
\]

Its degree is

\[
\deg\mathcal F_{11}
 =11+1+2+2+4+6+10+12+16+18=82.
\]

Since \(P_{A,B}\) is nonzero, \(\deg P_{A,B}\geq82\), and therefore

\[
\boxed{s(A,B)\geq82},\qquad
\boxed{h(A,B)\geq\left\lceil\frac{82}{2}\right\rceil=41}.
\]

These bounds cover asymmetric solutions and repeated entries. They are not statements that a solution of span 82 or height 41 exists. The published symmetric height-3500 computation remains much stronger inside the symmetric class; the general height-41 bound addresses a different scope and must not be compared numerically with a span bound.

For an earlier elementary comparison, \(19\mid C_{11}\) alone implies height at least 10: the interval \([-9,9]\) contains exactly one representative of each residue modulo 19, so height at most 9 would force \(A=B\), contradicting disjointness. The cyclotomic argument above subsumes that weaker observation.

## 4. External Span-249 Report — [UNVERIFIED EXTERNAL REPORT]

Anton Lebed's `FLATTEN` report and its published `l1walk.py` source claim that no ideal size-11 solution, symmetric or not and with repeats admitted, spans 249 or less when the required-prime conditions are used. The reported compiled run visited **30,286,775,561 children** in **1405.8 seconds** on four processes. A second implementation, `jointwalk.py`, shares the suffix-walk framework but adds a jointly optimized exact certificate for the polynomial and residue-class tests; it reports the same null result with **383,386 children**. [^flatten] [^l1walk] [^jointwalk]

The static audit found a coherent completeness argument:

- every solution is shifted into the searched width and normalized to positive leading coefficient;
- the remaining prefix has a fixed exact \(\ell_1\) budget;
- Chebyshev pairings provide necessary inequalities on every suffix;
- forced cyclotomic factors make residue-class sums vanish;
- the final \(11\) prefix coefficients are uniquely recovered by a unitriangular binomial system;
- the Python reference walk uses exact integers, while the compiled engine has explicit 128-bit range guards;
- in the joint implementation, a floating-point solver proposes a certificate but an exact integer inequality makes every rejection, so solver error can retain a branch but cannot wrongly kill one.

This is unusually useful external evidence with code and known-answer controls. It is nevertheless not a local reproduction of the full span-249 computation. **This addendum therefore does not claim span 249 as an independently verified team result.** Span is also maximum minus minimum, not height, so the number 249 cannot be compared directly with the symmetric height-3500 search.

## 5. Observed Local Controls — [OBSERVED]

The standalone checker adapts the public-domain exact Python reference walk, removes the compiled engine, and records its full output in JSON. It uses moduli

\[
(3,4,5,7,11,13,17,19),
\]

where modulus 4 subsumes modulus 2. Every pruning decision uses exact Python integers. The checks below were actually run locally; no background or scheduled search was launched.

| Control | Observed result |
|---|---:|
| Published known paths surviving every prune | **16 / 16** |
| Small cells matching independent power-sum-signature brute force | **5 / 5** |
| Size-8 positive control at width 56 | **1 form, span 50** |
| Forced polynomial degree recomputed from explicit cyclotomic products | **82** |

| Size-11 width | Maximum span covered | Children | Ideal solutions |
|---:|---:|---:|---:|
| 84 | 83 | 96,745 | 0 |
| 90 | 89 | 198,307 | 0 |
| 96 | 95 | 389,272 | 0 |
| 102 | 101 | 737,649 | 0 |
| 108 | 107 | 1,368,313 | 0 |

All five node counts agree exactly with the external record. Thus the locally executed null result is limited to **span at most 107**, under the general required-prime conditions, with no symmetry restriction and with repeats admitted. It is not promoted to the external span-249 claim.

Source provenance for the adapted implementation:

- `l1walk.py` SHA-256: `048563cf3281da98e0a467d601d8053db8ce795d41f2735c04e0600380f4a736`
- `ideal.py` SHA-256: `8e956262acaf269518c0fe1abb129514593271d22333acbfad74e0fcbc01b8c5`
- `flatten.py` SHA-256: `6d8ff8a061deac618fd4a032863812121a5ccd7c1994b3475573f55ac6e46a9d`

## 6. The Survey's Range-1600 Statement — [LITERATURE, LIMITED SCOPE]

Shuwen's 2025 survey states that, using its non-symmetric identity, more than six years of searching on several computers found no size-11 non-symmetric solution “within the range of 1600.” The passage does not state that the search was exhaustive or define a directly comparable height/span certificate. It is therefore useful historical evidence but not a precise universal exclusion bound for this addendum. [^shuwen]

This distinction prevents three different quantities from being conflated:

- **height:** maximum absolute entry;
- **span:** maximum entry minus minimum entry;
- **“range 1600”:** the survey's wording without a completeness proof supplied in that passage.

## 7. Research and Formalization Handoff

The most useful general search formulation is now:

> Find a nonzero integer polynomial \(P\) of \(\ell_1\) norm 22 that is divisible by \((x-1)^{11}\), satisfies every forced residue-class sum modulo \(3,4,5,7,11,13,17,19\), and has disjoint positive and negative coefficient supports of mass 11 each. Do not impose \(B=-A\).

A defensible Lean development proceeds in small independently checkable lemmas:

1. define the difference polynomial, PTE constant, span, and height for multisets;
2. prove that \(p\mid C_{11}\) implies equal root multisets modulo \(p\);
3. prove that equal root multisets imply divisibility by \(\Phi_p\);
4. formalize the prime-power norm inequality and its five size-11 instances;
5. combine the forced factors into `82 ≤ span` and `41 ≤ height`.

The companion `GreatWorkLean/PteSize11.lean` module now implements the difference and split polynomials, the Newton/Vieta derivation of the constant difference from equal lower power sums, the generic modular root-multiset step with explicit prime divisibility of that difference, the roots-of-unity sum identity and cyclotomic divisibility for an explicit residue-multiset equality, the explicit forced factor, its degree-82 computation, and conditional degree/span/height lemmas. The prime-power norm argument and full forced divisibility for an arbitrary ideal size-11 pair remain future work. The geometric identifications in the conditional bounds are explicit hypotheses. Computationally, the next meaningful step would be an independently logged reproduction of the external width-250 run, preserving source hashes and receipts, rather than an untracked larger search. The exact residue and polynomial certificates are also suitable targets for a second implementation because they matter more than raw node throughput.

**Bottom line:** asymmetric size 11 remains open. The team now has a general span-82 and height-41 implication, an exact local null run through span 107, and a carefully bounded assessment of the external span-249 report—without confusing any of these with a solution or universal nonexistence proof.

[^cmsv]: D. Coppersmith, M. J. Mossinghoff, E. R. Scheinerman, and J. VanderKam, “Ideal Solutions in the Prouhet–Tarry–Escott Problem,” *Mathematics of Computation* 93 (2024), 2473–2501. [arXiv:2304.11254](https://arxiv.org/html/2304.11254v1), [DOI:10.1090/mcom/3917](https://doi.org/10.1090/mcom/3917).
[^flatten]: Anton Lebed, “FLATTEN — the least height flattened to a given depth,” especially “A vector of squared norm \(2J\) is an ideal solution.” [Online research report and run record](https://antonlebed.com/flatten/).
[^l1walk]: Anton Lebed, [`l1walk.py`](https://antonlebed.com/code/l1walk.py), exact asymmetric suffix walk and published control record. Public-domain dedication is linked from the source site.
[^jointwalk]: Anton Lebed, [`jointwalk.py`](https://antonlebed.com/code/jointwalk.py), joint polynomial/residue certificate walk and second span-249 record.
[^shuwen]: Chen Shuwen, “A Survey of The Prouhet–Tarry–Escott Problem and Its Generalizations,” arXiv:2506.11429 (2025), Section 2.2.2. [Primary text](https://arxiv.org/html/2506.11429).
