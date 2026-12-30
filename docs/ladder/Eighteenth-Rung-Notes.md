# Eighteenth rung | Sixteenth spatial moment, eight quadratic steps and a two-clock receiver

**Result.** Two nested lists of 1,408 distinct, positive real ages per side have identical power sums through 255. Order 256 distinguishes them. Four iterations of $f(x)=x^2-2$ recover the original event labels in groups of 16. Eight iterations turn the first distinction into a difference of means.

The Maxwell calculation below and the inverse problem on artificial records are separate. No instrument or astronomical data were used. Write $U_{\rm em}$ for total energy and U,V for the two integer histories.

## 1. Maxwell calculation

Assume a fixed origin and inertial frame in flat spacetime, smooth source-free fields over the propagation interval, finite weighted integrals, valid differentiation under the integrals and enough decay to drop surface terms. Currents, boundaries and apertures can add terms. Define
$$M_n=\int r^n u\,d^3x,\quad R_j=\epsilon_0\int r^j(E_r^2+c^2 B_r^2)\,d^3x,\quad U_{\rm em}=M_0,\quad m_{\rm eq}=U_{\rm em}/c^2.$$
The [conserved trace-free Maxwell tensor](https://people.tamu.edu/~c-pope/EM611/em611-2024-part.pdf#page=84) gives $\partial_t u=-\partial_iS_i$ and $\partial_t S_i=-c^2\partial_j\Pi_{ij}$ with spatial momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$ of trace $u$. After two integrations by parts,
$$M_n''=c^2\int\Pi_{ij}(nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_ix_j)\,d^3x
=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$
At $n=2$ the second Hessian term is zero. At $n=16$ the coefficients are 240 and 224. Write $q_j=M_j^{(j)}$ and $d_j=R_j^{(j)}$. Differentiate fourteen more times and use $(182,168),(132,120),(90,80),(56,48),(30,24),(12,8)$ down to $q_2=2c^2U_{\rm em}$. This gives
$$\boxed{\begin{aligned}
L_{16}={}&\frac{q_{16}}{20922789888000}+\frac{c^2d_{14}}{93405312000}+
\frac{c^4d_{12}}{518918400}+\frac{c^6d_{10}}{3991680}\\
&+\frac{c^8d_8}{45360}+\frac{c^{10}d_6}{840}+\frac{c^{12}d_4}{30}+\frac{c^{14}d_2}{3}\\
={}&U_{\rm em}c^{16}=m_{\rm eq}c^{18}.
\end{aligned}}$$

Units are $\mathrm{J\,m^{16}s^{-16}}$. Energy remains $U_{\rm em}=m_{\rm eq}c^2$. The previous odd result was $L_{15}=c^{14}F$ with $F=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x$. Hence $c L_{15}/L_{16}=F/(cU_{\rm em})$ for nonzero energy. A straight ray with any impact parameter gives the same even answer since $(b^2+c^2(t-t_*)^2)^8$ has sixteenth derivative $16!c^{16}$.

### Field verification

Use unit $c$ and $\epsilon_0$, with $\mathbf v=(-y,x,0)e^{-r^2/2}$. The program checks both divergences, computes 16 time derivatives by the Maxwell curls, applies the product rule, and integrates polynomial Gaussian moments in Cartesian coordinates. It calculates these terms independently of the recurrence, normalized by $U_{\rm em}c^{16}$.

| E, B | Raw | R2 | R4 | R6 | R8 | R10 | R12 | R14 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| v, 0 | 51/128 | 8/3 | −4 | 7/3 | −11/6 | 25/16 | −133/96 | 161/128 | 1 |
| zv, 0 | −1615/128 | 8 | −28 | 171/5 | −55/2 | 2119/80 | −849/32 | 3451/128 | 1 |
| curl v, 0 | 2873/640 | −8/3 | 76/15 | −5 | 163/30 | −283/48 | 203/32 | −4333/640 | 1 |
| v, curl of r²v | 1888615/15744 | −856/369 | 3668/369 | −9301/369 | 37333/738 | −517225/5904 | 1625491/11808 | −3180499/15744 | 1 |
| v, reversed curl | 1888615/15744 | −856/369 | 3668/369 | −9301/369 | 37333/738 | −517225/5904 | 1625491/11808 | −3180499/15744 | 1 |

For ideal radial packets of equal energy at ages $t_i$ ticks of duration $\tau$, $M_k=U_{\rm em}(c\tau)^k\sum_i t_i^k/n$. That motivates the history model below. Translating every age by a common amount preserves the first unequal moment gap by binomial expansion. Differentiating that constant gap in elapsed time erases it. The field identity alone cannot select the history.

## 2. Starting histories and direct composition

Crossing the previous lists at shift 44 and cancelling equal events produced two 88-event records.

- U = (1,12,30,33,48,50,63,66,76,80,83,85,91,101,130,132,134,137,141,142,144,149,153,159,181,189,195,206,207,211,212,214,223,224,227,231,242,243,245,259,260,264,268,270,279,281,285,289,290,304,306,307,318,322,325,326,335,337,338,342,343,354,360,368,390,396,400,405,407,408,412,415,417,419,448,458,464,466,469,473,483,486,499,501,516,519,537,548)
- V = (4,6,36,39,45,49,56,57,74,77,90,105,107,109,110,115,118,120,135,151,157,168,173,176,180,183,185,187,188,198,216,218,230,233,235,237,241,246,250,251,258,262,267,269,280,282,287,291,298,299,303,308,312,314,316,319,331,333,351,361,362,364,366,369,373,376,381,392,398,414,429,431,434,439,440,442,444,459,472,475,492,493,500,504,510,513,543,545)

Both have their own reflection symmetry about 274.5. For unnormalized power sums $p_j$ the first 15 agree and
$$G=p_{16}(U)-p_{16}(V)=151182762113242666663039991808000000.$$
The continuous road uses $C_k(x)=2T_k(x/2)$ with $C_k(2\cos\theta)=2\cos(k\theta)$ by [DLMF 18.5.1](https://dlmf.nist.gov/18.5#E1). Write $f(x)=x^2-2$ and
$$C=C_{16}=f^{\circ4}=x^{16}-16x^{14}+104x^{12}-352x^{10}+660x^8-672x^6+336x^4-64x^2+2.$$
Every level strictly inside $(-2,2)$ has 16 distinct real preimages. Use the levels $+1$ and $-1$ with ages $3+x$. Their first difference is at 16, a sum gap of 32 and normalized gap of 2.

For the direct nesting choose $C(x)=(2t-549)/300$ for each original event $t$. The denominator 300 keeps the maximum absolute level at $547/300<2$. Take every preimage, with age $3+x$. There are 1,408 distinct real ages in $(1,5)$ per side. The code uses four iterations of inverse square-root bounds in integer arithmetic. No decimal root solver is needed on this road.

**Coefficient test.** Let $P(y)=\prod_{t\in U}(y-(2t-549))$ and define Q from V. These degree-88 monic polynomials differ by a polynomial of degree 72 with leading coefficient $-2^{16}G/16$. Form the monic centered polynomials
$$L(x)=300^{-88}P(300C(x)),\quad R(x)=300^{-88}Q(300C(x)).$$
By [Newton–Girard](https://mathworld.wolfram.com/Newton-GirardFormulas.html) the first unequal power sum of two monic degree-$n$ root lists with polynomial difference degree $d$ occurs at $n-d$. Its signed gap is $-(n-d)$ times the leading coefficient of the difference. Here $n=1408$ and $d=72\cdot16=1152$. Hence the first difference is 256. Exact Newton recurrence on both expanded polynomials gives the normalized centered gap
$$\boxed{\Delta\mu_{256}=\frac{G}{88\cdot150^{16}}=\frac{38974411960387904}{1490116119384765625}\simeq0.02615528511729645.}$$

**Phase test.** A source level $2\cos\phi$ has the 16 preimages $2\cos((\phi+2\pi j)/16)$, $0\le j<16$. The average $C_k$ over them vanishes unless $16$ divides $k$ by the finite geometric sum of complex phases. At $k=16m$ the average is $C_m$ of the original level. The first difference has $m=16$. Since the $C_k$ are monic for $k>0$, this also tests ordinary moments. The Lean sequence uses the exact integer scale $300^m$ on each surviving mode. The finite sequence and its first nonzero mode are checked in Lean. Angular averaging is derived here.

**Quadratic test.** The eight iterates of f equal $C_{256}$. After $j$ steps the first unequal ordinary power is $256/2^j$. Indeed the $k$th power of the iterate is monic of degree $k2^j$, so every smaller order agrees and the predicted one has the original gap. Multiplicity is retained in this calculation. First differences occur at
$$256,\ 128,\ 64,\ 32,\ 16,\ 8,\ 4,\ 2,\ 1.$$
The distinct projected levels per side are 1408, 704, 352, 176, 88, 44, 44, 44, 44. At step four every original level has multiplicity 16. At step five opposite source levels merge. Later distinct counts are checked by exact rational iteration. The observed means agree through step seven. At step eight they are 0.06986137125430546 for U and 0.04370608613700901 for V.

### Complete-record decoders

Assume all genuine events present once, fixed tick duration, no substitutions and one unknown offset. Subtract the sample mean and clip to $[-2,2]$ if needed. Centering at the observed mean changes an input error bounded by $\epsilon$ into at most $2\epsilon$. The identity $C_k'(2\cos\theta)=k\sin(k\theta)/\sin\theta$ gives $|C_k'|\le k^2$ including endpoint limits. Reversing time negates the centered input and leaves both decoders invariant.

- After **four steps**, reconstruct the source label by rounding $(300C_{16}(x)+549)/2$ to the nearest integer. Its error is at most $150\cdot256\cdot2\epsilon$. Thus $\epsilon<1/153600$ ticks suffices for all labels. With a reversed clock the time-ordered source assignments may be reflected. The label multiset is unchanged because U and V are each symmetric. The independent receiver recovered 16 copies of all 88 source labels on each side at 100,000 bins per tick.
- After **eight steps**, take the mean score and choose the nearer full-record score. Its sufficient bound is $\epsilon<\Delta\mu_{256}/(4\cdot256^2)\simeq9.97745\cdot10^{-8}$ ticks. At 100 million bins per tick the two measurements are 0.06986150856 and 0.04370598048. The receiver uses integers throughout.

The four-step sufficient tolerance is 65.25 times the eight-step sufficient tolerance. These are conservative analytic guarantees. The factor is not a measured ratio of optimal noise limits. The four-step rule takes advantage of the known integer levels. Rounding to a label is nonlinear and uses information outside the list of low ordinary moments.

## 3. The clocks

Use synchronized readings of the same event. Assume the two templates equally likely, uniform event selection, and a fixed uniformly hidden clock offset per batch unless calibrated. The joint phase lives modulo the least common multiple. Subtract the first phase in a sample to cancel the offset. For outcome histograms $a,b$ of equal count $n$, optimal accuracy is $1-\sum_i\min(a_i,b_i)/(2n)$. Distinct triples enumerate $88\cdot87\cdot86$ ordered choices per list. Reversal is absorbed by a translation because each list is individually symmetric.

| Clocks | Distinct U, V phases | Calibrated single | Hidden, two distinct | Hidden, three distinct | Max overlap |
|---|---:|---:|---:|---:|---:|
| 19 and 22 | 82, 86 | 1 | 49/87 | 1223/1892 | 39 |
| 19 and 23 | 88, 87 | 43/44 | 2119/3828 | 69425/109736 | 40 |
| 23 and 24 | 88, 88 | 1 | 2153/3828 | 9052/13717 | 39 |

The 437-cycle has shared phases 36, 49, 63 and 76. V also maps 56 and 493 onto the same phase. At period 552 the individual clock distributions still coincide between U and V but the joint phase resolves each of the 176 ages uniquely. The maximum translated overlap on an unwrapped line is 39, so no periodic clock can improve upon this. Enumeration of individually blind period pairs up to 24 finds 19 and 22 with the shortest maximum period for disjoint calibrated histories and overlap 39. If every single age must also have a distinct calibrated phase the smallest maximum period is 24, attained by 23 and 24.

**Three-flash witness.** U contains (260,304,400). The directed counts of cyclic gaps 44, 96 and 140 at period 552 are respectively 6, 14 and 16 on each side. Yet $(a,a+44,a+140)$ occurs once in U and never in V. Lean verifies the counts. This one diagnostic configuration is compatible with the lower average accuracy in the table.

## 4. Winding, phase and projection

The joint path $\Gamma(t)=(e^{2\pi it/23},e^{2\pi it/24})$ turns 24 and 23 times around its two circles in 552 ticks. Projection onto either factor destroys the history distinction for a single phase histogram. The two-coordinate relation survives. [Schauberger's spiral conduit](https://patents.google.com/patent/GB415280A/en), [Tesla's coordinated electrical excitation](https://patents.google.com/patent/US381968A/en) and [Tenen's projections of a model](https://www.meru.org/Gestures/Alphachart.html) motivated comparisons with winding, phase and projection. Their physical or symbolic interpretations are outside this calculation.

Use $Z_k=88^{-1}\sum_t e^{2\pi i kt/552}$. The [bispectrum](https://arxiv.org/abs/1705.00641) at $(h,k)$ is $D=Z_hZ_k\overline{Z_{h+k}}$. Offset phases cancel. Reflection conjugates D. Both centered records are symmetric, so the undamaged coefficients in centered coordinates are real and D itself is real at every frequency pair. The last rung's imaginary signal therefore vanishes.

The basic combination $(24,23)$ has positive real scores about $1.71615\cdot10^{-5}$ and $5.53295\cdot10^{-6}$. Its sign alone cannot classify. I screened $h=24i$ for $1\le i\le11$ and $k=23j$ for $-11\le j\le12$, $j\ne0$. Among opposite signs I ranked by the smaller absolute score. The numerical winner was $i=11,j=-4$. The proof below concerns this choice, without assuming global optimality.

$$D_* = Z_{264} Z_{-92}\overline{Z_{172}}.$$
The selected real scores are approximately −0.002582312647 for U and +0.002776866559 for V. The identity $264-92-172=0$ gives translation cancellation for the exponent $264a-92b-172c$ of a triple. The real part is also unchanged by reversing direction. The score uses the complete list of readings. Equivalently it averages all ordered triples with replacement, including repeats. It is a different experiment from classifying one randomly sampled triple.

### Exact substitution limit of this sign rule on integer bins

All 88 phase readings are available, with up to three aligned whole-event replacements by arbitrary residues modulo 552. Repeated replacement values are allowed. A common integer shift and reversal do not affect the result. The program phase_eighteenth.py uses interval arithmetic for the inequalities and counterexamples. It is independent from the Lean algebra.

For a fixed true record center angles at 274.5. Put $s=-1$ for U, $s=1$ for V. For each tick define
$$u=e^{2\pi i264(t-274.5)/552},\quad v=-e^{-2\pi i92(t-274.5)/552},\quad w=suv.$$
The sums $a=\sum u$, $b=\sum v$, $c=\sum w$ are real and positive. The interval program checks $a>16,b>6,c>15$. For corrupted sums $a',b',c'$, the required sign is preserved if $\Re(a'b'\overline{c'})>0$. This is a proof coordinate system. Computing the sign itself needs neither the true identity nor the true center.

There are only six possible values of $v$ because $92/552=1/6$. Any set of fewer than three changes can be padded with unchanged entries. Three insertions and three removals give $56^2=3136$ ordered pairs of unordered phase triples. For each pair $\beta=b'$ is known. For $|z|\le r<1$ use
$$|\log(1+z)-z|\le H(r)=-\log(1-r)-r.$$
The two perturbed sums each change by at most six. A bound on the absolute total phase, modulo $2\pi$, is
$$|\arg\beta|+H(6/a)+H(6/c)+\sum_{\rm six}\left|1/a-sv/c\right|.$$
Indeed the linear terms in the phase of $a'/c'$ combine per event to the imaginary part of $\pm u(1/a-sv/c)$. This retains the dependence between the two harmonics. A bound below $\pi/2$ suffices.

Only eight phase-class pairs per side require refinement. Enumerate the actual distinct removed indices within those classes. Let $z,y$ denote the first and third sums after removal. The remaining three insertions have the bound
$$|\arg(\beta z/y)|+H(3/|z|)+H(3/|y|)+\sum_{\rm inserted}|1/z-sv/y|.$$
All 3,640 refined tests for U and 10,912 for V pass with interval arithmetic. Four replacements can reverse the sign.

| Truth | Removed | Inserted | New real score |
|---|---|---|---:|
| U | 91, 415, 1, 325 | 334, 472, 106, 172 | +0.000501597474 |
| V | 308, 398, 218, 56 | 89, 89, 227, 503 | −0.000536688203 |

Thus the sharp allowance is three whole-reading substitutions **for this one sign rule**. The exhaustive template comparison below has access to more information. The six-class argument assumes integer phases and does not cover arbitrary continuous jitter.

## 5. Order controls and real branches

Put $y=300x$, $S=10^{192}$, and age $3+x$. Compare the direct construction to
- **Reversed order** using $C(P(y)/S)=+1$ against $C(Q(y)/S)=-1$.
- **Shared inner map** using $C(P(y)/S)=+1$ against $C(P(y)/S)=-1$.

At zero, at the midpoints of successive positive roots, and at 549 each inner polynomial alternates in sign with magnitude exceeding $2S$. Lean checks these exact evaluations. Evenness supplies the other half. Each level within $[-2S,2S]$ therefore has 88 real preimages by the intermediate value theorem and degree. This covers all 16 levels of $C=\pm1$ and the levels of $C=0$. The decimal iteration in the script supplies guesses only. All final branch inequalities are checked by integer products. The independent receiver also checks the sign at every exported endpoint using outward-rounded integer bounds.

After multiplying by $S^{16}$ the leading reversed difference is $P^{16}-Q^{16}$. Its degree by factorization is $15\cdot88+72=1392$. All other terms have smaller degree. The first unequal moment is $1408-1392=16$. In the shared experiment only the constant differs by $2 S^{16}$. The first unequal moment is 1408. All these templates are individually symmetric about 3. The scales and shared choice of P are modeling decisions.

## 6. Matching and timing

Two rival lists can match at an unknown shift only where the cross-differences agree. In the continuous pair all 256 differences are distinct. In each 1,408-event comparison all 1,982,464 cross-differences are distinct. A stream merge checks disjoint rational enclosures. Thus the maximum translated overlap is one and **any two distinct exact events** identify the template. Internal reflection symmetry makes the result independent of counting direction. Age spans are below four ticks and the span of all alignment differences is below eight, so the continuous comparisons incur no extra wrapping on these clock periods.

If $k$ distinct genuine events are sampled and at most $e$ readings are substituted, any two explanations must share at least $k-2e$ genuine matches. Thus the sharp guarantee is $k>b+2e$, where $b$ is maximum multiset overlap. Conversely take shared readings at a maximizing alignment and split any remaining events as evenly as possible between the unmatched parts of both lists. These are template identification bounds. They do not locate every damaged reading.

| Family | Maximum overlap | Clean worst-case requirement | Substitutions in full record |
|---|---:|---:|---:|
| Integer 437 | 40 | 41 | 23 |
| Integer 418 or 552 | 39 | 40 | 24 |
| Continuous 16 | 1 | 2 | 7 |
| Each nested 1408 | 1 | 2 | 703 |

For per-event additive error $\epsilon$ a common observation needs $k$ cross-differences in a span $4\epsilon$, with distinct indices on each side. Conversely align at the middle of the span and choose halfway readings. For $k=2,3$ the search first compares consecutive sorted windows. When these windows reuse indices, a second sweep checks all eligible combinations within the current witness span. The log gives bounds in units of $1/(4\cdot10^{104})$ ticks with zero-based witness pairs. The strict per-event thresholds are approximately

| Comparison | Two events | Three events |
|---|---:|---:|
| Continuous | 0.0003946744092 | 0.002508024184 |
| Direct | 3.3513411666 × 10⁻¹² | 8.7067568688 × 10⁻¹⁰ |
| Reversed | 1.7251474077 × 10⁻⁴⁴ | 4.8330453736 × 10⁻⁴³ |
| Shared | 1.6412424164 × 10⁻⁸³ | 1.0752324288 × 10⁻⁴⁵ |

These are worst-case mathematical guarantees for one common translation, no drift and a fixed scale. For separate quantization experiments round on a fixed grid, then hide an integer-bin offset. Preserve multiplicities. At one million bins per tick the direct, reversed and shared overlaps are 10, 450 and 1310, so they need 11, 451 and 1311 clean events. Shifting before rounding can give different results. The direct full-record integer-label decoder also uses the mean to remove a common origin, whereas this table concerns sparse arbitrary subsets.

## 7. Can one real history imitate an equal blend?

Compare a mixture drawing individual events equally from two records with one real list having the same length as a single side and equal weights. If $L,R$ are monic of degree $n$, put $l(t)=t^n L(1/t)$ and define r similarly. By expanding the linear factors, $\log l=-\sum_{j\ge1}p_jt^j/j$. The difference
$$\log((l+r)/2)-(\log l+\log r)/2=-\tfrac12\log(1-((l-r)/(l+r))^2)$$
starts at $2h$ when the first unequal power sum is at $h$. This concerns the arithmetic midpoint polynomial. Its roots need not all be real, and when $2h<n$ other completions may still match.

For continuous 16 and shared 1408 the midpoint is a valid real preimage list using $C=0$. The first $n$ moments uniquely determine that polynomial, so the mixture first excludes a single such record at **32** and **2816**, respectively. The reversed blend is separate and its cutoff is undetermined.

The integer midpoint $(P+Q)/2$ has only 48 real roots out of 88. The direct midpoint has 768 real roots out of 1408. The formal direct discrepancy is at 512. The following bounds test the existence of all-real alternatives.

### Real witnesses

For 44 positive doubled coordinates and their negatives, numerical fitting suggested the anchors stored in the code. Fix 29 positive entries and solve for the remaining 15 squared coordinates. Specifically, scale by $K=10^{12}$, use half the sum over all positive coordinates of the two records, and subtract the sums of the fixed anchors. Newton's identities give a monic polynomial of degree 15 for the remaining squares. Exact rational evaluations give 15 disjoint positive brackets around the proposed coordinates, separated from the fixed values. All coordinates lie inside $(-549,549)$. This provides 88 real ages matching the blend through 31, since the even sums through 30 agree and odd centered moments vanish.

Lifting each event through the 16 inverse branches matches all moments through 511. The same geometric sum as in section 2 shows this, since surviving harmonics up to 511 require source moments only through 31. The witness uses real ages and need not lie on an integer grid.

### Upper certificates

If a polynomial $r$ has $r(t)^2\ge1$ for $t\ge a$, any proposed equal-weight real list satisfying $\sum_i r(t_i)^2<1$ cannot satisfy $\sum_i(t_i-a)r(t_i)^2>0$. The latter forces an event above $a$, contradicting the first. These are ordinary sums for the proposed list, so mixture targets use half the sum over the two lists.

Put $H=300C$, $z=1999274696/10^9$, $a=H(z)$, and $r(y)=\prod_{j\in J}(1000y-j)$ with
$$J=(-545155,-530674,-479022,-436444,-375214,-299506,-221021,-133092,-45822,45822,133092,221021,299506,375214,436444,479022,530674).$$
All factors are positive and increasing above $a$. For $r/r(a)$ the two exact targets are about 0.9836319032 and 0.00444828803, excluding agreement through 35. In the direct problem use
$$g(x)=\frac{r(H(x))}{r(a)}\frac{H(x)-H(z)}{(x-z)H'(z)}.$$
The quotient is polynomial. All derivatives of H at z through order 16 are strictly positive, so Taylor expansion gives $g(x)\ge1$ above z. The degree is $17\cdot16+15=287$. Exact evaluations of $g^2$ and $(x-z)g^2$ against the mixture power sums give approximately 0.9836344748 and $5.97453329\cdot10^{-8}$. This excludes every such real history by order 575.

The first exclusion is bounded by **32–35** for the integer mixture and **512–575** for the direct mixture. The exact boundary in those intervals remains open.

## 8. Successors and reproducibility

At shift 274 cross U with the translated V and V with the translated U. Cancel common events. This yields 150 distinct events per side, reflected about 411.5. The first 16 sums agree, and the seventeenth gap (second minus first) is $17\cdot274G=704209305923484341316440281841664000000$. Both lists are in the log. $C_{17}=\pm1$ gives two 17-event histories with sum gap 34. The composition rule predicts first order 289 in 2,550 events per side if the scale is chosen to keep all levels in $(-2,2)$.

Run **python -B check_eighteenth.py** in Python 3.12 with SymPy 1.14.0. Add **--ages** in a directory without an existing Eighteenth-Ages.csv to export. Run **python -B receiver_eighteenth.py** with the CSV alongside it using only the standard library. Run **python -B phase_eighteenth.py** with mpmath 1.3.0. The CSV holds 7,248 event enclosures with 104 decimal places, including 176 integer events, 32 continuous and five distinct 1,408-event records. Import them as text or arbitrary-precision decimals.

[FORMAL] **lean EighteenthRung.lean** passed in Lean 4.36.0. Its 32 statements include conditional field algebra, quadratic identities, the scaled folded harmonic sequence through 256, selected integer witnesses, branch sign brackets and an integer certificate lemma. The review includes an axiom audit. The Maxwell integration, angular averaging, root isolation, exact nested sums, error searches, real completion and interval phase analysis are outside Lean. No experimental claim follows from this simulation.
