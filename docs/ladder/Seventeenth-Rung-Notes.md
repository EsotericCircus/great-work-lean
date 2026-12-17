# Seventeenth rung | Direction, phase and the 225 prediction

In the direct construction, two histories with **780 distinct positive real ages each** match through moment 224 and first separate at 225. They are reflections, so this sign distinguishes the templates only if the direction of time is supplied. A receiver can lose the clock origin and keep that direction. Losing both gives a different inverse problem.

## 1. The fifteenth spatial moment

Fix one inertial frame and spatial origin in flat spacetime. Assume smooth source-free Maxwell evolution over the interval considered, convergence of the weighted integrals, sufficient decay for vanishing surface terms and valid differentiation under the integrals. Finite apertures, boundaries, currents and matter may add other terms. Define
$$M_n=\int r^n u\,d^3x,\qquad R_j=\epsilon_0\int r^j(E_r^2+c^2 B_r^2)\,d^3x,\qquad U=M_0,\quad m_{\rm eq}=U/c^2.$$
The input is the conserved trace-free field tensor in [Pope, Electromagnetic Theory II, chapter 4](https://people.tamu.edu/~c-pope/EM611/em611-2024-part.pdf#page=84). With momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_i E_j+c^2 B_i B_j)$, its spatial trace is $u$ and the conservation laws are $\partial_t u=-\partial_i S_i$, $\partial_t S_i=-c^2\partial_j\Pi_{ij}$. For $n\ge 3$, integration by parts twice gives

$$M_n''=c^2\int \Pi_{ij}\left(nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_i x_j\right)d^3x
=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$

At $n=15$ the coefficients are 210 and 195. Write $q_j=M_j^{(j)}$, $d_j=R_j^{(j)}$ and $F=M_1'=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x$. After 13 more differentiations use $(156,143),(110,99),(72,63),(42,35),(20,15),(6,3)$ to get

$$\boxed{\begin{aligned}
L_{15}={}&\frac{q_{15}}{1307674368000}+\frac{c^2d_{13}}{6706022400}+
 \frac{c^4d_{11}}{43545600}+\frac{c^6d_9}{403200}\\
 &+\frac{c^8d_7}{5760}+\frac{c^{10}d_5}{144}+\frac{c^{12}d_3}{8}+
 \frac{c^{14}d_1}{2}=c^{14}F.
\end{aligned}}$$

The pointwise cross-product inequality gives $|\mathbf S|\le cu$. Hence $|L_{15}|\le Uc^{15}=m_{\rm eq}c^{17}$. Positive equality requires outward radial flow saturating the pointwise bound almost everywhere with energy. $L_{15}$ has units $\mathrm{J\,m^{15}s^{-15}}$. Energy remains $U=m_{\rm eq}c^2$. At nonzero U, $L_{15}/(cL_{14})=F/(cU)$. The recurrence terminates in signed flow for odd orders and conserved energy for even orders.

### Direct field checks

At time zero use $c=\epsilon_0=1$ and $\mathbf E=\mathbf v=(-y,x,0)\exp(-r^2/2)$. Both divergences are checked, then both Maxwell curls are iterated 15 times. The product rule and radial Gaussian integrals give the columns below independently of the recurrence. Each entry is divided by $\pi$ and correction columns include their coefficients. The final column is computed separately from $\mathbf E\times\mathbf B$ and compared to the sum.

| B | Raw | R1 | R3 | R5 | R7 | R9 | R11 | R13 | Direct F |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| curl of r²v | 288/7 | −16/3 | 24 | −320/9 | 392/9 | −272/5 | 968/15 | −7904/105 | 8/3 |
| reversed | −288/7 | 16/3 | −24 | 320/9 | −392/9 | 272/5 | −968/15 | 7904/105 | −8/3 |
| curl of v | 32/21 | −8/3 | 32/3 | −88/9 | 64/9 | −104/15 | 32/5 | −664/105 | 0 |
| zero | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Reversing the magnetic field here, reflecting the ages of an outward-moving packet ensemble, and reversing a receiver's counting direction are three separate operations. There is no inference from the field identity to the number 225. In an ideal radial equal-energy model with tick length $\tau$, $M_k=U(c\tau)^k\sum_i t_i^k/n$. This motivates the following inverse problem. A common translation preserves the first unequal power-sum gap by the binomial theorem. Differentiating the constant gap once in elapsed time removes it.

## 2. Two roads and their direct composition

The previous 150-tick crossing produced

- A = (1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,186,189,207,211,214,223,225,243,255,259,264,268,270,289,304,307,318,322,325,337,343,348,354,387,390,396,400,412,415,448,456,466,469,499,501)
- B = (4,6,36,39,49,57,90,93,105,109,115,118,151,157,162,168,180,183,187,198,201,216,235,237,241,246,250,262,280,282,291,294,298,316,319,324,331,361,363,364,373,375,376,414,420,429,439,442,472,475,493,504).

The reflection is $B=505-A$, centered at 252.5. Differences below use B minus A. For unnormalized power sums $p_j$, the first fourteen agree and
$$G=p_{15}(B)-p_{15}(A)=214748241638128787873636352000000.$$
Odd centered moments below 15 vanish by reflection and agreement. For independent draws with replacement from either history, an unwrapped difference $X-Y$ has zero odd moments, whereas $\mathbb E(2X-Y-Z)^{15}=32766\mu_{15}$ with $\mu_k$ the normalized centered moment. Every mixed odd contribution has a lower odd moment as a factor. The expectation is a population statistic.

Use the [DLMF cosine identity](https://dlmf.nist.gov/18.5#E1) and write $C_k(x)=2T_k(x/2)$, so $C_k(2\cos\theta)=2\cos k\theta$. Then
$$C=C_{15}=x^{15}-15x^{13}+90x^{11}-275x^9+450x^7-378x^5+140x^3-15x.$$
It satisfies $C_3\circ C_5=C_5\circ C_3=C$. At each level in $(-2,2)$ there are 15 distinct roots in $(-2,2)$. The two continuous histories defined by $C(x)=\pm1$ have ages $3+x$. They first differ at power 15, with a sum gap of 30 and a normalized centered gap of 2.

Put $P(y)=\prod_{t\in A}(y-(2t-505))$ and $Q(y)=P(-y)$ for B. Their difference has degree 37 and leading coefficient $2^{15}G/15=469124692133213608069554398822400000$. Take every integer event $t$ to all 15 solutions of
$$C(x)=\frac{2t-505}{300},\qquad \text{age}=3+x.$$
The denominator is a chosen scale that keeps even the largest absolute level, $503/300$, inside $(-2,2)$. The two centered monic equations are
$$L=300^{-52}P(300C(x)),\qquad R=300^{-52}Q(300C(x)).$$
The degree is 780, while $L-R$ has degree $37\cdot15=555$. For two monic degree-$n$ polynomials whose difference has degree $d$, [Newton–Girard](https://mathworld.wolfram.com/Newton-GirardFormulas.html) gives the first unequal power sum at $n-d$. Its gap in the same order as the polynomial subtraction is $-(n-d)$ times the leading coefficient of the difference. Here $780-555=225$. Exact Newton sums give
$$\Delta\mu_{225}=\frac{G}{52\cdot150^{15}}=\frac{562130941736364}{59604644775390625}.$$

**Angular check.** If the source level is $2\cos\phi$, the 15 preimages are $2\cos((\phi+2\pi j)/15)$ for $0\le j<15$. Averaging $C_k$ over this group cancels every frequency except multiples of 15 by the finite geometric sum. At $k=15m$ it returns the original $C_m$ evaluated at the level. For $m<15$ the two averages agree. At 15 they differ. The $C_k$ for $k>0$ are monic of degree $k$, so this is also a check of the first ordinary gap. The finite implementation in Lean scales each surviving mode by $300^m$ and checks all modes below 225 and the value at 225. The angular averaging argument is outside Lean.

**Bounded full-record receiver.** Subtract the sample mean from the complete list, clip to $[-2,2]$ if needed, and average $C_{225}=C_{15}\circ C_{15}$. This is an odd function with range $[-2,2]$ on that interval. The exact scores are $\mp281065470868182/59604644775390625$. The cosine identity gives $|C_n'|\le n^2$ from $|\sin n\theta|\le n|\sin\theta|$ and endpoint limits. Per-reading errors bounded by $\epsilon$ give centered errors at most $2\epsilon$. A sufficient condition for disjoint scores is
$$\epsilon<\Delta\mu_{225}/(4\cdot225^2)\simeq4.65728\cdot10^{-8}\text{ ticks}.$$
This assumes no missing or replaced events. At 100 million bins per tick the separate integer-only receiver reads −0.004715528738090929 and +0.004715528738090929, unchanged under translation and negated by reversal. The receiver reads the CSV independently, checking each sign bracket or integer age. The reflected ages are $6-t$. Without a known counting direction and origin both histories have exactly the same observable orbit even with the complete record.

## 3. Two clocks and three flashes

Use two synchronized clocks on each sampled event. The common offset is fixed for a batch and uniform over the cycle if hidden. Assume equally likely templates, known increasing direction and uniform samples. A calibrated observation gives a joint phase modulo the least common multiple. With a hidden zero subtract the first phase and compare the resulting ordered differences. Histograms $a,b$ of equal total $n$ give optimal success $1-\sum_i\min(a_i,b_i)/(2n)$. Each single period 19, 23 or 24 gives identical histograms on the two sides. One or two samples with hidden zero give 50% for all pairs of clocks since reflection just exchanges the two draws in the delay distribution. The code enumerates 132,600 distinct ordered triples and 140,608 ordered triples allowing replacement per side per cycle.

| Clocks | Calibrated one | Hidden, distinct triple | Hidden, repeats allowed | Maximum overlap |
|---|---:|---:|---:|---:|
| 7, 9 | 21/26 | 11927/22100 | 37783/70304 | 38 |
| 19, 23 | 1 | 3087/4420 | 48307/70304 | 25 |
| 17, 31 | 1 | 7991/11050 | 12487/17576 | 24 |
| 23, 24 | 1 | 3157/4420 | 49357/70304 | 24 |

The 437-cycle phase pattern $(a,a+4,a+6)$ occurs once in A at (264,268,270) and never in B. The reverse pattern $(a,a+2,a+6)$ occurs once in B at (235,237,241) and never in A. The gaps as an unordered multiset agree.

The largest unwrapped overlap is 24, attained at shifts −150 and +27 of B. At −150 a further event 109 moves to −41, which equals 396 modulo 437. With 552 it becomes 511, absent from A. Exhaustion of all shifts gives maxima 25 and 24 respectively. This changes the worst-case clean requirement from 26 to 25. Because the 24 unwrapped coincidences survive any periodic reduction, no clock choice can lower the maximum below 24. Among disjoint calibrated pairs with individually blind integer periods, 24 is the smallest possible longer period attaining 24 overlap. The finite search covers all periods up to 24 for that optimality test. This is a worst-case criterion, not an optimization of mean success.

## 4. Three maps and the bispectrum

The winding curve $\Gamma(t)=(e^{2\pi it/19},e^{2\pi it/23})$ goes 23 and 19 times around its component circles in one 437-tick cycle. Its two coordinate projections each have identical histograms on A and B. The joint distribution has disjoint calibrated supports.

With the positive exponential convention define $Z_k=52^{-1}\sum_t e^{2\pi i kt/437}$. Use the [bispectrum, a third-order shift invariant](https://arxiv.org/abs/1705.00641),
$$D=Z_{23}Z_{19}\overline{Z_{42}}.$$
The first two frequencies are the individual clock fundamentals. A common shift multiplies the product by a phase with exponent proportional to $23+19-42=0$. Reflection complex-conjugates it. Its imaginary part is approximately $-6.7534728356288\cdot10^{-5}$ in A and the positive opposite in B. The closure phase is approximately ∓145.20 degrees. The sign uses a specified counting direction and Fourier convention.

To verify an actual distinction, the code counts all triples with replacement grouped by residue $23a+19b-42c$ modulo 437. The two count polynomials differ by a polynomial with nonzero remainder of degree 395 modulo the cyclotomic polynomial $\Phi_{437}$. Thus their values at the primitive root really differ. The printed signs are numerical approximations. This statistic averages many triples. An arbitrary single triple has no such guarantee on the integer lists.

These are three geometric comparisons with different historical inspirations. [Schauberger's conduit](https://patents.google.com/patent/GB415280A/en) uses spiral fluid guides. Our winding is a path in a space of phases. [Tesla's motor](https://patents.google.com/patent/US381968A/en) uses coordinated fields. Our phase cancellation follows from the frequency sum. [Tenen's Meru chart](https://www.meru.org/Gestures/Alphachart.html) uses projections of a physical model. Our projection is a marginal distribution. No claims about fluid mechanics, motors or symbolic meanings follow from the arithmetic.

## 5. Two control experiments and loss of direction

Write $y=300x$, $s=10^{112}$ and use ages $3+x$. Define $P_+,P_-,Q_-$ as the three sets of ages satisfying $C(P(y)/s)=+1,-1$ and $C(Q(y)/s)=-1$, respectively. The scale is a choice to retain real preimages. Between each pair of consecutive roots of P take an integer midpoint, and use −505 and 505 as endpoints. At all 53 pivots the polynomial signs alternate, beginning positive, with absolute values greater than $2s$. Lean verifies these inequalities. By continuity each level in $[-2s,2s]$ has a real root in each of the 52 intervals, exhausting the degree. Reflection gives the Q result. This works for the 15 levels of each sign and the 15 levels of $C=0$.

- **Reversed order** compares $P_+$ with $Q_-$. After multiplication by $s^{15}$ the leading difference is $P^{15}-Q^{15}$, of degree $14\cdot52+37=765$ by factorization. All other terms have lower degree. Hence the first unequal moment is 15.
- **Shared inner map** compares $P_+$ with $P_-$. Its monic polynomials differ only by $2s^{15}$ in the constant term. The first unequal moment is 780. The normalized gap in age units has magnitude $2s^{15}/300^{780}$.

The identity $Q(-y)=P(y)$ makes $Q_-$ exactly the reflection of $P_-$ about age 3. Once the direction is unknown, these are the same comparison up to a reversal on the rival side. The common mean is 3 since P and Q have zero coefficient at order 51 and therefore the composed degree-780 polynomials have zero coefficient at order 779. Through moment 779 a choice of direction still permits agreement in the two control experiments. The even central moment of order 780 differs and is unchanged by reversal. Thus 780 is the first guaranteed separation by consecutive centered moments when a reflection is allowed. The direct pair, in contrast, is itself a mirror pair at every order.

## 6. Identification, substitutions and timing

An unknown translation creates a match exactly when a cross-difference equals the chosen shift. For mirror histories, the differences are shifted pair sums of a single history. Every off-diagonal unordered pair yields two matches by exchanging indices. Distinct unordered sums therefore give maximum overlap 2. Rational enclosures separate every unordered sum including doubles, 120 for the continuous 15 and 304,590 for direct 780. Three distinct exact events suffice with known direction. Under uniform draws with replacement, three are distinct with probability $779\cdot778/780^2$ for the direct pair. Repeats reduce to one gap or less. Optimal success for three draws is $1/2+779\cdot778/(2\cdot780^2)$, about 99.808%. With uniform unknown direction both mirror families have identical observation laws.

For each control experiment all 608,400 cross-differences are distinct. Allowing a reflection interchanges the two experiments. Each therefore has maximum overlap 1 even when the direction is hidden. Two exact distinct events suffice. All real ages span less than four ticks. The cross-difference width is below eight ticks, so no additional wrapping occurs on these clocks.

For $k$ distinct underlying source events with $e$ arbitrary substitutions of whole readings, a common explanation would require $k-2e$ genuine matches. The identification guarantee is $k>b+2e$, where $b$ is the maximum overlap allowing the admitted symmetries. The bound is sharp because at a maximizing alignment one can use shared events and split the remaining events as evenly as possible between the two unmatched sets. This identifies the original list without necessarily recovering the positions or values of the corrupted samples.

| Record | Maximum overlap | Clean events needed | Substitutions in full record |
|---|---:|---:|---:|
| Integer 437 | 25 | 26 | 13 |
| Integer 552 | 24 | 25 | 13 |
| Continuous 15 | 2 | 3 | 6 |
| Direct 780 | 2 | 3 | 388 |
| Each control 780 | 1 | 2 | 389 |

Only the controls retain these guarantees under an unknown counting direction. Exact times, one common offset, known tick duration and no drift are assumed.

**Bounded jitter** is a separate test. If each reading can be off by at most $\epsilon$, alternative explanations need the selected cross-differences to fit in a window of width $4\epsilon$. At equality one may align at the window midpoint and take observations halfway between the matched times. For mirror triples take the nearest two distinct unordered sums. The attaining pairs in both tests have four distinct indices, so two matches from one pair and one from the other are possible. For controls, spans of consecutive sorted differences give a lower bound and windows with distinct row and column indices give matching upper bounds. The log supplies rational enclosures in units $1/(4\cdot10^{55})$ ticks and zero-based witness indices.

| Family with direction known | Two flashes | Three flashes |
|---|---:|---:|
| Continuous | Ambiguous | 8.54296 × 10⁻⁵ |
| Direct | Ambiguous | 1.39650 × 10⁻¹¹ |
| Reversed | 2.78676 × 10⁻⁴⁸ | 1.10117 × 10⁻⁴⁷ |
| Shared | 2.78676 × 10⁻⁴⁸ | 1.08610 × 10⁻²⁸ |

Each number is an approximate **strict** per-event threshold in ticks. The controls are extremely sensitive to precision. With unknown direction the smaller of the two control thresholds applies. Ordinary machine precision is inadequate to certify these separations.

**Finite bins** use a fixed grid first, then an unknown integer-bin translation. Preserve multiplicity when events round to the same bin. At 100 million bins per tick, the maximum overlaps are 4 for direct, 171 for reversed and 429 for shared, with known direction. With direction also lost the maxima are 780, 429 and 429. Both Python programs reproduce these values independently. Continuous shifts applied before rounding are a different model.

## 7. Real-history mixtures

A 50/50 mixture selects individual ages from the two distributions. Compare it with an equally weighted single real list of the same size as one side. Arbitrary weights or unknown list lengths change the question.

For monic polynomials L and R of degree $n$ put $l(t)=t^n L(1/t)$ and $r(t)=t^n R(1/t)$. The linear factors give $\log l=-\sum_{j\ge1}p_jt^j/j$. The difference
$$\log((l+r)/2)-(\log l+\log r)/2=-\tfrac12\log(1-((l-r)/(l+r))^2)$$
starts at order $2h$ for first unequal sum $h$. This compares a mixture with the arithmetic midpoint polynomial. When $2h<n$, other polynomial completions may still be available.

For the continuous 15 the pure midpoint $C=0$ has 15 real roots and agrees through 29. The difference at 30 is 1 in normalized moments. For shared 780, the midpoint $C(P(y)/s)=0$ has 780 real roots by the same sign brackets and agrees through 1559. It fails at 1560. In both cases the first $n$ moments uniquely fix the candidate, proving sharp cutoffs. The reversed comparison uses a different blend and its cutoff remains undetermined. Reversing just one template changes a mixture.

The integer midpoint $M=(P+Q)/2$ has 22 real roots by exact counting, all in $(-505,505)$. Its direct composition has only 330 real roots, leaving 450 nonreal. The arithmetic midpoint diverges from the direct blend at order 450. A separate argument is required to exclude all real histories.

### Real witnesses through 25 and 389

The script gives 26 rational positive anchors $v_j$ suggested by numerical fitting. Start from $\prod_j(x^2-v_j^2)$. Replace the first 26 coefficients, including the leading coefficient, by those of M and round the remaining coefficients to integers. The resulting even polynomial has alternating signs at 27 specified nonnegative pivots from 0 through 505. This proves all 52 roots real and distinct, with positive ages after the affine transformation $(505+x)/2$. Exact Newton sums match the mixture through moment 25. The corresponding 780-root composition matches through 389 and first fails at 390. The anchors are only construction data. The proof uses rational arithmetic.

### Exclusion certificates at 33 and 509

Suppose a polynomial $f$ has $f(v)^2\ge1$ for $v\ge a$. No list of real numbers can have both
$$\sum_i f(v_i)^2<1,\qquad \sum_i(v_i-a)f(v_i)^2>0.$$
The second inequality forces at least one point above the threshold, contributing at least one to the first sum. The sums are unnormalized for the proposed list, so the mixture target is half the sum over both originals.

Use $H=300C$, $z=39969889/20000000$, $a=H(z)$ and
$$r(y)=\prod_{j\in J}(100y-j),\quad
J=(-50121,-48701,-43754,-38845,-32489,-25014,-16932,-9003,0,9003,16932,25014,32489,38845,43754,48701).$$
Take $f=r/r(a)$. All factors are positive and increasing above $a$. The two exact target sums are approximately 0.970871641777 and 0.011621170138, excluding agreement through 33 for the 52-age history.

For the direct mixture form
$$g(x)=\frac{r(H(x))}{r(a)}\frac{H(x)-H(z)}{(x-z)H'(z)}.$$
After exact cancellation this has degree $16\cdot15+14=254$. All positive-order derivatives of H through 15 at $z$ are positive. By Taylor expansion $g(x)\ge1$ for $x\ge z$. Evaluating $g^2$ and $(x-z)g^2$ using exact target power sums gives approximately 0.970878606640 and $1.82239564014\cdot10^{-7}$. This excludes matching through 509.

The first exclusion lies in **26–33** for the integer blend and **390–509** for the direct blend. These are certified intervals for the first impossible moment, with no claim of sharpness. The midpoint discrepancy at 450 lies inside the second interval.

## 8. Successors, reproduction and scope

Cross A with $B+44$ and B with $A+44$ and cancel common events. The resulting lists contain 88 distinct events each. Each is symmetric about 274.5. Power sums through 15 agree, and the sixteenth gap is $16\cdot44G=151182762113242666663039991808000000$. Both lists are included in the log. $C_{16}=\pm1$ supplies 16 real ages per side and a sum gap of 32. The same composition rule predicts order 256 in 1,408-event histories with the chosen levels inside $(-2,2)$. The full next receiver experiment remains for a later rung.

Run **python -B check_seventeenth.py** using Python 3.12 and SymPy 1.14.0. Add **--ages** to export into a directory without an existing Seventeenth-Ages.csv. Run **python -B receiver_seventeenth.py** with the CSV beside the program. The second program uses only the Python standard library. The 4,034 CSV rows include both 52-event and 15-event histories, the two direct lists and three control lists, each with positive age brackets at 55 decimal places. Import columns as text or arbitrary-precision decimals.

[FORMAL] **lean SeventeenthRung.lean** passed in Lean 4.36.0. The 34 statements include the conditional corrected field algebra, the two Chebyshev factorizations, the finite folded sequence up to 225, selected clock and orientation witnesses, reverse sign brackets, error bounds and a discrete certificate lemma. The archive contains the axiom audit. The integration, harmonic averaging, Newton calculations for nested polynomials, exhaustive clock maxima, real-root enclosures, continuous certificate evaluations and timing bounds are outside Lean. No physical sensor data were used.
