# Rung 19 · Seventeen spatial powers and the 289 prediction

**The prediction survives in a specific order of composition.** Each direct record contains 2,550 distinct positive real ages. The first 288 ordinary power sums agree. The first unequal one is 289. Interchange the two polynomials and the first difference moves to **17**, with exactly the same normalized gap. Hold the inner polynomial fixed in that second experiment and it moves to **2,550**.

An exact receiver can settle the direct comparison with any three distinct ages if it knows the direction of its clock. A noisy receiver faces a different question. With an unknown common offset the most vulnerable triple fails at about $3.18\times10^{-14}$ ticks, while the complete record stays unambiguous below about $0.00366047$ ticks.

These are synthetic equal-weight histories. The field theory, moment model, and clock experiments have different inputs. See [the scope of the proofs](Lean-review.md) and [the recorded run](checks-10-19.txt).

## 1. What the field measures

Fix an inertial frame and a spatial origin. Assume a smooth localized source-free Maxwell field in flat spacetime, finite weighted moments, sufficient decay for the surface terms to vanish and enough regularity to differentiate the integrals as used below. No steady infinite beam, interface current or unaccounted boundary flux is included. Put

$$M_n=\int r^n u\,d^3x,\qquad R_j=\epsilon_0\int r^j(E_r^2+c^2 B_r^2)\,d^3x,\qquad U=M_0,\qquad m_{\rm eq}=U/c^2.$$

Use the spatial momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$ with $\Pi_{ii}=u$. [Maxwell energy and momentum conservation](https://people.tamu.edu/~c-pope/EM611/em611-2024-part.pdf#page=84) give $\partial_t u=-\partial_i S_i$ and $\partial_t S_i=-c^2\partial_j\Pi_{ij}$. The Hessian of $r^n$ is $nr^{n-2}I+n(n-2)r^{n-4}xx^\mathsf{T}$. Integrate by parts twice, excising a ball of vanishing radius at the origin if necessary. Smooth fields make its surface terms vanish. Then

$$M_n''=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}],\qquad
M_{17}''=c^2(272M_{15}-255R_{15}).$$

Let $q_j=M_j^{(j)},\ d_j=R_j^{(j)}$, and $F=M_1'=\int\hat r\cdot\mathbf S\,d^3x$. Differentiate the last equality 15 more times, substituting down through 15, 13, 11, 9, 7, 5 and 3. The coefficient of $c^{17-j}d_j$ in the normalized sum is $j/(j+1)!$.

$$\begin{aligned}
L_{17}={}&\frac{q_{17}}{355687428096000}
+\frac{c^2d_{15}}{1394852659200}
+\frac{c^4d_{13}}{6706022400}
+\frac{c^6d_{11}}{43545600}\\
&+\frac{c^8d_9}{403200}+\frac{c^{10}d_7}{5760}
+\frac{c^{12}d_5}{144}+\frac{c^{14}d_3}{8}+\frac{c^{16}d_1}{2}
=c^{16}F .
\end{aligned}$$

The pointwise inequality $|\mathbf S|\le cu$ follows from the cross-product bound and $2|E|c|B|\le |E|^2+c^2|B|^2$. Therefore

$$\boxed{|L_{17}|\le Uc^{17}=m_{\rm eq}c^{19}},\qquad
\frac{L_{17}}{cL_{16}}=\frac{F}{cU}\in[-1,1]\quad(U>0).$$

The positive endpoint requires outward radial flux saturating the local bound almost everywhere the energy is present. Incoming flow changes the sign. The dimensions here are $\mathrm{J\,m^{17}s^{-17}}$. Energy remains $U=m_{\rm eq}c^2$. Even orders give an energy scale, while odd orders measure signed flow about the chosen origin.

### Attempt to falsify the raw formula

Set $c=\epsilon_0=1$ and $\mathbf v=(-y,x,0)e^{-r^2/2}$. The [program](../../scripts/ladder/check_nineteenth.py) checks both divergences, takes successive Maxwell curls and integrates every Gaussian term with the product rule. It computes the flow separately. Entries are divided by $\pi$.

| Initial E, B | Raw $q_{17}/17!$ | Corrected | Direct $F$ |
|---|---:|---:|---:|
| v, curl of $r^2$ v | −312/7 | 8/3 | 8/3 |
| v, negative of that curl | 312/7 | −8/3 | −8/3 |
| v, curl v | −32/7 | 0 | 0 |
| v, zero | 0 | 0 | 0 |

The raw term even gets the direction wrong in the first example. Its corrections in order from $R_1$ to $R_{15}$ are $-16/3,24,-320/9,392/9,-272/5,968/15,-7904/105,600/7$. The balanced example rejects the claim that a nonzero raw term requires net radial flow.

For outward equal-energy packets of ages $t_i$ in ticks of duration $\tau$, the snapshot model is $M_k=U(c\tau)^k\sum t_i^k/n$. A common translation preserves the first unequal moment gap by the binomial theorem. Differentiating the resulting constant gap erases it. The receiver below uses ages or moments at a snapshot. The field reduction alone supplies no history decoder.

## 2. Two roads and three ways to combine them

For a list $T$ write $p_k(T)=\sum_{t\in T}t^k$. The [previous step](Eighteenth-Rung-Notes.md) crossed the two 88-event lists at a translation of 274 and cancelled common events. The result is [A and B](../../GreatWorkLean/Ladder/NineteenthRung.lean), with 150 integer ages apiece. Reflection sends $t$ to $823-t$. They agree through order 16 and

$$G=p_{17}(B)-p_{17}(A)=704209305923484341316440281841664000000.$$

For the continuous road let $C_j(x)=2T_j(x/2)$, so $C_j(2\cos\theta)=2\cos(j\theta)$ by [DLMF 18.5.1](https://dlmf.nist.gov/18.5#E1). Write

$$C=C_{17}=x^{17}-17x^{15}+119x^{13}-442x^{11}+935x^9-1122x^7+714x^5-204x^3+17x.$$

Each level strictly between −2 and 2 has 17 distinct real preimages with $-2<x<2$. Use ages $3+x$. Levels +1 and −1 give two lists of length 17 agreeing through 16, with a sum gap of 34 at 17.

Define $P(y)=\prod_{a\in A}(y-(2a-823))$ and $Q(y)=P(-y)$, both monic of degree 150. Use $s=10^{356}$. The scale 450 keeps every source level within the permitted interval since $821/450<2$. Throughout, $x$ denotes age minus 3.

| Comparison | Left equation | Right equation | First different power |
|---|---|---|---:|
| Direct | $P(450C(x))=0$ | $Q(450C(x))=0$ | 289 |
| Interchanged | $C(P(450x)/s)=1$ | $C(Q(450x)/s)=-1$ | 17 |
| Shared inner map | $C(P(450x)/s)=1$ | $C(P(450x)/s)=-1$ | 2,550 |

**Why the positions change.** For monic polynomials of degree $n$ with difference of degree $d$, [Newton's identities](https://mathworld.wolfram.com/Newton-GirardFormulas.html) put the first unequal power at $n-d$. Its signed sum gap equals $-(n-d)$ times the leading coefficient of the difference, using the same subtraction order. Here $\deg(P-Q)=133$ and $\operatorname{lc}(P-Q)=2^{17}G/17$.

* Direct composition multiplies both degrees by 17. The first difference is $2550-133\cdot17=289$. Divide both polynomials by $450^{150}$ to make them monic.
* For the interchanged order the leading difference comes from $P^{17}-Q^{17}$. Factoring leaves $P-Q$ times a sum of 17 monic degree-2400 terms. The lower powers of C cannot cancel this. The degree is $2533$, giving $2550-2533=17$. The monic normalization now multiplies each equation by $s^{17}/450^{2550}$.
* With shared P only the constant differs. Its normalized absolute moment gap at 2,550 is $2s^{17}/450^{2550}$.

In the first two rows the normalized first gap, right minus left, is identical. The leading coefficient acquires a factor of 17 precisely when the order loses a factor of 17.

$$\boxed{\Delta=\frac{G}{150\cdot225^{17}}=
\frac{523493944859388916571045888}{1082440341822803020477294921875}
\simeq0.0004836238309243334.}$$

The code computes the leading 579 coefficients of the direct reciprocal polynomials with integer scaling. It independently recovers power sums through 578 by Newton recurrence. This avoids floating-point subtraction between enormous, nearly equal sums.

### Real roots and direction

The direct roots use the 17 angles $(\arccos(y/900)+2\pi j)/17$ for each centered integer $y=2a-823$. The angular guesses only seed exact integer sign brackets. For the other two rows use endpoints −823 and 823 plus the 149 successive midpoints of the zeros of P. The signs of P alternate with $|P|>2s$ at all 151 pivots. Thus each of the 17 levels has one root in each of 150 disjoint intervals by continuity and degree. Reflection supplies Q. All five records have 2,550 distinct ages in $(1,5)$ and the exported bounds have width at most $4\times10^{-170}$ ticks.

Reflection exchanges the direct templates exactly. Unknown direction destroys identification there, even with all the data. Reflecting the right interchanged record gives the right shared record. If direction is unknown, the harder control comparison survives. Even powers are unchanged by reflection and separate the controls at 2,550.

## 3. Two independent ways to read 289

Average $C_k$ over one complete preimage set of $2\cos\phi$. Summing the 17 equally spaced complex phases kills every frequency except multiples of 17. At $k=17m$ the average equals $C_m(2\cos\phi)$. The surviving source sequence first differs at 17, so the first nested harmonic is 289. Since the positive-degree $C_k$ are monic, the first different ordinary power has the same index and gap.

The [shared Lean module](../../GreatWorkLean/Ladder/FoldComposition.lean) proves the composition degree identity, the cosine composition using the repository's Niven bridge, and the finite geometric sum given the phase order. The [rung module](../../GreatWorkLean/Ladder/NineteenthRung.lean) checks the scaled integer mode sequence and the general first-index multiplication rule for a sparse sequence. Connecting all the real preimages to those abstract inputs remains a written argument.

The receiver uses the same map twice. Unlike 16, 17 is prime, so a polynomial of degree 17 cannot factor by composition into two polynomials of smaller positive degrees greater than one.

| Input | Distinct labels or values used | First unequal order |
|---|---|---:|
| Centered ages | 2,550 per side | 289 |
| Apply C once | 150 source levels with 17 copies each | 17 |
| Apply C twice | Compare the two means | 1 |

Assume complete records, known direction and scale, an unknown offset, and per-reading absolute error at most $\epsilon$. Subtract the sample mean and clip to $[-2,2]$. Each centered error is at most $2\epsilon$. The derivative formula $C_j'(2\cos\theta)=j\sin(j\theta)/\sin\theta$ gives $|C_j'|\le j^2$ including the endpoints by continuity.

1. Recover the source label by rounding $(450C(x)+823)/2$. A sufficient bound is $\epsilon<1/(900\cdot289)\simeq3.845\times10^{-6}$ ticks.
2. The mean of $C(C(x))=C_{289}(x)$ is $-\Delta/2$ for A and $+\Delta/2$ for B. Its sign suffices if $\epsilon<\Delta/(4\cdot289^2)\simeq1.448\times10^{-9}$ ticks.

The [independent integer receiver](../../scripts/ladder/receiver_nineteenth.py) recovered all 17 copies of every label at a million bins per tick. At a billion bins per tick it measured means of approximately $\mp0.000241807913512$. These bounds protect particular decoders. The full template comparison below is considerably more tolerant.

## 4. Two clocks, three flashes and the three maps

For the **integer records** take both phases from the same event on synchronized clocks. Each clock individually must have equal histograms under A and B. The first pair in increasing maximum period that is injective on the 300 ages and achieves the best possible translated overlap is **29 and 30**. The joint period is 870. For comparison, the previous 23 and 24 clock pair has 18 shared readings counted with multiplicity. The scan checks every pair of individually blind periods up to 30. Wrapping cannot reduce the maximum unwrapped overlap of 72, attained by shifting B by −27.

For equal priors, sample uniformly without replacement and use either a known offset or one uniformly hidden offset per batch. Subtract the first reading to remove the offset in the latter experiment. If two outcome tables of size $n$ have cells $a_i,b_i$, optimal accuracy is $1-\sum_i\min(a_i,b_i)/(2n)$. Each three-event table includes $150\cdot149\cdot148=3,307,800$ ordered triples.

| Clocks | Calibrated single | Hidden pair | Hidden triple | Largest shifted overlap |
|---|---:|---:|---:|---:|
| 19, 23 | 68/75 | 1/2 | 147849/275650 | 88 |
| 23, 24 | 47/50 | 1/2 | 3040/5513 | 82 |
| 29, 30 | 1 | 1/2 | 321563/551300 | 72 |

For the last pair, **390, 396, 409** realizes gaps $(6,19)$ from the first event once in A and never in B, even modulo 870. Its mirror has gaps $(13,19)$ and exchanges the counts. The three separate directed delays 6, 13 and 19 occur 20, 27 and 27 times on each side. A single revealing triple coexists with only about 58.33% accuracy for a uniformly sampled triple on these integer records. Reversing the pair order negates a single delay, which explains the pair blindness under reflection.

**A general third-order measurement.** For independent samples with replacement, $2X-Y-Z$ removes any common offset. Expand its seventeenth power. Every mixed term uses only moments through 16, so the expectation gap is $(2^{17}-2)G/150$. The analogous gap for $X-Y$ is zero. This population expectation, a randomly chosen triple without replacement, and the exact three-age test on the direct records are different experiments.

### Winding, phase and projection

* **Winding.** The joint path $\Gamma(t)=(e^{2\pi it/29},e^{2\pi it/30})$ completes 30 and 29 turns in 870 ticks. The [Schauberger reference](https://patents.google.com/patent/GB415280A/en) motivates the winding analogy.
* **Phase.** Use $Z_h=150^{-1}\sum_t e^{2\pi iht/870}$. The [bispectrum](https://arxiv.org/abs/1705.00641) $D=Z_{120}Z_{406}\overline{Z_{526}}$ is invariant under a common offset because $120+406=526$. These are the fourth harmonic of one clock and the fourteenth of the other, with their sum. The [Tesla reference](https://patents.google.com/patent/US381968A/en) motivates coordinated phase.
* **Projection.** Each separate clock histogram loses the distinction. The joint phase relation restores it. The [Tenen reference](https://www.meru.org/Gestures/Alphachart.html) motivates the projection analogy. No physical or symbolic equivalence with any of the three references is inferred.

Rung 18's individually symmetric histories made the imaginary part vanish. Now reflection interchanges the histories and conjugates D. The real part is about $0.000192072400296$ on both sides. The imaginary parts are $+0.000663628128471$ for A and its negative for B. The two marginal harmonic sums alone are identical. The cross term carries the distinction. This choice was selected on the known templates and has no claim of optimality over frequencies or unseen records.

**Sharp replacement count for this sign test.** In a complete record each corrupted event moves each unnormalized harmonic sum by at most 2. With two replacements, the three disks of radius 4 around the original sums subtend half-angles at most 0.28, 0.61 and 0.19 radians. The [interval calculation](../../scripts/ladder/phase_nineteenth.py) checks $|150Z_h|^2\sin^2(\alpha_h)>16$ and that D is more than 1.28 radians from the real axis. The sum 1.08 is smaller, protecting the sign even under arbitrary replacement phases. With three replacements, change 638, 130 and 565 in A to three copies of residue 851. The imaginary part becomes approximately $-0.0000664314225613$. The reflected corruption works for B. This example permits repeated replacement values.

## 5. How many events are needed?

Allow unknown translation with known time direction and scale. Suppose any $k$ different genuine events may be supplied, of which up to $e$ are replaced. Compare to every translated subset of either template. If $b$ is the maximum exact overlap then ambiguity requires $k-2e\le b$, since at most $2e$ readings are suspect between two explanations. With unrestricted substitutions the bound is attainable by retaining the common portion at a maximizing shift and splitting the rest between the two templates.

| Record | $b$ | Any clean sample sufficient | Guaranteed replacements with full record |
|---|---:|---:|---:|
| Integer, 29 and 30 clocks | 72 | 73 | 38 |
| Direct real ages | 2 | 3 | 1,273 |
| Interchanged real ages | 1 | 2 | 1,274 |
| Shared real ages | 1 | 2 | 1,274 |

For example, shifting B by −27 produces 72 common integer events. A record made of those 72, plus 39 exclusive to A and 39 exclusive to shifted B, fits either side at 39 replacements. This is the first failure of full matching. The one bispectral sign uses much less of the data.

**Why any three direct ages work.** In centered coordinates the right template is the negative of the left. The cross-differences are therefore sums $x_i+x_j$ of two left entries. Off-diagonal pairs occur twice by swapping indices. The program proves disjoint interval bounds for all $2550\cdot2551/2=3,252,525$ unordered sums, including the diagonal. No third pairing can give the same translation. Two ages can always be reflected and swapped. For each control the program separates all 6,502,500 ordered cross-differences. These are finite certificates for the selected inputs.

## 6. Timing errors and an exact threshold for the whole record

Use no substitutions here. Suppose two paired lists $a_i,b_i$ can each be within $\epsilon$ of the same observation after an unknown shift. Put $d_i=a_i-b_i$. A shift $t$ must have $|d_i-t|\le2\epsilon$ for each i. Conversely choose $t=(\max d_i+\min d_i)/2$ and observations midway between $a_i$ and $b_i+t$. Thus ambiguity first occurs at

$$\boxed{\epsilon_*=\frac{\max_i d_i-\min_i d_i}{4}.}$$

Lean proves this equivalence for a fixed pairing with attained extrema. For two complete unordered lists on a line, sort each increasingly. If two matches cross, uncrossing cannot increase the largest absolute distance. Indeed if $a\le a'$ and $b\le b'$ have both crossed distances at most R, then $b'-R\le a\le a'\le b+R$, so both sorted matches also have distance at most R. Applying this at any shift proves the sorted pairing suffices. The clock direction must be fixed.

| Real templates on an unwrapped line | First ambiguity for the smallest identifying sample | First ambiguity for the full record |
|---|---:|---:|
| Direct | $3.18023128816\times10^{-14}$ for 3 | $0.00366047308104$ |
| Interchanged | $1.13926791\times10^{-136}$ for 2 | $0.0444444444444$ |
| Shared | $1.13926791\times10^{-136}$ for 2 | $1.076481726\times10^{-7}$ |

The independent verifier also finds 10 ticks for the complete unwrapped integer pair. All decimals above approximate the threshold itself. Strictly below the true threshold classification is guaranteed. Equality permits ambiguity.

For three direct matches one needs at least two distinct unordered sums. The minimum spacing is bounded from below by the interval scan, and the upper witness uses disjoint zero-based pairs $(474,2414)$ and $(464,2518)$. Take both orders of one and one order of the other. Their span divided by four is attainable. For the two-event controls the closest cross-differences likewise admit distinct row and column indices. The bounds on each threshold differ by at most $4\times10^{-170}$ ticks.

The full direct tolerance exceeds the weakest three-event tolerance by about **115 billion**. Even a complete record classifier using only the final mean has a much smaller sufficient guarantee. The number of moments required and robustness to noise measure different properties.

## 7. Does an equal-weight real history explain a 50/50 mixture?

The target draws individual ages from the two records with equal probability. Ask whether a single list of the **original size** with equal weights can have its first $k$ moments. Changing the size or allowing arbitrary weights changes the question.

| Mixture | Agreement achieved through | First impossible order |
|---|---:|---:|
| Continuous levels ±1, 17 ages | 33 | 34 |
| Integer sources, 150 real candidate ages | 39 | Between 40 and 43 |
| Direct, 2,550 real candidate ages | 679 | Between 680 and 747 |
| Shared inner map, 2,550 ages | 5,099 | 5,100 |

**The midpoint trap.** For reciprocal monic polynomials $A_*,B_*$ with constant 1 put $M_*=(A_*+B_*)/2$ and $D_*=(A_*-B_*)/2$. The formal series for the mean log minus the log of the midpoint is $\tfrac12\log(1-(D_*/M_*)^2)$. If the first difference is at h, the first nonzero term here occurs at $2h$. The coefficients of a reciprocal log are $-p_k/k$. The arithmetic midpoint consequently fails at twice the original order.

For both level comparisons with shared inner maps, setting the outer level to zero yields a fully real midpoint. Since the first n power sums uniquely determine a monic polynomial of degree n, the failures at 34 and 5,100 then exclude every candidate of that size. For the integer sources the midpoint $(P+Q)/2$ has only 80 real roots by exact isolation, all in $(-900,900)$. Its direct composition has only 1,360 real roots. The direct midpoint fails at 578, but a different real completion reaches 679. A failure of one polynomial completion can be very misleading.

**Real lower witness.** Work in centered coordinates $y=2t-823$. The mixture is symmetric. The function named witness in the program fixes 56 distinct positive rational nodes, subtracts their contributions from the first 19 target even sums for the positive half, and reconstructs a degree-19 polynomial in the squared coordinate by Newton recurrence. Integer-scaled rational sign brackets certify 19 further positive roots, all separate from the fixed nodes. Include both signs of every node. This gives 150 real ages on transformation back, matching through 39. All levels are strictly admissible. Taking 17 preimages per node carries agreement through $17\cdot40-1=679$ by the harmonic sum.

**Upper certificates.** Let $H=450C,\ z=1999368352/10^9,\ a=H(z)$. Let $r(y)$ be the product of the 21 factors $1000y-j$ listed in the program's cert function, normalized so $r(a)=1$. Every factor is positive and increasing for $y\ge a$. For a proposed 150-event list the prescribed unnormalized sum for $r^2$ is $s_0\simeq0.997844481949$, while the sum for $(y-a)r^2$ is $s_1\simeq0.001031174512$. The second forces a node above a, which alone contributes at least one to the first. Exact rational inequalities certify exclusion by order 43.

For the direct case use the polynomial

$$g(x)=r(H(x))\,\frac{H(x)-H(z)}{(x-z)H'(z)}.$$

Its degree is $21\cdot17+16=373$ and positive derivatives of H at z give $g(x)\ge1$ above z. Summing over the roots of $H(x)-y$ via its logarithmic derivative gives the targets for $g^2$ and $(x-z)g^2$ as

$$s_0+s_1H''(z)/H'(z)^2\simeq0.997844879253,\qquad
s_1/H'(z)\simeq8.17468975\times10^{-9}.$$

Indeed $\sum 1/(x_i-z)=H'(z)/(y-a)$ and $\sum 1/(x_i-z)^2=H'(z)^2/(y-a)^2+H''(z)/(y-a)$. Substitution cancels the denominators. The same contradiction now excludes every candidate by order 747. The ranges in the table are genuine gaps in these certificates.

## 8. Reproduction and the next prediction

Run the commands from [the ladder index](README.md). The optional age export writes 13,084 enclosures at 170 decimal places. Preserve the columns as text. Indices start at zero. The main run uses SymPy, NumPy and mpmath. The receiver uses only the Python standard library. The phase calculation uses mpmath intervals separately. Floating guesses are used to locate roots, with exact endpoint comparisons to certify the reported brackets. The phase bounds use interval arithmetic outside Lean.

For a successor form A together with B shifted by 506, versus B together with A shifted by 506, and cancel shared events with multiplicity. There are **252 distinct integer ages per side**. The first 17 sums agree and the eighteenth difference is $18\cdot506G$. The program prints both lists. Composing with a common degree-18 Chebyshev map at an admissible scale predicts $252\cdot18=4536$ ages per side and the first difference at **324**. This is a forecast for that construction.

[FORMAL] The 31 named rung statements and seven shared lemmas were checked with Lean 4.36.0. The proof inventory and open tasks are in [Lean-review.md](Lean-review.md). The exact arithmetic and simulations describe constructed records. No physical receiver, astronomical event or universal law connecting these powers to accessible history was tested.
