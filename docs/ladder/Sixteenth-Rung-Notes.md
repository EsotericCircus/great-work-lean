# Sixteenth rung | A fourteenth spatial moment and 448-event histories

## Main result

For the direct composition, ordinary power sums agree through 195 and first separate at **196**. The same information can be measured with a bounded cosine observable. Two distinct exact flashes identify one of these two histories even with an unknown origin and unknown counting direction. Three flashes increase the worst-case timing tolerance by a factor of about 64.82. These statements describe constructed lists with equal event weights and one fixed tick duration.

This report uses $U$ for energy in section 1 and $U,V$ as list names thereafter. All receiver tests use prescribed mathematical templates. There are no experimental measurements of a physical emitter.

## 1. Electromagnetic calculation

Fix an inertial frame and a spatial origin in flat spacetime. Assume smooth source-free Maxwell propagation over the interval used, convergent weighted integrals, differentiation under the integral and sufficient decay to remove surface terms. Sources and finite receiver boundaries need extra terms. In SI units set
$$M_n=\int r^n u\,d^3x,\quad R_j=\epsilon_0\int r^j(E_r^2+c^2B_r^2)\,d^3x,\quad U=M_0,\quad m_{\rm eq}=U/c^2.$$

The input is the conserved trace-free electromagnetic tensor, as in [Pope, Electromagnetic Theory II, chapter 4](https://people.tamu.edu/~c-pope/EM611/em611-2024-part.pdf#page=84). For momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_i E_j+c^2 B_i B_j)$ the spatial trace is $u$. Using $\partial_tu=-\partial_iS_i$ and $\partial_t S_i=-c^2\partial_j\Pi_{ij}$, integrate by parts twice. For $n\ge2$ this gives
$$M_n''=c^2\int \Pi_{ij}(nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_ix_j)\,d^3x
=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$
At $n=2$ omit the zero second Hessian term. At $n=14$ the two coefficients are 182 and 168. Put $q_j=M_j^{(j)}$, $d_j=R_j^{(j)}$. After twelve further time derivatives substitute down through $(132,120),(90,80),(56,48),(30,24),(12,8)$ and $q_2=2c^2 U$. Thus
$$\boxed{\begin{aligned}
L_{14}={}&\frac{q_{14}}{87178291200}+\frac{c^2d_{12}}{518918400}
+\frac{c^4d_{10}}{3991680}+\frac{c^6d_8}{45360}\\
&+\frac{c^8d_6}{840}+\frac{c^{10}d_4}{30}+\frac{c^{12}d_2}{3}
=Uc^{14}=m_{\rm eq}c^{16}.
\end{aligned}}$$

Even orders end at the conserved energy. Odd orders end at the signed integrated radial flux $F=M_1'=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x$. For example $cL_{13}/L_{14}=F/(cU)$ for $U>0$. The new quantity has units $\mathrm{J\,m^{14}s^{-14}}$. The energy law is still $U=m_{\rm eq}c^2$. A ray with impact parameter $b$ supplies a control since $(b^2+c^2(t-t_*)^2)^7$ has fourteenth derivative $14!c^{14}$ on either leg.

### Independent Gaussian tests

At time zero take $c=\epsilon_0=1$ and $\mathbf v=(-y,x,0)\exp(-r^2/2)$. The program checks both divergences, iterates both Maxwell curls through order 14, expands the time derivatives using the product rule and integrates the Gaussian monomials exactly. The following terms are divided by $Uc^{14}$. Each correction column includes its coefficient.

| E, B | Raw | R2 | R4 | R6 | R8 | R10 | R12 | Sum |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| v, 0 | 53/32 | 8/3 | −4 | 7/3 | −11/6 | 25/16 | −133/96 | 1 |
| zv, 0 | 459/32 | 8 | −28 | 171/5 | −55/2 | 2119/80 | −849/32 | 1 |
| curl v, 0 | −73/32 | −8/3 | 76/15 | −5 | 163/30 | −283/48 | 203/32 | 1 |
| v, curl of r²v | −107657/1312 | −856/369 | 3668/369 | −9301/369 | 37333/738 | −517225/5904 | 1625491/11808 | 1 |
| v, reversed curl | −107657/1312 | −856/369 | 3668/369 | −9301/369 | 37333/738 | −517225/5904 | 1625491/11808 | 1 |

The history calculation below is a separate inverse problem. In an ideal outward radial packet model with tick duration $\tau$, an equal-weight age list $t_i$ represents radii $c\tau t_i$ and $M_j=U(c\tau)^j\sum t_i^j/n$. A common age translation preserves the first unequal moment gap by the binomial theorem. Differentiating once in elapsed time removes this constant gap. In particular the corrected energy identity alone cannot identify a history.

## 2. Starting lists

The previous 24-tick construction produced

- U = (1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,211,213,214,223,225,226,264,270,279,289,292,322,325,343,354)
- V = (4,6,36,39,49,57,90,93,105,109,115,118,154,156,157,168,187,198,199,201,237,240,246,250,262,265,298,306,316,319,349,351).

Both are individually symmetric about 177.5. Write $p_j$ for a power sum and $\mu_j$ for a normalized central moment. The first 13 sums agree and
$$G=p_{14}(U)-p_{14}(V)=95443662950279461277171712000.$$
For independent draws with replacement, lower-order terms cancel in the difference of expectations. The difference in $\mathbb E[(X-Y)^{14}]$ is $2G/32$. In $\mathbb E[(2X-Y-Z)^{14}]$ it is $16386G/32$. A common origin cancels in both expressions. These formulas use unwrapped ages.

For the continuous road write $C_j(x)=2T_j(x/2)$, so $C_j(2\cos\theta)=2\cos j\theta$ by [DLMF 18.5.1](https://dlmf.nist.gov/18.5#E1). In particular
$$C(x)=C_{14}(x)=x^{14}-14x^{12}+77x^{10}-210x^8+294x^6-196x^4+49x^2-2.$$
The levels $C(x)=+1,-1$ give 14 distinct real roots each, and ages $3+x$ lie in $(1,5)$. Their first unequal raw power sum is the fourteenth, with gap 28. The normalized gap is 2. Every level strictly between −2 and 2 has 14 such roots by the cosine identity. This also shows $C_2(C_7(x))=C_7(C_2(x))=C(x)$.

## 3. Direct composition and an independent phase calculation

Put $P(y)=\prod_{t\in U}(y-(2t-355))$ and define $Q$ from V. Both are monic of degree 32. Their difference has degree 18, with leading coefficient $-111696355269812763826084380672000$. The Lean file proves the complete factor difference. For each integer age $t$ take all 14 solutions of $C(x)=(2t-355)/200$ with age $3+x$. The largest absolute level is 353/200. All 448 real ages in each history are distinct, positive and symmetric about 3.

The monic centered equations are
$$L(x)=200^{-32}P(200C(x)),\qquad R(x)=200^{-32}Q(200C(x)).$$
Their degree is 448. Their difference has degree $18\cdot14=252$. By [Newton–Girard](https://mathworld.wolfram.com/Newton-GirardFormulas.html), the first unequal sum of powers of the roots of two degree-$n$ monic polynomials differing at degree $d$ occurs at $n-d$. Its signed gap is $-(n-d)$ times the leading coefficient of the difference. Under a shared degree-$k$ inner polynomial with the same leading normalization, the order is multiplied by $k$. Thus the answer is $448-252=196$. Exact Newton recurrences give
$$\Delta\mu_{196}=\frac{G}{32\cdot100^{14}}=0.2982614467196233164911616.$$

**Phase check.** For each source level $2\cos\phi$ the roots are $x_j=2\cos((\phi+2\pi j)/14)$, $0\le j<14$. Averaging $C_k$ over the 14 roots gives zero unless $14$ divides $k$, by the finite geometric sum of complex phases. For $k=14m$ it gives $C_m(2\cos\phi)$. For $m<14$ the two source averages agree. At $m=14$ they differ. The $C_k$ are monic of degree $k$ for $k>0$, so the same first difference and gap hold for ordinary moments. The Lean definition folded implements this discrete rule with an integer scale $200^m$ on the surviving harmonics. Its angular derivation is in this paragraph.

### A bounded receiver

Each centered age is in $[-2,2]$. On that interval $C_{196}=C_{14}\circ C_{14}$ is bounded by 2 in absolute value. The expected scores for the full exact records are 0.31842739070927584 and 0.02016594398965249. Raw powers of $x/2$ instead have a difference of about $2.97\cdot10^{-60}$ at 196. This change of basis matters numerically.

For a complete record with no substitutions, subtract its sample mean. This cancels a common hidden shift. An unknown direction leaves the even score unchanged. If each timestamp error is at most $\epsilon$, the centered error is at most $2\epsilon$. Clip centered readings to $[-2,2]$ if necessary. The cosine identity implies $|C_n'(2\cos\theta)|=n|\sin(n\theta)/\sin\theta|\le n^2$ including endpoint limits. Hence a sufficient separation condition is
$$\epsilon < \Delta\mu_{196}/(4\cdot196^2)\simeq1.9410\cdot10^{-6}\text{ ticks}.$$
The independent integer receiver tests a fixed grid of one million bins per tick, followed by arbitrary shift and reflection. It obtains 0.318460782372373 and 0.020172650946999. It reads the exported CSV, independently verifies every endpoint sign bracket or exact age, and evaluates the recurrence with integers. The bounded-score guarantee concerns the complete record. Sparse readings require a different test.

## 4. Two clocks and three flashes

Assume one equally likely template, equal event sampling, synchronized readings of the same event and one fixed hidden offset uniformly distributed on the cycle. Take differences from the first sampled event modulo the joint period. In a histogram of equally likely outcomes with total $n$ per side the optimal accuracy is $1-\sum_i\min(a_i,b_i)/(2n)$. The 19- and 23-tick single clocks each have identical phase counts on U and V. Their joint phase specifies a residue modulo 437, giving disjoint supports for calibrated time. At a hidden origin the results are

| Uniform sample | Optimal accuracy |
|---|---:|
| Single | 1/2 |
| Two with replacement | 653/1024 |
| Two distinct | 637/992 |
| Three with replacement | 26455/32768 |
| Three distinct | 511/620 |

The individual cyclic pair counts at 18, 112 and 130 ticks are 2 each on both sides. The joint configuration $(a,a+18,a+130)$ occurs once in U at $(12,30,142)$ and never in V. Every one of the three side lengths alone is equally frequent. Their arrangement selects the history.

Among all 437 possible relative shifts the maximum overlap is 15, attained at ±27. At +27 the common ages are 33, 63, 66, 76, 132, 142, 181, 214, 225, 226, 264, 289, 292, 325, 343. These coincidences already occur without wrapping. Sixteen distinct events are necessary and sufficient for a worst-case guarantee. Both templates are internally reflection-symmetric, so reversal adds no extra ambiguity.

## 5. Interchanging the roles of the polynomials

These are two additional experiments. Write $y=200x$, $s=10^{63}$ and use ages $3+x$. Compare
- **Reversed order** using $C(P(y)/s)=+1$ against $C(Q(y)/s)=-1$.
- **Shared inner polynomial** using $C(P(y)/s)=+1$ against $C(P(y)/s)=-1$.

Both P and Q have 32 real branches covering the required levels. At the nonnegative pivots below the signs of each curve alternate, beginning positive and exceeding $2s$ in magnitude. Even symmetry supplies the negative half.

| Curve | Nonnegative pivots |
|---|---|
| P | 0,37,69,72,82,93,96,135,179,194,213,226,259,292,313,342,355 |
| Q | 0,30,42,45,83,122,131,141,157,172,208,249,267,280,313,345,355 |

The intermediate value theorem gives a root in each interval for every level in $[-2s,2s]$ and the degree exhausts the possibilities. Every template therefore has 448 real ages. The leading difference $P^{14}-Q^{14}$ has degree $13\cdot32+18=434$ because the telescoping factor has 14 monic terms of degree $13\cdot32$. All other terms in the reversed difference are of smaller degree. This gives first order $448-434=14$, with the same numerical normalized gap as the direct order 196 in the chosen units. For the shared P experiment only the constant differs. Its first distinguishing order is 448. The signs, scales and choice of shared P are modeling choices. The earlier arithmetic midpoint cannot be used as a 32-real-branch map without modification.

## 6. Timing precision, substitution errors and finite resolution

For the continuous and nested families, the age span is less than four ticks. The span of cross-history alignment differences is less than eight ticks. Even one 19-tick clock with continuous phase introduces no extra overlap from wrapping. All candidates are individually symmetric about age 3. Unknown direction is harmless in this model.

A match after a constant translation requires the same value of $a_i-b_j$ for each matched pair. We separated all 196 such differences on the continuous road and all **200,704** in each of the three 448-event comparisons. The code uses disjoint rational enclosures from real-root isolation and integer bisection, exported at 44 decimal places. The largest exact translated overlap is one, so two distinct exact times always distinguish the candidates. This is a two-template classification problem. It does not recover arbitrary unknown histories.

For $k$ distinct source events and at most $e$ substituted whole readings, the sharp guarantee is $k>b+2e$, with $b$ the maximum multiset overlap. Rival explanations would need at least $k-2e$ common genuine readings. Conversely at a maximizing shift take the common readings and distribute the remaining readings as evenly as possible between the two unmatched sets. Each side can explain the record within the allowed substitutions when $k\le b+2e$ (use just shared readings if $k\le b$). Under this model one can tolerate 8 replacements in 32 integer events, 6 in the continuous 14, or 223 in any of the full 448-event records. Identification alone is guaranteed. The individual changed values and their labels may remain unknown.

For bounded timestamp errors, rival explanations within $\epsilon$ of each received timestamp require $k$ differences with distinct row and column indices lying in a window of width $4\epsilon$. Conversely center the alignment offset on that window and choose halfway observations to attain ambiguity. A lower bound on the minimum range uses the smallest span of $k$ consecutive sorted differences, ignoring indices. The code also finds a window with distinct indices for an upper bound. Endpoints agree within $100\cdot10^{-44}$ ticks in span. Thus the per-event errors below which identification is guaranteed are approximately

| Family | Two distinct events | Three distinct events |
|---|---:|---:|
| Continuous 14 | 7.85784 × 10⁻⁵ | 3.71147 × 10⁻³ |
| Direct 448 | 4.13198005 × 10⁻¹⁰ | 2.67817669 × 10⁻⁸ |
| Reversed 448 | 1.48153 × 10⁻¹⁹ | 5.59960 × 10⁻¹⁹ |
| Shared 448 | 6.42195 × 10⁻³² | 1.87860 × 10⁻²⁰ |

All thresholds are strict. The complete log contains rational bounds and zero-based witness indices. These tolerances describe adversarial additive errors with one shared offset, fixed scale and no drift. Substitutions and bounded jitter were tested separately.

For a separate finite-resolution experiment, round each timestamp to the nearest bin on a fixed grid, then hide an integer-bin shift. Multiplicity is preserved. At one million bins per tick the maximum overlaps are 3, 117 and 282 for direct, reversed and shared respectively. They require 4, 118 and 283 clean distinct source events. Different rounding grids need not be nested. A shift applied before rounding can produce different results.

## 7. Can a blend be explained by one real history?

Compare a 50/50 mixture of individual event distributions with one equally weighted real list of the original size. Other counts or arbitrary weights change this question. If $L,R$ are degree-$n$ monic equations, put $l(t)=t^nL(1/t)$ and similarly for $r(t)$. The factorization gives $\log l=-\sum_{j\ge1}p_jt^j/j$. Since
$$\log((l+r)/2)-(\log l+\log r)/2=-\tfrac12\log(1-((l-r)/(l+r))^2),$$
the arithmetic midpoint polynomial agrees with the mixture through $2h-1$ when $h$ is the first differing moment. Its roots may be nonreal. Also, if $2h<n$, a mismatch at $2h$ alone does not exclude a different polynomial completion.

For the 14-event continuous pair the midpoint $C=0$ is real. The mixture first excludes one 14-event history at 28. In the shared 448 experiment the equation $C(P(y)/s)=0$ also has all 448 real roots. The midpoint is forced by the first 448 moments via Newton's identities and the mixture first diverges at 896. These two boundaries are sharp.

### Lower bounds for the integer and direct mixtures

The arithmetic midpoint $M=(P+Q)/2$ has only 12 real roots by exact counting. Its direct composition has 168 real roots and 280 nonreal roots. The direct formal midpoint would mimic the mixture through 391. We can do better than simply discarding that polynomial.

The script defines a monic degree-32 polynomial $H$ by keeping M through its $y^{12}$ term, retaining zero odd coefficients, and changing its six lowest even coefficients. Numerical fitting suggested the coefficients, and exact root counting and Newton sums certify them. It has 32 distinct real roots in $(-355,355)$. Their ages $(355+y)/2$ match the original mixture through 21. Using $200^{-32}H(200C(x))$ gives 448 distinct real roots and matches the direct mixture through **307**. The witness first fails at 308.

### Upper bounds from a nonnegative polynomial

A real equal-weight list cannot have a polynomial $f$ with $f(v)^2\ge1$ for every $v>a$ and both
$$\sum_i f(v_i)^2<1,\qquad \sum_i(v_i-a) f(v_i)^2>0.$$
The second inequality requires a point above the threshold. That point alone contradicts the first. The sums here are unnormalized for the candidate list, so targets use half the sum over both endpoint lists.

Set $B=200C$, $z=1.998728$ exactly and $a=B(z)$. Define
$$r(y)=\prod_{j\in J}(100y-j),\quad J=(-35119,-33691,-28752,-23915,-17775,-10887,-4233,4081,10743,17677,23845,28730,33680).$$
Every factor is positive and increasing above $a$. For the integer coordinates $f(y)=r(y)/r(a)$ the target square sum is about 0.979927424609 and the shifted sum about 0.010663961817. Both signs are checked exactly, ruling out moment agreement through order 27.

For the direct mixture use
$$g(x)=\frac{r(B(x))}{r(a)}\frac{B(x)-B(z)}{(x-z)B'(z)}.$$
The quotient is polynomial after cancellation, so $g$ has degree $13\cdot14+13=195$. Every positive-order derivative of B through 14 at $z$ is strictly positive. Taylor expansion therefore gives $g(x)\ge1$ for $x\ge z$. Applying the exact target Newton sums to $g^2$ and $(x-z)g^2$ gives approximately 0.979936802081 and $2.83622425924\cdot10^{-7}$ respectively. Hence no equal-weight real 448-event history matches the mixture through **391**.

The remaining first-exclusion ranges are **22–27** for the integer mixture and **308–391** for the direct mixture. No sharp cutoff is claimed for either. The reversed-order control tests identification and timing. Its blend cutoff is not determined here.

## 8. Flow, phase and projection as analogies

A joint clock reading has the exact representation $(e^{2\pi it/19},e^{2\pi it/23})$. With continuous $t$ it makes 23 and 19 turns respectively before returning at 437. It is a closed winding on a product of two circles. Projecting onto either coordinate loses the distinction between the two integer phase histograms. This gives three ways to describe the same data, with limited historical analogies.

- [Schauberger's water conduit](https://patents.google.com/patent/GB415280A/en) uses spiral guides for fluid motion. Winding the phase coordinates specifies no fluid dynamics.
- [Tesla's motor](https://patents.google.com/patent/US381968A/en) uses coordinated changing fields. The two clocks supply periodic phases with different periods. Their common cycle follows from coprimality.
- [Tenen's Meru chart](https://www.meru.org/Gestures/Alphachart.html) shows projections of a physical model. Here the projection effect is a verified loss of information in marginals. The calculation does not test the symbolic interpretation of those images.

## 9. Next inputs and reproducibility

Within shifts 1 through 354 on the inherited lists, minimize the size after crossing $U$ with $V+s$ and $V$ with $U+s$, cancelling common events and requiring distinct survivors. The smallest size found is 52, with first minimizing shift 150. The two lists are reflections about 252.5, agree through order 14 and differ at 15 by $15\cdot150G=214748241638128787873636352000000$ in the direction second minus first. Both lists are in the run log. $C_{15}(x)=\pm1$ gives 15 real roots each and a power-sum gap of 30. The same direct composition predicts order 225 in 780 events per side if the scale is chosen to keep all levels inside $(-2,2)$.

Run **python -B check_sixteenth.py** with Python 3.12 and SymPy 1.14.0. Add **--ages** in an empty output directory to create a fresh CSV. Run **python -B receiver_sixteenth.py** with the CSV beside it. The latter uses the standard library alone. The CSV contains 2,332 rows of age brackets (positive ticks), including each of the three reused or distinct control lists once. Import as text or arbitrary-precision decimals to preserve 44 places. Each row has a family, side, increasing rank, lower endpoint and upper endpoint.

[FORMAL] **lean SixteenthRung.lean** passed in Lean 4.36.0 with 34 statements. The audit lists the axioms of each statement. It includes conditional field algebra, polynomial factors, integer clock witnesses, degree arithmetic, sign brackets, the finite folded harmonic sequence and an integer-scaled obstruction lemma. The Maxwell integrations, angular averaging, root isolation, real-moment certificate evaluation and timing separation are outside Lean. The review text includes the source, execution logs and audit.
