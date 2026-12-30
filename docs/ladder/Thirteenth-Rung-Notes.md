# Thirteenth rung | Two mirror pairs, three flashes and clock errors

## 1. What the field calculation says

[CHOSEN] Use a fixed spatial origin and frame, smooth source-free Maxwell evolution in flat spacetime on the propagation interval, sufficient decay to drop all weighted surface terms, and valid differentiation under the integral. A source, finite detector or material boundary can change the equations. Put $r=|\mathbf x|$, $U=\int u\,d^3x$, $m_{\rm eq}=U/c^2$, and define

$$M_n=\int r^n u\,d^3x,\quad R_n=\epsilon_0\int r^n(E_r^2+c^2B_r^2)\,d^3x,\quad
F=M_1'=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x.$$

The input is the conserved trace-free [Maxwell energy-momentum tensor, Pope, equations 4.110–4.113](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77). With momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$, the spatial trace is $u$. Use $\partial_tu=-\partial_i S_i$ and $\partial_tS_i=-c^2\partial_j\Pi_{ij}$. Integrating by parts twice gives $M_n''=c^2\int\Pi_{ij}\partial_i\partial_j r^n\,d^3x$. Contract $nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_ix_j$ with $\Pi$ to obtain

$$M_n''=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$

In particular $M_{11}''=c^2(110M_9-99R_9)$. Denote the order-$j$ time derivatives of $M_j$ and $R_j$ by $q_j$ and $d_j$. The same recurrence acts on $q_n$ with $q_1=F$. The successive coefficient pairs are (110,99), (72,63), (42,35), (20,15), (6,3). Substitute and divide by $11!$.

$$\boxed{L_{11}=\frac{q_{11}}{39916800}+
\frac{c^2d_9}{403200}+\frac{c^4d_7}{5760}+
\frac{c^6d_5}{144}+\frac{c^8d_3}{8}+\frac{c^{10}d_1}{2}=c^{10}F.}$$

The pointwise inequality $|\mathbf S|\le cu$ follows from the cross product bound and $2c|E||B|\le |E|^2+c^2|B|^2$. Thus $|L_{11}|\le Uc^{11}=m_{\rm eq}c^{13}$. Positive equality requires outward radial flow at the local speed bound wherever there is energy, up to null sets. For $U>0$, $L_{11}/(cL_{10})=F/(cU)$. Reversing the magnetic field at a fixed time reverses the flow. Reflection of the age list is a separate operation. All four histories here can be purely outgoing.

Units are $\mathrm{J\,m^{11}/s^{11}}$. The energy relation is still $U=m_{\rm eq}c^2$. Successive corrected even orders measure scaled energy and odd orders measure scaled radial flow.

For a straight ray $r^2=b^2+c^2t^2$, $b>0$ and $v=\dot r/c$,

$$\frac{(r^{11})^{(11)}}{11!c^{11}}=g(v)=
\frac{693v-1155v^3+1386v^5-990v^7+385v^9-63v^{11}}{256}.$$

Direct differentiation gives $g'(v)=693(1-v^2)^5/256$ and $g(1/2)=488293/524288$. The raw ray response differs from the corrected flow response $v$.

### Direct electromagnetic tests

[OBSERVED] Use $c=\epsilon_0=1$, $\mathbf v=(-y,x,0)e^{-r^2/2}$ and $\mathbf E_0=\mathbf v$. The independent symbolic calculation verifies both divergences, iterates the two Maxwell curls, differentiates quadratic products through order eleven and integrates Gaussian monomials at time zero. The direct flux is computed from $\mathbf E_0\times\mathbf B_0$. Every entry below is divided by $\pi$.

| Initial B | Raw | R1 | R3 | R5 | R7 | R9 | Sum and direct F |
|---|---:|---:|---:|---:|---:|---:|---:|
| curl of r²v | 152/5 | −16/3 | 24 | −320/9 | 392/9 | −272/5 | 8/3 |
| reversed | −152/5 | 16/3 | −24 | 320/9 | −392/9 | 272/5 | −8/3 |
| zero | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| curl of v | 8/5 | −8/3 | 32/3 | −88/9 | 64/9 | −104/15 | 0 |

## 2. Two roads at order eleven

**Integer road.** G = (6, 7, 134, 183, 203, 243, 328, 416, 417, 494, 616, 621, 622, 704, 817, 829). J = (1, 13, 126, 208, 209, 214, 336, 413, 414, 502, 587, 627, 647, 696, 823, 824). The previous construction shifted the two size-ten histories by 202, crossed them and cancelled common terms. Here $J=830-G$ as unordered lists. Both have mean 415. Their first ten power sums match. The centered eleventh sums are $\pm63185599737084981252096000$, G positive. Divide by 16 for normalized moments. The normalized gap is 7898199967135622656512000.

**Continuous road.** With $T_{11}$ the Chebyshev polynomial, define
$$H(x)=2T_{11}(x/2)=x^{11}-11x^9+44x^7-77x^5+55x^3-11x.$$
The histories consist of ages $3+x$ from $H(x)=+1$ and $H(x)=-1$. Each equation has eleven distinct real roots in $(-2,2)$ by exact polynomial root counting. Oddness exchanges the two lists by $a\mapsto6-a$. Newton sums and companion matrix traces give centered eleventh sums $+11,-11$ and normalized moments $+1,-1$. The raw sums are 101618264 and 101618242. This is a real-age construction, with no claim of an ideal size-eleven integer solution.

For either road let $\Delta$ denote first history minus second. With common tick duration $\tau$ and equal-energy outward point packets of total energy $U$,
$$\Delta M_{11}=U(c\tau)^{11}\Delta\mu_{11}.$$
Every lower term of the shifted binomial expansion cancels. The signal difference is constant and its first derivative already vanishes. The eleventh derivative gives the same ideal outward flow for both histories.

[CHOSEN] For one raw reading of known time and scale, with bounded relative error $\eta$, the candidate intervals are disjoint exactly if $\eta<|p-q|/(p+q)$ for positive raw sums $p,q$. The initial thresholds are 0.2318823 ppm and 0.1082483 ppm. Both fail the old one-ppm guarantee from the start, and as both lists age the denominator grows.

## 3. Information in relative readings

Assume equal priors. Draw uniformly from one fixed history. Declare whether event identities are distinct. A common uniform offset is held fixed per batch when the zero is hidden. Increasing time has a known direction unless stated otherwise. The two synchronized clocks read the same event. For integer ticks their paired phase is equivalent to a residue modulo their least common multiple. Exact continuous readings modulo 7 and 9 likewise identify the joint phase modulo 63, since two indistinguishable inputs differ by a multiple of both periods.

One uniformly shifted phase is uniform. Two samples preserve only the signed gap. Reflection negates the gap and exchangeability makes both signs equally distributed, also when sampling without replacement. Thus neither one nor two readings identify these mirror histories above chance with a uniform unknown zero. The same argument holds for full unwrapped differences. A triple retains the ordered pair of differences from a shared anchor. If counter direction is also equally likely to be reversed, independent of the history, reflection followed by translation makes the two observation laws identical for any number of observations.

For independent uniform full timestamps $X,Y,Z$, $W=2X-Y-Z$ cancels any additive offset. Both mirror pairs have vanishing odd centered moments below 11 because of reflection and agreement. Every mixed term in the centered multinomial expansion of $W^{11}$ contains at least one such factor. Therefore
$$\mathbb E[W^{11}]=(2^{11}-2)\mu_{11}=2046\mu_{11}.$$
The difference is 16159717132759483955223552000 on the integer road and 4092 on the continuous road. This expectation is for unwrapped timestamps with replacement. Its multiplier rescales the statistic. It is not an information gain in bits.

### Integer clocks

For two histograms $a,b$ of the same size $N$, optimum identification accuracy is $1-\sum_r\min(a_r,b_r)/(2N)$. With unknown zero use the histograms of the two relative phases of triples. All 4096 ordered triples per side with replacement and 3360 without replacement were enumerated for each clock pair.

| Periods | Calibrated one | Hidden zero, three draws with replacement | Hidden zero, three distinct | Worst overlap B |
|---|---:|---:|---:|---:|
| 2 and 7 | 3/4 | 1/2 | 1/2 | 16 |
| 7 and 9 | 15/16 | 343/512 | 99/140 | 8 |
| 8 and 9 | 1 | 2753/4096 | 159/224 | 9 |
| 9 and 10 | 1 | 761/1024 | 223/280 | 6 |

At 7 and 9 the only common phases are 13 and 61, once each in both histories. The one-draw information is 0.875 bits. Each of 7, 8, 9 and 10 alone has identical phase counts across G and J. At period 14 a shift of 7 aligns both entire records. At 90 the maximum overlap equals the best possible for a repeating clock on this pair, since six events already match after a common translation of the full timestamps and reducing modulo a period preserves these matches.

Write $T(i,j)=\sum_r h_rh_{r+i}h_{r+j}$ for the cyclic histogram $h$ at period 63. The old consecutive test gives $T(1,2)=3$ in both. The ordered counts $(T(1,4),T(3,4))$ are (5,2) in G and (2,5) in J. More sharply, $(T(5,8),T(3,8))$ are (3,0) and (0,3). For example ages 6,704,203 in G have residues 6,11,14. A shift preserves their successive gaps 5 then 3. Reflection swaps the two gaps. This is a decisive witness when present, not a guarantee for an arbitrary triple.

### Continuous clocks and timing error

All ages lie between 1 and 5, so even one calibrated exact 7- or 9-tick clock can distinguish the histories. The two-clock synergy of the integer case does not transfer. No pair of plus ages sums to 6, as checked by rational interval isolation. For the hidden-zero experiment write the plus ages as $a_i$ and the minus ages as $6-a_i$. A match after a relative shift $d$ requires $a_i+a_j=6+d$ modulo 63. The 66 unordered sums with repeated indices allowed have mutually disjoint rational isolating intervals. They span less than 8 ticks, so no new equality arises modulo 63. An off-diagonal sum permits two matches by swapping its indices. A diagonal permits only one. Thus the maximum is exactly two and any three distinct exact events suffice, even as an unordered set. With replacement the all-distinct case identifies the side. Repeat cases contain at most one oriented gap. Accuracy is $1-(11^3-11\cdot10\cdot9)/(2\cdot11^3)=211/242$.

For bounded phase jitter of at most $\epsilon$ per event, each competing explanation can move a reading by $\epsilon$. Three matched entries would need their pair sums to fit into a span of $4\epsilon$. The smallest spacing of distinct sums is $\delta\approx0.002118826978694069245$ ticks. The closest pair is $a_5+a_{10}$ and $2a_7$ in one-based increasing order. Thus $\epsilon<\delta/4\approx0.00052970674467351731$ suffices. The bound is sharp. Use both ordered matches from the off-diagonal sum and the separate diagonal match. Align at the midpoint of the two sums, then put each observed phase halfway between the rival predictions. Both explanations fit at equality.

For quantization, round each age to the nearest multiple of $1/q$ on a fixed zero-anchored grid. If the origin is then hidden, allow a common integer-bin shift. A fractional offset before rounding is a different model. Rational root intervals certify all rounding decisions. At $q=2$ both sorted lists in bin numbers are (2,2,3,4,5,6,7,8,9,10,10). At $q=1$ the calibrated accuracy is 6/11. These two nearest-rounding partitions are not nested. A finer measurement preserving the earlier bin label cannot lose information. At $q=16$ calibrated accuracy reaches 1 but six entries can still match under a shift. At $q=512$ the maximum is back to two.

## 4. Error correction

Let $B$ be the maximum multiset overlap over all relative offsets. Given $k$ distinct underlying events, keep phase multiplicities. Allow $e$ arbitrary substitutions of entire paired readings. Two explanations would have at least $k-2e$ common genuine entries. Thus $k>B+2e$ guarantees the correct history. At equality take $B$ shared entries at a maximizing shift and $e$ extra entries from the unmatched remainder of each history. Each explanation can change $e$ readings to fit this record. The program constructs the integer boundary examples. No insertions or independent resets are included.

For 7 and 9, the four maximizing shifts are 34,52,56,57. At 57 the shared multiset is 7,11,13,14,54,55,57,61. Nine clean event identities suffice. A full sixteen-event record tolerates three arbitrary substitutions. For 9 and 10 these numbers become seven and four. For exact continuous phases they are three and four out of eleven. These are identification bounds. They do not recover missing event labels or the original offset.

## 5. When the mixture test breaks

The mixture draws individual ages equally from the two lists. The comparison class consists of a single real-age list with the same number of equally weighted events as one side. This differs from the clock experiment, which holds the side fixed across a batch.

**Continuous road.** In the family $H(x)-K$ the normalized centered moments first depend on $K$ at order 11 with slope one. Multiplying the root identity by powers of $x$ and averaging gives a recurrence containing $K\mu_{j-11}$. The first quadratic contribution is $K^2$ at order 22. The pure $K=0$ history has eleven real ages. The equal mixture of the sides $K=\pm1$ matches it through 21 and exceeds its normalized 22nd moment by exactly 1. Exact traces and Newton sums check this directly.

**Integer road.** Let $P,Q$ be the monic centered root polynomials of G and J and $M=(P+Q)/2$. Since $P-Q$ has degree five, the normalized reversed polynomials $p(t)=t^{16}P(1/t)$ and $q(t)=t^{16}Q(1/t)$ first differ at order 11. The difference between $\log((p+q)/2)$ and $(\log p+\log q)/2$ starts at order 22 by squaring the relative difference. The coefficients of $\log p$ are minus the power sums divided by the order, by expanding each $\log(1-x_i t)$. Therefore the formal midpoint reproduces the mixture through order 21. The script also verifies the sums directly.

However $M$ is even with constant term $-2247896357112596853504847504195584$. An even monic degree-16 polynomial with sixteen real roots would have eight opposite pairs and a nonnegative constant. Exact root counting gives only fourteen real roots. Newton's identities uniquely fix the polynomial from the first sixteen sums, ruling out every single sixteen-event real list at order 16. To check sharpness, replace the constant by $10^{33}$. This preserves the first fifteen sums. Exact root counting gives sixteen distinct roots in $(-415,415)$, all positive ages after restoring 415. Thus the first exclusion is genuinely **16**. If the candidate ages must also be integers, that is a stricter problem.

## 6. Inputs for the next rung

The integer pair below is the [Chen size-twelve solution](https://mathworld.wolfram.com/Prouhet-Tarry-EscottProblem.html) translated by one tick.

- U = (1,12,25,66,91,130,174,213,238,279,292,303)
- V = (4,6,31,58,105,117,187,199,246,273,298,300)

Both have mean 152, match through 11 and differ by 809283534716112648192000 at order 12, U minus V. For continuous ages take $3+x$ from $2T_{12}(x/2)=\pm1$. Both have twelve real roots in $(-2,2)$ before shifting. The twelfth raw sum difference is 24. Each new list on both roads is reflection-symmetric.

## Reproduction

Run **lean ThirteenthRung.lean** under Lean 4.36.0 and **python -B check_thirteenth.py** under Python 3.12 with SymPy 1.14.0, assertions enabled. Each file stands alone.

[FORMAL] The Lean file checks 25 algebraic implications and finite examples, including the correction substitution, integer counts, overlap maxima and the integer successor. The Maxwell equations are supplied inputs. Real-root isolation, probability calculations, the general overlap argument, jitter proof and mixture reasoning are outside Lean. Computations use exact integers, rational enclosures and symbolic identities, with decimal presentation and numerical logarithms for information values. No physical hardware was measured.
