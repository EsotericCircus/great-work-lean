# Fourteenth rung | Two twelve-flash histories and their composition

## 1. Field calculation and parity

[CHOSEN] Work in one frame about a fixed origin in flat spacetime, with smooth source-free Maxwell evolution on the propagation interval. Assume convergence of all weighted moments, valid differentiation under the integral and vanishing surface terms. Sources, finite apertures and material boundaries require additional terms. Put $r=|\mathbf x|$, $U=\int u\,d^3x$, $m_{\rm eq}=U/c^2$ and

$$M_n=\int r^n u\,d^3x,\quad R_n=\epsilon_0\int r^n(E_r^2+c^2B_r^2)\,d^3x,\quad
F=M_1'=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x.$$

Use [Pope, Electromagnetic Theory II, equations 4.110–4.113](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77) for the conserved trace-free tensor. Our spatial momentum flux is $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$ with spatial trace $u$. The conservation equations $\partial_tu=-\partial_iS_i$ and $\partial_tS_i=-c^2\partial_j\Pi_{ij}$ give, by integrating twice by parts,

$$M_n''=c^2\int\Pi_{ij}\partial_i\partial_jr^n\,d^3x.$$

The Hessian is $nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_ix_j$. Using $x_ix_j\Pi_{ij}=r^2[u-\epsilon_0(E_r^2+c^2B_r^2)]$ gives
$$M_n''=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$

Write $q_n=M_n^{(n)}$ and $d_j=R_j^{(j)}$. Then $q_{12}=c^2(132q_{10}-120d_{10})$. Substituting the lower coefficient pairs (90,80), (56,48), (30,24), (12,8) and finally $q_2=2c^2U$ gives

$$\boxed{L_{12}=\frac{q_{12}}{479001600}+\frac{c^2d_{10}}{3991680}+
\frac{c^4d_8}{45360}+\frac{c^6d_6}{840}+
\frac{c^8d_4}{30}+\frac{c^{10}d_2}{3}=Uc^{12}=m_{\rm eq}c^{14}.}$$

The units are $\mathrm{J\,m^{12}/s^{12}}$. Energy remains $U=m_{\rm eq}c^2$. Even corrected orders end at energy, odd ones at signed radial flow. In particular reversing the magnetic field reverses the previous rung $c^{10}F$ but leaves this result invariant. A straight ray with impact parameter $b$ gives $r^{12}=(b^2+c^2(t-t_*)^2)^6$, whose twelfth derivative divided by $12!$ is $c^{12}$ on both legs.

### Direct check at time zero

[OBSERVED] Set $c=\epsilon_0=1$ and $\mathbf v=(-y,x,0)e^{-r^2/2}$. The program checks both divergences, iterates the Maxwell curls through order 12, uses the product rule and integrates Gaussian monomials exactly. It obtains the derivatives independently of the moment recurrence. Entries below are normalized by $Uc^{12}$.

| Initial E, B | Raw | R2 | R4 | R6 | R8 | R10 | Sum |
|---|---:|---:|---:|---:|---:|---:|---:|
| v, zero | 13/48 | 8/3 | −4 | 7/3 | −11/6 | 25/16 | 1 |
| z v, zero | −195/16 | 8 | −28 | 171/5 | −55/2 | 2119/80 | 1 |
| curl v, zero | 65/16 | −8/3 | 76/15 | −5 | 163/30 | −283/48 | 1 |
| v, curl of r²v | 328289/5904 | −856/369 | 3668/369 | −9301/369 | 37333/738 | −517225/5904 | 1 |
| v, reversed curl | 328289/5904 | −856/369 | 3668/369 | −9301/369 | 37333/738 | −517225/5904 | 1 |

## 2. Two roads and the test for real ages

Both experiments use twelve equally weighted ages. Write $p_j$ for sums of powers and $\mu_j$ for normalized centered moments. Differences are first history minus second.

**Integer road.** Translate the [Chen size-twelve solution](https://mathworld.wolfram.com/Prouhet-Tarry-EscottProblem.html) by one.

- U = (1,12,25,66,91,130,174,213,238,279,292,303)
- V = (4,6,31,58,105,117,187,199,246,273,298,300)

Both have mean 152. Each is its own reflection. For $P(x)=\prod_{a\in U}(x+152-a)$ and $Q$ analogously,

$$P(x)=x^{12}-70131x^{10}+1842693003x^8-22265308138193x^6+
121604260795521096x^4-252214863172119695376x^2+96010634988373438009600,$$
$$Q(x)=P(x)+D,\qquad D=67440294559676054016000.$$

**Continuous road.** Set $C(x)=2T_{12}(x/2)=x^{12}-12x^{10}+54x^8-112x^6+105x^4-36x^2+2$. Use ages $3+x$ from $C(x)=1$ and $C(x)=-1$. The [Chebyshev cosine identity](https://dlmf.nist.gov/18.5#E1) implies twelve simple roots in $(-2,2)$ at each level strictly between −2 and 2. These two monic polynomials differ by 2. Each list is invariant under reflection about 3.

In either case the two monic polynomials differ only in the constant. Newton's identities give equal sums through 11. At degree 12 the sum gap is 12 times the constant difference. Translation leaves these first differences unchanged.

| Road | Twelfth sum gap | Normalized twelfth gap | Initial raw threshold |
|---|---:|---:|---:|
| Integer | 809283534716112648192000 | 67440294559676054016000 | 0.324212 ppm |
| Continuous | 24 | 2 | 0.0226033 ppm |

For ideal equal-energy outward point packets of total energy $U_{\rm field}$ and tick duration $\tau$, $\Delta M_{12}=U_{\rm field}(c\tau)^{12}\Delta\mu_{12}$ is constant as both lists age. The first derivative loses this difference. One raw reading at known time and scale with relative error bounded by $\eta$ guarantees separation only when $\eta<|p-q|/(p+q)$ for positive candidate sums $p,q$. Both experiments already fail the one-ppm test at elapsed time zero.

### Mixtures and the allowed age domain

For a 50/50 blend of the age distributions, compare with a single history of twelve equally weighted ages. The monic midpoint polynomials are $(P+Q)/2$ and $C$. Exact root counts are 12 for each in the centered intervals $(-152,152)$ and $(-2,2)$ respectively. Thus every midpoint age is positive. More generally, between two simple real-rooted levels of the same monic polynomial all intermediate levels have real roots. The critical points interlace each endpoint's roots by Rolle's theorem, and each adjacent monotone branch spans both levels.

If the constant term is $K$, averaging the root equation times $x^{j-12}$ gives a recurrence with term $-K\mu_{j-12}$. The first eleven moments are fixed, the twelfth has slope −1, all through 23 are affine in $K$, and degree 24 has coefficient +1 on $K^2$. Hence the first gap from the pure real midpoint is $\operatorname{Var}(K)$ at 24, namely $D^2/4$ and 1 respectively. Since the first twelve sums determine the monic polynomial, no other twelve-event history can evade that failure.

If the U/V candidate must use whole ticks, exclusion arrives earlier. The midpoint constant 129730782268211465017600 lies strictly between $360181596237^2$ and $360181596238^2$. An even monic polynomial with twelve integer roots would have six opposite pairs, making the constant a square. The first eleven moments still admit U and V. Thus order 12 is the sharp exclusion for integer ages and order 24 for arbitrary real ages. A blend draws each event from the mixed distribution. The receiver below holds one history fixed for a batch.

## 3. Two clocks and three flashes

[CHOSEN] Assume equiprobable histories and uniformly sampled events. Joint readings come from the same event on synchronized clocks. The joint phase period is their least common multiple. The time origin is either known or subject to one common uniform offset for the whole batch. The accuracy calculations distinguish replacement from sampling distinct event identities.

Reversing every reading changes neither history's law once the origin is arbitrary, since reflection about the common mean maps each list to itself. This symmetry is separate from electromagnetic time reversal. For two observed histograms of equal total count $N$, optimal accuracy is $1-\sum_r\min(a_r,b_r)/(2N)$. With hidden zero, use the histograms of differences from a common anchor. The first absolute phase is uniform and independent of those differences.

| Periods | Single, known zero | Two distinct, hidden | Three distinct, hidden | Maximum overlap B |
|---|---:|---:|---:|---:|
| 2 and 19 | 1 | 1/2 | 1/2 | 12 |
| 7 and 9 | 11/12 | 31/44 | 93/110 | 6 |
| 9 and 10 | 11/12 | 101/132 | 52/55 | 4 |
| 7 and 17 | 1 | 113/132 | 54/55 | 3 |
| 11 and 31 | 1 | 11/12 | 1 | 2 |
| 19 and 23 | 1 | 61/66 | 1 | 2 |

The 10-tick clock alone now has some information. Periods 7, 9, 19 and 23 remain individually blind. For 2 and 19 a shift of 19 aligns the entire 38-tick histograms. For 19 and 23 a shift of 6 matches phases 12 and 279. The two explanations are U ages 12 and 279, or V ages 6 and 273 shifted by 6. No alignment shares three. With independent draws allowing replacement, the 19/23 pair gives 8/9 for two draws and 47/48 for three. Among individually blind integer clock pairs, 19/23 minimizes the largest individual period for the three-event guarantee, while 11/31 minimizes the joint cycle. All periods 2 to 303 were tested. Larger periods distinguish the two age lists individually because the ages are already below the period.

An explicit 7/9 witness uses the 63-tick residue histogram $h$. Write $T(i,j)=\sum_r h_r h_{r+i}h_{r+j}$. Both histories contain gaps of 1, 2 and 3 individually. U has $T(1,3)=T(2,3)=2$ while V has zero for both. Ages 174,238,303 give residues 48,49,51. The successive gaps of 1 and 2, in either order, identify U when observed. Other triples can remain ambiguous.

For full unwrapped independent timestamps $X,Y,Z$ the lower moments cancel between histories in the multinomial expansions. Thus
$$\Delta\mathbb E[(X-Y)^{12}]=2\Delta\mu_{12},\qquad
\Delta\mathbb E[(2X-Y-Z)^{12}]=4098\Delta\mu_{12}.$$
These factors refer to differences of expectations, not information gain. Individual even moments have additional mixed terms. The formula uses independent sampling with replacement.

### Substituted readings and missing events

For $k$ distinct underlying events keep multiplicities of repeated phases. Let $B$ be the maximum multiset overlap over all relative shifts. Up to $e$ arbitrary substitutions leave the history identifiable whenever $k>B+2e$. If both explanations fit, at least $k-2e$ observed entries must be genuine under both. At equality one can take the common $B$ entries and $e$ extra unmatched entries from each history. The program constructs integer examples. This is identification of the source list, with no reconstruction of missing labels. Drift or independent clock resets are outside the model.

The complete 12-event records tolerate respectively 2, 3 and 4 substitutions for 7/9, 9/10 and 19/23. For the last pair, 3, 5, 7, 9 and 11 observed events suffice at 0, 1, 2, 3 and 4 substitutions. With five substitutions a full record can be ambiguous.

## 4. Continuous phases, jitter and rounding

The exact continuous ages lie between 1 and 5. Either exact clock of period 7 or 9 distinguishes the histories at a known origin. With joint period 63 the 144 cross differences $a_i-b_j$ span less than 8 ticks and lie in mutually disjoint rational intervals. One shift can therefore match at most one entry. Two distinct exact events suffice. With all twelve events up to five arbitrary substitutions are correctable for identification.

For bounded jitter of $\epsilon$ per event, two rival lists of $k$ readings can be compatible when some matching of their cross differences fits in a span of $4\epsilon$. The common relative shift sits at the center of that span and each rival moves readings by at most $\epsilon$ to the shared midpoints. In one dimension one may sort both subsets, since uncrossing cannot increase the worst absolute error. Near the reported thresholds no wraparound is possible across a 63-tick cycle after shifting the origin. The verifier exhausts pairs and triples of sorted subsets with outward-rounded rational interval bounds. The sharp thresholds are approximately 0.000331653914193 ticks for two distinct events and 0.003996234471857 ticks for three, with strict inequality needed for a guarantee.

For a fixed grid of $q$ bins per tick, round each age to nearest, then allow a common unknown whole-bin shift. This differs from fractional clock drift before quantization. At $q=1$ both rounded lists equal (1,1,1,2,2,3,3,4,4,5,5,5). At 256, 512 and 1024 bins the maximum overlaps are 1, 2 and 1. Nearest-bin grids need not nest. Preserving old bin labels alongside new readings would prevent losing information.

## 5. Combining the roads into 144 ages

The user's Drive README, **Universal Mass-Speed Ladder Pack (2026-12-17)**, described nesting equal-power-sum examples of sizes 3 and 7. That motivated the following composition. The calculation and checks below are independent. The Drive proof draft was not used as a verified premise.

Use the integer sets as outer levels and the continuous Chebyshev polynomial as the inner function. For every age $a$ from the chosen integer list, solve
$$C(x)=(a-152)/100,\qquad t=3+x.$$
The scale 100 was chosen to keep all levels strictly inside $(-2,2)$. Each of 12 distinct levels has 12 distinct real roots in $(-2,2)$, so the result is 144 distinct equal-weight ages in $(1,5)$ per side. The centered monic polynomials are
$$A(x)=100^{-12}P(100C(x)),\qquad B(x)=100^{-12}Q(100C(x)).$$
Their difference $B-A=D/100^{12}$ is constant. Newton sums give identical moments through 143 and
$$\Delta\mu_{144}=D/100^{12}=0.067440294559676054016.$$
The roots are generally noninteger. This is not an ideal integer solution of size 144. The degree 144 is a property of the constructed histories, unrelated to an extra power of light speed.

The verification independently constructs rational intervals for all 288 ages. All 20736 cross differences have disjoint enclosures, so $B_{\rm overlap}=1$ even with the origin and direction hidden. Two distinct exact readings identify the side. All 144 exact readings can tolerate 71 arbitrary substitutions. The closest cross differences involve distinct indices on both sides, giving a sharp two-event jitter threshold of about $1.78734643325\times10^{-8}$ ticks. If a tick is one second that is 17.87 ns. Arbitrarily many tiny errors and a few arbitrary substitutions are different error models.

The nearest-bin simulation explicitly checks rounding with rational enclosures. At 1024, 4096, 65536, one million and ten million bins per tick the maximum overlaps are 20, 7, 3, 2 and 1. The corresponding clean-event guarantees are 21, 8, 4, 3 and 2. At one bin the complete rounded records coincide.

## 6. Successors

Combine U with V shifted by 27 ticks, and V with U shifted by 27 ticks. Cancel shared entries. The results are

- A = (1,12,25,33,66,85,91,130,132,144,174,213,214,226,238,279,292,303,325,327)
- B = (4,6,28,39,52,93,105,117,118,157,187,199,201,240,246,265,298,306,319,330).

These lists reflect around 165.5. The first twelve sums agree by binomial expansion. The thirteenth gap B minus A is 284058520685355539515392000. For the second road use ages $3+x$ from $2T_{13}(x/2)=\pm1$. Each has thirteen distinct real ages, the first twelve power sums match, and the thirteenth gap is 26, plus minus negative.

## Reproduction and scope

Run **lean FourteenthRung.lean** with Lean 4.36.0 and **python -B check_fourteenth.py** with Python 3.12 and SymPy 1.14.0 with assertions on. Each file is standalone.

[FORMAL] The 26 Lean statements check algebra and finite witnesses including the derivative substitution, polynomial factors, composition difference, midpoint square bounds, clock overlaps, triple counts and integer successors. The differential equations are inputs. The analytic reasoning, root isolations, numerical experiments, statistical interpretations and general error-correction arguments are outside Lean. All results are mathematical or computational. No physical instrument or cosmological observation was used.
