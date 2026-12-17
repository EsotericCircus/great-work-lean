# The eleventh rung | Mirror histories without a time origin

## What changes sign?

There are two separate operations. Reversing a Maxwell field's evolution reverses its energy flow. Reflecting a list of ages about its mean reverses odd centered moments. Either history in this experiment can describe purely outward motion. Its age asymmetry alone says nothing about the current direction of propagation.

## 1. Electromagnetic calculation

[CHOSEN] Work in one frame, with a fixed spatial origin, smooth source-free Maxwell evolution in flat spacetime, sufficiently fast decay for all moments and boundary terms, and valid differentiation under the integral. The hypotheses apply on the propagation interval. A source, finite aperture or material boundary can add terms.

Use $r=|\mathbf x|$, energy density $u$, Poynting vector $\mathbf S$, total energy $U$ and energy equivalent $m_{\rm eq}=U/c^2$. Define
$$M_n=\int r^n u\,d^3x,\qquad R_j=\epsilon_0\int r^j(E_r^2+c^2B_r^2)\,d^3x,\qquad
F=M_1'=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x.$$

The spatial momentum flux is $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$, with spatial trace $u$. This fixes the sign relative to mechanical Maxwell stress. The inputs are $\partial_tu=-\partial_i S_i$ and $\partial_t S_i=-c^2\partial_j\Pi_{ij}$. See [C. Pope, Electromagnetic Theory II, equations 4.110–4.113](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77) for the conserved trace-free tensor.

Integrating by parts twice contracts $\Pi_{ij}$ with $n r^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_i x_j$. The radial contraction is $x_i x_j\Pi_{ij}=r^2[u-\epsilon_0(E_r^2+c^2B_r^2)]$. Thus
$$M_n''=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$

In particular $M_9''=c^2(72M_7-63R_7)$. Differentiate seven more times. Write $q_n=M_n^{(n)}$ and $d_j=R_j^{(j)}$. Then $q_9=c^2(72q_7-63d_7)$, $q_7=c^2(42q_5-35d_5)$, $q_5=c^2(20q_3-15d_3)$ and $q_3=c^2(6F-3d_1)$. Substitution gives

$$\boxed{L_9=\frac{q_9}{362880}+\frac{c^2d_7}{5760}+\frac{c^4d_5}{144}+
\frac{c^6d_3}{8}+\frac{c^8d_1}{2}=c^8F.}$$

Pointwise $|\mathbf S|\le c u$ follows from the cross product bound and $2|E|c|B|\le |E|^2+c^2|B|^2$. It follows that $|L_9|\le c^9 U=m_{\rm eq}c^{11}$. For $U>0$ this gives $L_9/(cL_8)=F/(cU)$ using $L_8=c^8U$. The upper equality requires purely outward radial flux at the local bound wherever energy is present, up to null sets. Outward ideal radial packets illustrate this limit. The units of $L_9$ are $\mathrm{J\,m^9/s^9}$. The energy law remains $U=m_{\rm eq}c^2$.

### A straight ray

Take $r^2=b^2+c^2t^2$ with $b>0$ and $v=\dot r/c$. Direct differentiation gives
$$\frac{(r^9)^{(9)}}{9!\,c^9}=
\frac{315v-420v^3+378v^5-180v^7+35v^9}{128}.$$
The derivative with respect to $v$ is $315(1-v^2)^4/128$. This odd polynomial goes from −1 to +1, has value 0 at closest approach, and reaches $59123/65536$ at $v=1/2$. It describes the raw ray derivative. The normalized corrected flow for that ray is $v$.

### Exact example fields

[OBSERVED] Use $c=\epsilon_0=1$ and $\mathbf v=(-y,x,0)e^{-r^2/2}$. Each initial electric field is $\mathbf v$. The Python program checks both divergences, iterates the Maxwell curls through order nine, applies the product rule and integrates Gaussian monomials exactly at time zero. It obtains $F$ independently from $\mathbf E\times\mathbf B$. Every entry below is divided by $\pi$. Corrections are ordered by radial index.

| Initial B | Raw | 1 | 3 | 5 | 7 | Sum and direct F |
|---|---:|---:|---:|---:|---:|---:|
| curl of r²v | −24 | −16/3 | 24 | −320/9 | 392/9 | 8/3 |
| negative of that curl | 24 | 16/3 | −24 | 320/9 | −392/9 | −8/3 |
| zero | 0 | 0 | 0 | 0 | 0 | 0 |
| curl of v | −16/3 | −8/3 | 32/3 | −88/9 | 64/9 | 0 |

## 2. Two nine-flash histories

The ages are translations of a known symmetric ideal Prouhet–Tarry–Escott solution in [Borwein, Lisoněk and Percival, section 2.6](https://www.daemonology.net/papers/pte.pdf#page=7).

- C = (2, 18, 42, 66, 113, 116, 169, 175, 199)
- D = (1, 25, 31, 84, 87, 134, 158, 182, 198)

Both have mean 100. Reflection $a\mapsto 200-a$ exchanges the histories. For $x_i=a_i-100$ the centered sums $s_j=\sum_i x_i^j$ at orders 1 through 8 are $(0,41460,0,300563268,0,2456860981380,0,21423999539892228)$. At order 9 the sums are $\pm15198412650220800$ with C positive. The normalized centered moments are $\mu_9=\pm K_0$, $K_0=1688712516691200$.

The raw ninth sums are 762638838114473226000 for C and 762608441289172784400 for D. Adding $t$ ticks to all ages gives $P(100+t)\pm9K_0$ with

$$P(w)=9w^9+1492560w^7+37870971768w^5+206376322435920w^3+192815995859030052w.$$

For nine equal-energy outward point packets of total energy $U$ and tick duration $\tau$, the excess $M_{9,C}-M_{9,D}=2K_0 U(c\tau)^9$ is constant. Even the first derivative loses that distinction. Both outward packet lists attain $L_9=Uc^9$ in the ray model. The signs of the centered moments distinguish age profiles with the same propagation direction.

[CHOSEN] Known elapsed time and energy scale, one raw reading, bounded relative error of one part per million. The two error intervals are disjoint when $P(100+t)<9K_0\,10^6$. The polynomial is strictly increasing for positive input. The crossing is at 73.10522985 ticks. This is a property of the chosen instrument, not a cosmological timescale.

## 3. Clock experiment

[CHOSEN] Sample uniformly with replacement from one fixed history. Give C and D equal prior probabilities. A period-$m$ clock records age modulo $m$, in exact integer ticks. When two clocks read the same event the pair is equivalent to a residue modulo their least common multiple. The origin is known unless explicitly randomized.

For histograms $a_r,b_r$ of nine flashes, optimal accuracy on one draw is $1-\sum_r\min(a_r,b_r)/18$. Mutual information in bits is $\sum_r\sum_{w\in\{a_r,b_r\}}(w/18)\log_2(2w/(a_r+b_r))$ with both contributions counted and zero terms omitted.

- Periods 2, 7 and 9 each have identical histograms between histories.
- The 2 and 7 pair has total overlap 5. Accuracy is $13/18$ and information is 0.2766916662 bits.
- The 7 and 9 pair yields 18 distinct residues across both lists. A single paired observation identifies the history and the exact age among the candidates. Pairing independent draws instead gives the common product of marginals.
- Period 19 is the first single clock with disjoint supports. The 7 and 9 pair is the only pair of individually blind distinct periods from 2 through 9 achieving perfect separation. This optimizes the largest individual period. Other criteria can select other clocks.

### Remove the origin

Let the clock offset be uniform over one joint cycle, independent of the history and held fixed throughout a batch. A single phase is then uniform. For two independent samples $X,Y$ only the difference $Y-X$ remains informative in principle. Reflection negates that difference. Exchangeability gives the same law for both signs. Thus both histories give identical two-draw distributions, even with the full pair of clocks.

For three independent draws, enumerate all $9^3=729$ ordered triples and compare the relative phase pairs $(Y-X,Z-X)$ modulo $m$. The first absolute phase is independent and uniform. For period 14 the optimal success probability becomes $97/162$ and information 0.0660315111 bits. For period 63 the corresponding numbers are $343/486$ and 0.3680311727 bits. A single random triple can still be ambiguous.

For the complete histogram $h$ of nine readings in a cycle define $T(i,4)=\sum_r h_r h_{r+i} h_{r+4}$ with cyclic indices. A common offset simply reindexes the sum. A reflection exchanges $T(1,4)$ and $T(3,4)$ by swapping the endpoints. These count **ordered** patterns with the middle flash one tick or three ticks after the first.

| Joint period | C counts for 1, 3 | D counts for 1, 3 |
|---|---|---|
| 14 | 6, 2 | 2, 6 |
| 63 | 1, 0 | 0, 1 |

At period 63, the three ages 175,113,116 give phases 49,50,53 for C. Ages 84,87,25 give phases 21,24,25 for D. The counts were checked at all offsets for both periods. The full histogram is enough for perfect classification even without knowing the zero. The direction in which ticks increase must remain known. An independent uniform reset for every draw destroys all relative phases.

### Recover the ninth moment with full timestamps

For independent draws $X,Y,Z$ from the same history define $W=2X-Y-Z$. This is unchanged by a common additive offset. Reflecting all ages reverses its sign. Center each draw at the common mean, which cancels. Every mixed term in the ninth power contains a variable raised to an odd power less than nine. By independence and the vanishing odd centered moments through seven, its expectation is zero. The three pure powers therefore give

$$\mathbb E[W^9]=(2^9-1-1)\mu_9=510\mu_9=\pm861243383512512000.$$

The program checks the full expectation by enumeration. More generally the factor is $2^n-2$ at odd order $n$ if every lower odd centered moment vanishes. This identity requires unwrapped ages or differences. Clock residues by themselves do not give this polynomial moment without further assumptions. Finite samples can be noisy.

## 4. Continuous family and mixing

For nine equally weighted real ages with the same first eight moments, Newton's identities fix their monic centered root polynomial except for the constant. It is $H(x)-K$ with

$$H(x)=x^9-20730x^7+139725633x^5-336534863320x^3+182883894939216x.$$

Here $H$ is odd. Summing $H(x_i)=K$ gives $\mu_9=K$. One exact age recovers $K=H(a-100)$ for a pure history under these assumptions. The graph has eight turning points. The program isolates them with rational intervals and bounds their values by interval arithmetic. The smallest absolute extremum bounds $|K|$ by about 1712643606067034.97, allowing repeated roots at the endpoints. Both chosen histories lie within the interval. Since $H(100)$ exceeds this bound and the last critical point is below 100, all nine centered roots have absolute value below 100. There are no integer critical points. Grouping the 199 possible integer offsets by equal values of $H$ gives exactly C and D.

For $j\ge9$ the normalized centered moments obey

$$\mu_j=20730\mu_{j-2}-139725633\mu_{j-4}+336534863320\mu_{j-6}
-182883894939216\mu_{j-8}+K\mu_{j-9}.$$

Through order 17 they are affine in $K$. At order 18 the last term contributes $K^2$. Thus the 50/50 mixture of the two age distributions matches the single real-root history at $K=0$ through 17 and exceeds its eighteenth moment by $K_0^2$. The script verifies this by symbolic companion-matrix traces. Drawing each flash afresh from a blend differs from choosing a fixed universe for a whole batch.

## 5. Boundary case for the next rung

Translate the first size-ten solution in [Borwein, Lisoněk and Percival, section 2.6](https://www.daemonology.net/papers/pte.pdf#page=7) by 314 ticks.

- E = (6, 7, 134, 183, 243, 385, 445, 494, 621, 622)
- F = (1, 13, 126, 214, 215, 413, 414, 502, 615, 627)

Each is individually symmetric. The first nine sums agree. The tenth sum for F exceeds that for E by 56872727036080091136000.

## Reproduction

Run **lean EleventhRung.lean** using Lean 4.36.0 and **python -B check_eleventh.py** using Python 3.12 with SymPy 1.14.0, assertions enabled. No other files are required.

[FORMAL] The standalone Lean module checks 23 algebraic implications and finite examples. These include the recurrence substitution, root and signal polynomials, clock counts at zero offset, the integer precision boundary and both power-sum witnesses. The PDE, expectation argument, real-root reasoning and information theory are outside Lean. The symbolic and enumerated tests are computational checks. No hardware or astronomical measurements were made.
