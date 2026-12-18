# Twelfth rung | Tenth spatial moment, clock phases and robust identification

## 1. Field calculation

Take a fixed frame and origin, $r=|\mathbf x|$, energy density $u$, energy flux $\mathbf S$, $U=\int u\,d^3x$ and $m_{\rm eq}=U/c^2$. This is the field energy expressed in mass units in that frame. Write

$$M_n=\int r^n u\,d^3x,\qquad R_n=\epsilon_0\int r^n(E_r^2+c^2 B_r^2)\,d^3x.$$

[CHOSEN] Assume smooth source-free Maxwell evolution in flat spacetime over the interval of interest, finite weighted moments and enough regularity and decay for differentiation under the integral and vanishing surface terms. Sources, finite apertures and boundaries require separate calculations.

The conservation laws are $\partial_t u=-\partial_i S_i$ and $\partial_t S_i=-c^2\partial_j\Pi_{ij}$, with momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$. Its spatial trace is $u$. See [Pope, Electromagnetic Theory II, equations 4.110–4.113](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77) for the conserved trace-free electromagnetic tensor.

Two integrations by parts give $M_n''=c^2\int\Pi_{ij}\partial_i\partial_j r^n\,d^3x$. The Hessian is $nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_i x_j$. Contract it with the tensor, using $x_i x_j\Pi_{ij}=r^2[u-\epsilon_0(E_r^2+c^2B_r^2)]$. This yields

$$M_n''=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$

For $n=10$ the two coefficients are 90 and 80. With $q_j=M_j^{(j)}$ and $d_j=R_j^{(j)}$, the chain is
$$q_{10}=c^2(90q_8-80d_8),\quad q_8=c^2(56q_6-48d_6),$$
$$q_6=c^2(30q_4-24d_4),\quad q_4=c^2(12q_2-8d_2),\quad q_2=2c^2U.$$

Substitute and divide by $10!$.

$$\boxed{L_{10}=\frac{q_{10}}{3628800}
+\frac{c^2d_8}{45360}+\frac{c^4d_6}{840}
+\frac{c^6d_4}{30}+\frac{c^8d_2}{3}=c^{10}U=m_{\rm eq}c^{12}.}$$

The units are $\mathrm{J\,m^{10}/s^{10}}$. The conserved energy is still $U=m_{\rm eq}c^2$. The corrected even sequence ends at $U$ and the odd sequence at $M_1'=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x$. For a straight light ray at impact parameter $b$, $(b^2+c^2(t-t_*)^2)^5$ has leading coefficient $c^{10}$, giving the same raw tenth derivative divided by $10!$ on both legs. The uncorrected derivative can behave very differently for fields.

### Independent symbolic checks

[OBSERVED] In units $c=\epsilon_0=1$ put $\mathbf v=(-y,x,0)e^{-r^2/2}$. At time zero the Python program checks both divergences, differentiates the fields by successive Maxwell curls, applies the product rule and integrates Cartesian polynomials against the Gaussian. The derivatives are obtained without the moment recurrence. Every value in the table is divided by $Uc^{10}$.

| Initial E, B | Raw | R2 term | R4 term | R6 term | R8 term | Sum |
|---|---:|---:|---:|---:|---:|---:|
| v, zero | 11/6 | 8/3 | −4 | 7/3 | −11/6 | 1 |
| z v, zero | 143/10 | 8 | −28 | 171/5 | −55/2 | 1 |
| curl v, zero | −11/6 | −8/3 | 76/15 | −5 | 163/30 | 1 |
| v, curl of r²v | −23617/738 | −856/369 | 3668/369 | −9301/369 | 37333/738 | 1 |
| v, negative of that curl | −23617/738 | −856/369 | 3668/369 | −9301/369 | 37333/738 | 1 |

## 2. Two symmetric histories

Use the size-ten solution translated by 314 from [Borwein, Lisoněk and Percival, section 2.6](https://www.daemonology.net/papers/pte.pdf#page=7).

- E = (6, 7, 134, 183, 243, 385, 445, 494, 621, 622)
- F = (1, 13, 126, 214, 215, 413, 414, 502, 615, 627)

The centered ages are $\pm(71,131,180,307,308)$ and $\pm(99,100,188,301,313)$ respectively, using both signs on each magnitude. Both histories are individually symmetric. All odd centered moments vanish. The centered power sums at orders 2, 4, 6 and 8 agree at 487430, 38503448198, 3460188595985990 and 322160072270221644038. The centered tenth sums are 30313074827182575330110150 and 30369947554218655421246150.

Throughout, $\Delta$ means F minus E. The sum gap is 56872727036080091136000. Dividing by ten gives the normalized moment gap $\Delta\mu_{10}=5687272703608009113600$. For ten equal-energy ideal radial packets of total energy $U$ and tick duration $\tau$,

$$\Delta M_{10}=U(c\tau)^{10}\Delta\mu_{10}.$$

The difference stays constant when both histories age together. All lower powers cancel in the binomial expansion. One time derivative removes the distinction, while both histories give the same corrected tenth derivative.

For $s=314+t$ at elapsed tick $t$, the raw sums equal $P(s)\mp28436363518040045568000$ with E taking the minus sign and

$$P(s)=10s^{10}+21934350s^8+8085724121580s^6+726639605157057900s^4+
14497203252159973981710s^2+30341511190700615375678150.$$

[CHOSEN] One raw reading at known time and scale has bounded relative error of one part per million. The intervals separate exactly when $10^{-6}P(s)<28436363518040045568000$. Monotonicity gives a crossover at 26.9098413891 elapsed ticks. This threshold applies only to this measurement model.

## 3. Parity and relative timestamps

Let $X,Y,Z$ be independent uniform draws with replacement from a fixed history, with full unwrapped timestamps. Subtracting any common offset leaves $X-Y$ and $2X-Y-Z$ unchanged. For any fixed weights summing to zero, take $V=\sum_i w_i X_i$. If both histories agree through order $n-1$ then

$$\Delta\mathbb E[V^n]=\left(\sum_i w_i^n\right)\Delta\mu_n.$$

To see this, center each sample. The sum of weights cancels the shift. By independence every mixed multinomial term is a product of lower moments, hence identical across histories. Only pure powers survive subtraction. The formula concerns differences. Individual even moments generally retain nonzero mixed terms.

For odd $n$ the weights $(1,-1)$ give zero. The weights $(2,-1,-1)$ give $2^n-2$. For even $n$ the same weights give 2 and $2^n+2$. Thus the tenth-order gap is twice the normalized gap for pairs and 1026 times for triples. Enumeration of all 100 pairs and 1000 triples per history gives 11374545407216018227200 and 5835141793901817350553600. The ratio 513 concerns raw statistic scales. It does not measure bits, precision or sample efficiency. Repeating-clock phases require a different calculation.

## 4. The two clocks and three flashes

[CHOSEN] The two histories are equally likely. Select flashes uniformly from the chosen history. A clock of period $m$ reads age modulo $m$. Two clocks on the same event are equivalent to a single residue modulo their least common multiple. The period-7 and period-9 counts separately coincide for E and F. On a common event their joint cycle has 63 ticks.

- E phases sorted with multiplicity are 4, 6, 7, 7, 8, 53, 54, 54, 55, 57.
- F phases are 0, 1, 13, 25, 26, 35, 36, 48, 60, 61.

The supports are disjoint. At a known origin, one paired observation identifies the history. Some E ages have identical phases. Reading the clocks on independent flashes with replacement gives zero information about the history. A 25-tick clock is the first single integer period with disjoint supports.

Now choose a uniform phase offset once per batch, independent of the history. The first reading is uniform and independent of all differences, so retain the later readings relative to it. For histograms $a,b$ over these outcomes, each totaling $N$, optimal accuracy is $1-\sum_i\min(a_i,b_i)/(2N)$. Information is computed by summing $w\log_2(2w/(a_i+b_i))/(2N)$ for each positive count $w$ from each histogram.

| Observations with hidden origin | With replacement | Distinct event identities |
|---|---:|---:|
| One | 50% | 50% |
| Two | 76% | 71/90 |
| Three | 88.4% | 37/40 |

The with-replacement pair and triple information values are 0.3708305942 and 0.6627383923 bits. For comparison the earlier 2- and 7-tick clocks give 70% for one calibrated flash, 58% for a pair with a hidden origin and 62.6% for a triple with a hidden origin, all with replacement.

With $h$ the joint phase histogram define $T(i,j)=\sum_r h_r h_{r+i} h_{r+j}$ modulo 63. Reflection exchanges $T(1,4)$ and $T(3,4)$. Both are 2 for E and 1 for F. The signed contrast vanishes while the counts themselves differ. The consecutive-phase test $T(1,2)$ is 4 for E and 0 for F. The runs 6,7,8 and 53,54,55 each have a doubled middle phase. In contrast, both histories contain gaps of 1 and 2 separately. A triple with those successive unit gaps is decisive evidence of E within the model. Arbitrary triples can still be ambiguous. A gap of 17 alone certifies E, and 9 alone certifies F.

### Exact worst-case limit with missing or corrupted readings

Consider an unordered subset of distinct underlying events, keeping repeated phases with their multiplicities. One common offset is unknown. The largest number of shared observations is

$$B=\max_{0\le d<63}\sum_r\min(h_E(r),h_F(r-d))=4.$$

The maximum occurs at shifts 6, 7, 56 and 57. At 57 the common phases are 7,54,55,57. If both histories could produce a given set of five readings, aligning their origins would give five shared entries, contradicting the maximum. This is a sharp guarantee. With replacement no finite number guarantees success since one event could be sampled repeatedly.

Allow at most $e$ arbitrary substitutions of complete paired readings among $k$ distinct events. If two explanations fit the observed multiset, at least $k-2e$ entries can be matched to both true records. So $k>4+2e$ guarantees identification. At equality use the four shared entries and $e$ further entries unique to each aligned record after subtracting the shared multiplicities. Each record needs only $e$ substitutions. The program constructs those ambiguous examples for $e=0,1,2,3$. The respective guaranteed counts are 5, 7, 9 and unattainable with ten events. For example the full record 4,6,7,7,19,20,29,54,55,57 can arise with three corruptions from either history. This model permits missing events but no extra insertions, clock drift or per-flash changes of origin.

## 5. Continuous family and mixtures

The first nine centered power sums fix the elementary symmetric polynomials through order nine by Newton's identities. The remaining family has centered characteristic polynomial $h(x^2)-K$ with

$$h(y)=y^5-243715y^4+20072638563y^3-643387822195585y^2+7735064808206280736y.$$

For E and F the constants are 25060081721896298246400 and 30747354425504307360000 respectively. Any one exact age $a$ of a pure member gives $K=h((a-314)^2)$. The four critical points of $h$ occur near 9900.19, 25366.12, 65147.29 and 94558.40. Rational root isolation and interval bounds in the program establish that the higher minimum is at the fourth and the lower maximum at the first. The interval for five nonnegative roots, counting multiplicity, is approximately $[2.50193617642424,3.07491447184970]\times10^{22}$. All squared roots lie below $314^2$ since the curve is increasing there above the range. No critical point is integral. Grouping integer magnitudes 1 through 313 by equal $h(x^2)$ leaves exactly two groups of five, E and F.

The root equation supplies a recurrence for the normalized centered moments $\mu_j$. For $j\ge10$,

$$\mu_j=243715\mu_{j-2}-20072638563\mu_{j-4}+643387822195585\mu_{j-6}
-7735064808206280736\mu_{j-8}+K\mu_{j-10}.$$

Since $\mu_0=1$, the tenth moment has slope 1 in $K$. All moments through order 19 are affine in $K$. Order 20 has coefficient 1 on $K^2$. An equal mixture of the age distributions of E and F therefore agrees with the pure midpoint history through order 19 and exceeds it by $(K_F-K_E)^2/4$ at order 20. The symbolic companion-matrix test verifies this independently. The comparison is about a distribution of individual ages. For the clock experiment the history was held fixed for the whole batch.

## 6. Two ways to reach the eleventh spatial moment

An ideal size-eleven integer solution would address a difficult case of the [Prouhet–Tarry–Escott search](https://arxiv.org/abs/2304.11254). Neither construction claims that result.

**Preserve integer ticks.** Form the multisets E combined with F shifted by 202 and F combined with E shifted by 202. Cancel their common entries. The resulting pair has 16 distinct flashes per side and is reflected around 415.

- G = (6, 7, 134, 183, 203, 243, 328, 416, 417, 494, 616, 621, 622, 704, 817, 829)
- J = (1, 13, 126, 208, 209, 214, 336, 413, 414, 502, 587, 627, 647, 696, 823, 824)

The binomial expansion cancels the first ten differences. The eleventh gap G minus J is $11\cdot202\cdot56872727036080091136000=126371199474169962504192000$. The script and Lean check the lists directly.

**Preserve eleven equal flashes.** Take ages $3+x$ where $x$ ranges over the roots of $2T_{11}(x/2)=+1$ or $-1$, with $T_{11}$ the Chebyshev polynomial. The left side is $x^{11}-11x^9+44x^7-77x^5+55x^3-11x$. The two polynomials differ only by their constants. Each has eleven distinct real roots in $(-2,2)$, giving positive ages. The program counts the roots exactly and uses companion matrices to verify the first ten sums agree. The eleventh raw sums are 101618264 and 101618242. These ages generally require noninteger ticks.

## Reproduction and scope

Run **lean TwelfthRung.lean** with Lean 4.36.0 and **python -B check_twelfth.py** with Python 3.12 and SymPy 1.14.0. No sibling modules are needed.

[FORMAL] The standalone module checks 25 algebraic implications and finite witnesses, including recurrence substitution, age polynomials, lag and triple counts, maximum overlap, the precision boundary and integer successor. The PDE, probability arguments, real-root analysis, identification guarantee and interpretation are outside Lean. All examples are mathematical or computational tests. No physical receiver was used.
