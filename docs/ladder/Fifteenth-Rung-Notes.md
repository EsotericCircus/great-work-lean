# Fifteenth rung | Thirteenth spatial moment and two nested experiments

The integer histories have 20 events apiece and first differ at moment 13. Replacing each event by 13 real ages gives **260 events per history and a first difference at moment 169**. The two lists are reflections, so a hidden time origin leaves all two-flash delay distributions identical. Any three distinct exact events identify the list if the direction of increasing time is known. Removing that direction makes the two lists indistinguishable.

A separate control uses a common even polynomial of degree 20. It also produces 260 real events per side. Its first moment difference is at 260 and two exact events suffice even without a counting direction. The control changes the inner map. It is not a direct exchange of the original two polynomials.

## 1. The field calculation

[CHOSEN] Fix a frame and origin in flat spacetime. Assume smooth source-free Maxwell evolution on the propagation interval, finite weighted integrals, sufficient decay for vanishing boundary terms and permission to differentiate under the integrals. Sources, boundaries and finite detection volumes can add terms. Let $r=|\mathbf x|$, $U=\int u\,d^3x$, $m_{\rm eq}=U/c^2$ and

$$M_n=\int r^n u\,d^3x,\qquad R_j=\epsilon_0\int r^j(E_r^2+c^2B_r^2)\,d^3x,\qquad F=M_1'=\int \hat{\mathbf r}\cdot\mathbf S\,d^3x.$$

Use the conserved trace-free tensor in [Pope, Electromagnetic Theory II, equations 4.110–4.113](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77). In SI units with the momentum-flux sign convention, $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$ has spatial trace $u$. Energy and momentum conservation give $\partial_tu=-\partial_iS_i$ and $\partial_tS_i=-c^2\partial_j\Pi_{ij}$. Integrating by parts twice gives $M_n''=c^2\int\Pi_{ij}\partial_i\partial_jr^n\,d^3x$. The Hessian is $nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_ix_j$ and $x_ix_j\Pi_{ij}=r^2[u-\epsilon_0(E_r^2+c^2B_r^2)]$. Thus

$$M_n''=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$

At order 13 the coefficients are 156 and 143. Write $q_j=M_j^{(j)}$ and $d_j=R_j^{(j)}$. After eleven more derivatives, $q_{13}=c^2(156q_{11}-143d_{11})$. Substitute the coefficient pairs (110,99), (72,63), (42,35), (20,15), (6,3) down to $q_1=F$, then divide by $13!$.

$$\boxed{L_{13}=\frac{q_{13}}{6227020800}+\frac{c^2d_{11}}{43545600}+
\frac{c^4d_9}{403200}+\frac{c^6d_7}{5760}+
\frac{c^8d_5}{144}+\frac{c^{10}d_3}{8}+\frac{c^{12}d_1}{2}=c^{12}F.}$$

From $|\mathbf S|\le cu$ one gets $|L_{13}|\le c^{13}U=m_{\rm eq}c^{15}$. The pointwise inequality follows from the cross product bound and $2c|E||B|\le |E|^2+c^2|B|^2$. Positive equality requires outward radial energy flow at the local bound almost everywhere with energy. At $U>0$, $L_{13}/(cL_{12})=F/(cU)$. The units of $L_{13}$ are $\mathrm{J\,m^{13}/s^{13}}$. Field energy remains $U=m_{\rm eq}c^2$.

A straight ray at impact parameter $b>0$ has $r^2=b^2+c^2t^2$. Put $v=\dot r/c$. The normalized raw response is
$$g(v)=\frac{(r^{13})^{(13)}}{13!c^{13}}
=\frac{3003v-6006v^3+9009v^5-8580v^7+5005v^9-1638v^{11}+231v^{13}}{1024}.$$
Direct differentiation gives $g'(v)=3003(1-v^2)^6/1024$ and $g(1/2)=7981087/8388608$. The corrected flow response is $v$.

### Independent field tests

[OBSERVED] At time zero take $c=\epsilon_0=1$ and $\mathbf E=\mathbf v=(-y,x,0)e^{-r^2/2}$. Check both divergences, iterate the two Maxwell curls through thirteen derivatives, apply the product rule and integrate Gaussian monomials with radial weights by gamma functions. Compute $F$ separately from $\mathbf E\times\mathbf B$. Every table entry is divided by $\pi$.

| Initial B | Raw | R1 | R3 | R5 | R7 | R9 | R11 | Sum and direct F |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| curl of r²v | −512/15 | −16/3 | 24 | −320/9 | 392/9 | −272/5 | 968/15 | 8/3 |
| reversed | 512/15 | 16/3 | −24 | 320/9 | −392/9 | 272/5 | −968/15 | −8/3 |
| zero | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| curl of v | −24/5 | −8/3 | 32/3 | −88/9 | 64/9 | −104/15 | 32/5 | 0 |

Reversing the field's flow and reflecting a list of ages are different operations. All the histories below can be outward-moving ideal packets at the same total energy.

## 2. Both roads before nesting

### Integer ages

- A = (1,12,25,33,66,85,91,130,132,144,174,213,214,226,238,279,292,303,325,327)
- B = (4,6,28,39,52,93,105,117,118,157,187,199,201,240,246,265,298,306,319,330)

The previous construction crossed the translated [Chen degree-eleven lists](https://mathworld.wolfram.com/Prouhet-Tarry-EscottProblem.html) with a 27-tick shift and cancelled common elements. Here B is 331 minus A, reflected about 165.5. For raw sums $p_j$ and normalized centered moments $\mu_j$, the first twelve sums agree and

$$p_{13}(B)-p_{13}(A)=284058520685355539515392000=G,\quad
\mu_{13}(B)-\mu_{13}(A)=G/20.$$

For ideal equal-energy outward packets and tick duration $\tau$, $\Delta M_{13}=U(c\tau)^{13}G/20$. Translating both lists by any elapsed time preserves the gap by the binomial theorem. One time differentiation removes it.

### Continuous ages

Define $C(x)=2T_{13}(x/2)=x^{13}-13x^{11}+65x^9-156x^7+182x^5-91x^3+13x$. The two histories have ages $3+x$ where $C(x)=\pm1$. They are mirrors since $C$ is odd. The [Chebyshev cosine identity](https://dlmf.nist.gov/18.5#E1) gives thirteen distinct roots in $(-2,2)$ for every level in $(-2,2)$. The code isolates them. The raw thirteenth sums are $13(212601015\pm1)$. The normalized centered moments are $\pm1$.

For a single raw reading at known time and scale, positive candidates $p,q$ have disjoint relative-error intervals only for $\eta<|p-q|/(p+q)$. The initial thresholds in parts per million are 0.108280739 for the integer pair and 0.00470365 for the continuous pair. Both already fail the one-ppm guarantee.

### Three unwrapped timestamps

For independent uniform draws $X,Y,Z$ with replacement from either fixed list, $W=2X-Y-Z$ removes a common additive shift and changes sign under reflection. Each lower odd centered moment through 11 vanishes by agreement and reflection. Every mixed term of the centered expansion of $W^{13}$ therefore has zero expectation. Thus
$$\mathbb E[W^{13}]=(2^{13}-2)\mu_{13}=8190\mu_{13}.$$
The expectation contrast is 116321964220653093431553024000 on the integer road and 16380 on the continuous road. The same statistic has zero thirteenth expectation on both sides after direct nesting. The three-flash phase test below uses the configuration of two gaps, not the expectation of a thirteenth power.

## 3. Integer clocks

[CHOSEN] Sample uniformly from one fixed equiprobable candidate. Two synchronized clocks on the same event give phase modulo their least common multiple. With hidden zero a single offset is uniform over the cycle and fixed for the batch. Only the relative phases carry information. Two samples give an identical signed-gap distribution on mirror sides because swapping the draws negates the gap. Three retain an ordered pair of differences from a common anchor.

For histograms $a,b$ with equal total count $n$, optimal accuracy is $1-\sum_i\min(a_i,b_i)/(2n)$. The clock code exhausts $20^3=8000$ ordered triples per side with replacement and $20\cdot19\cdot18=6840$ without.

| Periods | Calibrated single | Hidden zero, three with replacement | Hidden zero, three distinct | Maximum overlap |
|---|---:|---:|---:|---:|
| 7 and 9 | 17/20 | 49/80 | 12/19 | 12 |
| 9 and 10 | 19/20 | 343/500 | 409/570 | 12 |
| 7 and 17 | 1 | 167/250 | 397/570 | 13 |
| 11 and 31 | 1 | 1573/2000 | 238/285 | 12 |
| 19 and 23 | 1 | 631/800 | 191/228 | 12 |

Each of 19 and 23 individually has the same histograms in A and B. Together the calibrated cycle is 437 ticks and all forty possible ages are distinct. The triple (213,214,226) gives successive gaps 1 and 12 only in A. The reflected arrangement (105,117,118) gives 12 and 1 only in B. For the cyclic third-order counts $T(i,j)=\sum_r h_rh_{r+i}h_{r+j}$, the two counts $T(1,13),T(12,13)$ are (1,0) versus (0,1).

Shift B by −27, equivalent to +410 modulo 437. The exact common ages are (1,12,25,66,91,130,174,213,238,279,292,303), precisely the earlier U list. They are already equal before taking residues, so no choice of periodic clocks can remove this worst-case overlap if the zero is hidden. The 437-cycle check gives no larger overlap.

If the direction of counting is also unknown, reversal followed by a translation turns A into B. With equal prior probabilities for both counting directions the entire observation laws agree. The same argument applies to all mirror pairs below.

## 4. Real-history test and the direct 20 × 13 nesting

Use doubled centered integer coordinates $y=2a-331$. Let $P(y)=\prod_{a\in A}(y-(2a-331))$, $Q(y)=P(-y)$, $M=(P+Q)/2$ and $D=(P-Q)/2$. Both endpoint polynomials are monic of degree 20. Lean checks the full factorization. $M$ is even and $D$ is odd of degree 7. Thus 20 minus 7 gives the first difference at order 13.

For each integer event $a$, solve
$$C(x)=(2a-331)/200,\qquad t=3+x.$$
The scale 200 keeps all levels strictly inside $(-2,2)$. There are 13 distinct ages for each level, 260 per history in $(1,5)$. In centered coordinates their monic polynomials are
$$L(x)=200^{-20}P(200C(x)),\qquad R(x)=200^{-20}Q(200C(x)).$$
Reflection exchanges them. The degree of $L-R$ is $7\cdot13=91$. Hence the first unequal power sum occurs at $260-91=169$. Equivalently the original distinguishing order 13 is multiplied by the inner degree 13. Newton sums verify
$$\mu_{169}(R)-\mu_{169}(L)=\frac{G}{20\cdot100^{13}}=0.142029260342677769757696.$$

### Why the physical mixture boundary is earlier than formal doubling

A blend samples individual ages equally from the two histories. Compare it to one list of the same number of equally weighted real ages as a single side. Let two degree-$n$ monic polynomials first differ at power sum $h$. Write $p(t)=t^nP(1/t)$ and similarly $q$. Because $\log p=-\sum_{j\ge1}p_jt^j/j$ from the linear factors, the difference
$$\log((p+q)/2)-\tfrac12(\log p+\log q)
=-\tfrac12\log(1-((p-q)/(p+q))^2)$$
starts at order $2h$. The formal midpoint matches the mixture through $2h-1$. It may have nonreal roots.

For the integer pair $M$ has only 12 real roots, verified by exact root counting. All lie in $(-331,331)$ and it is square-free. The other eight roots are nonreal. Replacing $M$ by $M+10^{43}$ gives 20 distinct real roots in the same interval. The constant change preserves the first 19 sums. At 20, Newton's identities uniquely force $M$, so exclusion is sharp over real ages. The 19-moment witness need not have integral ages.

For the directly nested pair, the formal midpoint uses $M(200C(x))$. Only its twelve real outer roots give real ages. Each gives thirteen, totaling **156 real and 104 nonreal roots**. The same constant replacement gives 260 real roots and preserves the first 259 sums. At 260 the unique midpoint is inadmissible. The formal variance signal would appear at 338. The program checks all orders through 338. For the original continuous pair, $C(x)=0$ is admissible and the equal mixture exceeds that pure midpoint by 1 in the normalized 26th moment.

## 5. A separate symmetric control with 260 ages

To test what the outer clock symmetry contributes, use a *shared* degree-20 inner map rather than choosing P or Q individually. Set
$$R_0(y)=(M(y)+10^{43})/10^{42},\qquad C(R_0(y))=\pm1,\qquad t=3+y/200.$$
The shift and scale are chosen so both signs of every required level are covered. At 0, 49, 82, 117, 145, 194, 240, 270, 301, 322 and 331 the values of $R_0$ alternate strictly above +2 and below −2. Lean checks these inequalities. Evenness supplies the negative half. The intermediate value theorem gives 20 distinct real roots per level in $[-2,2]$, exhausting the degree. This works for all 13 levels of $C=\pm1$ and the 13 midpoint levels of $C=0$.

Both histories are individually symmetric. Their monic degree-260 equations in $y$ differ by the constant $2(10^{42})^{13}$. The normalized centered gap in age ticks is $2(10^{42})^{13}/200^{260}$, approximately $1.0795211\times10^{-52}$, at order 260. The equal mixture matches the real pure midpoint through 519 and exceeds its normalized order 520 by $(10^{42})^{26}/200^{520}$. Exact Newton sums are computed in $y$ and rescaled. Small absolute high-order gaps depend on the chosen units.

## 6. Identification, errors and timing tolerance

At these continuous age spans either calibrated 19- or 23-tick clock already resolves the age. In the hidden-zero experiment the joint cycle 437 is much wider than the range of all candidate alignment offsets. Modulo reduction introduces no extra coincidences. Denote the maximum multiset overlap by $b$.

For a mirror pair, matching two translated lists requires a common sum of ages from the first list. All unordered pair sums, including doubles, have disjoint rational enclosures on the 13-flash and direct 260-flash roads. There are 91 and 33930 respectively. Each unordered off-diagonal sum allows two matches by exchanging its two indices. A third distinct match is impossible. Thus $b=2$ and three distinct exact events suffice. With replacement the probability of three distinct draws from 260 is $259\cdot258/260^2$. A repeat leaves at most one gap. Optimal accuracy is $67211/67600$ or about 99.42% with known direction and hidden zero.

For the symmetric control all 67600 cross-history differences are distinct by rational interval separation. Thus $b=1$ and two exact distinct events suffice. Reflection leaves each side invariant up to translation. This advantage survives an unknown counting direction.

For $k$ distinct true events and at most $e$ substitutions of whole readings, a shared explanation would require $k-2e$ common genuine entries. The sharp guarantee is $k>b+2e$. At equality take the $b$ shared entries at a maximizing translation and $e$ extra unmatched readings from each multiset. The full 20, 13, direct 260 and control 260 records tolerate 3, 5, 128 and 129 substitutions respectively when the increasing direction is known. These are identification guarantees, not corrections of individual ages. They assume one common offset with no drift.

Bounded timing errors on every event are different. Under two rival explanations with per-reading error ≤ $\epsilon$, candidate sums or differences must fit into a span of $4\epsilon$. The nearest two unordered sums on each mirror road involve four distinct indices. Two ordered matches from the first sum plus one from the second give a three-event ambiguity at equality. On the control road the closest differences use distinct indices on both sides. Taking the midpoint translation and halfway readings attains equality. Thus the strict thresholds for the minimum number of events are

| Family | Events | Per-event error strictly below approximately |
|---|---:|---:|
| Continuous mirror | 3 | 0.000546062551906842 ticks |
| Direct nesting | 3 | 1.13454968443554 × 10⁻¹⁰ ticks |
| Symmetric control | 2 | 2.43311419358075 × 10⁻¹² ticks |

The exported intervals are integer multiples of $10^{-32}$ ticks. Real roots of degree 13 are enclosed by rational isolation. For the symmetric control, integer Horner evaluation and bisection on the 20 monotone branches enclose the preimages of both ends of each level interval. The script compares interval endpoints before displaying decimal values.

### Finite resolution

Round on a fixed grid of $q$ bins per tick and then hide an integer-bin offset. This differs from hiding a continuous offset before rounding. A common translation by 3 ticks shifts every bin by the same integer. Every rounding decision is checked against both rational endpoints. At one million bins per tick the direct family can share four entries, requiring five clean events. The control can share forty, requiring 41. At ten billion bins per tick the overlaps are 2 and 3. At one hundred billion they reach 2 and 1. The finite grid can reverse the ranking of ideal receivers. Nearest-rounding partitions at different resolutions need not nest.

## 7. Successors

Cross A with B shifted by 24 ticks and B with A shifted by 24, cancelling common entries. The resulting integer lists are

- U = (1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,211,213,214,223,225,226,264,270,279,289,292,322,325,343,354)
- V = (4,6,36,39,49,57,90,93,105,109,115,118,154,156,157,168,187,198,199,201,237,240,246,250,262,265,298,306,316,319,349,351).

Each is symmetric about 177.5. They agree through 13 and $p_{14}(U)-p_{14}(V)=14\cdot24G=95443662950279461277171712000$. Continuous successors use $2T_{14}(x/2)=\pm1$ and ages $3+x$. There are 14 real ages per side and the fourteenth sum gap is 28.

## Reproduction and scope

Run **lean FifteenthRung.lean** under Lean 4.36.0 and **python -B check_fifteenth.py** using Python 3.12 with SymPy 1.14.0. Each runs independently. In a directory with no existing Fifteenth-Ages.csv, add **--ages** to export all 1106 age bounds. Use text or arbitrary-precision decimal import to retain all 32 places. The columns identify the family, side, increasing age rank and inclusive bounds. A and B correspond to the integer and direct constructions. Plus and minus are signs of the Chebyshev equation.

[FORMAL] The 30 Lean statements cover conditional field algebra, polynomial factors and parity, finite clock and power witnesses, sign brackets and selected logical implications. The Maxwell analysis, root isolation, general mixture argument, timing bounds, statistical assumptions and nested moment calculations are outside Lean. These are mathematical tests on constructed data, with no hardware measurements.
