# Tenth rung | What survives eight derivatives?

Consider two equally likely histories. In each, eight equal-energy flashes travel radially outwards, with ages in ticks of duration $\tau$. The frame and origin are fixed. The observed ages are

- A = (2, 3, 12, 21, 31, 40, 49, 50)
- B = (1, 5, 10, 24, 28, 42, 47, 51).

The key experimental distinction is between recording the spatial profile and differentiating its moments. In this example *one* differentiation of the eighth moment already removes the difference. A receiver that preserves phase correlations can do better.

## 1. Energy and flow

Write $U=\int u\,d^3x$, $m_{\rm eq}=U/c^2$, $M_n=\int r^n u\,d^3x$ and
$R_n=\epsilon_0\int r^n(E_r^2+c^2 B_r^2)\,d^3x$.
Here $m_{\rm eq}$ is a frame-dependent energy equivalent. The dimensions of $m_{\rm eq}c^{10}$ are $\mathrm{J\,m^8/s^8}$. This construction leaves the energy relation $U=m_{\rm eq}c^2$ intact.

[CHOSEN] Assume smooth source-free Maxwell evolution in flat spacetime, sufficient decay for the weighted integrals and all integrations by parts, and permission to differentiate the integrals as often as used. These assumptions concern the propagation interval. Emission and boundaries require separate modelling. The discrete packet examples below are ideal rays.

Use energy conservation $\partial_t u=-\nabla\cdot\mathbf S$ and momentum conservation $\partial_t S_i=-c^2\partial_j\Pi_{ij}$. Our momentum flux is
$\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$, the negative of the mechanical stress convention. Its spatial trace is $u$. For background see [C. Pope, Electromagnetic Theory II, section 4](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77).

For a weight $w$, two integrations by parts give $(\int wu)''=c^2\int\Pi_{ij}\partial_i\partial_j w$ with volume elements understood. For $w=r^n$ the Hessian is $nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_ix_j$. Contract using $x_ix_j\Pi_{ij}=r^2u-\epsilon_0[(\mathbf x\cdot\mathbf E)^2+c^2(\mathbf x\cdot\mathbf B)^2]$. For $n\ge2$ this gives

$$M_n''=c^2[n(n-1)M_{n-2}-n(n-2)R_{n-2}].$$

At $n=8$ this is $56c^2M_6-48c^2R_6$. Write $q_n=M_n^{(n)}$, $d_j=R_j^{(j)}$ and $D_n=q_n/n!$. For $n\ge3$,

$$D_n=c^2 D_{n-2}-c^2\frac{n-2}{(n-1)!}d_{n-2}.$$

Set $L_0=U$, $L_1=F=M_1'=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x$. To form $L_n$, add back the displayed correction to $D_n$ and all preceding same-parity corrections, each multiplied by $c^2$ per further step. Since $D_2=c^2U$, induction gives $L_{2k}=c^{2k}U$ and $L_{2k+1}=c^{2k}F$. This gives the parity prediction for every order where the hypotheses hold. Time reversal flips the magnetic field and the Poynting vector, leaving energy invariant. Odd orders can also vanish when local flows cancel.

$$\boxed{L_8=\frac{M_8^{(8)}}{40320}+\frac{c^6 R_2''}{3}
+\frac{c^4 R_4^{(4)}}{30}+\frac{c^2 R_6^{(6)}}{840}
=Uc^8=m_{\rm eq}c^{10}.}$$

For a straight ray at impact parameter $b$, $r^8=(b^2+c^2(t-t_*)^2)^4$ has leading coefficient $c^8$. Its eighth derivative divided by $8!$ equals $c^8$ even on the incoming leg. General fields require the corrections.

### Independent direct test

[OBSERVED] In units $c=\epsilon_0=1$ put $\mathbf v=(-y,x,0)e^{-r^2/2}$. At time zero use the fields below. The program checks both divergences, computes successive derivatives from $(\partial_t\mathbf E,\partial_t\mathbf B)=(\nabla\times\mathbf B,-\nabla\times\mathbf E)$ and integrates Gaussian monomials exactly. It never uses the moment recurrence to compute the derivatives. Every entry is divided by $Uc^8$.

| Initial E, B | Raw | Order 2 correction | Order 4 | Order 6 | Sum |
|---|---:|---:|---:|---:|---:|
| v, 0 | 0 | 8/3 | −4 | 7/3 | 1 |
| z v, 0 | −66/5 | 8 | −28 | 171/5 | 1 |
| curl v, 0 | 18/5 | −8/3 | 76/15 | −5 | 1 |
| v, curl of (r² v) | 762/41 | −856/369 | 3668/369 | −9301/369 | 1 |
| v, minus curl of (r² v) | 762/41 | −856/369 | 3668/369 | −9301/369 | 1 |

## 2. What the eighth moment records

Let $p_j=\sum a_i^j$ and let $s_j$ denote the corresponding sum centered at 26. Both histories have offsets in plus/minus pairs, A with magnitudes 5,14,23,24 and B with 2,16,21,25. Hence every odd centered moment vanishes. The two histories have different spreads in the tails despite identical variance, fourth and sixth moments.

| Order | A raw sum | B raw sum | A centered sum | B centered sum |
|---:|---:|---:|---:|---:|
| 1 | 208 | 208 | 0 | 0 |
| 2 | 8060 | 8060 | 2652 | 2652 |
| 3 | 347464 | 347464 | 0 | 0 |
| 4 | 15713636 | 15713636 | 1301316 | 1301316 |
| 5 | 730337608 | 730337608 | 0 | 0 |
| 6 | 34538543780 | 34538543780 | 693368052 | 693368052 |
| 7 | 1652662609624 | 1652662609624 | 0 | 0 |
| 8 | 79740174454916 | 79749860931716 | 379724958276 | 389411435076 |

A short proof uses $P_X(z)=\sum_{a\in X}z^a$. Expanding gives

$$P_B(z)-P_A(z)=z\prod_{d\in\{1,2,3,5,7,8,11,13\}}(1-z^d).$$

Put $z=e^h$. Each factor starts with $-dh$, so the first nonzero coefficient is $240240h^8$. The coefficient of $h^j$ on the left is the difference of power sums divided by $j!$. Thus the first gap is $8!\cdot240240=9686476800$. A common translation multiplies the difference by $e^{th}$ and preserves that coefficient. No polynomial statistic of degree below eight distinguishes the distributions **by its expectation**.

For elapsed time $t$ in ticks, $M_8=U(c\tau)^8\sum(a_i+t)^8/8$. Consequently

$$M_{8,B}-M_{8,A}=1\,210\,809\,600\,U(c\tau)^8.$$

This is a constant. Differentiating once already discards the distinction. Differentiating eight times with respect to physical time gives the same $8!Uc^8$ for both. An absolute measurement and a rate of change answer different questions.

### A finite precision test

Write $s=26+t$. The raw sums at elapsed tick $t$ are $P(s)\mp4843238400$, where

$$P(s)=8s^8+74256s^6+91092120s^4+19414305456s^2+384568196676.$$

[CHOSEN] Suppose the scale and time are known and one uncentered reading has relative error bounded by $10^{-6}$. Its two possible intervals are disjoint exactly when $10^{-6}P(s)<4843238400$. The left side increases for $t\ge0$. The crossover is at 31.791702 ticks, with strict separation at 31 and overlap at 32. This is a property of that instrument model. Directly measuring offsets from the moving mean keeps the centered gap fixed. Subtracting noisy raw moments afterwards can introduce cancellation errors.

## 3. The continuum and the mixture

Newton's identities applied to the seven common centered power sums fix all coefficients of the monic degree-eight root polynomial except the constant. Explicitly, $j e_j=\sum_{i=1}^j(-1)^{i-1}e_{j-i}s_i$, $e_0=1$. All odd coefficients vanish. Every compatible list of eight equally weighted real ages has centered roots of

$$H(x)+K=x^8-1326x^6+553809x^4-72754084x^2+K=0.$$

Evenness forces reflection symmetry with multiplicities. Summing the polynomial over the eight roots gives $s_8=391669355076-8K$. The constant is $1493049600$ for A and $282240000$ for B. One exact age from a pure history gives $K=-H(a-26)$ and recovers its entire unordered multiset under the common-moment assumptions.

To check admissibility, write $y=x^2$ and $h(y)=H(x)$. Four nonnegative roots of $h(y)=-K$ are needed, counting multiplicity. The three critical points lie near 95.00505, 345.70491 and 553.79003, with values near −2968940385.87, 533592983.49 and −1597218125.56. The script encloses these values by rational intervals. The graph starts at zero and ends increasing. The shallower minimum thus sets the upper limit, $0\le K\le -h(y_3)\approx1597218125.55928$. At either endpoint repeats occur. Since $h(676)>0$ and 676 lies beyond the last minimum, all ages are positive and all magnitudes are below 26. Exhausting the four integer magnitudes 0 through 25, including repeats, gives exactly A and B.

Now draw flashes from A or B with equal probability. Compare this blend with the single admissible history at $\bar K=(K_A+K_B)/2=887644800$. For normalized centered moments $m_j=s_j/8$, $m_0=1$, the root equation implies for $j\ge8$

$$m_j=1326m_{j-2}-553809m_{j-4}+72754084m_{j-6}-K m_{j-8}.$$

Through order 15 each moment is affine in $K$. The first quadratic term is at 16 because $-K m_8$ contributes $+K^2$. Therefore any mixture over this family matches its mean-parameter history through 15 and the excess at 16 is exactly $\operatorname{Var}(K)$. For the equal blend that is **366514971863040000** ticks to the sixteenth power. An independent companion-matrix trace calculation checks all 16 moments. This limit concerns expectations of powers. Seeing distinct values of $-H(a-26)$ in two exact samples could expose a blend sooner.

## 4. Two clocks and a shared reference

[CHOSEN] Equal prior odds for A and B, uniform random selection of a flash, known age zero, exact integer ticks. A clock of period $m$ returns the age modulo $m$. The coefficients after reducing $P_X$ modulo $z^m-1$ count flashes in each phase. The same factorization that proves the eighth moment gap proves blindness whenever $m$ divides one of the factors' exponents. Conversely a primitive $m$th root of unity makes the product nonzero for any other $m$.

Both period 2 and period 7 give identical marginal histograms. With the two readings on one flash, the Chinese remainder theorem makes the pair equivalent to a single residue modulo 14. A occupies phases {2,3,7,8,12}, B occupies {0,1,5,9,10}. All smaller positive integer periods have some overlap. A simple decoder predicts A if the statement “the age is odd” agrees with the statement “the seven-tick phase is 0 or 3”. Otherwise it predicts B on the stated support.

The prior entropy is one bit. Either marginal leaves the posterior unchanged. The joint reading makes the posterior certain. Independently sampling the clocks with replacement restores zero information, since the product of the two common marginals is the same. A known offset is removable. An unknown offset chosen independently of the history, equally likely to be 0 or 7 ticks, makes the two joint laws identical because shifting by 7 exactly swaps their histograms. This demonstrates the role of a calibrated reference. The result is for the chosen histories and sampling rule.

## 5. Two histories for the next test

These nine-flash histories reflect around 100, agree through order eight and have a ninth-power sum difference of 30396825300441600 (C minus D).

- C = (2, 18, 42, 66, 113, 116, 169, 175, 199)
- D = (1, 25, 31, 84, 87, 134, 158, 182, 198)

These are examples of the [Prouhet–Tarry–Escott problem](https://mathworld.wolfram.com/Prouhet-Tarry-EscottProblem.html). The symmetry of a chosen pair of age lists is logically separate from the two-step Maxwell recurrence.

## Reproduction and scope

Run `lean TenthRung.lean` and `python -B check_tenth.py` with Lean 4.36.0 and Python 3 with SymPy 1.14.0. The scripts are independent and require no data files. The review text includes the run output and proof dependencies.

[FORMAL] The standalone Lean file checks 18 algebraic and finite statements, including the polynomial factorization, implication from the four derivative equations, clock decoder, offset swap, precision boundary and nine-flash witness. The PDE derivation, general induction, real-root classification, statistical model and general mixture argument are mathematical reasoning outside Lean. The exact field checks are calculations on example initial data. No physical experiment, cosmological dating result or new mass–energy relation is claimed.
