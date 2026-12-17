# Rung nine | What a mirror hides

Two seven-flash histories have the same first six age moments. Their seventh centered moments have equal magnitude and opposite sign. An equally weighted blend of both histories looks like a third, symmetric history through moment 13. These are statements about a receiver's measurements. They carry no implication of time irreversibility.

## The two histories

[CHOSEN] In a fixed frame, seven equally energetic packets move radially away from a single known origin in vacuum. All remain visible. We measure ages in ticks and give each packet weight 1/7. For each age $a$ put $x=a-52$. Let $p_j$ be the sum of $x^j$ over the seven packets. The central moment is $p_j/7$.

| Reading | A | B |
|---|---|---|
| Ages | 1, 19, 28, 59, 65, 90, 102 | 2, 14, 39, 45, 76, 85, 103 |
| Centered ages | −51, −33, −24, 7, 13, 38, 50 | −50, −38, −13, −7, 24, 33, 51 |
| Raw seventh sum | 170103522940624 | 170201295815824 |
| Centered seventh sum | −48886437600 | +48886437600 |
| Seventh central moment | −6983776800 | +6983776800 |

[FORMAL] The Lean witnesses centered_mirrors, seventh_separates, signal_A and signal_B check reflection, the centered values and the time-shifted seventh sums. The first six raw sums were checked by EighthRung.seven_collision. Reflection sends $x$ to $-x$, preserving every even centered power and negating every odd one. Here $p_1=p_3=p_5=0$. The first nonzero odd moment distinguishes the pair. Raw even moments of order eight and above need not agree when taken about zero instead of the common mean.

## The seven-root family

The common centered sums are $p_2=8428$, $p_4=16648996$ and $p_6=37719739588$. From the [Newton–Girard formulas](https://mathworld.wolfram.com/Newton-GirardFormulas.html) the monic polynomial of the seven centered roots is

$$H(x)-K=x^7-4214x^5+4716649x^3-1218798036x-K.$$

The first six moments fix all the coefficients except the constant. Summing $H(x_i)=K$ over the roots gives $p_7=7K$, because the lower odd sums vanish. Equivalently $K$ is the product of the seven centered ages in this family. Thus one exact observed age, combined with the model and first six sums, supplies the missing constant through $K=H(a-52)$. A full seventh moment also supplies it. One then takes the seven real roots with multiplicity and adds 52. Individual message contents and packet labels are never inferred.

[FORMAL] factor_A and factor_B verify the two integer factorizations. seventh_sum checks the last algebraic implication given the summed root equations. The generic Newton step and real analysis here are outside Lean.

[OBSERVED] The three positive roots of $H'$ are approximately 10.03696, 28.84526 and 45.57643. The smallest absolute extremum is about 7,882,870,042.72. Since H is odd with six simple extrema, seven real roots counting multiplicity occur for $|K|$ up to that limit. The outer branch at 52 exceeds that limit, hence every root has $|x|<52$. The script tests every distinct integer key $H(x)$ for $-51\le x\le51$ by exact rational factorization. Only A and B give seven integer ages.

## An ambiguity that survives through order thirteen

[CHOSEN] Change what the receiver retains. Compare an equal blend of A and B against the single seven-root history with $K=0$. The blend assigns weight 1/14 to each centered age in the union. The single history has seven weights of 1/7. Compare normalized moments at equal total energy. A receiver resolving the number of distinct flashes would distinguish these cases directly.

Write $m_j(K)=p_j(K)/7$. Multiplying the root equation by $x^{j-7}$ and averaging gives, for $j\ge7$,

$$m_j=4214m_{j-2}-4716649m_{j-4}+1218798036m_{j-6}+K m_{j-7}.$$

Up to order six all inputs are constant in K. Through order thirteen the last term therefore multiplies K by a constant, so every moment is affine in K. The equal blend at $\pm K_0$ has the same moments as the single history at zero. Translation by the common mean preserves this equality. At order fourteen the term $K m_7=K^2$ remains. Since the lower even moments in the recurrence are independent of K, the first gap is

$$\tfrac12[m_{14}(K_0)+m_{14}(-K_0)]-m_{14}(0)
=K_0^2=48773138392218240000.$$

There is a direct test if individual ages can be measured. The statistic $H(x)^2$ is constant at that positive value on the blend and zero on the single history. It is a degree-14 statistic. Comparing $\langle H^2\rangle$ with $\langle H\rangle^2$ measures the variance of the history parameter for a mixture within this model.

[OBSERVED] The exact symbolic check constructs the matrix of multiplication by $x$ modulo $H(x)-K$. Its characteristic polynomial is verified and traces of powers zero through fourteen are compared to direct sums on A and B. [FORMAL] affine_blend and mixture_gap check the algebraic cancellation and last step separately. The full trace computation is in Python.

## The finite-precision receiver

Let $t\ge0$ be the extra elapsed ticks and $s=52+t$. The raw seventh sums are $P(s)\mp48886437600$, where

$$P(s)=7s^7+21(8428)s^5+35(16648996)s^3+7(37719739588)s.$$

[CHOSEN] Assume a single reading of the raw sum, known time and calibration, just two candidates, and relative error bounded by $\epsilon$. The two uncertainty intervals are disjoint exactly for $\epsilon<48886437600/P(s)$. At one part per million the crossover is 113.743490245 ticks. [FORMAL] ppm_transition checks the last guaranteed whole tick 113 and the overlap at 114. Overlap does not mean every reading fails. The centered moments remain fixed when the center is tracked exactly. The threshold is specific to the instrument and the two candidates.

## The electromagnetic calculation

Let $U$ denote lab-frame field energy, $m_{\rm eq}=U/c^2$, and $M_n=\int r^n u\,d^3x$. The ninth rung has units $\mathrm{J\,m^7/s^7}$. For outward radial packets $M_7=m_{\rm eq}c^9\langle a^7\rangle$ in consistent physical units. The seventh derivative divided by $7!=5040$ eliminates the ages and gives $m_{\rm eq}c^9$. Before an inward ray crosses the origin the sign is reversed.

For a straight ray with $r=\sqrt{b^2+c^2t^2}$ and $b>0$, set $v=\dot r/c$. Symbolic differentiation gives

$$\frac{(r^7)^{(7)}}{5040c^7}
=\frac{35v-35v^3+21v^5-5v^7}{16}.$$

The derivative of this polynomial with respect to v is $35(1-v^2)^3/16$. The factor runs from −1 to +1 and passes through zero at closest approach. At $v=1/2$ it is $1759/2048$.

[CHOSEN] For fields assume flat spacetime, a fixed origin and frame, smooth vacuum Maxwell evolution and sufficient spatial decay and differentiability for the required integrations, including all weighted boundary terms. The convention for momentum flux is the negative of mechanical Maxwell stress. See [Pope, Electromagnetic Theory II](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77) and [Kaiser, equation 6](https://arxiv.org/pdf/1105.4834#page=3) for the electromagnetic inputs.

Define $R_n=\epsilon_0\int r^n(E_r^2+c^2B_r^2)\,d^3x$ and $F=M_1'=\int \hat{\mathbf r}\cdot\mathbf S\,d^3x$. The [preceding derivation](Eighth-Rung-Notes.md) gives $M_n''=n(n-1)c^2 M_{n-2}-n(n-2)c^2 R_{n-2}$. At $n=7$, $M_7''=42c^2M_5-35c^2R_5$. Substitution down the odd sequence yields

$$\boxed{L_7=\frac{M_7^{(7)}}{5040}
+\frac{c^6}{2}R_1'+\frac{c^4}{8}R_3^{(3)}
+\frac{c^2}{144}R_5^{(5)}=c^6 F.}$$

The subscript is spatial order, two less than the rung. Since $L_6=c^6U$, for $U>0$ and $c>0$ the adjacent ratio $L_7/(cL_6)=F/(cU)$ lies in $[-1,1]$. Thus $|L_7|\le m_{\rm eq}c^9$. The ratio is independent of **rung at fixed time**. It can change with time, origin or frame. The two equal-energy outgoing histories have the same corrected flow even though the seventh centered moment distinguishes them. Reflecting the ages and reversing the electromagnetic flow are separate operations.

[FORMAL] seventh_contraction, corrected and adjacent check algebraic implications of the supplied inputs. Derivatives, the field equations and the physical bound are outside Lean.

### Direct field checks

[OBSERVED] In units $c=\epsilon_0=1$ use $\mathbf E_0=\mathbf v=(-y,x,0)e^{-r^2/2}$. The script computes derivatives through order seven by the two Maxwell curl equations and integrates polynomials with radial weights against a Gaussian. The current is computed independently from $\mathbf E\times\mathbf B$. All readings below are divided by $\pi$.

| Initial magnetic field | Raw term | First correction | Second | Third | Direct F |
|---|---:|---:|---:|---:|---:|
| $\nabla\times(r^2\mathbf v)$ | 176/9 | −16/3 | 24 | −320/9 | 8/3 |
| $-\nabla\times(r^2\mathbf v)$ | −176/9 | 16/3 | −24 | 320/9 | −8/3 |
| Zero | 0 | 0 | 0 | 0 | 0 |
| $\nabla\times\mathbf v$ | 16/9 | −8/3 | 32/3 | −88/9 | 0 |

### Boundary witness

[FORMAL] eight_collision checks (2,3,12,21,31,40,49,50) and (1,5,10,24,28,42,47,51). The first seven sums match and the eighth sums differ by 9686476800. Centering at 26 gives magnitudes (5,14,23,24) and (2,16,21,25) with both signs. This is an example of the [Prouhet–Tarry–Escott problem](https://mathworld.wolfram.com/Prouhet-Tarry-EscottProblem.html).

No experiment here measured physical hardware. Equating a mass–speed power with information, a universal historical horizon or the arrow of time remains [HYPOTHESIS].
