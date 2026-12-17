# Rung seven | Recovering a history and measuring radial energy flow

Two questions share the symbol $M_5$. The value of the fifth spatial moment is sensitive to the locations of the packets. Its fifth time derivative removes their initial positions for purely outgoing radial rays. Those operations answer different questions.

## 1. History reconstruction

**Model.** Five equal-energy packets travel radially from a single known origin in vacuum. Each has energy $e$, with total $U=5e$ and lab-frame energy equivalent $m_{\rm eq}=U/c^2$. All packets remain in the measurement volume. Ages are measured in a fixed unit of time. Averages below use population weights, with no estimator bias correction. The identities involving raw numerical sums use ticks as the time unit. In SI, convert every age into seconds before applying dimensional formulas.

If $a_i$ are the ages, $r_i=ca_i$ and $\bar r=c\bar a$. Then

$$M_5=\sum_i e r_i^5=m_{\rm eq}c^7 \langle a^5\rangle,\qquad
\frac{\sum_i e(r_i-\bar r)^5}{m_{\rm eq}c^7}=\langle(a-\bar a)^5\rangle.$$

Centering is on the scalar radius. Neither expression is a vector moment. The normalized central quantity has units of time to the fifth power. $m_{\rm eq}c^7$ has units of $\mathrm{J\,m^5/s^5}$.

For A = (1,5,9,17,18) and B = (2,3,11,15,19), set $x_i=a_i-10$ and $p_j=\sum x_i^j$. The common values are $p_1=0$, $p_2=220$, $p_3=0$, $p_4=13684$. The [Newton–Girard formulas](https://mathworld.wolfram.com/Newton-GirardFormulas.html) give

$$\prod_{i=1}^5(x-x_i)=x^5-110x^3+2629x-\frac{p_5}{5}=f(x)-K.$$

Thus the product of the five centered ages, the free coefficient $K$ in $f(x)=K$, and the fifth central moment coincide **in this family**. The zero third central moment matters. This equality between product and central moment does not hold for an arbitrary five-packet population.

| Quantity | A | B |
|---|---:|---:|
| Raw fifth sum | 3,371,600 | 3,396,800 |
| Centered fifth sum | −12,600 | +12,600 |
| Fifth central moment | −2,520 | +2,520 |

The first four exact moments plus the fifth determine the unordered multiset of ages, including repeated roots. They tell us neither the labels nor the messages carried by the packets. The fifth derivative of the raw moment alone is identical for both.

**Range and conditioning.** The critical points of $f$ are $\pm a,\pm b$, with $a^2=33-\sqrt{56320}/10$ and $b^2=33+\sqrt{56320}/10$. The exact admissible interval is $|K|\le -f(b)\approx2960.10278830767$. At equality a pair of roots coincides. Away from the endpoints $dx/dK=1/f'(x)$. At a double root the separation changes as the square root of the change in $K$. The notes for rung six derive the sharp bounds. The independent numerical sweep in check_seventh.py brackets the five monotone branches separately and checks 1,001 choices of K, including both endpoints.

## 2. A precision limit for reading the past

Freeze all assumptions except elapsed time $t\ge 0$ and use a **single** raw fifth-sum reading. The observer knows $t$, the calibration and the two candidate histories. The binomial expansion with $s=10+t$ gives

$$P(s)=5s^5+2200s^3+68420s,\qquad S_A=P(s)-12600,\quad S_B=P(s)+12600.$$

The difference remains 25,200. Assume an instrument with multiplicative error at most $\epsilon$ of the true reading. Guaranteed discrimination requires disjoint reading intervals,

$$(1+\epsilon)S_A < (1-\epsilon)S_B
\quad\Longleftrightarrow\quad \epsilon < 12600/P(10+t).$$

The tolerance therefore falls as $t^{-5}$ at late times. With a chosen one-part-per-million bound, the crossover is $t=64.7588258479$ ticks. The last whole tick with guaranteed discrimination is 64. At 65 a reading could be compatible with either history. Some readings still distinguish them. No stochastic noise distribution or error probability is assumed.

Directly measuring the centered fifth moment with independent absolute error below 2,520 ticks⁵ would preserve separation at any common shift, if the center were known exactly. Subtracting a large baseline from a noisy raw reading cannot restore the lost precision. Changing time units does not change the dimensionless signal-to-background ratio.

**Limits.** Six equal-energy packets suffice to defeat five moments. (2,3,11,13,21,22) and (1,6,7,17,18,23) share power sums 72, 1228, 23472, 472036, 9770352. Their sixth sums differ by 604800. The Python test also exhibits two different five-location profiles with unequal unknown weights and matching moments from degree zero to five.

## 3. The ray and Maxwell tests

For an outward radial ray the fifth derivative divided by 120 is $Ec^5$, and the inward sign is negative before it crosses the origin. For a ray with nonzero impact parameter set $r=\sqrt{b^2+c^2t^2}$ with zero time at closest approach. If $v=\dot r/c$, differentiation gives

$$\frac{(r^5)^{(5)}}{120c^5}=\frac{15v-10v^3+3v^5}{8}.$$

The factor is zero at closest approach and $203/256$ at $v=1/2$. It tends to −1 and +1 at the two ends of the trajectory.

**Continuum assumptions.** Fix an inertial frame and a spatial origin. Use a smooth source-free Maxwell solution on all of three-dimensional flat space with positive finite energy and sufficiently rapid decay to justify weighted differentiation and all boundary integrations. Schwartz data suffice. For the two-sided limit assume free evolution throughout the time range considered. Steady radiators, finite windows without surface terms and scattering media are outside these assumptions.

The electromagnetic inputs are the symmetric trace-free stress-energy tensor and its conservation, as in [C. N. Pope, Electromagnetic Theory II, §4](https://people.tamu.edu/~c-pope/EM611/em611-2022-part.pdf#page=77), and the local bound on energy velocity, as in [Kaiser, equation 6](https://arxiv.org/pdf/1105.4834#page=3). The following reduction is given explicitly so it can be checked independently.

Use SI momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$ with $\Pi_{ii}=u$, opposite in sign to mechanical Maxwell stress. Define

$$M_n=\int r^n u\,d^3x,\quad R_n=\epsilon_0\int r^n(E_r^2+c^2B_r^2)\,d^3x,\quad F=\int\hat{\mathbf r}\cdot\mathbf S\,d^3x.$$

$F$ has units of energy times speed. It is an all-space integral of radial current, not power through a sphere. $R_2$ is the quantity called $J$ in the sixth-rung notes. A radial direction at the single point $r=0$ is immaterial.

By energy continuity $M_1'=F$. From momentum conservation $\partial_t S_i=-c^2\partial_j\Pi_{ij}$, two integrations by parts yield $M_n''=c^2\int \partial_i\partial_j(r^n)\Pi_{ij}\,d^3x$. For $n=3,5$ the radial Hessian has terms $nr^{n-2}\delta_{ij}$ and $n(n-2)r^{n-4}x_ix_j$. Hence

$$M_n''=n(n-1)c^2 M_{n-2}-n(n-2)c^2 R_{n-2}.$$

Consequently $M_3'''=6c^2 F-3c^2R_1'$ and $M_5^{(5)}=20c^2M_3'''-15c^2R_3'''$. Define

$$\boxed{L_7=\frac{M_5^{(5)}}{120}+\frac{c^4}{2}R_1'+\frac{c^2}{8}R_3'''=c^4 F.}$$

Since $|\mathbf S|\le cu$, $|L_7|\le Uc^5=m_{\rm eq}c^7$. The bound applies to the corrected expression. The raw derivative can exceed it. The correction reduces the fifth-moment calculation to the first radial current. It supplies no independent conserved energy.

### Independent direct-field checks

With $c=\epsilon_0=1$, set $\mathbf v=(-y,x,0)\exp(-r^2/2)$. The Python test uses $\mathbf E_0=\mathbf v$ in every row and the indicated magnetic field. The program obtains field derivatives through order five by iterating the two curl equations, forms the energy and radial-projection derivatives via the product rule and integrates powers times Gaussians exactly. It computes radial flow directly from $\mathbf E\times\mathbf B$. The Maxwell moment recurrence is used only for checking.

| Initial magnetic field | Raw fifth term | $R_1'/2$ | $R_3'''/8$ | Direct $F$ |
|---|---:|---:|---:|---:|
| $\nabla\times(r^2\mathbf v)$ | $-16\pi$ | $-16\pi/3$ | $24\pi$ | $8\pi/3$ |
| $-\nabla\times(r^2\mathbf v)$ | $16\pi$ | $16\pi/3$ | $-24\pi$ | $-8\pi/3$ |
| Zero | 0 | 0 | 0 | 0 |
| $\nabla\times\mathbf v$ | $-8\pi$ | $-8\pi/3$ | $32\pi/3$ | 0 |

The first two fields have identical instantaneous energy density and all spatial energy moments at the reference time. Reversing the magnetic field reverses the instantaneous flow. The last field has locally nonzero flow with zero integrated radial current.

## 4. A late-time bound using the fourth rung

Write $D=\int \mathbf x\cdot\mathbf S\,d^3x$. From $M_2'=2D$ and $D'=c^2 U$, the quantity $M_2(t)-2tD(t)+c^2t^2U$ equals $M_2(0)$. Let $T=c|t|$ and $p=\operatorname{sgn}(t)S_r/(cu)$ wherever $u>0$, setting $p=0$ elsewhere. Then $-1\le p\le1$. Pointwise,

$$2(r^2+T^2-2rTp)-T^2(1-p)=(1+p)(r-T)^2+(1-p)(r^2+2rT)\ge0.$$

Multiply by $u$ and integrate. For $t\ne0$,

$$0\le 1-\operatorname{sgn}(t)\frac{L_7(t)}{Uc^5}
\le\frac{2M_2(0)}{Uc^2t^2}.$$

This shows inward and outward limiting signs for the corrected flow of an isolated, freely evolving field. For example, after ten initial RMS-radius crossing times, the normalized corrected flow is at least 0.98. This concerns the geometry of propagation about a fixed origin. Time reversal swaps the two limits. It is not thermodynamic irreversibility, source dating, or a measure of retained information.

## 5. Review scope

SeventhRung.lean includes 19 theorems. Polynomial results are over a generic commutative ring using core Lean notation, with integer examples for A/B, the 64/65 cutoff and the six-flash collision. The continuum physics, order inequalities over the reals, differentiation and integrations are prose arguments outside Lean. The limit estimate's polynomial certificate is checked separately from its nonnegativity and integral interpretation. These are model tests, not apparatus measurements. No novelty claim is made.
