# Rung eight | Six ages, one resolved flash, and Maxwell parity

## What the eighth rung measures

Use an inertial lab frame, a fixed origin, and the mass equivalent $m_{\rm eq}=U/c^2$ of the total electromagnetic energy $U$. The factor $m_{\rm eq}c^8=Uc^6$ has units of $\mathrm{J\,m^6/s^6}$. The sixth radial moment $M_6=\int r^6u\,d^3x$ has units of $\mathrm{J\,m^6}$. These are distinct observables.

For equal-energy flashes emitted from one stationary point in vacuum, $r_j=ca_j$ with $a_j$ the age. With no losses, packet creation or interference, $M_6=m_{\rm eq}c^8\langle a^6\rangle$. The centered version uses $(r_j-\bar r)^6$ and $(a_j-\bar a)^6$ in place of the raw powers. The age measurements below use ticks as time units. Convert the ages to seconds before using SI values for $c$.

For an individual straight ray with impact parameter $b$, $r^2=b^2+c^2(t+a)^2$ about a fixed origin. The leading term of $r^6$ is $c^6 t^6$, so the sixth derivative of $M_6$ divided by 720 is exactly $Uc^6$ for any fixed collection of such rays. This derivative loses the initial positions. The sixth moment at a snapshot can retain them.

## A. The histories

| Equal-weight history | Six ages | Centered offsets | Raw sixth sum | Centered sixth sum |
|---|---|---|---:|---:|
| A | 2, 3, 11, 13, 21, 22 | ±1, ±9, ±10 | 205745188 | 3062884 |
| B | 1, 6, 7, 17, 18, 23 | ±5, ±6, ±11 | 206349988 | 3667684 |

The mean age is 12. Let $x_i=a_i-12$ and $p_k=\sum x_i^k$. The first five centered power sums are 0, 364, 0, 33124 and 0 for both histories. Their raw power sums agree through degree five. A sixth **sum** divides by six to give a population sixth **moment**.

### Why the answer is a squared cubic

The [Newton–Girard identities](https://mathworld.wolfram.com/Newton-GirardFormulas.html) fix all but the constant coefficient of the monic polynomial of six roots. In the present family,

$$\prod_{i=1}^6(y-x_i)
=y^6-182y^4+8281y^2-K=(y^3-91y)^2-K,\qquad
K=\frac{p_6-3014284}{6}.$$

The perfect square uses $8281=91^2$ and is special to these numbers. The coefficients force reflection symmetry about 12. The possible real-root range is $0\le K\le 4(91)^3/27$. To see this, write $z=y^2\ge0$. The graph of $z(z-91)^2$ rises from zero to a maximum at $91/3$, falls to zero at 91, then rises without bound. There are three nonnegative squared magnitudes counting repeats in precisely the stated range. The largest magnitude is at most $2\sqrt{91/3}<12$, so all ages remain positive. The integer solutions are only A and B. The Python check enumerates every possible nonnegative integral magnitude triple, since the squared magnitudes sum to 182 and no magnitude can exceed 13.

At A, $K=8100=90^2$. At B, $K=108900=330^2$. Thus $p_6(B)-p_6(A)=6(108900-8100)=604800$. The value of this gap depends on the tick unit.

### A receiver with access to one exact age

Knowing the count, equal weights and the first five exact moments is essential. One measured age fixes $x=a-12$ and hence $K=(x^3-91x)^2$. Direct factorization yields

$$ (y^3-91y)^2-(x^3-91x)^2 =
(y-x)(y+x)(y^2+xy+x^2-91)(y^2-xy+x^2-91). $$

Put $d=\sqrt{364-3x^2}$. The complete six centered roots, with multiplicity, are

$$\pm x,\quad \pm(-x+d)/2,\quad \pm(-x-d)/2.$$

Add 12 and sort. For example, age 3 gives $x=-9$ and $d=11$, so the magnitudes are 9, 10 and 1. One observed age of 6 gives $x=-6$ and $d=16$, with magnitudes 6, 11 and 5. The returned ages are unlabeled. This retrieves no message contents or unknown weights.

The direct quadratic shortcut uses this special factorization. The more general fact is that an exact root fixes the missing constant of a monic degree-$n$ polynomial once the first $n-1$ power sums are known. Equivalently, subtract that sample's powers and solve the remaining $n-1$ sample problem. This does not mean a lone measurement carries an arbitrary history.

The Python sweep takes 1,001 values of K including the double-root limits. It obtains the family by bisection on three branches, then reconstructs from each of the six ages using both inversion and direct factorization. The largest direct error was below $10^{-12}$ tick in the recorded run. This is numerical agreement on synthetic exact inputs, not instrument accuracy. Near $364-3x^2=0$ the square root makes the direct reconstruction sensitive to small input errors.

### Precision and historical depth

As both records age by $t$ ticks let $s=12+t$. The raw sixth sums are

$$S_A=P(s)-302400,\quad S_B=P(s)+302400,\qquad P(s)=6s^6+5460s^4+496860s^2+3365284.$$

The absolute gap stays fixed. In a two-candidate test with known elapsed time, assume one raw reading whose multiplicative error is bounded by $\epsilon$. Its two possible intervals are disjoint exactly when $(1+\epsilon)S_A<(1-\epsilon)S_B$, or $\epsilon < 302400/P(12+t)$. This threshold scales as $t^{-6}$ for late times. At the illustrative one-part-per-million bound, guaranteed discrimination ends at about 46.370988875 ticks. The integer check covers 46 and 47. Overlap does not imply all readings are ambiguous. A directly centered detector with a known center is a different protocol. Subtracting a baseline after raw precision is lost does not recover that precision.

### Seven packets defeat six moments

The two lists (1,19,28,59,65,90,102) and (2,14,39,45,76,85,103) are reflections around age 52. They share the first six sums 364, 27356, 2299024, 204566180, 18840609424 and 1775731779716. Their seventh sums differ by 97772875200. The construction is in the [Prouhet–Tarry–Escott](https://www.mdpi.com/2227-7390/7/3/227) class. No priority claim is made.

## B. Maxwell fields and the two parity sequences

Use smooth source-free Maxwell fields in three spatial dimensions, flat spacetime, finite energy and sufficiently fast decay to justify each required moment, time derivative and boundary operation. Schwartz initial data suffice. For a finite detector or a source, the omitted boundary or source terms must be restored. The physical inputs are conservation and the trace-free electromagnetic stress-energy tensor, as in [Pope, Electromagnetic Theory II](https://people.tamu.edu/~c-pope/EM611/em611-2010.pdf#page=68) and [University of Nebraska, Conservation Laws](https://tsymbal.unl.edu/sites/unl.edu.cas.physics.tsymbal/files/media/file/section2-Conservation_Laws.pdf). The reductions below are algebraic consequences under these assumptions.

Use SI units, with momentum flux $\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j)$, opposite to the mechanical stress convention. Define

$$M_n=\int r^n u\,d^3x,\quad R_n=\epsilon_0\int r^n(E_r^2+c^2 B_r^2)\,d^3x,\quad F=\int \hat{\mathbf r}\cdot \mathbf S\,d^3x.$$

By continuity $M_1'=F$. From momentum conservation, two integrations by parts give $M_n''=c^2\int\partial_i\partial_j(r^n)\Pi_{ij}\,d^3x$. The Hessian is $nr^{n-2}\delta_{ij}+n(n-2)r^{n-4}x_ix_j$. The trace and radial contractions therefore give, for integers $n\ge2$,

$$M_n''=n(n-1)c^2M_{n-2}-n(n-2)c^2R_{n-2}.$$

In particular $M_6''=30c^2 M_4-24c^2 R_4$. Insert $M_4^{(4)}=24c^4U-8c^2R_2''$ to get

$$\boxed{\frac{M_6^{(6)}}{720}+\frac{c^4}{3}R_2''+\frac{c^2}{30}R_4^{(4)}
=Uc^6=m_{\rm eq}c^8.}$$

This measures the same conserved energy with rescaled units. The raw derivative by itself can have either sign. A negative derivative implies no negative energy.

### Direct Gaussian checks

Set $c=\epsilon_0=1$, $\mathbf v=(-y,x,0)e^{-r^2/2}$. The script differentiates the initial fields through order six with the two curl equations, applies the product rule to the energy and field projections, and integrates polynomials against the Gaussian exactly. The expected recurrence is checked after those calculations. Each entry is divided by $U$.

| Initial electric and magnetic fields | Raw $M_6^{(6)}/720$ | $R_2''/3$ | $R_4^{(4)}/30$ | Total |
|---|---:|---:|---:|---:|
| $\mathbf v,0$ | 7/3 | 8/3 | −4 | 1 |
| $z\mathbf v,0$ | 21 | 8 | −28 | 1 |
| $\nabla\times\mathbf v,0$ | −7/5 | −8/3 | 76/15 | 1 |
| $\mathbf v,\nabla\times(r^2\mathbf v)$ | −2443/369 | −856/369 | 3668/369 | 1 |
| $\mathbf v,-\nabla\times(r^2\mathbf v)$ | −2443/369 | −856/369 | 3668/369 | 1 |

The last two were used in the seventh-rung investigation. Their signed radial flows are opposites. The even derivatives agree at the reversal instant.

### All orders, conditional on the moment recurrence

Set $A_n=M_n^{(n)}/n!$ for $n\ge0$ and $T_n=c^2 n(n-2)R_{n-2}^{(n-2)}/n!$ for $n\ge2$, with $T_2=0$. The recurrence is $A_n+T_n=c^2A_{n-2}$. Successively retaining the corrections gives

$$L_n=A_n+\sum_{j=0}^{\lfloor n/2\rfloor-1}c^{2j}T_{n-2j}.$$

An empty sum is zero. Thus $L_0=U$, $L_1=F$, $L_n=c^2L_{n-2}$, and induction gives

$$L_{2k}=c^{2k}U,\qquad L_{2k+1}=c^{2k}F.$$

The positive mass equivalent is frame dependent. $F$ is a signed volume integral of radial current about the selected origin and need not be conserved. This reduction classifies this particular set of corrected derivatives. It says nothing about independence of all possible observables. Higher spatial moments at a snapshot can still contain information absent from lower ones.

## C. Verification scope

EighthRung.lean has 18 statements, including the centered Newton polynomial with integer factors cleared, single-flash factorization, the 46/47 precision transition, even-ray finite difference, corrected sixth derivative algebra and a conditional induction over a general commutative ring. Interpretation over the reals allows division by nonzero integer factors. The continuum equations and integrations, real root-range reasoning and numerical error checks are outside Lean. See [check_eighth.py](../../scripts/ladder/check_eighth.py) for the symbolic and numerical checks. These are model calculations.
