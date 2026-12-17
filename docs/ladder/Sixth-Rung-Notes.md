# Rung six and the fourth spatial moment

## What is being tested

The question is whether $M_4^{(4)}/24$ equals $m_{\rm eq}c^6$ and what the value of $M_4$ records about the ages of several flashes. Throughout, $m_{\rm eq}=U/c^2$ is the mass equivalent of energy in one inertial frame. It is not photon rest mass. $M_k=\int r^k u\,d^3x$ is defined about a fixed spatial origin. For discrete packets use $M_k=\sum_j E_j r_j^k$.

The fourth derivative has units of $\mathrm{J\,m^4/s^4}$. It is dimensionally distinct from energy and time. The derivations below are consequences of stated models, with no claim of discovery priority. The fourth derivative is also distinct from the fourth central moment and from four-point correlation.

## 1. Straight rays, including rays missing the origin

For one straight ray let $\mathbf r=\mathbf r_0+c\hat{\mathbf n}t$ with fixed unit direction, energy $E$, and impact parameter $b$. Choose $a$ so that closest approach occurs at $t=-a$. Then

$$r^4=(b^2+c^2(t+a)^2)^2,\qquad \frac{1}{24}\frac{d^4}{dt^4}(E r^4)=E c^4.$$

This applies to any fixed collection of such rays with constant weights. Summing gives $Uc^4=m_{\rm eq}c^6$. All trajectories must remain in the accounting region, without added sources, loss or scattering. A more general reason is that every even radial moment uses a power of a quadratic, $r^{2k}=(r^2)^k$. The highest coefficient is $c^{2k}$ for any impact parameter. For odd moments the same polynomial argument fails at nonzero impact parameter.

## 2. General vacuum Maxwell fields

Use SI conventions and a smooth source-free solution in three-dimensional flat space with sufficient decay for all integrations, differentiations and weighted boundary terms. The inputs are the standard symmetric trace-free electromagnetic stress-energy tensor and its conservation. See [C. N. Pope, Electromagnetic Theory II, equations 4.110–4.116](https://people.tamu.edu/~c-pope/EM611/em611-2022.pdf#page=77) and [MIT, electromagnetic momentum and Maxwell stress](https://ocw.mit.edu/courses/22-105-electromagnetic-interactions-fall-2005/225368a969b5f565d469525582fdb139_chap3.pdf). The following moment calculation is derived here.

Use the momentum **flux** tensor $\Pi$ with sign opposite to mechanical Maxwell stress. Repeated spatial indices are summed.

$$u=\frac{\epsilon_0}{2}(E^2+c^2B^2),\qquad
\Pi_{ij}=u\delta_{ij}-\epsilon_0(E_iE_j+c^2B_iB_j),\qquad \Pi_{ii}=u.$$

$$\partial_tu=-\partial_i S_i,\qquad \partial_tS_i=-c^2\partial_j\Pi_{ij}.$$

Integrate by parts twice to obtain, for a fixed weight $w$,

$$\frac{d^2}{dt^2}\int w u\,d^3x=c^2\int(\partial_i\partial_j w)\Pi_{ij}\,d^3x.$$

At $w=r^2$ the Hessian is $2\delta_{ij}$ and only the trace contributes. This gives $M_2''=2c^2U$.

At $w=r^4$ the Hessian is $4r^2\delta_{ij}+8x_ix_j$. Define

$$J=\epsilon_0\int[(\mathbf x\cdot\mathbf E)^2+c^2(\mathbf x\cdot\mathbf B)^2]\,d^3x.$$

The second contraction integrates to $\int x_i x_j\Pi_{ij}=M_2-J$ with the volume element understood. This gives

$$M_4''=c^2(12M_2-8J),\qquad
\boxed{\frac{M_4^{(4)}}{24}+\frac{c^2}{3}J''=Uc^4=m_{\rm eq}c^6}.$$

Thus the uncorrected identity holds at a given time exactly when $J''$ vanishes there. The extra term involves the time variation of the radial projections of both fields. This is a consequence of the second-moment identity with the additional tensor contraction retained. A finite aperture requires boundary terms.

### A counterexample checked two ways

In units $c=\epsilon_0=1$, take initial conditions

$$\mathbf E_0=(-y,x,0)g,\quad \mathbf B_0=0,\quad g=\exp(-r^2/2).$$

Both divergences vanish. These are regular vacuum initial data with finite moments. At zero, both radial projections vanish and $\partial_t\mathbf E=0$. By Faraday's law $\mathbf x\cdot\partial_t\mathbf B=-2zg$. Hence $J''=8\int z^2g^2\,d^3x=8U$ by spherical symmetry. It follows that $M_4^{(4)}=-40U$ rather than $24U$. This negative fourth derivative does not imply negative energy.

For an independent calculation, check_sixth.py differentiates the electric and magnetic fields up to order four using only the two curl equations. It differentiates the squared field norms with the product rule, then integrates each polynomial times a Gaussian by exact Cartesian moments. The stress-tensor identity is checked only after computing the derivatives. Each row has zero initial magnetic field. Write $\mathbf v=(-y,x,0)g$.

| Initial electric field | $M_2''/(2U)$ | $M_4^{(4)}/(24U)$ | $J''/(3U)$ | Corrected ratio |
|---|---:|---:|---:|---:|
| $\mathbf v$ | 1 | −5/3 | 8/3 | 1 |
| $z\mathbf v$ | 1 | −7 | 8 | 1 |
| $\nabla\times\mathbf v$ | 1 | 11/3 | −8/3 | 1 |

## 3. How much history survives the fourth moment?

Take five equally energetic packets, travelling radially from a known origin, with ages in ticks. The radial model gives $M_4=m_{\rm eq}c^6\langle a^4\rangle$ in consistent time units. For the two histories A = (1,5,9,17,18) and B = (2,3,11,15,19), the power sums through order four are 50, 720, 11600 and 195684. All four remain identical after every common shift by the binomial theorem. The centered sums are 0, 220, 0 and 13684.

The population variance is 44. The population fourth central moment is 2736.8. The [Pearson kurtosis](https://www.itl.nist.gov/div898/handbook/eda/section3/eda35b.htm) is $311/220$, with no subtraction of 3. Both histories have the same kurtosis, as any reflected pair must.

**A change of interface.** Let $y=a-10$. Record $\sum_{y<0} y^4$ and $\sum_{y>0} y^4$ separately. A gives (7187, 6497) and B gives (6497, 7187). The signed difference is −690 or +690 in tick units to the fourth power. This is an extra directional measurement. It cannot be computed from the four unsplit sums alone. The sign depends on the orientation of the age axis. It says nothing by itself about thermodynamic irreversibility.

### All integer ages and the sharp real interval

Each centered age satisfies $|y|^4\le13684<11^4$. Thus integer ages must be from 0 through 20, inclusive. Exhausting sorted possibilities by fixing the fifth age from the sum proves computationally that exactly A and B survive without any arbitrary age cutoff.

Allow real-valued ages. The [Newton–Girard identities](https://mathworld.wolfram.com/Newton-GirardFormulas.html) yield the polynomial for the five centered roots with only the product $K$ unspecified.

$$f(y)=y^5-110y^3+2629y=K.$$

The first four elementary symmetric coefficients are fixed. Conversely any horizontal line that intersects the graph in five real roots counted with multiplicity produces an admissible history. A and B occur at $K=-2520$ and $+2520$. The symmetric case $K=0$ gives ages about (1.346, 4.075, 10, 15.925, 18.654).

The four extrema are at $\pm a,\pm b$, where $a^2=33-\sqrt{56320}/10$ and $b^2=33+\sqrt{56320}/10$. Since $f(a)\approx5161.42$ and $f(b)\approx-2960.10$, the five-real-root interval is exactly $f(b)\le K\le-f(b)$. Every root is within 10 ticks of the mean since $f(10)=16290$ and the function increases beyond $b$. On the rightmost branch the oldest age increases with $K$. Its sharp range is

$$10+b \le a_{\max}\le 10+z,\qquad z>b,\quad f(z)=-f(b).$$

Numerically this is **17.5320538473 to 19.0493450702 ticks**. The endpoints allow coincident ages. The age bound uses all four moments and the five equal packet assumption. It is not a universal bound on historical depth.

## 4. Audit scope

SixthRung.lean checks 13 discrete identities and conditional reductions in Lean 4.36.0. The real-variable derivation, initial-value physics, sharp real bounds and integration by parts are outside Lean. The Python checks use SymPy 1.14.0 and include exact rational Gaussian tests. The field cases are analytic models, not measurements. See the [review index](README.md) for repository checks.
