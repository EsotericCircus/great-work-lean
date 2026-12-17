# Can a field of light tell us how far back we can see?

Independent test of the mass–speed ladder, rung four. Companion to [DeepTime.lean](../../GreatWorkLean/Ladder/DeepTime.lean). Here the age of a signal means time in a specified inertial frame. The depth of a record means how far back a receiver can recover a correlation with a source. These questions have different answers.

## 1. A clock from the moments of a free electromagnetic field

**Physical inputs.** Work in flat spacetime in three spatial dimensions. Fix a spatial origin and a lab frame. Take a smooth source-free Maxwell field with positive finite energy and finite second spatial moment, with sufficient decay to drop surface terms at infinity. Use SI units, energy density $u$, Poynting vector $\mathbf S$, and momentum-flux tensor $\Pi$ with the opposite sign to the usual Maxwell mechanical stress. The trace-free stress-energy tensor and conservation equations give

$$\partial_t u=-\nabla\cdot\mathbf S,\qquad
\partial_t S_i=-c^2\partial_j\Pi_{ij},\qquad \sum_i\Pi_{ii}=u.$$

The repeated spatial index $j$ is summed. See [C. N. Pope, Electromagnetic Theory II, equations 4.110–4.116](https://people.tamu.edu/~c-pope/EM611/em611-2022.pdf#page=77), which uses $c=1$ for these expressions.

**Derivation.** Define the following all-space integrals, with $\mathbf r$ measured from the chosen origin.

$$U=\int u\,d^3x,\quad
D=\int \mathbf r\cdot\mathbf S\,d^3x,\quad
Q=\int |\mathbf r|^2 u\,d^3x.$$

Here $D$ is a signed position–energy-flow moment. It does not measure Shannon mutual information. The continuity equation gives constant $U$ and, by integration by parts,

$$\dot Q=-\int r^2\nabla\cdot\mathbf S\,d^3x
=2\int\mathbf r\cdot\mathbf S\,d^3x=2D.$$

Likewise,

$$\dot D=-c^2\int r_i\partial_j\Pi_{ij}\,d^3x
=c^2\int \delta_{ij}\Pi_{ij}\,d^3x=c^2U.$$

Thus for $m_{\rm eq}=U/c^2$, the lab energy expressed in mass units,

$$\boxed{\tfrac12\ddot Q=\dot D=m_{\rm eq}c^4}.$$

The dimensions are $\mathrm{J\,m^2/s^2}$. This is a coefficient of a quadratic evolution. It has neither energy units nor time units. The mass here is frame dependent and is not the rest mass of a photon.

Write $K=Uc^2$. Since $K>0$, the parabola has a unique minimum. Completing the square yields

$$Q(t)=Q_*+K(t-t_*)^2,\qquad t-t_*=\frac{D(t)}{K}.$$

This gives a signed time relative to the minimum of this moment. It can point to a future minimum for converging radiation. If the free model applies only over a limited interval, the extrapolated minimum may lie outside that interval. Translating the origin can change the answer. A translating narrow pulse contributes even without spreading. A single measurement of $Q$ alone cannot distinguish the two sides of the minimum.

**Where the interface enters.** For a fixed finite volume $V$ with outward normal $\mathbf n$, the same calculation gives

$$\dot Q_V=2D_V-\oint_{\partial V}r^2\mathbf S\cdot\mathbf n\,dA,\qquad
\dot D_V=c^2 U_V-c^2\oint_{\partial V}\mathbf r\cdot(\Pi\mathbf n)\,dA.$$

A finite receiver needs the crossing terms. Sources, scattering material and cosmological expansion require their own dynamics. No local browser power reading supplies the all-space integrals.

## 2. An explicit failure of history reconstruction

**Chosen ray model.** Three distinguishable packets, each of energy $e$, travel radially in vacuum from the same fixed point. Use the geometric-optics limit, with no loss or interference. Let $a_i$ be their ages in ticks at the reference snapshot. At a later offset $h$ in the same units,

$$D=e c^2\sum_i(a_i+h),\qquad Q=e c^2\sum_i(a_i+h)^2.$$

In this example $D/(Uc^2)$ returns the mean age. For unequal energies the mean is energy weighted. The ratio $Q/(Uc^2)$ is the mean squared age. The duration of one tick sets the time unit.

| Snapshot | Ages | Sum | Sum of squares | Sum of cubes | Oldest |
|---|---|---:|---:|---:|---:|
| A | 1, 4, 4 | 9 | 33 | 129 | 4 |
| B | 2, 2, 5 | 9 | 33 | 141 | 5 |

Both $D/(ec^2)=9+3h$ and $Q/(ec^2)=33+18h+3h^2$ match forever after the snapshot while free flight continues. The full spatial distributions differ. A measurement sensitive to the third radial moment distinguishes this pair because the difference in summed cubes stays 12. There is no claim that this extra measurement suffices for arbitrary histories.

## 3. A receiver test

Take two independently randomized, equally likely binary tags, one old and one recent, on distinguishable streams. A selector outputs one tag. With the older tag as the target, the output has correlation 1 when the older stream is selected and 0 when the recent stream is selected. The raw output is a fair bit in both cases. This changes accessible history without changing the incident field.

For a repeatable experiment, send a fresh randomized tag at each known time, retain a reference log, and record time-stamped outputs. For each lag $\tau$ compare the transmitted tag $X_{t-\tau}$ with $Y_t$. One possible operational definition is

$$T_{\rm read}(\epsilon)=\sup\{\tau\geq0 : I(X_{t-\tau};Y_t)\geq\epsilon\}.$$

This is a chosen statistic of the experiment. Use a positive threshold in bits, report no detected lag if the set is empty, and disclose the range of tested lags. A sparse echo can pass at one delay without revealing anything in between. To guard against chance peaks, preselect the lag range and compare the largest apparent correlations against shuffled reference logs, then repeat on fresh trials. Repeated or predictable tags can create ambiguous delays. This statistic measures access to the source tags, not meaning or causality in arbitrary observational data.

## 4. Synthetic echo test

The companion [echo-test.js](../../scripts/ladder/echo-test.js) implements an example using signed agreement as a simple correlation statistic. Run **node scripts/ladder/echo-test.js**. With tags coded −1 and +1 the score is the mean product of the logged source at lag k and the chosen output. This is an empirical estimate of the cross-moment, separate from the mutual information statistic above.

A seeded pseudorandom generator supplies 16,384 comparisons at each lag from 0 through 600. One stream repeats the source after 436 ticks with independent modeled 10% flips. The other provides unrelated tags. A selector switches which stream is compared to the log. Both streams are present throughout. Constant energy per tag is assumed. No physical power was measured.

| Reading | Score at 436 | Largest absolute score away from 436 |
|---|---:|---:|
| Delayed stream | 0.80969 | 0.02539 |
| Unrelated stream | −0.00757 | 0.02441 |

The strongest absolute score in the delayed stream occurs at the imposed lag. The expected signed agreement there is 0.8, since correct tags contribute +1 and flipped tags contribute −1. In the unrelated stream every lag has expected score zero. Its largest observed absolute score was at 516 by chance. A peak alone does not establish an echo. This single seeded example tests the estimator on synthetic data, without assigning statistical significance to any real observation. The tick count is illustrative and supplies no physical timescale.

## 5. Reproduction and scope

Run **lake build GreatWorkLean.Ladder.DeepTime** with Lean 4.36.0. The file uses core Lean. It checks 11 results about integer polynomial identities, the explicit histories and the finite reader model. The reported dependencies are a subset of propext, Classical.choice and Quot.sound. The calculus above, Maxwell equations, empirical detector behavior and the information-theoretic interpretation are outside that formalization.

The test addresses the [original white paper, Section 7](../WHITE_PAPER_MASS_SPEED_POWER_LADDER.md). A real example of recovering historical evidence from delayed light is [Usuda et al., Light-Echo Spectrum Reveals the Type of Tycho Brahe’s 1572 Supernova](https://doi.org/10.1017/S1743921312015323). Scattering created an extra path in that observation. It illustrates the role of an interface and does not test the free-field identity directly.
