# Rung five and the shape of a history

This is an independent test of the [mass–speed ladder](../WHITE_PAPER_MASS_SPEED_POWER_LADDER.md). The physical model is idealized. Its distinguishing feature is that distance along an outgoing ray supplies an age coordinate when the source location and speed are known.

## 1. What the factor of c does

Take noninterfering radial packets of fixed energy $E_j$ emitted from the same stationary origin. At the reference snapshot, their ages are $a_j$. After an additional time $t$ their radii are $r_j=c(a_j+t)$. Assume no new packets, losses, dispersion or scattering. Write $U=\sum_j E_j$, $m_{\rm eq}=U/c^2$, and use energy-weighted averages.

$$M_3(t)=\sum_j E_j r_j^3
=m_{\rm eq}c^5\left[t^3+3\langle a\rangle t^2+3\langle a^2\rangle t+\langle a^3\rangle\right].$$

Thus $M_3'''/6=Uc^3=m_{\rm eq}c^5$. In SI this is $\mathrm{J\,m^3/s^3}$. The physical observable $M_3$ itself is in $\mathrm{J\,m^3}$. The mass here is the total energy equivalent in the lab frame. A photon has zero rest mass. In the Lean gap theorem m denotes the mass equivalent of a single packet.

The constant third derivative forgets all ages. The constant term in the polynomial remembers the raw third moment. A change of the observation time changes that raw value. Centering removes that dependence.

$$\frac{\sum_j E_j(r_j-\bar r)^3}{m_{\rm eq}c^5}
=\langle(a-\bar a)^3\rangle.$$

The right-hand side has units of time cubed. Dividing it by the age standard deviation cubed gives dimensionless [skewness](https://www.itl.nist.gov/div898/handbook/eda/section3/eda35b.htm) if there is nonzero variance. Its sign depends on the orientation of the age axis.

**Geometry test.** A straight ray passing a chosen origin at nonzero closest distance $b$ has $r(t)=\sqrt{b^2+c^2t^2}$. Its cubed radius is smooth and even around closest approach. Its third derivative there is zero, although its energy is positive. This disproves transferring the radial formula unchanged to arbitrary origins and rays. No universal third-moment Maxwell identity is assumed.

## 2. Three equal packets

| Ages in ticks | Sum | Sum of squares | Sum of cubes | Mean cubed deviation |
|---|---:|---:|---:|---:|
| 1, 4, 4 | 9 | 33 | 129 | −2 |
| 2, 2, 5 | 9 | 33 | 141 | +2 |

The profiles reflect about 3. Both variances equal 2. Their skewnesses are $-1/\sqrt 2$ and $+1/\sqrt 2$. Their raw cubic sums differ by 12 at every common subsequent offset. The two-point autocorrelation has value 5 at lag zero and 2 at each of ±3, with no other nonzero values, in both cases.

For three packets of equal known weight write $p_k=\sum_j a_j^k$. The ages, including repeats, are precisely the roots of

$$x^3-p_1x^2+\frac{p_1^2-p_2}{2}x-\frac{p_1^3-3p_1p_2+2p_3}{6}=0.$$

These are [Newton–Girard identities](https://mathworld.wolfram.com/Newton-GirardFormulas.html). The Lean file proves the division-free polynomial and uniqueness for ordered integer ages. The roots recover the age multiset. Packet labels and message contents are outside this measurement.

## 3. Counterexamples from equal sums of powers

Four equal packets already allow ambiguity. The lists (1,5,8,12) and (2,3,10,11) share power sums 26, 234 and 2366. Their fourth sums differ by 720. The equality through degree three survives any common time shift by the binomial theorem.

Five equal packets give an especially strong pair. The lists (1,5,9,17,18) and (2,3,11,15,19) reflect about 10. Their first four power sums are 50, 720, 11600 and 195684. The fifth sums differ by 25200. As reflections, their complete two-point autocorrelations agree. The oldest ages differ by one tick. Related constructions belong to the [Prouhet–Tarry–Escott problem](https://www.mdpi.com/2227-7390/7/3/227).

## 4. A receiver that resolves the ambiguity

For a finite count profile $n_x$, zero outside the known window, measure

$$C_2(L)=\sum_x n_x n_{x+L},\qquad C_3(i,L)=\sum_x n_x n_{x+i}n_{x+L}.$$

Choose the largest separation with positive pair count. Translate the first occupied bin to zero. Only the pair at zero and $L$ can span the whole record. Hence

$$C_2(L)=n_0 n_L,\qquad C_3(i,L)=n_0 n_i n_L,\qquad
n_i=\frac{C_3(i,L)}{C_2(L)}.$$

This uses ordinary products of recorded bin counts, including repeated positions at the endpoints. The spatial third moment sums position cubed times intensity. Triple correlation multiplies three intensities at selected separations. These are different measurements. The latter retains a function of offsets. See [Yellott and Iverson on triple-correlation uniqueness](https://escholarship.org/content/qt55h0930b/qt55h0930b.pdf) for the wider result.

The recovered profile is relative. A known mean age fixes the translation by subtracting the reconstructed profile's mean from the known mean. Noise, missing endpoints, periodic wraparound and finite timing resolution can invalidate the exact calculation. Unobserved flashes cannot be inferred by this identity.

## 5. Reproducible checks

Run **lake build GreatWorkLean.Ladder.FifthRung** with Lean 4.36.0 and **node scripts/ladder/fifth-sweep.js** with a modern Node.js runtime. Neither requires external libraries. The Lean check covers integer algebra, counterexamples, one-dimensional counts and the receiver identity. The sweep uses sorted ages 1 through 19 with repetitions, equivalent to unordered lists of equal-energy packets.

| Packets | Histories | Ambiguous through degree 2 | Through degree 3 | Through degree 4 | Through degree 4 plus all pairs |
|---|---:|---:|---:|---:|---:|
| 3 | 1,330 | 351 | 0 | 0 | 0 |
| 4 | 7,315 | 5,595 | 104 | 0 | 0 |
| 5 | 33,649 | 31,898 | 2,048 | 2 | 2 |

Each ambiguous history is counted once if at least one distinct history with the same packet count gives the same readings. The endpoint calculation recovered all 42,294 relative profiles exactly. This is a mathematical experiment with synthetic records. It provides no experimental measurement of new physics.
