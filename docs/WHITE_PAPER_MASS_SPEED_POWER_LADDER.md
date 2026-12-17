# From Energy to Information: The $mc^2 \to mc^3 \to mc^4$ Ladder

**License:** CC BY-NC 4.0 (White Paper Text) · PolyForm-Noncommercial-1.0.0 (Lean 4 Proofs) · Commercial license required for revenue-generating use  
**Status:** Verified in `v0.4.0` — built and axiom-audited out-of-tree on two independent machines, cold-checked on a third, and verified in CI (`GreatWorkLean/MassSpeedPowerLadder.lean`, Lean `v4.36.0` + Mathlib `v4.36.0`)

---

## Abstract

$E = mc^2$ reads mass as energy. This paper sets out a power-of-$c$ ladder—$mc^2$ (energy), $mc^3$, and $mc^4$—whose readings as information and deep time are **hypotheses** (`[HYPOTHESIS]`). What is machine-checked in Lean 4 is the arithmetic and dimensional skeleton: each rung carries a distinct physical dimension $(1, n, -n)$ in $(M, L, T)$, only $n = 2$ has the dimension of energy, and each rung equals the one below times $c$. A Landauer-style erasure-budget comparison can be constructed for $mc^2$ at a chosen temperature; multiplying that comparison by $c$ yields a quantity in $\text{bit}\cdot\text{m}/\text{s}$. No theorem here identifies $mc^3$ with stored information, information flux, or $mc^4$ with deep time.

---

## The Ladder

| Rung | Expression | Conceptual Reading | Epistemic Status of the Reading |
| --- | --- | --- | --- |
| 2 | $mc^2$ | Energy; "surface, the flat map" | Energy is standard physics (`[FORMAL]`/`[OBSERVED]`). "Surface" is `[METAPHOR]`. |
| 3 | $mc^3$ | Information; "volume, imagination" | `[HYPOTHESIS]` (information); `[METAPHOR]` (volume). |
| 4 | $mc^4$ | Deep time; "the holographic" | `[HYPOTHESIS]`, no formal bridge yet. |

**Central candidate claim:** Energy and information are interchangeable, viewed respectively from a boundary surface and from inside a volume (`[HYPOTHESIS]`).

---

## 1. Dimensional Orthogonality and Natural-Unit Collapse

Represent a physical dimension as an exponent triple $(M, L, T) \in \mathbb{Z}^3$: mass is $(1, 0, 0)$, speed is $(0, 1, -1)$, energy is $(1, 2, -2)$, and rung $n$ of $m c^n$ is $(1, n, -n)$.

- Rung $n$ has the dimension of energy **if and only if** $n = 2$ (`dimMassSpeedPow_eq_energy_iff`). Distinct rungs are distinct physical quantities (`dimMassSpeedPow_injective`).
- Simultaneously, the same table records `dimMassSpeedPow 3 = dimEnergy + dimSpeed` (`dimMassSpeedPow_three`): rung 3 is not a "wrong energy," it is a distinct quantity one factor of $c$ higher (`[FORMAL]`).
- In natural units where $c = 1$, the *numerical expressions* of every rung equal $m$ (`powerLadder_one`). That collapse belongs strictly to the unit convention; it does not show that the rungs represent the same physical observable (`[FORMAL]` for the arithmetic; *"everything amounts to one"* is `[METAPHOR]`).

---

## 2. Landauer Erasure Budget, Worded Carefully

By Landauer's principle, erasing one bit of information dissipates at least $\varepsilon = k_B T \ln 2$ of heat ($\approx 2.871 \times 10^{-21}\text{ J}$ at $T = 300\text{ K}$). An energy $E$ can therefore pay for at most $E / \varepsilon$ bit erasures, ignoring rounding and engineering overhead. For $m = 1\text{ kg}$ at $300\text{ K}$, $mc^2 / \varepsilon \approx 3.13 \times 10^{37}$ erasures.

- **Erasure budget, not stored bits:** $E / \varepsilon$ measures the thermodynamic cost budget for erasure protocols; it does **not** assert that a kilogram of matter contains $3.13 \times 10^{37}$ bits, nor that mass-energy converts into information.
- **Uniform temperature scaling:** The divisor $\varepsilon$ acts identically across every rung via `landauerBits ε (powerLadder m c n) = (m * c ^ n) / ε`.
- **Linearity, not equivalence:** `landauerBits_powerLadder_succ` proves $\text{bits}(mc^{n+1}) = c \cdot \text{bits}(mc^n)$ for every rung and every constant divisor $\varepsilon$. This is algebraic linearity in the numerator, not evidence that $mc^3$ measures information.
- **Bit-speed product:** $mc^3 / \varepsilon$ carries units of $\text{bit}\cdot\text{m}/\text{s}$—neither bits, nor a bit rate ($\text{bit}/\text{s}$), nor a bit flux ($\text{bit}/\text{m}^2/\text{s}$). It is a **bit-speed product**.

---

## 3. A Directed-Beam Flux: $\rho c^3$ (A Separate Construction)

For a **collimated electromagnetic beam in vacuum, propagating normal to a surface**, the energy flux through that surface is $F = u \cdot c$, where $u$ is the energy density. Defining a mass-equivalent density $\rho = u / c^2$ gives:

$$F = \rho c^3 \quad \left[\text{W}/\text{m}^2 = \text{kg}/\text{s}^3\right]$$

Calibrating against solar irradiance at Earth ($\approx 1361\text{ W}/\text{m}^2$, NASA total solar irradiance): $u \approx 4.54 \times 10^{-6}\text{ J}/\text{m}^3$, $\rho \approx 5.05 \times 10^{-23}\text{ kg}/\text{m}^3$, and $\rho c^3$ returns $1361\text{ W}/\text{m}^2$. Dividing by $\varepsilon$ gives an **ideal erasure-budget flux** of $\approx 4.7 \times 10^{23}\text{ bit}/\text{m}^2/\text{s}$ at $300\text{ K}$ *if* all incident energy were captured and spent on Landauer-optimal erasure. It is not an observed information flux carried by sunlight.

Scope and limits of this construction:

- **Directional dependence:** A field whose components move in multiple directions can produce a net flux through a surface far below $\rho c^3$ (even zero). Incidence angle and directional collimation matter; $F = u \cdot c$ is an idealization for the normal, collimated vacuum case (`[CHOSEN]`).
- **Distinct from object-level $mc^3$:** Because $\rho c^3 = (mc^3) / V$, the construction introduces a spatial density, a volume $V$, and a crossing geometry. It does **not** turn the object-level rung $mc^3$ into a physical flux.
- **No bridge to information measurement:** $\rho c^3$ provides a dimensionally valid energy-flux analogue of the third power of $c$ for a directed radiation field. Neither this construction nor anything in the Lean module shows that $mc^3$ measures information (`[HYPOTHESIS]`).

---

## 4. Neighboring Appearance: $c^3$ in Black-Hole Horizon Entropy

For a **black-hole horizon** of surface area $A$, the Bekenstein–Hawking entropy is

$$S = \frac{k_B c^3 A}{4 G \hbar}$$

giving a bit-equivalent capacity of $c^3 A / (4 G \hbar \ln 2) \approx 1.381 \times 10^{69}\text{ bits}/\text{m}^2$ of horizon area ($= 1 / (4 \ln 2 \cdot \ell_P^2)$).

- **Horizon scope only:** Extending an area bound to arbitrary non-horizon regions requires additional physical assumptions outside the scope of this note.
- **Dimensional neighbor, not confirmation:** Although $c^3$ appears in the numerator, mass $m$ does not appear in this formula. It is a dimensional neighbor (`[HYPOTHESIS]`: theoretical result, untested directly), not empirical or theoretical support for $mc^3$.
- **Open question:** Why holographic entropy bounds scale with surface area $A$ while the ladder intuition speaks of volume remains unresolved; either the ladder's "volume" is not physical 3-space volume, or the area law reflects one boundary projection of a higher-dimensional relation.

---

## 5. What Lean Checks (`GreatWorkLean/MassSpeedPowerLadder.lean`)

`GreatWorkLean/MassSpeedPowerLadder.lean` contains **19 public theorems** and **6 definitions** (`dimMass`, `dimSpeed`, `dimEnergy`, `dimMassSpeedPow`, `powerLadder`, `landauerBits`) across three sections:

1. **Dimensional exponent triples (`ℤ × ℤ × ℤ`):** `dimMassSpeedPow_eq_add_smul`, `dimMassSpeedPow_succ`, `dimMassSpeedPow_two`, `dimMassSpeedPow_eq_energy_iff`, `dimMassSpeedPow_injective`, `dimMassSpeedPow_three`, `dimMassSpeedPow_three_ne_energy`.
2. **Real power ladder & directed-beam identity:** `powerLadder_succ`, `powerLadder_four`, `powerLadder_one`, `powerLadder_pos`, `powerLadder_strictMono` (ordering bare real values of distinct dimensions; depends on chosen units), and `directedBeamFlux_eq` (`(ρ * c ^ 2) * c = ρ * c ^ 3`, recording only the one-line algebraic substitution $u = \rho c^2$ without modeling electromagnetic geometry or collimation).
3. **Landauer erasure budgets:** `landauerBits_pos`, `landauerBits_add`, `landauerBits_mul_cost`, `landauerBits_two_mul_cost`, `landauerBits_powerLadder_three`, `landauerBits_powerLadder_succ`.

---

## 6. Epistemic Claim Ledger

| Claim / Result | Epistemic Tier | Where Verified / Source | Scope and Boundaries |
| --- | --- | --- | --- |
| Dimensions of $mc^2, mc^3$; rungs distinct; only $n = 2$ is energy | `[FORMAL]` | `MassSpeedPowerLadder.lean` | Exact integer exponent-triple arithmetic in `ℤ × ℤ × ℤ`. |
| Ladder recursion; numerical coincidence at $c = 1$; `(ρ * c ^ 2) * c = ρ * c ^ 3` | `[FORMAL]` | `MassSpeedPowerLadder.lean` | Pure real algebra (`powerLadder_one`, `directedBeamFlux_eq`). Unit collapse does not equate physical observables. |
| $\text{bits}(mc^3) = c \cdot \text{bits}(mc^2)$ (linearity of erasure budget) | `[FORMAL]` | `MassSpeedPowerLadder.lean` | Follows from `E / ε` linearity (`landauerBits_powerLadder_succ`), not physical equivalence. |
| Landauer bound: erasing 1 bit dissipates $\ge k_B T \ln 2$ | `[HYPOTHESIS]` | Landauer (1961) theory | Established theoretical bound; treated as parameter $\varepsilon > 0$ in Lean. |
| Specific erasure protocols approach the Landauer bound | `[OBSERVED]` | Bérut et al. (2012) | Observed for the tested colloidal-particle protocol, not universal across unbuilt hardware. |
| Solar irradiance $\approx 1361\text{ W}/\text{m}^2$ at Earth | `[OBSERVED]` | NASA TSI measurements | Empirical radiative flux calibration used for Section 3 arithmetic. |
| Flux $F = u \cdot c$ for a collimated beam, normal incidence, vacuum | `[CHOSEN]` | Classical electromagnetism idealization | Model idealization; only the algebraic step `(ρ * c ^ 2) * c = ρ * c ^ 3` is in Lean (`directedBeamFlux_eq`). |
| Black-hole horizon entropy $\propto \text{area}$ ($c^3 A / 4 G \hbar$) | `[HYPOTHESIS]` | Bekenstein–Hawking theory | Theoretical horizon result, untested directly; arbitrary non-horizon area bounds are out of scope. |
| Energy and information are interchangeable | `[HYPOTHESIS]` | Unverified conceptual synthesis | Not proven by dimensional or Landauer arithmetic. |
| $mc^3$ measures information | `[HYPOTHESIS]` | Unverified conceptual synthesis | Not supported by anything in Lean; `dimMassSpeedPow_three_ne_energy` shows only that $mc^3$ does not have the dimension of energy. |
| $mc^2$ as "surface," $mc^3$ as "volume," and *"everything amounts to one"* at $c = 1$ | `[METAPHOR]` | Interpretive framing | Excluded from the Lean proof kernel. |
| $mc^4$ measures deep time | `[HYPOTHESIS]` | Unverified conceptual synthesis | No formal or empirical bridge exists yet. |

---

## 7. Invitation to Test Independently

Researchers and physicists are invited to test or falsify the `[HYPOTHESIS]` claims without altering the `[FORMAL]` skeleton:

1. **Test Energy–Information Operational Bounds:** Evaluate whether any physical protocol beyond Landauer erasure connects higher powers of $c$ ($mc^3 / \varepsilon$ or $\rho c^3 / \varepsilon$) to measurable channel capacity or state-space compression rates.
2. **Test Collimation & Incidence Limits:** Verify how angular dispersion and non-normal incidence reduce net radiation energy flux below $\rho c^3$, measuring the boundary between directed Poynting flux and object-level $mc^3$.
3. **Investigate the $mc^4$ Bridge:** Propose or falsify a dimensionally consistent observable at $(M^1 L^4 T^{-4})$ before assigning physical time semantics to rung 4.

## 8. Reproducible follow-up

The [ladder review](ladder/README.md) tests the receiver, radial moments and reflection examples from rungs three through nine. Its Lean statements cover algebra and finite models. The field derivations supply their own assumptions, and the symbolic checks are reproducible in Python. The interpretation of a power of c as information or historical depth remains [HYPOTHESIS].
