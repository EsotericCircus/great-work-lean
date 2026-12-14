# The third rung: what \(mc^3\) proves, and what it asks

**13 December 2026 · BROARL / Champion working note · claim ledger, not a new physical law**

**License:** CC BY-NC 4.0 (working note; distinct from the PolyForm Noncommercial Lean source).

## Read from the foundations upward

1. Begin with the familiar rest-energy relation \(E=mc^2\), stating that \(m\) is mass and \(c\) is speed.
2. Check the units before interpreting a new power: \(mc^3\) is \(E\) times a speed. This rules out calling bare \(mc^3\) either energy or a number of bits.
3. Ask what additional premises yield a measurable quantity. For a directed beam, replace object mass with mass-equivalent **density** and specify the direction and surface; the result is energy flux \(\rho c^3\).
4. Choose a physical operation before counting information. A temperature and an erasure protocol turn an energy **budget** into a bound on ideal reset operations. A receiver and a joint distribution are needed to measure information conveyed.
5. Try to break each interpretation: opposite beams defeat a direction-free flux claim; equal-energy channels can have different mutual information. The unbroken algebra stays; stronger physical or semantic readings remain questions.

Each step adds a premise in plain sight. A reader can stop at any step and still know exactly which claim has been established.

## One sentence to carry into the room

\(E=mc^2\) assigns rest energy to a mass. Multiplying by a speed gives \(mc^3=Ec\), whose units are energy times speed. A **mass-equivalent density** moving as a directed beam gives a different, useful quantity, \(F=\rho c^3\), with units of energy flux. Neither equality says that energy is information. A specified encoding or erasure process is the bridge to an information measure.

This retains the project's sequence: failed universal readings become **bricks** with reopen conditions; the remaining conditional relationships form a useful bridge; their interpretation is checked against measurements rather than won by metaphor.

## Demonstration 1: the unit brick

| Expression | Units in SI | What it can be |
|---|---|---|
| \(mc^2\) | \(\mathrm{kg\,m^2/s^2}=\mathrm J\) | Rest energy for mass \(m\). |
| \(mc^3\) | \(\mathrm{kg\,m^3/s^3}=\mathrm{J\,m/s}\) | Energy multiplied by speed; it needs further structure to become a flux or a count. |
| \(mc^4\) | \(\mathrm{kg\,m^4/s^4}=\mathrm{J\,m^2/s^2}\) | Yet another quantity; neither energy nor time by itself. |

The merged Lean module proves the dimensional statement \(\dim(mc^n)=\dim(E)\iff n=2\), and its new bridge module proves \(\dim(mc^3/\varepsilon)=\dim(c)\) when \(\varepsilon\) is an energy. Merely writing \(E_3:=mc^3\) proves an identity for a newly *defined* \(E_3\); it does not make \(E_3\) the same physical energy as \(E=mc^2\). Setting \(c=1\) in natural units collapses numerical forms, while their dimensions and physical readings still need to be restored.

**Concrete check:** for \(m=1\,\mathrm{kg}\), \(c=299{,}792{,}458\,\mathrm{m/s}\), \(mc^2=8.987551787\times10^{16}\,\mathrm J\), whereas \(mc^3=2.694400242\times10^{25}\,\mathrm{J\,m/s}\). These numbers cannot be compared as two energies.

## Demonstration 2: a real third-power construction

For a collimated electromagnetic beam in vacuum, arriving perpendicular to an area, energy density \(u\) transported at speed \(c\) gives \(F=uc\). Define mass-equivalent **density** \(\rho=u/c^2\). Then

\[
F=uc=\rho c^3,\qquad [F]=\mathrm{W/m^2}.
\]

The new factor \(1/\mathrm{m^3}\) in \(\rho\) is essential. Object mass \(m\) alone does not give an energy flux. At an illustrative irradiance of \(1361\,\mathrm{W/m^2}\), the corresponding \(u=4.540\times10^{-6}\,\mathrm{J/m^3}\) and \(\rho=5.051\times10^{-23}\,\mathrm{kg/m^3}\) reproduce \(F=1361\,\mathrm{W/m^2}\). This is an algebraic calibration, not a measurement of information in sunlight.

**Break-test:** two equal beams travelling in opposite directions can have positive total energy density and zero *net* flux through the chosen plane. Thus \(\rho c^3\) is not the net flux of an arbitrary radiation field. Direction and boundary geometry belong in the premises.

## Demonstration 3: the information bridge, with its price displayed

At temperature \(T\), an ideal logically irreversible one-bit reset has Landauer lower-bound heat \(\varepsilon=k_B T\ln2\) under its stated thermodynamic assumptions. At \(300\,\mathrm K\), \(\varepsilon\approx2.871\times10^{-21}\,\mathrm J\). Consequently, an energy budget \(E\) can pay for **at most** \(E/\varepsilon\) such ideal minimum-cost erasures; this is an erasure-operation budget, not the number of bits stored in the matter.

For a perfectly captured and converted beam, the ideal upper-bound rate per area is

\[
N_{\rm erase}/(A\,t)\ \le\ F/\varepsilon=\rho c^3/(k_B T\ln2).
\]

At the illustrative \(1361\,\mathrm{W/m^2}\) and \(300\,\mathrm K\), the right side is \(4.741\times10^{23}\) ideal bit erasures per square metre per second. Real devices incur additional losses. In contrast \(mc^3/\varepsilon\) has units **bit times speed**, not bits or bits per second. Dividing it by \(c\) returns the \(mc^2\) erasure budget; this does not reveal a new information law.

## Demonstration 4: why energy cannot determine meaning

Let \(X\) and \(Y\) be fair binary variables in an abstract channel experiment using the same energy allowance in two protocols. In protocol A, \(Y=X\), so the mutual information \(I(X;Y)=1\) bit. In protocol B, \(Y\) is independent of \(X\), so \(I(X;Y)=0\) bits. Equal allowed energy does not fix the statistical relationship. To study *semantic* information, one must also specify the states, encoding, observer, task, and a test of whether distinctions survive a change of representation. A vector space or a “semantic gravity” metric may be useful **chosen models** once those objects and measurements are defined; their names do not supply a physical coupling constant.

## What is already closed, and what is still open

| Statement | Status | Reopen or completion condition |
|---|---|---|
| \(mc^3\) is energy, bare stored bits, or bare deep time. | **Bricked in the stated SI reading** by dimensional analysis. | Supply the missing physical factors and precisely define the new observable. |
| \(\rho c^3\) is directed energy flux under normal collimated propagation. | **Conditional physical model**; its algebra is in Lean. | Check field geometry, energy density, direction, and measured flux. |
| \(\rho c^3/\varepsilon\) is a Landauer-optimal erasure-budget flux. | **Conditional bound**, not observed information flux. | Specify temperature, capture efficiency, operation, and measured heat. |
| The team's Da Vinci bridge and Escher stairs organize the bricked claims into an inquiry. | **Method and analogy**; the underdetermination result is formal in its own model. | Write a state map, held-out predictions, and shuffled controls before claiming cross-domain equivalence. |
| Energy *is* information, or \(mc^3\) measures comprehension in semantic space. | **Open hypothesis**, no theorem or measurement here establishes it. | Define an information variable and an operational energy–information law that beats controls on held-out data. |

## One coherent route onward

Keep three maps in view: **physical** \((m,c,\rho,F,T,\varepsilon)\), **informational** \((X,Y,I(X;Y),\text{erasure protocol})\), and **epistemic** \((\text{observer},\text{representation},\text{prediction},\text{failed-claim ledger})\). A bridge must state which map goes where, what it preserves, and where it fails. The \(c^4\) work can then follow without calling \(mc^4\) “time”: the merged Lean module already gives a time-dimensioned expression \(G^2m^3/(\hbar c^4)\) and a conditional Hawking-model identity linking lifetime to a gravitational time scale times horizon entropy in nats. That is a separate, scoped next chapter.

**Public sources checked:** [Lean ladder](https://github.com/EsotericCircus/great-work-lean/blob/main/GreatWorkLean/MassSpeedPowerLadder.lean); [merged epistemic bridge](https://github.com/EsotericCircus/great-work-lean/blob/main/GreatWorkLean/MassSpeedPowerEpistemicBridge.lean); [team white paper](https://github.com/EsotericCircus/great-work-lean/blob/main/docs/WHITE_PAPER_MASS_SPEED_POWER_LADDER.md). The GitHub merge commit `e32fd0f` has a completed successful Lean 4 CI run; that verifies the formal build, not the proposed physical or semantic bridges. The bricks/Da Vinci/Escher synthesis is a working interpretation of team notes and is not a Lean theorem.
