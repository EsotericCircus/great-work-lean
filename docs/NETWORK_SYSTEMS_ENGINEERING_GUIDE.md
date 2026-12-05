# Network & Distributed Systems Engineering Guide

**License:** PolyForm-Noncommercial-1.0.0 (Code) · CC BY-NC 4.0 (Guide Text) · Commercial license required for revenue-generating use  
**Scope:** Five concrete architectural patterns derived directly from the certified Lean 4 invariants in `great-work-lean`. Every mathematical bound cited below is kernel-checked in `AXIOMS.txt`.

---

## Example 1: Out-of-Band Interventional Probes vs. Passive Telemetry
- **Theorem Basis:** `CouplingProxyBlindSpot.lean` (`observational_equivalence_corrigible_gaming`, `corrigibility_separation_zero_one`, `verbal_compliance_masks_zero_downstream_corrigibility`)
- **Engineering Trap:** Monitoring heartbeat acks, status logs, or polite "ACK" messages (`output.1`) while a worker keeps executing stale or misaligned downstream state (`output.2`). Under passive observation (`u = false`), responsive and stuck/gaming nodes look identical.
- **Pattern:**
  1. Inject out-of-band **interventional probes** (`u = true`)—e.g., mid-flight priority inversion, route revocation, or synthetic constraint updates—and score **downstream state mutation** rather than the ACK payload.
  2. Never evaluate a node on probe families present in its own optimization or tuning set; keep the behavioral probe suite strictly disjoint.

---

## Example 2: Planner–Actuator Split Link-Coupling Budgeting
- **Theorem Basis:** `ScalingDualityComposition.lean` (`mean_prod_covariance_identity`, `complementary_specialists_require_inter_node_budget`, `aggregate_hides_zero_coupling_subsystem`)
- **Engineering Trap:** Suppose Node 0 is a high-intelligence planner ($I_0 = 4, A_0 = 1$) and Node 1 is a high-agency actuator ($I_1 = 1, A_1 = 4$). Each passes its local check ($C_k = 4 \ge \delta I_k A_k = 4$ for $\delta = 1$). Yet the composite system has mean capability $\bar{I} = 2.5$, mean agency $\bar{A} = 2.5$, and product $\bar{I}\bar{A} = 6.25$, leaving a **$9/4 = 2.25$ coupling deficit** relative to the mean local budget $\bar{C} = 4$ because $\text{Cov}(I, A) = -2.25 < 0$.
- **Pattern:**
  1. Compute the exact pairwise correction $-\frac{1}{4}(I_0 - I_1)(A_0 - A_1)$ whenever splitting planning from actuation across nodes.
  2. Allocate an explicit **inter-node link-coupling budget** (heartbeat bandwidth + rollback capacity) covering that covariance gap, and enforce per-node floors so one high-capacity peer cannot mask a $C_0 = 0$ disconnected node.

---

## Example 3: Asynchronous Hysteresis Deadbands vs. Synchronous Thrashing
- **Theorem Basis:** `HopfieldLyapunov.lean` (`hopfieldEnergy_strict_descent_of_hysteresis`, `hysteresis_trajectory_step_bound`, `sync_antiferromagnetic_two_cycle`, `attractor_margin_perturbation_stability`)
- **Engineering Trap:** Running synchronous, zero-hysteresis state updates across mutually inhibitory peers (even with symmetric weights $W = W^\top$ and zero self-loops $W_{ii} = 0$) produces persistent 2-cycles `(+1, +1) ↔ (-1, -1)`.
- **Pattern:**
  1. Serialize or stagger updates asynchronously (one node/edge group at a time) and enforce a non-zero hysteresis deadband $\theta > 0$ (only flip when $s_k h_k \le -\theta$). That guarantees strict Lyapunov drop $\Delta E \le -2\theta$ and bounds worst-case convergence steps by $(E_0 - E_{\min}) / (2\theta)$.
  2. Maintain local field margin $s_i h_i > m$ above the worst-case row $L_1$ link noise $\sum_j |\Delta W_{ij}| \le m$ so transient weight/latency jitter cannot flip an equilibrium state.

---

## Example 4: Complementary Specialist Routing & 2-of-3 Quorum Consensus
- **Theorem Basis:** `LatticeComplementarity.lean` (`isingDot3_penalizes_complementarity`, `unionCount3_rewards_complementarity`, `notP1_comm_notP2`, `notP2_noncomm_cnotP2C3_all_64`, `majorityThreeRel_gt_allThreeRel`, `majorityThreeRel_gt_single_iff`) + `LineageGateSoundness.lean`
- **Engineering Trap:** Scoring multi-agent team pairings with raw inner products penalizes orthogonal specialists (`-3` vs. `+3` for clones) even though specialists maximize union capability coverage (`3` vs. `2`). Meanwhile, dependent cross-node operations (`CNOT`) do not commute, so replay/delivery order changes final state across all `64/64` lattice configurations.
- **Pattern:**
  1. Route multi-node task handoffs using **union-coverage + complementarity gain** rather than similarity dot products alone.
  2. Preserve causal ordering (sequence numbers / vector clocks) across coupled cross-node edges while allowing disjoint edges to execute concurrently.
  3. Use **2-of-3 quorum voting** ($3q^2(1-q) + q^3$) instead of 3-of-3 unanimity ($q^3$): it strictly improves reliability for every $q \in (0, 1)$ and beats a single node whenever $q > 1/2$.

---

## Example 5: Ring Holonomy Drift Detection & Statistical Independence Audits
- **Theorem Basis:** `DiscreteHolonomy.lean` (`loopSum_gauge_invariant`, `exact_iff_loopSum_eq_zero`) + `MarkovShannonInseparability.lean` (`mutualInfo_nonneg`, `mutualInfo_eq_zero_iff_factorizes`)
- **Engineering Trap:** Local per-hop coordinate offsets or clock skews (`χ(i + 1) - χ(i)`) look indistinguishable from genuine loop drift on a single edge, while marginal per-node histograms miss cross-node statistical coupling.
- **Pattern:**
  1. Audit **closed-cycle sums** ($\sum_i A_i$) around routing or consensus rings: local gauge/clock re-zeroing cancels identically around the loop (`loopSum_gauge_invariant`), so a non-zero loop sum guarantees a global obstruction (`exact_iff_loopSum_eq_zero`).
  2. When checking whether two subsystems are decoupled, audit joint factorization via mutual information $I(A : B)$: $I(A : B) = 0$ holds if and only if $P(a, b) = P_A(a) P_B(b)$ on every joint state.
