# Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems

Lean 4 formalization of the preprint:

> Brooks A. Butler and Philip E. Paré, *"Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems"*, `arXiv:2310.03289v1` (`math.OC`), October 2023.

All definitions, algorithms, lemmas, theorems, corollaries, sharpness witnesses, and networked epidemic benchmarks are verified inside `namespace Papers.arxiv_2310_03289` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `PaperLib` megatheorems.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing the compiled TeX source of Brooks A. Butler and Philip E. Paré, *"Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems"*, `arXiv:2310.03289v1` (`main.tex`). Every item below pairs a compiling Lean 4 counterexample satisfying all standing model assumptions of `arXiv:2310.03289v1` with the corresponding amended theorem under standard Lean axioms.

---

### 1. Section 3.1 — Lemma 1 (`main.tex` lines 298–305): Closed-Set Boundary Condition vs. Nagumo/Comparison Regularity

- **Compiled source (`arXiv:2310.03289v1`, `main.tex` lines 298–305)**: Definition 3 defines $h_i \in C^k$ to be a $k$-th order node-level barrier function (NBF) if there exist differentiable class-$\mathcal{K}$ functions $\alpha_i^1, \dots, \alpha_i^k$ such that $\psi_i^k(x) \ge 0$ for all $x \in \bigcap_{r=1}^k \mathcal{C}_i^r$, and Lemma 1 (citing Xiao & Belta, *IEEE Trans. Automat. Control* 2021, Theorem 4) states that $\bigcap_{r=1}^k \mathcal{C}_i^r$ is forward invariant.
- **Note**: Requiring the non-strict inequality $\psi_i^k(x) \ge 0$ only on the closed intersection $\bigcap_{r=1}^k \mathcal{C}_i^r$ allows a trajectory starting on the boundary ($\psi_i^{k-1}(x_0) = 0$) to immediately enter the exterior where $\psi_i^{k-1}(x(t)) < 0$ and $\psi_i^k(x(t)) < 0$ (whereas Xiao & Belta 2021 assume regularity/Lipschitz class-$\mathcal{K}$ conditions on an open superset or strict interior/boundary conditions).
- **Lean witness & amended theorems (`HighOrderBarrier.lean`)**:
  - Counterexample: `Papers.arxiv_2310_03289.counterexample_unqualified_lemma1` constructs for every order $k \ge 1$ a constant smooth vector field, a $C^k$ barrier $h$, and linear class-$\mathcal{K}$ functions $\alpha_1, \dots, \alpha_k$ satisfying `IsNthOrderNBF` whose trajectory from the boundary leaves $\bigcap_{r=1}^k \mathcal{C}_i^r$ for all $t > 0$.
  - Amended theorems: `hobfViabilitySet_isForwardInvariantOn_of_nhds` (when $\psi_i^k \ge 0$ holds on a neighborhood of $\bigcap_{r=1}^k \mathcal{C}_i^r$) and `hobfViabilitySet_isForwardInvariantOn_of_strict_boundary` (when $\psi_i^k > 0$ on the boundary where $\psi_i^{k-1} = 0$).

---

### 2. Section 3.2 — Theorem 1 (`main.tex` lines 391–409) & Corollary 1 (`main.tex` lines 704–713): Initial $\psi_i^1(t_0) \ge 0$ Alignment and Trajectory Hypotheses

- **Compiled source (`arXiv:2310.03289v1`, `main.tex` lines 391–409, 704–713)**: Definition 4 requires that for every $\mathbf{x}_i \in \mathcal{C}_i^1 \cap \mathcal{C}_i^2$ there exists $(u_i, u_{\mathcal{N}_i^+}) \in \mathcal{U}_i \times \mathcal{U}_{\mathcal{N}_i^+}$ with $\psi_i^2(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+}) \ge 0$, and Theorem 1 states that $\mathcal{C}_i^1 \cap \mathcal{C}_i^2$ is forward invariant under Assumption 1. Corollary 1 (`main.tex` lines 704–713) transfers this conclusion to the decentralized safety filter (Eq. (35)).
- **Note**: Membership $\mathbf{x}_i(0) \in \mathcal{C}_i^2$ asserts that *some* admissible control makes $\psi_i^1 \ge 0$ at $t = 0$, whereas the applied trajectory control $u_i(t)$ evolving under $\dot{u}_i = d_i(u_i)$ can satisfy $\psi_i^2 \ge 0$ for all $t \ge 0$ while starting at $\psi_i^1(\mathbf{x}_i(0), u_i(0)) < 0$ (choosing a different $u_i(0)$ than the existential witness for $\mathcal{C}_i^2$), causing $h_i(x_i(t))$ to become negative. In addition, the Nagumo/Grönwall comparison step on $(-\delta, 0)$ uses local linear upper bounds $\eta_i(r) \le L_\eta (-r)$ and $\kappa_i(r) \le L_\kappa (-r)$ (automatically satisfied when $\eta_i, \kappa_i$ are locally Lipschitz with $\eta_i(0) = \kappa_i(0) = 0$) together with initial $\psi_i^1(\mathbf{x}_i(0), u_i(0)) \ge 0$. Furthermore, `ccbf_forward_invariant` (and `ccbf_forward_invariant_along`) drops the pointwise existential hypothesis `IsCCBF` and instead assumes `0 ≤ ccbfPsi2` along a pre-given trajectory `(x, u)` as an explicit hypothesis.
- **Lean witness & amended theorems (`CollaborativeCBF.lean`, `CollaborativeQP.lean`, `CollaborativeAlgorithms.lean`, `CollaborativeConvergence.lean`)**:
  - Counterexample: `Papers.arxiv_2310_03289.ccbf_init_psi1_counterexample` exhibits a smooth 1-node `ControlAffineNetwork`, $C^\infty$ CCBF $h_0$, linear class-$\mathcal{K}$ gains, and trajectory starting in $\mathcal{C}_0^1 \cap \mathcal{C}_0^2$ with $\dot{u}_0 = d_0(u_0)$ and $\psi_0^2 \ge 0$ everywhere that exits $\mathcal{C}_0^1$ because $\psi_0^1(0) < 0$.
  - Amended theorems & trajectory witness: `IsCCBF.nonempty_collabSafeControlSet` (linking Definition 4 to collaborative QP feasibility), `ccbf_forward_invariant` / `ccbf_forward_invariant_along` (Theorem 1), `decentralized_collab_forward_invariant` / `decentralized_collab_forward_invariant_along` (Corollary 1, proving all-time filter feasibility and optimality from initial feasibility at $t = 0$ and collaborative product viability `IsCollabViableForNode`), and `sisBenchmark3_equilibrium_trajectory_witness` (concrete 3-node trajectory witness on `sisBenchmark3`).

---

### 3. Section 4.1 — Algorithm 2 (`main.tex` lines 524–535): Constrained-Neighbor Request Reciprocity

- **Compiled source (`arXiv:2310.03289v1`, `main.tex` lines 524–535)**: Line 4 of Algorithm 2 (`main.tex` line 524) assigns $\delta_{ij} \gets \delta_i w_{ij} / \sum_{l \in \mathcal{N}_i^+ \setminus \overline{\mathcal{N}}_i^+} w_{il}$ for all $j \in \mathcal{N}_i^+$, line 5 (`main.tex` line 525) sends $\delta_{ij}$ only to unconstrained neighbors $j \in \mathcal{N}_i^+ \setminus \overline{\mathcal{N}}_i^+$, and lines 10–11 (`main.tex` lines 530–531) update $\bar{c}_{ij} \gets \bar{c}_{ij} + \delta_{ij} + \varepsilon_{ij}$ for all $j \in \mathcal{N}_i^+$.
- **Note**: For an already constrained neighbor $j \in \overline{\mathcal{N}}_i^+$ with $w_{ij} \ne 0$ and $\delta_i \ne 0$, the literal formula on `main.tex` line 524 gives $\delta_{ij} \ne 0$ even though no message $\delta_{ij}$ is sent to node $j$ on `main.tex` line 525, desynchronizing node $i$'s stored $\bar{c}_{ij}$ from node $j$'s stored $\bar{c}_{ij}$ in Algorithm 3 (`main.tex` line 573) and breaking $\sum_{j \in \mathcal{N}_i^+} \delta_{ij} = \delta_i$. Setting $\delta_{ij} = 0$ for $j \in \overline{\mathcal{N}}_i^+$ matches `main.tex` line 525 and preserves pairwise request reciprocity.
- **Lean witness & repaired formalization (`CollaborativeAlgorithms.lean`)**:
  - Discrepancy lemma: `Papers.arxiv_2310_03289.collabLiteralDelta_ne_msg_of_mem`.
  - Synchronized transition & invariant: `collabDeltaMsg`, `collaborateRound`, and `collaborateRound_isSyncedReq`.

---

### 4. Section 4.2 — Theorem 2 (`main.tex` lines 610–612, 630–673): Compactness of $\mathcal{U}_i$ and Source-Node Greedy Trapping

- **Compiled source (`arXiv:2310.03289v1`, `main.tex` lines 610–612, 630–673)**: Assumption 2 assumes only that $\mathcal{U}_i \subset \mathbb{R}^{M_i}$ is nonempty, convex, and closed (not necessarily bounded/compact). Theorem 2 states that if outgoing neighbor constraints are weakly non-interfering, Assumptions 1–2 hold, and $x$ is not a terminally infeasible state, then Algorithm 1 returns at least one safe action for all nodes $i \in [n]$.
- **Discrepancies**:
  1. *Unbounded admissible control set*: Without compactness/boundedness in Assumption 2, $\bar{c}_i = \max_{u_i \in \mathcal{U}_i} c_i(\mathbf{x}_i^+, u_i)$ (Eq. (23), Algorithm 1 line 4) need not exist as a finite maximum (e.g., $\mathcal{U}_0 = [0, \infty)$ with $c_0(x_0, u_0) = 2 u_0$).
  2. *Compact greedy trapping on a 3-node star*: Even when every $\mathcal{U}_i = [0, 1]$ is compact, convex, and nonempty, all coupling vectors are strictly weakly non-interfering, $\mathbf{x}_i \in \mathcal{C}_i^1 \cap \mathcal{C}_i^2$ for all $i$, and $x$ is not terminally infeasible, Algorithm 3 (`main.tex` line 560) intersects $\overline{\mathcal{U}}_{\mathcal{N}_i^-}$ with the full actuation set $\mathcal{U}_i$ rather than node $i$'s locally self-viable subset. On the 3-node inward star $0 \to 1 \leftarrow 2$ (`starCounterNet`), center node `1` splits its deficit $-1/2$ equally as $\delta_{10} = \delta_{12} = -1/4$ in round 1; leaf node `0` (whose barrier $h_0 = \frac{1}{8} - x_0$ requires $u_0 \le \frac{1}{16}$ for self-viability $c_0 = \frac{1}{8} - 2 u_0 \ge 0$) accepts $[1/4, 1] \subseteq [0, 1]$ with zero adjustment $\varepsilon_{10} = 0$. In every outer iteration $\tau + 1 \ge 1$ of `collabSafetyOuterLoop` (evaluating post-step deficits against the updated capabilities on $\overline{\mathcal{U}}_i$ per `main.tex` line 490), $\overline{\mathcal{U}}_0$ stays locked at $[1/4, 1]$ with $\bar{c}_0 = -3/8$, $\mathcal{N}_0^+ = \emptyset$, and $\delta_0 = -3/8 < 0$, so Algorithm 1 never halts even though $u = (0, 0, 1/2)$ and $u = (1/16, 0, 7/16)$ are jointly safe.
- **Lean witnesses & amended theorems (`CollaborativeAlgorithms.lean`, `CollaborativeCounterexamples.lean`, `CollaborativeConvergence.lean`)**:
  - Unbounded $\mathcal{U}_i$ counterexample: `Papers.arxiv_2310_03289.thm2_unbounded_controlSet_counterexample`.
  - Compact 3-node star counterexample on `collabSafetyOuterLoop`: `Papers.arxiv_2310_03289.thm2_compact_greedy_counterexample`.
  - Repaired soundness & convergence theorems: `collabSafety_sound_of_halted` (halted-state soundness), `collabSafety_oneStep_converges_of_feasible` (1-step convergence when initial requests are feasible and preserve capability), and `thm2_repaired_star_converges` (exact halting convergence of `collabSafetyOuterLoop` on `starCounterNet` once source nodes filter to locally self-viable controls $c_i \ge 0$).

---

### 5. Section 5 — Networked SIS Lie Derivatives, Linear Gains, and Boundary Non-Interference (`main.tex` lines 733, 738–753)

- **Compiled source (`arXiv:2310.03289v1`, `main.tex` lines 733, 738–753)**: Section 5 applies Sections 3–4 to $\dot{x}_i = -(\gamma_i + u_i) x_i + (1 - x_i) \sum_{j \in [n]} \beta_{ij} x_j$ with $h_i(x_i) = \bar{x}_i - x_i$, selects linear class-$\mathcal{K}$ gains with $\eta_i, \kappa_i \in \mathbb{R}_{\ge 0}$ (`main.tex` line 733), lists eight Lie-derivative formulas (`main.tex` lines 738–745), and states (`main.tex` lines 749–753) that for all $x \in [0, 1]^n$, $\mathcal{L}_{g_i}\mathcal{L}_{f_k} h_k(x) = (1 - x_k)\beta_{ki} x_i^2 \ge 0$ implies weak non-interference by Definition 5.
- **Discrepancies**:
  1. *Linear class-$\mathcal{K}$ gains (`main.tex` line 733)*: Strict increase in $\mathcal{K}$ requires $\eta_i > 0$ and $\kappa_i > 0$ rather than $\eta_i, \kappa_i \ge 0$ (`c = 0` gives the constant zero map).
  2. *Three Lie-derivative formulas (`main.tex` lines 740, 742, 743, 752)*: Differentiating $\mathcal{L}_{f_i} h_i(\mathbf{x}_i) = -f_i(\mathbf{x}_i) = \gamma_i x_i - (1 - x_i)(\beta_{ii} x_i + \sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j)$ gives:
     - $\mathcal{L}_{f_i}^2 h_i(\mathbf{x}_i) = \bigl(\gamma_i - (1 - 2 x_i)\beta_{ii} + \sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j\bigr) f_i(\mathbf{x}_i)$ (`main.tex` line 740 omits $+\sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j$, matching $\partial_{x_i} \mathcal{L}_{f_i} h_i$ already used correctly in $\mathcal{L}_{g_i}\mathcal{L}_{f_i} h_i$ on `main.tex` line 744);
     - $\mathcal{L}_{f_j}\mathcal{L}_{f_i} h_i(\mathbf{x}_i^+) = -(1 - x_i)\beta_{ij} f_j(\mathbf{x}_j)$ (`main.tex` line 742 carries an extra factor $x_j$);
     - $\mathcal{L}_{g_j}\mathcal{L}_{f_i} h_i(\mathbf{x}_i) = \bigl(-(1 - x_i)\beta_{ij}\bigr)(-x_j) = (1 - x_i)\beta_{ij} x_j$ (`main.tex` line 743 writes $x_j^2$, and `main.tex` line 752 writes $x_i^2$).
  3. *Boundary states in $[0, 1]^n$ (`main.tex` lines 749–753)*: On the boundary $x_i = 0$ (or $x_k = 1$), the coupling vector $a_{ki}(x) = (1 - x_k)\beta_{ki} x_i$ vanishes, so pairwise inner products remain $\ge 0$ (`sis_coupling_inner_nonneg`) while strict weak non-interference $a \cdot a_{ki}(x) > 0$ (Definition 5) holds if and only if $x_i > 0$ and $x_k < 1$ for all $k \in \mathcal{N}_i^-$.
- **Lean witnesses & amended theorems (`NetworkedSIS.lean`, `CollaborativeConvergence.lean`)**:
  - Linear gain characterization: `sisLinearGain_isClassK_iff`.
  - Exact Lie derivatives & 3-node benchmark discrepancy witnesses at `sisBenchInit = (0.04, 0.01, 0.02)`: `sis_nodeLfiSqH` / `sis_nodeLfiSqH_paper_discrepancy`, `sis_nodeLfjLfiH` / `sis_nodeLfjLfiH_paper_discrepancy`, and `sis_ccbfCouplingCoeff` / `sis_ccbfCouplingCoeff_paper_discrepancy`.
  - Boundary non-interference witness & sharp characterizations: `sisBenchmark3_boundary_not_weaklyNonInterfering`, `sis_weaklyNonInterfering_iff`, `sis_isWeaklyNonInterferingAt_iff`, and `sis_isWeaklyNonInterferingAt_of_safe_pos`.

## Source & Attribution

- **Title**: *Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems*
- **Author(s)**: Brooks A. Butler, Philip E. Paré
- **Copyright**: Copyright © 2023 Brooks A. Butler, Philip E. Paré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.03289 (`arXiv:2310.03289v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2310.03289v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers**: Built directly on `Digraph (Fin n)` (`PaperLib.Combinatorics.Digraph.Basic`), finite-dimensional real `L²` inner-product spaces `EuclideanSpace ℝ (Fin d)`, `PiLp 2`, and `WithLp 2` (`Mathlib.Analysis.InnerProductSpace.{Dual,ProdL2}`), Fréchet Lie derivatives (`Dynamics.lieDeriv`), control barrier / forward-invariance predicates (`ODE.IsClassK`, `ODE.IsForwardInvariantOn`, `ODE.IsGlobalForwardODESol`), Grönwall differential inequalities (`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`), and metric nearest-point projections (`VariationalAnalysis.nearestPts`).
- **Simulation plots**: Empirical Runge–Kutta trajectory plots in Figure 2 (`main.tex` lines 756–775) are complemented analytically by exact closed-form Lie derivatives, $[0, 1]^n$ hypercube invariance, one-step `collabSafetyStep` convergence at the benchmark initial state $x_0 = (0.04, 0.01, 0.02)$, collaboration necessity at interior states, and decentralized safety-filter forward invariance on the 3-node networked SIS model.
- **Statement discrepancies**: Where compiled statements in `arXiv:2310.03289v1` require boundary regularity, compactness, initial-value hypotheses, source-node self-viability filtering, or corrected Lie-derivative terms, both the standing-assumption-compliant counterexample to the literal text and the amended theorem are proved; see `## Formalization Notes` for details.

## Module Overview & Source Correspondence (`arXiv:2310.03289v1`)

| Module | Paper Section & Lines (`main.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `NetworkedSystem.lean` | Section 2 (lines 185–266) | `inNeighbors`, `outNeighbors`, `allNeighbors`, `OneHopState`, `TwoHopState`, `ControlAffineNetwork` (Eqs. (6), (9)), `IsLocallyLipschitzNetwork`, `nodeSafeSet` (Eq. (7)), `networkSafeSet` (Eq. (8)), `IsNodeViabilityDomain` (Def. 1), `IsNetworkViabilityDomain` (Def. 2), `witnessNetwork_isViabilityDomain` |
| `HighOrderBarrier.lean` | Section 3 (lines 279–312) | `hobfPsi` (Eq. (10)), `hobfSet`, `hobfViabilitySet` (Eq. (11)), `IsNthOrderNBF` (Def. 3), `counterexample_unqualified_lemma1`, `hobfViabilitySet_isForwardInvariantOn_of_nhds` & `hobfViabilitySet_isForwardInvariantOn_of_strict_boundary` (Lemma 1), `safeSet_mem_of_isNthOrderNBFWith_of_nhds` (Eq. (12)), `doubleInt_nbf_witness` |
| `CollaborativeCBF.lean` | Section 3 (lines 270–278, 313–412) | `nodeLfH`, `nodeLgH`, `nodeHdot`, `nodeLfiSqH`, `nodeLgiLfiH`, `nodeLfjLfiH`, `ccbfCouplingCoeff` (Eq. (17)), `nodeLfiLgiH`, `nodeLgiSqHQuad`, `nodeHddot`, `hasDerivWithinAt_nodeHdot_of_networkTrajectory` (Eq. (13)), `ccbfSelfCapability` (Eq. (18)), `ccbfPsi0`, `ccbfPsi1`, `ccbfPsi2` (Eqs. (14)–(15)), `ccbfPsi2_eq_grouped` (Eq. (16)), `ccbfSet1`, `ccbfSet2` (Eq. (19)), `IsCCBF` (Def. 4), `ccbf_forward_invariant` & `ccbf_forward_invariant_along` (Thm. 1), `ccbf_init_psi1_counterexample` |
| `CollaborativeQP.lean` | Section 4.1 (lines 413–489, 578–606) | `IsCCBF.nonempty_collabSafeControlSet`, `IsCollabSafeControlMinimizer` & `existsUnique_collabSafeControl_of_concaveOn` (Eq. (21)), `outCouplingCoeff`, `IsMaxCapability`, `maxCapability` (Eq. (23)), `couplingL1Weight` (Eq. (26)), `responsibilityShare` (Eq. (25)), `ccbfPsi2_nonneg_of_responsibility_partition` (Eq. (24)), `responsibilityDeficit` (Eq. (32)), `neighborRequestHalfspace` (Eq. (28)), `allNeighborHalfspaces` (Eq. (29)), `IsWeaklyNonInterfering` & `IsWeaklyNonInterferingAt` (Def. 5), `allNeighborHalfspaces_nonempty_of_weaklyNonInterfering` (Lemma 2) |
| `CollaborativeGeometry.lean` | Section 4.2 (lines 474–483, 608–695) | `IsAdmissibleControlSet` (Assumption 2), `IsInfeasibleNeighborConstraint` & `AreJointlyInfeasibleConstraints` (Def. 6), `IsTerminallyInfeasibleState` (Def. 7), `closestHullPoint` & `closestPoint_mem_frontier_of_disjoint`, `coordAdjustment` (Eqs. (30)–(31)), `compromiseBoundaryArc` & `currentCompromiseArc`, Figure 1 planar witness `fig1_individually_feasible_and_halfspaces_nonempty`, `fig1_jointly_infeasible`, `fig1_closestPoint_unique` (Fig. 1) |
| `CollaborativeAlgorithms.lean` | Section 4 (lines 492–577, 696–714) | `coordinateStep` (Alg. 3), `collabDeltaMsg` & `collabLiteralDelta_ne_msg_of_mem`, `collaborateRound` & `collaborateLoop` (Alg. 2), `collabSafetyStep` & `collabSafetyOuterLoop` (Alg. 1), `collabSafety_sound_of_halted`, `collabSafety_oneStep_converges_of_feasible`, `IsDecentralizedSafeControl` & `existsUnique_isDecentralizedSafeControl` (Eq. (35)), `decentralized_collab_forward_invariant` & `decentralized_collab_forward_invariant_along` (Cor. 1) |
| `CollaborativeCounterexamples.lean` | Section 4.2 (Theorem 2, lines 630–673) | `thm2_unbounded_controlSet_counterexample`, 3-node star benchmark `starCounterGraph` / `starCounterNet` / `starBarriers` / `starInitState`, `thm2_compact_greedy_counterexample` |
| `NetworkedSIS.lean` | Section 5 (lines 716–776) | `NetworkedSIS`, `sisGraph`, `sisToNetwork`, `sisVectorField_coord` (Eq. (37)), `sisToNetwork_isLocallyLipschitz`, `sisCube_forwardInvariant`, `sisBarrier` (Eq. (38)), `sisNodeSafeSet` (Eq. (39)), `sisLinearGain_isClassK_iff`, all 8 Lie derivatives (`sis_nodeLfH` through `sis_nodeLfiLgiH`), `sis_weaklyNonInterfering_iff`, `sis_ccbf_forward_invariant`, 3-node benchmark `sisBenchmark3` & `sisBenchmark3_collaboration_needed` |
| `CollaborativeConvergence.lean` | Sections 4–5 synthesis (lines 630–673, 748–759) | `thm2_repaired_star_converges`, `sis_isAdmissibleControlSet`, `sis_isWeaklyNonInterferingAt_iff`, `sis_isWeaklyNonInterferingAt_of_safe_pos`, `sisBenchmark3_init_not_terminallyInfeasible`, `sisBenchmark3_init_collabSafety_oneStep`, `sis_decentralized_collab_forward_invariant`, `sisBenchmark3_equilibrium_trajectory_witness` |
