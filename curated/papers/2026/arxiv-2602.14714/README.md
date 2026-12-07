# Formalization of *Distributed Multi-Step Model Predictive Control for Consensus* (`arXiv:2602.14714` v1)

This directory contains a Lean 4 formalization of Navid Noroozi, *Distributed Multi-Step Model
Predictive Control for Consensus* (`arXiv:2602.14714`, v1), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero non-standard axioms. All
compiled claims are addressed, with formal counterexamples and sharp repaired statements for
literal edge-case discrepancies (including literal sufficiency of Theorems 1 and 2 without uniform
weights or continuous selection) documented under `## Formalization Notes`.

## Source & Attribution

- **Title**: *Distributed Multi-Step Model Predictive Control for Consensus*
- **Author(s)**: Navid Noroozi
- **Copyright**: Copyright © 2026 Navid Noroozi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14714 (`arXiv:2602.14714`, v1); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, assumptions, lemmas, propositions, theorems, and corollaries from
`asymptotic_consensus.tex` (up to `\end{document}`) are formalized.
Empirical simulation plots and solver timing tables in Section 9 are omitted as non-theorem
numerical illustrations.

## Module Structure

- [Papers/arxiv_2602_14714.lean](Papers/arxiv_2602_14714/): Top-level export module re-exporting all
  eight submodules below.
- [Preliminaries.lean](Papers/arxiv_2602_14714/Preliminaries.lean): Class $\mathcal{KL}$ comparison functions (`Dynamics.IsClassKL`, building on `ODE.IsClassK`/`ODE.IsClassKInf`), directed graphs, joint spanning-tree connectivity (Assumption 2), local neighbor hulls (via `_root_.Digraph.closedInNeighbors`), local barycenters, global convex hull, intrinsic-interior geometry, disagreement diameter $V$ (Lemma 1), and asymptotic consensus (Definition 3).
- [MoreauConsensus.lean](Papers/arxiv_2602_14714/MoreauConsensus.lean): Moreau strict convexity (Assumptions 3 and 4), one-step hull monotonicity (Lemma 2), and necessity and sufficiency conditions for asymptotic consensus (Theorem 1), including explicit counterexamples and repaired theorems.
- [MultiStepMPC.lean](Papers/arxiv_2602_14714/MultiStepMPC.lean): Multi-agent rollouts, $\mathcal{K}$-boundedness (Assumption 1), admissible finite-step control laws (Definition 1), asymptotic barycenter tracking (Definition 2), finite-step control Lyapunov decay (Proposition 1), the local multi-step OCP (Problem 1, using `Matrix.quadNormSq`), feasible and primary-optimal terminal sets (Definition 4), and the four-agent unit-square impossibility result (Proposition 2).
- [Lexicographic.lean](Papers/arxiv_2602_14714/Lexicographic.lean): Interiority measure $\phi_{i,j}$,
  $\delta_{\mathrm{lex}}$-suboptimal terminal sets (Remark 7), two-stage lexicographic selection
  (Algorithm 2), relative-interior existence (Assumption 5), Lemma 3,
  counterexample to the feasible-vs-primary-optimal gap, recursive closed-loop trajectory
  producers, and consensus under lexicographic selection (Theorem 2).
- [LtiReachability.lean](Papers/arxiv_2602_14714/LtiReachability.lean): $M$-step controllability block matrix, smallest
  singular value $\sigma_{\min}(C)$, surjective Euclidean ball-image estimate, and open-loop
  $M$-step reachability balls for discrete-time linear systems (Lemma 4).
- [LinearIntegrators.lean](Papers/arxiv_2602_14714/LinearIntegrators.lean): Explicit LTI controllability and
  slack-steering conditions (Corollary 1 and Remark 8), explicit horizons and automatic RI
  existence for single-integrators (Corollary 2) and double-integrators (Corollary 3), explicit
  uncorrected-horizon and velocity-growth counterexamples, and asymptotic consensus corollaries.
- [IntegratorClosedLoop.lean](Papers/arxiv_2602_14714/IntegratorClosedLoop.lean): Recursive closed-loop lexicographic DMPC
  trajectory producers for general LTI, single-integrator, and velocity-bounded double-integrator
  agents, the continuous one-step primary-optimal map `Dynamics.singleIntegratorPrimaryMap` ($M = 1$),
  and unconditional and repaired asymptotic consensus theorems across all three linear models.
- [Theorem2Counterexample.lean](Papers/arxiv_2602_14714/Theorem2Counterexample.lean): Explicit 8-agent 1D single-integrator
  ($M = 2$) counterexample establishing that the literal hypotheses of Theorem 2, Corollary 1, and
  Corollary 2 do not imply asymptotic consensus without uniform positive convex-combination weights
  or a continuous selection law.

## Source Correspondence

| Source item (`asymptotic_consensus.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 2 (Comparison functions) | `ODE.IsClassK`, `ODE.IsClassKInf` (`PaperLib.Analysis.ODE.ControlBarrier`), `Dynamics.IsClassKL` | `Preliminaries.lean` |
| Assumption 1 ($\mathcal{K}$-boundedness) | `Dynamics.IsKBounded`, `Dynamics.isKBounded_add_linear` | `MultiStepMPC.lean` |
| Assumption 2 (Joint spanning-tree connectivity) | `Digraph.HasDirectedSpanningTree`, `Digraph.HasJointSpanningTree` | `Preliminaries.lean` |
| Definition 1 (Admissible finite-step control law) | `Dynamics.IsAdmissibleFiniteStepControlLaw`, `Dynamics.closedLoopOuter` | `MultiStepMPC.lean` |
| Definition 2 (Asymptotic barycenter tracking) | `Dynamics.TracksBarycenterAsymptotically`, `Dynamics.TracksBarycenterInnerTime` | `MultiStepMPC.lean`; see Formalization Notes §1 |
| Proposition 1 (Finite-step CLF decay) | `Dynamics.fsCLF_decay_outer_index`, `Dynamics.fsCLF_decay_inner_index` | `MultiStepMPC.lean`; see Formalization Notes §2 |
| Lemma 1 (Diameter is a proper set-Lyapunov candidate) | `Dynamics.disagreementDiam_eq_zero_iff`, `Dynamics.lipschitzWith_disagreementDiam`, `Dynamics.disagreementDiam_bounds` | `Preliminaries.lean` |
| Definition 3 (Asymptotic consensus) | `Dynamics.AchievesAsymptoticConsensus`, `Dynamics.achievesAsymptoticConsensus_iff_limsup_eq_zero` | `Preliminaries.lean` |
| Assumption 3 (Strict convexity) | `Dynamics.SatisfiesHullInclusion`, `Dynamics.SatisfiesRIStrictness`, `Dynamics.SatisfiesMoreauStrictConvexity`, `Dynamics.SatisfiesUniformMoreauStrictConvexity` | `MoreauConsensus.lean` |
| Theorem 1 (Necessary and sufficient conditions for asymptotic consensus) | `Dynamics.achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity`, `Dynamics.achievesAsymptoticConsensus_of_continuous_strictConvexity`, `Dynamics.satisfiesHullInclusion_of_local_globalHull_invariant`, `Dynamics.hasDirectedSpanningTree_unionFrom_of_hullInclusion_consensus` | `MoreauConsensus.lean`; see Formalization Notes §3–5 |
| Problem 1 (Local OCP), Algorithm 1 (Distributed MPC routine) | `Dynamics.ocpCost`, `Dynamics.IsOCPFeasible`, `Dynamics.isOCPFeasible_of_afcl`, `Dynamics.IsDMPCFeasibleTrajectory` | `MultiStepMPC.lean` |
| Assumption 4 (Hull condition), Lemma 2 (One-step hull bound) | `Dynamics.globalHull_succ_subset_of_satisfiesHullInclusion`, `Dynamics.disagreementDiam_antitone_of_satisfiesHullInclusion`, `Dynamics.disagreementDiam_antitone_of_isDMPCFeasibleTrajectory` | `MoreauConsensus.lean`, `MultiStepMPC.lean` |
| Proposition 2 (Impossibility of RI strictness from baseline OCP) | `Dynamics.impossibilityStep0_isOCPFeasible`, `Dynamics.impossibility_ri_strictness_from_ocp` | `MultiStepMPC.lean` |
| Definition 4 (Feasible terminal set), Remark 7 (Lexicographic tolerance) | `Dynamics.feasibleTerminalSet`, `Dynamics.primaryOptimalTerminalSet`, `Dynamics.suboptimalTerminalSet` | `MultiStepMPC.lean`, `Lexicographic.lean` |
| Assumption 5 (RI existence on feasible terminal set) | `Dynamics.SatisfiesRIExistence` | `Lexicographic.lean` |
| Lemma 3 (Lexicographic selection yields RI strictness) | `Dynamics.lexicographicSelection_mem_intrinsicInterior`, `Dynamics.lexicographicSelection_primaryOptimal_mem_intrinsicInterior`, `Dynamics.lexicographicSelection_suboptimal_mem_intrinsicInterior`, `Dynamics.lexicographicSelection_feasible_mem_intrinsicInterior` | `Lexicographic.lean`; see Formalization Notes §6 |
| Theorem 2 (Consensus under OCP with lexicographic selection) | `Dynamics.exists_lexicographicDMPCTrajectory_primaryOptimal`, `Dynamics.exists_lexicographicDMPCTrajectory_feasible`, `Dynamics.satisfiesMoreauStrictConvexity_of_lexicographicDMPC`, `Dynamics.achievesAsymptoticConsensus_of_lexicographicDMPC_uniform`, `Dynamics.achievesAsymptoticConsensus_of_lexicographicDMPC_continuous`, `Dynamics.lexicographicDMPC_primaryOptimal_exists_and_consensus_uniform`, `Dynamics.exists_counterexample_theorem2_primaryOptimal_lexicographic`, `Dynamics.exists_counterexample_theorem2_compact_primaryOptimal_lexicographic`, `Dynamics.necessity_hullInclusion_of_lexicographicDMPC`, `Dynamics.necessity_unionFrom_of_lexicographicDMPC` | `Lexicographic.lean`, `Theorem2Counterexample.lean`; see Formalization Notes §9 |
| Lemma 4 (Open-loop reachability ball in $M$ steps) | `Matrix.controllabilityBlockMatrix`, `Matrix.minSingularValue`, `Matrix.exists_ltiSteering_of_mem_closedBall`, `Matrix.closedBall_subset_ltiReachableSet` | `LtiReachability.lean`; see Formalization Notes §7 |
| Corollary 1 (Explicit LTI conditions), Remark 8 (LTI interpretation) | `Dynamics.lti_isOCPFeasible_of_slack`, `Dynamics.lti_satisfiesRIExistence_feasible_of_slack`, `Dynamics.lti_satisfiesLTISteeringSlack_of_univ`, `Dynamics.exists_lti_lexicographicDMPCTrajectory_primaryOptimal`, `Dynamics.exists_lti_lexicographicDMPCTrajectory_feasible`, `Dynamics.lti_lexicographicDMPC_achievesAsymptoticConsensus_uniform`, `Dynamics.lti_lexicographicDMPC_achievesAsymptoticConsensus_continuous`, `Dynamics.exists_counterexample_theorem2_compact_primaryOptimal_lexicographic` | `LinearIntegrators.lean`, `IntegratorClosedLoop.lean`, `Theorem2Counterexample.lean`; see Formalization Notes §9 |
| Corollary 2 (Explicit single-integrator consensus) | `Dynamics.singleIntegratorHorizon`, `Dynamics.singleIntegrator_isOCPFeasible_step`, `Dynamics.singleIntegrator_satisfiesRIExistence_feasible`, `Dynamics.exists_singleIntegrator_lexicographicDMPCTrajectory_primaryOptimal`, `Dynamics.exists_singleIntegrator_lexicographicDMPCTrajectory_feasible`, `Dynamics.singleIntegrator_primaryOptimal_M1_achievesAsymptoticConsensus`, `Dynamics.singleIntegrator_barycenter_achievesAsymptoticConsensus`, `Dynamics.singleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_uniform`, `Dynamics.singleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_continuous` | `LinearIntegrators.lean`, `IntegratorClosedLoop.lean`; see Formalization Notes §8–9 |
| Corollary 3 (Explicit double-integrator consensus) | `Dynamics.doubleIntegratorRestHorizon`, `Dynamics.doubleIntegrator_isPositionOCPFeasible_step`, `Dynamics.doubleIntegrator_satisfiesRIExistence_feasible`, `Dynamics.doubleIntegrator_trajectory_feasible_and_ri`, `Dynamics.exists_counterexample_doubleIntegrator_uncorrectedHorizon`, `Dynamics.exists_counterexample_doubleIntegrator_velocityGrowth`, `Dynamics.exists_doubleIntegrator_lexicographicDMPCTrajectory`, `Dynamics.doubleIntegrator_restToRest_achievesAsymptoticConsensus`, `Dynamics.doubleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_uniform`, `Dynamics.doubleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_continuous` | `LinearIntegrators.lean`, `IntegratorClosedLoop.lean`; see Formalization Notes §8 |

## Formalization Notes

Nine mathematical edge-case discrepancies and structural refinements in `arXiv:2602.14714` (v1)
(`asymptotic_consensus.tex`) were identified during formalization
and are accompanied by formal Lean 4 counterexamples and repaired statements proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero downstream claims are omitted:
every downstream result is proved under its sharp repaired hypotheses or constructive $M = 1$,
barycenter-steering, and rest-to-rest specializations.

### Literal Counterexamples

- **Definition 2 (`asymptotic_consensus.tex:354-362`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.not_forall_timeVarying_barycenter_tracking` (time-varying $\bar z_i(\cdot)$ universal quantifier).
- **Proposition 1 (`asymptotic_consensus.tex:369-378`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_prop_fsCLF` (outer-step vs. inner-time $\beta$ scaling for $M \ge 2$).
- **Theorem 1 Sufficiency (`asymptotic_consensus.tex:479-498,563-586`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_moreau_sufficiency_pointwise` (literal pointwise sufficiency without uniform weights or continuity).
- **Theorem 1 Necessity (N1) (`asymptotic_consensus.tex:485-493,515-534`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_necessity_N1` (literal local hull inclusion necessity).
- **Theorem 1 Necessity (N2) (`asymptotic_consensus.tex:485-493,535-545`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_necessity_N2_boundedWindow` (literal bounded-window joint spanning-tree necessity).
- **Definition 4, Assumption 5, and Lemma 3 (`asymptotic_consensus.tex:785-790,837-842,879-893`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_feasible_vs_primaryOptimal_ri` (RI existence on `feasibleTerminalSet` vs. `primaryOptimalTerminalSet`).
- **Theorem 2, Corollary 1, and Corollary 2(c) (`asymptotic_consensus.tex:897-923,1030-1055,1104-1136`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_theorem2_primaryOptimal_lexicographic` and `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_theorem2_compact_primaryOptimal_lexicographic` (literal sufficiency for $M \ge 2$ primary-optimal lexicographic DMPC without uniform positive convex-combination weights or a continuous selection law).
- **Corollary 3 Uncorrected Horizon (`asymptotic_consensus.tex:1169-1237`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_doubleIntegrator_uncorrectedHorizon` (uncorrected horizon formula in Corollary 3 when $v_{\max} > 0$).
- **Corollary 3 Unconstrained Terminal Velocity (`asymptotic_consensus.tex:1169-1237`, `arXiv:2602.14714` v1)**: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_doubleIntegrator_velocityGrowth` (multi-step infeasibility at $j = 1$ even at $v_{\max} = 0$ without terminal velocity control/bound).

### Detailed Notes

1. **Barycenter trajectory quantifier in Definition 2 (`asymptotic_consensus.tex:354-362`, `arXiv:2602.14714` v1)**:
   Equation (4) quantifies
   $\|x_i(jM) - \bar z_i(j)\| \le \beta_i(\|x_i(0) - \bar z_i(0)\|, j)$ over *all* time-varying
   sequences $j \mapsto \bar z_i(j) \in \bar{\mathcal{Z}}_i$. Because $x_i(M)$ depends only on
   $(x_i(0), \bar z_i(0))$, choosing $x_i(0) = \bar z_i(0) = c_0$ and $\bar z_i(1) = c_1 \neq c_0$
   forces $\beta_i(0, 1) = 0$ against $\|x_i(M) - c_1\| > 0$ when $x_i(M) = c_0$.
   - *Disproof & repair (`MultiStepMPC.lean`)*: `Papers.arxiv_2602_14714.Dynamics.not_forall_timeVarying_barycenter_tracking`
     disproves universal quantification over time-varying $\bar z_i(\cdot)$ whenever
     $\mathcal{X}_i \cap \bar{\mathcal{Z}}_i$ contains a point distinct from some element of
     $\bar{\mathcal{Z}}_i$. Holding the target setpoint constant (`Dynamics.TracksBarycenterAsymptotically`)
     is well-posed and still implies one-outer-step decay along arbitrary time-varying barycenters
     (`Dynamics.fsCLF_decay_outer_index`).

2. **Outer vs. inner time-index scaling in Proposition 1 (`asymptotic_consensus.tex:369-378`, `arXiv:2602.14714` v1)**:
   Because Eq. (4) evaluates $\beta$ at the outer step index $j$ rather than
   the inner time index $jM$, setting $j = 1$ yields $\beta(\cdot, 1)$ rather than $\beta(\cdot, M)$;
   for $M \ge 2$, $\beta(r, M) < r$ does not imply Eq. (5) with
   $\alpha(\cdot) := \beta(\cdot, M)$.
   - *Counterexample & repair (`MultiStepMPC.lean`)*: `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_prop_fsCLF`
     gives an explicit $M = 4$ single-integrator counterexample. `Dynamics.fsCLF_decay_outer_index`
     proves one-outer-step decay with $\beta(\cdot, 1)$, and `Dynamics.fsCLF_decay_inner_index`
     recovers Eq. (5) verbatim when $\beta$ is indexed by inner time $jM$
     (`Dynamics.TracksBarycenterInnerTime`).

3. **Sufficiency of Theorem 1 under literal Assumption 3 (`asymptotic_consensus.tex:449-498,563-586`, `arXiv:2602.14714` v1)**:
   Assumption 3 states only pointwise hull inclusion and relative-interior strictness (the constant
   $\eta \in [0, 1)$ on line 456 is unused), without uniform positive convex-combination weights or
   continuity of the update law. Without these, trajectories can approach the boundary asymptotically
   without consensus (and proof Steps 3–4 assume strict containment of compact convex sets lowers
   diameter in $d \ge 2$ and strictly decreasing bounded-below sequences cannot have positive limit).
   - *Counterexample & repairs (`MoreauConsensus.lean`)*:
     `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_moreau_sufficiency_pointwise` constructs a
     2-agent complete-digraph ($B = 1$) trajectory $z_0(j) = -(1 + 2^{-j}), z_1(j) = 1 + 2^{-j}$
     satisfying Assumption 3 with $V(z(j)) = 2(1 + 2^{-j}) \to 2$. Sharp repairs are proved under
     uniform positive convex-combination weights $\mu > 0$
     (`Dynamics.achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity`) and continuous
     graph-dependent update laws (`Dynamics.achievesAsymptoticConsensus_of_continuous_strictConvexity`).

4. **Necessity (N1) of Theorem 1 (`asymptotic_consensus.tex:485-493,515-534`, `arXiv:2602.14714` v1)**:
   Local hull inclusion $z_i(j+1) \in \mathcal{C}_i(j)$ is not necessary for asymptotic consensus from
   all initial conditions under local update laws.
   - *Counterexample & repair (`MoreauConsensus.lean`)*:
     `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_necessity_N1` exhibits the local linear
     map $(z_0, z_1) \mapsto (-\tfrac{1}{4} z_0 + \tfrac{5}{4} z_1, \tfrac{1}{2}(z_0 + z_1))$, which
     contracts $V(z)$ by $3/4$ per step from every initial condition while leaving $\mathcal{C}_0(0)$.
     `Dynamics.satisfiesHullInclusion_of_local_globalHull_invariant` proves the sharp necessity
     condition: local hull inclusion holds whenever the local law preserves global convex hulls.

5. **Necessity (N2) of Theorem 1 (`asymptotic_consensus.tex:485-493,535-545`, `arXiv:2602.14714` v1)**:
   Bounded-window joint spanning-tree connectivity (Assumption 2, uniform $B$) is not necessary for
   asymptotic consensus from all initial pairs $(j_0, z_0)$, even under local barycenter averaging.
   - *Counterexample & repair (`MoreauConsensus.lean`)*:
     `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_necessity_N2_boundedWindow` constructs a
     2-agent digraph with edge $(0, 1)$ active only at $j = 2^m$. `Dynamics.hasDirectedSpanningTree_unionFrom_of_hullInclusion_consensus`
     proves the sharp necessity condition: every tail union digraph $\mathcal{G}[j_0, \infty)$ contains
     a directed spanning tree.

6. **Feasible vs. primary-optimal terminal set in Definition 4, Assumption 5, and Lemma 3 (`asymptotic_consensus.tex:785-790,837-842,879-893`, `arXiv:2602.14714` v1)**:
   Definition 4 defines $F_i(j)$ via primary optimizers $u_i^\star$ while calling it the "feasible
   terminal set", and the proof of Lemma 3 equates $F_i(j)$ with the primary-optimal set. Imposing
   Assumption 5 only on `feasibleTerminalSet` rather than on `primaryOptimalTerminalSet` does not
   keep primary-optimal lexicographic selections in the relative interior.
   - *Counterexample & repair (`Lexicographic.lean`)*:
     `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_feasible_vs_primaryOptimal_ri` constructs
     a 4-agent unit-square single-integrator OCP where `feasibleTerminalSet` contains the barycenter in
     $\operatorname{ri}(\mathcal{C}_1(0))$, yet `primaryOptimalTerminalSet` is the singleton boundary
     point $\{(0, 1/2)\}$. Parameterizing `Dynamics.SatisfiesRIExistence` and Lemma 3 by the candidate
     set $S$ covers primary-optimal, $\delta_{\mathrm{lex}}$-suboptimal, and feasible terminal sets.

7. **Input-stack ordering in Lemma 4 (`asymptotic_consensus.tex:1004-1020`, `arXiv:2602.14714` v1)**:
   The controllability matrix $C_{i,M} = [B_i \;\; A_i B_i \;\; \dots \;\; A_i^{M-1} B_i]$ matches
   $x_i(M) = A_i^M \xi + C_{i,M} U$ when the stacked input vector $U$ is ordered in reverse time
   $(u(M-1)^\top, \dots, u(0)^\top)^\top$.
   - *Formalization (`LtiReachability.lean`)*: `Matrix.controlTrajectory_eq_pow_add_controllabilityBlockMatrix`
     formalizes the exact reverse-time stacking identity; the ball radius $\rho_i = \sigma_{\min}(C_{i,M}) r_{u,i}$
     and Lemma 4 (`Matrix.closedBall_subset_ltiReachableSet`) hold unchanged.

8. **Horizon bounds and Phase-1 velocity-reset drift in Corollaries 2 and 3 (`asymptotic_consensus.tex:1125,1169-1237`, `arXiv:2602.14714` v1)**:
   In the single-integrator horizon formula of Corollary 2, when $V(z(0)) = 0$ one has
   $\lceil V(z(0))/u_{\min} \rceil = 0$, whereas horizon $M \ge 1$ is required. In Corollary 3, the
   $M_1$-step velocity reset drifts position by up to $\frac{M_1 + 1}{2} v_{\max}$, so
   $M_2 = \lceil \sqrt{V_r(0) / u_{\min}} \rceil$ can be infeasible when $v_{\max} > 0$, and
   outer-step velocity boundedness $\|v_i(jM)\| \le v_{\max}$ must be preserved across outer steps
   (automatically satisfied by `doubleIntegratorBoundedVelTerminalSet` and rest-to-rest maneuvers);
   lines 1181 and 1185 also write $r_i(jM)$ for the predicted terminal position $r_i(M)$.
   - *Counterexamples & repairs (`LinearIntegrators.lean`, `IntegratorClosedLoop.lean`)*:
     `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_doubleIntegrator_uncorrectedHorizon`
     gives a 2-agent 1D counterexample for the uncorrected horizon (`M = 2` infeasible at $j = 0$ when
     $v_{\max} = 1$), and `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_doubleIntegrator_velocityGrowth`
     shows that without a terminal velocity bound, even when $v_{\max} = 0$ and $M = 2$, feasible
     step-0 controls reaching the local barycenter can induce $v_0(2) = 3/2$ and render $j = 1$
     infeasible. `Dynamics.singleIntegratorHorizon` enforces
     $M \ge \max\{1, \lceil V(z(0)) / u_{\min} \rceil\}$, and `Dynamics.doubleIntegratorRestHorizon`
     replaces $V_r(0)$ with $V_r(0) + \frac{M_1 + 1}{2} v_{\max}$ (reducing to Corollary 3's horizon
     formula when $v_{\max} = 0$ via `Dynamics.doubleIntegratorRestHorizon_zero`), yielding inductive
     feasibility (`Dynamics.doubleIntegrator_trajectory_feasible_and_ri`) and recursive closed-loop
     existence (`Dynamics.exists_doubleIntegrator_lexicographicDMPCTrajectory`).

9. **Literal sufficiency of Theorem 2, Corollary 1, and Corollary 2 for $M \ge 2$ primary-optimal lexicographic DMPC (`asymptotic_consensus.tex:897-923,1030-1081,1104-1165`, `arXiv:2602.14714` v1)**:
   Because Theorem 2 inherits Theorem 1's sufficiency argument (`MoreauConsensus.lean`) and because the
   primary-optimal terminal set for horizon $M \ge 2$ with $u_{\mathrm{prev}}$-dependent stage cost
   need not yield uniform positive convex-combination weights or a continuous selection map even when
   every literal hypothesis of Theorem 2, Corollary 1, and Corollary 2 holds (including automatic
   `SatisfiesRIExistence` on both `primaryOptimalTerminalSet` and `feasibleTerminalSet`), literal
   sufficiency fails for general $M \ge 2$ primary-optimal lexicographic DMPC.
   - *Counterexample & constructive resolutions (`Theorem2Counterexample.lean`, `IntegratorClosedLoop.lean`)*:
     `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_theorem2_primaryOptimal_lexicographic`
     constructs an explicit 8-agent 1D single-integrator ($d = 1, m = 1, M = 2$) counterexample
     satisfying 10-step joint spanning-tree connectivity, full controllability rank, $X = \mathbb{R}$,
     $U = [-2, 2]$, $Q = 1000 I$, $R = I$, $\alpha(r) = \frac{2}{3} r$, $M = 2 \ge \mathrm{singleIntegratorHorizon}$,
     steering slack, `IsOCPPrimaryOptimal`, `SatisfiesRIExistence` on both `primaryOptimalTerminalSet`
     and `feasibleTerminalSet`, `IsLexicographicDMPCTrajectory`, and `SatisfiesMoreauStrictConvexity`,
     yet $V(z(j)) \ge 9/10$ for all $j \ge 0$ (`¬ AchievesAsymptoticConsensus z`).
     `Papers.arxiv_2602_14714.Dynamics.exists_counterexample_theorem2_compact_primaryOptimal_lexicographic`
     establishes the same trajectory under nonempty compact convex state constraint $X = [-1, 2]$
     together with `IsKBounded`, an admissible finite-step control law `q`, and both outer- and
     inner-time barycenter tracking (`TracksBarycenterAsymptotically` and `TracksBarycenterInnerTime`).
     `Dynamics.not_uniformWeights_of_counterexample_theorem2` and
     `Dynamics.not_continuousSelection_of_counterexample_theorem2` prove that neither uniform
     convex-combination weights nor a continuous selection law can generate this trajectory.
     Conversely, `IntegratorClosedLoop.lean` establishes unconditional closed-loop trajectory existence
     for LTI, single-integrator, and velocity-bounded double-integrator models, proves unconditional
     asymptotic consensus for $M = 1$ single-integrator primary-optimal lexicographic DMPC via the
     continuous selection map `Dynamics.singleIntegratorPrimaryMap`
     (`Dynamics.singleIntegrator_primaryOptimal_M1_achievesAsymptoticConsensus`), proves closed-loop
     repaired consensus (`*_lexicographicDMPC_achievesAsymptoticConsensus_{uniform,continuous}`) across
     all three models, and proves unconditional asymptotic consensus for barycenter-steering
     single-integrator and rest-to-rest double-integrator trajectories at arbitrary admissible horizons.
