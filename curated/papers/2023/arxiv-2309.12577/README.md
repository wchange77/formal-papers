# Distributed Optimal Control and Application to Consensus of Multi-Agent Systems

Formalization in Lean 4 of `Optimal-Consensus0922.tex` (`arXiv:2309.12577v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix, graph, and discrete-time control carriers.

## Formalization Notes

All notes below concern compiled text in `Optimal-Consensus0922.tex` (`arXiv:2309.12577v1`, CC BY 4.0) and are backed by compiling genuine-carrier counterexamples under **standard Lean axioms** in [`ErrataCounterexamples.lean`](Papers/arxiv_2309_12577/ErrataCounterexamples.lean) and [`SimulationExamples.lean`](Papers/arxiv_2309_12577/SimulationExamples.lean).

1. **Global error matrix dimension in Eq. (6) (Section 2.2)**:
   - *Source text*: Writes `\tilde{A} = I_N \otimes A` for the dynamics of the stacked neighbor-error vector `e(k)`.
   - *Discrepancy and counterexample*: Because `e(k)` stacks one `ℝ^n` block per directed edge in `\mathcal{E}`, the matrix dimensions agree only when `|\mathcal{E}| = N`. On the strongly connected complete digraph on three agents (`completeDigraph3`), `|\mathcal{E}| \cdot 1 = 6 \ne 3 = N \cdot 1` (`card_errorEdge_completeDigraph3_ne` in `ErrataCounterexamples.lean`).
   - *Formalization*: Uses `tildeAErr G A = (1 : Matrix (ErrorEdge G) (ErrorEdge G) ℝ) ⊗ₖ A`.

2. **Complete-graph Laplacian state cost `\mathcal{Q}` in Eq. (32) (Section 3.3)**:
   - *Source text*: Rewrites `\sum_{i=1}^N \sum_{j \in \mathcal{N}_i} (x_i - x_j)^T Q (x_i - x_j)` as `X^T \mathcal{Q} X` with `\mathcal{Q}_{ii} = (N-1)Q` and `\mathcal{Q}_{ij} = -Q` (`i \ne j`), i.e., `completeLaplacianCost Q = L_{K_N} \otimes Q`.
   - *Discrepancy and counterexample*: On `completeDigraph2` with `Q = 1` and `x = (1, 0)`, the neighbor-error sum gives stage cost `2`, whereas `completeLaplacianCost` gives `1` (`consensusStageCost_ne_completeLaplacianCost`); on the strongly connected asymmetric three-agent digraph `asymm3`, the exact neighbor-error state matrix `unweightedGraphStateCost asymm3 1` is not any scalar multiple `c • completeLaplacianCost 1` (`unweightedGraphStateCost_asymm3_ne_smul_completeLaplacianCost`).
   - *Formalization*: Establishes the exact identity `sum_neighbor_error_quad_eq_unweightedGraphStateCost` (`unweightedGraphStateCost G Q`), proves `unweightedGraphStateCost G Q = 2 • completeLaplacianCost Q` on complete loopless digraphs, and states Lemma 2 and Theorems 3–4 for arbitrary `Q_state ⪰ 0` with specializations to `completeLaplacianCost Q`.

3. **Gain form `K = \mathcal{L} \otimes F`, input transpose typo, and admissibility in Lemma 2 (Section 3.3)**:
   - *Source text*: Lemma 2 writes `K = \mathcal{L} \otimes F` alongside Eq. (34); the definition following Eqs. (37)–(38) prints `B^T` inside `\tilde{B}_i`; and Eq. (36) in Lemma 2 states `J^*(s,\infty) = X(s)^T P X(s)` with no trajectory decay requirement despite `\mathcal{Q}` having the consensus subspace in its kernel.
   - *Discrepancies and counterexamples*:
     - For `A = 2`, `B_i = 1`, `Q = 7/4 > 0`, `R_i = 1` on `completeDigraph2`, `P = [[5, -2], [-2, 5]]` is the unique positive definite DARE solution, yet the optimal gain `centralizedStateGain A B R P` has row sum `-3/2 \ne 0` and cannot equal `\mathcal{L} \otimes F` for any `F` (`erratum3_stateFeedback_not_kronecker`).
     - On the exact same system (`Q = 7/4 > 0`, unique `P ≻ 0`), initializing `x_0 = (1, 1)` with `u = 0` yields `stateCost = 0 < 6 = X(0)^T P X(0)` and `AchievesConsensus`, while `X(k) = (2^k, 2^k) \not\to 0` (`erratum3b_lemma2_nonstabilizing_lower_cost`).
   - *Formalization*: Uses `centralizedStateGain` (Eq. (34)), heterogeneous `B i` in `tildeBAgent`, and explicit stabilizing trajectory admissibility `X(k) \to 0` in `lemma2_centralizedStateControl` (while `lemma1_centralizedErrorControl_posDef_Q` proves `e(k) \to 0` follows automatically from finite cost in Lemma 1 whenever `Q ≻ 0`).

4. **Stabilizing-solution requirement in Theorems 1 and 3 (Section 3.1, Theorem 1; Section 3.3, Theorem 3)**:
   - *Source text*: Under `Q ⪰ 0` (`\mathcal{Q} ⪰ 0`), Theorems 1 and 3 assume only that `P_e` (resp. `P`) is a positive definite solution of the DARE (omitting the uniqueness / stabilizing hypothesis from Lemmas 1–2).
   - *Discrepancy and counterexamples*: Even when `\tilde{A}_c` (resp. `\tilde{A}_{ec}`) is Schur stable, a non-stabilizing positive definite DARE solution fails to stabilize `\tilde{A} + \tilde{B} K` (resp. `\tilde{A}_{\mathrm{err}} + \bar{B} K_e`) and fails consensus: `erratum4a_stateConsensus_counterexample` (`A = \mathrm{diag}(2, 1)`, `Q = \mathrm{diag}(2/5, 0)`) and `erratum4b_errorConsensus_counterexample` (`A = \mathrm{diag}(1/2, 1)`, `Q = \mathrm{diag}(7/8, 0)`).
   - *Formalization*: Hypotheses in `theorem1_errorConsensus*` and `theorem3_stateConsensus*` require `IsStabilizingDARE` (or unique positive definite DARE solution, or `Q ≻ 0` / `Q_state ≻ 0`).

5. **Upper bound `\rho < 1` in the observer-gain LMI (22)–(23) (Section 3.1)**:
   - *Source text*: The setup preceding Eq. (22) writes `\rho > 0` without requiring `\rho < 1`.
   - *Discrepancy and counterexample*: At `\rho = 1`, `M = I_2` satisfies `(-observerGainLMI M 1).PosSemidef`, yet `I_2` is not Schur stable (`erratum5_observerGainLMI_not_schurStable`).
   - *Formalization*: `isSchurStable_of_observerGainLMI`, `theorem1_errorConsensus_of_observerGainLMI`, and `theorem2_errorCostDifference_of_observerGainLMI` assume `ρ < 1`.

6. **One-step Euclidean norm vs spectral radius in Eq. (30) (Section 3.2)**:
   - *Source text*: Writes `\|[e(k)^T, \tilde{e}(k)^T]^T\| \le \rho(\bar{A}_{ec}) \|[e(k-1)^T, \tilde{e}(k-1)^T]^T\|`.
   - *Discrepancy and counterexample*: Even with `Q = I_2 ≻ 0` and unique `P_e ≻ 0`, non-normal coupling yields `\bar{A}_{ec}^2 = 0` (`\rho(\bar{A}_{ec}) = 0`), while `0 < \|z(1)\|_2` and `\rho(\bar{A}_{ec}) \|z(0)\|_2 = 0` (`erratum6_oneStep_norm_gt_spectralRadius`).
   - *Formalization*: Proves the exact one-step induced `ℓ²` operator-norm bound (`norm_augErrorVec_succ_le`) and asymptotic geometric decay (`exists_augError_geometric_bound`).

7. **Section 3.3 observer indexing typo and Section 4 simulation parameter discrepancies**:
   - *Observer indexing (Eq. (40))*: Prints `\tilde{B}_N K_N \hat{X}_N(k)` in observer `i` instead of `\tilde{B}_N K_N \hat{X}_i(k)`; literally substituting `\hat{X}_1(k)` removes the off-diagonal block `-\tilde{B}_1 K_1` of `\tilde{A}_c` (`erratum7_literal_observer_removes_offDiag`). `distributedStateObsTraj` uses `\hat{X}_i(k)`, consistent with `\tilde{A}_c` in Theorem 3.
   - *Section 4 Example 1*: (a) the measurement matrix specification prints `H_3 = [0, I_2, 0]` (identical to `H_2`, `sim1H3_ne_sim1H2`) instead of `[0, 0, I_2]`; (b) the three nonzero measurement blocks (`H_4 = 0`) and Fig. 1 (`communication-directed-topology.eps`, a directed path `1 → 2 → 3 → 4` with edges `e_{12}, e_{23}, e_{34}`) determine a rooted spanning tree (`sim1Tree`, not strongly connected, `not_isStronglyConnected_sim1Tree`), which admits a unique `PosDef` error-DARE solution (`sim1Tree_existsUnique_posDef_dare`), whereas every strongly connected four-agent digraph has `4 \le |\mathcal{E}|` and a cycle mode with uncontrollable unstable eigenvalue `11/10`, admitting no `PosDef` error-DARE solution (`sim1_no_posDef_dare_of_isStronglyConnected`).
   - *Section 4 Example 2*: For `A = 1`, `Q = 1`, and `completeLaplacianCost sim2Q`, every `PosSemidef` DARE solution annihilates `sim2Ones`, precluding any `PosDef` solution (`sim2_no_posDef_dare_completeLaplacian`); changing the state weight to `(1/2) • 1` yields a unique stabilizing `PosDef` DARE solution (`sim2_existsUnique_posDef_dare_half_one`).

## Source & Attribution

- **Title**: *Distributed Optimal Control and Application to Consensus of Multi-Agent Systems*
- **Author(s)**: Liping Zhang, Juanjuan Xu, Huanshui Zhang, Lihua Xie
- **Copyright**: Copyright © 2023 Liping Zhang, Juanjuan Xu, Huanshui Zhang, Lihua Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12577 (`arXiv:2309.12577`, `arXiv:2309.12577v1`, submitted 2023-09-21); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers all compiled sections of `Optimal-Consensus0922.tex` (Sections 1–4), excluding commented-out draft sections.
- **Non-theorem figures and numeric tables**: The trajectory plots in the seven Section 4 figures (`communication-directed-topology.eps`, `communication-topology.eps`, `state-trajectories-2-1.eps`, `duibi0809.eps`, `observer-error-trajectories-2-1.eps`, `observer-error-trajectories-1.eps`, `state-trajectory-1.eps`) and floating-point entries in Table 1 are not simulated numerically. Instead, `SimulationExamples.lean` formally proves the exact algebraic, topological, controllability, and discrete-time algebraic Riccati equation (DARE) properties of both Section 4 examples (whose topologies in Figs. 1–2 correspond to the 4-agent directed path and the 3-agent directed cycle `directedCycle3Graph`, respectively).
- **Statement discrepancies**: Several minor hypotheses, formulas, and indexing conventions differ slightly between the preprint text and rigorous discrete-time LQR/observer stability theory; see `## Formalization Notes` for collegial formalization notes backed by compiling counterexamples.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`MultiAgentSystem.lean`](Papers/arxiv_2309_12577/MultiAgentSystem.lean) | Directed graphs (`ErrorEdge`), `agentTrajectory`, `AchievesConsensus`, `consensusCost`, global error/state liftings, and exact Laplacian quadratic identities |
| [`CentralizedLQR.lean`](Papers/arxiv_2309_12577/CentralizedLQR.lean) | Infinite-horizon DARE stability criteria, Lemmas 1–2 (`lemma1_centralizedErrorControl*`, `lemma2_centralizedStateControl*`) |
| [`ErrorConsensus.lean`](Papers/arxiv_2309_12577/ErrorConsensus.lean) | Distributed relative-error observers, LMI (22)–(23), Theorem 1 (`theorem1_errorConsensus*`), Section 3.2 traditional comparison & norm/spectral-radius bounds |
| [`ErrorCostDifference.lean`](Papers/arxiv_2309_12577/ErrorCostDifference.lean) | LMI induced `ℓ²` operator-norm / spectral-radius bounds and Theorem 2 (`theorem2_errorCostDifference*`) on asymptotic optimality |
| [`StateConsensus.lean`](Papers/arxiv_2309_12577/StateConsensus.lean) | Distributed observer-based state-feedback controller, Theorem 3 (`theorem3_stateConsensus*`), and Theorem 4 (`theorem4_stateCostDifference*`) |
| [`SimulationExamples.lean`](Papers/arxiv_2309_12577/SimulationExamples.lean) | Exact graph, row-space, controllability, and DARE solvability proofs for Section 4 Examples 1 and 2 |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2309_12577/ErrataCounterexamples.lean) | Genuine-carrier counterexamples supporting `## Formalization Notes` |
| [`JointWitnesses.lean`](Papers/arxiv_2309_12577/JointWitnesses.lean) | Non-degenerate strongly connected two-agent witnesses jointly instantiating Lemmas 1–2 and Theorems 1–4 |

## Source-to-Lean Correspondence

- **Section 2 (Problem Formulation, Assumption 1, Lemma 1)**:
  - System (1) & consensus cost (2), (8) → `agentTrajectory`, `AchievesConsensus`, `consensusStageCost`, `consensusCost`, `consensusStageCost_eq_error_lqrStageCost`.
  - Global error dynamics (6)–(7) (`I_{|\mathcal{E}|} \otimes A`) → `tildeAErr`, `barBAgent`, `barB`, `neighborErrorMeas`, `errorVector_agentTrajectory_eq_controlTrajectory`.
  - Assumption 1 → `Digraph.IsStronglyConnected`.
  - Lemma 1 (Eqs. (9)–(12)) → `centralizedErrorGain`, `lemma1_centralizedErrorControl`, `lemma1_centralizedErrorControl_posDef_Q`.
- **Section 3.1–3.2 (Distributed Relative-Error Consensus & Cost Difference)**:
  - Controller & observers (13)–(14) → `distributedErrorControl`, `distributedErrorSys`, `distributedErrorAgentTraj`, `distributedErrorObsTraj`.
  - Theorem 1 (Eqs. (15)–(16)) → `tildeAEc`, `barAEc`, `theorem1_errorObserver_tendsto`, `theorem1_errorConsensus`, `theorem1_errorConsensus_unique_posDef`, `theorem1_errorConsensus_posDef_Q`, `theorem1_errorConsensus_neighborErrorMeas`, `theorem1_errorConsensus_of_observerGainLMI`.
  - LMI (22)–(23) → `observerGainLMI`, `posSemidef_neg_observerGainLMI_iff`, `isSchurStable_of_observerGainLMI`, `opNorm_toEuclideanCLM_sq_le_of_observerGainLMI`, `spectralRadius_sq_le_of_observerGainLMI`.
  - Theorem 2 (Eqs. (24)–(25)) → `costDiffBlockErr`, `consensusStageCost_distributed_eq`, `theorem2_errorCostDifference`, `theorem2_errorCostDifference_unique_posDef`, `theorem2_errorCostDifference_posDef_Q`, `theorem2_errorCostDifference_of_observerGainLMI`.
  - Section 3.2 traditional comparison & convergence rate (Eqs. (4), (30)) → `traditionalConsensusControl`, `traditionalConsensusControl_eq_neg_outLaplacian`, `spectralRadius_barA_ec`, `norm_augErrorVec_succ_le`, `exists_augError_geometric_bound`.
- **Section 3.3 (Distributed State-Feedback Consensus & Cost Difference)**:
  - Global state lifting & cost (31)–(32) → `stackState`, `tildeAState`, `tildeB`, `completeLaplacianCost`, `unweightedGraphStateCost`, `sum_neighbor_error_quad_eq_unweightedGraphStateCost`.
  - Lemma 2 (Eqs. (33)–(36)) → `centralizedStateGain`, `lemma2_centralizedStateControl`, `lemma2_centralizedStateControl_completeLaplacian`.
  - Theorem 3 (Eqs. (39)–(42)) → `distributedStateControl`, `distributedStateSys`, `tildeAc`, `barAc`, `theorem3_stateObserver_tendsto`, `theorem3_stateConsensus*`.
  - Theorem 4 → `costDiffBlockState`, `stateStageCost_distributed_eq`, `theorem4_stateCostDifference`, `theorem4_stateCostDifference_completeLaplacian`.
- **Section 4 (Numerical Examples)**:
  - Example 1 (`sim1A`, `sim1B`, `sim1Tree`, `H_1..H_4`) → `isControllable_sim1Tree_error`, `sim1Tree_existsUnique_posDef_dare`, `sim1_no_posDef_dare_of_isStronglyConnected`.
  - Example 2 (`directedCycle3Graph`, `sim2A`, `sim2B`, `sim2C`) → `range_transpose_sim2C_eq_neighborStateMeas`, `unweightedGraphStateCost_directedCycle3Graph`, `sim2_no_posDef_dare_completeLaplacian`, `sim2_existsUnique_posDef_dare_half_one`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms` across all `Papers.arxiv_2309_12577.*` modules (`pre_commit.py`).
