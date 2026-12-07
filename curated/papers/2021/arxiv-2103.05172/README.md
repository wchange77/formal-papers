# Fast Quantized Average Consensus over Static and Dynamic Directed Graphs (`arXiv:2103.05172v1`)

Lean 4 formalization of the mathematical definitions, distributed algorithms, worked example, lemmas, convergence theorems, and quantitative remarks from Apostolos I. Rikos, Christoforos N. Hadjicostis, and Karl H. Johansson, *Fast Quantized Average Consensus over Static and Dynamic Directed Graphs* (`arXiv:2103.05172v1`), in `namespace Papers.arxiv_2103_05172`.

## Source & Attribution

- **Title**: *Fast Quantized Average Consensus over Static and Dynamic Directed Graphs*
- **Author(s)**: Apostolos I. Rikos, Christoforos N. Hadjicostis, Karl H. Johansson
- **Copyright**: Copyright © 2021 Apostolos I. Rikos, Christoforos N. Hadjicostis, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05172 (`arXiv:2103.05172v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Axiom scope**: Every declaration in `Papers.arxiv_2103_05172` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture or preprint hypotheses.
- **Formalized sections (`Quant_Journal_MassSplitting_20_AUTO_v05.tex`, `arXiv:2103.05172v1`)**:
  - **Section 2 (Preliminaries)**: Finite directed graphs (`Digraph V`), closed out-neighborhoods $\mathcal{N}_j^+ \cup \{v_j\}$, uniform outgoing transition probability matrices $\mathcal{B}$ and $\mathcal{B}[k]$ (`transitionMatrix`, `dynTransitionMatrix`), column stochasticity on loopless digraphs, and inclusive dynamic union digraphs $\mathcal{G}_d^{k_1, \dots, k_2}$ (`unionDigraph`, `IsJointlyStronglyConnected`).
  - **Section 3 (Problem Formulation)**: Initial integer state sum $S$, real average $q = S / n$ (equation (1)), permanent oscillation-free quantized average consensus (equation (2), `ReachesQuantizedAverageConsensusFrom`, `ReachesQuantizedAverageConsensus`), and Euclidean decomposition $S = n L + R$ ($0 \le R < n$, equation (3)) with floor and ceiling quantized averages $\lfloor q \rfloor$ and $\lceil q \rceil$.
  - **Section 4 (Quantized Averaging over Static Digraphs)**: Randomized mass-splitting state machine for Algorithm 1 (`AlgState`, `initState`, `stepState`, `runSteps`) with mass reception equations (4)–(5), total initial state error $y^{\mathrm{init}}$ (equation (6), `initialError`), and global doubled-token conservation equation (7); worked 4-node strongly connected digraph and step-by-step trace for $k = 0, 1$ (Example 1, Figure 1, Table 1); single-token $(n - 1)$-step arrival lower bound (Lemma 1, equations (11)–(12)); token and node Lyapunov functions (equations (8)–(10)), Cases (i)–(iii) strict decrease, multi-window non-arrival decay (equations (13)–(14)), zero-Lyapunov token distribution (equations (15)–(17)), Case 1 ($2n - 2R \ge n$) and Case 2 ($2n - 2R < n$) absorbing consensus characterizations, infinite-horizon product trajectory probability space (`MeasureTheory.Measure.infinitePi`), probabilistic and almost-sure finite-time quantized average consensus (Theorem 1), and explicit confidence-horizon bounds (Remark 3).
  - **Section 5 (Quantized Averaging over Dynamic Digraphs)**: Dynamic connectivity assumptions $A_1, A_2$ (`DynamicWindowAssumption`, `DynamicWindowAssumptionStrict`) and random i.i.d. topology ensembles $\overline{A_2}$ (`ensembleUnionDigraph`, `expectedTransitionMatrix`), static reduction of Algorithm 2 (Remark 5), time-varying $(l(n - 1))$-step token arrival bounds (equations (18)–(19)), expected $(n - 1)$-step ensemble transition lower bound (Remark 6, equation (20)), probabilistic and almost-sure finite-time quantized average consensus under both deterministic joint-connectivity switching and i.i.d. random digraph ensembles (Theorem 2), and concrete 4-node dynamic witnesses whose individual snapshots are not strongly connected.
- **Non-theorem simulation boundary**: Section 6 (``, *Simulation Results*) reports empirical Monte Carlo trajectory and iteration-count plots on randomly generated 10-node and 20-node graphs without mathematical theorems, propositions, lemmas, or corollaries (and Remarks 1, 2, and 4 consist of qualitative prose comparisons and application discussions without mathematical claims).
- **Statement and calculation discrepancies**: Four minor discrepancies in compiled formulas/tables of `arXiv:2103.05172v1` (Example 1 Table 1 at $k = 1$, the node-quotient vs. token-level Lyapunov formula in equations (9)–(10), the threshold direction and omitted ceiling in Remark 3, and an uninverted probability factor in Remark 6 equation (20)) are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2103_05172.lean` | Top-level umbrella re-exporting all modules of `Papers.arxiv_2103_05172`. |
| `Papers/arxiv_2103_05172/Defs.lean` | Static and dynamic transition matrices, union digraphs, quantized consensus formulation, Lemma 1 (`lemma1_tokenProbAfter_ge`), and the `AlgState` mass-splitting state machine for Algorithms 1 and 2. |
| `Papers/arxiv_2103_05172/Example1.lean` | Worked 4-node digraph `example1Digraph` (Figure 1), matrix $\mathcal{B}$, Table 1 verification at $k = 0, 1$, and `errata_example1_step1_node4`. |
| `Papers/arxiv_2103_05172/Lyapunov.lean` | Token and node Lyapunov functions (`tokenLyapunov`, `nodeLyapunov`), Cases (i)–(iii) decrease, `errata_nodeLyapunov_step_increase`, and zero-Lyapunov token counts (`card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero`). |
| `Papers/arxiv_2103_05172/Absorption.lean` | `ConservesInitialMass`, `IsAbsorbingConsensus`, Case 1/Case 2 consensus stabilization, quadratic-plus-stationary potential `statePotential`, and `exists_target_node_of_not_isAbsorbingConsensus`. |
| `Papers/arxiv_2103_05172/DynamicGraph.lean` | `DynamicWindowAssumption`, `DynamicWindowAssumptionStrict`, `UniformWindowConnectivity`, dynamic arrival lower bounds (`dynTokenProb_of_dynamicWindowAssumption`), Remark 6 (`remark6_expectedTransitionMatrix_pow_ge`), and `errata_remark6_uninverted_prob_counterexample`. |
| `Papers/arxiv_2103_05172/Markov.lean` | `StepTable`, `stepTablePMF`, infinite-horizon product measure `trajectoryMeasure`, `runTrajectory`, measurability of consensus events, and independent multi-token walk marginals (`sum_finStepsProb_loc_eq`). |
| `Papers/arxiv_2103_05172/MultiPhase.lean` | Finite-window concatenation `concatFinTables` and multi-stage potential absorption theorems (`pow_one_sub_le_trajectoryMeasure_absorb`, `exists_trajectoryMeasure_absorb_ge_pow`). |
| `Papers/arxiv_2103_05172/StaticConvergence.lean` | `staticTrajectoryMeasure`, Theorem 1 (`theorem1_static_quantized_average_consensus`, `theorem1_static_case1_floor_consensus`, `theorem1_static_case2_partition_consensus`, `theorem1_static_almost_sure_consensus`), Remark 3 (`le_one_sub_pow_iff_le_targetEpsilon`, `remark3_explicit_static_horizon_consensus`), Remark 3 counterexamples, and `example1_theorem1_nonvacuous`. |
| `Papers/arxiv_2103_05172/DynamicConvergence.lean` | Remark 5 (`remark5_dynTransitionMatrix_const`), Theorem 2 (`theorem2_dynamic_quantized_average_consensus`, `theorem2_dynamic_strict_quantized_average_consensus`, `theorem2_dynamic_almost_sure_consensus`), i.i.d. ensemble convergence (`theorem2_dynamic_iid_quantized_average_consensus`, `theorem2_dynamic_iid_almost_sure_consensus`), and 4-node dynamic witnesses (`example1_theorem2_dynamic_nonvacuous`, `example1_theorem2_iid_nonvacuous`). |

## Key Formalized Results

| Source item (`arXiv:2103.05172v1`) | Lean declaration(s) |
| :--- | :--- |
| Section 2, transition matrices $\mathcal{B}, \mathcal{B}[k]$ | `transitionMatrix`, `sum_transitionMatrix_col`, `dynTransitionMatrix`, `sum_dynTransitionMatrix_col` |
| Section 3, eqs. (1)–(3) & Section 4.1, eq. (6) ($y^{\mathrm{init}}$) | `realAverage`, `floorAverage_eq_initialQuotient`, `ceilAverage_eq_ite`, `ReachesQuantizedAverageConsensusFrom`, `initialError_eq_sum_filter` |
| Section 4, Algorithm 1 & eqs. (4)–(5), (7) | `AlgState.stepState`, `stepState_massY_eq_self_add_sum_inNeighbors`, `stepState_massZ_eq_self_add_sum_inNeighbors`, `sum_yOut_add_sum_yIns_runSteps` |
| Section 4, Example 1 (``, Fig. 1, Table 1) | `example1Digraph`, `transitionMatrix_example1Digraph`, `example1State0_table1`, `example1State1_table1` |
| Section 4.1, Lemma 1 (``, eqs. (11)–(12)) | `lemma1_tokenProbAfter_ge`, `lemma1_tokenProbAfter_pos`, `one_sub_tokenProbAfter_le` |
| Section 4.1, Theorem 1 (``) | `theorem1_static_quantized_average_consensus`, `theorem1_static_lyapunov_zero`, `theorem1_static_case1_floor_consensus`, `theorem1_static_case2_partition_consensus`, `theorem1_static_almost_sure_consensus` |
| Section 4.1, Remark 3 (explicit confidence horizon) | `le_one_sub_pow_iff_le_targetEpsilon`, `explicitStaticHorizon`, `remark3_explicit_static_horizon_consensus` |
| Section 5, Assumption 1 ($A_1, A_2, \overline{A_2}$) & Remark 5 | `DynamicWindowAssumption`, `DynamicWindowAssumptionStrict`, `ensembleUnionDigraph`, `remark5_dynTransitionMatrix_const`, `remark5_matrixSeqProd_const` |
| Section 5.1, Theorem 2 (``, eqs. (18)–(19)) | `dynTokenProb_of_dynamicWindowAssumption`, `theorem2_dynamic_quantized_average_consensus`, `theorem2_dynamic_strict_quantized_average_consensus`, `theorem2_dynamic_almost_sure_consensus`, `theorem2_dynamic_iid_quantized_average_consensus`, `theorem2_dynamic_iid_almost_sure_consensus` |
| Section 5.1, Remark 6, eq. (20) (``) | `remark6_expectedTransitionMatrix_pow_ge` |

## Formalization Notes

This document records minor calculation and formula discrepancies identified in the compiled LaTeX source `Quant_Journal_MassSplitting_20_AUTO_v05.tex` of Apostolos I. Rikos, Christoforos N. Hadjicostis, and Karl H. Johansson, *Fast Quantized Average Consensus over Static and Dynamic Directed Graphs* (`arXiv:2103.05172v1`), together with the corresponding counterexample witnesses and repaired statements proved under standard Lean axioms in `namespace Papers.arxiv_2103_05172`.

---

### 1. Example 1, Step $k = 1$ State and Transmission Variables at Node $v_4$

- **Source location**: Section 4, Example 1 (``), Table 1 (``, `Quant_Journal_MassSplitting_20_AUTO_v05.tex` line 1066) and transmission list (`Quant_Journal_MassSplitting_20_AUTO_v05.tex` lines 1085–1086), `arXiv:2103.05172v1`.
- **Statement discrepancy**: After the $k = 0$ transmissions in Example 1, node $v_4$ receives $y_4[1] = 2$ and $z_4[1] = 1$. Table 1 (line 1066) lists $y_4^s[1] = 2$, $z_4^s[1] = 1$, $q_4^s[1] = 2$, and lines 1085–1086 list $c_{34}^y[1] = 2$, $c_{44}^y[1] = 0$, $c_{34}^z[1] = 1$, $c_{44}^z[1] = 0$. However, under Iteration Step 1 of Algorithm 1 (``, lines 951–967), a node updates $(y_j^s[k], z_j^s[k])$ and enters the `while mas^z[k] > 1` loop only when $z_j[k] > 1$; when $z_j[k] \le 1$, the `else if z_j[k] <= 1` branch (line 967) leaves the stored state variables unchanged ($y_4^s[1] = y_4^s[0] = 4$, $z_4^s[1] = z_4^s[0] = 2$, still giving $q_4^s[1] = \lfloor 4 / 2 \rfloor = 2$) and sets $c_{44}^y[1] = y_4[1] = 2$, $c_{44}^z[1] = z_4[1] = 1$, $c_{34}^y[1] = 0$, $c_{34}^z[1] = 0$ (preserving node $v_4$'s stationary token at $v_4$).
- **Lean witness & repaired statements**: `Papers.arxiv_2103_05172.errata_example1_step1_node4`, `Papers.arxiv_2103_05172.example1State1_table1`, `Papers.arxiv_2103_05172.example1State1_transY`, and `Papers.arxiv_2103_05172.example1State1_transZ` (`Papers/arxiv_2103_05172/Example1.lean`).

---

### 2. Node-Quotient vs. Token-Level Lyapunov Formula in Equations (9)–(10)

- **Source location**: Section 4.1, Proof of Theorem 1 (``), equations (9)–(10) (``, ``, `Quant_Journal_MassSplitting_20_AUTO_v05.tex` lines 1194–1200) and display inequality (`Quant_Journal_MassSplitting_20_AUTO_v05.tex` line 1219), `arXiv:2103.05172v1`.
- **Statement discrepancy**: Display equations (9)–(10) write $Y_1[k]$ and $Y_2[k]$ as sums over nodes $v_j \in \mathcal{V}$ of pre-split node quotients $\lceil y_j[k] / z_j[k] \rceil - \lceil q \rceil$ and $\lfloor q \rfloor - \lfloor y_j[k] / z_j[k] \rfloor$, whereas the immediately following explanation (lines 1202–1203) defines $Y_1[k]$ and $Y_2[k]$ as sums of threshold excesses and deficits over the individual tokens ($n$ stationary tokens $T_j^{\mathrm{ins}}$ and $n$ moving tokens $T_j^{\mathrm{out}}$), and line 1219 states $0 \le Y[k + 1] \le Y[k] \le y^{\mathrm{init}}$ for all $k$. On the 3-node loopless strongly connected directed cycle $0 \to 1 \to 2 \to 0$ (`Fin 3`) with initial integer states $y[0] = (2, 0, -2)$ ($q = 0$, $y^{\mathrm{init}} = 4$) and valid one-step routing $\sigma = (1, 1, 2)$, the pre-split node-quotient sum starts at $4$ at $k = 0$ and strictly increases to $5 > y^{\mathrm{init}}$ at $k = 1$ (since node $v_1$ has $(y_1[1], z_1[1]) = (2, 1)$, node $v_2$ has $(y_2[1], z_2[1]) = (2, 3)$ with $\lceil 2 / 3 \rceil = 1$, and node $v_3$ has $(y_3[1], z_3[1]) = (-4, 2)$ with $\lfloor -4 / 2 \rfloor = -2$, giving $2 + 1 + 2 = 5$). Under the doubled initialization $y_j^{\mathrm{ins}}[0] = y_j^{\mathrm{out}}[0] = y_j[0]$ of Algorithm 1, the token-level Lyapunov sum starts at $2 y^{\mathrm{init}}$, is monotonically non-increasing at every step, bounds the node-quotient sum from above, and decreases strictly in Cases (i)–(iii).
- **Lean counterexample & repaired statements**: `Papers.arxiv_2103_05172.errata_nodeLyapunov_step_increase`, `Papers.arxiv_2103_05172.tokenLyapunov_initState`, `Papers.arxiv_2103_05172.tokenLyapunov_stepState_le`, `Papers.arxiv_2103_05172.tokenLyapunov_runSteps_le_two_mul_initialError`, and `Papers.arxiv_2103_05172.nodeLyapunov_le_tokenLyapunov` (`Papers/arxiv_2103_05172/Lyapunov.lean`).

---

### 3. Confidence Threshold Direction and Omitted Ceiling in Remark 3

- **Source location**: Section 4.1, Remark 3 (`Quant_Journal_MassSplitting_20_AUTO_v05.tex` lines 1316–1325), `arXiv:2103.05172v1`.
- **Statement discrepancy**:
  1. Line 1319 states that to guarantee convergence probability $(1 - \varepsilon)^{y^{\mathrm{init}} + n} \ge p_0$ for a desired $p_0 \in (0, 1)$, one chooses $\varepsilon \in (0, 1)$ satisfying $\varepsilon \ge 1 - 2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}}$. Because $\varepsilon \mapsto (1 - \varepsilon)^{y^{\mathrm{init}} + n}$ is strictly decreasing on $(0, 1)$, the inequality direction is reversed: $(1 - \varepsilon)^{y^{\mathrm{init}} + n} \ge p_0$ holds if and only if $\varepsilon \le 1 - 2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}}$.
  2. Line 1322 substitutes $\tau$ from equation (13) (``) into $(y^{\mathrm{init}} + n) \tau (n - 1)$ without the integer ceiling $\lceil \cdot \rceil$:
     $$k_0 \ge (y^{\mathrm{init}} + n) \frac{\log_2(1 - 2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}})}{\log_2(1 - (1 + \mathcal{D}_{\max}^+)^{-(n - 1)})} (n - 1).$$
     When $p_0 \in (0, 1)$ is small enough that $1 - 2^{\frac{\log_2 p_0}{y^{\mathrm{init}} + n}}$ is close to $1$, the unrounded logarithmic ratio is strictly smaller than $\frac{1}{(y^{\mathrm{init}} + n)(n - 1)}$, allowing $k_0 = 1$. Specifically, on the 4-node loopless strongly connected digraph `example1Digraph` with `example1InitialState = ![5, 3, 7, 2]` ($n = 4$, $\mathcal{D}_{\max}^+ = 2$, $y^{\mathrm{init}} = 5$) and $p_0 = 2^{-90}$, the displayed lower bound evaluates to $27 \frac{\log_2(1023 / 1024)}{\log_2(26 / 27)} < 1 \le k_0$ at $k_0 = 1$, yet on every positive-probability trajectory node $v_4$ has $q_4^s[1] = 2 \notin \{4, 5\}$, so permanent consensus from $k_0 = 1$ onward has probability $0 < p_0$. Restoring the positive integer ceiling $\max(1, \lceil \cdot \rceil)$ across the $n$-step all-token gathering blocks of the coupled integer potential `statePotential` yields the explicit horizon `explicitStaticHorizon`.
- **Lean counterexamples & repaired statements**: `Papers.arxiv_2103_05172.errata_remark3_epsilon_inequality`, `Papers.arxiv_2103_05172.le_one_sub_pow_iff_le_targetEpsilon`, `Papers.arxiv_2103_05172.errata_remark3_horizon_counterexample`, `Papers.arxiv_2103_05172.explicitStaticHorizon`, and `Papers.arxiv_2103_05172.remark3_explicit_static_horizon_consensus` (`Papers/arxiv_2103_05172/StaticConvergence.lean`).

---

### 4. Uninverted Selection Probability Factor in Remark 6, Equation (20)

- **Source location**: Section 5.1, Remark 6, equation (20) (``, `Quant_Journal_MassSplitting_20_AUTO_v05.tex` line 1571), `arXiv:2103.05172v1`.
- **Statement discrepancy**: Under Assumption $\overline{A_2}$ (i.i.d. random selection from a finite ensemble $\{\mathcal{G}_{d_\theta}\}_{\theta = 1}^M$ with probabilities $p_\theta > 0$, $\sum_{\theta = 1}^M p_\theta = 1$, $p_{\theta_{\min}} = \min_\theta p_\theta$, and strongly connected union digraph), equation (20) writes the $(n - 1)$-step single-token arrival probability lower bound as
  $$P_{DT_i}^{n - 1} \ge [p_{\theta_{\min}} (1 + \mathcal{D}_{\max}^+)]^{-(n - 1)} > 0.$$
  Because each step along a shortest directed path in the union digraph selects an active topology with probability at least $p_{\theta_{\min}}$ and traverses the outgoing edge (or self-loop) with probability at least $(1 + \mathcal{D}_{\max}^+)^{-1}$, the one-step transition lower bound is $p_{\theta_{\min}} (1 + \mathcal{D}_{\max}^+)^{-1} = [p_{\theta_{\min}}^{-1} (1 + \mathcal{D}_{\max}^+)]^{-1}$, giving $[p_{\theta_{\min}}^{-1} (1 + \mathcal{D}_{\max}^+)]^{-(n - 1)}$. Without inverting $p_{\theta_{\min}}$ inside the negated power, on a 2-node network (`Fin 2`, $n = 2$) with a 3-digraph loopless ensemble (`Fin 3`) whose union is the bidirectional 2-cycle ($\mathcal{D}_{\max}^+ = 1$) and uniform selection probabilities $p_\theta = 1 / 3$, the printed expression equals $[(1 / 3) \cdot 2]^{-1} = 3 / 2 > 1$, strictly exceeding the stochastic transition matrix entry $(\mathbb{E}[\mathcal{B}[k]]^{n - 1})_{1, 0} \le 1$.
- **Lean counterexample & repaired statement**: `Papers.arxiv_2103_05172.errata_remark6_uninverted_prob_counterexample` and `Papers.arxiv_2103_05172.remark6_expectedTransitionMatrix_pow_ge` (`Papers/arxiv_2103_05172/DynamicGraph.lean`).
