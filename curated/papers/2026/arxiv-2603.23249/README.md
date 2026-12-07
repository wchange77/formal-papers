# Lean 4 Formalization of `arXiv:2603.23249v2`

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound`) of Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, *A Learning Method
with Gap-Aware Generation for Heterogeneous DAG Scheduling*, `arXiv:2603.23249v2`, from
`DAG_scheduling-arxiv.tex`.

## Source & Attribution

- **Title**: *A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*
- **Author(s)**: Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen
- **Copyright**: Copyright © 2026 Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23249 (`arXiv:2603.23249v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  file are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, algorithms, theorems, architectural equations,
hyperparameter specifications, policy gradient identities, and counterexamples in `arXiv:2603.23249v2`
are formalized under standard Lean axioms in `namespace Papers.arxiv_2603_23249`
(`Papers/arxiv_2603_23249.lean`). Empirical benchmarks, dataset-generation parameters (Appendix C.2),
training runtime tables, and experimental figures (Sections 5.1–5.2, 5.4–5.6, and empirical
benchmark plots/tables in Section 5.3; Figures 4 and 6–7; Tables I–XX; Appendices B–E, and F.3–F.4)
are outside mathematical formalization.

Five Case-1 statement discrepancies identified during formalization (missing `s(v) +` in the
active-task window `F(τ, c)`, same-pool equal-start tie-breaking in $S_{\mathrm{SGS}}$, unpinned
$t_{\max}$ and unbounded start times in the MILP bijection, cross-pool sink relocation and SGS
lifting in Theorem 2, and the multi-pool masking guard in Algorithm 3) are documented collegially
with compiling counterexamples and sharp repaired formulations under `## Formalization Notes`
below.

## Canonical Upstream Carriers

- Directed acyclic graphs, topological embeddings, linear extensions, and sinks: `Digraph`,
  `Digraph.IsAcyclic`, `Digraph.IsSink`, `Digraph.isAcyclic_iff_exists_linearOrder`, and
  `Digraph.isAcyclic_iff_exists_equiv_fin` (`PaperLib.Combinatorics.Digraph.Acyclic`).
- Directed walks and path conversions for longest directed distances: `TauCeti.ArrowWalk`
  (`TauCeti.Combinatorics.Digraph.ArrowWalk`).
- Normalized softmax policies and Fréchet derivatives: `Finset.softmax`, `Finset.softmax_pos`,
  `Finset.sum_softmax`, `Finset.softmax_add_const`
  (`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`) and `Convexity.softmaxDerivCLM`,
  `Convexity.hasFDerivAt_softmax` (`PaperLib.Analysis.Convex.CenteredLogRatio`).
- Neural network affine layers, multilayer perceptron chains, multi-head attention heads, and
  activations: `NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`
  (`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`), `NeuralNetwork.AttentionHead`,
  `NeuralNetwork.MultiHeadAttention` (`PaperLib.NumericalAnalysis.Transformer.Attention`),
  `Real.gelu` (`PaperLib.Analysis.Approximation.ActivationLipschitz`), and `Real.sigmoid`
  (`Mathlib.Analysis.SpecialFunctions.Sigmoid`).

## Module Map

- [Papers/arxiv_2603_23249.lean](Papers/arxiv_2603_23249/): root export module (`Papers.arxiv_2603_23249`).
- [Problem.lean](Papers/arxiv_2603_23249/Problem.lean): heterogeneous DAG scheduling problem (`eq. (1)`), feasibility
  (`IsFeasibleSchedule`), makespan, and transitive-edge redundancy invariance (`removeEdge`).
- [ActionSpace.lean](Papers/arxiv_2603_23249/ActionSpace.lean): action space $\mathcal{A}$, action sequences
  $\Omega_{\mathrm{action}}$, cross-pool commutation equivalence $\sim$ (`ActionSeqRel`), and
  canonical representatives (`canonicalActionSeq`, Proposition 1(a)–(b)).
- [ScheduleOrder.lean](Papers/arxiv_2603_23249/ScheduleOrder.lean): schedule orders $\mathcal{B}$ (`ScheduleOrder`),
  finite equivalence (`actionSeqQuotientEquivScheduleOrder`, Proposition 1).
- [OrderFeasibility.lean](Papers/arxiv_2603_23249/OrderFeasibility.lean): order extraction (`extractOrder`), order
  compatibility (`IsOrderCompatible`), augmented graph $G_w$ (`eq. (3)`), and feasible schedule
  orders $\mathcal{B}_f = T(\mathcal{X})$ (`feasibleOrderSet`, Definition 1, Proposition 2).
- [SerialSGS.lean](Papers/arxiv_2603_23249/SerialSGS.lean): serial schedule generation scheme $S_{\mathrm{SGS}}$
  (Algorithm 1), trace confluence (`sgsRunOfTrace_eq`), feasibility, order compatibility, and
  strict/conflict order recovery (Proposition 3).
- [SGSTrace.lean](Papers/arxiv_2603_23249/SGSTrace.lean): event-time characterization, start-time-monotone SGS traces,
  and componentwise start-time dominance over compatible schedules (`sgsSchedule_dominates_compatible`).
- [OCO.lean](Papers/arxiv_2603_23249/OCO.lean): reachable sets, optimality gap (`eq. (4)`), disjoint fiber decomposition
  (`eq. (5)`), OCO criteria (Definition 2, Proposition 4), OCO of $S_{\mathrm{SGS}}$ (Proposition 5),
  and attainment of optimal makespan on finite instances.
- [MILP.lean](Papers/arxiv_2603_23249/MILP.lean): homogeneous and heterogeneous MILP formulations (`eqs. (10)–(11)`),
  explicit big-$M$ constants (`homogeneousUpperC1`, `defaultC0`, `defaultC1`), exact bijections onto
  tight bounded-horizon solutions (`homogeneousMILPEquivBoundedSchedule`,
  `heterogeneousMILPEquivBoundedSchedule`, Proposition 6), SGS horizon containment, and
  minimum-makespan equalities (`sInf_homogeneousMILP_tmax_eq_minMakespan`,
  `sInf_heterogeneousMILP_tmax_eq_minMakespan`).
- [LocalSearch.lean](Papers/arxiv_2603_23249/LocalSearch.lean): task-insertion moves (`insertTask`), neighborhood
  symmetry, connectivity of $\mathcal{B}_f$ (`feasibleOrders_connected_under_insert`), one-step
  SGS local search, and Theorem 2 (`\label{thm3}`, `exists_optimal_schedule_insert_path`,
  `exists_optimal_sgs_insert_path_of_strict`).
- [LongestDirectedDistance.lean](Papers/arxiv_2603_23249/LongestDirectedDistance.lean): extended LDD $d_e(v, w)$ bridged
  via `TauCeti.ArrowWalk`, transitive-reduction invariance (`eliminatedProblem`,
  `longestDirectedDist_eliminatedDigraph`), folded distance $d_f$, and LDD attention mask buckets
  (Appendix F.1).
- [ListScheduling.lean](Papers/arxiv_2603_23249/ListScheduling.lean): constructive partial schedules (`PartialSchedule`),
  MDP state summaries (`unscheduledTasks`, `readyTasks`, `poolAvailableCap`), soundness
  invariants, list scheduling map $S_{\mathrm{list}}$ (`listSchedule`), cross-pool swap
  invariance, and quotient lifting (`listScheduleOnOrder`).
- [ListSchedulingGap.lean](Papers/arxiv_2603_23249/ListSchedulingGap.lean): 8-task counterexample $\mathcal{P}_0$
  (Section 3.3, Figure 2), exact optimal makespan `16 / 5`, constant list-scheduling output `x0P0`
  with makespan `4`, and positive optimality gap `4 / 5`.
- [SkipExtended.lean](Papers/arxiv_2603_23249/SkipExtended.lean): skip-extended actions (`eq. (12)`), strictly decreasing
  skip score (`eq. (7)`), masked softmax policy (`eq. (8)`), Algorithm 2 (`Sampling`, `Greedy`,
  no-skip restriction), SGS rollout simulation, and skip-extended generation map $S_d$
  (Algorithm 3, `skipExtendedGenMap`).
- [RolloutOptimality.lean](Papers/arxiv_2603_23249/RolloutOptimality.lean): Theorem 1 (`\label{thm1}`, parts (1)–(4):
  termination/feasibility, positive probability on `sgsSchedule` and strict-order realization,
  greedy optimal score existence, no-skip failure on $\mathcal{P}_0$) and failure of arbitrary
  non-decreasing or constant skip scores on $\mathcal{P}_0$ (Section 5.3, Figure 5).
- [RolloutGap.lean](Papers/arxiv_2603_23249/RolloutGap.lean): compatibility-free Theorem 1(1), image-level
  Theorem 1(2) over `reachableSchedules (IsFeasibleOrder P) (sgsSchedule P)`, tie-breaking-free
  Theorem 1(3)–(4), transitive-reduction minimum makespan invariance (`eliminatedProblem_minMakespan`),
  and constructive `stepScoreGreedySchedule` positive optimality gap on $\mathcal{P}_0$
  (`optimalityGap_stepScoreGreedy_monotone_skip_pos`).
- [NeuralWeCAN.lean](Papers/arxiv_2603_23249/NeuralWeCAN.lean): weighted cross-attention (`weca`, `wecaPools`) vs
  inside-softmax separation (`weca_separates_wecaInside_witness`), LDDGNN multi-head layer
  (Appendix F.1), decoder scores and skip parameters, trajectory log-probability sum, and normed
  REINFORCE gradient (`reinforce_gradient_alg2Rollout`, `reinforce_gradient_batch`).
- [WeCANArchitecture.lean](Papers/arxiv_2603_23249/WeCANArchitecture.lean): canonical `NeuralNetwork.AffineLayer`,
  `NeuralNetwork.ANNChain`, `NeuralNetwork.AttentionHead`, and `NeuralNetwork.MultiHeadAttention`
  formulation of the WeCAN components (`rawTaskFeature`, `rawPoolFeature`, `initTaskEmbed`,
  `initPoolEmbed` with trailing `Real.gelu`, `multiHeadWeCA`, `multiHeadWeCAPools`,
  `lddgnnLayerANN`, `WeCANEncoderBlock`, `WeCANModel`, `wecanForward`), unconditional Sigmoid
  positivity (`isPositive_decoderSkipParamsANN`), modular component differentiability theorems,
  general arbitrary-dimension `weca` vs `wecaInside` separation (`weca_separates_wecaInside_general`),
  and end-to-end differentiability & REINFORCE gradient (`reinforce_gradient_wecan`,
  `reinforce_gradient_wecan_batch`).
- [WeCANFullModel.lean](Papers/arxiv_2603_23249/WeCANFullModel.lean): staged Section 4.3 + Appendix F.1–F.2 encoder-decoder
  pipeline (`LDDGNNLayer`, `lddgnnStack`, `AlternatingWeCABlock`, `alternatingWeCAEncode`,
  `twoHiddenSkipMLP`, `WeCANPaperModel`, `wecanPaperForward`), Appendix F.2 hyperparameter
  instantiation (`PaperWeCANModel`, `paperWeCAN_dimensions`, `exists_paperWeCANModel`),
  transitive-reduction invariance (`wecanForward_eliminatedProblem`,
  `wecanPaperForward_eliminatedProblem`), end-to-end differentiability & REINFORCE gradients
  (`differentiableAt_wecanPaperForward`, `reinforce_gradient_wecanPaper`,
  `reinforce_gradient_wecanPaper_batch`), and non-vacuity (`exists_nontrivial_wecanPaperModel`).
- [Counterexamples.lean](Papers/arxiv_2603_23249/Counterexamples.lean): joint non-vacuity witness on a non-degenerate
  4-task, 2-pool, 2-resource heterogeneous DAG instance (`hetWitnessProblem`) and compiling
  counterexamples for all five statement discrepancies documented under `## Formalization Notes`.

## Formalization Notes

All items below concern compiled text in `DAG_scheduling-arxiv.tex`
(`arXiv:2603.23249v2`) under the paper's standing assumptions (`t(v) > 0`, `ρ(v) ≥ 0`, `λ(c) ≥ 0`,
`K_acc(v, c) ≥ 0`, DAG `(V, E)`). All counterexamples and repaired theorems are formalized under
standard Lean axioms inside `namespace Papers.arxiv_2603_23249`.

1. **Missing `s(v) +` in the active-task set `F(τ, c)`** (`DAG_scheduling-arxiv.tex:152`,
   Section 2.1 / eq. (1); `DAG_scheduling-arxiv.tex:1129`, Appendix A.1 / eq. (9), `arXiv:2603.23249v2`):
   - *Discrepancy*: The compiled text writes $F(\tau, c) := \{ v \in V \mid c(v) = c,\, s(v) \le \tau < t_{\mathrm{act}}(v, c(v)) \}$,
     omitting `s(v) +` in the upper endpoint. Whenever $s(v) \ge t_{\mathrm{act}}(v, c(v))$, the
     interval $[s(v), t_{\mathrm{act}}(v, c(v)))$ is empty, allowing overlapping tasks to bypass
     capacity constraints.
   - *Counterexample* (`Counterexamples.lean`): `Papers.arxiv_2603_23249.activeWindowCounterexampleProblem_isWellFormed`,
     `Papers.arxiv_2603_23249.paperActiveTasks_activeWindowCounterexample_eq_empty`,
     `Papers.arxiv_2603_23249.activeWindowCounterexampleSchedule_isPaperLiteralFeasible`, and
     `Papers.arxiv_2603_23249.not_isFeasibleSchedule_activeWindowCounterexampleSchedule` (two unit
     tasks of demand `2` both starting at `τ = 2` on a pool of capacity `2`).
   - *Repaired formulation*: `runningTasks` (`Problem.lean`) uses $s(v) \le \tau < s(v) + t_{\mathrm{act}}(v, c(v))$,
     matching $t_{\mathrm{end}}(v) = s(v) + t_{\mathrm{act}}(v, c(v))$ in Algorithm 1 and Proposition 5.

2. **Same-pool simultaneous starts and order recovery in $S_{\mathrm{SGS}}$**
   (`DAG_scheduling-arxiv.tex:353-391`, Section 3.2 Proposition 3 `\label{pro:SGS-well-defined}`;
   `DAG_scheduling-arxiv.tex:497-537`, Section 3.4 Proposition 5 `\label{pro:SGS-oco}`, `arXiv:2603.23249v2`):
   - *Discrepancy*: Under cumulative resource capacities, multiple tasks on the same pool $c$ can
     start simultaneously ($s(u) = s(v)$) under $S_{\mathrm{SGS}}(w)$. Any deterministic extraction
     map $T : \mathcal{X} \to \mathcal{B}$ depending only on `(start, pool)` cannot invert
     $S_{\mathrm{SGS}}$ or make $S_{\mathrm{SGS}}$ strictly OCO (`IsStrictOCO`) across distinct orders
     that collide under simultaneous starts.
   - *Counterexample* (`Counterexamples.lean`): `Papers.arxiv_2603_23249.tieBreakCounterexampleProblem_isWellFormed`,
     `Papers.arxiv_2603_23249.extractOrder_sgsSchedule_tieBreakCounterexampleOrder_ne`,
     `Papers.arxiv_2603_23249.not_isStrictOCO_sgsSchedule_tieBreakCounterexample`, and
     `Papers.arxiv_2603_23249.no_map_inverts_sgsSchedule_tieBreakCounterexample`.
   - *Repaired formulation*: Unconditional compatibility `isOrderCompatible_sgsSchedule` (`SerialSGS.lean`)
     and `sgsSchedule_isOrderCompatibleOCO` (`OCO.lean`) yield `optimalityGap_sgsSchedule_eq_zero`
     unconditionally; exact inversion and strict OCO hold under distinct same-pool start times
     (`extractOrder_sgsSchedule_eq_of_strict`, `sgsSchedule_isStrictOCO_of_strict`) or pairwise
     capacity conflicts (`extractOrder_sgsSchedule_eq_of_pairwise_conflict`).

3. **Unpinned $t_{\max}$ and unbounded-horizon schedules in the MILP bijection**
   (`DAG_scheduling-arxiv.tex:1134-1182`, Appendix A.1 eqs. (10)–(11) and Proposition 6, `arXiv:2603.23249v2`):
   - *Discrepancy*: Increasing $t_{\max}$ strictly above makespan preserves all inequalities in (11),
     breaking injectivity of $\phi$; conversely, any finite big-$M$ constant $C_1^{\mathrm{up}}$
     bounds $s_j + t_j^{\mathrm{act}} - s_i \le C_1^{\mathrm{up}}$, excluding arbitrarily delayed
     feasible schedules from $\phi$'s image.
   - *Counterexamples* (`Counterexamples.lean`):
     `Papers.arxiv_2603_23249.milpCounterexampleSol₁_ne_milpCounterexampleSol₂`,
     `Papers.arxiv_2603_23249.milpCounterexampleSol_feasible_and_same_schedule`,
     `Papers.arxiv_2603_23249.isFeasibleSchedule_milpIdleCounterexampleSchedule`,
     `Papers.arxiv_2603_23249.not_isBoundedHorizonSchedule_milpIdleCounterexampleSchedule`, and
     `Papers.arxiv_2603_23249.milpIdleCounterexampleSchedule_not_in_image`.
   - *Repaired formulation* (`MILP.lean`): `heterogeneousMILPEquivBoundedSchedule` and
     `homogeneousMILPEquivBoundedSchedule` establish exact bijections onto tight ($t_{\max} = f(x)$)
     bounded-horizon schedules, `isBoundedHorizonSchedule_sgsSchedule` and
     `isBoundedHorizonSchedule_sgsSchedule_homogeneous` place every `sgsSchedule` inside the
     bounded horizon, and `sInf_heterogeneousMILP_tmax_eq_minMakespan` and
     `sInf_homogeneousMILP_tmax_eq_minMakespan` recover the optimal makespan.

4. **Cross-pool sink relocation and SGS lifting in Theorem 2**
   (`DAG_scheduling-arxiv.tex:1256-1300`, Appendix A.3 Theorem 2, Steps 1–2, `arXiv:2603.23249v2`):
   - *Discrepancy*: Step 1 (line 1289) lifts the inductive path on $V \setminus \{v_0\}$ by placing
     the sink $v_0$ at the end of its pool in $w$, omitting the cross-pool move to $w'.\mathrm{pool}(v_0)$
     when $w.\mathrm{pool}(v_0) \ne w'.\mathrm{pool}(v_0)$. Step 2 (lines 1293–1299) lifts
     $w^{(i)}$ via $x^{(i)} := S_{\mathrm{SGS}}(w^{(i)})$, which can fail to match $x$ or preserve
     extracted order when $x$ has idle delays or concurrent same-pool starts.
   - *Counterexamples* (`Counterexamples.lean`):
     `Papers.arxiv_2603_23249.sinkCounterexampleOrder₁_not_reachable_without_crossPool_sink`,
     `Papers.arxiv_2603_23249.sinkCounterexampleOrder₁_mem_insertNeighborhood`, and
     `Papers.arxiv_2603_23249.sgsSchedule_extractOrder_idleCounterexampleSchedule_ne`.
   - *Repaired formulation* (`LocalSearch.lean`): `feasibleOrders_connected_under_insert` appends
     the cross-pool sink insertion via `insertAtPoolEnd`, and `exists_optimal_schedule_insert_path`
     proves Theorem 2 unconditionally by choosing realizing schedules via `isFeasibleOrder_iff_exists_schedule`
     (with `exists_optimal_sgs_insert_path_of_strict` recording the SGS path under strict starts).

5. **Multi-pool masking guard in Algorithm 3**
   (`DAG_scheduling-arxiv.tex:1229-1236`, Appendix A.2 Algorithm 3, `arXiv:2603.23249v2`):
   - *Discrepancy*: Line 1229 advances time only when *all* actions in $\mathcal{A}$ are masked,
     then line 1235 selects the first unmasked index $t \in I$ in the remaining suffix. On a
     multi-pool instance, all suffix actions may target a full pool while an unused action on an
     idle pool remains unmasked in $\mathcal{A}$, stalling line 1235.
   - *Counterexample* (`Counterexamples.lean`): `Papers.arxiv_2603_23249.alg3Counterexample_literal_stall_and_repaired_feasible`.
   - *Repaired formulation* (`SkipExtended.lean`): `skipExtendedStep` advances simulation time via
     `advanceStep` whenever `eraseFirstPred` finds no eligible action in the remaining suffix and
     `HasRunningTask P st` holds, ensuring totality, feasibility (`isFeasibleSchedule_skipExtendedGenMap`),
     and zero optimality gap (`optimalityGap_skipExtendedGenMap_eq_zero`).
