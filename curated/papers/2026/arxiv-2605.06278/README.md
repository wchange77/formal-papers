# PACE: Prune-And-Compress Ensemble Models (`arXiv:2605.06278v1`)

Lean 4 formalization of the mathematical definitions, optimization formulations, column-generation
pricing theory, constraint-programming separation models, isolation-forest plausibility regions, and
two-phase compression-and-pruning guarantees of *PACE: Prune-And-Compress Ensemble Models*
(`arXiv:2605.06278v1`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes identified in the compiled
source of Fabian Akkerman, Julien Ferry, Théo Guyard, and Thibaut Vidal, *PACE: Prune-And-Compress
Ensemble Models* (`arXiv:2605.06278v1`). Each item references the exact compiled TeX location, gives
a self-contained mathematical witness formalized on genuine carriers in
`Papers/arxiv_2605_06278/Counterexamples.lean`, and identifies the sharp amended theorems proved in
`Papers/arxiv_2605_06278/`.

---

### 1. Tie-Breaking and Rescaling in Problem `(P)` and `\eqref{prob:l1-lp}` (`sections/introduction.tex`, lines 4–9; `sections/framework.tex`, lines 5–33)

- **Compiled statement**: Equation `\eqref{eq:majority_vote}` defines ensemble prediction as
  $V_{\boldsymbol{h}}(\boldsymbol{w}, \mathbf{x}) \in \arg\max_{y \in \mathcal{Y}} \sum_{h \in
  \boldsymbol{h}} w_h \cdot h_y(\mathbf{x})$, and Problems `(P)` (`\eqref{prob:l0}`) and `(R)`
  (`\eqref{prob:l1}`) minimize $\|\boldsymbol{w}\|_0$ and $\|\boldsymbol{w}\|_1$ subject to
  $V_{\boldsymbol{h}}(\boldsymbol{w}, \mathbf{x}) = V_{\boldsymbol{h}^o}(\boldsymbol{w}^o,
  \mathbf{x})$ for all $\mathbf{x} \in \mathcal{X}^o$. In Section 3 (`sections/outerloop.tex`,
  line 29), `(R)` is cast as the unit-margin LP `\eqref{prob:l1-lp}` enforcing
  $\sum_{h \in \boldsymbol{h}} w_h (h_{y^o}(\mathbf{x}) - h_y(\mathbf{x})) \ge 1$ for all
  $y \ne y^o$.
- **Note**: Under literal set membership $y^o(\mathbf{x}) \in \arg\max_y \sum_h w_h
  h_y(\mathbf{x})$ (`IsArgmaxFaithfulOn`), exact score ties and even $\boldsymbol{w} = \mathbf{0}$
  satisfy the condition (`l0ArgmaxOptimalValue = 0`), and nonzero tied weights can yield a strictly
  smaller $\ell_0$ support size than any tie-free solution while failing positive rescaling to unit
  margins $\ge 1$. Moreover, setting $\eta = \delta = 0$ in `sections/framework.tex` line 75 only
  recovers the whole space $\mathcal{X}$ when $\boldsymbol{w}^o$ has no score ties on $\mathcal{X}$.
- **Formalized counterexample**: `Papers.arxiv_2605_06278.argmax_vs_strict_pruning_counterexample`
  (`Papers/arxiv_2605_06278/Counterexamples.lean`) constructs two `{0, 1}`-valued decision trees
  $h_A, h_B$ on $\mathcal{X}^o = \{0, 1\} \subset \mathbb{R}$ with $y^o \equiv \mathrm{true}$ where
  $\boldsymbol{w} = \mathbf{0}$ gives $\ell_0 = 0$ and $\boldsymbol{w}_1 = e_{h_A}$ gives $\ell_0 =
  1$ under optimistic argmax feasibility (`IsL0ArgmaxFeasible`), whereas tie-free faithfulness
  across all valid argmax selectors (`IsL0PruningFeasible`, matching positive rescaling to
  `\eqref{prob:l1-lp}`) requires both trees (`l0OptimalValue = 2`).
- **Adjusted formulation (`Papers/arxiv_2605_06278/Framework.lean`)**:
  - `IsArgmaxFaithfulOn`, `IsL0ArgmaxFeasible`, `l0ArgmaxOptimalValue_eq_zero`: formalizes the
    literal argmax condition and proves `isArgmaxFaithfulOn_iff_exists_validSelector` and the
    trivial $\boldsymbol{w} = \mathbf{0}$ collapse.
  - `IsL0PruningFeasible`, `isStrictFaithfulOn_iff_forall_validSelector`,
    `l0OptimalValue_eq_unitMargin`: proves that requiring `y^o(x)` to be selected by *every* valid
    argmax selector (`IsStrictFaithfulOn`) is equivalent to positive margin and preserves exact
    optimal-value agreement between `(P)` and unit-margin `\eqref{prob:l1-lp}`, while
    `confidenceRegion_zero_eq` characterizes when $\mathcal{X}_0 = \mathcal{X}$.

---

### 2. Column-Generation Pricing under Primal Degeneracy, Dual Notation, and Binary Normalization

#### 2a. Pricing minimizers under multiple dual optima (`sections/outerloop.tex`, lines 35–49)

- **Compiled statement**: Proposition 1 defines
  $$c^\star = \min_{h \in \mathcal{H}} \; 1 - \sum_{\mathbf{x} \in \mathcal{X}^o} \sum_{y \ne y^o} v_{\mathbf{x}, y} \cdot \big(h_{y^o}(\mathbf{x}) - h_y(\mathbf{x})\big),$$
  where $v_{\mathbf{x}, y} \ge 0$ is an optimal solution in the dual of the restricted LP
  `\eqref{prob:l1-lp}` on $\boldsymbol{h} \subseteq \mathcal{H}$, and states: *"If $c^\star < 0$,
  any minimizer to Problem `\eqref{prob:pricing}` is an improving learner verifying
  $h \in \mathcal{L}(\boldsymbol{h})$. Otherwise, we have $\mathcal{L}(\boldsymbol{h}) = \emptyset$."*
- **Note**: The stopping direction ($c^\star \ge 0 \implies \mathcal{L}(\boldsymbol{h}) =
  \emptyset$ and $\ell(\mathcal{H}) = \ell(\boldsymbol{h})$) holds unconditionally for *any* optimal
  dual solution $v^\star$. However, when Problem `\eqref{prob:l1-lp}` is primally degenerate and
  admits multiple optimal dual solutions—a standard phenomenon in column generation—an individual
  optimal dual solution $v^\star$ can yield $c^\star < 0$ while its unique pricing minimizer $h^\star$
  produces $\ell(\boldsymbol{h} \cup \{h^\star\}) = \ell(\boldsymbol{h})$, so
  $h^\star \notin \mathcal{L}(\boldsymbol{h})$ and $\mathcal{L}(\boldsymbol{h}) = \emptyset$.
- **Formalized counterexample**: `Papers.arxiv_2605_06278.pricing_degeneracy_counterexample`
  (`Papers/arxiv_2605_06278/Counterexamples.lean`) constructs four samples
  $\mathcal{X}^o = \{1, 2, 3, 4\} \subset \mathbb{R}$, binary labels, and four `{0, 1}`-valued
  decision-tree learners $h_1, h_2, h_3, h_4$ with $\boldsymbol{h} = \boldsymbol{h}^o =
  \{h_1, h_2, h_3\}$ and $\boldsymbol{w}^o = (1, 1, 1)$. The vector $v^\star = (1, 1, 1, 0)$ is
  optimal for the dual of `\eqref{prob:l1-lp}` and yields $c^\star = -2 < 0$ with unique minimizer
  $h_4$, yet $\ell(\boldsymbol{h} \cup \{h_4\}) = 3 = \ell(\boldsymbol{h})$ and
  $\mathcal{L}(\boldsymbol{h}) = \emptyset$.
- **Adjusted formulation (`Papers/arxiv_2605_06278/ColumnGeneration.lean`)**:
  - `pricing_stopping_of_reducedCost_nonneg` and `pricing_stopping_of_minReducedCost_nonneg`:
    whenever $c^\star \ge 0$ at *any* optimal dual solution, $\ell(\boldsymbol{h}) =
    \ell(\mathcal{H})$ and $\mathcal{L}(\boldsymbol{h}) = \emptyset$ unconditionally.
  - `mem_improvingLearnerSet_iff_forall_dualOpt`: across arbitrary (possibly degenerate) instances,
    $h \in \mathcal{L}(\boldsymbol{h})$ holds **if and only if** its reduced cost is strictly
    negative at **every** optimal dual solution of `\eqref{prob:l1-lp}`.
  - `pricing_minimizer_mem_improvingLearnerSet_of_unique_dualOpt`: whenever the optimal dual
    solution $v^\star$ is unique, $c^\star < 0$ ensures that every minimizer of
    `\eqref{prob:pricing}` belongs to $\mathcal{L}(\boldsymbol{h})$.

#### 2b. Binary classification pricing equivalence without score normalization (`sections/outerloop.tex`, lines 65–72)

- **Compiled statement**: For binary classification $\mathcal{Y} = \{-1, +1\}$, the paper states
  that the margin-maximizing pricing problem `\eqref{prob:pricing-reformulated}` can be
  *"equivalently expressed as"* $\max_{h \in \mathcal{H}} \sum_{\mathbf{x} \in \mathcal{X}^o}
  v_{\mathbf{x}, -y^o} \cdot h_{y^o}(\mathbf{x})$ (`\eqref{prob:pricing-binary}`), without assuming
  that $h_{+1}(\mathbf{x}) + h_{-1}(\mathbf{x})$ is constant across learners $h \in \mathcal{H}$.
- **Note**: Because `sections/introduction.tex` (line 3) defines learners generally via
  nonnegative scores $h_y : \mathcal{X} \to \mathbb{R}_+$, removing $-h_{-y^o}(\mathbf{x})$ from
  $h_{y^o}(\mathbf{x}) - h_{-y^o}(\mathbf{x}) = 2 h_{y^o}(\mathbf{x}) - (h_{+1}(\mathbf{x}) +
  h_{-1}(\mathbf{x}))$ alters the maximizer unless $h_{+1}(\mathbf{x}) + h_{-1}(\mathbf{x}) = c$
  is constant across $h \in \mathcal{H}$.
- **Formalized counterexample**: `Papers.arxiv_2605_06278.binary_pricing_unnormalized_counterexample`
  (`Papers/arxiv_2605_06278/Counterexamples.lean`) exhibits two nonnegative binary decision trees on
  $\mathcal{X}^o = \{0\}$ scoring $(1, 0)$ and $(2, 2)$ where `\eqref{prob:pricing-binary}` strictly
  prefers the tied learner $(2, 2)$ ($2 > 1$) while `\eqref{prob:pricing-reformulated}` strictly
  prefers $(1, 0)$ ($1 > 0$).
- **Adjusted formulation (`Papers/arxiv_2605_06278/ColumnGeneration.lean`)**:
  `pricingMarginScore_bool_eq_of_sum_eq`, `pricingMarginScore_bool_le_iff_binaryTargetScore_le_of_sum_eq`,
  and their probability-simplex ($c = 1$) specializations prove the identity and exact ranking
  equivalence whenever $h_{\mathrm{true}}(\mathbf{x}) + h_{\mathrm{false}}(\mathbf{x}) = c$ on
  $\mathcal{X}^o$.

#### 2c. Dual constraint direction and inactive reduced costs (`sections/supp-cg.tex`, lines 40–50)

- **Compiled statement**: Appendix B.1 writes the dual of
  $\min \{\mathbf{d}_I^\top \mathbf{w}_I: \mathbf{A}_I \mathbf{w}_I \ge \mathbf{b},\;
  \mathbf{w}_I \ge \mathbf{0}\}$ as $\max \{\mathbf{b}^\top \mathbf{v}: \mathbf{A}_I^\top
  \mathbf{v} \ge \mathbf{d}_I,\; \mathbf{v} \ge \mathbf{0}\}$ in `\eqref{prob:lp-dual}`, and states
  on line 50 that $c_i = d_i - \mathbf{a}_i^\top \mathbf{v}^\star = 0$ whenever $i \in I$.
- **Note**: The dual of a minimization LP with $\mathbf{A}_I \mathbf{w}_I \ge \mathbf{b}$ and
  $\mathbf{w}_I \ge \mathbf{0}$ has upper-bounded dual constraints
  $\mathbf{A}_I^\top \mathbf{v} \le \mathbf{d}_I$; reversing the inequality to $\ge \mathbf{d}_I$
  makes the maximization objective unbounded above on positive data. Moreover, for $i \in I$, dual
  feasibility gives $c_i \ge 0$, while complementary slackness guarantees $c_i = 0$ when the primal
  variable is active ($w^\star_i > 0$), whereas inactive learners in $\boldsymbol{h}$ ($w^\star_i =
  0$) can have strictly positive reduced cost $c_i > 0$.
- **Formalized counterexamples**: `Papers.arxiv_2605_06278.lp_dual_ge_unbounded_counterexample`
  and `Papers.arxiv_2605_06278.inactive_learner_pos_reducedCost_counterexample`
  (`Papers/arxiv_2605_06278/Counterexamples.lean`).
- **Adjusted formulation (`Papers/arxiv_2605_06278/ColumnGeneration.lean`)**: Dual feasibility and
  optimality are stated using `LinearProgramming.IsIneqDualFeasible` /
  `LinearProgramming.IsIneqDualOptimal` ($\mathbf{A}_I^\top \mathbf{v} \le \mathbf{d}_I$,
  $\mathbf{v} \ge \mathbf{0}$), with `dualSlack_nonneg_of_mem` ($c_i \ge 0$ for all $i \in I$) and
  `dualSlack_eq_zero_of_pos` ($c_i = 0$ whenever $w_i > 0$).

---

### 3. Tie-Breaking in the Pairwise Separation Inequality (`sections/innerloop.tex`, lines 37–41; `sections/supp-oracle.tex`, lines 64, 79)

- **Compiled statement**: Constraint `\eqref{oracleconstr:separation_constraint}` searches for
  separating samples via the strict inequality
  $\sum_{h \in \boldsymbol{h}} w_h (r_{h y} - r_{h y^o}) > 0$ for distinct labels $(y^o, y)$, and
  Section 4 states that infeasibility across all pairs $(y^o, y)$ certifies faithfulness
  $\mathcal{S}_{\boldsymbol{h}}(\boldsymbol{w}) = \emptyset$.
- **Note**: Infeasibility of the strict inequality $> 0$ across all $y \ne y^o$ characterizes
  optimistic argmax membership $y^o(\mathbf{x}) \in \arg\max_{\tilde{y}} \sum_{h \in \boldsymbol{h}}
  w_h h_{\tilde{y}}(\mathbf{x})$, permitting exact score ties on unseen samples outside
  $\mathcal{X}^o$. When an optimal solution $\boldsymbol{w}^\star$ of `\eqref{prob:l1-lp}` ties two
  classes equally on unseen points in $\mathcal{X}_\eta \cap \mathcal{X}_\delta$ whose initial
  predictions $y^o$ have opposite signs, the strict separation system is infeasible for all
  $(y^o, y)$, yet no single score-determined predictor $V_{\boldsymbol{h}}(\boldsymbol{w}^\star,
  \cdot)$ can agree with $V_{\boldsymbol{h}^o}(\boldsymbol{w}^o, \cdot)$ on both points.
- **Formalized counterexample**: `Papers.arxiv_2605_06278.strict_separation_tie_counterexample`
  (`Papers/arxiv_2605_06278/Counterexamples.lean`).
- **Adjusted formulation (`Papers/arxiv_2605_06278/DecisionTreeCP.lean`)**:
  - `strictPairSeparation_sound` and `forall_not_strictPairSeparation_iff_optimistic`: every
    feasible solution of the strict separation system is a genuine separating sample for every valid
    selector, and infeasibility across all $(y^o, y)$ is equivalent to optimistic argmax membership
    `IsMajorityVote w x (V₀ x)` across $\mathcal{X}_\eta \cap \mathcal{X}_\delta$.
  - `forall_not_weakPairSeparation_iff_strict` and
    `separatingSamples_eq_empty_of_forall_not_weakPairSeparation`: replacing $> 0$ with the weak
    inequality $\ge 0$ (`SatisfiesWeakPairSeparation`) characterizes tie-free strict faithfulness
    `IsStrictMajorityVote w x (V₀ x)` and certifies $\mathcal{S}_{\boldsymbol{h}}(\boldsymbol{w}) =
    \emptyset$ for every valid majority-vote selector.

---

### 4. Continuous Feature Discretization Domain, Half-Open Split Cells, and Coefficient Scaling (`sections/supp-oracle.tex`, lines 45–55, 95)

- **Compiled statement**: Appendix C.2 states that any feature value $x_i \in [a, a')$ between
  consecutive split levels of $\mathcal{X}_i$ belongs to the same decision region of a tree, and
  `\eqref{prob:full-cp-model}` (line 95) restricts the discrete feature domain to $x_i \in
  \mathcal{X}_i$, where $\mathcal{X}_i$ is pre-computed from the split levels of the initial
  ensemble $(\boldsymbol{h}^o, \boldsymbol{w}^o)$ (with lines 45, 99 omitting newly generated
  learners $\boldsymbol{h} \setminus \boldsymbol{h}^o$). Appendix C.3 further writes `α_scaled =
  round(α · 10^d)` and notes invariance under positive rescaling.
- **Note**: Because the tree branching constraints `\eqref{oracleconstr:flow_vars_consistency}`
  test $x_i > a$ and $x_i \le a$, (i) the constant-routing cells between consecutive split
  thresholds $a < a'$ are left-open, right-closed intervals $(a, a']$ rather than $[a, a')$ (since
  $x_i = a$ satisfies $x_i \le a$ while $x_i \in (a, a')$ satisfies $x_i > a$), and (ii) restricting
  $x_i$ strictly to the split thresholds $\mathcal{X}_i$ of the initial ensemble omits the upper
  cell $(a_{\max}, +\infty)$ as well as any new split thresholds introduced by Phase-1 generated
  learners in $\boldsymbol{h}$ or isolation trees in $\mathcal{T}$ (and yields an empty domain if no
  tree splits on coordinate $i$). Additionally, exact inequality preservation under rescaling holds
  for exact scaling $\alpha \mapsto \alpha \cdot 10^d$ (and for `scaleRound d α` on exact
  $d$-decimal rationals $k / 10^d$), whereas general rounding of non-decimal or irrational quantities
  such as $c(s)$ can collapse distinct coefficients.
- **Formalized counterexamples**:
  `Papers.arxiv_2605_06278.split_levels_only_discretization_counterexample` and
  `Papers.arxiv_2605_06278.left_closed_interval_not_indistinguishable`
  (`Papers/arxiv_2605_06278/Counterexamples.lean`).
- **Adjusted formulation (`Papers/arxiv_2605_06278/DecisionTreeCP.lean`)**:
  - `same_cuts_of_mem_Ioc` and `AxisTree.eval_eq_of_same_cuts`: tree leaf routing and prediction
    scores are constant on every half-open cell $(a, a']$ containing no interior split threshold.
  - `splitRepresentatives`, `exists_tree_separation_iff_exists_in_grid`, and
    `exists_weak_tree_separation_iff_exists_in_grid`: collecting all split thresholds $S_i$ across
    $\boldsymbol{h}^o \cup \boldsymbol{h} \cup \mathcal{T}$ and augmenting $S_i$ with a single
    point above $\max S_i$ (or $\{0\}$ when $S_i = \emptyset$) produces a finite grid of at most
    $|S_i| + 1$ values per coordinate on which discrete separation is identically equivalent to
    continuous separation over $\mathbb{R}^\iota$.
  - `scaleRound_exact_of_decimal` and `satisfiesStrictPairSeparation_decimalScale_iff`: proves exact
    rounding recovery for $k / 10^d$ rationals and exact invariance under $10^d$ scaling without
    lossy truncation.

## Source & Attribution

- **Title**: *PACE: Prune-And-Compress Ensemble Models*
- **Author(s)**: Fabian Akkerman, Julien Ferry, Théo Guyard, Thibaut Vidal
- **Copyright**: Copyright © 2026 Fabian Akkerman, Julien Ferry, Théo Guyard, Thibaut Vidal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06278 (`arXiv:2605.06278v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, optimization problems, propositions, equivalences, and framework
guarantees in Sections 1–4 and Appendices B–C of `arXiv:2605.06278v1` are formalized and verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorem axioms and zero unproved conjecture or preprint hypotheses. Section 5 and Appendices D–E
report empirical runtime benchmarks and dataset ablation tables on Random Forest and AdaBoost
ensembles and contain no additional mathematical theorems; Result 2's structural phenomenon—that
active learner generation followed by $\ell_0$ pruning can strictly outperform pruning the initial
ensemble alone while preserving global faithfulness—is additionally witnessed constructively in two
dimensions in `Pipeline.lean`.

Where compiled statements in `arXiv:2605.06278v1` require mathematical refinements (argmax
tie-breaking between `(P)` and `\eqref{prob:l1-lp}`, primal degeneracy and binary score
normalization in Section 3's pricing criteria, dual constraint orientation and inactive reduced costs
in Appendix B, score ties in the pairwise separation constraint, and the upper cell / half-open
interval / scaling details in Appendix C), both the exact amended theorems and concrete
counterexamples on genuine decision-tree and linear-programming carriers are proved; see
`## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2605_06278` and are exported through
[`Papers/arxiv_2605_06278.lean`](Papers/arxiv_2605_06278/):

- [`Defs.lean`](Papers/arxiv_2605_06278/Defs.lean) — Base learners (`Learner`), finitely-supported nonnegative weight
  vectors (`IsSupportedNonneg`), weighted class scores (`ensembleScore`), pairwise margins
  (`ensembleMargin`), majority-vote optimality (`IsMajorityVote`, `IsStrictMajorityVote`,
  `IsValidSelector`), and the $\ell_0$ and $\ell_1$ norms (`l0Norm`, `l1Norm`).
- [`Framework.lean`](Papers/arxiv_2605_06278/Framework.lean) — Optimistic argmax vs. tie-free sparse $\ell_0$ pruning
  problem `(P)` (`IsArgmaxFaithfulOn`, `IsStrictFaithfulOn`, `IsL0ArgmaxFeasible`,
  `l0ArgmaxOptimalValue`, `IsL0PruningFeasible`, `IsL0PruningOptimal`, `l0OptimalValue`),
  unit-margin $\ell_1$ linear-programming relaxation `(R)` (`IsMarginLPFeasible`,
  `IsL1RelaxationFeasible`, `IsL1RelaxationOptimal`, `l1OptimalValue`), positive scale invariance
  (`isMarginLPFeasible_smul_iff`, `l0OptimalValue_eq_unitMargin`), improving-learner set
  $\mathcal{L}(\boldsymbol{h})$ (`improvingLearnerSet`), the Section 2 pruning guarantee
  (`pruning_guarantee`), confidence and plausibility regions $\mathcal{X}_\eta$ and
  $\mathcal{X}_\delta$ (`confidenceRegion`, `plausibilityRegion`), separating samples
  $\mathcal{S}_{\boldsymbol{h}}(\boldsymbol{w})$ (`separatingSamples`), and the Section 2
  faithfulness guarantee (`faithfulness_guarantee`).
- [`Trees.lean`](Papers/arxiv_2605_06278/Trees.lean) — Inductive axis-aligned real-feature decision trees (`AxisTree`),
  structural leaf indexing (`AxisTree.Leaf`), path split sets (`lowerSplits`, `upperSplits`), unique
  leaf routing (`existsUnique_reachesLeaf`), binary leaf-flow constraints (`IsLeafFlow`,
  `isLeafFlow_iff_eq_indicator`), and decision-tree prediction flow equivalence (`TreeLearner`,
  `TreeLearner.flow_predict_iff`).
- [`ColumnGeneration.lean`](Papers/arxiv_2605_06278/ColumnGeneration.lean) — Inequality-form column generation built on
  `PaperLib.Optimization.LinearProgramming.StrongDuality`, strong duality for the ensemble LP
  relaxation (`exists_l1RelaxationOptimal_and_dualOptimal_of_feasible`), pricing reduced costs and
  margin maximization (`learnerReducedCost`, `pricingMarginScore`, `minReducedCost`), Proposition 1
  stopping and improving-learner characterizations (`pricing_stopping_of_reducedCost_nonneg`,
  `pricing_stopping_of_minReducedCost_nonneg`, `mem_improvingLearnerSet_iff_forall_dualOpt`,
  `pricing_minimizer_mem_improvingLearnerSet_of_unique_dualOpt`), constant-sum binary classification
  pricing (`binaryTargetScore`, `pricingMarginScore_bool_eq_of_sum_eq`,
  `pricingMarginScore_bool_eq`), and finite outer-loop termination
  (`columnGeneration_outer_steps_le_card_sub`).
- [`IsolationForest.lean`](Papers/arxiv_2605_06278/IsolationForest.lean) — Isolation-forest adjustment factor
  `isolationAdjustment` defined via `Real.eulerMascheroniConstant` and `Real.log`, positivity and
  strict monotonicity (`isolationAdjustment_pos`, `strictMonoOn_isolationAdjustment`), corrected
  path lengths (`correctedPathLength`), isolation trees (`IsolationTree`), CP leaf-flow plausibility
  equivalence (`le_sum_leafPlausibility_mul_iff_mem_plausibilityRegion`), and the scaled anomaly
  threshold equivalence (`two_rpow_neg_div_le_iff`, `scaledPlausibilityRegion_eq_plausibilityRegion`).
- [`DecisionTreeCP.lean`](Papers/arxiv_2605_06278/DecisionTreeCP.lean) — Pairwise constraint-based separation soundness and
  optimistic versus tie-free infeasibility characterizations (`strictPairSeparation_sound`,
  `forall_not_strictPairSeparation_iff_optimistic`, `forall_not_weakPairSeparation_iff_strict`),
  extended CP model equivalence (`IsFullCPSeparationWitness`, `exists_isFullCPSeparationWitness_iff`),
  split-threshold discretization and finite-grid equivalence (`splitRepresentatives`,
  `exists_tree_separation_iff_exists_in_grid`), and decimal coefficient scaling (`scaleRound`,
  `satisfiesStrictPairSeparation_smul_iff`).
- [`Pipeline.lean`](Papers/arxiv_2605_06278/Pipeline.lean) — Automatic $\ell_0$ and $\ell_1$ feasibility along the PACE
  loop (`initial_ensemble_l0_and_l1_feasible`), end-to-end two-phase PACE guarantees
  (`pace_two_phase_guarantees`), and a non-degenerate 2D decision-tree and isolation-forest witness
  (`pace_2d_decision_tree_witness`).
- [`Counterexamples.lean`](Papers/arxiv_2605_06278/Counterexamples.lean) — Genuine-carrier counterexamples accompanying
  `## Formalization Notes` (`argmax_vs_strict_pruning_counterexample`,
  `pricing_degeneracy_counterexample`, `binary_pricing_unnormalized_counterexample`,
  `lp_dual_ge_unbounded_counterexample`, `inactive_learner_pos_reducedCost_counterexample`,
  `strict_separation_tie_counterexample`, `split_levels_only_discretization_counterexample`, and
  `left_closed_interval_not_indistinguishable`).
