# Conformal Mixed-Integer Constraint Learning with Feasibility Guarantees (`arXiv:2506.03531v1`)

Lean 4 formalization of the mathematical definitions, conformal coverage guarantees, ground-truth feasibility theorems, MILP reformulations, surrogate-model MIP encodings, and optimization case studies from *Conformal Mixed-Integer Constraint Learning with Feasibility Guarantees* (`arXiv:2506.03531v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of Ovalle, Biegler, Grossmann, Laird, and Dulce Rubio, *Conformal Mixed-Integer Constraint Learning with Feasibility Guarantees*, `arXiv:2506.03531v1` (`https://arxiv.org/abs/2506.03531`). Each discrepancy is documented with a machine-checked counterexample and a proved repair under standard Lean axioms.

---

### 1. Noisy-Label Substitution in Theorem 4.1 (`methods.tex:49–55`, `app_proofs.tex:38–67`)

#### Source statement
- `preliminaries.tex:4` defines the true underlying constraint function as the conditional expectation $h(x) = \mathbb{E}[Y \mid X = x]$, and `preliminaries.tex:31–33` (Definition 3.1) defines ground-truth feasibility of a decision $x'$ as $h(x') \in \mathcal{Y}$.
- `preliminaries.tex:73–79` (Lemma 3.1) establishes conditional conformal coverage of the realized test outcome $Y_{N+1}$:
  $$\mathbb{P}(Y_{N+1} \in \mathcal{C}(X_{N+1}) \mid Y_{N+1} \in \mathcal{Y}) \ge 1 - \alpha, \qquad \mathbb{P}(Y_{N+1} \in \mathcal{C}(X_{N+1}) \mid Y_{N+1} \notin \mathcal{Y}) \ge 1 - \alpha.$$
- `methods.tex:49–55` (Theorem 4.1) states that under Lemma 3.1 and conditional independence (Assumption 4.1), a feasible solution $(X_{N+1}, Z)$ to `(C-MICL)` satisfies
  $$\mathbb{P}(h(X_{N+1}) \in \mathcal{Y} \mid (X_{N+1}, Z) \in \mathcal{F}_N) \ge 1 - \alpha.$$
- In the proof (`app_proofs.tex:59–61`), the conditioning event $Y_{N+1} \in \mathcal{Y}$ and the coverage event $Y_{N+1} \in \mathcal{C}(X_{N+1})$ are replaced by $h(X_{N+1}) \in \mathcal{Y}$ and $h(X_{N+1}) \in \mathcal{C}(X_{N+1})$ without a noiseless hypothesis $Y_{N+1} = h(X_{N+1})$.

#### Counterexample (`counterexample_thm_feas_c_micl_noisy` in `Witnesses.lean`)
Consider an exchangeable $13$-point permutation sample drawn uniformly without replacement from the multiset
$$\{(0, 0), (0, 4), (2, 0)\} \cup \{(1, 2) \text{ (5 copies)}\} \cup \{(1, 4) \text{ (5 copies)}\},$$
with target region $\mathcal{Y} = [-1, 1]$, learned predictor $\hat{h}(0) = 0, \hat{h}(1) = 2, \hat{h}(2) = 0$, residual score $s(x, y) = |y - \hat{h}(x)|$, and miscoverage level $\alpha = 7 / 11$ ($1 - \alpha = 4 / 11$):
1. The exact conditional expectation is $h(0) = 2$, $h(1) = 3$, and $h(2) = 0$, so $h(X_{12}) \in \mathcal{Y}$ holds iff the test index is $2$ ($X_{12} = 2$).
2. For every permutation $\sigma \in S_{13}$ and every $x \in \mathbb{R}$, both group conformal quantiles satisfy $\hat{q}_{1-\alpha}^y = 0$, giving $\mathcal{C}(x) = \{\hat{h}(x)\}$.
3. Thus `(C-MICL)` feasibility $\mathcal{C}(X_{12}) \subseteq [-1, 1]$ holds iff $X_{12} \in \{0, 2\}$, i.e. on the $3$ test indices $\{0, 1, 2\}$ ($\mathbb{P}(F) = 3 / 13$).
4. All hypotheses of Lemma 3.1 and Assumption 4.1 (`CondIndepFeasAndCoverageStrict`) hold simultaneously for both outcome coverage $\mathrm{Cov}_Y = \{Y_{12} \in \mathcal{C}(X_{12})\}$ ($1 = 1$ and $1/2 = 1/2$) and true-map coverage $\mathrm{Cov}_h = \{h(X_{12}) \in \mathcal{C}(X_{12})\}$ ($1 = 1$ and $0 = 0$), with strictly positive slice probabilities ($\mathbb{P}(F \cap B_h) = 1/13$, $\mathbb{P}(F \cap B_h^c) = 2/13$).
5. However,
   $$\mathbb{P}(h(X_{12}) \in \mathcal{Y} \mid (X_{12}, Z) \in \mathcal{F}_N) = \frac{1}{3} < \frac{4}{11} = 1 - \alpha.$$

#### Repaired formalization (`Basic.lean`)
We formalize three sound variants:
- `thm_feas_c_micl_outcome`: concludes $\mathbb{P}(Y_{N+1} \in \mathcal{Y} \mid (X_{N+1}, Z) \in \mathcal{F}_N) \ge 1 - \alpha$ directly from `lemma_gtf_coverage` and `CondIndepFeasAndCoverage` for $(F, \{Y_{N+1} \in \mathcal{C}(X_{N+1})\}, \{Y_{N+1} \in \mathcal{Y}\})$.
- `thm_feas_c_micl_noiseless`: derives $\mathbb{P}(h(X_{N+1}) \in \mathcal{Y} \mid (X_{N+1}, Z) \in \mathcal{F}_N) \ge 1 - \alpha$ when $Y_{N+1} = h(X_{N+1})$ almost surely.
- `thm_feas_c_micl_of_trueMapCoverage`: derives $\mathbb{P}(h(X') \in \mathcal{Y} \mid (X', Z') \in \mathcal{F}_N) \ge 1 - \alpha$ when conformal coverage holds directly for $h(X')$ conditional on $h(X') \in \mathcal{Y}$ and $h(X') \notin \mathcal{Y}$.

---

### 2. Empty Prediction Set in Classification Big-$M$ MIP (`app_conformal_ref.tex:48–59`)

#### Source statement
- `app_conformal_ref.tex:48–59` encodes $\mathcal{C}(x) \subseteq \mathcal{Y} = \mathcal{K}^{\mathrm{des}}$ for classification score $s(x, y) = -\hat{h}(x)^y$ via binary variables $w_k \in \{0, 1\}$ ($k \in \mathcal{K}$) and the four-constraint mixed-integer system (`lines 53–56`):
  $$-\hat{h}(x)^k - \hat{q}_{1-\alpha} \le M(1 - w_k) \quad \forall k \in \mathcal{K}, \qquad \hat{h}(x)^k + \hat{q}_{1-\alpha} + \epsilon \le M w_k \quad \forall k \in \mathcal{K},$$
  $$\sum_{k \in \mathcal{K}^{\mathrm{des}}} w_k \ge 1, \qquad w_k = 0 \quad \forall k \in \mathcal{K}^{\mathrm{und}}.$$

#### Discrepancy and counterexample (`counterexample_classification_mip_empty_set` in `Witnesses.lean`)
- When $-\hat{h}(x)^k > \hat{q}_{1-\alpha}$ for every $k \in \mathcal{K}$ (for instance $\mathcal{K} = \{\mathrm{false}, \mathrm{true}\}$, $\mathcal{K}^{\mathrm{des}} = \{\mathrm{true}\}$, $\mathcal{K}^{\mathrm{und}} = \{\mathrm{false}\}$, $\hat{h}(x)^k = -1$, $\hat{q}_{1-\alpha} = 0$, $M = 4$, $\epsilon = 1 / 2$), the conformal prediction set is empty ($\mathcal{C}(x) = \emptyset \subseteq \mathcal{K}^{\mathrm{des}}$ holds vacuously). However, for any $\epsilon > 0$ and **any** $M \in \mathbb{R}$, setting $w_k = 1$ in the first Big-$M$ inequality $-\hat{h}(x)^k - \hat{q}_{1-\alpha} \le M(1 - w_k) = 0$ forces $-\hat{h}(x)^k \le \hat{q}_{1-\alpha}$ (i.e. $k \in \mathcal{C}(x)$), so $w_k = 0$ for all $k \in \mathcal{K}$ when $\mathcal{C}(x) = \emptyset$, contradicting $\sum_{k \in \mathcal{K}^{\mathrm{des}}} w_k \ge 1$ (`not_satisfiesClassConformalBigM_of_empty`, `counterexample_classification_mip_empty_set`).
- In addition, when some class $k \in \mathcal{K}$ falls strictly inside the numerical tolerance strip $\hat{q}_{1-\alpha} < -\hat{h}(x)^k < \hat{q}_{1-\alpha} + \epsilon$, $w_k = 1$ violates $-\hat{h}(x)^k - \hat{q}_{1-\alpha} \le 0$ while $w_k = 0$ violates $\hat{h}(x)^k + \hat{q}_{1-\alpha} + \epsilon \le 0$, so **no** binary $w_k \in \{0, 1\}$ is feasible (`not_satisfiesClassConformalBigMWeak_of_strip`).

#### Repaired formalization (`ConformalReformulations.lean`)
- `SatisfiesClassConformalBigM` formalizes the exact four-constraint system written in `app_conformal_ref.tex:53–56` and proves (`exists_satisfiesClassConformalBigM_iff`) that outside the $\epsilon$-strip $(\hat{q}_{1-\alpha}, \hat{q}_{1-\alpha} + \epsilon)$ (under valid Big-$M$ bounds), feasibility is equivalent to $\mathcal{C}(x) \ne \emptyset \land \mathcal{C}(x) \subseteq \mathcal{K}^{\mathrm{des}}$.
- `SatisfiesClassConformalBigMWeak` drops the nonemptiness constraint $\sum_{k \in \mathcal{K}^{\mathrm{des}}} w_k \ge 1$ and proves (`exists_satisfiesClassConformalBigMWeak_iff`) exact equivalence with $\mathcal{C}(x) \subseteq \mathcal{K}^{\mathrm{des}}$ outside the $\epsilon$-strip $(\hat{q}_{1-\alpha}, \hat{q}_{1-\alpha} + \epsilon)$ (under valid Big-$M$ bounds).

---

### 3. Nonnegativity Constraint in ReLU Big-$M$ Encoding (`app_ml_to_milp.tex:15–20`)

#### Source statement
- `app_ml_to_milp.tex:15–20` writes the Big-$M$ encoding of a ReLU neuron $a = \max(0, z)$ with pre-activation bounds $L \le z \le U$ and binary variable $\delta \in \{0, 1\}$ as:
  $$a \ge z, \qquad a \le z - (1 - \delta) L, \qquad a \le \delta U.$$

#### Discrepancy and counterexample (`reluNeuronBigM_without_nonneg_ambiguous` in `ModelEncodings.lean`)
- When $z < 0$ and $\delta = 0$, the three inequalities above reduce to $z \le a \le 0$, which does not force $a = 0$ unless $a \ge 0$ is also imposed (for example, $z = -1$, $a = -1$, $L = -2$, $U = 2$, $\delta = 0$ satisfies $a \ge z$, $a \le z - (1 - \delta) L = 1$, and $a \le \delta U = 0$, yet $a = -1 \ne 0 = \max(0, -1)$).

#### Repaired formalization (`ModelEncodings.lean`)
- `SatisfiesReluNeuronBigM` includes $0 \le a$ alongside the three inequalities from `app_ml_to_milp.tex:15–20`, proving unconditional soundness (`SatisfiesReluNeuronBigM.eq_relu`) and exact equivalence with `a = NeuralNetwork.relu z` whenever $L \le z \le U$ (`exists_satisfiesReluNeuronBigM_iff_eq_relu`).

## Source & Attribution

- **Title**: *Conformal Mixed-Integer Constraint Learning with Feasibility Guarantees*
- **Author(s)**: Daniel Ovalle, Lorenz T. Biegler, Ignacio E. Grossmann, Carl D. Laird, Mateo Dulce Rubio
- **Copyright**: Copyright © 2025 Daniel Ovalle, Lorenz T. Biegler, Ignacio E. Grossmann, Carl D. Laird, Mateo Dulce Rubio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03531 (`arXiv:2506.03531v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Scope**: Formalizes all compiled mathematical definitions, lemmas, propositions, theorems, MIP reformulations, ML-to-MIP encodings, and case-study formulations in `arXiv:2506.03531v1` (`preliminaries.tex`, `methods.tex`, `app_proofs.tex`, `app_conformal_ref.tex`, `app_ml_to_milp.tex`, and `app_impl_details.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical benchmark datasets, neural-network training runs, solver wall-clock timings, and experimental plots (`experiments.tex`, `app_compl_results.tex`, `figures/`) are numerical experiments rather than mathematical theorems and are not re-executed.
- **Statement clarifications**: Three statement discrepancies in `arXiv:2506.03531v1` (Theorem 4.1 with noisy labels, the classification Big-$M$ MIP equivalence on empty conformal prediction sets, and the ReLU Big-$M$ formulation without explicit nonnegativity `a ≥ 0`) are documented with explicit counterexamples and proved repairs in `## Formalization Notes`.

## Module Layout (`namespace Papers.arxiv_2506_03531`)

- [`Papers/arxiv_2506_03531.lean`](Papers/arxiv_2506_03531/): Top-level re-export entrypoint for the full formalization.
- [`Basic.lean`](Papers/arxiv_2506_03531/Basic.lean):
  - Conditional-expectation representation of the true constraint mapping `h(x) = E[Y | X = x]` and its `=ᵐ[P]` bridge to `MeasureTheory.condExp` (`IsConditionalExpectationMap`, `isConditionalExpectationMap_of_ae_eq`, `IsConditionalExpectationMap.ae_eq_condExp`).
  - Mixed-Integer Constraint Learning `(MICL)` domain, feasible sets, optimal value, and ground-truth feasibility (`mixedIntDecisionDomain`, `miclFeasibleSet`, `miclDecisionFeasibleSet`, `miclOptValue`, `IsMICLOptimal`, `IsGroundTruthFeasible`, `micl_feasible_not_implies_groundTruthFeasible`).
  - Split conformal and Mondrian conformal prediction sets and finite-sample coverage guarantees (`splitQuantile`, `splitConformalSet`, `thm_cp_quantile`, `paperMondrianQuantile`, `paperMondrianSet`, `thm_mondrian`, `gtfGroupClassifier`, `gtfMondrianSet`, `lemma_gtf_coverage`).
  - Conformal MICL `(C-MICL)` formulation, conditional independence of feasibility and conformal coverage (`cmiclFeasibleSet`, `cmiclOptValue`, `IsCMICLOptimal`, `CondIndepFeasAndCoverage`, `CondIndepFeasAndCoverageStrict`, `CondIndepFactorization`, `condIndepStrict_iff_factorization`), and repaired ground-truth feasibility guarantees (`thm_feas_c_micl_outcome`, `thm_feas_c_micl_noiseless`, `thm_feas_c_micl_of_trueMapCoverage`).
- [`ConformalReformulations.lean`](Papers/arxiv_2506_03531/ConformalReformulations.lean):
  - Scalar and vector-valued regression conformal prediction sets and exact linear interval reformulations (`regressionScore`, `regressionConformalSet`, `regressionConformalSetReal`, `regressionConformalSetReal_subset_Icc_iff`, `regressionConformalSet_weightedQuantile_subset_Icc_iff`, `regressionConformalSet_splitCalib_subset_Icc_iff`, `regressionVecConformalSet`, `regressionVecConformalSetReal_subset_Icc_iff`).
  - Multi-class classification conformal prediction sets and Big-$M$ MIP reformulations (`classificationScoreOneHot`, `classificationScore`, `classificationConformalSet`, `classificationConformalSetReal`, `SatisfiesClassConformalBigMWeak`, `SatisfiesClassConformalBigM`, `exists_satisfiesClassConformalBigM_iff`, `not_satisfiesClassConformalBigM_of_empty`, `not_satisfiesClassConformalBigMWeak_of_strip`).
  - Mixed-integer linear representability (`Optimization.IsMilpRepresentable`) for affine regression C-MICL and classification Big-$M$ MIP feasible sets (`isMilpRepresentable_regressionVecConformal_affine`, `isMilpRepresentable_regressionConformal_affine`, `isMilpRepresentable_classConformalBigMWeak`, `isMilpRepresentable_classConformalBigM`, `isMilpRepresentable_classConformalBigM_proj`).
- [`ModelEncodings.lean`](Papers/arxiv_2506_03531/ModelEncodings.lean):
  - Single-neuron, affine-layer, and multi-layer ReLU neural network Big-$M$ MIP encodings (`SatisfiesReluNeuronBigM`, `reluNeuronBigM_without_nonneg_ambiguous`, `SatisfiesReluAffineLayerBigM`, `ReluChainBounds`, `ValidReluChainBoundsOn`, `ExistsReluChainBigMFeasible`, `existsReluChainBigMFeasible_iff_eq_realize`, `exists_validReluChainBoundsOn_Icc`, `isMilpRepresentable_reluNeuronGraph`).
  - Decision trees, gradient-boosted trees, random forests, and linear-model decision trees (`ThresholdTree`, `IsThresholdConsistent`, `SatisfiesTreeLeafMIP`, `satisfiesTreeLeafMIP_iff_eq_indicator`, `thresholdTree_leafSum_eq`, `thresholdEnsemble_weighted_sum_eq`, `evalLMDT`, `lmdt_leafSum_eq_evalLMDT`) and bridges to `BinaryDecisionTree.ObliqueDecisionTree` and `BinaryDecisionTree.TreeEnsemble` (`ofObliqueTree`, `ofObliqueTree_bridge`, `ofObliqueTree_ensembleScore_bridge`, `oblique_vs_threshold_boundary_witness`).
- [`CaseStudies.lean`](Papers/arxiv_2506_03531/CaseStudies.lean):
  - Membrane reactor regression optimization problem `(D.1a)–(D.1h)` (`reactorCost`, `ReactorRatioFeasible`, `ReactorLinearFeasible`, `reactorRatioFeasible_iff_linear_and_pos`, `isMilpRepresentable_reactorLinearFeasible`, `isMilpRepresentable_reactorConformal_affine`, `reactor_design_witness`).
  - 25-commodity food basket multi-class classification problem `(D.2a)–(D.2h)` (`basketCost`, `basketKDes`, `basketKUnd`, `BasketLinearFeasible`, `BasketLogitBigM`, `BasketFeasible`, `BasketLogitBigM.exists_desired_ge_undesired`, `isMilpRepresentable_basketLinearFeasible`, `food_basket_witness`).
- [`Witnesses.lean`](Papers/arxiv_2506_03531/Witnesses.lean):
  - Intended-domain joint non-vacuity witness (`joint_witness_thm_feas_c_micl`) and compiling counterexamples (`counterexample_thm_feas_c_micl_noisy`, `counterexample_classification_mip_empty_set`) supporting `## Formalization Notes`.
- Reusable library infrastructure added in `PaperLib/Statistics/Nonparametric/MondrianConformal.lean`:
  - `Statistics.finsetConformalQuantile`, `Statistics.mondrianGroupIndices`, `Statistics.mondrianConformalQuantile`, `Statistics.mondrianConformalSet`, `Statistics.split_conformal_predictionSet_coverage_ge_of_exchangeable`, and `Statistics.mondrian_conformal_coverage_real_ge`.
