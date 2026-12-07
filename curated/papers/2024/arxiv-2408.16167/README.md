# Functionally-Identical Pruning of Boosted Tree Ensembles (`arXiv:2408.16167v1`)

Lean 4 formalization of the mathematical definitions, optimization models, separation oracle, finite termination theorem, computational complexity proof, and illustrative pruning example from **Youssouf Emine, Alexandre Forel, Idriss Malek, and Thibaut Vidal**, *Free Lunch in the Forest: Functionally-Identical Pruning of Boosted Tree Ensembles* (`arXiv:2408.16167v1`).

## Formalization Notes

All references below are to the compiled LaTeX source of **Youssouf Emine, Alexandre Forel, Idriss Malek, and Thibaut Vidal**, *Free Lunch in the Forest: Functionally-Identical Pruning of Boosted Tree Ensembles*, `arXiv:2408.16167v1`.

### 1. Non-Strict Separation Objective and Tie-Breaking (`sections/4-oracle.tex:18`)

- **Compiled statement**: In Section 3.2 (`sections/4-oracle.tex`, line 18, following Problem (7)), the text states:
  > *"If the objective function is non-positive across all points in the feature space, both models are certified to be equivalent on the entire feature space."*
- **Note**: Under a deterministic tie-breaking rule for the set-valued $\arg\max$ in Equation (1) (`sections/2-problem.tex:13`), a non-positive ($\le 0$) separation objective $\sum_{m=1}^M w_m (h_m^{(c)}(x) - h_m^{(y)}(x)) \le 0$ for all $c \ne y = H(x; \alpha)$ permits exact ties ($= 0$) between $y$ and an earlier tie-breaking class $c < y$. When an exact tie occurs with $c < y$, the pruned ensemble predicts $c \ne y$, so the two ensembles are not functionally identical.
- **Compiling counterexample & adjusted formulation**:
  - **Counterexample**: `Papers.arxiv_2408_16167.nonpos_separation_tie_counterexample` (`Papers/arxiv_2408_16167/Examples.lean`) constructs a single decision tree over $\mathbb{R}$ predicting class `1` with original weight $\alpha = (1)$ and pruned weights $w = (0)$, where `pairSeparationObjective h w c (ensemblePredict h α x) x ≤ 0` holds for every $x \in \mathbb{R}$ and every $c \ne H(x; \alpha)$, yet $H(x; w) = 0 \ne 1 = H(x; \alpha)$.
  - **Formalization**: Requiring strictly negative separation objective $\sum_{m=1}^M w_m (h_m^{(c)}(x) - h_m^{(y)}(x)) < 0$ for all $x \in \mathcal{X}$ and all $c \ne H(x; \alpha)$ (`Papers.arxiv_2408_16167.isFunctionallyIdentical_of_nonpos_separation` in `Papers/arxiv_2408_16167/SeparationOracle.lean`) eliminates ties and certifies $H(x; w) = H(x; \alpha)$ for all $x \in \mathcal{X}$. Note that in the MILP separation formulation (Problem (9), `sections/4-oracle.tex:27–37`), optimizing over the closed MILP feasible region searches for positive objective values ($> 0$), so infeasibility of a positive-objective solution corresponds to non-positivity ($\le 0$) on the MILP domain rather than strict negativity ($< 0$), since exact ties ($= 0$) remain feasible.

### 2. Formalization Notes (Minor Presentation Details)

1. **Multi-class separation witness (`sections/4-oracle.tex:13`)**: For $C > 2$ classes, a strictly positive pairwise separation objective $\sum_{m=1}^M w_m (h_m^{(c)}(x) - h_m^{(y)}(x)) > 0$ at $y = H(x; \alpha)$ guarantees $H(x; w) \ne H(x; \alpha)$ (`Papers.arxiv_2408_16167.ensemblePredict_ne_of_pairSeparation_pos`), though for $C \ge 3$ the pruned ensemble may predict a third class $c' \ne c, y$ with an even larger score than $c$; when $C = 2$, $H(x; w) = c$ holds necessarily.
2. **Prose description of categorical right-branch constraint (`sections/a-method.tex:38`)**: In Appendix A.2, Equation (16b) states $\mathrm{f}_{m, \mathbf{right}(v)} \le \nu_{j, z}$, which enforces that when $x_j \ne z$ ($\nu_{j, z} = 0$), the path does *not* go to the right child (the explanatory sentence at line 38 omits "not"). Both Equation (16b) and its soundness/realizability proofs are formalized faithfully in `Papers.arxiv_2408_16167.SatisfiesCategoricalConsistency` (`Papers/arxiv_2408_16167/SeparationOracle.lean`).

## Source & Attribution

- **Title**: *Free Lunch in the Forest: Functionally-Identical Pruning of Boosted Tree Ensembles*
- **Author(s)**: Youssouf Emine, Alexandre Forel, Idriss Malek, Thibaut Vidal
- **Copyright**: Copyright © 2024 Youssouf Emine, Alexandre Forel, Idriss Malek, Thibaut Vidal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16167 (`arXiv:2408.16167v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theoretical definition, optimization formulation, algorithm, lemma, proposition, and theorem in `arXiv:2408.16167v1` (Sections 1–4 and Appendix A) is formalized and proved inside `namespace Papers.arxiv_2408_16167` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 5 and Appendix B report empirical computational benchmarks (`AdaBoost`, `Gradient Boosting`, `LightGBM`, `XGBoost`, and `Random Forest` tables/plots using Python and Gurobi), which contain no mathematical theorems and lie outside theorem-proving scope.
- One compiled statement boundary in `sections/4-oracle.tex:18` (strict vs. non-strict separation inequality under deterministic tie-breaking) is documented with a compiling counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

| Module | Source Correspondence | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2408_16167.lean`](Papers/arxiv_2408_16167/) | Root export umbrella | Exports all formalization modules for `arXiv:2408.16167v1` |
| [`Defs.lean`](Papers/arxiv_2408_16167/Defs.lean) | Section 2 (Equation (1), Definition 1, Problem (2)) | Multi-class ensemble voting `ensemblePredict` with deterministic tie-breaking; global & subset functional identity `IsFunctionallyIdentical`, `IsFunctionallyIdenticalOn`; lossless preservation of arbitrary aggregated metrics (`aggregatedLoss_eq_of_isFunctionallyIdenticalOn`); minimum-size $\ell_0$ pruning `IsFIPEOptimal` and existence (`exists_isFIPEOptimal`); piecewise-constant decision-tree interface on `BinaryDecisionTree.ObliqueDecisionTree` (`treeEnsemblePredict_eq_of_all_routedLeaf_eq`) |
| [`FinitePruner.lean`](Papers/arxiv_2408_16167/FinitePruner.lean) | Section 3.1 (Equations (3)–(4), Problems (5)–(6)) | Strict and linearized margin formulations (`SatisfiesStrictFiniteMargins`, `SatisfiesLinearFiniteMargins`) and positive-rescaling equivalence (`exists_linearMargins_of_strictMargins`); exact $\ell_0$ MILP pruner (`IsMILPFinitePrunerOptimal`, `milpOptimal_achieves_minLinearSupport`); $\ell_1$-norm LP relaxation (`IsLPFinitePrunerOptimal`, `isFunctionallyIdenticalOn_of_lpOptimal`); `IsFaithfulPruner` and `canonicalMinimalPruner` |
| [`SeparationOracle.lean`](Papers/arxiv_2408_16167/SeparationOracle.lean) | Section 3.2 (Problem (7), Equations (8)–(13b)) & Appendix A.2 (Equations (14a)–(16b)) | Pairwise separation oracle (`IsSeparationOracle`, `pairSeparationObjective`, `isFunctionallyIdentical_of_nonpos_separation`); continuous tree path-flow constraints (`SatisfiesTreeFlowConstraints`) with $\{0, 1\}$-forcing and unique-active-leaf characterization (`treeFlow_eq_zero_or_one`, `treeFlow_unique_active_leaf`); linearized leaf-flow objective equivalence (`leafFlowScoreDiff_eq_pairSeparationObjective`); soundness and witness realizability for continuous, binary, and categorical feature consistency constraints |
| [`FIPETermination.lean`](Papers/arxiv_2408_16167/FIPETermination.lean) | Section 3 (Algorithm 1, Theorem 1) & Appendix A.1 (`proofs/fipe-terminates.tex`) | Iterative FIPE state evolution (`fipePoints`, `fipeWeights`); joint leaf-cell partition (`jointLeafSignature`, `allJointLeafCells`) with exact cell count $\prod_{m=1}^M 2^{d_m}$ (`card_allJointLeafCells`); finite termination within $\prod_{m=1}^M 2^{d_m}$ oracle calls (`fipe_terminates`), global faithfulness (`fipe_output_isFunctionallyIdentical`), and $\ell_0$ optimality (`fipe_with_minimalPruner_isFIPEOptimal`) |
| [`Complexity.lean`](Papers/arxiv_2408_16167/Complexity.lean) | Section 2 (Proposition 1) & Appendix A.1 (`proofs/fipe-np-hard.tex`) | Discrete additive tree ensemble representation (`ClauseTreeSpec`, `DiscreteTreeEnsembleSpec`); explicit construction `threeSATToTreeEnsemble` reducing `Computability.threeSATLanguage` to `nonConstantEnsembleLanguage` (`threeSATToTreeEnsemble_prunable_to_one_iff`); deterministic polynomial-time computability (`computableInPolyTime_threeSATToEnsemble`) and unconditional $\mathrm{NP}$-hardness (`nonConstantEnsembleLanguage_isNPHard`) |
| [`Examples.lean`](Papers/arxiv_2408_16167/Examples.lean) | Section 1 (Figure 1, `images/prune-example1.PNG`), Sections 2–4, Appendix A.2 | Exact formalization of the three-tree Figure 1 example (`fig1Ensemble`, `fig1OrigWeights`, `fig1PrunedWeights`) proving global functional identity (`fig1PrunedWeights_isFunctionallyIdentical`), $\ell_0$ optimality (`fig1PrunedWeights_isFIPEOptimal`), and strict compression $3 \to 1$ (`fig1_witnesses_strict_compression`); non-degenerate 3-class joint non-vacuity witness (`threeClass_joint_nonvacuity_witness`); tie-breaking counterexample (`nonpos_separation_tie_counterexample`) |
