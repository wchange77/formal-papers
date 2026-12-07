# Online Residual Learning from Offline Experts for Pedestrian Tracking (`arXiv:2409.04069v1`)

Lean 4 formalization of **Online Residual Learning from Offline Experts for Pedestrian Tracking** by Anastasios Vlachos, Anastasios Tsiamis, Aren Karapetyan, Efe C. Balta, and John Lygeros (`arXiv:2409.04069v1`).

## Overview

Online Residual Learning (ORL) is a two-level online prediction architecture that refines $N$ pre-trained offline trajectory predictors without retraining them:

1. **Lower level (`Algorithm 1` / `Algorithm 3`)**: For each offline expert $i \in \{1, \dots, N\}$, discounted projected recursive least squares (RLS) with forgetting factor $\gamma_i \in (0, 1]$ and regularizer $\varepsilon_i > 0$ predicts the residual error $e_{t,i} = r_t - \hat{r}^{\mathrm{off}}_{t,i}$ over the spectral-norm ball $\mathcal{S} = \{M \in \mathbb{R}^{n \times np} : \|M\| \le D\}$.
2. **Higher level (`Algorithm 2`)**: Multiplicative-weights (softmax / Hedge) aggregation combines the residual-corrected predictions $\hat{r}_{t,i} = \hat{e}_{t,i} + \hat{r}^{\mathrm{off}}_{t,i}$ using learning rate $\lambda > 0$.

Every theorem, lemma, algorithm equivalence, baseline sanity check, and `k`-step-ahead extension in `arXiv:2409.04069v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Structure

### `Papers/arxiv_2409_04069/`

- **`Papers/arxiv_2409_04069.lean`**: Root export module importing all four paper submodules.
- **`Papers/arxiv_2409_04069/Defs.lean`**:
  - Matrix and Euclidean vector norms (`Section 1`, Notation): `matMulVecEuc`, `spectralNorm`, `frobeniusNormSq`, `frobeniusNorm`, `weightedFrobeniusNormSq`, `weightedFrobeniusNorm`.
  - Autoregressive target dynamics, squared loss, cumulative loss, regret, and Assumption 1 (`Section 2`, Equations `(1)`–`(4)`): `stackPast`, `AutoregressiveDynamics`, `sqLoss`, `cumulativeLoss`, `policyRegret`, `BoundedResiduals`, `UniformlyBoundedResiduals`.
  - Residual errors, augmented predictions, regressor vectors, constraint set $\mathcal{S}$, discounted regularized least-squares cost, and Algorithm 1 (`Section 3.1`, Equations `(5)`–`(9)`, `Algorithm 1`): `residualError`, `augmentedPred`, `sqLoss_augmentedPred_eq`, `residualRegressor`, `predictorConstraintSet`, `discountedRLSCost`, `regDiscountedRLSCost`, `rlsGramMatrix`, `rlsUnconstrainedStep`, `IsWeightedFrobeniusProj`, `IsRLSIterateSeq`, `rlsResidualPred`, `orlExpertPred`.
  - Softmax meta-algorithm (`Section 3.2`, Equations `(10)`–`(11)`, `Algorithm 2`): `expertLossSeq`, `orlExpertWeights`, `orlAggregatePred`, `orlCumulativeLoss`.
  - Dynamic regret comparators, path length, ADE, and `k`-step-ahead RLS (`Section 4`, Equations `(12)`–`(13)`, `Section 5.3`, `Appendix B`): `comparatorPred`, `comparatorCumulativeLoss`, `pathLength`, `IsAdmissibleComparator`, `averageDisplacementError`, `kStepRLSCost`, `regKStepRLSCost`, `kStepGramMatrix`, `kStepRLSUnconstrainedStep`, `IsKStepRLSIterateSeq`, `kStepRLSResidualPred`, `kStepPathLength`.
- **`Papers/arxiv_2409_04069/RLSAnalysis.lean`**:
  - Spectral-to-Frobenius diameter bounds (`frobeniusNormSq_le_mul_spectralNorm_sq`, `frobeniusNorm_le_sqrt_mul_spectralNorm`, `frobeniusNorm_sub_le_of_mem_predictorConstraintSet`).
  - Existence of Algorithm 1 iterate sequences (`exists_rlsIterateSeq`).
  - Exact quadratic equivalence between `Equation (8)` and `Algorithm 1` (`rlsOneStep_surrogate_eq`, `isWeightedFrobeniusProj_iff_isMinOn_surrogate`, `unconstrained_rls_cost_eq`).
  - Sharp residual prediction and squared-loss bounds (`norm_sq_residualRegressor_le`, `norm_rlsResidualPred_le`, `sqLoss_orlExpertPred_le`).
  - Single-expert discounted projected RLS dynamic regret bound (`rls_dynamic_regret_bound`, `Appendix A`, `Equation (16)` / `eq:rls_dr`).
- **`Papers/arxiv_2409_04069/RegretGuarantees.lean`**:
  - Multi-expert Hedge regret for exponentially concave losses (`orl_multi_expert_regret`, `Appendix A`, `Lemma 1`).
  - Exponential concavity of squared Euclidean distance on sublevel balls (`sqLoss_isExpConcaveOn`, `orl_sqLoss_isExpConcaveOn`, `Appendix A`, `Lemma 2`) and multi-expert ORL regret (`orl_expert_meta_regret`).
  - Dynamic regret guarantees (`Theorem 1` / `thm:regret_guarantees`, finite-sample `orl_dynamic_regret_theorem_explicit` and tuned forgetting factor `tunedForgettingFactor` / `orl_dynamic_regret_theorem_tuned`).
  - Static benchmark sanity checks (`orl_static_regret_bound`, `zeroPredictorMatrix`, `comparatorPred_zeroPredictorMatrix`, `lastResidualMatrix`, `matMulVecEuc_lastResidualMatrix_eq`) and Average Displacement Error bound (`orl_ade_bound`).
  - Compiling counterexample (`erratum_omitted_memory_factor_counterexample`) documenting the omitted memory factor $p$ in `Equation (14)` (see `## Formalization Notes`).
- **`Papers/arxiv_2409_04069/KStepAhead.lean`**:
  - `k`-step-ahead RLS covariance recursion and positive definiteness (`kStepGramMatrix_init`, `kStepGramMatrix_step`, `kStepGramMatrix_posDef`, `Appendix B`, `Algorithm 3`).
  - Existence of `Algorithm 3` iterate sequences (`exists_kStepRLSIterateSeq`) and exact equivalence with minimizing `Equation (17)` (`kStepOneStep_surrogate_eq`, `regKStepRLSCost_eq_add_weightedFrobeniusNormSq`, `isWeightedFrobeniusProj_kStep_iff_isMinOn_regKStepRLSCost`).
  - Residue-class decomposition (`sum_Icc_eq_sum_residue_classes`, `kStepPathLength_eq_sum_residue_classes`) and `k`-step delayed-feedback dynamic regret bound (`kStepRLS_dynamic_regret_bound`).

### Supporting `PaperLib` Modules

- **`PaperLib/Optimization/FirstOrder/ExpConcaveHedge.lean`**: Universe-polymorphic $\alpha$-exponential concavity (`Optimization.IsExpConcaveOn`), parameter monotonicity (`Optimization.IsExpConcaveOn.mono_param`), $(2C)^{-1}$-exponential concavity of squared Hilbert-space distance on sublevel balls (`Optimization.isExpConcaveOn_norm_sq_sub`), and the Hedge regret bound (`Optimization.hedge_expConcave_regret`).
- **`PaperLib/Analysis/Matrix/WeightedFrobenius.lean`**: Right-weighted Frobenius inner product and seminorm (`Matrix.colWeightedFrobeniusInner`, `Matrix.colWeightedFrobeniusNorm`), Cauchy–Schwarz and triangle inequalities, existence and Pythagorean contractive inequality for weighted Frobenius projections onto closed convex sets (`Matrix.exists_isMinOn_colWeightedFrobeniusNormSq`, `Matrix.colWeightedFrobeniusNormSq_sub_le_of_isMinOn`), and the discounted Gram-matrix elliptic potential bound (`Matrix.elliptic_potential_discountedGramSeq_le`).

## Scope & Verification

- **Axioms**: Every theorem in `Papers.arxiv_2409_04069` and the supporting `PaperLib` modules is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope note**: `Section 5` of `arXiv:2409.04069v1` reports empirical pedestrian trajectory simulations on the Stanford Drone Dataset (`Hyang0` and `Hyang3` scenes); those experimental plots and tables contain no mathematical theorem statements, while the Average Displacement Error metric (`Section 5.3`) is formalized in `averageDisplacementError` and `orl_ade_bound`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Anastasios Vlachos, Anastasios Tsiamis, Aren Karapetyan, Efe C. Balta, and John Lygeros, *Online Residual Learning from Offline Experts for Pedestrian Tracking* (`arXiv:2409.04069v1`).

### 1. Omitted Memory Factor $p$ in the Squared-Loss Bound and Learning-Rate Threshold (`Section 4`, Equation `(14)`, and `Appendix A`)

- **Location in `arXiv:2409.04069v1`**:
  - `Section 4` (`sections/analysis.tex`, line 28, Equation `(14)`):
    $$\lambda \le \frac{1}{4(D_r^2 + D^2 D_r^2)}.$$
  - `Appendix A` (`sections/appendix.tex`, lines 25–26): claims that under Assumption 1 ($\|e_{t,i}\| \le D_r$) and $M \in \mathcal{S} = \{M \in \mathbb{R}^{n \times np} : \|M\| \le D\}$, the residual predictions satisfy $\|\hat{e}_{t,i}\| \le D D_r$ and $\|e_{t,i} - \hat{e}_{t,i}\|^2 \le 2 D_r^2 + 2 D^2 D_r^2$, yielding exp-concavity parameter $\alpha = (4 D_r^2 + 4 D^2 D_r^2)^{-1}$.
- **Note**:
  By Equation `(7)`, the regressor vector $z_{t-1,i} = [e_{t-p,i}^\top, \dots, e_{t-1,i}^\top]^\top \in \mathbb{R}^{np}$ stacks $p$ past residual vectors, each bounded in Euclidean norm by $D_r$. Consequently,
  $$\|z_{t-1,i}\|^2 = \sum_{j=0}^{p-1} \|e_{t-p+j,i}\|^2 \le p D_r^2, \qquad \|z_{t-1,i}\| \le \sqrt{p}\, D_r.$$
  For $M \in \mathcal{S}$ ($\|M\| \le D$), the sharp worst-case bounds are
  $$\|\hat{e}_{t,i}\| = \|M z_{t-1,i}\| \le \sqrt{p}\, D D_r, \qquad \|e_{t,i} - \hat{e}_{t,i}\|^2 \le 2(D_r^2 + p D^2 D_r^2),$$
  and applying Lemma 2 (`lem:exp_concavity`) with $C = 2(D_r^2 + p D^2 D_r^2)$ gives the sharp learning-rate threshold
  $$\lambda \le \frac{1}{4(D_r^2 + p D^2 D_r^2)}.$$
  The two formulas agree when $p = 1$, whereas for any memory length $p \ge 2$ the factor $p$ multiplying $D^2 D_r^2$ is required.
- **Formal Counterexample and Adjusted formulation**:
  - **Counterexample**: `Papers.arxiv_2409_04069.erratum_omitted_memory_factor_counterexample` in `Papers/arxiv_2409_04069/RegretGuarantees.lean` constructs an explicit instance with $n = 1$, $p = 16$, $D = 1$, $D_r = 1$, $r_t = 1$, $\hat{r}^{\mathrm{off}}_{t,i} = 0$ (satisfying $\|r_t - \hat{r}^{\mathrm{off}}_{t,i}\| = 1 \le D_r$ for all $t \in \mathbb{Z}$), and $M = [\tfrac{1}{4}, \dots, \tfrac{1}{4}] \in \mathbb{R}^{1 \times 16}$ (satisfying $\|M\| = 1 \le D$), for which $\|\hat{e}_{1,i}\| = 4 > 1 = D D_r$, $\ell_1(\hat{r}_{1,i}) = 9 > 4 = 2 D_r^2 + 2 D^2 D_r^2$, and $\lambda = (4(D_r^2 + D^2 D_r^2))^{-1} = \tfrac{1}{8}$ violates exponential concavity of $x \mapsto \|r_1 - x\|^2$ on $\{x \in \mathbb{R}^1 : \|x\| \le 4\}$.
  - **Formalization**: `norm_sq_residualRegressor_le`, `norm_rlsResidualPred_le`, and `sqLoss_orlExpertPred_le` (`Papers/arxiv_2409_04069/RLSAnalysis.lean`), together with `orl_sqLoss_isExpConcaveOn`, `orl_expert_meta_regret`, and `orl_dynamic_regret_theorem_tuned` (`Papers/arxiv_2409_04069/RegretGuarantees.lean`), establish the sharp bounds with the factor $p$ included.

## Source & Attribution

- **Title**: *Online Residual Learning from Offline Experts for Pedestrian Tracking*
- **Authors / Creators**: Anastasios Vlachos, Anastasios Tsiamis, Aren Karapetyan, Efe C. Balta, John Lygeros
- **Copyright Notice**: Copyright © 2024 Anastasios Vlachos, Anastasios Tsiamis, Aren Karapetyan, Efe C. Balta, John Lygeros
- **Source**: `arXiv:2409.04069v1` (`https://arxiv.org/abs/2409.04069`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), `https://creativecommons.org/licenses/by/4.0/` (legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Warranty Disclaimer**: This adaptation and the original work are provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties and Limitation of Liability).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adaptation of the mathematical definitions, algorithms, theorems, and proofs from `arXiv:2409.04069v1`.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors is implied.
