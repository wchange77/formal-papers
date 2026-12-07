# Formalization of *Efficient Continual Finite-Sum Minimization* (`arXiv:2406.04731v1`)

## Formalization Notes

All items below refer to compiled LaTeX files in the source archive (`arXiv:2406.04731v1`). Every discrepancy has a compiling counterexample on genuine `IsContinualComponent`-regular objectives in `EuclideanSpace ℝ (Fin 1)` or `EuclideanSpace ℝ (Fin 2)` and a proved repair under standard Lean axioms.

---

### 1. Initial `prev ← 0` Assignment in Algorithm 1

- **Source location**: `sections_updated/Algorithm.tex` (`\label{alg:1}`, lines 8–10, 18, 33) vs. `appendix_updated/OmittedProofs.tex` (line 12); related parenthesization typo in `appendix_updated/BiasVariance.tex` (lines 12, 14).
- **Note**: Line 8 of Algorithm 1 initializes `prev ← 0` before Stage `1`, and Line 10 sets `xHat_1 ← GradientDescent(xHat_0)` and `tildeGrad_1 ← ∇f_1(xHat_1)` without updating `prev ← 1` (whereas `OmittedProofs.tex` line 12 begins the snapshot index sequence at `z_0 = 1`). When `1 < α`, the stage-`2` check `2 - 0 ≥ 2 α` evaluates to `false`, leaving `prev = 0` (`csvrgFumPrevRaw α 0 2 = 0`). At Stage `2`, the control-variate invariant `tildeGrad_1 = ∇f_1(xHat_{prev})` fails (`tildeGrad_1 = ∇f_1(xHat_1) ≠ ∇f_1(xHat_0)`), making the Stage-`2` `FUM` gradient estimator biased. (In the small-`ε` regime `α ≤ 1`, Stage `2` always triggers pre-`FUM` recomputation `2 - 0 ≥ 2 α`, so `1 ≤ csvrgFumPrevRaw α 0 i ≤ i - 1` still holds for all `2 ≤ i`, proved in `Schedule.csvrgFumPrevRaw_zero_bounds`.) In addition, `BiasVariance.tex` lines 12 and 14 omit parentheses in `\sum_{j=1}^{i-1} \nabla f_j(\hat{x}_{i-1})/i-1` instead of `.../(i-1)`.
- **Counterexample**: `erratum_alg1_initPrev_zero_unbiased_counterexample` (`Papers/arxiv_2406_04731/Errata.lean`), on `D = unitHypercube 1 = [-1, 1]`, `n = 2`, `f_0(x) = f_1(x) = ‖x‖^2` (`IsContinualComponent D 2 2 2`), `x₀ = !₂[1]`, and `ε = 10^6` (`1 < α`).
- **Formalization**: Initialize `prev ← 1` upon completing Stage `1` (`csvrgPrevBefore`, `csvrgFumPrev` in `Schedule.lean`), guaranteeing `1 ≤ csvrgFumPrev α i ≤ i - 1`, the control-variate invariant `csvrgTildeGradBefore_eq_prefixGrad`, and exact unbiasedness `integral_csvrgRoundEst_eq_prefixGrad` for every `α > 0` and `2 ≤ i ≤ n`.

---

### 2. `FUM` Normalizer `Z`, Summation Index Typo, and Dropped Factor `4`

- **Source location**: `sections_updated/Algorithm.tex` (`\label{alg:frequent}`, lines 50 and 65) and `appendix_updated/ConvergenceBound.tex` (`\label{lemm:convergebound}`, lines 7–10, 58–64, and 78).
- **Note**:
  1. Line 50 of `Algorithm.tex` and line 10 of `ConvergenceBound.tex` define the output normalizer as `Z = T_i (T_i - 1) / 2 + (T_i + 1)(β - 1)` (`fumWeightSumRaw`), whereas the weighted iterate average in line 65 of `Algorithm.tex` (which also contains a variable typo `x_i^{t+1}` inside a sum indexed by `s`) and line 78 of `ConvergenceBound.tex` sums `T_i` weights `∑_{s=0}^{T_i - 1} (s + β - 1) = T_i (T_i - 1) / 2 + T_i (β - 1)` (`fumWeightSum`). Because `fumWeightSumRaw = fumWeightSum + (β - 1)` (`fumWeightSumRaw_eq_add`), dividing by `fumWeightSumRaw` shrinks the weights below `1`, yielding infeasible iterates `xHat_i ∉ D` on domains not containing `0` and violating `\label{eq:convergencebound}` on `unitHypercube 1`.
  2. In the proof of `\label{lemm:convergebound}` (`ConvergenceBound.tex`, lines 58–64), multiplying `κ^2 G^2 α^2 + (18 L^2 / μ) ε` by `(4 / (μ (t + β))) * (t + β - 1)` drops the factor `4` on the `α^2` term when simplifying `κ^2 G^2 α^2 * (4 / μ)` to `κ^2 G^2 α^2 / μ`.
- **Counterexample**: `erratum_fum_raw_normalizer_counterexample` (`Papers/arxiv_2406_04731/Errata.lean`), demonstrating both domain infeasibility on `D₁ = {x | x 0 ∈ [1, 2]}` for every `1 ≤ T₂` and strict violation of `\label{eq:convergencebound}` on `unitHypercube 1` at `T₂ = 1`, `α = 1 / 1000`, `ε = 1 / 100000`.
- **Formalization**: Normalize the `FUM` weighted average by `fumWeightSum L μ T_i = T_i (T_i - 1) / 2 + T_i (β - 1)` (`sum_fumWeight_eq` in `ProximalStep.lean`). For general variance bounds, `fum_converge_bound` retains the exact factor `4`; for `CSVRG`, tightening the variance inequality in `Variance.tex` by `1 / 4` (via `𝔼‖Y - 𝔼Y‖^2 ≤ 𝔼‖Y‖^2` and exact `(1 - 1 / i)^2` factors in `CsvrgEstimator.fumEstimator_variance_le`) yields `CsvrgConvergence.csvrg_stage_converge_bound` matching `\label{eq:convergencebound}`.

---

### 3. Early-Stage Snapshot Lag When `α i < 1`

- **Source location**: `sections_updated/Algorithm.tex` (`\label{t:accuracy}` lines 87–92, `\label{l:bounded_variance}` lines 100–104), `sections_updated/MainSketch.tex` (lines 36–40), `appendix_updated/Variance.tex` (line 28), and `appendix_updated/OmittedProofs.tex` (lines 68, 74–78).
- **Note**:
  1. `Variance.tex` (line 28) bounds `i - prev ≤ α i` at `FUM`. Because `prev` is an integer in `{1, …, i - 1}`, any stage with `α i < 1` satisfies `1 ≤ i - prev`, so `i - prev ≤ α i` fails. At `i = 3` with `α * 3 < 1`, both the unadjusted variance bound `\label{l:bounded_variance}` and expected `ε`-optimality under the written step count `csvrgStepsPaper` fail.
  2. In `appendix_updated/OmittedProofs.tex`, lines 68 and 74–76 introduce a spurious `1 / i^2` factor and `T_i` into the `α^2` inequality, and line 78 prints `α = μ ε^(1/3) / (9 G^(2/3) L^(2/3))` (whereas `Algorithm.tex` line 89 uses `20` in the denominator, which satisfies `(29 / 50) ε` with `κ = 6 L / μ` and `9` in `T_i`).
- **Counterexamples**: `erratum_bounded_variance_early_stage_counterexample` and `erratum_accuracy_paper_steps_early_stage_counterexample` (`Papers/arxiv_2406_04731/Errata.lean`), constructed on `unitHypercube 1` with `n = 3`, `erratum3Comp` (`IsContinualComponent (unitHypercube 1) 4 8 8`), `x₀ = 0`, `ε = 10^(-30)`, `α = csvrgAlpha 4 8 8 ε`, and `T = csvrgStepsPaper 4 8 8 ε`.
- **Formalization**: Bound the snapshot lag ratio by `max (α^2) (1 / (2 i - 1)^2)` (`Schedule.sub_csvrgFumPrev_le_max`, `CsvrgEstimator.integral_csvrgRoundEst_bounded_variance_repaired`) and add `576 L^2 G^2 / (μ^3 (2 i - 1)^2 ε)` to `T_i` (`csvrgSteps` in `CsvrgConvergence.lean`). Because `∑_{i ≥ 2} 1 / (2 i - 1)^2 ≤ 1 / 2` (`sum_inv_two_mul_sub_one_sq_le_half`), this term adds only `O(L^2 G^2 / (μ^3 ε))` cumulative FOs while restoring unconditional expected `ε`-optimality (`csvrg_isExpectedEpsOptimalContinualSeq`, `exists_csvrg_firstOrderMethod`). Whenever `1 ≤ 2 α` (`α i ≥ 1` for all `2 ≤ i`), the original `csvrgStepsPaper` holds without modification (`csvrg_isExpectedEpsOptimalContinualSeq_paper_of_one_le_two_mul`, `exists_csvrg_firstOrderMethod_paper_of_one_le_two_mul`).

---

### 4. Lower-Bound Stage Query Threshold

- **Source location**: `appendix_updated/lowerBound2.tex` (lines 29 and 63–68).
- **Note**: Line 29 selects a stage `i > 1` satisfying `∑_{t ∈ T_i} |Q_i^t| ≤ i / 2`, and Corollary `\ref{c:stratis}` asserts that a uniformly random `k ∈ {1, …, i - 1}` is never queried during stage `i` with probability strictly exceeding `1 / 2` (or `≥ 1 / 2` at line 67). Because `{1, …, i - 1}` has `i - 1` elements rather than `i`, when `i` is even (for instance `n = 2`, `i = 2`, and query budget `1 ≤ 2 / 2`), a natural method can query every element of `{1, …, i - 1}`, making the unqueried probability `0 < 1 / 2`.
- **Counterexample**: `exists_natural_stageFoComplexity_le_half_prob_unqueried_eq_zero` (`Papers/arxiv_2406_04731/LowerBound.lean`), exhibiting a zero-initialized natural first-order method on `unitHypercube 2` with `n = 2` and `stageFoComplexity 2 = 1 ≤ 2 / 2` whose unqueried probability on `{1, …, 2 - 1}` is `0`.
- **Formalization**: Require `(A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2`, which guarantees strict unqueried probability `> 1 / 2` (`card_unqueried_gt_half`, `prob_unqueried_gt_half`, `prob_prod_unqueried_gt_half`) and exists whenever `A.foComplexity < n * (n - 1) / 4` (hence for all `o(n^2)` methods in `exists_hard_instance_of_foComplexity_lt` and `eventually_exists_hard_instance_of_isLittleO`).

---

### 5. Sparse `SGD` Appendix Discrepancies (`Appendix I`, `appendix_updated/LowAccuracyRegime.tex`)

#### 5a. Component Sampling Range `{1, …, i - 1}`

- **Source location**: `appendix_updated/LowAccuracyRegime.tex` (`\label{alg:SGD}`, line 12).
- **Note**: Algorithm 3 samples `j_t ~ Unif({1, …, i - 1})`. At Stage `i = 1`, `{1, …, 0}` is empty (`Finset.Icc 1 (1 - 1) = ∅`); for `i ≥ 2`, omitting `f_i` biases the estimator away from `∇g_i` and prevents Stage-`2` convergence when `f_2` differs from `f_1`.
- **Counterexample**: `erratum_sgd_sampling_prefix_sub_one_counterexample` (`Papers/arxiv_2406_04731/SgdErrata.lean`), proving both `Finset.Icc 1 (1 - 1) = ∅` and a Stage-`2` constant suboptimality lower bound `1 / 4 > ε` on `unitHypercube 1` whenever all samples satisfy `j_t < 2 - 1`.
- **Formalization**: Sample `j_t` uniformly from `{1, …, i}` (`sgdMeasure T i` on `Fin T → Fin i` in `SparseSgd.lean`).

#### 5b. Uniform Iterate Averaging vs. Linearly Weighted `SGD`

- **Source location**: `appendix_updated/LowAccuracyRegime.tex` (`\label{alg:SGD}` line 18, `\label{t:SGD}` lines 48–50).
- **Note**: Algorithm 3 outputs the uniform iterate average `\hat{x}_i ← ∑_{t=1}^{T_i} x_i^t / T_i` with step size `γ / t = 1 / (μ t)` while Theorem `\ref{t:SGD}` (citing Hazan 2016) claims expected suboptimality `≤ ε` in `T_i = O(G^2 / (ε μ))` steps. With step size `1 / (μ t)`, uniform iterate averaging incurs a logarithmic factor `Ω(log T / T)` rather than `O(1 / T)` (whereas linear/suffix iterate weighting achieves `O(G^2 / (μ T))` without `log T`).
- **Counterexample**: `erratum_unifSgd_log_lower_bound_counterexample` (`Papers/arxiv_2406_04731/SgdErrata.lean`), constructed on `unitHypercube 1` with `n = 2`, `IsContinualComponent (unitHypercube 1) 2 2 10`, starting from the exact Stage-`1` minimizer `x₀ = !₂[-1]`, proving expected Stage-`2` suboptimality `≥ log T / T` for every `2 ≤ T` and giving a counterexample to `T = ⌈C G^2 / (ε μ)⌉₊` for every `C > 0`.
- **Formalization**: Formalize both the sharp uniform-averaging bound `G^2 (1 + log T) / (2 μ T)` (`unifSgdOutput_expected_suboptimality_le`) and the log-free linearly weighted SGD estimator `weightedSgdOutput` with step size `2 / (μ (t + 2))` and bound `2 G^2 / (μ (T + 1))` (`weightedSgdOutput_expected_suboptimality_le` in `SparseSgd.lean`), used in `sparseSgdOutput`.

#### 5c. Missing `ε` Factor in `SGD-sparse` Sparsity Parameter `α`

- **Source location**: `appendix_updated/LowAccuracyRegime.tex` (unlabelled theorem at line 53 vs. proof at lines 71 and 76).
- **Note**: Line 53 states `α = 1 / (2 |D| G)`, omitting `ε`, whereas lines 71 and 76 of the proof use `α = ε / (2 |D| G)` so that `|D| G α = ε / 2` and the trigger count scales as `O(|D| G log n / ε)`. Using `1 / (2 |D| G)` on small-diameter domains sets `α ≥ 1`, suppressing Stage-`2` updates.
- **Counterexample**: `erratum_sparseSgd_alpha_missing_eps_counterexample` (`Papers/arxiv_2406_04731/SgdErrata.lean`), on `D = {x | x 0 ∈ [-1 / 8, 1 / 8]}` (`Metric.diam D = 1 / 4`, `IsContinualComponent D 2 2 1`), where `αRaw = 1 / (2 |D| G) = 2` freezes `sparseSgdOutput` at `0` at Stage `2` with expected suboptimality `1 / 256 > ε` for every step schedule `T` and every `ε ∈ (0, 1 / 256)`.
- **Formalization**: Set `sparseSgdAlpha D G ε = ε / (2 * Metric.diam D * G)` (`SparseSgd.lean`), establishing `sparseSgd_isExpectedEpsOptimalContinualSeq` and `sparseSgd_fo_complexity_le`.

## Source & Attribution

- **Title**: *Efficient Continual Finite-Sum Minimization*
- **Author(s)**: Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, Volkan Cevher
- **Copyright**: Copyright © 2024 Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, Volkan Cevher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04731 (`arXiv:2406.04731v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, algorithms, convergence theorems, and lower bounds in *Efficient Continual Finite-Sum Minimization* (`arXiv:2406.04731v1`, compiled from `iclr2024_conference.tex`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven assumptions, inside `namespace Papers.arxiv_2406_04731`.

### Formalized Scope and Repaired Source Discrepancies

All compiled mathematical results across the main body (`sections_updated/Introduction.tex`, `prelims.tex`, `Algorithm.tex`, `MainSketch.tex`) and theoretical appendices (`appendix_updated/Consecutive.tex`, `BiasVariance.tex`, `Variance.tex`, `ConvergenceBound.tex`, `OmittedProofs.tex`, `ConstantApproxSeq.tex`, `lowerBound2.tex`, `LowAccuracyRegime.tex`) are formalized, including:

1. **Problem formulation & prefix minimizer stability** (`Defs.lean`): `μ`-strong convexity, `L`-smoothness, and `G`-Lipschitz continuity (`IsContinualComponent`) in a complete real inner product space `H`; empirical prefix objectives `prefixObj` (`TauCeti.finiteSumObj` at stage `n`); unique constrained minimizers `prefixMinimizer`; consecutive-stage drift bounds; Stage-`1` projected gradient descent (`stageOneGdSteps`); and the continual ridge-regression objective setup on `unitHypercube d = [-1, 1]^d` (`sections_updated/Experiments.tex`, line 11).
2. **`CSVRG` and `FUM` convergence & complexity** (`Schedule.lean`, `ProximalStep.lean`, `CsvrgEstimator.lean`, `CsvrgConvergence.lean`, `FirstOrderRealization.lean`, `ContinualMinimization.lean`): full proof from first principles of the indicator proximal-projection equivalence, Allen-Zhu's one-step projected mirror-descent inequality (`projected_mirror_step_integral_le`), `CSVRG` control-variate unbiasedness, variance bounds, stagewise `FUM` convergence, multi-stage expected `ε`-optimality, and `O((L^(2/3) G^(2/3) / μ) n log n / ε^(1/3) + (L^2 G / μ^(5/2)) log n / √ε)` first-order oracle complexity.
3. **Lower bounds for natural first-order methods** (`LowerBound.lean`, `FirstOrderRealization.lean`, `ContinualMinimization.lean`): formal `FirstOrderMethod`, validity `IsFirstOrderMethodOn`, and linear-span naturality `IsNaturalFirstOrderMethod`, together with the 2D strongly convex quadratic construction (`hardFamily`) proving that no natural first-order method achieves `O(n^(2 - α) log(1 / ε))` (`α > 0`) or `O(n / ε^α)` (`α < 1 / 4`) oracle complexity.
4. **Baseline `SGD` and `SGD-sparse`** (`SparseSgd.lean`, `FirstOrderRealization.lean`): full first-principles proofs of single-stage projected SGD (`weightedSgdOutput` achieving `2 G^2 / (μ (T + 1))` and `unifSgdOutput` achieving `G^2 (1 + log T) / (2 μ T)`) and the multi-stage randomized natural method `sparseSgdFirstOrderMethod` achieving `O(G^3 |D| log n / (μ ε^2))` FO complexity.

### Fidelity Notes & Exclusions

- **Repaired source discrepancies (`## Formalization Notes`)**: Five discrepancies in `arXiv:2406.04731v1`—covering `prev ← 0` initialization for `1 < α`, the `FUM` normalizer `Z` (and a dropped factor `4`), the early-stage `α i < 1` snapshot lag in `CSVRG` step counts, the lower-bound stage query threshold `≤ i / 2` vs `< (i - 1) / 2`, and three issues in Appendix I (`SGD` sampling range, uniform vs linearly weighted iterate averaging, and missing `ε` in `α`)—are amended in the main theorems and accompanied by compiling genuine-carrier counterexamples in `Errata.lean`, `SgdErrata.lean`, and `LowerBound.lean`. Conditional versions matching the original parameters in valid regimes (`csvrg_isExpectedEpsOptimalContinualSeq_paper_of_one_le_two_mul`, `exists_csvrg_firstOrderMethod_paper_of_one_le_two_mul`, `integral_csvrgRoundEst_bounded_variance_of_one_le_mul`) are also provided.
- **Naturality class (`prelims.tex`, line 37 vs `\label{d:nat_method}`)**: Theorem `\ref{thm:1}` (`prelims.tex`, lines 23–26) states the existence of a first-order method (`CSVRG`), realized by `csvrgFirstOrderMethod` with `IsFirstOrderMethodOn` (`isFirstOrderMethodOn_csvrgFirstOrderMethod`). An informal remark in `prelims.tex` (line 37) also lists `CSVRG` alongside `GD`, `SGD`, `SVRG`, `SAGA`, `SARAH`, and `Katyusha` under the natural class of Definition `\ref{d:nat_method}` (lines 78–89); however, Definition `\ref{d:nat_method}` only places current-round queried gradients `Q_i^t` and previous iterates `PP_i^{t-1}` into the linear span, omitting historical cached gradients (`tildeGrad_{i-1}`) carried across stages. Accordingly, `CSVRG` is verified as `IsFirstOrderMethodOn`, while memoryless `gdFirstOrderMethod` and `sparseSgdFirstOrderMethod` are verified with full `IsNaturalFirstOrderMethod`.
- **Empirical evaluations excluded**: While the ridge-regression benchmark objective from `sections_updated/Experiments.tex` (line 11) is formalized (`csvrg_unitHypercube_ridgeLoss`, `sparseSgd_unitHypercube_ridgeLoss`), the empirical LIBSVM dataset plots/parameter tables (`sections_updated/Experiments.tex` lines 1–10 and 13–19, `appendix_updated/experiements.tex`) and MNIST neural-network experimental evaluations (`appendix_updated/MNIST_Experiments.tex`) contain no mathematical theorems or proofs and are outside the scope of this formalization.

## Module Map

| File | Summary |
|:--- |:--- |
| [`Papers/arxiv_2406_04731.lean`](Papers/arxiv_2406_04731/) | Root module re-exporting all 11 components |
| [`Defs.lean`](Papers/arxiv_2406_04731/Defs.lean) | Strong convexity/smoothness/Lipschitz regularity (`IsContinualComponent`), prefix objectives & minimizers, consecutive drift bounds, Stage-`1` GD, `unitHypercube`, `ridgeLoss` |
| [`Schedule.lean`](Papers/arxiv_2406_04731/Schedule.lean) | Sparse trigger schedules (`csvrgTrigger`, `csvrgFumPrev`, `sparseSgdTrigger`), lag bounds, harmonic & reciprocal-square series bounds |
| [`ProximalStep.lean`](Papers/arxiv_2406_04731/ProximalStep.lean) | Proximal-projection equivalence, Allen-Zhu one-step mirror descent, `FUM` weights (`fumWeightSum`), telescoping single-stage convergence |
| [`CsvrgEstimator.lean`](Papers/arxiv_2406_04731/CsvrgEstimator.lean) | `FUM` & `CSVRG` recursions, finite product space `CsvrgSampleSpace`, snapshot control-variate invariant, unbiasedness, and variance bounds |
| [`SparseSgd.lean`](Papers/arxiv_2406_04731/SparseSgd.lean) | Domain diameter bound (`4 G / μ`), projected SGD (`weightedSgdOutput` & `unifSgdOutput`), and multi-stage `SGD-sparse` accuracy and FO complexity |
| [`LowerBound.lean`](Papers/arxiv_2406_04731/LowerBound.lean) | `FirstOrderMethod`, `IsFirstOrderMethodOn`, `IsNaturalFirstOrderMethod`, `gdFirstOrderMethod`, 2D hard family, and `Ω(n / ε^{1/4})` / `Ω(n^2 log(1/ε))` lower bounds |
| [`CsvrgConvergence.lean`](Papers/arxiv_2406_04731/CsvrgConvergence.lean) | Multi-stage `CSVRG` expected `ε`-optimality, FO complexity bounds, and ridge-regression specialization |
| [`FirstOrderRealization.lean`](Papers/arxiv_2406_04731/FirstOrderRealization.lean) | `FirstOrderMethod` realizations of `CSVRG` and `SGD-sparse`, plus general-initialization impossibility theorems |
| [`ContinualMinimization.lean`](Papers/arxiv_2406_04731/ContinualMinimization.lean) | Unified headline `CSVRG` synthesis (`exists_csvrg_firstOrderMethod`, `exists_uniform_csvrg_firstOrderMethod`) and joint product-measure lower-bound corollaries |
| [`Errata.lean`](Papers/arxiv_2406_04731/Errata.lean) | Compiling counterexamples for `alg:1` `prev ← 0` initialization, `FUM` raw normalizer `Z`, and early-stage `α i < 1` snapshot lag |
| [`SgdErrata.lean`](Papers/arxiv_2406_04731/SgdErrata.lean) | Compiling counterexamples for Appendix I (`SGD` sampling range, uniform-averaging log lower bound, and missing `ε` in `α`) |
