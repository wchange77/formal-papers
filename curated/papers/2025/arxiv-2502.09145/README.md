# Formalization of *On (in)consistency of M-estimators under contamination* (`arXiv:2502.09145`)

This directory contains a complete Lean 4 formalization of the mathematical definitions, assumptions, theorems, proofs, and appendix remarks in:

> Jens Klooster and Bent Nielsen, *On (in)consistency of M-estimators under contamination*, `arXiv:2502.09145` (submitted February 13, 2025).

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2502_09145`.

## Scope and Mathematical Overview

The formalization covers all analytical results in Sections 2–3 and Appendix A of `main.tex` (Section 4 reports finite-sample Monte Carlo simulation tables across `10^5` repetitions):

1. **M-estimator losses and sample objectives (Section 2)**:
   - Symmetric, continuous, nondecreasing-on-`[0, ∞)` loss functions `ρ` with linear or constant tails (`Assumption 2.1`, `IsMEstimatorLoss`), together with concrete instances for the median (`medianLoss`), Huber (`huberLoss`), and Tukey biweight (`tukeyLoss`, including twice continuous differentiability and Lipschitz second derivative).
   - Finite-sample M-estimator objective `R_n(μ) = ∑_{i=1}^n ρ((y_i - μ)/σ̂)` (`Eq. 2.1`, `sampleLoss`) and Carathéodory measurable minimizer selection (`exists_measurable_isMinOn_sampleLoss`).
   - Empirical quantiles (`sampleQuantile`, `subsetQuantile`), interquartile range (`sampleIQR`), median absolute deviation (`sampleMAD`), and Gaussian normalizing constants (`normIQRConst`, `normMADConst`).

2. **Boundedness under contamination (Section 3.2, Theorem 3.1)**:
   - Under `Assumption 2.1`, `Assumption 3.1` (`IsAssumpBoundedness`), and asymptotic good-observation proportion `λ > 1/2` (non-redescending, `ψ_* > 0`) or `λ > 1 / (2 - ρ̃_ς / ρ_*)` (redescending, `ψ_* = 0`), high-probability measurable sets exist on which all minimizers of `R_n(μ)` are uniformly bounded, and a measurable minimizer sequence exists that is bounded in probability (`mEstimator_bounded`).

3. **Consistency and asymptotic normality of redescending M-estimators (Section 3.3, Theorems 3.2–3.3)**:
   - For redescending losses (`ψ_* = 0`), `Theorem 3.2` (`mEstimator_consistent_of_wellSeparated` and `mEstimator_consistent_of_known_scale`) proves concentration of all global minimizers near `μ₀` and existence of a consistent measurable minimizer sequence; `IsAssumpDistribution.isWellSeparatedSampleLoss` verifies that the well-separation condition follows automatically from `Assumption 3.3`.
   - `Theorem 3.3` (`mEstimator_asymptotically_normal`) proves that all sample minimizers lie within `o_p(n^{-1/2})` of the oracle minimizer `μ̂_{ζ_n}` on high-probability measurable sets and constructs a measurable minimizer `μ̂` with `√h (μ̂ - μ₀) →_d N(0, σ₀^2 V_ς)`.

4. **Inconsistency of non-redescending M-estimators (Section 3.4, Theorem 3.4)**:
   - Under `Assumption 2.1` with `ψ_* > 0`, `1/2 < λ < 1`, and `Assumption 3.4` (`IsAssumpNonConsistency`, including right-shifted extreme outliers `ε_j = max_{i ∈ ζ_n} ε_i + ξ`), `Theorem 3.4` (`nonRedescending_mEstimator_inconsistent`, `not_tendstoInProb_of_isMinOn_nonRedescending`) proves that all sample minimizers remain bounded away from `μ₀` by a fixed `δ > 0` with probability tending to `1`.

5. **Boundedness and inconsistency of robust scale estimators (Section 3.5 & Appendix A, Theorems 3.5–3.6, Remarks A.1–A.2)**:
   - `Theorem 3.5` (`sampleIQR_boundedInProb`, `sampleMAD_boundedInProb`) proves boundedness in probability of `σ̂_IQR` for `λ > 3/4` and `σ̂_MAD` for `λ > 1/2` under `Assumption 3.5` (`IsAssumpIQRBounded`).
   - `Theorem 3.6` (`sampleIQR_tendstoInProb_of_sharp`, `sampleMAD_tendstoInProb`) proves convergence in probability of Gaussian-normalized IQR and MAD to `ς_IQR σ₀` and `ς_MAD σ₀` (`Eq. 3.1`), while `Remarks A.1–A.2` (`one_lt_consistencyFactorIQR_gaussianReal`, `one_lt_consistencyFactorMAD_gaussianReal`) prove `ς_IQR > 1` and `ς_MAD > 1` for normal good errors whenever `λ < 1`.

See `## Formalization Notes` for three statement-level discrepancies identified in `main.tex` together with formal counterexamples and sharp amended formulations.

## Statement Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2502_09145` |
|:--- |:--- |
| Assumption 2.1 | `IsMEstimatorLoss`, `isMEstimatorLoss_medianLoss`, `isMEstimatorLoss_huberLoss`, `isMEstimatorLoss_tukeyLoss` |
| Eq. (2.1)–(2.2), Sec. 2.4 | `sampleLoss`, `sampleQuantile`, `sampleIQR`, `sampleMAD`, `normIQRConst`, `normMADConst` |
| Section 3.1 | `IsContaminationIndexSeq` |
| Assumption 3.1 | `IsAssumpBoundedness` |
| Theorem 3.1 | `mEstimator_bounded`, `mEstimator_bounded_normalized`, `exists_measurable_isMinOn_sampleLoss` |
| Assumption 3.2 | `IsAssumpConsistency`, `IsWellSeparatedSampleLoss` |
| Theorem 3.2 | `mEstimator_consistent_of_wellSeparated`, `mEstimator_consistent_of_known_scale` (`counterexample_theorem_consistency` in `Counterexamples.lean`) |
| Assumption 3.3 | `IsAssumpDistribution`, `IsAssumpDistribution.isWellSeparatedSampleLoss` |
| Theorem 3.3 | `mEstimator_asymptotically_normal` |
| Assumption 3.4 | `IsAssumpNonConsistency`, `IsAssumpNonConsistency.toAssumpBoundedness` |
| Theorem 3.4 | `nonRedescending_mEstimator_inconsistent`, `not_tendstoInProb_of_isMinOn_nonRedescending` |
| Assumption 3.5 | `IsAssumpIQRBounded` |
| Theorem 3.5 | `sampleIQR_boundedInProb`, `sampleMAD_boundedInProb` |
| Assumption 3.6 & Eq. (3.1) | `IsAssumpScaleInconsistency`, `IsAssumpScaleInconsistencySharp`, `consistencyFactorIQR`, `consistencyFactorMAD` |
| Theorem 3.6 | `sampleIQR_tendstoInProb`, `sampleIQR_tendstoInProb_of_sharp`, `sampleMAD_tendstoInProb` (`counterexample_mad_bounded_support` in `Counterexamples.lean`) |
| Remarks A.1–A.2 | `one_lt_consistencyFactorIQR_gaussianReal`, `one_lt_consistencyFactorMAD_gaussianReal`, `sampleIQR_tendstoInProb_gaussianReal`, `sampleMAD_tendstoInProb_gaussianReal` |

## Module Map

- [`Papers/arxiv_2502_09145.lean`](Papers/arxiv_2502_09145/): umbrella module re-exporting all formalization components.
- [`Defs.lean`](Papers/arxiv_2502_09145/Defs.lean): convergence/boundedness in probability, `IsMEstimatorLoss`, `medianLoss`, `huberLoss`, `tukeyLoss`, `sampleLoss`, `sampleQuantile`, `subsetQuantile`, `sampleIQR`, `sampleMAD`, and scale consistency factors.
- [`Assumptions.lean`](Papers/arxiv_2502_09145/Assumptions.lean): `IsContaminationIndexSeq` and model assumption predicates (`IsAssumpBoundedness` through `IsAssumpScaleInconsistencySharp`).
- [`MeasurableSelection.lean`](Papers/arxiv_2502_09145/MeasurableSelection.lean): Carathéodory measurable selection of global minimizers on `ℝ`.
- [`QuantileProperties.lean`](Papers/arxiv_2502_09145/QuantileProperties.lean): finite-sample quantile bounds, uniform Glivenko–Cantelli convergence for subset empirical CDFs, contaminated quantile limits, and strict Gaussian overestimation inequalities.
- [`Boundedness.lean`](Papers/arxiv_2502_09145/Boundedness.lean): `Theorem 3.1` (`mEstimator_bounded`).
- [`ScaleEstimators.lean`](Papers/arxiv_2502_09145/ScaleEstimators.lean): `Theorem 3.5` (`sampleIQR_boundedInProb`, `sampleMAD_boundedInProb`) and `Theorem 3.6` (`sampleIQR_tendstoInProb_of_sharp`, `sampleMAD_tendstoInProb`, plus Gaussian specializations).
- [`NonRedescendingInconsistency.lean`](Papers/arxiv_2502_09145/NonRedescendingInconsistency.lean): `Theorem 3.4` (`nonRedescending_mEstimator_inconsistent`, `not_tendstoInProb_of_isMinOn_nonRedescending`).
- [`RedescendingConsistency.lean`](Papers/arxiv_2502_09145/RedescendingConsistency.lean): `Theorem 3.2` (`mEstimator_consistent_of_wellSeparated`, `mEstimator_consistent_of_known_scale`) and automatic well-separation under `Assumption 3.3`.
- [`RedescendingNormality.lean`](Papers/arxiv_2502_09145/RedescendingNormality.lean): `Theorem 3.3` (`mEstimator_asymptotically_normal`).
- [`Counterexamples.lean`](Papers/arxiv_2502_09145/Counterexamples.lean): formal counterexamples and hypothesis sharpness results for `## Formalization Notes`.
- [`Witnesses.lean`](Papers/arxiv_2502_09145/Witnesses.lean): intended-domain non-vacuity witnesses on contaminated Gaussian models.

## Formalization Notes

Source examined: `main.tex` (*On (in)consistency of M-estimators under contamination*, Jens Klooster and Bent Nielsen, `arXiv:2502.09145`, February 13, 2025).

### 1. Theorem 3.2 (`main.tex` lines 247–251 and proof lines 616–617)

- **Compiled statement**: Under Assumptions 2.1, 3.1, and 3.2 with `ψ_* = 0` and `λ > 1 / (2 - ρ̃_ς / ρ_*)`, Theorem 3.2 states that for large `n`, high-probability sets exist on which all minimizers of `R_n(μ)` are near `μ_∘` and at least one measurable minimizer is consistent, where Assumption 3.2(iii) (`main.tex` line 242) assumes only that the minimizers of `R_n^ς(μ) = ∑_{i ∈ ζ_n} ρ((y_i - μ)/(σ_∘ ς))` belong to a small neighbourhood of `μ_∘` with large probability.
- **Note**: Localization of the exact minimizers of `R_n^ς` near `μ_∘` alone does not prevent `R_n^ς` from having nearly tied secondary values at a fixed distance from `μ_∘` (separated from the minimum by `o(h)` rather than `Ω(h)`), so the `O_p(|σ̂⁻¹ - ς⁻¹|)` perturbation between `R_n^{σ̂}` and `R_n^ς` can shift the global minimizer of `R_n` away from `μ_∘`.
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2502_09145.counterexample_theorem_consistency` constructs a bounded redescending loss `ρ(x) = min(x^2, 1)` (`x_* = 1, ρ_* = 1, ψ_* = 0`), deterministic errors `ε` with `λ = 82/91`, `μ_∘ = 0`, `σ_∘ = 1`, `ς = 1`, and consistent scale estimator `σ̂_n = 1 - (√(n + 1))⁻¹` satisfying every hypothesis of Assumptions 2.1, 3.1, and 3.2 (with `0` the unique minimizer of `R_n^ς` for all `n ≥ 91`), yet every global minimizer of `R_n` equals `10` for all `n ≥ 1000`.
- **Adjusted formulations (`RedescendingConsistency.lean`)**:
  - `Papers.arxiv_2502_09145.mEstimator_consistent_of_wellSeparated` adds asymptotic well-separation of the oracle loss away from `μ_∘` (`IsWellSeparatedSampleLoss`), which holds automatically under the i.i.d. curvature conditions of Assumption 3.3 (`IsAssumpDistribution.isWellSeparatedSampleLoss`).
  - `Papers.arxiv_2502_09145.mEstimator_consistent_of_known_scale` establishes the verbatim conclusion of Theorem 3.2 without additional separation hypotheses when the scale is known (`σ̂_n = σ_∘ ς`).

### 2. Scale Estimator Inconsistency: Assumption 3.6 and Theorem 3.6(b) (`main.tex` lines 344–361 and proof lines 793–798)

- **Compiled statement**: Assumption 3.6(ii) (`main.tex` line 346) writes `ε_j > max_{i ∈ ζ_n} |ε_i|` for all `j ∈ ζ_n^c` alongside Assumption 3.6(iii) (`n⁻¹ ∑_{j ∈ ζ_n^c} 1_{(ε_j < 0)} →_p ϱ` for `0 ≤ ϱ ≤ 1 - λ`), and Theorem 3.6(b) (`main.tex` line 360) concludes `σ̂_MAD →_p ς_MAD σ_∘` under Assumption 3.6.
- **Discrepancies**:
  1. *One-sided vs. two-sided outlier condition*: Requiring `ε_j > max_{i ∈ ζ_n} |ε_i| ≥ 0` forces every outlier `ε_j` to be nonnegative, collapsing the left-outlier proportion to `ϱ = 0` (`Papers.arxiv_2502_09145.not_pos_varrho_of_isAssumpScaleInconsistency` in `Counterexamples.lean`). Replacing `ε_j > max_{i ∈ ζ_n} |ε_i|` by `|ε_j| > max_{i ∈ ζ_n} |ε_i|` restores general `ϱ ∈ [0, 1 - λ]`.
  2. *Outlier divergence for bounded-support good errors and strict quantile monotonicity*: When the good-error CDF `F` has bounded support (e.g., `Uniform[-1, 1]`), outliers satisfying `|ε_j| > max_{i ∈ ζ_n} |ε_i|` can remain bounded (e.g., `ε_j = 11/10`), violating the step `{i : |ε_i - c| ≤ d} = {i ∈ ζ_n : |ε_i - c| ≤ d}` (`main.tex` line 797) and causing `σ̂_MAD` to converge to a strictly smaller constant than `ς_MAD σ_∘` (`Papers.arxiv_2502_09145.counterexample_mad_bounded_support` in `Counterexamples.lean`). In addition, if `F` is constant on an open interval around a target quantile level, sample quantiles need not converge to the lower generalized inverse `q_p^F` (`Papers.arxiv_2502_09145.not_tendstoInProb_median_of_plateau_cdf`).
- **Adjusted formulations (`ScaleEstimators.lean`)**: `IsAssumpScaleInconsistencySharp` replaces `ε_j > max |ε_i|` with `|ε_j| > max |ε_i|`, adds `min_{j ∈ ζ_n^c} |ε_j| →_p ∞` and strict monotonicity of `F` on `F⁻¹(0, 1)`, and establishes `sampleIQR_tendstoInProb_of_sharp` and `sampleMAD_tendstoInProb`. For standard normal good errors, all three conditions follow automatically from `|ε_j| > max_{i ∈ ζ_n} |ε_i|` (`isAssumpScaleInconsistencySharp_of_gaussianReal`).

### 3. Normalizing Constant Sign in Section 2.4 (`main.tex` line 162)

- **Compiled statement**: Section 2.4 (`main.tex` line 162) writes `k = 1 / q^Φ_{1/4}` for MAD, whereas Eq. `(3.1)` (`main.tex` line 352) writes `ς_MAD = d / q^Φ_{3/4}`.
- **Note**: Since `q^Φ_{1/4} = -q^Φ_{3/4} < 0` (`Papers.arxiv_2502_09145.stdNormalQuantile_one_fourth_neg` in `Counterexamples.lean`), `1 / q^Φ_{1/4}` is negative, whereas the scale normalizing constant must be positive (`normMADConst = (q^Φ_{3/4})⁻¹ > 0`).

### 4. Minor Proof-Step Notes

- **Proof of Theorem 3.1 (`main.tex` line 554)**: The proof states `r_j^μ > -ρ_* - ψ_* |μ| / σ̂`, whereas equality holds in Case 1(c) and Case 2(a) when `ψ_* = 0` and `e_j / σ̂ = x_*`, `μ = e_j > 0`; the weak inequality `≥` holds unconditionally and still yields the strict bound `L_n(μ) > L` in `Boundedness.lean`.
- **Proof of Theorem 3.3 (`main.tex` line 673)**: The proof invokes `|μ̂| < C n⁻¹/²` from Theorem 3.2, whereas Theorem 3.2 yields `|μ̂| = o_p(1)`, which already suffices to bound `h⁻¹ ∑_{i ∈ ζ_n} |ρ''(v_i^*) - ρ''(u_i)|` and `h⁻¹ ∑_{i ∈ ζ_n} |ρ''(v_i^*) - ρ''(u_i)| |u_i|` in `RedescendingNormality.lean`.

## Source & Attribution

- **Title**: *On (in)consistency of M-estimators under contamination*
- **Author(s)**: Jens Klooster, Bent Nielsen
- **Copyright**: Copyright © 2025 Jens Klooster, Bent Nielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09145 (`arXiv:2502.09145`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
