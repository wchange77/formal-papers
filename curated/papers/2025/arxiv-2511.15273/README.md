# `arxiv-2511.15273` — RLS Framework with Segmentation of the Forgetting Profile and Low Rank Updates

Lean 4 (`v4.36.0`, `module` system, verified in Lean with standard axioms
`[propext, Classical.choice, Quot.sound]` and zero `sorry`) formalization of:

> Alexander Stotsky, *RLS Framework with Segmentation of the Forgetting Profile and Low Rank
> Updates* (`arXiv:2511.15273`, `LowRank_Arxiv2.tex`).

All formalizable mathematical definitions, algebraic identities, recursive least squares updates,
harmonic persistence-of-excitation guarantees, spectral conditioning bounds, and
statistical/Gaussian prediction properties from the paper are formalized inside
`namespace Papers.arxiv_2511_15273` over `Mathlib` and the reusable modules
`PaperLib.LinearAlgebra.Matrix.Woodbury`, `PaperLib.Analysis.Matrix.HermitianInverse`,
`PaperLib.Analysis.Matrix.Loewner.Basic`, `PaperLib.Probability.Filtering.KalmanRecursion`,
and `PaperLib.Statistics.TimeSeries.WhiteNoise`.

## Source & Attribution

- **Title**: *RLS Framework with Segmentation of the Forgetting Profile and Low Rank Updates*
- **Author(s)**: Alexander Stotsky
- **Copyright**: Copyright © 2025 Alexander Stotsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15273 (`arXiv:2511.15273`); DOI: https://doi.org/10.5120/ijca2025925940; Published (math.OC, DOI 10.5120/ijca2025925940)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Drop-boundary capacitance singularity ($\lambda^m \ne \beta^p$ / $\lambda^m < \beta^p$)**:
  Section 4 states the drop condition $\lambda^{m+1} < \beta^p$, which alone permits
  $\lambda^m = \beta^p$. At $\lambda^m = \beta^p$, the signature entry
  $d_{p+1} = \mathrm{sign}(\lambda^m - \beta^p)$ and the corresponding column of $Q_k$ vanish,
  forcing the capacitance matrix $S_k = \lambda D + Q_k^{\mathsf{T}} \Gamma_{k-1} Q_k$ to be
  singular even when every batch information matrix $A_s$ is positive definite (witnessed by
  `rlsCapMatrix_singular_at_drop_boundary_posDef`). Adding $\lambda^m \ne \beta^p$ (or
  strengthening the drop inequality to $\lambda^m < \beta^p$ as in
  `rls_harmonic_global_spec_of_drop_lt`, which automatically implies $\lambda^{m+1} < \beta^p$ for
  $0 < \lambda < 1$) rules out this boundary singularity and guarantees $S_k$ is invertible whenever
  $A_{k-1}$ and $A_k$ are invertible.
- **Distinct forgetting factors ($p = 0 \lor \beta \ne \lambda$)**: For $p \ge 1$, if $\beta =
  \lambda$, the signature entries $\mathrm{sign}(\beta - \lambda)$ in columns $1, \dots, p$ of
  $D$ vanish, so $D^2 \ne I$ and $S_k$ is singular. The formalization makes explicit the hypothesis
  `p = 0 ∨ β ≠ lam` required for `segSignature_mul_self` and the Woodbury invertibility equivalence
  `isUnit_rlsCapMatrix_iff_isUnit_batchInfo`.
- **Implicit $\beta^{c-1}$ scaling in $Q_k$ for $p \ge 2$ and sharp window bound $w \ge p + 1$**:
  In Eq. (6) of Section 4, the $\cdots$ notation in $Q_k$ and $\tilde{y}_k$ elides the
  $\beta^{c-1}$ factor in columns $c \in \{1, \dots, p\}$ (which reduces to $\beta^0 = 1$ when
  $p = 1$). The formalization makes this scaling explicit as $\sqrt{|\beta - \lambda|\,\beta^{c-1}}$
  in `segScale`, proves the rank-$(p+3)$ telescoping identities for $w \ge p + 2$
  (`batchInfo_eq_update`, `batchRhs_eq_update`) and at the sharp boundary $w \ge p + 1$
  (`batchInfo_eq_update_of_add_one_le`, `batchRhs_eq_update_of_add_one_le`), and exhibits the
  counterexample `telescoping_fails_when_w_le_p` when $w \le p$.

## Scope and Omissions

- **Formalized scope**: Section 1 (finite-window hard memory cutoff, past-outlier elimination,
  initial-condition bias decay, and conditioning trade-offs), Section 2 (three-segment forgetting
  profile, bounds against $\lambda^j$ and $\beta^j$, and parameter Loewner comparison), Section 3
  (moving-window batch Woodbury inversion lemma, $d = r = 1$ rank-two corollary, and sequential
  Sherman–Morrison indefiniteness/singularity contrasts), Section 4 (rank-$(p + 3)$ telescoping
  recursion for $w \ge p + 2$ and $w = p + 1$, RLS gain and estimate updates, multi-harmonic
  persistence of excitation, white-noise unbiasedness, Loewner covariance bounds, spectral
  eigenvalue-inverse variance bounds, and Euclidean condition number comparison), and the
  theoretical 17-harmonic annual frequency model, first-harmonic prediction variance, exact
  Gaussian laws, and $3\sigma$ Chebyshev confidence-interval formulation in Section 5.
- **Omitted empirical material**: Empirical data experiments in Section 5 using daily mean
  temperature measurements from the Stockholm Old Astronomical Observatory (Moberg, 2019),
  empirical approximation-error histograms (Figure 3), and numerical trajectory/forecast plots
  (Figures 2 and 4) are empirical evaluations rather than formal mathematical theorems and are
  omitted from formalization.

## Module Organization

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2511.15273.lean` | Re-export module for all six paper modules below. |
| `MovingWindowWoodbury.lean` | Batch rank-$(d + r)$ moving-window update $B + Q D Q^{\mathsf{T}}$ (`windowRegressor`, `windowSignature`, `windowUpdateCap`), Sherman–Morrison–Woodbury invertibility/inversion/determinant formulas (`isUnit_movingWindow_iff`, `movingWindow_inv_eq_sub`, `det_movingWindow_eq_mul_det`), rank-two ($d = r = 1$) specialization (`rankTwo_inv_eq_sub`, `det_windowUpdateCap_rankTwo`), SPD witness (`movingWindow_spd_witness`), and sequential Sherman–Morrison intermediate-singularity and loss-of-positive-definiteness contrast witnesses (`movingWindow_intermediate_singularity_witness`, `movingWindow_intermediate_indefinite_witness`). |
| `SegmentedProfile.lean` | Three-segment exponential profile (`segWeight`, `segWeight_drop_lt`, `segWeight_antitone`, `segWeight_le_pow_of_le`, `segWeight_tail_ge_pow`), rank-$(p + 3)$ lag/scale/sign tables (`segLag`, `segScale`, `segDiag`, `segSignature`), sliding-window WLS objective and batch normal equations (`batchInfo`, `expWindowInfo`, `batchRhs`, `segWlsObjective`, `isMinOn_segWlsObjective_iff_normalEq`), exact shift-telescoping updates for $w \ge p + 2$ and sharp $w \ge p + 1$ (`batchInfo_eq_update`, `batchRhs_eq_update`, `batchInfo_eq_update_of_add_one_le`, `batchRhs_eq_update_of_add_one_le`), three-profile Loewner comparisons (`expWindowInfo_sub_batchInfo_posSemidef`, `batchInfo_sub_batchInfo_posSemidef_of_param_le`, `sum_vecMulVec_sub_batchInfo_posSemidef`), Figure 2 parameter witness (`paperSegProfile_valid_witness`), small-window witness (`smallWindow_telescoping_witness`), and sharpness bound (`telescoping_fails_when_w_le_p`). |
| `HarmonicExcitation.lean` | Multi-harmonic regressor $\varphi_k \in \mathbb{R}^{2h + 3}$ (`harmonicDim`, `harmonicRegressor`, `harmonicRegressor_dotProduct`, `harmonicRegressor_dotProduct_self`), truncated first-harmonic regressor $\tilde{\varphi}_k$ (`firstHarmonicRegressor`, `firstHarmonicRegressor_dotProduct`, `firstHarmonicRegressor_dotProduct_self`), linear independence over any $2h + 3$ consecutive instants for distinct frequencies $q_r \in (0, \pi)$ via Vandermonde non-singularity (`trig_eq_zero_on_consecutive_imp_zero`), positive definiteness and invertibility over sliding windows $w \ge 2h + 3$ (`harmonicRegressor_window_injective`, `posDef_weighted_harmonicGram`, `isUnit_weighted_harmonicGram`), two-harmonic `Fin 5` witness (`harmonicExcitation_fin_one_witness`), Nyquist aliasing counterexample (`harmonicExcitation_aliasing_counterexample`), and 17-harmonic annual frequency model (`annualHarmonicFreqs`, `annualHarmonicFreqs_injective`, `annualHarmonicFreqs_mem_Ioo`). |
| `SegmentedRLS.lean` | Capacitance matrix (`rlsCapMatrix`), RLS gain and parameter updates (`rlsGainStep`, `rlsEstimateStep`, `rlsGain`, `rlsEstimate`, `rlsPred`), single-step equivalence and residual contraction (`isUnit_rlsCapMatrix_iff_isUnit_batchInfo`, `rlsGainStep_eq_inv_batchInfo`, `batchInfo_mulVec_rlsEstimateStep_sub_batchRhs`, `rlsEstimateStep_eq`), multi-step induction (`rls_induction_spec`, `rls_exact_wls_induction`), finite-window hard memory cutoff and past-outlier elimination (`batchInfo_eq_of_eq_on_window`, `batchRhs_eq_of_eq_on_window`, `rlsEstimate_eq_of_eq_on_window`), rank-two exponential window Woodbury bridge (`expWindowInfo_eq_rankTwo_update`, `expWindowInfo_inv_eq_rankTwo_sub`), global harmonic tracking (`batchInfo_harmonic_posDef`, `rls_harmonic_global_spec`), benchmark witness (`rls_harmonic_benchmark_witness`), and drop-boundary singularity counterexamples (`rlsCapMatrix_singular_at_drop_boundary`, `rlsCapMatrix_singular_at_drop_boundary_posDef`). |
| `StatisticalProperties.lean` | Additive white-noise model (`signalModel`, `noiseWindowSum`, `weightedSqGram`, `rlsEstNoise`, `rlsEstNoiseInit`, `rlsPredNoise`), unbiasedness & exponential initial-bias decay (`vecMean_rlsEstNoise_eq_true`, `integral_rlsPredNoise_eq`, `vecMean_rlsEstNoiseInit_sub_true`), exact covariance and Loewner sandwich (`vecCov_rlsEstNoise_eq`, `vecCov_rlsEstNoise_le`, `smul_inv_batchInfo_le_vecCov_rlsEstNoise`), directional/eigenvector variances and MSE trace (`variance_dotProduct_rlsEstNoise_le`, `variance_dotProduct_eigenvector_rlsEstNoise_bounds`, `integral_normSq_rlsEstNoise_sub_true_le`), forgetting-factor monotonicity and Euclidean condition-number bounds (`batchInfo_inv_le_of_param_le`, `maxEigenvalue_batchInfo_harmonic_le`, `condNumber_batchInfo_eq`, `condNumber_batchInfo_le_of_weight_ge`, `variance_dotProduct_rlsEstNoise_le_of_param_le`), global stochastic theorem (`rls_harmonic_statistical_spec`), and rapid-vs.-segmented conditioning witness (`rapid_vs_segmented_conditioning_witness`). |
| `GaussianPrediction.lean` | Full-model and first-harmonic prediction variance and Chebyshev $t\sigma$ confidence-interval bounds (`variance_rlsPredNoise_le`, `chebyshev_rlsPredNoise`, `chebyshev_sigma_rlsPredNoise`, `firstHarmonicPredNoise`, `integral_firstHarmonicPredNoise_eq`, `variance_firstHarmonicPredNoise_le`, `chebyshev_sigma_firstHarmonicPredNoise`), canonical white Gaussian coordinate process (`gaussianWhiteNoiseMeasure`, `gaussianCoordProcess`, `isWhiteNoise_gaussianCoordProcess`), exact Gaussian law preservation (`hasGaussianLaw_dotProduct_rlsEstNoise`, `hasGaussianLaw_rlsPredNoise`, `hasLaw_rlsPredNoise_gaussianReal`, `hasLaw_firstHarmonicPredNoise_gaussianReal`), Gaussian & Rademacher witnesses (`rls_harmonic_gaussian_benchmark_witness`, `rls_harmonic_rademacher_benchmark_witness`), and forgetting $> 1$ counterexample (`vecCov_rlsEstNoise_not_le_of_forgetting_gt_one`). |

## Source Correspondence Table

| Source location (`LowRank_Arxiv2.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 1, Items 1, 2, 5 | `batchInfo_eq_of_eq_on_window`, `batchRhs_eq_of_eq_on_window`, `rlsEstimate_eq_of_eq_on_window`, `rls_induction_spec`, `vecMean_rlsEstNoiseInit_sub_true` | Finite window discards past outliers completely outside $\{k-w+1, \dots, k\}$; arbitrary deterministic $\theta_w$ decays at rate $\lambda^{k - w}$. |
| Section 2, Figure 1, Figure 2 | `segWeight`, `segWeight_drop_lt`, `segWeight_antitone`, `segWeight_le_pow_of_le`, `segWeight_tail_ge_pow`, `expWindowInfo`, `expWindowInfo_sub_batchInfo_posSemidef`, `paperSegProfile_valid_witness`, `batchInfo_sub_batchInfo_posSemidef_of_param_le`, `batchInfo_inv_le_of_param_le`, `condNumber_batchInfo_le_of_weight_ge`, `rapid_vs_segmented_conditioning_witness` | Three-segment profile weights, drop condition $\lambda^{m+1} < \beta^p$, comparisons against $\lambda^j$ and $\beta^j$, and condition-number reduction over rapid exponential forgetting. |
| Section 3, Eqs. (1)–(2) | `windowRegressor`, `windowSignature`, `movingWindow_eq_add_mul_transpose` | Equivalence between $d$ rank-one additions minus $r$ removals and $B + Q D Q^{\mathsf{T}}$. |
| Section 3, Eq. (3) | `windowUpdateCap`, `isUnit_movingWindow_iff`, `movingWindow_inv_eq_sub`, `movingWindow_inv_eq_sub_of_isUnit`, `det_movingWindow_eq_mul_det` | Invertibility equivalence ($A$ vs. $U = D + Q^{\mathsf{T}} B^{-1} Q$), inverse formula, and determinant identity. |
| Section 3, Corollary ($d = r = 1$) & Sherman–Morrison limitations | `windowRegressorTwo`, `windowSignatureTwo`, `rankTwo_eq_add_mul_transpose`, `det_windowUpdateCap_rankTwo`, `isUnit_rankTwo_iff`, `rankTwo_inv_eq_sub`, `expWindowInfo_eq_rankTwo_update`, `expWindowInfo_inv_eq_rankTwo_sub`, `movingWindow_intermediate_indefinite_witness`, `movingWindow_intermediate_singularity_witness` | Rank-two batch update specialization, pure exponential window bridge, and $2 \times 2$ contrasts where sequential downdating loses positive definiteness or becomes singular while batch $A$ is SPD. |
| Section 4, Eqs. (4)–(5) | `harmonicRegressor`, `harmonicRegressor_dotProduct`, `harmonicRegressor_dotProduct_self`, `rlsPred`, `signalModel`, `rlsPredNoise`, `gaussianWhiteNoiseMeasure`, `isWhiteNoise_gaussianCoordProcess`, `hasGaussianLaw_dotProduct_rlsEstNoise`, `hasLaw_rlsPredNoise_gaussianReal` | Multi-harmonic signal model with independent centered white Gaussian noise and induced Gaussian estimator laws. |
| Section 4, Eq. (6) | `segLag`, `segScale`, `segDiag`, `segSignature`, `augRegressor`, `augOutput`, `batchInfo_eq_update`, `batchRhs_eq_update`, `batchInfo_eq_update_of_add_one_le`, `batchRhs_eq_update_of_add_one_le`, `smallWindow_telescoping_witness`, `telescoping_fails_when_w_le_p` | Rank-$(p+3)$ telescoping identities $A_k = \lambda A_{k-1} + Q_k D Q_k^{\mathsf{T}}$ and $b_k = \lambda b_{k-1} + Q_k D \tilde{y}_k$ for $w \ge p + 2$ and sharp $w \ge p + 1$. |
| Section 4, Eqs. (7)–(8) | `rlsCapMatrix`, `rlsGainStep`, `rlsEstimateStep`, `rlsGain`, `rlsEstimate`, `isUnit_rlsCapMatrix_iff_isUnit_batchInfo`, `rlsGainStep_eq_inv_batchInfo`, `batchInfo_mulVec_rlsEstimateStep_sub_batchRhs`, `rlsEstimateStep_eq`, `rls_induction_spec`, `rls_exact_wls_induction`, `rlsCapMatrix_singular_at_drop_boundary`, `rlsCapMatrix_singular_at_drop_boundary_posDef` | Exact tracking $\Gamma_k = A_k^{-1}$ and $\theta_k = A_k^{-1} b_k$ solving `segWlsObjective`; capacitance singularity when $\lambda^m = \beta^p$ even for globally SPD $A_k$. |
| Section 4 (unbiasedness and variance bounds) | `trig_eq_zero_on_consecutive_imp_zero`, `posDef_weighted_harmonicGram`, `batchInfo_harmonic_posDef`, `rls_harmonic_global_spec`, `vecMean_rlsEstNoise_eq_true`, `vecCov_rlsEstNoise_eq`, `vecCov_rlsEstNoise_le`, `variance_dotProduct_rlsEstNoise_le`, `variance_dotProduct_eigenvector_rlsEstNoise_bounds`, `integral_normSq_rlsEstNoise_sub_true_le`, `maxEigenvalue_batchInfo_harmonic_le`, `rls_harmonic_statistical_spec` | Harmonic persistence of excitation ($w \ge 2h + 3$), unbiasedness, Loewner covariance bound $\sigma^2 A_k^{-1}$, eigenvector variance $\propto \lambda_{\min}(A_k)^{-1}$, and trace MSE bound. |
| Section 5 | `annualHarmonicFreqs`, `annualHarmonicFreqs_injective`, `annualHarmonicFreqs_mem_Ioo`, `firstHarmonicRegressor`, `firstHarmonicPredNoise`, `variance_rlsPredNoise_le`, `chebyshev_rlsPredNoise`, `chebyshev_sigma_rlsPredNoise`, `variance_firstHarmonicPredNoise_le`, `chebyshev_sigma_firstHarmonicPredNoise`, `hasLaw_rlsPredNoise_gaussianReal`, `hasLaw_firstHarmonicPredNoise_gaussianReal` | Annual 17-harmonic frequency model ($h = 16$), theoretical Chebyshev & $3\sigma$ confidence-interval bounds for full-model and first-harmonic predictions; empirical Stockholm temperature evaluation (Figures 3 and 4) omitted. |

## Verification Status

Verified in Lean 4 (`v4.36.0`) with `sorry`-free proofs and standard axioms
`[propext, Classical.choice, Quot.sound]`, including non-vacuous benchmark witnesses on
five-parameter two-harmonic models (`rls_harmonic_benchmark_witness`,
`rls_harmonic_gaussian_benchmark_witness`, `rls_harmonic_rademacher_benchmark_witness`,
`rapid_vs_segmented_conditioning_witness`) and sharpness counterexamples
(`telescoping_fails_when_w_le_p`, `harmonicExcitation_aliasing_counterexample`,
`rlsCapMatrix_singular_at_drop_boundary_posDef`,
`vecCov_rlsEstNoise_not_le_of_forgetting_gt_one`).
