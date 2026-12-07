# Multi-Bitwidth Quantization for LLMs Using Additive Codebooks (`arXiv:2606.12876v2`)

Lean 4 formalization of the mathematical definitions, operational successive-refinement theorems,
weighted MSE rate-distortion equivalence, reverse water-filling analysis, and Drop-by-Drop (DbyD)
multi-bitwidth quantization loss and storage formulations from `arXiv:2606.12876v2`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multi-Bitwidth Quantization for LLMs Using Additive Codebooks*
- **Author(s)**: Liza Babaoglu, Shuangyi Chen, Ashish Khisti
- **Copyright**: Copyright © 2026 Liza Babaoglu, Shuangyi Chen, Ashish Khisti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12876 (`arXiv:2606.12876v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every mathematical definition, equation, and theorem (Definitions 1–2 and
Theorems 1–5) in the compiled source `main.tex` (`arXiv:2606.12876v2`)
under standard Lean axioms with zero external megatheorems:

1. **Problem Setting, Task-Weighted MSE, Additive Codebooks, Drop-by-Drop Loss, and Storage
   Bitwidth (Sections 2, 3.2, 5, 6; Appendices C, G, H, I)**:
   - Matrix Frobenius norm squared, trace and vectorization identities, Kronecker identity
     $\mathrm{vec}(\boldsymbol{\mathsf{W}}\boldsymbol{X}) = (\boldsymbol{X}^\top \otimes
     \boldsymbol{I})\,\mathrm{vec}(\boldsymbol{\mathsf{W}})$, orthogonal invariance, and
     unnormalized/sample-normalized/task-normalized weighted mean squared error (Section 2.2,
     Equation (1) `\label{eq:wmse-task}`): `MatrixPreliminaries`, `Preliminaries`.
   - Single-letter discrete rate-distortion and distortion-rate functions $R(D)$ and $D(R)$ over
     `PMF` and discrete channels (Section 2.1): `DiscreteRDPreliminaries`.
   - AQLM additive codebooks, one-hot selection vectors, partial reconstructions
     $\widehat{\boldsymbol{\mathsf{W}}}^{(k)}$, stage distortions $D^{(k)}$, the Drop-by-Drop
     Matryoshka loss $\mathcal{L}_{\mathrm{DbyD}} = \sum_{k=1}^K \lambda_k D^{(k)}$ (Sections 3.2,
     5, Algorithm 1 `\label{alg:drop_by_drop1}`, Appendix G `\label{alg:full_alg1}`), and named
     weighting schedules `Uni`, `3W`, `345W`, `35W`, and top-stage AQLM (Section 6, Appendix H.2):
     `AQLMPreliminaries`.
   - Model memory footprint in bits (`codebookBits`, `codeBitsMultiCodebook`, `scaleBits`),
     average bits per parameter (`avgBitsPerParam`, Appendix C Equation (2) `\label{eq:avg_bits}`),
     the Llama 2 70B `mlp.gate_proj` evaluation ($d_{\mathrm{in}} = 8192, d_{\mathrm{out}} =
     28672, g = 8, M = 2, B = 8$, yielding $897/448 \approx 2.00223$ bits/parameter), and cross-run
     RMS normalized standard deviation $\sigma_{\mathrm{RMS}}$ (Appendix I):
     `StoragePreliminaries`, `Preliminaries`.
2. **Operational Successive Refinement Definitions and Gaussian Sources (Appendix E)**:
   - **Definition 1**: Measurable two-stage block source coding
     (`TwoStageBlockCode`), `ℝ≥0∞`-valued Lebesgue block distortions (`blockDistortion₁`,
     `blockDistortion₂`), and canonical `InformationTheory.RateDistortion.rateDistortionBits`-coupled
     asymptotic `Filter.limsup` successive refinability (`IsSuccessivelyRefinableFromTo`,
     `IsGeneralSourceSuccessivelyRefinable`): `GaussianSR`.
   - **Definition 2**: Measurable `K`-stage embedded block coding
     (`KStageBlockCode`), stagewise Lebesgue block distortion (`kStageBlockDistortion`),
     telescoping incremental rates (`kStageIncrementalRate`, `sum_kStageIncrementalRate_eq`), and
     `K`-stage successive refinability across arbitrary decreasing chains
     (`IsSuccessivelyRefinableAcrossChain`, `IsVectorSourceSuccessivelyRefinable`, and bridge
     `isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable`): `GaussianSR`.
   - **Theorem 2**: Operational `K`-stage and two-stage successive
     refinability of scalar Gaussian sources $\mathsf{w} \sim \mathcal{N}(0, \sigma^2)$ under MSE
     (`gaussianReal_isSuccessivelyRefinableAcrossChain_of_antitone`,
     `gaussianReal_isVectorSourceSuccessivelyRefinable`,
     `gaussianReal_isGeneralSourceSuccessivelyRefinable`), proved via exact-rate Euclidean ball
     covering (`BallCovering`) and Gaussian empirical second-moment tail convergence
     (`GaussianTailBound`), alongside the single-letter additive Gaussian test channel and
     differential-entropy optimality (`GaussianSR`, `ScalarGaussianOperationalSR`).
   - **Theorem 3**: Operational `K`-stage and two-stage
     successive refinability of finite vectors of independent Gaussian sources under MSE via
     reverse water-filling component distortion schedules (`pi_gaussianReal_isSuccessivelyRefinableAcrossChain`,
     `pi_gaussianReal_isVectorSourceSuccessivelyRefinable`,
     `pi_gaussianReal_isGeneralSourceSuccessivelyRefinable`): `GaussianOperationalSR`.
3. **Reverse Water-Filling, WMSE Rate-Distortion Equivalence, and Multi-Stage Operational
   Successive Refinability under WMSE (Section 4 and Appendix F)**:
   - **Reverse Water-Filling (Figure 6 `\label{fig:def_waterfilling}`, Figure 2
     `\label{fig:sr_equals_single_shot}`, Figures 7–8 `\label{fig:three_sr_waterfilling_1}`)**: Continuity, monotonicity, water-level existence and
     uniqueness, global KKT optimality (both positive and general nonnegative spectra), zero
     rate-penalty multi-stage telescoping, and the three two-component activation regimes:
     `WaterFilling`, `SakrisonEquivalence`.
   - **Theorem 4**:
     - Exact distortion equivalences (both Lebesgue `∫⁻` and Bochner `expectedWMSE`) and
       transformed Gaussian output law $\boldsymbol{\mathsf{Y}} = \boldsymbol{\mathsf{W}}
       \boldsymbol{X}$ with covariance $\boldsymbol{\Sigma}_{\mathsf{y}} = (\sigma_w^2
       \boldsymbol{X}^\top \boldsymbol{X}) \otimes \boldsymbol{I}_{d_{\mathrm{out}}}$:
       `MatrixPullback`, `SakrisonCodebooks`.
     - Exact equality of rate-distortion functions $R_{\mathrm{WMSE}}(D) = R_{\mathrm{MSE}}(D)$ in
       nats and bits (`rateDistortion_wmse_eq_rateDistortion_outputMSE`,
       `rateDistortionBits_wmse_eq_rateDistortionBits_outputMSE`) and closed-form reverse
       water-filling (`rateDistortion_wmse_eq_waterFillRate`,
       `rateDistortionBits_wmse_eq_waterFillRateBase2`) for arbitrary deterministic $\boldsymbol{X}$
       of any shape or rank (without eigenvalue positivity restrictions), plus Moore–Penrose
       pseudoinverse codebook pullback (`PseudoInverse`, `pullbackBlockCode`,
       `expectedDistortion_pullbackBlockCode_le`), square-invertible codebook bijection
       (`blockCodeEquivOfIsUnitDet`, `isOperationalRateBits_wmse_iff_outputMSE_of_isUnit_det`),
       tall and compact-SVD wide pullbacks, and unified packages
       `sakrison_wmse_rate_distortion_equivalence` and
       `sakrison_wmse_rate_distortion_equivalence_square`: `PseudoInverse`, `SakrisonEquivalence`,
       `SakrisonCodebooks`, `WeightedMSESR`.
   - **Theorem 1 and Theorem 5**:
     - Operational `K`-stage and two-stage successive refinability of correlated zero-mean
       multivariate Gaussian vectors under MSE (`multivariateGaussian_isVectorSourceSuccessivelyRefinable`,
       `multivariateGaussian_isGeneralSourceSuccessivelyRefinable`): `GaussianOperationalSR`.
     - Operational `K`-stage and two-stage successive refinability of zero-mean i.i.d. Gaussian
       weight matrices $\boldsymbol{\mathsf{W}}$ under $d_{\mathrm{WMSE}}$ for **arbitrary**
       deterministic $\boldsymbol{X}$ (square, tall, wide, or singular/rank-deficient) on blocks of
       $\boldsymbol{\mathsf{W}}^N$, including simultaneous optimal WMSE and output-MSE guarantees
       for a single embedded block code (`wmse_isSuccessivelyRefinableAcrossChain`,
       `wmse_isVectorSourceSuccessivelyRefinable`, `wmse_isGeneralSourceSuccessivelyRefinable`,
       `wmse_embedded_blockCode_joint_guarantees`), plus non-degenerate concrete witnesses on both
       a $2 \times 2$ non-scalar matrix (`exists_fin_two_operational_wmse_sr_witness`) and a wide
       $2 \times 3$ matrix with zero output covariance eigenvalues
       (`exists_wide_operational_wmse_sr_witness`): `WMSEOperationalSR`.
     - Single-letter multi-stage Gaussian test-channel lifts across square, tall (with orthogonal
       complement Gaussian noise restoring exact `iidGaussianMatrixMeasure` law via
       `TallGaussianLift`), and wide compact-SVD regimes (`wmse_output_gaussian_successively_refinable`,
       `wmse_gaussian_successively_refinable`, `wmse_gaussian_successively_refinable_tall`,
       `wmse_gaussian_successively_refinable_wide`,
       `exists_fin_two_wmse_successive_refinement_witness`): `TallGaussianLift`, `WeightedMSESR`.

Empirical LLM perplexity and zero-shot benchmark tables (Section 6 and Appendices B, D, H.1, I) are
experimental measurements rather than mathematical theorems; the associated loss objectives,
weighting schedules, memory-footprint formulas, and RMS aggregation formula are formalized in
`AQLMPreliminaries`, `StoragePreliminaries`, and `Preliminaries`.

## Section-to-Module Mapping

| Paper Section / Appendix | Labels Covered | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2 (Problem Setting) | `\label{eq:wmse-task}` | `MatrixPreliminaries.lean`, `DiscreteRDPreliminaries.lean`, `Preliminaries.lean` |
| Section 3.2 (Additive Quantization and AQLM) | `\label{sec:additive-aqlm}` | `AQLMPreliminaries.lean` |
| Section 4 (Our Theoretical Contribution) | `\label{section:theoretical_Contribution}`, `\label{fig:sr_equals_single_shot}` | `WaterFilling.lean`, `WeightedMSESR.lean`, `WMSEOperationalSR.lean` |
| Section 5 (Drop-by-Drop Application) & Appendix G | `\label{section:application}`, `\label{alg:full_alg1}` | `AQLMPreliminaries.lean` |
| Section 6 (Method Definitions) & Appendix H.2 | `\label{section:experiments}`, `\label{app:ablation-study}` | `AQLMPreliminaries.lean` |
| Appendix C (AQLM Optimization & Model Size) | `\label{app:AQLM-opt-process}`, `\label{eq:avg_bits}` | `StoragePreliminaries.lean` |
| Appendix E (Theoretical Foundations & Gaussian SR) | `\label{app:theory}`, `\label{thm:gaussian-vector-sr}` | `GaussianSR.lean`, `BallCovering.lean`, `GaussianTailBound.lean`, `ScalarGaussianOperationalSR.lean`, `GaussianOperationalSR.lean` |
| Appendix F.1 (Rate-Distortion Under Weighted MSE) | `\label{app:detailed_theorems}`, `\label{fig:def_waterfilling}` | `WaterFilling.lean`, `MatrixPullback.lean`, `PseudoInverse.lean`, `SakrisonEquivalence.lean`, `SakrisonCodebooks.lean`, `WeightedMSESR.lean` |
| Appendix F.2 (Successive Refinability under WMSE) | `\label{thm:WMSE-SR}`, `\label{fig:three_sr_waterfilling_2}` | `WaterFilling.lean`, `TallGaussianLift.lean`, `WeightedMSESR.lean`, `GaussianOperationalSR.lean`, `WMSEOperationalSR.lean` |
| Appendix I (RMS Cross-Run Standard Deviation) | `\label{app:detailed}` | `Preliminaries.lean` |
