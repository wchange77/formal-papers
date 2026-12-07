# Wavelet-Based Multilevel Framework for $\ell_1$-Regularized Image Deblurring (`arxiv-2608.17123`)

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Danyh Tolah, Malena I. Español, and Misha E. Kilmer,
> *Wavelet-based multilevel framework for $\ell_1$-regularized image deblurring*,
> arXiv math.NA (2026),
> [`arXiv:2608.17123`](https://arxiv.org/abs/2608.17123)
> (`main.tex`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Wavelet-based multilevel framework for $\ell_1$-regularized image deblurring*
- **Author(s)**: Danyh Tolah, Malena I. Español, Misha E. Kilmer
- **Copyright**: Copyright © 2026 Danyh Tolah, Malena I. Español, Misha E. Kilmer (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2608.17123](https://arxiv.org/abs/2608.17123) (`arXiv:2608.17123`); arXiv math.NA (2026)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_17123.lean` and `Papers/arxiv_2608_17123/**/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint: mathematical definitions, iterative solvers, GCV and LSQR formulations, wavelet transfer operators, multilevel V-cycles, quality metrics, and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Build and Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_17123'
lake exe axioms --module 'Papers.arxiv_2608_17123'
```

All Lean files declare `module`, place all paper definitions, theorems, and instances inside `namespace Papers.arxiv_2608_17123`, compile with zero `sorry`s and zero warnings (`warningAsError = true`), and pass the repository source-option, static-quality, and statement-alignment checks.

## Mathematical Scope & Module Inventory

`main.tex` introduces a unified wavelet-based multilevel V-cycle framework for $\ell_1$-regularized image deblurring embedding Iteratively Reweighted Least Squares (IRLS), Majorization-Minimization (MM), and Split Bregman (SB) with automatic Generalized Cross Validation (GCV) parameter selection, LSQR inner solves, and two interlevel information transfer strategies (Approach X for coarse-solution prolongation and Approach D for blockwise auxiliary-iterate transfer) under Haar (HWT) and Daubechies 4-tap (DWT / Db4) wavelets.

- **Scope boundary**: All mathematical models, variational objectives, iterative algorithms, quadratic majorization and monotone descent theorems, soft-thresholding and Split Bregman KKT global optimality theorems, shifted Tikhonov normal equations, GCV denominator positivity, augmented least-squares equivalences, Golub–Kahan / LSQR Krylov subspace optimality, Haar and Db4 filter orthogonality and vanishing-moment properties, 1D/2D wavelet and blockwise auxiliary transfer operators, recursive V-cycle (`MGM`), Gaussian Toeplitz blur operators, RRE and SSIM metric bounds, and intended-domain $4 \times 4$ and $8 \times 8$ witnesses are formalized in Lean. Empirical MATLAB experiments and timings on the $64 \times 64$ Voronoi and $128 \times 128$ QR code images in Section 5 (Figures 1–10 and Tables 1–4) are outside Lean's kernel; instead, the exact operators, solvers, metrics, and multi-level edge-image witnesses are verified symbolically.

| Module | Source correspondence (`main.tex`) | Key formalizations |
|:--- |:--- |:--- |
| [`IterativeSolvers.lean`](Papers/arxiv_2608_17123/IterativeSolvers.lean) | Secs. 1–2 (`\label{eq:original}`, lines 219–371) | `l2NormSq`, `l2Norm`, `l1Norm`, `DeblurringProblem`, `l1Objective`, `genericSubObjective`, `relChange`, `irlsWeight`, `irlsObjective`, `irls_weighted_norm_sq_eq`, `irls_weighted_norm_sq_self_eq_l1`, `irlsStep`, `irlsRun`, `mmShift`, `mmObjective`, `smoothedL1`, `mmSmoothedObjective`, `mmSurrogate`, `mmSurrogate_self`, `mmSurrogate_ge`, `mmSurrogate_eq_iff`, `mmStep_descent`, `mmParamAt`, `mmRun`, `shrinkScalar`, `shrinkVec`, `shrinkScalar_prox_identity`, `sbDUpdate_isUniqueMin`, `sbXObjective`, `sbDUpdate`, `sbGUpdate`, `sbParamAt`, `sbStep`, `sbRun`, `sbFixedPoint_kkt`, `sbFixedPoint_isMin_constrained`. |
| [`GCVAndLSQR.lean`](Papers/arxiv_2608_17123/GCVAndLSQR.lean) | Sec. 3 (`\label{sec:LSQR}`, lines 373–415) | `regGramMatrix`, `regDataSharp`, `regShiftSharp`, `regSubproblemSol`, `regGramMatrix_posDef`, `regGramMatrix_mulVec_regSubproblemSol`, `subproblemObjective_excess_eq`, `regSubproblemSol_isMin`, `gcvResolutionMatrix`, `gcvDenom`, `gcvFunctional`, `card_sub_trace_gcvResolutionMatrix_eq`, `trace_gcvResolutionMatrix_lt_card`, `gcvDenom_pos`, `augmentedMatrix`, `augmentedRhs`, `augmentedMatrix_mulVec`, `augmentedMatrix_transpose_mulVec`, `augmentedLeastSquares_eq`, `lsqrLeftBasis`, `lsqrBidiag`, `lsqrLeftBasis_orthonormal`, `lsqr_bidiag_factorization`, `lsqr_residual_eq_bidiag_residual`, `lsqr_subspace_min_iff`. |
| [`WaveletMultilevel.lean`](Papers/arxiv_2608_17123/WaveletMultilevel.lean) | Sec. 4 (`\label{sec:multilevel}`, lines 416–567) | `WaveletFamily`, `OrthogonalWaveletFilter`, `haarCoeffs`, `db4Coeffs`, `haarFilter`, `db4Filter`, `qmfHighPass`, `db4_vanishing_moments`, `waveletAnalysis1D`, `waveletProlong1D`, `waveletAnalysis1D_mul_prolong1D`, `waveletProlong2D`, `waveletRestrict2D`, `waveletRestrict2D_mul_prolong2D`, `approachX_vec_eq_prolong2D_mulVec`, `haar_coarsen_isToeplitz`, `discreteGrad2D`, `discreteGrad2D_mulVec_eq_zero_iff_const`, `rectWaveletProlong1D`, `auxTransferOp`, `auxTransferOp_matrix_form`, `auxTransferOp_sb_sub`, `auxTransferOp_haar_pos`, `TransferStrategy`, `MultilevelStrategy`, `MultilevelVariant`, `coarseOperator`, `coarseRhs`, `coarseOperator_isSymm`, `coarseOperator_posDef`, `coarseOperator_variational_eq`, `levelOperator`, `levelRhs`, `mgmVCycle`, `mgmVCycle_base`, `mgmVCycle_step_strategyX`, `mgmVCycle_step_strategyD`, `two_level_four_by_four_witness`. |
| [`DeblurringMetricsAndWitnesses.lean`](Papers/arxiv_2608_17123/DeblurringMetricsAndWitnesses.lean) | Sec. 3 specializations (lines 401–411) & Sec. 5 (`\label{sec:num}`, lines 569–601) | `irlsAugmentedMatrix`, `irlsAugmentedRhs`, `irlsAugmented_eq`, `mmAugmentedMatrix`, `mmAugmentedRhs`, `mmAugmented_eq`, `sbAugmentedMatrix`, `sbAugmentedRhs`, `sbAugmented_eq`, `gaussianKernel1D`, `gaussianToeplitz1D`, `gaussianBlur2D`, `gaussianToeplitz1D_isToeplitz`, `gaussianToeplitz1D_isSymm`, `gaussianToeplitz1D_isBanded`, `disjoint_ker_gaussianBlur2D_discreteGrad2D`, `posDef_regGramMatrix_gaussianBlur2D`, `gcvDenom_pos_gaussianBlur2D`, `haar_coarsen_gaussianBlur2D`, `relativeReconstructionError`, `relativeReconstructionError_triangle`, `relativeReconstructionError_smul`, `windowSSIM`, `weightedMean`, `weightedVar`, `weightedCov`, `imageSSIM`, `windowSSIM_symm`, `imageSSIM_symm`, `imageSSIM_self`, `abs_windowSSIM_le_one`, `abs_imageSSIM_le_one`, `exists_intendedDomain_multilevel_witness`. |

## Reusable Mathematical Infrastructure Used

* `PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian` (`Matrix.neumannDiffMatrix`, `Matrix.neumannDiffMatrix_mulVec`, `Matrix.neumannLaplacian1D`, `Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff`, `Matrix.neumannLaplacian1D_mulVec_eq_zero_iff_const`)
* `PaperLib.LinearAlgebra.Matrix.Kronecker` (`Matrix.kronecker_mulVec_vec`, `Matrix.transpose_kronecker`)
* `PaperLib.Analysis.Toeplitz.Basic` (`Matrix.IsToeplitz`, `Matrix.isToeplitz_iff`, `Matrix.IsBanded`, `Matrix.isBanded_iff`)
* `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan` (`Matrix.lowerBidiag`, `Matrix.IsLowerBidiagonal`, `Matrix.isLowerBidiagonal_lowerBidiag`, `Matrix.IsGolubKahanBidiag`)
