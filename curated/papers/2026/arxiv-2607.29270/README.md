# Iterative Methods for Computing the Moore--Penrose Inverse of Split-Quaternion Matrices (`arXiv:2607.29270`)

Lean 4 (`v4.36.0`) formalization of Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, *Iterative Methods for Computing the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications* (`arXiv:2607.29270`, `main_split_Q_for_proofreading.tex`), declared inside `namespace Papers.arxiv_2607_29270` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

* **Title:** Iterative Methods for Computing the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications
* **Authors:** Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa
* **Copyright:** Copyright © 2026 Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, retained under the source license below.
* **Source:** [`arXiv:2607.29270`](https://arxiv.org/abs/2607.29270) (`https://arxiv.org/abs/2607.29270`, arXiv `math.NA`, 2026-07-31)
* **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties:** Provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice:** This directory (`Papers/arxiv_2607_29270/`, `Papers/arxiv_2607_29270.lean`, and `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint, translating the mathematical definitions, theorems, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Mathematical scope:** Formalizes all definitions, lemmas, propositions, theorems, corollaries, and structural witnesses in Sections 2–5 and Appendix A, together with the algebraic prescribed-spectrum unit-quaternion construction of Example 6.4 (`conjI_mul_self_cos_add_sin_i`, `conjI_mul_self_cos_j_add_sin_k`, `prescribedSpectrumSplitMatrix`, `exampleSplitMatrix_convergence_witness`). Numerical experiments, hardware timings, and floating-point benchmarks in Section 6 (Tables 1–4 and Figures 1–2) are outside the scope of this formalization.
* **Formalization notes:** `None.` (see `## Formalization Notes`).

## Module Structure

* Umbrella module: [`Papers/arxiv_2607_29270.lean`](Papers/arxiv_2607_29270/) (`'Papers.arxiv_2607_29270'`).

| Module | Source section (`main_split_Q_for_proofreading.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`RealRep.lean`](Papers/arxiv_2607_29270/RealRep.lean) | Section 2, Appendix A (`sec:preliminaries`) | `rePart`, `imIPart`, `imJPart`, `imKPart`, `realRep`, `realRepInv`, `realRepLinearEquiv`, `realRep_mul`, `realRep_bijective`, `realRep_submatrix`, `conjITranspose_parts`, `conjTranspose_parts`, `realRep_conjTranspose_ne_transpose_witness`, `matrixFrobNorm_realRep`, `sigmaNorm2_def`, `sigmaRank_def` |
| [`RealMatrixNorms.lean`](Papers/arxiv_2607_29270/RealMatrixNorms.lean) | Section 4.1 background | `l2OpNorm_eq_l2_opNorm`, `matrixFrobNorm_mul_le_l2OpNorm_mul`, `l2OpNorm_mul_of_transpose_mul_eq_one`, `matrixFrobNorm_mul_of_transpose_mul_eq_one`, `IsThinSVD`, `exists_isThinSVD`, `IsThinSVD.pinv_eq`, `IsThinSVD.l2OpNorm_eq`, `IsThinSVD.matrixFrobNorm_sq_eq` |
| [`MoorePenrose.lean`](Papers/arxiv_2607_29270/MoorePenrose.lean) | Section 3, Appendix A (`Sec:MP`) | `IsScalarMoorePenrose`, `scalarPinv`, `toRealMatrixEquiv_scalarPinv`, `existsUnique_isScalarMoorePenrose`, `scalarPinv_one_add_j`, `Matrix.IsSplitQuatMoorePenrose`, `Matrix.splitQuatPinv`, `splitQuatPinv_eq_realRepInv_pinv`, `realRep_splitQuatPinv`, `direct_realRep_pinv_formula`, `existsUnique_isSplitQuatMoorePenrose`, `splitQuatPinv_smul`, `splitQuatPinv_unitary_mul_mul_unitary`, `exists_splitQuaternion_svd`, `splitQuatPinv_eq_of_svd`, `tendsto_realRepInv_splitQuatPinv` |
| [`RealNewtonSchulz.lean`](Papers/arxiv_2607_29270/RealNewtonSchulz.lean) | Sections 4.1–4.2, 4.4 (`Sec:pro`) | `benIsraelIter_eq_thinSVD`, `left_projector_residual_eq`, `right_projector_residual_eq`, `projector_residual_opNorm_eq`, `tendsto_matrixFrobNorm_benIsraelIter_sub_pinv`, `tikhonov_transpose_mul_eq_mul_transpose`, `tendsto_tikhonov_pinv`, `benIsraelIter_error_recurrence`, `benIsraelIter_error_quadratic_frob_bound`, `benIsraelIter_error_eq_pinv_residual_pinv`, `benIsraelIter_error_frob_le_residual`, `benIsraelIter_rel_error_frob_le`, `scaling_admissible_of_ge_opNorm_sq`, `frobenius_optimal_scaling_minimizer`, `frobenius_optimal_scaling_not_always_admissible_witness`, `minimax_scaling_minimizer`, `extrapolation_error_exact`, `extrapolation_error_worsens` |
| [`PolyInit.lean`](Papers/arxiv_2607_29270/PolyInit.lean) | Section 4.5, part 1 (`subsec:souriau-poly-init`) | `nsIter`, `one_sub_mul_nsIter`, `one_sub_nsIter_mul`, `souriau_identity`, `souriau_inverse`, `souriau_inverse_eq_cayleyHamiltonInvPoly`, `lsGram_vectorized_norm_sq_eq`, `lsGram_objective_spectral`, `lsGram_deg_zero_minimizer`, `lsGram_fitted_unique`, `polyInit_column_opNorm_eq`, `polyInit_column_convergence`, `polyInit_row_opNorm_eq`, `polyInit_row_convergence`, `polyInit_iteration_count_bound`, `polyInit_iteration_count_bound_ceil`, `lsGram_deg_zero_counterexample` |
| [`ChebyshevFallback.lean`](Papers/arxiv_2607_29270/ChebyshevFallback.lean) | Section 4.5, part 2 | `chebyshevInvPoly_def`, `X_mul_chebyshevInvPoly`, `natDegree_chebyshevInvPoly_le`, `abs_one_sub_mul_chebyshevInvPoly_le`, `abs_one_sub_mul_chebyshevInvPoly_one`, `chebyshev_contraction_factor_of_cond`, `normalized_gram_eigenvalues_mem_Icc`, `cond_transpose_mul_self_eq_sq`, `neumannInvPoly_def`, `abs_one_sub_mul_neumannInvPoly_le` |
| [`SplitNewtonSchulz.lean`](Papers/arxiv_2607_29270/SplitNewtonSchulz.lean) | Sections 4.2–4.3 | `sigmaNorm2_splitQuatPinv`, `splitQuatFrobNorm_sub_splitQuatPinv`, `embeddedSplitIter`, `embeddedSplitIter_error_quadratic_frob_bound`, `tendsto_frobNorm_embeddedSplitIter`, `benIsraelStep_eq_two_smul_sub_split`, `realRep_benIsraelStep`, `benIsraelStep_splitQuatPinv`, `splitQuatBenIsraelIter_eq_embeddedSplitIter`, `tendsto_frobNorm_splitQuatBenIsraelIter`, `splitQuatBenIsraelIter_error_recurrence`, `splitQuatBenIsraelIter_error_quadratic_frob_bound`, `splitQuatBenIsraelIter_error_eq_splitQuatPinv_residual`, `splitQuatBenIsraelIter_error_frob_le_residual`, `penroseRes1_eq_div`–`penroseRes4_eq_div`, `splitQuatBenIsraelIter_rel_error_frob_le` |
| [`SplitPolyInit.lean`](Papers/arxiv_2607_29270/SplitPolyInit.lean) | Section 4.5, Example 6.4 | `realRep_conjITranspose_mul_self`, `splitPolyInitCol`, `splitPolyInitRow`, `nativeSplitNsIter`, `splitQuatBenIsraelIter_eq_nativeSplitNsIter`, `tendsto_frobNorm_nativeSplitNsIter_polyInitCol`, `tendsto_frobNorm_nativeSplitNsIter_polyInitRow`, `safePolyOrFallbackInit`, `tendsto_frobNorm_safePolyOrFallbackInit`, `conjI_mul_self_cos_add_sin_i`, `conjI_mul_self_cos_j_add_sin_k`, `prescribedSpectrumSplitMatrix`, `exampleSplitMatrix_convergence_witness` |
| [`CUR.lean`](Papers/arxiv_2607_29270/CUR.lean) | Sections 5.1–5.2 (`sec:cur`) | `sigmaColSpace`, `sigmaRowSpace`, `sigmaColSpace_le_submatrix_iff_sigmaRank_eq`, `sigmaRowSpace_le_submatrix_iff_sigmaRank_eq`, `curOptimalMiddle`, `curOptimalMiddle_submatrix_eq_splitQuatCurCore`, `cur_pythagorean`, `cur_optimal_middle_min`, `cur_optimal_middle_unique`, `exists_cur_optimal_middle_nonunique`, `cur_exact_of_sigmaSpace_le`, `cur_exact_of_sigmaRank_submatrix` |
| [`CrossApprox.lean`](Papers/arxiv_2607_29270/CrossApprox.lean) | Sections 5.3–5.4 | `pinv_mul_of_full_rank`, `splitQuatPinv_cross_eq_optimal_middle`, `exact_cross_approximation`, `exact_splitQuatCurApprox`, `mul_splitQuatPinv_of_isUnit_realRep`, `splitQuatPinv_mul_of_isUnit_realRep`, `split_cur_algorithm_cases`, `exists_cross_ne_curOptimalMiddle_of_sigmaRank_lt`, `exact_cross_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_29270'
lake exe axioms --module 'Papers.arxiv_2607_29270'
```
