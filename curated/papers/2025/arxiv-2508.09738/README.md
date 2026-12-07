# Fast and Simple Multiclass Data Segmentation (`arXiv:2508.09738`)

Lean 4 formalization of the mathematical definitions, algorithms, propositions, lemmas, theorems,
corollaries, and appendix proofs of `arXiv:2508.09738` inside `namespace Papers.arxiv_2508_09738`,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Fast and Simple Multiclass Data Segmentation: An Eigendecomposition and Projection-Free Approach*
- **Authors**: Chiara Faccio, Margherita Porcelli, Francesco Rinaldi, Martin Stoll
- **Source**: `arXiv:2508.09738` (https://arxiv.org/abs/2508.09738; DOI: https://doi.org/10.1137/25m1787719)

None.

## Source & Attribution

- **Title**: *Fast and Simple Multiclass Data Segmentation: An Eigendecomposition and Projection-Free Approach*
- **Author(s)**: Chiara Faccio, Margherita Porcelli, Francesco Rinaldi, Martin Stoll
- **Copyright**: Copyright © 2026 Chiara Faccio, Margherita Porcelli, Francesco Rinaldi, Martin Stoll (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09738 (`arXiv:2508.09738`); DOI: https://doi.org/10.1137/25m1787719; *SIAM Journal on Mathematics of Data Science* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers Sections 1–4 and Appendices A–F of `arXiv:2508.09738`, including weighted graph Laplacians and `[0, 2]` spectral bounds, multiclass simplex and binary assignment geometry, the Ginzburg–Landau and quadratic-penalty multiclass segmentation energies, Fréchet Riesz gradients and Lipschitz continuity, small-penalty continuous-to-binary local/global equivalence, convexity splitting (CS) and Merriman–Bence–Osher (MBO) reference schemes with spectral Galerkin reductions and sorting-based Euclidean simplex projection, Frank–Wolfe and Greedy Frank–Wolfe linear minimization oracles, nonconvex `O(T^{-1/2})` convergence and `O(\mathrm{tol}^{-2})` complexity, Armijo backtracking step bounds, One-Shot Frank–Wolfe (OSFW) single-step convergence, and a concrete 3-node, 3-class semi-supervised Gaussian-graph benchmark inhabiting all theorem hypotheses jointly.
- **Non-theorem empirical boundary**: Section 5 of `arXiv:2508.09738` reports numerical experiments, dataset benchmarks, image-segmentation visualizations, and empirical runtime comparisons rather than mathematical theorems, and is therefore outside formal theorem-proving scope.

## Shared Upstream Carriers Reused

- **Probability simplex & Euclidean simplex projection**: `Optimization.stdSimplex` and `Optimization.projSimplex` (`PaperLib.Optimization.FirstOrder.SemismoothSimplex`).
- **Strict & isolated constrained local minimizers**: `Optimization.IsStrictLocalMinOn` and `Optimization.IsIsolatedLocalMinOn` (`PaperLib.Optimization.NonlinearProgramming.SecondOrder`).
- **Armijo sufficient decrease**: `Optimization.SatisfiesArmijo` (`PaperLib.Optimization.FirstOrder.WolfeLineSearch`).
- **Hermitian spectral bounds & singular values**: `Matrix.IsHermitian.maxEigenvalue` (`PaperLib.Analysis.Matrix.HermitianInverse`), `Matrix.maxSingularValue` and `Matrix.rowVec` (`PaperLib.LinearAlgebra.TensorUnfolding.MatrixSpectral`), and `TauCeti.Analysis.Matrix.Eigenvalues`.
- **Frobenius inner-product calculus**: `Matrix V κ ℝ` equipped with `Matrix.Norms.Frobenius` (`‖U‖`, `⟪A, B⟫_ℝ`) and Mathlib's Riesz Fréchet gradient (`HasGradientAt`, `∇`).

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2508_09738.lean` | Top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2508_09738`. |
| `Papers/arxiv_2508_09738/GraphLaplacian.lean` | Gaussian similarity weights, combinatorial (`L`), symmetric normalized (`L_s`), and random-walk (`L_w`) Laplacians, `[0, 2]` spectrum of `L_s`, Frobenius operator bounds, `feasibleSet` (`Σ`), `binaryFeasibleSet` (`Σ̄`), extreme points, convex hull, and Frobenius diameter `√(2 |V|)`. |
| `Papers/arxiv_2508_09738/SegmentationModel.lean` | Semi-supervised fidelity matrix `D_ω`, `ginzburgLandauEnergy`, `quadPenalty`, `penalizedEnergy` (`E`), `binaryEnergy` (`Ē`), Fréchet Riesz gradients, gradient Lipschitz constant `L̄ = λ_{\max}(L_s) + 2/ε + d_ω^{\max}`, and strict concavity on `Σ` when `ε < 2 / λ_{\max}(L_s + D_ω)`. |
| `Papers/arxiv_2508_09738/BinaryEquivalence.lean` | Existence of continuous and binary global minimizers, strict local binary optimality (`Optimization.IsStrictLocalMinOn`) of all local minimizers of `E` on `Σ` in the small-penalty regime, and equality of global minimizer sets and optimal values of `E` on `Σ` and `Ē` on `Σ̄`. |
| `Papers/arxiv_2508_09738/ReferencePdeSchemes.lean` | Section 3 reference PDE schemes: convexity splitting `E_{\mathrm{GL}} = E_1 - E_2`, multi-well force matrix `T(U)`, full-space and Galerkin-reduced CS and MBO updates, closest-vertex simplex thresholding, row-wise `Optimization.projSimplex`, and sorting-based Algorithm 1 (`projsplxVec`) proved equal to `Optimization.projSimplex`. |
| `Papers/arxiv_2508_09738/FrankWolfeOracles.lean` | Row-decoupled `lmoSet`, Frank–Wolfe gap `fwGap`, `IsStationaryOnSigma`, support-restricted `supportSimplex` and `glmoSet`, FW/GFW sequences, `(k + 1)`-atom convex-hull representation, warm-start binary-row invariance, sparse neighbor gradient locality, and exact `GLMO = LMO` equivalence below `ε̃ = 1 / (K (ρ^{\max} + d_ω^{\max}))`. |
| `Papers/arxiv_2508_09738/GreedyFrankWolfe.lean` | Nonconvex GFW `O(T^{-1/2})` minimum stationarity-gap bound and `O(\mathrm{tol}^{-2})` complexity, Armijo backtracking contraction factor `ρ = γ \min\{1, 2δ(1 - γ)\}`, nonstationary step-size lower bounds, `Optimization.SatisfiesArmijo` bridge, and end-to-end Armijo-GFW convergence. |
| `Papers/arxiv_2508_09738/OneShotFrankWolfe.lean` | One-Shot Frank–Wolfe (`IsOsfwOutput`), small-penalty unit step-size optimality (`α = 1`), one-step stationarity and strict local binary optimality when `0 < ε < \min(\bar{ε}, ε̃)`, and joint hypothesis inhabitation on a concrete 3-node, 3-class Gaussian similarity graph. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2508_09738`) |
|:--- |:--- |
| Section 1 (lines 122–136): Gaussian weights, `L`, `L_s`, `L_w`, `[0, 2]` spectrum | `gaussianWeightMatrix`, `combLaplacian`, `symNormLaplacian`, `rwLaplacian`, `posSemidef_symNormLaplacian`, `eigenvalues₀_symNormLaplacian_nonneg`, `eigenvalues₀_symNormLaplacian_le_two`, `rwLaplacian_eq_similarity_symNormLaplacian` |
| Section 2 (`\label{fs}`, `\label{gl_vv}`–`\label{binary_form}`): `Σ`, `Σ̄`, `E_{\mathrm{GL}}`, `P`, `E`, `Ē`, `∇ E` | `feasibleSet`, `binaryFeasibleSet`, `extremePoints_feasibleSet`, `feasibleSet_eq_convexHull_binaryFeasibleSet`, `ginzburgLandauEnergy`, `quadPenalty`, `penalizedEnergy`, `binaryEnergy`, `hasGradientAt_penalizedEnergy`, `gradient_penalizedEnergy` |
| Proposition 2.1 (`\label{pr:diam}`, Appendix A): `\mathrm{diam}(Σ) = √(2n)` | `isGreatest_frobenius_norm_sub_feasibleSet`, `diam_feasibleSet`, `diam_feasibleSet_fin` |
| Proposition 2.2 (`\label{pr:LCG}`, Appendix B): `L̄`-Lipschitz continuity of `∇ E` | `gradLipschitzBound`, `norm_gradient_penalizedEnergy_sub_le`, `lipschitzWith_gradient_penalizedEnergy` |
| Theorem 2.3 (`\label{th:equivalence}`, Appendix C): strict binary local minimizers & global equivalence | `strictConcaveOn_feasibleSet_penalizedEnergy`, `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn`, `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn_div`, `setOf_isMinOn_penalizedEnergy_eq_setOf_isMinOn_binaryEnergy`, `setOf_isMinOn_penalizedEnergy_eq_div`, `sInf_penalizedEnergy_eq_sInf_binaryEnergy` |
| Section 3: CS, MBO & `projsplx` | `ginzburgLandauEnergy_eq_csConvexPart_sub_csConcavePart`, `convexOn_univ_csConvexPart`, `existsUnique_csFullStep`, `csFullStep_galerkin_eq_csSpectralStep`, `existsUnique_mboDiffusionStep`, `mboDiffusionStep_galerkin_eq_mboSpectralHalfStep`, `isClosestSimplexVertex_iff_ge`, `projSimplexRows`, `projsplxVec`, `toLp_projsplxVec_eq_projSimplex` |
| Section 4A: LMO, GLMO, warm-start & sparse locality | `lmoSet`, `fwGap`, `IsStationaryOnSigma`, `supportSimplex`, `glmoSet`, `fwSequence_mem_convexHull_atoms`, `gfwSequence_row_eq_of_mem_binarySimplex`, `gradient_penalizedEnergy_apply_eq_sum_adj`, `gfwPenaltyThreshold`, `glmoSet_eq_lmoSet`, `glmoSet_eq_lmoSet_of_lt_threshold` |
| Theorem 4.1 (`\label{th:nonconvb}`, Appendix D): `O(T^{-1/2})` GFW convergence & `O(\mathrm{tol}^{-2})` complexity | `gfw_minGap_le`, `IsGfwSequence.gfw_minGap_le`, `gfw_minGap_le_of_lt_threshold`, `gfw_minGap_lt_of_iter_bound` |
| Lemma 4.2 (`\label{nonstationary}`, Appendix E): Armijo step bounds & Armijo-GFW convergence | `armijoRho`, `IsArmijoStep`, `IsArmijoStep.satisfiesArmijo`, `exists_isArmijoStep_of_pos_gap`, `armijoStep_ge_and_descent`, `armijo_gfw_minGap_le`, `armijo_gfw_minGap_le_of_lt_threshold` |
| Algorithm 4 & Corollary 4.3 (`\label{alg:FW3}`, Appendix F): OSFW 1-step stationarity | `IsOsfwOutput`, `isArmijoStep_one_of_small_penalty`, `osfw_strict_descent_of_ne`, `osfw_exact_lineSearch_eq_one`, `osfw_stationary_in_one_step`, `osfw_stationary_in_one_step_of_lt_min`, `osfw_stationary_in_one_step_of_lt_min_div`, `benchmark_joint_hypotheses_inhabited` |
