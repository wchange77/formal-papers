# Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior

## Source & Attribution

- **Title**: *Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior*
- **Author(s)**: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin T. Tong
- **Copyright**: Copyright © 2025 Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin T. Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09810 (`arXiv:2409.09810`); DOI: https://doi.org/10.1137/24m1694781; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 formalization of every compiled mathematical definition, lemma, proposition, theorem, and algorithm in `final.tex` (Sections 1–5 and Appendix A), together with concrete counterexamples and sharp repairs for minor source gaps noted in `## Formalization Notes`, and a joint `6 × 6` (`m = 3, r = 1, b = 4`) 2D PSF deblurring non-vacuity witness.

## Module Architecture

- `Papers/arxiv-2409.09810.lean`: Root export module importing all 20 package modules.
- `Papers/arxiv-2409.09810/BlockPartition.lean`: Square `m × m` block partition `blockPixelEquiv`, block extraction `imageBlock`, zero-padded embedding `embedImageBlock`, single-block replacement `updateImageBlock`, and matrix blocks `matrixBlock`.
- `Papers/arxiv-2409.09810/FiniteDifferences.lean`: Zero-boundary 1D/2D forward finite-difference matrices (`finDiff1D`, `vertDiff`, `horizDiff`), pixelwise `pixelDiffCLM`/`pixelDiffVec`, Poincaré coercivity, bottom-right corner rank-1 characterization `IsBottomRightCorner`, and unimodular shear `nonCornerShearMatrix`.
- `Papers/arxiv-2409.09810/GridLocality.lean`: Grid adjacency (`AreGridNeighbors`), Chebyshev neighborhoods (`IsWithinChebyshevRadius`), active-pixel counts (`blockActivePixels`, `≤ (m+2)²`, off-diagonal overlap sum `≤ 8m`), `HasPSFLocality`, `HasMooreBlockSparsity`, and `IsBlockDiagDominant` (Definition 1).
- `Papers/arxiv-2409.09810/Posterior.lean`: Discrete isotropic TV (`discreteTV`), Gaussian likelihood (`likelihoodPotential`), TV prior (`tvPriorPotential`), smoothed TV (`smoothedTVPotential`), posterior `posteriorMeasure` (`π`) and smoothed posterior `smoothedPosteriorMeasure` (`π_ε`), block marginals, moments, and `HasFiniteMoment 1`.
- `Papers/arxiv-2409.09810/WholeSpaceIBP.lean`: Whole-space Euclidean divergence vanishing, Boltzmann Stein integration by parts, bounded-gradient uniqueness, and the 1D unbounded-gradient non-uniqueness counterexample (`steinHomogeneous1DCounterexample_spec`).
- `Papers/arxiv-2409.09810/BlockedMALA.lean`: Single-block and full-sweep MLwG transition kernels (`mlwgBlockKernel`, `mlwgListKernel`, `mlwgCycleKernel`), noise-stream step maps, exact bridges to `ProbabilityTheory.mhAcceptProb` and `ProbabilityTheory.malaBoltzmannKernel`, reversibility, and stationarity (Algorithm 1).
- `Papers/arxiv-2409.09810/SmoothedTVCalculus.lean`: Composite potentials (`posteriorPotential`, `smoothedPosteriorPotential`), 2D smoothing kernel `smoothNormKernel`, `ContDiff ℝ ⊤` smoothness, a.e. gradient `tvPriorAEGrad`, and blockwise drift discrepancy (Appendix A.1).
- `Papers/arxiv-2409.09810/SmoothedTVHessian.lean`: Block Hessians (`hessianBlock`), Moore sparsity, `8 m δ / √ε` off-diagonal bounds, `32 m δ / √ε` row-sum bounds, and global/conditional 3rd/4th Fréchet derivative bounds (Appendix A.2).
- `Papers/arxiv-2409.09810/BlockDominance.lean`: Uniform block-diagonal Hessian dominance (`HasUniformBlockHessianDominance`), quadratic coercivity, linear gradient growth, and Cantor-diagonal global `C²` precompactness.
- `Papers/arxiv-2409.09810/DiscreteULAContraction.lean`: Euler–ULA semigroup (`ulaMap`, `ulaOp`), Gaussian differentiation up to order `3`, blockwise `ℓ₁` contraction, and `D²`/`D³` propagation.
- `Papers/arxiv-2409.09810/DiscreteULAResolvent.lean`: Smooth-RHS existence and block-`ℓ₁` gradient bound via the discrete ULA resolvent (`exists_smooth_stein_poisson_solution_of_block_dominance`).
- `Papers/arxiv-2409.09810/EllipticStein.lean`: Global `C²` existence, bounded-gradient uniqueness, and Boltzmann–Stein duality (`exists_stein_poisson_solution_of_block_dominance`, `abs_integral_block_lipschitz_le_inv_mul_max_block_grad_diff`).
- `Papers/arxiv-2409.09810/InverseMoment.lean`: Corner-pixel divergence refutation (`not_integrable_inv_norm_pixelDiffVec_of_isBottomRightCorner`, `exists_inv_norm_pixelDiffVec_lintegral_top_two_two`), unboundedness without `CA` (`exists_unbounded_inv_norm_pixelDiffVec_interior`), sharp repaired Lemma A.2 for non-corner pixels (`exists_integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner`), and universal `O(√ε)` discrepancy bound for all pixels (`integral_one_sub_norm_div_sqrt_le`).
- `Papers/arxiv-2409.09810/AcceptanceRate.lean`: Exact MALA trapezoidal log-acceptance identity (`mlwgLogAcceptRatio_eq_sub_add_sq_diff`) and Proposition 4.1 (`exists_expected_acceptProb_ge_one_sub_mul_sqrt`).
- `Papers/arxiv-2409.09810/GaussSeidelCoupling.lean`: Finite-dimensional Gauss–Seidel `ℓ₂` contraction lemma (`gaussSeidel_ell2_contraction`), uniform-step coupling inequality (`integral_uniform_mlwgBlockStep_sub_le`), and coupled list laws (`coupledListLaw_nodup_gaussSeidel`).
- `Papers/arxiv-2409.09810/AcceptanceConvergence.lean`: Proposition 4.2 synchronous-coupling geometric contraction and stationary convergence (`exists_tau_zero_synchronous_coupling_contraction`, `exists_tau_zero_mlwg_stationary_convergence`), plus sharpness counterexamples (`exists_isBlockDiagDominant_not_mooreBlockSparsity`, `exists_isBlockDiagDominant_violates_hessian_dominance_of_small_lam`).
- `Papers/arxiv-2409.09810/LocalPotentials.lean`: Maximal clique factorization (`cliquePotential`), PSF stencil (`psfMatrix`), single-pixel and blockwise conditional locality (`lem_cond_one_pixel`, `red_cond_blocks`, Lemma 5.1), local block likelihood and prior (`localBlockLikelihood`, `localBlockPrior`), missing-`δ` counterexample (`exists_localBlockPriorGradPaper_ne_gradient`) and repaired `localBlockPriorGrad`, and single-block local/global kernel equivalence (`mlwgBlockKernel_smoothedPosterior_eq_local`).
- `Papers/arxiv-2409.09810/ParallelSchedule.lean`: Four-color parity schedule (`colorBlockSet`, `fourColorOrder`), cardinality bound `⌊n / (2m)⌋² ≤ |𝒰_c|` (`card_colorBlockSet_ge`, Section 5.3), kernel commutation (`mlwgBlockKernel_comp_comm_of_same_color`), and full equivalence and invariance of Local & Parallel MLwG (`localParallelMLwGCycleKernel_eq_mlwgListKernel_fourColor`, `invariant_localParallelMLwGCycleKernel`, Algorithm 2).
- `Papers/arxiv-2409.09810/ApproximationError.lean`: Specialization of Lemma A.1 to `smoothedPosteriorPotential` (`exists_stein_poisson_solution_smoothedPosterior`) and Theorem 3.1 (`wasserstein_one_blockMarginal_le_explicit`, `wasserstein_one_blockMarginal_le_mul_eps`).
- `Papers/arxiv-2409.09810/JointWitness.lean`: Concrete `6 × 6` (`m = 3`, `r = 1`, `b = 4`) 2D PSF deblurring witness (`exists_joint_deblurring_six_by_six_witness`) jointly satisfying all theorem hypotheses.

## Statement Mapping

| Paper Reference (`final.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2409_09810.*`) |
|---|---|
| `eq:TV`, `eq:D_def` (L270–292) | `finDiff1D`, `vertDiff`, `horizDiff`, `discreteTV` |
| `eq:like`, `eq:TV_prior`, `eq:pos` (L302–319) | `likelihoodPotential`, `tvPriorPotential`, `posteriorDensity`, `posteriorMeasure` |
| `eq:ac_rate`, `eq:MALA_prop_dens`, `eq:MALA_proposal`, `alg:MLwG` (L358–399) | `mlwgProposal`, `mlwgLogAcceptRatio`, `mlwgAcceptProb`, `mlwgBlockKernel`, `mlwgCycleKernel`, `invariant_pow_mlwgCycleKernel` |
| `eq:approxTV`, `eq:smooth_pos_expl` (L409–416) | `smoothedTVPotential`, `smoothedPosteriorDensity`, `smoothedPosteriorMeasure` |
| `def:local` (L428–437) | `IsBlockDiagDominant` |
| `thm:TV_ApproxErr` (L443–455) | `wasserstein_one_blockMarginal_le_explicit`, `wasserstein_one_blockMarginal_le_mul_eps` |
| `prop:ac_rate_bound` (L467–477) | `exists_expected_acceptProb_ge_one_sub_mul_sqrt` |
| `prop:conv` (L484–492) | `exists_tau_zero_synchronous_coupling_contraction`, `exists_tau_zero_mlwg_stationary_convergence` |
| `eq:clique_pots`, `eq:max_clique_mat` (L512–518, L1206–1211) | `cliquePotential`, `sum_cliquePotential_eq_smoothedPosteriorPotential`, `cliquePotentialPSF` |
| `lem:cond_one_pixel`, `eq:cond_pixel`, `eq:red_cond_blocks` (L521–545) | `lem_cond_one_pixel`, `red_cond_blocks` |
| `eq:block_like_0`–`eq:block_like_grad` (L583–600) | `localBlockLikelihood`, `localBlockLikelihoodGrad`, `localBlockLikelihoodGrad_eq_gradient` |
| `eq:block_pr`–`eq:block_pr_grad` (L622–634) | `localBlockPrior`, `localBlockPriorGradPaper`, `localBlockPriorGrad`, `exists_localBlockPriorGradPaper_ne_gradient`, `localBlockPriorGrad_eq_gradient` |
| `eq:num_par_upd`, `alg:loc_TV` (L652–681) | `card_colorBlockSet_ge`, `localParallelMLwGCycleKernel_eq_mlwgListKernel_fourColor`, `invariant_localParallelMLwGCycleKernel` |
| `lem:PoisGrad`, `eq:PoisEqn`, `eq:PoisGrad` (L969–970, L1034–1039) | `exists_stein_poisson_solution_smoothedPosterior`, `stein_poisson_unique_up_to_const_smoothedPosterior` |
| `lem:Inv_Ctrl` (L1135–1196) | `not_integrable_inv_norm_pixelDiffVec_of_isBottomRightCorner` (corner counterexample), `exists_integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner` (sharp non-corner repair), `integral_one_sub_norm_div_sqrt_le` (universal `O(√ε)` discrepancy) |

## Formalization Notes

1. **Explicit structural hypotheses in Theorem 3.1 and Proposition 4.2 (`arXiv:2409.09810`)**:
   In the Lean formalization, Theorem 3.1 (`wasserstein_one_blockMarginal_le_mul_eps` and `wasserstein_one_blockMarginal_le_explicit`) and Proposition 4.2 (`exists_tau_zero_synchronous_coupling_contraction` and `exists_tau_zero_mlwg_stationary_convergence`) explicitly take `HasMooreBlockSparsity hm A`, which is implicit in the paper from Section 2's radius-`r` PSF assumption with `2r < m`. In addition, Theorem 3.1 explicitly takes the uniform block operator-norm bound `CA` (from Section 4) so that the constant `C` is independent of `A`.

2. **Inverse finite-difference moment at the bottom-right corner (Lemma A.2, `final.tex:1135–1196`, `arXiv:2409.09810`)**:
   Under the zero-boundary finite-difference matrices (Section 2.1), at the bottom-right corner pixel `α = (n - 1, n - 1)` (`IsBottomRightCorner α`), both forward differences equal `-x_α`, so `‖D_α x‖ = √2 |x_α|`, the shear Jacobian argument does not apply (`not_surjective_pixelDiffCLM_of_isBottomRightCorner`), and `𝔼_π[‖D_α x‖⁻¹] = ∞` for every `0 ≤ λ`, `0 < δ`, `A`, and `y` (`Papers.arxiv_2409_09810.not_integrable_inv_norm_pixelDiffVec_of_isBottomRightCorner`, witnessed concretely on `2 × 2` in `exists_inv_norm_pixelDiffVec_lintegral_top_two_two`). In addition, without a uniform block/column norm bound `CA` on `A`, interior inverse moments are unbounded over positive-definite operators (`exists_unbounded_inv_norm_pixelDiffVec_interior`). Adding `¬ IsBottomRightCorner α`, Moore block sparsity, and uniform block bound `CA` yields the sharp repaired dimension-independent bound (`exists_integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner`), while the downstream `O(√ε)` discrepancy bound (Appendix A.1) holds unconditionally for **all** pixels including `(n - 1, n - 1)` via a direct 1D marginal antiderivative bound (`integral_one_sub_norm_div_sqrt_le`), so Theorem 3.1 closes unconditionally.

3. **Omitted factor `δ` in the local block prior gradient (Section 5.2, `final.tex:626–634`, `arXiv:2409.09810`)**:
   The printed formula for `∇ φ_ε^{k,i-1}(x_i)` in Section 5.2 omits the leading prior weight `δ` present in the local block prior (`localBlockPriorGradPaper`, refuted on a concrete `2 × 2` image in `exists_localBlockPriorGradPaper_ne_gradient`). Restoring the factor `δ` in `localBlockPriorGrad` recovers exact equality with both `∇ (localBlockPrior ...)` and `imageBlock hm i (∇ (smoothedTVPotential δ ε) ...)` (`localBlockPriorGrad_eq_local_gradient`, `localBlockPriorGrad_eq_gradient`), yielding exact Markov kernel equivalence between Algorithm 2 (`alg:loc_TV`) and Algorithm 1 (`alg:MLwG`) (`localParallelMLwGCycleKernel_eq_mlwgListKernel_fourColor`).

4. **Growth hypothesis for Poisson uniqueness (Lemma A.1, `final.tex:1034–1039`, `arXiv:2409.09810`)**:
   Global uniqueness up to an additive constant for `Δ u - ⟪∇ V_ε, ∇ u⟫ = φ` requires a growth condition such as bounded gradient (the property satisfied by the constructed solution in Lemma A.1); without a growth condition, `u(x) = ∫_0^x exp(V(t)) dt` on `ℝ¹` solves `Δ u - ⟪∇ V, ∇ u⟫ = 0` globally without being constant (`steinHomogeneous1DCounterexample_spec`). Among `C²` solutions with bounded gradient, uniqueness up to a constant holds (`stein_poisson_unique_up_to_const_smoothedPosterior`).

5. **Off-diagonal TV Hessian boundary overlap (Lemma A.1, `final.tex:1079–1092`, `arXiv:2409.09810`)**:
   Diagonal Moore-neighbor blocks can share `1` active corner pixel while cardinal neighbor blocks share at most `m` (rather than `2m`) active pixels; summing over all `k ≠ j` gives total off-diagonal overlap `≤ 4m + 4 ≤ 8m` (`sum_card_blockActivePixels_inter_le`), preserving the `32 m δ ε^{-1/2}` off-diagonal row-sum bound in Appendix A.1.

6. **Numerical experiments (Section 6, `final.tex:685–919`)**:
   Section 6 reports empirical deblurring runs (Cameraman and House) and timing comparisons without formal claims; all mathematical definitions, theorems, lemmas, propositions, and algorithms in Sections 1–5 and Appendix A are formalized.
