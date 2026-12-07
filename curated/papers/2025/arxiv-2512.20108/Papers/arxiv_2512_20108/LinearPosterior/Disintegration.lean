module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2512_20108.LinearPosterior.Measure

import Papers.arxiv_2512_20108.LinearPosterior.AffineDisintegration

/-!
# Linear-Gaussian Bayesian Posterior Disintegration

This module formalizes the affine-Gaussian marginal innovation law and exact Bayesian posterior
disintegration `(linearObsKernel H σ_y)†μ_prior` for `linearPosteriorKernel` from Section III
and Appendix A of *Generative Spectrum Cartography: Unified
Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.linearObsKernel_comp_multivariateGaussian`,
  `Papers.arxiv_2512_20108.compProd_linearPosteriorKernel_eq_map_swap`,
  `Papers.arxiv_2512_20108.linearPosteriorKernel_ae_eq_posterior`: exact Gaussian innovation law,
  swapped composition-product identity, and Bayesian posterior disintegration.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Appendix A (`\label{app:linear_posterior_mean}`,
  `lines 1433–1514`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

section LinearDisintegration

private lemma posSemidef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Marginal measurement distribution under `linearObsKernel H σ_y` and isotropic Gaussian prior
$\mu_{\mathrm{prior}} = \mathcal{N}(\hat{\mathbf{x}}_{0|t}, \gamma_t^2 \mathbf{I})$: pushing
forward $\mu_{\mathrm{prior}}$ through `linearObsKernel H σ_y` yields the Gaussian innovation law
$\mathcal{N}(\mathbf{H}\hat{\mathbf{x}}_{0|t}, \gamma_t^2 \mathbf{H}\mathbf{H}^T +
\sigma_y^2 \mathbf{I})$. -/
theorem linearObsKernel_comp_multivariateGaussian (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι) :
    linearObsKernel H σ_y ∘ₘ multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)) =
      multivariateGaussian (H.toEuclideanLin x0Hat) (lmmseInnovCov H γ_t σ_y) := by
  have hκ : ∀ x : EuclideanSpace ℝ ι, linearObsKernel H σ_y x =
      multivariateGaussian (H.toEuclideanLin x + 0) ((σ_y ^ 2) • (1 : Matrix κ κ ℝ)) := fun x ↦ by
    rw [linearObsKernel_apply, linearObsMeasure_def, add_zero]
  rw [comp_affineGaussian_eq x0Hat (posSemidef_smul_one (sq_nonneg γ_t)) H 0
    (posSemidef_smul_one (sq_nonneg σ_y)) (linearObsKernel H σ_y) hκ]
  congr 1
  · exact add_zero _
  · rw [lmmseInnovCov_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Exact swapped composition-product identity between `linearObsKernel H σ_y` on
$\mathcal{N}(\hat{\mathbf{x}}_{0|t}, \gamma_t^2 \mathbf{I})$ and `linearPosteriorKernel`. -/
theorem compProd_linearPosteriorKernel_eq_map_swap (H : Matrix κ ι ℝ) (γ_t : ℝ)
    {σ_y : ℝ} (hσ : σ_y ≠ 0) (x0Hat : EuclideanSpace ℝ ι) :
    multivariateGaussian (H.toEuclideanLin x0Hat) (lmmseInnovCov H γ_t σ_y) ⊗ₘ
        linearPosteriorKernel H γ_t σ_y x0Hat =
      (multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)) ⊗ₘ
        linearObsKernel H σ_y).map Prod.swap := by
  let P : Matrix ι ι ℝ := (γ_t ^ 2) • (1 : Matrix ι ι ℝ)
  let Q : Matrix κ κ ℝ := (σ_y ^ 2) • (1 : Matrix κ κ ℝ)
  have hκ : ∀ x : EuclideanSpace ℝ ι, linearObsKernel H σ_y x =
      multivariateGaussian (H.toEuclideanLin x + 0) Q := fun x ↦ by
    rw [linearObsKernel_apply, linearObsMeasure_def, add_zero]
  have hswap := compProd_affineGaussian_eq_map_swap x0Hat (posSemidef_smul_one (sq_nonneg γ_t))
    H 0 (posSemidef_smul_one (sq_nonneg σ_y)) (linearObsKernel H σ_y) hκ
  have hm_out : H.toEuclideanLin x0Hat + 0 = H.toEuclideanLin x0Hat := add_zero _
  have hS_out : H * P * Hᵀ + Q = lmmseInnovCov H γ_t σ_y := by
    rw [lmmseInnovCov_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hblocks := affineBlockCov_eq_fromBlocks P H Q
  have hS₂₂_eq : (affineBlockCov P H Q).submatrix Sum.inr Sum.inr = lmmseInnovCov H γ_t σ_y := by
    rw [hblocks]; exact hS_out
  have hS₂₂_pos : ((affineBlockCov P H Q).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hS₂₂_eq]; exact posDef_lmmseInnovCov H γ_t hσ
  have hS₁₁_eq : (affineBlockCov P H Q).submatrix Sum.inl Sum.inl = P := by rw [hblocks]; rfl
  have hS₁₂_eq : (affineBlockCov P H Q).submatrix Sum.inl Sum.inr = (γ_t ^ 2) • Hᵀ := by
    rw [hblocks]; change P * Hᵀ = _; simp [P]
  have hS₂₁_eq : (affineBlockCov P H Q).submatrix Sum.inr Sum.inl = (γ_t ^ 2) • H := by
    rw [hblocks]; change H * P = _; simp [P]
  have hkern_eq : (affineBlockMean x0Hat H 0).gaussianCondKernel (affineBlockCov P H Q) =
      linearPosteriorKernel H γ_t σ_y x0Hat := by
    ext y s hs
    have hmean_eq : (affineBlockMean x0Hat H 0).gaussianCondMean (affineBlockCov P H Q) y =
        lmmsePosteriorMean H γ_t σ_y x0Hat y := by
      rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂_pos, sumEquivProd_affineBlockMean,
        hm_out, hS₁₂_eq, hS₂₂_eq, lmmsePosteriorMean_def, lmmseGainMatrix_def, Matrix.smul_mul]
    have hcov_eq : (affineBlockCov P H Q).gaussianCondCov = lmmsePosteriorCov H γ_t σ_y := by
      rw [Matrix.gaussianCondCov_of_posDef hS₂₂_pos, hS₁₁_eq, hS₁₂_eq, hS₂₂_eq, hS₂₁_eq,
        lmmsePosteriorCov_def, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
        ← lmmseGainMatrix_eq_kalmanFilterGain, lmmseGainMatrix_def]
      simp [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [EuclideanSpace.gaussianCondKernel_apply, linearPosteriorKernel_apply,
      linearPosteriorMeasure_def, hmean_eq, hcov_eq]
  rw [← hm_out, ← hS_out, ← hkern_eq, hswap]

/-- Exact Bayesian posterior disintegration of the Linear-Gaussian model: for any sampling matrix
$\mathbf{H} \in \mathbb{R}^{\kappa \times \iota}$ and $\sigma_y \neq 0$, `linearPosteriorKernel`
agrees `(linearObsKernel H σ_y) ∘ₘ μ_prior`-almost everywhere with the exact Bayesian posterior
`(linearObsKernel H σ_y)†μ_prior` of `μ_prior = multivariateGaussian x0Hat ((γ_t ^ 2) • 1)`. -/
theorem linearPosteriorKernel_ae_eq_posterior (H : Matrix κ ι ℝ) (γ_t : ℝ)
    {σ_y : ℝ} (hσ : σ_y ≠ 0) (x0Hat : EuclideanSpace ℝ ι) :
    let μ_prior := multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))
    linearPosteriorKernel H γ_t σ_y x0Hat =ᵐ[linearObsKernel H σ_y ∘ₘ μ_prior]
      (linearObsKernel H σ_y)†μ_prior := by
  refine ProbabilityTheory.ae_eq_posterior_of_compProd_eq ?_
  rw [linearObsKernel_comp_multivariateGaussian H γ_t σ_y x0Hat]
  exact compProd_linearPosteriorKernel_eq_map_swap H γ_t hσ x0Hat

end LinearDisintegration

end Papers.arxiv_2512_20108
