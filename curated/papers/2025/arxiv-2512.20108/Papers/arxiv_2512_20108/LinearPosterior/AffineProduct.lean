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

public import Papers.arxiv_2512_20108.LinearPosterior.AffineBlocks
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Block-Diagonal Product Gaussian Identity

This module proves `prod_multivariateGaussian_eq_map_sumEquivProd`, identifying the product of two
multivariate Gaussian laws with the pushforward of a block-diagonal multivariate Gaussian under
`EuclideanSpace.sumEquivProd`, used in Section III and Appendix A of *Generative Spectrum
Cartography: Unified Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.prod_multivariateGaussian_eq_map_sumEquivProd`: product of two
  positive-semidefinite multivariate Gaussians equals the `sumEquivProd` pushforward of the
  block-diagonal Gaussian.

## Source correspondence

* Supporting Gaussian product identity for `IEEE_TAES_regular_template_latex.tex`, Section III and
  Appendix A (`\label{app:linear_posterior_mean}`, `lines 1433–1514`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

section AffineProduct

/-- Product of two multivariate Gaussians equals the pushforward of the block-diagonal Gaussian
under `EuclideanSpace.sumEquivProd`. -/
lemma prod_multivariateGaussian_eq_map_sumEquivProd {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (u : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) :
    (multivariateGaussian m P).prod (multivariateGaussian u Q) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m, u))
        (Matrix.fromBlocks P 0 0 Q)).map EuclideanSpace.sumEquivProd := by
  let m₀ := EuclideanSpace.sumEquivProd.symm (m, u)
  let S₀ := Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hP hQ
  have hindep :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m₀ hS₀).mpr rfl
  let L₁ : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ (EuclideanSpace.sumEquivProd z).1
        map_add' := fun _ _ ↦ by ext _; rfl
        map_smul' := fun _ _ ↦ by ext _; rfl }
  let L₂ : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ (EuclideanSpace.sumEquivProd z).2
        map_add' := fun _ _ ↦ by ext _; rfl
        map_smul' := fun _ _ ↦ by ext _; rfl }
  have hgauss₁ : HasGaussianLaw L₁ (multivariateGaussian m₀ S₀) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian m₀ S₀)).map_fun L₁
  have hgauss₂ : HasGaussianLaw L₂ (multivariateGaussian m₀ S₀) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian m₀ S₀)).map_fun L₂
  let _ : IsGaussian ((multivariateGaussian m₀ S₀).map L₁) := hgauss₁.isGaussian_map
  let _ : IsGaussian ((multivariateGaussian m₀ S₀).map L₂) := hgauss₂.isGaussian_map
  have hlaw₁ : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian m P) (multivariateGaussian m₀ S₀) := by
    refine ⟨L₁.continuous.aemeasurable, ?_⟩
    have hmean₁ : ∫ y, y ∂((multivariateGaussian m₀ S₀).map L₁) = m := by
      rw [integral_map L₁.continuous.aemeasurable (f := fun y ↦ y)
          continuous_id.aestronglyMeasurable,
        L₁.integral_comp_comm (φ := fun x ↦ x) IsGaussian.integrable_id,
        integral_id_multivariateGaussian]
      change (EuclideanSpace.sumEquivProd m₀).1 = m
      simp [m₀]
    have hcov₁ : TauCeti.covMatrix ((multivariateGaussian m₀ S₀).map L₁) = P := by
      ext i j
      rw [TauCeti.covMatrix_apply]
      change cov[EuclideanSpace.proj (𝕜 := ℝ) i, EuclideanSpace.proj (𝕜 := ℝ) j;
        (multivariateGaussian m₀ S₀).map L₁] = P i j
      rw [covariance_map_fun (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
          L₁.continuous.aemeasurable]
      exact covariance_eval_multivariateGaussian hS₀ (Sum.inl i) (Sum.inl j)
    exact (TauCeti.Probability.eq_multivariateGaussian_covMatrix
      ((multivariateGaussian m₀ S₀).map L₁)).trans (by rw [hmean₁, hcov₁])
  have hlaw₂ : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian u Q) (multivariateGaussian m₀ S₀) := by
    refine ⟨L₂.continuous.aemeasurable, ?_⟩
    have hmean₂ : ∫ y, y ∂((multivariateGaussian m₀ S₀).map L₂) = u := by
      rw [integral_map L₂.continuous.aemeasurable (f := fun y ↦ y)
          continuous_id.aestronglyMeasurable,
        L₂.integral_comp_comm (φ := fun x ↦ x) IsGaussian.integrable_id,
        integral_id_multivariateGaussian]
      change (EuclideanSpace.sumEquivProd m₀).2 = u
      simp [m₀]
    have hcov₂ : TauCeti.covMatrix ((multivariateGaussian m₀ S₀).map L₂) = Q := by
      ext i j
      rw [TauCeti.covMatrix_apply]
      change cov[EuclideanSpace.proj (𝕜 := ℝ) i, EuclideanSpace.proj (𝕜 := ℝ) j;
        (multivariateGaussian m₀ S₀).map L₂] = Q i j
      rw [covariance_map_fun (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
          L₂.continuous.aemeasurable]
      exact covariance_eval_multivariateGaussian hS₀ (Sum.inr i) (Sum.inr j)
    exact (TauCeti.Probability.eq_multivariateGaussian_covMatrix
      ((multivariateGaussian m₀ S₀).map L₂)).trans (by rw [hmean₂, hcov₂])
  exact (hindep.hasLaw_prod hlaw₁ hlaw₂).map_eq.symm

end AffineProduct

end Papers.arxiv_2512_20108
