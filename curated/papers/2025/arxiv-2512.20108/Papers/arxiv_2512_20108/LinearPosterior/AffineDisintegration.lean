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

public import Papers.arxiv_2512_20108.LinearPosterior.AffineProduct
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Affine-Gaussian Conjugate Disintegration

This module isolates the swapped composition-product and marginal composition lemmas for
affine-Gaussian Markov kernels used across Section III and Appendix A of *Generative Spectrum
Cartography: Unified Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.compProd_affineGaussian_eq_map_swap`,
  `Papers.arxiv_2512_20108.comp_affineGaussian_eq`: exact swapped composition-product
  disintegration and Gaussian marginal composition for affine-Gaussian channels.

## Source correspondence

* Supporting Gaussian disintegration for `IEEE_TAES_regular_template_latex.tex`, Section III and
  Appendix A (`\label{app:linear_posterior_mean}`, `lines 1433–1514`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

section AffineDisintegration

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Exact swapped composition-product disintegration for an affine-Gaussian Markov kernel
$\mathbf{x} \mapsto \mathcal{N}(\mathbf{F}\mathbf{x} + \mathbf{u}, \mathbf{Q})$ applied to a
multivariate Gaussian prior $\mathcal{N}(\mathbf{m}, \mathbf{P})$. -/
lemma compProd_affineGaussian_eq_map_swap
    (m : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (F : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (κ_aff : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel κ_aff]
    (hκ : ∀ x, κ_aff x = multivariateGaussian (F.toEuclideanLin x + u) Q) :
    ((multivariateGaussian m P) ⊗ₘ κ_aff).map Prod.swap =
      multivariateGaussian (F.toEuclideanLin m + u) (F * P * Fᵀ + Q) ⊗ₘ
        (affineBlockMean m F u).gaussianCondKernel (affineBlockCov P F Q) := by
  let μ := multivariateGaussian m P; let ν := multivariateGaussian u Q
  have hcompProd : μ ⊗ₘ κ_aff =
      (μ.prod ν).map (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        (p.1, F.toEuclideanLin p.1 + p.2)) := by
    have hg : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        (p.1, F.toEuclideanLin p.1 + p.2)) := by fun_prop
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
    refine lintegral_congr fun x ↦ ?_
    have hshift : κ_aff x = ν.map (fun n ↦ F.toEuclideanLin x + n) := by
      rw [hκ x]; simpa only [one_smul, one_pow] using
        (TauCeti.Probability.map_add_smul_multivariateGaussian u hQ (F.toEuclideanLin x) 1).symm
    rw [hshift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]; rfl
  let m₀ := EuclideanSpace.sumEquivProd.symm (m, u)
  let S₀ := Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 F 1
  have hmapL : (multivariateGaussian m₀ S₀).map L.toEuclideanLin =
      multivariateGaussian (affineBlockMean m F u) (affineBlockCov P F Q) := by
    rw [affineBlockMean_def, affineBlockCov_def]
    simpa only [add_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian m₀ (posSemidef_fromBlocks_diag hP hQ) L 0
  have hdisint := (affineBlockMean m F u).map_snd_fst_multivariateGaussian
    (posSemidef_affineBlockCov hP hQ F)
  have hm_snd : (EuclideanSpace.sumEquivProd (affineBlockMean m F u)).2 =
      F.toEuclideanLin m + u := by rw [sumEquivProd_affineBlockMean]
  have hS_snd : (affineBlockCov P F Q).submatrix Sum.inr Sum.inr = F * P * Fᵀ + Q := by
    rw [affineBlockCov_eq_fromBlocks P F Q]; rfl
  rw [hm_snd, hS_snd] at hdisint
  rw [← hdisint, ← hmapL, hcompProd, prod_multivariateGaussian_eq_map_sumEquivProd m hP u hQ,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; simp only [Function.comp_apply, Prod.swap]
  have hz : EuclideanSpace.sumEquivProd (L.toEuclideanLin z) =
      ((EuclideanSpace.sumEquivProd z).1,
        F.toEuclideanLin (EuclideanSpace.sumEquivProd z).1 +
          (EuclideanSpace.sumEquivProd z).2) := by
    conv_lhs => rw [(EuclideanSpace.sumEquivProd.symm_apply_apply z).symm]
    rw [← affineBlockMean_def (EuclideanSpace.sumEquivProd z).1 F (EuclideanSpace.sumEquivProd z).2]
    exact sumEquivProd_affineBlockMean (EuclideanSpace.sumEquivProd z).1 F
      (EuclideanSpace.sumEquivProd z).2
  rw [hz]

/-- Marginal composition formula for an affine-Gaussian Markov kernel applied to a multivariate
Gaussian prior. -/
lemma comp_affineGaussian_eq
    (m : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (F : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (κ_aff : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel κ_aff]
    (hκ : ∀ x, κ_aff x = multivariateGaussian (F.toEuclideanLin x + u) Q) :
    κ_aff ∘ₘ multivariateGaussian m P =
      multivariateGaussian (F.toEuclideanLin m + u) (F * P * Fᵀ + Q) := by
  have hfst := congrArg Measure.fst (compProd_affineGaussian_eq_map_swap m hP F u hQ κ_aff hκ)
  rw [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd] at hfst
  exact hfst

end AffineDisintegration

end Papers.arxiv_2512_20108
