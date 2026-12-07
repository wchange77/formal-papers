module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27414.BayesMinimax

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2603_27414.CoordSupport
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecificLimits.RegularizedInverse

/-!
# Minimax Optimality of MultiPPI for Known Covariance

Normal-normal Bayes risk lower bound and regularized inverse limit,
decision-theoretic minimax equivalence (`iSup_bayesRisk_eq_minimaxRisk_eq_allocMinimaxMSE`), and
minimax optimality of MultiPPI for both multi-constraint and single-constraint budgets
(`arXiv:2603.27414v1`).

## Main declarations

* `Papers.arxiv_2603_27414.bayesRisk_gaussianPrior_ge`,
  `Papers.arxiv_2603_27414.bayesRisk_gaussianPrior_eq`,
  `Papers.arxiv_2603_27414.tendsto_quadForm_reg_inv_infoMatrix`,
  `Papers.arxiv_2603_27414.allocMinVar_le_iSup_bayesRisk`.
* `Papers.arxiv_2603_27414.allocMinimaxMSE_eq_of_coversSupport`,
  `Papers.arxiv_2603_27414.allocMinimaxMSE_eq_iInf_multiPPIRisk`,
  `Papers.arxiv_2603_27414.allocMinimaxMSE_eq_iInf_unbiased_multiPPIRisk`,
  `Papers.arxiv_2603_27414.iSup_bayesRisk_eq_minimaxRisk_eq_allocMinimaxMSE`.
* `Papers.arxiv_2603_27414.budgetMinimaxMSE_eq_iInf_allocMinimaxMSE`,
  `Papers.arxiv_2603_27414.budgetMinimaxMSE_eq_iInf_multiPPIRisk`,
  `Papers.arxiv_2603_27414.budgetMinimaxMSE_eq_iInf_unbiased_multiPPIRisk`,
  `Papers.arxiv_2603_27414.budgetMinimaxMSE_eq_optimalVariance`,
  `Papers.arxiv_2603_27414.budgetMinimaxMSE_eq_top_of_not_exists_covering`,
  `Papers.arxiv_2603_27414.exists_budgetEstimator_attaining_optimalVariance`,
  `Papers.arxiv_2603_27414.singleBudgetMinimaxMSE_eq_optimalVariance`,
  `Papers.arxiv_2603_27414.exists_singleBudgetEstimator_attaining_optimalVariance`.

## Source correspondence

* `sections/draft_charlie_method.tex`: `\label{eqn:minimax}`,
  `\label{thm:minimax}`.
* `sections/appendix/proofs.tex`: `\label{thm:1}`, `\label{lemma:1}` (lines 5–76).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ComplexOrder ENNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Normal-normal Bayes risk lower bound and regularized inverse limit -/

section BayesLowerBound

variable {k : ℕ}

local instance instNonUnitalCFCMatrix :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix (Fin k) (Fin k) ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-- Normal-normal Bayes risk lower bound: for `0 < ε` and `S.PosDef`, the
Bayes risk under prior `multivariateGaussian 0 (ε⁻¹ • 1)` is bounded below by
`ENNReal.ofReal (a ⬝ᵥ (ε • 1 + infoMatrix ℐ S (fun I ↦ (n I : ℝ)))⁻¹ *ᵥ a)`. -/
theorem bayesRisk_gaussianPrior_ge (ℐ : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (a ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ) +
        infoMatrix ℐ S (fun I ↦ (n I : ℝ)))⁻¹ *ᵥ a) ≤
      bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n)
        (multivariateGaussian 0 (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  obtain ⟨hAε, hSτ, mEucl, gMarg, _, hgMarg_meas, hgMarg_nn, _, hfact⟩ :=
    prior_mul_dataSampleDensity_eq ℐ hS n hε
  set M := infoMatrix ℐ S (fun I ↦ (n I : ℝ))
  set Aε := ε • (1 : Matrix (Fin k) (Fin k) ℝ) + M
  set Sτ := Aε⁻¹
  let fPrior : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    TauCeti.Probability.multivariateGaussianPDF 0 (ε⁻¹ • 1)
  let fData (μ : EuclideanSpace ℝ (Fin k)) (z : SampleSpace ℐ n) : ℝ≥0∞ :=
    ENNReal.ofReal (dataSampleDensity ℐ S n μ z)
  let fPost (z : SampleSpace ℐ n) (μ : EuclideanSpace ℝ (Fin k)) : ℝ≥0∞ :=
    TauCeti.Probability.multivariateGaussianPDF (mEucl z) Sτ μ
  have hfPrior_meas : Measurable fPrior :=
    TauCeti.Probability.measurable_multivariateGaussianPDF _ _
  have hfData_meas : Measurable (Function.uncurry fData) :=
    (measurable_uncurry_dataSampleDensity ℐ S n).ennreal_ofReal
  have hfPost_meas (z : SampleSpace ℐ n) : Measurable (fPost z) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF _ _
  have hfact_enn (μ : EuclideanSpace ℝ (Fin k)) (z : SampleSpace ℐ n) :
      fPrior μ * fData μ z = ENNReal.ofReal (gMarg z) * fPost z μ := by
    simp only [fPrior, fData, fPost, TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (hgMarg_nn z), hfact μ z]
  have hprior_eq : multivariateGaussian 0 (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) =
      volume.withDensity fPrior :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul (inv_pos.mpr hε)) 0
  have hdata_eq (μ : EuclideanSpace ℝ (Fin k)) :
      sampleMeasure ℐ n (multivariateGaussian μ S) = volume.withDensity (fData μ) :=
    sampleMeasure_multivariateGaussian_eq_withDensity ℐ hS n μ
  have hpost_eq (z : SampleSpace ℐ n) :
      multivariateGaussian (mEucl z) Sτ = volume.withDensity (fPost z) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hSτ (mEucl z)
  have hmarg_one : ∫⁻ z, ENNReal.ofReal (gMarg z) ∂(volume : Measure (SampleSpace ℐ n)) = 1 := by
    have h1 : (1 : ℝ≥0∞) =
        ∫⁻ μ, fPrior μ * ∫⁻ z, fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      have hz (μ : EuclideanSpace ℝ (Fin k)) :
          ∫⁻ z, fData μ z ∂(volume : Measure (SampleSpace ℐ n)) = 1 := by
        have hwd := withDensity_apply (μ := (volume : Measure (SampleSpace ℐ n)))
          (fData μ) MeasurableSet.univ
        rw [Measure.restrict_univ, ← hdata_eq μ, measure_univ] at hwd
        exact hwd.symm
      simp_rw [hz, mul_one]
      have hwd := withDensity_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
        fPrior MeasurableSet.univ
      rw [Measure.restrict_univ, ← hprior_eq, measure_univ] at hwd
      exact hwd
    have h2 : (∫⁻ μ, fPrior μ * ∫⁻ z, fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) =
        ∫⁻ μ, ∫⁻ z, fPrior μ * fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      refine lintegral_congr fun μ ↦ ?_
      exact (lintegral_const_mul _ (hfData_meas.comp (measurable_prodMk_left))).symm
    have h3 : (∫⁻ μ, ∫⁻ z, fPrior μ * fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) =
        ∫⁻ z, ∫⁻ μ, fPrior μ * fData μ z ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))
          ∂(volume : Measure (SampleSpace ℐ n)) := by
      refine lintegral_lintegral_swap ?_
      exact ((hfPrior_meas.comp measurable_fst).mul hfData_meas).aemeasurable
    have h4 : (∫⁻ z, ∫⁻ μ, fPrior μ * fData μ z ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))
          ∂(volume : Measure (SampleSpace ℐ n))) =
        ∫⁻ z, ENNReal.ofReal (gMarg z) ∂(volume : Measure (SampleSpace ℐ n)) := by
      refine lintegral_congr fun z ↦ ?_
      simp_rw [hfact_enn, lintegral_const_mul _ (hfPost_meas z)]
      have hwd := withDensity_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
        (fPost z) MeasurableSet.univ
      rw [Measure.restrict_univ, ← hpost_eq z, measure_univ] at hwd
      rw [← hwd, mul_one]
    exact (h1.trans (h2.trans (h3.trans h4))).symm
  rw [bayesRisk, le_iInf₂_iff]
  intro κ hκ
  let Φ (μ : EuclideanSpace ℝ (Fin k)) (z : SampleSpace ℐ n) : ℝ≥0∞ :=
    ∫⁻ y, quadLoss a μ y ∂κ z
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    let κ' : Kernel (EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n) ℝ :=
      κ.prodMkLeft (EuclideanSpace ℝ (Fin k))
    have hq : Measurable (Function.uncurry fun (p : EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n)
        (y : ℝ) ↦ quadLoss a p.1 y) := by
      have : (Function.uncurry fun (p : EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n) (y : ℝ) ↦
          quadLoss a p.1 y) = (Function.uncurry (quadLoss a)) ∘ fun q ↦ (q.1.1, q.2) := rfl
      rw [this]
      exact (measurable_quadLoss a).comp (measurable_fst.fst.prodMk measurable_snd)
    exact hq.lintegral_kernel_prod_right (κ := κ')
  have havg_eq : avgRisk (quadLoss a) (gaussianSampleKernel ℐ S n) κ
        (multivariateGaussian 0 (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ∫⁻ z, ENNReal.ofReal (gMarg z) * ∫⁻ y,
        (∫⁻ μ, quadLoss a μ y ∂(multivariateGaussian (mEucl z) Sτ)) ∂κ z
        ∂(volume : Measure (SampleSpace ℐ n)) := by
    rw [avgRisk, hprior_eq, lintegral_withDensity_eq_lintegral_mul _ hfPrior_meas ?_]
    · simp_rw [Pi.mul_apply]
      have hfData_m (μ : EuclideanSpace ℝ (Fin k)) : Measurable (fData μ) :=
        hfData_meas.comp measurable_prodMk_left
      have hΦ_mz (z : SampleSpace ℐ n) : Measurable (fun μ ↦ Φ μ z) :=
        hΦ_meas.comp measurable_prodMk_right
      have h1 : (∫⁻ μ, fPrior μ * ∫⁻ y, quadLoss a μ y
            ∂((κ ∘ₖ gaussianSampleKernel ℐ S n) μ) ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) =
          ∫⁻ μ, ∫⁻ z, (fPrior μ * fData μ z) * Φ μ z ∂(volume : Measure (SampleSpace ℐ n))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
        refine lintegral_congr fun μ ↦ ?_
        have hq_m : Measurable (quadLoss a μ) :=
          (measurable_quadLoss a).comp (measurable_const.prodMk measurable_id)
        have hΦ_m : Measurable (Φ μ) := hΦ_meas.comp measurable_prodMk_left
        rw [Kernel.lintegral_comp _ _ _ hq_m, gaussianSampleKernel_apply, hdata_eq μ]
        change fPrior μ * ∫⁻ b, Φ μ b ∂(volume.withDensity (fData μ)) = _
        have hfdΦ : Measurable fun z ↦ fData μ z * Φ μ z := (hfData_m μ).mul hΦ_m
        rw [lintegral_withDensity_eq_lintegral_mul _ (hfData_m μ) hΦ_m]
        simp_rw [Pi.mul_apply]
        rw [← lintegral_const_mul _ hfdΦ]
        refine lintegral_congr fun z ↦ ?_
        rw [mul_assoc]
      rw [h1, lintegral_lintegral_swap
        (((hfPrior_meas.comp measurable_fst).mul hfData_meas).mul hΦ_meas).aemeasurable]
      refine lintegral_congr fun z ↦ ?_
      simp_rw [hfact_enn, mul_assoc]
      have hfpΦ : Measurable fun μ ↦ fPost z μ * Φ μ z := (hfPost_meas z).mul (hΦ_mz z)
      rw [lintegral_const_mul (ENNReal.ofReal (gMarg z)) hfpΦ]
      congr 1
      have h2 : (∫⁻ μ, fPost z μ * Φ μ z ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) =
          ∫⁻ μ, ∫⁻ y, fPost z μ * quadLoss a μ y ∂κ z
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
        refine lintegral_congr fun μ ↦ ?_
        exact (lintegral_const_mul _ ((measurable_quadLoss a).comp
          (measurable_const.prodMk measurable_id))).symm
      rw [h2, lintegral_lintegral_swap ?_]
      · refine lintegral_congr fun y ↦ ?_
        have hq_y : Measurable fun μ : EuclideanSpace ℝ (Fin k) ↦ quadLoss a μ y :=
          (measurable_quadLoss a).comp (measurable_id.prodMk measurable_const)
        rw [hpost_eq z, lintegral_withDensity_eq_lintegral_mul _ (hfPost_meas z) hq_y]
        rfl
      · exact ((hfPost_meas z).comp measurable_fst |>.mul
          ((measurable_quadLoss a).comp (measurable_fst.prodMk measurable_snd))).aemeasurable
    · refine Measurable.lintegral_kernel_prod_right (κ := κ ∘ₖ gaussianSampleKernel ℐ S n) ?_
      exact measurable_quadLoss a
  rw [havg_eq]
  calc ENNReal.ofReal (a ⬝ᵥ Sτ *ᵥ a)
      = (∫⁻ z, ENNReal.ofReal (gMarg z) ∂(volume : Measure (SampleSpace ℐ n))) *
          ENNReal.ofReal (a ⬝ᵥ Sτ *ᵥ a) := by rw [hmarg_one, one_mul]
    _ = ∫⁻ z, ENNReal.ofReal (gMarg z) * ENNReal.ofReal (a ⬝ᵥ Sτ *ᵥ a)
          ∂(volume : Measure (SampleSpace ℐ n)) := by
        rw [← lintegral_mul_const _ hgMarg_meas.ennreal_ofReal]
    _ ≤ ∫⁻ z, ENNReal.ofReal (gMarg z) * ∫⁻ y,
          (∫⁻ μ, quadLoss a μ y ∂(multivariateGaussian (mEucl z) Sτ)) ∂κ z
          ∂(volume : Measure (SampleSpace ℐ n)) := by
        refine lintegral_mono fun z ↦ mul_le_mul_right ?_ _
        calc ENNReal.ofReal (a ⬝ᵥ Sτ *ᵥ a)
            = ∫⁻ _, ENNReal.ofReal (a ⬝ᵥ Sτ *ᵥ a) ∂κ z := by simp
          _ ≤ ∫⁻ y, ∫⁻ μ, quadLoss a μ y ∂(multivariateGaussian (mEucl z) Sτ) ∂κ z :=
              lintegral_mono fun y ↦ lintegral_quadLoss_multivariateGaussian_ge a (mEucl z)
                hSτ.posSemidef y

/-- Exact Bayes risk under the Gaussian prior `multivariateGaussian 0 (ε⁻¹ • 1)`. -/
theorem bayesRisk_gaussianPrior_eq (ℐ : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n)
        (multivariateGaussian 0 (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ENNReal.ofReal (a ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ) +
        infoMatrix ℐ S (fun I ↦ (n I : ℝ)))⁻¹ *ᵥ a) := by
  refine le_antisymm ?_ (bayesRisk_gaussianPrior_ge ℐ hS a n hε)
  obtain ⟨hAε, hSτ, mEucl, gMarg, hmEucl_meas, hgMarg_meas, hgMarg_nn, _, hfact⟩ :=
    prior_mul_dataSampleDensity_eq ℐ hS n hε
  set M := infoMatrix ℐ S (fun I ↦ (n I : ℝ))
  set Aε := ε • (1 : Matrix (Fin k) (Fin k) ℝ) + M
  set Sτ := Aε⁻¹
  let estPost : SampleSpace ℐ n → ℝ := fun z ↦ a ⬝ᵥ (mEucl z).ofLp
  have hestPost_meas : Measurable estPost := by
    have : estPost = fun z ↦ ∑ i : Fin k, a i * (mEucl z).ofLp i := by
      ext z; simp [estPost, dotProduct]
    rw [this]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      hmEucl_meas)
  refine (bayesRisk_le_avgRisk _ _ (Kernel.deterministic estPost hestPost_meas) _).trans ?_
  let fPrior : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    TauCeti.Probability.multivariateGaussianPDF 0 (ε⁻¹ • 1)
  let fData (μ : EuclideanSpace ℝ (Fin k)) (z : SampleSpace ℐ n) : ℝ≥0∞ :=
    ENNReal.ofReal (dataSampleDensity ℐ S n μ z)
  let fPost (z : SampleSpace ℐ n) (μ : EuclideanSpace ℝ (Fin k)) : ℝ≥0∞ :=
    TauCeti.Probability.multivariateGaussianPDF (mEucl z) Sτ μ
  have hfPrior_meas : Measurable fPrior :=
    TauCeti.Probability.measurable_multivariateGaussianPDF _ _
  have hfData_meas : Measurable (Function.uncurry fData) :=
    (measurable_uncurry_dataSampleDensity ℐ S n).ennreal_ofReal
  have hfPost_meas (z : SampleSpace ℐ n) : Measurable (fPost z) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF _ _
  have hfact_enn (μ : EuclideanSpace ℝ (Fin k)) (z : SampleSpace ℐ n) :
      fPrior μ * fData μ z = ENNReal.ofReal (gMarg z) * fPost z μ := by
    simp only [fPrior, fData, fPost, TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (hgMarg_nn z), hfact μ z]
  have hprior_eq : multivariateGaussian 0 (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) =
      volume.withDensity fPrior :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul (inv_pos.mpr hε)) 0
  have hdata_eq (μ : EuclideanSpace ℝ (Fin k)) :
      sampleMeasure ℐ n (multivariateGaussian μ S) = volume.withDensity (fData μ) :=
    sampleMeasure_multivariateGaussian_eq_withDensity ℐ hS n μ
  have hpost_eq (z : SampleSpace ℐ n) :
      multivariateGaussian (mEucl z) Sτ = volume.withDensity (fPost z) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hSτ (mEucl z)
  have hmarg_one : ∫⁻ z, ENNReal.ofReal (gMarg z) ∂(volume : Measure (SampleSpace ℐ n)) = 1 := by
    have h1 : (1 : ℝ≥0∞) =
        ∫⁻ μ, fPrior μ * ∫⁻ z, fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      have hz (μ : EuclideanSpace ℝ (Fin k)) :
          ∫⁻ z, fData μ z ∂(volume : Measure (SampleSpace ℐ n)) = 1 := by
        have hwd := withDensity_apply (μ := (volume : Measure (SampleSpace ℐ n)))
          (fData μ) MeasurableSet.univ
        rw [Measure.restrict_univ, ← hdata_eq μ, measure_univ] at hwd
        exact hwd.symm
      simp_rw [hz, mul_one]
      have hwd := withDensity_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
        fPrior MeasurableSet.univ
      rw [Measure.restrict_univ, ← hprior_eq, measure_univ] at hwd
      exact hwd
    have h2 : (∫⁻ μ, fPrior μ * ∫⁻ z, fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) =
        ∫⁻ μ, ∫⁻ z, fPrior μ * fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      refine lintegral_congr fun μ ↦ ?_
      exact (lintegral_const_mul _ (hfData_meas.comp measurable_prodMk_left)).symm
    have h3 : (∫⁻ μ, ∫⁻ z, fPrior μ * fData μ z ∂(volume : Measure (SampleSpace ℐ n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) =
        ∫⁻ z, ∫⁻ μ, fPrior μ * fData μ z ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))
          ∂(volume : Measure (SampleSpace ℐ n)) := by
      refine lintegral_lintegral_swap ?_
      exact ((hfPrior_meas.comp measurable_fst).mul hfData_meas).aemeasurable
    have h4 : (∫⁻ z, ∫⁻ μ, fPrior μ * fData μ z ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))
          ∂(volume : Measure (SampleSpace ℐ n))) =
        ∫⁻ z, ENNReal.ofReal (gMarg z) ∂(volume : Measure (SampleSpace ℐ n)) := by
      refine lintegral_congr fun z ↦ ?_
      simp_rw [hfact_enn, lintegral_const_mul _ (hfPost_meas z)]
      have hwd := withDensity_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
        (fPost z) MeasurableSet.univ
      rw [Measure.restrict_univ, ← hpost_eq z, measure_univ] at hwd
      rw [← hwd, mul_one]
    exact (h1.trans (h2.trans (h3.trans h4))).symm
  rw [avgRisk]
  have h1 : (∫⁻ μ, ∫⁻ y, quadLoss a μ y ∂((Kernel.deterministic estPost hestPost_meas ∘ₖ
        gaussianSampleKernel ℐ S n) μ)
        ∂(multivariateGaussian 0 (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)))) =
      ∫⁻ z, ENNReal.ofReal (gMarg z) *
        ∫⁻ μ, quadLoss a μ (estPost z) ∂(multivariateGaussian (mEucl z) Sτ)
        ∂(volume : Measure (SampleSpace ℐ n)) := by
    have hfData_m (μ : EuclideanSpace ℝ (Fin k)) : Measurable (fData μ) :=
      hfData_meas.comp measurable_prodMk_left
    have hq_mz (z : SampleSpace ℐ n) : Measurable (fun μ ↦ quadLoss a μ (estPost z)) :=
      (measurable_quadLoss a).comp (measurable_id.prodMk measurable_const)
    have hl (μ : EuclideanSpace ℝ (Fin k)) :
        ∫⁻ y, quadLoss a μ y ∂((Kernel.deterministic estPost hestPost_meas ∘ₖ
          gaussianSampleKernel ℐ S n) μ) =
        ∫⁻ z, fData μ z * quadLoss a μ (estPost z) ∂(volume : Measure (SampleSpace ℐ n)) := by
      have hq_m : Measurable (quadLoss a μ) :=
        (measurable_quadLoss a).comp (measurable_const.prodMk measurable_id)
      rw [Kernel.lintegral_comp _ _ _ hq_m, gaussianSampleKernel_apply, hdata_eq μ]
      simp_rw [Kernel.deterministic_apply, lintegral_dirac' _ hq_m]
      have hcomp_m : Measurable fun z ↦ quadLoss a μ (estPost z) :=
        (measurable_quadLoss a).comp (measurable_const.prodMk hestPost_meas)
      rw [lintegral_withDensity_eq_lintegral_mul _ (hfData_m μ) hcomp_m]
      rfl
    simp_rw [hl, hprior_eq]
    have hcomp_m2 : Measurable fun μ ↦ ∫⁻ z, fData μ z * quadLoss a μ (estPost z)
        ∂(volume : Measure (SampleSpace ℐ n)) := by
      refine Measurable.lintegral_prod_right ?_
      exact hfData_meas.mul ((measurable_quadLoss a).comp
        (measurable_fst.prodMk (hestPost_meas.comp measurable_snd)))
    rw [lintegral_withDensity_eq_lintegral_mul _ hfPrior_meas hcomp_m2]
    simp_rw [Pi.mul_apply]
    have hpull : (∫⁻ μ, fPrior μ * ∫⁻ z, fData μ z * quadLoss a μ (estPost z)
          ∂(volume : Measure (SampleSpace ℐ n)) ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) =
        ∫⁻ μ, ∫⁻ z, (fPrior μ * fData μ z) * quadLoss a μ (estPost z)
          ∂(volume : Measure (SampleSpace ℐ n)) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      refine lintegral_congr fun μ ↦ ?_
      have hmz : Measurable fun z ↦ fData μ z * quadLoss a μ (estPost z) :=
        (hfData_m μ).mul ((measurable_quadLoss a).comp (measurable_const.prodMk hestPost_meas))
      rw [← lintegral_const_mul (fPrior μ) hmz]
      refine lintegral_congr fun z ↦ ?_
      rw [mul_assoc]
    rw [hpull, lintegral_lintegral_swap ?_]
    · refine lintegral_congr fun z ↦ ?_
      simp_rw [hfact_enn, mul_assoc]
      have hfpq : Measurable fun μ ↦ fPost z μ * quadLoss a μ (estPost z) :=
        (hfPost_meas z).mul (hq_mz z)
      rw [lintegral_const_mul (ENNReal.ofReal (gMarg z)) hfpq,
        hpost_eq z, lintegral_withDensity_eq_lintegral_mul _ (hfPost_meas z) (hq_mz z)]
      rfl
    · exact (((hfPrior_meas.comp measurable_fst).mul hfData_meas).mul
        ((measurable_quadLoss a).comp
          (measurable_fst.prodMk (hestPost_meas.comp measurable_snd)))).aemeasurable
  rw [h1]
  have hinner_eq (z : SampleSpace ℐ n) :
      ∫⁻ μ, quadLoss a μ (estPost z) ∂(multivariateGaussian (mEucl z) Sτ) =
        ENNReal.ofReal (a ⬝ᵥ Sτ *ᵥ a) := by
    rw [lintegral_quadLoss_multivariateGaussian_eq a (mEucl z) hSτ.posSemidef (estPost z)]
    simp [estPost]
  simp_rw [hinner_eq]
  rw [lintegral_mul_const (ENNReal.ofReal (a ⬝ᵥ Sτ *ᵥ a)) hgMarg_meas.ennreal_ofReal,
    hmarg_one, one_mul]

/-- Spectral regularized-inverse limit: when `S.PosDef` and
`CoversSupport ℐ a n`, `(a ⬝ᵥ (ε • 1 + M)⁻¹ *ᵥ a) → a ⬝ᵥ M.hermitianPseudoInverse *ᵥ a` as
`ε → 0⁺`. -/
theorem tendsto_quadForm_reg_inv_infoMatrix {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : CoversSupport ℐ a n) :
    Tendsto (fun ε : ℝ ↦
        a ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ) + infoMatrix ℐ S (fun I ↦ (n I : ℝ)))⁻¹ *ᵥ a)
      (𝓝[>] 0) (𝓝 (allocMinVar ℐ S a (fun I ↦ (n I : ℝ)))) := by
  set M := infoMatrix ℐ S (fun I ↦ (n I : ℝ))
  have hM : M.PosSemidef := posSemidef_infoMatrix ℐ hS.posSemidef fun _ _ ↦ Nat.cast_nonneg _
  have hMH : M.IsHermitian := hM.isHermitian
  obtain ⟨y, hy⟩ := (mem_range_infoMatrix_mulVec_iff hS (fun _ _ ↦ Nat.cast_nonneg _) a).mpr
    ((coversSupportReal_natCast_iff ℐ a n).mpr hcov)
  set C : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt M
  have hC_psd : C.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hC : C.IsHermitian := hC_psd.isHermitian
  have hCT : Cᵀ = C := by simpa only [conjTranspose_eq_transpose_of_trivial] using hC.eq
  have hCC : C ^ 2 = M := by
    rw [sq]
    exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  let w : Fin k → ℝ := C *ᵥ y
  have ha_eq : C *ᵥ w = a := by
    rw [← hy, mulVec_mulVec, ← sq, hCC]
  have hlim_cfc : Tendsto (fun ε : ℝ ↦ cfc (fun x : ℝ ↦ x / (x ^ 2 + ε)) C) (𝓝[>] 0)
      (𝓝 (cfc (fun x : ℝ ↦ x⁻¹) C)) :=
    TauCeti.tendsto_matrix_cfc_fun (fun t ↦ Real.tendsto_div_sq_add_nhdsGT_zero t) C
  have hlim_mat : Tendsto (fun ε : ℝ ↦ C * cfc (fun x : ℝ ↦ x / (x ^ 2 + ε)) C) (𝓝[>] 0)
      (𝓝 (C * C.hermitianPseudoInverse)) := by
    rw [hermitianPseudoInverse_def]
    exact tendsto_const_nhds.mul hlim_cfc
  have hlim_qf : Tendsto (fun ε : ℝ ↦
        w ⬝ᵥ (C * cfc (fun x : ℝ ↦ x / (x ^ 2 + ε)) C) *ᵥ w) (𝓝[>] 0)
      (𝓝 (w ⬝ᵥ (C * C.hermitianPseudoInverse) *ᵥ w)) := by
    have hcont : Continuous (fun Q : Matrix (Fin k) (Fin k) ℝ ↦ w ⬝ᵥ Q *ᵥ w) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact hcont.continuousAt.tendsto.comp hlim_mat
  have hev : (fun ε : ℝ ↦ a ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ) + M)⁻¹ *ᵥ a) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ w ⬝ᵥ (C * cfc (fun x : ℝ ↦ x / (x ^ 2 + ε)) C) *ᵥ w := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← inv_sq_add_smul_mul_eq_cfc hC hε, add_comm (C ^ 2) _, hCC, ← ha_eq]
    symm
    simp only [← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, hCT]
  have hlim_val : w ⬝ᵥ (C * C.hermitianPseudoInverse) *ᵥ w =
      allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) := by
    have hMT : Mᵀ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hMH.eq
    calc w ⬝ᵥ (C * C.hermitianPseudoInverse) *ᵥ w
        = (C *ᵥ y) ⬝ᵥ (C * C.hermitianPseudoInverse) *ᵥ (C *ᵥ y) := rfl
      _ = y ⬝ᵥ (C * C * C.hermitianPseudoInverse * C) *ᵥ y := by
          symm
          simp only [← mulVec_mulVec]
          rw [dotProduct_mulVec, ← mulVec_transpose, hCT]
      _ = y ⬝ᵥ (C * (C * C.hermitianPseudoInverse * C)) *ᵥ y := by
          simp only [Matrix.mul_assoc]
      _ = y ⬝ᵥ M *ᵥ y := by
          rw [mul_hermitianPseudoInverse_mul hC, ← sq, hCC]
      _ = y ⬝ᵥ (M * M.hermitianPseudoInverse * M) *ᵥ y := by
          rw [mul_hermitianPseudoInverse_mul hMH]
      _ = (M *ᵥ y) ⬝ᵥ M.hermitianPseudoInverse *ᵥ (M *ᵥ y) := by
          simp only [← mulVec_mulVec]
          rw [dotProduct_mulVec, ← mulVec_transpose, hMT]
      _ = allocMinVar ℐ S a (fun I ↦ (n I : ℝ)) := by
          rw [hy, allocMinVar_def]
  rw [← hlim_val]
  exact hlim_qf.congr' hev.symm

/-- `allocMinVar` lower-bounds the supremum Bayes risk over Gaussian priors. -/
theorem allocMinVar_le_iSup_bayesRisk {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : CoversSupport ℐ a n) :
    ENNReal.ofReal (allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) ≤
      ⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
        bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π := by
  have hlim : Tendsto (fun ε : ℝ ↦
        ENNReal.ofReal (a ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ) +
          infoMatrix ℐ S (fun I ↦ (n I : ℝ)))⁻¹ *ᵥ a))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (allocMinVar ℐ S a (fun I ↦ (n I : ℝ))))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_quadForm_reg_inv_infoMatrix hS hcov)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (a ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ) +
        infoMatrix ℐ S (fun I ↦ (n I : ℝ)))⁻¹ *ᵥ a) ≤
      ⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
        bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let π := multivariateGaussian 0 (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))
    exact (bayesRisk_gaussianPrior_ge ℐ hS a n hε).trans (le_iSup₂_of_le π inferInstance le_rfl)
  exact le_of_tendsto hlim hbound

end BayesLowerBound

/-! ### 2. Lemma 1, Theorem 1, and Minimax Equivalence -/

section MainTheorems

variable {k m : ℕ}

/-- Achievable branch of `\label{lemma:1}`: when `S.PosDef` and `CoversSupport ℐ a n`,
`allocMinimaxMSE` equals `ENNReal.ofReal (allocMinVar ℐ S a (fun I ↦ (n I : ℝ)))`. -/
theorem allocMinimaxMSE_eq_of_coversSupport {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : CoversSupport ℐ a n) :
    allocMinimaxMSE ℐ S a n = ENNReal.ofReal (allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) := by
  refine le_antisymm (allocMinimaxMSE_le_allocMinVar hS hcov) ?_
  exact (allocMinVar_le_iSup_bayesRisk hS hcov).trans <|
    (iSup_bayesRisk_le_minimaxRisk (quadLoss a) (gaussianSampleKernel ℐ S n)).trans <|
    (minimaxRisk_gaussianSampleKernel_le_covDistSampleKernel ℐ hS.posSemidef a n).trans
      (minimaxRisk_covDistSampleKernel_le_allocMinimaxMSE ℐ S a n)

/-- Fixed-allocation minimax MSE equals the infimum of `ENNReal.ofReal (multiPPIRisk ℐ S n lam)`
over all algebraically unbiased weights `lam`. -/
theorem allocMinimaxMSE_eq_iInf_multiPPIRisk {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) :
    allocMinimaxMSE ℐ S a n =
      ⨅ lam, ⨅ (_ : IsAlgUnbiased ℐ a n lam), ENNReal.ofReal (multiPPIRisk ℐ S n lam) := by
  by_cases hcov : CoversSupport ℐ a n
  · rw [allocMinimaxMSE_eq_of_coversSupport hS hcov]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun lam hlam ↦ ?_
      exact ENNReal.ofReal_le_ofReal (allocMinVar_le_multiPPIRisk hS hlam)
    · refine iInf₂_le_of_le (optWeights ℐ S a (fun I ↦ (n I : ℝ)))
        (isAlgUnbiased_optWeights hS hcov) ?_
      rw [multiPPIRisk_optWeights hS hcov]
  · rw [not_coversSupport_allocMinimaxMSE_eq_top hS hcov]
    have hno : ¬ ∃ lam, IsAlgUnbiased ℐ a n lam := by
      rwa [exists_isAlgUnbiased_iff]
    push Not at hno
    symm
    simp only [iInf_eq_top, hno, IsEmpty.forall_iff, implies_true]

/-- Fixed-allocation minimax MSE equals the infimum over distributionally unbiased MultiPPI
estimators (`IsUnbiased`). -/
theorem allocMinimaxMSE_eq_iInf_unbiased_multiPPIRisk {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) :
    allocMinimaxMSE ℐ S a n =
      ⨅ lam, ⨅ (_ : IsUnbiased ℐ a n lam), ENNReal.ofReal (multiPPIRisk ℐ S n lam) := by
  rw [allocMinimaxMSE_eq_iInf_multiPPIRisk hS a n]
  simp_rw [isUnbiased_iff_isAlgUnbiased]

/-- Complete decision-theoretic minimax bridge: the supremum Bayes risk over Gaussian priors,
`ProbabilityTheory.minimaxRisk` on the Gaussian sub-model, `ProbabilityTheory.minimaxRisk` over
`covDistSet S`, and `allocMinimaxMSE` all coincide. -/
theorem iSup_bayesRisk_eq_minimaxRisk_eq_allocMinimaxMSE {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) :
    (⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
        bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π) =
      minimaxRisk (quadLoss a) (gaussianSampleKernel ℐ S n) ∧
    minimaxRisk (quadLoss a) (gaussianSampleKernel ℐ S n) =
      minimaxRisk (covDistLoss a) (covDistSampleKernel ℐ S n) ∧
    minimaxRisk (covDistLoss a) (covDistSampleKernel ℐ S n) = allocMinimaxMSE ℐ S a n := by
  have h1 : (⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
      bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π) ≤
      minimaxRisk (quadLoss a) (gaussianSampleKernel ℐ S n) :=
    iSup_bayesRisk_le_minimaxRisk _ _
  have h2 : minimaxRisk (quadLoss a) (gaussianSampleKernel ℐ S n) ≤
      minimaxRisk (covDistLoss a) (covDistSampleKernel ℐ S n) :=
    minimaxRisk_gaussianSampleKernel_le_covDistSampleKernel ℐ hS.posSemidef a n
  have h3 : minimaxRisk (covDistLoss a) (covDistSampleKernel ℐ S n) ≤ allocMinimaxMSE ℐ S a n :=
    minimaxRisk_covDistSampleKernel_le_allocMinimaxMSE ℐ S a n
  have hback : allocMinimaxMSE ℐ S a n ≤
      ⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
        bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π := by
    by_cases hcov : CoversSupport ℐ a n
    · rw [allocMinimaxMSE_eq_of_coversSupport hS hcov]
      exact allocMinVar_le_iSup_bayesRisk hS hcov
    · rw [not_coversSupport_iSup_bayesRisk_eq_top S hcov]
      exact le_top
  exact ⟨le_antisymm h1 (h2.trans (h3.trans hback)),
    le_antisymm h2 (h3.trans (hback.trans h1)),
    le_antisymm h3 (hback.trans (h1.trans h2))⟩

/-- Reduction of `budgetMinimaxMSE` to `allocMinimaxMSE` over budget-satisfying allocations
(`proofs.tex` lines 30–37). -/
theorem budgetMinimaxMSE_eq_iInf_allocMinimaxMSE (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    budgetMinimaxMSE ℐ c B S a =
      ⨅ n, ⨅ (_ : SatisfiesBudget ℐ c B n), allocMinimaxMSE ℐ S a n := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun n hn ↦ ?_
    rw [allocMinimaxMSE_def, budgetMinimaxMSE_def]
    refine le_iInf fun T ↦ ?_
    exact iInf_le_of_le ⟨n, hn, T⟩ le_rfl
  · rw [budgetMinimaxMSE_def]
    refine le_iInf fun T ↦ ?_
    refine iInf₂_le_of_le T.n T.satisfies_budget ?_
    rw [allocMinimaxMSE_def]
    exact iInf_le_of_le T.estimator le_rfl

/-- Equivalence between `\label{eqn:minimax}` and `\label{eqn:linear}`: for `S.PosDef`,
`budgetMinimaxMSE` equals the infimum MSE over all budget-satisfying unbiased linear MultiPPI
estimators. -/
theorem budgetMinimaxMSE_eq_iInf_multiPPIRisk (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ) :
    budgetMinimaxMSE ℐ c B S a =
      ⨅ n, ⨅ (_ : SatisfiesBudget ℐ c B n), ⨅ lam, ⨅ (_ : IsAlgUnbiased ℐ a n lam),
        ENNReal.ofReal (multiPPIRisk ℐ S n lam) := by
  rw [budgetMinimaxMSE_eq_iInf_allocMinimaxMSE]
  simp_rw [allocMinimaxMSE_eq_iInf_multiPPIRisk hS a]

/-- Distributionally unbiased (`IsUnbiased`) formulation of the equivalence between
`\label{eqn:minimax}` and `\label{eqn:linear}`. -/
theorem budgetMinimaxMSE_eq_iInf_unbiased_multiPPIRisk (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ) :
    budgetMinimaxMSE ℐ c B S a =
      ⨅ n, ⨅ (_ : SatisfiesBudget ℐ c B n), ⨅ lam, ⨅ (_ : IsUnbiased ℐ a n lam),
        ENNReal.ofReal (multiPPIRisk ℐ S n lam) := by
  rw [budgetMinimaxMSE_eq_iInf_multiPPIRisk ℐ c B hS a]
  simp_rw [isUnbiased_iff_isAlgUnbiased]

/-- **Theorem 1**: when `S.PosDef` and a budget-satisfying covering allocation
exists, `budgetMinimaxMSE ℐ c B S a` equals `ENNReal.ofReal (optimalVariance ℐ c B S a)`. -/
theorem budgetMinimaxMSE_eq_optimalVariance (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ)
    (hne : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n) :
    budgetMinimaxMSE ℐ c B S a = ENNReal.ofReal (optimalVariance ℐ c B S a) := by
  refine le_antisymm ?_ ?_
  · rw [budgetMinimaxMSE_eq_iInf_allocMinimaxMSE]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hne_img : ((fun n : Finset (Fin k) → ℕ ↦
        allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) ''
        {n | SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n}).Nonempty :=
      let ⟨n₀, hn₀⟩ := hne
      ⟨_, ⟨n₀, hn₀, rfl⟩⟩
    obtain ⟨_, ⟨n, ⟨hBn, hcovn⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne_img
      (optimalVariance_def ℐ c B S a ▸ lt_add_of_pos_right (optimalVariance ℐ c B S a) hε_real)
    refine iInf₂_le_of_le n hBn ?_
    rw [allocMinimaxMSE_eq_of_coversSupport hS hcovn]
    rw [← optimalVariance_def] at hlt
    calc ENNReal.ofReal (allocMinVar ℐ S a fun I ↦ (n I : ℝ))
        ≤ ENNReal.ofReal (optimalVariance ℐ c B S a + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hlt.le
      _ = ENNReal.ofReal (optimalVariance ℐ c B S a) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (optimalVariance_nonneg ℐ c B hS.posSemidef a) hε_real.le,
            ENNReal.ofReal_coe_nnreal]
  · rw [budgetMinimaxMSE_eq_iInf_allocMinimaxMSE]
    refine le_iInf₂ fun n hBn ↦ ?_
    by_cases hcovn : CoversSupport ℐ a n
    · rw [allocMinimaxMSE_eq_of_coversSupport hS hcovn]
      exact ENNReal.ofReal_le_ofReal (optimalVariance_le_allocMinVar hS.posSemidef hBn hcovn)
    · rw [not_coversSupport_allocMinimaxMSE_eq_top hS hcovn]
      exact le_top

/-- Infeasible-coverage branch of Theorem 1: if `S.PosDef` and no allocation satisfies both
`SatisfiesBudget ℐ c B n` and `CoversSupport ℐ a n`, then every `BudgetEstimator` has infinite
worst-case MSE and `budgetMinimaxMSE ℐ c B S a = ⊤`. -/
theorem budgetMinimaxMSE_eq_top_of_not_exists_covering (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ)
    (hno : ¬ ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n) :
    budgetMinimaxMSE ℐ c B S a = ⊤ ∧
      ∀ T : BudgetEstimator ℐ c B, (⨆ P ∈ covDistSet S, estimatorMSE a P T.n T.estimator.est) = ⊤ :=
  by
  have hall : ∀ T : BudgetEstimator ℐ c B,
      (⨆ P ∈ covDistSet S, estimatorMSE a P T.n T.estimator.est) = ⊤ := fun T ↦
    not_coversSupport_iSup_estimatorMSE_eq_top hS (fun hcov ↦ hno ⟨T.n, T.satisfies_budget, hcov⟩)
      T.estimator
  refine ⟨?_, hall⟩
  rw [budgetMinimaxMSE_def]
  simp_rw [hall]
  exact iInf_top

/-- **Minimax attainment**: under nonnegative costs with at least one positive
cost coordinate per subset in `ℐ`, `S.PosDef`, and existence of a feasible covering allocation,
an explicit `BudgetEstimator` using `optWeights` attains `optimalVariance ℐ c B S a` and
`budgetMinimaxMSE ℐ c B S a`, equal to the minimum variance/MSE over all budget-satisfying
unbiased linear MultiPPI estimators. -/
theorem exists_budgetEstimator_attaining_optimalVariance (ℐ : Finset (Finset (Fin k)))
    {c : Finset (Fin k) → Fin m → ℝ} (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ)
    (hne : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n) :
    ∃ T : BudgetEstimator ℐ c B, ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
      (∀ I ∉ ℐ, T.n I = 0) ∧
      T.estimator = multiPPIAllocEst ℐ T.n lam ∧
      IsUnbiased ℐ a T.n lam ∧
      (∀ P ∈ covDistSet S,
        Var[T.estimator.est; sampleMeasure ℐ T.n P] = optimalVariance ℐ c B S a ∧
        estimatorMSE a P T.n T.estimator.est = ENNReal.ofReal (optimalVariance ℐ c B S a)) ∧
      (⨆ P ∈ covDistSet S, estimatorMSE a P T.n T.estimator.est) =
        budgetMinimaxMSE ℐ c B S a ∧
      (∀ (n : Finset (Fin k) → ℕ) (lam' : ∀ I : Finset (Fin k), I → ℝ),
        SatisfiesBudget ℐ c B n → IsUnbiased ℐ a n lam' →
        ∀ P ∈ covDistSet S,
          Var[T.estimator.est; sampleMeasure ℐ T.n P] ≤
            Var[multiPPIFun ℐ n lam'; sampleMeasure ℐ n P]) := by
  obtain ⟨n_opt, hzero, hB_opt, hcov_opt, hval_opt, hmin_opt⟩ :=
    exists_eq_optimalVariance hc_nonneg hc_pos S a hne
  let lam_opt := optWeights ℐ S a (fun I ↦ (n_opt I : ℝ))
  let T_opt : BudgetEstimator ℐ c B := ⟨n_opt, hB_opt, multiPPIAllocEst ℐ n_opt lam_opt⟩
  have hlam_alg : IsAlgUnbiased ℐ a n_opt lam_opt := isAlgUnbiased_optWeights hS hcov_opt
  have hlam_unb : IsUnbiased ℐ a n_opt lam_opt :=
    (isUnbiased_iff_isAlgUnbiased ℐ a n_opt lam_opt).mpr hlam_alg
  have hrisk_opt : multiPPIRisk ℐ S n_opt lam_opt = optimalVariance ℐ c B S a :=
    (multiPPIRisk_optWeights hS hcov_opt).trans hval_opt
  have hest_opt : T_opt.estimator.est = multiPPIFun ℐ n_opt lam_opt :=
    multiPPIAllocEst_est ℐ n_opt lam_opt
  refine ⟨T_opt, lam_opt, hzero, rfl, hlam_unb, fun P hP ↦ ?_, ?_, fun n lam' hBn hlam' P hP ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hest_opt, variance_multiPPIFun ℐ hP n_opt lam_opt, hrisk_opt]
    · rw [hest_opt, estimatorMSE_multiPPIFun_eq ℐ hP hlam_alg, hrisk_opt]
  · have heach (P : Measure (EuclideanSpace ℝ (Fin k))) (hP : P ∈ covDistSet S) :
        estimatorMSE a P T_opt.n T_opt.estimator.est =
          ENNReal.ofReal (optimalVariance ℐ c B S a) := by
      rw [hest_opt, estimatorMSE_multiPPIFun_eq ℐ hP hlam_alg, hrisk_opt]
    obtain ⟨P₀, hP₀⟩ : ∃ P₀, P₀ ∈ covDistSet S :=
      ⟨multivariateGaussian 0 S, multivariateGaussian_mem_covDistSet 0 hS.posSemidef⟩
    rw [budgetMinimaxMSE_eq_optimalVariance ℐ c B hS a hne]
    exact le_antisymm (iSup₂_le fun P hP ↦ (heach P hP).le)
      (le_iSup₂_of_le P₀ hP₀ (heach P₀ hP₀).ge)
  · rw [hest_opt, variance_multiPPIFun ℐ hP n_opt lam_opt,
      variance_multiPPIFun ℐ hP n lam', hrisk_opt]
    have hlam'_alg : IsAlgUnbiased ℐ a n lam' :=
      (isUnbiased_iff_isAlgUnbiased ℐ a n lam').mp hlam'
    have hcov_n : CoversSupport ℐ a n :=
      (exists_isAlgUnbiased_iff ℐ a n).mp ⟨lam', hlam'_alg⟩
    exact (hval_opt.symm.trans_le (hmin_opt n hBn hcov_n)).trans
      (allocMinVar_le_multiPPIRisk hS hlam'_alg)

/-- Single-budget minimax theorem: specialization of
`budgetMinimaxMSE_eq_optimalVariance` to a single scalar budget `SatisfiesSingleBudget ℐ c₁ B₁`. -/
theorem singleBudgetMinimaxMSE_eq_optimalVariance (ℐ : Finset (Finset (Fin k)))
    (c₁ : Finset (Fin k) → ℝ) (B₁ : ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ)
    (hne : ∃ n, SatisfiesSingleBudget ℐ c₁ B₁ n ∧ CoversSupport ℐ a n) :
    budgetMinimaxMSE ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ B₁) S a =
      ENNReal.ofReal (optimalVariance ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ B₁) S a) := by
  refine budgetMinimaxMSE_eq_optimalVariance ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ B₁) hS a ?_
  obtain ⟨n, hnB, hncov⟩ := hne
  exact ⟨n, (satisfiesSingleBudget_iff_satisfiesBudget ℐ c₁ B₁ n).mp hnB, hncov⟩

/-- Single-budget minimax attainment: under strictly positive costs
`0 < c₁ I` on `ℐ` and `S.PosDef`, an explicit single-budget-satisfying MultiPPI estimator attains
`optimalVariance` and `budgetMinimaxMSE` across all `P ∈ covDistSet S`. -/
theorem exists_singleBudgetEstimator_attaining_optimalVariance (ℐ : Finset (Finset (Fin k)))
    {c₁ : Finset (Fin k) → ℝ} (hc_pos : ∀ I ∈ ℐ, 0 < c₁ I) (B₁ : ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (a : Fin k → ℝ)
    (hne : ∃ n, SatisfiesSingleBudget ℐ c₁ B₁ n ∧ CoversSupport ℐ a n) :
    ∃ T : BudgetEstimator ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ B₁),
      ∃ lam : ∀ I : Finset (Fin k), I → ℝ,
      SatisfiesSingleBudget ℐ c₁ B₁ T.n ∧
      T.estimator = multiPPIAllocEst ℐ T.n lam ∧
      IsUnbiased ℐ a T.n lam ∧
      (∀ P ∈ covDistSet S,
        Var[T.estimator.est; sampleMeasure ℐ T.n P] =
          optimalVariance ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ B₁) S a ∧
        estimatorMSE a P T.n T.estimator.est =
          ENNReal.ofReal (optimalVariance ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ B₁) S a)) ∧
      (⨆ P ∈ covDistSet S, estimatorMSE a P T.n T.estimator.est) =
        budgetMinimaxMSE ℐ (fun I _ ↦ c₁ I) (fun _ : Fin 1 ↦ B₁) S a := by
  let c : Finset (Fin k) → Fin 1 → ℝ := fun I _ ↦ c₁ I
  let B : Fin 1 → ℝ := fun _ ↦ B₁
  have hne' : ∃ n, SatisfiesBudget ℐ c B n ∧ CoversSupport ℐ a n := by
    obtain ⟨n, hnB, hncov⟩ := hne
    exact ⟨n, (satisfiesSingleBudget_iff_satisfiesBudget ℐ c₁ B₁ n).mp hnB, hncov⟩
  obtain ⟨T, lam, _, hest, hunb, hvar, hmax, _⟩ :=
    exists_budgetEstimator_attaining_optimalVariance ℐ (c := c)
      (fun I hI _ ↦ (hc_pos I hI).le) (fun I hI ↦ ⟨0, hc_pos I hI⟩) B hS a hne'
  exact ⟨T, lam, (satisfiesSingleBudget_iff_satisfiesBudget ℐ c₁ B₁ T.n).mpr T.satisfies_budget,
    hest, hunb, hvar, hmax⟩

end MainTheorems

end Papers.arxiv_2603_27414
