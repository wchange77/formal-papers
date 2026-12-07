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

public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2603_27414.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.NNReal.Lemmas
import Papers.arxiv_2603_27414.CoordSupport
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Topology.Instances.Matrix

/-!
# Minimax Risk Setup, Unbounded Branch, and Gaussian Conjugate Density Factorization

Fixed-allocation minimax MSE (`allocMinimaxMSE`), budget-constrained minimax MSE
(`budgetMinimaxMSE`), decision-theoretic bridges to `ProbabilityTheory.minimaxRisk` and
`ProbabilityTheory.bayesRisk`, the unbounded MSE branch when `¬ CoversSupport ℐ a n`, and
normal-normal conjugate posterior factorization for `arXiv:2603.27414v1`.

## Main declarations

* `Papers.arxiv_2603_27414.allocMinimaxMSE`, `Papers.arxiv_2603_27414.budgetMinimaxMSE`,
  `Papers.arxiv_2603_27414.quadLoss`, `Papers.arxiv_2603_27414.gaussianSampleKernel`,
  `Papers.arxiv_2603_27414.covDistLoss`, `Papers.arxiv_2603_27414.covDistSampleKernel`.
* `Papers.arxiv_2603_27414.minimaxRisk_gaussianSampleKernel_le_covDistSampleKernel`,
  `Papers.arxiv_2603_27414.minimaxRisk_covDistSampleKernel_le_allocMinimaxMSE`,
  `Papers.arxiv_2603_27414.allocMinimaxMSE_le_multiPPIRisk`,
  `Papers.arxiv_2603_27414.allocMinimaxMSE_le_allocMinVar`.
* `Papers.arxiv_2603_27414.not_coversSupport_iSup_estimatorMSE_eq_top`,
  `Papers.arxiv_2603_27414.not_coversSupport_allocMinimaxMSE_eq_top`,
  `Papers.arxiv_2603_27414.not_coversSupport_iSup_bayesRisk_eq_top`.
* `Papers.arxiv_2603_27414.coordProjCLM`, `Papers.arxiv_2603_27414.dataSampleDensity`,
  `Papers.arxiv_2603_27414.sampleMeasure_multivariateGaussian_eq_withDensity`,
  `Papers.arxiv_2603_27414.prior_mul_dataSampleDensity_eq`,
  `Papers.arxiv_2603_27414.lintegral_quadLoss_multivariateGaussian_eq`,
  `Papers.arxiv_2603_27414.lintegral_quadLoss_multivariateGaussian_ge`.

## Source correspondence

* `sections/draft_charlie_method.tex`: `\label{eqn:minimax}`, `\label{eqn:linear}`.
* `sections/appendix/proofs.tex`: `\label{lemma:1}` (lines 5–60).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Minimax MSE objectives and decision-theoretic risk kernels -/

section MinimaxSetup

variable {k m : ℕ}

/-- Fixed-allocation minimax MSE over all `AllocEstimator ℐ n` and distributions in
`covDistSet S`. -/
noncomputable def allocMinimaxMSE (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) : ℝ≥0∞ :=
  ⨅ T : AllocEstimator ℐ n, ⨆ P ∈ covDistSet S, estimatorMSE a P n T.est

/-- Definitional expansion of `allocMinimaxMSE`. -/
theorem allocMinimaxMSE_def (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) :
    allocMinimaxMSE ℐ S a n =
      ⨅ T : AllocEstimator ℐ n, ⨆ P ∈ covDistSet S, estimatorMSE a P n T.est := by rfl

/-- Budget-constrained minimax MSE over all `BudgetEstimator ℐ c B` and distributions in
`covDistSet S`. -/
noncomputable def budgetMinimaxMSE (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) : ℝ≥0∞ :=
  ⨅ T : BudgetEstimator ℐ c B, ⨆ P ∈ covDistSet S, estimatorMSE a P T.n T.estimator.est

/-- Definitional expansion of `budgetMinimaxMSE`. -/
theorem budgetMinimaxMSE_def (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B : Fin m → ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    budgetMinimaxMSE ℐ c B S a =
      ⨅ T : BudgetEstimator ℐ c B, ⨆ P ∈ covDistSet S, estimatorMSE a P T.n T.estimator.est := by
  rfl

/-- Squared-error loss `(y - a ⬝ᵥ μ.ofLp) ^ 2` for estimating `aᵀ μ` on
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def quadLoss (a : Fin k → ℝ) (μ : EuclideanSpace ℝ (Fin k)) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((y - a ⬝ᵥ μ.ofLp) ^ 2)

/-- Definitional expansion of `quadLoss`. -/
theorem quadLoss_def (a : Fin k → ℝ) (μ : EuclideanSpace ℝ (Fin k)) (y : ℝ) :
    quadLoss a μ y = ENNReal.ofReal ((y - a ⬝ᵥ μ.ofLp) ^ 2) := by rfl

@[fun_prop]
theorem measurable_quadLoss (a : Fin k → ℝ) :
    Measurable (Function.uncurry (quadLoss a)) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ (p.2 - a ⬝ᵥ p.1.ofLp) ^ 2) :=
    by fun_prop
  exact hcont.measurable.ennreal_ofReal

/-- Squared-error loss `(y - targetParam a P.1) ^ 2` indexed by `P ∈ covDistSet S`. -/
noncomputable def covDistLoss (a : Fin k → ℝ) {S : Matrix (Fin k) (Fin k) ℝ}
    (P : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S}) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((y - targetParam a P.1) ^ 2)

/-- Definitional expansion of `covDistLoss`. -/
theorem covDistLoss_def (a : Fin k → ℝ) {S : Matrix (Fin k) (Fin k) ℝ}
    (P : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S}) (y : ℝ) :
    covDistLoss a P y = ENNReal.ofReal ((y - targetParam a P.1) ^ 2) := by rfl

private lemma measurable_sampleMeasure_probabilityMeasure (ℐ : Finset (Finset (Fin k)))
    (n : Finset (Fin k) → ℕ) :
    Measurable fun P : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) ↦
      sampleMeasure ℐ n (P : Measure (EuclideanSpace ℝ (Fin k))) := by
  let νI (I : ℐ) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) :
      ProbabilityMeasure (Fin (n I.1) → (I.1 → ℝ)) :=
    ⟨Measure.pi fun _ : Fin (n I.1) ↦ (P : Measure (EuclideanSpace ℝ (Fin k))).map
        (coordProj I.1), by infer_instance⟩
  have hνI (I : ℐ) : Measurable (νI I) := by
    let μI (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) : ProbabilityMeasure (I.1 → ℝ) :=
      ⟨(P : Measure (EuclideanSpace ℝ (Fin k))).map (coordProj I.1),
        (Measure.isProbabilityMeasure_map_iff (measurable_coordProj I.1).aemeasurable).mpr
          P.prop⟩
    have hμI : Measurable μI :=
      ((Measure.measurable_map (coordProj I.1) (measurable_coordProj I.1)).comp
        measurable_subtype_coe).subtype_mk
    have hpi := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
      (m := n I.1) μI hμI
    have hpi_eq : (fun ω ↦ (ProbabilityMeasure.pi fun _ : Fin (n I.1) ↦ μI ω).toMeasure) =
        fun ω ↦ (νI I ω : Measure (Fin (n I.1) → (I.1 → ℝ))) := by
      ext ω : 1
      rw [ProbabilityMeasure.toMeasure_pi]
      rfl
    rw [hpi_eq] at hpi
    exact hpi.subtype_mk
  have hpi := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure νI hνI
  have hpi_eq : (fun ω ↦ (ProbabilityMeasure.pi fun I : ℐ ↦ νI I ω).toMeasure) =
      fun P : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) ↦
        sampleMeasure ℐ n P.toMeasure := by
    ext P : 1
    rw [ProbabilityMeasure.toMeasure_pi, sampleMeasure_def]
    rfl
  rwa [hpi_eq] at hpi

/-- Data-generating Markov kernel `μ ↦ sampleMeasure ℐ n (multivariateGaussian μ S)`. -/
noncomputable def gaussianSampleKernel (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ) :
    Kernel (EuclideanSpace ℝ (Fin k)) (SampleSpace ℐ n) where
  toFun μ := sampleMeasure ℐ n (multivariateGaussian μ S)
  measurable' := by
    have hgauss : Measurable fun μ : EuclideanSpace ℝ (Fin k) ↦
        (⟨multivariateGaussian μ S, inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) :=
      (measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)).subtype_mk
    exact (measurable_sampleMeasure_probabilityMeasure ℐ n).comp hgauss

@[simp]
theorem gaussianSampleKernel_apply (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ)
    (μ : EuclideanSpace ℝ (Fin k)) :
    gaussianSampleKernel ℐ S n μ = sampleMeasure ℐ n (multivariateGaussian μ S) := by rfl

scoped instance instIsMarkovKernelGaussianSampleKernel (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ) :
    IsMarkovKernel (gaussianSampleKernel ℐ S n) :=
  ⟨fun μ ↦ by rw [gaussianSampleKernel_apply]; infer_instance⟩

/-- Data-generating Markov kernel `P ↦ sampleMeasure ℐ n P.1` over `covDistSet S`. -/
noncomputable def covDistSampleKernel (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ) :
    Kernel {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S} (SampleSpace ℐ n) where
  toFun P := sampleMeasure ℐ n P.1
  measurable' := by
    have hprob : Measurable fun P : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S} ↦
        (⟨P.1, (mem_covDistSet_iff.mp P.2).1⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) :=
      measurable_subtype_coe.subtype_mk
    exact (measurable_sampleMeasure_probabilityMeasure ℐ n).comp hprob

@[simp]
theorem covDistSampleKernel_apply (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ)
    (P : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S}) :
    covDistSampleKernel ℐ S n P = sampleMeasure ℐ n P.1 := by rfl

scoped instance instIsMarkovKernelCovDistSampleKernel (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ) :
    IsMarkovKernel (covDistSampleKernel ℐ S n) :=
  ⟨fun P ↦ by
    have : IsProbabilityMeasure P.1 := (mem_covDistSet_iff.mp P.2).1
    rw [covDistSampleKernel_apply]; infer_instance⟩

private lemma lintegral_comp_deterministic_est {Θ : Type*} [MeasurableSpace Θ]
    {ℐ : Finset (Finset (Fin k))} {n : Finset (Fin k) → ℕ}
    (Pker : Kernel Θ (SampleSpace ℐ n)) (T : AllocEstimator ℐ n)
    (ℓ : Θ → ℝ → ℝ≥0∞) (hℓ : ∀ θ, Measurable (ℓ θ)) (θ : Θ) :
    ∫⁻ y, ℓ θ y ∂((Kernel.deterministic T.est T.measurable_est ∘ₖ Pker) θ) =
      ∫⁻ z, ℓ θ (T.est z) ∂Pker θ := by
  rw [Kernel.lintegral_comp _ _ _ (hℓ θ)]
  refine lintegral_congr fun z ↦ ?_
  rw [Kernel.deterministic_apply, lintegral_dirac' _ (hℓ θ)]

/-- `ProbabilityTheory.minimaxRisk` on the Gaussian sub-model is at most `minimaxRisk` over
`covDistSet S`. -/
theorem minimaxRisk_gaussianSampleKernel_le_covDistSampleKernel
    (ℐ : Finset (Finset (Fin k))) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) :
    minimaxRisk (quadLoss a) (gaussianSampleKernel ℐ S n) ≤
      minimaxRisk (covDistLoss a) (covDistSampleKernel ℐ S n) := by
  rw [minimaxRisk, minimaxRisk]
  refine iInf₂_mono' fun κ hκ ↦ ⟨κ, hκ, iSup_le fun μ ↦ ?_⟩
  let Pμ : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S} :=
    ⟨multivariateGaussian μ S, multivariateGaussian_mem_covDistSet μ hS⟩
  have heq : ∫⁻ y, quadLoss a μ y ∂((κ ∘ₖ gaussianSampleKernel ℐ S n) μ) =
      ∫⁻ y, covDistLoss a Pμ y ∂((κ ∘ₖ covDistSampleKernel ℐ S n) Pμ) := by
    have hcomp : (κ ∘ₖ gaussianSampleKernel ℐ S n) μ = (κ ∘ₖ covDistSampleKernel ℐ S n) Pμ := by
      ext s hs
      rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs]
      rfl
    rw [hcomp]
    refine lintegral_congr fun y ↦ ?_
    simp [quadLoss_def, covDistLoss_def, Pμ]
  rw [heq]
  exact le_iSup (fun P ↦ ∫⁻ y, covDistLoss a P y ∂((κ ∘ₖ covDistSampleKernel ℐ S n) P)) Pμ

/-- `ProbabilityTheory.minimaxRisk` over `covDistSet S` is at most `allocMinimaxMSE`. -/
theorem minimaxRisk_covDistSampleKernel_le_allocMinimaxMSE
    (ℐ : Finset (Finset (Fin k))) (S : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin k → ℝ) (n : Finset (Fin k) → ℕ) :
    minimaxRisk (covDistLoss a) (covDistSampleKernel ℐ S n) ≤ allocMinimaxMSE ℐ S a n := by
  rw [minimaxRisk, allocMinimaxMSE_def]
  refine le_iInf fun T ↦ ?_
  let κ := Kernel.deterministic T.est T.measurable_est
  refine iInf₂_le_of_le κ inferInstance ?_
  have h1 : (⨆ P : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S},
      ∫⁻ y, covDistLoss a P y ∂((κ ∘ₖ covDistSampleKernel ℐ S n) P)) =
      ⨆ P : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S},
        estimatorMSE a P.1 n T.est := by
    refine iSup_congr fun P ↦ ?_
    rw [lintegral_comp_deterministic_est (covDistSampleKernel ℐ S n) T (covDistLoss a)
      (fun Q ↦ by unfold covDistLoss; fun_prop) P, covDistSampleKernel_apply,
      estimatorMSE_def]
    refine lintegral_congr fun z ↦ ?_
    rw [covDistLoss_def]
  have h2 : (⨆ P : {Q : Measure (EuclideanSpace ℝ (Fin k)) // Q ∈ covDistSet S},
      estimatorMSE a P.1 n T.est) = ⨆ P ∈ covDistSet S, estimatorMSE a P n T.est :=
    (iSup_subtype' (p := fun P ↦ P ∈ covDistSet S)
      (f := fun P _ ↦ estimatorMSE a P n T.est)).symm
  exact (h1.trans h2).le

/-- Any algebraically unbiased linear MultiPPI estimator upper-bounds `allocMinimaxMSE`. -/
theorem allocMinimaxMSE_le_multiPPIRisk (ℐ : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    {lam : ∀ I : Finset (Fin k), I → ℝ} (hlam : IsAlgUnbiased ℐ a n lam) :
    allocMinimaxMSE ℐ S a n ≤ ENNReal.ofReal (multiPPIRisk ℐ S n lam) := by
  rw [allocMinimaxMSE_def]
  refine iInf_le_of_le (multiPPIAllocEst ℐ n lam) (iSup₂_le fun P hP ↦ ?_)
  rw [multiPPIAllocEst_est, estimatorMSE_multiPPIFun_eq ℐ hP hlam]

/-- When `S.PosDef` and `CoversSupport ℐ a n`, `optWeights` upper-bounds `allocMinimaxMSE` by
`ENNReal.ofReal (allocMinVar ...)`. -/
theorem allocMinimaxMSE_le_allocMinVar {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : CoversSupport ℐ a n) :
    allocMinimaxMSE ℐ S a n ≤ ENNReal.ofReal (allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) := by
  calc allocMinimaxMSE ℐ S a n
      ≤ ENNReal.ofReal (multiPPIRisk ℐ S n (optWeights ℐ S a (fun I ↦ (n I : ℝ)))) :=
        allocMinimaxMSE_le_multiPPIRisk ℐ (isAlgUnbiased_optWeights hS hcov)
    _ = ENNReal.ofReal (allocMinVar ℐ S a (fun I ↦ (n I : ℝ))) := by
        rw [multiPPIRisk_optWeights hS hcov]

end MinimaxSetup

/-! ### 2. Unbounded MSE when support coverage fails -/

section UnboundedBranch

variable {k : ℕ}

private lemma sampleMeasure_multivariateGaussian_add_of_not_covers
    (ℐ : Finset (Finset (Fin k))) (S : Matrix (Fin k) (Fin k) ℝ)
    (n : Finset (Fin k) → ℕ) {i₀ : Fin k} (hi₀ : ∀ I ∈ ℐ, 0 < n I → i₀ ∉ I) (t : ℝ) :
    sampleMeasure ℐ n (multivariateGaussian (WithLp.toLp 2 (Pi.single i₀ t)) S) =
      sampleMeasure ℐ n (multivariateGaussian 0 S) := by
  let μt : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single i₀ t)
  rw [sampleMeasure_def, sampleMeasure_def]
  congr 1
  ext I : 1
  by_cases hnI : 0 < n I.1
  · have hi₀I : i₀ ∉ I.1 := hi₀ I.1 I.2 hnI
    have hmap : (multivariateGaussian μt S).map (coordProj I.1) =
        (multivariateGaussian 0 S).map (coordProj I.1) := by
      have hshift : multivariateGaussian μt S =
          (multivariateGaussian 0 S).map (fun x ↦ μt + x) := by
        simp only [multivariateGaussian, zero_add]
        rw [Measure.map_map (measurable_const_add μt) (by fun_prop)]
        rfl
      rw [hshift, Measure.map_map (measurable_coordProj I.1) (measurable_const_add μt)]
      congr 1
      ext x j
      have hj : j.1 ≠ i₀ := fun h ↦ hi₀I (h ▸ j.2)
      simp [coordProj_apply, μt, hj]
    exact congrArg Measure.pi (funext fun _ ↦ hmap)
  · have hEmpty : IsEmpty (Fin (n I.1)) := ⟨fun j ↦ hnI (Nat.pos_of_ne_zero fun h ↦ by
      rw [h] at j; exact Fin.elim0 j)⟩
    ext s _
    by_cases hmem : (fun _ : Fin (n I.1) ↦ (0 : I.1 → ℝ)) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
        rwa [show x = fun _ ↦ 0 from funext fun j ↦ (hEmpty.false j).elim]
      rw [hs, measure_univ, measure_univ]
    · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hmem <| by
        rwa [show (fun _ ↦ (0 : I.1 → ℝ)) = x from funext fun j ↦ (hEmpty.false j).elim]
      rw [hs, measure_empty, measure_empty]

private lemma iSup_lintegral_shift_eq_top (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) :
    (⨆ t : ℝ, ∫⁻ y, ENNReal.ofReal ((y - c * t) ^ 2) ∂ν) = ⊤ := by
  by_contra hlt
  let M : ℝ≥0 := (⨆ t : ℝ, ∫⁻ y, ENNReal.ofReal ((y - c * t) ^ 2) ∂ν).toNNReal + 1
  have hltM : (⨆ t : ℝ, ∫⁻ y, ENNReal.ofReal ((y - c * t) ^ 2) ∂ν) < (M : ℝ≥0∞) := by
    have h1 : (⨆ t : ℝ, ∫⁻ y, ENNReal.ofReal ((y - c * t) ^ 2) ∂ν) =
        ((⨆ t : ℝ, ∫⁻ y, ENNReal.ofReal ((y - c * t) ^ 2) ∂ν).toNNReal : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hlt).symm
    rw [h1]
    exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
  have hUnion : (⋃ N : ℕ, Set.Icc (-(N : ℝ)) (N : ℝ)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge |y|
    refine ⟨N, ?_, (le_abs_self y).trans hN⟩
    linarith [neg_abs_le y]
  have hmono : Monotone (fun N : ℕ ↦ Set.Icc (-(N : ℝ)) (N : ℝ)) := fun m n hmn _ hx ↦
    ⟨(neg_le_neg (Nat.cast_le.mpr hmn)).trans hx.1, hx.2.trans (Nat.cast_le.mpr hmn)⟩
  have hlim : Tendsto (fun N : ℕ ↦ ν (Set.Icc (-(N : ℝ)) (N : ℝ))) atTop
      (𝓝 (ν (⋃ N : ℕ, Set.Icc (-(N : ℝ)) (N : ℝ)))) :=
    tendsto_measure_iUnion_atTop hmono
  rw [hUnion, measure_univ] at hlim
  obtain ⟨N, hN₀⟩ :=
    eventually_atTop.mp (hlim (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)))
  have hN : (1 / 2 : ℝ≥0∞) < ν (Set.Icc (-(N : ℝ)) (N : ℝ)) := hN₀ N le_rfl
  let C : ℝ := Real.sqrt (2 * (M : ℝ) + 1)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let t : ℝ := ((N : ℝ) + C) / c
  have hct : c * t = (N : ℝ) + C := mul_div_cancel₀ _ hc
  have hbound : ∀ y ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
      ENNReal.ofReal (C ^ 2) ≤ ENNReal.ofReal ((y - c * t) ^ 2) := fun y hy ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : C ≤ c * t - y := by linarith [hy.2]
    rw [show (y - c * t) ^ 2 = (c * t - y) ^ 2 by ring]
    exact pow_le_pow_left₀ hC hle 2
  have hle_M : (M : ℝ≥0∞) ≤ ⨆ s : ℝ, ∫⁻ y, ENNReal.ofReal ((y - c * s) ^ 2) ∂ν := by
    calc (M : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (M : ℝ) + 1) * (1 / 2 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one, one_div, add_mul,
            mul_right_comm 2 (M : ℝ≥0∞) 2⁻¹, ENNReal.mul_inv_cancel two_ne_zero (by norm_num)]
          simp
      _ = ENNReal.ofReal (C ^ 2) * (1 / 2 : ℝ≥0∞) := by
          rw [Real.sq_sqrt (by positivity)]
      _ ≤ ENNReal.ofReal (C ^ 2) * ν (Set.Icc (-(N : ℝ)) (N : ℝ)) := by
          gcongr
      _ = ∫⁻ _ in Set.Icc (-(N : ℝ)) (N : ℝ), ENNReal.ofReal (C ^ 2) ∂ν := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Set.Icc (-(N : ℝ)) (N : ℝ), ENNReal.ofReal ((y - c * t) ^ 2) ∂ν :=
          setLIntegral_mono' measurableSet_Icc hbound
      _ ≤ ∫⁻ y, ENNReal.ofReal ((y - c * t) ^ 2) ∂ν := setLIntegral_le_lintegral _ _
      _ ≤ ⨆ s : ℝ, ∫⁻ y, ENNReal.ofReal ((y - c * s) ^ 2) ∂ν :=
          le_iSup (fun s : ℝ ↦ ∫⁻ y, ENNReal.ofReal ((y - c * s) ^ 2) ∂ν) t
  exact (hltM.trans_le hle_M).false

/-- Unbounded MSE branch of `\label{lemma:1}`: when `S.PosDef` and `¬ CoversSupport ℐ a n`,
every `AllocEstimator ℐ n` has infinite worst-case MSE over `covDistSet S`. -/
theorem not_coversSupport_iSup_estimatorMSE_eq_top {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : ¬ CoversSupport ℐ a n) (T : AllocEstimator ℐ n) :
    (⨆ P ∈ covDistSet S, estimatorMSE a P n T.est) = ⊤ := by
  rw [coversSupport_iff] at hcov
  push Not at hcov
  obtain ⟨i₀, hai₀, hi₀⟩ := hcov
  let ν : Measure ℝ := (sampleMeasure ℐ n (multivariateGaussian 0 S)).map T.est
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff T.measurable_est.aemeasurable).mpr inferInstance
  rw [eq_top_iff, ← iSup_lintegral_shift_eq_top ν hai₀]
  refine iSup_le fun t ↦ ?_
  let μt : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single i₀ t)
  let Pt := multivariateGaussian μt S
  have hPt : Pt ∈ covDistSet S := multivariateGaussian_mem_covDistSet μt hS.posSemidef
  have htarget : targetParam a Pt = a i₀ * t := by
    simp [Pt, μt, targetParam_multivariateGaussian, dotProduct]
  have heq : ∫⁻ y, ENNReal.ofReal ((y - a i₀ * t) ^ 2) ∂ν = estimatorMSE a Pt n T.est := by
    rw [estimatorMSE_def, htarget,
      sampleMeasure_multivariateGaussian_add_of_not_covers ℐ S n hi₀ t,
      lintegral_map (by fun_prop) T.measurable_est]
  rw [heq]
  exact le_iSup₂_of_le Pt hPt le_rfl

/-- When `S.PosDef` and `¬ CoversSupport ℐ a n`, `allocMinimaxMSE ℐ S a n = ⊤`. -/
theorem not_coversSupport_allocMinimaxMSE_eq_top {ℐ : Finset (Finset (Fin k))}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : ¬ CoversSupport ℐ a n) : allocMinimaxMSE ℐ S a n = ⊤ := by
  rw [allocMinimaxMSE_def]
  simp_rw [not_coversSupport_iSup_estimatorMSE_eq_top hS hcov]
  exact iInf_top

/-- When `¬ CoversSupport ℐ a n`, even the supremum Bayes risk (and hence `minimaxRisk`) over
Gaussian priors is `⊤`. -/
theorem not_coversSupport_iSup_bayesRisk_eq_top {ℐ : Finset (Finset (Fin k))}
    (S : Matrix (Fin k) (Fin k) ℝ) {a : Fin k → ℝ} {n : Finset (Fin k) → ℕ}
    (hcov : ¬ CoversSupport ℐ a n) :
    (⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
      bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π) = ⊤ := by
  rw [coversSupport_iff] at hcov
  push Not at hcov
  obtain ⟨i₀, hai₀, hi₀⟩ := hcov
  by_contra hlt
  let M : ℝ≥0 := (⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
    bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π).toNNReal + 1
  have hltM : (⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
      bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π) < (M : ℝ≥0∞) := by
    have h1 : (⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
        bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π) =
        ((⨆ (π : Measure (EuclideanSpace ℝ (Fin k))) (_ : IsProbabilityMeasure π),
          bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π).toNNReal : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hlt).symm
    rw [h1]
    exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
  let t : ℝ := Real.sqrt ((M : ℝ) + 1) / |a i₀|
  let μpos : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single i₀ t)
  let μneg : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single i₀ (-t))
  let π : Measure (EuclideanSpace ℝ (Fin k)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac μpos + (1 / 2 : ℝ≥0∞) • Measure.dirac μneg
  have hπ : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    simp only [π, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hrisk : (M : ℝ≥0∞) ≤ bayesRisk (quadLoss a) (gaussianSampleKernel ℐ S n) π := by
    rw [bayesRisk, le_iInf₂_iff]
    intro κ hκ
    let ν : Measure ℝ := κ ∘ₘ sampleMeasure ℐ n (multivariateGaussian 0 S)
    have hν : IsProbabilityMeasure ν := inferInstance
    have hcomp (s : ℝ) : (κ ∘ₖ gaussianSampleKernel ℐ S n) (WithLp.toLp 2 (Pi.single i₀ s)) = ν :=
      by
      ext A _
      rw [Kernel.comp_apply, gaussianSampleKernel_apply,
        sampleMeasure_multivariateGaussian_add_of_not_covers ℐ S n hi₀ s]
    have hmeas_q (μ : EuclideanSpace ℝ (Fin k)) : Measurable (quadLoss a μ) := by
      unfold quadLoss; fun_prop
    rw [avgRisk]
    simp only [π, μpos, μneg, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul, hcomp]
    have hhalf : (1 / 2 : ℝ≥0∞) * ∫⁻ y, quadLoss a μpos y ∂ν +
        (1 / 2 : ℝ≥0∞) * ∫⁻ y, quadLoss a μneg y ∂ν =
        ∫⁻ y, (1 / 2 : ℝ≥0∞) * quadLoss a μpos y + (1 / 2 : ℝ≥0∞) * quadLoss a μneg y ∂ν := by
      rw [← lintegral_const_mul _ (hmeas_q μpos),
        ← lintegral_const_mul _ (hmeas_q μneg),
        ← lintegral_add_left ((hmeas_q μpos).const_mul _)]
    rw [hhalf]
    have hpt : ∀ y : ℝ, ENNReal.ofReal ((a i₀ * t) ^ 2) ≤
        (1 / 2 : ℝ≥0∞) * quadLoss a μpos y + (1 / 2 : ℝ≥0∞) * quadLoss a μneg y := fun y ↦ by
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [quadLoss_def, quadLoss_def, h12, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp : a ⬝ᵥ μpos.ofLp = a i₀ * t := by
        simp only [μpos, dotProduct]
        rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim), Pi.single_eq_same]
      have hn : a ⬝ᵥ μneg.ofLp = -(a i₀ * t) := by
        simp only [μneg, dotProduct]
        rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim), Pi.single_eq_same, mul_neg]
      rw [hp, hn]
      nlinarith [sq_nonneg y]
    have hconst : (M : ℝ≥0∞) ≤ ENNReal.ofReal ((a i₀ * t) ^ 2) := by
      have hmul : |a i₀ * t| = Real.sqrt ((M : ℝ) + 1) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
          mul_div_cancel₀ _ (abs_ne_zero.mpr hai₀)]
      rw [← sq_abs (a i₀ * t), hmul, Real.sq_sqrt (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_one]
      exact le_add_right le_rfl
    calc (M : ℝ≥0∞)
        ≤ ENNReal.ofReal ((a i₀ * t) ^ 2) := hconst
      _ = ∫⁻ _, ENNReal.ofReal ((a i₀ * t) ^ 2) ∂ν := by simp
      _ ≤ ∫⁻ y, (1 / 2 : ℝ≥0∞) * quadLoss a μpos y + (1 / 2 : ℝ≥0∞) * quadLoss a μneg y ∂ν :=
          lintegral_mono hpt
  exact (hltM.trans_le (hrisk.trans (le_iSup₂_of_le π hπ le_rfl))).false

end UnboundedBranch

/-! ### 3. Gaussian conjugate density factorization -/

section GaussianConjugate

variable {k : ℕ}

/-- Continuous linear coordinate projection `EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ I`. -/
noncomputable def coordProjCLM (I : Finset (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (coordProj I x)
      map_add' := fun x y ↦ by ext i; simp [coordProj_apply]
      map_smul' := fun c x ↦ by ext i; simp [coordProj_apply] }

@[simp]
theorem coordProjCLM_apply (I : Finset (Fin k)) (x : EuclideanSpace ℝ (Fin k)) (i : I) :
    (coordProjCLM I x).ofLp i = x.ofLp i.1 := coordProj_apply I x i

private lemma ofLp_comp_coordProjCLM (I : Finset (Fin k)) :
    (WithLp.ofLp : EuclideanSpace ℝ I → (I → ℝ)) ∘ coordProjCLM I = coordProj I := rfl

private lemma map_coordProjCLM_multivariateGaussian (I : Finset (Fin k))
    (μ : EuclideanSpace ℝ (Fin k)) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (coordProjCLM I) =
      multivariateGaussian (coordProjCLM I μ) (principalSubmatrix S I) := by
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have hfn (r : I) :
        (fun u : EuclideanSpace ℝ I ↦ ⟪(EuclideanSpace.basisFun I ℝ).toBasis r, u⟫) ∘
          coordProjCLM I = fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp r.1 := by
      ext x
      simp [PiLp.inner_apply, coordProjCLM_apply]
    simp_rw [hfn, covariance_eval_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian (posSemidef_principalSubmatrix hS I)]
    simp [principalSubmatrix_apply]
  all_goals try exact (continuous_const.inner continuous_id).measurable.aestronglyMeasurable
  · exact (coordProjCLM I).continuous.measurable.aemeasurable
  · exact IsGaussian.memLp_two_id

private lemma map_coordProj_multivariateGaussian_eq_withDensity (I : Finset (Fin k))
    (μ : EuclideanSpace ℝ (Fin k)) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    (multivariateGaussian μ S).map (coordProj I) =
      (volume : Measure (I → ℝ)).withDensity fun y ↦
        TauCeti.Probability.multivariateGaussianPDF (coordProjCLM I μ)
          (principalSubmatrix S I) (WithLp.toLp 2 y) := by
  have hSI : (principalSubmatrix S I).PosDef := posDef_principalSubmatrix hS I
  have h1 : (multivariateGaussian μ S).map (coordProj I) =
      (multivariateGaussian (coordProjCLM I μ) (principalSubmatrix S I)).map
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm := by
    rw [← ofLp_comp_coordProjCLM I, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_coordProjCLM_multivariateGaussian I μ hS.posSemidef]
    rfl
  rw [h1, TauCeti.Probability.multivariateGaussian_eq_withDensity hSI (coordProjCLM I μ),
    MeasurableEquiv.map_withDensity,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := I)).map_eq]
  rfl

/-- Joint Lebesgue density of `sampleMeasure ℐ n (multivariateGaussian μ S)` on
`SampleSpace ℐ n`. -/
noncomputable def dataSampleDensity (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ)
    (μ : EuclideanSpace ℝ (Fin k)) (z : SampleSpace ℐ n) : ℝ :=
  ∏ I : ℐ, ∏ j : Fin (n I.1),
    TauCeti.Probability.multivariateGaussianPDFReal (coordProjCLM I.1 μ)
      (principalSubmatrix S I.1) (WithLp.toLp 2 (z I j))

theorem dataSampleDensity_nonneg (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ)
    (μ : EuclideanSpace ℝ (Fin k)) (z : SampleSpace ℐ n) :
    0 ≤ dataSampleDensity ℐ S n μ z :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

theorem measurable_uncurry_dataSampleDensity (ℐ : Finset (Finset (Fin k)))
    (S : Matrix (Fin k) (Fin k) ℝ) (n : Finset (Fin k) → ℕ) :
    Measurable (Function.uncurry (dataSampleDensity ℐ S n)) := by
  unfold Function.uncurry dataSampleDensity
  refine Finset.measurable_prod Finset.univ fun I _ ↦
    Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hdiff : Continuous fun p : EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n ↦
      WithLp.toLp 2 (p.2 I j) - coordProjCLM I.1 p.1 := by
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n ↦
        WithLp.toLp 2 (p.2 I j) :=
      (PiLp.continuous_toLp 2 _).comp
        ((continuous_apply j).comp ((continuous_apply I).comp continuous_snd))
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n ↦
        coordProjCLM I.1 p.1 :=
      (coordProjCLM I.1).continuous.comp continuous_fst
    exact h1.sub h2
  have hlin : Continuous fun p : EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n ↦
      (principalSubmatrix S I.1)⁻¹.toEuclideanLin
        (WithLp.toLp 2 (p.2 I j) - coordProjCLM I.1 p.1) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (principalSubmatrix S I.1)⁻¹).continuous.comp hdiff
  have hinner : Continuous fun p : EuclideanSpace ℝ (Fin k) × SampleSpace ℐ n ↦
      ⟪WithLp.toLp 2 (p.2 I j) - coordProjCLM I.1 p.1,
        (principalSubmatrix S I.1)⁻¹.toEuclideanLin
          (WithLp.toLp 2 (p.2 I j) - coordProjCLM I.1 p.1)⟫ :=
    hdiff.inner hlin
  exact ((continuous_const.mul (Real.continuous_exp.comp (hinner.neg.div_const 2))).measurable)

theorem sampleMeasure_multivariateGaussian_eq_withDensity (ℐ : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (n : Finset (Fin k) → ℕ)
    (μ : EuclideanSpace ℝ (Fin k)) :
    sampleMeasure ℐ n (multivariateGaussian μ S) =
      (volume : Measure (SampleSpace ℐ n)).withDensity fun z ↦
        ENNReal.ofReal (dataSampleDensity ℐ S n μ z) := by
  let fI (I : Finset (Fin k)) (y : I → ℝ) : ℝ≥0∞ :=
    TauCeti.Probability.multivariateGaussianPDF (coordProjCLM I μ)
      (principalSubmatrix S I) (WithLp.toLp 2 y)
  have hfI_meas (I : Finset (Fin k)) : Measurable (fI I) :=
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).comp
      (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  have hprobI (I : Finset (Fin k)) :
      IsProbabilityMeasure ((volume : Measure (I → ℝ)).withDensity (fI I)) := by
    rw [← map_coordProj_multivariateGaussian_eq_withDensity I μ hS]
    infer_instance
  let gI (I : ℐ) (w : Fin (n I.1) → (I.1 → ℝ)) : ℝ≥0∞ := ∏ j : Fin (n I.1), fI I.1 (w j)
  have hgI_meas (I : ℐ) : Measurable (gI I) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ (hfI_meas I.1).comp (measurable_pi_apply j)
  have hinner (I : ℐ) :
      Measure.pi (fun _ : Fin (n I.1) ↦ (multivariateGaussian μ S).map (coordProj I.1)) =
        (volume : Measure (Fin (n I.1) → (I.1 → ℝ))).withDensity (gI I) := by
    simp_rw [map_coordProj_multivariateGaussian_eq_withDensity I.1 μ hS]
    rw [TauCeti.pi_withDensity (fun _ : Fin (n I.1) ↦ (volume : Measure (I.1 → ℝ)))
      (fun _ ↦ hfI_meas I.1), ← volume_pi]
  have hprob_inner (I : ℐ) :
      IsProbabilityMeasure ((volume : Measure (Fin (n I.1) → (I.1 → ℝ))).withDensity (gI I)) := by
    rw [← hinner I]
    infer_instance
  rw [sampleMeasure_def]
  simp_rw [hinner]
  rw [TauCeti.pi_withDensity (fun I : ℐ ↦ (volume : Measure (Fin (n I.1) → (I.1 → ℝ)))) hgI_meas,
    ← volume_pi]
  refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
  simp only [gI, fI, TauCeti.Probability.multivariateGaussianPDF_def, dataSampleDensity]
  rw [ENNReal.ofReal_prod_of_nonneg fun I _ ↦ Finset.prod_nonneg fun j _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _]
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _]

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inv_inv_smul_one {ε : ℝ} (hε : 0 < ε) :
    (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = ε • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hε.ne',
    one_smul]

private lemma continuous_coordEmbed (I : Finset (Fin k)) : Continuous (coordEmbed I) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ I
  · simpa only [coordEmbed_apply_of_mem _ hi] using continuous_apply (⟨i, hi⟩ : I)
  · simpa only [coordEmbed_apply_of_notMem _ hi] using
      (continuous_const : Continuous fun _ : I → ℝ ↦ (0 : ℝ))

private lemma continuous_finset_sum_bm {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Normal-normal conjugate density factorization: the product of the
Gaussian prior density `𝒩(0, ε⁻¹ I)` and the multi-subset sample likelihood factors into a
marginal sample factor `gMarg z ≥ 0` and the posterior Gaussian density `𝒩(mEucl z, Sτ)`. -/
theorem prior_mul_dataSampleDensity_eq (ℐ : Finset (Finset (Fin k)))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (n : Finset (Fin k) → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    let M := infoMatrix ℐ S (fun I ↦ (n I : ℝ))
    let Aε := ε • (1 : Matrix (Fin k) (Fin k) ℝ) + M
    let Sτ := Aε⁻¹
    ∃ (_ : Aε.PosDef) (_ : Sτ.PosDef) (mEucl : SampleSpace ℐ n → EuclideanSpace ℝ (Fin k))
      (gMarg : SampleSpace ℐ n → ℝ),
      Measurable mEucl ∧ Measurable gMarg ∧ (∀ z, 0 ≤ gMarg z) ∧
      (∀ z, (mEucl z).ofLp = Sτ *ᵥ
        ∑ I : ℐ, ∑ j : Fin (n I.1), coordEmbed I.1 ((principalSubmatrix S I.1)⁻¹ *ᵥ z I j)) ∧
      (∀ μ z, TauCeti.Probability.multivariateGaussianPDFReal 0 (ε⁻¹ • 1) μ *
          dataSampleDensity ℐ S n μ z =
        gMarg z * TauCeti.Probability.multivariateGaussianPDFReal (mEucl z) Sτ μ) := by
  intro M Aε Sτ
  have hM : M.PosSemidef := posSemidef_infoMatrix ℐ hS.posSemidef fun _ _ ↦ Nat.cast_nonneg _
  have hAε : Aε.PosDef := (Matrix.PosDef.one.smul hε).add_posSemidef hM
  have hSτ : Sτ.PosDef := posDef_inv_of_posDef hAε
  have hdet_Aε : IsUnit Aε.det := Aε.isUnit_iff_isUnit_det.mp hAε.isUnit
  have hSτ_inv : Sτ⁻¹ = Aε := by
    refine Matrix.inv_eq_right_inv ?_
    exact nonsing_inv_mul Aε hdet_Aε
  have hAε_mul_Sτ : Aε * Sτ = 1 := mul_nonsing_inv Aε hdet_Aε
  have hAε_symm : Aεᵀ = Aε := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hAε.isHermitian.eq
  let b (z : SampleSpace ℐ n) : Fin k → ℝ :=
    ∑ I : ℐ, ∑ j : Fin (n I.1), coordEmbed I.1 ((principalSubmatrix S I.1)⁻¹ *ᵥ z I j)
  let mEucl (z : SampleSpace ℐ n) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Sτ *ᵥ b z)
  let Qdata (z : SampleSpace ℐ n) : ℝ :=
    ∑ I : ℐ, ∑ j : Fin (n I.1), z I j ⬝ᵥ (principalSubmatrix S I.1)⁻¹ *ᵥ z I j
  let Cprior : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2) *
    (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).det ^ (-(1 : ℝ) / 2)
  let Cdata : ℝ := ∏ I : ℐ, ∏ _ : Fin (n I.1),
    (2 * Real.pi) ^ (-(Fintype.card I.1 : ℝ) / 2) *
      (principalSubmatrix S I.1).det ^ (-(1 : ℝ) / 2)
  let Cpost : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2) * Sτ.det ^ (-(1 : ℝ) / 2)
  have hCpost : 0 < Cpost := by
    have hdet : 0 < Sτ.det := hSτ.det_pos
    positivity
  let gMarg (z : SampleSpace ℐ n) : ℝ :=
    (Cprior * Cdata * Cpost⁻¹) * Real.exp (-(Qdata z - (mEucl z).ofLp ⬝ᵥ b z) / 2)
  have hz_cont (I : ℐ) (j : Fin (n I.1)) : Continuous fun z : SampleSpace ℐ n ↦ z I j :=
    (continuous_apply j).comp ((continuous_apply I).comp continuous_id)
  have hb_cont : Continuous b := by
    unfold b
    refine continuous_finset_sum_bm _ fun I _ ↦ continuous_finset_sum_bm _ fun j _ ↦ ?_
    exact (continuous_coordEmbed I.1).comp (continuous_const.matrix_mulVec (hz_cont I j))
  have hmEucl_cont : Continuous mEucl :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec hb_cont)
  have hgMarg_cont : Continuous gMarg := by
    have hQ : Continuous Qdata := by
      unfold Qdata
      refine continuous_finset_sum_bm _ fun I _ ↦ continuous_finset_sum_bm _ fun j _ ↦ ?_
      exact (hz_cont I j).dotProduct (continuous_const.matrix_mulVec (hz_cont I j))
    have hdot : Continuous fun z : SampleSpace ℐ n ↦ (mEucl z).ofLp ⬝ᵥ b z :=
      ((PiLp.continuous_ofLp 2 _).comp hmEucl_cont).dotProduct hb_cont
    exact continuous_const.mul (Real.continuous_exp.comp ((hQ.sub hdot).neg.div_const 2))
  have hgMarg_nn : ∀ z, 0 ≤ gMarg z := fun z ↦ by
    have hdet_p : 0 < (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).det :=
      (Matrix.PosDef.one.smul (inv_pos.mpr hε)).det_pos
    have hCp : 0 ≤ Cprior := by positivity
    have hCd : 0 ≤ Cdata := Finset.prod_nonneg fun I _ ↦ Finset.prod_nonneg fun _ _ ↦ by
      have hSI : 0 < (principalSubmatrix S I.1).det := (posDef_principalSubmatrix hS I.1).det_pos
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hCp hCd) (inv_nonneg.mpr hCpost.le))
      (Real.exp_nonneg _)
  refine ⟨hAε, hSτ, mEucl, gMarg, hmEucl_cont.measurable, hgMarg_cont.measurable, hgMarg_nn,
    fun z ↦ rfl, fun μ z ↦ ?_⟩
  have hquad_exp :
      ⟪μ - 0, (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin (μ - 0)⟫ +
        ∑ I : ℐ, ∑ j : Fin (n I.1),
          ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
            (principalSubmatrix S I.1)⁻¹.toEuclideanLin
              (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫ =
      (Qdata z - (mEucl z).ofLp ⬝ᵥ b z) +
        ⟪μ - mEucl z, Sτ⁻¹.toEuclideanLin (μ - mEucl z)⟫ := by
    have hprior_q : ⟪μ - 0, (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin (μ - 0)⟫ =
        μ.ofLp ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ μ.ofLp := by
      rw [sub_zero, inner_toEuclideanLin_eq_dotProduct, inv_inv_smul_one hε]
    have hdata_q : (∑ I : ℐ, ∑ j : Fin (n I.1),
          ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
            (principalSubmatrix S I.1)⁻¹.toEuclideanLin
              (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫) =
        Qdata z - 2 * (μ.ofLp ⬝ᵥ b z) + μ.ofLp ⬝ᵥ M *ᵥ μ.ofLp := by
      have hterm (I : ℐ) (j : Fin (n I.1)) :
          ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
            (principalSubmatrix S I.1)⁻¹.toEuclideanLin
              (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫ =
          z I j ⬝ᵥ (principalSubmatrix S I.1)⁻¹ *ᵥ z I j -
            2 * (μ.ofLp ⬝ᵥ coordEmbed I.1 ((principalSubmatrix S I.1)⁻¹ *ᵥ z I j)) +
            μ.ofLp ⬝ᵥ (coordZeroPad S I.1).hermitianPseudoInverse *ᵥ μ.ofLp := by
        rw [inner_toEuclideanLin_eq_dotProduct]
        set SIinv := (principalSubmatrix S I.1)⁻¹
        have hsym_SI : SIinvᵀ = SIinv := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            (posDef_principalSubmatrix_inv hS I.1).isHermitian.eq
        have hdiff_ofLp : (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ).ofLp =
            z I j - coordProjVec I.1 μ.ofLp := by
          ext r; simp [coordProjCLM_apply, coordProjVec_apply]
        rw [hdiff_ofLp, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
        have hcross : z I j ⬝ᵥ SIinv *ᵥ coordProjVec I.1 μ.ofLp =
            coordProjVec I.1 μ.ofLp ⬝ᵥ SIinv *ᵥ z I j := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hsym_SI, dotProduct_comm]
        have hcross2 : coordProjVec I.1 μ.ofLp ⬝ᵥ SIinv *ᵥ z I j =
            μ.ofLp ⬝ᵥ coordEmbed I.1 (SIinv *ᵥ z I j) :=
          (dotProduct_coordEmbed I.1 μ.ofLp _).symm
        have hquad_I : coordProjVec I.1 μ.ofLp ⬝ᵥ SIinv *ᵥ coordProjVec I.1 μ.ofLp =
            μ.ofLp ⬝ᵥ (coordZeroPad S I.1).hermitianPseudoInverse *ᵥ μ.ofLp := by
          rw [hermitianPseudoInverse_coordZeroPad_eq hS I.1, dotProduct_submatrixInvPad_mulVec]
        linarith [hcross, hcross2, hquad_I]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← dotProduct_sum]
      have hM_q : (∑ I : ℐ, ∑ _ : Fin (n I.1),
            (coordZeroPad S I.1).hermitianPseudoInverse *ᵥ μ.ofLp) = M *ᵥ μ.ofLp := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
        rw [Finset.sum_coe_sort ℐ fun I ↦
          (n I : ℝ) • ((coordZeroPad S I).hermitianPseudoInverse *ᵥ μ.ofLp)]
        simp_rw [← smul_mulVec]
        rw [← sum_mulVec, ← infoMatrix_def]
      rw [hM_q]
    have hpost_q : ⟪μ - mEucl z, Sτ⁻¹.toEuclideanLin (μ - mEucl z)⟫ =
        μ.ofLp ⬝ᵥ Aε *ᵥ μ.ofLp - 2 * (μ.ofLp ⬝ᵥ b z) + (mEucl z).ofLp ⬝ᵥ b z := by
      rw [inner_toEuclideanLin_eq_dotProduct, hSτ_inv]
      have hsub_ofLp : (μ - mEucl z).ofLp = μ.ofLp - (mEucl z).ofLp := rfl
      have hAm : Aε *ᵥ (mEucl z).ofLp = b z := by
        change Aε *ᵥ (Sτ *ᵥ b z) = b z
        rw [mulVec_mulVec, hAε_mul_Sτ, one_mulVec]
      have hcross : (mEucl z).ofLp ⬝ᵥ Aε *ᵥ μ.ofLp = μ.ofLp ⬝ᵥ b z := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hAε_symm, hAm, dotProduct_comm]
      rw [hsub_ofLp, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hAm, hcross]
      ring
    have hAε_q : μ.ofLp ⬝ᵥ (ε • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ μ.ofLp +
        μ.ofLp ⬝ᵥ M *ᵥ μ.ofLp = μ.ofLp ⬝ᵥ Aε *ᵥ μ.ofLp := by
      rw [← dotProduct_add, ← add_mulVec]
    rw [hprior_q, hdata_q, hpost_q]
    linarith [hAε_q]
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, dataSampleDensity]
  have hconst_prod :
      ((∏ I : ℐ, ∏ _ : Fin (n I.1), (2 * Real.pi) ^ (-(Fintype.card I.1 : ℝ) / 2)) *
        (∏ I : ℐ, ∏ _ : Fin (n I.1),
          (principalSubmatrix S I.1).det ^ (-(1 : ℝ) / 2))) = Cdata := by
    dsimp only [Cdata]
    simp_rw [Finset.prod_mul_distrib]
  have hexp_prod :
      (∏ I : ℐ, ∏ j : Fin (n I.1),
        Real.exp (-⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
          (principalSubmatrix S I.1)⁻¹.toEuclideanLin
            (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫ / 2)) =
      Real.exp (-(∑ I : ℐ, ∑ j : Fin (n I.1),
        ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
          (principalSubmatrix S I.1)⁻¹.toEuclideanLin
            (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫) / 2) := by
    simp_rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [Finset.prod_mul_distrib]
  rw [hconst_prod, hexp_prod]
  calc Cprior * Real.exp (-⟪μ - 0, (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin
          (μ - 0)⟫ / 2) * (Cdata * Real.exp (-(∑ I : ℐ, ∑ j : Fin (n I.1),
          ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
            (principalSubmatrix S I.1)⁻¹.toEuclideanLin
              (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫) / 2))
      = (Cprior * Cdata) * (Real.exp (-⟪μ - 0,
          (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin (μ - 0)⟫ / 2) *
          Real.exp (-(∑ I : ℐ, ∑ j : Fin (n I.1),
            ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
              (principalSubmatrix S I.1)⁻¹.toEuclideanLin
                (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫) / 2)) := by ring
    _ = (Cprior * Cdata) * Real.exp (-((Qdata z - (mEucl z).ofLp ⬝ᵥ b z) +
          ⟪μ - mEucl z, Sτ⁻¹.toEuclideanLin (μ - mEucl z)⟫) / 2) := by
        rw [← Real.exp_add, show -⟪μ - 0,
            (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin (μ - 0)⟫ / 2 +
            -(∑ I : ℐ, ∑ j : Fin (n I.1),
              ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
                (principalSubmatrix S I.1)⁻¹.toEuclideanLin
                  (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫) / 2 =
            -(⟪μ - 0, (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin (μ - 0)⟫ +
              ∑ I : ℐ, ∑ j : Fin (n I.1),
                ⟪WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ,
                  (principalSubmatrix S I.1)⁻¹.toEuclideanLin
                    (WithLp.toLp 2 (z I j) - coordProjCLM I.1 μ)⟫) / 2 by ring,
          hquad_exp]
    _ = ((Cprior * Cdata * Cpost⁻¹) * Real.exp (-(Qdata z - (mEucl z).ofLp ⬝ᵥ b z) / 2)) *
          (Cpost * Real.exp (-⟪μ - mEucl z, Sτ⁻¹.toEuclideanLin (μ - mEucl z)⟫ / 2)) := by
        rw [show -((Qdata z - (mEucl z).ofLp ⬝ᵥ b z) +
              ⟪μ - mEucl z, Sτ⁻¹.toEuclideanLin (μ - mEucl z)⟫) / 2 =
            -(Qdata z - (mEucl z).ofLp ⬝ᵥ b z) / 2 +
              -⟪μ - mEucl z, Sτ⁻¹.toEuclideanLin (μ - mEucl z)⟫ / 2 by ring,
          Real.exp_add]
        field_simp [hCpost.ne']

theorem lintegral_quadLoss_multivariateGaussian_eq (a : Fin k → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin k)) {S₀ : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosSemidef)
    (y : ℝ) :
    ∫⁻ μ, quadLoss a μ y ∂(multivariateGaussian m₀ S₀) =
      ENNReal.ofReal ((y - a ⬝ᵥ m₀.ofLp) ^ 2 + a ⬝ᵥ S₀ *ᵥ a) := by
  let ν := multivariateGaussian m₀ S₀
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 a)
  have hL (μ : EuclideanSpace ℝ (Fin k)) : L μ = a ⬝ᵥ μ.ofLp := by
    simp only [L, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hL2 : MemLp L 2 ν := IsGaussian.memLp_two_id.continuousLinearMap_comp L
  have hmean : ν[L] = a ⬝ᵥ m₀.ofLp := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, hL]
  have hvar : Var[L; ν] = a ⬝ᵥ S₀ *ᵥ a := by
    change Var[fun u ↦ ⟪WithLp.toLp 2 a, u⟫; ν] = a ⬝ᵥ S₀ *ᵥ a
    rw [← covarianceBilin_self IsGaussian.memLp_two_id (WithLp.toLp 2 a),
      covarianceBilin_multivariateGaussian hS₀]
  have hsub2 : MemLp (fun μ ↦ y - L μ) 2 ν := (memLp_const y).sub hL2
  have hint_sq : Integrable (fun μ ↦ (y - L μ) ^ 2) ν := by
    have hsq : (fun μ ↦ (y - L μ) ^ 2) = (fun μ ↦ y - L μ) * (fun μ ↦ y - L μ) :=
      funext fun _ ↦ sq _
    rw [hsq]
    exact hsub2.integrable_mul hsub2
  have hint_L : Integrable L ν := hL2.integrable one_le_two
  have hint_c : Integrable (fun _ : EuclideanSpace ℝ (Fin k) ↦ (y - ν[L]) ^ 2) ν :=
    integrable_const _
  have hint_var : Integrable (fun μ ↦ (L μ - ν[L]) ^ 2) ν := by
    have hsq : (fun μ ↦ (L μ - ν[L]) ^ 2) =
        (fun μ ↦ L μ - ν[L]) * (fun μ ↦ L μ - ν[L]) := funext fun _ ↦ sq _
    rw [hsq]
    exact (hL2.sub (memLp_const ν[L])).integrable_mul (hL2.sub (memLp_const ν[L]))
  have hint_cross : Integrable (fun μ ↦ 2 * (y - ν[L]) * (ν[L] - L μ)) ν :=
    ((integrable_const ν[L]).sub hint_L).const_mul _
  have hdecomp : (fun μ ↦ (y - L μ) ^ 2) = fun μ ↦
      (y - ν[L]) ^ 2 + 2 * (y - ν[L]) * (ν[L] - L μ) + (L μ - ν[L]) ^ 2 := by
    ext μ; ring
  have hint_eq : ∫ μ, (y - L μ) ^ 2 ∂ν = (y - a ⬝ᵥ m₀.ofLp) ^ 2 + a ⬝ᵥ S₀ *ᵥ a := by
    have hadd1 := integral_add (hint_c.add hint_cross) hint_var
    have hadd2 := integral_add hint_c hint_cross
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hdecomp, hadd1, hadd2,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul, integral_sub (integrable_const _) hint_L, integral_const,
      smul_eq_mul, probReal_univ, one_mul, sub_self, mul_zero, add_zero,
      ← variance_eq_integral hL2.aestronglyMeasurable.aemeasurable, hmean, hvar]
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun μ ↦ ?_
  rw [quadLoss_def, hL]

theorem lintegral_quadLoss_multivariateGaussian_ge (a : Fin k → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin k)) {S₀ : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosSemidef)
    (y : ℝ) :
    ENNReal.ofReal (a ⬝ᵥ S₀ *ᵥ a) ≤ ∫⁻ μ, quadLoss a μ y ∂(multivariateGaussian m₀ S₀) := by
  rw [lintegral_quadLoss_multivariateGaussian_eq a m₀ hS₀ y]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

end GaussianConjugate

end Papers.arxiv_2603_27414
