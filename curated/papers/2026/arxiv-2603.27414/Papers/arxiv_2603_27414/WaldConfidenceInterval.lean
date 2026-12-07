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


public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27414.ContinuousObjective
public import Papers.arxiv_2603_27414.Defs
public import Papers.arxiv_2603_27414.VarianceConsistency
public import Papers.arxiv_2603_27414.WeightDirection

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2603_27414.AsymptoticNormality
import Papers.arxiv_2603_27414.ContinuousProblem
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Studentized CLT and Asymptotic Wald Confidence Interval Coverage

Studentized central limit theorems via Slutsky's theorem and asymptotic `(1 - α)` coverage
of Wald confidence intervals using either plug-in `optimalVariance` or empirical
`multiPPISampleRisk` (`algorithm.tex:28, 60`) for `arXiv:2603.27414v1`.

## Source correspondence

* `sections/appendix/algorithm.tex`: Wald confidence intervals (lines 28, 60).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix.Norms.L2Operator NNReal

section StudentizedAndWaldCI

variable {k m : ℕ}

private lemma tendstoInDistribution_studentized_of_var {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {θ₀ σ2 : ℝ} (hσ2 : 0 < σ2)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {thetaHat varHat : ℕ → Ω → ℝ}
    (htheta_aem : ∀ N, AEMeasurable (thetaHat N) μ_prob)
    (hvar_nn : ∀ N ω, 0 ≤ varHat N ω)
    (hvar_aem : ∀ N, AEMeasurable (varHat N) μ_prob)
    (htheta_clt : TendstoInDistribution (fun N ω ↦ √(t N) * (thetaHat N ω - θ₀))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob) (gaussianReal 0 σ2.toNNReal))
    (hvar_conv : TendstoInMeasure μ_prob (fun N ω ↦ t N * varHat N ω) atTop (fun _ ↦ σ2)) :
    TendstoInDistribution (fun N ω ↦ (thetaHat N ω - θ₀) / √(varHat N ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob) (gaussianReal 0 1) := by
  let c := √σ2; have hc_pos : 0 < c := Real.sqrt_pos.mpr hσ2
  have hc2 : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = σ2.toNNReal := by
    ext; simp [c, Real.sq_sqrt hσ2.le, Real.coe_toNNReal σ2 hσ2.le]
  let s (N : ℕ) (ω : Ω) : ℝ := √(t N * varHat N ω)
  have hs_aem (N : ℕ) : AEMeasurable (s N) μ_prob :=
    Real.continuous_sqrt.measurable.comp_aemeasurable ((hvar_aem N).const_mul (t N))
  have hsc (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N ↦ μ_prob.real {ω | ε ≤ |s N ω - c|}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      ((tendstoInMeasure_iff_measureReal_norm.mp hvar_conv) (ε * c) (by positivity))
    filter_upwards [ht.eventually_gt_atTop 0] with N htN
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    have hprod : |s N ω - c| * (s N ω + c) = |t N * varHat N ω - σ2| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hc_pos.le), ← abs_mul,
        show (s N ω - c) * (s N ω + c) = s N ω ^ 2 - c ^ 2 by ring,
        Real.sq_sqrt (mul_nonneg htN.le (hvar_nn N ω)), Real.sq_sqrt hσ2.le]
    calc ε * c ≤ |s N ω - c| * c := mul_le_mul_of_nonneg_right hω hc_pos.le
      _ ≤ |s N ω - c| * (s N ω + c) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ = |t N * varHat N ω - σ2| := hprod
  have hdiv := tendstoInDistribution_div_gaussianReal_std hc_pos htheta_clt
    (hc2 ▸ HasLaw.id) HasLaw.id hs_aem hsc
  refine ⟨fun N ↦ ((htheta_aem N).sub_const θ₀).div
      (Real.continuous_sqrt.measurable.comp_aemeasurable (hvar_aem N)),
    measurable_id.aemeasurable, hdiv.tendsto.congr' ?_⟩
  filter_upwards [ht.eventually_gt_atTop 0] with N htN
  apply Subtype.ext; dsimp only; congr 1; ext ω; simp only [s, Real.sqrt_mul htN.le]
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr htN).ne'

/-- Studentized asymptotic normality using the plug-in optimal variance estimator
`optimalVariance ℐ c (t N • B₀) (Shat N) a` (`algorithm.tex:28, 60`). -/
theorem tendstoInDistribution_studentized_optimalVariance {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} (ha : a ≠ 0)
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a S = {ν₀})
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat_meas : ∀ N, AEMeasurable (Shat N) μ_prob)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat_meas : ∀ N I, AEMeasurable (fun ω ↦ nHat N ω I) μ_prob)
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob, nHat N ω ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob) :
    TendstoInDistribution (fun N ω ↦ (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω) -
        targetParam a P) /
        √(optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) (Shat N ω) a))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob) (gaussianReal 0 1) := by
  obtain ⟨δ_pd, hδ_pd_pos, hball_pd⟩ := exists_pos_forall_isHermitian_posDef hS
  have hvar_conv :=
    tendstoInMeasure_mul_optimalVariance hS hc_nonneg hc_pos hcov ht hShat_herm hShat
  have hmax_conv : TendstoInMeasure μ_prob
      (fun N ω ↦ t N * max 0 (optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) (Shat N ω) a))
      atTop (fun _ ↦ contOptimalVariance ℐ c B₀ S a) := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    refine tendsto_measureReal_of_union
      ((tendstoInMeasure_iff_measureReal_dist.mp hShat) δ_pd hδ_pd_pos)
      ((tendstoInMeasure_iff_measureReal_norm.mp hvar_conv) ε hε)
      (Eventually.of_forall fun N ↦ ae_of_all _ fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_cases hSd : δ_pd ≤ dist (Shat N ω) S; · exact Or.inl hSd
        have hApd := hball_pd (Shat N ω) (hShat_herm N ω) (not_le.mp hSd)
        rw [max_eq_right (optimalVariance_nonneg ℐ c _ hApd.posSemidef a)] at hω; exact Or.inr hω)
  have hstud_max := tendstoInDistribution_studentized_of_var
    (contOptimalVariance_pos_of_ne_zero hS ha hc_nonneg hc_pos hcov) ht
    (fun N ↦ aemeasurable_multiPPISampleEval a (hShat_meas N) (hnHat_meas N)
      fun I j ↦ (hZ_law I j).aemeasurable)
    (fun _ _ ↦ le_max_left _ _)
    (fun N ↦ measurable_const.max (measurable_optimalVariance hc_nonneg hc_pos _ a)
      |>.comp_aemeasurable (hShat_meas N))
    (tendstoInDistribution_multiPPI_sub_targetParam hP hS hc_nonneg hc_pos hcov huniq ht
      hShat_herm hShat_meas hShat hnHat_meas hnHat hZ_ind hZ_law)
    hmax_conv
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hstud_max (fun N ↦
    ((aemeasurable_multiPPISampleEval a (hShat_meas N) (hnHat_meas N)
      fun I j ↦ (hZ_law I j).aemeasurable).sub_const _).div
      (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((measurable_optimalVariance hc_nonneg hc_pos _ a).comp_aemeasurable (hShat_meas N))))
    fun ε hε ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ measureReal_mono (s₂ := {ω | δ_pd ≤ dist (Shat N ω) S})
        (fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hSd
          have hApd := hball_pd (Shat N ω) (hShat_herm N ω) hSd
          rw [max_eq_right (optimalVariance_nonneg ℐ c _ hApd.posSemidef a), dist_self] at hω
          linarith) (measure_ne_top _ _))
      ((tendstoInMeasure_iff_measureReal_dist.mp hShat) δ_pd hδ_pd_pos)

/-- Studentized asymptotic normality using the empirical sample variance estimator
`multiPPISampleRisk ℐ (nHat N) (optWeights ℐ (Shat N) a nHat) Z` (`algorithm.tex:28, 60`). -/
theorem tendstoInDistribution_studentized_sampleRisk {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} (ha : a ≠ 0)
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a S = {ν₀})
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat_meas : ∀ N, AEMeasurable (Shat N) μ_prob)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat_meas : ∀ N I, AEMeasurable (fun ω ↦ nHat N ω I) μ_prob)
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob, nHat N ω ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob) :
    TendstoInDistribution (fun N ω ↦ (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω) -
        targetParam a P) /
        √(multiPPISampleRisk ℐ (nHat N ω)
          (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω)))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob) (gaussianReal 0 1) :=
  tendstoInDistribution_studentized_of_var
    (contOptimalVariance_pos_of_ne_zero hS ha hc_nonneg hc_pos hcov) ht
    (fun N ↦ aemeasurable_multiPPISampleEval a (hShat_meas N) (hnHat_meas N)
      fun I j ↦ (hZ_law I j).aemeasurable)
    (fun N ω ↦ multiPPISampleRisk_nonneg ℐ (nHat N ω) _ _)
    (fun N ↦ aemeasurable_multiPPISampleRisk a (hShat_meas N) (hnHat_meas N)
      fun I j ↦ (hZ_law I j).aemeasurable)
    (tendstoInDistribution_multiPPI_sub_targetParam hP hS hc_nonneg hc_pos hcov huniq ht
      hShat_herm hShat_meas hShat hnHat_meas hnHat hZ_ind hZ_law)
    (tendstoInMeasure_mul_multiPPISampleRisk hP hS hc_nonneg hc_pos hcov huniq ht
      hShat_herm hShat hnHat hZ_ind hZ_law)

/-- Lower endpoint `θ_hat - z_{1 - α/2} * √(varHat)` of the `(1 - α)` Wald confidence interval
(`algorithm.tex:28, 60`). -/
noncomputable def waldCILower (thetaHat varHat α : ℝ) : ℝ :=
  thetaHat - stdNormalUpperQuantile (α / 2) * √varHat

theorem waldCILower_def (thetaHat varHat α : ℝ) :
    waldCILower thetaHat varHat α = thetaHat - stdNormalUpperQuantile (α / 2) * √varHat := by rfl

/-- Upper endpoint `θ_hat + z_{1 - α/2} * √(varHat)` of the `(1 - α)` Wald confidence interval
(`algorithm.tex:28, 60`). -/
noncomputable def waldCIUpper (thetaHat varHat α : ℝ) : ℝ :=
  thetaHat + stdNormalUpperQuantile (α / 2) * √varHat

theorem waldCIUpper_def (thetaHat varHat α : ℝ) :
    waldCIUpper thetaHat varHat α = thetaHat + stdNormalUpperQuantile (α / 2) * √varHat := by rfl

private lemma tendsto_waldCI_coverage_of_studentized {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {θ₀ σ2 α : ℝ}
    (hσ2 : 0 < σ2) (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {thetaHat varHat : ℕ → Ω → ℝ}
    (hvar_conv : TendstoInMeasure μ_prob (fun N ω ↦ t N * varHat N ω) atTop (fun _ ↦ σ2))
    (hstud : TendstoInDistribution (fun N ω ↦ (thetaHat N ω - θ₀) / √(varHat N ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ_prob) (gaussianReal 0 1)) :
    Tendsto (fun N ↦ μ_prob.real {ω | θ₀ ∈ Set.Icc (waldCILower (thetaHat N ω) (varHat N ω) α)
      (waldCIUpper (thetaHat N ω) (varHat N ω) α)}) atTop (𝓝 (1 - α)) := by
  let z := stdNormalUpperQuantile (α / 2)
  have hz_pos : 0 < z := by
    rw [show z = stdNormalQuantile (1 - α / 2) from stdNormalUpperQuantile_apply (α / 2),
      ← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hcdf_z : cdf (gaussianReal 0 1) z = 1 - α / 2 :=
    cdf_gaussianReal_stdNormalUpperQuantile (half_pos hα0) (by linarith)
  have hcdf_neg_z : cdf (gaussianReal 0 1) (-z) = α / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf_z]; ring
  let T (N : ℕ) (ω : Ω) : ℝ := (thetaHat N ω - θ₀) / √(varHat N ω)
  have hT_unif : Tendsto (fun N ↦ sSup (Set.range fun x : ℝ ↦
      |μ_prob.real {ω | T N ω ≤ x} - cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (v := (1 : ℝ≥0)) one_ne_zero hstud.forall_aemeasurable HasLaw.id).mp hstud
  have hT_pt (x : ℝ) : Tendsto (fun N ↦ μ_prob.real {ω | T N ω ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_) hT_unif
    rw [Real.norm_eq_abs]
    have hbdd := bddAbove_range_abs_measureReal_le_sub μ_prob (gaussianReal 0 1) (T N) id
    have hcdf_eq (y : ℝ) : (gaussianReal 0 1).real {ω' : ℝ | id ω' ≤ y} =
        cdf (gaussianReal 0 1) y := by rw [ProbabilityTheory.cdf_eq_real]; rfl
    simp_rw [hcdf_eq] at hbdd
    exact le_csSup hbdd (Set.mem_range_self x)
  have hband_eq {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
      μ_prob.real {ω | -r < T N ω ∧ T N ω ≤ r} =
        μ_prob.real {ω | T N ω ≤ r} - μ_prob.real {ω | T N ω ≤ -r} := by
    let T' : Ω → ℝ := (hstud.forall_aemeasurable N).mk (T N)
    have hae := (hstud.forall_aemeasurable N).ae_eq_mk
    have hm : Measurable T' := (hstud.forall_aemeasurable N).measurable_mk
    have he1 : {ω | -r < T N ω ∧ T N ω ≤ r} =ᵐ[μ_prob] {ω | T' ω ≤ r} \ {ω | T' ω ≤ -r} :=
      hae.mono fun ω (hω : T N ω = T' ω) ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le, hω, and_comm]
    have he2 : {ω | T N ω ≤ r} =ᵐ[μ_prob] {ω | T' ω ≤ r} :=
      hae.mono fun ω (hω : T N ω = T' ω) ↦ by simp only [Set.mem_ofPred_eq, hω]
    have he3 : {ω | T N ω ≤ -r} =ᵐ[μ_prob] {ω | T' ω ≤ -r} :=
      hae.mono fun ω (hω : T N ω = T' ω) ↦ by simp only [Set.mem_ofPred_eq, hω]
    rw [measureReal_congr he1, measureReal_congr he2, measureReal_congr he3]
    exact measureReal_sdiff (fun ω (hω : T' ω ≤ -r) ↦ (hω.trans (by linarith) : T' ω ≤ r))
      (measurableSet_le hm measurable_const) (measure_ne_top _ _)
  have hband_pt {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun N ↦ μ_prob.real {ω | -r < T N ω ∧ T N ω ≤ r})
      atTop (𝓝 (cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (-r))) := by
    simp_rw [hband_eq hr]; exact (hT_pt r).sub (hT_pt (-r))
  have hp_zero : Tendsto (fun N ↦ μ_prob.real {ω | t N * varHat N ω ≤ 0}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono (fun ω hω ↦ ?_)
        (measure_ne_top _ _))
      ((tendstoInMeasure_iff_measureReal_norm.mp hvar_conv) σ2 hσ2)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    rw [abs_of_neg (by linarith)]; linarith
  have hcdf_cont (x : ℝ) : ContinuousAt (cdf (gaussianReal 0 1)) x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0
      (one_ne_zero : (1 : ℝ≥0) ≠ 0) x).continuousAt
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcdf_cont z) (ε / 6) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hcdf_cont (-z)) (ε / 6) (by positivity)
  let δ := min δ₁ δ₂ / 2; have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have h1 : ∀ᶠ N in atTop, |μ_prob.real {ω | -z < T N ω ∧ T N ω ≤ z} - (1 - α)| < ε / 3 := by
    rw [show 1 - α = cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z) by
      rw [hcdf_z, hcdf_neg_z]; ring]
    exact (hband_pt hz_pos.le).eventually (Metric.ball_mem_nhds _ (by positivity))
  have h2 : ∀ᶠ N in atTop, |μ_prob.real {ω | -(z + δ) < T N ω ∧ T N ω ≤ z + δ} -
      (cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) (-(z + δ)))| < ε / 3 :=
    (hband_pt (by linarith)).eventually (Metric.ball_mem_nhds _ (by positivity))
  have hdiff_cdf : |(cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) (-(z + δ))) -
      (1 - α)| < ε / 3 := by
    have hz1 : |cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) z| < ε / 6 := by
      rw [← Real.dist_eq]; refine hδ₁ ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
    have hz2 : |cdf (gaussianReal 0 1) (-(z + δ)) - cdf (gaussianReal 0 1) (-z)| < ε / 6 := by
      rw [← Real.dist_eq]; refine hδ₂ ?_
      rw [Real.dist_eq, show -(z + δ) - -z = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
    rw [show 1 - α = cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z) by
      rw [hcdf_z, hcdf_neg_z]; ring]
    have := abs_sub (cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) z)
      (cdf (gaussianReal 0 1) (-(z + δ)) - cdf (gaussianReal 0 1) (-z))
    rw [show (cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) z) -
      (cdf (gaussianReal 0 1) (-(z + δ)) - cdf (gaussianReal 0 1) (-z)) =
      (cdf (gaussianReal 0 1) (z + δ) - cdf (gaussianReal 0 1) (-(z + δ))) -
      (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z)) by ring] at this
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((ht.eventually_gt_atTop 0).and
    (h1.and (h2.and (hp_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))))))
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨htN, h1N, h2N, h3N⟩ := hN₀ N hN
  let E_ci : Set Ω := {ω | θ₀ ∈ Set.Icc (waldCILower (thetaHat N ω) (varHat N ω) α)
    (waldCIUpper (thetaHat N ω) (varHat N ω) α)}
  have hiff {ω : Ω} (hvp : 0 < t N * varHat N ω) : ω ∈ E_ci ↔ -z ≤ T N ω ∧ T N ω ≤ z := by
    have hsq : 0 < √(varHat N ω) := Real.sqrt_pos.mpr (pos_of_mul_pos_right hvp htN.le)
    simp only [E_ci, Set.mem_ofPred_eq, Set.mem_Icc, waldCILower_def, waldCIUpper_def, T]
    change (thetaHat N ω - z * √(varHat N ω) ≤ θ₀ ∧ θ₀ ≤ thetaHat N ω + z * √(varHat N ω)) ↔
      (-z ≤ (thetaHat N ω - θ₀) / √(varHat N ω) ∧ (thetaHat N ω - θ₀) / √(varHat N ω) ≤ z)
    rw [le_div_iff₀ hsq, div_le_iff₀ hsq]
    constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  have hcov_lo : μ_prob.real {ω | -z < T N ω ∧ T N ω ≤ z} -
      μ_prob.real {ω | t N * varHat N ω ≤ 0} ≤ μ_prob.real E_ci := by
    have h := (measureReal_mono (μ := μ_prob) (fun ω hω ↦ by
      rcases le_or_gt (t N * varHat N ω) 0 with hle | hgt; · exact Or.inr hle
      exact Or.inl ((hiff hgt).mpr ⟨hω.1.le, hω.2⟩) :
        {ω | -z < T N ω ∧ T N ω ≤ z} ⊆ E_ci ∪ {ω | t N * varHat N ω ≤ 0})
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith
  have hcov_hi : μ_prob.real E_ci ≤ μ_prob.real {ω | -(z + δ) < T N ω ∧ T N ω ≤ z + δ} +
      μ_prob.real {ω | t N * varHat N ω ≤ 0} :=
    (measureReal_mono (fun ω hω ↦ by
      rcases le_or_gt (t N * varHat N ω) 0 with hle | hgt; · exact Or.inr hle
      have hT := (hiff hgt).mp hω; exact Or.inl ⟨by linarith, by linarith⟩ :
        E_ci ⊆ {ω | -(z + δ) < T N ω ∧ T N ω ≤ z + δ} ∪ {ω | t N * varHat N ω ≤ 0})
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, abs_lt]; rw [abs_lt] at h1N h2N hdiff_cdf; exact ⟨by linarith, by linarith⟩

/-- Asymptotic `(1 - α)` coverage of the plug-in optimal-variance Wald confidence interval
(`algorithm.tex:28, 60`). -/
theorem tendsto_waldCI_coverage_optimalVariance {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} (ha : a ≠ 0)
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a S = {ν₀})
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat_meas : ∀ N, AEMeasurable (Shat N) μ_prob)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat_meas : ∀ N I, AEMeasurable (fun ω ↦ nHat N ω I) μ_prob)
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob, nHat N ω ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun N ↦ μ_prob.real {ω | targetParam a P ∈ Set.Icc
      (waldCILower (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω))
        (optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) (Shat N ω) a) α)
      (waldCIUpper (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω))
        (optimalVariance ℐ c (fun ℓ ↦ t N * B₀ ℓ) (Shat N ω) a) α)}) atTop (𝓝 (1 - α)) :=
  tendsto_waldCI_coverage_of_studentized
    (contOptimalVariance_pos_of_ne_zero hS ha hc_nonneg hc_pos hcov) hα0 hα1 ht
    (tendstoInMeasure_mul_optimalVariance hS hc_nonneg hc_pos hcov ht hShat_herm hShat)
    (tendstoInDistribution_studentized_optimalVariance ha hP hS hc_nonneg hc_pos hcov huniq ht
      hShat_herm hShat_meas hShat hnHat_meas hnHat hZ_ind hZ_law)

/-- Asymptotic `(1 - α)` coverage of the empirical-variance Wald confidence interval
`θ_hat ± z_{1 - α/2} * √(multiPPISampleRisk ...)` (`algorithm.tex:28, 60`). -/
theorem tendsto_waldCI_coverage_sampleRisk {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℐ : Finset (Finset (Fin k))}
    {c : Finset (Fin k) → Fin m → ℝ} {B₀ : Fin m → ℝ} {a : Fin k → ℝ} (ha : a ≠ 0)
    {P : Measure (EuclideanSpace ℝ (Fin k))} {S : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ covDistSet S) (hS : S.PosDef)
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ)
    (hcov : (contFeasibleSetCover ℐ c B₀ a).Nonempty)
    {ν₀ : Finset (Fin k) → ℝ} (huniq : contMinSet ℐ c B₀ a S = {ν₀})
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {Shat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ} (hShat_herm : ∀ N ω, (Shat N ω).IsHermitian)
    (hShat_meas : ∀ N, AEMeasurable (Shat N) μ_prob)
    (hShat : TendstoInMeasure μ_prob Shat atTop (fun _ ↦ S))
    {nHat : ℕ → Ω → Finset (Fin k) → ℕ}
    (hnHat_meas : ∀ N I, AEMeasurable (fun ω ↦ nHat N ω I) μ_prob)
    (hnHat : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ_prob, nHat N ω ∈ discreteMinSet ℐ c B₀ a (t N) (Shat N ω))
    {Z : (I : ℐ) → ℕ → Ω → (I.1 → ℝ)}
    (hZ_ind : iIndepFun (fun p : ℐ × ℕ ↦ Z p.1 p.2) μ_prob)
    (hZ_law : ∀ (I : ℐ) (j : ℕ), HasLaw (Z I j) (P.map (coordProj I.1)) μ_prob)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun N ↦ μ_prob.real {ω | targetParam a P ∈ Set.Icc
      (waldCILower (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω))
        (multiPPISampleRisk ℐ (nHat N ω)
          (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω)) α)
      (waldCIUpper (multiPPISampleEval ℐ (nHat N ω)
        (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω))
        (multiPPISampleRisk ℐ (nHat N ω)
          (optWeights ℐ (Shat N ω) a (fun K ↦ (nHat N ω K : ℝ))) (fun I j ↦ Z I j ω)) α)})
      atTop (𝓝 (1 - α)) :=
  tendsto_waldCI_coverage_of_studentized
    (contOptimalVariance_pos_of_ne_zero hS ha hc_nonneg hc_pos hcov) hα0 hα1 ht
    (tendstoInMeasure_mul_multiPPISampleRisk hP hS hc_nonneg hc_pos hcov huniq ht
      hShat_herm hShat hnHat hZ_ind hZ_law)
    (tendstoInDistribution_studentized_sampleRisk ha hP hS hc_nonneg hc_pos hcov huniq ht
      hShat_herm hShat_meas hShat hnHat_meas hnHat hZ_ind hZ_law)

end StudentizedAndWaldCI

end Papers.arxiv_2603_27414
