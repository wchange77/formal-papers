module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideitsu Hino, "Projective Maximum Entropy:
   Universality and Acceptance-Region Calibration", arXiv:2607.16547v1,
   https://arxiv.org/abs/2607.16547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Scheffe
public import Papers.arxiv_2607_16547.MeanCovarianceMaxEnt
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Gaussian Limits and Acceptance-Region Calibration

Formalization of Corollary 4, Section 6 (Theorem 4, Corollary 5, Remarks 4–5), Section 8, and
Appendix A.4 of Hideitsu Hino, *"Projective Maximum Entropy: Universality and Acceptance-Region
Calibration"*, `arXiv:2607.16547v1` under standard Lean axioms:

1. **Gaussian limits** (Corollary 4): pointwise convergence as `γ → 0±`
   (`tendsto_meanCovMaxEntPDF_nhdsNE_zero`) and weak convergence in `ProbabilityMeasure`
   (`tendsto_meanCovMaxEntProbMeasure_nhdsNE_zero`).
2. **Acceptance-region calibration, affine equivariance, limits, and boundary profile**:
   Theorem 4 (`calibratedRefPDF_isUniqueMaximizer_and_support`), Corollary 5
   (`calibratedRefPDF_affine_apply`, `map_affine_calibratedRefMeasure`), Remark 4
   (`tendsto_calibratedRefPDF_nhdsGT_uniform`, `tendsto_calibratedRefPDF_atTop`,
   `tendsto_calibratedRefProbMeasure_atTop`), Remark 5
   (`radiusSq_gt_dim_add_two_of_betaEllipsoid_cov`), Section 8 (`boundaryProfile`,
   `neg_log_calibratedRefPDF_div_center`, `tendsto_boundaryProfile_nhdsLT_atTop`,
   `tendsto_boundaryProfile_atTop`), and a non-diagonal `Fin 2` witness.

## Source correspondence

* Section 5, Corollary 4 (`projective_MaxEnt_arXiv.tex:518-520`):
  `tendsto_qGaussianPDF_nhdsGT_zero`, `tendsto_studentMaxEntPDF_nhdsLT_zero`,
  `tendsto_meanCovMaxEntPDF_nhdsNE_zero`, `tendsto_qGaussianProbMeasure_nhdsGT_zero`,
  `tendsto_meanCovMaxEntProbMeasure_nhdsNE_zero`.
* Section 6 (`projective_MaxEnt_arXiv.tex:522-584`):
  `calibratedRefPDF_isUniqueMaximizer_and_support`
  (Theorem 4, `projective_MaxEnt_arXiv.tex:526-560`), `calibratedRefPDF_affine_apply`,
  `map_affine_calibratedRefMeasure` (Corollary 5, `projective_MaxEnt_arXiv.tex:570-572`), limiting
  regimes (Remark 4, `projective_MaxEnt_arXiv.tex:578-580`), and threshold necessity (Remark 5,
  `projective_MaxEnt_arXiv.tex:582-584`).
* Section 8, Eq. (24) (`projective_MaxEnt_arXiv.tex:669-676`): `boundaryProfile`,
  `neg_log_calibratedRefPDF_div_center`, `tendsto_boundaryProfile_nhdsLT_atTop`,
  `tendsto_boundaryProfile_atTop`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_16547

/-! ### 1. Gaussian Pointwise and Weak Limits as `γ → 0±` -/

section GaussianLimits

private lemma integrable_multivariateGaussianPDFReal_local {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ V) volume :=
  TauCeti.Probability.integrable_of_eq_withDensity
    (μ := volume) (ν := ProbabilityTheory.multivariateGaussian μ V)
    (by rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV μ,
      TauCeti.Probability.multivariateGaussianPDF_def])
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ V).aemeasurable
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ V))

private lemma integral_multivariateGaussianPDFReal_eq_one_local {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ V x = 1 := by
  have hf_meas : AEMeasurable
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ V x)) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ V).aemeasurable.ennreal_ofReal
  have hf_lt_top : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ V x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have h1 : ∫ x, (1 : ℝ) ∂(ProbabilityTheory.multivariateGaussian μ V) = 1 := by simp
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV μ,
    show TauCeti.Probability.multivariateGaussianPDF μ V =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ V x) from
      funext fun x ↦ congrFun (TauCeti.Probability.multivariateGaussianPDF_def μ V) x,
    integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_lt_top] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ V x)]

private lemma multivariateGaussian_toProbabilityMeasure_eq {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    (ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure =
      @Measure.toProbabilityMeasure (EuclideanSpace ℝ (Fin d)) _
        (volume.withDensity fun x ↦
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ V x))
        (isProbabilityMeasure_withDensity_ofReal
          (integrable_multivariateGaussianPDFReal_local μ hV)
          (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ V))
          (integral_multivariateGaussianPDFReal_eq_one_local μ hV)) := by
  apply ProbabilityMeasure.toMeasure_injective; simp only [Measure.coe_toProbabilityMeasure]
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV μ,
    TauCeti.Probability.multivariateGaussianPDF_def]

private noncomputable def unnormGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-ProbabilityTheory.mahalanobisSq μ V x / 2)

private lemma multivariateGaussianPDFReal_eq_const_mul_unnormGaussian {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ V x =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2)) * unnormGaussian μ V x := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, unnormGaussian,
    mahalanobisSq_def]

private lemma integrable_unnormGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Integrable (unnormGaussian μ V) volume := by
  have hc : (2 * Real.pi) ^ (-(d : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2) ≠ 0 := by
    have := hV.det_pos; positivity
  rw [show unnormGaussian μ V = fun x ↦
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2))⁻¹ *
        TauCeti.Probability.multivariateGaussianPDFReal μ V x from funext fun x ↦ by
    rw [multivariateGaussianPDFReal_eq_const_mul_unnormGaussian, inv_mul_cancel_left₀ hc]]
  exact (integrable_multivariateGaussianPDFReal_local μ hV).const_mul _

private lemma integral_unnormGaussian_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) : 0 < ∫ x, unnormGaussian μ V x := by
  have h1 := integral_multivariateGaussianPDFReal_eq_one_local μ hV
  have := hV.det_pos
  have hc_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2) := by positivity
  have heq : (2 * Real.pi) ^ (-(d : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2) *
      ∫ x, unnormGaussian μ V x = 1 := by
    rw [← integral_const_mul]
    simpa only [multivariateGaussianPDFReal_eq_const_mul_unnormGaussian] using h1
  nlinarith

private lemma multivariateGaussianPDFReal_eq_div_integral {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ V x =
      unnormGaussian μ V x / ∫ y, unnormGaussian μ V y := by
  have h1 := integral_multivariateGaussianPDFReal_eq_one_local μ hV
  set c := (2 * Real.pi) ^ (-(d : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2)
  have heq : c * ∫ y, unnormGaussian μ V y = 1 := by
    rw [← integral_const_mul]
    simpa only [multivariateGaussianPDFReal_eq_const_mul_unnormGaussian] using h1
  rw [multivariateGaussianPDFReal_eq_const_mul_unnormGaussian, eq_inv_of_mul_eq_one_right heq,
    div_inv_eq_mul, mul_comm]

private noncomputable def unnormQGaussian {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (max (1 - qGaussianSlope γ d * ProbabilityTheory.mahalanobisSq μ V x) 0) ^ (1 / γ)

private lemma qGaussianPDF_eq_div_integral {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    qGaussianPDF γ μ V x = unnormQGaussian γ μ V x / ∫ y, unnormQGaussian γ μ V y := by
  have h1 := integral_qGaussianPDF_eq_one hγ μ hV
  have heq : (qGaussianConst γ d / Real.sqrt V.det) * ∫ y, unnormQGaussian γ μ V y = 1 := by
    rw [← integral_const_mul]; simpa only [qGaussianPDF_def, unnormQGaussian] using h1
  rw [qGaussianPDF_def, unnormQGaussian, eq_inv_of_mul_eq_one_right heq, div_inv_eq_mul, mul_comm]

private lemma tendsto_unnormQGaussian_nhdsGT_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun γ ↦ unnormQGaussian γ μ V x) (𝓝[>] 0) (𝓝 (unnormGaussian μ V x)) := by
  let Q := ProbabilityTheory.mahalanobisSq μ V x
  let g : ℝ → ℝ := fun u ↦ -Q / (2 * u + ((d : ℝ) + 2))
  have hg : Tendsto (fun u : ℝ ↦ u * g u) atTop (𝓝 (-Q / 2)) := by
    have heq : (fun u : ℝ ↦ u * g u) =ᶠ[atTop] fun u ↦ -Q / (2 + ((d : ℝ) + 2) / u) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; dsimp [g]; field_simp [hu.ne']
    refine Tendsto.congr' heq.symm ?_
    have hdiv0 : Tendsto (fun u : ℝ ↦ ((d : ℝ) + 2) / u) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_id).congr fun _ ↦ rfl
    have hden : Tendsto (fun u : ℝ ↦ 2 + ((d : ℝ) + 2) / u) atTop (𝓝 2) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add hdiv0
    exact tendsto_const_nhds.div hden two_ne_zero
  have hexp : Tendsto (fun u : ℝ ↦ (1 + g u) ^ u) atTop (𝓝 (Real.exp (-Q / 2))) :=
    Real.tendsto_one_add_rpow_exp_of_tendsto hg
  have hev : (fun γ : ℝ ↦ unnormQGaussian γ μ V x) =ᶠ[𝓝[>] 0] fun γ ↦ (1 + g γ⁻¹) ^ γ⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (|Q| + 1))] with γ hγ
    have hγ0 : 0 < γ := hγ.1
    have hslope_eq : qGaussianSlope γ d * Q = -g γ⁻¹ := by
      dsimp [g]; rw [qGaussianSlope_def]; field_simp [hγ0.ne']
    have hq_le : qGaussianSlope γ d * Q ≤ γ * |Q| := by
      have h1 : qGaussianSlope γ d ≤ γ := by
        rw [qGaussianSlope_def]
        exact div_le_self hγ0.le (by linarith [mul_nonneg hγ0.le (by positivity : (0 : ℝ) ≤ d + 2)])
      exact (mul_le_mul_of_nonneg_left (le_abs_self Q) (qGaussianSlope_pos hγ0 d).le).trans
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg Q))
    have hlt1 : γ * |Q| < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < |Q| + 1)).mp hγ.2; nlinarith [hγ0]
    have hnonneg : 0 ≤ 1 - qGaussianSlope γ d * Q := by linarith
    change (max (1 - qGaussianSlope γ d * Q) 0) ^ (1 / γ) = (1 + g γ⁻¹) ^ γ⁻¹
    rw [max_eq_left hnonneg, one_div, hslope_eq, sub_neg_eq_add]
  exact (hexp.comp tendsto_inv_nhdsGT_zero).congr' hev.symm

private lemma unnormQGaussian_le_dom {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 2 / ((d : ℝ) + 2)) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    unnormQGaussian γ μ V y ≤ unnormGaussian μ ((2 : ℝ) • V) y := by
  set Q := ProbabilityTheory.mahalanobisSq μ V y
  have hQ : 0 ≤ Q := mahalanobisSq_nonneg hV.posSemidef μ y
  have ha : 1 / 4 ≤ qGaussianSlope γ d / γ := by
    have hden_pos : 0 < 2 + γ * ((d : ℝ) + 2) := by positivity
    have hden_le : 2 + γ * ((d : ℝ) + 2) ≤ 4 := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)).mp hγ1]
    rw [show qGaussianSlope γ d / γ = 1 / (2 + γ * ((d : ℝ) + 2)) by
      rw [qGaussianSlope_def]; field_simp [hγ0.ne']]
    exact one_div_le_one_div_of_le hden_pos hden_le
  have hQ_mah : ProbabilityTheory.mahalanobisSq μ ((2 : ℝ) • V) y = Q / 2 := by
    rw [mahalanobisSq_smul_left zero_lt_two]; dsimp [Q]; ring
  rw [unnormQGaussian, unnormGaussian, hQ_mah, show -(Q / 2) / 2 = -(Q / 4) by ring]
  set t := qGaussianSlope γ d * Q
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [max_eq_left (by linarith)]
    have hpow : (1 - t) ^ (1 / γ) ≤ (Real.exp (-t)) ^ (1 / γ) :=
      Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp (-t)]) (by positivity)
    rw [← Real.exp_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hqt : Q / 4 ≤ t / γ := by
      calc Q / 4 = 1 / 4 * Q := by ring
        _ ≤ (qGaussianSlope γ d / γ) * Q := mul_le_mul_of_nonneg_right ha hQ
        _ = t / γ := by dsimp [t]; ring
    nlinarith [one_div_mul_cancel hγ0.ne', show -t * (1 / γ) = -(t / γ) by ring]
  · rw [max_eq_right (by linarith), Real.zero_rpow (one_div_ne_zero hγ0.ne')]
    exact Real.exp_nonneg _

/-- For positive definite `V`, as `γ → 0+`, `qGaussianPDF γ μ V x` converges pointwise to
`TauCeti.Probability.multivariateGaussianPDFReal μ V x`. -/
theorem tendsto_qGaussianPDF_nhdsGT_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun γ ↦ qGaussianPDF γ μ V x) (𝓝[>] 0)
      (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal μ V x)) := by
  have hZ_tend : Tendsto (fun γ ↦ ∫ y, unnormQGaussian γ μ V y) (𝓝[>] 0)
      (𝓝 (∫ y, unnormGaussian μ V y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (unnormGaussian μ ((2 : ℝ) • V)) ?_ ?_
      (integrable_unnormGaussian μ (hV.smul zero_lt_two))
      (ae_of_all _ (tendsto_unnormQGaussian_nhdsGT_zero μ V))
    · refine eventually_of_mem self_mem_nhdsWithin fun γ (hγ : 0 < γ) ↦ ?_
      have hmah : Continuous (ProbabilityTheory.mahalanobisSq μ V) := by
        rw [funext (mahalanobisSq_def μ V)]
        exact (continuous_id.sub continuous_const).inner
          (V⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
            (continuous_id.sub continuous_const))
      exact (((continuous_const.sub (continuous_const.mul hmah)).max continuous_const).rpow_const
        fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable
    · refine eventually_of_mem (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 2 / ((d : ℝ) + 2)))
        fun γ hγ ↦ ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (by unfold unnormQGaussian; positivity)]
      exact unnormQGaussian_le_dom hγ.1 hγ.2 μ hV y
  rw [multivariateGaussianPDFReal_eq_div_integral μ hV x]
  refine ((tendsto_unnormQGaussian_nhdsGT_zero μ V x).div hZ_tend
    (integral_unnormGaussian_pos μ hV).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (qGaussianPDF_eq_div_integral hγ μ hV x).symm

private noncomputable def unnormStudent {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ProbabilityTheory.mahalanobisSq μ V x / (studentDoF γ d - 2)) ^
    (-(studentDoF γ d + (d : ℝ)) / 2)

private lemma studentMaxEntPDF_eq_div_integral {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / ((d : ℝ) + 2) < γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    studentMaxEntPDF γ μ V x = unnormStudent γ μ V x / ∫ y, unnormStudent γ μ V y := by
  set ν := studentDoF γ d
  set B : ℝ := Real.Gamma ((ν + (d : ℝ)) / 2) /
    (Real.Gamma (ν / 2) * (Real.pi * (ν - 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det)
  have heq : B * ∫ y, unnormStudent γ μ V y = 1 := by
    rw [← integral_const_mul]
    simpa only [studentMaxEntPDF_def, unnormStudent] using
      integral_studentMaxEntPDF_eq_one hγ_lo hγ_hi μ hV
  rw [studentMaxEntPDF_def, unnormStudent, eq_inv_of_mul_eq_one_right heq, div_inv_eq_mul, mul_comm]

private lemma tendsto_unnormStudent_nhdsLT_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun γ ↦ unnormStudent γ μ V x) (𝓝[<] 0) (𝓝 (unnormGaussian μ V x)) := by
  set Q := ProbabilityTheory.mahalanobisSq μ V x
  have hQ : 0 ≤ Q := mahalanobisSq_nonneg hV.posSemidef μ x
  have hneg0 : Tendsto (fun γ : ℝ ↦ -γ) (𝓝[<] 0) (𝓝 0) := by
    have h0 := (continuous_neg (G := ℝ)).continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, neg_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun γ : ℝ ↦ -γ) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg0
      (eventually_of_mem self_mem_nhdsWithin fun γ (hγ : γ < 0) ↦ neg_pos.mpr hγ)
  have hinv : Tendsto (fun γ : ℝ ↦ (-γ)⁻¹) (𝓝[<] 0) atTop := tendsto_inv_nhdsGT_zero.comp hneg
  let g : ℝ → ℝ := fun u ↦ Q / (2 * u - ((d : ℝ) + 2))
  have hg : Tendsto (fun u : ℝ ↦ u * g u) atTop (𝓝 (Q / 2)) := by
    have heq : (fun u : ℝ ↦ u * g u) =ᶠ[atTop] fun u ↦ Q / (2 - ((d : ℝ) + 2) / u) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; dsimp [g]; field_simp [hu.ne']
    refine Tendsto.congr' heq.symm ?_
    have hdiv0 : Tendsto (fun u : ℝ ↦ ((d : ℝ) + 2) / u) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_id).congr fun _ ↦ rfl
    have hden : Tendsto (fun u : ℝ ↦ 2 - ((d : ℝ) + 2) / u) atTop (𝓝 2) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv0
    exact tendsto_const_nhds.div hden two_ne_zero
  have hexp : Tendsto (fun u : ℝ ↦ ((1 + g u) ^ u)⁻¹) atTop (𝓝 ((Real.exp (Q / 2))⁻¹)) :=
    (Real.tendsto_one_add_rpow_exp_of_tendsto hg).inv₀ (Real.exp_pos _).ne'
  have htarget : (Real.exp (Q / 2))⁻¹ = unnormGaussian μ V x := by
    rw [← Real.exp_neg, unnormGaussian]; congr 1; ring
  rw [← htarget]
  have hev : (fun γ : ℝ ↦ unnormStudent γ μ V x) =ᶠ[𝓝[<] 0]
      fun γ ↦ ((1 + g (-γ)⁻¹) ^ (-γ)⁻¹)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
      (by positivity : (0 : ℝ) < (d : ℝ) + 2))] with γ hγ
    have hs_pos : 0 < studentDoF γ d - 2 := sub_pos.mpr ((two_lt_studentDoF_iff hγ.2 d).mpr hγ.1)
    have hsub_eq : studentDoF γ d - 2 = 2 * (-γ)⁻¹ - ((d : ℝ) + 2) := by
      rw [studentDoF_def]; field_simp [hγ.2.ne]; ring
    have hexp_eq : -(studentDoF γ d + (d : ℝ)) / 2 = -((-γ)⁻¹) := by
      rw [studentDoF_def]; field_simp [hγ.2.ne]; ring
    rw [unnormStudent, hexp_eq, Real.rpow_neg (by positivity), hsub_eq]
  exact (hexp.comp hinv).congr' hev.symm

private lemma unnormStudent_le_dom {d : ℕ} {γ : ℝ}
    (hγ_lo : -2 / (2 * (d : ℝ) + 5) ≤ γ) (hγ_hi : γ < 0)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) :
    unnormStudent γ μ V y ≤
      (1 + ProbabilityTheory.mahalanobisSq μ V y / ((d : ℝ) + 3)) ^ (-(((d : ℝ) + 3) / 2)) := by
  set Q := ProbabilityTheory.mahalanobisSq μ V y
  have hQ : 0 ≤ Q := mahalanobisSq_nonneg hV.posSemidef μ y
  set c : ℝ := (d : ℝ) + 3
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ge : c ≤ studentDoF γ d - 2 := by
    have h1 : -2 ≤ γ * (2 * (d : ℝ) + 5) := (div_le_iff₀ (by positivity)).mp hγ_lo
    have h2 : 2 * (d : ℝ) + 5 ≤ -2 / γ := (le_div_iff_of_neg hγ_hi).mpr (by linarith)
    rw [studentDoF_def]; dsimp [c]; linarith
  set s := studentDoF γ d - 2
  have hs_pos : 0 < s := hc_pos.trans_le hc_ge
  have hbern := one_add_mul_self_le_rpow_one_add
    (by linarith [div_nonneg hQ hs_pos.le] : (-1 : ℝ) ≤ Q / s) ((one_le_div hc_pos).mpr hc_ge)
  rw [show (s / c) * (Q / s) = Q / c by field_simp [hs_pos.ne', hc_pos.ne']] at hbern
  have h1s_pos : 0 < 1 + Q / s := by positivity
  have h1c_nn : 0 ≤ 1 + Q / c := add_nonneg zero_le_one (div_nonneg hQ hc_pos.le)
  have hpow1 : (1 + Q / c) ^ (c / 2) ≤ ((1 + Q / s) ^ (s / c)) ^ (c / 2) :=
    Real.rpow_le_rpow h1c_nn hbern (by positivity)
  rw [← Real.rpow_mul h1s_pos.le, div_mul_div_cancel₀ hc_pos.ne'] at hpow1
  have hpow2 : (1 + Q / s) ^ (s / 2) ≤ (1 + Q / s) ^ ((studentDoF γ d + (d : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (div_nonneg hQ hs_pos.le))
      (by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) d])
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg hQ hc_pos.le)) _) (hpow1.trans hpow2)
  rw [unnormStudent, show -(studentDoF γ d + (d : ℝ)) / 2 = -((studentDoF γ d + (d : ℝ)) / 2) by
    ring, Real.rpow_neg h1s_pos.le, Real.rpow_neg h1c_nn]
  exact hinv

private lemma integrable_domStudent {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (1 + ProbabilityTheory.mahalanobisSq μ V y / ((d : ℝ) + 3)) ^ (-(((d : ℝ) + 3) / 2)))
      volume := by
  set c : ℝ := (d : ℝ) + 3
  have hc : 0 < c := by dsimp [c]; positivity
  set S : Matrix (Fin d) (Fin d) ℝ := (c / 3) • V
  have hS : S.PosDef := hV.smul (div_pos hc (by norm_num))
  have hdet := hS.det_pos
  have hG1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (3 + (d : ℝ)) / 2)
  have hG2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 3 / 2)
  set K : ℝ := Real.Gamma ((3 + (d : ℝ)) / 2) /
    (Real.Gamma ((3 : ℝ) / 2) * (3 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt S.det)
  have hK : 0 < K := by dsimp [K]; positivity
  have hint_t : Integrable (TauCeti.Probability.multivariateTPDFReal μ S 3) volume :=
    Integrable.of_integral_ne_zero (by
      rw [TauCeti.Probability.integral_multivariateTPDFReal_eq_one μ (by norm_num) hS]
      exact one_ne_zero)
  refine (hint_t.const_mul K⁻¹).congr (.of_forall fun y ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateTPDFReal_of_posDef μ (by norm_num) hS y, Fintype.card_fin]
  have hquad : ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫ / 3 =
      ProbabilityTheory.mahalanobisSq μ V y / c := by
    change ProbabilityTheory.mahalanobisSq μ S y / 3 = _
    rw [show S = (c / 3) • V from rfl, mahalanobisSq_smul_left (div_pos hc (by norm_num))]
    field_simp [hc.ne']
  rw [hquad, show -((3 + (d : ℝ)) / 2) = -(c / 2) by dsimp [c]; ring]
  change K⁻¹ * (K * (1 + ProbabilityTheory.mahalanobisSq μ V y / c) ^ (-(c / 2))) = _
  rw [inv_mul_cancel_left₀ hK.ne']

/-- For positive definite `V`, as `γ → 0-`, `studentMaxEntPDF γ μ V x` converges pointwise to
`TauCeti.Probability.multivariateGaussianPDFReal μ V x`. -/
theorem tendsto_studentMaxEntPDF_nhdsLT_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun γ ↦ studentMaxEntPDF γ μ V x) (𝓝[<] 0)
      (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal μ V x)) := by
  have hZ_tend : Tendsto (fun γ ↦ ∫ y, unnormStudent γ μ V y) (𝓝[<] 0)
      (𝓝 (∫ y, unnormGaussian μ V y)) := by
    let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (1 + ProbabilityTheory.mahalanobisSq μ V y / ((d : ℝ) + 3)) ^ (-(((d : ℝ) + 3) / 2))
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ (integrable_domStudent μ hV)
      (ae_of_all _ (tendsto_unnormStudent_nhdsLT_zero μ hV))
    · refine eventually_of_mem (Ioo_mem_nhdsLT (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
        (by positivity : (0 : ℝ) < (d : ℝ) + 2))) fun γ hγ ↦ ?_
      have hs_pos : 0 < studentDoF γ d - 2 :=
        sub_pos.mpr ((two_lt_studentDoF_iff hγ.2 d).mpr hγ.1)
      have hmah : Continuous (ProbabilityTheory.mahalanobisSq μ V) := by
        rw [funext (mahalanobisSq_def μ V)]
        exact (continuous_id.sub continuous_const).inner
          (V⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
            (continuous_id.sub continuous_const))
      exact ((continuous_const.add (hmah.div_const _)).rpow_const fun y ↦ Or.inl (by
        have hQ := mahalanobisSq_nonneg hV.posSemidef μ y
        change 1 + ProbabilityTheory.mahalanobisSq μ V y / (studentDoF γ d - 2) ≠ 0
        positivity)).aestronglyMeasurable
    · refine eventually_of_mem (Ioo_mem_nhdsLT (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
        (by positivity : (0 : ℝ) < 2 * (d : ℝ) + 5))) fun γ hγ ↦ ae_of_all _ fun y ↦ ?_
      have hQ := mahalanobisSq_nonneg hV.posSemidef μ y
      have hlt : -2 / ((d : ℝ) + 2) < -2 / (2 * (d : ℝ) + 5) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have hs_pos : 0 < studentDoF γ d - 2 :=
        sub_pos.mpr ((two_lt_studentDoF_iff hγ.2 d).mpr (hlt.trans hγ.1))
      rw [Real.norm_of_nonneg (by
        dsimp [unnormStudent]
        exact Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg hQ hs_pos.le)) _)]
      exact unnormStudent_le_dom hγ.1.le hγ.2 μ hV y
  rw [multivariateGaussianPDFReal_eq_div_integral μ hV x]
  refine ((tendsto_unnormStudent_nhdsLT_zero μ hV x).div hZ_tend
    (integral_unnormGaussian_pos μ hV).ne').congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
    (by positivity : (0 : ℝ) < (d : ℝ) + 2))] with γ hγ
  exact (studentMaxEntPDF_eq_div_integral hγ.1 hγ.2 μ hV x).symm

/-- For positive definite `V`, along `𝓝[≠] 0`, `meanCovMaxEntPDF γ μ V x` converges pointwise to
`TauCeti.Probability.multivariateGaussianPDFReal μ V x`. -/
theorem tendsto_meanCovMaxEntPDF_nhdsNE_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun γ ↦ meanCovMaxEntPDF γ μ V x) (𝓝[≠] 0)
      (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal μ V x)) := by
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
  refine ⟨?_, ?_⟩
  · refine (tendsto_studentMaxEntPDF_nhdsLT_zero μ hV x).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
      (by positivity : (0 : ℝ) < (d : ℝ) + 2))] with γ hγ
    exact (meanCovMaxEntPDF_of_neg hγ.1 hγ.2 μ V x).symm
  · refine (tendsto_qGaussianPDF_nhdsGT_zero μ hV x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (meanCovMaxEntPDF_of_pos hγ μ V x).symm

/-- Integrability, nonnegativity, and unit mass for `meanCovMaxEntPDF γ μ V`. -/
theorem integrable_meanCovMaxEntPDF {d : ℕ} {γ : ℝ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hγ : -2 / ((d : ℝ) + 2) < γ ∧ γ ≠ 0) :
    Integrable (meanCovMaxEntPDF γ μ V) volume ∧
      (∀ x, 0 ≤ meanCovMaxEntPDF γ μ V x) ∧ ∫ x, meanCovMaxEntPDF γ μ V x = 1 := by
  rcases lt_or_gt_of_ne hγ.2 with hneg | hpos
  · rw [show meanCovMaxEntPDF γ μ V = studentMaxEntPDF γ μ V from
      funext (meanCovMaxEntPDF_of_neg hγ.1 hneg μ V)]
    exact ⟨integrable_studentMaxEntPDF hγ.1 hneg μ hV,
      fun x ↦ (studentMaxEntPDF_pos hγ.1 hneg μ hV x).le,
      integral_studentMaxEntPDF_eq_one hγ.1 hneg μ hV⟩
  · rw [show meanCovMaxEntPDF γ μ V = qGaussianPDF γ μ V from
      funext (meanCovMaxEntPDF_of_pos hpos μ V)]
    exact ⟨integrable_qGaussianPDF hpos μ hV, qGaussianPDF_nonneg hpos μ V,
      integral_qGaussianPDF_eq_one hpos μ hV⟩

/-- The `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` associated with `meanCovMaxEntPDF γ μ V`
for `V.PosDef` and `-2 / (d + 2) < γ`, `γ ≠ 0`. -/
@[expose] def meanCovMaxEntProbMeasure {d : ℕ} (γ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hγ : -2 / ((d : ℝ) + 2) < γ ∧ γ ≠ 0) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  @Measure.toProbabilityMeasure (EuclideanSpace ℝ (Fin d)) _
    (volume.withDensity fun x ↦ ENNReal.ofReal (meanCovMaxEntPDF γ μ V x))
    (isProbabilityMeasure_withDensity_ofReal
      (integrable_meanCovMaxEntPDF μ hV hγ).1
      (ae_of_all _ (integrable_meanCovMaxEntPDF μ hV hγ).2.1)
      (integrable_meanCovMaxEntPDF μ hV hγ).2.2)

/-- For positive definite `V`, as `γ → 0+`, the probability measures with density
`qGaussianPDF γ μ V` converge weakly in `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` to
`(ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure`. -/
theorem tendsto_qGaussianProbMeasure_nhdsGT_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Tendsto
      (fun γ : ℝ ↦
        if h : 0 < γ then
          @Measure.toProbabilityMeasure (EuclideanSpace ℝ (Fin d)) _
            (volume.withDensity fun x ↦ ENNReal.ofReal (qGaussianPDF γ μ V x))
            (isProbabilityMeasure_withDensity_ofReal (integrable_qGaussianPDF h μ hV)
              (ae_of_all _ (qGaussianPDF_nonneg h μ V))
              (integral_qGaussianPDF_eq_one h μ hV))
        else (ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure)
      (𝓝[>] (0 : ℝ))
      (𝓝 (ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure) := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun γ x ↦
    if 0 < γ then qGaussianPDF γ μ V x else TauCeti.Probability.multivariateGaussianPDFReal μ V x
  have hf_int : ∀ γ, Integrable (f γ) volume := fun γ ↦ by
    dsimp [f]; split_ifs with h
    · exact integrable_qGaussianPDF h μ hV
    · exact integrable_multivariateGaussianPDFReal_local μ hV
  have hf_nn : ∀ γ, 0 ≤ᵐ[volume] f γ := fun γ ↦ ae_of_all _ fun x ↦ by
    dsimp [f]; split_ifs with h
    · exact qGaussianPDF_nonneg h μ V x
    · exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ V x
  have hf_one : ∀ γ, ∫ x, f γ x = 1 := fun γ ↦ by
    dsimp [f]; split_ifs with h
    · exact integral_qGaussianPDF_eq_one h μ hV
    · exact integral_multivariateGaussianPDFReal_eq_one_local μ hV
  rw [multivariateGaussian_toProbabilityMeasure_eq μ hV]
  refine (tendsto_probabilityMeasure_withDensity_of_tendsto_ae hf_int
    (integrable_multivariateGaussianPDFReal_local μ hV) hf_nn
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ V))
    hf_one (integral_multivariateGaussianPDFReal_eq_one_local μ hV)
    (ae_of_all _ fun x ↦ (tendsto_qGaussianPDF_nhdsGT_zero μ hV x).congr' ?_)).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ); simp [f, hγ]
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    simp only [hγ, ↓reduceDIte]
    congr 1; ext1; simp [f, hγ]

/-- Along any countably generated filter `l` on which `γ i ∈ (-2 / (d + 2), ∞) \ {0}` converges to
`0`, `meanCovMaxEntProbMeasure (γ i) μ hV (hγ i)` converges weakly in
`ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` to
`(ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure`. -/
theorem tendsto_meanCovMaxEntProbMeasure_nhdsNE_zero {d : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {γ : ι → ℝ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hγ : ∀ i, -2 / ((d : ℝ) + 2) < γ i ∧ γ i ≠ 0) (hlim : Tendsto γ l (𝓝 0)) :
    Tendsto (fun i ↦ meanCovMaxEntProbMeasure (γ i) μ hV (hγ i)) l
      (𝓝 (ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure) := by
  rw [multivariateGaussian_toProbabilityMeasure_eq μ hV]
  exact tendsto_probabilityMeasure_withDensity_of_tendsto_ae
    (fun i ↦ (integrable_meanCovMaxEntPDF μ hV (hγ i)).1)
    (integrable_multivariateGaussianPDFReal_local μ hV)
    (fun i ↦ ae_of_all _ (integrable_meanCovMaxEntPDF μ hV (hγ i)).2.1)
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ V))
    (fun i ↦ (integrable_meanCovMaxEntPDF μ hV (hγ i)).2.2)
    (integral_multivariateGaussianPDFReal_eq_one_local μ hV)
    (ae_of_all _ fun x ↦ (tendsto_meanCovMaxEntPDF_nhdsNE_zero μ hV x).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun i ↦ (hγ i).2)))

end GaussianLimits

/-! ### 2. Acceptance-Region Calibration, Affine Equivariance, and Limiting Regimes -/

section CalibrationAndEquivariance

/-- For `(d : ℝ) + 2 < R ^ 2` and positive definite `V`, `calibratedRefPDF R μ V` belongs to
`meanCovFeasible (calibratedGamma d R) μ V`, is the unique global maximizer (up to `volume`-a.e.
equality) of every `(calibratedGamma d R)`-admissible projective entropy, and has support closure
`acceptanceEllipsoid μ V R`. -/
theorem calibratedRefPDF_isUniqueMaximizer_and_support {d : ℕ} {R : ℝ}
    (hR : (d : ℝ) + 2 < R ^ 2) (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    calibratedRefPDF R μ V ∈ meanCovFeasible (calibratedGamma d R) μ V ∧
      (∀ F : ℝ → ℝ, IsAdmissibleTransform (calibratedGamma d R) F →
        calibratedRefPDF R μ V ∈
          argmaxSet (meanCovFeasible (calibratedGamma d R) μ V)
            (sectionEntropy volume (calibratedGamma d R) F) ∧
        ∀ q : EuclideanSpace ℝ (Fin d) → ℝ,
          q ∈ argmaxSet (meanCovFeasible (calibratedGamma d R) μ V)
            (sectionEntropy volume (calibratedGamma d R) F) ↔
          q ∈ meanCovFeasible (calibratedGamma d R) μ V ∧
            q =ᵐ[volume] calibratedRefPDF R μ V) ∧
      closure (Function.support (calibratedRefPDF R μ V)) = acceptanceEllipsoid μ V R := by
  have hfun : calibratedRefPDF R μ V = qGaussianPDF (calibratedGamma d R) μ V :=
    funext (calibratedRefPDF_eq_qGaussianPDF hR μ V)
  have hγ : 0 < calibratedGamma d R := calibratedGamma_pos hR
  refine ⟨?_, fun F hF ↦ ⟨?_, fun q ↦ ?_⟩, closure_support_calibratedRefPDF hR μ hV⟩
  · rw [hfun]; exact qGaussianPDF_mem_meanCovFeasible hγ μ hV
  · rw [hfun]; exact qGaussianPDF_mem_argmaxSet_meanCov hγ μ hV hF
  · rw [hfun]; exact mem_argmaxSet_meanCov_iff_ae_eq_qGaussianPDF hγ μ hV hF

/-- Measure associated with the calibrated reference density `calibratedRefPDF R μ V`. -/
@[expose] def calibratedRefMeasure {d : ℕ} (R : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (calibratedRefPDF R μ V x)

/-- Unfolding lemma for `calibratedRefMeasure`. -/
theorem calibratedRefMeasure_def {d : ℕ} (R : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) :
    calibratedRefMeasure R μ V =
      volume.withDensity fun x ↦ ENNReal.ofReal (calibratedRefPDF R μ V x) := rfl

/-- Under any invertible matrix `B` (`IsUnit B.det`) and translation `b`, evaluating
`calibratedRefPDF` at transformed parameters `(b + B μ, B V Bᵀ)` and `b + B x` scales
`calibratedRefPDF R μ V x` by `|B.det|⁻¹`. -/
theorem calibratedRefPDF_affine_apply {d : ℕ} (R : ℝ)
    (μ b : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B.det) (x : EuclideanSpace ℝ (Fin d)) :
    calibratedRefPDF R (b + B.toEuclideanLin μ) (B * V * B.transpose) (b + B.toEuclideanLin x) =
      |B.det|⁻¹ * calibratedRefPDF R μ V x := by
  have hq : ProbabilityTheory.mahalanobisSq (b + B.toEuclideanLin μ) (B * V * B.transpose)
      (b + B.toEuclideanLin x) = ProbabilityTheory.mahalanobisSq μ V x := by
    rw [add_comm b (B.toEuclideanLin μ), add_comm b (B.toEuclideanLin x)]
    exact ProbabilityTheory.mahalanobisSq_affine hB μ b x
  have hdet : Real.sqrt (B * V * B.transpose).det = |B.det| * Real.sqrt V.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show B.det * V.det * B.det = B.det ^ 2 * V.det by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [calibratedRefPDF_def, calibratedRefPDF_def, hq, hdet, div_mul_eq_div_div_swap,
    div_eq_inv_mul]; ring

/-- Pushing `calibratedRefMeasure R μ V` forward along an invertible affine transformation
`x ↦ b + B.toEuclideanLin x` (`IsUnit B.det`) yields
`calibratedRefMeasure R (b + B.toEuclideanLin μ) (B * V * B.transpose)`. -/
theorem map_affine_calibratedRefMeasure {d : ℕ} (R : ℝ)
    (μ b : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B.det) :
    (calibratedRefMeasure R μ V).map (fun x ↦ b + B.toEuclideanLin x) =
      calibratedRefMeasure R (b + B.toEuclideanLin μ) (B * V * B.transpose) := by
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := B.toEuclideanCLE hB.ne_zero
  have hAfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ b + B.toEuclideanLin x) = fun x ↦ b + A x := by
    ext x; simp [A]
  rw [calibratedRefMeasure_def, hAfun, Measure.map_affine_withDensity volume A b,
    calibratedRefMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hdetA : LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      B.det := by simp [A]
  rw [hdetA, abs_inv]
  have hy : y = b + B.toEuclideanLin (A.symm (y - b)) := by
    change y = b + B.toEuclideanLin ((B.toEuclideanCLE hB.ne_zero).symm (y - b))
    have h1 := (B.toEuclideanCLE hB.ne_zero).apply_symm_apply (y - b)
    rw [Matrix.toEuclideanCLE_apply] at h1; rw [h1, add_sub_cancel]
  have hpdf := calibratedRefPDF_affine_apply R μ b V hB (A.symm (y - b))
  rw [← hy] at hpdf; dsimp only
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), hpdf]

/-- As `R → √((d : ℝ) + 2)+`, the calibrated deformation parameter `calibratedGamma d R` diverges
to `atTop`. -/
theorem tendsto_calibratedGamma_nhdsGT_atTop (d : ℕ) :
    Tendsto (calibratedGamma d) (𝓝[>] (Real.sqrt ((d : ℝ) + 2))) atTop := by
  have hnum : Tendsto (fun R : ℝ ↦ R ^ 2 - (d : ℝ) - 2)
      (𝓝[>] (Real.sqrt ((d : ℝ) + 2))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun R : ℝ ↦ R ^ 2 - (d : ℝ) - 2) :=
        ((continuous_pow 2).sub continuous_const).sub continuous_const
      have ht := (hc.continuousAt (x := Real.sqrt ((d : ℝ) + 2))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (Real.sqrt ((d : ℝ) + 2))))
      rw [Real.sq_sqrt (by positivity)] at ht
      simpa only [show (d : ℝ) + 2 - (d : ℝ) - 2 = 0 by ring] using ht
    · refine eventually_of_mem self_mem_nhdsWithin fun R (hR : Real.sqrt ((d : ℝ) + 2) < R) ↦ ?_
      have hsq : (d : ℝ) + 2 < R ^ 2 := by
        simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)] using
          pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) two_ne_zero
      exact mem_Ioi.mpr (by linarith)
  refine ((tendsto_inv_nhdsGT_zero.comp hnum).const_mul_atTop zero_lt_two).congr fun R ↦ ?_
  dsimp only [Function.comp_def]; rw [calibratedGamma_def, div_eq_mul_inv]

/-- As `R → √((d : ℝ) + 2)+`, the calibrated shape exponent `calibratedAlpha d R` converges to `0`.
-/
theorem tendsto_calibratedAlpha_nhdsGT_zero (d : ℕ) :
    Tendsto (calibratedAlpha d) (𝓝[>] (Real.sqrt ((d : ℝ) + 2))) (𝓝 0) := by
  have hc : Continuous (calibratedAlpha d) := by
    rw [funext (calibratedAlpha_def d)]
    exact (((continuous_pow 2).sub continuous_const).sub continuous_const).div_const 2
  have ht := (hc.continuousAt (x := Real.sqrt ((d : ℝ) + 2))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (Real.sqrt ((d : ℝ) + 2))))
  rw [calibratedAlpha_def, Real.sq_sqrt (by positivity)] at ht
  simpa only [show ((d : ℝ) + 2 - (d : ℝ) - 2) / 2 = 0 by ring] using ht

/-- As `R → ∞`, the calibrated deformation parameter `calibratedGamma d R` converges to `0`. -/
theorem tendsto_calibratedGamma_atTop (d : ℕ) :
    Tendsto (calibratedGamma d) atTop (𝓝 0) := by
  have hsq : Tendsto (fun R : ℝ ↦ R ^ 2 - (d : ℝ) - 2) atTop atTop := by
    simpa only [sub_eq_add_neg, add_assoc] using
      tendsto_atTop_add_const_right atTop (-(d : ℝ) - 2) (tendsto_pow_atTop two_ne_zero)
  exact tendsto_const_nhds.div_atTop hsq

private lemma continuousAt_gamma_pos {s : ℝ} (hs : 0 < s) : ContinuousAt Real.Gamma s := by
  rw [show Real.Gamma = fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re from
    funext fun t ↦ by rw [Complex.Gamma_ofReal, Complex.ofReal_re]]
  refine Complex.continuous_re.continuousAt.comp
    ((Complex.continuousAt_Gamma (s : ℂ) fun m hm ↦ ?_).comp Complex.continuous_ofReal.continuousAt)
  have hre := congrArg Complex.re hm
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma tendsto_calibratedConst_nhdsGT (d : ℕ) :
    Tendsto (calibratedConst d) (𝓝[>] (Real.sqrt ((d : ℝ) + 2)))
      (𝓝 (Real.Gamma (((d : ℝ) + 2) / 2) / (Real.pi * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2))) := by
  have hR2 : Tendsto (fun R : ℝ ↦ R ^ 2) (𝓝[>] (Real.sqrt ((d : ℝ) + 2)))
      (𝓝 ((d : ℝ) + 2)) := by
    have ht := ((continuous_pow 2).continuousAt (x := Real.sqrt ((d : ℝ) + 2))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (Real.sqrt ((d : ℝ) + 2))))
    rwa [Real.sq_sqrt (by positivity)] at ht
  have hnum := (continuousAt_gamma_pos (by positivity : (0 : ℝ) < ((d : ℝ) + 2) / 2)).tendsto.comp
    (hR2.div_const 2)
  have hpow : Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2) ^ ((d : ℝ) / 2))
      (𝓝[>] (Real.sqrt ((d : ℝ) + 2))) (𝓝 ((Real.pi * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2))) :=
    ((tendsto_const_nhds (x := Real.pi)).mul hR2).rpow_const (Or.inl (by positivity))
  have hgam_den : Tendsto (fun R : ℝ ↦ Real.Gamma ((R ^ 2 - (d : ℝ)) / 2))
      (𝓝[>] (Real.sqrt ((d : ℝ) + 2))) (𝓝 (Real.Gamma 1)) :=
    (continuousAt_gamma_pos one_pos).tendsto.comp (by
      simpa only [show ((d : ℝ) + 2 - (d : ℝ)) / 2 = (1 : ℝ) by ring] using
        (hR2.sub_const (d : ℝ)).div_const 2)
  have hden := hpow.mul hgam_den; rw [Real.Gamma_one, mul_one] at hden
  exact (hnum.div hden (Real.rpow_pos_of_pos (by positivity) _).ne').congr
    fun R ↦ (calibratedConst_def d R).symm

/-- For every `V : Matrix (Fin d) (Fin d) ℝ` and `x` off the boundary sphere
`ProbabilityTheory.mahalanobisSq μ V x ≠ (d : ℝ) + 2`, as `R → √((d : ℝ) + 2)+`,
`calibratedRefPDF R μ V x` converges to the uniform density on the ellipsoid of squared radius
`d + 2`. -/
theorem tendsto_calibratedRefPDF_nhdsGT_uniform {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ProbabilityTheory.mahalanobisSq μ V x ≠ (d : ℝ) + 2) :
    Tendsto (fun R ↦ calibratedRefPDF R μ V x) (𝓝[>] (Real.sqrt ((d : ℝ) + 2)))
      (𝓝 ((acceptanceEllipsoid μ V (Real.sqrt ((d : ℝ) + 2))).indicator
        (fun _ ↦ Real.Gamma (((d : ℝ) + 2) / 2) /
          ((Real.pi * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det)) x)) := by
  set Q := ProbabilityTheory.mahalanobisSq μ V x
  set r₀ := Real.sqrt ((d : ℝ) + 2)
  have hr₀_sq : r₀ ^ 2 = (d : ℝ) + 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Set.indicator_of_mem ((mem_acceptanceEllipsoid_iff μ V r₀ x).mpr (hr₀_sq ▸ hlt.le))]
    have hconst : Tendsto (fun R ↦ calibratedConst d R / Real.sqrt V.det) (𝓝[>] r₀)
        (𝓝 (Real.Gamma (((d : ℝ) + 2) / 2) /
          ((Real.pi * ((d : ℝ) + 2)) ^ ((d : ℝ) / 2) * Real.sqrt V.det))) := by
      simpa only [div_div] using (tendsto_calibratedConst_nhdsGT d).div_const (Real.sqrt V.det)
    have hR2 : Tendsto (fun R : ℝ ↦ R ^ 2) (𝓝[>] r₀) (𝓝 ((d : ℝ) + 2)) := by
      have ht := ((continuous_pow 2).continuousAt (x := r₀)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi r₀))
      rwa [hr₀_sq] at ht
    have hbase : Tendsto (fun R : ℝ ↦ max (1 - Q / R ^ 2) 0) (𝓝[>] r₀)
        (𝓝 (max (1 - Q / ((d : ℝ) + 2)) 0)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := Q)).div hR2 (by positivity))).max tendsto_const_nhds)
    have hbase_ne : max (1 - Q / ((d : ℝ) + 2)) 0 ≠ 0 :=
      (lt_max_of_lt_left (sub_pos.mpr ((div_lt_one (by positivity)).mpr hlt))).ne'
    have hpow := hbase.rpow (tendsto_calibratedAlpha_nhdsGT_zero d) (Or.inl hbase_ne)
    rw [Real.rpow_zero] at hpow
    simpa only [calibratedRefPDF_def, mul_one] using hconst.mul hpow
  · rw [Set.indicator_of_notMem
      (fun h ↦ not_le_of_gt hgt (hr₀_sq ▸ (mem_acceptanceEllipsoid_iff μ V r₀ x).mp h))]
    have hR2_mem : {R : ℝ | R ^ 2 < Q} ∈ 𝓝[>] r₀ :=
      nhdsWithin_le_nhds ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
        (by simpa [hr₀_sq] using hgt))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR2_mem, self_mem_nhdsWithin] with R hRQ (hRr : r₀ < R)
    have hR2_gt : (d : ℝ) + 2 < R ^ 2 := by
      simpa [hr₀_sq] using pow_lt_pow_left₀ hRr (Real.sqrt_nonneg _) two_ne_zero
    have hle : 1 - Q / R ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_le_div (by linarith [Nat.cast_nonneg (α := ℝ) d])]; exact hRQ.le
    rw [calibratedRefPDF_def, max_eq_right hle,
      Real.zero_rpow (calibratedAlpha_pos hR2_gt).ne', mul_zero]

/-- For positive definite `V`, as `R → ∞`, `calibratedRefPDF R μ V x` converges pointwise to
`TauCeti.Probability.multivariateGaussianPDFReal μ V x`. -/
theorem tendsto_calibratedRefPDF_atTop {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun R ↦ calibratedRefPDF R μ V x) atTop
      (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal μ V x)) := by
  have hγ_pos : Tendsto (calibratedGamma d) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_calibratedGamma_atTop d)
      (by
        filter_upwards [eventually_gt_atTop (Real.sqrt ((d : ℝ) + 2))] with R hR
        have hR2 : (d : ℝ) + 2 < R ^ 2 := by
          simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)] using
            pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) two_ne_zero
        exact calibratedGamma_pos hR2)
  refine ((tendsto_qGaussianPDF_nhdsGT_zero μ hV x).comp hγ_pos).congr' ?_
  filter_upwards [eventually_gt_atTop (Real.sqrt ((d : ℝ) + 2))] with R hR
  have hR2 : (d : ℝ) + 2 < R ^ 2 := by
    simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)] using
      pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) two_ne_zero
  exact (calibratedRefPDF_eq_qGaussianPDF hR2 μ V x).symm

/-- For positive definite `V` and any sequence `R n → ∞` with `(d : ℝ) + 2 < (R n) ^ 2`, the
calibrated probability measures `(calibratedRefMeasure (R n) μ V).toProbabilityMeasure` converge
weakly in `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` to
`(ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure`. -/
theorem tendsto_calibratedRefProbMeasure_atTop {d : ℕ} {R : ℕ → ℝ}
    (hR : ∀ n, (d : ℝ) + 2 < (R n) ^ 2) (hR_top : Tendsto R atTop atTop)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    Tendsto
      (fun n ↦
        @Measure.toProbabilityMeasure (EuclideanSpace ℝ (Fin d)) _
          (calibratedRefMeasure (R n) μ V)
          (by
            have hfun : calibratedRefPDF (R n) μ V = qGaussianPDF (calibratedGamma d (R n)) μ V :=
              funext (calibratedRefPDF_eq_qGaussianPDF (hR n) μ V)
            have hγ := calibratedGamma_pos (hR n)
            rw [calibratedRefMeasure_def, hfun]
            exact isProbabilityMeasure_withDensity_ofReal (integrable_qGaussianPDF hγ μ hV)
              (ae_of_all _ (qGaussianPDF_nonneg hγ μ V))
              (integral_qGaussianPDF_eq_one hγ μ hV)))
      atTop (𝓝 (ProbabilityTheory.multivariateGaussian μ V).toProbabilityMeasure) := by
  rw [multivariateGaussian_toProbabilityMeasure_eq μ hV]
  have hmeas_fun : ∀ n, calibratedRefPDF (R n) μ V = qGaussianPDF (calibratedGamma d (R n)) μ V :=
    fun n ↦ funext (calibratedRefPDF_eq_qGaussianPDF (hR n) μ V)
  refine tendsto_probabilityMeasure_withDensity_of_tendsto_ae
    (fun n ↦ by rw [hmeas_fun n]; exact integrable_qGaussianPDF (calibratedGamma_pos (hR n)) μ hV)
    (integrable_multivariateGaussianPDFReal_local μ hV)
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [hmeas_fun n]; exact qGaussianPDF_nonneg (calibratedGamma_pos (hR n)) μ V x)
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ V))
    (fun n ↦ by
      rw [hmeas_fun n]; exact integral_qGaussianPDF_eq_one (calibratedGamma_pos (hR n)) μ hV)
    (integral_multivariateGaussianPDFReal_eq_one_local μ hV)
    (ae_of_all _ fun x ↦ (tendsto_calibratedRefPDF_atTop μ hV x).comp hR_top)

/-- The calibrated deformation parameter `calibratedGamma d R` is strictly positive if and only if
`(d : ℝ) + 2 < R ^ 2`. -/
theorem calibratedGamma_pos_iff (d : ℕ) (R : ℝ) :
    0 < calibratedGamma d R ↔ (d : ℝ) + 2 < R ^ 2 := by
  rw [calibratedGamma_def, div_pos_iff_of_pos_left zero_lt_two]
  constructor <;> intro h <;> linarith

/-- For `1 ≤ d`, positive definite `V`, `0 < R`, and `0 < α`, if a Beta-ellipsoidal density
`x ↦ C * (max (1 - mahalanobisSq μ V x / R ^ 2) 0) ^ α` integrates to `1` and has covariance
entries `V i j`, then `R ^ 2 = (d : ℝ) + 2 + 2 * α` and `(d : ℝ) + 2 < R ^ 2`. -/
theorem radiusSq_gt_dim_add_two_of_betaEllipsoid_cov {d : ℕ} (hd : 1 ≤ d)
    {μ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {R α C : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hf_mass : ∫ x, C * (max (1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2) 0) ^ α = 1)
    (hf_cov : ∀ i j : Fin d,
      ∫ x, (x i - μ i) * (x j - μ j) *
        (C * (max (1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2) 0) ^ α) = V i j) :
    R ^ 2 = (d : ℝ) + 2 + 2 * α ∧ (d : ℝ) + 2 < R ^ 2 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    C * (max (1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2) 0) ^ α
  have hmah_cont : Continuous (ProbabilityTheory.mahalanobisSq μ V) := by
    rw [funext (mahalanobisSq_def μ V)]
    exact (continuous_id.sub continuous_const).inner
      (V⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have hf_cont : Continuous f := continuous_const.mul
    (((continuous_const.sub (hmah_cont.div_const _)).max continuous_const).rpow_const
      fun _ ↦ Or.inr hα.le)
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hsqrt_pos : 0 < (CFC.sqrt V).det := by
    have hpsd : (CFC.sqrt V).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)
    refine (hpsd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_).det_pos
    have hsq : CFC.sqrt V * CFC.sqrt V = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
    have hp := hV.det_pos; rw [← hsq, Matrix.det_mul, h0, mul_zero] at hp; exact lt_irrefl 0 hp
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (CFC.sqrt V).toEuclideanCLE hsqrt_pos.ne'
  have hnorm_whiten (z : EuclideanSpace ℝ (Fin d)) :
      ProbabilityTheory.mahalanobisSq μ V (μ + L z) = ‖z‖ ^ 2 := by
    rw [mahalanobisSq_eq_mahalanobisForm, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hV,
      add_sub_cancel_left]
    have h1 : (CFC.sqrt V)⁻¹.toEuclideanLin (L z) = z := by simpa [L] using L.symm_apply_apply z
    rw [h1]
  have hint_cov (i j : Fin d) :
      Integrable (fun x ↦ V⁻¹ i j * ((x i - μ i) * (x j - μ j) * f x)) volume := by
    have hball : {x | ProbabilityTheory.mahalanobisSq μ V x ≤ R ^ 2} =
        (fun z ↦ μ + L z) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, mem_closedBall_zero_iff]
      constructor
      · intro hx; refine ⟨L.symm (x - μ), ?_, by simp⟩
        have h1 : ‖L.symm (x - μ)‖ ^ 2 = ProbabilityTheory.mahalanobisSq μ V x := by
          rw [mahalanobisSq_eq_mahalanobisForm, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hV]; simp [L]
        have h2 := Real.sqrt_le_sqrt (h1 ▸ hx)
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le] at h2
      · rintro ⟨z, hz, rfl⟩; rw [hnorm_whiten z]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hcomp_set : IsCompact {x | ProbabilityTheory.mahalanobisSq μ V x ≤ R ^ 2} := by
      rw [hball]; exact (isCompact_closedBall 0 R).image (continuous_const.add L.continuous)
    have hcomp : HasCompactSupport (fun x ↦ (x i - μ i) * (x j - μ j) * f x) := by
      refine HasCompactSupport.of_support_subset_isCompact hcomp_set fun x hx ↦ ?_
      by_contra hnot
      have hle : 1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2 ≤ 0 := by
        rw [sub_nonpos, one_le_div hR2]; exact (not_le.mp hnot).le
      exact hx (by simp [f, max_eq_right hle, Real.zero_rpow hα.ne'])
    exact ((((EuclideanSpace.proj i).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj j).continuous.sub continuous_const)).mul
      hf_cont).integrable_of_hasCompactSupport hcomp |>.const_mul _
  have hsymm : V.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hV.isHermitian.eq
  have hmah_lhs : ∫ x, ProbabilityTheory.mahalanobisSq μ V x * f x = (d : ℝ) := by
    have hint_all (i j : Fin d) := hint_cov i j
    have hsum_eq : (fun x ↦ ProbabilityTheory.mahalanobisSq μ V x * f x) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, V⁻¹ i j * ((x i - μ i) * (x j - μ j) * f x) := by
      ext x; rw [mahalanobisSq_def, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, PiLp.sub_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_all i j]
    calc ∑ i : Fin d, ∫ x, ∑ j : Fin d, V⁻¹ i j * ((x i - μ i) * (x j - μ j) * f x)
        = ∑ i : Fin d, ∑ j : Fin d, V⁻¹ i j * V j i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ hint_all i j]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_const_mul, hf_cov i j, hsymm.apply j i]
      _ = ∑ i : Fin d, (V⁻¹ * V) i i :=
          Finset.sum_congr rfl fun i _ ↦
            (Matrix.mul_apply (M := V⁻¹) (N := V) (i := i) (k := i)).symm
      _ = (d : ℝ) := by simp [Matrix.nonsing_inv_mul V hV.det_pos.ne'.isUnit]
  have himg : (fun z : EuclideanSpace ℝ (Fin d) ↦ μ + L z) '' Set.univ = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨L.symm (x - μ), trivial, by simp⟩⟩
  have hdetL : |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| =
      Real.sqrt V.det := by
    have hsq_det : (CFC.sqrt V).det = Real.sqrt V.det := by
      have hsq : (CFC.sqrt V).det * (CFC.sqrt V).det = V.det := by
        rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg]
      rw [← hsq, Real.sqrt_mul_self hsqrt_pos.le]
    rw [show (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (CFC.sqrt V).toEuclideanCLE hsqrt_pos.ne' from rfl, Matrix.det_toEuclideanCLE, hsq_det,
      abs_of_pos (Real.sqrt_pos.mpr hV.det_pos)]
  have hwhiten_f : (∫ x, f x) = (Real.sqrt V.det * C) *
      ∫ z : EuclideanSpace ℝ (Fin d), (max (1 - (R ^ 2)⁻¹ * ‖z‖ ^ 2) 0) ^ α := by
    have hch := ContinuousLinearEquiv.integral_image_affine L μ f Set.univ volume
    rw [himg, setIntegral_univ, setIntegral_univ, hdetL] at hch
    rw [hch, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [f, smul_eq_mul, hnorm_whiten z, div_eq_inv_mul, mul_comm (R ^ 2)⁻¹]; ring
  have hwhiten_mah : ∫ x, ProbabilityTheory.mahalanobisSq μ V x * f x = (Real.sqrt V.det * C) *
      ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * (max (1 - (R ^ 2)⁻¹ * ‖z‖ ^ 2) 0) ^ α := by
    have hch := ContinuousLinearEquiv.integral_image_affine L μ
      (fun x ↦ ProbabilityTheory.mahalanobisSq μ V x * f x) Set.univ volume
    rw [himg, setIntegral_univ, setIntegral_univ, hdetL] at hch
    rw [hch, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [f, smul_eq_mul, hnorm_whiten z, div_eq_inv_mul, mul_comm (R ^ 2)⁻¹]; ring
  have hmah_rhs : ∫ x, ProbabilityTheory.mahalanobisSq μ V x * f x =
      (d : ℝ) / (2 * (R ^ 2)⁻¹ * (α + 1 + (d : ℝ) / 2)) := by
    rw [hwhiten_mah, integral_norm_sq_mul_one_sub_norm_sq_pos_rpow (inv_pos.mpr hR2)
      (by linarith) hα.ne', ← mul_assoc, mul_comm (Real.sqrt V.det * C) _, mul_assoc,
      ← hwhiten_f, hf_mass, mul_one]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_ne : 2 * (R ^ 2)⁻¹ * (α + 1 + (d : ℝ) / 2) ≠ 0 := by positivity
  have h1 : (d : ℝ) = (d : ℝ) / (2 * (R ^ 2)⁻¹ * (α + 1 + (d : ℝ) / 2)) :=
    hmah_lhs.symm.trans hmah_rhs
  have hmul := congrArg (fun t : ℝ ↦ t * (2 * (R ^ 2)⁻¹ * (α + 1 + (d : ℝ) / 2)) / (d : ℝ)) h1
  field_simp [hd_pos.ne', hden_ne, hR2.ne'] at hmul
  have hR2_eq : R ^ 2 = (d : ℝ) + 2 + 2 * α := by linarith
  exact ⟨hR2_eq, by linarith⟩

/-- Relative negative log-density boundary profile
`\ell_R(Q) = -calibratedAlpha d R * Real.log (1 - Q / R ^ 2)`. -/
@[expose] def boundaryProfile (d : ℕ) (R Q : ℝ) : ℝ :=
  -calibratedAlpha d R * Real.log (1 - Q / R ^ 2)

/-- Unfolding lemma for `boundaryProfile`. -/
theorem boundaryProfile_def (d : ℕ) (R Q : ℝ) :
    boundaryProfile d R Q = -calibratedAlpha d R * Real.log (1 - Q / R ^ 2) := rfl

/-- For `(d : ℝ) + 2 < R ^ 2`, positive definite `V`, and `mahalanobisSq μ V x < R ^ 2`, the
relative negative log-density `-Real.log (calibratedRefPDF R μ V x / calibratedRefPDF R μ V μ)`
equals `boundaryProfile d R (mahalanobisSq μ V x)`. -/
theorem neg_log_calibratedRefPDF_div_center {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2)
    (μ : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ProbabilityTheory.mahalanobisSq μ V x < R ^ 2) :
    -Real.log (calibratedRefPDF R μ V x / calibratedRefPDF R μ V μ) =
      boundaryProfile d R (ProbabilityTheory.mahalanobisSq μ V x) := by
  have hR2 : 0 < R ^ 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hC : 0 < calibratedConst d R / Real.sqrt V.det :=
    div_pos (calibratedConst_pos hR) (Real.sqrt_pos.mpr hV.det_pos)
  have hpos : 0 < 1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2 :=
    sub_pos.mpr ((div_lt_one hR2).mpr hx)
  have hcenter : calibratedRefPDF R μ V μ = calibratedConst d R / Real.sqrt V.det := by
    simp [calibratedRefPDF_def]
  have hx_eq : calibratedRefPDF R μ V x =
      (calibratedConst d R / Real.sqrt V.det) *
        (1 - ProbabilityTheory.mahalanobisSq μ V x / R ^ 2) ^ calibratedAlpha d R := by
    rw [calibratedRefPDF_def, max_eq_left hpos.le]
  rw [hx_eq, hcenter, mul_div_cancel_left₀ _ hC.ne', Real.log_rpow hpos, boundaryProfile_def]; ring

/-- For `(d : ℝ) + 2 < R ^ 2`, as `Q` approaches `R ^ 2` from below, `boundaryProfile d R Q`
diverges to `atTop`. -/
theorem tendsto_boundaryProfile_nhdsLT_atTop {d : ℕ} {R : ℝ} (hR : (d : ℝ) + 2 < R ^ 2) :
    Tendsto (boundaryProfile d R) (𝓝[<] (R ^ 2)) atTop := by
  have hR2 : 0 < R ^ 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have h1 : Tendsto (fun Q : ℝ ↦ 1 - Q / R ^ 2) (𝓝[<] (R ^ 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [show (0 : ℝ) = 1 - R ^ 2 / R ^ 2 by rw [div_self hR2.ne', sub_self]]
      exact (continuous_const.sub (continuous_id.div_const (R ^ 2))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · refine eventually_of_mem self_mem_nhdsWithin fun Q (hQ : Q < R ^ 2) ↦ ?_
      exact mem_Ioi.mpr (sub_pos.mpr ((div_lt_one hR2).mpr hQ))
  have hlog : Tendsto (fun Q : ℝ ↦ -Real.log (1 - Q / R ^ 2)) (𝓝[<] (R ^ 2)) atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine (hlog.const_mul_atTop (calibratedAlpha_pos hR)).congr fun Q ↦ ?_
  rw [boundaryProfile_def]; ring

/-- For every fixed `Q : ℝ`, as `R → ∞`, `boundaryProfile d R Q` converges to the quadratic
Gaussian profile `Q / 2`. -/
theorem tendsto_boundaryProfile_atTop (d : ℕ) (Q : ℝ) :
    Tendsto (fun R ↦ boundaryProfile d R Q) atTop (𝓝 (Q / 2)) := by
  have hlog1 := Real.tendsto_mul_log_one_add_div_atTop (-Q)
  have hlog2 : Tendsto (fun u : ℝ ↦ Real.log (1 + (-Q) / u)) atTop (𝓝 0) := by
    have hdiv0 : Tendsto (fun u : ℝ ↦ (-Q) / u) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_id).congr fun _ ↦ rfl
    have h0 : Tendsto (fun u : ℝ ↦ 1 + (-Q) / u) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h0
  have hcomb : Tendsto (fun u : ℝ ↦ -((u * Real.log (1 + (-Q) / u) -
      ((d : ℝ) + 2) * Real.log (1 + (-Q) / u)) / 2)) atTop
      (𝓝 (-((-Q - ((d : ℝ) + 2) * 0) / 2))) :=
    ((hlog1.sub (hlog2.const_mul _)).div_const 2).neg
  have hlim : Tendsto (fun u : ℝ ↦ -((u - (d : ℝ) - 2) / 2) * Real.log (1 - Q / u))
      atTop (𝓝 (Q / 2)) := by
    rw [show -((-Q - ((d : ℝ) + 2) * 0) / 2) = Q / 2 by ring] at hcomb
    refine hcomb.congr fun u ↦ ?_; rw [show 1 + (-Q) / u = 1 - Q / u by ring]; ring
  simpa only [Function.comp_def, boundaryProfile_def, calibratedAlpha_def] using
    hlim.comp (tendsto_pow_atTop two_ne_zero)

/-- Non-degenerate `Fin 2` witness (`V 0 1 ≠ 0`, `μ 0 ≠ 0`, `μ 1 ≠ 0`, `(2 : ℝ) + 2 < R ^ 2`)
inhabiting `calibratedRefPDF_isUniqueMaximizer_and_support`. -/
theorem exists_fin2_calibratedRefPDF_witness :
    ∃ (μ : EuclideanSpace ℝ (Fin 2)) (V : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ),
      V.PosDef ∧ V 0 1 ≠ 0 ∧ (2 : ℝ) + 2 < R ^ 2 ∧ μ 0 ≠ 0 ∧ μ 1 ≠ 0 ∧
      calibratedRefPDF R μ V ∈ meanCovFeasible (calibratedGamma 2 R) μ V ∧
      (∀ F : ℝ → ℝ, IsAdmissibleTransform (calibratedGamma 2 R) F →
        calibratedRefPDF R μ V ∈
          argmaxSet (meanCovFeasible (calibratedGamma 2 R) μ V)
            (sectionEntropy volume (calibratedGamma 2 R) F) ∧
        ∀ q, q ∈ argmaxSet (meanCovFeasible (calibratedGamma 2 R) μ V)
            (sectionEntropy volume (calibratedGamma 2 R) F) →
          q =ᵐ[volume] calibratedRefPDF R μ V) ∧
      closure (Function.support (calibratedRefPDF R μ V)) = acceptanceEllipsoid μ V R := by
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else -2
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let R : ℝ := 3
  have hV_symm : V.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hV : V.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hV_symm fun x hx ↦ ?_
    have hval : star x ⬝ᵥ V.mulVec x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, V, Fin.sum_univ_two, Matrix.of_apply, star_trivial]
      norm_num; ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0)
        (sq_nonneg _)) (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero h1)) (sq_nonneg _)
  have hR : (2 : ℝ) + 2 < R ^ 2 := by norm_num [R]
  obtain ⟨hmem, hopt, hsupp⟩ := calibratedRefPDF_isUniqueMaximizer_and_support hR μ hV
  exact ⟨μ, V, R, hV, by norm_num [V], hR, by norm_num [μ], by norm_num [μ], hmem,
    fun F hF ↦ ⟨(hopt F hF).1, fun q hq ↦ ((hopt F hF).2 q).mp hq |>.2⟩, hsupp⟩

end CalibrationAndEquivariance

end Papers.arxiv_2607_16547

end

