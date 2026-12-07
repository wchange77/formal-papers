module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08751.UnifiedStepBounds

/-!
# Unified Non-Cyclic Strong Induction (`φ ∈ {0, 1}`) for $\mathsf{REnKF}$

Proves the unified strong induction across all four $L^q$ error quantities (covariance trace,
forecast covariance, analysis mean, and analysis covariance) for both deterministic square-root
(`φ = 0`) and stochastic perturbed-observation (`φ = 1`) $\mathsf{REnKF}$ in
*Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`), using standard Lean axioms
only.

## Main declarations

- `Papers.«arxiv-2308.08751».renkf_unified_multistep_bounds`: unified $L^q$ multi-step bounds
  for $\phi \in \{0, 1\}$ covering covariance trace, forecast covariance, analysis mean, and
  analysis covariance errors.

## Source correspondence

- `main.tex`: Section 5 (`main.tex:564-1327`), Subsections 5.2
  (`\label{ssec:base}`) and 5.3 (`\label{ssec:induction}`).

## Formalization notes

- In `main.tex` (`\eqref{eq:covtracebound}`, lines 567 and 945),
  the intermediate covariance-trace bound is stated with `r₂(Σ^{(0)})` on the right-hand side;
  the inductive proof here establishes the sharp repaired bound with
  `max (r₂(Σ^{(0)})) (r₂(Ξ))` (see `Papers/arxiv-2308.08751/MultiStepBounds.lean` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Unified Non-Cyclic Strong Induction (`φ ∈ {0, 1}`) -/

section UnifiedInduction

private lemma real_covConst_alg_eq (nH nGinv nG c2q Cbd a1 a2 a4 b2 R : ℝ) :
    (((1 + nH ^ 2 * nGinv * Cbd) * a1 +
        (nH ^ 2 * nGinv + nH ^ 4 * nGinv ^ 2 * Cbd) * (Cbd + a2) * a2) * R +
        nH ^ 2 * nGinv ^ 2 * (Cbd + a4) ^ 2 * c2q * nG * R +
        2 * nH * nGinv * (Cbd + a2) * b2 * R) +
      2 * nH ^ 3 * nGinv ^ 2 * (Cbd + a4) ^ 2 * b2 * R =
    ((1 + nH ^ 2 * nGinv * Cbd) * a1 +
        (nH ^ 2 * nGinv + nH ^ 4 * nGinv ^ 2 * Cbd) * (Cbd + a2) * a2 +
        (nH ^ 2 * nGinv ^ 2 * (Cbd + a4) ^ 2 * c2q * nG +
          2 * nH * nGinv * (Cbd + a2) * b2 +
          2 * nH ^ 3 * nGinv ^ 2 * (Cbd + a4) ^ 2 * b2)) * R := by
  ring

private lemma renkf_unified_multistep_all {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ} (hφ : φ = 0 ∨ φ = 1) {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef)
    (hN : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if φ = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ))
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) :
    ∀ j : ℕ, ∀ {q : ℝ}, 1 ≤ q →
      eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
          max (effectiveDim S₀) (effectiveDim Ξ)) ∧
      (1 ≤ j →
        eLpNorm (fun ω ↦ ‖proc.CHat j ω - kalmanFilterForecastCov A H Ξ Γ S₀ j‖)
            (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
            renkfEffectiveRate φ S₀ Ξ Γ N)) ∧
      eLpNorm (fun ω ↦ vecL2Norm (proc.μHat j ω -
          kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖
          (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l)))
          j q * renkfEffectiveRate φ S₀ Ξ Γ N) ∧
      eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
          (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
          renkfEffectiveRate φ S₀ Ξ Γ N) := by
  by_cases hd : Nonempty d
  swap
  · have _ : IsEmpty d := not_nonempty_iff.mp hd
    intro j q _
    have htr0 : (fun ω ↦ |(proc.SHat j ω).trace|) = 0 := by
      funext ω; simp [Matrix.trace]
    have hfc0 : (fun ω ↦ ‖proc.CHat j ω - kalmanFilterForecastCov A H Ξ Γ S₀ j‖) = 0 := by
      funext ω
      rw [Subsingleton.elim (proc.CHat j ω) (kalmanFilterForecastCov A H Ξ Γ S₀ j),
        sub_self, norm_zero]
      rfl
    have hmn0 : (fun ω ↦ vecL2Norm (proc.μHat j ω -
        kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j)) = 0 := by
      funext ω
      rw [Subsingleton.elim (proc.μHat j ω) (kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j),
        sub_self, vecL2Norm_def]
      simp
    have hcv0 : (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖) = 0 := by
      funext ω
      rw [Subsingleton.elim (proc.SHat j ω) (kalmanFilterAnalysisCov A H Ξ Γ S₀ j),
        sub_self, norm_zero]
      rfl
    refine ⟨by rw [htr0, eLpNorm_zero]; exact bot_le,
      fun _ ↦ by rw [hfc0, eLpNorm_zero]; exact bot_le,
      by rw [hmn0, eLpNorm_zero]; exact bot_le,
      by rw [hcv0, eLpNorm_zero]; exact bot_le⟩
  have hS₀_ne : S₀ ≠ 0 := matrix_ne_zero_of_posDef hS₀
  have hNpos : 0 < N := by
    have h1 : (1 : ℝ) ≤ effectiveDim S₀ := one_le_effectiveDim hS₀.posSemidef hS₀_ne
    have hN1 : (0 : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le zero_lt_one (h1.trans ((le_max_left _ _).trans hN))
    exact Nat.cast_pos.mp hN1
  have hNeff₀ : effectiveDim S₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hNΞ : effectiveDim Ξ ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  let res : ℕ → ℝ :=
    fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l))
  set T_eff := max (effectiveDim S₀) (effectiveDim Ξ)
  set R_eff := renkfEffectiveRate φ S₀ Ξ Γ N
  have hTeff_nn : 0 ≤ T_eff := (effectiveDim_nonneg hS₀.posSemidef).trans (le_max_left _ _)
  have hReff_nn : 0 ≤ R_eff := renkfEffectiveRate_nonneg φ S₀ Ξ Γ N
  have hReff_le : R_eff ≤ 1 := renkfEffectiveRate_le_one φ hN
  intro j
  induction j with
  | zero =>
    intro q hq
    have hq0 : 0 < q := by linarith
    refine ⟨?_, fun hj ↦ by omega, ?_, ?_⟩
    · have hae : (fun ω ↦ |(proc.SHat 0 ω).trace|) =ᵐ[P] fun _ ↦ |S₀.trace| := by
        filter_upwards [proc.init_cov_ae] with ω hω
        rw [hω]
      rw [eLpNorm_congr_ae hae, eLpNorm_const_of_isProbabilityMeasure |S₀.trace| hq0, abs_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg hS₀.posSemidef.trace_nonneg,
        trace_eq_l2_opNorm_mul_effectiveDim hS₀.posSemidef]
      rw [renkfTraceConst_zero]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg S₀)
    · have hae : (fun ω ↦ vecL2Norm (proc.μHat 0 ω -
          kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y 0)) =ᵐ[P] 0 := by
        filter_upwards [proc.init_mean_ae] with ω hω
        rw [hω, kalmanFilterAnalysisMean_zero, sub_self, vecL2Norm_def]
        simp
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]; exact bot_le
    · have hae : (fun ω ↦ ‖proc.SHat 0 ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ 0‖) =ᵐ[P] 0 := by
        filter_upwards [proc.init_cov_ae] with ω hω
        rw [hω, kalmanFilterAnalysisCov_zero, sub_self, norm_zero]
        rfl
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]; exact bot_le
  | succ j ih =>
    intro q hq
    have hq0 : 0 < q := by linarith
    have h2q : 1 ≤ 2 * q := by linarith
    have h4q : 1 ≤ 4 * q := by linarith
    have hp : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
    obtain ⟨ih_tr_q, _, ih_mn_q, ih_cv_q⟩ := ih hq
    obtain ⟨ih_tr_2, _, ih_mn_2, ih_cv_2⟩ := ih h2q
    obtain ⟨ih_tr_4, _, _, ih_cv_4⟩ := ih h4q
    have hfc_q := eLpNorm_forecastCov_succ_step_le proc hφ hS₀ hΞ hΓ hNpos hN j hq ih_tr_q ih_cv_q
    have hfc_2 :=
      eLpNorm_forecastCov_succ_step_le proc hφ hS₀ hΞ hΓ hNpos hN j h2q ih_tr_2 ih_cv_2
    have hfc_4 :=
      eLpNorm_forecastCov_succ_step_le proc hφ hS₀ hΞ hΓ hNpos hN j h4q ih_tr_4 ih_cv_4
    set C_next_bd := kalmanForecastCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j
    have hCbd_nn : 0 ≤ C_next_bd :=
      kalmanForecastCovNormBound_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) j
    have hfc2_nn : 0 ≤ renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1) :=
      renkfForecastCovConst_nonneg φ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by linarith) (j + 1)
    have hfc4_nn : 0 ≤ renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1) :=
      renkfForecastCovConst_nonneg φ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by linarith) (j + 1)
    have hCHat_2 := eLpNorm_matrix_norm_le_add (proc.measurable_CHat_succ j).aestronglyMeasurable
      (kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)) h2q hCbd_nn hfc2_nn
      (l2_opNorm_kalmanFilterForecastCov_succ_le_bound A H hS₀.posSemidef hΞ hΓ j) hReff_le
      hfc_2
    have hCHat_4 := eLpNorm_matrix_norm_le_add (proc.measurable_CHat_succ j).aestronglyMeasurable
      (kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)) h4q hCbd_nn hfc4_nn
      (l2_opNorm_kalmanFilterForecastCov_succ_le_bound A H hS₀.posSemidef hΞ hΓ j) hReff_le
      hfc_4
    have hm_q := eLpNorm_mHat_sub_step_le proc hφ hS₀ hΞ hΓ hNpos hN j hq ih_tr_q ih_mn_q
    have hm_2 := eLpNorm_mHat_sub_step_le proc hφ hS₀ hΞ hΓ hNpos hN j h2q ih_tr_2 ih_mn_2
    have hCHat_psd : ∀ᵐ ω ∂P, (proc.CHat (j + 1) ω).PosSemidef := ae_of_all P fun ω ↦ by
      rw [proc.CHat_succ_eq j ω]; exact posSemidef_renkfCycleForecastCov A _
    have hC_psd : (kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)).PosSemidef :=
      (kalmanFilterCov_posSemidef A H hS₀.posSemidef hΞ hΓ (j + 1)).1
    have hC_norm : ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖ ≤ C_next_bd :=
      l2_opNorm_kalmanFilterForecastCov_succ_le_bound A H hS₀.posSemidef hΞ hΓ j
    have hCHat_meas : AEStronglyMeasurable (proc.CHat (j + 1)) P :=
      (proc.measurable_CHat_succ j).aestronglyMeasurable
    have hmHat_meas : AEStronglyMeasurable (proc.mHat (j + 1)) P :=
      (proc.measurable_mHat_succ j).aestronglyMeasurable
    have hCHat_norm_aes : AEStronglyMeasurable (fun ω ↦ ‖proc.CHat (j + 1) ω‖) P :=
      hCHat_meas.norm
    have hKmean : eLpNorm (fun ω ↦ vecL2Norm (kalmanMeanUpdate H Γ (proc.mHat (j + 1) ω)
          (proc.CHat (j + 1) ω) (y (j + 1)) -
          kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y (j + 1))) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal ((‖A‖ * (gaussianMeanLqConst q *
            Real.sqrt (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j) +
            renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ res j q) +
            gaussianMeanLqConst q * Real.sqrt ‖Ξ‖ +
          ‖H‖ ^ 2 * ‖Γ⁻¹‖ * (C_next_bd + renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖
            (2 * q) (j + 1)) * (‖A‖ * (gaussianMeanLqConst (2 * q) *
            Real.sqrt (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j) +
            renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ res j (2 * q)) +
            gaussianMeanLqConst (2 * q) * Real.sqrt ‖Ξ‖) +
          ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * C_next_bd) * max (res (j + 1)) 0 *
            renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q (j + 1)) * R_eff) := by
      rw [kalmanFilterAnalysisMean_succ]
      refine (eLpNorm_kalmanMeanUpdate_sub_le H hC_psd hΓ _ (y (j + 1)) hmHat_meas hCHat_meas
        hCHat_psd hq).trans ?_
      have hsub1 := hm_q
      have hsub2 : ENNReal.ofReal (‖H‖ ^ 2 * ‖Γ⁻¹‖) *
          eLpNorm (fun ω ↦ ‖proc.CHat (j + 1) ω‖) (ENNReal.ofReal (2 * q)) P *
          eLpNorm (fun ω ↦ vecL2Norm (proc.mHat (j + 1) ω -
            kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y (j + 1))) (ENNReal.ofReal (2 * q)) P ≤
          ENNReal.ofReal (‖H‖ ^ 2 * ‖Γ⁻¹‖ * (C_next_bd +
            renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) *
            (‖A‖ * (gaussianMeanLqConst (2 * q) *
              Real.sqrt (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j) +
              renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ res j (2 * q)) +
              gaussianMeanLqConst (2 * q) * Real.sqrt ‖Ξ‖) * R_eff) := by
        refine (mul_le_mul' (mul_le_mul' le_rfl hCHat_2) hm_2).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hsub3 : ENNReal.ofReal (‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ *
            ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) * res (j + 1)) *
          eLpNorm (fun ω ↦ ‖proc.CHat (j + 1) ω -
            kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * C_next_bd) *
            max (res (j + 1)) 0 *
            renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q (j + 1) * R_eff) := by
        have hres_le : res (j + 1) ≤ max (res (j + 1)) 0 := le_max_left _ _
        have hres_nn : 0 ≤ res (j + 1) := vecL2Norm_nonneg _
        have hle : ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ *
              ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) * res (j + 1) ≤
            ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * C_next_bd) *
              max (res (j + 1)) 0 := by gcongr
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) hfc_q).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [R_eff]; ring
      refine (add_le_add (add_le_add hsub1 hsub2) hsub3).trans ?_
      have _ := (gaussianMeanLqConst_pos q).le
      have _ := (gaussianMeanLqConst_pos (2 * q)).le
      have _ := renkfTraceConst_nonneg φ (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
        (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) hq0.le j
      have _ := renkfTraceConst_nonneg φ (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
        (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) (by linarith : 0 ≤ 2 * q) j
      have _ := renkfMeanConst_nonneg φ (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
        (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) res j hq0.le
      have _ := renkfMeanConst_nonneg φ (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
        (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) res j (by linarith : 0 ≤ 2 * q)
      have _ := renkfForecastCovConst_nonneg φ (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
        (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) hq0.le (j + 1)
      have _ := le_max_right (res (j + 1)) 0
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hKcov : eLpNorm (fun ω ↦ ‖kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) -
          kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (((1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * C_next_bd) *
            renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q (j + 1) +
          (‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * C_next_bd) *
            (C_next_bd + renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) *
            renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) * R_eff) := by
      rw [kalmanFilterAnalysisCov_succ]
      refine (eLpNorm_kalmanCovUpdate_sub_le H hC_psd hΓ hCHat_meas hCHat_psd hq).trans ?_
      have hsub1 : ENNReal.ofReal (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ *
            ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) *
          eLpNorm (fun ω ↦ ‖proc.CHat (j + 1) ω -
            kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) (ENNReal.ofReal q) P ≤
          ENNReal.ofReal ((1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * C_next_bd) *
            renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q (j + 1) * R_eff) := by
        have hle : 1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖ ≤
            1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * C_next_bd := by gcongr
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) hfc_q).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [R_eff]; ring
      have hsub2 : ENNReal.ofReal (‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 *
            ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) *
          eLpNorm (fun ω ↦ ‖proc.CHat (j + 1) ω‖) (ENNReal.ofReal (2 * q)) P *
          eLpNorm (fun ω ↦ ‖proc.CHat (j + 1) ω -
            kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) (ENNReal.ofReal (2 * q)) P ≤
          ENNReal.ofReal ((‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * C_next_bd) *
            (C_next_bd + renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) *
            renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1) * R_eff) := by
        have hle : ‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 *
              ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖ ≤
            ‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * C_next_bd := by gcongr
        refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) hCHat_2)
          hfc_2).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [R_eff]; ring
      have _ := renkfForecastCovConst_nonneg φ (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
        (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) hq0.le (j + 1)
      refine (add_le_add hsub1 hsub2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hCtr_q := eLpNorm_CHat_trace_step_le proc hφ hS₀ hΞ hΓ hNpos hN j hq ih_tr_q
    have hCtr_2 := eLpNorm_CHat_trace_step_le proc hφ hS₀ hΞ hΓ hNpos hN j h2q ih_tr_2
    rcases hφ with rfl | rfl
    · refine ⟨?_, fun _ ↦ hfc_q, ?_, ?_⟩
      · have hpt : ∀ ω, ‖|(proc.SHat (j + 1) ω).trace|‖ ≤ |(proc.CHat (j + 1) ω).trace| :=
          fun ω ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _), proc.SHat_succ_eq j ω,
              renkfCycleAnalysisCov_def, combinedAnalysisCov_zero, ← proc.CHat_succ_eq j ω]
            have hpsd : (proc.CHat (j + 1) ω).PosSemidef := by
              rw [proc.CHat_succ_eq j ω]; exact posSemidef_renkfCycleForecastCov A _
            rw [abs_of_nonneg (kalmanCovUpdate_posSemidef H hpsd hΓ).trace_nonneg,
              abs_of_nonneg hpsd.trace_nonneg]
            exact kalmanCovUpdate_trace_le H hpsd hΓ
        have haes : AEStronglyMeasurable (fun ω ↦ |(proc.SHat (j + 1) ω).trace|) P :=
          (continuous_abs.measurable.comp
            (measurable_matrix_trace_proc.comp (proc.measurable_SHat (j + 1)))).aestronglyMeasurable
        refine (eLpNorm_mono_real_ae haes (ae_of_all P hpt)).trans (hCtr_q.trans_eq ?_)
        congr 1
        rw [renkfTraceConst_succ]
        dsimp only [T_eff]
        rw [ite_eq_left rfl, add_zero]
      · have heq : (fun ω ↦ vecL2Norm (proc.μHat (j + 1) ω -
            kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y (j + 1))) =
          fun ω ↦ vecL2Norm (kalmanMeanUpdate H Γ (proc.mHat (j + 1) ω) (proc.CHat (j + 1) ω)
            (y (j + 1)) - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y (j + 1)) := by
          funext ω
          rw [proc.μHat_succ_eq j ω, renkfCycleAnalysisMean_def, combinedAnalysisMean_zero,
            ← proc.mHat_succ_eq j ω, ← proc.CHat_succ_eq j ω]
        rw [heq]
        refine hKmean.trans_eq ?_
        congr 1
        rw [renkfMeanConst_succ]
        dsimp only [C_next_bd, res]
        rw [ite_eq_left rfl, add_zero]
      · have heq : (fun ω ↦ ‖proc.SHat (j + 1) ω -
            kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖) =
          fun ω ↦ ‖kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) -
            kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖ := by
          funext ω
          rw [proc.SHat_succ_eq j ω, renkfCycleAnalysisCov_def, combinedAnalysisCov_zero,
            ← proc.CHat_succ_eq j ω]
        rw [heq]
        refine hKcov.trans_eq ?_
        congr 1
        rw [renkfCovConst_succ]
        dsimp only [C_next_bd]
        rw [ite_eq_left rfl, add_zero]
    · have hN1 : max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (N : ℝ) := by
        rw [ite_eq_right one_ne_zero] at hN
        exact hN
      have hNΓ : effectiveDim Γ ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN1
      have hη_meas := proc.measurable_etaNoise j
      have hη_mean_aes : AEStronglyMeasurable
          (fun ω ↦ vecL2Norm (sampleMean (proc.etaNoise j ω))) P :=
        (measurable_vecL2Norm_proc.comp (measurable_sampleMean.comp hη_meas)).aestronglyMeasurable
      have hΓHat_aes : AEStronglyMeasurable
          (fun ω ↦ ‖sampleCov (proc.etaNoise j ω) - Γ‖) P :=
        ((measurable_sampleCov.comp hη_meas).sub measurable_const).norm.aestronglyMeasurable
      have hCuη_aes : AEStronglyMeasurable
          (fun ω ↦ ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) P :=
        (measurable_sampleCrossCov.comp
          ((proc.measurable_uHat_succ j).prodMk hη_meas)).norm.aestronglyMeasurable
      have hCtr_aes : AEStronglyMeasurable (fun ω ↦ |(proc.CHat (j + 1) ω).trace|) P :=
        (continuous_abs.measurable.comp
          (measurable_matrix_trace_proc.comp (proc.measurable_CHat_succ j))).aestronglyMeasurable
      have hCuη_2 :=
        eLpNorm_crossCov_uHat_eta_step_le proc hS₀ hΞ hΓ hNpos hN1 j h2q ih_tr_2 ih_cv_2
      have hCuη_4 :=
        eLpNorm_crossCov_uHat_eta_step_le proc hS₀ hΞ hΓ hNpos hN1 j h4q ih_tr_4 ih_cv_4
      have hη_2 : eLpNorm (fun ω ↦ vecL2Norm (sampleMean (proc.etaNoise j ω)))
          (ENNReal.ofReal (2 * q)) P ≤
          ENNReal.ofReal (gaussianMeanLqConst (2 * q) * Real.sqrt ‖Γ‖ * R_eff) := by
        refine (process_eLpNorm_sampleMean_eta_le proc hS₀.posSemidef hNeff₀ (Or.inr rfl) hΓ hNpos
          h2q j).trans (ENNReal.ofReal_le_ofReal ?_)
        have _ := (gaussianMeanLqConst_pos (2 * q)).le
        have hsq := sqrt_trace_gamma_div_le_rate (φ := 1) one_ne_zero S₀ Ξ hΓ.posSemidef N
        calc gaussianMeanLqConst (2 * q) * Real.sqrt (Γ.trace / N)
            ≤ gaussianMeanLqConst (2 * q) * (Real.sqrt ‖Γ‖ * R_eff) := by gcongr
          _ = gaussianMeanLqConst (2 * q) * Real.sqrt ‖Γ‖ * R_eff := by ring
      have hΓHat_2 : eLpNorm (fun ω ↦ ‖sampleCov (proc.etaNoise j ω) - Γ‖)
          (ENNReal.ofReal (2 * q)) P ≤
          ENNReal.ofReal (centeredSampleCovLqConst (2 * q) * ‖Γ‖ * R_eff) := by
        refine (process_eLpNorm_sampleCov_eta_sub_le proc hS₀.posSemidef hNeff₀ (Or.inr rfl) hΓ
          hNpos hNΓ h2q j).trans (ENNReal.ofReal_le_ofReal ?_)
        have _ := (centeredSampleCovLqConst_pos (by linarith : 0 ≤ 2 * q)).le
        have hle : Real.sqrt (effectiveDim Γ / N) ≤ R_eff := by
          dsimp only [R_eff]
          rw [renkfEffectiveRate_one]
          exact (le_max_right _ _).trans (le_max_right _ _)
        gcongr
      have hΓHat_4 : eLpNorm (fun ω ↦ ‖sampleCov (proc.etaNoise j ω) - Γ‖)
          (ENNReal.ofReal (4 * q)) P ≤
          ENNReal.ofReal (centeredSampleCovLqConst (4 * q) * ‖Γ‖) := by
        refine (process_eLpNorm_sampleCov_eta_sub_le proc hS₀.posSemidef hNeff₀ (Or.inr rfl) hΓ
          hNpos hNΓ h4q j).trans (ENNReal.ofReal_le_ofReal ?_)
        have _ := (centeredSampleCovLqConst_pos (by linarith : 0 ≤ 4 * q)).le
        have hle : Real.sqrt (effectiveDim Γ / N) ≤ 1 := sqrt_div_le_one_of_le hNΓ
        calc centeredSampleCovLqConst (4 * q) * ‖Γ‖ * Real.sqrt (effectiveDim Γ / N)
            ≤ centeredSampleCovLqConst (4 * q) * ‖Γ‖ * 1 := by gcongr
          _ = centeredSampleCovLqConst (4 * q) * ‖Γ‖ := mul_one _
      refine ⟨?_, fun _ ↦ hfc_q, ?_, ?_⟩
      · -- (covtrace j + 1) for φ = 1
        have hpt : ∀ ω, ‖|(proc.SHat (j + 1) ω).trace|‖ ≤
            |(proc.CHat (j + 1) ω).trace| +
              ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (‖sampleCov (proc.etaNoise j ω) - Γ‖ *
                ‖proc.CHat (j + 1) ω‖) * |(proc.CHat (j + 1) ω).trace| +
              2 * ‖Γ⁻¹‖ * ‖H‖ * (‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖ *
                |(proc.CHat (j + 1) ω).trace|) +
              2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ *
                ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) *
                |(proc.CHat (j + 1) ω).trace| := fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), proc.SHat_succ_eq j ω,
            renkfCycleAnalysisCov_def, combinedAnalysisCov_one, Matrix.trace_add,
            ← proc.CHat_succ_eq j ω, ← proc.uHat_succ_eq j ω]
          dsimp only
          have hCpsd : (proc.CHat (j + 1) ω).PosSemidef := by
            rw [proc.CHat_succ_eq j ω]; exact posSemidef_renkfCycleForecastCov A _
          have hSpsd : (kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) +
              renkfOffset H Γ (proc.CHat (j + 1) ω) (sampleCov (proc.etaNoise j ω))
                (sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω))).PosSemidef := by
            have hS : kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) +
                renkfOffset H Γ (proc.CHat (j + 1) ω) (sampleCov (proc.etaNoise j ω))
                  (sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)) =
                renkfCycleAnalysisCov 1 A H Γ (proc.stepNoise j ω) := by
              rw [renkfCycleAnalysisCov_def, combinedAnalysisCov_one, proc.stepNoise_def j ω,
                ← proc.CHat_succ_eq j ω, ← proc.uHat_succ_eq j ω]
            rw [hS]
            exact posSemidef_renkfCycleAnalysisCov (Or.inr rfl) A H hΓ _
          have habs : |(kalmanCovUpdate H Γ (proc.CHat (j + 1) ω)).trace +
              (renkfOffset H Γ (proc.CHat (j + 1) ω) (sampleCov (proc.etaNoise j ω))
                (sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω))).trace| =
              (kalmanCovUpdate H Γ (proc.CHat (j + 1) ω)).trace +
              (renkfOffset H Γ (proc.CHat (j + 1) ω) (sampleCov (proc.etaNoise j ω))
                (sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω))).trace := by
            rw [← Matrix.trace_add]
            exact abs_of_nonneg hSpsd.trace_nonneg
          have htr1 := kalmanCovUpdate_trace_le H hCpsd hΓ
          have htr2 := trace_renkfOffset_le H hCpsd hΓ (sampleCov (proc.etaNoise j ω))
            (sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω))
          rw [← abs_of_nonneg hCpsd.trace_nonneg] at htr1 htr2
          linarith
        have hSHat_tr_aes : AEStronglyMeasurable (fun ω ↦ |(proc.SHat (j + 1) ω).trace|) P :=
          (continuous_abs.measurable.comp
            (measurable_matrix_trace_proc.comp (proc.measurable_SHat (j + 1)))).aestronglyMeasurable
        have hO1 : eLpNorm (fun ω ↦ ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 *
              (‖sampleCov (proc.etaNoise j ω) - Γ‖ * ‖proc.CHat (j + 1) ω‖) *
              |(proc.CHat (j + 1) ω).trace|) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal (‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * centeredSampleCovLqConst (4 * q) * ‖Γ‖ *
              (C_next_bd + renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1)) *
              ((2 * gaussianTraceLqConst (2 * q) + 2) *
                (‖A‖ ^ 2 * renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j + ‖Ξ‖)) *
              T_eff) := by
          have heq : (fun ω ↦ ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 *
                (‖sampleCov (proc.etaNoise j ω) - Γ‖ * ‖proc.CHat (j + 1) ω‖) *
                |(proc.CHat (j + 1) ω).trace|) =
              fun ω ↦ (‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2) *
                ((‖sampleCov (proc.etaNoise j ω) - Γ‖ * ‖proc.CHat (j + 1) ω‖) *
                  |(proc.CHat (j + 1) ω).trace|) := by
            funext ω; ring
          rw [heq, eLpNorm_const_mul_nonneg (by positivity)]
          have hcs1 := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq
            (hΓHat_aes.mul hCHat_norm_aes) hCtr_aes
          have hcs2 := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two h2q hΓHat_aes hCHat_norm_aes
          rw [show 2 * (2 * q) = 4 * q by ring] at hcs2
          have _ := (centeredSampleCovLqConst_pos (by linarith : 0 ≤ 4 * q)).le
          have hprod : eLpNorm (fun ω ↦
                (‖sampleCov (proc.etaNoise j ω) - Γ‖ * ‖proc.CHat (j + 1) ω‖) *
                |(proc.CHat (j + 1) ω).trace|) (ENNReal.ofReal q) P ≤
              ENNReal.ofReal (centeredSampleCovLqConst (4 * q) * ‖Γ‖ *
                (C_next_bd +
                  renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1)) *
                ((2 * gaussianTraceLqConst (2 * q) + 2) *
                  (‖A‖ ^ 2 * renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j + ‖Ξ‖)) *
                T_eff) := by
            refine (hcs1.trans (mul_le_mul' (hcs2.trans (mul_le_mul' hΓHat_4 hCHat_4))
              hCtr_2)).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [T_eff]; ring
          refine (mul_le_mul' le_rfl hprod).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have hO2 : eLpNorm (fun ω ↦ 2 * ‖Γ⁻¹‖ * ‖H‖ *
              (‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖ *
                |(proc.CHat (j + 1) ω).trace|)) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal (2 * ‖Γ⁻¹‖ * ‖H‖ * (gaussianCrossCovLqConst (2 * q) *
              (‖A‖ * Real.sqrt ‖Γ‖ *
                (Real.sqrt (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j) +
                  Real.sqrt (kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j +
                    renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j)) +
                Real.sqrt (‖Γ‖ * ‖Ξ‖))) *
              ((2 * gaussianTraceLqConst (2 * q) + 2) *
                (‖A‖ ^ 2 * renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j + ‖Ξ‖)) *
              T_eff) := by
          rw [eLpNorm_const_mul_nonneg (by positivity)]
          have hcs := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hCuη_aes hCtr_aes
          have _ := (gaussianCrossCovLqConst_pos (by linarith : 0 ≤ 2 * q)).le
          have hCuη_2' : eLpNorm (fun ω ↦
                ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖)
              (ENNReal.ofReal (2 * q)) P ≤
              ENNReal.ofReal (gaussianCrossCovLqConst (2 * q) * (‖A‖ * Real.sqrt ‖Γ‖ *
                (Real.sqrt (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j) +
                  Real.sqrt (kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j +
                    renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j)) +
                Real.sqrt (‖Γ‖ * ‖Ξ‖))) := by
            refine hCuη_2.trans (ENNReal.ofReal_le_ofReal ?_)
            exact mul_le_of_le_one_right (by positivity) hReff_le
          refine (mul_le_mul' le_rfl (hcs.trans (mul_le_mul' hCuη_2' hCtr_2))).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [T_eff]; ring
        have hO3 : eLpNorm (fun ω ↦ 2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 *
              (‖proc.CHat (j + 1) ω‖ *
                ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) *
              |(proc.CHat (j + 1) ω).trace|) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal (2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 *
              (C_next_bd + renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1)) *
              (gaussianCrossCovLqConst (4 * q) * (‖A‖ * Real.sqrt ‖Γ‖ *
                (Real.sqrt (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) j) +
                  Real.sqrt (kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j +
                    renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) j)) +
                Real.sqrt (‖Γ‖ * ‖Ξ‖))) *
              ((2 * gaussianTraceLqConst (2 * q) + 2) *
                (‖A‖ ^ 2 * renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j + ‖Ξ‖)) *
              T_eff) := by
          have heq : (fun ω ↦ 2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 *
                (‖proc.CHat (j + 1) ω‖ *
                  ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) *
                |(proc.CHat (j + 1) ω).trace|) =
              fun ω ↦ (2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2) *
                ((‖proc.CHat (j + 1) ω‖ *
                    ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) *
                  |(proc.CHat (j + 1) ω).trace|) := by
            funext ω; ring
          rw [heq, eLpNorm_const_mul_nonneg (by positivity)]
          have hcs1 := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq
            (hCHat_norm_aes.mul hCuη_aes) hCtr_aes
          have hcs2 := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two h2q hCHat_norm_aes hCuη_aes
          rw [show 2 * (2 * q) = 4 * q by ring] at hcs2
          have _ := (gaussianCrossCovLqConst_pos (by linarith : 0 ≤ 4 * q)).le
          have hCuη_4' : eLpNorm (fun ω ↦
                ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖)
              (ENNReal.ofReal (4 * q)) P ≤
              ENNReal.ofReal (gaussianCrossCovLqConst (4 * q) * (‖A‖ * Real.sqrt ‖Γ‖ *
                (Real.sqrt (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) j) +
                  Real.sqrt (kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j +
                    renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) j)) +
                Real.sqrt (‖Γ‖ * ‖Ξ‖))) := by
            refine hCuη_4.trans (ENNReal.ofReal_le_ofReal ?_)
            exact mul_le_of_le_one_right (by positivity) hReff_le
          have hprod : eLpNorm (fun ω ↦
                (‖proc.CHat (j + 1) ω‖ *
                  ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) *
                |(proc.CHat (j + 1) ω).trace|) (ENNReal.ofReal q) P ≤
              ENNReal.ofReal ((C_next_bd +
                  renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1)) *
                (gaussianCrossCovLqConst (4 * q) * (‖A‖ * Real.sqrt ‖Γ‖ *
                  (Real.sqrt (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) j) +
                    Real.sqrt (kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j +
                      renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) j)) +
                  Real.sqrt (‖Γ‖ * ‖Ξ‖))) *
                ((2 * gaussianTraceLqConst (2 * q) + 2) *
                  (‖A‖ ^ 2 * renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j + ‖Ξ‖)) *
                T_eff) := by
            refine (hcs1.trans (mul_le_mul' (hcs2.trans (mul_le_mul' hCHat_4 hCuη_4'))
              hCtr_2)).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [T_eff]; ring
          refine (mul_le_mul' le_rfl hprod).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        refine (eLpNorm_mono_real_ae hSHat_tr_aes (ae_of_all P hpt)).trans ?_
        have htr01 : eLpNorm (fun ω ↦ |(proc.CHat (j + 1) ω).trace| +
              ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (‖sampleCov (proc.etaNoise j ω) - Γ‖ *
                ‖proc.CHat (j + 1) ω‖) * |(proc.CHat (j + 1) ω).trace|)
            (ENNReal.ofReal q) P ≤ _ :=
          (eLpNorm_add_le hp).trans (add_le_add hCtr_q hO1)
        have htr012 : eLpNorm (fun ω ↦ (|(proc.CHat (j + 1) ω).trace| +
              ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (‖sampleCov (proc.etaNoise j ω) - Γ‖ *
                ‖proc.CHat (j + 1) ω‖) * |(proc.CHat (j + 1) ω).trace|) +
              2 * ‖Γ⁻¹‖ * ‖H‖ * (‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖ *
                |(proc.CHat (j + 1) ω).trace|))
            (ENNReal.ofReal q) P ≤ _ :=
          (eLpNorm_add_le hp).trans (add_le_add htr01 hO2)
        have htr0123 : eLpNorm (fun ω ↦ ((|(proc.CHat (j + 1) ω).trace| +
              ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (‖sampleCov (proc.etaNoise j ω) - Γ‖ *
                ‖proc.CHat (j + 1) ω‖) * |(proc.CHat (j + 1) ω).trace|) +
              2 * ‖Γ⁻¹‖ * ‖H‖ * (‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖ *
                |(proc.CHat (j + 1) ω).trace|)) +
              2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ *
                ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) *
                |(proc.CHat (j + 1) ω).trace|)
            (ENNReal.ofReal q) P ≤ _ :=
          (eLpNorm_add_le hp).trans (add_le_add htr012 hO3)
        refine htr0123.trans ?_
        have _ := (gaussianTraceLqConst_pos hq0).le
        have _ := (gaussianTraceLqConst_pos (by linarith : 0 < 2 * q)).le
        have _ := (centeredSampleCovLqConst_pos (by linarith : 0 ≤ 4 * q)).le
        have _ := (gaussianCrossCovLqConst_pos (by linarith : 0 ≤ 2 * q)).le
        have _ := (gaussianCrossCovLqConst_pos (by linarith : 0 ≤ 4 * q)).le
        have _ := renkfTraceConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) hq0.le j
        have _ := renkfTraceConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) (by linarith : 0 ≤ 2 * q) j
        have _ := renkfCovConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) (by linarith : 0 ≤ 2 * q) j
        have _ := renkfCovConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) (by linarith : 0 ≤ 4 * q) j
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [renkfTraceConst_succ]
        dsimp only [C_next_bd, T_eff]
        rw [ite_eq_right one_ne_zero]
        ring
      · -- (mean j + 1) for φ = 1
        have hpt : ∀ ω, ‖vecL2Norm (proc.μHat (j + 1) ω -
              kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y (j + 1))‖ ≤
            vecL2Norm (kalmanMeanUpdate H Γ (proc.mHat (j + 1) ω) (proc.CHat (j + 1) ω)
              (y (j + 1)) - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y (j + 1)) +
              ‖H‖ * ‖Γ⁻¹‖ * (‖proc.CHat (j + 1) ω‖ *
                vecL2Norm (sampleMean (proc.etaNoise j ω))) := fun ω ↦ by
          rw [Real.norm_of_nonneg (vecL2Norm_nonneg _), proc.μHat_succ_eq j ω,
            renkfCycleAnalysisMean_def, combinedAnalysisMean_one, ← proc.mHat_succ_eq j ω,
            ← proc.CHat_succ_eq j ω, add_sub_right_comm]
          dsimp only
          have hCpsd : (proc.CHat (j + 1) ω).PosSemidef := by
            rw [proc.CHat_succ_eq j ω]; exact posSemidef_renkfCycleForecastCov A _
          have hKη : vecL2Norm ((kalmanGain H Γ (proc.CHat (j + 1) ω)).mulVec
              (sampleMean (proc.etaNoise j ω))) ≤
              ‖H‖ * ‖Γ⁻¹‖ * (‖proc.CHat (j + 1) ω‖ * vecL2Norm (sampleMean (proc.etaNoise j ω))) :=
            (vecL2Norm_mulVec_le _ _).trans
              ((mul_le_mul_of_nonneg_right (kalmanGain_l2_opNorm_le H hCpsd hΓ)
                (vecL2Norm_nonneg _)).trans_eq (by ring))
          exact (vecL2Norm_add_le _ _).trans (add_le_add le_rfl hKη)
        have hLHS_aes : AEStronglyMeasurable (fun ω ↦ vecL2Norm (proc.μHat (j + 1) ω -
            kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y (j + 1))) P :=
          (measurable_vecL2Norm_proc.comp ((proc.measurable_μHat (j + 1)).sub
            measurable_const)).aestronglyMeasurable
        have hKη_bd : eLpNorm (fun ω ↦ ‖H‖ * ‖Γ⁻¹‖ * (‖proc.CHat (j + 1) ω‖ *
              vecL2Norm (sampleMean (proc.etaNoise j ω)))) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal (‖H‖ * ‖Γ⁻¹‖ * (C_next_bd +
              renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) *
              gaussianMeanLqConst (2 * q) * Real.sqrt ‖Γ‖ * R_eff) := by
          rw [eLpNorm_const_mul_nonneg (by positivity)]
          have hcs := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hCHat_norm_aes hη_mean_aes
          refine (mul_le_mul' le_rfl (hcs.trans (mul_le_mul' hCHat_2 hη_2))).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        refine (eLpNorm_mono_real_ae hLHS_aes (ae_of_all P hpt)).trans ?_
        refine (eLpNorm_add_le hp).trans ((add_le_add hKmean hKη_bd).trans ?_)
        have _ := (gaussianMeanLqConst_pos q).le
        have _ := (gaussianMeanLqConst_pos (2 * q)).le
        have _ := renkfTraceConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) hq0.le j
        have _ := renkfTraceConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) (by linarith : 0 ≤ 2 * q) j
        have _ := renkfMeanConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) res j hq0.le
        have _ := renkfMeanConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) res j (by linarith : 0 ≤ 2 * q)
        have _ := renkfForecastCovConst_nonneg 1 (norm_nonneg S₀) (norm_nonneg A) (norm_nonneg H)
          (norm_nonneg Γ⁻¹) (norm_nonneg Γ) (norm_nonneg Ξ) hq0.le (j + 1)
        have _ := le_max_right (res (j + 1)) 0
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [renkfMeanConst_succ]
        dsimp only [C_next_bd, res]
        rw [ite_eq_right one_ne_zero]
        ring
      · -- (cov j + 1) for φ = 1
        have hpt : ∀ ω, ‖‖proc.SHat (j + 1) ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖‖ ≤
            ‖kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) -
              kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖ +
              ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ ^ 2 *
                ‖sampleCov (proc.etaNoise j ω) - Γ‖) +
              2 * ‖H‖ * ‖Γ⁻¹‖ * (‖proc.CHat (j + 1) ω‖ *
                ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) +
              2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ ^ 2 *
                ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) := fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), proc.SHat_succ_eq j ω,
            renkfCycleAnalysisCov_def, combinedAnalysisCov_one, ← proc.CHat_succ_eq j ω,
            ← proc.uHat_succ_eq j ω, add_sub_right_comm]
          dsimp only
          have hCpsd : (proc.CHat (j + 1) ω).PosSemidef := by
            rw [proc.CHat_succ_eq j ω]; exact posSemidef_renkfCycleForecastCov A _
          have hoff := l2_opNorm_renkfOffset_le H hCpsd hΓ (sampleCov (proc.etaNoise j ω))
            (sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω))
          have htri := norm_add_le
            (kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) -
              kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1))
            (renkfOffset H Γ (proc.CHat (j + 1) ω) (sampleCov (proc.etaNoise j ω))
              (sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)))
          linarith
        have hCHat_sq_aes : AEStronglyMeasurable (fun ω ↦ ‖proc.CHat (j + 1) ω‖ ^ 2) P :=
          hCHat_norm_aes.pow 2
        have hCHat_sq_2 : eLpNorm (fun ω ↦ ‖proc.CHat (j + 1) ω‖ ^ 2)
            (ENNReal.ofReal (2 * q)) P ≤
            ENNReal.ofReal ((C_next_bd +
              renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1)) ^ 2) := by
          rw [eLpNorm_sq_eq hCHat_norm_aes (by linarith : 0 < 2 * q), show 2 * (2 * q) = 4 * q by
            ring, ENNReal.ofReal_pow (add_nonneg hCbd_nn hfc4_nn)]
          exact pow_le_pow_left' hCHat_4 2
        have hH_nn : 0 ≤ ‖H‖ := norm_nonneg H
        have hΓinv_nn : 0 ≤ ‖Γ⁻¹‖ := norm_nonneg Γ⁻¹
        have hA_nn : 0 ≤ ‖A‖ := norm_nonneg A
        have hΓ_nn : 0 ≤ ‖Γ‖ := norm_nonneg Γ
        have hΞ_nn : 0 ≤ ‖Ξ‖ := norm_nonneg Ξ
        have hS₀_nn : 0 ≤ ‖S₀‖ := norm_nonneg S₀
        have hfc_nn := renkfForecastCovConst_nonneg 1 hS₀_nn hA_nn hH_nn
          hΓinv_nn hΓ_nn hΞ_nn hq0.le (j + 1)
        set cuη2 : ℝ := gaussianCrossCovLqConst (2 * q) * (‖A‖ * Real.sqrt ‖Γ‖ *
            (Real.sqrt (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j) +
              Real.sqrt (kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j +
                renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) j)) +
            Real.sqrt (‖Γ‖ * ‖Ξ‖))
        have hcuη_nn : 0 ≤ cuη2 :=
          mul_nonneg (gaussianCrossCovLqConst_pos (by linarith : 0 ≤ 2 * q)).le
            (add_nonneg (mul_nonneg (mul_nonneg hA_nn (Real.sqrt_nonneg ‖Γ‖))
              (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              (Real.sqrt_nonneg (‖Γ‖ * ‖Ξ‖)))
        set X0 : ℝ := ((1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * C_next_bd) *
            renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q (j + 1) +
            (‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * C_next_bd) *
            (C_next_bd + renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) *
            renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) * R_eff
        set X1 : ℝ := ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (C_next_bd +
            renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1)) ^ 2 *
            centeredSampleCovLqConst (2 * q) * ‖Γ‖ * R_eff
        set X2 : ℝ := 2 * ‖H‖ * ‖Γ⁻¹‖ * (C_next_bd +
            renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (2 * q) (j + 1)) *
            cuη2 * R_eff
        set X3 : ℝ := 2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 * (C_next_bd +
            renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1)) ^ 2 *
            cuη2 * R_eff
        have hx0 : 0 ≤ X0 := mul_nonneg (add_nonneg
          (mul_nonneg (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg (sq_nonneg ‖H‖) hΓinv_nn) hCbd_nn)) hfc_nn)
          (mul_nonneg (mul_nonneg
            (add_nonneg (mul_nonneg (sq_nonneg ‖H‖) hΓinv_nn)
              (mul_nonneg (mul_nonneg (pow_nonneg hH_nn 4) (sq_nonneg ‖Γ⁻¹‖)) hCbd_nn))
            (add_nonneg hCbd_nn hfc2_nn)) hfc2_nn)) hReff_nn
        have hx1 : 0 ≤ X1 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (sq_nonneg ‖H‖) (sq_nonneg ‖Γ⁻¹‖))
          (sq_nonneg (C_next_bd +
            renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1))))
          (centeredSampleCovLqConst_pos (by linarith : 0 ≤ 2 * q)).le) hΓ_nn) hReff_nn
        have hx2 : 0 ≤ X2 := mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two hH_nn) hΓinv_nn)
          (add_nonneg hCbd_nn hfc2_nn)) hcuη_nn) hReff_nn
        have hx3 : 0 ≤ X3 := mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hH_nn 3)) (sq_nonneg ‖Γ⁻¹‖))
          (sq_nonneg (C_next_bd +
            renkfForecastCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ (4 * q) (j + 1))))
          hcuη_nn) hReff_nn
        have hKcov' : eLpNorm (fun ω ↦ ‖kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) -
              kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal X0 := hKcov
        have hO1 : eLpNorm (fun ω ↦ ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ ^ 2 *
              ‖sampleCov (proc.etaNoise j ω) - Γ‖)) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal X1 := by
          rw [eLpNorm_const_mul_nonneg (by positivity)]
          have hcs := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hCHat_sq_aes hΓHat_aes
          refine (mul_le_mul' le_rfl (hcs.trans (mul_le_mul' hCHat_sq_2 hΓHat_2))).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have hO2 : eLpNorm (fun ω ↦ 2 * ‖H‖ * ‖Γ⁻¹‖ * (‖proc.CHat (j + 1) ω‖ *
              ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖))
            (ENNReal.ofReal q) P ≤ ENNReal.ofReal X2 := by
          rw [eLpNorm_const_mul_nonneg (by positivity)]
          have hcs := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hCHat_norm_aes hCuη_aes
          refine (mul_le_mul' le_rfl (hcs.trans (mul_le_mul' hCHat_2 hCuη_2))).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [X2, cuη2, R_eff]; ring
        have hO3 : eLpNorm (fun ω ↦ 2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ ^ 2 *
              ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖))
            (ENNReal.ofReal q) P ≤ ENNReal.ofReal X3 := by
          rw [eLpNorm_const_mul_nonneg (by positivity)]
          have hcs := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hCHat_sq_aes hCuη_aes
          refine (mul_le_mul' le_rfl (hcs.trans (mul_le_mul' hCHat_sq_2 hCuη_2))).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [X3, cuη2, R_eff]; ring
        have hLHS_aes : AEStronglyMeasurable
            (fun ω ↦ ‖proc.SHat (j + 1) ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖) P :=
          ((proc.measurable_SHat (j + 1)).sub measurable_const).norm.aestronglyMeasurable
        have hsum_le : eLpNorm (fun ω ↦
              ((‖kalmanCovUpdate H Γ (proc.CHat (j + 1) ω) -
                kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖ +
                ‖H‖ ^ 2 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ ^ 2 *
                  ‖sampleCov (proc.etaNoise j ω) - Γ‖)) +
                2 * ‖H‖ * ‖Γ⁻¹‖ * (‖proc.CHat (j + 1) ω‖ *
                  ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖)) +
                2 * ‖H‖ ^ 3 * ‖Γ⁻¹‖ ^ 2 * (‖proc.CHat (j + 1) ω‖ ^ 2 *
                  ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖))
              (ENNReal.ofReal q) P ≤
              ((ENNReal.ofReal X0 + ENNReal.ofReal X1) + ENNReal.ofReal X2) + ENNReal.ofReal X3 :=
          (eLpNorm_add_le hp).trans (add_le_add
            ((eLpNorm_add_le hp).trans (add_le_add
              ((eLpNorm_add_le hp).trans (add_le_add hKcov' hO1)) hO2)) hO3)
        refine (eLpNorm_mono_real_ae hLHS_aes (ae_of_all P hpt)).trans ?_
        refine hsum_le.trans ?_
        rw [← ENNReal.ofReal_add hx0 hx1,
          ← ENNReal.ofReal_add (add_nonneg hx0 hx1) hx2,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hx0 hx1) hx2) hx3]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [renkfCovConst_succ]
        dsimp only [X0, X1, X2, X3, cuη2, C_next_bd]
        rw [ite_eq_right one_ne_zero]
        exact real_covConst_alg_eq _ _ _ _ _ _ _ _ _ _

/-- Unified strong-induction $L^q$ multi-step bounds for `φ ∈ {0, 1}`, simultaneously controlling
covariance trace, forecast covariance, analysis mean, and analysis covariance errors. -/
theorem renkf_unified_multistep_bounds {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ} (hφ : φ = 0 ∨ φ = 1) {A : Matrix d d ℝ} {H : Matrix k d ℝ}
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ}
    {y : ℕ → k → ℝ} {N : ℕ} (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef)
    (hN : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if φ = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ))
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) {j : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
          max (effectiveDim S₀) (effectiveDim Ξ)) ∧
      (1 ≤ j →
        eLpNorm (fun ω ↦ ‖proc.CHat j ω - kalmanFilterForecastCov A H Ξ Γ S₀ j‖)
            (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
            renkfEffectiveRate φ S₀ Ξ Γ N)) ∧
      (1 ≤ j →
        eLpNorm (fun ω ↦ vecL2Norm (proc.μHat j ω -
            kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j)) (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖
            (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l)))
            j q * renkfEffectiveRate φ S₀ Ξ Γ N)) ∧
      (1 ≤ j →
        eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
            (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (renkfCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ q j *
            renkfEffectiveRate φ S₀ Ξ Γ N)) := by
  have hall := renkf_unified_multistep_all hφ hS₀ hΞ hΓ hN proc j hq
  exact ⟨hall.1, hall.2.1, fun _ ↦ hall.2.2.1, fun _ ↦ hall.2.2.2⟩

end UnifiedInduction

end Papers.arxiv_2308_08751
