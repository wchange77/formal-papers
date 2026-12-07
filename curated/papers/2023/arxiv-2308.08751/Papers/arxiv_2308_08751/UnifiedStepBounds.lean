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

public import Papers.arxiv_2308_08751.RecursiveConstants

/-!
# Single-Cycle Inductive Step $L^q$ Bounds for $\mathsf{REnKF}$

Establishes the one-cycle inductive propagation bounds for the forecast covariance error,
forecast mean error, particle-perturbation cross-covariance, and forecast covariance trace of
`IsREnKFProcess` for *Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`), using
standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2308.08751».eLpNorm_matrix_norm_le_add`: triangle-inequality $L^q$ norm bound
  around a deterministic matrix reference.
- `Papers.«arxiv-2308.08751».eLpNorm_forecastCov_succ_step_le`: inductive step for the forecast
  covariance error `‖\widehat{C}^{(j+1)} - C^{(j+1)}‖_q`.
- `Papers.«arxiv-2308.08751».eLpNorm_mHat_sub_step_le`: inductive step for the forecast mean
  error `|\widehat{m}^{(j+1)} - m^{(j+1)}|_q`.
- `Papers.«arxiv-2308.08751».eLpNorm_crossCov_uHat_eta_step_le`: inductive step for the
  forecast-ensemble / observation-noise cross-covariance `‖\widehat{C}_{u\eta}^{(j+1)}‖_q`.
- `Papers.«arxiv-2308.08751».eLpNorm_CHat_trace_step_le`: inductive step for the forecast
  covariance trace `|\mathrm{Tr}(\widehat{C}^{(j+1)})|_q`.

## Source correspondence

- `main.tex`: Section 5.3 (`\label{ssec:induction}`),
  Subsections 5.3.1–5.3.4 (`main.tex:928-1327`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Measurability and Matrix $L^q$ Triangle-Inequality Helpers -/

section Helpers

lemma measurable_vecL2Norm_proc {d : Type*} [Fintype d] :
    Measurable (vecL2Norm : (d → ℝ) → ℝ) := by
  have h : (vecL2Norm : (d → ℝ) → ℝ) = fun v ↦ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ := by
    funext v; exact vecL2Norm_def v
  rw [h]
  exact (WithLp.measurable_toLp 2 (d → ℝ)).norm

lemma measurable_matrix_trace_proc {d : Type*} [Fintype d] :
    Measurable (Matrix.trace : Matrix d d ℝ → ℝ) := by
  have h : (Matrix.trace : Matrix d d ℝ → ℝ) = fun M ↦ ∑ i : d, M i i := rfl
  rw [h]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply i)

lemma IsREnKFProcess.measurable_uResampled {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ}
    {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) :
    Measurable (proc.uResampled j) := by
  have heq : proc.uResampled j = fun ω ↦ (proc.stepNoise j ω).1 :=
    funext fun ω ↦ (proc.stepNoise_fst j ω).symm
  rw [heq]
  exact measurable_fst.comp (proc.measurable_stepNoise' j)

lemma IsREnKFProcess.measurable_xiNoise {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ}
    {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) :
    Measurable (proc.xiNoise j) := by
  have heq : proc.xiNoise j = fun ω ↦ (proc.stepNoise j ω).2.1 :=
    funext fun ω ↦ (proc.stepNoise_snd_fst j ω).symm
  rw [heq]
  exact (measurable_fst.comp measurable_snd).comp (proc.measurable_stepNoise' j)

lemma IsREnKFProcess.measurable_etaNoise {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ}
    {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (j : ℕ) :
    Measurable (proc.etaNoise j) := by
  have heq : proc.etaNoise j = fun ω ↦ (proc.stepNoise j ω).2.2 :=
    funext fun ω ↦ (proc.stepNoise_snd_snd j ω).symm
  rw [heq]
  exact (measurable_snd.comp measurable_snd).comp (proc.measurable_stepNoise' j)

lemma matrix_ne_zero_of_posDef {d : Type*} [Finite d] [Nonempty d]
    {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosDef) : S₀ ≠ 0 := by
  let := Fintype.ofFinite d
  intro h0
  let v : d → ℝ := fun _ ↦ 1
  have hv : v ≠ 0 := by
    intro hv0
    obtain ⟨i⟩ := ‹Nonempty d›
    have := congr_fun hv0 i
    norm_num [v] at this
  have hpos := hS₀.dotProduct_mulVec_pos hv
  simp [h0] at hpos

private lemma eLpNorm_real_add_const_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ℝ} {r B₀ err rate : ℝ} (hr : 1 ≤ r) (hB₀ : 0 ≤ B₀) (herr : 0 ≤ err)
    (hrate : rate ≤ 1)
    (hsub : eLpNorm d (ENNReal.ofReal r) P ≤ ENNReal.ofReal (err * rate)) :
    eLpNorm (fun ω ↦ d ω + B₀) (ENNReal.ofReal r) P ≤ ENNReal.ofReal (B₀ + err) := by
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hadd : eLpNorm (fun ω ↦ d ω + B₀) (ENNReal.ofReal r) P ≤
      eLpNorm d (ENNReal.ofReal r) P + eLpNorm (fun _ : Ω ↦ B₀) (ENNReal.ofReal r) P :=
    eLpNorm_add_le (f := d) (g := fun _ : Ω ↦ B₀) hp
  refine hadd.trans ?_
  rw [eLpNorm_const_of_isProbabilityMeasure B₀ hr0, abs_of_nonneg hB₀, add_comm B₀ err,
    ENNReal.ofReal_add herr hB₀]
  exact add_le_add (hsub.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right herr hrate)))
    le_rfl

/-- Triangle-inequality $L^q$ bound on `‖Z‖` around a deterministic matrix reference `Z₀`. -/
theorem eLpNorm_matrix_norm_le_add {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype n] [DecidableEq n] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Matrix m n ℝ} (hZ : AEStronglyMeasurable Z P) (Z₀ : Matrix m n ℝ)
    {r B₀ err rate : ℝ} (hr : 1 ≤ r) (hB₀ : 0 ≤ B₀) (herr : 0 ≤ err)
    (hZ₀ : ‖Z₀‖ ≤ B₀) (hrate : rate ≤ 1)
    (hsub : eLpNorm (fun ω ↦ ‖Z ω - Z₀‖) (ENNReal.ofReal r) P ≤ ENNReal.ofReal (err * rate)) :
    eLpNorm (fun ω ↦ ‖Z ω‖) (ENNReal.ofReal r) P ≤ ENNReal.ofReal (B₀ + err) := by
  have hmono : ∀ᵐ ω ∂P, ‖‖Z ω‖‖ ≤ ‖Z ω - Z₀‖ + B₀ := ae_of_all P fun ω ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : ‖Z ω‖ ≤ ‖Z ω - Z₀‖ + ‖Z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (Z ω - Z₀) Z₀
    linarith
  exact (eLpNorm_mono_real_ae hZ.norm hmono).trans
    (eLpNorm_real_add_const_le hr hB₀ herr hrate hsub)

end Helpers

/-! ### 2. One-Cycle Inductive Step Bounds -/

section StepBounds

/-- Single-cycle inductive step for the forecast covariance error
`‖\widehat{C}^{(j+1)} - C^{(j+1)}‖_q`. -/
theorem eLpNorm_forecastCov_succ_step_le {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (hφ : φ = 0 ∨ φ = 1)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef) (hNpos : 0 < N)
    (hN : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if φ = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ))
    (j : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (htr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j *
        max (effectiveDim S₀) (effectiveDim Ξ)))
    (hcv : eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
        (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j *
        renkfEffectiveRate φ S₀ Ξ Γ N)) :
    eLpNorm (fun ω ↦ ‖proc.CHat (j + 1) ω - kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖)
        (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfForecastCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r (j + 1) *
        renkfEffectiveRate φ S₀ Ξ Γ N) := by
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hNeff₀ : effectiveDim S₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hNΞ : effectiveDim Ξ ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  set T_eff := max (effectiveDim S₀) (effectiveDim Ξ)
  set R_eff := renkfEffectiveRate φ S₀ Ξ Γ N
  set trPrev := renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j
  set cvPrev := renkfCovConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j
  set S_j_bd := kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j
  have htr_nn : 0 ≤ trPrev := renkfTraceConst_nonneg φ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr0.le j
  have hcv_nn : 0 ≤ cvPrev := renkfCovConst_nonneg φ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr0.le j
  have hSbd_nn : 0 ≤ S_j_bd :=
    kalmanCovNormBound_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) j
  have hTeff_nn : 0 ≤ T_eff := (effectiveDim_nonneg hS₀.posSemidef).trans (le_max_left _ _)
  have hReff_nn : 0 ≤ R_eff := renkfEffectiveRate_nonneg φ S₀ Ξ Γ N
  have hReff_le : R_eff ≤ 1 := renkfEffectiveRate_le_one φ hN
  have hSHat_norm : eLpNorm (fun ω ↦ ‖proc.SHat j ω‖) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (S_j_bd + cvPrev) :=
    eLpNorm_matrix_norm_le_add (proc.measurable_SHat j).aestronglyMeasurable
      (kalmanFilterAnalysisCov A H Ξ Γ S₀ j) hr hSbd_nn hcv_nn
      (l2_opNorm_kalmanFilterAnalysisCov_le_bound A H hS₀.posSemidef hΞ hΓ j) hReff_le hcv
  have hT1 : eLpNorm (fun ω ↦ ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖)
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (centeredSampleCovLqConst r * Real.sqrt (S_j_bd + cvPrev) *
        Real.sqrt trPrev * R_eff) := by
    refine (process_eLpNorm_sampleCov_u_sub_le proc hS₀.posSemidef hNeff₀ hφ hΓ hNpos hr j
      (add_nonneg hSbd_nn hcv_nn) (mul_nonneg htr_nn hTeff_nn) hSHat_norm htr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hcc := (centeredSampleCovLqConst_pos hr0.le).le
    have hsq := sqrt_mul_max_eff_div_le φ S₀ Ξ Γ N htr_nn
    calc centeredSampleCovLqConst r * Real.sqrt (S_j_bd + cvPrev) *
          Real.sqrt (trPrev * T_eff / N)
        ≤ centeredSampleCovLqConst r * Real.sqrt (S_j_bd + cvPrev) *
            (Real.sqrt trPrev * R_eff) := by gcongr
      _ = centeredSampleCovLqConst r * Real.sqrt (S_j_bd + cvPrev) *
            Real.sqrt trPrev * R_eff := by ring
  have hT3 : eLpNorm (fun ω ↦ ‖sampleCov (proc.xiNoise j ω) - Ξ‖) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (centeredSampleCovLqConst r * ‖Ξ‖ * R_eff) := by
    refine (process_eLpNorm_sampleCov_xi_sub_le proc hS₀.posSemidef hNeff₀ hφ hΓ hNpos hΞ hNΞ hr
      j).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcc := (centeredSampleCovLqConst_pos hr0.le).le
    have hle : Real.sqrt (effectiveDim Ξ / N) ≤ R_eff := by
      dsimp only [R_eff]; rw [renkfEffectiveRate_def]
      exact (le_max_left _ _).trans (le_max_right _ _)
    gcongr
  have hT4 : eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖)
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst r * Real.sqrt ‖Ξ‖ *
        (Real.sqrt trPrev + Real.sqrt (S_j_bd + cvPrev)) * R_eff) := by
    refine (process_eLpNorm_sampleCrossCov_u_xi_le proc hS₀.posSemidef hNeff₀ hφ hΓ hNpos hΞ hNΞ
      hr j (add_nonneg hSbd_nn hcv_nn) (mul_nonneg htr_nn hTeff_nn) hSHat_norm htr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hgc := (gaussianCrossCovLqConst_pos hr0.le).le
    have hsq1 := sqrt_mul_max_eff_div_le φ S₀ Ξ Γ N htr_nn
    have hsq2 := sqrt_trace_div_le_rate φ S₀ hΞ Γ N
    calc gaussianCrossCovLqConst r * (Real.sqrt ‖Ξ‖ * Real.sqrt (trPrev * T_eff / N) +
          Real.sqrt (S_j_bd + cvPrev) * Real.sqrt (Ξ.trace / N))
        ≤ gaussianCrossCovLqConst r * (Real.sqrt ‖Ξ‖ * (Real.sqrt trPrev * R_eff) +
            Real.sqrt (S_j_bd + cvPrev) * (Real.sqrt ‖Ξ‖ * R_eff)) := by gcongr
      _ = gaussianCrossCovLqConst r * Real.sqrt ‖Ξ‖ *
            (Real.sqrt trPrev + Real.sqrt (S_j_bd + cvPrev)) * R_eff := by ring
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  have hpt : ∀ ω, ‖‖proc.CHat (j + 1) ω - kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖‖ ≤
      ‖A‖ ^ 2 * ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖ +
        ‖A‖ ^ 2 * ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ +
        ‖sampleCov (proc.xiNoise j ω) - Ξ‖ +
        2 * ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖ := fun ω ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _), proc.CHat_succ_eq j ω, renkfCycleForecastCov_def,
      renkfCycleForecastParticles_def, enkfForecastCov_linear, kalmanFilterForecastCov_succ]
    have hsplit : A * sampleCov (proc.uResampled j ω) * Aᵀ + sampleCov (proc.xiNoise j ω) +
          A * sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω) +
          sampleCrossCov (proc.xiNoise j ω) (proc.uResampled j ω) * Aᵀ -
          (A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j * Aᵀ + Ξ) =
        A * (sampleCov (proc.uResampled j ω) - proc.SHat j ω) * Aᵀ +
          A * (proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j) * Aᵀ +
          (sampleCov (proc.xiNoise j ω) - Ξ) +
          (A * sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω) +
            sampleCrossCov (proc.xiNoise j ω) (proc.uResampled j ω) * Aᵀ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hquad (M : Matrix d d ℝ) : ‖A * M * Aᵀ‖ ≤ ‖A‖ ^ 2 * ‖M‖ := by
      calc ‖A * M * Aᵀ‖ ≤ ‖A * M‖ * ‖Aᵀ‖ := l2_opNorm_mul_le _ _
        _ ≤ (‖A‖ * ‖M‖) * ‖Aᵀ‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
        _ = ‖A‖ ^ 2 * ‖M‖ := by rw [hAT]; ring
    have hcross1 : ‖A * sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖ ≤
        ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖ := l2_opNorm_mul_le _ _
    have hcross2 : ‖sampleCrossCov (proc.xiNoise j ω) (proc.uResampled j ω) * Aᵀ‖ ≤
        ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖ := by
      rw [← sampleCrossCov_transpose (proc.uResampled j ω) (proc.xiNoise j ω)]
      calc ‖(sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω))ᵀ * Aᵀ‖
          ≤ ‖(sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω))ᵀ‖ * ‖Aᵀ‖ :=
            l2_opNorm_mul_le _ _
        _ = ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖ := by
            have hCT : ‖(sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω))ᵀ‖ =
                ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖ := by
              simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.l2_opNorm_conjTranspose
                  (sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω))
            rw [hCT, hAT, mul_comm]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hquad _) (hquad _))) le_rfl))
      ((norm_add_le _ _).trans (add_le_add hcross1 hcross2 |>.trans_eq (by ring))))
  have hLHS_aes : AEStronglyMeasurable
      (fun ω ↦ ‖proc.CHat (j + 1) ω - kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖) P :=
    ((proc.measurable_CHat_succ j).sub measurable_const).norm.aestronglyMeasurable
  refine (eLpNorm_mono_real_ae hLHS_aes (ae_of_all P hpt)).trans ?_
  have h1 : eLpNorm (fun ω ↦ ‖A‖ ^ 2 * ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖)
      (ENNReal.ofReal r) P ≤ ENNReal.ofReal (‖A‖ ^ 2 * (centeredSampleCovLqConst r *
        Real.sqrt (S_j_bd + cvPrev) * Real.sqrt trPrev) * R_eff) := by
    rw [eLpNorm_const_mul_nonneg (sq_nonneg ‖A‖)]
    refine (mul_le_mul' le_rfl hT1).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg ‖A‖)]
    congr 1; ring
  have h2 : eLpNorm (fun ω ↦ ‖A‖ ^ 2 * ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
      (ENNReal.ofReal r) P ≤ ENNReal.ofReal (‖A‖ ^ 2 * cvPrev * R_eff) := by
    rw [eLpNorm_const_mul_nonneg (sq_nonneg ‖A‖)]
    refine (mul_le_mul' le_rfl hcv).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg ‖A‖)]
    congr 1; ring
  have h4 : eLpNorm (fun ω ↦ 2 * ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖)
      (ENNReal.ofReal r) P ≤ ENNReal.ofReal (2 * ‖A‖ * gaussianCrossCovLqConst r *
        Real.sqrt ‖Ξ‖ * (Real.sqrt trPrev + Real.sqrt (S_j_bd + cvPrev)) * R_eff) := by
    rw [eLpNorm_const_mul_nonneg (by positivity)]
    refine (mul_le_mul' le_rfl hT4).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hsum :
      eLpNorm (fun ω ↦ ‖A‖ ^ 2 * ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖ +
          ‖A‖ ^ 2 * ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ +
          ‖sampleCov (proc.xiNoise j ω) - Ξ‖ +
          2 * ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.xiNoise j ω)‖)
        (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (‖A‖ ^ 2 * (centeredSampleCovLqConst r *
        Real.sqrt (S_j_bd + cvPrev) * Real.sqrt trPrev) * R_eff) +
      ENNReal.ofReal (‖A‖ ^ 2 * cvPrev * R_eff) +
      ENNReal.ofReal (centeredSampleCovLqConst r * ‖Ξ‖ * R_eff) +
      ENNReal.ofReal (2 * ‖A‖ * gaussianCrossCovLqConst r *
        Real.sqrt ‖Ξ‖ * (Real.sqrt trPrev + Real.sqrt (S_j_bd + cvPrev)) * R_eff) := by
    have h12 :
        eLpNorm (fun ω ↦ ‖A‖ ^ 2 * ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖ +
            ‖A‖ ^ 2 * ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
          (ENNReal.ofReal r) P ≤
        ENNReal.ofReal (‖A‖ ^ 2 * (centeredSampleCovLqConst r *
          Real.sqrt (S_j_bd + cvPrev) * Real.sqrt trPrev) * R_eff) +
        ENNReal.ofReal (‖A‖ ^ 2 * cvPrev * R_eff) :=
      (eLpNorm_add_le hp).trans (add_le_add h1 h2)
    have h123 :
        eLpNorm (fun ω ↦ (‖A‖ ^ 2 * ‖sampleCov (proc.uResampled j ω) - proc.SHat j ω‖ +
            ‖A‖ ^ 2 * ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖) +
            ‖sampleCov (proc.xiNoise j ω) - Ξ‖)
          (ENNReal.ofReal r) P ≤
        (ENNReal.ofReal (‖A‖ ^ 2 * (centeredSampleCovLqConst r *
          Real.sqrt (S_j_bd + cvPrev) * Real.sqrt trPrev) * R_eff) +
        ENNReal.ofReal (‖A‖ ^ 2 * cvPrev * R_eff)) +
        ENNReal.ofReal (centeredSampleCovLqConst r * ‖Ξ‖ * R_eff) :=
      (eLpNorm_add_le hp).trans (add_le_add h12 hT3)
    exact (eLpNorm_add_le hp).trans (add_le_add h123 h4)
  refine hsum.trans ?_
  have hcc := (centeredSampleCovLqConst_pos hr0.le).le
  have hgc := (gaussianCrossCovLqConst_pos hr0.le).le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [renkfForecastCovConst_succ]
  dsimp only [trPrev, cvPrev, S_j_bd]
  ring

/-- Single-cycle inductive step for the forecast mean error
`|\widehat{m}^{(j+1)} - m^{(j+1)}|_q`. -/
theorem eLpNorm_mHat_sub_step_le {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (hφ : φ = 0 ∨ φ = 1)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef) (hNpos : 0 < N)
    (hN : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if φ = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ))
    (j : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (htr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j *
        max (effectiveDim S₀) (effectiveDim Ξ)))
    (hmn : eLpNorm (fun ω ↦ vecL2Norm (proc.μHat j ω -
        kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j)) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖
        (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l)))
        j r * renkfEffectiveRate φ S₀ Ξ Γ N)) :
    eLpNorm (fun ω ↦ vecL2Norm (proc.mHat (j + 1) ω -
        kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y (j + 1))) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal ((‖A‖ * (gaussianMeanLqConst r *
          Real.sqrt (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j) +
          renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖
            (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l)))
            j r) + gaussianMeanLqConst r * Real.sqrt ‖Ξ‖) *
        renkfEffectiveRate φ S₀ Ξ Γ N) := by
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hNeff₀ : effectiveDim S₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN
  set T_eff := max (effectiveDim S₀) (effectiveDim Ξ)
  set R_eff := renkfEffectiveRate φ S₀ Ξ Γ N
  set trPrev := renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j
  set mnPrev := renkfMeanConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖
    (fun l ↦ vecL2Norm (y l - H.mulVec (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y l))) j r
  have htr_nn : 0 ≤ trPrev := renkfTraceConst_nonneg φ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr0.le j
  have hmn_nn : 0 ≤ mnPrev := renkfMeanConst_nonneg φ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) _ j hr0.le
  have hTeff_nn : 0 ≤ T_eff := (effectiveDim_nonneg hS₀.posSemidef).trans (le_max_left _ _)
  have hReff_nn : 0 ≤ R_eff := renkfEffectiveRate_nonneg φ S₀ Ξ Γ N
  have hgm := (gaussianMeanLqConst_pos r).le
  have hT1 : eLpNorm (fun ω ↦ vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω))
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (gaussianMeanLqConst r * Real.sqrt trPrev * R_eff) := by
    refine (process_eLpNorm_sampleMean_u_sub_le proc hS₀.posSemidef hNeff₀ hφ hΓ hNpos hr j
      (mul_nonneg htr_nn hTeff_nn) htr).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq := sqrt_mul_max_eff_div_le φ S₀ Ξ Γ N htr_nn
    calc gaussianMeanLqConst r * Real.sqrt (trPrev * T_eff / N)
        ≤ gaussianMeanLqConst r * (Real.sqrt trPrev * R_eff) := by gcongr
      _ = gaussianMeanLqConst r * Real.sqrt trPrev * R_eff := by ring
  have hT3 : eLpNorm (fun ω ↦ vecL2Norm (sampleMean (proc.xiNoise j ω)))
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (gaussianMeanLqConst r * Real.sqrt ‖Ξ‖ * R_eff) := by
    refine (process_eLpNorm_sampleMean_xi_le proc hS₀.posSemidef hNeff₀ hφ hΓ hNpos hΞ hr
      j).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq := sqrt_trace_div_le_rate φ S₀ hΞ Γ N
    calc gaussianMeanLqConst r * Real.sqrt (Ξ.trace / N)
        ≤ gaussianMeanLqConst r * (Real.sqrt ‖Ξ‖ * R_eff) := by gcongr
      _ = gaussianMeanLqConst r * Real.sqrt ‖Ξ‖ * R_eff := by ring
  have hpt : ∀ ω, ‖vecL2Norm (proc.mHat (j + 1) ω -
        kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y (j + 1))‖ ≤
      ‖A‖ * vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω) +
        ‖A‖ * vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j) +
        vecL2Norm (sampleMean (proc.xiNoise j ω)) := fun ω ↦ by
    rw [Real.norm_of_nonneg (vecL2Norm_nonneg _), proc.mHat_succ_eq j ω,
      renkfCycleForecastMean_def, renkfCycleForecastParticles_def, enkfForecastMean_linear,
      kalmanFilterForecastMean_succ]
    have hsplit : A.mulVec (sampleMean (proc.uResampled j ω)) + sampleMean (proc.xiNoise j ω) -
          A.mulVec (kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j) =
        A.mulVec (sampleMean (proc.uResampled j ω) - proc.μHat j ω) +
          A.mulVec (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j) +
          sampleMean (proc.xiNoise j ω) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
    rw [hsplit]
    calc vecL2Norm (A.mulVec (sampleMean (proc.uResampled j ω) - proc.μHat j ω) +
            A.mulVec (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j) +
            sampleMean (proc.xiNoise j ω))
        ≤ vecL2Norm (A.mulVec (sampleMean (proc.uResampled j ω) - proc.μHat j ω) +
            A.mulVec (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j)) +
            vecL2Norm (sampleMean (proc.xiNoise j ω)) := vecL2Norm_add_le _ _
      _ ≤ (vecL2Norm (A.mulVec (sampleMean (proc.uResampled j ω) - proc.μHat j ω)) +
            vecL2Norm (A.mulVec (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j))) +
            vecL2Norm (sampleMean (proc.xiNoise j ω)) :=
          add_le_add (vecL2Norm_add_le _ _) le_rfl
      _ ≤ ‖A‖ * vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω) +
            ‖A‖ * vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j) +
            vecL2Norm (sampleMean (proc.xiNoise j ω)) :=
          add_le_add (add_le_add (vecL2Norm_mulVec_le _ _) (vecL2Norm_mulVec_le _ _)) le_rfl
  have hLHS_aes : AEStronglyMeasurable (fun ω ↦ vecL2Norm (proc.mHat (j + 1) ω -
      kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y (j + 1))) P :=
    (measurable_vecL2Norm_proc.comp ((proc.measurable_mHat_succ j).sub
      measurable_const)).aestronglyMeasurable
  refine (eLpNorm_mono_real_ae hLHS_aes (ae_of_all P hpt)).trans ?_
  have h1 : eLpNorm (fun ω ↦ ‖A‖ * vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω))
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (‖A‖ * (gaussianMeanLqConst r * Real.sqrt trPrev) * R_eff) := by
    rw [eLpNorm_const_mul_nonneg (norm_nonneg A)]
    refine (mul_le_mul' le_rfl hT1).trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg A)]
    congr 1; ring
  have h2 : eLpNorm (fun ω ↦ ‖A‖ *
        vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j))
      (ENNReal.ofReal r) P ≤ ENNReal.ofReal (‖A‖ * mnPrev * R_eff) := by
    rw [eLpNorm_const_mul_nonneg (norm_nonneg A)]
    refine (mul_le_mul' le_rfl hmn).trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg A)]
    congr 1; ring
  have h12 :
      eLpNorm (fun ω ↦ ‖A‖ * vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω) +
          ‖A‖ * vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j))
        (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (‖A‖ * (gaussianMeanLqConst r * Real.sqrt trPrev) * R_eff) +
      ENNReal.ofReal (‖A‖ * mnPrev * R_eff) :=
    (eLpNorm_add_le hp).trans (add_le_add h1 h2)
  have h123 :
      eLpNorm (fun ω ↦ (‖A‖ * vecL2Norm (sampleMean (proc.uResampled j ω) - proc.μHat j ω) +
          ‖A‖ * vecL2Norm (proc.μHat j ω - kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j)) +
          vecL2Norm (sampleMean (proc.xiNoise j ω)))
        (ENNReal.ofReal r) P ≤
      (ENNReal.ofReal (‖A‖ * (gaussianMeanLqConst r * Real.sqrt trPrev) * R_eff) +
      ENNReal.ofReal (‖A‖ * mnPrev * R_eff)) +
      ENNReal.ofReal (gaussianMeanLqConst r * Real.sqrt ‖Ξ‖ * R_eff) :=
    (eLpNorm_add_le hp).trans (add_le_add h12 hT3)
  refine h123.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- Single-cycle inductive step for the forecast-ensemble / observation-noise cross-covariance
`‖\widehat{C}_{u\eta}^{(j+1)}‖_q`. -/
theorem eLpNorm_crossCov_uHat_eta_step_le {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P 1 A H Ξ Γ μ₀ S₀ y N)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef) (hNpos : 0 < N)
    (hN : max (effectiveDim S₀) (max (effectiveDim Ξ) (effectiveDim Γ)) ≤ (N : ℝ))
    (j : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (htr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j *
        max (effectiveDim S₀) (effectiveDim Ξ)))
    (hcv : eLpNorm (fun ω ↦ ‖proc.SHat j ω - kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖)
        (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j *
        renkfEffectiveRate 1 S₀ Ξ Γ N)) :
    eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖)
        (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst r * (‖A‖ * Real.sqrt ‖Γ‖ *
        (Real.sqrt (renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j) +
          Real.sqrt (kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j +
            renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j)) +
        Real.sqrt (‖Γ‖ * ‖Ξ‖)) * renkfEffectiveRate 1 S₀ Ξ Γ N) := by
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hNeff₀ : effectiveDim S₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hNΞ : effectiveDim Ξ ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNΓ : effectiveDim Γ ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN' : max (effectiveDim S₀) (max (effectiveDim Ξ)
      (if (1 : ℝ) = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ) := by simpa using hN
  set T_eff := max (effectiveDim S₀) (effectiveDim Ξ)
  set R_eff := renkfEffectiveRate 1 S₀ Ξ Γ N
  set trPrev := renkfTraceConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j
  set cvPrev := renkfCovConst 1 ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j
  set S_j_bd := kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j
  have htr_nn : 0 ≤ trPrev := renkfTraceConst_nonneg 1 (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr0.le j
  have hcv_nn : 0 ≤ cvPrev := renkfCovConst_nonneg 1 (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr0.le j
  have hSbd_nn : 0 ≤ S_j_bd :=
    kalmanCovNormBound_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) j
  have hTeff_nn : 0 ≤ T_eff := (effectiveDim_nonneg hS₀.posSemidef).trans (le_max_left _ _)
  have hReff_nn : 0 ≤ R_eff := renkfEffectiveRate_nonneg 1 S₀ Ξ Γ N
  have hReff_le : R_eff ≤ 1 := renkfEffectiveRate_le_one 1 hN'
  have hgc := (gaussianCrossCovLqConst_pos hr0.le).le
  have hSHat_norm : eLpNorm (fun ω ↦ ‖proc.SHat j ω‖) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (S_j_bd + cvPrev) :=
    eLpNorm_matrix_norm_le_add (proc.measurable_SHat j).aestronglyMeasurable
      (kalmanFilterAnalysisCov A H Ξ Γ S₀ j) hr hSbd_nn hcv_nn
      (l2_opNorm_kalmanFilterAnalysisCov_le_bound A H hS₀.posSemidef hΞ hΓ j) hReff_le hcv
  have hT1 : eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.uResampled j ω) (proc.etaNoise j ω)‖)
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst r * Real.sqrt ‖Γ‖ *
        (Real.sqrt trPrev + Real.sqrt (S_j_bd + cvPrev)) * R_eff) := by
    refine (process_eLpNorm_sampleCrossCov_u_eta_le proc hS₀.posSemidef hNeff₀ (Or.inr rfl) hΓ
      hNpos hNΓ hr j (add_nonneg hSbd_nn hcv_nn) (mul_nonneg htr_nn hTeff_nn) hSHat_norm htr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hsq1 := sqrt_mul_max_eff_div_le 1 S₀ Ξ Γ N htr_nn
    have hsq2 := sqrt_trace_gamma_div_le_rate (φ := 1) one_ne_zero S₀ Ξ hΓ.posSemidef N
    calc gaussianCrossCovLqConst r * (Real.sqrt ‖Γ‖ * Real.sqrt (trPrev * T_eff / N) +
          Real.sqrt (S_j_bd + cvPrev) * Real.sqrt (Γ.trace / N))
        ≤ gaussianCrossCovLqConst r * (Real.sqrt ‖Γ‖ * (Real.sqrt trPrev * R_eff) +
            Real.sqrt (S_j_bd + cvPrev) * (Real.sqrt ‖Γ‖ * R_eff)) := by gcongr
      _ = gaussianCrossCovLqConst r * Real.sqrt ‖Γ‖ *
            (Real.sqrt trPrev + Real.sqrt (S_j_bd + cvPrev)) * R_eff := by ring
  have hT2 : eLpNorm (fun ω ↦ ‖sampleCrossCov (proc.xiNoise j ω) (proc.etaNoise j ω)‖)
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (gaussianCrossCovLqConst r * Real.sqrt (‖Γ‖ * ‖Ξ‖) * R_eff) := by
    refine (process_eLpNorm_sampleCrossCov_xi_eta_le proc hS₀.posSemidef hNeff₀ (Or.inr rfl) hΓ
      hNpos hΞ hNΞ hNΓ hr j).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax : max (Real.sqrt (effectiveDim Ξ / N)) (Real.sqrt (effectiveDim Γ / N)) ≤ R_eff := by
      dsimp only [R_eff]; rw [renkfEffectiveRate_one]; exact le_max_right _ _
    gcongr
  have hpt : ∀ ω, ‖‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖‖ ≤
      ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.etaNoise j ω)‖ +
        ‖sampleCrossCov (proc.xiNoise j ω) (proc.etaNoise j ω)‖ := fun ω ↦ by
    have hpart : enkfForecastParticles A.mulVec (proc.uResampled j ω) (proc.xiNoise j ω) =
        fun n ↦ A.mulVec (proc.uResampled j ω n) + proc.xiNoise j ω n :=
      funext fun n ↦ enkfForecastParticles_apply _ _ _ n
    rw [Real.norm_of_nonneg (norm_nonneg _), proc.uHat_succ_eq j ω,
      renkfCycleForecastParticles_def, hpart, sampleCrossCov_linear_forecast_eq]
    exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul_le _ _) le_rfl)
  have hLHS_aes : AEStronglyMeasurable
      (fun ω ↦ ‖sampleCrossCov (proc.uHat (j + 1) ω) (proc.etaNoise j ω)‖) P :=
    (measurable_sampleCrossCov.comp
      ((proc.measurable_uHat_succ j).prodMk (proc.measurable_etaNoise j))).norm.aestronglyMeasurable
  refine (eLpNorm_mono_real_ae hLHS_aes (ae_of_all P hpt)).trans ?_
  have h1 : eLpNorm (fun ω ↦ ‖A‖ * ‖sampleCrossCov (proc.uResampled j ω) (proc.etaNoise j ω)‖)
      (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (‖A‖ * (gaussianCrossCovLqConst r * Real.sqrt ‖Γ‖ *
        (Real.sqrt trPrev + Real.sqrt (S_j_bd + cvPrev))) * R_eff) := by
    rw [eLpNorm_const_mul_nonneg (norm_nonneg A)]
    refine (mul_le_mul' le_rfl hT1).trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg A)]
    congr 1; ring
  refine ((eLpNorm_add_le hp).trans (add_le_add h1 hT2)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- Single-cycle inductive step for the forecast covariance trace
`|\mathrm{Tr}(\widehat{C}^{(j+1)})|_q`. -/
theorem eLpNorm_CHat_trace_step_le {Ω d k : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype k] [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ} {A : Matrix d d ℝ} {H : Matrix k d ℝ} {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ}
    {μ₀ : d → ℝ} {S₀ : Matrix d d ℝ} {y : ℕ → k → ℝ} {N : ℕ}
    (proc : IsREnKFProcess P φ A H Ξ Γ μ₀ S₀ y N) (hφ : φ = 0 ∨ φ = 1)
    (hS₀ : S₀.PosDef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef) (hNpos : 0 < N)
    (hN : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if φ = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ))
    (j : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (htr : eLpNorm (fun ω ↦ |(proc.SHat j ω).trace|) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j *
        max (effectiveDim S₀) (effectiveDim Ξ))) :
    eLpNorm (fun ω ↦ |(proc.CHat (j + 1) ω).trace|) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal ((2 * gaussianTraceLqConst r + 2) *
        (‖A‖ ^ 2 * renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j + ‖Ξ‖) *
        max (effectiveDim S₀) (effectiveDim Ξ)) := by
  have hr0 : 0 < r := by linarith
  have hNeff₀ : effectiveDim S₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN
  set T_eff := max (effectiveDim S₀) (effectiveDim Ξ)
  set trPrev := renkfTraceConst φ ‖S₀‖ ‖A‖ ‖H‖ ‖Γ⁻¹‖ ‖Γ‖ ‖Ξ‖ r j
  have htr_nn : 0 ≤ trPrev := renkfTraceConst_nonneg φ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr0.le j
  have hTeff_nn : 0 ≤ T_eff := (effectiveDim_nonneg hS₀.posSemidef).trans (le_max_left _ _)
  have htr_pos := (gaussianTraceLqConst_pos hr0).le
  refine (process_eLpNorm_trace_CHat_le proc hS₀.posSemidef hNeff₀ hφ hΓ hNpos hΞ hr j
    (mul_nonneg htr_nn hTeff_nn) htr).trans (ENNReal.ofReal_le_ofReal ?_)
  have hΞtr : Ξ.trace ≤ ‖Ξ‖ * T_eff := by
    rw [trace_eq_l2_opNorm_mul_effectiveDim hΞ]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  calc (2 * gaussianTraceLqConst r + 2) * (‖A‖ ^ 2 * (trPrev * T_eff) + Ξ.trace)
      ≤ (2 * gaussianTraceLqConst r + 2) * (‖A‖ ^ 2 * (trPrev * T_eff) + ‖Ξ‖ * T_eff) := by
        gcongr
    _ = (2 * gaussianTraceLqConst r + 2) * (‖A‖ ^ 2 * trPrev + ‖Ξ‖) * T_eff := by ring

end StepBounds

end Papers.arxiv_2308_08751
