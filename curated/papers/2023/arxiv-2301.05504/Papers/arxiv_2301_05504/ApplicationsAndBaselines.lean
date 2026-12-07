module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen A Falconer, David J. B. Lloyd,
   Naratip Santitissadeekorn, "Combining Dynamic Mode Decomposition with Ensemble Kalman
   Filtering for Tracking and Forecasting", arXiv:2301.05504 (v1), https://arxiv.org/abs/2301.05504,
   DOI: https://doi.org/10.1016/j.physd.2023.133741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Papers.arxiv_2301_05504.SyntheticAndILIMetrics

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Synthetic Tracking, Particle Resampling, Error Compounding, and ILI Baselines

Formalization of the measurement model, spectral tracking metrics, particle filter resampling
trigger, multi-step operator error compounding, and Influenza-like Illness (ILI) historical KDE
baseline methodology from `dave_template.tex` (`arXiv:2301.05504v1`):

1. **Noisy observation model and spectral tracking error metrics** (Section 3.1,
   `\eqref{eqn:y=x+vvN0sI}`, lines 496–554, Table 1): Gaussian observation noise model
   `Papers.arxiv_2301_05504.noisyMeasModel` with covariance $\sigma^2 I_n$, eigenvalue modulus
   and argument errors `Papers.arxiv_2301_05504.eigModulusError` and
   `Papers.arxiv_2301_05504.eigArgError`, and mean absolute error
   `Papers.arxiv_2301_05504.meanAbsError`.
2. **Particle filter ESS resampling trigger** (Section 3.2, line 596): effective sample size
   `Papers.arxiv_2301_05504.pfEffectiveSampleSize` and half-particle threshold
   `Papers.arxiv_2301_05504.pfResampleTriggered`, reusing `ProbabilityTheory.normalizeWeights`,
   `ProbabilityTheory.effectiveSampleSize`, and `ProbabilityTheory.IsESSTriggered`, with simplex
   bounds, uniform non-triggering, and collapsed triggering for $N_p \ge 3$.
3. **Relative prediction error and multi-step error compounding** (Section 3.3, lines 652, 662):
   normalized $\ell_2$ relative error `Papers.arxiv_2301_05504.relativePredError` and mean run
   relative error `Papers.arxiv_2301_05504.meanRunRelError`, the noncommutative matrix power
   telescoping identity `Papers.arxiv_2301_05504.pow_sub_pow_eq_sum`, and the
   exponential-compounding $\ell_2$ operator bound
   `Papers.arxiv_2301_05504.norm_pow_mulVec_sub_le`.
4. **ILI demographic preprocessing, Gaussian KDE baseline, median, and Silverman bandwidth**
   (Sections 4.1–4.3, lines 720–758, 802–818): 4-by-10 strata equivalence
   `Papers.arxiv_2301_05504.iliStrataEquiv`, weekly linear demographic interpolation
   `Papers.arxiv_2301_05504.linearInterp`, proportional consultation allocation
   `Papers.arxiv_2301_05504.allocRegionalConsultations`, centered log-shifted ILI profiles
   `Papers.arxiv_2301_05504.iliCenteredLogShift`, standard normal smoothing kernel
   `Papers.arxiv_2301_05504.gaussianDensityKernel` (density and second-order properties),
   historical KDE density `Papers.arxiv_2301_05504.iliHistoricalBaselineKDE`, continuous strictly
   increasing KDE CDF `Papers.arxiv_2301_05504.kdeCDF`, unique KDE median
   `Papers.arxiv_2301_05504.kdeMedian`, sample median `Papers.arxiv_2301_05504.iliSampleMedian`,
   and Silverman rule-of-thumb bandwidth `Papers.arxiv_2301_05504.silvermanBandwidthStd` /
   `Papers.arxiv_2301_05504.silvermanBandwidth`.
5. **Non-degenerate witnesses**: concrete `Fin 2` synthetic noisy-measurement and 50-step
   compounding witness (`Papers.arxiv_2301_05504.synthetic_noisy_compounding_fin_two_witness`)
   and concrete `Fin 4` historical ILI baseline, Silverman bandwidth, KDE median, ESS separation,
   and demographic allocation witness (`Papers.arxiv_2301_05504.ili_baseline_fin_four_witness`).

## Main declarations

* `Papers.arxiv_2301_05504.posSemidef_sq_smul_one`,
  `Papers.arxiv_2301_05504.posDef_sq_smul_one`, `Papers.arxiv_2301_05504.noisyMeasModel`,
  `Papers.arxiv_2301_05504.eigModulusError`,
  `Papers.arxiv_2301_05504.eigModulusError_rotMat2_eigenvalue`,
  `Papers.arxiv_2301_05504.eigArgError`, `Papers.arxiv_2301_05504.meanAbsError`,
  `Papers.arxiv_2301_05504.meanAbsError_nonneg`,
  `Papers.arxiv_2301_05504.meanAbsError_eq_zero_iff`,
  `Papers.arxiv_2301_05504.meanAbsError_add_le`.
* `Papers.arxiv_2301_05504.pfEffectiveSampleSize`,
  `Papers.arxiv_2301_05504.pfResampleTriggered`,
  `Papers.arxiv_2301_05504.pfResampleTriggered_iff`,
  `Papers.arxiv_2301_05504.one_le_pfEffectiveSampleSize_normalizeWeights`,
  `Papers.arxiv_2301_05504.pfEffectiveSampleSize_normalizeWeights_le`,
  `Papers.arxiv_2301_05504.not_pfResampleTriggered_uniform`,
  `Papers.arxiv_2301_05504.pfResampleTriggered_concentrated`.
* `Papers.arxiv_2301_05504.relativePredError`,
  `Papers.arxiv_2301_05504.relativePredError_eq_zero_iff`,
  `Papers.arxiv_2301_05504.meanRunRelError`,
  `Papers.arxiv_2301_05504.meanRunRelError_eq_zero_iff`,
  `Papers.arxiv_2301_05504.pow_sub_pow_eq_sum`,
  `Papers.arxiv_2301_05504.norm_pow_sub_pow_le`,
  `Papers.arxiv_2301_05504.norm_pow_mulVec_sub_le`.
* `Papers.arxiv_2301_05504.iliStrataEquiv`, `Papers.arxiv_2301_05504.linearInterp`,
  `Papers.arxiv_2301_05504.min_le_linearInterp`,
  `Papers.arxiv_2301_05504.linearInterp_le_max`,
  `Papers.arxiv_2301_05504.allocRegionalConsultations`,
  `Papers.arxiv_2301_05504.sum_allocRegionalConsultations`,
  `Papers.arxiv_2301_05504.iliCenteredLogShift`,
  `Papers.arxiv_2301_05504.sum_iliCenteredLogShift`.
* `Papers.arxiv_2301_05504.gaussianDensityKernel`,
  `Papers.arxiv_2301_05504.isDensityKernel_gaussianDensityKernel`,
  `Papers.arxiv_2301_05504.isSecondOrderKernel_gaussianDensityKernel`,
  `Papers.arxiv_2301_05504.integral_sq_mul_gaussianDensityKernel_pos`,
  `Papers.arxiv_2301_05504.iliHistoricalBaselineKDE`, `Papers.arxiv_2301_05504.kdeCDF`,
  `Papers.arxiv_2301_05504.continuous_kdeCDF_gaussian`,
  `Papers.arxiv_2301_05504.strictMono_kdeCDF_gaussian`,
  `Papers.arxiv_2301_05504.tendsto_kdeCDF_gaussian_atBot_zero`,
  `Papers.arxiv_2301_05504.tendsto_kdeCDF_gaussian_atTop_one`,
  `Papers.arxiv_2301_05504.existsUnique_kdeMedian_gaussian`,
  `Papers.arxiv_2301_05504.iliSampleMedian`, `Papers.arxiv_2301_05504.kdeMedian`,
  `Papers.arxiv_2301_05504.kdeMedian_spec`, `Papers.arxiv_2301_05504.kdeMedian_eq`,
  `Papers.arxiv_2301_05504.kdeMedian_pos_of_forall_pos`.
* `Papers.arxiv_2301_05504.silvermanBandwidthStd`,
  `Papers.arxiv_2301_05504.silvermanBandwidth`,
  `Papers.arxiv_2301_05504.silvermanBandwidthStd_pos`,
  `Papers.arxiv_2301_05504.silvermanBandwidth_pos`,
  `Papers.arxiv_2301_05504.silvermanBandwidth_const_mul`,
  `Papers.arxiv_2301_05504.silvermanBandwidth_add_const`,
  `Papers.arxiv_2301_05504.silvermanBandwidthStd_pow_five`.
* `Papers.arxiv_2301_05504.synthetic_noisy_compounding_fin_two_witness`,
  `Papers.arxiv_2301_05504.ili_baseline_fin_four_witness`.

## Source correspondence

* `dave_template.tex`:
  * Section 3.1 (`\label{eqn:y=x+vvN0sI}`, lines 496–554, Table 1):
    `Papers.arxiv_2301_05504.noisyMeasModel`, `Papers.arxiv_2301_05504.eigModulusError`,
    `Papers.arxiv_2301_05504.eigArgError`, `Papers.arxiv_2301_05504.meanAbsError`.
  * Section 3.2 (line 596): `Papers.arxiv_2301_05504.pfEffectiveSampleSize`,
    `Papers.arxiv_2301_05504.pfResampleTriggered`,
    `Papers.arxiv_2301_05504.not_pfResampleTriggered_uniform`,
    `Papers.arxiv_2301_05504.pfResampleTriggered_concentrated`.
  * Section 3.3 (lines 652, 662): `Papers.arxiv_2301_05504.relativePredError`,
    `Papers.arxiv_2301_05504.meanRunRelError`, `Papers.arxiv_2301_05504.pow_sub_pow_eq_sum`,
    `Papers.arxiv_2301_05504.norm_pow_mulVec_sub_le`.
  * Sections 4.1–4.3 (lines 720–758, 802–818): `Papers.arxiv_2301_05504.iliStrataEquiv`,
    `Papers.arxiv_2301_05504.linearInterp`,
    `Papers.arxiv_2301_05504.allocRegionalConsultations`,
    `Papers.arxiv_2301_05504.iliCenteredLogShift`,
    `Papers.arxiv_2301_05504.gaussianDensityKernel`,
    `Papers.arxiv_2301_05504.iliHistoricalBaselineKDE`, `Papers.arxiv_2301_05504.kdeCDF`,
    `Papers.arxiv_2301_05504.existsUnique_kdeMedian_gaussian`,
    `Papers.arxiv_2301_05504.iliSampleMedian`, `Papers.arxiv_2301_05504.kdeMedian`,
    `Papers.arxiv_2301_05504.silvermanBandwidthStd`,
    `Papers.arxiv_2301_05504.silvermanBandwidth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05504

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix Topology

/-! ### Section 3.1: Noisy Measurement Model and Spectral Tracking Metrics -/

section NoisyMeasurementsAndSpectralMetrics

/-- Isotropic diagonal noise covariance matrix $\sigma^2 I_n$ is positive semidefinite. -/
theorem posSemidef_sq_smul_one {n : ℕ} (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.PosDef.one.posSemidef.smul (sq_nonneg σ)

/-- For strictly positive noise scale $0 < \sigma$, $\sigma^2 I_n$ is positive definite. -/
theorem posDef_sq_smul_one {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hσ)

private lemma hasLaw_const_add_multivariateGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) {v : Ω → Fin n → ℝ}
    (hv : HasLaw (fun ω ↦ toLp 2 (v ω)) (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ toLp 2 (x + v ω)) (multivariateGaussian (toLp 2 x) S) P := by
  have hmap : multivariateGaussian (toLp 2 x) S =
      (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin n) ↦ toLp 2 x + z) := by
    simp only [multivariateGaussian]
    rw [Measure.map_map (measurable_const_add (toLp 2 x)) (by fun_prop)]
    congr 1; ext z i; simp
  have hcomp : (fun ω ↦ toLp 2 (x + v ω)) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦ toLp 2 x + z) ∘ (fun ω ↦ toLp 2 (v ω)) := by
    ext ω i; simp
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ toLp 2 x + z) :=
    measurable_const_add (toLp 2 x)
  rw [hcomp, hmap]
  exact ⟨hm.aemeasurable.comp_aemeasurable hv.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hv.aemeasurable).symm.trans
      (by rw [hv.map_eq])⟩

private lemma moments_of_hasLaw_sq_smul_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (σ : ℝ) {v : Ω → Fin n → ℝ}
    (hv : HasLaw (fun ω ↦ toLp 2 (v ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P) :
    (∀ i, MemLp (fun ω ↦ v ω i) 2 P) ∧ vecMean P v = 0 ∧ vecCov P v = (σ ^ 2) • 1 := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := posSemidef_sq_smul_one σ
  have : IsProbabilityMeasure P := hv.hasGaussianLaw.isProbabilityMeasure
  have hvi : ∀ i : Fin n,
      HasLaw (fun ω ↦ v ω i)
        (gaussianReal 0 (((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) i i).toNNReal) P :=
    fun i ↦ (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).hasLaw.comp hv
  refine ⟨fun i ↦ (hvi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by rw [vecMean_apply, (hvi i).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
  ext i j; rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
    (Y := fun z : EuclideanSpace ℝ (Fin n) ↦ z j)
    (Z := fun ω ↦ toLp 2 (v ω)) (by fun_prop) (by fun_prop) hv.aemeasurable
  simpa [Function.comp_def, hv.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Additive isotropic Gaussian measurement model $y(\omega) = x + v(\omega)$ with
$v \sim \mathcal{N}(0, \sigma^2 I_n)$: establishes $y \sim \mathcal{N}(x, \sigma^2 I_n)$,
$\sigma^2 I_n \succeq 0$, $\mathbb{E}[y] = x$, and $\mathrm{Cov}(y) = \sigma^2 I_n$. -/
theorem noisyMeasModel {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x : Fin n → ℝ) (σ : ℝ) {v : Ω → Fin n → ℝ}
    (hv : HasLaw (fun ω ↦ toLp 2 (v ω)) (multivariateGaussian 0 ((σ ^ 2) • 1)) P) :
    HasLaw (fun ω ↦ toLp 2 (x + v ω)) (multivariateGaussian (toLp 2 x) ((σ ^ 2) • 1)) P ∧
      ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      vecMean P (fun ω ↦ x + v ω) = x ∧
      vecCov P (fun ω ↦ x + v ω) = (σ ^ 2) • 1 := by
  have : IsProbabilityMeasure P := hv.hasGaussianLaw.isProbabilityMeasure
  obtain ⟨hvLp, hvMean, hvCov⟩ := moments_of_hasLaw_sq_smul_one σ hv
  have hvInt : ∀ i, Integrable (fun ω ↦ v ω i) P := fun i ↦ (hvLp i).integrable one_le_two
  refine ⟨hasLaw_const_add_multivariateGaussian x ((σ ^ 2) • 1) hv, posSemidef_sq_smul_one σ,
    ?_, ?_⟩
  · rw [vecMean_add (X := fun _ ↦ x) (fun _ ↦ integrable_const _) hvInt, vecMean_const,
      hvMean, add_zero]
  · rw [show (fun ω ↦ x + v ω) = fun ω ↦ v ω + x from funext fun ω ↦ add_comm x (v ω),
      vecCov_add_const hvInt x, hvCov]

/-- Absolute error $|\hat{\tau} - \tau|$ between estimated and true eigenvalue moduli. -/
def eigModulusError (tauHat tauTrue : ℝ) : ℝ := |tauHat - tauTrue|
/-- Definitional unfolding of `eigModulusError`. -/
lemma eigModulusError_def (tauHat tauTrue : ℝ) :
    eigModulusError tauHat tauTrue = |tauHat - tauTrue| := rfl
/-- Evaluation of `eigModulusError`. -/
@[simp, grind =] lemma eigModulusError_apply (tauHat tauTrue : ℝ) :
    eigModulusError tauHat tauTrue = |tauHat - tauTrue| := rfl
/-- Nonnegativity of `eigModulusError`. -/
theorem eigModulusError_nonneg (tauHat tauTrue : ℝ) : 0 ≤ eigModulusError tauHat tauTrue :=
  abs_nonneg _
/-- Zero-error characterization for `eigModulusError`. -/
theorem eigModulusError_eq_zero_iff (tauHat tauTrue : ℝ) :
    eigModulusError tauHat tauTrue = 0 ↔ tauHat = tauTrue := by
  simp [eigModulusError_apply, sub_eq_zero]

/-- Specialization of `eigModulusError` to the constant-modulus 2D rotation system whose true
eigenvalues $e^{\pm i\theta}$ have unit modulus `1`. -/
theorem eigModulusError_rotMat2_eigenvalue (tauHat θ : ℝ) :
    eigModulusError tauHat
        ‖(Matrix.SpecialOrthogonalGroup.finTwoToUnit Complex.I Complex.I_sq
          (Matrix.SpecialOrthogonalGroup.map Complex.ofRealHom
            ⟨rotMat2 θ, rotMat2_mem_specialOrthogonalGroup θ⟩) : ℂ)‖ =
      eigModulusError tauHat 1 := by
  rw [finTwoToUnit_rotMat2 θ, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Absolute error $|\hat{\theta} - \theta|$ between estimated and true eigenvalue arguments. -/
def eigArgError (thetaHat thetaTrue : ℝ) : ℝ := |thetaHat - thetaTrue|
/-- Definitional unfolding of `eigArgError`. -/
lemma eigArgError_def (thetaHat thetaTrue : ℝ) :
    eigArgError thetaHat thetaTrue = |thetaHat - thetaTrue| := rfl
/-- Evaluation of `eigArgError`. -/
@[simp, grind =] lemma eigArgError_apply (thetaHat thetaTrue : ℝ) :
    eigArgError thetaHat thetaTrue = |thetaHat - thetaTrue| := rfl
/-- Nonnegativity of `eigArgError`. -/
theorem eigArgError_nonneg (thetaHat thetaTrue : ℝ) : 0 ≤ eigArgError thetaHat thetaTrue :=
  abs_nonneg _
/-- Zero-error characterization for `eigArgError`. -/
theorem eigArgError_eq_zero_iff (thetaHat thetaTrue : ℝ) :
    eigArgError thetaHat thetaTrue = 0 ↔ thetaHat = thetaTrue := by
  simp [eigArgError_apply, sub_eq_zero]

/-- Mean absolute error $\frac{1}{T} \sum_{t=0}^{T-1} |e_t|$ across `T` error entries. -/
noncomputable def meanAbsError {T : ℕ} (e : Fin T → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, |e t|
/-- Definitional unfolding of `meanAbsError`. -/
lemma meanAbsError_def {T : ℕ} (e : Fin T → ℝ) :
    meanAbsError e = (T : ℝ)⁻¹ * ∑ t : Fin T, |e t| := rfl
/-- Division form of `meanAbsError`. -/
lemma meanAbsError_eq_sum_div {T : ℕ} (e : Fin T → ℝ) :
    meanAbsError e = (∑ t : Fin T, |e t|) / T := by rw [meanAbsError_def, div_eq_inv_mul]
/-- Nonnegativity of `meanAbsError`. -/
theorem meanAbsError_nonneg {T : ℕ} (e : Fin T → ℝ) : 0 ≤ meanAbsError e :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- For `0 < T`, `meanAbsError e = 0` if and only if `e = 0`. -/
theorem meanAbsError_eq_zero_iff {T : ℕ} (hT : 0 < T) (e : Fin T → ℝ) :
    meanAbsError e = 0 ↔ e = 0 := by
  rw [meanAbsError_def, mul_eq_zero]
  have hTne : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT.ne')
  simp only [hTne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun t ↦ abs_eq_zero.mp (h t (Finset.mem_univ t)),
    by rintro rfl t _; simp⟩
/-- Triangle inequality for `meanAbsError`. -/
theorem meanAbsError_add_le {T : ℕ} (e₁ e₂ : Fin T → ℝ) :
    meanAbsError (e₁ + e₂) ≤ meanAbsError e₁ + meanAbsError e₂ := by
  rw [meanAbsError_def, meanAbsError_def, meanAbsError_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ ↦ abs_add_le (e₁ t) (e₂ t)) (inv_nonneg.mpr (Nat.cast_nonneg T))
/-- Difference triangle inequality for `meanAbsError`. -/
theorem meanAbsError_sub_le {T : ℕ} (e₁ e₂ e₃ : Fin T → ℝ) :
    meanAbsError (e₁ - e₃) ≤ meanAbsError (e₁ - e₂) + meanAbsError (e₂ - e₃) := by
  rw [show e₁ - e₃ = (e₁ - e₂) + (e₂ - e₃) by ext t; simp]
  exact meanAbsError_add_le _ _

end NoisyMeasurementsAndSpectralMetrics

/-! ### Section 3.2: Particle Filter ESS Resampling Trigger -/

section ParticleFilterESS

/-- Kong's effective sample size $(\sum_{i=0}^{N_p - 1} w_i^2)^{-1}$ of particle weights `w`. -/
noncomputable def pfEffectiveSampleSize {Np : ℕ} (w : Fin Np → ℝ) : ℝ :=
  ProbabilityTheory.effectiveSampleSize w
/-- Definitional unfolding of `pfEffectiveSampleSize`. -/
lemma pfEffectiveSampleSize_def {Np : ℕ} (w : Fin Np → ℝ) :
    pfEffectiveSampleSize w = ProbabilityTheory.effectiveSampleSize w := rfl
/-- Evaluation of `pfEffectiveSampleSize w` as $(\sum_i w_i^2)^{-1}$. -/
@[simp, grind =] lemma pfEffectiveSampleSize_apply {Np : ℕ} (w : Fin Np → ℝ) :
    pfEffectiveSampleSize w = (∑ i : Fin Np, w i ^ 2)⁻¹ :=
  ProbabilityTheory.effectiveSampleSize_apply w

/-- Half-particle resampling trigger: triggers when normalized ESS falls below `Np / 2`. -/
def pfResampleTriggered {Np : ℕ} (wHat : Fin Np → ℝ) : Prop :=
  ProbabilityTheory.IsESSTriggered (1 / 2) (ProbabilityTheory.normalizeWeights wHat)
/-- Definitional unfolding of `pfResampleTriggered`. -/
lemma pfResampleTriggered_def {Np : ℕ} (wHat : Fin Np → ℝ) :
    pfResampleTriggered wHat ↔
      ProbabilityTheory.IsESSTriggered (1 / 2) (ProbabilityTheory.normalizeWeights wHat) :=
  Iff.rfl
/-- Characterization of `pfResampleTriggered wHat` as `ESS < Np / 2`. -/
@[simp, grind =] lemma pfResampleTriggered_iff {Np : ℕ} (wHat : Fin Np → ℝ) :
    pfResampleTriggered wHat ↔
      pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wHat) < (Np : ℝ) / 2 := by
  rw [pfResampleTriggered_def, ProbabilityTheory.isESSTriggered_iff, pfEffectiveSampleSize_def,
    Fintype.card_fin]
  ring_nf

/-- Lower bound `1 ≤ pfEffectiveSampleSize (normalizeWeights wHat)` for nonnegative weights with
at least one positive weight. -/
theorem one_le_pfEffectiveSampleSize_normalizeWeights {Np : ℕ} {wHat : Fin Np → ℝ}
    (hw_nn : ∀ i, 0 ≤ wHat i) (hw_pos : ∃ i, 0 < wHat i) :
    1 ≤ pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wHat) :=
  ProbabilityTheory.one_le_effectiveSampleSize_normalizeWeights hw_nn hw_pos

/-- Upper bound `pfEffectiveSampleSize (normalizeWeights wHat) ≤ Np` for nonnegative weights with
at least one positive weight. -/
theorem pfEffectiveSampleSize_normalizeWeights_le {Np : ℕ} {wHat : Fin Np → ℝ}
    (hw_nn : ∀ i, 0 ≤ wHat i) (hw_pos : ∃ i, 0 < wHat i) :
    pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wHat) ≤ (Np : ℝ) := by
  simpa [pfEffectiveSampleSize_def, Fintype.card_fin] using
    ProbabilityTheory.effectiveSampleSize_normalizeWeights_le_card hw_nn hw_pos

/-- When `0 < Np` and all unnormalized weights are equal and strictly positive, the normalized
effective sample size equals `Np`. -/
theorem pfEffectiveSampleSize_normalizeWeights_uniform {Np : ℕ} (hNp : 0 < Np)
    {wHat : Fin Np → ℝ} (hw_pos : ∀ i, 0 < wHat i) (hw_eq : ∀ i j, wHat i = wHat j) :
    pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wHat) = (Np : ℝ) := by
  let i₀ : Fin Np := ⟨0, hNp⟩
  have hNp_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  have hsum : ∑ l : Fin Np, wHat l = (Np : ℝ) * wHat i₀ := by
    rw [Finset.sum_congr rfl fun l _ ↦ hw_eq l i₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hnorm : ∀ i : Fin Np, ProbabilityTheory.normalizeWeights wHat i = (Np : ℝ)⁻¹ := fun i ↦ by
    rw [ProbabilityTheory.normalizeWeights_apply, hsum, hw_eq i i₀,
      div_mul_cancel_right₀ (hw_pos i₀).ne']
  rw [pfEffectiveSampleSize_apply]; simp_rw [hnorm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, ← mul_assoc,
    mul_inv_cancel₀ hNp_pos.ne', one_mul, inv_inv]

/-- Uniform positive weights never trigger particle filter resampling when `0 < Np`. -/
theorem not_pfResampleTriggered_uniform {Np : ℕ} (hNp : 0 < Np) {wHat : Fin Np → ℝ}
    (hw_pos : ∀ i, 0 < wHat i) (hw_eq : ∀ i j, wHat i = wHat j) :
    ¬ pfResampleTriggered wHat := by
  rw [pfResampleTriggered_iff, pfEffectiveSampleSize_normalizeWeights_uniform hNp hw_pos hw_eq]
  have hNp_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  linarith

/-- For `Np ≥ 3`, complete weight degeneracy onto a single particle triggers resampling. -/
theorem pfResampleTriggered_concentrated {Np : ℕ} (hNp : 3 ≤ Np) {wHat : Fin Np → ℝ}
    {i₀ : Fin Np} (hi₀ : 0 < wHat i₀) (hzero : ∀ i, i ≠ i₀ → wHat i = 0) :
    pfResampleTriggered wHat := by
  have hsum : ∑ l : Fin Np, wHat l = wHat i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hi ↦ hzero i hi) fun hmem ↦ absurd (Finset.mem_univ i₀) hmem
  have hnorm : ∀ i : Fin Np,
      ProbabilityTheory.normalizeWeights wHat i = if i = i₀ then 1 else 0 := fun i ↦ by
    rw [ProbabilityTheory.normalizeWeights_apply, hsum]
    by_cases hi : i = i₀
    · subst hi; simp [div_self hi₀.ne']
    · simp [hi, hzero i hi]
  have hsum_sq : ∑ i : Fin Np, ProbabilityTheory.normalizeWeights wHat i ^ 2 = 1 := by
    simp_rw [hnorm]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [pfResampleTriggered_iff, pfEffectiveSampleSize_apply, hsum_sq, inv_one]
  have h3 : (3 : ℝ) ≤ (Np : ℝ) := by exact_mod_cast hNp
  linarith

end ParticleFilterESS

/-! ### Section 3.3: Relative Prediction Error and Exponential Power Compounding -/

section RelativeErrorAndCompounding

/-- Relative $\ell_2$ prediction error $\|x - \hat{x}\|_2 / \|x\|_2$ on $\mathbb{R}^n$, totalized
to `0` when `x = 0`. -/
noncomputable def relativePredError {n : ℕ} (x xHat : Fin n → ℝ) : ℝ :=
  ‖toLp 2 (x - xHat)‖ / ‖toLp 2 x‖
/-- Definitional unfolding of `relativePredError`. -/
lemma relativePredError_def {n : ℕ} (x xHat : Fin n → ℝ) :
    relativePredError x xHat = ‖toLp 2 (x - xHat)‖ / ‖toLp 2 x‖ := rfl
/-- Nonnegativity of `relativePredError`. -/
theorem relativePredError_nonneg {n : ℕ} (x xHat : Fin n → ℝ) :
    0 ≤ relativePredError x xHat := div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- Exact zero relative error when $\hat{x} = x$. -/
@[simp] theorem relativePredError_self {n : ℕ} (x : Fin n → ℝ) :
    relativePredError x x = 0 := by simp [relativePredError_def]

/-- For nonzero true state `x ≠ 0`, `relativePredError x xHat = 0` iff `x = xHat`. -/
theorem relativePredError_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (xHat : Fin n → ℝ) :
    relativePredError x xHat = 0 ↔ x = xHat := by
  have hx_norm : ‖toLp 2 x‖ ≠ 0 := fun h0 ↦ hx <| by
    ext i; simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (norm_eq_zero.mp h0)
  rw [relativePredError_def, div_eq_zero_iff, or_iff_left hx_norm, norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp <|
    congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h, fun h ↦ by subst h; simp⟩

/-- Mean run relative prediction error $\frac{1}{T} \sum_{t=0}^{T-1}
\|x_t - \hat{x}_t\|_2 / \|x_t\|_2$. -/
noncomputable def meanRunRelError {n T : ℕ} (x xHat : Fin T → Fin n → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, relativePredError (x t) (xHat t)
/-- Definitional unfolding of `meanRunRelError`. -/
lemma meanRunRelError_def {n T : ℕ} (x xHat : Fin T → Fin n → ℝ) :
    meanRunRelError x xHat = (T : ℝ)⁻¹ * ∑ t : Fin T, relativePredError (x t) (xHat t) := rfl
/-- Division form of `meanRunRelError`. -/
lemma meanRunRelError_eq_sum_div {n T : ℕ} (x xHat : Fin T → Fin n → ℝ) :
    meanRunRelError x xHat = (∑ t : Fin T, relativePredError (x t) (xHat t)) / T := by
  rw [meanRunRelError_def, div_eq_inv_mul]
/-- Nonnegativity of `meanRunRelError`. -/
theorem meanRunRelError_nonneg {n T : ℕ} (x xHat : Fin T → Fin n → ℝ) :
    0 ≤ meanRunRelError x xHat :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ relativePredError_nonneg (x t) (xHat t))

/-- For `0 < T` and everywhere nonzero state trajectory `x`, `meanRunRelError x xHat = 0` iff
`x = xHat`. -/
theorem meanRunRelError_eq_zero_iff {n T : ℕ} (hT : 0 < T) {x : Fin T → Fin n → ℝ}
    (hx : ∀ t, x t ≠ 0) (xHat : Fin T → Fin n → ℝ) :
    meanRunRelError x xHat = 0 ↔ x = xHat := by
  rw [meanRunRelError_def, mul_eq_zero]
  have hTne : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT.ne')
  simp only [hTne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ relativePredError_nonneg (x t) (xHat t)]
  exact ⟨fun h ↦ funext fun t ↦ (relativePredError_eq_zero_iff (hx t) (xHat t)).mp
    (h t (Finset.mem_univ t)), by rintro rfl t _; exact relativePredError_self (x t)⟩

/-- Noncommutative algebraic telescoping identity for matrix powers over any ring `R`:
$A^p - B^p = \sum_{j=0}^{p-1} A^j (A - B) B^{p - 1 - j}$. -/
theorem pow_sub_pow_eq_sum {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R)
    (p : ℕ) :
    A ^ p - B ^ p = ∑ j : Fin p, A ^ j.1 * (A - B) * B ^ (p - 1 - j.1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_succ]
    have hrest : ∑ j : Fin p, A ^ j.succ.1 * (A - B) * B ^ (p + 1 - 1 - j.succ.1) =
        A * ∑ j : Fin p, A ^ j.1 * (A - B) * B ^ (p - 1 - j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : p + 1 - 1 - j.succ.1 = p - 1 - j.1 := by simp only [Fin.val_succ]; omega
      rw [hpow, Fin.val_succ, pow_succ']; simp only [Matrix.mul_assoc]
    rw [hrest, ← ih]
    simp only [Fin.val_zero, pow_zero, Matrix.one_mul, Nat.add_sub_cancel]
    calc A ^ (p + 1) - B ^ (p + 1)
        = (A * B ^ p - B * B ^ p) + (A * A ^ p - A * B ^ p) := by rw [pow_succ', pow_succ']; abel
      _ = (A - B) * B ^ p + A * (A ^ p - B ^ p) := by rw [Matrix.sub_mul, Matrix.mul_sub]

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator

private lemma norm_pow_le_pow_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.cstar_norm_def]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (1 : Matrix (Fin n) (Fin n) ℝ)).opNorm_le_bound zero_le_one fun x ↦ by simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul (A ^ k) A).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

/-- Exponential-compounding $\ell_2$ operator norm bound for matrix power differences:
$\|A^p - B^p\|_{\mathrm{op}} \le p \, (\max \|A\|_{\mathrm{op}} \|B\|_{\mathrm{op}})^{p-1}
\|A - B\|_{\mathrm{op}}$ for all $p \in \mathbb{N}$. -/
theorem norm_pow_sub_pow_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    ‖A ^ p - B ^ p‖ ≤ (p : ℝ) * (max ‖A‖ ‖B‖) ^ (p - 1) * ‖A - B‖ := by
  rcases p with _ | p
  · simp
  · set M : ℝ := max ‖A‖ ‖B‖
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg A) (le_max_left _ _)
    rw [pow_sub_pow_eq_sum]
    calc ‖∑ j : Fin (p + 1), A ^ j.1 * (A - B) * B ^ (p + 1 - 1 - j.1)‖
        ≤ ∑ j : Fin (p + 1), ‖A ^ j.1 * (A - B) * B ^ (p + 1 - 1 - j.1)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (p + 1), M ^ p * ‖A - B‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hexp : j.1 + (p + 1 - 1 - j.1) = p := by omega
            calc ‖A ^ j.1 * (A - B) * B ^ (p + 1 - 1 - j.1)‖
                ≤ ‖A ^ j.1 * (A - B)‖ * ‖B ^ (p + 1 - 1 - j.1)‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖A ^ j.1‖ * ‖A - B‖) * ‖B ^ (p + 1 - 1 - j.1)‖ :=
                    mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
              _ ≤ (‖A‖ ^ j.1 * ‖A - B‖) * ‖B‖ ^ (p + 1 - 1 - j.1) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_pow_le_pow_norm A j.1)
                      (norm_nonneg _)) (norm_pow_le_pow_norm B _) (norm_nonneg _)
                      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
              _ ≤ (M ^ j.1 * ‖A - B‖) * M ^ (p + 1 - 1 - j.1) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) (norm_nonneg _))
                      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
                      (pow_nonneg (norm_nonneg _) _)
                      (mul_nonneg (pow_nonneg hM_nn _) (norm_nonneg _))
              _ = M ^ (j.1 + (p + 1 - 1 - j.1)) * ‖A - B‖ := by rw [pow_add]; ring
              _ = M ^ p * ‖A - B‖ := by rw [hexp]
      _ = ((p + 1 : ℕ) : ℝ) * M ^ (p + 1 - 1) * ‖A - B‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Multi-step forecast error compounding bound in Euclidean space:
$\|(A^p - B^p)x\|_2 \le p \, (\max \|A\|_{\mathrm{op}} \|B\|_{\mathrm{op}})^{p-1}
\|A - B\|_{\mathrm{op}} \|x\|_2$ for all $p \in \mathbb{N}$ (vanishing at $p = 0$ and scaling
exponentially in $p$ for $1 \le p$, explaining 50-step forecast blowup in Section 3.3). -/
theorem norm_pow_mulVec_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    ‖(A ^ p - B ^ p).toEuclideanLin x‖ ≤
      (p : ℝ) * (max ‖A‖ ‖B‖) ^ (p - 1) * ‖A - B‖ * ‖x‖ := by
  have hop : ‖(A ^ p - B ^ p).toEuclideanLin x‖ ≤ ‖A ^ p - B ^ p‖ * ‖x‖ := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ p - B ^ p)).le_opNorm x
  exact hop.trans (mul_le_mul_of_nonneg_right (norm_pow_sub_pow_le A B p) (norm_nonneg x))

end L2OperatorBounds

end RelativeErrorAndCompounding

/-! ### Section 4.1–4.3: ILI Preprocessing, Gaussian KDE, Median, and Silverman Bandwidth -/

section ILIDemographicsAndPreprocessing

/-- Canonical indexing equivalence between the `4` age groups × `10` HHS regions and `Fin 40`. -/
def iliStrataEquiv : Fin 4 × Fin 10 ≃ Fin 40 := finProdFinEquiv
/-- Definitional unfolding of `iliStrataEquiv`. -/
lemma iliStrataEquiv_def : iliStrataEquiv = finProdFinEquiv := rfl
/-- Forward evaluation of `iliStrataEquiv`. -/
@[simp, grind =] lemma iliStrataEquiv_apply (p : Fin 4 × Fin 10) :
    iliStrataEquiv p = finProdFinEquiv p := rfl
/-- Inverse evaluation of `iliStrataEquiv`. -/
@[simp, grind =] lemma iliStrataEquiv_symm_apply (k : Fin 40) :
    iliStrataEquiv.symm k = finProdFinEquiv.symm k := rfl

/-- Linear interpolation $(1 - t) a + t b$ for weekly census demographic interpolation
(Section 4.1, line 745). -/
def linearInterp (a b t : ℝ) : ℝ := (1 - t) * a + t * b
/-- Definitional unfolding of `linearInterp`. -/
lemma linearInterp_def (a b t : ℝ) : linearInterp a b t = (1 - t) * a + t * b := rfl
/-- Pointwise evaluation of `linearInterp`. -/
@[simp, grind =] lemma linearInterp_apply (a b t : ℝ) :
    linearInterp a b t = (1 - t) * a + t * b := rfl
/-- Endpoint evaluation `linearInterp a b 0 = a`. -/
theorem linearInterp_zero (a b : ℝ) : linearInterp a b 0 = a := by simp [linearInterp_apply]
/-- Endpoint evaluation `linearInterp a b 1 = b`. -/
theorem linearInterp_one (a b : ℝ) : linearInterp a b 1 = b := by simp [linearInterp_apply]
/-- Convex lower bound `min a b ≤ linearInterp a b t` for `t ∈ [0, 1]`. -/
theorem min_le_linearInterp {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ linearInterp a b t := by
  rw [linearInterp_apply]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  nlinarith [min_le_left a b, min_le_right a b]
/-- Convex upper bound `linearInterp a b t ≤ max a b` for `t ∈ [0, 1]`. -/
theorem linearInterp_le_max {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    linearInterp a b t ≤ max a b := by
  rw [linearInterp_apply]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  nlinarith [le_max_left a b, le_max_right a b]
/-- Convex interval preservation `linearInterp a b t ∈ [min a b, max a b]` for `t ∈ [0, 1]`. -/
theorem linearInterp_mem_Icc {a b t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    linearInterp a b t ∈ Set.Icc (min a b) (max a b) :=
  ⟨min_le_linearInterp ht.1 ht.2, linearInterp_le_max ht.1 ht.2⟩
/-- Nonnegativity preservation of `linearInterp` on `[0, 1]` for nonnegative endpoints. -/
theorem linearInterp_nonneg {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Set.Icc 0 1) :
    0 ≤ linearInterp a b t := (le_min ha hb).trans (min_le_linearInterp ht.1 ht.2)

/-- Proportional demographic allocation $\frac{p_i}{\sum_j p_j} C_{\mathrm{tot}}$ distributing
a region's total GP consultations across `k` age brackets (Section 4.1, line 745). -/
noncomputable def allocRegionalConsultations {k : ℕ} (pop : Fin k → ℝ) (totalConsults : ℝ)
    (i : Fin k) : ℝ := (pop i / ∑ j : Fin k, pop j) * totalConsults
/-- Definitional unfolding of `allocRegionalConsultations`. -/
lemma allocRegionalConsultations_def {k : ℕ} (pop : Fin k → ℝ) (totalConsults : ℝ) :
    allocRegionalConsultations pop totalConsults =
      fun i ↦ (pop i / ∑ j : Fin k, pop j) * totalConsults := rfl
/-- Pointwise evaluation of `allocRegionalConsultations`. -/
@[simp, grind =] lemma allocRegionalConsultations_apply {k : ℕ} (pop : Fin k → ℝ)
    (totalConsults : ℝ) (i : Fin k) :
    allocRegionalConsultations pop totalConsults i =
      (pop i / ∑ j : Fin k, pop j) * totalConsults := rfl
/-- Mass conservation: when total regional population `∑ j, pop j` is nonzero, allocated
consultations sum back to `totalConsults`. -/
theorem sum_allocRegionalConsultations {k : ℕ} {pop : Fin k → ℝ}
    (hpop : ∑ j : Fin k, pop j ≠ 0) (totalConsults : ℝ) :
    ∑ i : Fin k, allocRegionalConsultations pop totalConsults i = totalConsults := by
  simp only [allocRegionalConsultations_apply, ← Finset.sum_mul, ← Finset.sum_div,
    div_self hpop, one_mul]
/-- Nonnegativity of `allocRegionalConsultations` for nonnegative inputs. -/
theorem allocRegionalConsultations_nonneg {k : ℕ} {pop : Fin k → ℝ} (hpop : ∀ j, 0 ≤ pop j)
    {totalConsults : ℝ} (htot : 0 ≤ totalConsults) (i : Fin k) :
    0 ≤ allocRegionalConsultations pop totalConsults i :=
  mul_nonneg (div_nonneg (hpop i) (Finset.sum_nonneg fun j _ ↦ hpop j)) htot

/-- Centered log-shifted ILI vector `ProbabilityTheory.centerVec (iliLogShift x)` (Section 4.2,
lines 749–756). -/
noncomputable def iliCenteredLogShift {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ProbabilityTheory.centerVec (iliLogShift x) i
/-- Definitional unfolding of `iliCenteredLogShift`. -/
lemma iliCenteredLogShift_def {d : ℕ} (x : Fin d → ℝ) :
    iliCenteredLogShift x = ProbabilityTheory.centerVec (iliLogShift x) := rfl
/-- Pointwise evaluation of `iliCenteredLogShift x i`. -/
@[simp, grind =] lemma iliCenteredLogShift_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    iliCenteredLogShift x i = ProbabilityTheory.centerVec (iliLogShift x) i := rfl
/-- The centered log-shifted ILI coordinates sum unconditionally to zero. -/
theorem sum_iliCenteredLogShift {d : ℕ} (x : Fin d → ℝ) :
    ∑ i : Fin d, iliCenteredLogShift x i = 0 := ProbabilityTheory.sum_centerVec (iliLogShift x)
/-- The sample mean of `iliCenteredLogShift x` vanishes unconditionally. -/
theorem sampleMean_iliCenteredLogShift {d : ℕ} (x : Fin d → ℝ) :
    ProbabilityTheory.sampleMean (iliCenteredLogShift x) = 0 :=
  ProbabilityTheory.sampleMean_centerVec (iliLogShift x)
/-- Specialization of centered log-shift zero-sum and zero-mean properties to `d = 40`. -/
theorem iliCenteredLogShift_fin40 (x : Fin 40 → ℝ) :
    (∑ i : Fin 40, iliCenteredLogShift x i = 0) ∧
      ProbabilityTheory.sampleMean (iliCenteredLogShift x) = 0 :=
  ⟨sum_iliCenteredLogShift x, sampleMean_iliCenteredLogShift x⟩

end ILIDemographicsAndPreprocessing

section GaussianKDEAndMedian

/-- Standard Gaussian smoothing kernel $K(u) = (2\pi)^{-1/2} \exp(-u^2 / 2)$. -/
noncomputable def gaussianDensityKernel (u : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 u
/-- Definitional unfolding of `gaussianDensityKernel`. -/
lemma gaussianDensityKernel_def :
    gaussianDensityKernel = ProbabilityTheory.gaussianPDFReal 0 1 := rfl
/-- Pointwise evaluation of `gaussianDensityKernel`. -/
@[simp, grind =] lemma gaussianDensityKernel_apply (u : ℝ) :
    gaussianDensityKernel u = ProbabilityTheory.gaussianPDFReal 0 1 u := rfl
/-- Explicit exponential formula `gaussianDensityKernel u = (√(2 * π))⁻¹ * exp (-u ^ 2 / 2)`. -/
lemma gaussianDensityKernel_eq (u : ℝ) :
    gaussianDensityKernel u = (√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  simp [gaussianDensityKernel_apply, ProbabilityTheory.gaussianPDFReal_def]
/-- Even symmetry `gaussianDensityKernel (-u) = gaussianDensityKernel u`. -/
theorem gaussianDensityKernel_neg (u : ℝ) :
    gaussianDensityKernel (-u) = gaussianDensityKernel u := by
  rw [gaussianDensityKernel_eq, gaussianDensityKernel_eq]; ring_nf
/-- Strict positivity of `gaussianDensityKernel` on all of $\mathbb{R}$. -/
theorem gaussianDensityKernel_pos (u : ℝ) : 0 < gaussianDensityKernel u :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero
/-- Continuity of `gaussianDensityKernel` on $\mathbb{R}$. -/
theorem continuous_gaussianDensityKernel : Continuous gaussianDensityKernel := by
  rw [show gaussianDensityKernel = fun u ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) from
    funext gaussianDensityKernel_eq]
  fun_prop
/-- Borel measurability of `gaussianDensityKernel`. -/
@[fun_prop] theorem measurable_gaussianDensityKernel : Measurable gaussianDensityKernel :=
  continuous_gaussianDensityKernel.measurable
/-- `gaussianDensityKernel` is a probability density kernel (`IsDensityKernel`). -/
theorem isDensityKernel_gaussianDensityKernel :
    ProbabilityTheory.IsDensityKernel gaussianDensityKernel :=
  ⟨ProbabilityTheory.integrable_gaussianPDFReal 0 1,
    fun u ↦ (gaussianDensityKernel_pos u).le,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- `gaussianDensityKernel` is a second-order smoothing kernel (`IsSecondOrderKernel`). -/
theorem isSecondOrderKernel_gaussianDensityKernel :
    ProbabilityTheory.IsSecondOrderKernel gaussianDensityKernel := by
  have hK := isDensityKernel_gaussianDensityKernel
  have h_exp4 : Integrable (fun u : ℝ ↦ (4 * (√(2 * Real.pi))⁻¹) * Real.exp (-(1 / 4) * u ^ 2))
      volume := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hK2 : Integrable (fun u : ℝ ↦ u ^ 2 * gaussianDensityKernel u) volume := by
    refine h_exp4.mono'
      ((continuous_pow 2 |>.mul continuous_gaussianDensityKernel).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (hK.nonneg u)), gaussianDensityKernel_eq]
    have hexp_bound : u ^ 2 ≤ 4 * Real.exp (u ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (u ^ 2 / 4)]
    have hexp_split : Real.exp (-u ^ 2 / 2) =
        Real.exp (-(u ^ 2 / 4)) * Real.exp (-(1 / 4) * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : Real.exp (u ^ 2 / 4) * Real.exp (-(u ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc u ^ 2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
        = (√(2 * Real.pi))⁻¹ * (u ^ 2 * Real.exp (-(u ^ 2 / 4))) * Real.exp (-(1 / 4) * u ^ 2) :=
          by rw [hexp_split]; ring
      _ ≤ (√(2 * Real.pi))⁻¹ * (4 * Real.exp (u ^ 2 / 4) * Real.exp (-(u ^ 2 / 4))) *
            Real.exp (-(1 / 4) * u ^ 2) := by gcongr
      _ = 4 * (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * u ^ 2) := by
          rw [mul_assoc 4, hcancel, mul_one]; ring
  have hK1 : Integrable (fun u : ℝ ↦ u * gaussianDensityKernel u) volume := by
    refine (hK.integrable.add hK2).mono'
      ((continuous_id.mul continuous_gaussianDensityKernel).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg u)]
    have habs : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1 / 2)]
    simpa [one_add_mul] using mul_le_mul_of_nonneg_right habs (hK.nonneg u)
  exact ProbabilityTheory.isSecondOrderKernel_of_even gaussianDensityKernel_neg
    hK.integrable hK.integral_eq_one hK1 hK2

/-- Strict positivity of the Gaussian kernel second moment $\int u^2 K(u)\,\mathrm{d}u > 0$. -/
theorem integral_sq_mul_gaussianDensityKernel_pos :
    0 < ∫ u : ℝ, u ^ 2 * gaussianDensityKernel u :=
  isDensityKernel_gaussianDensityKernel.integral_sq_mul_pos
    isSecondOrderKernel_gaussianDensityKernel.integrable_sq_mul

/-- Historical baseline Gaussian KDE constructed from historical same-week ILI values `hist`
and bandwidth `h` (Section 4.3, line 802). -/
noncomputable def iliHistoricalBaselineKDE {K : ℕ} (h : ℝ) (hist : Fin K → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.parzenRosenblattKDE gaussianDensityKernel h hist t
/-- Definitional unfolding of `iliHistoricalBaselineKDE`. -/
lemma iliHistoricalBaselineKDE_def {K : ℕ} (h : ℝ) (hist : Fin K → ℝ) :
    iliHistoricalBaselineKDE h hist =
      ProbabilityTheory.parzenRosenblattKDE gaussianDensityKernel h hist := rfl
/-- Pointwise evaluation of `iliHistoricalBaselineKDE`. -/
@[simp, grind =] lemma iliHistoricalBaselineKDE_apply {K : ℕ} (h : ℝ) (hist : Fin K → ℝ)
    (t : ℝ) : iliHistoricalBaselineKDE h hist t =
      ProbabilityTheory.parzenRosenblattKDE gaussianDensityKernel h hist t := rfl
/-- Nonnegativity of `iliHistoricalBaselineKDE` for `0 < h`. -/
theorem iliHistoricalBaselineKDE_nonneg {K : ℕ} {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ)
    (t : ℝ) : 0 ≤ iliHistoricalBaselineKDE h hist t :=
  ProbabilityTheory.parzenRosenblattKDE_nonneg isDensityKernel_gaussianDensityKernel hh hist t
/-- Strict positivity of `iliHistoricalBaselineKDE` for `[NeZero K]` and `0 < h`. -/
theorem iliHistoricalBaselineKDE_pos {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ)
    (t : ℝ) : 0 < iliHistoricalBaselineKDE h hist t := by
  rw [iliHistoricalBaselineKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K)))
    (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
  rw [ProbabilityTheory.scaledKernel_apply]
  exact mul_pos (inv_pos.mpr hh) (gaussianDensityKernel_pos _)
/-- Continuity of `iliHistoricalBaselineKDE h hist` in `t`. -/
theorem continuous_iliHistoricalBaselineKDE {K : ℕ} (h : ℝ) (hist : Fin K → ℝ) :
    Continuous (iliHistoricalBaselineKDE h hist) := by
  have hfun : iliHistoricalBaselineKDE h hist =
      fun t ↦ ((Fintype.card (Fin K) : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin K, h⁻¹ * gaussianDensityKernel ((t - hist i) / h) := by
    ext t; simp [iliHistoricalBaselineKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply,
      ProbabilityTheory.scaledKernel_apply]
  rw [hfun]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_gaussianDensityKernel.comp
      ((continuous_id.sub continuous_const).div_const h)))
/-- Lebesgue integrability of `iliHistoricalBaselineKDE h hist` for `0 < h`. -/
theorem integrable_iliHistoricalBaselineKDE {K : ℕ} {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ) :
    Integrable (iliHistoricalBaselineKDE h hist) volume :=
  ProbabilityTheory.integrable_parzenRosenblattKDE
    isDensityKernel_gaussianDensityKernel.integrable hh hist
/-- Unit total integral $\int_{\mathbb{R}} \hat{f}_h(\mathrm{hist}; t)\,\mathrm{d}t = 1$ for
`[NeZero K]` and `0 < h`. -/
theorem integral_iliHistoricalBaselineKDE_eq_one {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h)
    (hist : Fin K → ℝ) : ∫ t : ℝ, iliHistoricalBaselineKDE h hist t = 1 :=
  isDensityKernel_gaussianDensityKernel.integral_parzenRosenblattKDE_eq_one hh hist
/-- `iliHistoricalBaselineKDE h hist` is a probability density kernel (`[NeZero K]`, `0 < h`). -/
theorem isDensityKernel_iliHistoricalBaselineKDE {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h)
    (hist : Fin K → ℝ) : ProbabilityTheory.IsDensityKernel (iliHistoricalBaselineKDE h hist) :=
  isDensityKernel_gaussianDensityKernel.isDensityKernel_parzenRosenblattKDE hh hist
/-- Weighting Lebesgue measure by `iliHistoricalBaselineKDE h hist` yields a Borel probability
measure (`[NeZero K]`, `0 < h`). -/
theorem isProbabilityMeasure_withDensity_iliHistoricalBaselineKDE {K : ℕ} [NeZero K] {h : ℝ}
    (hh : 0 < h) (hist : Fin K → ℝ) :
    IsProbabilityMeasure
      (volume.withDensity fun t ↦ ENNReal.ofReal (iliHistoricalBaselineKDE h hist t)) :=
  isDensityKernel_gaussianDensityKernel.isProbabilityMeasure_withDensity_parzenRosenblattKDE hh hist

/-- Cumulative distribution function $\int_{-\infty}^u \hat{f}_{K, h}(x; t)\,\mathrm{d}t$ of
the Parzen–Rosenblatt KDE. -/
noncomputable def kdeCDF {κ : Type*} [Fintype κ] (K_ker : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) (u : ℝ) :
    ℝ := ∫ t in Set.Iic u, ProbabilityTheory.parzenRosenblattKDE K_ker h x t
/-- Definitional unfolding of `kdeCDF`. -/
lemma kdeCDF_def {κ : Type*} [Fintype κ] (K_ker : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) :
    kdeCDF K_ker h x =
      fun u ↦ ∫ t in Set.Iic u, ProbabilityTheory.parzenRosenblattKDE K_ker h x t := rfl
/-- Pointwise evaluation of `kdeCDF`. -/
@[simp, grind =] lemma kdeCDF_apply {κ : Type*} [Fintype κ] (K_ker : ℝ → ℝ) (h : ℝ) (x : κ → ℝ)
    (u : ℝ) : kdeCDF K_ker h x u =
      ∫ t in Set.Iic u, ProbabilityTheory.parzenRosenblattKDE K_ker h x t := rfl
/-- Nonnegativity of `kdeCDF` for any probability density kernel `K_ker` and `0 < h`. -/
theorem kdeCDF_nonneg {κ : Type*} [Fintype κ] {K_ker : ℝ → ℝ}
    (hK : ProbabilityTheory.IsDensityKernel K_ker) {h : ℝ} (hh : 0 < h) (x : κ → ℝ) (u : ℝ) :
    0 ≤ kdeCDF K_ker h x u :=
  setIntegral_nonneg measurableSet_Iic fun t _ ↦
    ProbabilityTheory.parzenRosenblattKDE_nonneg hK hh x t
/-- Upper bound `kdeCDF K_ker h x u ≤ 1` (`IsDensityKernel K_ker`, `[Nonempty κ]`, `0 < h`). -/
theorem kdeCDF_le_one {κ : Type*} [Fintype κ] [Nonempty κ] {K_ker : ℝ → ℝ}
    (hK : ProbabilityTheory.IsDensityKernel K_ker) {h : ℝ} (hh : 0 < h) (x : κ → ℝ) (u : ℝ) :
    kdeCDF K_ker h x u ≤ 1 := by
  rw [kdeCDF_apply, ← hK.integral_parzenRosenblattKDE_eq_one hh x]
  exact setIntegral_le_integral
    (ProbabilityTheory.integrable_parzenRosenblattKDE hK.integrable hh x)
    (ae_of_all _ fun t ↦ ProbabilityTheory.parzenRosenblattKDE_nonneg hK hh x t)
/-- Monotonicity of `kdeCDF` for any probability density kernel `K_ker` and `0 < h`. -/
theorem monotone_kdeCDF {κ : Type*} [Fintype κ] {K_ker : ℝ → ℝ}
    (hK : ProbabilityTheory.IsDensityKernel K_ker) {h : ℝ} (hh : 0 < h) (x : κ → ℝ) :
    Monotone (kdeCDF K_ker h x) := fun _ _ hab ↦ by
  rw [kdeCDF_apply, kdeCDF_apply]
  exact setIntegral_mono_set
    (ProbabilityTheory.integrable_parzenRosenblattKDE hK.integrable hh x).integrableOn
    (ae_of_all _ fun t ↦ ProbabilityTheory.parzenRosenblattKDE_nonneg hK hh x t)
    (Set.Iic_subset_Iic.mpr hab).eventuallySubset

/-- Continuity of the Gaussian historical baseline KDE cumulative distribution function. -/
theorem continuous_kdeCDF_gaussian {K : ℕ} {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ) :
    Continuous (kdeCDF gaussianDensityKernel h hist) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  have hco :=
    (integrable_iliHistoricalBaselineKDE hh hist).integrableOn
      (s := Set.Iic (u₀ + 1)).continuousOn_Iic_primitive_Iic
  have hco' : ContinuousOn (kdeCDF gaussianDensityKernel h hist) (Set.Iic (u₀ + 1)) := by
    simpa [kdeCDF_def, iliHistoricalBaselineKDE_def] using hco
  exact (hco'.continuousWithinAt (Set.mem_Iic.mpr (by linarith))).continuousAt
    (Iic_mem_nhds (by linarith))

/-- Strict monotonicity of the Gaussian KDE CDF (`[NeZero K]`, `0 < h`). -/
theorem strictMono_kdeCDF_gaussian {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ) :
    StrictMono (kdeCDF gaussianDensityKernel h hist) := by
  intro a b hab
  have hf_int := integrable_iliHistoricalBaselineKDE hh hist
  have hsplit : kdeCDF gaussianDensityKernel h hist b =
      kdeCDF gaussianDensityKernel h hist a +
        ∫ t in Set.Ioc a b, iliHistoricalBaselineKDE h hist t := by
    rw [kdeCDF_apply, kdeCDF_apply, ← Set.Iic_union_Ioc_eq_Iic hab.le]
    exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf_int.integrableOn hf_int.integrableOn
  have hpos : 0 < ∫ t in Set.Ioc a b, iliHistoricalBaselineKDE h hist t := by
    rw [← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_pos hab
      (continuous_iliHistoricalBaselineKDE h hist).continuousOn
      (fun t _ ↦ (iliHistoricalBaselineKDE_pos hh hist t).le)
      ⟨(a + b) / 2, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩,
        iliHistoricalBaselineKDE_pos hh hist _⟩
  linarith

/-- Lower tail limit $\lim_{u \to -\infty} F_{\mathrm{KDE}}(u) = 0$. -/
theorem tendsto_kdeCDF_gaussian_atBot_zero {K : ℕ} {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ) :
    Tendsto (kdeCDF gaussianDensityKernel h hist) atBot (𝓝 0) := by
  let f := iliHistoricalBaselineKDE h hist
  have hf_int : Integrable f volume := integrable_iliHistoricalBaselineKDE hh hist
  have h_eq : kdeCDF gaussianDensityKernel h hist = fun u ↦ ∫ t : ℝ, (Set.Iic u).indicator f t :=
    funext fun u ↦ by rw [kdeCDF_apply, ← integral_indicator measurableSet_Iic]; rfl
  rw [h_eq]
  have hlim : Tendsto (fun u : ℝ ↦ ∫ t : ℝ, (Set.Iic u).indicator f t) atBot
      (𝓝 (∫ _t : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
      (Eventually.of_forall fun u ↦
        ((continuous_iliHistoricalBaselineKDE h hist).measurable.indicator
          measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ae_of_all _ fun t ↦ by by_cases ht : t ≤ u <;> simp [ht])
      hf_int.norm (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_lt_atBot t] with u hu
        exact (Set.indicator_of_notMem (not_le_of_gt hu) f).symm)
  simpa using hlim

/-- Upper tail limit $\lim_{u \to +\infty} F_{\mathrm{KDE}}(u) = 1$ (`[NeZero K]`, `0 < h`). -/
theorem tendsto_kdeCDF_gaussian_atTop_one {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h)
    (hist : Fin K → ℝ) : Tendsto (kdeCDF gaussianDensityKernel h hist) atTop (𝓝 1) := by
  let f := iliHistoricalBaselineKDE h hist
  have hf_int : Integrable f volume := integrable_iliHistoricalBaselineKDE hh hist
  have h_eq : kdeCDF gaussianDensityKernel h hist = fun u ↦ ∫ t : ℝ, (Set.Iic u).indicator f t :=
    funext fun u ↦ by rw [kdeCDF_apply, ← integral_indicator measurableSet_Iic]; rfl
  rw [h_eq, ← integral_iliHistoricalBaselineKDE_eq_one hh hist]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (Eventually.of_forall fun u ↦
      ((continuous_iliHistoricalBaselineKDE h hist).measurable.indicator
        measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ae_of_all _ fun t ↦ by by_cases ht : t ≤ u <;> simp [ht])
    hf_int.norm (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop t] with u hu
      exact (Set.indicator_of_mem hu f).symm)

/-- Existence and uniqueness of the median of the Gaussian historical baseline KDE for `[NeZero K]`
and `0 < h`. -/
theorem existsUnique_kdeMedian_gaussian {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h)
    (hist : Fin K → ℝ) :
    ∃! m : ℝ, kdeCDF gaussianDensityKernel h hist m = 1 / 2 := by
  let F := kdeCDF gaussianDensityKernel h hist
  have hmono : StrictMono F := strictMono_kdeCDF_gaussian hh hist
  obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_kdeCDF_gaussian_atBot_zero hh hist)).2
    (1 / 2) (by norm_num)).exists
  obtain ⟨b, hb⟩ := ((tendsto_order.1 (tendsto_kdeCDF_gaussian_atTop_one hh hist)).1
    (1 / 2) (by norm_num)).exists
  have hab : a ≤ b := by
    by_contra hba
    have hle : F b ≤ F a := hmono.monotone (le_of_not_ge hba)
    linarith
  obtain ⟨m, _, hm⟩ := intermediate_value_Icc hab (continuous_kdeCDF_gaussian hh hist).continuousOn
    (Set.mem_Icc.mpr ⟨ha.le, hb.le⟩)
  exact ⟨m, hm, fun m' hm' ↦ hmono.injective (hm'.trans hm.symm)⟩

/-- Sample median of a nonempty finite historical ILI sample `hist : Fin K → ℝ`. -/
noncomputable def iliSampleMedian {K : ℕ} [NeZero K] (hist : Fin K → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian hist
/-- Definitional unfolding of `iliSampleMedian`. -/
lemma iliSampleMedian_def {K : ℕ} [NeZero K] (hist : Fin K → ℝ) :
    iliSampleMedian hist = ProbabilityTheory.centralSampleMedian hist := rfl
/-- Constant historical samples have sample median equal to their constant value. -/
@[simp] theorem iliSampleMedian_const {K : ℕ} [NeZero K] (c : ℝ) :
    iliSampleMedian (fun _ : Fin K ↦ c) = c := ProbabilityTheory.centralSampleMedian_const c
/-- If every historical observation is strictly positive, `iliSampleMedian hist` is positive. -/
theorem iliSampleMedian_pos_of_forall_pos {K : ℕ} [NeZero K] {hist : Fin K → ℝ}
    (hpos : ∀ i, 0 < hist i) : 0 < iliSampleMedian hist :=
  ProbabilityTheory.centralSampleMedian_pos_of_forall_pos hpos
/-- If every historical observation is nonnegative, `iliSampleMedian hist` is nonnegative. -/
theorem iliSampleMedian_nonneg_of_forall_nonneg {K : ℕ} [NeZero K] {hist : Fin K → ℝ}
    (hnn : ∀ i, 0 ≤ hist i) : 0 ≤ iliSampleMedian hist :=
  ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg hnn

/-- Unique median of the Gaussian historical baseline KDE for `[NeZero K]` and `0 < h`
(Section 4.3, line 802). -/
noncomputable def kdeMedian {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ) : ℝ :=
  Classical.choose (existsUnique_kdeMedian_gaussian hh hist).exists
/-- Defining specification of `kdeMedian`: `kdeCDF gaussianDensityKernel h hist (kdeMedian hh hist)
= 1 / 2`. -/
theorem kdeMedian_spec {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ) :
    kdeCDF gaussianDensityKernel h hist (kdeMedian hh hist) = 1 / 2 :=
  Classical.choose_spec (existsUnique_kdeMedian_gaussian hh hist).exists
/-- Uniqueness characterization of `kdeMedian`. -/
theorem kdeMedian_eq {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h) (hist : Fin K → ℝ) {m : ℝ}
    (hm : kdeCDF gaussianDensityKernel h hist m = 1 / 2) : kdeMedian hh hist = m :=
  (existsUnique_kdeMedian_gaussian hh hist).unique (kdeMedian_spec hh hist) hm

private lemma integral_Iic_gaussianDensityKernel_zero :
    ∫ v in Set.Iic (0 : ℝ), gaussianDensityKernel v = 1 / 2 := by
  let K := gaussianDensityKernel
  have hK_int : Integrable K volume := isDensityKernel_gaussianDensityKernel.integrable
  have hIci_eq_Iic : ∫ v in Set.Ici (0 : ℝ), K v = ∫ v in Set.Iic (0 : ℝ), K v := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
      ← integral_neg_eq_self ((Set.Ici (0 : ℝ)).indicator K) volume]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    change (Set.Ici (0 : ℝ)).indicator K (-v) = (Set.Iic (0 : ℝ)).indicator K v
    by_cases hv : v ≤ 0
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (neg_nonneg.mpr hv)),
        Set.indicator_of_mem (Set.mem_Iic.mpr hv)]
      exact gaussianDensityKernel_neg v
    · rw [Set.indicator_of_notMem (by simpa using (by linarith : ¬ 0 ≤ -v)),
        Set.indicator_of_notMem (by simpa using hv)]
  have huniv : ∫ v : ℝ, K v =
      (∫ v in Set.Iic (0 : ℝ), K v) + ∫ v in Set.Ioi (0 : ℝ), K v := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hK_int.integrableOn hK_int.integrableOn]
  rw [isDensityKernel_gaussianDensityKernel.integral_eq_one, ← integral_Ici_eq_integral_Ioi,
    hIci_eq_Iic] at huniv
  linarith

private lemma integral_Iic_scaledGaussian_lt_half {h a x : ℝ} (hh : 0 < h) (hax : a < x) :
    ∫ t in Set.Iic a, ProbabilityTheory.scaledKernel gaussianDensityKernel h (t - x) < 1 / 2 := by
  let K := gaussianDensityKernel
  have hshift : ∫ t in Set.Iic a, K ((t - x) / h) = ∫ u in Set.Iic (a - x), K (u / h) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self ((Set.Iic a).indicator fun t ↦ K ((t - x) / h)) x]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    change (Set.Iic a).indicator (fun t ↦ K ((t - x) / h)) (u + x) =
      (Set.Iic (a - x)).indicator (fun u ↦ K (u / h)) u
    by_cases hu : u ≤ a - x
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (by linarith)),
        Set.indicator_of_mem (Set.mem_Iic.mpr hu)]
      simp [add_sub_cancel_right]
    · rw [Set.indicator_of_notMem (by simpa using (by linarith : ¬ u + x ≤ a)),
        Set.indicator_of_notMem (by simpa using hu)]
  have hscale : h⁻¹ * ∫ u in Set.Iic (a - x), K (u / h) =
      ∫ v in Set.Iic ((a - x) / h), K v := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    have hcomp : (fun u ↦ (Set.Iic (a - x)).indicator (fun u ↦ K (u / h)) u) =
        fun u ↦ ((Set.Iic ((a - x) / h)).indicator K) (u / h) := funext fun u ↦ by
      by_cases hu : u ≤ a - x
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hu),
          Set.indicator_of_mem (Set.mem_Iic.mpr (div_le_div_of_nonneg_right hu hh.le))]
      · have huv : ¬ u / h ≤ (a - x) / h := fun hle ↦ hu ((div_le_div_iff_of_pos_right hh).mp hle)
        rw [Set.indicator_of_notMem (by simpa using hu),
          Set.indicator_of_notMem (by simpa using huv)]
    rw [hcomp, Measure.integral_comp_div ((Set.Iic ((a - x) / h)).indicator K) h, abs_of_pos hh,
      smul_eq_mul, inv_mul_cancel_left₀ hh.ne']
  have hterm : ∫ t in Set.Iic a, ProbabilityTheory.scaledKernel K h (t - x) =
      ∫ v in Set.Iic ((a - x) / h), K v := by
    simp only [ProbabilityTheory.scaledKernel_apply]; rw [integral_const_mul, hshift, hscale]
  have hlt0 : (a - x) / h < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hax) hh
  have hK_int : Integrable K volume := isDensityKernel_gaussianDensityKernel.integrable
  have hsplit : ∫ v in Set.Iic (0 : ℝ), K v =
      (∫ v in Set.Iic ((a - x) / h), K v) + ∫ v in Set.Ioc ((a - x) / h) 0, K v := by
    rw [← Set.Iic_union_Ioc_eq_Iic hlt0.le]
    exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hK_int.integrableOn hK_int.integrableOn
  have hpos : 0 < ∫ v in Set.Ioc ((a - x) / h) 0, K v := by
    rw [← intervalIntegral.integral_of_le hlt0.le]
    exact intervalIntegral.integral_pos hlt0 continuous_gaussianDensityKernel.continuousOn
      (fun v _ ↦ (gaussianDensityKernel_pos v).le)
      ⟨(a - x) / h / 2, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, gaussianDensityKernel_pos _⟩
  rw [hterm]; linarith [integral_Iic_gaussianDensityKernel_zero]

/-- If every historical observation lies strictly above `a`, then `a < kdeMedian hh hist`. -/
theorem kdeMedian_gt_of_forall_gt {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h)
    {hist : Fin K → ℝ} {a : ℝ} (ha : ∀ i, a < hist i) : a < kdeMedian hh hist := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hterm_int : ∀ i : Fin K, IntegrableOn
      (fun t ↦ ProbabilityTheory.scaledKernel gaussianDensityKernel h (t - hist i))
      (Set.Iic a) volume := fun i ↦
    ((ProbabilityTheory.integrable_scaledKernel
      isDensityKernel_gaussianDensityKernel.integrable hh).comp_sub_right (hist i)).integrableOn
  have h_eq : kdeCDF gaussianDensityKernel h hist a =
      (K : ℝ)⁻¹ * ∑ i : Fin K,
        ∫ t in Set.Iic a, ProbabilityTheory.scaledKernel gaussianDensityKernel h (t - hist i) := by
    simp only [kdeCDF_apply, ProbabilityTheory.parzenRosenblattKDE_apply, Fintype.card_fin]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hsum_lt : ∑ i : Fin K,
      ∫ t in Set.Iic a, ProbabilityTheory.scaledKernel gaussianDensityKernel h (t - hist i) <
        (K : ℝ) * (1 / 2) :=
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      integral_Iic_scaledGaussian_lt_half hh (ha i)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcdf_lt : kdeCDF gaussianDensityKernel h hist a < 1 / 2 := by
    rw [h_eq]
    calc (K : ℝ)⁻¹ * ∑ i : Fin K,
          ∫ t in Set.Iic a, ProbabilityTheory.scaledKernel gaussianDensityKernel h (t - hist i)
        < (K : ℝ)⁻¹ * ((K : ℝ) * (1 / 2)) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hK_pos)
      _ = 1 / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
  rw [← kdeMedian_spec hh hist] at hcdf_lt
  by_contra hle
  linarith [(strictMono_kdeCDF_gaussian hh hist).monotone (le_of_not_gt hle)]

/-- Strict positivity of `kdeMedian` whenever all historical observations are positive. -/
theorem kdeMedian_pos_of_forall_pos {K : ℕ} [NeZero K] {h : ℝ} (hh : 0 < h)
    {hist : Fin K → ℝ} (hpos : ∀ i, 0 < hist i) : 0 < kdeMedian hh hist :=
  kdeMedian_gt_of_forall_gt hh hpos

end GaussianKDEAndMedian

section SilvermanBandwidth

/-- Silverman's rule-of-thumb Gaussian KDE bandwidth
$h = \left(\frac{4}{3 n}\right)^{1/5} \sigma$ (Section 4.3, line 802). -/
noncomputable def silvermanBandwidthStd (σ : ℝ) (n : ℕ) : ℝ :=
  ((4 : ℝ) / (3 * (n : ℝ))) ^ (1 / 5 : ℝ) * σ
/-- Definitional unfolding of `silvermanBandwidthStd`. -/
lemma silvermanBandwidthStd_def (σ : ℝ) (n : ℕ) :
    silvermanBandwidthStd σ n = ((4 : ℝ) / (3 * (n : ℝ))) ^ (1 / 5 : ℝ) * σ := rfl
/-- Pointwise evaluation of `silvermanBandwidthStd`. -/
@[simp, grind =] lemma silvermanBandwidthStd_apply (σ : ℝ) (n : ℕ) :
    silvermanBandwidthStd σ n = ((4 : ℝ) / (3 * (n : ℝ))) ^ (1 / 5 : ℝ) * σ := rfl

/-- Strict positivity of `silvermanBandwidthStd σ n` for `0 < σ` and `0 < n`. -/
theorem silvermanBandwidthStd_pos {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) :
    0 < silvermanBandwidthStd σ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hσ

/-- Fifth-power characterization `silvermanBandwidthStd σ n ^ 5 = 4 * σ ^ 5 / (3 * n)`. -/
theorem silvermanBandwidthStd_pow_five (σ : ℝ) (n : ℕ) :
    silvermanBandwidthStd σ n ^ 5 = 4 * σ ^ 5 / (3 * (n : ℝ)) := by
  rw [silvermanBandwidthStd_apply, mul_pow,
    ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (4 : ℝ) / (3 * (n : ℝ))) (1 / 5 : ℝ) 5]
  norm_num; ring

/-- Silverman's rule-of-thumb bandwidth on a finite sample `x : κ → ℝ`, using
`ProbabilityTheory.unbiasedSampleStdDev x`. -/
noncomputable def silvermanBandwidth {κ : Type*} [Fintype κ] (x : κ → ℝ) : ℝ :=
  silvermanBandwidthStd (ProbabilityTheory.unbiasedSampleStdDev x) (Fintype.card κ)
/-- Definitional unfolding of `silvermanBandwidth`. -/
lemma silvermanBandwidth_def {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    silvermanBandwidth x =
      silvermanBandwidthStd (ProbabilityTheory.unbiasedSampleStdDev x) (Fintype.card κ) := rfl

/-- Strict positivity of `silvermanBandwidth x` for `2 ≤ Fintype.card κ` and non-constant `x`. -/
theorem silvermanBandwidth_pos {κ : Type*} [Fintype κ] (hcard : 2 ≤ Fintype.card κ)
    {x : κ → ℝ} (hx : ∃ i j, x i ≠ x j) : 0 < silvermanBandwidth x := by
  have hvar_ne : ProbabilityTheory.unbiasedSampleVariance x ≠ 0 := by
    intro h0
    rw [ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard] at h0
    rcases hx with ⟨i, j, hij⟩
    exact hij (h0 i j)
  have hvar_pos : 0 < ProbabilityTheory.unbiasedSampleVariance x :=
    lt_of_le_of_ne (ProbabilityTheory.unbiasedSampleVariance_nonneg x) hvar_ne.symm
  have hstd_pos : 0 < ProbabilityTheory.unbiasedSampleStdDev x := by
    rw [ProbabilityTheory.unbiasedSampleStdDev_def]
    exact Real.sqrt_pos.mpr hvar_pos
  exact silvermanBandwidthStd_pos hstd_pos (by omega)

/-- Scale equivariance `silvermanBandwidth (fun i ↦ c * x i) = |c| * silvermanBandwidth x`. -/
theorem silvermanBandwidth_const_mul {κ : Type*} [Fintype κ] (c : ℝ) (x : κ → ℝ) :
    silvermanBandwidth (fun i ↦ c * x i) = |c| * silvermanBandwidth x := by
  rw [silvermanBandwidth_def, silvermanBandwidth_def,
    ProbabilityTheory.unbiasedSampleStdDev_const_mul,
    silvermanBandwidthStd_apply, silvermanBandwidthStd_apply]
  ring

/-- Translation invariance `silvermanBandwidth (fun i ↦ x i + c) = silvermanBandwidth x`. -/
theorem silvermanBandwidth_add_const {κ : Type*} [Fintype κ] (x : κ → ℝ) (c : ℝ) :
    silvermanBandwidth (fun i ↦ x i + c) = silvermanBandwidth x := by
  rw [silvermanBandwidth_def, silvermanBandwidth_def,
    ProbabilityTheory.unbiasedSampleStdDev_add_const]

/-- Fifth-power characterization of `silvermanBandwidth x`. -/
theorem silvermanBandwidth_pow_five {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    silvermanBandwidth x ^ 5 =
      4 * ProbabilityTheory.unbiasedSampleStdDev x ^ 5 / (3 * (Fintype.card κ : ℝ)) :=
  silvermanBandwidthStd_pow_five _ _

end SilvermanBandwidth

/-! ### Non-degenerate Synthetic and ILI Baseline Witnesses -/

section Witnesses

private def witnessMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def witnessMatB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1

/-- Non-degenerate `Fin 2` witness combining the Section 3.1 Gaussian observation noise model
($\sigma = 0.05$) with Section 3.3 relative error positivity and 50-step non-commuting matrix
power compounding (`norm_pow_mulVec_sub_le` at `p = 50`). -/
theorem synthetic_noisy_compounding_fin_two_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (v : Ω → Fin 2 → ℝ) (x xHat : Fin 2 → ℝ)
      (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      HasLaw (fun ω ↦ toLp 2 (x + v ω))
        (multivariateGaussian (toLp 2 x) (((0.05 : ℝ) ^ 2) • 1)) P ∧
        vecMean P (fun ω ↦ x + v ω) = x ∧
        vecCov P (fun ω ↦ x + v ω) = ((0.05 : ℝ) ^ 2) • 1 ∧
        0 < relativePredError x xHat ∧ A * B ≠ B * A ∧
        (let _ := Matrix.instL2OpNormedAddCommGroup (m := Fin 2) (n := Fin 2) (𝕜 := ℝ)
        let _ := Matrix.instL2OpNormedRing (n := Fin 2) (𝕜 := ℝ)
        ‖(A ^ 50 - B ^ 50).toEuclideanLin z‖ ≤
          (50 : ℝ) * (max ‖A‖ ‖B‖) ^ 49 * ‖A - B‖ * ‖z‖) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := ((0.05 : ℝ) ^ 2) • 1
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
  let v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := WithLp.ofLp
  have hv : HasLaw (fun ω ↦ toLp 2 (v ω)) (multivariateGaussian 0 S) P :=
    ⟨by fun_prop, by simp [v, P]⟩
  let x : Fin 2 → ℝ := ![1, 0]
  let xHat : Fin 2 → ℝ := ![0.9, 0.1]
  have hx_ne : x ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [x] at h0
  have hx_hat : x ≠ xHat := fun h ↦ by have h0 := congr_fun h 0; norm_num [x, xHat] at h0
  have hrel_ne : relativePredError x xHat ≠ 0 := by
    rw [ne_eq, relativePredError_eq_zero_iff hx_ne]
    exact hx_hat
  have hrel_pos : 0 < relativePredError x xHat :=
    lt_of_le_of_ne (relativePredError_nonneg x xHat) hrel_ne.symm
  have hnc : witnessMatA * witnessMatB ≠ witnessMatB * witnessMatA := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [witnessMatA, witnessMatB, Matrix.mul_apply, Fin.sum_univ_two] at h00
  obtain ⟨hLaw, _, hMean, hCov⟩ := noisyMeasModel x (0.05 : ℝ) hv
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, P, inferInstance, v, x, xHat,
    witnessMatA, witnessMatB, toLp 2 x, hLaw, hMean, hCov, hrel_pos, hnc, ?_⟩
  let _ := Matrix.instL2OpNormedAddCommGroup (m := Fin 2) (n := Fin 2) (𝕜 := ℝ)
  simpa using norm_pow_mulVec_sub_le witnessMatA witnessMatB (toLp 2 x) 50

private lemma fin_four_kde_symm (h : ℝ) (t : ℝ) :
    iliHistoricalBaselineKDE h ![1.2, 2.0, 2.8, 3.6] (4.8 - t) =
      iliHistoricalBaselineKDE h ![1.2, 2.0, 2.8, 3.6] t := by
  let hist : Fin 4 → ℝ := ![1.2, 2.0, 2.8, 3.6]
  have hpair : ∀ a b : ℝ, a + b = 4.8 →
      gaussianDensityKernel ((4.8 - t - a) / h) = gaussianDensityKernel ((t - b) / h) := by
    intro a b hab
    rw [← gaussianDensityKernel_neg]; congr 1
    rw [show -((4.8 - t - a) / h) = (t - b) / h by rw [← hab]; ring]
  simp only [iliHistoricalBaselineKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply,
    ProbabilityTheory.scaledKernel_apply, Fin.sum_univ_four]
  rw [hpair (hist 0) (hist 3) (by norm_num [hist]), hpair (hist 1) (hist 2) (by norm_num [hist]),
    hpair (hist 2) (hist 1) (by norm_num [hist]), hpair (hist 3) (hist 0) (by norm_num [hist])]
  ring

private lemma fin_four_kdeCDF_midpoint {h : ℝ} (hh : 0 < h) :
    kdeCDF gaussianDensityKernel h ![1.2, 2.0, 2.8, 3.6] 2.4 = 1 / 2 := by
  let f := iliHistoricalBaselineKDE h ![1.2, 2.0, 2.8, 3.6]
  have hf_int : Integrable f volume := integrable_iliHistoricalBaselineKDE hh _
  have hIci_eq_Iic : ∫ t in Set.Ici (2.4 : ℝ), f t = ∫ t in Set.Iic (2.4 : ℝ), f t := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
      ← integral_sub_left_eq_self ((Set.Ici (2.4 : ℝ)).indicator f) volume 4.8]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change (Set.Ici (2.4 : ℝ)).indicator f (4.8 - t) = (Set.Iic (2.4 : ℝ)).indicator f t
    by_cases ht : t ≤ 2.4
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith)),
        Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
      exact fin_four_kde_symm h t
    · rw [Set.indicator_of_notMem (by simpa using (by linarith : ¬ 2.4 ≤ 4.8 - t)),
        Set.indicator_of_notMem (by simpa using ht)]
  have huniv : ∫ t : ℝ, f t =
      (∫ t in Set.Iic (2.4 : ℝ), f t) + ∫ t in Set.Ioi (2.4 : ℝ), f t := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (2.4 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn]
  rw [integral_iliHistoricalBaselineKDE_eq_one hh _, ← integral_Ici_eq_integral_Ioi,
    hIci_eq_Iic] at huniv
  rw [kdeCDF_apply]
  change ∫ t in Set.Iic (2.4 : ℝ), f t = 1 / 2
  linarith

/-- Non-degenerate `Fin 4` witness on the historical ILI sample `![1.2, 2.0, 2.8, 3.6]` verifying:
1. strict positivity of `silvermanBandwidth`;
2. `IsDensityKernel` and unit total integral for `iliHistoricalBaselineKDE`;
3. exactness, strict positivity (`= 2.4`), and uniqueness of `kdeMedian`, matching
   `iliSampleMedian`;
4. particle filter `pfResampleTriggered` separation across uniform (`![3, 3, 3, 3]`, `ESS = 4`),
   concentrated (`![5, 0, 0, 0]`, `ESS = 1`), and skewed (`![10, 1, 1, 1]`, `1 < ESS < 2`) weights;
5. linear interpolation + proportional regional consultation conservation + centered log-shift
   zero-sum conservation. -/
theorem ili_baseline_fin_four_witness :
    ∃ (hist pop wUnif wConc wSkew : Fin 4 → ℝ) (totalConsults : ℝ)
      (hPos : 0 < silvermanBandwidth hist),
      ProbabilityTheory.IsDensityKernel
          (iliHistoricalBaselineKDE (silvermanBandwidth hist) hist) ∧
        ∫ t : ℝ, iliHistoricalBaselineKDE (silvermanBandwidth hist) hist t = 1 ∧
        0 < kdeMedian hPos hist ∧ kdeMedian hPos hist = 2.4 ∧
        (∀ m : ℝ, kdeCDF gaussianDensityKernel (silvermanBandwidth hist) hist m = 1 / 2 →
          m = kdeMedian hPos hist) ∧
        iliSampleMedian hist = 2.4 ∧
        ¬ pfResampleTriggered wUnif ∧
        pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wUnif) = 4 ∧
        pfResampleTriggered wConc ∧
        pfResampleTriggered wSkew ∧
        1 < pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wSkew) ∧
        pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wSkew) < 2 ∧
        (∀ i : Fin 4, 0 < allocRegionalConsultations pop totalConsults i) ∧
        ∑ i : Fin 4, allocRegionalConsultations pop totalConsults i = totalConsults ∧
        ∑ i : Fin 4, iliCenteredLogShift hist i = 0 := by
  let hist : Fin 4 → ℝ := ![1.2, 2.0, 2.8, 3.6]
  let pop : Fin 4 → ℝ :=
    ![linearInterp 10 14 (1 / 2), linearInterp 20 28 (1 / 4),
      linearInterp 40 44 (3 / 4), linearInterp 15 19 (1 / 2)]
  let wUnif : Fin 4 → ℝ := ![3, 3, 3, 3]
  let wConc : Fin 4 → ℝ := ![5, 0, 0, 0]
  let wSkew : Fin 4 → ℝ := ![10, 1, 1, 1]
  have hbw : 0 < silvermanBandwidth hist :=
    silvermanBandwidth_pos (by simp) ⟨0, 1, by norm_num [hist]⟩
  have hsample_med : iliSampleMedian hist = 2.4 := by
    rw [iliSampleMedian_def, ProbabilityTheory.centralSampleMedian_two_mul 2 hist]
    have hsort : Monotone hist := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [hist] <;> norm_num
    have hos : ∀ k : Fin 4, TauCeti.orderStatistic k hist = hist k := fun k ↦ by
      rw [TauCeti.orderStatistic_def]
      exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort hist)
        (show Monotone (hist ∘ ⇑(1 : Equiv.Perm (Fin 4))) by simpa using hsort)) k
    rw [hos, hos]; norm_num [hist]
  have hwUnif_ess : pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wUnif) = 4 := by
    simpa using pfEffectiveSampleSize_normalizeWeights_uniform (by decide : 0 < 4)
      (fun i ↦ by fin_cases i <;> norm_num [wUnif])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [wUnif])
  have hwConc_trig : pfResampleTriggered wConc :=
    pfResampleTriggered_concentrated (by decide : 3 ≤ 4) (i₀ := 0) (by norm_num [wConc])
      fun i hi ↦ by fin_cases i <;> simp_all [wConc]
  have hwSkew_ess :
      pfEffectiveSampleSize (ProbabilityTheory.normalizeWeights wSkew) = 169 / 103 := by
    simp only [pfEffectiveSampleSize_apply, ProbabilityTheory.normalizeWeights_apply,
      Fin.sum_univ_four]
    norm_num [wSkew]
  have hpop_pos : ∀ i : Fin 4, 0 < pop i := fun i ↦ by
    fin_cases i <;> norm_num [pop, linearInterp_apply]
  refine ⟨hist, pop, wUnif, wConc, wSkew, 470, hbw,
    isDensityKernel_iliHistoricalBaselineKDE hbw hist,
    integral_iliHistoricalBaselineKDE_eq_one hbw hist,
    kdeMedian_pos_of_forall_pos hbw fun i ↦ by fin_cases i <;> norm_num [hist],
    kdeMedian_eq hbw hist (fin_four_kdeCDF_midpoint hbw),
    fun m hm ↦ (kdeMedian_eq hbw hist hm).symm,
    hsample_med,
    not_pfResampleTriggered_uniform (by decide : 0 < 4)
      (fun i ↦ by fin_cases i <;> norm_num [wUnif])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [wUnif]),
    hwUnif_ess, hwConc_trig,
    by rw [pfResampleTriggered_iff, hwSkew_ess]; norm_num,
    by rw [hwSkew_ess]; norm_num, by rw [hwSkew_ess]; norm_num,
    fun i ↦ mul_pos (div_pos (hpop_pos i)
      (Finset.sum_pos (fun j _ ↦ hpop_pos j) Finset.univ_nonempty)) (by norm_num),
    sum_allocRegionalConsultations
      (Finset.sum_pos (fun j _ ↦ hpop_pos j) Finset.univ_nonempty).ne' 470,
    sum_iliCenteredLogShift hist⟩

end Witnesses

end Papers.arxiv_2301_05504
