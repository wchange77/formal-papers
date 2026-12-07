module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.InnovationLikelihood
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Empirical EnKF Gain, Woodbury $O(N^3)$ Reformulations, and Latent Tikhonov Regularization

Stochastic Ensemble Kalman Filter (EnKF) empirical cross-covariance and innovation log-likelihood
structure, $O(N^3)$ Sherman–Morrison–Woodbury matrix-inverse, Sylvester log-determinant, and
$N \times N$ linear-system particle updates in the high-dimensional observation regime $d_y > N$,
and latent-space Tikhonov Gaussian regularization via augmented observation models for
Reduced-Order Autodifferentiable Ensemble Kalman Filters (ROAD-EnKF).

## Main declarations

* `Papers.arxiv_2301_11961.ensembleCrossCovarianceMatrix`,
  `Papers.arxiv_2301_11961.enkfInnovationCov`,
  `Papers.arxiv_2301_11961.enkfKalmanGain`, `Papers.arxiv_2301_11961.posDef_enkfInnovationCov`,
  `Papers.arxiv_2301_11961.log_multivariateGaussianPDFReal_enkfInnovationCov`: empirical cross-
  covariance
  $\widehat{C}_{zy,t}$, innovation covariance $\widehat{C}_{yy,t} + R_t$, Kalman gain
  $\widehat{\mathcal{K}}_t$, positivity, and Gaussian log-density bridge.
* `Papers.arxiv_2301_11961.normalizedAnomalyMatrix`,
  `Papers.arxiv_2301_11961.enkfEnsembleCapacitance`,
  `Papers.arxiv_2301_11961.posDef_enkfEnsembleCapacitance`,
  `Papers.arxiv_2301_11961.enkfInnovationCov_inv_eq_woodbury`,
  `Papers.arxiv_2301_11961.det_enkfInnovationCov_eq_mul`,
  `Papers.arxiv_2301_11961.log_det_enkfInnovationCov_eq_add`,
  `Papers.arxiv_2301_11961.enkfLogLikelihoodStep_eq_woodbury`,
  `Papers.arxiv_2301_11961.enkfInnovationCov_inv_smul_one`,
  `Papers.arxiv_2301_11961.log_det_enkfInnovationCov_smul_one`: normalized anomalies $Y_t$, $N
  \times N$
  capacitance matrix $I_N + Y_t^\top R_t^{-1} Y_t$, Woodbury inverse, Sylvester log-determinant,
  and isotropic $R_t = r I$ specializations.
* `Papers.arxiv_2301_11961.enkfAnalysisParticle`,
  `Papers.arxiv_2301_11961.enkfLinearSystemParticle`,
  `Papers.arxiv_2301_11961.enkfCapacitanceSol`,
  `Papers.arxiv_2301_11961.existsUnique_enkfEnsembleCapacitance_mulVec_eq`,
  `Papers.arxiv_2301_11961.enkfAnalysisParticle_eq_woodbury`,
  `Papers.arxiv_2301_11961.enkfAnalysisParticle_eq_of_linearSystem`,
  `Papers.arxiv_2301_11961.enkfKalmanGain_eq_subspace`: unique $N \times N$ capacitance solve and
  equivalence of direct, Woodbury, and linear-system EnKF particle updates.
* `Papers.arxiv_2301_11961.outputRescaledDecoder`,
  `Papers.arxiv_2301_11961.inputRescaledDecoder`,
  `Papers.arxiv_2301_11961.exists_nonlinear_decoder_outputRescaled_ne`,
  `Papers.arxiv_2301_11961.forall_outputRescaledDecoder_apply_smul_eq_iff`,
  `Papers.arxiv_2301_11961.outputRescaledDecoder_linearMap_apply_smul`,
  `Papers.arxiv_2301_11961.inputRescaledDecoder_apply_smul`,
  `Papers.arxiv_2301_11961.exists_inputRescaledDecoder_norm_gt`: smooth nonlinear counterexample
  to
  literal output rescaling, $1$-homogeneity criterion, and universal nonlinear input rescaling.
* `Papers.arxiv_2301_11961.augmentedObsVec`, `Papers.arxiv_2301_11961.augmentedObsOp`,
  `Papers.arxiv_2301_11961.augmentedObsCov`, `Papers.arxiv_2301_11961.posDef_augmentedObsCov`,
  `Papers.arxiv_2301_11961.augmentedObsCov_inv`, `Papers.arxiv_2301_11961.augmentedObsCov_det`,
  `Papers.arxiv_2301_11961.log_det_augmentedObsCov`,
  `Papers.arxiv_2301_11961.inner_augmentedObsCov_inv_eq_add`,
  `Papers.arxiv_2301_11961.multivariateGaussianPDFReal_augmentedObs_eq_mul`,
  `Papers.arxiv_2301_11961.multivariateGaussianPDFReal_smul_one_eq_prod`,
  `Papers.arxiv_2301_11961.augmentedObsVec_eq_add_iff`,
  `Papers.arxiv_2301_11961.hasLaw_augmentedNoise_multivariateGaussian`,
  `Papers.arxiv_2301_11961.exists_roadEnkf_woodbury_and_regularization_witness`: block-augmented
  Tikhonov
  observation model, Gaussian likelihood-prior factorization, joint noise law, and $d_y = 3 > N = 2$
  non-vacuity witness.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
* `\label{ssec:enkf_loglike}`, `\label{eq:EnKF_loglike}`: `ensembleCrossCovarianceMatrix`,
  `enkfInnovationCov`, `enkfKalmanGain`, `posDef_enkfInnovationCov`,
  `log_multivariateGaussianPDFReal_enkfInnovationCov`, `enkfAnalysisParticle`.
* `\label{ssec:computational_efficiency}`, `\label{eq:solve_system}` (and eq. 4.6, lines 419–437):
  `normalizedAnomalyMatrix`, `enkfEnsembleCapacitance`, `posDef_enkfEnsembleCapacitance`,
  `enkfInnovationCov_inv_eq_woodbury`, `log_det_enkfInnovationCov_eq_add`,
  `enkfLogLikelihoodStep_eq_woodbury`, `enkfInnovationCov_inv_smul_one`,
  `log_det_enkfInnovationCov_smul_one`, `enkfLinearSystemParticle`, `enkfCapacitanceSol`,
  `existsUnique_enkfEnsembleCapacitance_mulVec_eq`, `enkfAnalysisParticle_eq_of_linearSystem`.
* `\label{ssec:latent_regularization}`, `\label{eq:aug_obs_model}`
  (lines 440–470): `outputRescaledDecoder`, `inputRescaledDecoder`,
  `exists_nonlinear_decoder_outputRescaled_ne`,
  `forall_outputRescaledDecoder_apply_smul_eq_iff`, `inputRescaledDecoder_apply_smul`,
  `exists_inputRescaledDecoder_norm_gt`, `augmentedObsVec`, `augmentedObsOp`, `augmentedObsCov`,
  `posDef_augmentedObsCov`, `augmentedObsCov_inv`, `augmentedObsCov_det`,
  `log_det_augmentedObsCov`, `inner_augmentedObsCov_inv_eq_add`,
  `multivariateGaussianPDFReal_augmentedObs_eq_mul`,
  `multivariateGaussianPDFReal_smul_one_eq_prod`, `augmentedObsVec_eq_add_iff`,
  `hasLaw_augmentedNoise_multivariateGaussian`.

## Formalization Notes

* **Erratum #2 (Section 4.3, line 441 — output vs. input decoder rescaling for nonlinear
  decoders)**: Line 441 claims that if $(z, \mathcal{D}_\gamma(\cdot))$ estimates $u_t$, then so
  does $(c z, \frac{1}{c}\mathcal{D}_\gamma(\cdot))$ for any $c \ne 0$. Evaluating
  `outputRescaledDecoder c D` at $c z$ gives $c^{-1} \mathcal{D}_\gamma(c z)$, which equals
  $\mathcal{D}_\gamma(z)$ for all $z$ iff $\mathcal{D}_\gamma$ is $1$-homogeneous at scale $c$
  (`forall_outputRescaledDecoder_apply_smul_eq_iff`). For smooth nonlinear decoders,
  `exists_nonlinear_decoder_outputRescaled_ne` exhibits a $C^\infty$ cubic decoder on
  `EuclideanSpace ℝ (Fin 1)` with $z \ne 0$ and $c = 2 \ne 0$ where
  $c^{-1} D(c z) \ne D(z)$. The intended nonlinear non-identifiability holds universally for
  `inputRescaledDecoder c D` ($w \mapsto D(c^{-1} w)$, absorbing $c^{-1}$ into the initial weight
  matrix $W_0$): `inputRescaledDecoder_apply_smul` and `exists_inputRescaledDecoder_norm_gt` prove
  $D(c^{-1}(c z)) = D(z)$ for every map $D$ and $c \ne 0$ with arbitrarily large $\|c z\|$.
-/
@[expose] public section

open MeasureTheory Matrix
open scoped Matrix RealInnerProductSpace ENNReal NNReal

open ProbabilityTheory

namespace Papers.arxiv_2301_11961

/-! ### 1. Empirical Cross-Covariance, EnKF Innovation Covariance, and Kalman Gain -/
section EmpiricalMomentsAndGain

private lemma cast_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma cast_sub_one_ne_zero {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) - 1 ≠ 0 :=
  (cast_sub_one_pos hN).ne'

/-- Bessel-corrected empirical cross-covariance matrix
$\widehat{C}_{zy} = \frac{1}{N - 1} A(z^f) A(y^f)^\top \in \mathbb{R}^{d_z \times d_y}$ between a
latent forecast ensemble `zf` and an observation forecast ensemble `yf`. -/
noncomputable def ensembleCrossCovarianceMatrix {N : ℕ} {dz dy : Type*}
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) : Matrix dz dy ℝ :=
  ((N : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix zf * (ensembleAnomalyMatrix yf)ᵀ)
/-- Definitional unfolding of `ensembleCrossCovarianceMatrix zf yf`. -/
lemma ensembleCrossCovarianceMatrix_def {N : ℕ} {dz dy : Type*}
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) :
    ensembleCrossCovarianceMatrix zf yf =
      ((N : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix zf * (ensembleAnomalyMatrix yf)ᵀ) := rfl
@[simp, grind =] lemma ensembleCrossCovarianceMatrix_apply {N : ℕ} {dz dy : Type*}
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (i : dz) (j : dy) :
    ensembleCrossCovarianceMatrix zf yf i j = ((N : ℝ) - 1)⁻¹ *
      ∑ n : Fin N, (zf n i - ensembleMean zf i) * (yf n j - ensembleMean yf j) := by
  simp only [ensembleCrossCovarianceMatrix_def, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ensembleAnomalyMatrix_apply, smul_eq_mul]
/-- When `zf = yf`, `ensembleCrossCovarianceMatrix zf zf` coincides with
`ensembleCovarianceMatrix zf`. -/
@[simp, grind =] theorem ensembleCrossCovarianceMatrix_self {N : ℕ} {ι : Type*}
    (zf : Fin N → ι → ℝ) :
    ensembleCrossCovarianceMatrix zf zf = ensembleCovarianceMatrix zf := by
  rw [ensembleCrossCovarianceMatrix_def, ensembleCovarianceMatrix_def]
/-- Transpose symmetry $(\widehat{C}_{zy})^\top = \widehat{C}_{yz}$ of the empirical
cross-covariance matrix. -/
theorem transpose_ensembleCrossCovarianceMatrix {N : ℕ} {dz dy : Type*}
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) :
    (ensembleCrossCovarianceMatrix zf yf)ᵀ = ensembleCrossCovarianceMatrix yf zf := by
  rw [ensembleCrossCovarianceMatrix_def, ensembleCrossCovarianceMatrix_def,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Cleared-denominator cross-covariance identity $(N - 1)\widehat{C}_{zy} = A(z^f) A(y^f)^\top$
for $N \ge 2$. -/
theorem smul_ensembleCrossCovarianceMatrix_eq_mul_transpose {N : ℕ} (hN : 2 ≤ N) {dz dy : Type*}
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) :
    ((N : ℝ) - 1) • ensembleCrossCovarianceMatrix zf yf =
      ensembleAnomalyMatrix zf * (ensembleAnomalyMatrix yf)ᵀ := by
  rw [ensembleCrossCovarianceMatrix_def, smul_inv_smul₀ (cast_sub_one_ne_zero hN)]
/-- Under a linear observation map $y^f_n = H z^f_n$, the empirical cross-covariance factors as
$\widehat{C}_{zy} = \widehat{C}_{zz} H^\top$. -/
theorem ensembleCrossCovarianceMatrix_mulVec_right {N : ℕ} {dz dy : Type*} [Fintype dz]
    (zf : Fin N → dz → ℝ) (H : Matrix dy dz ℝ) :
    ensembleCrossCovarianceMatrix zf (fun n ↦ H.mulVec (zf n)) =
      ensembleCovarianceMatrix zf * Hᵀ := by
  have hmean : ∀ j : dy, ensembleMean (fun n ↦ H.mulVec (zf n)) j =
      (H.mulVec (ensembleMean zf)) j := fun j ↦ by
    simp only [ensembleMean_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [← Finset.mul_sum]; ring
  have hanom : ensembleAnomalyMatrix (fun n ↦ H.mulVec (zf n)) = H * ensembleAnomalyMatrix zf := by
    ext j n
    simp only [ensembleAnomalyMatrix_apply, hmean j, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      ← Finset.sum_sub_distrib, ← mul_sub]
  rw [ensembleCrossCovarianceMatrix_def, ensembleCovarianceMatrix_def, hanom,
    Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.smul_mul]

/-- Empirical EnKF innovation covariance matrix
$\widehat{C}_{yy} + R \in \mathbb{R}^{d_y \times d_y}$ combining the Bessel-corrected observation
ensemble covariance with observation noise covariance `R`. -/
noncomputable def enkfInnovationCov {N : ℕ} {dy : Type*}
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) : Matrix dy dy ℝ :=
  ensembleCovarianceMatrix yf + R
/-- Definitional unfolding of `enkfInnovationCov yf R`. -/
lemma enkfInnovationCov_def {N : ℕ} {dy : Type*} (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) :
    enkfInnovationCov yf R = ensembleCovarianceMatrix yf + R := rfl
@[simp, grind =] lemma enkfInnovationCov_apply {N : ℕ} {dy : Type*}
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) (i j : dy) :
    enkfInnovationCov yf R i j = ensembleCovarianceMatrix yf i j + R i j := rfl
/-- Symmetry of `enkfInnovationCov yf R` whenever `R` is symmetric. -/
theorem isSymm_enkfInnovationCov {N : ℕ} {dy : Type*} (yf : Fin N → dy → ℝ)
    {R : Matrix dy dy ℝ} (hR : R.IsSymm) : (enkfInnovationCov yf R).IsSymm :=
  (isSymm_ensembleCovarianceMatrix yf).add hR
/-- Positive definiteness of `enkfInnovationCov yf R` for $N \ge 2$ and positive-definite `R`
(even when $d_y > N$ so `ensembleCovarianceMatrix yf` is rank-deficient). -/
theorem posDef_enkfInnovationCov {N : ℕ} {dy : Type*} [Finite dy] (hN : 2 ≤ N)
    (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    (enkfInnovationCov yf R).PosDef := by
  rw [enkfInnovationCov_def]; exact hR.posSemidef_add (posSemidef_ensembleCovarianceMatrix hN yf)
/-- Strict determinant positivity $\det(\widehat{C}_{yy} + R) > 0$ for $N \ge 2$ and $R \succ 0$. -/
theorem det_enkfInnovationCov_pos {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    0 < (enkfInnovationCov yf R).det := (posDef_enkfInnovationCov hN yf hR).det_pos
/-- Matrix invertibility of `enkfInnovationCov yf R` for $N \ge 2$ and $R \succ 0$. -/
theorem isUnit_enkfInnovationCov {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    IsUnit (enkfInnovationCov yf R) := (posDef_enkfInnovationCov hN yf hR).isUnit

/-- Empirical EnKF Kalman gain
$\widehat{\mathcal{K}} = \widehat{C}_{zy}(\widehat{C}_{yy} + R)^{-1} \in
\mathbb{R}^{d_z \times d_y}$. -/
noncomputable def enkfKalmanGain {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) : Matrix dz dy ℝ :=
  ensembleCrossCovarianceMatrix zf yf * (enkfInnovationCov yf R)⁻¹
/-- Definitional unfolding of `enkfKalmanGain zf yf R`. -/
lemma enkfKalmanGain_def {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) :
    enkfKalmanGain zf yf R =
      ensembleCrossCovarianceMatrix zf yf * (enkfInnovationCov yf R)⁻¹ := rfl
@[simp, grind =] lemma enkfKalmanGain_apply {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) (i : dz) (j : dy) :
    enkfKalmanGain zf yf R i j =
      (ensembleCrossCovarianceMatrix zf yf * (enkfInnovationCov yf R)⁻¹) i j := rfl
/-- Right-inverse cancellation $\widehat{\mathcal{K}}(\widehat{C}_{yy} + R) = \widehat{C}_{zy}$ for
$N \ge 2$ and $R \succ 0$. -/
theorem enkfKalmanGain_mul_enkfInnovationCov {N : ℕ} {dz dy : Type*} [Fintype dy]
    [DecidableEq dy] (hN : 2 ≤ N) (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ)
    {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    enkfKalmanGain zf yf R * enkfInnovationCov yf R =
      ensembleCrossCovarianceMatrix zf yf := by
  have hU := (enkfInnovationCov yf R).isUnit_iff_isUnit_det.mp (isUnit_enkfInnovationCov hN yf hR)
  rw [enkfKalmanGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫ = dotProduct v.ofLp (A *ᵥ v.ofLp) := by
  have happly : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  rw [PiLp.inner_apply, happly]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact bridge between the single-step EnKF Gaussian log-density
$\log \mathcal{N}(y; \widehat{\mathcal{H}}, \widehat{C}_{yy} + R)$ via
`TauCeti.Probability.multivariateGaussianPDFReal` and
`ProbabilityTheory.gaussianInnovLogLikelihoodStep` whenever $N \ge 2$ and $R \succ 0$. -/
theorem log_multivariateGaussianPDFReal_enkfInnovationCov {N : ℕ} {dy : Type*} [Fintype dy]
    [DecidableEq dy] (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ dy) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (ensembleMean yf)) (enkfInnovationCov yf R) y) =
      gaussianInnovLogLikelihoodStep (enkfInnovationCov yf R) (y.ofLp - ensembleMean yf) := by
  set S := enkfInnovationCov yf R
  set m : EuclideanSpace ℝ dy := WithLp.toLp 2 (ensembleMean yf)
  have hdet : 0 < S.det := det_enkfInnovationCov_pos hN yf hR
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc1 : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card dy : ℝ) / 2) :=
    Real.rpow_pos_of_pos h2pi _
  have hc2 : (0 : ℝ) < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have hexp : (0 : ℝ) < Real.exp (-⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ / 2) := Real.exp_pos _
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def m S) y,
    Real.log_mul (mul_pos hc1 hc2).ne' hexp.ne', Real.log_mul hc1.ne' hc2.ne',
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp,
    inner_toEuclideanLin_eq_dotProduct S⁻¹ (y - m), gaussianInnovLogLikelihoodStep_def]
  have hsub : (y - m).ofLp = y.ofLp - ensembleMean yf := rfl
  rw [hsub]; ring

end EmpiricalMomentsAndGain

/-! ### 2. Normalized Anomaly Matrix, Woodbury Inverse, Sylvester Log-Det, & $N \times N$ Solve -/
section WoodburyComputationalEfficiency

/-- Normalized centered ensemble anomaly matrix
$Y = \frac{1}{\sqrt{N - 1}} A(x) \in \mathbb{R}^{\iota \times N}$ whose $n$-th column is
$\frac{1}{\sqrt{N - 1}}(x_n - \bar{x})$. -/
noncomputable def normalizedAnomalyMatrix {N : ℕ} {ι : Type*}
    (x : Fin N → ι → ℝ) : Matrix ι (Fin N) ℝ :=
  (Real.sqrt ((N : ℝ) - 1))⁻¹ • ensembleAnomalyMatrix x
/-- Definitional unfolding of `normalizedAnomalyMatrix x`. -/
lemma normalizedAnomalyMatrix_def {N : ℕ} {ι : Type*} (x : Fin N → ι → ℝ) :
    normalizedAnomalyMatrix x = (Real.sqrt ((N : ℝ) - 1))⁻¹ • ensembleAnomalyMatrix x := rfl
@[simp, grind =] lemma normalizedAnomalyMatrix_apply {N : ℕ} {ι : Type*} (x : Fin N → ι → ℝ)
    (i : ι) (n : Fin N) :
    normalizedAnomalyMatrix x i n =
      (Real.sqrt ((N : ℝ) - 1))⁻¹ * (x n i - ensembleMean x i) := by
  simp only [normalizedAnomalyMatrix_def, Matrix.smul_apply, ensembleAnomalyMatrix_apply,
    smul_eq_mul]
/-- Row-sum centering identity $\sum_{n=1}^N Y_{i, n} = 0$ for $N \ge 1$. -/
theorem sum_normalizedAnomalyMatrix_eq_zero {N : ℕ} (hN : 0 < N) {ι : Type*}
    (x : Fin N → ι → ℝ) (i : ι) :
    ∑ n : Fin N, normalizedAnomalyMatrix x i n = 0 := by
  simp only [normalizedAnomalyMatrix_apply, ← Finset.mul_sum]
  have hsum : ∑ n : Fin N, (x n i - ensembleMean x i) = 0 := by
    simpa only [ensembleAnomalyMatrix_apply] using sum_ensembleAnomalyMatrix_eq_zero hN x i
  rw [hsum, mul_zero]
/-- Matrix-vector centering identity $Y \mathbf{1}_N = 0$ for $N \ge 1$. -/
theorem normalizedAnomalyMatrix_mulVec_ones {N : ℕ} (hN : 0 < N) {ι : Type*}
    (x : Fin N → ι → ℝ) :
    (normalizedAnomalyMatrix x).mulVec (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
  rw [normalizedAnomalyMatrix_def, Matrix.smul_mulVec, ensembleAnomalyMatrix_mulVec_ones hN x,
    smul_zero]
/-- Cross-covariance outer-product factorization $\widehat{C}_{zy} = Z Y^\top$ in terms of
`normalizedAnomalyMatrix` for $N \ge 2$. -/
theorem normalizedAnomalyMatrix_mul_transpose_cross {N : ℕ} (hN : 2 ≤ N) {dz dy : Type*}
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) :
    normalizedAnomalyMatrix zf * (normalizedAnomalyMatrix yf)ᵀ =
      ensembleCrossCovarianceMatrix zf yf := by
  rw [normalizedAnomalyMatrix_def, normalizedAnomalyMatrix_def, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (cast_sub_one_pos hN).le, ← ensembleCrossCovarianceMatrix_def]
/-- Sample-covariance outer-product factorization $\widehat{C}_{yy} = Y Y^\top$ in terms of
`normalizedAnomalyMatrix` for $N \ge 2$. -/
theorem normalizedAnomalyMatrix_mul_transpose {N : ℕ} (hN : 2 ≤ N) {dy : Type*}
    (yf : Fin N → dy → ℝ) :
    normalizedAnomalyMatrix yf * (normalizedAnomalyMatrix yf)ᵀ = ensembleCovarianceMatrix yf := by
  rw [normalizedAnomalyMatrix_mul_transpose_cross hN yf yf, ensembleCrossCovarianceMatrix_self]
/-- Factorized innovation covariance $\widehat{C}_{yy} + R = R + Y Y^\top$ for $N \ge 2$. -/
theorem enkfInnovationCov_eq_add_mul_transpose {N : ℕ} (hN : 2 ≤ N) {dy : Type*}
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) :
    enkfInnovationCov yf R = R + normalizedAnomalyMatrix yf * (normalizedAnomalyMatrix yf)ᵀ := by
  rw [enkfInnovationCov_def, normalizedAnomalyMatrix_mul_transpose hN yf, add_comm]

/-- $N \times N$ ensemble capacitance matrix
$I_N + Y^\top R^{-1} Y \in \mathbb{R}^{N \times N}$ governing the $O(N^3)$ EnKF Woodbury inverse,
Sylvester log-determinant, and linear-system update. -/
noncomputable def enkfEnsembleCapacitance {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + (normalizedAnomalyMatrix yf)ᵀ * R⁻¹ * normalizedAnomalyMatrix yf
/-- Definitional unfolding of `enkfEnsembleCapacitance yf R`. -/
lemma enkfEnsembleCapacitance_def {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) :
    enkfEnsembleCapacitance yf R =
      1 + (normalizedAnomalyMatrix yf)ᵀ * R⁻¹ * normalizedAnomalyMatrix yf := rfl
@[simp, grind =] lemma enkfEnsembleCapacitance_apply {N : ℕ} {dy : Type*} [Fintype dy]
    [DecidableEq dy] (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) (m n : Fin N) :
    enkfEnsembleCapacitance yf R m n = (1 : Matrix (Fin N) (Fin N) ℝ) m n +
      ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹ * normalizedAnomalyMatrix yf) m n := rfl
/-- Agreement of `enkfEnsembleCapacitance yf R` with `esrfPrecisionMatrix 0 R⁻¹` applied to
`ensembleAnomalyMatrix yf` for $N \ge 2$. -/
theorem enkfEnsembleCapacitance_eq_esrfPrecisionMatrix {N : ℕ} {dy : Type*} [Fintype dy]
    [DecidableEq dy] (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) :
    enkfEnsembleCapacitance yf R = esrfPrecisionMatrix 0 R⁻¹ (ensembleAnomalyMatrix yf) := by
  rw [enkfEnsembleCapacitance_def, esrfPrecisionMatrix_def, normalizedAnomalyMatrix_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 2
  rw [← mul_inv, Real.mul_self_sqrt (cast_sub_one_pos hN).le, sub_zero, one_div]
/-- Positive definiteness of the $N \times N$ capacitance matrix $I_N + Y^\top R^{-1} Y$ for any
ensemble size $N$ whenever $R \succ 0$. -/
theorem posDef_enkfEnsembleCapacitance {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    (enkfEnsembleCapacitance yf R).PosDef := by
  rw [enkfEnsembleCapacitance_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one (n := Fin N) (R := ℝ)).add_conjTranspose_mul_posSemidef_mul
      hR.inv.posSemidef (normalizedAnomalyMatrix yf)
/-- Strict determinant positivity $\det(I_N + Y^\top R^{-1} Y) > 0$ whenever $R \succ 0$. -/
theorem det_enkfEnsembleCapacitance_pos {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    0 < (enkfEnsembleCapacitance yf R).det := (posDef_enkfEnsembleCapacitance yf hR).det_pos
/-- Matrix invertibility of $I_N + Y^\top R^{-1} Y$ whenever $R \succ 0$. -/
theorem isUnit_enkfEnsembleCapacitance {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    IsUnit (enkfEnsembleCapacitance yf R) := (posDef_enkfEnsembleCapacitance yf hR).isUnit

/-- **EnKF Sherman–Morrison–Woodbury inverse identity**: for $N \ge 2$ and $R \succ 0$,
$(\widehat{C}_{yy} + R)^{-1} = R^{-1} - R^{-1} Y (I_N + Y^\top R^{-1} Y)^{-1} Y^\top R^{-1}$. -/
theorem enkfInnovationCov_inv_eq_woodbury {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    (enkfInnovationCov yf R)⁻¹ =
      R⁻¹ - R⁻¹ * normalizedAnomalyMatrix yf * (enkfEnsembleCapacitance yf R)⁻¹ *
        (normalizedAnomalyMatrix yf)ᵀ * R⁻¹ := by
  rw [enkfInnovationCov_eq_add_mul_transpose hN yf R, enkfEnsembleCapacitance_def]
  simpa only [Matrix.mul_one, inv_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.woodbury_inv_eq_sub' (Matrix.PosDef.one (n := Fin N) (R := ℝ)) (normalizedAnomalyMatrix yf)
/-- **EnKF Sylvester determinant identity**: for $N \ge 2$ and invertible $R$,
$\det(\widehat{C}_{yy} + R) = \det(I_N + Y^\top R^{-1} Y) \det R$. -/
theorem det_enkfInnovationCov_eq_mul {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : IsUnit R) :
    (enkfInnovationCov yf R).det = (enkfEnsembleCapacitance yf R).det * R.det := by
  set Y := normalizedAnomalyMatrix yf
  have h1 : Y * Yᵀ = Y * (1 : Matrix (Fin N) (Fin N) ℝ) * Yᵀ := by rw [Matrix.mul_one]
  rw [enkfInnovationCov_eq_add_mul_transpose hN yf R, h1,
    Matrix.det_add_mul_mul_eq_mul_det Y Yᵀ hR isUnit_one, Matrix.det_one, mul_one, inv_one,
    ← enkfEnsembleCapacitance_def, mul_comm]
/-- **EnKF Sylvester log-determinant identity**: for $N \ge 2$ and $R \succ 0$,
$\log\det(\widehat{C}_{yy} + R) = \log\det(I_N + Y^\top R^{-1} Y) + \log\det R$. -/
theorem log_det_enkfInnovationCov_eq_add {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) :
    Real.log (enkfInnovationCov yf R).det =
      Real.log (enkfEnsembleCapacitance yf R).det + Real.log R.det := by
  rw [det_enkfInnovationCov_eq_mul hN yf hR.isUnit,
    Real.log_mul (det_enkfEnsembleCapacitance_pos yf hR).ne' hR.det_pos.ne']
/-- **Woodbury Mahalanobis quadratic-form reduction**: for $N \ge 2$ and $R \succ 0$, the
$d_y$-dimensional quadratic form $\delta^\top (\widehat{C}_{yy} + R)^{-1} \delta$ reduces to
$\delta^\top R^{-1} \delta - v^\top (I_N + Y^\top R^{-1} Y)^{-1} v$ with
$v = Y^\top R^{-1} \delta \in \mathbb{R}^N$. -/
theorem dotProduct_enkfInnovationCov_inv_mulVec {N : ℕ} {dy : Type*} [Fintype dy]
    [DecidableEq dy] (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef)
    (δ : dy → ℝ) :
    dotProduct δ ((enkfInnovationCov yf R)⁻¹ *ᵥ δ) = dotProduct δ (R⁻¹ *ᵥ δ) -
      dotProduct (((normalizedAnomalyMatrix yf)ᵀ * R⁻¹) *ᵥ δ)
        ((enkfEnsembleCapacitance yf R)⁻¹ *ᵥ (((normalizedAnomalyMatrix yf)ᵀ * R⁻¹) *ᵥ δ)) := by
  set Y := normalizedAnomalyMatrix yf
  set C := enkfEnsembleCapacitance yf R
  have hRinvSymm : (R⁻¹)ᵀ = R⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.inv.isHermitian.eq
  have hterm : dotProduct δ ((R⁻¹ * Y * C⁻¹ * Yᵀ * R⁻¹) *ᵥ δ) =
      dotProduct ((Yᵀ * R⁻¹) *ᵥ δ) (C⁻¹ *ᵥ ((Yᵀ * R⁻¹) *ᵥ δ)) := by
    have hassoc : (R⁻¹ * Y * C⁻¹ * Yᵀ * R⁻¹) *ᵥ δ = (R⁻¹ * Y) *ᵥ (C⁻¹ *ᵥ ((Yᵀ * R⁻¹) *ᵥ δ)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have htr : (R⁻¹ * Y)ᵀ = Yᵀ * R⁻¹ := by rw [Matrix.transpose_mul, hRinvSymm]
    rw [hassoc, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]
  rw [enkfInnovationCov_inv_eq_woodbury hN yf hR, Matrix.sub_mulVec, dotProduct_sub, hterm]
/-- **$O(N^3)$ Woodbury reformulation of the single-step EnKF Gaussian innovation log-likelihood**
for $N \ge 2$ and $R \succ 0$. -/
theorem enkfLogLikelihoodStep_eq_woodbury {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) (δ : dy → ℝ) :
    gaussianInnovLogLikelihoodStep (enkfInnovationCov yf R) δ =
      -(1 / 2 : ℝ) * ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi) +
        Real.log (enkfEnsembleCapacitance yf R).det + Real.log R.det +
        (dotProduct δ (R⁻¹ *ᵥ δ) -
          dotProduct (((normalizedAnomalyMatrix yf)ᵀ * R⁻¹) *ᵥ δ)
            ((enkfEnsembleCapacitance yf R)⁻¹ *ᵥ
              (((normalizedAnomalyMatrix yf)ᵀ * R⁻¹) *ᵥ δ)))) := by
  rw [gaussianInnovLogLikelihoodStep_def, log_det_enkfInnovationCov_eq_add hN yf hR,
    dotProduct_enkfInnovationCov_inv_mulVec hN yf hR δ]; ring

private lemma inv_smul_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ} (hr : r ≠ 0) :
    (r • (1 : Matrix ι ι ℝ))⁻¹ = r⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hr, one_smul]
private lemma posDef_smul_one {ι : Type*} [DecidableEq ι] {r : ℝ} (hr : 0 < r) :
    (r • (1 : Matrix ι ι ℝ)).PosDef := (Matrix.PosDef.one (n := ι) (R := ℝ)).smul hr

/-- Isotropic specialization $R = r I$ ($r \ne 0$) of the $N \times N$ ensemble capacitance matrix:
$I_N + Y^\top (r I)^{-1} Y = I_N + r^{-1} Y^\top Y$. -/
theorem enkfEnsembleCapacitance_smul_one {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) {r : ℝ} (hr : r ≠ 0) :
    enkfEnsembleCapacitance yf (r • (1 : Matrix dy dy ℝ)) =
      1 + r⁻¹ • ((normalizedAnomalyMatrix yf)ᵀ * normalizedAnomalyMatrix yf) := by
  rw [enkfEnsembleCapacitance_def, inv_smul_one_eq hr, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
/-- Isotropic specialization $R = r I$ ($r > 0$, $N \ge 2$) of the EnKF Woodbury inverse:
$(\widehat{C}_{yy} + r I)^{-1} = r^{-1} I - r^{-2} Y (I_N + r^{-1} Y^\top Y)^{-1} Y^\top$. -/
theorem enkfInnovationCov_inv_smul_one {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {r : ℝ} (hr : 0 < r) :
    (enkfInnovationCov yf (r • (1 : Matrix dy dy ℝ)))⁻¹ = r⁻¹ • (1 : Matrix dy dy ℝ) -
      (r⁻¹ ^ 2) • (normalizedAnomalyMatrix yf *
        (1 + r⁻¹ • ((normalizedAnomalyMatrix yf)ᵀ * normalizedAnomalyMatrix yf))⁻¹ *
          (normalizedAnomalyMatrix yf)ᵀ) := by
  rw [enkfInnovationCov_inv_eq_woodbury hN yf (posDef_smul_one hr),
    enkfEnsembleCapacitance_smul_one yf hr.ne', inv_smul_one_eq hr.ne']; congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq]
/-- Isotropic specialization $R = r I$ ($r > 0$, $N \ge 2$) of the EnKF Sylvester log-determinant:
$\log\det(\widehat{C}_{yy} + r I) = \log\det(I_N + r^{-1} Y^\top Y) + d_y \log r$. -/
theorem log_det_enkfInnovationCov_smul_one {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (yf : Fin N → dy → ℝ) {r : ℝ} (hr : 0 < r) :
    Real.log (enkfInnovationCov yf (r • (1 : Matrix dy dy ℝ))).det =
      Real.log (1 + r⁻¹ • ((normalizedAnomalyMatrix yf)ᵀ * normalizedAnomalyMatrix yf)).det +
        (Fintype.card dy : ℝ) * Real.log r := by
  rw [log_det_enkfInnovationCov_eq_add hN yf (posDef_smul_one hr),
    enkfEnsembleCapacitance_smul_one yf hr.ne', Matrix.det_smul, Matrix.det_one, mul_one,
    Real.log_pow]

/-- Direct stochastic EnKF analysis particle update
$z_t^n = \widehat{z}_t^n + \widehat{\mathcal{K}}_t (y_t + \eta_t^n - y_t^{f,n})$. -/
noncomputable def enkfAnalysisParticle {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ)
    (y η : dy → ℝ) (n : Fin N) : dz → ℝ :=
  zf n + (enkfKalmanGain zf yf R).mulVec (y + η - yf n)
/-- Definitional unfolding of `enkfAnalysisParticle zf yf R y η n`. -/
lemma enkfAnalysisParticle_def {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ)
    (y η : dy → ℝ) (n : Fin N) :
    enkfAnalysisParticle zf yf R y η n =
      zf n + (enkfKalmanGain zf yf R).mulVec (y + η - yf n) := rfl
@[simp, grind =] lemma enkfAnalysisParticle_apply {N : ℕ} {dz dy : Type*} [Fintype dy]
    [DecidableEq dy] (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ)
    (y η : dy → ℝ) (n : Fin N) (i : dz) :
    enkfAnalysisParticle zf yf R y η n i =
      zf n i + ((enkfKalmanGain zf yf R).mulVec (y + η - yf n)) i := rfl

/-- Linear-system EnKF analysis particle update
$\widehat{z}_t^n + \widehat{C}_{zy,t} R_t^{-1}(\delta_t^n - Y_t u_t^n)$ avoiding explicit matrix
inversion in $\mathbb{R}^{d_y \times d_y}$. -/
noncomputable def enkfLinearSystemParticle {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ)
    (δ : dy → ℝ) (u : Fin N → ℝ) (n : Fin N) : dz → ℝ :=
  zf n + (ensembleCrossCovarianceMatrix zf yf * R⁻¹).mulVec
    (δ - (normalizedAnomalyMatrix yf).mulVec u)
/-- Definitional unfolding of `enkfLinearSystemParticle zf yf R δ u n`. -/
lemma enkfLinearSystemParticle_def {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ)
    (δ : dy → ℝ) (u : Fin N → ℝ) (n : Fin N) :
    enkfLinearSystemParticle zf yf R δ u n =
      zf n + (ensembleCrossCovarianceMatrix zf yf * R⁻¹).mulVec
        (δ - (normalizedAnomalyMatrix yf).mulVec u) := rfl
@[simp, grind =] lemma enkfLinearSystemParticle_apply {N : ℕ} {dz dy : Type*} [Fintype dy]
    [DecidableEq dy] (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ)
    (δ : dy → ℝ) (u : Fin N → ℝ) (n : Fin N) (i : dz) :
    enkfLinearSystemParticle zf yf R δ u n i =
      zf n i + ((ensembleCrossCovarianceMatrix zf yf * R⁻¹).mulVec
        (δ - (normalizedAnomalyMatrix yf).mulVec u)) i := rfl

/-- Canonical solution $u = (I_N + Y^\top R^{-1} Y)^{-1} Y^\top R^{-1} \delta \in \mathbb{R}^N$ of
the $N \times N$ EnKF capacitance linear system. -/
noncomputable def enkfCapacitanceSol {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) (δ : dy → ℝ) : Fin N → ℝ :=
  (enkfEnsembleCapacitance yf R)⁻¹.mulVec (((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec δ)
/-- Definitional unfolding of `enkfCapacitanceSol yf R δ`. -/
lemma enkfCapacitanceSol_def {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) (δ : dy → ℝ) :
    enkfCapacitanceSol yf R δ = (enkfEnsembleCapacitance yf R)⁻¹.mulVec
      (((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec δ) := rfl
@[simp, grind =] lemma enkfCapacitanceSol_apply {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) (R : Matrix dy dy ℝ) (δ : dy → ℝ) (m : Fin N) :
    enkfCapacitanceSol yf R δ m = ((enkfEnsembleCapacitance yf R)⁻¹.mulVec
      (((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec δ)) m := rfl
/-- Equivalence `(I_N + Y^\top R^{-1} Y) u = Y^\top R^{-1} \delta ↔ u = enkfCapacitanceSol yf R δ`
whenever $R \succ 0$. -/
theorem enkfEnsembleCapacitance_mulVec_eq_iff {N : ℕ} {dy : Type*} [Fintype dy] [DecidableEq dy]
    (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) (δ : dy → ℝ) (u : Fin N → ℝ) :
    (enkfEnsembleCapacitance yf R).mulVec u = ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec δ ↔
      u = enkfCapacitanceSol yf R δ := by
  set C := enkfEnsembleCapacitance yf R
  have hCU : IsUnit C.det := (C.isUnit_iff_isUnit_det).mp (isUnit_enkfEnsembleCapacitance yf hR)
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rw [enkfCapacitanceSol_def, ← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hCU,
      Matrix.one_mulVec]
  · rintro rfl
    rw [enkfCapacitanceSol_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCU,
      Matrix.one_mulVec]
/-- Unique solvability of the $N \times N$ EnKF linear system
$(I_N + Y^\top R^{-1} Y) u = Y^\top R^{-1} \delta$ whenever $R \succ 0$. -/
theorem existsUnique_enkfEnsembleCapacitance_mulVec_eq {N : ℕ} {dy : Type*} [Fintype dy]
    [DecidableEq dy] (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ} (hR : R.PosDef) (δ : dy → ℝ) :
    ∃! u : Fin N → ℝ, (enkfEnsembleCapacitance yf R).mulVec u =
      ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec δ :=
  ⟨enkfCapacitanceSol yf R δ, (enkfEnsembleCapacitance_mulVec_eq_iff yf hR δ _).mpr rfl,
    fun u hu ↦ (enkfEnsembleCapacitance_mulVec_eq_iff yf hR δ u).mp hu⟩

/-- Woodbury-expanded form of the EnKF analysis particle update (middle expression of eq. 4.6)
for $N \ge 2$ and $R \succ 0$. -/
theorem enkfAnalysisParticle_eq_woodbury {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ}
    (hR : R.PosDef) (y η : dy → ℝ) (n : Fin N) :
    enkfAnalysisParticle zf yf R y η n = zf n + (ensembleCrossCovarianceMatrix zf yf *
      (R⁻¹ - R⁻¹ * normalizedAnomalyMatrix yf * (enkfEnsembleCapacitance yf R)⁻¹ *
        (normalizedAnomalyMatrix yf)ᵀ * R⁻¹)).mulVec (y + η - yf n) := by
  rw [enkfAnalysisParticle_def, enkfKalmanGain_def, enkfInnovationCov_inv_eq_woodbury hN yf hR]

private lemma mul_sub_woodbury_mulVec {N : ℕ} {dz dy : Type*} [Fintype dy]
    (Czy : Matrix dz dy ℝ) (Rinv : Matrix dy dy ℝ) (Y : Matrix dy (Fin N) ℝ)
    (Cinv : Matrix (Fin N) (Fin N) ℝ) (δ : dy → ℝ) :
    (Czy * (Rinv - Rinv * Y * Cinv * Yᵀ * Rinv)).mulVec δ =
      (Czy * Rinv).mulVec (δ - Y.mulVec (Cinv.mulVec ((Yᵀ * Rinv).mulVec δ))) := by
  rw [Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]; congr 1
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Equivalence of direct, Woodbury, and $N \times N$ linear-system EnKF particle updates**: for
$N \ge 2$, $R \succ 0$, and **any** $u \in \mathbb{R}^N$ solving
$(I_N + Y^\top R^{-1} Y) u = Y^\top R^{-1}(y + \eta - y^f_n)$, `enkfAnalysisParticle` equals
`enkfLinearSystemParticle`. -/
theorem enkfAnalysisParticle_eq_of_linearSystem {N : ℕ} {dz dy : Type*} [Fintype dy]
    [DecidableEq dy] (hN : 2 ≤ N) (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ)
    {R : Matrix dy dy ℝ} (hR : R.PosDef) (y η : dy → ℝ) (n : Fin N) {u : Fin N → ℝ}
    (hu : (enkfEnsembleCapacitance yf R).mulVec u =
      ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec (y + η - yf n)) :
    enkfAnalysisParticle zf yf R y η n =
      enkfLinearSystemParticle zf yf R (y + η - yf n) u n := by
  have hu_eq : u = enkfCapacitanceSol yf R (y + η - yf n) :=
    (enkfEnsembleCapacitance_mulVec_eq_iff yf hR (y + η - yf n) u).mp hu
  rw [enkfAnalysisParticle_eq_woodbury hN zf yf hR y η n, enkfLinearSystemParticle_def, hu_eq,
    enkfCapacitanceSol_def, mul_sub_woodbury_mulVec]

/-- Ensemble-subspace push-through formula for the empirical EnKF Kalman gain: for $N \ge 2$ and
$R \succ 0$, $\widehat{\mathcal{K}} = Z (I_N + Y^\top R^{-1} Y)^{-1} Y^\top R^{-1}$. -/
theorem enkfKalmanGain_eq_subspace {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]
    (hN : 2 ≤ N) (zf : Fin N → dz → ℝ) (yf : Fin N → dy → ℝ) {R : Matrix dy dy ℝ}
    (hR : R.PosDef) :
    enkfKalmanGain zf yf R = normalizedAnomalyMatrix zf * (enkfEnsembleCapacitance yf R)⁻¹ *
      (normalizedAnomalyMatrix yf)ᵀ * R⁻¹ := by
  have h1 : R + normalizedAnomalyMatrix yf * (normalizedAnomalyMatrix yf)ᵀ =
      R + normalizedAnomalyMatrix yf * (1 : Matrix (Fin N) (Fin N) ℝ) *
        (normalizedAnomalyMatrix yf)ᵀ := by rw [Matrix.mul_one]
  have hC : IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ)⁻¹ +
      (normalizedAnomalyMatrix yf)ᵀ * R⁻¹ * normalizedAnomalyMatrix yf) := by
    simpa only [inv_one, ← enkfEnsembleCapacitance_def] using isUnit_enkfEnsembleCapacitance yf hR
  have hpush : (normalizedAnomalyMatrix yf)ᵀ *
      (R + normalizedAnomalyMatrix yf * (normalizedAnomalyMatrix yf)ᵀ)⁻¹ =
      (enkfEnsembleCapacitance yf R)⁻¹ * (normalizedAnomalyMatrix yf)ᵀ * R⁻¹ := by
    rw [h1, enkfEnsembleCapacitance_def]
    simpa only [inv_one, Matrix.one_mul] using
      Matrix.mul_woodbury_inv_eq (A₁ := R) (A₂ := normalizedAnomalyMatrix yf)
        (A₃ := (1 : Matrix (Fin N) (Fin N) ℝ)) (A₄ := (normalizedAnomalyMatrix yf)ᵀ)
        hR.isUnit isUnit_one hC
  rw [enkfKalmanGain_def, ← normalizedAnomalyMatrix_mul_transpose_cross hN zf yf,
    enkfInnovationCov_eq_add_mul_transpose hN yf R,
    Matrix.mul_assoc (normalizedAnomalyMatrix zf), hpush]
  simp only [Matrix.mul_assoc]

end WoodburyComputationalEfficiency

/-! ### 3. Latent Space Scale Non-Identifiability (Erratum #2) & Augmented Tikhonov Model -/
section LatentScaleNonIdentifiability

/-- Output-rescaled decoder $\widetilde{D}_c(w) = c^{-1} \cdot D(w)$ appearing literally in Section
4.3 (line 441). -/
noncomputable def outputRescaledDecoder {E F : Type*} [SMul ℝ F] (c : ℝ) (D : E → F) : E → F :=
  fun w ↦ c⁻¹ • D w
/-- Definitional unfolding of `outputRescaledDecoder c D`. -/
lemma outputRescaledDecoder_def {E F : Type*} [SMul ℝ F] (c : ℝ) (D : E → F) :
    outputRescaledDecoder c D = fun w ↦ c⁻¹ • D w := rfl
@[simp, grind =] lemma outputRescaledDecoder_apply {E F : Type*} [SMul ℝ F] (c : ℝ)
    (D : E → F) (w : E) : outputRescaledDecoder c D w = c⁻¹ • D w := rfl

/-- Input-rescaled decoder $\widehat{D}_c(w) = D(c^{-1} \cdot w)$, repairing Section 4.3 (line 441)
for general nonlinear decoders by absorbing $c^{-1}$ into the input scaling. -/
noncomputable def inputRescaledDecoder {E F : Type*} [SMul ℝ E] (c : ℝ) (D : E → F) : E → F :=
  fun w ↦ D (c⁻¹ • w)
/-- Definitional unfolding of `inputRescaledDecoder c D`. -/
lemma inputRescaledDecoder_def {E F : Type*} [SMul ℝ E] (c : ℝ) (D : E → F) :
    inputRescaledDecoder c D = fun w ↦ D (c⁻¹ • w) := rfl
@[simp, grind =] lemma inputRescaledDecoder_apply {E F : Type*} [SMul ℝ E] (c : ℝ)
    (D : E → F) (w : E) : inputRescaledDecoder c D w = D (c⁻¹ • w) := rfl

/-- **Disproof of literal output rescaling on smooth nonlinear decoders (Erratum #2)**: there exist
a $C^\infty$ nonlinear decoder $D : \mathbb{R}^1 \to \mathbb{R}^1$, a nonzero latent vector $z$, and
a nonzero scalar $c$ such that $c^{-1} D(c z) \ne D(z)$. -/
theorem exists_nonlinear_decoder_outputRescaled_ne :
    ∃ (D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (z : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
      ContDiff ℝ ⊤ D ∧ z ≠ 0 ∧ c ≠ 0 ∧ outputRescaledDecoder c D (c • z) ≠ D z := by
  let e := EuclideanSpace.equiv (Fin 1) ℝ
  let D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun w ↦ e.symm (fun i ↦ (e w i) ^ 3)
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hD_smooth : ContDiff ℝ ⊤ D := e.symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 3)
  have hz : z ≠ 0 := fun h0 ↦ by
    have hval : z.ofLp 0 = 0 := by rw [h0]; rfl
    norm_num [z] at hval
  refine ⟨D, z, 2, hD_smooth, hz, two_ne_zero, fun heq ↦ ?_⟩
  have hval : (outputRescaledDecoder 2 D ((2 : ℝ) • z)).ofLp 0 = (D z).ofLp 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
  change (2 : ℝ)⁻¹ * ((2 * 1 : ℝ) ^ 3) = (1 : ℝ) ^ 3 at hval; norm_num at hval

/-- **Sharp characterization of output-rescaling invariance**: for $c \ne 0$ on real vector spaces
$E$ and $F$, `outputRescaledDecoder c D (c • z) = D z` holds for all $z \in E$ if and only if $D$
is $1$-homogeneous at scale $c$ ($D(c z) = c D(z)$ for all $z$). -/
theorem forall_outputRescaledDecoder_apply_smul_eq_iff {E F : Type*} [AddCommMonoid E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] {c : ℝ} (hc : c ≠ 0) (D : E → F) :
    (∀ z : E, outputRescaledDecoder c D (c • z) = D z) ↔ ∀ z : E, D (c • z) = c • D z := by
  refine ⟨fun h z ↦ ?_, fun h z ↦ by rw [outputRescaledDecoder_apply, h z, inv_smul_smul₀ hc]⟩
  calc D (c • z) = (c * c⁻¹) • D (c • z) := by rw [mul_inv_cancel₀ hc, one_smul]
    _ = c • outputRescaledDecoder c D (c • z) := by rw [outputRescaledDecoder_apply, smul_smul]
    _ = c • D z := by rw [h z]
/-- Every $\mathbb{R}$-linear decoder $D : E \to_{\mathbb{R}} F$ satisfies
`outputRescaledDecoder c D (c • z) = D z` for $c \ne 0$. -/
theorem outputRescaledDecoder_linearMap_apply_smul {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {c : ℝ} (hc : c ≠ 0) (D : E →ₗ[ℝ] F) (z : E) :
    outputRescaledDecoder c D (c • z) = D z := by
  rw [outputRescaledDecoder_apply, map_smul, inv_smul_smul₀ hc]
/-- **Universal nonlinear input-rescaling identity**: for **every** (arbitrarily nonlinear) decoder
$D : E \to F$ and $c \ne 0$, `inputRescaledDecoder c D (c • z) = D z`. -/
@[grind =] theorem inputRescaledDecoder_apply_smul {E F : Type*} [MulAction ℝ E] {c : ℝ}
    (hc : c ≠ 0) (D : E → F) (z : E) : inputRescaledDecoder c D (c • z) = D z := by
  rw [inputRescaledDecoder_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
/-- **Unbounded latent-norm growth under nonlinear input rescaling**: for any normed latent space
$E$, any decoder $D : E \to F$, any nonzero $z \in E$, and any threshold $M \in \mathbb{R}$, there
exists $c \ne 0$ such that $\|c \cdot z\| > M$ while `inputRescaledDecoder c D (c • z) = D z`. -/
theorem exists_inputRescaledDecoder_norm_gt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : E → F) {z : E} (hz : z ≠ 0) (M : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ M < ‖c • z‖ ∧ inputRescaledDecoder c D (c • z) = D z := by
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let c : ℝ := (max M 0 + 1) / ‖z‖
  have hc_pos : 0 < c := div_pos (by positivity) hznorm
  refine ⟨c, hc_pos.ne', ?_, inputRescaledDecoder_apply_smul hc_pos.ne' D z⟩
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hznorm.ne']
  linarith [le_max_left M 0]

end LatentScaleNonIdentifiability

section AugmentedTikhonovRegularization

/-- Augmented observation vector $y^{\mathrm{aug}} = [y^\top, 0^\top]^\top \in
\mathbb{R}^{d_y \oplus d_z}$. -/
noncomputable def augmentedObsVec {dy dz : Type*} (y : EuclideanSpace ℝ dy) :
    EuclideanSpace ℝ (dy ⊕ dz) :=
  WithLp.toLp 2 (Sum.elim y.ofLp (0 : dz → ℝ))
/-- Definitional unfolding of `augmentedObsVec y`. -/
lemma augmentedObsVec_def {dy dz : Type*} (y : EuclideanSpace ℝ dy) :
    (augmentedObsVec y : EuclideanSpace ℝ (dy ⊕ dz)) =
      WithLp.toLp 2 (Sum.elim y.ofLp (0 : dz → ℝ)) := rfl
@[simp, grind =] lemma augmentedObsVec_inl {dy dz : Type*} (y : EuclideanSpace ℝ dy) (i : dy) :
    (augmentedObsVec y : EuclideanSpace ℝ (dy ⊕ dz)).ofLp (Sum.inl i) = y.ofLp i := rfl
@[simp, grind =] lemma augmentedObsVec_inr {dy dz : Type*} (y : EuclideanSpace ℝ dy) (j : dz) :
    (augmentedObsVec y : EuclideanSpace ℝ (dy ⊕ dz)).ofLp (Sum.inr j) = 0 := rfl

/-- Augmented observation map
$\mathcal{H}^{\mathrm{aug}}(z) = [\mathcal{H}(z)^\top, z^\top]^\top \in
\mathbb{R}^{d_y \oplus d_z}$. -/
noncomputable def augmentedObsOp {dy dz : Type*}
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) (z : EuclideanSpace ℝ dz) :
    EuclideanSpace ℝ (dy ⊕ dz) :=
  WithLp.toLp 2 (Sum.elim (obsOp z).ofLp z.ofLp)
/-- Definitional unfolding of `augmentedObsOp obsOp z`. -/
lemma augmentedObsOp_def {dy dz : Type*}
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) (z : EuclideanSpace ℝ dz) :
    augmentedObsOp obsOp z = WithLp.toLp 2 (Sum.elim (obsOp z).ofLp z.ofLp) := rfl
@[simp, grind =] lemma augmentedObsOp_inl {dy dz : Type*}
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) (z : EuclideanSpace ℝ dz) (i : dy) :
    (augmentedObsOp obsOp z).ofLp (Sum.inl i) = (obsOp z).ofLp i := rfl
@[simp, grind =] lemma augmentedObsOp_inr {dy dz : Type*}
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) (z : EuclideanSpace ℝ dz) (j : dz) :
    (augmentedObsOp obsOp z).ofLp (Sum.inr j) = z.ofLp j := rfl

/-- Block-diagonal augmented observation noise covariance
$R^{\mathrm{aug}} = \mathrm{diag}(R, \sigma^2 I_{d_z}) \in
\mathbb{R}^{(d_y \oplus d_z) \times (d_y \oplus d_z)}$. -/
def augmentedObsCov {dy dz : Type*} [DecidableEq dz] (R : Matrix dy dy ℝ) (σ : ℝ) :
    Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ :=
  Matrix.fromBlocks R 0 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ))
/-- Definitional unfolding of `augmentedObsCov R σ`. -/
lemma augmentedObsCov_def {dy dz : Type*} [DecidableEq dz] (R : Matrix dy dy ℝ) (σ : ℝ) :
    (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ) =
      Matrix.fromBlocks R 0 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ)) := rfl
@[simp, grind =] lemma augmentedObsCov_inl_inl {dy dz : Type*} [DecidableEq dz]
    (R : Matrix dy dy ℝ) (σ : ℝ) (i₁ i₂ : dy) :
    (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ) (Sum.inl i₁) (Sum.inl i₂) = R i₁ i₂ := rfl
@[simp, grind =] lemma augmentedObsCov_inl_inr {dy dz : Type*} [DecidableEq dz]
    (R : Matrix dy dy ℝ) (σ : ℝ) (i : dy) (j : dz) :
    augmentedObsCov R σ (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma augmentedObsCov_inr_inl {dy dz : Type*} [DecidableEq dz]
    (R : Matrix dy dy ℝ) (σ : ℝ) (j : dz) (i : dy) :
    augmentedObsCov R σ (Sum.inr j) (Sum.inl i) = 0 := rfl
@[simp, grind =] lemma augmentedObsCov_inr_inr {dy dz : Type*} [DecidableEq dz]
    (R : Matrix dy dy ℝ) (σ : ℝ) (j₁ j₂ : dz) :
    augmentedObsCov R σ (Sum.inr j₁) (Sum.inr j₂) = ((σ ^ 2) • (1 : Matrix dz dz ℝ)) j₁ j₂ := rfl

private lemma fromBlocks_diag_dotProduct_mulVec {dy dz : Type*} [Fintype dy] [Fintype dz]
    (A : Matrix dy dy ℝ) (D : Matrix dz dz ℝ) (v : dy ⊕ dz → ℝ) :
    dotProduct v ((Matrix.fromBlocks A 0 0 D) *ᵥ v) =
      dotProduct (v ∘ Sum.inl) (A *ᵥ (v ∘ Sum.inl)) +
        dotProduct (v ∘ Sum.inr) (D *ᵥ (v ∘ Sum.inr)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Function.comp_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add]
private lemma isHermitian_fromBlocks_diag {dy dz : Type*} {A : Matrix dy dy ℝ}
    {D : Matrix dz dz ℝ} (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (Matrix.fromBlocks A 0 0 D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose]
  have hA' : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hD' : Dᵀ = D := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.eq
  rw [hA', hD', Matrix.transpose_zero, Matrix.transpose_zero]
private lemma posSemidef_fromBlocks_diag {dy dz : Type*} [Finite dy] [Finite dz]
    {A : Matrix dy dy ℝ} {D : Matrix dz dz ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let _ := Fintype.ofFinite dy; let _ := Fintype.ofFinite dz
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fromBlocks_diag hA.isHermitian hD.isHermitian, fun v ↦ ?_⟩
  rw [star_trivial, fromBlocks_diag_dotProduct_mulVec]
  exact add_nonneg (by simpa using hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
    (by simpa using hD.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

/-- Positive semidefiniteness of `augmentedObsCov R σ` for any $R \succeq 0$ and
$\sigma \in \mathbb{R}$. -/
theorem posSemidef_augmentedObsCov {dy dz : Type*} [Finite dy] [Finite dz] [DecidableEq dz]
    {R : Matrix dy dy ℝ} (hR : R.PosSemidef) (σ : ℝ) :
    (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).PosSemidef :=
  posSemidef_fromBlocks_diag hR ((Matrix.PosSemidef.one (n := dz) (R := ℝ)).smul (sq_nonneg σ))
/-- Positive definiteness of `augmentedObsCov R σ` whenever $R \succ 0$ and $\sigma \ne 0$. -/
theorem posDef_augmentedObsCov {dy dz : Type*} [Finite dy] [Finite dz] [DecidableEq dz]
    {R : Matrix dy dy ℝ} (hR : R.PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).PosDef := by
  let _ := Fintype.ofFinite dy; let _ := Fintype.ofFinite dz
  have hD : ((σ ^ 2) • (1 : Matrix dz dz ℝ)).PosDef :=
    (Matrix.PosDef.one (n := dz) (R := ℝ)).smul (sq_pos_of_ne_zero hσ)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fromBlocks_diag hR.isHermitian hD.isHermitian, fun v hv ↦ ?_⟩
  rw [star_trivial, augmentedObsCov_def, fromBlocks_diag_dotProduct_mulVec]
  have hsplit : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! h
    exact hv (funext fun k ↦ by cases k with
      | inl i => exact congrFun h.1 i
      | inr j => exact congrFun h.2 j)
  rcases hsplit with hinl | hinr
  · exact add_pos_of_pos_of_nonneg (by simpa using hR.dotProduct_mulVec_pos hinl)
      (by simpa using hD.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))
  · exact add_pos_of_nonneg_of_pos (by simpa using hR.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa using hD.dotProduct_mulVec_pos hinr)

/-- Block-diagonal inverse $(R^{\mathrm{aug}})^{-1} = \mathrm{diag}(R^{-1}, \sigma^{-2} I_{d_z})$
whenever $R \succ 0$ and $\sigma \ne 0$. -/
theorem augmentedObsCov_inv {dy dz : Type*} [Fintype dy] [Fintype dz] [DecidableEq dy]
    [DecidableEq dz] {R : Matrix dy dy ℝ} (hR : R.PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ)⁻¹ =
      Matrix.fromBlocks R⁻¹ 0 0 ((σ ^ 2)⁻¹ • (1 : Matrix dz dz ℝ)) := by
  refine Matrix.inv_eq_right_inv ?_
  have hRU : IsUnit R.det := (R.isUnit_iff_isUnit_det).mp hR.isUnit
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRU
  have hDD : ((σ ^ 2) • (1 : Matrix dz dz ℝ)) * ((σ ^ 2)⁻¹ • (1 : Matrix dz dz ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul]
  rw [augmentedObsCov_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hRR, hDD, Matrix.fromBlocks_one]
/-- Block determinant $\det(R^{\mathrm{aug}}) = \det R \cdot (\sigma^2)^{d_z}$. -/
theorem augmentedObsCov_det {dy dz : Type*} [Fintype dy] [Fintype dz] [DecidableEq dy]
    [DecidableEq dz] (R : Matrix dy dy ℝ) (σ : ℝ) :
    (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).det =
      R.det * (σ ^ 2) ^ Fintype.card dz := by
  rw [augmentedObsCov_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one]
/-- Block log-determinant
$\log\det(R^{\mathrm{aug}}) = \log\det R + d_z \log(\sigma^2)$ whenever $R \succ 0$ and
$\sigma \ne 0$. -/
theorem log_det_augmentedObsCov {dy dz : Type*} [Fintype dy] [Fintype dz] [DecidableEq dy]
    [DecidableEq dz] {R : Matrix dy dy ℝ} (hR : R.PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    Real.log (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).det =
      Real.log R.det + (Fintype.card dz : ℝ) * Real.log (σ ^ 2) := by
  rw [augmentedObsCov_det, Real.log_mul hR.det_pos.ne' (pow_ne_zero _ (pow_ne_zero 2 hσ)),
    Real.log_pow]

/-- **Tikhonov Mahalanobis quadratic decomposition**: for $R \succ 0$ and $\sigma \ne 0$, the
augmented Mahalanobis inner product splits into the original observation mismatch plus the latent
$L^2$-penalty $\sigma^{-2} \|z\|^2$. -/
theorem inner_augmentedObsCov_inv_eq_add {dy dz : Type*} [Fintype dy] [Fintype dz]
    [DecidableEq dy] [DecidableEq dz] {R : Matrix dy dy ℝ} (hR : R.PosDef) {σ : ℝ} (hσ : σ ≠ 0)
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (y : EuclideanSpace ℝ dy) (z : EuclideanSpace ℝ dz) :
    ⟪augmentedObsVec y - augmentedObsOp obsOp z,
      (augmentedObsCov R σ)⁻¹.toEuclideanLin (augmentedObsVec y - augmentedObsOp obsOp z)⟫ =
      ⟪y - obsOp z, R⁻¹.toEuclideanLin (y - obsOp z)⟫ + (σ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
  set w : EuclideanSpace ℝ (dy ⊕ dz) := augmentedObsVec y - augmentedObsOp obsOp z
  have hwinl : w.ofLp ∘ Sum.inl = (y - obsOp z).ofLp := funext fun _ ↦ rfl
  have hwinr : w.ofLp ∘ Sum.inr = (-z).ofLp := funext fun j ↦ by
    change (0 : ℝ) - z.ofLp j = -z.ofLp j; ring
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    augmentedObsCov_inv hR hσ, fromBlocks_diag_dotProduct_mulVec, hwinl, hwinr]
  congr 1
  have hsum : ∑ j : dz, (-z).ofLp j * (-z).ofLp j = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (-z.ofLp j) * (-z.ofLp j) = (z.ofLp j) ^ 2; ring
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, hsum]

/-- **Gaussian likelihood-prior density factorization for the augmented observation model**: for
$R \succ 0$ and $\sigma \ne 0$,
$\mathcal{N}(y^{\mathrm{aug}}; \mathcal{H}^{\mathrm{aug}}(z), R^{\mathrm{aug}}) =
\mathcal{N}(y; \mathcal{H}(z), R) \cdot \mathcal{N}(z; 0, \sigma^2 I_{d_z})$. -/
theorem multivariateGaussianPDFReal_augmentedObs_eq_mul {dy dz : Type*} [Fintype dy]
    [Fintype dz] [DecidableEq dy] [DecidableEq dz] {R : Matrix dy dy ℝ} (hR : R.PosDef) {σ : ℝ}
    (hσ : σ ≠ 0) (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (y : EuclideanSpace ℝ dy) (z : EuclideanSpace ℝ dz) :
    TauCeti.Probability.multivariateGaussianPDFReal
        (augmentedObsOp obsOp z) (augmentedObsCov R σ) (augmentedObsVec y) =
      TauCeti.Probability.multivariateGaussianPDFReal (obsOp z) R y *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          ((σ ^ 2) • (1 : Matrix dz dz ℝ)) z := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcard : -(Fintype.card (dy ⊕ dz) : ℝ) / 2 =
      -(Fintype.card dy : ℝ) / 2 + -(Fintype.card dz : ℝ) / 2 := by
    rw [Fintype.card_sum, Nat.cast_add]; ring
  have hconst : (2 * Real.pi) ^ (-(Fintype.card (dy ⊕ dz) : ℝ) / 2) =
      (2 * Real.pi) ^ (-(Fintype.card dy : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card dz : ℝ) / 2) := by rw [hcard, Real.rpow_add h2pi]
  have hdet_eq : (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).det =
      R.det * ((σ ^ 2) • (1 : Matrix dz dz ℝ)).det := by
    rw [augmentedObsCov_def, Matrix.det_fromBlocks_zero₂₁]
  have hdet_rpow : (augmentedObsCov R σ : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).det ^ (-(1 : ℝ) / 2) =
      R.det ^ (-(1 : ℝ) / 2) * ((σ ^ 2) • (1 : Matrix dz dz ℝ)).det ^ (-(1 : ℝ) / 2) := by
    rw [hdet_eq, Real.mul_rpow hR.det_pos.le]
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_nonneg (sq_nonneg σ) _
  have hz_quad : ⟪z - 0, ((σ ^ 2) • (1 : Matrix dz dz ℝ))⁻¹.toEuclideanLin (z - 0)⟫ =
      (σ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    rw [sub_zero, inner_toEuclideanLin_eq_dotProduct, inv_smul_one_eq (pow_ne_zero 2 hσ),
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
      EuclideanSpace.real_norm_sq_eq]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (sq (z.ofLp j)).symm)
  have hexp : Real.exp (-⟪augmentedObsVec y - augmentedObsOp obsOp z,
        (augmentedObsCov R σ)⁻¹.toEuclideanLin (augmentedObsVec y - augmentedObsOp obsOp z)⟫ / 2) =
      Real.exp (-⟪y - obsOp z, R⁻¹.toEuclideanLin (y - obsOp z)⟫ / 2) *
        Real.exp (-⟪z - 0, ((σ ^ 2) • (1 : Matrix dz dz ℝ))⁻¹.toEuclideanLin (z - 0)⟫ / 2) := by
    rw [inner_augmentedObsCov_inv_eq_add hR hσ obsOp y z, hz_quad, ← Real.exp_add]; congr 1; ring
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def
        (augmentedObsOp obsOp z) (augmentedObsCov R σ)) (augmentedObsVec y),
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (obsOp z) R) y,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def
        (0 : EuclideanSpace ℝ dz) ((σ ^ 2) • (1 : Matrix dz dz ℝ))) z,
    hconst, hdet_rpow, hexp]; ring

/-- Coordinatewise independent centered Gaussian prior factorization (Section 4.3, line 453): for
$\sigma \ne 0$,
$\mathcal{N}(z; 0, \sigma^2 I_{d_z}) = \prod_{j \in d_z} \mathcal{N}(z_j; 0, \sigma^2)$. -/
theorem multivariateGaussianPDFReal_smul_one_eq_prod {dz : Type*} [Fintype dz] [DecidableEq dz]
    {σ : ℝ} (hσ : σ ≠ 0) (z : EuclideanSpace ℝ dz) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ)) z =
      ∏ j : dz, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (z.ofLp j) := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hconst1 : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ Fintype.card dz =
      (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card dz : ℝ) / 2) :=
    Real.inv_sqrt_pow_eq_rpow (mul_pos h2pi hσ2_pos).le _
  have hconst2 : (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card dz : ℝ) / 2) =
      (2 * Real.pi) ^ (-(Fintype.card dz : ℝ) / 2) *
        ((σ ^ 2) ^ Fintype.card dz) ^ (-(1 : ℝ) / 2) := by
    rw [Real.mul_rpow h2pi.le hσ2_pos.le, ← Real.rpow_natCast (σ ^ 2),
      ← Real.rpow_mul hσ2_pos.le]; congr 2; ring
  have hz_quad : ⟪z - 0, ((σ ^ 2) • (1 : Matrix dz dz ℝ))⁻¹.toEuclideanLin (z - 0)⟫ =
      (σ ^ 2)⁻¹ * ∑ j : dz, (z.ofLp j) ^ 2 := by
    rw [sub_zero, inner_toEuclideanLin_eq_dotProduct, inv_smul_one_eq hσ2_pos.ne',
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (sq (z.ofLp j)).symm)
  have hprod_step : ∀ j : dz, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (z.ofLp j) =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(z.ofLp j) ^ 2 / (2 * σ ^ 2)) := fun j ↦ by
    rw [congrFun (gaussianPDFReal_def 0 ⟨σ ^ 2, sq_nonneg σ⟩) (z.ofLp j)]
    simp only [sub_zero]; rfl
  simp_rw [hprod_step]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, hconst1,
    hconst2, congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def
      (0 : EuclideanSpace ℝ dz) ((σ ^ 2) • (1 : Matrix dz dz ℝ))) z,
    Matrix.det_smul, Matrix.det_one, mul_one, hz_quad]
  congr 2; rw [← Finset.sum_div, Finset.sum_neg_distrib]; ring

/-- Pointwise algebraic equivalence between the two-equation extended observation system
($y = \mathcal{H}(z) + \eta$, $0 = z + \epsilon$) and the single augmented observation equation
$y^{\mathrm{aug}} = \mathcal{H}^{\mathrm{aug}}(z) + [\eta^\top, \epsilon^\top]^\top$. -/
theorem augmentedObsVec_eq_add_iff {dy dz : Type*}
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) (y η : EuclideanSpace ℝ dy)
    (z ε : EuclideanSpace ℝ dz) :
    y = obsOp z + η ∧ (0 : EuclideanSpace ℝ dz) = z + ε ↔
      augmentedObsVec y = augmentedObsOp obsOp z + WithLp.toLp 2 (Sum.elim η.ofLp ε.ofLp) := by
  refine ⟨fun ⟨hy, hz⟩ ↦ ?_, fun haug ↦ ⟨?_, ?_⟩⟩
  · ext k; cases k with
    | inl i => exact congrArg (fun v : EuclideanSpace ℝ dy ↦ v.ofLp i) hy
    | inr j => exact congrArg (fun v : EuclideanSpace ℝ dz ↦ v.ofLp j) hz
  · ext i; exact congrArg (fun v : EuclideanSpace ℝ (dy ⊕ dz) ↦ v.ofLp (Sum.inl i)) haug
  · ext j; exact congrArg (fun v : EuclideanSpace ℝ (dy ⊕ dz) ↦ v.ofLp (Sum.inr j)) haug

/-- **Joint Gaussian law of the augmented observation noise**: if $\eta \sim \mathcal{N}(0, R)$
($R \succeq 0$) and $\epsilon \sim \mathcal{N}(0, \sigma^2 I_{d_z})$ are independent on a
probability space $(\Omega, P)$, then the stacked noise vector
$\eta^{\mathrm{aug}}(\omega) = [\eta(\omega)^\top, \epsilon(\omega)^\top]^\top$ has law
$\mathcal{N}(0, R^{\mathrm{aug}})$. -/
theorem hasLaw_augmentedNoise_multivariateGaussian {Ω dy dz : Type*} [MeasurableSpace Ω]
    [Fintype dy] [Fintype dz] [DecidableEq dy] [DecidableEq dz] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Ω → EuclideanSpace ℝ dy} {ε : Ω → EuclideanSpace ℝ dz}
    {R : Matrix dy dy ℝ} (hR : R.PosSemidef) (σ : ℝ) (hindep : IndepFun η ε P)
    (hη : HasLaw η (multivariateGaussian 0 R) P)
    (hε : HasLaw ε (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ))) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim (η ω).ofLp (ε ω).ofLp))
      (multivariateGaussian 0 (augmentedObsCov R σ)) P := by
  let L₁ : Matrix (dy ⊕ dz) dy ℝ := (1 : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).submatrix id Sum.inl
  let L₂ : Matrix (dy ⊕ dz) dz ℝ := (1 : Matrix (dy ⊕ dz) (dy ⊕ dz) ℝ).submatrix id Sum.inr
  have hL₁_apply : ∀ x : EuclideanSpace ℝ dy,
      L₁.toEuclideanLin x = WithLp.toLp 2 (Sum.elim x.ofLp (0 : dz → ℝ)) := fun x ↦ by
    ext k; cases k <;> simp [L₁, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hL₂_apply : ∀ z : EuclideanSpace ℝ dz,
      L₂.toEuclideanLin z = WithLp.toLp 2 (Sum.elim (0 : dy → ℝ) z.ofLp) := fun z ↦ by
    ext k; cases k <;> simp [L₂, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hL₁_cov : L₁ * R * L₁ᵀ = Matrix.fromBlocks R 0 0 (0 : Matrix dz dz ℝ) := by
    ext k₁ k₂; cases k₁ <;> cases k₂ <;> simp [L₁, Matrix.mul_apply, Matrix.one_apply]
  have hL₂_cov : L₂ * ((σ ^ 2) • (1 : Matrix dz dz ℝ)) * L₂ᵀ =
      Matrix.fromBlocks (0 : Matrix dy dy ℝ) 0 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ)) := by
    ext k₁ k₂; cases k₁ <;> cases k₂ <;> simp [L₂, Matrix.mul_apply, Matrix.one_apply]
  have hε_psd : ((σ ^ 2) • (1 : Matrix dz dz ℝ)).PosSemidef :=
    (Matrix.PosSemidef.one (n := dz) (R := ℝ)).smul (sq_nonneg σ)
  have hL₁_meas : Measurable (fun x : EuclideanSpace ℝ dy ↦ L₁.toEuclideanLin x) :=
    L₁.toEuclideanLin.toContinuousLinearMap.measurable
  have hL₂_meas : Measurable (fun z : EuclideanSpace ℝ dz ↦ L₂.toEuclideanLin z) :=
    L₂.toEuclideanLin.toContinuousLinearMap.measurable
  have hL₁_law : HasLaw (fun x : EuclideanSpace ℝ dy ↦ L₁.toEuclideanLin x)
      (multivariateGaussian 0 (Matrix.fromBlocks R 0 0 (0 : Matrix dz dz ℝ)))
      (multivariateGaussian 0 R) :=
    ⟨hL₁_meas.aemeasurable, by simpa only [add_zero, map_zero, hL₁_cov] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ dy) hR L₁ 0⟩
  have hL₂_law : HasLaw (fun z : EuclideanSpace ℝ dz ↦ L₂.toEuclideanLin z)
      (multivariateGaussian 0
        (Matrix.fromBlocks (0 : Matrix dy dy ℝ) 0 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ))))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ))) :=
    ⟨hL₂_meas.aemeasurable, by simpa only [add_zero, map_zero, hL₂_cov] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ dz) hε_psd L₂ 0⟩
  have hη₁ := hL₁_law.fun_comp hη
  have hε₂ := hL₂_law.fun_comp hε
  have hind₁₂ := hindep.comp hL₁_meas hL₂_meas
  have hsum_eq : (fun ω ↦ WithLp.toLp 2 (Sum.elim (η ω).ofLp (ε ω).ofLp)) =
      ((fun ω ↦ L₁.toEuclideanLin (η ω)) + (fun ω ↦ L₂.toEuclideanLin (ε ω))) := by
    funext ω; ext k; rw [Pi.add_apply, PiLp.add_apply, hL₁_apply, hL₂_apply]; cases k <;> simp
  have hadd_law : HasLaw ((fun ω ↦ L₁.toEuclideanLin (η ω)) + (fun ω ↦ L₂.toEuclideanLin (ε ω)))
      (multivariateGaussian 0 (Matrix.fromBlocks R 0 0 (0 : Matrix dz dz ℝ)) ∗
        multivariateGaussian 0
          (Matrix.fromBlocks (0 : Matrix dy dy ℝ) 0 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ)))) P :=
    ⟨hη₁.aemeasurable.add hε₂.aemeasurable, by
      rw [hind₁₂.map_add_eq_map_conv_map₀ hη₁.aemeasurable hε₂.aemeasurable, hη₁.map_eq,
        hε₂.map_eq]⟩
  have hpsd₁ := posSemidef_fromBlocks_diag hR (Matrix.PosSemidef.zero (n := dz) (R := ℝ))
  have hpsd₂ := posSemidef_fromBlocks_diag (Matrix.PosSemidef.zero (n := dy) (R := ℝ)) hε_psd
  have hblocks_add : Matrix.fromBlocks R 0 0 (0 : Matrix dz dz ℝ) +
      Matrix.fromBlocks (0 : Matrix dy dy ℝ) 0 0 ((σ ^ 2) • (1 : Matrix dz dz ℝ)) =
      augmentedObsCov R σ := by
    rw [augmentedObsCov_def, Matrix.fromBlocks_add]; simp only [add_zero, zero_add]
  rw [hsum_eq]
  simpa only [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hpsd₁ hpsd₂,
    add_zero, hblocks_add] using hadd_law

end AugmentedTikhonovRegularization

/-! ### 4. Intended-Domain Non-Vacuity Witness ($d_z = 2$, $d_y = 3 > N = 2$) -/
section NonVacuityWitness

private def witnessCoupledObsCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then 2 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

private lemma posDef_witnessCoupledObsCov : witnessCoupledObsCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCoupledObsCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
  have hquad : star x ⬝ᵥ witnessCoupledObsCov *ᵥ x =
      x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, witnessCoupledObsCov,
      Matrix.of_apply, Fin.isValue]; norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1 | h2
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1), sq_nonneg (x 2)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 2)]
  · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h2]

/-- **Joint intended-domain non-vacuity witness** in the ROAD-EnKF high-dimensional observation
regime $d_y = 3 > N = 2 = d_z$: exhibits a non-degenerate latent forecast ensemble `zf`, a smooth
nonlinear observation operator `obsOp` whose empirical observation covariance
`ensembleCovarianceMatrix yf` is singular ($\det \widehat{C}_{yy} = 0$), a coupled non-diagonal
positive-definite noise covariance `R`, a nonzero regularization scale `σ`, and independent
Gaussian observation/regularization noises on a `[Nontrivial]` probability space simultaneously
realizing the Woodbury inverse, Sylvester log-determinant, unique $N \times N$ capacitance solve,
particle update equivalence, Tikhonov Mahalanobis decomposition, Gaussian prior factorization, and
augmented noise law. -/
theorem exists_roadEnkf_woodbury_and_regularization_witness :
    ∃ (zf : Fin 2 → Fin 2 → ℝ) (obsOp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (yf : Fin 2 → Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (σ : ℝ)
      (y : EuclideanSpace ℝ (Fin 3)) (η₀ : Fin 3 → ℝ) (z₀ : EuclideanSpace ℝ (Fin 2))
      (u₀ : Fin 2 → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : Ω → EuclideanSpace ℝ (Fin 3)) (ε : Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ n, yf n = (obsOp (WithLp.toLp 2 (zf n))).ofLp) ∧
      (ensembleCovarianceMatrix yf).det = 0 ∧
      R 0 1 ≠ 0 ∧ R.PosDef ∧ σ ≠ 0 ∧
      (enkfInnovationCov yf R).PosDef ∧
      (enkfEnsembleCapacitance yf R).PosDef ∧
      (enkfInnovationCov yf R)⁻¹ =
        R⁻¹ - R⁻¹ * normalizedAnomalyMatrix yf * (enkfEnsembleCapacitance yf R)⁻¹ *
          (normalizedAnomalyMatrix yf)ᵀ * R⁻¹ ∧
      Real.log (enkfInnovationCov yf R).det =
        Real.log (enkfEnsembleCapacitance yf R).det + Real.log R.det ∧
      (enkfEnsembleCapacitance yf R).mulVec u₀ =
        ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec (y.ofLp + η₀ - yf 0) ∧
      enkfAnalysisParticle zf yf R y.ofLp η₀ 0 =
        enkfLinearSystemParticle zf yf R (y.ofLp + η₀ - yf 0) u₀ 0 ∧
      TauCeti.Probability.multivariateGaussianPDFReal
          (augmentedObsOp obsOp z₀) (augmentedObsCov R σ) (augmentedObsVec y) =
        TauCeti.Probability.multivariateGaussianPDFReal (obsOp z₀) R y *
          TauCeti.Probability.multivariateGaussianPDFReal 0
            ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) z₀ ∧
      IndepFun η ε P ∧
      HasLaw η (multivariateGaussian 0 R) P ∧
      HasLaw ε (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim (η ω).ofLp (ε ω).ofLp))
        (multivariateGaussian 0 (augmentedObsCov R σ)) P := by
  let zf : Fin 2 → Fin 2 → ℝ := fun n ↦ if n = 0 then ![1, 0] else ![-1, 2]
  let obsOp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, (z.ofLp 0) ^ 2 + z.ofLp 1]
  let yf : Fin 2 → Fin 3 → ℝ := fun n ↦ (obsOp (WithLp.toLp 2 (zf n))).ofLp
  let R := witnessCoupledObsCov
  let σ : ℝ := 2
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 0]
  let η₀ : Fin 3 → ℝ := ![0, -1, 1]
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let u₀ : Fin 2 → ℝ := enkfCapacitanceSol yf R (y.ofLp + η₀ - yf 0)
  have hR : R.PosDef := posDef_witnessCoupledObsCov
  have hσ : σ ≠ 0 := two_ne_zero
  have hN : 2 ≤ 2 := le_rfl
  have hyf_det : (ensembleCovarianceMatrix yf).det = 0 := by
    have hEq : ensembleCovarianceMatrix yf =
        Matrix.of ![![2, -2, -2], ![-2, 2, 2], ![-2, 2, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ensembleCovarianceMatrix_apply, ensembleMean_apply, Fin.sum_univ_two, yf, obsOp, zf]
        <;> norm_num
    rw [hEq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 3)) := multivariateGaussian 0 R
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let Ω := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := μ₁.prod μ₂
  have hΩ_nontriv : Nontrivial Ω :=
    ⟨((0 : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 2))),
      (WithLp.toLp 2 ![1, 0, 0], (0 : EuclideanSpace ℝ (Fin 2))), fun h ↦ by
        have hfst := congrArg (fun p : Ω ↦ p.1.ofLp 0) h; norm_num at hfst⟩
  have hη_law : HasLaw (Prod.fst : Ω → EuclideanSpace ℝ (Fin 3)) μ₁ P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hε_law : HasLaw (Prod.snd : Ω → EuclideanSpace ℝ (Fin 2)) μ₂ P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hindep : IndepFun (Prod.fst : Ω → EuclideanSpace ℝ (Fin 3)) Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hη_law hε_law).mpr HasLaw.id
  have hu₀ : (enkfEnsembleCapacitance yf R).mulVec u₀ =
      ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec (y.ofLp + η₀ - yf 0) :=
    (enkfEnsembleCapacitance_mulVec_eq_iff yf hR (y.ofLp + η₀ - yf 0) u₀).mpr rfl
  exact ⟨zf, obsOp, yf, R, σ, y, η₀, z₀, u₀, Ω, inferInstance, hΩ_nontriv, P, inferInstance,
    Prod.fst, Prod.snd, fun _ ↦ rfl, hyf_det, by simp [R, witnessCoupledObsCov], hR, hσ,
    posDef_enkfInnovationCov hN yf hR, posDef_enkfEnsembleCapacitance yf hR,
    enkfInnovationCov_inv_eq_woodbury hN yf hR, log_det_enkfInnovationCov_eq_add hN yf hR, hu₀,
    enkfAnalysisParticle_eq_of_linearSystem hN zf yf hR y.ofLp η₀ 0 hu₀,
    multivariateGaussianPDFReal_augmentedObs_eq_mul hR hσ obsOp y z₀,
    hindep, hη_law, hε_law,
    hasLaw_augmentedNoise_multivariateGaussian hR.posSemidef σ hindep hη_law hε_law⟩

end NonVacuityWitness

end Papers.arxiv_2301_11961
