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

public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists

/-!
# Ensemble Kalman Filter (EnKF)

Formalization of the Ensemble Kalman Filter algorithm for discrete-time nonlinear dynamical
systems with linear Gaussian observations (`arXiv:2301.05504v1`,
`dave_template.tex`, lines 271–330), reusing the `ProbabilityTheory`
ensemble statistics, Kalman filter recursion, and unbiasedness foundations from `PaperLib`.

## Main declarations

* `Papers.arxiv_2301_05504.enkfForecastMember`, `Papers.arxiv_2301_05504.enkfPerturbedMeas`,
  `Papers.arxiv_2301_05504.enkfInnovation`, `Papers.arxiv_2301_05504.enkfAnalysisEnsemble`,
  `Papers.arxiv_2301_05504.enkfOneStep`,
  `Papers.arxiv_2301_05504.enkfEnsembleAnomalyCrossCov`: stochastic forecast ensemble
  propagation, perturbed observations, member innovations, EnKF analysis update, combined one-step
  recursion, and Bessel-corrected sample cross-covariance.
* `Papers.arxiv_2301_05504.posDef_enkfInnovCov`,
  `Papers.arxiv_2301_05504.det_enkfInnovCov_pos`,
  `Papers.arxiv_2301_05504.isUnit_enkfInnovCov`: positive definiteness, strict determinant
  positivity, and invertibility of the sample innovation covariance $H \hat{P} H^\top + R$ for
  $N \ge 2$ and $R \succ 0$.
* `Papers.arxiv_2301_05504.ensembleMean_enkfAnalysisEnsemble`,
  `Papers.arxiv_2301_05504.ensembleMean_enkfAnalysisEnsemble_of_centered`,
  `Papers.arxiv_2301_05504.ensembleAnomalyMatrix_enkfAnalysisEnsemble`,
  `Papers.arxiv_2301_05504.ensembleCovarianceMatrix_enkfAnalysisEnsemble`: exact algebraic
  identities for the analysis ensemble mean, anomaly matrix, and sample covariance matrix.
* `Papers.arxiv_2301_05504.vecMean_ensembleMean_enkfAnalysisEnsemble`,
  `Papers.arxiv_2301_05504.integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble`,
  `Papers.arxiv_2301_05504.vecMean_ensembleMean_enkfAnalysisEnsemble_of_iid_gaussian`,
  `Papers.arxiv_2301_05504.integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble_of_iid_gaussian`
  : expectation of the analysis mean under zero-mean measurement perturbations and exact equality
  of the expected analysis covariance with `ProbabilityTheory.kalmanMeasUpdateCov` under
  uncorrelated $L^2(P)$ and i.i.d. $\mathcal{N}(0, R)$ perturbations.
* `Papers.arxiv_2301_05504.enkf_nondegenerate_fin_two_witness`: non-degenerate `Fin 2` ($N = 3$)
  EnKF witness with nontrivial coupling verifying strict determinant positivity and the exact
  posterior mean and covariance identities.

## Source correspondence

* `dave_template.tex` (Section 2.2, lines 271–330):
  * `\label{eqn:kf_prop_eq}` and `\label{eqn:kf_k|k-1_eqs}` (Step 1 propagation):
    `Papers.arxiv_2301_05504.enkfForecastMember`.
  * `\label{eqn:kf_K}` (sample covariance and Kalman gain):
    `ProbabilityTheory.ensembleCovarianceMatrix`, `ProbabilityTheory.kalmanFilterGain`,
    `Papers.arxiv_2301_05504.posDef_enkfInnovCov`,
    `Papers.arxiv_2301_05504.det_enkfInnovCov_pos`,
    `Papers.arxiv_2301_05504.isUnit_enkfInnovCov`.
  * `\label{eqn:kf_update_eq}`, `\label{eqn:kf_innov}` (Step 2
    perturbed measurements and innovations): `Papers.arxiv_2301_05504.enkfPerturbedMeas`,
    `Papers.arxiv_2301_05504.enkfInnovation`.
  * Step 3 analysis update and ensemble point estimate (lines 324–328):
    `Papers.arxiv_2301_05504.enkfAnalysisEnsemble`, `Papers.arxiv_2301_05504.enkfOneStep`,
    `ProbabilityTheory.ensembleMean`,
    `Papers.arxiv_2301_05504.ensembleMean_enkfAnalysisEnsemble`,
    `Papers.arxiv_2301_05504.ensembleMean_enkfAnalysisEnsemble_of_centered`,
    `Papers.arxiv_2301_05504.ensembleAnomalyMatrix_enkfAnalysisEnsemble`,
    `Papers.arxiv_2301_05504.ensembleCovarianceMatrix_enkfAnalysisEnsemble`,
    `Papers.arxiv_2301_05504.vecMean_ensembleMean_enkfAnalysisEnsemble`,
    `Papers.arxiv_2301_05504.integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble`,
    `Papers.arxiv_2301_05504.vecMean_ensembleMean_enkfAnalysisEnsemble_of_iid_gaussian`,
  `Papers.arxiv_2301_05504.integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble_of_iid_gaussian`
    and `Papers.arxiv_2301_05504.enkf_nondegenerate_fin_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05504

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix

/-! ### EnKF step operators -/

section Operators

/-- One-step stochastic EnKF forecast ensemble member $F(\hat{x}^{(i)}_{k-1}) + w^{(i)}_k$. -/
def enkfForecastMember {N : ℕ} {nx : Type*} (F : (nx → ℝ) → nx → ℝ)
    (xPrev w : Fin N → nx → ℝ) (i : Fin N) : nx → ℝ :=
  F (xPrev i) + w i

/-- Definitional unfolding of `enkfForecastMember`. -/
lemma enkfForecastMember_def {N : ℕ} {nx : Type*} (F : (nx → ℝ) → nx → ℝ)
    (xPrev w : Fin N → nx → ℝ) :
    enkfForecastMember F xPrev w = fun i ↦ F (xPrev i) + w i := rfl

/-- Pointwise evaluation of `enkfForecastMember F xPrev w i`. -/
@[simp, grind =] lemma enkfForecastMember_apply {N : ℕ} {nx : Type*} (F : (nx → ℝ) → nx → ℝ)
    (xPrev w : Fin N → nx → ℝ) (i : Fin N) :
    enkfForecastMember F xPrev w i = F (xPrev i) + w i := rfl

/-- Perturbed observation $y^{(i)}_k = y_k + v^{(i)}_k$ for ensemble member `i`. -/
def enkfPerturbedMeas {N : ℕ} {ny : Type*} (y : ny → ℝ) (v : Fin N → ny → ℝ)
    (i : Fin N) : ny → ℝ :=
  y + v i

/-- Definitional unfolding of `enkfPerturbedMeas`. -/
lemma enkfPerturbedMeas_def {N : ℕ} {ny : Type*} (y : ny → ℝ) (v : Fin N → ny → ℝ) :
    enkfPerturbedMeas y v = fun i ↦ y + v i := rfl

/-- Pointwise evaluation of `enkfPerturbedMeas y v i`. -/
@[simp, grind =] lemma enkfPerturbedMeas_apply {N : ℕ} {ny : Type*} (y : ny → ℝ)
    (v : Fin N → ny → ℝ) (i : Fin N) :
    enkfPerturbedMeas y v i = y + v i := rfl

/-- EnKF measurement innovation $e^{(i)}_k = y^{(i)}_k - H \hat{x}^{(i)}_{k|k-1}$ for
ensemble member `i`. -/
def enkfInnovation {N : ℕ} {nx ny : Type*} [Fintype nx] (H : Matrix ny nx ℝ)
    (y : ny → ℝ) (v : Fin N → ny → ℝ) (xHat : Fin N → nx → ℝ) (i : Fin N) : ny → ℝ :=
  enkfPerturbedMeas y v i - H *ᵥ xHat i

/-- Definitional unfolding of `enkfInnovation`. -/
lemma enkfInnovation_def {N : ℕ} {nx ny : Type*} [Fintype nx] (H : Matrix ny nx ℝ)
    (y : ny → ℝ) (v : Fin N → ny → ℝ) (xHat : Fin N → nx → ℝ) :
    enkfInnovation H y v xHat = fun i ↦ enkfPerturbedMeas y v i - H *ᵥ xHat i := rfl

/-- Pointwise evaluation of `enkfInnovation H y v xHat i`. -/
@[simp, grind =] lemma enkfInnovation_apply {N : ℕ} {nx ny : Type*} [Fintype nx]
    (H : Matrix ny nx ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) (xHat : Fin N → nx → ℝ)
    (i : Fin N) :
    enkfInnovation H y v xHat i = enkfPerturbedMeas y v i - H *ᵥ xHat i := rfl

/-- EnKF analysis ensemble update
$\hat{x}^{(i)}_{k|k} = \hat{x}^{(i)}_{k|k-1} + \hat{K}_k e^{(i)}_k$ using the sample Kalman
gain $\hat{K}_k = \hat{P}_{k|k-1} H^\top (H \hat{P}_{k|k-1} H^\top + R)^{-1}$. -/
noncomputable def enkfAnalysisEnsemble {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq ny] (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (xHat : Fin N → nx → ℝ)
    (y : ny → ℝ) (v : Fin N → ny → ℝ) : Fin N → nx → ℝ :=
  fun i ↦ xHat i +
    kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ enkfInnovation H y v xHat i

/-- Definitional unfolding of `enkfAnalysisEnsemble`. -/
lemma enkfAnalysisEnsemble_def {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq ny] (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (xHat : Fin N → nx → ℝ)
    (y : ny → ℝ) (v : Fin N → ny → ℝ) :
    enkfAnalysisEnsemble H R xHat y v = fun i ↦ xHat i +
      kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ enkfInnovation H y v xHat i := rfl

/-- Pointwise evaluation of `enkfAnalysisEnsemble H R xHat y v i`. -/
@[simp, grind =] lemma enkfAnalysisEnsemble_apply {N : ℕ} {nx ny : Type*} [Fintype nx]
    [Fintype ny] [DecidableEq ny] (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) (i : Fin N) :
    enkfAnalysisEnsemble H R xHat y v i = xHat i +
      kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ enkfInnovation H y v xHat i := rfl

/-- Combined one-step forecast-and-analysis EnKF update from prior ensemble `xPrev`, process
noise `w`, observation `y`, and measurement perturbations `v`. -/
noncomputable def enkfOneStep {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]
    (F : (nx → ℝ) → nx → ℝ) (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xPrev w : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) : Fin N → nx → ℝ :=
  enkfAnalysisEnsemble H R (enkfForecastMember F xPrev w) y v

/-- Definitional unfolding of `enkfOneStep`. -/
lemma enkfOneStep_def {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]
    (F : (nx → ℝ) → nx → ℝ) (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xPrev w : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) :
    enkfOneStep F H R xPrev w y v =
      enkfAnalysisEnsemble H R (enkfForecastMember F xPrev w) y v := rfl

/-- Pointwise evaluation of `enkfOneStep F H R xPrev w y v i`. -/
@[simp, grind =] lemma enkfOneStep_apply {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq ny] (F : (nx → ℝ) → nx → ℝ) (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xPrev w : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) (i : Fin N) :
    enkfOneStep F H R xPrev w y v i =
      enkfAnalysisEnsemble H R (enkfForecastMember F xPrev w) y v i := rfl

/-- Bessel-corrected sample cross-covariance matrix $\frac{1}{N - 1} A(x) A(y)^\top$ between
ensembles `x` and `y`. -/
noncomputable def enkfEnsembleAnomalyCrossCov {N : ℕ} {ι κ : Type*} (x : Fin N → ι → ℝ)
    (y : Fin N → κ → ℝ) : Matrix ι κ ℝ :=
  ((N : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix x * (ensembleAnomalyMatrix y)ᵀ)

/-- Definitional unfolding of `enkfEnsembleAnomalyCrossCov`. -/
lemma enkfEnsembleAnomalyCrossCov_def {N : ℕ} {ι κ : Type*} (x : Fin N → ι → ℝ)
    (y : Fin N → κ → ℝ) :
    enkfEnsembleAnomalyCrossCov x y =
      ((N : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix x * (ensembleAnomalyMatrix y)ᵀ) := rfl

/-- Entry `(a, b)` of `enkfEnsembleAnomalyCrossCov x y`. -/
@[simp, grind =] lemma enkfEnsembleAnomalyCrossCov_apply {N : ℕ} {ι κ : Type*}
    (x : Fin N → ι → ℝ) (y : Fin N → κ → ℝ) (a : ι) (b : κ) :
    enkfEnsembleAnomalyCrossCov x y a b = ((N : ℝ) - 1)⁻¹ *
      ∑ i : Fin N, (x i a - ensembleMean x a) * (y i b - ensembleMean y b) := by
  simp only [enkfEnsembleAnomalyCrossCov_def, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ensembleAnomalyMatrix_apply, smul_eq_mul]

/-- Transposing `enkfEnsembleAnomalyCrossCov x y` swaps the two ensembles. -/
theorem enkfEnsembleAnomalyCrossCov_transpose {N : ℕ} {ι κ : Type*} (x : Fin N → ι → ℝ)
    (y : Fin N → κ → ℝ) :
    (enkfEnsembleAnomalyCrossCov x y)ᵀ = enkfEnsembleAnomalyCrossCov y x := by
  rw [enkfEnsembleAnomalyCrossCov_def, enkfEnsembleAnomalyCrossCov_def, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Self cross-covariance equals `ensembleCovarianceMatrix`. -/
@[simp] lemma enkfEnsembleAnomalyCrossCov_self {N : ℕ} {ι : Type*} (x : Fin N → ι → ℝ) :
    enkfEnsembleAnomalyCrossCov x x = ensembleCovarianceMatrix x := by
  rw [enkfEnsembleAnomalyCrossCov_def, ensembleCovarianceMatrix_def]

end Operators

/-! ### Innovation covariance well-posedness and algebraic analysis identities -/

section AlgebraicAnalysis

/-- For ensemble size $N \ge 2$ and $R \succ 0$, the EnKF innovation covariance
$H \hat{P} H^\top + R$ is symmetric positive definite. -/
theorem posDef_enkfInnovCov {N : ℕ} {nx ny : Type*} [Fintype nx] [Finite ny]
    (hN : 2 ≤ N) (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (xHat : Fin N → nx → ℝ) :
    (kalmanInnovCov H R (ensembleCovarianceMatrix xHat)).PosDef :=
  posDef_kalmanInnovCov H (posSemidef_ensembleCovarianceMatrix hN xHat) hR

/-- For $N \ge 2$ and $R \succ 0$, the EnKF innovation covariance has strictly positive
determinant. -/
theorem det_enkfInnovCov_pos {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]
    (hN : 2 ≤ N) (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (xHat : Fin N → nx → ℝ) :
    0 < (kalmanInnovCov H R (ensembleCovarianceMatrix xHat)).det :=
  (posDef_enkfInnovCov hN H hR xHat).det_pos

/-- For $N \ge 2$ and $R \succ 0$, the EnKF innovation covariance is invertible as a matrix
unit. -/
theorem isUnit_enkfInnovCov {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]
    (hN : 2 ≤ N) (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (xHat : Fin N → nx → ℝ) :
    IsUnit (kalmanInnovCov H R (ensembleCovarianceMatrix xHat)) :=
  isUnit_kalmanInnovCov H (posSemidef_ensembleCovarianceMatrix hN xHat) hR

private lemma ensembleMean_const {N : ℕ} {ι : Type*} (hN : 0 < N) (c : ι → ℝ) :
    ensembleMean (fun _ : Fin N ↦ c) = c := by
  ext a
  simp only [ensembleMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

private lemma ensembleMean_add {N : ℕ} {ι : Type*} (x y : Fin N → ι → ℝ) :
    ensembleMean (fun i ↦ x i + y i) = ensembleMean x + ensembleMean y := by
  ext a
  simp only [ensembleMean_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

private lemma ensembleMean_mulVec {N : ℕ} {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ)
    (x : Fin N → κ → ℝ) :
    ensembleMean (fun i ↦ A *ᵥ x i) = A *ᵥ ensembleMean x := by
  ext a
  simp only [ensembleMean_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma enkfAnalysisEnsemble_eq_affine {N : ℕ} {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) (i : Fin N) :
    enkfAnalysisEnsemble H R xHat y v i =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *ᵥ xHat i +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ (y + v i) := by
  set K := kalmanFilterGain H R (ensembleCovarianceMatrix xHat)
  rw [enkfAnalysisEnsemble_apply, enkfInnovation_apply, enkfPerturbedMeas_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
  abel

/-- For $N \ge 1$, the empirical mean of the EnKF analysis ensemble equals
$(I - \hat{K} H)\bar{\hat{x}} + \hat{K}(y + \bar{v})$. -/
theorem ensembleMean_enkfAnalysisEnsemble {N : ℕ} {nx ny : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (hN : 0 < N) (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) :
    ensembleMean (enkfAnalysisEnsemble H R xHat y v) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *ᵥ ensembleMean xHat +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ (y + ensembleMean v) := by
  have hfn : enkfAnalysisEnsemble H R xHat y v = fun i ↦
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *ᵥ xHat i +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ (y + v i) :=
    funext (enkfAnalysisEnsemble_eq_affine H R xHat y v)
  rw [hfn, ensembleMean_add, ensembleMean_mulVec, ensembleMean_mulVec,
    ensembleMean_add (fun _ ↦ y) v, ensembleMean_const hN y]

/-- Centered special case: when the perturbation sample mean vanishes ($\bar{v} = 0$), the EnKF
analysis mean equals $(I - \hat{K} H)\bar{\hat{x}} + \hat{K} y$. -/
theorem ensembleMean_enkfAnalysisEnsemble_of_centered {N : ℕ} {nx ny : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (hN : 0 < N) (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) {v : Fin N → ny → ℝ}
    (hv : ensembleMean v = 0) :
    ensembleMean (enkfAnalysisEnsemble H R xHat y v) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *ᵥ ensembleMean xHat +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ y := by
  rw [ensembleMean_enkfAnalysisEnsemble hN H R xHat y v, hv, add_zero]

/-- For $N \ge 1$, the EnKF analysis ensemble anomaly matrix transforms linearly via
$A(\hat{x}^a) = (I - \hat{K} H) A(\hat{x}) + \hat{K} A(v)$. -/
theorem ensembleAnomalyMatrix_enkfAnalysisEnsemble {N : ℕ} {nx ny : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (hN : 0 < N) (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) :
    ensembleAnomalyMatrix (enkfAnalysisEnsemble H R xHat y v) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *
          ensembleAnomalyMatrix xHat +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * ensembleAnomalyMatrix v := by
  set K := kalmanFilterGain H R (ensembleCovarianceMatrix xHat)
  set M : Matrix nx nx ℝ := 1 - K * H
  ext a i
  rw [ensembleAnomalyMatrix_apply, enkfAnalysisEnsemble_eq_affine,
    ensembleMean_enkfAnalysisEnsemble hN H R xHat y v]
  simp only [Matrix.add_apply, Matrix.mul_apply, ensembleAnomalyMatrix_apply, Pi.add_apply,
    Matrix.mulVec, dotProduct]
  change (∑ b : nx, M a b * xHat i b + ∑ c : ny, K a c * (y c + v i c)) -
      (∑ b : nx, M a b * ensembleMean xHat b +
        ∑ c : ny, K a c * (y c + ensembleMean v c)) =
      ∑ b : nx, M a b * (xHat i b - ensembleMean xHat b) +
        ∑ c : ny, K a c * (v i c - ensembleMean v c)
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
  abel

private lemma smul_matrix_sandwich {N : ℕ} {α β γ δ : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (L : Matrix γ α ℝ) (A : Matrix α (Fin N) ℝ) (B : Matrix (Fin N) β ℝ)
    (R : Matrix β δ ℝ) :
    c • ((L * A) * (B * R)) = L * (c • (A * B)) * R := by
  rw [Matrix.mul_assoc L, ← Matrix.mul_assoc A, ← Matrix.mul_assoc L, ← Matrix.smul_mul,
    ← Matrix.mul_smul]

/-- Exact algebraic sample covariance decomposition of the EnKF analysis ensemble for $N \ge 2$,
expressing $P(\hat{x}^a)$ as the Joseph forecast-perturbation terms plus the symmetric sample
cross-covariance terms between $\hat{x}$ and $v$. -/
theorem ensembleCovarianceMatrix_enkfAnalysisEnsemble {N : ℕ} {nx ny : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (hN : 2 ≤ N) (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) (v : Fin N → ny → ℝ) :
    ensembleCovarianceMatrix (enkfAnalysisEnsemble H R xHat y v) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *
          ensembleCovarianceMatrix xHat *
          (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H)ᵀ +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *
          ensembleCovarianceMatrix v *
          (kalmanFilterGain H R (ensembleCovarianceMatrix xHat))ᵀ +
        ((1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *
            enkfEnsembleAnomalyCrossCov xHat v *
            (kalmanFilterGain H R (ensembleCovarianceMatrix xHat))ᵀ +
          kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *
            (enkfEnsembleAnomalyCrossCov xHat v)ᵀ *
            (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H)ᵀ) := by
  set K := kalmanFilterGain H R (ensembleCovarianceMatrix xHat)
  set M : Matrix nx nx ℝ := 1 - K * H
  set Ax := ensembleAnomalyMatrix xHat
  set Av := ensembleAnomalyMatrix v
  set c : ℝ := ((N : ℝ) - 1)⁻¹
  have hA := ensembleAnomalyMatrix_enkfAnalysisEnsemble (by omega : 0 < N) H R xHat y v
  rw [ensembleCovarianceMatrix_def, hA, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul]
  change c • ((M * Ax + K * Av) * (Axᵀ * Mᵀ + Avᵀ * Kᵀ)) = _
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_add, smul_add, smul_add,
    smul_matrix_sandwich c M Ax Axᵀ Mᵀ, smul_matrix_sandwich c M Ax Avᵀ Kᵀ,
    smul_matrix_sandwich c K Av Axᵀ Mᵀ, smul_matrix_sandwich c K Av Avᵀ Kᵀ,
    ← ensembleCovarianceMatrix_def, ← ensembleCovarianceMatrix_def,
    ← enkfEnsembleAnomalyCrossCov_def, enkfEnsembleAnomalyCrossCov_transpose,
    ← enkfEnsembleAnomalyCrossCov_def]
  abel

end AlgebraicAnalysis

/-! ### Probabilistic mean and covariance unbiasedness -/

section ProbabilisticAnalysis

private lemma integrable_matrix_mul_entry_and_integral {α β γ δ Ω : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix γ α ℝ) (B : Ω → Matrix α β ℝ) (C : Matrix β δ ℝ) (B₀ : Matrix α β ℝ)
    (hInt : ∀ p q, Integrable (fun ω ↦ B ω p q) P)
    (hEq : ∀ p q, ∫ ω, B ω p q ∂P = B₀ p q) (a : γ) (b : δ) :
    Integrable (fun ω ↦ (A * B ω * C) a b) P ∧
      ∫ ω, (A * B ω * C) a b ∂P = (A * B₀ * C) a b := by
  have hpt : (fun ω ↦ (A * B ω * C) a b) =
      fun ω ↦ ∑ q : β, ∑ p : α, (A a p * C q b) * B ω p q := by
    ext ω
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hint : ∀ q : β, Integrable (fun ω ↦ ∑ p : α, (A a p * C q b) * B ω p q) P :=
    fun q ↦ integrable_finsetSum Finset.univ fun p _ ↦ (hInt p q).const_mul _
  refine ⟨?_, ?_⟩
  · rw [hpt]; exact integrable_finsetSum Finset.univ fun q _ ↦ hint q
  · rw [hpt, integral_finsetSum Finset.univ fun q _ ↦ hint q]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun p _ ↦ (hInt p q).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, hEq p q]; ring

private lemma memLp_ensembleMean_coord {N : ℕ} {ny Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Fin N → Ω → ny → ℝ}
    (hvLp : ∀ i j, MemLp (fun ω ↦ v i ω j) 2 P) (j : ny) :
    MemLp (fun ω ↦ ensembleMean (fun i ↦ v i ω) j) 2 P := by
  simp only [ensembleMean_apply]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hvLp i j).const_mul _

private lemma integrable_ensembleCovarianceMatrix_entry {N : ℕ} {ny Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {v : Fin N → Ω → ny → ℝ}
    (hvLp : ∀ i j, MemLp (fun ω ↦ v i ω j) 2 P) (p q : ny) :
    Integrable (fun ω ↦ ensembleCovarianceMatrix (fun i ↦ v i ω) p q) P := by
  simp only [ensembleCovarianceMatrix_apply]
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((hvLp i p).sub (memLp_ensembleMean_coord hvLp p)).integrable_mul
    ((hvLp i q).sub (memLp_ensembleMean_coord hvLp q))

private lemma integrable_integral_enkfEnsembleAnomalyCrossCov_zero {N : ℕ} {nx ny Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {v : Fin N → Ω → ny → ℝ}
    (hvInt : ∀ i j, Integrable (fun ω ↦ v i ω j) P) (hvMean : ∀ i, vecMean P (v i) = 0)
    (xHat : Fin N → nx → ℝ) (c : nx) (p : ny) :
    Integrable (fun ω ↦ enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω) c p) P ∧
      ∫ ω, enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω) c p ∂P = 0 := by
  have hMeanInt : Integrable (fun ω ↦ ensembleMean (fun k ↦ v k ω) p) P := by
    simp only [ensembleMean_apply]
    exact (integrable_finsetSum Finset.univ fun k _ ↦ hvInt k p).const_mul _
  have hMeanZero : ∫ ω, ensembleMean (fun k ↦ v k ω) p ∂P = 0 := by
    simp only [ensembleMean_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hvInt k p]
    have hk : ∀ k : Fin N, ∫ ω, v k ω p ∂P = 0 := fun k ↦ by
      simpa [vecMean_apply] using congr_fun (hvMean k) p
    simp [hk]
  have htermInt : ∀ i : Fin N, Integrable (fun ω ↦
      (xHat i c - ensembleMean xHat c) * (v i ω p - ensembleMean (fun k ↦ v k ω) p)) P :=
    fun i ↦ ((hvInt i p).sub hMeanInt).const_mul _
  refine ⟨?_, ?_⟩
  · simp only [enkfEnsembleAnomalyCrossCov_apply]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ htermInt i).const_mul _
  · simp only [enkfEnsembleAnomalyCrossCov_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ htermInt i]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hi : ∫ ω, v i ω p ∂P = 0 := by
      simpa [vecMean_apply] using congr_fun (hvMean i) p
    rw [integral_const_mul, integral_sub (hvInt i p) hMeanInt, hi, hMeanZero, sub_zero, mul_zero]

/-- Expectation of the EnKF analysis ensemble mean under zero-mean coordinatewise integrable
measurement perturbations equals the Kalman mean update
$(I - \hat{K} H)\bar{\hat{x}} + \hat{K} y$. -/
theorem vecMean_ensembleMean_enkfAnalysisEnsemble {N : ℕ} {nx ny Ω : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω]
    (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (xHat : Fin N → nx → ℝ) (y : ny → ℝ)
    {v : Fin N → Ω → ny → ℝ}
    (hvInt : ∀ i j, Integrable (fun ω ↦ v i ω j) P)
    (hvMean : ∀ i, vecMean P (v i) = 0) :
    vecMean P (fun ω ↦ ensembleMean (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω))) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *ᵥ ensembleMean xHat +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ y := by
  set K := kalmanFilterGain H R (ensembleCovarianceMatrix xHat)
  set mBar : nx → ℝ := (1 - K * H) *ᵥ ensembleMean xHat + K *ᵥ y
  have hpt : (fun ω ↦ ensembleMean (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω))) =
      fun ω ↦ mBar + K *ᵥ ensembleMean (fun i ↦ v i ω) := by
    ext ω a
    rw [ensembleMean_enkfAnalysisEnsemble hN H R xHat y (fun i ↦ v i ω), Matrix.mulVec_add]
    simp only [mBar, Pi.add_apply]; ring
  have hVInt : ∀ j : ny, Integrable (fun ω ↦ ensembleMean (fun i ↦ v i ω) j) P := fun j ↦ by
    simp only [ensembleMean_apply]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hvInt i j).const_mul _
  have hKVInt : ∀ a : nx, Integrable (fun ω ↦ (K *ᵥ ensembleMean (fun i ↦ v i ω)) a) P :=
    fun a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun j _ ↦ (hVInt j).const_mul _
  have hVMean : vecMean P (fun ω ↦ ensembleMean (fun i ↦ v i ω)) = 0 :=
    vecMean_ensembleMean hN.ne' hvInt hvMean
  rw [hpt, vecMean_add (X := fun _ ↦ mBar) (fun _ ↦ integrable_const _) hKVInt, vecMean_const,
    vecMean_mulVec K hVInt, hVMean, Matrix.mulVec_zero, add_zero]

/-- Under a probability measure, for $N \ge 2$, positive-definite $R$, fixed forecast ensemble
`xHat`, and pairwise uncorrelated $L^2(P)$ measurement perturbations `v` with zero mean and
covariance $R$, the entrywise expectation of the EnKF analysis sample covariance equals the
Kalman measurement-update covariance `kalmanMeasUpdateCov H R (ensembleCovarianceMatrix xHat)`. -/
theorem integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble {N : ℕ} {nx ny Ω : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny] [MeasurableSpace Ω]
    (hN : 2 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) {v : Fin N → Ω → ny → ℝ}
    (hvLp : ∀ i j, MemLp (fun ω ↦ v i ω j) 2 P)
    (hvMean : ∀ i, vecMean P (v i) = 0)
    (hvCov : ∀ i, vecCov P (v i) = R)
    (hvUncorr : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → IsVecUncorrelated P (v i₁) (v i₂))
    (a b : nx) :
    ∫ ω, ensembleCovarianceMatrix
        (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω)) a b ∂P =
      kalmanMeasUpdateCov H R (ensembleCovarianceMatrix xHat) a b := by
  set Phat := ensembleCovarianceMatrix xHat
  set K := kalmanFilterGain H R Phat
  set M : Matrix nx nx ℝ := 1 - K * H
  have hvInt : ∀ i j, Integrable (fun ω ↦ v i ω j) P :=
    fun i j ↦ (hvLp i j).integrable one_le_two
  have hTerm2 := integrable_matrix_mul_entry_and_integral
    K (fun ω ↦ ensembleCovarianceMatrix (fun i ↦ v i ω)) Kᵀ R
    (integrable_ensembleCovarianceMatrix_entry hvLp)
    (integral_ensembleCovarianceMatrix hN hvLp hvMean hvCov hvUncorr) a b
  have hCross : ∀ c p, Integrable (fun ω ↦ enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω) c p) P ∧
      ∫ ω, enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω) c p ∂P = 0 :=
    integrable_integral_enkfEnsembleAnomalyCrossCov_zero hvInt hvMean xHat
  have hTerm3 := integrable_matrix_mul_entry_and_integral
    M (fun ω ↦ enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω)) Kᵀ 0
    (fun c p ↦ (hCross c p).1) (fun c p ↦ (hCross c p).2) a b
  have hTerm4 := integrable_matrix_mul_entry_and_integral
    K (fun ω ↦ (enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω))ᵀ) Mᵀ 0
    (fun p c ↦ (hCross c p).1) (fun p c ↦ (hCross c p).2) a b
  have hDecomp : (fun ω ↦ ensembleCovarianceMatrix
        (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω)) a b) =
      fun ω ↦ ((M * Phat * Mᵀ) a b +
        (K * ensembleCovarianceMatrix (fun i ↦ v i ω) * Kᵀ) a b) +
        ((M * enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω) * Kᵀ) a b +
          (K * (enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω))ᵀ * Mᵀ) a b) := by
    ext ω
    rw [ensembleCovarianceMatrix_enkfAnalysisEnsemble hN H R xHat y (fun i ↦ v i ω)]
    simp only [Matrix.add_apply, Phat, K, M]
  rw [hDecomp,
    integral_add (f := fun ω ↦ (M * Phat * Mᵀ) a b +
        (K * ensembleCovarianceMatrix (fun i ↦ v i ω) * Kᵀ) a b)
      (g := fun ω ↦ (M * enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω) * Kᵀ) a b +
        (K * (enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω))ᵀ * Mᵀ) a b)
      ((integrable_const _).add hTerm2.1) (hTerm3.1.add hTerm4.1),
    integral_add (f := fun _ ↦ (M * Phat * Mᵀ) a b)
      (g := fun ω ↦ (K * ensembleCovarianceMatrix (fun i ↦ v i ω) * Kᵀ) a b)
      (integrable_const _) hTerm2.1,
    integral_add (f := fun ω ↦ (M * enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω) * Kᵀ) a b)
      (g := fun ω ↦ (K * (enkfEnsembleAnomalyCrossCov xHat (fun i ↦ v i ω))ᵀ * Mᵀ) a b)
      hTerm3.1 hTerm4.1,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    hTerm2.2, hTerm3.2, hTerm4.2]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, add_zero]
  rw [← Matrix.add_apply,
    ← kalmanMeasUpdateCov_eq_joseph H (posSemidef_ensembleCovarianceMatrix hN xHat) hR]

private lemma moments_of_zero_gaussian {N : ℕ} {ny Ω : Type*} [Fintype ny] [DecidableEq ny]
    [MeasurableSpace Ω] {P : Measure Ω} {R : Matrix ny ny ℝ} (hR : R.PosSemidef)
    {v : Fin N → Ω → ny → ℝ}
    (hvLaw : ∀ i : Fin N, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P) :
    (∀ i j, MemLp (fun ω ↦ v i ω j) 2 P) ∧ (∀ i, vecMean P (v i) = 0) ∧
      (∀ i, vecCov P (v i) = R) := by
  have hMom : ∀ i : Fin N, (∀ j, MemLp (fun ω ↦ v i ω j) 2 P) ∧ vecMean P (v i) = 0 ∧
      vecCov P (v i) = R := by
    intro i
    have hXi : ∀ j : ny, HasLaw (fun ω ↦ v i ω j) (gaussianReal 0 (R j j).toNNReal) P := fun j ↦
      (measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := j)).hasLaw.comp (hvLaw i)
    refine ⟨fun j ↦ (hXi j).hasGaussianLaw.memLp_two,
      funext fun j ↦ by rw [vecMean_apply, (hXi j).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
    ext j k
    rw [vecCov_apply]
    have hcov := covariance_map (μ := P)
      (X := fun z : EuclideanSpace ℝ ny ↦ z j) (Y := fun z : EuclideanSpace ℝ ny ↦ z k)
      (Z := fun ω ↦ toLp 2 (v i ω)) (by fun_prop) (by fun_prop) (hvLaw i).aemeasurable
    simpa [Function.comp_def, (hvLaw i).map_eq, covariance_eval_multivariateGaussian hR] using
      hcov.symm
  exact ⟨fun i ↦ (hMom i).1, fun i ↦ (hMom i).2.1, fun i ↦ (hMom i).2.2⟩

private lemma secondOrder_of_iid_gaussian {N : ℕ} {ny Ω : Type*} [Fintype ny] [DecidableEq ny]
    [MeasurableSpace Ω] {P : Measure Ω} {R : Matrix ny ny ℝ} (hR : R.PosSemidef)
    {v : Fin N → Ω → ny → ℝ}
    (hvLaw : ∀ i : Fin N, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P)
    (hvInd : iIndepFun v P) :
    (∀ i j, MemLp (fun ω ↦ v i ω j) 2 P) ∧ (∀ i, vecMean P (v i) = 0) ∧
      (∀ i, vecCov P (v i) = R) ∧
      (∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → IsVecUncorrelated P (v i₁) (v i₂)) := by
  obtain ⟨hvLp, hvMean, hvCov⟩ := moments_of_zero_gaussian hR hvLaw
  exact ⟨hvLp, hvMean, hvCov,
    fun i₁ i₂ hne ↦ (hvInd.indepFun hne).isVecUncorrelated (hvLp i₁) (hvLp i₂)⟩

/-- Corollary for $\mathcal{N}(0, R)$ measurement perturbations: the expected EnKF analysis
ensemble mean equals $(I - \hat{K} H)\bar{\hat{x}} + \hat{K} y$. -/
theorem vecMean_ensembleMean_enkfAnalysisEnsemble_of_iid_gaussian
    {N : ℕ} {nx ny Ω : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} (hR : R.PosSemidef)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) {v : Fin N → Ω → ny → ℝ}
    (hvLaw : ∀ i : Fin N, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P) :
    vecMean P (fun ω ↦ ensembleMean (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω))) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *ᵥ ensembleMean xHat +
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ y := by
  obtain ⟨hvLp, hvMean, _⟩ := moments_of_zero_gaussian hR hvLaw
  exact vecMean_ensembleMean_enkfAnalysisEnsemble hN H R xHat y
    (fun i j ↦ (hvLp i j).integrable one_le_two) hvMean

/-- Corollary for i.i.d. $\mathcal{N}(0, R)$ measurement perturbations: the entrywise expected
EnKF analysis sample covariance equals `kalmanMeasUpdateCov H R (ensembleCovarianceMatrix xHat)`. -/
theorem integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble_of_iid_gaussian
    {N : ℕ} {nx ny Ω : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    [MeasurableSpace Ω] (hN : 2 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (xHat : Fin N → nx → ℝ) (y : ny → ℝ) {v : Fin N → Ω → ny → ℝ}
    (hvLaw : ∀ i : Fin N, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P)
    (hvInd : iIndepFun v P) (a b : nx) :
    ∫ ω, ensembleCovarianceMatrix
        (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω)) a b ∂P =
      kalmanMeasUpdateCov H R (ensembleCovarianceMatrix xHat) a b := by
  obtain ⟨hvLp, hvMean, hvCov, hvUncorr⟩ :=
    secondOrder_of_iid_gaussian hR.posSemidef hvLaw hvInd
  exact integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble hN H hR xHat y
    hvLp hvMean hvCov hvUncorr a b

end ProbabilisticAnalysis

/-! ### Non-degenerate `Fin 2` witness -/

section Witness

private def witnessCoupledH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1

private def witnessCoupledR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_witnessCoupledR : witnessCoupledR.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCoupledR], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ witnessCoupledR *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessCoupledR,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Non-degenerate `Fin 2` ($N = 3$) EnKF witness with coupled observation matrix `H`, coupled
positive-definite noise covariance `R`, non-constant forecast ensemble `xHat` with nonzero mean and
coupled covariance, nonzero observation `y`, and i.i.d. $\mathcal{N}(0, R)$ perturbations `v`,
proving strict positivity of `det (kalmanInnovCov ...)` and verifying the exact posterior mean and
covariance identities. -/
theorem enkf_nondegenerate_fin_two_witness :
    ∃ (H R : Matrix (Fin 2) (Fin 2) ℝ) (xHat : Fin 3 → Fin 2 → ℝ) (y : Fin 2 → ℝ)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (v : Fin 3 → Ω → Fin 2 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧
        R.PosDef ∧ H ≠ 1 ∧ H 0 1 ≠ 0 ∧ R ≠ 1 ∧ R 0 1 ≠ 0 ∧
        ensembleMean xHat ≠ 0 ∧ ensembleCovarianceMatrix xHat 0 1 ≠ 0 ∧ y ≠ 0 ∧
        (∀ i : Fin 3, HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 R) P) ∧
        iIndepFun v P ∧
        (∀ i : Fin 3, ∃ ω₁ ω₂ : Ω, v i ω₁ ≠ v i ω₂) ∧
        (∀ i : Fin 3, vecCov P (v i) 0 1 ≠ 0) ∧
        0 < (kalmanInnovCov H R (ensembleCovarianceMatrix xHat)).det ∧
        kalmanFilterGain H R (ensembleCovarianceMatrix xHat) ≠ 0 ∧
        vecMean P (fun ω ↦ ensembleMean (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω))) =
          (1 - kalmanFilterGain H R (ensembleCovarianceMatrix xHat) * H) *ᵥ ensembleMean xHat +
            kalmanFilterGain H R (ensembleCovarianceMatrix xHat) *ᵥ y ∧
        ∀ a b : Fin 2,
          ∫ ω, ensembleCovarianceMatrix
              (enkfAnalysisEnsemble H R xHat y (fun i ↦ v i ω)) a b ∂P =
            kalmanMeasUpdateCov H R (ensembleCovarianceMatrix xHat) a b := by
  let xHat : Fin 3 → Fin 2 → ℝ
    | 0 => ![3, 2]
    | 1 => ![1, 0]
    | 2 => ![-1, 1]
  let y : Fin 2 → ℝ := ![3, -1]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 witnessCoupledR
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_iid (Fin 3) μ
  let v : Fin 3 → Ω → Fin 2 → ℝ := fun i ω ↦ (X i ω).ofLp
  have hvLaw : ∀ i : Fin 3,
      HasLaw (fun ω ↦ toLp 2 (v i ω)) (multivariateGaussian 0 witnessCoupledR) P := by
    intro i; simpa [v, μ] using hX_law i
  have hvInd : iIndepFun v P := by
    have hg : ∀ _ : Fin 3, Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp) :=
      fun _ ↦ (PiLp.continuous_ofLp 2 _).measurable
    exact hX_ind.comp (fun _ ↦ WithLp.ofLp) hg
  obtain ⟨_, _, hvCov, _⟩ :=
    secondOrder_of_iid_gaussian posDef_witnessCoupledR.posSemidef hvLaw hvInd
  have hvNonconst : ∀ i : Fin 3, ∃ ω₁ ω₂ : Ω, v i ω₁ ≠ v i ω₂ := by
    intro i
    by_contra hconst
    push Not at hconst
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hvi : v i = fun _ ↦ v i ω₀ := funext fun ω ↦ hconst ω ω₀
    have h00 := congr_fun (congr_fun (hvCov i) 0) 0
    rw [hvi, vecCov_const] at h00
    simp [witnessCoupledR] at h00
  have hNontriv : Nontrivial Ω := by
    obtain ⟨ω₁, ω₂, hne⟩ := hvNonconst 0
    exact ⟨⟨ω₁, ω₂, fun h ↦ hne (congr_arg (v 0) h)⟩⟩
  have hxMean : ensembleMean xHat ≠ 0 := by
    intro h0
    have h := congr_fun h0 0
    simp [xHat, ensembleMean_apply, Fin.sum_univ_three] at h
  have hxCov01 : ensembleCovarianceMatrix xHat 0 1 ≠ 0 := by
    simp [xHat, ensembleCovarianceMatrix_apply, ensembleMean_apply, Fin.sum_univ_three]
    norm_num
  have hGainNe : kalmanFilterGain witnessCoupledH witnessCoupledR
      (ensembleCovarianceMatrix xHat) ≠ 0 := by
    intro hK0
    have hmul := kalmanFilterGain_mul_kalmanInnovCov witnessCoupledH
      (isUnit_enkfInnovCov (by norm_num) witnessCoupledH posDef_witnessCoupledR xHat)
    rw [hK0, Matrix.zero_mul] at hmul
    have h00 := congr_fun (congr_fun hmul 0) 0
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      witnessCoupledH, Matrix.of_apply, Fin.isValue,
      ensembleCovarianceMatrix_apply, ensembleMean_apply, Fin.sum_univ_three, xHat] at h00
    norm_num at h00
  have hMeanEq := vecMean_ensembleMean_enkfAnalysisEnsemble_of_iid_gaussian (by norm_num)
    witnessCoupledH posDef_witnessCoupledR.posSemidef xHat y hvLaw
  have hCovEq := integral_ensembleCovarianceMatrix_enkfAnalysisEnsemble_of_iid_gaussian
    (by norm_num) witnessCoupledH posDef_witnessCoupledR xHat y hvLaw hvInd
  refine ⟨witnessCoupledH, witnessCoupledR, xHat, y, Ω, mΩ, P, v, hNontriv, hP,
    posDef_witnessCoupledR,
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [witnessCoupledH] at h01,
    by simp [witnessCoupledH],
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [witnessCoupledR] at h01,
    by simp [witnessCoupledR], hxMean, hxCov01,
    fun h ↦ by have h0 := congr_fun h 0; simp [y] at h0,
    hvLaw, hvInd, hvNonconst,
    fun i ↦ by rw [hvCov i]; simp [witnessCoupledR],
    det_enkfInnovCov_pos (by norm_num) witnessCoupledH posDef_witnessCoupledR xHat,
    hGainNe, hMeanEq, hCovEq⟩

end Witness

end Papers.arxiv_2301_05504
