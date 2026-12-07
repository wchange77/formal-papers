module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahong Li, Fang Deng, "Outlier-robust
   Autocovariance Least Square Estimation via Iteratively Reweighted Least Square",
   arXiv:2603.08158, https://arxiv.org/abs/2603.08158. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_08158.AutocovarianceModel
public import Papers.arxiv_2603_08158.HuberIrls
public import Papers.arxiv_2603_08158.RobustScaleAndPsd

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outlier-Robust ALS-IRLS Outer Algorithm, Identifiability, and Computational Complexity

Formalization in Lean under standard Lean axioms of the ALS-IRLS outer algorithm, two-tier
innovation outlier cleaning, ALS Gram-matrix identifiability dimension bounds, per-outer-iteration
arithmetic cost accounting, and sharp computational complexity bounds with counterexamples for
`arXiv:2603.08158`.

## Main declarations

- Steady-state filter DARE and window recursion: `IsStabilizingFilterDARE`,
  `kalmanCovarianceStep_eq_dual_riccatiStep`, `closedLoopMat_transpose_eq_dual`,
  `isStabilizingFilterDARE_iff_dual`, `steadyStateFilterCov`, `steadyStateFilterGain`,
  `isStabilizingFilterDARE_steadyStateFilterCov`, `isSteadyStateResidualCov_steadyStateFilterCov`,
  `alsWindowStatePred`, `alsWindowInnovation`, `alsWindowNextPred`,
  `alsWindow_innovation_and_error_step`.
- Innovation-level MAD outlier cleaning: `innovNormBatch`, `isCleanInnovation`,
  `cleanedEmpInnovAutocov`, `cleanedEmpAlsAutocovBlock`, `cleanedEmpAlsTargetVec`,
  `cleanedEmpInnovAutocov_eq_empInnovAutocov_of_all_clean`,
  `cleanedEmpAlsTargetVec_eq_empAlsTargetVec_of_all_clean`.
- Reshaping, PSD cone updates, and outer loop: `alsExtractQ`, `alsExtractR`, `alsIrlsParamEst`,
  `alsIrlsRawQ`, `alsIrlsRawR`, `alsIrlsProjQ`, `alsIrlsProjR`, `posSemidef_alsIrlsProjQ`,
  `posSemidef_alsIrlsProjR`, `frobeniusNormSq_sub_alsIrlsProjQ_le`,
  `frobeniusNormSq_sub_alsIrlsProjR_le`, `adaptiveHuberDelta`, `adaptiveHuberDelta_pos`,
  `AlsIrlsOuterState`, `alsIrlsOuterStep`, `alsIrlsOuterSeq`, `alsIrlsOuterStopPred`,
  `alsIrlsAlgorithm`, `alsIrlsAlgorithm_spec`, `alsIrls_inner_descent_and_stationarity`,
  `alsIrlsParamEst_exact_recovery`.
- Identifiability and complexity: `alsIdentifiability_dimension_bound`, `irlsResidualWeightOps`,
  `irlsWeightedGramOps`, `irlsNormalEqSolveOps`, `irlsSingleStepOps`, `lyapunovSolveOps`,
  `alsDesignConstructOps`, `alsWindowFilterOps`, `alsEmpAutocovOps`, `alsIrlsRegressionOuterOps`,
  `alsIrlsFullOuterIterOps`, `alsIrlsOuterIterComplexityBound`,
  `irlsSingleStepOps_le_under_identifiability`, `alsIrlsRegressionOuterOps_le_complexityBound`,
  `alsIrlsFullOuterIterOps_le_complexityBound`, `alsIrlsRegressionOuterOps_isBigO`,
  `alsIrlsRegressionOuterOps_balanced_bound`,
  `exists_unbounded_normalEq_ratio_without_identifiability`,
  `exists_unbounded_lyapunov_ratio_when_T_or_nz_zero`,
  `exists_unbounded_empAutocov_ratio_when_batch_unbounded`.

## Source correspondence

From `ALS_IRLS.tex` (Sections III–IV):
- `Alg. 2` (`\label{als_alsirls}`, lines 363–384): `steadyStateFilterCov`, `steadyStateFilterGain`,
  `alsWindowStatePred`, `alsWindowInnovation`, `alsWindowNextPred`, `alsIrlsParamEst`,
  `alsIrlsProjQ`, `alsIrlsProjR`, `alsIrlsOuterStep`, `alsIrlsOuterSeq`, `alsIrlsOuterStopPred`,
  `alsIrlsAlgorithm`, `alsIrlsAlgorithm_spec`.
- `\label{thm:convergence}` (Theorem 1, ALS design): `alsIdentifiability_dimension_bound`,
  `alsIrls_inner_descent_and_stationarity`, `alsIrlsParamEst_exact_recovery`.
- `\label{thm:complexity}` (Theorem 2, lines 408–429): `irlsSingleStepOps`, `lyapunovSolveOps`,
  `alsIrlsRegressionOuterOps`, `alsIrlsFullOuterIterOps`, `alsIrlsOuterIterComplexityBound`,
  `irlsSingleStepOps_le_under_identifiability`, `alsIrlsRegressionOuterOps_le_complexityBound`,
  `alsIrlsFullOuterIterOps_le_complexityBound`, `alsIrlsRegressionOuterOps_isBigO`,
  `alsIrlsRegressionOuterOps_balanced_bound`.
- `\label{rem:delta}`, `\label{rem:psd_irls}` & Section IV.A (lines 431–450, 524–540):
  `adaptiveHuberDelta`, `adaptiveHuberDelta_pos`, `innovNormBatch`, `isCleanInnovation`,
  `cleanedEmpInnovAutocov`, `cleanedEmpAlsTargetVec`, `posSemidef_alsIrlsProjQ`,
  `posSemidef_alsIrlsProjR`, `frobeniusNormSq_sub_alsIrlsProjQ_le`,
  `frobeniusNormSq_sub_alsIrlsProjR_le`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Asymptotics
open scoped Kronecker

namespace Papers.arxiv_2603_08158

/-! ### 1. Steady-State Filter DARE and Innovation Window Recursion -/

section SteadyStateFilterAndWindow
variable {nx nz : Type*} [Fintype nx] [Fintype nz]

/-- Stabilizing steady-state Kalman filter discrete algebraic Riccati solution. -/
def IsStabilizingFilterDARE [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : Prop :=
  P.PosSemidef ∧ P = kalmanCovarianceStep F H Q R P ∧
    (closedLoopMat F H (kalmanFilterGain H R P))ᵀ.IsSchurStable
lemma isStabilizingFilterDARE_def [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    IsStabilizingFilterDARE F H Q R P ↔ P.PosSemidef ∧ P = kalmanCovarianceStep F H Q R P ∧
      (closedLoopMat F H (kalmanFilterGain H R P))ᵀ.IsSchurStable := by rfl
@[simp, grind =] lemma isStabilizingFilterDARE_iff [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : IsStabilizingFilterDARE F H Q R P ↔
      P.PosSemidef ∧ P = kalmanCovarianceStep F H Q R P ∧
        (closedLoopMat F H (kalmanFilterGain H R P))ᵀ.IsSchurStable := by rfl

omit [Fintype nz] in
private lemma kalmanInnovCov_isSymm (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) : (kalmanInnovCov H R P).IsSymm := by
  rw [Matrix.IsSymm, kalmanInnovCov_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hR.eq, Matrix.mul_assoc]

omit [Fintype nz] in
private lemma kalmanInnovCov_eq_dual_lqrControlHessian (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : kalmanInnovCov H R P = Matrix.lqrControlHessian Hᵀ R P := by
  rw [kalmanInnovCov_def, Matrix.lqrControlHessian_def, Matrix.transpose_transpose, add_comm]

/-- Filter–LQR Riccati operator duality with `Matrix.riccatiStep Fᵀ Hᵀ Q R P`. -/
theorem kalmanCovarianceStep_eq_dual_riccatiStep [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanCovarianceStep F H Q R P = Matrix.riccatiStep Fᵀ Hᵀ Q R P := by
  have hH : H * P * Hᵀ + R = Matrix.lqrControlHessian Hᵀ R P := by
    rw [← kalmanInnovCov_def, kalmanInnovCov_eq_dual_lqrControlHessian H R P]
  rw [kalmanCovarianceStep_def, Matrix.riccatiStep_def, hH]
  simp only [Matrix.transpose_transpose, Matrix.mul_assoc]; abel

/-- Closed-loop transition transpose duality for symmetric `P` and `R`. -/
theorem closedLoopMat_transpose_eq_dual [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm) :
    (closedLoopMat F H (kalmanFilterGain H R P))ᵀ = Fᵀ - Hᵀ * Matrix.lqrGain Fᵀ Hᵀ R P := by
  have hS : (kalmanInnovCov H R P).IsSymm := kalmanInnovCov_isSymm H hP hR
  have hInv : ((kalmanInnovCov H R P)⁻¹)ᵀ = (Matrix.lqrControlHessian Hᵀ R P)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS.eq, kalmanInnovCov_eq_dual_lqrControlHessian H R P]
  rw [closedLoopMat_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov, Matrix.lqrGain_def,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hInv]
  simp only [Matrix.mul_assoc]

/-- Exact duality between `IsStabilizingFilterDARE` and `Matrix.IsStabilizingDARE Fᵀ Hᵀ Q R P`. -/
theorem isStabilizingFilterDARE_iff_dual [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) {R : Matrix nz nz ℝ} (hR : R.IsSymm)
    (P : Matrix nx nx ℝ) : IsStabilizingFilterDARE F H Q R P ↔
      Matrix.IsStabilizingDARE Fᵀ Hᵀ Q R P := by
  rw [isStabilizingFilterDARE_iff, Matrix.isStabilizingDARE_iff]
  refine ⟨fun ⟨hP, hdare, hstab⟩ ↦ ?_, fun ⟨hP, hdare, hstab⟩ ↦ ?_⟩
  · have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
    rw [← kalmanCovarianceStep_eq_dual_riccatiStep F H Q R P,
      ← closedLoopMat_transpose_eq_dual F H hPsym hR]
    exact ⟨hP, hdare.symm, hstab⟩
  · have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
    rw [kalmanCovarianceStep_eq_dual_riccatiStep F H Q R P,
      closedLoopMat_transpose_eq_dual F H hPsym hR]
    exact ⟨hP, hdare.symm, hstab⟩

/-- Steady-state residual covariance matrix $\hat{P}$ from `IsStabilizingFilterDARE` (or `0`). -/
noncomputable def steadyStateFilterCov [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) : Matrix nx nx ℝ :=
  let _ := Classical.propDecidable (∃ P, IsStabilizingFilterDARE F H Q R P)
  if h : ∃ P, IsStabilizingFilterDARE F H Q R P then Classical.choose h else 0
theorem steadyStateFilterCov_def [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    steadyStateFilterCov F H Q R =
      let _ := Classical.propDecidable (∃ P, IsStabilizingFilterDARE F H Q R P)
      if h : ∃ P, IsStabilizingFilterDARE F H Q R P then Classical.choose h else 0 := by rfl

/-- Steady-state Kalman gain $\hat{K} = \hat{P} H^\top (H \hat{P} H^\top + R)^{-1}$. -/
noncomputable def steadyStateFilterGain [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) : Matrix nx nz ℝ :=
  kalmanFilterGain H R (steadyStateFilterCov F H Q R)
theorem steadyStateFilterGain_def [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    steadyStateFilterGain F H Q R = kalmanFilterGain H R (steadyStateFilterCov F H Q R) := by rfl
@[simp, grind =] theorem steadyStateFilterGain_apply [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (i : nx) (j : nz) : steadyStateFilterGain F H Q R i j =
      kalmanFilterGain H R (steadyStateFilterCov F H Q R) i j := by rfl

private lemma steadyStateFilterCov_of_exists [DecidableEq nx] [DecidableEq nz] {F : Matrix nx nx ℝ}
    {H : Matrix nz nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hex : ∃ P, IsStabilizingFilterDARE F H Q R P) :
    IsStabilizingFilterDARE F H Q R (steadyStateFilterCov F H Q R) := by
  have hEq : steadyStateFilterCov F H Q R = Classical.choose hex := by
    rw [steadyStateFilterCov_def]; dsimp only
    let _ := Classical.propDecidable (∃ P, IsStabilizingFilterDARE F H Q R P)
    exact dite_eq_left hex
  rw [hEq]; exact Classical.choose_spec hex

/-- Existence and uniqueness for `steadyStateFilterCov` under dual stabilizability/detectability. -/
theorem isStabilizingFilterDARE_steadyStateFilterCov {nw : Type*} [Fintype nw] [DecidableEq nx]
    [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ} {G : Matrix nx nw ℝ}
    {R : Matrix nz nz ℝ} (hR : R.PosDef) (hstab : Matrix.IsStabilizable Fᵀ Hᵀ)
    (hdet : Matrix.IsDetectable Fᵀ Gᵀ) :
    IsStabilizingFilterDARE F H (G * Gᵀ) R (steadyStateFilterCov F H (G * Gᵀ) R) ∧
      ∀ P : Matrix nx nx ℝ, IsStabilizingFilterDARE F H (G * Gᵀ) R P ↔
        P = steadyStateFilterCov F H (G * Gᵀ) R := by
  have hRsym : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hQ : (G * Gᵀ) = (Gᵀ)ᵀ * Gᵀ := by rw [Matrix.transpose_transpose]
  obtain ⟨P₀, hP₀, huniq⟩ := Matrix.existsUnique_isStabilizingDARE hR hstab hdet
  rw [← hQ] at hP₀ huniq
  have hcov := steadyStateFilterCov_of_exists
    ⟨P₀, (isStabilizingFilterDARE_iff_dual F H (G * Gᵀ) hRsym P₀).mpr hP₀⟩
  refine ⟨hcov, fun P ↦ ⟨fun hP ↦ ?_, fun hEq ↦ hEq ▸ hcov⟩⟩
  exact (huniq P ((isStabilizingFilterDARE_iff_dual F H (G * Gᵀ) hRsym P).mp hP)).trans
    (huniq _ ((isStabilizingFilterDARE_iff_dual F H (G * Gᵀ) hRsym _).mp hcov)).symm

/-- Bridge from `steadyStateFilterCov` and `steadyStateFilterGain` to `IsSteadyStateResidualCov`. -/
theorem isSteadyStateResidualCov_steadyStateFilterCov [DecidableEq nx] [DecidableEq nz]
    {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hR : R.PosDef) (hex : ∃ P, IsStabilizingFilterDARE F H Q R P) :
    IsSteadyStateResidualCov F H Q R (steadyStateFilterGain F H Q R)
        (steadyStateFilterCov F H Q R) ∧
      (closedLoopMat F H (steadyStateFilterGain F H Q R))ᵀ.IsSchurStable ∧
      (steadyStateFilterCov F H Q R).PosSemidef := by
  rcases steadyStateFilterCov_of_exists hex with ⟨hP, hdare, hstab⟩
  rw [steadyStateFilterGain_def]
  exact ⟨(isSteadyStateResidualCov_iff_eq_kalmanCovarianceStep F H Q hP hR).mpr hdare, hstab, hP⟩

/-- Linear state predictor trajectory $\hat{x}_{k|k-1}$ within an outer-loop batch. -/
def alsWindowStatePred (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) : ℕ → nx → ℝ
  | 0 => xPredInit
  | k + 1 =>
    let xk := alsWindowStatePred F H K xPredInit zBatch k
    F *ᵥ (xk + K *ᵥ (zBatch k - H *ᵥ xk))
@[simp, grind =] lemma alsWindowStatePred_zero (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) :
    alsWindowStatePred F H K xPredInit zBatch 0 = xPredInit := by rfl
@[simp, grind =] lemma alsWindowStatePred_succ (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) (k : ℕ) :
    alsWindowStatePred F H K xPredInit zBatch (k + 1) =
      F *ᵥ (alsWindowStatePred F H K xPredInit zBatch k +
        K *ᵥ (zBatch k - H *ᵥ alsWindowStatePred F H K xPredInit zBatch k)) := by rfl

/-- Innovation sequence $e_k = z_k - H \hat{x}_{k|k-1}$ across an outer-loop batch. -/
def alsWindowInnovation (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) (k : ℕ) : nz → ℝ :=
  zBatch k - H *ᵥ alsWindowStatePred F H K xPredInit zBatch k
lemma alsWindowInnovation_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) : alsWindowInnovation F H K xPredInit zBatch =
      fun k ↦ zBatch k - H *ᵥ alsWindowStatePred F H K xPredInit zBatch k := by rfl
@[simp, grind =] lemma alsWindowInnovation_apply (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) (k : ℕ) :
    alsWindowInnovation F H K xPredInit zBatch k =
      zBatch k - H *ᵥ alsWindowStatePred F H K xPredInit zBatch k := by rfl

/-- Terminal predicted state $\hat{x}_{\tau+1|\tau}$ carried into the next outer loop. -/
def alsWindowNextPred (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) (τ : ℕ) : nx → ℝ :=
  alsWindowStatePred F H K xPredInit zBatch τ
lemma alsWindowNextPred_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) (τ : ℕ) :
    alsWindowNextPred F H K xPredInit zBatch τ = alsWindowStatePred F H K xPredInit zBatch τ := by
  rfl
@[simp, grind =] lemma alsWindowNextPred_apply (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) (xPredInit : nx → ℝ) (zBatch : ℕ → nz → ℝ) (τ : ℕ) :
    alsWindowNextPred F H K xPredInit zBatch τ = alsWindowStatePred F H K xPredInit zBatch τ := by
  rfl

/-- Exact error-recursion bridge for `alsWindowStatePred` and `alsWindowInnovation` on any LTI
realization $x_{k+1} = F x_k + w_k$, $z_k = H x_k + v_k$. -/
theorem alsWindow_innovation_and_error_step (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) (xPredInit : nx → ℝ) (x w : ℕ → nx → ℝ) (z v : ℕ → nz → ℝ)
    (hx : ∀ k, x (k + 1) = F *ᵥ x k + w k) (hz : ∀ k, z k = H *ᵥ x k + v k) (k : ℕ) :
    let ε := fun m ↦ x m - alsWindowStatePred F H K xPredInit z m
    alsWindowInnovation F H K xPredInit z k = H *ᵥ ε k + v k ∧
      ε (k + 1) = closedLoopMat F H K *ᵥ ε k + w k - (F * K) *ᵥ v k := by
  classical
  have h := predictor_innovation_and_error_step F H K x
    (alsWindowStatePred F H K xPredInit z) w z v hx hz
    (fun m ↦ alsWindowStatePred_succ F H K xPredInit z m) k
  exact ⟨h.1, h.2.1⟩

end SteadyStateFilterAndWindow

/-! ### 2. Two-Tier Innovation-Level Outlier Cleaning and Empirical Autocovariances -/

section InnovationCleaning
variable {nz : Type*} [Fintype nz]

/-- Batch vector of Euclidean innovation norms $i \mapsto \|e_i\|_2$ across window length `τ`. -/
noncomputable def innovNormBatch (e : ℕ → nz → ℝ) (τ : ℕ) : Fin τ → ℝ :=
  fun i ↦ √(∑ r : nz, e i.1 r ^ 2)
lemma innovNormBatch_def (e : ℕ → nz → ℝ) (τ : ℕ) :
    innovNormBatch e τ = fun i ↦ √(∑ r : nz, e i.1 r ^ 2) := by rfl
@[simp, grind =] lemma innovNormBatch_apply (e : ℕ → nz → ℝ) (τ : ℕ) (i : Fin τ) :
    innovNormBatch e τ i = √(∑ r : nz, e i.1 r ^ 2) := by rfl

/-- On scalar measurements `Fin 1`, `innovNormBatch` coincides with `|e_k|`. -/
lemma innovNormBatch_fin_one (e : ℕ → Fin 1 → ℝ) (τ : ℕ) (i : Fin τ) :
    innovNormBatch e τ i = |e i.1 0| := by simp [innovNormBatch_apply, Real.sqrt_sq_eq_abs]

/-- Innovation-level outlier screening predicate (`‖e_k‖_2 ≤ 3.5 * σ̂_e`). -/
def isCleanInnovation (e : ℕ → nz → ℝ) (τ k : ℕ) : Prop :=
  √(∑ r : nz, e k r ^ 2) ≤ innovOutlierThreshold (innovNormBatch e τ)
lemma isCleanInnovation_def (e : ℕ → nz → ℝ) (τ k : ℕ) : isCleanInnovation e τ k ↔
    √(∑ r : nz, e k r ^ 2) ≤ innovOutlierThreshold (innovNormBatch e τ) := by rfl
@[simp, grind =] lemma isCleanInnovation_iff (e : ℕ → nz → ℝ) (τ k : ℕ) : isCleanInnovation e τ k ↔
    √(∑ r : nz, e k r ^ 2) ≤ innovOutlierThreshold (innovNormBatch e τ) := by rfl

/-- Cleaned empirical lag-$j$ autocovariance estimator over unflagged pairs `(k, k + j)`. -/
noncomputable def cleanedEmpInnovAutocov (e : ℕ → nz → ℝ) (τ j : ℕ) : Matrix nz nz ℝ :=
  if j < τ then
    let _ : DecidablePred (fun k ↦ isCleanInnovation e τ k ∧ isCleanInnovation e τ (k + j)) :=
      Classical.decPred _
    let S := (Finset.range (τ - j)).filter
      (fun k ↦ isCleanInnovation e τ k ∧ isCleanInnovation e τ (k + j))
    if S.card = 0 then 0 else ((1 : ℝ) / (S.card : ℝ)) • ∑ k ∈ S, Matrix.vecMulVec (e (k + j)) (e k)
  else 0
lemma cleanedEmpInnovAutocov_def (e : ℕ → nz → ℝ) (τ j : ℕ) : cleanedEmpInnovAutocov e τ j =
    if j < τ then
      let _ : DecidablePred (fun k ↦ isCleanInnovation e τ k ∧ isCleanInnovation e τ (k + j)) :=
        Classical.decPred _
      let S := (Finset.range (τ - j)).filter
        (fun k ↦ isCleanInnovation e τ k ∧ isCleanInnovation e τ (k + j))
      if S.card = 0 then 0
      else ((1 : ℝ) / (S.card : ℝ)) • ∑ k ∈ S, Matrix.vecMulVec (e (k + j)) (e k)
    else 0 := by rfl

/-- Cleaned block-column empirical innovation autocovariance matrix $\hat{C}_e^{\mathrm{clean}}$. -/
noncomputable def cleanedEmpAlsAutocovBlock (e : ℕ → nz → ℝ) (τ N : ℕ) :
    Matrix (Fin N × nz) nz ℝ := fun q c ↦ cleanedEmpInnovAutocov e τ q.1 q.2 c
lemma cleanedEmpAlsAutocovBlock_def (e : ℕ → nz → ℝ) (τ N : ℕ) :
    cleanedEmpAlsAutocovBlock e τ N = fun q c ↦ cleanedEmpInnovAutocov e τ q.1 q.2 c := by rfl
@[simp, grind =] lemma cleanedEmpAlsAutocovBlock_apply (e : ℕ → nz → ℝ) (τ N : ℕ)
    (q : Fin N × nz) (c : nz) :
    cleanedEmpAlsAutocovBlock e τ N q c = cleanedEmpInnovAutocov e τ q.1 q.2 c := by rfl

/-- Cleaned stacked empirical autocovariance target vector $\mathbf{b}_{\mathrm{clean}}$. -/
noncomputable def cleanedEmpAlsTargetVec (e : ℕ → nz → ℝ) (τ N : ℕ) : nz × (Fin N × nz) → ℝ :=
  vecStack (cleanedEmpAlsAutocovBlock e τ N)
lemma cleanedEmpAlsTargetVec_def (e : ℕ → nz → ℝ) (τ N : ℕ) :
    cleanedEmpAlsTargetVec e τ N = vecStack (cleanedEmpAlsAutocovBlock e τ N) := by rfl
@[simp, grind =] lemma cleanedEmpAlsTargetVec_apply (e : ℕ → nz → ℝ) (τ N : ℕ)
    (q : nz × (Fin N × nz)) :
    cleanedEmpAlsTargetVec e τ N q = cleanedEmpInnovAutocov e τ q.2.1 q.2.2 q.1 := by rfl

/-- When all innovations in `{0, …, τ - 1}` are clean, `cleanedEmpInnovAutocov` equals
`empInnovAutocov`. -/
theorem cleanedEmpInnovAutocov_eq_empInnovAutocov_of_all_clean (e : ℕ → nz → ℝ) (τ j : ℕ)
    (hclean : ∀ k < τ, isCleanInnovation e τ k) :
    cleanedEmpInnovAutocov e τ j = empInnovAutocov e τ j := by
  rw [cleanedEmpInnovAutocov_def, empInnovAutocov_def]
  by_cases hj : j < τ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    dsimp only
    let instDec : DecidablePred (fun k ↦ isCleanInnovation e τ k ∧ isCleanInnovation e τ (k + j)) :=
      Classical.decPred _
    have hS : @Finset.filter ℕ _ instDec (Finset.range (τ - j)) = Finset.range (τ - j) :=
      @Finset.filter_true_of_mem ℕ _ instDec _ fun k hk ↦ by
        have hk_lt : k < τ - j := Finset.mem_range.mp hk
        exact ⟨hclean k (by omega), hclean (k + j) (by omega)⟩
    change (if (@Finset.filter ℕ _ instDec (Finset.range (τ - j))).card = 0 then 0
      else ((1 : ℝ) / ((@Finset.filter ℕ _ instDec (Finset.range (τ - j))).card : ℝ)) •
        ∑ k ∈ @Finset.filter ℕ _ instDec (Finset.range (τ - j)),
          Matrix.vecMulVec (e (k + j)) (e k)) = _
    rw [hS, Finset.card_range, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]

/-- When all innovations in `{0, …, τ - 1}` are clean, `cleanedEmpAlsTargetVec` equals
`empAlsTargetVec`. -/
theorem cleanedEmpAlsTargetVec_eq_empAlsTargetVec_of_all_clean (e : ℕ → nz → ℝ) (τ N : ℕ)
    (hclean : ∀ k < τ, isCleanInnovation e τ k) :
    cleanedEmpAlsTargetVec e τ N = empAlsTargetVec e τ N := by
  ext q; rw [cleanedEmpAlsTargetVec_apply, empAlsTargetVec_apply,
    cleanedEmpInnovAutocov_eq_empInnovAutocov_of_all_clean e τ q.2.1 hclean]

end InnovationCleaning

/-! ### 3. ALS-IRLS Parameter Reshaping, PSD Cone Updates, and Outer Loop -/

section AlsIrlsOuterAlgorithm

/-- Reshaped process-noise covariance matrix $\hat{Q}$ extracted from $\theta$. -/
def alsExtractQ {nx nz : Type*} (θ : (nx × nx) ⊕ (nz × nz) → ℝ) : Matrix nx nx ℝ :=
  vecUnstack (fun q ↦ θ (Sum.inl q))
lemma alsExtractQ_def {nx nz : Type*} (θ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsExtractQ θ = vecUnstack (fun q ↦ θ (Sum.inl q)) := by rfl
@[simp, grind =] lemma alsExtractQ_apply {nx nz : Type*} (θ : (nx × nx) ⊕ (nz × nz) → ℝ)
    (i j : nx) : alsExtractQ θ i j = θ (Sum.inl (j, i)) := by rfl

/-- Reshaped measurement-noise covariance matrix $\hat{R}$ extracted from $\theta$. -/
def alsExtractR {nx nz : Type*} (θ : (nx × nx) ⊕ (nz × nz) → ℝ) : Matrix nz nz ℝ :=
  vecUnstack (fun q ↦ θ (Sum.inr q))
lemma alsExtractR_def {nx nz : Type*} (θ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsExtractR θ = vecUnstack (fun q ↦ θ (Sum.inr q)) := by rfl
@[simp, grind =] lemma alsExtractR_apply {nx nz : Type*} (θ : (nx × nx) ⊕ (nz × nz) → ℝ)
    (i j : nz) : alsExtractR θ i j = θ (Sum.inr (j, i)) := by rfl

@[simp] lemma alsExtractQ_alsParamVec {nx nz : Type*} (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    alsExtractQ (alsParamVec Q R) = Q := by ext i j; simp
@[simp] lemma alsExtractR_alsParamVec {nx nz : Type*} (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    alsExtractR (alsParamVec Q R) = R := by ext i j; simp
@[simp] lemma alsParamVec_alsExtract {nx nz : Type*} (θ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsParamVec (alsExtractQ θ) (alsExtractR θ) = θ := by
  ext idx; rcases idx with ⟨j, i⟩ | ⟨j, i⟩ <;> simp

/-- Adaptive Huber threshold selection with positive fallback `δFallback` when `madScale = 0`. -/
noncomputable def adaptiveHuberDelta {m : ℕ} (rInit : Fin m → ℝ) (δFallback : ℝ) : ℝ :=
  let δMad := huberMadThreshold (fun i ↦ |rInit i|)
  if 0 < δMad then δMad else δFallback
lemma adaptiveHuberDelta_def {m : ℕ} (rInit : Fin m → ℝ) (δFallback : ℝ) :
    adaptiveHuberDelta rInit δFallback =
      let δMad := huberMadThreshold (fun i ↦ |rInit i|)
      if 0 < δMad then δMad else δFallback := by rfl

/-- Strictly positive guarantee for `adaptiveHuberDelta` whenever `0 < δFallback`. -/
theorem adaptiveHuberDelta_pos {m : ℕ} (rInit : Fin m → ℝ) {δFallback : ℝ} (hδ : 0 < δFallback) :
    0 < adaptiveHuberDelta rInit δFallback := by
  rw [adaptiveHuberDelta_def]; dsimp only; split_ifs with h
  · exact h
  · exact hδ

/-- State carried across outer iterations $N_k = 0, 1, \dots$ of the ALS-IRLS outer loop. -/
structure AlsIrlsOuterState (nx nz : Type*) where
  /-- Current process-noise covariance estimate $\hat{Q}^{(N_k)}$. -/
  estQ : Matrix nx nx ℝ
  /-- Current measurement-noise covariance estimate $\hat{R}^{(N_k)}$. -/
  estR : Matrix nz nz ℝ
  /-- Predicted state $\hat{x}_{N_k \tau + 1 | N_k \tau}$ entering outer batch `N_k`. -/
  xPred : nx → ℝ

/-- Outer-loop stopping criterion: terminates on Frobenius convergence or `Nsim ≤ Nk * max 1 τ`. -/
def alsIrlsOuterStopPred {nx nz : Type*} [Fintype nx] [Fintype nz] (ξCov : ℝ) (τ Nsim : ℕ)
    (prev cur : AlsIrlsOuterState nx nz) (Nk : ℕ) : Prop :=
  (0 < ξCov ∧ frobeniusNormSq (cur.estQ - prev.estQ) < ξCov ^ 2 ∧
      frobeniusNormSq (cur.estR - prev.estR) < ξCov ^ 2) ∨ Nsim ≤ Nk * max 1 τ
lemma alsIrlsOuterStopPred_def {nx nz : Type*} [Fintype nx] [Fintype nz] (ξCov : ℝ) (τ Nsim : ℕ)
    (prev cur : AlsIrlsOuterState nx nz) (Nk : ℕ) :
    alsIrlsOuterStopPred ξCov τ Nsim prev cur Nk ↔
      (0 < ξCov ∧ frobeniusNormSq (cur.estQ - prev.estQ) < ξCov ^ 2 ∧
          frobeniusNormSq (cur.estR - prev.estR) < ξCov ^ 2) ∨ Nsim ≤ Nk * max 1 τ := by rfl
@[simp, grind =] lemma alsIrlsOuterStopPred_iff {nx nz : Type*} [Fintype nx] [Fintype nz]
    (ξCov : ℝ) (τ Nsim : ℕ) (prev cur : AlsIrlsOuterState nx nz) (Nk : ℕ) :
    alsIrlsOuterStopPred ξCov τ Nsim prev cur Nk ↔
      (0 < ξCov ∧ frobeniusNormSq (cur.estQ - prev.estQ) < ξCov ^ 2 ∧
          frobeniusNormSq (cur.estR - prev.estR) < ξCov ^ 2) ∨ Nsim ≤ Nk * max 1 τ := by rfl

section OuterStepWithDecidable
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Inner IRLS outlier-robust parameter estimate $\theta^{(N_k)} = [Q_s^\star, R_s^\star]^\top$. -/
noncomputable def alsIrlsParamEst (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) : (nx × nx) ⊕ (nz × nz) → ℝ :=
  irlsAlgorithm (alsDesignMatrix F H K N) b δ ξ T θ₀
lemma alsIrlsParamEst_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsIrlsParamEst F H K N b δ ξ T θ₀ = irlsAlgorithm (alsDesignMatrix F H K N) b δ ξ T θ₀ := by
  rfl

/-- Raw reshaped process-noise covariance estimate before PSD cone projection. -/
noncomputable def alsIrlsRawQ (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) : Matrix nx nx ℝ :=
  alsExtractQ (alsIrlsParamEst F H K N b δ ξ T θ₀)
lemma alsIrlsRawQ_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsIrlsRawQ F H K N b δ ξ T θ₀ = alsExtractQ (alsIrlsParamEst F H K N b δ ξ T θ₀) := by rfl

/-- Raw reshaped measurement-noise covariance estimate before PSD cone projection. -/
noncomputable def alsIrlsRawR (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) : Matrix nz nz ℝ :=
  alsExtractR (alsIrlsParamEst F H K N b δ ξ T θ₀)
lemma alsIrlsRawR_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsIrlsRawR F H K N b δ ξ T θ₀ = alsExtractR (alsIrlsParamEst F H K N b δ ξ T θ₀) := by rfl

/-- PSD-cone projected process-noise covariance update. -/
noncomputable def alsIrlsProjQ (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) : Matrix nx nx ℝ :=
  psdProject (alsIrlsRawQ F H K N b δ ξ T θ₀)
lemma alsIrlsProjQ_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsIrlsProjQ F H K N b δ ξ T θ₀ = psdProject (alsIrlsRawQ F H K N b δ ξ T θ₀) := by rfl

/-- PSD-cone projected measurement-noise covariance update. -/
noncomputable def alsIrlsProjR (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) : Matrix nz nz ℝ :=
  psdProject (alsIrlsRawR F H K N b δ ξ T θ₀)
lemma alsIrlsProjR_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    alsIrlsProjR F H K N b δ ξ T θ₀ = psdProject (alsIrlsRawR F H K N b δ ξ T θ₀) := by rfl

/-- Positive semidefiniteness of `alsIrlsProjQ`. -/
theorem posSemidef_alsIrlsProjQ (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    (alsIrlsProjQ F H K N b δ ξ T θ₀).PosSemidef := posSemidef_psdProject _

/-- Positive semidefiniteness of `alsIrlsProjR`. -/
theorem posSemidef_alsIrlsProjR (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    (alsIrlsProjR F H K N b δ ξ T θ₀).PosSemidef := posSemidef_psdProject _

/-- Frobenius-norm optimality of `alsIrlsProjQ` among all PSD matrices `S : Matrix nx nx ℝ`. -/
theorem frobeniusNormSq_sub_alsIrlsProjQ_le (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) {S : Matrix nx nx ℝ} (hS : S.PosSemidef) :
    frobeniusNormSq (alsIrlsRawQ F H K N b δ ξ T θ₀ - alsIrlsProjQ F H K N b δ ξ T θ₀) ≤
      frobeniusNormSq (alsIrlsRawQ F H K N b δ ξ T θ₀ - S) :=
  frobeniusNormSq_sub_psdProject_le _ hS

/-- Frobenius-norm optimality of `alsIrlsProjR` among all PSD matrices `S : Matrix nz nz ℝ`. -/
theorem frobeniusNormSq_sub_alsIrlsProjR_le (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) (N : ℕ) (b : nz × (Fin N × nz) → ℝ) (δ ξ : ℝ) (T : ℕ)
    (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) {S : Matrix nz nz ℝ} (hS : S.PosSemidef) :
    frobeniusNormSq (alsIrlsRawR F H K N b δ ξ T θ₀ - alsIrlsProjR F H K N b δ ξ T θ₀) ≤
      frobeniusNormSq (alsIrlsRawR F H K N b δ ξ T θ₀ - S) :=
  frobeniusNormSq_sub_psdProject_le _ hS

/-- Single outer iteration of the ALS-IRLS algorithm with PSD cone projection. -/
noncomputable def alsIrlsOuterStep (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (z : ℕ → nz → ℝ)
    (τ N T : ℕ) (δ ξ : ℝ) (useClean : Bool) (Nk : ℕ)
    (st : AlsIrlsOuterState nx nz) : AlsIrlsOuterState nx nz :=
  let K := steadyStateFilterGain F H st.estQ st.estR
  let zBatch : ℕ → nz → ℝ := fun k ↦ z (Nk * τ + k)
  let eBatch := alsWindowInnovation F H K st.xPred zBatch
  let b := if useClean then cleanedEmpAlsTargetVec eBatch τ N else empAlsTargetVec eBatch τ N
  let θ₀ := alsParamVec st.estQ st.estR
  { estQ := alsIrlsProjQ F H K N b δ ξ T θ₀
    estR := alsIrlsProjR F H K N b δ ξ T θ₀
    xPred := alsWindowNextPred F H K st.xPred zBatch τ }
lemma alsIrlsOuterStep_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (z : ℕ → nz → ℝ)
    (τ N T : ℕ) (δ ξ : ℝ) (useClean : Bool) (Nk : ℕ) (st : AlsIrlsOuterState nx nz) :
    alsIrlsOuterStep F H z τ N T δ ξ useClean Nk st =
      let K := steadyStateFilterGain F H st.estQ st.estR
      let zBatch : ℕ → nz → ℝ := fun k ↦ z (Nk * τ + k)
      let eBatch := alsWindowInnovation F H K st.xPred zBatch
      let b := if useClean then cleanedEmpAlsTargetVec eBatch τ N else empAlsTargetVec eBatch τ N
      let θ₀ := alsParamVec st.estQ st.estR
      { estQ := alsIrlsProjQ F H K N b δ ξ T θ₀
        estR := alsIrlsProjR F H K N b δ ξ T θ₀
        xPred := alsWindowNextPred F H K st.xPred zBatch τ } := by rfl

/-- Infinite sequence of outer-loop states starting from $\hat{x}_{1|0} = F \hat{x}_{0|0}$. -/
noncomputable def alsIrlsOuterSeq (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (x00 : nx → ℝ)
    (Q₀ : Matrix nx nx ℝ) (R₀ : Matrix nz nz ℝ) (z : ℕ → nz → ℝ)
    (τ N T : ℕ) (δ ξ : ℝ) (useClean : Bool) : ℕ → AlsIrlsOuterState nx nz
  | 0 => { estQ := Q₀, estR := R₀, xPred := F *ᵥ x00 }
  | Nk + 1 =>
    alsIrlsOuterStep F H z τ N T δ ξ useClean Nk
      (alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean Nk)
@[simp, grind =] lemma alsIrlsOuterSeq_zero (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (x00 : nx → ℝ) (Q₀ : Matrix nx nx ℝ) (R₀ : Matrix nz nz ℝ) (z : ℕ → nz → ℝ)
    (τ N T : ℕ) (δ ξ : ℝ) (useClean : Bool) :
    alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean 0 =
      { estQ := Q₀, estR := R₀, xPred := F *ᵥ x00 } := by rfl
@[simp, grind =] lemma alsIrlsOuterSeq_succ (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (x00 : nx → ℝ) (Q₀ : Matrix nx nx ℝ) (R₀ : Matrix nz nz ℝ) (z : ℕ → nz → ℝ)
    (τ N T : ℕ) (δ ξ : ℝ) (useClean : Bool) (Nk : ℕ) :
    alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean (Nk + 1) =
      alsIrlsOuterStep F H z τ N T δ ξ useClean Nk
        (alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean Nk) := by rfl

private noncomputable def alsIrlsOuterLoop (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (z : ℕ → nz → ℝ) (τ N T Nsim : ℕ) (δ ξ ξCov : ℝ) (useClean : Bool)
    (stPrev : AlsIrlsOuterState nx nz) (Nk : ℕ) : ℕ → Matrix nx nx ℝ × Matrix nz nz ℝ
  | 0 =>
    let stCur := alsIrlsOuterStep F H z τ N T δ ξ useClean Nk stPrev
    (stCur.estQ, stCur.estR)
  | fuel + 1 =>
    let stCur := alsIrlsOuterStep F H z τ N T δ ξ useClean Nk stPrev
    let _ := Classical.propDecidable (alsIrlsOuterStopPred ξCov τ Nsim stPrev stCur (Nk + 1))
    if alsIrlsOuterStopPred ξCov τ Nsim stPrev stCur (Nk + 1) then (stCur.estQ, stCur.estR)
    else alsIrlsOuterLoop F H z τ N T Nsim δ ξ ξCov useClean stCur (Nk + 1) fuel

/-- Complete executable ALS-IRLS repeat-until outer loop up to simulation horizon `Nsim`. -/
noncomputable def alsIrlsAlgorithm (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (x00 : nx → ℝ)
    (Q₀ : Matrix nx nx ℝ) (R₀ : Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (τ N T Nsim : ℕ)
    (δ ξ ξCov : ℝ) (useClean : Bool) : Matrix nx nx ℝ × Matrix nz nz ℝ :=
  let maxOuter := (Nsim + max 1 τ - 1) / max 1 τ
  alsIrlsOuterLoop F H z τ N T Nsim δ ξ ξCov useClean
    { estQ := Q₀, estR := R₀, xPred := F *ᵥ x00 } 0 (maxOuter - 1)

private lemma alsIrlsOuterLoop_spec (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (x00 : nx → ℝ)
    (Q₀ : Matrix nx nx ℝ) (R₀ : Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (τ N T Nsim : ℕ)
    (δ ξ ξCov : ℝ) (useClean : Bool) :
    ∀ (fuel s : ℕ), Nsim ≤ (s + 1 + fuel) * max 1 τ → ∃ k ≤ fuel,
      let seq := alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean
      alsIrlsOuterLoop F H z τ N T Nsim δ ξ ξCov useClean (seq s) s fuel =
        ((seq (s + 1 + k)).estQ, (seq (s + 1 + k)).estR) ∧
      alsIrlsOuterStopPred ξCov τ Nsim (seq (s + k)) (seq (s + 1 + k)) (s + 1 + k) ∧
      ∀ j < k, ¬ alsIrlsOuterStopPred ξCov τ Nsim (seq (s + j)) (seq (s + 1 + j)) (s + 1 + j)
  | 0, s, hN => ⟨0, le_rfl, by simp [alsIrlsOuterLoop], Or.inr (by simpa using hN),
      fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | fuel + 1, s, hN => by
    classical dsimp [alsIrlsOuterLoop]; split_ifs with hstop
    · exact ⟨0, Nat.zero_le _, by simp, by simpa using hstop,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · have hN' : Nsim ≤ (s + 1 + 1 + fuel) * max 1 τ := by
        simpa [show s + 1 + 1 + fuel = s + 1 + (fuel + 1) by omega] using hN
      obtain ⟨k, hk_le, heq, hstop_k, hprev⟩ :=
        alsIrlsOuterLoop_spec F H x00 Q₀ R₀ z τ N T Nsim δ ξ ξCov useClean fuel (s + 1) hN'
      refine ⟨k + 1, Nat.succ_le_succ hk_le,
        by simpa [show s + 1 + 1 + k = s + 1 + (k + 1) by omega] using heq,
        by rwa [show s + 1 + k = s + (k + 1) by omega,
          show s + 1 + 1 + k = s + 1 + (k + 1) by omega] at hstop_k, fun j hj ↦ ?_⟩
      rcases j with _ | j
      · simpa using hstop
      · have hj' := hprev j (Nat.lt_of_succ_lt_succ hj)
        rwa [show s + 1 + j = s + (j + 1) by omega,
          show s + 1 + 1 + j = s + 1 + (j + 1) by omega] at hj'

/-- Exact execution and PSD-preservation specification of `alsIrlsAlgorithm`. -/
theorem alsIrlsAlgorithm_spec (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (x00 : nx → ℝ)
    (Q₀ : Matrix nx nx ℝ) (R₀ : Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (τ N T Nsim : ℕ)
    (δ ξ ξCov : ℝ) (useClean : Bool) :
    let seq := alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean
    let maxOuter := max 1 ((Nsim + max 1 τ - 1) / max 1 τ)
    ∃ Nk : ℕ, 1 ≤ Nk ∧ Nk ≤ maxOuter ∧
      alsIrlsAlgorithm F H x00 Q₀ R₀ z τ N T Nsim δ ξ ξCov useClean =
        ((seq Nk).estQ, (seq Nk).estR) ∧
      (seq Nk).estQ.PosSemidef ∧ (seq Nk).estR.PosSemidef ∧
      alsIrlsOuterStopPred ξCov τ Nsim (seq (Nk - 1)) (seq Nk) Nk ∧
      ∀ m : ℕ, 1 ≤ m → m < Nk → ¬ alsIrlsOuterStopPred ξCov τ Nsim (seq (m - 1)) (seq m) m := by
  dsimp only; let step := max 1 τ
  have hstep_pos : 0 < step := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 τ)
  let q := (Nsim + step - 1) / step
  have hN_bound : Nsim ≤ (0 + 1 + (q - 1)) * step := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · have hlt : Nsim + step - 1 < step := (Nat.div_eq_zero_iff.mp hq).resolve_left (by omega)
      simp [show Nsim = 0 by omega]
    · rw [show 0 + 1 + (q - 1) = q by omega]
      have hmod := Nat.div_add_mod (Nsim + step - 1) step
      have hrem := Nat.mod_lt (Nsim + step - 1) hstep_pos
      have hmul : step * q = q * step := Nat.mul_comm step q
      have hsum : Nsim + step - 1 < q * step + step := by
        change Nsim + step - 1 < ((Nsim + step - 1) / step) * step + step; linarith
      omega
  obtain ⟨k, hk_le, heq, hstop, hprev⟩ :=
    alsIrlsOuterLoop_spec F H x00 Q₀ R₀ z τ N T Nsim δ ξ ξCov useClean (q - 1) 0 hN_bound
  have hk_max : k + 1 ≤ max 1 ((Nsim + max 1 τ - 1) / max 1 τ) := by
    have : k ≤ q - 1 := hk_le; change k + 1 ≤ max 1 q; omega
  have hpsdQ : ((alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean (k + 1)).estQ).PosSemidef := by
    rw [alsIrlsOuterSeq_succ, alsIrlsOuterStep_def]; exact posSemidef_alsIrlsProjQ _ _ _ _ _ _ _ _ _
  have hpsdR : ((alsIrlsOuterSeq F H x00 Q₀ R₀ z τ N T δ ξ useClean (k + 1)).estR).PosSemidef := by
    rw [alsIrlsOuterSeq_succ, alsIrlsOuterStep_def]; exact posSemidef_alsIrlsProjR _ _ _ _ _ _ _ _ _
  refine ⟨k + 1, by omega, hk_max, by simpa [alsIrlsAlgorithm, q, step, Nat.add_comm] using heq,
    hpsdQ, hpsdR, by simpa [Nat.add_comm] using hstop, fun m hm1 hmk ↦ ?_⟩
  have hp := hprev (m - 1) (by omega)
  rwa [show 0 + (m - 1) = m - 1 by omega, show 0 + 1 + (m - 1) = m by omega] at hp

/-- Inner IRLS monotone descent, cluster-point optimality, and global convergence on the ALS
design matrix `alsDesignMatrix F H K N` when `(Aᵀ * A).PosDef` and `0 < δ`. -/
theorem alsIrls_inner_descent_and_stationarity {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {K : Matrix nx nz ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef)
    (b : nz × (Fin N × nz) → ℝ) {δ : ℝ} (hδ : 0 < δ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    let A := alsDesignMatrix F H K N
    (∀ t : ℕ, huberRegressionObj A b δ (irlsSeq A b δ θ₀ (t + 1)) ≤
        huberRegressionObj A b δ (irlsSeq A b δ θ₀ t)) ∧
      (∃ θ_star, MapClusterPt θ_star Filter.atTop (irlsSeq A b δ θ₀) ∧
        IsHuberStationary A b δ θ_star ∧ IsMinOn (huberRegressionObj A b δ) Set.univ θ_star) ∧
      ∀ θ_star, IsHuberStationary A b δ θ_star → HasFullRankInliers A b δ θ_star →
        Filter.Tendsto (irlsSeq A b δ θ₀) Filter.atTop (nhds θ_star) := by
  dsimp only; set A := alsDesignMatrix F H K N
  obtain ⟨θ_star, hcl⟩ := exists_mapClusterPt_irlsSeq hA b hδ θ₀
  exact ⟨huberRegressionObj_irlsSeq_succ_le hA b hδ θ₀,
    ⟨θ_star, hcl, isHuberStationary_of_mapClusterPt_irlsSeq hA b hδ hcl,
      isMinOn_of_mapClusterPt_irlsSeq hA b hδ hcl⟩,
    fun _ hstat hinl ↦ tendsto_irlsSeq_of_hasFullRankInliers hA hδ hstat hinl θ₀⟩

/-- Exact noise covariance recovery by ALS-IRLS on the uncontaminated population target vector
`alsTargetVec F H K P R N` from **every** initializer `θ₀` whenever $Q, R \succeq 0$. -/
theorem alsIrlsParamEst_exact_recovery {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {K : Matrix nx nz ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef)
    (hInv : IsUnit
      ((1 : Matrix (nx × nx) (nx × nx) ℝ) - closedLoopMat F H K ⊗ₖ closedLoopMat F H K).det)
    (hP : IsSteadyStateResidualCov F H Q R K P) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) (T : ℕ) (θ₀ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    let b := alsTargetVec F H K P R N
    alsIrlsParamEst F H K N b δ ξ T θ₀ = alsParamVec Q R ∧
      alsIrlsProjQ F H K N b δ ξ T θ₀ = Q ∧ alsIrlsProjR F H K N b δ ξ T θ₀ = R := by
  dsimp only; set A := alsDesignMatrix F H K N; set b := alsTargetVec F H K P R N
  set θ_true := alsParamVec Q R
  have hb_eq : b = A *ᵥ θ_true := (alsDesignMatrix_mulVec_alsParamVec F H K Q R P N hInv hP).symm
  have hstep_any : ∀ θ : (nx × nx) ⊕ (nz × nz) → ℝ, irlsStep A b δ θ = θ_true := fun θ ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_irlsWeightedGram hA b hδ θ)
    have hgram : Aᵀ *ᵥ (irlsWeightMatrix A b δ θ *ᵥ b) = irlsWeightedGram A b δ θ *ᵥ θ_true := by
      rw [hb_eq, irlsWeightedGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [irlsStep_def, hgram, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  obtain ⟨t, ht1, _, halg_eq, _, _⟩ := irlsAlgorithm_spec A b δ ξ T θ₀
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨k, rfl⟩
  have hparam : alsIrlsParamEst F H K N b δ ξ T θ₀ = θ_true := by
    rw [alsIrlsParamEst_def, halg_eq, irlsSeq_succ, hstep_any]
  exact ⟨hparam,
    by rw [alsIrlsProjQ_def, alsIrlsRawQ_def, hparam, alsExtractQ_alsParamVec,
        psdProject_eq_self_iff.mpr hQ],
    by rw [alsIrlsProjR_def, alsIrlsRawR_def, hparam, alsExtractR_alsParamVec,
        psdProject_eq_self_iff.mpr hR]⟩

end OuterStepWithDecidable
end AlsIrlsOuterAlgorithm

/-! ### 4. ALS Identifiability Dimension Bound -/

section IdentifiabilityDimension

/-- Necessary dimension condition for ALS Gram-matrix positive definiteness: whenever
`((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef` holds, `n_x^2 + n_z^2 ≤ N * n_z^2`.
-/
theorem alsIdentifiability_dimension_bound {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nx] [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {K : Matrix nx nz ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef) :
    Fintype.card nx ^ 2 + Fintype.card nz ^ 2 ≤ N * Fintype.card nz ^ 2 := by
  set A := alsDesignMatrix F H K N
  have hinj : Function.Injective A.mulVecLin := by
    have hmul := (ProbabilityTheory.posDef_gramMatrix_iff_injective A).mp
      (by rwa [ProbabilityTheory.gramMatrix_def])
    exact fun u v huv ↦ hmul (by simpa [Matrix.mulVecLin_apply] using huv)
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi] at hrank
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hrank; nlinarith

end IdentifiabilityDimension

/-! ### 5. Instrumented Arithmetic Cost Accounting and Computational Complexity -/

section ComputationalComplexity

/-- Scalar operation count in one inner IRLS step for residual and Huber weights. -/
def irlsResidualWeightOps (nx nz N : ℕ) : ℕ := (2 * (nx ^ 2 + nz ^ 2) + 3) * (N * nz ^ 2)
lemma irlsResidualWeightOps_def (nx nz N : ℕ) :
    irlsResidualWeightOps nx nz N = (2 * (nx ^ 2 + nz ^ 2) + 3) * (N * nz ^ 2) := by rfl
@[simp, grind =] lemma irlsResidualWeightOps_apply (nx nz N : ℕ) :
    irlsResidualWeightOps nx nz N = (2 * (nx ^ 2 + nz ^ 2) + 3) * (N * nz ^ 2) := by rfl

/-- Scalar operation count in one inner IRLS step for forming $\mathcal{A}^\top W \mathcal{A}$
and $\mathcal{A}^\top W b$. -/
def irlsWeightedGramOps (nx nz N : ℕ) : ℕ :=
  2 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) ^ 2 + 3 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) + N * nz ^ 2
lemma irlsWeightedGramOps_def (nx nz N : ℕ) : irlsWeightedGramOps nx nz N =
    2 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) ^ 2 +
      3 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) + N * nz ^ 2 := by rfl
@[simp, grind =] lemma irlsWeightedGramOps_apply (nx nz N : ℕ) : irlsWeightedGramOps nx nz N =
    2 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) ^ 2 +
      3 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) + N * nz ^ 2 := by rfl

/-- Scalar operation count in one inner IRLS step for solving the dense normal equations. -/
def irlsNormalEqSolveOps (nx nz : ℕ) : ℕ := (nx ^ 2 + nz ^ 2) ^ 3 + 2 * (nx ^ 2 + nz ^ 2) ^ 2
lemma irlsNormalEqSolveOps_def (nx nz : ℕ) :
    irlsNormalEqSolveOps nx nz = (nx ^ 2 + nz ^ 2) ^ 3 + 2 * (nx ^ 2 + nz ^ 2) ^ 2 := by rfl
@[simp, grind =] lemma irlsNormalEqSolveOps_apply (nx nz : ℕ) :
    irlsNormalEqSolveOps nx nz = (nx ^ 2 + nz ^ 2) ^ 3 + 2 * (nx ^ 2 + nz ^ 2) ^ 2 := by rfl

/-- Total scalar operation count of one inner IRLS iteration. -/
def irlsSingleStepOps (nx nz N : ℕ) : ℕ :=
  irlsResidualWeightOps nx nz N + irlsWeightedGramOps nx nz N + irlsNormalEqSolveOps nx nz
lemma irlsSingleStepOps_def (nx nz N : ℕ) : irlsSingleStepOps nx nz N =
    irlsResidualWeightOps nx nz N + irlsWeightedGramOps nx nz N + irlsNormalEqSolveOps nx nz := by
  rfl
@[simp, grind =] lemma irlsSingleStepOps_apply (nx nz N : ℕ) : irlsSingleStepOps nx nz N =
    irlsResidualWeightOps nx nz N + irlsWeightedGramOps nx nz N + irlsNormalEqSolveOps nx nz := by
  rfl

/-- Scalar operation count of solving the $n_x \times n_x$ steady-state Lyapunov / DARE step. -/
def lyapunovSolveOps (nx nz : ℕ) : ℕ := 30 * nx ^ 3 + 6 * nx ^ 2 * nz + 2 * nz ^ 3
lemma lyapunovSolveOps_def (nx nz : ℕ) :
    lyapunovSolveOps nx nz = 30 * nx ^ 3 + 6 * nx ^ 2 * nz + 2 * nz ^ 3 := by rfl
@[simp, grind =] lemma lyapunovSolveOps_apply (nx nz : ℕ) :
    lyapunovSolveOps nx nz = 30 * nx ^ 3 + 6 * nx ^ 2 * nz + 2 * nz ^ 3 := by rfl

/-- Scalar operation count of constructing the ALS design matrix $\mathcal{A}$ across $N$ lags. -/
def alsDesignConstructOps (nx nz N : ℕ) : ℕ :=
  4 * (nx ^ 2 + nz ^ 2) * nx ^ 3 + 2 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2)
lemma alsDesignConstructOps_def (nx nz N : ℕ) : alsDesignConstructOps nx nz N =
    4 * (nx ^ 2 + nz ^ 2) * nx ^ 3 + 2 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) := by rfl
@[simp, grind =] lemma alsDesignConstructOps_apply (nx nz N : ℕ) : alsDesignConstructOps nx nz N =
    4 * (nx ^ 2 + nz ^ 2) * nx ^ 3 + 2 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) := by rfl

/-- Scalar operation count of propagating the Kalman state predictor across batch length `τ`. -/
def alsWindowFilterOps (nx nz τ : ℕ) : ℕ := τ * (2 * nx ^ 2 + 4 * nx * nz + nx + nz)
lemma alsWindowFilterOps_def (nx nz τ : ℕ) :
    alsWindowFilterOps nx nz τ = τ * (2 * nx ^ 2 + 4 * nx * nz + nx + nz) := by rfl
@[simp, grind =] lemma alsWindowFilterOps_apply (nx nz τ : ℕ) :
    alsWindowFilterOps nx nz τ = τ * (2 * nx ^ 2 + 4 * nx * nz + nx + nz) := by rfl

/-- Scalar operation count of forming the empirical autocovariance vector $\mathbf{b}$ on `τ`. -/
def alsEmpAutocovOps (nz τ N : ℕ) : ℕ := 2 * N * τ * nz ^ 2
lemma alsEmpAutocovOps_def (nz τ N : ℕ) : alsEmpAutocovOps nz τ N = 2 * N * τ * nz ^ 2 := by rfl
@[simp, grind =] lemma alsEmpAutocovOps_apply (nz τ N : ℕ) :
    alsEmpAutocovOps nz τ N = 2 * N * τ * nz ^ 2 := by rfl

/-- Per-outer-iteration solver operation count: Lyapunov/DARE solve, ALS design construction, and
`T` inner IRLS iterations. -/
def alsIrlsRegressionOuterOps (nx nz N T : ℕ) : ℕ :=
  lyapunovSolveOps nx nz + alsDesignConstructOps nx nz N + T * irlsSingleStepOps nx nz N
lemma alsIrlsRegressionOuterOps_def (nx nz N T : ℕ) : alsIrlsRegressionOuterOps nx nz N T =
    lyapunovSolveOps nx nz + alsDesignConstructOps nx nz N + T * irlsSingleStepOps nx nz N := by rfl
@[simp, grind =] lemma alsIrlsRegressionOuterOps_apply (nx nz N T : ℕ) :
    alsIrlsRegressionOuterOps nx nz N T =
      lyapunovSolveOps nx nz + alsDesignConstructOps nx nz N + T * irlsSingleStepOps nx nz N := by
  rfl

/-- Full per-outer-iteration operation count including window innovation filtering and empirical
autocovariance accumulation over batch length `τ`. -/
def alsIrlsFullOuterIterOps (nx nz τ N T : ℕ) : ℕ :=
  alsIrlsRegressionOuterOps nx nz N T + alsWindowFilterOps nx nz τ + alsEmpAutocovOps nz τ N
lemma alsIrlsFullOuterIterOps_def (nx nz τ N T : ℕ) : alsIrlsFullOuterIterOps nx nz τ N T =
    alsIrlsRegressionOuterOps nx nz N T + alsWindowFilterOps nx nz τ + alsEmpAutocovOps nz τ N := by
  rfl
@[simp, grind =] lemma alsIrlsFullOuterIterOps_apply (nx nz τ N T : ℕ) :
    alsIrlsFullOuterIterOps nx nz τ N T =
      alsIrlsRegressionOuterOps nx nz N T + alsWindowFilterOps nx nz τ +
        alsEmpAutocovOps nz τ N := by rfl

/-- Dominant per-outer-iteration complexity expression $T \, N n_z^2 (n_x^2 + n_z^2)^2$. -/
def alsIrlsOuterIterComplexityBound (nx nz N T : ℕ) : ℕ := T * N * nz ^ 2 * (nx ^ 2 + nz ^ 2) ^ 2
lemma alsIrlsOuterIterComplexityBound_def (nx nz N T : ℕ) :
    alsIrlsOuterIterComplexityBound nx nz N T = T * N * nz ^ 2 * (nx ^ 2 + nz ^ 2) ^ 2 := by rfl
@[simp, grind =] lemma alsIrlsOuterIterComplexityBound_apply (nx nz N T : ℕ) :
    alsIrlsOuterIterComplexityBound nx nz N T = T * N * nz ^ 2 * (nx ^ 2 + nz ^ 2) ^ 2 := by rfl

/-- Inner IRLS step dominance lemma under `1 ≤ nz` and `nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2`. -/
theorem irlsSingleStepOps_le_under_identifiability {nx nz N : ℕ} (hnz : 1 ≤ nz)
    (hId : nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2) :
    2 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) ^ 2 ≤ irlsSingleStepOps nx nz N ∧
      irlsSingleStepOps nx nz N ≤ 14 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) ^ 2 := by
  let m := N * nz ^ 2; let p := nx ^ 2 + nz ^ 2
  have hp1 : 1 ≤ p := by
    have : 1 ≤ nz ^ 2 := by nlinarith
    change 1 ≤ nx ^ 2 + nz ^ 2; omega
  have hp_le_p2 : p ≤ p ^ 2 := by nlinarith
  have h1_le_p2 : 1 ≤ p ^ 2 := by nlinarith
  have hm1 : 1 ≤ m := le_trans hp1 hId
  have hlo : 2 * m * p ^ 2 ≤ irlsSingleStepOps nx nz N := by
    rw [irlsSingleStepOps_def, irlsWeightedGramOps_def]
    change 2 * m * p ^ 2 ≤ irlsResidualWeightOps nx nz N +
      (2 * m * p ^ 2 + 3 * m * p + m) + irlsNormalEqSolveOps nx nz; omega
  have hstep1 : irlsResidualWeightOps nx nz N ≤ 5 * m * p ^ 2 := by
    rw [irlsResidualWeightOps_def]; change (2 * p + 3) * m ≤ 5 * m * p ^ 2; nlinarith
  have hstep2 : irlsWeightedGramOps nx nz N ≤ 6 * m * p ^ 2 := by
    rw [irlsWeightedGramOps_def]; change 2 * m * p ^ 2 + 3 * m * p + m ≤ 6 * m * p ^ 2; nlinarith
  have hstep3 : irlsNormalEqSolveOps nx nz ≤ 3 * m * p ^ 2 := by
    rw [irlsNormalEqSolveOps_def]
    have hp3 : p ^ 3 ≤ m * p ^ 2 := by
      calc p ^ 3 = p * p ^ 2 := by ring
        _ ≤ m * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hId
    have hp2 : 2 * p ^ 2 ≤ 2 * m * p ^ 2 := by nlinarith
    change p ^ 3 + 2 * p ^ 2 ≤ 3 * m * p ^ 2; linarith
  refine ⟨hlo, ?_⟩; rw [irlsSingleStepOps_def]
  calc irlsResidualWeightOps nx nz N + irlsWeightedGramOps nx nz N + irlsNormalEqSolveOps nx nz
      ≤ 5 * m * p ^ 2 + 6 * m * p ^ 2 + 3 * m * p ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hstep1 hstep2) hstep3
    _ = 14 * (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) ^ 2 := by
        change 5 * m * p ^ 2 + 6 * m * p ^ 2 + 3 * m * p ^ 2 = 14 * m * p ^ 2; ring

private lemma nx_cube_le_mp_sq {nx nz N : ℕ} (hId : nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2) :
    nx ^ 3 ≤ (N * nz ^ 2) * (nx ^ 2 + nz ^ 2) ^ 2 := by
  let m := N * nz ^ 2; let p := nx ^ 2 + nz ^ 2
  have hnx2_p : nx ^ 2 ≤ p := Nat.le_add_right _ _
  have hnx2_m : nx ^ 2 ≤ m := le_trans hnx2_p hId
  rcases Nat.eq_zero_or_pos nx with rfl | hnx
  · simp
  · have hnx_le_p2 : nx ≤ p ^ 2 :=
      le_trans (le_trans (by nlinarith : nx ≤ nx ^ 2) hnx2_p) (by nlinarith : p ≤ p ^ 2)
    calc nx ^ 3 = nx ^ 2 * nx := by ring
      _ ≤ m * p ^ 2 := Nat.mul_le_mul hnx2_m hnx_le_p2

/-- Per-outer-iteration solver complexity bound: under `nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2`, `1 ≤ nz`,
and `1 ≤ T`, `alsIrlsRegressionOuterOps nx nz N T` satisfies two-sided $\Theta(B)$ bounds. -/
theorem alsIrlsRegressionOuterOps_le_complexityBound {nx nz N T : ℕ} (hnz : 1 ≤ nz) (hT : 1 ≤ T)
    (hId : nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2) :
    2 * alsIrlsOuterIterComplexityBound nx nz N T ≤ alsIrlsRegressionOuterOps nx nz N T ∧
      alsIrlsRegressionOuterOps nx nz N T ≤ 58 * alsIrlsOuterIterComplexityBound nx nz N T := by
  let m := N * nz ^ 2; let p := nx ^ 2 + nz ^ 2; let B := T * N * nz ^ 2 * p ^ 2
  have hm_eq : T * (m * p ^ 2) = B := by change T * ((N * nz ^ 2) * p ^ 2) = _; ring
  have hmp_le_B : m * p ^ 2 ≤ B := by
    rw [← hm_eq]; exact le_trans (by simp) (Nat.mul_le_mul_right (m * p ^ 2) hT)
  have hp1 : 1 ≤ p := by
    have : 1 ≤ nz ^ 2 := by nlinarith
    change 1 ≤ nx ^ 2 + nz ^ 2; omega
  have hm1 : 1 ≤ m := le_trans hp1 hId
  have hnx3 : nx ^ 3 ≤ m * p ^ 2 := nx_cube_le_mp_sq hId
  have hnz_p2 : nz ≤ p ^ 2 :=
    le_trans (by change nz ≤ nx ^ 2 + nz ^ 2; nlinarith : nz ≤ p) (by nlinarith : p ≤ p ^ 2)
  have hnz2_m : nz ^ 2 ≤ m := by
    have hN1 : 1 ≤ N := by
      by_contra hN0; have h0 : N = 0 := by omega
      have hm0 : m = 0 := by change N * nz ^ 2 = 0; simp [h0]
      omega
    change nz ^ 2 ≤ N * nz ^ 2; nlinarith
  have hnz3 : nz ^ 3 ≤ m * p ^ 2 := by
    calc nz ^ 3 = nz ^ 2 * nz := by ring
      _ ≤ m * p ^ 2 := Nat.mul_le_mul hnz2_m hnz_p2
  have hnx2nz : nx ^ 2 * nz ≤ m * p ^ 2 :=
    Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) hId) hnz_p2
  have hLyap : lyapunovSolveOps nx nz ≤ 38 * B :=
    le_trans (by rw [lyapunovSolveOps_def]; linarith) (Nat.mul_le_mul_left 38 hmp_le_B)
  have hDesign : alsDesignConstructOps nx nz N ≤ 6 * B := by
    have h1 : p * nx ^ 3 ≤ m * p ^ 2 := by
      have hnx2_p : nx ^ 2 ≤ p := Nat.le_add_right _ _
      have hnx_m : nx ≤ m := by
        rcases Nat.eq_zero_or_pos nx with rfl | hnx
        · omega
        · exact le_trans (le_trans (by nlinarith : nx ≤ nx ^ 2) hnx2_p) hId
      calc p * nx ^ 3 = nx * (p * nx ^ 2) := by ring
        _ ≤ m * (p * p) := Nat.mul_le_mul hnx_m (Nat.mul_le_mul_left p hnx2_p)
        _ = m * p ^ 2 := by ring
    have h2 : m * p ≤ m * p ^ 2 := by
      have : p ≤ p ^ 2 := by nlinarith
      nlinarith
    have hdes_mp : alsDesignConstructOps nx nz N ≤ 6 * (m * p ^ 2) := by
      rw [alsDesignConstructOps_def]; change 4 * p * nx ^ 3 + 2 * m * p ≤ 6 * (m * p ^ 2); nlinarith
    exact le_trans hdes_mp (Nat.mul_le_mul_left 6 hmp_le_B)
  obtain ⟨hirls_lo, hirls_hi⟩ := irlsSingleStepOps_le_under_identifiability hnz hId
  have hT_lo : 2 * B ≤ T * irlsSingleStepOps nx nz N := by
    calc 2 * B = T * (2 * (N * nz ^ 2) * p ^ 2) := by rw [← hm_eq]; ring
      _ ≤ T * irlsSingleStepOps nx nz N := Nat.mul_le_mul_left T hirls_lo
  have hT_hi : T * irlsSingleStepOps nx nz N ≤ 14 * B := by
    calc T * irlsSingleStepOps nx nz N
        ≤ T * (14 * (N * nz ^ 2) * p ^ 2) := Nat.mul_le_mul_left T hirls_hi
      _ = 14 * B := by rw [← hm_eq]; ring
  rw [alsIrlsRegressionOuterOps_def, alsIrlsOuterIterComplexityBound_def]
  change 2 * B ≤ _ ∧ _ ≤ 58 * B; exact ⟨by omega, by linarith⟩

/-- Full per-outer-iteration complexity bound including online window costs when
`τ ≤ c_τ * T * (nx ^ 2 + nz ^ 2) ^ 2`. -/
theorem alsIrlsFullOuterIterOps_le_complexityBound {nx nz τ N T c_τ : ℕ} (hnz : 1 ≤ nz)
    (hT : 1 ≤ T) (hId : nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2) (hτ : τ ≤ c_τ * T * (nx ^ 2 + nz ^ 2) ^ 2) :
    alsIrlsFullOuterIterOps nx nz τ N T ≤
      (58 + 7 * c_τ) * alsIrlsOuterIterComplexityBound nx nz N T := by
  let m := N * nz ^ 2; let p := nx ^ 2 + nz ^ 2; let B := T * N * nz ^ 2 * p ^ 2
  have hReg : alsIrlsRegressionOuterOps nx nz N T ≤ 58 * B := by
    simpa only [alsIrlsOuterIterComplexityBound_def] using
      (alsIrlsRegressionOuterOps_le_complexityBound hnz hT hId).2
  have hFilt : alsWindowFilterOps nx nz τ ≤ 5 * c_τ * B := by
    rw [alsWindowFilterOps_def]
    have hstep_cost : 2 * nx ^ 2 + 4 * nx * nz + nx + nz ≤ 5 * p := by
      have h2nxz : 2 * nx * nz ≤ nx ^ 2 + nz ^ 2 := by nlinarith [sq_nonneg ((nx : ℤ) - (nz : ℤ))]
      have hnx_le : nx ≤ nx ^ 2 := by nlinarith
      have hnz_le : nz ≤ nz ^ 2 := by nlinarith
      change 2 * nx ^ 2 + 4 * nx * nz + nx + nz ≤ 5 * (nx ^ 2 + nz ^ 2); linarith
    calc τ * (2 * nx ^ 2 + 4 * nx * nz + nx + nz)
        ≤ (c_τ * T * p ^ 2) * (5 * m) :=
          Nat.mul_le_mul hτ (le_trans hstep_cost (Nat.mul_le_mul_left 5 hId))
      _ = 5 * c_τ * B := by change (c_τ * T * p ^ 2) * (5 * (N * nz ^ 2)) = _; ring
  have hEmp : alsEmpAutocovOps nz τ N ≤ 2 * c_τ * B := by
    rw [alsEmpAutocovOps_def]
    calc 2 * N * τ * nz ^ 2 = (2 * m) * τ := by change _ = (2 * (N * nz ^ 2)) * τ; ring
      _ ≤ (2 * m) * (c_τ * T * p ^ 2) := Nat.mul_le_mul_left (2 * m) hτ
      _ = 2 * c_τ * B := by change (2 * (N * nz ^ 2)) * (c_τ * T * p ^ 2) = _; ring
  rw [alsIrlsFullOuterIterOps_def, alsIrlsOuterIterComplexityBound_def]
  calc alsIrlsRegressionOuterOps nx nz N T + alsWindowFilterOps nx nz τ + alsEmpAutocovOps nz τ N
      ≤ 58 * B + 5 * c_τ * B + 2 * c_τ * B := Nat.add_le_add (Nat.add_le_add hReg hFilt) hEmp
    _ = (58 + 7 * c_τ) * B := by ring

/-- Asymptotic `IsBigO` formulation of the per-outer-iteration solver complexity bound on the valid
ALS identifiability domain `{(nx, nz, N, T) | 1 ≤ nz ∧ 1 ≤ T ∧ nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2}`. -/
theorem alsIrlsRegressionOuterOps_isBigO :
    let Dom := {q : ℕ × ℕ × ℕ × ℕ | 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.2 ∧
      q.1 ^ 2 + q.2.1 ^ 2 ≤ q.2.2.1 * q.2.1 ^ 2}
    (fun q : Dom ↦ (alsIrlsRegressionOuterOps q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 : ℝ)) =O[⊤]
      (fun q : Dom ↦
        (alsIrlsOuterIterComplexityBound q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 : ℝ)) := by
  intro Dom; refine Asymptotics.IsBigOWith.isBigO (c := 58) ?_
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_top]
  intro ⟨⟨nx, nz, N, T⟩, hnz, hT, hId⟩
  have hcast : (alsIrlsRegressionOuterOps nx nz N T : ℝ) ≤
      58 * (alsIrlsOuterIterComplexityBound nx nz N T : ℝ) := by
    exact_mod_cast (alsIrlsRegressionOuterOps_le_complexityBound hnz hT hId).2
  simpa only [Real.norm_natCast] using hcast

/-- Balanced-dimension corollary: when `nx ≤ nz`, `1 ≤ nz`, `2 ≤ N`, and `1 ≤ T ≤ 30`,
`alsIrlsRegressionOuterOps nx nz N T ≤ 6960 * (N * nz ^ 6)` ($\mathcal{O}(30 \, N n_z^6)$). -/
theorem alsIrlsRegressionOuterOps_balanced_bound {nx nz N T : ℕ} (hnz : 1 ≤ nz) (hbal : nx ≤ nz)
    (hN : 2 ≤ N) (hT1 : 1 ≤ T) (hT30 : T ≤ 30) :
    alsIrlsRegressionOuterOps nx nz N T ≤ 6960 * (N * nz ^ 6) := by
  have hnx2 : nx ^ 2 ≤ nz ^ 2 := Nat.pow_le_pow_left hbal 2
  have hId : nx ^ 2 + nz ^ 2 ≤ N * nz ^ 2 := by nlinarith
  have hmain := (alsIrlsRegressionOuterOps_le_complexityBound hnz hT1 hId).2
  have hp2 : (nx ^ 2 + nz ^ 2) ^ 2 ≤ 4 * nz ^ 4 := by nlinarith
  have hB : alsIrlsOuterIterComplexityBound nx nz N T ≤ 120 * (N * nz ^ 6) := by
    rw [alsIrlsOuterIterComplexityBound_def]
    calc T * N * nz ^ 2 * (nx ^ 2 + nz ^ 2) ^ 2
        ≤ 30 * N * nz ^ 2 * (4 * nz ^ 4) :=
          Nat.mul_le_mul (by nlinarith : T * N * nz ^ 2 ≤ 30 * N * nz ^ 2) hp2
      _ = 120 * (N * nz ^ 6) := by ring
  linarith

/-- Sharpness counterexample 1 (unidentifiable regime $p \gg m$): without
$n_x^2 + n_z^2 \le N n_z^2$, fixing $N = 1, n_z = 1, T = 1$ and letting $n_x \to \infty$ makes
`irlsSingleStepOps nx 1 1` exceed any multiple `C` of `alsIrlsOuterIterComplexityBound nx 1 1 1`. -/
theorem exists_unbounded_normalEq_ratio_without_identifiability (C : ℕ) :
    ∃ nx : ℕ, 1 ≤ nx ∧ C * alsIrlsOuterIterComplexityBound nx 1 1 1 < irlsSingleStepOps nx 1 1 := by
  refine ⟨C + 1, by omega, ?_⟩
  rw [alsIrlsOuterIterComplexityBound_def, irlsSingleStepOps_def, irlsNormalEqSolveOps_def]
  let p := (C + 1) ^ 2 + 1 ^ 2
  have hp_gt : C < p := by change C < (C + 1) ^ 2 + 1 ^ 2; nlinarith
  have h2 : C * p ^ 2 < p ^ 3 := by
    calc C * p ^ 2 < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right hp_gt (by positivity)
      _ = p ^ 3 := by ring
  rw [show C * (1 * 1 * 1 ^ 2 * ((C + 1) ^ 2 + 1 ^ 2) ^ 2) = C * p ^ 2 by ring]
  change C * p ^ 2 < irlsResidualWeightOps (C + 1) 1 1 + irlsWeightedGramOps (C + 1) 1 1 +
    (p ^ 3 + 2 * p ^ 2); omega

/-- Sharpness counterexample 2 (degenerate $T = 0$ or $n_z = 0$): when $T = 0$ (with
$n_x = n_z = N = 1$), `alsIrlsOuterIterComplexityBound = 0` while
`alsIrlsRegressionOuterOps > 0`. -/
theorem exists_unbounded_lyapunov_ratio_when_T_or_nz_zero :
    alsIrlsOuterIterComplexityBound 1 1 1 0 = 0 ∧ 0 < alsIrlsRegressionOuterOps 1 1 1 0 := by
  rw [alsIrlsOuterIterComplexityBound_def, alsIrlsRegressionOuterOps_def, lyapunovSolveOps_def]
  omega

/-- Sharpness counterexample 3 (unbounded batch size $\tau \gg T(n_x^2 + n_z^2)^2$): even when
identifiability holds ($n_x = 1, n_z = 1, N = 2, T = 1$), choosing $\tau$ arbitrarily large makes
`alsIrlsFullOuterIterOps 1 1 τ 2 1` exceed `C * alsIrlsOuterIterComplexityBound 1 1 2 1`. -/
theorem exists_unbounded_empAutocov_ratio_when_batch_unbounded (C : ℕ) :
    1 ^ 2 + 1 ^ 2 ≤ 2 * 1 ^ 2 ∧
      ∃ τ : ℕ, C * alsIrlsOuterIterComplexityBound 1 1 2 1 < alsIrlsFullOuterIterOps 1 1 τ 2 1 := by
  refine ⟨by norm_num, 8 * C + 1, ?_⟩
  rw [alsIrlsOuterIterComplexityBound_def, alsIrlsFullOuterIterOps_def, alsEmpAutocovOps_def]; omega

end ComputationalComplexity

end Papers.arxiv_2603_08158
