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

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LTI Innovation Autocovariance Structure and Kronecker ALS Linear Regression Model

Formalization under standard Lean axioms of Section II (`\label{sec:problem}`) of
`arXiv:2603.08158`: the linear time-invariant (LTI) state-space model and Kalman filter error
dynamics, the discrete-time Lyapunov / algebraic Riccati steady-state residual covariance equation,
the analytical innovation autocovariance sequence under second-order stationarity, the
Kronecker-product reformulation as a linear regression problem, unbiasedness of empirical sample
autocovariances, and the standard Autocovariance Least Squares (ALS) ordinary least squares
estimator.

## Main declarations

- LTI predictor error dynamics and Kalman filter bridge: `closedLoopMat`, `augNoiseMat`,
  `augNoiseCov`, `closedLoopMat_eq_mul_one_sub`, `augNoiseMat_mulVec_elim`,
  `predictor_innovation_and_error_step`, `kalman_predictor_error_bridge`.
- Steady-state residual covariance Lyapunov / DARE equation:
  `augNoiseMat_mul_augNoiseCov_mul_transpose`, `IsSteadyStateResidualCov`,
  `isSteadyStateResidualCov_iff_steinLinearMap`,
  `isSteadyStateResidualCov_iff_eq_kalmanCovarianceStep`,
  `existsUnique_isSteadyStateResidualCov`, `isSymm_of_isSteadyStateResidualCov`,
  `posSemidef_of_isSteadyStateResidualCov`.
- Analytical innovation autocovariances under second-order stationarity: `innovAutocovZero`,
  `innovAutocovLag`, `innovAutocovAt`, `integral_innovation_mul_zero`,
  `integral_innovation_mul_lag`.
- Column-wise vectorization and Kronecker ALS linear regression identity: `vecStack`, `vecUnstack`,
  `vecStack_mul_mul_transpose`, `vecStack_mul_left`, `alsObservabilityMat`, `alsGammaMat`,
  `alsDMat`, `alsDesignMatrix`, `alsParamVec`, `alsAutocovBlock`, `alsTargetVec`,
  `alsDesignMatrix_mulVec_alsParamVec`.
- Empirical autocovariance unbiasedness and standard ALS/OLS estimation: `empInnovAutocov`,
  `empAlsAutocovBlock`, `empAlsTargetVec`, `integral_empInnovAutocov`,
  `integral_empInnovAutocov_zero`, `integral_empInnovAutocov_succ`, `integral_empAlsTargetVec`,
  `standardAlsEstimate`, `standardAlsEstimateQ`, `standardAlsEstimateR`,
  `gramMatrix_mulVec_standardAlsEstimate`, `isMinOn_olsObjective_standardAlsEstimate`,
  `isMinOn_olsObjective_iff_eq_standardAlsEstimate`, `standardAlsEstimate_alsTargetVec`.

## Source correspondence

- `\label{sec:problem}`: module overview.
- `\label{LTI}` (Eq. 1) & `\label{KF}` (Eq. 2): `closedLoopMat`, `augNoiseMat`, `augNoiseCov`,
  `kalman_predictor_error_bridge`, `isSteadyStateResidualCov_iff_eq_kalmanCovarianceStep`.
- `\label{varepsilon}` (Eq. 3–4): `predictor_innovation_and_error_step`,
  `kalman_predictor_error_bridge`.
- `\label{Pest}` (Eq. 5): `augNoiseMat_mul_augNoiseCov_mul_transpose`, `IsSteadyStateResidualCov`,
  `isSteadyStateResidualCov_iff_steinLinearMap`, `existsUnique_isSteadyStateResidualCov`,
  `isSymm_of_isSteadyStateResidualCov`, `posSemidef_of_isSteadyStateResidualCov`.
- `\label{AC_innovations}` (Eq. 6): `innovAutocovZero`, `innovAutocovLag`, `innovAutocovAt`,
  `integral_innovation_mul_zero`, `integral_innovation_mul_lag`.
- `\label{Ab}` (Eq. 7) & `\label{A_LS}` (Eq. 8): `vecStack`, `vecUnstack`,
  `vecStack_mul_mul_transpose`, `alsObservabilityMat`, `alsGammaMat`, `alsDMat`,
  `alsDesignMatrix`, `alsParamVec`, `alsAutocovBlock`, `alsTargetVec`,
  `alsDesignMatrix_mulVec_alsParamVec`.
- `\label{ALS}` (Eq. 9) & `\label{ALS_estimate}` (Eq. 10): `standardAlsEstimate`,
  `standardAlsEstimateQ`, `standardAlsEstimateR`, `gramMatrix_mulVec_standardAlsEstimate`,
  `isMinOn_olsObjective_standardAlsEstimate`, `isMinOn_olsObjective_iff_eq_standardAlsEstimate`.
- `\label{bhat}` (Eq. 11): `empInnovAutocov`, `empAlsAutocovBlock`, `empAlsTargetVec`,
  `integral_empInnovAutocov`, `integral_empInnovAutocov_zero`, `integral_empInnovAutocov_succ`,
  `integral_empAlsTargetVec`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

namespace Papers.arxiv_2603_08158

/-! ### 1. LTI State-Space Model and Predictor Error Dynamics -/

section LtiStateSpace

variable {nx nz : Type*}

/-- Closed-loop state-predictor transition matrix $\bar{F} = F - F K H$. -/
@[expose] def closedLoopMat [Fintype nx] [Fintype nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) : Matrix nx nx ℝ :=
  F - F * K * H

/-- Definitional unfolding of `closedLoopMat`. -/
lemma closedLoopMat_def [Fintype nx] [Fintype nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) :
    closedLoopMat F H K = F - F * K * H := rfl

/-- Entry `(i, j)` of `closedLoopMat F H K`. -/
@[simp, grind =] lemma closedLoopMat_apply [Fintype nx] [Fintype nz] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (i j : nx) :
    closedLoopMat F H K i j = (F - F * K * H) i j := rfl

/-- Factorization $\bar{F} = F (I - K H)$ linking `closedLoopMat` to `kalmanMeasUpdateCov`. -/
lemma closedLoopMat_eq_mul_one_sub [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) :
    closedLoopMat F H K = F * (1 - K * H) := by
  rw [closedLoopMat_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-- Augmented error-noise input matrix $G_{\mathrm{err}} = [I_{n_x}, -F K]$. -/
@[expose] def augNoiseMat [Fintype nx] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (K : Matrix nx nz ℝ) : Matrix nx (nx ⊕ nz) ℝ :=
  Matrix.fromCols 1 (-(F * K))

/-- Definitional unfolding of `augNoiseMat`. -/
lemma augNoiseMat_def [Fintype nx] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (K : Matrix nx nz ℝ) :
    augNoiseMat F K = Matrix.fromCols 1 (-(F * K)) := rfl

/-- Left block `(i, Sum.inl j)` of `augNoiseMat F K`. -/
@[simp] lemma augNoiseMat_apply_inl [Fintype nx] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) (i j : nx) :
    augNoiseMat F K i (Sum.inl j) = (1 : Matrix nx nx ℝ) i j := rfl

/-- Right block `(i, Sum.inr j)` of `augNoiseMat F K`. -/
@[simp, grind =] lemma augNoiseMat_apply_inr [Fintype nx] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) (i : nx) (j : nz) :
    augNoiseMat F K i (Sum.inr j) = (-(F * K)) i j := rfl

/-- Action of `augNoiseMat F K` on stacked noise `[wᵀ, vᵀ]ᵀ` equals `w - (F * K) *ᵥ v`. -/
lemma augNoiseMat_mulVec_elim [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) (w : nx → ℝ) (v : nz → ℝ) :
    augNoiseMat F K *ᵥ Sum.elim w v = w - (F * K) *ᵥ v := by
  rw [augNoiseMat_def, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.neg_mulVec,
    sub_eq_add_neg]

/-- Joint covariance matrix $\Sigma = \mathrm{diag}(Q, R)$ of stacked process and measurement
noise. -/
@[expose] def augNoiseCov (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    Matrix (nx ⊕ nz) (nx ⊕ nz) ℝ :=
  Matrix.fromBlocks Q 0 0 R

/-- Definitional unfolding of `augNoiseCov`. -/
lemma augNoiseCov_def (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    augNoiseCov Q R = Matrix.fromBlocks Q 0 0 R := rfl

/-- Entry `(p, q)` of `augNoiseCov Q R`. -/
@[simp, grind =] lemma augNoiseCov_apply (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (p q : nx ⊕ nz) :
    augNoiseCov Q R p q = Matrix.fromBlocks Q 0 0 R p q := rfl

/-- Symmetry of `augNoiseCov Q R` when `Q` and `R` are symmetric. -/
lemma isSymm_augNoiseCov {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) : (augNoiseCov Q R).IsSymm :=
  hQ.fromBlocks (by simp) hR

/-- Positive semidefiniteness of `augNoiseCov Q R` when `Q` and `R` are positive semidefinite. -/
theorem posSemidef_augNoiseCov [Finite nx] [Finite nz] {Q : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (augNoiseCov Q R).PosSemidef := by
  cases nonempty_fintype nx
  cases nonempty_fintype nz
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_augNoiseCov hQ.isHermitian.isSymm hR.isHermitian.isSymm)) fun u ↦ ?_
  have h1 : 0 ≤ (u ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (u ∘ Sum.inl)) := by
    simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (u ∘ Sum.inl)
  have h2 : 0 ≤ (u ∘ Sum.inr) ⬝ᵥ (R *ᵥ (u ∘ Sum.inr)) := by
    simpa [star_trivial] using hR.dotProduct_mulVec_nonneg (u ∘ Sum.inr)
  have hquad : star u ⬝ᵥ (augNoiseCov Q R *ᵥ u) =
      (u ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (u ∘ Sum.inl)) + (u ∘ Sum.inr) ⬝ᵥ (R *ᵥ (u ∘ Sum.inr)) := by
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, augNoiseCov_apply,
      Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]
  rw [hquad]; exact add_nonneg h1 h2

/-- Sample-path innovation and state-prediction error recursion (`\label{varepsilon}`, Eq. 3–4):
for $x_{k+1} = F x_k + w_k$, $z_k = H x_k + v_k$, and $\hat{x}_{k+1|k} = F(\hat{x}_{k|k-1} +
K(z_k - H \hat{x}_{k|k-1}))$, the innovation $e_k = z_k - H \hat{x}_{k|k-1}$ and prediction error
$\varepsilon_k = x_k - \hat{x}_{k|k-1}$ satisfy $e_k = H \varepsilon_k + v_k$ and
$\varepsilon_{k+1} = \bar{F}\varepsilon_k + w_k - F K v_k = \bar{F}\varepsilon_k +
G_{\mathrm{err}}[w_k^\top, v_k^\top]^\top$. -/
theorem predictor_innovation_and_error_step [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (x xPred w : ℕ → nx → ℝ) (z v : ℕ → nz → ℝ)
    (hx : ∀ k, x (k + 1) = F *ᵥ x k + w k)
    (hz : ∀ k, z k = H *ᵥ x k + v k)
    (hxPred : ∀ k, xPred (k + 1) = F *ᵥ (xPred k + K *ᵥ (z k - H *ᵥ xPred k)))
    (k : ℕ) :
    let ε := fun m ↦ x m - xPred m
    let e := fun m ↦ z m - H *ᵥ xPred m
    e k = H *ᵥ ε k + v k ∧
      ε (k + 1) = closedLoopMat F H K *ᵥ ε k + w k - (F * K) *ᵥ v k ∧
      ε (k + 1) = closedLoopMat F H K *ᵥ ε k + augNoiseMat F K *ᵥ Sum.elim (w k) (v k) := by
  dsimp only
  have he : z k - H *ᵥ xPred k = H *ᵥ (x k - xPred k) + v k := by
    rw [hz k, Matrix.mulVec_sub]; abel
  have hε : x (k + 1) - xPred (k + 1) =
      closedLoopMat F H K *ᵥ (x k - xPred k) + w k - (F * K) *ᵥ v k := by
    rw [hx k, hxPred k, he, closedLoopMat_def]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    abel
  refine ⟨he, hε, ?_⟩
  rw [hε, augNoiseMat_mulVec_elim]; abel

/-- Bridge connecting `ProbabilityTheory.stateTrajectory`, `measurementSeq`, `predictedState`,
`filteredState`, `seqInnovation`, `seqKalmanGain`, and `kalmanCovarianceStep` for a time-invariant
LTI system `(F, I, H, Q, R)` with zero control input. -/
theorem kalman_predictor_error_bridge [Fintype nx] [Fintype nz] {Ω : Type*} [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ) (ω : Ω) (k : ℕ) :
    let Fseq : ℕ → Matrix nx nx ℝ := fun _ ↦ F
    let Bseq : ℕ → Matrix nx (Fin 0) ℝ := fun _ ↦ 0
    let useq : ℕ → Fin 0 → ℝ := fun _ ↦ 0
    let Gseq : ℕ → Matrix nx nx ℝ := fun _ ↦ 1
    let Qseq : ℕ → Matrix nx nx ℝ := fun _ ↦ Q
    let Hseq : ℕ → Matrix nz nx ℝ := fun _ ↦ H
    let Rseq : ℕ → Matrix nz nz ℝ := fun _ ↦ R
    let x := stateTrajectory Fseq Bseq useq Gseq x₀ w
    let z := measurementSeq Fseq Bseq useq Gseq Hseq x₀ w v
    let xPred := predictedState m₀ P₀ Fseq Bseq useq Gseq Qseq Hseq Rseq (fun m ↦ z m ω)
    let e := seqInnovation m₀ P₀ Fseq Bseq useq Gseq Qseq Hseq Rseq (fun m ↦ z m ω)
    let K := seqKalmanGain P₀ Fseq Gseq Qseq Hseq Rseq
    let ε := fun m ↦ x (m + 1) ω - xPred m
    e k = H *ᵥ ε k + v k ω ∧
      ε (k + 1) = closedLoopMat F H (K k) *ᵥ ε k + w (k + 1) ω - (F * K k) *ᵥ v k ω ∧
      predictedCov P₀ Fseq Gseq Qseq Hseq Rseq (k + 1) =
        kalmanCovarianceStep F H Q R (predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k) := by
  dsimp only
  set x := stateTrajectory (fun _ ↦ F) (fun _ ↦ (0 : Matrix nx (Fin 0) ℝ))
    (fun _ ↦ 0) (fun _ ↦ 1) x₀ w
  set z := measurementSeq (fun _ ↦ F) (fun _ ↦ (0 : Matrix nx (Fin 0) ℝ))
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ H) x₀ w v
  set xPred := predictedState m₀ P₀ (fun _ ↦ F) (fun _ ↦ (0 : Matrix nx (Fin 0) ℝ))
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ R) (fun m ↦ z m ω)
  set K := seqKalmanGain P₀ (fun _ ↦ F) (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ R)
  have he : seqInnovation m₀ P₀ (fun _ ↦ F) (fun _ ↦ (0 : Matrix nx (Fin 0) ℝ))
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ R)
      (fun m ↦ z m ω) k =
      H *ᵥ (x (k + 1) ω - xPred k) + v k ω := by
    rw [seqInnovation_apply]
    change measurementSeq (fun _ ↦ F) (fun _ ↦ (0 : Matrix nx (Fin 0) ℝ))
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ H) x₀ w v k ω - H *ᵥ xPred k = _
    rw [measurementSeq_apply, Matrix.mulVec_sub]; abel
  refine ⟨he, ?_, ?_⟩
  · have hx : x (k + 2) ω = F *ᵥ x (k + 1) ω + w (k + 1) ω := by
      simp [x, stateTrajectory_succ]
    have hxPred : xPred (k + 1) = F *ᵥ (xPred k + K k *ᵥ (z k ω - H *ᵥ xPred k)) := by
      simp [xPred, K, predictedState_apply, filteredState_succ, seqInnovation_apply]
    have hdiff : z k ω - H *ᵥ xPred k = H *ᵥ (x (k + 1) ω - xPred k) + v k ω := by
      rw [← seqInnovation_apply m₀ P₀ (fun _ ↦ F) (fun _ ↦ (0 : Matrix nx (Fin 0) ℝ))
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ R) (fun m ↦ z m ω) k]
      exact he
    rw [hx, hxPred, hdiff, closedLoopMat_def]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    abel
  · rw [predictedCov_succ_eq_kalmanCovarianceStep]
    simp

end LtiStateSpace

/-! ### 2. Steady-State Residual Covariance Lyapunov / Riccati Equation -/

section SteadyStateCovariance

variable {nx nz : Type*} [Fintype nx] [Fintype nz]

/-- Expansion of the augmented noise covariance term
$G_{\mathrm{err}} \Sigma G_{\mathrm{err}}^\top = Q + F K R K^\top F^\top$. -/
theorem augNoiseMat_mul_augNoiseCov_mul_transpose [DecidableEq nx] (F : Matrix nx nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (K : Matrix nx nz ℝ) :
    augNoiseMat F K * augNoiseCov Q R * (augNoiseMat F K)ᵀ = Q + F * K * R * Kᵀ * Fᵀ := by
  rw [augNoiseMat_def, augNoiseCov_def, Matrix.fromCols_mul_fromBlocks,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  simp [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, neg_neg, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Steady-state residual covariance Lyapunov equation (`\label{Pest}`, Eq. 5):
$P_\varepsilon = \bar{F} P_\varepsilon \bar{F}^\top + G_{\mathrm{err}} \Sigma
G_{\mathrm{err}}^\top$. -/
@[expose] def IsSteadyStateResidualCov [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (K : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) : Prop :=
  P = closedLoopMat F H K * P * (closedLoopMat F H K)ᵀ +
    augNoiseMat F K * augNoiseCov Q R * (augNoiseMat F K)ᵀ

/-- Definitional characterization of `IsSteadyStateResidualCov`. -/
@[simp, grind =] lemma isSteadyStateResidualCov_iff [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (K : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) :
    IsSteadyStateResidualCov F H Q R K P ↔
      P = closedLoopMat F H K * P * (closedLoopMat F H K)ᵀ +
        augNoiseMat F K * augNoiseCov Q R * (augNoiseMat F K)ᵀ :=
  Iff.rfl

/-- Reformulation of `IsSteadyStateResidualCov` in terms of the discrete-time Stein operator
$\mathcal{L}_{\bar{F}^\top}(P) = P - \bar{F} P \bar{F}^\top$. -/
theorem isSteadyStateResidualCov_iff_steinLinearMap [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (K : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) :
    IsSteadyStateResidualCov F H Q R K P ↔
      Matrix.steinLinearMap (closedLoopMat F H K)ᵀ P =
        augNoiseMat F K * augNoiseCov Q R * (augNoiseMat F K)ᵀ := by
  rw [isSteadyStateResidualCov_iff, Matrix.steinLinearMap_apply, Matrix.transpose_transpose,
    sub_eq_iff_eq_add, add_comm]

/-- Under the steady-state Kalman gain $K = P H^\top (H P H^\top + R)^{-1}$ with $P \succeq 0$
and $R \succ 0$, the residual Lyapunov equation (`\label{Pest}`) is equivalent to the stationary
discrete-time algebraic Riccati equation $P = \mathrm{kalmanCovarianceStep}(F, H, Q, R, P)$. -/
theorem isSteadyStateResidualCov_iff_eq_kalmanCovarianceStep [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    IsSteadyStateResidualCov F H Q R (kalmanFilterGain H R P) P ↔
      P = kalmanCovarianceStep F H Q R P := by
  set K := kalmanFilterGain H R P
  have hJ : (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ = kalmanMeasUpdateCov H R P := by
    rw [joseph_completion_of_squares H hP hR K, sub_self, Matrix.zero_mul, Matrix.zero_mul,
      add_zero]
  have hrhs : closedLoopMat F H K * P * (closedLoopMat F H K)ᵀ +
      augNoiseMat F K * augNoiseCov Q R * (augNoiseMat F K)ᵀ =
      kalmanCovarianceStep F H Q R P := by
    rw [closedLoopMat_eq_mul_one_sub, augNoiseMat_mul_augNoiseCov_mul_transpose,
      kalmanCovarianceStep_eq_mul_measUpdateCov, ← hJ, Matrix.transpose_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [isSteadyStateResidualCov_iff, hrhs]

/-- When $\bar{F}^\top$ is Schur stable, the steady-state residual covariance Lyapunov equation
admits a unique solution given by `Matrix.steinSeries`. -/
theorem existsUnique_isSteadyStateResidualCov [DecidableEq nx] {F : Matrix nx nx ℝ}
    (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) {K : Matrix nx nz ℝ}
    (hF : (closedLoopMat F H K)ᵀ.IsSchurStable) :
    ∃! P : Matrix nx nx ℝ, IsSteadyStateResidualCov F H Q R K P := by
  set noiseTerm := augNoiseMat F K * augNoiseCov Q R * (augNoiseMat F K)ᵀ
  refine ⟨Matrix.steinSeries (closedLoopMat F H K)ᵀ noiseTerm, ?_, ?_⟩
  · dsimp only
    rw [isSteadyStateResidualCov_iff_steinLinearMap]
    exact hF.steinLinearMap_steinSeries noiseTerm
  · intro P hP
    rw [isSteadyStateResidualCov_iff_steinLinearMap] at hP
    exact hF.eq_steinSeries_of_steinLinearMap_eq hP

/-- Symmetry of the unique steady-state residual covariance when $Q$ and $R$ are symmetric. -/
theorem isSymm_of_isSteadyStateResidualCov [DecidableEq nx] {F : Matrix nx nx ℝ}
    {H : Matrix nz nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} {K : Matrix nx nz ℝ}
    {P : Matrix nx nx ℝ} (hF : (closedLoopMat F H K)ᵀ.IsSchurStable)
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : IsSteadyStateResidualCov F H Q R K P) :
    P.IsSymm := by
  rw [isSteadyStateResidualCov_iff_steinLinearMap] at hP
  rw [hF.eq_steinSeries_of_steinLinearMap_eq hP]
  refine hF.isSymm_steinSeries ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_augNoiseCov hQ hR).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of the steady-state residual covariance when $Q, R \succeq 0$ and
$\bar{F}^\top$ is Schur stable. -/
theorem posSemidef_of_isSteadyStateResidualCov [DecidableEq nx] {F : Matrix nx nx ℝ}
    {H : Matrix nz nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} {K : Matrix nx nz ℝ}
    {P : Matrix nx nx ℝ} (hF : (closedLoopMat F H K)ᵀ.IsSchurStable)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : IsSteadyStateResidualCov F H Q R K P) :
    P.PosSemidef := by
  rw [isSteadyStateResidualCov_iff_steinLinearMap] at hP
  rw [hF.eq_steinSeries_of_steinLinearMap_eq hP]
  exact hF.posSemidef_steinSeries
    ((posSemidef_augNoiseCov hQ hR).mul_mul_conjTranspose_same (augNoiseMat F K))

end SteadyStateCovariance

/-! ### 3. Analytical Innovation Autocovariances under Second-Order Stationarity -/

section InnovationAutocovariance

variable {nx nz : Type*}

/-- Zero-lag innovation autocovariance $C_{e,0} = H P_\varepsilon H^\top + R$
(`\label{AC_innovations}`, Eq. 6a). -/
@[expose] def innovAutocovZero [Fintype nx] (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) : Matrix nz nz ℝ :=
  H * P * Hᵀ + R

/-- Definitional unfolding of `innovAutocovZero`. -/
lemma innovAutocovZero_def [Fintype nx] (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) :
    innovAutocovZero H R P = H * P * Hᵀ + R := rfl

/-- Entry `(r, c)` of `innovAutocovZero H R P`. -/
@[simp, grind =] lemma innovAutocovZero_apply [Fintype nx] (H : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) (r c : nz) :
    innovAutocovZero H R P r c = (H * P * Hᵀ + R) r c := rfl

/-- Lag-$(j+1)$ innovation autocovariance
$C_{e,j+1} = H \bar{F}^{j+1} P_\varepsilon H^\top - H \bar{F}^j F K R$
(`\label{AC_innovations}`, Eq. 6b). -/
@[expose] def innovAutocovLag [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (j : ℕ) : Matrix nz nz ℝ :=
  H * (closedLoopMat F H K) ^ (j + 1) * P * Hᵀ - H * (closedLoopMat F H K) ^ j * F * K * R

/-- Definitional unfolding of `innovAutocovLag`. -/
lemma innovAutocovLag_def [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (j : ℕ) :
    innovAutocovLag F H K P R j =
      H * (closedLoopMat F H K) ^ (j + 1) * P * Hᵀ -
        H * (closedLoopMat F H K) ^ j * F * K * R := rfl

/-- Entry `(r, c)` of `innovAutocovLag F H K P R j`. -/
@[simp, grind =] lemma innovAutocovLag_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (j : ℕ) (r c : nz) :
    innovAutocovLag F H K P R j r c =
      (H * (closedLoopMat F H K) ^ (j + 1) * P * Hᵀ -
        H * (closedLoopMat F H K) ^ j * F * K * R) r c := rfl

/-- Unified lag-$m$ innovation autocovariance $C_{e,m}$ for $m \in \mathbb{N}$. -/
@[expose] def innovAutocovAt [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    ℕ → Matrix nz nz ℝ
  | 0 => innovAutocovZero H R P
  | j + 1 => innovAutocovLag F H K P R j

/-- Zero-lag specialization of `innovAutocovAt`. -/
@[simp, grind =] lemma innovAutocovAt_zero [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) :
    innovAutocovAt F H K P R 0 = innovAutocovZero H R P := rfl

/-- Positive-lag specialization of `innovAutocovAt`. -/
@[simp, grind =] lemma innovAutocovAt_succ [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (j : ℕ) :
    innovAutocovAt F H K P R (j + 1) = innovAutocovLag F H K P R j := rfl

section StochasticStationarity

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def crossCov {ι κ : Type*} (μ : Measure Ω)
    (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; μ]

private lemma crossCov_self {ι : Type*} (μ : Measure Ω) (X : Ω → ι → ℝ) :
    crossCov μ X X = vecCov μ X := rfl

private lemma crossCov_eq_zero_of_isVecUncorrelated {ι κ : Type*} {μ : Measure Ω}
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (h : IsVecUncorrelated μ X Y) :
    crossCov μ X Y = 0 := by
  ext i j; exact h i j

private lemma crossCov_add_left {ι κ : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X₁ X₂ : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 μ) (hX₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    crossCov μ (fun ω ↦ X₁ ω + X₂ ω) Y = crossCov μ X₁ Y + crossCov μ X₂ Y := by
  ext i j; exact covariance_add_left (hX₁ i) (hX₂ i) (hY j)

private lemma crossCov_sub_left {ι κ : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X₁ X₂ : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 μ) (hX₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    crossCov μ (fun ω ↦ X₁ ω - X₂ ω) Y = crossCov μ X₁ Y - crossCov μ X₂ Y := by
  ext i j; exact covariance_fun_sub_left (hX₁ i) (hX₂ i) (hY j)

private lemma crossCov_add_right {ι κ : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℝ} {Y₁ Y₂ : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 μ) (hY₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 μ) :
    crossCov μ X (fun ω ↦ Y₁ ω + Y₂ ω) = crossCov μ X Y₁ + crossCov μ X Y₂ := by
  ext i j; exact covariance_add_right (hX i) (hY₁ j) (hY₂ j)

private lemma crossCov_mulVec_left {ι ι' κ : Type*} [Fintype ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix ι' ι ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    crossCov μ (fun ω ↦ A *ᵥ X ω) Y = A * crossCov μ X Y := by
  ext i' j
  simp only [crossCov, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [covariance_fun_sum_left (fun i ↦ (hX i).const_mul (A i' i)) (hY j)]
  exact Finset.sum_congr rfl fun i _ ↦ covariance_const_mul_left (A i' i)

private lemma crossCov_mulVec_right {ι κ κ' : Type*} [Fintype κ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ι → ℝ} (B : Matrix κ' κ ℝ) {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    crossCov μ X (fun ω ↦ B *ᵥ Y ω) = crossCov μ X Y * Bᵀ := by
  ext i j'
  simp only [crossCov, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  rw [covariance_fun_sum_right (ι := κ) (fun j ↦ (hY j).const_mul (B j' j)) (hX i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_right, mul_comm]

private lemma integral_mul_eq_crossCov {ι κ : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX_lp : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY_lp : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hX_mean : vecMean μ X = 0) (i : ι) (j : κ) :
    ∫ ω, X ω i * Y ω j ∂μ = crossCov μ X Y i j := by
  have hcov := covariance_eq_sub (hX_lp i) (hY_lp j)
  have hXi : ∫ ω, X ω i ∂μ = 0 := congr_fun hX_mean i
  simp only [Pi.mul_apply, hXi, zero_mul, sub_zero] at hcov
  exact hcov.symm

private lemma crossCov_eps_innov [Fintype nx] [Fintype nz] [DecidableEq nx] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (Pε : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (ε w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ)
    (hε_step : ∀ k ω, ε (k + 1) ω =
      closedLoopMat F H K *ᵥ ε k ω + w k ω - (F * K) *ᵥ v k ω)
    (hε_lp : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ)
    (hw_lp : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv_lp : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (hε_cov : ∀ k, vecCov μ (ε k) = Pε)
    (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hεw : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (w m))
    (hεv : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (v m))
    (hwv : ∀ j m, IsVecUncorrelated μ (w j) (v m))
    (hvv : ∀ j m, j ≠ m → IsVecUncorrelated μ (v j) (v m))
    (j k : ℕ) :
    crossCov μ (ε (k + (j + 1))) (fun ω ↦ H *ᵥ ε k ω + v k ω) =
      (closedLoopMat F H K) ^ (j + 1) * Pε * Hᵀ - (closedLoopMat F H K) ^ j * F * K * R := by
  set Fbar := closedLoopMat F H K
  set e := fun m ω ↦ H *ᵥ ε m ω + v m ω
  have he_lp : ∀ m c, MemLp (fun ω ↦ e m ω c) 2 μ := fun m c ↦
    (memLp_mulVec H (hε_lp m) c).add (hv_lp m c)
  have hw_e : ∀ m, k ≤ m → crossCov μ (w m) (e k) = 0 := by
    intro m hkm
    rw [crossCov_add_right (hw_lp m) (fun c ↦ memLp_mulVec H (hε_lp k) c) (hv_lp k),
      crossCov_mulVec_right H (hw_lp m) (hε_lp k),
      crossCov_eq_zero_of_isVecUncorrelated (hεw k m hkm).symm,
      crossCov_eq_zero_of_isVecUncorrelated (hwv m k), Matrix.zero_mul, add_zero]
  induction j with
  | zero =>
    have hstep : ε (k + 1) = fun ω ↦ Fbar *ᵥ ε k ω + w k ω - (F * K) *ᵥ v k ω :=
      funext (hε_step k)
    rw [Nat.zero_add, hstep,
      crossCov_sub_left (X₁ := fun ω ↦ Fbar *ᵥ ε k ω + w k ω)
        (X₂ := fun ω ↦ (F * K) *ᵥ v k ω)
        (fun i ↦ (memLp_mulVec Fbar (hε_lp k) i).add (hw_lp k i))
        (fun i ↦ memLp_mulVec (F * K) (hv_lp k) i) (he_lp k),
      crossCov_add_left (fun i ↦ memLp_mulVec Fbar (hε_lp k) i) (hw_lp k) (he_lp k),
      hw_e k le_rfl, add_zero,
      crossCov_mulVec_left Fbar (hε_lp k) (he_lp k),
      crossCov_mulVec_left (F * K) (hv_lp k) (he_lp k),
      crossCov_add_right (hε_lp k) (fun c ↦ memLp_mulVec H (hε_lp k) c) (hv_lp k),
      crossCov_mulVec_right H (hε_lp k) (hε_lp k),
      crossCov_self, hε_cov k,
      crossCov_eq_zero_of_isVecUncorrelated (hεv k k le_rfl), add_zero,
      crossCov_add_right (hv_lp k) (fun c ↦ memLp_mulVec H (hε_lp k) c) (hv_lp k),
      crossCov_mulVec_right H (hv_lp k) (hε_lp k),
      crossCov_eq_zero_of_isVecUncorrelated (hεv k k le_rfl).symm,
      Matrix.zero_mul, zero_add, crossCov_self, hv_cov k]
    simp [pow_one, pow_zero, Matrix.mul_assoc]
  | succ j ih =>
    have hidx : k + (j + 1 + 1) = (k + (j + 1)) + 1 := by omega
    have hstep : ε ((k + (j + 1)) + 1) = fun ω ↦
        Fbar *ᵥ ε (k + (j + 1)) ω + w (k + (j + 1)) ω - (F * K) *ᵥ v (k + (j + 1)) ω :=
      funext (hε_step (k + (j + 1)))
    have hv_e : crossCov μ (v (k + (j + 1))) (e k) = 0 := by
      rw [crossCov_add_right (hv_lp (k + (j + 1)))
          (fun c ↦ memLp_mulVec H (hε_lp k) c) (hv_lp k),
        crossCov_mulVec_right H (hv_lp (k + (j + 1))) (hε_lp k),
        crossCov_eq_zero_of_isVecUncorrelated
          (hεv k (k + (j + 1)) (Nat.le_add_right k (j + 1))).symm,
        crossCov_eq_zero_of_isVecUncorrelated (hvv (k + (j + 1)) k (by omega)),
        Matrix.zero_mul, add_zero]
    rw [hidx, hstep,
      crossCov_sub_left (X₁ := fun ω ↦ Fbar *ᵥ ε (k + (j + 1)) ω + w (k + (j + 1)) ω)
        (X₂ := fun ω ↦ (F * K) *ᵥ v (k + (j + 1)) ω)
        (fun i ↦ (memLp_mulVec Fbar (hε_lp (k + (j + 1))) i).add (hw_lp (k + (j + 1)) i))
        (fun i ↦ memLp_mulVec (F * K) (hv_lp (k + (j + 1))) i) (he_lp k),
      crossCov_add_left (fun i ↦ memLp_mulVec Fbar (hε_lp (k + (j + 1))) i)
        (hw_lp (k + (j + 1))) (he_lp k),
      hw_e (k + (j + 1)) (Nat.le_add_right k (j + 1)), add_zero,
      crossCov_mulVec_left Fbar (hε_lp (k + (j + 1))) (he_lp k),
      crossCov_mulVec_left (F * K) (hv_lp (k + (j + 1))) (he_lp k),
      hv_e, Matrix.mul_zero, sub_zero, ih]
    simp only [pow_succ', Matrix.mul_sub, Matrix.mul_assoc]

/-- Zero-lag innovation second-moment identity (`\label{AC_innovations}`, Eq. 6a):
under second-order stationarity of the prediction error and zero-mean white-noise shocks,
$\mathbb{E}[e_{k,r} e_{k,c}] = (H P_\varepsilon H^\top + R)_{r,c}$. -/
theorem integral_innovation_mul_zero [Fintype nx] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : Matrix nz nx ℝ) (Pε : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (ε : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ)
    (hε_lp : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ)
    (hv_lp : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (hε_mean : ∀ k, vecMean μ (ε k) = 0)
    (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hε_cov : ∀ k, vecCov μ (ε k) = Pε)
    (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hεv : ∀ k, IsVecUncorrelated μ (ε k) (v k))
    (k : ℕ) (r c : nz) :
    let e := fun m ω ↦ H *ᵥ ε m ω + v m ω
    ∫ ω, e k ω r * e k ω c ∂μ = innovAutocovZero H R Pε r c := by
  dsimp only
  set e := fun m ω ↦ H *ᵥ ε m ω + v m ω
  have he_lp : ∀ m i, MemLp (fun ω ↦ e m ω i) 2 μ := fun m i ↦
    (memLp_mulVec H (hε_lp m) i).add (hv_lp m i)
  have he_mean : vecMean μ (e k) = 0 := by
    rw [vecMean_add (fun i ↦ (memLp_mulVec H (hε_lp k) i).integrable one_le_two)
        (fun i ↦ (hv_lp k i).integrable one_le_two),
      vecMean_mulVec H (fun i ↦ (hε_lp k i).integrable one_le_two), hε_mean k, hv_mean k,
      Matrix.mulVec_zero, zero_add]
  rw [integral_mul_eq_crossCov (he_lp k) (he_lp k) he_mean r c]
  have hcov : crossCov μ (e k) (e k) = innovAutocovZero H R Pε := by
    rw [crossCov_add_left (fun i ↦ memLp_mulVec H (hε_lp k) i) (hv_lp k) (he_lp k),
      crossCov_add_right (fun i ↦ memLp_mulVec H (hε_lp k) i)
        (fun j ↦ memLp_mulVec H (hε_lp k) j) (hv_lp k),
      crossCov_add_right (hv_lp k) (fun j ↦ memLp_mulVec H (hε_lp k) j) (hv_lp k),
      crossCov_mulVec_left H (hε_lp k) (fun j ↦ memLp_mulVec H (hε_lp k) j),
      crossCov_mulVec_right H (hε_lp k) (hε_lp k),
      crossCov_self, hε_cov k,
      crossCov_mulVec_left H (hε_lp k) (hv_lp k),
      crossCov_eq_zero_of_isVecUncorrelated (hεv k), Matrix.mul_zero, add_zero,
      crossCov_mulVec_right H (hv_lp k) (hε_lp k),
      crossCov_eq_zero_of_isVecUncorrelated (hεv k).symm, Matrix.zero_mul, zero_add,
      crossCov_self, hv_cov k, innovAutocovZero_def]
    rw [Matrix.mul_assoc]
  exact congr_fun (congr_fun hcov r) c

/-- Positive-lag innovation second-moment identity (`\label{AC_innovations}`, Eq. 6b):
under second-order stationarity of the prediction error and zero-mean white-noise shocks,
$\mathbb{E}[e_{k + (j + 1), r} e_{k, c}] =
(H \bar{F}^{j+1} P_\varepsilon H^\top - H \bar{F}^j F K R)_{r,c}$ for every $j \in \mathbb{N}$. -/
theorem integral_innovation_mul_lag [Fintype nx] [Fintype nz] [DecidableEq nx] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (Pε : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (ε w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ)
    (hε_step : ∀ k ω, ε (k + 1) ω =
      closedLoopMat F H K *ᵥ ε k ω + w k ω - (F * K) *ᵥ v k ω)
    (hε_lp : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ)
    (hw_lp : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv_lp : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (hε_mean : ∀ k, vecMean μ (ε k) = 0)
    (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hε_cov : ∀ k, vecCov μ (ε k) = Pε)
    (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hεw : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (w m))
    (hεv : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (v m))
    (hwv : ∀ j m, IsVecUncorrelated μ (w j) (v m))
    (hvv : ∀ j m, j ≠ m → IsVecUncorrelated μ (v j) (v m))
    (k j : ℕ) (r c : nz) :
    let e := fun m ω ↦ H *ᵥ ε m ω + v m ω
    ∫ ω, e (k + (j + 1)) ω r * e k ω c ∂μ = innovAutocovLag F H K Pε R j r c := by
  dsimp only
  set e := fun m ω ↦ H *ᵥ ε m ω + v m ω
  have he_lp : ∀ m i, MemLp (fun ω ↦ e m ω i) 2 μ := fun m i ↦
    (memLp_mulVec H (hε_lp m) i).add (hv_lp m i)
  have he_mean : ∀ m, vecMean μ (e m) = 0 := fun m ↦ by
    rw [vecMean_add (fun i ↦ (memLp_mulVec H (hε_lp m) i).integrable one_le_two)
        (fun i ↦ (hv_lp m i).integrable one_le_two),
      vecMean_mulVec H (fun i ↦ (hε_lp m i).integrable one_le_two), hε_mean m, hv_mean m,
      Matrix.mulVec_zero, zero_add]
  rw [integral_mul_eq_crossCov (he_lp (k + (j + 1))) (he_lp k) (he_mean _) r c]
  have hv_e : crossCov μ (v (k + (j + 1))) (e k) = 0 := by
    rw [crossCov_add_right (hv_lp (k + (j + 1)))
        (fun i ↦ memLp_mulVec H (hε_lp k) i) (hv_lp k),
      crossCov_mulVec_right H (hv_lp (k + (j + 1))) (hε_lp k),
      crossCov_eq_zero_of_isVecUncorrelated
        (hεv k (k + (j + 1)) (Nat.le_add_right k (j + 1))).symm,
      crossCov_eq_zero_of_isVecUncorrelated (hvv (k + (j + 1)) k (by omega)),
      Matrix.zero_mul, add_zero]
  have hcov : crossCov μ (e (k + (j + 1))) (e k) = innovAutocovLag F H K Pε R j := by
    rw [crossCov_add_left (fun i ↦ memLp_mulVec H (hε_lp (k + (j + 1))) i)
        (hv_lp (k + (j + 1))) (he_lp k),
      hv_e, add_zero,
      crossCov_mulVec_left H (hε_lp (k + (j + 1))) (he_lp k),
      crossCov_eps_innov F H K Pε R ε w v hε_step hε_lp hw_lp hv_lp hε_cov hv_cov
        hεw hεv hwv hvv j k,
      innovAutocovLag_def]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  exact congr_fun (congr_fun hcov r) c

end StochasticStationarity

end InnovationAutocovariance

/-! ### 4. Column-Wise Vectorization and Kronecker ALS Linear Regression Identity -/

section KroneckerAlsModel

variable {l m n p nx nz : Type*}

/-- Column-wise stacking vectorization `(M)_s : n × m → ℝ` mapping `(j, i) ↦ M i j`. -/
@[expose] def vecStack (M : Matrix m n ℝ) : n × m → ℝ :=
  fun q ↦ M q.2 q.1

/-- Definitional unfolding of `vecStack`. -/
lemma vecStack_def (M : Matrix m n ℝ) : vecStack M = fun q ↦ M q.2 q.1 := rfl

/-- Entry `q = (j, i)` of `vecStack M`. -/
@[simp, grind =] lemma vecStack_apply (M : Matrix m n ℝ) (q : n × m) :
    vecStack M q = M q.2 q.1 := rfl

/-- Inverse matrix unstacking `n × m → ℝ` into `Matrix m n ℝ`. -/
@[expose] def vecUnstack (v : n × m → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional unfolding of `vecUnstack`. -/
lemma vecUnstack_def (v : n × m → ℝ) : vecUnstack v = Matrix.of fun i j ↦ v (j, i) := rfl

/-- Entry `(i, j)` of `vecUnstack v`. -/
@[simp, grind =] lemma vecUnstack_apply (v : n × m → ℝ) (i : m) (j : n) :
    vecUnstack v i j = v (j, i) := rfl

/-- Left inverse identity `vecUnstack (vecStack M) = M`. -/
@[simp] lemma vecUnstack_vecStack (M : Matrix m n ℝ) : vecUnstack (vecStack M) = M := by
  ext; rfl

/-- Right inverse identity `vecStack (vecUnstack v) = v`. -/
@[simp] lemma vecStack_vecUnstack (v : n × m → ℝ) : vecStack (vecUnstack v) = v := by
  ext; rfl

/-- Additivity of `vecStack`. -/
lemma vecStack_add (A B : Matrix m n ℝ) : vecStack (A + B) = vecStack A + vecStack B := rfl

/-- Subtraction compatibility of `vecStack`. -/
lemma vecStack_sub (A B : Matrix m n ℝ) : vecStack (A - B) = vecStack A - vecStack B := rfl

/-- Kronecker-product vectorization identity `(A X Bᵀ)_s = (B ⊗ₖ A) X_s`. -/
theorem vecStack_mul_mul_transpose [Fintype m] [Fintype n] (A : Matrix l m ℝ)
    (X : Matrix m n ℝ) (B : Matrix p n ℝ) :
    vecStack (A * X * Bᵀ) = (B ⊗ₖ A) *ᵥ vecStack X :=
  (Matrix.kronecker_mulVec_vec A X B).symm

/-- Left-multiplication Kronecker vectorization identity `(A B)_s = (I ⊗ₖ A) B_s`. -/
theorem vecStack_mul_left [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix l m ℝ)
    (B : Matrix m n ℝ) :
    vecStack (A * B) = ((1 : Matrix n n ℝ) ⊗ₖ A) *ᵥ vecStack B :=
  Matrix.vec_mul_eq_mulVec A B

/-- Multi-step closed-loop observability block matrix
$\mathcal{O} = [H^\top, (H \bar{F})^\top, \dots, (H \bar{F}^{N-1})^\top]^\top$
(`\label{A_LS}`, Eq. 8). -/
@[expose] def alsObservabilityMat [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    Matrix (Fin N × nz) nx ℝ :=
  fun q j ↦ (H * (closedLoopMat F H K) ^ (q.1 : ℕ)) q.2 j

/-- Definitional unfolding of `alsObservabilityMat`. -/
lemma alsObservabilityMat_def [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    alsObservabilityMat F H K N = fun q j ↦ (H * (closedLoopMat F H K) ^ (q.1 : ℕ)) q.2 j :=
  rfl

/-- Entry `(q, j)` of `alsObservabilityMat F H K N`. -/
@[simp, grind =] lemma alsObservabilityMat_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (q : Fin N × nz) (j : nx) :
    alsObservabilityMat F H K N q j = (H * (closedLoopMat F H K) ^ (q.1 : ℕ)) q.2 j := rfl

/-- Direct noise-to-innovation block matrix
$\Gamma = [I_{n_z}, -(H F K)^\top, \dots, -(H \bar{F}^{N-2} F K)^\top]^\top$
(`\label{A_LS}`, Eq. 8). -/
@[expose] def alsGammaMat [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    Matrix (Fin N × nz) nz ℝ :=
  fun q j ↦ match q.1 with
    | ⟨0, _⟩ => (1 : Matrix nz nz ℝ) q.2 j
    | ⟨k + 1, _⟩ => (-(H * (closedLoopMat F H K) ^ k * F * K)) q.2 j

/-- Definitional unfolding of `alsGammaMat`. -/
lemma alsGammaMat_def [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    alsGammaMat F H K N = fun q j ↦ match q.1 with
      | ⟨0, _⟩ => (1 : Matrix nz nz ℝ) q.2 j
      | ⟨k + 1, _⟩ => (-(H * (closedLoopMat F H K) ^ k * F * K)) q.2 j := rfl

/-- Zero-lag block entry of `alsGammaMat`. -/
@[simp, grind =] lemma alsGammaMat_apply_zero [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (h0 : 0 < N) (r c : nz) :
    alsGammaMat F H K N (⟨0, h0⟩, r) c = (1 : Matrix nz nz ℝ) r c := rfl

/-- Positive-lag block entry of `alsGammaMat`. -/
@[simp, grind =] lemma alsGammaMat_apply_succ [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    {k : ℕ} (hk : k + 1 < N) (r c : nz) :
    alsGammaMat F H K N (⟨k + 1, hk⟩, r) c =
      (-(H * (closedLoopMat F H K) ^ k * F * K)) r c := rfl

/-- Kronecker Lyapunov transfer matrix
$D = (H \otimes \mathcal{O})(I_{n_x^2} - \bar{F} \otimes \bar{F})^{-1}$
(`\label{A_LS}`, Eq. 8). -/
@[expose] noncomputable def alsDMat [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    Matrix (nz × (Fin N × nz)) (nx × nx) ℝ :=
  (H ⊗ₖ alsObservabilityMat F H K N) *
    ((1 : Matrix (nx × nx) (nx × nx) ℝ) - closedLoopMat F H K ⊗ₖ closedLoopMat F H K)⁻¹

/-- Definitional unfolding of `alsDMat`. -/
lemma alsDMat_def [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    alsDMat F H K N =
      (H ⊗ₖ alsObservabilityMat F H K N) *
        ((1 : Matrix (nx × nx) (nx × nx) ℝ) - closedLoopMat F H K ⊗ₖ closedLoopMat F H K)⁻¹ :=
  rfl

/-- Entry `(r, c)` of `alsDMat F H K N`. -/
@[simp, grind =] lemma alsDMat_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (r : nz × (Fin N × nz)) (c : nx × nx) :
    alsDMat F H K N r c =
      ((H ⊗ₖ alsObservabilityMat F H K N) *
        ((1 : Matrix (nx × nx) (nx × nx) ℝ) -
          closedLoopMat F H K ⊗ₖ closedLoopMat F H K)⁻¹) r c := rfl

/-- ALS Kronecker design matrix
$\mathcal{A} = [D,\; D (F K \otimes F K) + (I_{n_z} \otimes \Gamma)]$ (`\label{A_LS}`, Eq. 8). -/
@[expose] noncomputable def alsDesignMatrix [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    Matrix (nz × (Fin N × nz)) ((nx × nx) ⊕ (nz × nz)) ℝ :=
  Matrix.fromCols (alsDMat F H K N)
    (alsDMat F H K N * ((F * K) ⊗ₖ (F * K)) + (1 : Matrix nz nz ℝ) ⊗ₖ alsGammaMat F H K N)

/-- Definitional unfolding of `alsDesignMatrix`. -/
lemma alsDesignMatrix_def [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ) :
    alsDesignMatrix F H K N =
      Matrix.fromCols (alsDMat F H K N)
        (alsDMat F H K N * ((F * K) ⊗ₖ (F * K)) +
          (1 : Matrix nz nz ℝ) ⊗ₖ alsGammaMat F H K N) := rfl

/-- Left block entry `(r, Sum.inl c)` of `alsDesignMatrix F H K N`. -/
@[simp, grind =] lemma alsDesignMatrix_apply_inl [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (r : nz × (Fin N × nz)) (c : nx × nx) :
    alsDesignMatrix F H K N r (Sum.inl c) = alsDMat F H K N r c := rfl

/-- Right block entry `(r, Sum.inr c)` of `alsDesignMatrix F H K N`. -/
@[simp, grind =] lemma alsDesignMatrix_apply_inr [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (r : nz × (Fin N × nz)) (c : nz × nz) :
    alsDesignMatrix F H K N r (Sum.inr c) =
      (alsDMat F H K N * ((F * K) ⊗ₖ (F * K)) +
        (1 : Matrix nz nz ℝ) ⊗ₖ alsGammaMat F H K N) r c := rfl

/-- Stacked noise covariance parameter vector $\theta = [Q_s^\top, R_s^\top]^\top$
(`\label{Ab}`, Eq. 7). -/
@[expose] def alsParamVec (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    (nx × nx) ⊕ (nz × nz) → ℝ :=
  Sum.elim (vecStack Q) (vecStack R)

/-- Definitional unfolding of `alsParamVec`. -/
lemma alsParamVec_def (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) :
    alsParamVec Q R = Sum.elim (vecStack Q) (vecStack R) := rfl

/-- Left component `Sum.inl q` of `alsParamVec Q R`. -/
@[simp, grind =] lemma alsParamVec_apply_inl (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (q : nx × nx) : alsParamVec Q R (Sum.inl q) = vecStack Q q := rfl

/-- Right component `Sum.inr q` of `alsParamVec Q R`. -/
@[simp, grind =] lemma alsParamVec_apply_inr (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (q : nz × nz) : alsParamVec Q R (Sum.inr q) = vecStack R q := rfl

/-- Block-column autocovariance matrix $C_e(N) = [C_{e,0}^\top, \dots, C_{e,N-1}^\top]^\top$. -/
@[expose] def alsAutocovBlock [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (N : ℕ) : Matrix (Fin N × nz) nz ℝ :=
  fun q c ↦ innovAutocovAt F H K P R q.1 q.2 c

/-- Definitional unfolding of `alsAutocovBlock`. -/
lemma alsAutocovBlock_def [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (N : ℕ) :
    alsAutocovBlock F H K P R N = fun q c ↦ innovAutocovAt F H K P R q.1 q.2 c := rfl

/-- Entry `(q, c)` of `alsAutocovBlock F H K P R N`. -/
@[simp, grind =] lemma alsAutocovBlock_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (N : ℕ) (q : Fin N × nz) (c : nz) :
    alsAutocovBlock F H K P R N q c = innovAutocovAt F H K P R q.1 q.2 c := rfl

/-- Vectorized autocovariance target $\mathbf{b} = (C_e(N))_s$ (`\label{Ab}`, Eq. 7). -/
@[expose] def alsTargetVec [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (N : ℕ) : nz × (Fin N × nz) → ℝ :=
  vecStack (alsAutocovBlock F H K P R N)

/-- Definitional unfolding of `alsTargetVec`. -/
lemma alsTargetVec_def [Fintype nx] [Fintype nz] [DecidableEq nx] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (N : ℕ) :
    alsTargetVec F H K P R N = vecStack (alsAutocovBlock F H K P R N) := rfl

/-- Entry `q` of `alsTargetVec F H K P R N`. -/
@[simp, grind =] lemma alsTargetVec_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (P : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (N : ℕ) (q : nz × (Fin N × nz)) :
    alsTargetVec F H K P R N q = innovAutocovAt F H K P R q.2.1 q.2.2 q.1 := rfl

private lemma alsObservabilityMat_mul_add_alsGammaMat [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (N : ℕ) :
    alsObservabilityMat F H K N * P * Hᵀ + alsGammaMat F H K N * R =
      alsAutocovBlock F H K P R N := by
  ext ⟨⟨idx, hidx⟩, r⟩ c
  cases idx with
  | zero =>
    simp only [Matrix.add_apply, Matrix.mul_apply, alsObservabilityMat_apply, pow_zero,
      alsGammaMat_apply_zero, alsAutocovBlock_apply, innovAutocovAt_zero, innovAutocovZero_apply,
      Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ k =>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, alsObservabilityMat_apply,
      alsGammaMat_apply_succ, alsAutocovBlock_apply, innovAutocovAt_succ, innovAutocovLag_apply,
      Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **Kronecker ALS linear regression identity** (`\label{Ab}` Eq. 7 & `\label{A_LS}` Eq. 8):
whenever $I_{n_x^2} - \bar{F} \otimes \bar{F}$ is nonsingular and $P$ solves the steady-state
residual covariance Lyapunov equation (`\label{Pest}`), the stacked noise covariances
$\theta = [Q_s^\top, R_s^\top]^\top$ satisfy $\mathcal{A} \theta = \mathbf{b}$. -/
theorem alsDesignMatrix_mulVec_alsParamVec [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) (N : ℕ)
    (hInv : IsUnit
      ((1 : Matrix (nx × nx) (nx × nx) ℝ) - closedLoopMat F H K ⊗ₖ closedLoopMat F H K).det)
    (hP : IsSteadyStateResidualCov F H Q R K P) :
    alsDesignMatrix F H K N *ᵥ alsParamVec Q R = alsTargetVec F H K P R N := by
  set Fbar := closedLoopMat F H K
  set M : Matrix (nx × nx) (nx × nx) ℝ := 1 - Fbar ⊗ₖ Fbar
  have hP_exp : P = Fbar * P * Fbarᵀ + (Q + (F * K) * R * (F * K)ᵀ) := by
    rw [isSteadyStateResidualCov_iff, augNoiseMat_mul_augNoiseCov_mul_transpose] at hP
    dsimp only [Fbar]
    rw (occs := [1]) [hP]
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hvecP : vecStack P =
      (Fbar ⊗ₖ Fbar) *ᵥ vecStack P + vecStack Q + ((F * K) ⊗ₖ (F * K)) *ᵥ vecStack R := by
    have hv := congr_arg vecStack hP_exp
    rw [vecStack_add, vecStack_add, vecStack_mul_mul_transpose, vecStack_mul_mul_transpose,
      ← add_assoc] at hv
    exact hv
  have hM_mul : M *ᵥ vecStack P = vecStack Q + ((F * K) ⊗ₖ (F * K)) *ᵥ vecStack R := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw (occs := [1]) [hvecP]
    abel
  have hvecP_sol : vecStack P =
      M⁻¹ *ᵥ vecStack Q + (M⁻¹ * ((F * K) ⊗ₖ (F * K))) *ᵥ vecStack R := by
    have h1 := congr_arg (M⁻¹.mulVec) hM_mul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hInv, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec] at h1
    exact h1
  have hb_vec : alsTargetVec F H K P R N =
      (H ⊗ₖ alsObservabilityMat F H K N) *ᵥ vecStack P +
        ((1 : Matrix nz nz ℝ) ⊗ₖ alsGammaMat F H K N) *ᵥ vecStack R := by
    rw [alsTargetVec_def, ← alsObservabilityMat_mul_add_alsGammaMat F H K P R N,
      vecStack_add, vecStack_mul_mul_transpose, vecStack_mul_left]
  rw [alsDesignMatrix_def, alsParamVec_def, Matrix.fromCols_mulVec_sumElim, Matrix.add_mulVec,
    alsDMat_def, hb_vec, hvecP_sol, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  dsimp only [M, Fbar]
  abel

end KroneckerAlsModel

/-! ### 5. Empirical Autocovariance Unbiasedness and Standard ALS/OLS Estimation -/

section EmpiricalAndOlsEstimate

variable {nx nz : Type*}

/-- Empirical lag-$j$ sample innovation autocovariance
$\hat{C}_{e,j} = \frac{1}{\tau - j} \sum_{k=0}^{\tau - j - 1} e_{k+j} e_k^\top$
for $j < \tau$, and $0$ otherwise (`\label{bhat}`, Eq. 11). -/
@[expose] noncomputable def empInnovAutocov (e : ℕ → nz → ℝ) (τ j : ℕ) : Matrix nz nz ℝ :=
  if j < τ then
    ((1 : ℝ) / ((τ - j : ℕ) : ℝ)) •
      ∑ k ∈ Finset.range (τ - j), Matrix.vecMulVec (e (k + j)) (e k)
  else 0

/-- Definitional unfolding of `empInnovAutocov`. -/
lemma empInnovAutocov_def (e : ℕ → nz → ℝ) (τ j : ℕ) :
    empInnovAutocov e τ j =
      if j < τ then
        ((1 : ℝ) / ((τ - j : ℕ) : ℝ)) •
          ∑ k ∈ Finset.range (τ - j), Matrix.vecMulVec (e (k + j)) (e k)
      else 0 := rfl

/-- Entry `(r, c)` of `empInnovAutocov e τ j`. -/
@[simp, grind =] lemma empInnovAutocov_apply (e : ℕ → nz → ℝ) (τ j : ℕ) (r c : nz) :
    empInnovAutocov e τ j r c =
      (if j < τ then
        ((1 : ℝ) / ((τ - j : ℕ) : ℝ)) •
          ∑ k ∈ Finset.range (τ - j), Matrix.vecMulVec (e (k + j)) (e k)
      else 0) r c := rfl

/-- Simplification of `empInnovAutocov e τ j` when `j < τ`. -/
lemma empInnovAutocov_of_lt (e : ℕ → nz → ℝ) {τ j : ℕ} (hj : j < τ) :
    empInnovAutocov e τ j =
      ((1 : ℝ) / ((τ - j : ℕ) : ℝ)) •
        ∑ k ∈ Finset.range (τ - j), Matrix.vecMulVec (e (k + j)) (e k) :=
  ite_eq_left_iff.mpr fun h ↦ (h hj).elim

/-- Block-column empirical innovation autocovariance matrix $\hat{C}_e(N)$. -/
@[expose] noncomputable def empAlsAutocovBlock (e : ℕ → nz → ℝ) (τ N : ℕ) :
    Matrix (Fin N × nz) nz ℝ :=
  fun q c ↦ empInnovAutocov e τ q.1 q.2 c

/-- Definitional unfolding of `empAlsAutocovBlock`. -/
lemma empAlsAutocovBlock_def (e : ℕ → nz → ℝ) (τ N : ℕ) :
    empAlsAutocovBlock e τ N = fun q c ↦ empInnovAutocov e τ q.1 q.2 c := rfl

/-- Entry `(q, c)` of `empAlsAutocovBlock e τ N`. -/
@[simp, grind =] lemma empAlsAutocovBlock_apply (e : ℕ → nz → ℝ) (τ N : ℕ)
    (q : Fin N × nz) (c : nz) :
    empAlsAutocovBlock e τ N q c = empInnovAutocov e τ q.1 q.2 c := rfl

/-- Empirical stacked autocovariance target vector $\hat{\mathbf{b}} = (\hat{C}_e(N))_s$
(`\label{bhat}`, Eq. 11). -/
@[expose] noncomputable def empAlsTargetVec (e : ℕ → nz → ℝ) (τ N : ℕ) :
    nz × (Fin N × nz) → ℝ :=
  vecStack (empAlsAutocovBlock e τ N)

/-- Definitional unfolding of `empAlsTargetVec`. -/
lemma empAlsTargetVec_def (e : ℕ → nz → ℝ) (τ N : ℕ) :
    empAlsTargetVec e τ N = vecStack (empAlsAutocovBlock e τ N) := rfl

/-- Entry `q` of `empAlsTargetVec e τ N`. -/
@[simp, grind =] lemma empAlsTargetVec_apply (e : ℕ → nz → ℝ) (τ N : ℕ)
    (q : nz × (Fin N × nz)) :
    empAlsTargetVec e τ N q = empInnovAutocov e τ q.2.1 q.2.2 q.1 := rfl

private lemma integral_empInnovAutocov_of_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (e : ℕ → Ω → nz → ℝ) (val : ℝ)
    (he_lp : ∀ k r, MemLp (fun ω ↦ e k ω r) 2 μ)
    {τ j : ℕ} (hj : j < τ) (r c : nz)
    (hexp : ∀ k ∈ Finset.range (τ - j), ∫ ω, e (k + j) ω r * e k ω c ∂μ = val) :
    ∫ ω, empInnovAutocov (fun k ↦ e k ω) τ j r c ∂μ = val := by
  have hint : ∀ k ∈ Finset.range (τ - j),
      Integrable (fun ω ↦ e (k + j) ω r * e k ω c) μ := fun k _ ↦
    (he_lp (k + j) r).integrable_mul (he_lp k c)
  have hne : ((τ - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hj)
  have hfn : (fun ω ↦ empInnovAutocov (fun k ↦ e k ω) τ j r c) =
      fun ω ↦ ((1 : ℝ) / ((τ - j : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (τ - j), e (k + j) ω r * e k ω c := by
    funext ω
    rw [empInnovAutocov_of_lt _ hj]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [hfn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint,
    Finset.sum_congr rfl hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    one_div, inv_mul_cancel_left₀ hne]

/-- Entrywise unbiasedness of the empirical lag-$j$ sample autocovariance $\hat{C}_{e,j}$
(`\label{bhat}`, Eq. 11) for any zero-mean second-order stationary sequence $\{e_k\}$ when
$j < \tau$. -/
theorem integral_empInnovAutocov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (e : ℕ → Ω → nz → ℝ) (C : ℕ → Matrix nz nz ℝ)
    (he_lp : ∀ k r, MemLp (fun ω ↦ e k ω r) 2 μ)
    (he_mean : ∀ k, vecMean μ (e k) = 0)
    (he_stat : ∀ k m r c, cov[fun ω ↦ e (k + m) ω r, fun ω ↦ e k ω c; μ] = C m r c)
    {τ j : ℕ} (hj : j < τ) (r c : nz) :
    ∫ ω, empInnovAutocov (fun k ↦ e k ω) τ j r c ∂μ = C j r c := by
  refine integral_empInnovAutocov_of_exp e (C j r c) he_lp hj r c fun k _ ↦ ?_
  have hcov := covariance_eq_sub (he_lp (k + j) r) (he_lp k c)
  have hmean : ∫ ω, e (k + j) ω r ∂μ = 0 := congr_fun (he_mean (k + j)) r
  simp only [Pi.mul_apply, hmean, zero_mul, sub_zero] at hcov
  exact hcov.symm.trans (he_stat k j r c)

/-- Unbiasedness of $\hat{C}_{e,0}$ for `innovAutocovZero H R Pε` when $0 < \tau$. -/
theorem integral_empInnovAutocov_zero [Fintype nx] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : Matrix nz nx ℝ) (Pε : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (ε : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ)
    (hε_lp : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ)
    (hv_lp : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (hε_mean : ∀ k, vecMean μ (ε k) = 0)
    (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hε_cov : ∀ k, vecCov μ (ε k) = Pε)
    (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hεv : ∀ k, IsVecUncorrelated μ (ε k) (v k))
    {τ : ℕ} (hτ : 0 < τ) (r c : nz) :
    let e := fun k ω ↦ H *ᵥ ε k ω + v k ω
    ∫ ω, empInnovAutocov (fun k ↦ e k ω) τ 0 r c ∂μ = innovAutocovZero H R Pε r c := by
  dsimp only
  set e := fun k ω ↦ H *ᵥ ε k ω + v k ω
  have he_lp : ∀ k i, MemLp (fun ω ↦ e k ω i) 2 μ := fun k i ↦
    (memLp_mulVec H (hε_lp k) i).add (hv_lp k i)
  refine integral_empInnovAutocov_of_exp e (innovAutocovZero H R Pε r c) he_lp hτ r c fun k _ ↦ ?_
  rw [Nat.add_zero]
  exact integral_innovation_mul_zero H Pε R ε v hε_lp hv_lp hε_mean hv_mean
    hε_cov hv_cov hεv k r c

/-- Unbiasedness of $\hat{C}_{e,j+1}$ for `innovAutocovLag F H K Pε R j` when $j + 1 < \tau$. -/
theorem integral_empInnovAutocov_succ [Fintype nx] [Fintype nz] [DecidableEq nx] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (Pε : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (ε w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ)
    (hε_step : ∀ k ω, ε (k + 1) ω =
      closedLoopMat F H K *ᵥ ε k ω + w k ω - (F * K) *ᵥ v k ω)
    (hε_lp : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ)
    (hw_lp : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv_lp : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (hε_mean : ∀ k, vecMean μ (ε k) = 0)
    (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hε_cov : ∀ k, vecCov μ (ε k) = Pε)
    (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hεw : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (w m))
    (hεv : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (v m))
    (hwv : ∀ j m, IsVecUncorrelated μ (w j) (v m))
    (hvv : ∀ j m, j ≠ m → IsVecUncorrelated μ (v j) (v m))
    {τ j : ℕ} (hj : j + 1 < τ) (r c : nz) :
    let e := fun k ω ↦ H *ᵥ ε k ω + v k ω
    ∫ ω, empInnovAutocov (fun k ↦ e k ω) τ (j + 1) r c ∂μ =
      innovAutocovLag F H K Pε R j r c := by
  dsimp only
  set e := fun k ω ↦ H *ᵥ ε k ω + v k ω
  have he_lp : ∀ k i, MemLp (fun ω ↦ e k ω i) 2 μ := fun k i ↦
    (memLp_mulVec H (hε_lp k) i).add (hv_lp k i)
  have he_mean : ∀ k, vecMean μ (e k) = 0 := fun k ↦ by
    rw [vecMean_add (fun i ↦ (memLp_mulVec H (hε_lp k) i).integrable one_le_two)
        (fun i ↦ (hv_lp k i).integrable one_le_two),
      vecMean_mulVec H (fun i ↦ (hε_lp k i).integrable one_le_two), hε_mean k, hv_mean k,
      Matrix.mulVec_zero, zero_add]
  have he_stat : ∀ k m r' c',
      cov[fun ω ↦ e (k + m) ω r', fun ω ↦ e k ω c'; μ] =
        innovAutocovAt F H K Pε R m r' c' := by
    intro k m r' c'
    have h1 := integral_mul_eq_crossCov (he_lp (k + m)) (he_lp k) (he_mean (k + m)) r' c'
    cases m with
    | zero =>
      rw [Nat.add_zero] at h1 ⊢
      exact h1.symm.trans (integral_innovation_mul_zero H Pε R ε v hε_lp hv_lp hε_mean hv_mean
        hε_cov hv_cov (fun k' ↦ hεv k' k' le_rfl) k r' c')
    | succ m' =>
      exact h1.symm.trans (integral_innovation_mul_lag F H K Pε R ε w v hε_step hε_lp hw_lp
        hv_lp hε_mean hv_mean hε_cov hv_cov hεw hεv hwv hvv k m' r' c')
  exact integral_empInnovAutocov e (innovAutocovAt F H K Pε R) he_lp he_mean he_stat hj r c

/-- Coordinatewise unbiasedness of the empirical ALS target vector
$\mathbb{E}[\hat{\mathbf{b}}] = \mathbf{b}$ whenever $N \le \tau$. -/
theorem integral_empAlsTargetVec [Fintype nx] [Fintype nz] [DecidableEq nx] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (Pε : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (ε w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → nz → ℝ)
    (hε_step : ∀ k ω, ε (k + 1) ω =
      closedLoopMat F H K *ᵥ ε k ω + w k ω - (F * K) *ᵥ v k ω)
    (hε_lp : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ)
    (hw_lp : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (hv_lp : ∀ k i, MemLp (fun ω ↦ v k ω i) 2 μ)
    (hε_mean : ∀ k, vecMean μ (ε k) = 0)
    (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hε_cov : ∀ k, vecCov μ (ε k) = Pε)
    (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hεw : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (w m))
    (hεv : ∀ k m, k ≤ m → IsVecUncorrelated μ (ε k) (v m))
    (hwv : ∀ j m, IsVecUncorrelated μ (w j) (v m))
    (hvv : ∀ j m, j ≠ m → IsVecUncorrelated μ (v j) (v m))
    {τ N : ℕ} (hN : N ≤ τ) (q : nz × (Fin N × nz)) :
    let e := fun k ω ↦ H *ᵥ ε k ω + v k ω
    ∫ ω, empAlsTargetVec (fun k ↦ e k ω) τ N q ∂μ = alsTargetVec F H K Pε R N q := by
  dsimp only
  simp only [empAlsTargetVec_apply, alsTargetVec_apply]
  rcases q with ⟨c, ⟨idx, hidx⟩, r⟩
  have hlt : idx < τ := lt_of_lt_of_le hidx hN
  cases idx with
  | zero =>
    exact integral_empInnovAutocov_zero H Pε R ε v hε_lp hv_lp hε_mean hv_mean
      hε_cov hv_cov (fun k' ↦ hεv k' k' le_rfl) hlt r c
  | succ j =>
    exact integral_empInnovAutocov_succ F H K Pε R ε w v hε_step hε_lp hw_lp hv_lp
      hε_mean hv_mean hε_cov hv_cov hεw hεv hwv hvv hlt r c

/-- Standard unconstrained ALS ordinary least squares estimator
$\hat{\theta}^\star = (\mathcal{A}^\top \mathcal{A})^{-1} \mathcal{A}^\top \hat{\mathbf{b}}$
(`\label{ALS_estimate}`, Eq. 10). -/
@[expose] noncomputable def standardAlsEstimate [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) : (nx × nx) ⊕ (nz × nz) → ℝ :=
  ProbabilityTheory.multipleOlsEstimate (alsDesignMatrix F H K N) bhat

/-- Definitional unfolding of `standardAlsEstimate`. -/
lemma standardAlsEstimate_def [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) :
    standardAlsEstimate F H K N bhat =
      ProbabilityTheory.multipleOlsEstimate (alsDesignMatrix F H K N) bhat := rfl

/-- Entry `idx` of `standardAlsEstimate F H K N bhat`. -/
@[simp, grind =] lemma standardAlsEstimate_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) (idx : (nx × nx) ⊕ (nz × nz)) :
    standardAlsEstimate F H K N bhat idx =
      ProbabilityTheory.multipleOlsEstimate (alsDesignMatrix F H K N) bhat idx := rfl

/-- Extracted process-noise covariance matrix estimate $\hat{Q}$ from `standardAlsEstimate`. -/
@[expose] noncomputable def standardAlsEstimateQ [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) : Matrix nx nx ℝ :=
  vecUnstack (fun q ↦ standardAlsEstimate F H K N bhat (Sum.inl q))

/-- Definitional unfolding of `standardAlsEstimateQ`. -/
lemma standardAlsEstimateQ_def [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) :
    standardAlsEstimateQ F H K N bhat =
      vecUnstack (fun q ↦ standardAlsEstimate F H K N bhat (Sum.inl q)) := rfl

/-- Entry `(i, j)` of `standardAlsEstimateQ F H K N bhat`. -/
@[simp, grind =] lemma standardAlsEstimateQ_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) (i j : nx) :
    standardAlsEstimateQ F H K N bhat i j =
      standardAlsEstimate F H K N bhat (Sum.inl (j, i)) := rfl

/-- Extracted measurement-noise covariance matrix estimate $\hat{R}$ from
`standardAlsEstimate`. -/
@[expose] noncomputable def standardAlsEstimateR [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) : Matrix nz nz ℝ :=
  vecUnstack (fun q ↦ standardAlsEstimate F H K N bhat (Sum.inr q))

/-- Definitional unfolding of `standardAlsEstimateR`. -/
lemma standardAlsEstimateR_def [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) :
    standardAlsEstimateR F H K N bhat =
      vecUnstack (fun q ↦ standardAlsEstimate F H K N bhat (Sum.inr q)) := rfl

/-- Entry `(i, j)` of `standardAlsEstimateR F H K N bhat`. -/
@[simp, grind =] lemma standardAlsEstimateR_apply [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (K : Matrix nx nz ℝ) (N : ℕ)
    (bhat : nz × (Fin N × nz) → ℝ) (i j : nz) :
    standardAlsEstimateR F H K N bhat i j =
      standardAlsEstimate F H K N bhat (Sum.inr (j, i)) := rfl

private lemma isUnit_det_gramMatrix_als [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ} {K : Matrix nx nz ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef) :
    IsUnit (ProbabilityTheory.gramMatrix (alsDesignMatrix F H K N)).det := by
  rw [ProbabilityTheory.gramMatrix_def]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit

/-- Normal equation $(\mathcal{A}^\top \mathcal{A}) \hat{\theta}^\star = \mathcal{A}^\top
\hat{\mathbf{b}}$ satisfied by `standardAlsEstimate` whenever
$\mathcal{A}^\top \mathcal{A} \succ 0$. -/
theorem gramMatrix_mulVec_standardAlsEstimate [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ} {K : Matrix nx nz ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef)
    (bhat : nz × (Fin N × nz) → ℝ) :
    ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N) *ᵥ
        standardAlsEstimate F H K N bhat =
      (alsDesignMatrix F H K N)ᵀ *ᵥ bhat := by
  rw [← ProbabilityTheory.gramMatrix_def, standardAlsEstimate_def]
  exact ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate
    (isUnit_det_gramMatrix_als hA) bhat

/-- Global ordinary least squares optimality (`\label{ALS}`, Eq. 9) of `standardAlsEstimate`
whenever $\mathcal{A}^\top \mathcal{A} \succ 0$. -/
theorem isMinOn_olsObjective_standardAlsEstimate [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ} {K : Matrix nx nz ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef)
    (bhat : nz × (Fin N × nz) → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective (alsDesignMatrix F H K N) bhat) Set.univ
      (standardAlsEstimate F H K N bhat) := by
  rw [standardAlsEstimate_def,
    ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      (isUnit_det_gramMatrix_als hA)]

/-- Uniqueness of the unconstrained ALS least-squares minimizer whenever
$\mathcal{A}^\top \mathcal{A} \succ 0$. -/
theorem isMinOn_olsObjective_iff_eq_standardAlsEstimate [Fintype nx] [Fintype nz]
    [DecidableEq nx] [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {K : Matrix nx nz ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef)
    (bhat : nz × (Fin N × nz) → ℝ) (θ : (nx × nx) ⊕ (nz × nz) → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective (alsDesignMatrix F H K N) bhat) Set.univ θ ↔
      θ = standardAlsEstimate F H K N bhat := by
  rw [standardAlsEstimate_def]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    (isUnit_det_gramMatrix_als hA) bhat θ

/-- Exact recovery of the true noise covariance parameters $(Q, R)$ when `standardAlsEstimate` is
evaluated on the exact population target vector $\mathbf{b} = (C_e(N))_s$. -/
theorem standardAlsEstimate_alsTargetVec [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ} {K : Matrix nx nz ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef)
    (hInv : IsUnit
      ((1 : Matrix (nx × nx) (nx × nx) ℝ) - closedLoopMat F H K ⊗ₖ closedLoopMat F H K).det)
    (hP : IsSteadyStateResidualCov F H Q R K P) :
    standardAlsEstimate F H K N (alsTargetVec F H K P R N) = alsParamVec Q R ∧
      standardAlsEstimateQ F H K N (alsTargetVec F H K P R N) = Q ∧
      standardAlsEstimateR F H K N (alsTargetVec F H K P R N) = R := by
  have hθ : standardAlsEstimate F H K N (alsTargetVec F H K P R N) = alsParamVec Q R := by
    rw [standardAlsEstimate_def, ← alsDesignMatrix_mulVec_alsParamVec F H K Q R P N hInv hP]
    exact ProbabilityTheory.multipleOlsEstimate_mulVec (isUnit_det_gramMatrix_als hA) _
  refine ⟨hθ, ?_, ?_⟩
  · ext i j
    rw [standardAlsEstimateQ_apply, hθ, alsParamVec_apply_inl, vecStack_apply]
  · ext i j
    rw [standardAlsEstimateR_apply, hθ, alsParamVec_apply_inr, vecStack_apply]

end EmpiricalAndOlsEstimate

end Papers.arxiv_2603_08158
