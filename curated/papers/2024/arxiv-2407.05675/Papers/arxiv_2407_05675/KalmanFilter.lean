module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Sampled-Data Linear Systems, Discrete-Time Kalman Filtering, and Riccati Stability

This module formalizes the sampled-data linear state-space discretization, standard discrete-time
Kalman filter recursion, second-order error-covariance propagation, and unconditional algebraic
Riccati stability and global convergence theory from Section 2.1 of Daiki Tsuzuki and Kentaro Ohki,
*Low-rank approximated Kalman filter using Oja's principal component flow for discrete-time linear
systems* (`arXiv:2407.05675v1`), proved under standard Lean axioms.

## Main declarations

- **Sampled-data system matrices**:
  `discretizedStateMat`, `discretizedNoiseCov`, `discretizedNoiseMat`, `obsNoiseCov`, together with
  zero-horizon identities, invertibility, symmetry, positive (semi)definiteness, integral and
  square-root identities, and controllability preservation under sampling.
- **Discrete-time Kalman filter recursion and error-covariance propagation**:
  `kalmanGain`, `kalmanRiccatiStep`, `kalmanPredCov`, `kalmanFiltCov`, `kalmanGainSeq`,
  `kalmanPredState`, `kalmanFiltState`, `sampledStateSeq`, `sampledObsSeq`, exact bridges to
  `ProbabilityTheory.kalmanFilterGain` / `kalmanCovarianceStep` and transpose LQR duality
  (`Matrix.lqrGain` / `Matrix.riccatiStep`), exact unbiasedness and error-covariance propagation
  along any `ProbabilityTheory.IsSecondOrderRealization`, and the root characterization
  `isSchurStable_iff_roots_charpoly_norm_lt_one`.
- **Steady-state Kalman DARE uniqueness, Schur stability, and global convergence**:
  `kalmanSteadyStateCov`, `kalmanSteadyStateGain`, `existsUnique_posDef_kalmanDARE`,
  `existsUnique_posSemidef_kalmanDARE`, `tendsto_kalmanPredCov_kalmanSteadyStateCov`,
  `kalmanFilter_steadyState_stability`, `sampledKalmanFilter_steadyState_stability`, and a
  coupled two-dimensional witness `exists_sampledKalmanFilter_fin_two_witness`.

## Source correspondence

Corresponds to `SICE24.tex`, Section 2.1 (lines 65–139):
- Equations `(eq.3)`–`(eq.4)` and inline definitions of $A_d$, $G_d$, and $M = H H^\top$:
  `discretizedStateMat`, `discretizedNoiseCov`, `discretizedNoiseMat`, `obsNoiseCov`,
  `sampledStateSeq`, `sampledObsSeq`.
- Steps 1–4, Equations `(eq:KFini)`–`(eq:Ps+1)` and error-covariance propagation:
  `kalmanGain`, `kalmanRiccatiStep`, `kalmanPredCov`, `kalmanFiltCov`, `kalmanGainSeq`,
  `kalmanPredState`, `kalmanFiltState`, `vecCov_sub_kalmanPredState_eq_kalmanPredCov`,
  `integral_sub_kalmanPredState_mul_eq`.
- Proposition 1 (`prop:KF stability`): `existsUnique_posDef_kalmanDARE`,
  `tendsto_kalmanPredCov_kalmanSteadyStateCov`, `kalmanFilter_steadyState_stability`,
  `sampledKalmanFilter_steadyState_stability`.
- Schur stability spectral note: `isSchurStable_iff_roots_charpoly_norm_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_05675

open Filter MeasureTheory Polynomial
open scoped Matrix Topology

/-! ### 1. Sampled / Discretized System Matrices -/

section DiscretizedSystem

section StateAndNoiseMatrices
variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q]

/-- Sampled-data state transition matrix $A_d = \exp(h A) \in M_n(\mathbb{R})$. -/
noncomputable def discretizedStateMat (A : Matrix n n ℝ) (h : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (h • A)

/-- Definitional unfolding of `discretizedStateMat`. -/
theorem discretizedStateMat_def (A : Matrix n n ℝ) (h : ℝ) :
    discretizedStateMat A h = NormedSpace.exp (h • A) := rfl

/-- At sampling horizon $h = 0$, `discretizedStateMat A 0` is the identity matrix. -/
@[simp, grind =]
theorem discretizedStateMat_zero (A : Matrix n n ℝ) : discretizedStateMat A 0 = 1 := by
  simp [discretizedStateMat_def]

/-- For every $A$ and $h$, `discretizedStateMat A h` is an invertible matrix unit. -/
theorem isUnit_discretizedStateMat (A : Matrix n n ℝ) (h : ℝ) :
    IsUnit (discretizedStateMat A h) := by
  open scoped Matrix.Norms.L2Operator in
  refine isUnit_iff_exists.mpr ⟨NormedSpace.exp ((-h) • A), ?_, ?_⟩
  · rw [discretizedStateMat_def, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left h).smul_right (-h)), ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  · rw [discretizedStateMat_def, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left (-h)).smul_right h), ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]

/-- Transposing `discretizedStateMat A h` commutes with exponentiation:
$(e^{h A})^\top = e^{h A^\top}$. -/
theorem transpose_discretizedStateMat (A : Matrix n n ℝ) (h : ℝ) :
    (discretizedStateMat A h)ᵀ = discretizedStateMat Aᵀ h := by
  rw [discretizedStateMat_def, discretizedStateMat_def, ← Matrix.exp_transpose,
    Matrix.transpose_smul]

/-- Sampled-data process-noise covariance matrix
$\int_0^h e^{\tau A} G G^\top e^{\tau A^\top} \, d\tau$. -/
noncomputable def discretizedNoiseCov (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    Matrix n n ℝ :=
  Matrix.continuousControllabilityGramian A G h

/-- Definitional unfolding of `discretizedNoiseCov`. -/
theorem discretizedNoiseCov_def (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    discretizedNoiseCov A G h = Matrix.continuousControllabilityGramian A G h := rfl

/-- At sampling horizon $h = 0$, `discretizedNoiseCov A G 0` vanishes. -/
@[simp, grind =]
theorem discretizedNoiseCov_zero (A : Matrix n n ℝ) (G : Matrix n q ℝ) :
    discretizedNoiseCov A G 0 = 0 := by
  simp [discretizedNoiseCov_def]

section IntegralRepr
open scoped Matrix.Norms.L2Operator in
/-- Integral representation $\int_0^h e^{\tau A} G G^\top (e^{\tau A})^\top \, d\tau$ of
`discretizedNoiseCov A G h`. -/
theorem discretizedNoiseCov_eq_integral (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    discretizedNoiseCov A G h =
      ∫ τ in (0 : ℝ)..h,
        NormedSpace.exp (τ • A) * (G * Gᵀ) * (NormedSpace.exp (τ • A))ᵀ := by
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have h1 : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcont : Continuous fun τ : ℝ ↦
      NormedSpace.exp (τ • A) * (G * Gᵀ) * (NormedSpace.exp (τ • A))ᵀ :=
    (h1.mul continuous_const).mul h1.matrix_transpose
  ext i j
  rw [discretizedNoiseCov_def, Matrix.continuousControllabilityGramian_apply]
  let eCLM : Matrix n n ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hcomm := eCLM.intervalIntegral_comp_comm (μ := volume) (hcont.intervalIntegrable 0 h)
  have heq : (∫ v in (0 : ℝ)..h,
        (NormedSpace.exp (v • A) * (G * Gᵀ) * NormedSpace.exp (v • Aᵀ)) i j) =
      ∫ τ in (0 : ℝ)..h,
        eCLM (NormedSpace.exp (τ • A) * (G * Gᵀ) * (NormedSpace.exp (τ • A))ᵀ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    rfl
  exact heq.trans hcomm
end IntegralRepr

/-- Symmetry of `discretizedNoiseCov A G h`. -/
theorem isSymm_discretizedNoiseCov (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    (discretizedNoiseCov A G h).IsSymm :=
  Matrix.isSymm_continuousControllabilityGramian A G h

/-- For $0 \le h$, `discretizedNoiseCov A G h` is positive semidefinite. -/
theorem posSemidef_discretizedNoiseCov (A : Matrix n n ℝ) (G : Matrix n q ℝ) {h : ℝ}
    (hh : 0 ≤ h) : (discretizedNoiseCov A G h).PosSemidef :=
  Matrix.posSemidef_continuousControllabilityGramian A G hh

/-- When $(A, G)$ is controllable and $h > 0$, `discretizedNoiseCov A G h` is positive definite. -/
theorem posDef_discretizedNoiseCov_of_isControllable {A : Matrix n n ℝ} {G : Matrix n q ℝ}
    {h : ℝ} (hctrl : Matrix.IsControllable A G) (hh : 0 < h) :
    (discretizedNoiseCov A G h).PosDef :=
  hctrl.posDef_continuousControllabilityGramian hh

/-- Sampled-data noise normalization matrix
$G_d = \sqrt{\int_0^h e^{\tau A} G G^\top e^{\tau A^\top} \, d\tau}$. -/
noncomputable def discretizedNoiseMat (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    Matrix n n ℝ :=
  open scoped MatrixOrder in CFC.sqrt (discretizedNoiseCov A G h)

/-- Definitional unfolding of `discretizedNoiseMat`. -/
theorem discretizedNoiseMat_def (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    discretizedNoiseMat A G h =
      open scoped MatrixOrder in CFC.sqrt (discretizedNoiseCov A G h) := rfl

/-- Positive semidefiniteness of `discretizedNoiseMat A G h`. -/
theorem posSemidef_discretizedNoiseMat (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    (discretizedNoiseMat A G h).PosSemidef := by
  open scoped MatrixOrder in
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (discretizedNoiseCov A G h))

/-- Symmetry of `discretizedNoiseMat A G h`. -/
theorem isSymm_discretizedNoiseMat (A : Matrix n n ℝ) (G : Matrix n q ℝ) (h : ℝ) :
    (discretizedNoiseMat A G h).IsSymm :=
  (posSemidef_discretizedNoiseMat A G h).isHermitian.isSymm

/-- For $0 \le h$, squaring `discretizedNoiseMat A G h` recovers `discretizedNoiseCov A G h`. -/
theorem sq_discretizedNoiseMat (A : Matrix n n ℝ) (G : Matrix n q ℝ) {h : ℝ} (hh : 0 ≤ h) :
    discretizedNoiseMat A G h ^ 2 = discretizedNoiseCov A G h := by
  open scoped MatrixOrder in
  have hCov_nn : 0 ≤ discretizedNoiseCov A G h :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_discretizedNoiseCov A G hh)
  exact CFC.sq_sqrt (discretizedNoiseCov A G h)

/-- For $0 \le h$, $G_d G_d^\top = \mathrm{discretizedNoiseCov}\,A\,G\,h$. -/
theorem mul_transpose_discretizedNoiseMat (A : Matrix n n ℝ) (G : Matrix n q ℝ) {h : ℝ}
    (hh : 0 ≤ h) :
    discretizedNoiseMat A G h * (discretizedNoiseMat A G h)ᵀ = discretizedNoiseCov A G h := by
  rw [(isSymm_discretizedNoiseMat A G h).eq, ← sq, sq_discretizedNoiseMat A G hh]

/-- When $(A, G)$ is controllable and $h > 0$, `discretizedNoiseMat A G h` is positive definite. -/
theorem posDef_discretizedNoiseMat_of_isControllable {A : Matrix n n ℝ} {G : Matrix n q ℝ}
    {h : ℝ} (hctrl : Matrix.IsControllable A G) (hh : 0 < h) :
    (discretizedNoiseMat A G h).PosDef := by
  have hCov := posDef_discretizedNoiseCov_of_isControllable hctrl hh
  have hdet_sq : (discretizedNoiseMat A G h).det ^ 2 = (discretizedNoiseCov A G h).det := by
    rw [← Matrix.det_pow, sq_discretizedNoiseMat A G hh.le]
  have hdet_ne : (discretizedNoiseMat A G h).det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdet_sq
    exact hCov.det_pos.ne hdet_sq
  exact (posSemidef_discretizedNoiseMat A G h).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit)

/-- When $(A, G)$ is controllable and $h > 0$,
`(discretizedStateMat A h, discretizedNoiseMat A G h)` is controllable. -/
theorem isControllable_discretized_of_isControllable {A : Matrix n n ℝ} {G : Matrix n q ℝ}
    {h : ℝ} (hctrl : Matrix.IsControllable A G) (hh : 0 < h) :
    Matrix.IsControllable (discretizedStateMat A h) (discretizedNoiseMat A G h) := by
  have hGd := posDef_discretizedNoiseMat_of_isControllable hctrl hh
  have hinv : discretizedNoiseMat A G h * (discretizedNoiseMat A G h)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGd.isUnit)
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have hx : (discretizedNoiseMat A G h) *ᵥ ((discretizedNoiseMat A G h)⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [← hx]
  exact Matrix.mulVec_mem_reachableSubmodule _ _ _

end StateAndNoiseMatrices

section ObsNoiseCov
variable {p : Type*} [Fintype p]

/-- Discrete-time observation-noise covariance matrix $M = H H^\top \in M_p(\mathbb{R})$. -/
def obsNoiseCov (H : Matrix p p ℝ) : Matrix p p ℝ := H * Hᵀ

/-- Definitional unfolding of `obsNoiseCov`. -/
theorem obsNoiseCov_def (H : Matrix p p ℝ) : obsNoiseCov H = H * Hᵀ := rfl

/-- Entrywise evaluation of `obsNoiseCov H`. -/
@[simp, grind =]
theorem obsNoiseCov_apply (H : Matrix p p ℝ) (i j : p) : obsNoiseCov H i j = (H * Hᵀ) i j := rfl

/-- Symmetry of `obsNoiseCov H`. -/
theorem isSymm_obsNoiseCov (H : Matrix p p ℝ) : (obsNoiseCov H).IsSymm := by
  rw [obsNoiseCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `obsNoiseCov H = H H^\top`. -/
theorem posSemidef_obsNoiseCov (H : Matrix p p ℝ) : (obsNoiseCov H).PosSemidef := by
  simpa only [obsNoiseCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose H

/-- Under $\det H \ne 0$, `obsNoiseCov H = H H^\top` is positive definite. -/
theorem posDef_obsNoiseCov_of_det_ne_zero [DecidableEq p] {H : Matrix p p ℝ} (hH : H.det ≠ 0) :
    (obsNoiseCov H).PosDef := by
  have hdet : (obsNoiseCov H).det ≠ 0 := by
    rw [obsNoiseCov_def, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hH hH
  exact (posSemidef_obsNoiseCov H).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)

/-- `obsNoiseCov H` is positive definite if and only if $\det H \ne 0$. -/
theorem posDef_obsNoiseCov_iff_det_ne_zero [DecidableEq p] {H : Matrix p p ℝ} :
    (obsNoiseCov H).PosDef ↔ H.det ≠ 0 := by
  refine ⟨fun hpos h0 ↦ ?_, posDef_obsNoiseCov_of_det_ne_zero⟩
  have hdet : (obsNoiseCov H).det = 0 := by
    rw [obsNoiseCov_def, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
  exact hpos.det_pos.ne' hdet

end ObsNoiseCov

end DiscretizedSystem

/-! ### 2. Standard Discrete-Time Kalman Filter Recursion and Error-Covariance Propagation -/

section KalmanRecursion

section GainDef
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- Single-step Kalman gain matrix $K(C, M, P) = P C^\top (C P C^\top + M)^{-1}$. -/
noncomputable def kalmanGain (C : Matrix p n ℝ) (M : Matrix p p ℝ) (P : Matrix n n ℝ) :
    Matrix n p ℝ :=
  P * Cᵀ * (C * P * Cᵀ + M)⁻¹

/-- Definitional unfolding of `kalmanGain`. -/
theorem kalmanGain_def (C : Matrix p n ℝ) (M : Matrix p p ℝ) (P : Matrix n n ℝ) :
    kalmanGain C M P = P * Cᵀ * (C * P * Cᵀ + M)⁻¹ := rfl

/-- Entrywise evaluation of `kalmanGain C M P`. -/
@[simp, grind =]
theorem kalmanGain_apply (C : Matrix p n ℝ) (M : Matrix p p ℝ) (P : Matrix n n ℝ)
    (i : n) (j : p) :
    kalmanGain C M P i j = (P * Cᵀ * (C * P * Cᵀ + M)⁻¹) i j := rfl

/-- Exact identification of `kalmanGain` with `ProbabilityTheory.kalmanFilterGain`. -/
theorem kalmanGain_eq_kalmanFilterGain (C : Matrix p n ℝ) (M : Matrix p p ℝ) (P : Matrix n n ℝ) :
    kalmanGain C M P = ProbabilityTheory.kalmanFilterGain C M P := rfl

/-- Filter–regulator gain duality: when $P$ and $M$ are symmetric,
$(K(C, M, P))^\top A_d^\top = \mathrm{lqrGain}\,A_d^\top\,C^\top\,M\,P$. -/
theorem transpose_kalmanGain_mul_transpose (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hM : M.IsSymm) :
    (kalmanGain C M P)ᵀ * Adᵀ = Matrix.lqrGain Adᵀ Cᵀ M P := by
  have hS_symm : (C * P * Cᵀ + M)ᵀ = M + C * P * Cᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, hM.eq, Matrix.mul_assoc, add_comm]
  rw [kalmanGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS_symm, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
end GainDef

section SingleStep
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
/-- Forward Kalman error-covariance Riccati operator
$\mathcal{R}(P) = A_d (I_n - K(C, M, P) C) P A_d^\top + Q_d$. -/
noncomputable def kalmanRiccatiStep (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Ad * (1 - kalmanGain C M P * C) * P * Adᵀ + Qd
/-- Definitional unfolding of `kalmanRiccatiStep`. -/
theorem kalmanRiccatiStep_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P : Matrix n n ℝ) :
    kalmanRiccatiStep Ad C Qd M P = Ad * (1 - kalmanGain C M P * C) * P * Adᵀ + Qd := rfl
/-- Entrywise evaluation of `kalmanRiccatiStep Ad C Qd M P`. -/
@[simp, grind =]
theorem kalmanRiccatiStep_apply (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P : Matrix n n ℝ) (i j : n) :
    kalmanRiccatiStep Ad C Qd M P i j =
      (Ad * ((1 : Matrix n n ℝ) - kalmanGain C M P * C) * P * Adᵀ + Qd) i j := rfl
/-- Factorization of `kalmanRiccatiStep` via `ProbabilityTheory.kalmanMeasUpdateCov`. -/
theorem kalmanRiccatiStep_eq_mul_kalmanMeasUpdateCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qd : Matrix n n ℝ) (M : Matrix p p ℝ) (P : Matrix n n ℝ) :
    kalmanRiccatiStep Ad C Qd M P =
      Ad * ProbabilityTheory.kalmanMeasUpdateCov C M P * Adᵀ + Qd := by
  rw [kalmanRiccatiStep_def, ProbabilityTheory.kalmanMeasUpdateCov_def,
    kalmanGain_eq_kalmanFilterGain, Matrix.mul_assoc Ad _ P]
/-- Exact identification of `kalmanRiccatiStep` with `ProbabilityTheory.kalmanCovarianceStep`. -/
theorem kalmanRiccatiStep_eq_kalmanCovarianceStep (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qd : Matrix n n ℝ) (M : Matrix p p ℝ) (P : Matrix n n ℝ) :
    kalmanRiccatiStep Ad C Qd M P = ProbabilityTheory.kalmanCovarianceStep Ad C Qd M P := by
  rw [kalmanRiccatiStep_eq_mul_kalmanMeasUpdateCov,
    ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov]
/-- Exact filter–regulator Riccati duality: `kalmanRiccatiStep Ad C Qd M P` coincides with
`Matrix.riccatiStep Adᵀ Cᵀ Qd M P`. -/
theorem kalmanRiccatiStep_eq_riccatiStep_transpose (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qd : Matrix n n ℝ) (M : Matrix p p ℝ) (P : Matrix n n ℝ) :
    kalmanRiccatiStep Ad C Qd M P = Matrix.riccatiStep Adᵀ Cᵀ Qd M P := by
  rw [kalmanRiccatiStep_eq_kalmanCovarianceStep, ProbabilityTheory.kalmanCovarianceStep_def,
    Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, Matrix.transpose_transpose,
    Matrix.transpose_transpose, add_comm M (C * P * Cᵀ)]
  simp only [Matrix.mul_assoc]; abel
/-- Closed-loop transition transpose duality: when $P$ and $M$ are symmetric,
$(A_d (I_n - K(C, M, P) C))^\top = A_d^\top - C^\top \mathrm{lqrGain}\,A_d^\top\,C^\top\,M\,P$. -/
theorem transpose_closedLoop_kalmanGain (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hM : M.IsSymm) :
    (Ad * (1 - kalmanGain C M P * C))ᵀ = Adᵀ - Cᵀ * Matrix.lqrGain Adᵀ Cᵀ M P := by
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    transpose_kalmanGain_mul_transpose Ad C hP hM]
/-- Symmetry preservation of `kalmanRiccatiStep` when $Q_d$, $M$, and $P$ are symmetric. -/
theorem isSymm_kalmanRiccatiStep (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qd : Matrix n n ℝ} {M : Matrix p p ℝ} {P : Matrix n n ℝ}
    (hQd : Qd.IsSymm) (hM : M.IsSymm) (hP : P.IsSymm) :
    (kalmanRiccatiStep Ad C Qd M P).IsSymm := by
  rw [kalmanRiccatiStep_eq_riccatiStep_transpose]
  exact Matrix.isSymm_riccatiStep Adᵀ Cᵀ hQd hM hP
/-- Positive-semidefiniteness preservation of `kalmanRiccatiStep` when $P \succeq 0$,
$Q_d \succeq 0$, and $M \succ 0$. -/
theorem posSemidef_kalmanRiccatiStep (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qd : Matrix n n ℝ} {M : Matrix p p ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQd : Qd.PosSemidef) (hM : M.PosDef) :
    (kalmanRiccatiStep Ad C Qd M P).PosSemidef := by
  rw [kalmanRiccatiStep_eq_kalmanCovarianceStep]
  exact ProbabilityTheory.posSemidef_kalmanCovarianceStep Ad C hP hQd hM
end SingleStep

section SequentialFilter
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
/-- One-step-ahead predicted error-covariance sequence $\hat{P}_{k|k-1}$ initialized at $P_0$. -/
noncomputable def kalmanPredCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => P₀
  | k + 1 => kalmanRiccatiStep Ad C Qd M (kalmanPredCov Ad C Qd M P₀ k)
/-- Structural recursion characterization of `kalmanPredCov`. -/
theorem kalmanPredCov_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) :
    kalmanPredCov Ad C Qd M P₀ = Nat.rec P₀ fun _ Pk ↦ kalmanRiccatiStep Ad C Qd M Pk := by
  funext k; induction k with | zero => rfl | succ k ih => exact congr_arg _ ih
/-- Initial condition $\hat{P}_{0|-1} = P_0$ of `kalmanPredCov`. -/
@[simp, grind =]
theorem kalmanPredCov_zero (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) : kalmanPredCov Ad C Qd M P₀ 0 = P₀ := rfl
/-- One-step recursion
$\hat{P}_{k+1|k} = \mathrm{kalmanRiccatiStep}\,A_d\,C\,Q_d\,M\,\hat{P}_{k|k-1}$. -/
@[simp, grind =]
theorem kalmanPredCov_succ (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanPredCov Ad C Qd M P₀ (k + 1) =
      kalmanRiccatiStep Ad C Qd M (kalmanPredCov Ad C Qd M P₀ k) := rfl
/-- Exact iterate duality:
`kalmanPredCov Ad C Qd M P₀ k = Matrix.riccatiIter Adᵀ Cᵀ Qd M P₀ k`. -/
theorem kalmanPredCov_eq_riccatiIter_transpose (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qd : Matrix n n ℝ) (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanPredCov Ad C Qd M P₀ k = Matrix.riccatiIter Adᵀ Cᵀ Qd M P₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [kalmanPredCov_succ, Matrix.riccatiIter_succ, ih,
      kalmanRiccatiStep_eq_riccatiStep_transpose]
/-- Filtered error-covariance sequence $\hat{P}_{k|k} = (I_n - \hat{K}_k C) \hat{P}_{k|k-1}$. -/
noncomputable def kalmanFiltCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov C M (kalmanPredCov Ad C Qd M P₀ k)
/-- Definitional unfolding of `kalmanFiltCov`. -/
theorem kalmanFiltCov_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanFiltCov Ad C Qd M P₀ k =
      ProbabilityTheory.kalmanMeasUpdateCov C M (kalmanPredCov Ad C Qd M P₀ k) := rfl
/-- Kalman gain sequence
$\hat{K}_k = \hat{P}_{k|k-1} C^\top (C \hat{P}_{k|k-1} C^\top + M)^{-1}$. -/
noncomputable def kalmanGainSeq (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) : Matrix n p ℝ :=
  kalmanGain C M (kalmanPredCov Ad C Qd M P₀ k)
/-- Definitional unfolding of `kalmanGainSeq`. -/
theorem kalmanGainSeq_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanGainSeq Ad C Qd M P₀ k = kalmanGain C M (kalmanPredCov Ad C Qd M P₀ k) := rfl
/-- Entrywise evaluation of `kalmanGainSeq`. -/
@[simp, grind =]
theorem kalmanGainSeq_apply (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) (i : n) (j : p) :
    kalmanGainSeq Ad C Qd M P₀ k i j = kalmanGain C M (kalmanPredCov Ad C Qd M P₀ k) i j := rfl
/-- Time-update decomposition $\hat{P}_{k+1|k} = A_d \hat{P}_{k|k} A_d^\top + Q_d$. -/
theorem kalmanPredCov_succ_eq_mul_kalmanFiltCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qd : Matrix n n ℝ) (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanPredCov Ad C Qd M P₀ (k + 1) = Ad * kalmanFiltCov Ad C Qd M P₀ k * Adᵀ + Qd := by
  rw [kalmanPredCov_succ, kalmanRiccatiStep_eq_mul_kalmanMeasUpdateCov, kalmanFiltCov_def]
/-- Positive semidefiniteness of $\hat{P}_{k|k-1}$ when $P_0 \succeq 0$, $Q_d \succeq 0$,
and $M \succ 0$. -/
theorem posSemidef_kalmanPredCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qd : Matrix n n ℝ} {M : Matrix p p ℝ} {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef) (hQd : Qd.PosSemidef) (hM : M.PosDef) (k : ℕ) :
    (kalmanPredCov Ad C Qd M P₀ k).PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact posSemidef_kalmanRiccatiStep Ad C ih hQd hM
/-- Symmetry of $\hat{P}_{k|k-1}$ when $P_0$, $Q_d$, and $M$ are symmetric. -/
theorem isSymm_kalmanPredCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qd : Matrix n n ℝ} {M : Matrix p p ℝ} {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.IsSymm) (hQd : Qd.IsSymm) (hM : M.IsSymm) (k : ℕ) :
    (kalmanPredCov Ad C Qd M P₀ k).IsSymm := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact isSymm_kalmanRiccatiStep Ad C hQd hM ih
/-- Positive semidefiniteness of $\hat{P}_{k|k}$ when $P_0 \succeq 0$, $Q_d \succeq 0$,
and $M \succ 0$. -/
theorem posSemidef_kalmanFiltCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qd : Matrix n n ℝ} {M : Matrix p p ℝ} {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef) (hQd : Qd.PosSemidef) (hM : M.PosDef) (k : ℕ) :
    (kalmanFiltCov Ad C Qd M P₀ k).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanMeasUpdateCov C
    (posSemidef_kalmanPredCov Ad C hP₀ hQd hM k) hM
/-- One-step-ahead predicted state-estimate sequence $\hat{x}_{k|k-1}$ initialized at
$\hat{x}_{0|-1} = \bar{x}_0$. -/
noncomputable def kalmanPredState (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (y : ℕ → p → ℝ) : ℕ → n → ℝ
  | 0 => xBar₀
  | k + 1 =>
      let xPred := kalmanPredState Ad C Qd M P₀ xBar₀ y k
      Ad *ᵥ (xPred + kalmanGainSeq Ad C Qd M P₀ k *ᵥ (y k - C *ᵥ xPred))
/-- Structural recursion characterization of `kalmanPredState`. -/
theorem kalmanPredState_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (y : ℕ → p → ℝ) :
    kalmanPredState Ad C Qd M P₀ xBar₀ y = Nat.rec xBar₀ fun k xPred ↦
      Ad *ᵥ (xPred + kalmanGainSeq Ad C Qd M P₀ k *ᵥ (y k - C *ᵥ xPred)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [kalmanPredState, ih]
/-- Filtered state-estimate sequence
$\hat{x}_{k|k} = \hat{x}_{k|k-1} + \hat{K}_k (y[k] - C \hat{x}_{k|k-1})$. -/
noncomputable def kalmanFiltState (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) : n → ℝ :=
  let xPred := kalmanPredState Ad C Qd M P₀ xBar₀ y k
  xPred + kalmanGainSeq Ad C Qd M P₀ k *ᵥ (y k - C *ᵥ xPred)
/-- Definitional unfolding of `kalmanFiltState`. -/
theorem kalmanFiltState_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    kalmanFiltState Ad C Qd M P₀ xBar₀ y k =
      kalmanPredState Ad C Qd M P₀ xBar₀ y k +
        kalmanGainSeq Ad C Qd M P₀ k *ᵥ (y k - C *ᵥ kalmanPredState Ad C Qd M P₀ xBar₀ y k) :=
  rfl
/-- Initial condition $\hat{x}_{0|-1} = \bar{x}_0$ of `kalmanPredState`. -/
@[simp, grind =]
theorem kalmanPredState_zero (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (y : ℕ → p → ℝ) :
    kalmanPredState Ad C Qd M P₀ xBar₀ y 0 = xBar₀ := rfl
/-- Measurement-update filter equation
$\hat{x}_{k|k} = \hat{x}_{k|k-1} + \hat{K}_k (y[k] - C \hat{x}_{k|k-1})$. -/
@[simp, grind =]
theorem kalmanFiltState_apply (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    kalmanFiltState Ad C Qd M P₀ xBar₀ y k =
      kalmanPredState Ad C Qd M P₀ xBar₀ y k +
        kalmanGainSeq Ad C Qd M P₀ k *ᵥ (y k - C *ᵥ kalmanPredState Ad C Qd M P₀ xBar₀ y k) :=
  rfl
/-- Time-update filter equation $\hat{x}_{k+1|k} = A_d \hat{x}_{k|k}$. -/
@[simp, grind =]
theorem kalmanPredState_succ (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    kalmanPredState Ad C Qd M P₀ xBar₀ y (k + 1) =
      Ad *ᵥ kalmanFiltState Ad C Qd M P₀ xBar₀ y k := rfl
end SequentialFilter

/-! ### Second-order stochastic error-covariance propagation -/

section SecondOrderPropagation

section StateTrajectoryDefs
variable {n m Ω : Type*} [Fintype n] [Fintype m]

/-- Discrete-time autonomous stochastic state sequence $x[k]$ evolving via
$x[0] = x_0$ and $x[k+1] = A_d x[k] + G_d w_d[k]$. -/
def sampledStateSeq (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (wd : ℕ → Ω → m → ℝ) : ℕ → Ω → n → ℝ :=
  ProbabilityTheory.stateTrajectory (fun _ ↦ Ad) (fun _ ↦ (0 : Matrix n Unit ℝ)) (fun _ _ ↦ 0)
    (fun _ ↦ Gd) x₀ wd

/-- Definitional unfolding of `sampledStateSeq`. -/
theorem sampledStateSeq_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (wd : ℕ → Ω → m → ℝ) :
    sampledStateSeq Ad Gd x₀ wd =
      ProbabilityTheory.stateTrajectory (fun _ ↦ Ad) (fun _ ↦ (0 : Matrix n Unit ℝ)) (fun _ _ ↦ 0)
        (fun _ ↦ Gd) x₀ wd := rfl

/-- Initial state $x[0](\omega) = x_0(\omega)$ of `sampledStateSeq`. -/
@[simp, grind =]
theorem sampledStateSeq_zero (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (wd : ℕ → Ω → m → ℝ) : sampledStateSeq Ad Gd x₀ wd 0 = x₀ := rfl

/-- One-step transition $x[k+1](\omega) = A_d x[k](\omega) + G_d w_d[k](\omega)$. -/
@[simp, grind =]
theorem sampledStateSeq_succ (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (wd : ℕ → Ω → m → ℝ) (k : ℕ) (ω : Ω) :
    sampledStateSeq Ad Gd x₀ wd (k + 1) ω =
      Ad *ᵥ sampledStateSeq Ad Gd x₀ wd k ω + Gd *ᵥ wd k ω := by
  simp [sampledStateSeq]

end StateTrajectoryDefs

section ObsTrajectoryDefs
variable {n p m Ω : Type*} [Fintype n] [Fintype p] [Fintype m]

/-- Sampled observation sequence $y[k](\omega) = C x[k](\omega) + H v_d[k](\omega)$. -/
def sampledObsSeq (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) (H : Matrix p p ℝ)
    (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) : p → ℝ :=
  C *ᵥ sampledStateSeq Ad Gd x₀ wd k ω + H *ᵥ vd k ω

/-- Definitional unfolding of `sampledObsSeq`. -/
theorem sampledObsSeq_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (H : Matrix p p ℝ) (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ)
    (k : ℕ) (ω : Ω) :
    sampledObsSeq Ad Gd C H x₀ wd vd k ω =
      C *ᵥ sampledStateSeq Ad Gd x₀ wd k ω + H *ᵥ vd k ω := rfl

/-- Entrywise evaluation of `sampledObsSeq`. -/
@[simp, grind =]
theorem sampledObsSeq_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (H : Matrix p p ℝ) (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ)
    (k : ℕ) (ω : Ω) (j : p) :
    sampledObsSeq Ad Gd C H x₀ wd vd k ω j =
      (C *ᵥ sampledStateSeq Ad Gd x₀ wd k ω + H *ᵥ vd k ω) j := rfl

end ObsTrajectoryDefs

section ErrorStepHelpers
variable {n p m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype m]

private lemma pred_to_filt_error_step (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (H : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (x₀ : Ω → n → ℝ)
    (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) :
    let Qd := Gd * Gdᵀ
    let M := obsNoiseCov H
    let Kk := kalmanGainSeq Ad C Qd M P₀ k
    sampledStateSeq Ad Gd x₀ wd k ω -
        kalmanFiltState Ad C Qd M P₀ xBar₀
          (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k =
      (1 - Kk * C) *ᵥ
          (sampledStateSeq Ad Gd x₀ wd k ω -
            kalmanPredState Ad C Qd M P₀ xBar₀
              (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k) +
        (-(Kk * H)) *ᵥ vd k ω := by
  intro Qd M Kk
  set xk := sampledStateSeq Ad Gd x₀ wd k ω
  set xhat := kalmanPredState Ad C Qd M P₀ xBar₀
    (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k
  have hinn : sampledObsSeq Ad Gd C H x₀ wd vd k ω - C *ᵥ xhat =
      C *ᵥ (xk - xhat) + H *ᵥ vd k ω := by
    rw [sampledObsSeq_def, Matrix.mulVec_sub]
    abel
  rw [kalmanFiltState_def, hinn, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  abel

private lemma filt_to_pred_error_step (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (H : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (xBar₀ : n → ℝ) (x₀ : Ω → n → ℝ)
    (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) :
    let Qd := Gd * Gdᵀ
    let M := obsNoiseCov H
    sampledStateSeq Ad Gd x₀ wd (k + 1) ω -
        kalmanPredState Ad C Qd M P₀ xBar₀
          (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) (k + 1) =
      Ad *ᵥ (sampledStateSeq Ad Gd x₀ wd k ω -
          kalmanFiltState Ad C Qd M P₀ xBar₀
            (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k) +
        Gd *ᵥ wd k ω := by
  intro Qd M
  rw [sampledStateSeq_succ, kalmanPredState_succ, Matrix.mulVec_sub]; abel

end ErrorStepHelpers

section ErrorMoments
variable {n p m Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [Fintype m] [DecidableEq m] [MeasurableSpace Ω]

private theorem kalman_error_propagation_aux {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) {H : Matrix p p ℝ}
    {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ) {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ}
    {vd : ℕ → Ω → p → ℝ} (hP₀ : P₀.PosSemidef) (hH : H.det ≠ 0)
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    let Qd := Gd * Gdᵀ
    let M := obsNoiseCov H
    let ePred : Ω → n → ℝ := fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
      kalmanPredState Ad C Qd M P₀ xBar₀ (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k
    (∀ i, MemLp (fun ω ↦ ePred ω i) 2 P) ∧
      ProbabilityTheory.vecMean P ePred = 0 ∧
      ProbabilityTheory.vecCov P ePred = kalmanPredCov Ad C Qd M P₀ k ∧
      (∀ j, k ≤ j → ProbabilityTheory.IsVecUncorrelated P ePred (wd j)) ∧
      (∀ j, k ≤ j → ProbabilityTheory.IsVecUncorrelated P ePred (vd j)) := by
  intro Qd M
  have hQd : Qd.PosSemidef := by
    simpa only [Qd, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Gd
  have hM := posDef_obsNoiseCov_of_det_ne_zero hH
  rcases hSO with ⟨hx₀_lp, hwd_lp, hvd_lp, hx₀_mean, hwd_mean, hvd_mean, hx₀_cov, hwd_cov,
    hvd_cov, hx₀_wd, hx₀_vd, hwd_vd, hwd_wd, hvd_vd⟩
  induction k with
  | zero =>
    let e0 : Ω → n → ℝ := fun ω ↦ x₀ ω - xBar₀
    have he0_lp : ∀ i, MemLp (fun ω ↦ e0 ω i) 2 P := fun i ↦ (hx₀_lp i).sub (memLp_const _)
    have he0_mean : ProbabilityTheory.vecMean P e0 = 0 := by
      have hsub := ProbabilityTheory.vecMean_sub (fun i ↦ (hx₀_lp i).integrable one_le_two)
        (fun _ ↦ integrable_const _) (Y := fun _ ↦ xBar₀)
      simpa [e0, hx₀_mean, ProbabilityTheory.vecMean_const] using hsub
    have he0_cov : ProbabilityTheory.vecCov P e0 = P₀ := by
      rw [ProbabilityTheory.vecCov_sub_const (fun i ↦ (hx₀_lp i).integrable one_le_two), hx₀_cov]
    refine ⟨he0_lp, he0_mean, he0_cov, fun j _ ↦ ?_, fun j _ ↦ ?_⟩
    · exact ProbabilityTheory.isVecUncorrelated_sub_left hx₀_lp (fun _ ↦ memLp_const _)
        (hwd_lp j) (hx₀_wd j) (ProbabilityTheory.isVecUncorrelated_const_left _ _)
    · exact ProbabilityTheory.isVecUncorrelated_sub_left hx₀_lp (fun _ ↦ memLp_const _)
        (hvd_lp j) (hx₀_vd j) (ProbabilityTheory.isVecUncorrelated_const_left _ _)
  | succ k ih =>
    rcases ih with ⟨he_lp, he_mean, he_cov, he_wd, he_vd⟩
    let ePred_k : Ω → n → ℝ := fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
      kalmanPredState Ad C Qd M P₀ xBar₀ (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k
    let eFilt_k : Ω → n → ℝ := fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
      kalmanFiltState Ad C Qd M P₀ xBar₀ (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k
    let Kk := kalmanGainSeq Ad C Qd M P₀ k
    let A_upd := (1 : Matrix n n ℝ) - Kk * C
    let B_upd := -(Kk * H)
    have hstep_f : eFilt_k = fun ω ↦ A_upd *ᵥ ePred_k ω + B_upd *ᵥ vd k ω :=
      funext (pred_to_filt_error_step Ad Gd C H P₀ xBar₀ x₀ wd vd k)
    have hA_lp := ProbabilityTheory.memLp_mulVec A_upd he_lp
    have hB_lp := ProbabilityTheory.memLp_mulVec B_upd (hvd_lp k)
    have heF_lp : ∀ i, MemLp (fun ω ↦ eFilt_k ω i) 2 P := by
      rw [hstep_f]; exact fun i ↦ (hA_lp i).add (hB_lp i)
    have hAB_unc := ProbabilityTheory.isVecUncorrelated_mulVec_right hA_lp (hvd_lp k)
      (ProbabilityTheory.isVecUncorrelated_mulVec_left he_lp (hvd_lp k)
        (he_vd k le_rfl) A_upd) B_upd
    have heF_mean : ProbabilityTheory.vecMean P eFilt_k = 0 := by
      rw [hstep_f, ProbabilityTheory.vecMean_add (fun i ↦ (hA_lp i).integrable one_le_two)
        (fun i ↦ (hB_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec A_upd (fun i ↦ (he_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec B_upd (fun i ↦ (hvd_lp k i).integrable one_le_two),
        he_mean, hvd_mean k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have heF_cov : ProbabilityTheory.vecCov P eFilt_k = kalmanFiltCov Ad C Qd M P₀ k := by
      rw [hstep_f, ProbabilityTheory.vecCov_add_of_isVecUncorrelated hA_lp hB_lp hAB_unc,
        ProbabilityTheory.vecCov_mulVec A_upd he_lp,
        ProbabilityTheory.vecCov_mulVec B_upd (hvd_lp k), he_cov, hvd_cov k, Matrix.mul_one]
      have hB_eq : B_upd * B_updᵀ = Kk * M * Kkᵀ := by
        dsimp only [B_upd, M]
        rw [obsNoiseCov_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hB_eq, kalmanFiltCov_def,
        ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph C
          (posSemidef_kalmanPredCov Ad C hP₀ hQd hM k) hM]
      rfl
    have heF_wd : ∀ j, k ≤ j →
        ProbabilityTheory.IsVecUncorrelated P eFilt_k (wd j) := fun j hkj ↦ by
      rw [hstep_f]
      exact ProbabilityTheory.isVecUncorrelated_add_left hA_lp hB_lp (hwd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left he_lp (hwd_lp j) (he_wd j hkj) A_upd)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hvd_lp k) (hwd_lp j)
          (hwd_vd j k).symm B_upd)
    have heF_vd : ∀ j, k + 1 ≤ j →
        ProbabilityTheory.IsVecUncorrelated P eFilt_k (vd j) := fun j hkj ↦ by
      rw [hstep_f]
      exact ProbabilityTheory.isVecUncorrelated_add_left hA_lp hB_lp (hvd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left he_lp (hvd_lp j)
          (he_vd j (Nat.le_of_succ_le hkj)) A_upd)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hvd_lp k) (hvd_lp j)
          (hvd_vd k j (by omega)) B_upd)
    let ePred_succ : Ω → n → ℝ := fun ω ↦ sampledStateSeq Ad Gd x₀ wd (k + 1) ω -
      kalmanPredState Ad C Qd M P₀ xBar₀ (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) (k + 1)
    have hstep_p : ePred_succ = fun ω ↦ Ad *ᵥ eFilt_k ω + Gd *ᵥ wd k ω :=
      funext (filt_to_pred_error_step Ad Gd C H P₀ xBar₀ x₀ wd vd k)
    have hAd_lp := ProbabilityTheory.memLp_mulVec Ad heF_lp
    have hGd_lp := ProbabilityTheory.memLp_mulVec Gd (hwd_lp k)
    have heP_lp : ∀ i, MemLp (fun ω ↦ ePred_succ ω i) 2 P := by
      rw [hstep_p]; exact fun i ↦ (hAd_lp i).add (hGd_lp i)
    have hAdGd_unc := ProbabilityTheory.isVecUncorrelated_mulVec_right hAd_lp (hwd_lp k)
      (ProbabilityTheory.isVecUncorrelated_mulVec_left heF_lp (hwd_lp k) (heF_wd k le_rfl) Ad) Gd
    have heP_mean : ProbabilityTheory.vecMean P ePred_succ = 0 := by
      rw [hstep_p, ProbabilityTheory.vecMean_add (fun i ↦ (hAd_lp i).integrable one_le_two)
        (fun i ↦ (hGd_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec Ad (fun i ↦ (heF_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec Gd (fun i ↦ (hwd_lp k i).integrable one_le_two),
        heF_mean, hwd_mean k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have heP_cov : ProbabilityTheory.vecCov P ePred_succ = kalmanPredCov Ad C Qd M P₀ (k + 1) := by
      rw [hstep_p, ProbabilityTheory.vecCov_add_of_isVecUncorrelated hAd_lp hGd_lp hAdGd_unc,
        ProbabilityTheory.vecCov_mulVec Ad heF_lp,
        ProbabilityTheory.vecCov_mulVec Gd (hwd_lp k), heF_cov, hwd_cov k, Matrix.mul_one,
        kalmanPredCov_succ_eq_mul_kalmanFiltCov]
    refine ⟨heP_lp, heP_mean, heP_cov, fun j hkj ↦ ?_, fun j hkj ↦ ?_⟩
    · change ProbabilityTheory.IsVecUncorrelated P ePred_succ (wd j)
      rw [hstep_p]
      exact ProbabilityTheory.isVecUncorrelated_add_left hAd_lp hGd_lp (hwd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left heF_lp (hwd_lp j)
          (heF_wd j (Nat.le_of_succ_le hkj)) Ad)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hwd_lp k) (hwd_lp j)
          (hwd_wd k j (by omega)) Gd)
    · change ProbabilityTheory.IsVecUncorrelated P ePred_succ (vd j)
      rw [hstep_p]
      exact ProbabilityTheory.isVecUncorrelated_add_left hAd_lp hGd_lp (hvd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left heF_lp (hvd_lp j) (heF_vd j hkj) Ad)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hwd_lp k) (hvd_lp j) (hwd_vd k j) Gd)

/-- Along any second-order white-noise realization `(x₀, wd, vd)`, the one-step prediction error
$x[k] - \hat{x}_{k|k-1}$ has zero mean for every $k \in \mathbb{N}$. -/
theorem vecMean_sub_kalmanPredState_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) {H : Matrix p p ℝ}
    {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ) {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ}
    {vd : ℕ → Ω → p → ℝ} (hP₀ : P₀.PosSemidef) (hH : H.det ≠ 0)
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    ProbabilityTheory.vecMean P
      (fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
        kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
          (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k) = 0 :=
  (kalman_error_propagation_aux Ad Gd C xBar₀ hP₀ hH hSO k).2.1

/-- **Exact second-order prediction error-covariance identity**: along any second-order white-noise
realization `(x₀, wd, vd)` with $P_0 \succeq 0$ and $\det H \ne 0$, the covariance matrix
`ProbabilityTheory.vecCov` of $x[k] - \hat{x}_{k|k-1}$ equals `kalmanPredCov` at every step $k$. -/
theorem vecCov_sub_kalmanPredState_eq_kalmanPredCov {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) {H : Matrix p p ℝ}
    {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ) {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ}
    {vd : ℕ → Ω → p → ℝ} (hP₀ : P₀.PosSemidef) (hH : H.det ≠ 0)
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    ProbabilityTheory.vecCov P
      (fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
        kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
          (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k) =
      kalmanPredCov Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ k :=
  (kalman_error_propagation_aux Ad Gd C xBar₀ hP₀ hH hSO k).2.2.1

/-- Entrywise outer-product expectation identity
$\mathbb{E}[(x[k] - \hat{x}_{k|k-1})(x[k] - \hat{x}_{k|k-1})^\top]_{i, j}
  = (\hat{P}_{k|k-1})_{i, j}$
along any second-order white-noise realization. -/
theorem integral_sub_kalmanPredState_mul_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) {H : Matrix p p ℝ}
    {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ) {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ}
    {vd : ℕ → Ω → p → ℝ} (hP₀ : P₀.PosSemidef) (hH : H.det ≠ 0)
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd)
    (k : ℕ) (i j : n) :
    (∫ ω, (sampledStateSeq Ad Gd x₀ wd k ω i -
        kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
          (fun l ↦ sampledObsSeq Ad Gd C H x₀ wd vd l ω) k i) *
      (sampledStateSeq Ad Gd x₀ wd k ω j -
        kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
          (fun l ↦ sampledObsSeq Ad Gd C H x₀ wd vd l ω) k j) ∂P) =
      kalmanPredCov Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ k i j := by
  obtain ⟨he_lp, he_mean, he_cov, _, _⟩ :=
    kalman_error_propagation_aux Ad Gd C xBar₀ hP₀ hH hSO k
  let e : Ω → n → ℝ := fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
    kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
      (fun l ↦ sampledObsSeq Ad Gd C H x₀ wd vd l ω) k
  have hcov_ij := congr_fun (congr_fun he_cov i) j
  rw [ProbabilityTheory.vecCov_apply, ProbabilityTheory.covariance_eq_sub (he_lp i) (he_lp j)]
    at hcov_ij
  have hmi : (∫ ω, e ω i ∂P) = 0 := by
    change (∫ ω, (fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
      kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
        (fun l ↦ sampledObsSeq Ad Gd C H x₀ wd vd l ω) k) ω i ∂P) = 0
    simpa [ProbabilityTheory.vecMean_apply] using congr_fun he_mean i
  have hmj : (∫ ω, e ω j ∂P) = 0 := by
    change (∫ ω, (fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
      kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
        (fun l ↦ sampledObsSeq Ad Gd C H x₀ wd vd l ω) k) ω j ∂P) = 0
    simpa [ProbabilityTheory.vecMean_apply] using congr_fun he_mean j
  rwa [hmi, hmj, zero_mul, sub_zero] at hcov_ij

/-- Mean-square one-step prediction error identity
$\mathbb{E}[\|x[k] - \hat{x}_{k|k-1}\|_2^2] = \mathrm{tr}(\hat{P}_{k|k-1})$ along any second-order
white-noise realization. -/
theorem integral_dotProduct_sub_kalmanPredState_eq_trace {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) {H : Matrix p p ℝ}
    {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ) {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ}
    {vd : ℕ → Ω → p → ℝ} (hP₀ : P₀.PosSemidef) (hH : H.det ≠ 0)
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    (∫ ω,
      (sampledStateSeq Ad Gd x₀ wd k ω -
          kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
            (fun l ↦ sampledObsSeq Ad Gd C H x₀ wd vd l ω) k) ⬝ᵥ
        (sampledStateSeq Ad Gd x₀ wd k ω -
          kalmanPredState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
            (fun l ↦ sampledObsSeq Ad Gd C H x₀ wd vd l ω) k) ∂P) =
      (kalmanPredCov Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ k).trace := by
  obtain ⟨he_lp, he_mean, he_cov, _, _⟩ :=
    kalman_error_propagation_aux Ad Gd C xBar₀ hP₀ hH hSO k
  rw [ProbabilityTheory.integral_dotProduct_self_eq_vecMean_add_trace_vecCov he_lp,
    he_mean, he_cov, zero_dotProduct, zero_add]

/-- Along any second-order white-noise realization `(x₀, wd, vd)`, `ProbabilityTheory.vecCov` of
the filtered error $x[k] - \hat{x}_{k|k}$ equals `kalmanFiltCov` at every step $k$. -/
theorem vecCov_sub_kalmanFiltState_eq_kalmanFiltCov {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) {H : Matrix p p ℝ}
    {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ) {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ}
    {vd : ℕ → Ω → p → ℝ} (hP₀ : P₀.PosSemidef) (hH : H.det ≠ 0)
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    ProbabilityTheory.vecCov P
      (fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
        kalmanFiltState Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ xBar₀
          (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k) =
      kalmanFiltCov Ad C (Gd * Gdᵀ) (obsNoiseCov H) P₀ k := by
  obtain ⟨he_lp, _, he_cov, _, he_vd⟩ :=
    kalman_error_propagation_aux Ad Gd C xBar₀ hP₀ hH hSO k
  have hvd_lp := hSO.2.2.1 k
  have hvd_cov := hSO.2.2.2.2.2.2.2.2.1 k
  let Qd := Gd * Gdᵀ; let M := obsNoiseCov H
  let Kk := kalmanGainSeq Ad C Qd M P₀ k
  let A_upd := (1 : Matrix n n ℝ) - Kk * C; let B_upd := -(Kk * H)
  let ePred : Ω → n → ℝ := fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
    kalmanPredState Ad C Qd M P₀ xBar₀ (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k
  have hstep : (fun ω ↦ sampledStateSeq Ad Gd x₀ wd k ω -
      kalmanFiltState Ad C Qd M P₀ xBar₀ (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k) =
      fun ω ↦ A_upd *ᵥ ePred ω + B_upd *ᵥ vd k ω :=
    funext (pred_to_filt_error_step Ad Gd C H P₀ xBar₀ x₀ wd vd k)
  have hA_lp := ProbabilityTheory.memLp_mulVec A_upd he_lp
  have hB_lp := ProbabilityTheory.memLp_mulVec B_upd hvd_lp
  have hunc := ProbabilityTheory.isVecUncorrelated_mulVec_right hA_lp hvd_lp
    (ProbabilityTheory.isVecUncorrelated_mulVec_left he_lp hvd_lp (he_vd k le_rfl) A_upd) B_upd
  have hQd : Qd.PosSemidef := by
    simpa only [Qd, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Gd
  have hM := posDef_obsNoiseCov_of_det_ne_zero hH
  rw [hstep, ProbabilityTheory.vecCov_add_of_isVecUncorrelated hA_lp hB_lp hunc,
    ProbabilityTheory.vecCov_mulVec A_upd he_lp, ProbabilityTheory.vecCov_mulVec B_upd hvd_lp,
    he_cov, hvd_cov, Matrix.mul_one]
  have hB_eq : B_upd * B_updᵀ = Kk * M * Kkᵀ := by
    dsimp only [B_upd, M]
    rw [obsNoiseCov_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  change A_upd * kalmanPredCov Ad C Qd M P₀ k * A_updᵀ + B_upd * B_updᵀ =
    kalmanFiltCov Ad C Qd M P₀ k
  rw [hB_eq, kalmanFiltCov_def,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph C
      (posSemidef_kalmanPredCov Ad C hP₀ hQd hM k) hM]
  rfl

end ErrorMoments

end SecondOrderPropagation

/-! ### Characteristic-polynomial root characterization of Schur stability -/

section SchurRoots
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix $B \in M_n(\mathbb{R})$ is Schur stable (`Matrix.IsSchurStable`) if and
only if every complex root $\mu$ of its characteristic polynomial satisfies $|\mu| < 1$. -/
theorem isSchurStable_iff_roots_charpoly_norm_lt_one (B : Matrix n n ℝ) :
    B.IsSchurStable ↔ ∀ μ ∈ (B.map (algebraMap ℝ ℂ)).charpoly.roots, ‖μ‖ < 1 := by
  let Bℂ : Matrix n n ℂ := B.map (algebraMap ℝ ℂ)
  have hmem_iff : ∀ μ : ℂ, μ ∈ Bℂ.charpoly.roots ↔ μ ∈ spectrum ℂ (B.map Complex.ofRealHom) := by
    intro μ
    rw [Polynomial.mem_roots Bℂ.charpoly_monic.ne_zero, Polynomial.IsRoot.def,
      Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    change ((Matrix.scalar n μ - Bℂ) *ᵥ v = 0) ↔ ((B.map Complex.ofRealHom) *ᵥ v = μ • v)
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, funext_iff,
      Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Bℂ,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, eq_comm]
    rfl
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  exact forall_congr' fun μ ↦ imp_congr_left (hmem_iff μ).symm

end SchurRoots

end KalmanRecursion

/-! ### 3. Steady-State Kalman DARE Uniqueness, Schur Stability, and Global Convergence -/

section SteadyStateStability

section PrivateLoewnerHelpers

private lemma exists_pos_posSemidef_sub_smul_one {p : Type*} [Finite p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (M - μ • (1 : Matrix p p ℝ)).PosSemidef := by
  have := Fintype.ofFinite p
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ M) continuous_const fun _ ↦ hM
  refine ⟨μ, hμ, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hM.isHermitian.isSymm.sub (Matrix.isSymm_one.smul μ)))
    fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ p)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    sub_nonneg] using hlo

private lemma posSemidef_quad_two_nonneg {n : Type*} [Finite n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (i j : n) :
    0 ≤ S i i + 2 * S i j + S j j := by
  classical
  have := Fintype.ofFinite n
  have hsymm : S j i = S i j := by simpa using (hS.isHermitian.apply j i).symm
  let v : n → ℝ := Pi.single i 1 + Pi.single j 1
  have hv : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by simpa [star_trivial] using hS.dotProduct_mulVec_nonneg v
  have hexp : v ⬝ᵥ (S *ᵥ v) = (S i i + S i j) + (S j i + S j j) := by
    simp only [v, Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, single_dotProduct, Matrix.col_apply]
    ring
  rw [hexp, hsymm] at hv
  linarith

private lemma tendsto_of_loewner_sandwich {n : Type*} [Finite n]
    {A B C : ℕ → Matrix n n ℝ} {L : Matrix n n ℝ}
    (hBA : ∀ k, (B k - A k).PosSemidef) (hCB : ∀ k, (C k - B k).PosSemidef)
    (hA : Tendsto A atTop (𝓝 L)) (hC : Tendsto C atTop (𝓝 L)) :
    Tendsto B atTop (𝓝 L) := by
  classical
  have hA_ent : ∀ i j, Tendsto (fun k ↦ A k i j) atTop (𝓝 (L i j)) := fun i j ↦
    (by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M i j).tendsto L |>.comp hA
  have hC_ent : ∀ i j, Tendsto (fun k ↦ C k i j) atTop (𝓝 (L i j)) := fun i j ↦
    (by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M i j).tendsto L |>.comp hC
  have hdiag : ∀ i, Tendsto (fun k ↦ B k i i) atTop (𝓝 (L i i)) := fun i ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hA_ent i i) (hC_ent i i)
      (fun k ↦ sub_nonneg.mp (hBA k).diag_nonneg)
      (fun k ↦ sub_nonneg.mp (hCB k).diag_nonneg)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hq_lim : Tendsto (fun k ↦ B k i i + 2 * B k i j + B k j j)
      atTop (𝓝 (L i i + 2 * L i j + L j j)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (((hA_ent i i).add ((hA_ent i j).const_mul 2)).add (hA_ent j j))
      (((hC_ent i i).add ((hC_ent i j).const_mul 2)).add (hC_ent j j))
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have hq := posSemidef_quad_two_nonneg (hBA k) i j
      simp only [Matrix.sub_apply] at hq; linarith
    · have hq := posSemidef_quad_two_nonneg (hCB k) i j
      simp only [Matrix.sub_apply] at hq; linarith
  have hcomb := (((hq_lim.sub (hdiag i)).sub (hdiag j)).div_const 2)
  have hlim_eq : (L i i + 2 * L i j + L j j - L i i - L j j) / 2 = L i j := by ring
  rw [hlim_eq] at hcomb
  exact hcomb.congr fun k ↦ by ring

private lemma suboptimal_kalmanRiccatiStep_upper {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    {M : Matrix p p ℝ} {X : Matrix n n ℝ} (hX : X.PosSemidef) (hM : M.PosDef)
    (L : Matrix n p ℝ) :
    ((Ad * (1 - L * C)) * X * (Ad * (1 - L * C))ᵀ + (Ad * (L * M * Lᵀ) * Adᵀ + Qd) -
      kalmanRiccatiStep Ad C Qd M X).PosSemidef := by
  have hj := ProbabilityTheory.joseph_completion_of_squares C hX hM L
  have hconj := congr_arg (fun Z ↦ Ad * Z * Adᵀ + Qd) hj
  set Δ := L - ProbabilityTheory.kalmanFilterGain C M X
  set S := ProbabilityTheory.kalmanInnovCov C M X
  have hLHS : Ad * ((1 - L * C) * X * (1 - L * C)ᵀ + L * M * Lᵀ) * Adᵀ + Qd =
      (Ad * (1 - L * C)) * X * (Ad * (1 - L * C))ᵀ + (Ad * (L * M * Lᵀ) * Adᵀ + Qd) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul Ad (1 - L * C)]
    simp only [Matrix.mul_assoc, add_assoc]
  have hRHS : Ad * (ProbabilityTheory.kalmanMeasUpdateCov C M X + Δ * S * Δᵀ) * Adᵀ + Qd =
      kalmanRiccatiStep Ad C Qd M X + (Ad * Δ) * S * (Ad * Δ)ᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, add_right_comm,
      ← kalmanRiccatiStep_eq_mul_kalmanMeasUpdateCov, Matrix.transpose_mul Ad Δ]
    simp only [Matrix.mul_assoc]
  rw [hLHS, hRHS] at hconj
  have hdiff : (Ad * (1 - L * C)) * X * (Ad * (1 - L * C))ᵀ + (Ad * (L * M * Lᵀ) * Adᵀ + Qd) -
      kalmanRiccatiStep Ad C Qd M X = (Ad * Δ) * S * (Ad * Δ)ᵀ :=
    sub_eq_of_eq_add' hconj
  rw [hdiff]
  exact (ProbabilityTheory.posDef_kalmanInnovCov C hX hM).posSemidef.mul_mul_conjTranspose_same
    (Ad * Δ)

private lemma closedLoop_lyapunov_of_fixedPoint {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    {M : Matrix p p ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hM : M.PosDef)
    (hfp : kalmanRiccatiStep Ad C Qd M P = P) :
    let K := kalmanGain C M P
    let F := Ad * (1 - K * C)
    F * P * Fᵀ + (Ad * (K * M * Kᵀ) * Adᵀ + Qd) = P := by
  intro K F
  have hj := ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph C hP hM
  have hconj := congr_arg (fun Z ↦ Ad * Z * Adᵀ + Qd) hj
  rw [← kalmanRiccatiStep_eq_mul_kalmanMeasUpdateCov, hfp, Matrix.mul_add, Matrix.add_mul,
    add_assoc] at hconj
  simp only [K, F, kalmanGain_eq_kalmanFilterGain, Matrix.transpose_mul, Matrix.mul_assoc]
    at hconj ⊢
  exact hconj.symm

end PrivateLoewnerHelpers

section SteadyStateDefs
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Steady-state predicted error covariance $\hat{P}$, defined as the Loewner monotone limit of
zero-initialized Kalman Riccati iterates `kalmanPredCov Ad C Qd M 0`. -/
noncomputable def kalmanSteadyStateCov (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) : Matrix n n ℝ :=
  Matrix.loewnerLim (kalmanPredCov Ad C Qd M 0)

/-- Definitional unfolding of `kalmanSteadyStateCov`. -/
theorem kalmanSteadyStateCov_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) :
    kalmanSteadyStateCov Ad C Qd M = Matrix.loewnerLim (kalmanPredCov Ad C Qd M 0) := rfl

/-- Identification of `kalmanSteadyStateCov` with `Matrix.loewnerLim` of dual zero-initialized
LQR value iteration. -/
theorem kalmanSteadyStateCov_eq_loewnerLim_riccatiIter (Ad : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qd : Matrix n n ℝ) (M : Matrix p p ℝ) :
    kalmanSteadyStateCov Ad C Qd M = Matrix.loewnerLim (Matrix.riccatiIter Adᵀ Cᵀ Qd M 0) := by
  rw [kalmanSteadyStateCov_def]
  exact congr_arg Matrix.loewnerLim (funext (kalmanPredCov_eq_riccatiIter_transpose Ad C Qd M 0))

/-- Steady-state Kalman gain $\hat{K} = \hat{P} C^\top (C \hat{P} C^\top + M)^{-1}$. -/
noncomputable def kalmanSteadyStateGain (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) : Matrix n p ℝ :=
  kalmanGain C M (kalmanSteadyStateCov Ad C Qd M)

/-- Definitional unfolding of `kalmanSteadyStateGain`. -/
theorem kalmanSteadyStateGain_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) :
    kalmanSteadyStateGain Ad C Qd M = kalmanGain C M (kalmanSteadyStateCov Ad C Qd M) := rfl

/-- Entrywise evaluation of `kalmanSteadyStateGain`. -/
@[simp, grind =]
theorem kalmanSteadyStateGain_apply (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (Qd : Matrix n n ℝ)
    (M : Matrix p p ℝ) (i : n) (j : p) :
    kalmanSteadyStateGain Ad C Qd M i j =
      kalmanGain C M (kalmanSteadyStateCov Ad C Qd M) i j := rfl

end SteadyStateDefs

section GeneralRectangularDARE
variable {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype m]

/-- Under reachability of $(A_d, G_d)$ and $M \succ 0$, **every** positive-semidefinite fixed point
$P$ of the Kalman algebraic Riccati equation is positive definite, renders
$A_d (I_n - K(C, M, P) C)$ Schur stable, and solves
`Matrix.IsStabilizingDARE Adᵀ Cᵀ (Gd * Gdᵀ) M P`. -/
theorem posDef_and_isSchurStable_of_posSemidef_kalmanDARE {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {P : Matrix n n ℝ}
    (hReach : Matrix.IsControllable Ad Gd) (hM : M.PosDef) (hP : P.PosSemidef)
    (hfp : kalmanRiccatiStep Ad C (Gd * Gdᵀ) M P = P) :
    P.PosDef ∧ (Ad * (1 - kalmanGain C M P * C)).IsSchurStable ∧
      Matrix.IsStabilizingDARE Adᵀ Cᵀ (Gd * Gdᵀ) M P := by
  have hQ : (Gd * Gdᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Gd
  have hdare : Matrix.riccatiStep Adᵀ Cᵀ (Gd * Gdᵀ) M P = P := by
    rwa [← kalmanRiccatiStep_eq_riccatiStep_transpose]
  let L := Matrix.lqrGain Adᵀ Cᵀ M P
  let Astar := Adᵀ - Cᵀ * L
  have hstein := Matrix.steinLinearMap_of_dare hQ hM hP hdare
  obtain ⟨μ, hμ_pos, hMμ⟩ := exists_pos_posSemidef_sub_smul_one hM
  have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  let D : Matrix (m ⊕ p) n ℝ := Matrix.fromRows Gdᵀ (√μ • L)
  have hDTD : Dᵀ * D = Gd * Gdᵀ + μ • (Lᵀ * L) := by
    dsimp only [D]
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hμ_pos.le]
  have hsteinD : (Matrix.steinLinearMap Astar P - Dᵀ * D).PosSemidef := by
    have hdiff : Matrix.steinLinearMap Astar P - Dᵀ * D = Lᵀ * (M - μ • 1) * L := by
      rw [hstein, hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]
      abel
    rw [hdiff, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hMμ.conjTranspose_mul_mul_same L
  have hobs_dual : Matrix.IsObservable Adᵀ Gdᵀ :=
    Matrix.isControllable_iff_isObservable_transpose.mp hReach
  have hobsD : Matrix.IsObservable Astar D := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have hGK : ∀ k : ℕ, Gdᵀ *ᵥ ((Astar ^ k) *ᵥ x) = 0 ∧ L *ᵥ ((Astar ^ k) *ᵥ x) = 0 := fun k ↦ by
      have hDk : D *ᵥ ((Astar ^ k) *ᵥ x) = 0 := by simpa only [Matrix.mulVec_mulVec] using hx k
      dsimp only [D] at hDk
      rw [Matrix.fromRows_mulVec] at hDk
      have hinl : Gdᵀ *ᵥ ((Astar ^ k) *ᵥ x) = 0 :=
        funext fun i ↦ by simpa using congr_fun hDk (Sum.inl i)
      have hinr : (√μ • L) *ᵥ ((Astar ^ k) *ᵥ x) = 0 :=
        funext fun j ↦ by simpa using congr_fun hDk (Sum.inr j)
      rw [Matrix.smul_mulVec] at hinr
      exact ⟨hinl, (smul_eq_zero.mp hinr).resolve_left hsqrt_ne⟩
    have hpow_eq : ∀ k : ℕ, (Astar ^ k) *ᵥ x = (Adᵀ ^ k) *ᵥ x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        have hstep : Astar *ᵥ ((Astar ^ k) *ᵥ x) = Adᵀ *ᵥ ((Astar ^ k) *ᵥ x) := by
          dsimp only [Astar]
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, (hGK k).2, Matrix.mulVec_zero, sub_zero]
        rw [hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
    refine Matrix.isObservable_iff_forall_eq_zero.mp hobs_dual x fun k ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← hpow_eq k]
    exact (hGK k).1
  have hAstar_stab := Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hP hsteinD hobsD.isDetectable
  have hP_pos := Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable
    hAstar_stab hP hsteinD hobsD
  have hF_stab : (Ad * (1 - kalmanGain C M P * C)).IsSchurStable := by
    rw [← Matrix.isSchurStable_transpose_iff,
      transpose_closedLoop_kalmanGain Ad C hP.isHermitian.isSymm hM.isHermitian.isSymm]
    exact hAstar_stab
  exact ⟨hP_pos, hF_stab, Matrix.isStabilizingDARE_iff.mpr ⟨hP, hdare, hAstar_stab⟩⟩

/-- When $(A_d, G_d)$ is reachable, $(A_d, C)$ is observable, and $M \succ 0$,
`kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M` solves the dual stabilizing DARE. -/
theorem isStabilizingDARE_kalmanSteadyStateCov {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} (hReach : Matrix.IsControllable Ad Gd)
    (hObs : Matrix.IsObservable Ad C) (hM : M.PosDef) :
    Matrix.IsStabilizingDARE Adᵀ Cᵀ (Gd * Gdᵀ) M (kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M) := by
  have hstab_dual := (Matrix.isObservable_iff_isControllable_transpose.mp hObs).isStabilizable
  have hdet_dual := (Matrix.isControllable_iff_isObservable_transpose.mp hReach).isDetectable
  have hQ_eq : (Gdᵀ)ᵀ * Gdᵀ = Gd * Gdᵀ := by rw [Matrix.transpose_transpose]
  rw [kalmanSteadyStateCov_eq_loewnerLim_riccatiIter, ← hQ_eq]
  exact Matrix.isStabilizingDARE_loewnerLim_riccatiIter hM hstab_dual hdet_dual

/-- Fixed-point equation for `kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M`. -/
theorem kalmanRiccatiStep_kalmanSteadyStateCov {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} (hReach : Matrix.IsControllable Ad Gd)
    (hObs : Matrix.IsObservable Ad C) (hM : M.PosDef) :
    kalmanRiccatiStep Ad C (Gd * Gdᵀ) M (kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M) =
      kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M := by
  rw [kalmanRiccatiStep_eq_riccatiStep_transpose]
  exact (Matrix.isStabilizingDARE_iff.mp
    (isStabilizingDARE_kalmanSteadyStateCov hReach hObs hM)).2.1

/-- Positive definiteness of `kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M`. -/
theorem posDef_kalmanSteadyStateCov {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} (hReach : Matrix.IsControllable Ad Gd)
    (hObs : Matrix.IsObservable Ad C) (hM : M.PosDef) :
    (kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M).PosDef :=
  (posDef_and_isSchurStable_of_posSemidef_kalmanDARE hReach hM
    (Matrix.isStabilizingDARE_iff.mp (isStabilizingDARE_kalmanSteadyStateCov hReach hObs hM)).1
    (kalmanRiccatiStep_kalmanSteadyStateCov hReach hObs hM)).1

/-- Steady-state closed-loop Schur stability of $A_d (I_n - \hat{K} C)$. -/
theorem isSchurStable_kalmanSteadyState {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} (hReach : Matrix.IsControllable Ad Gd)
    (hObs : Matrix.IsObservable Ad C) (hM : M.PosDef) :
    (Ad * (1 - kalmanSteadyStateGain Ad C (Gd * Gdᵀ) M * C)).IsSchurStable :=
  (posDef_and_isSchurStable_of_posSemidef_kalmanDARE hReach hM
    (Matrix.isStabilizingDARE_iff.mp (isStabilizingDARE_kalmanSteadyStateCov hReach hObs hM)).1
    (kalmanRiccatiStep_kalmanSteadyStateCov hReach hObs hM)).2.1

/-- Any positive-semidefinite solution $P$ of the Kalman algebraic Riccati equation coincides with
`kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M`. -/
theorem eq_kalmanSteadyStateCov_of_posSemidef_fixedPoint {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {P : Matrix n n ℝ}
    (hReach : Matrix.IsControllable Ad Gd) (hObs : Matrix.IsObservable Ad C) (hM : M.PosDef)
    (hP : P.PosSemidef) (hfp : kalmanRiccatiStep Ad C (Gd * Gdᵀ) M P = P) :
    P = kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M := by
  have hQ : (Gd * Gdᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Gd
  exact Matrix.eq_of_isStabilizingDARE hQ hM
    (posDef_and_isSchurStable_of_posSemidef_kalmanDARE hReach hM hP hfp).2.2
    (isStabilizingDARE_kalmanSteadyStateCov hReach hObs hM)

/-- **Existence and uniqueness of positive-semidefinite Kalman DARE solutions**. -/
theorem existsUnique_posSemidef_kalmanDARE {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} (hReach : Matrix.IsControllable Ad Gd)
    (hObs : Matrix.IsObservable Ad C) (hM : M.PosDef) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ kalmanRiccatiStep Ad C (Gd * Gdᵀ) M P = P :=
  ⟨kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M,
    ⟨(posDef_kalmanSteadyStateCov hReach hObs hM).posSemidef,
      kalmanRiccatiStep_kalmanSteadyStateCov hReach hObs hM⟩,
    fun _ ⟨hP, hfp⟩ ↦ eq_kalmanSteadyStateCov_of_posSemidef_fixedPoint hReach hObs hM hP hfp⟩

/-- **Existence and uniqueness of positive-definite Kalman DARE solutions**. -/
theorem existsUnique_posDef_kalmanDARE {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} (hReach : Matrix.IsControllable Ad Gd)
    (hObs : Matrix.IsObservable Ad C) (hM : M.PosDef) :
    ∃! P : Matrix n n ℝ, P.PosDef ∧ kalmanRiccatiStep Ad C (Gd * Gdᵀ) M P = P :=
  ⟨kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M,
    ⟨posDef_kalmanSteadyStateCov hReach hObs hM,
      kalmanRiccatiStep_kalmanSteadyStateCov hReach hObs hM⟩,
    fun _ ⟨hP, hfp⟩ ↦
      eq_kalmanSteadyStateCov_of_posSemidef_fixedPoint hReach hObs hM hP.posSemidef hfp⟩

/-- **Global Riccati convergence from arbitrary $P_0 \succeq 0$**: if $(A_d, G_d)$ is reachable,
$(A_d, C)$ is observable, $M \succ 0$, and $P_0 \succeq 0$, then
`kalmanPredCov Ad C (Gd * Gdᵀ) M P₀ k` converges entrywise to
`kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M` as $k \to \infty$. -/
theorem tendsto_kalmanPredCov_kalmanSteadyStateCov {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {P₀ : Matrix n n ℝ}
    (hReach : Matrix.IsControllable Ad Gd) (hObs : Matrix.IsObservable Ad C)
    (hM : M.PosDef) (hP₀ : P₀.PosSemidef) :
    Tendsto (kalmanPredCov Ad C (Gd * Gdᵀ) M P₀) atTop
      (𝓝 (kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M)) := by
  let Q := Gd * Gdᵀ
  have hQ : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Gd
  set Phat := kalmanSteadyStateCov Ad C Q M
  set Khat := kalmanSteadyStateGain Ad C Q M
  set F := Ad * (1 - Khat * C)
  have hPhat_psd := (posDef_kalmanSteadyStateCov hReach hObs hM).posSemidef
  have hPhat_fp := kalmanRiccatiStep_kalmanSteadyStateCov hReach hObs hM
  have hF_stab := isSchurStable_kalmanSteadyState hReach hObs hM
  have hlyap := closedLoop_lyapunov_of_fixedPoint Ad C Q hPhat_psd hM hPhat_fp
  have hlyap' : F * Phat * Fᵀ + (Ad * (Khat * M * Khatᵀ) * Adᵀ + Q) = Phat := hlyap
  have hstab_dual := (Matrix.isObservable_iff_isControllable_transpose.mp hObs).isStabilizable
  have hlim_zero : Tendsto (kalmanPredCov Ad C Q M 0) atTop (𝓝 Phat) := by
    have hiter := Matrix.tendsto_riccatiIter_zero (Q := Q) hQ hM hstab_dual
    rw [← kalmanSteadyStateCov_eq_loewnerLim_riccatiIter] at hiter
    exact hiter.congr fun k ↦ (kalmanPredCov_eq_riccatiIter_transpose Ad C Q M 0 k).symm
  have hlow : ∀ k : ℕ, (kalmanPredCov Ad C Q M P₀ k - kalmanPredCov Ad C Q M 0 k).PosSemidef := by
    intro k
    induction k with
    | zero => simpa using hP₀
    | succ k ih =>
      rw [kalmanPredCov_succ, kalmanPredCov_succ, kalmanRiccatiStep_eq_riccatiStep_transpose,
        kalmanRiccatiStep_eq_riccatiStep_transpose]
      exact Matrix.posSemidef_riccatiStep_sub_riccatiStep Adᵀ Cᵀ hQ hM
        (posSemidef_kalmanPredCov Ad C Matrix.PosSemidef.zero hQ hM k) ih
  let U : ℕ → Matrix n n ℝ := fun k ↦ Phat + (F ^ k) * P₀ * (F ^ k)ᵀ
  have hU_psd : ∀ k : ℕ, (U k).PosSemidef := fun k ↦
    hPhat_psd.add (hP₀.mul_mul_conjTranspose_same (F ^ k))
  have hhigh : ∀ k : ℕ, (U k - kalmanPredCov Ad C Q M P₀ k).PosSemidef := by
    intro k
    induction k with
    | zero => dsimp only [U]; simpa using hPhat_psd
    | succ k ih =>
      have hmono : (kalmanRiccatiStep Ad C Q M (U k) -
          kalmanPredCov Ad C Q M P₀ (k + 1)).PosSemidef := by
        rw [kalmanPredCov_succ, kalmanRiccatiStep_eq_riccatiStep_transpose,
          kalmanRiccatiStep_eq_riccatiStep_transpose]
        exact Matrix.posSemidef_riccatiStep_sub_riccatiStep Adᵀ Cᵀ hQ hM
          (posSemidef_kalmanPredCov Ad C hP₀ hQ hM k) ih
      have hsubopt := suboptimal_kalmanRiccatiStep_upper Ad C Q (hU_psd k) hM Khat
      have hFU : F * U k * Fᵀ + (Ad * (Khat * M * Khatᵀ) * Adᵀ + Q) = U (k + 1) := by
        dsimp only [U]
        calc
          F * (Phat + (F ^ k) * P₀ * (F ^ k)ᵀ) * Fᵀ + (Ad * (Khat * M * Khatᵀ) * Adᵀ + Q)
              = (F * Phat * Fᵀ + (Ad * (Khat * M * Khatᵀ) * Adᵀ + Q)) +
                  F * ((F ^ k) * P₀ * (F ^ k)ᵀ) * Fᵀ := by rw [Matrix.mul_add, Matrix.add_mul]; abel
          _ = Phat + (F * F ^ k) * P₀ * (F * F ^ k)ᵀ := by
                rw [hlyap', Matrix.transpose_mul F (F ^ k)]; simp only [Matrix.mul_assoc]
          _ = Phat + (F ^ (k + 1)) * P₀ * (F ^ (k + 1))ᵀ := by rw [← pow_succ' F k]
      have hsplit : U (k + 1) - kalmanPredCov Ad C Q M P₀ (k + 1) =
          (U (k + 1) - kalmanRiccatiStep Ad C Q M (U k)) +
            (kalmanRiccatiStep Ad C Q M (U k) - kalmanPredCov Ad C Q M P₀ (k + 1)) := by abel
      rw [hsplit]
      have hsubopt' : (U (k + 1) - kalmanRiccatiStep Ad C Q M (U k)).PosSemidef := by
        rwa [hFU] at hsubopt
      exact hsubopt'.add hmono
  have hlim_U : Tendsto U atTop (𝓝 Phat) := by
    have hF_lim := Matrix.isSchurStable_iff.mp hF_stab
    have hFt_lim : Tendsto (fun k : ℕ ↦ (F ^ k)ᵀ) atTop (𝓝 0) :=
      (Matrix.isSchurStable_iff.mp hF_stab.transpose).congr fun k ↦
        (Matrix.transpose_pow F k).symm
    have hdecay : Tendsto (fun k : ℕ ↦ (F ^ k) * P₀ * (F ^ k)ᵀ) atTop (𝓝 0) := by
      simpa using (hF_lim.mul_const P₀).mul hFt_lim
    simpa [U] using tendsto_const_nhds.add hdecay
  exact tendsto_of_loewner_sandwich hlow hhigh hlim_zero hlim_U

/-- Shifted global convergence $\hat{P}_{k+1|k} \to \hat{P}$ as $k \to \infty$ for every
$P_0 \succeq 0$. -/
theorem tendsto_kalmanPredCov_succ_kalmanSteadyStateCov {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {P₀ : Matrix n n ℝ}
    (hReach : Matrix.IsControllable Ad Gd) (hObs : Matrix.IsObservable Ad C)
    (hM : M.PosDef) (hP₀ : P₀.PosSemidef) :
    Tendsto (fun k ↦ kalmanPredCov Ad C (Gd * Gdᵀ) M P₀ (k + 1)) atTop
      (𝓝 (kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M)) := by
  have h := tendsto_kalmanPredCov_kalmanSteadyStateCov hReach hObs hM hP₀
  exact h.comp (tendsto_add_atTop_nat 1)

/-- Global convergence of the Kalman gain sequence $\hat{K}_k \to \hat{K}$ for every
$P_0 \succeq 0$. -/
theorem tendsto_kalmanGainSeq_kalmanSteadyStateGain {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ}
    {C : Matrix p n ℝ} {M : Matrix p p ℝ} {P₀ : Matrix n n ℝ}
    (hReach : Matrix.IsControllable Ad Gd) (hObs : Matrix.IsObservable Ad C)
    (hM : M.PosDef) (hP₀ : P₀.PosSemidef) :
    Tendsto (kalmanGainSeq Ad C (Gd * Gdᵀ) M P₀) atTop
      (𝓝 (kalmanSteadyStateGain Ad C (Gd * Gdᵀ) M)) := by
  let Phat : Matrix n n ℝ := kalmanSteadyStateCov Ad C (Gd * Gdᵀ) M
  have hPhat_psd : Phat.PosSemidef := (posDef_kalmanSteadyStateCov hReach hObs hM).posSemidef
  have hPlim : Tendsto (kalmanPredCov Ad C (Gd * Gdᵀ) M P₀) atTop (𝓝 Phat) :=
    tendsto_kalmanPredCov_kalmanSteadyStateCov hReach hObs hM hP₀
  have hS : ContinuousAt (fun P : Matrix n n ℝ ↦ C * P * Cᵀ + M) Phat :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
      continuous_const).continuousAt
  have hSinv : ContinuousAt (fun P : Matrix n n ℝ ↦ (C * P * Cᵀ + M)⁻¹) Phat :=
    hS.matrix_inv (ProbabilityTheory.posDef_kalmanInnovCov C hPhat_psd hM).det_pos.ne'
  have hSlim : Tendsto (fun k ↦ (C * kalmanPredCov Ad C (Gd * Gdᵀ) M P₀ k * Cᵀ + M)⁻¹) atTop
      (𝓝 (C * Phat * Cᵀ + M)⁻¹) :=
    hSinv.tendsto.comp hPlim
  have hLlim : Tendsto (fun k ↦ kalmanPredCov Ad C (Gd * Gdᵀ) M P₀ k * Cᵀ) atTop
      (𝓝 (Phat * Cᵀ)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto Phat).comp hPlim
  have hmul : Continuous fun q : Matrix n p ℝ × Matrix p p ℝ ↦ q.1 * q.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact (hmul.tendsto (Phat * Cᵀ, (C * Phat * Cᵀ + M)⁻¹)).comp (hLlim.prodMk_nhds hSlim)

end GeneralRectangularDARE

/-! ### Specialization to Symmetric Square Noise Matrix $G_d$ and Nonsingular $H$ -/
section SymmetricSquareSpecialization
variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q]

/-- **Steady-state Kalman filter stability and convergence**: for symmetric
$G_d \in M_n(\mathbb{R})$ and nonsingular $H \in M_p(\mathbb{R})$ ($\det H \ne 0$), if
$(A_d, G_d)$ is reachable and $(A_d, C)$ is observable, then
$\hat{P} = A_d (I_n - \hat{K} C) \hat{P} A_d^\top + G_d^2$ has a unique positive-definite
solution, $A_d (I_n - \hat{K} C)$ is Schur stable, and $\hat{P}_{k+1|k}$ converges to $\hat{P}$
from every $P_0 \succeq 0$. -/
theorem kalmanFilter_steadyState_stability {Ad : Matrix n n ℝ} {Gd : Matrix n n ℝ}
    {C : Matrix p n ℝ} {H : Matrix p p ℝ} (hGd : Gd.IsSymm) (hH : H.det ≠ 0)
    (hReach : Matrix.IsControllable Ad Gd) (hObs : Matrix.IsObservable Ad C) :
    let M := obsNoiseCov H
    let Phat := kalmanSteadyStateCov Ad C (Gd ^ 2) M
    let Khat := kalmanGain C M Phat
    (∃! P : Matrix n n ℝ, P.PosDef ∧ kalmanRiccatiStep Ad C (Gd ^ 2) M P = P) ∧
      Phat.PosDef ∧ kalmanRiccatiStep Ad C (Gd ^ 2) M Phat = Phat ∧
      (Ad * (1 - Khat * C)).IsSchurStable ∧
      ∀ {P₀ : Matrix n n ℝ}, P₀.PosSemidef →
        Tendsto (fun k ↦ kalmanPredCov Ad C (Gd ^ 2) M P₀ (k + 1)) atTop (𝓝 Phat) := by
  intro M Phat Khat
  have hM := posDef_obsNoiseCov_of_det_ne_zero (H := H) hH
  have hGd_sq : Gd ^ 2 = Gd * Gdᵀ := by rw [sq, hGd.eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hGd_sq] using existsUnique_posDef_kalmanDARE hReach hObs hM
  · simpa only [Phat, hGd_sq] using posDef_kalmanSteadyStateCov hReach hObs hM
  · simpa only [Phat, hGd_sq] using kalmanRiccatiStep_kalmanSteadyStateCov hReach hObs hM
  · simpa only [Khat, Phat, hGd_sq, kalmanSteadyStateGain_def] using
      isSchurStable_kalmanSteadyState hReach hObs hM
  · intro P₀ hP₀
    simpa only [Phat, hGd_sq] using
      tendsto_kalmanPredCov_succ_kalmanSteadyStateCov hReach hObs hM hP₀

/-- **Sampled-data Kalman filter steady-state stability**: specialization to the discretized system
$(A_d, G_d, C, H)$ arising from $(A, G, C, H)$ at sampling period $h > 0$ with $\det H \ne 0$. -/
theorem sampledKalmanFilter_steadyState_stability {A : Matrix n n ℝ} {G : Matrix n q ℝ}
    {C : Matrix p n ℝ} {H : Matrix p p ℝ} {h : ℝ} (hh : 0 < h) (hH : H.det ≠ 0)
    (hCtrl : Matrix.IsControllable A G)
    (hObs : Matrix.IsObservable (discretizedStateMat A h) C) :
    let Ad := discretizedStateMat A h
    let Qd := discretizedNoiseCov A G h
    let M := obsNoiseCov H
    let Phat := kalmanSteadyStateCov Ad C Qd M
    let Khat := kalmanGain C M Phat
    (∃! P : Matrix n n ℝ, P.PosDef ∧ kalmanRiccatiStep Ad C Qd M P = P) ∧
      Phat.PosDef ∧ kalmanRiccatiStep Ad C Qd M Phat = Phat ∧
      (Ad * (1 - Khat * C)).IsSchurStable ∧
      ∀ {P₀ : Matrix n n ℝ}, P₀.PosSemidef →
        Tendsto (fun k ↦ kalmanPredCov Ad C Qd M P₀ (k + 1)) atTop (𝓝 Phat) := by
  intro Ad Qd M Phat Khat
  have hGd_symm := isSymm_discretizedNoiseMat A G h
  have hGd_sq := sq_discretizedNoiseMat A G hh.le
  have hReach := isControllable_discretized_of_isControllable hCtrl hh
  have hmain := kalmanFilter_steadyState_stability hGd_symm hH hReach hObs
  simpa only [Ad, Qd, M, Phat, Khat, hGd_sq] using hmain

/-! ### Non-vacuity witness on an unstable two-dimensional sampled-data system -/

/-- Non-vacuity witness: there exists a two-dimensional continuous-time system $(A, G, C, H)$ with
scalar output and sampling period $h = 1 > 0$ whose open-loop matrix $A_d$ is Schur unstable, yet
all hypotheses of `sampledKalmanFilter_steadyState_stability` hold jointly. -/
theorem exists_sampledKalmanFilter_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ) (h : ℝ),
      0 < h ∧ H.det ≠ 0 ∧ ¬ (discretizedStateMat A h).IsSchurStable ∧
      Matrix.IsControllable A G ∧
      Matrix.IsControllable (discretizedStateMat A h) (discretizedNoiseMat A G h) ∧
      Matrix.IsObservable (discretizedStateMat A h) C ∧
      (kalmanSteadyStateCov (discretizedStateMat A h) C
        (discretizedNoiseCov A G h) (obsNoiseCov H)).PosDef ∧
      (discretizedStateMat A h *
        (1 - kalmanSteadyStateGain (discretizedStateMat A h) C
          (discretizedNoiseCov A G h) (obsNoiseCov H) * C)).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let h : ℝ := 1
  have hh : 0 < h := zero_lt_one
  have hH : H.det ≠ 0 := by simp [H]
  have hAd_diag : discretizedStateMat A h = Matrix.diagonal ![Real.exp 1, Real.exp (-1)] := by
    have hsmul : h • A = Matrix.diagonal ![(1 : ℝ), -1] := by simp [h, A]
    rw [discretizedStateMat_def, hsmul, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hnot_schur : ¬ (discretizedStateMat A h).IsSchurStable := by
    intro hschur
    have hpow00 : Tendsto (fun k : ℕ ↦ ((discretizedStateMat A h) ^ k) 0 0) atTop (𝓝 0) :=
      (by fun_prop : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0).tendsto 0 |>.comp
        (Matrix.isSchurStable_iff.mp hschur)
    have hge1 : ∀ k : ℕ, 1 ≤ ((discretizedStateMat A h) ^ k) 0 0 := fun k ↦ by
      rw [hAd_diag, Matrix.diagonal_pow]
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Pi.pow_apply]
      exact one_le_pow₀ (Real.one_le_exp zero_le_one)
    linarith [ge_of_tendsto hpow00 (Eventually.of_forall hge1)]
  have hCtrl : Matrix.IsControllable A G := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro x _
    simpa [G] using Matrix.mulVec_mem_reachableSubmodule A G x
  have hObs : Matrix.IsObservable (discretizedStateMat A h) C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congr_fun (hx 0) 0
    have h1 := congr_fun (hx 1) 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one, hAd_diag] at h1
    simp only [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.isValue, one_mul, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, zero_add,
      Pi.zero_apply] at h0 h1
    have hdiff : Real.exp 1 ≠ Real.exp (-1) := Real.exp_injective.ne (by norm_num)
    have hx0 : x 0 = 0 := by
      have hsub : (Real.exp 1 - Real.exp (-1)) * x 0 = 0 := by
        calc (Real.exp 1 - Real.exp (-1)) * x 0
            = (Real.exp 1 * x 0 + Real.exp (-1) * x 1) - Real.exp (-1) * (x 0 + x 1) := by ring
          _ = 0 - Real.exp (-1) * 0 := by rw [h0, h1]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hdiff)
    have hx1 : x 1 = 0 := by linarith
    ext i; fin_cases i <;> [exact hx0; exact hx1]
  have hstab := sampledKalmanFilter_steadyState_stability hh hH hCtrl hObs
  exact ⟨A, G, C, H, h, hh, hH, hnot_schur, hCtrl,
    isControllable_discretized_of_isControllable hCtrl hh, hObs, hstab.2.1, hstab.2.2.2.1⟩
end SymmetricSquareSpecialization
end SteadyStateStability
end Papers.arxiv_2407_05675
