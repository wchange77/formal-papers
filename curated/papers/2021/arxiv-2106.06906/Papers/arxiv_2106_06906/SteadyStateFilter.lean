module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya,
   "Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation Error",
   arXiv:2106.06906 (v1), https://arxiv.org/abs/2106.06906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06906.ColoredNoiseAugmentation
public import Papers.arxiv_2106_06906.MatrixInequalities
public import Papers.arxiv_2106_06906.MultiRateLifting
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.Topology.Instances.Matrix

/-!
# Steady-State Filter Algebraic Riccati Theory and Bitmead RDE Monotonicity

Formalization under standard Lean axioms of the filter Riccati difference and algebraic
equations (RDE/ARE), transpose duality with stabilizing discrete-time algebraic Riccati equations
(DARE), Bitmead super-solution monotonicity, and measurement-noise covariance monotonicity from
Section 4.2 of Das and Bhattacharya, *Optimal Sensor Precision for Multi-Rate Sensing for Bounded
Estimation Error* (arXiv:2106.06906v1).

## Main declarations

- `Papers.arxiv_2106_06906.priorCovStep`,
  `Papers.arxiv_2106_06906.filterRiccatiStepOfGain`,
  `Papers.arxiv_2106_06906.steadyStateCov`,
  `Papers.arxiv_2106_06906.filterRiccatiStep`,
  `Papers.arxiv_2106_06906.filterRiccatiStep_eq_riccatiStep_transpose`,
  `Papers.arxiv_2106_06906.IsStabilizingFilterARE`,
  `Papers.arxiv_2106_06906.isStabilizingFilterARE_iff_isStabilizingDARE_transpose`,
  `Papers.arxiv_2106_06906.existsUnique_isStabilizingFilterARE`,
  `Papers.arxiv_2106_06906.existsUnique_isStabilizingFilterARE_of_sqrt`,
  `Papers.arxiv_2106_06906.steadyStateFilterARE`,
  `Papers.arxiv_2106_06906.steadyStateFilterARE_spec`: steady-state filter ARE, transpose
  duality with LQR DARE, and existence and uniqueness under detectability and stabilizability.
- `Papers.arxiv_2106_06906.filterRiccatiIter`,
  `Papers.arxiv_2106_06906.posSemidef_filterRiccatiStep_sub_of_cov_le`,
  `Papers.arxiv_2106_06906.posSemidef_filterRiccatiIter_sub_succ_of_contractive`,
  `Papers.arxiv_2106_06906.tendsto_filterRiccatiIter_of_contractive`,
  `Papers.arxiv_2106_06906.posSemidef_sub_steadyStateFilterARE_of_contractive`,
  `Papers.arxiv_2106_06906.posSemidef_steadyStateFilterARE_sub_of_cov_le`,
  `Papers.arxiv_2106_06906.trace_steadyStateCov_le_of_cov_le`,
  `Papers.arxiv_2106_06906.trace_steadyStateCov_smul_mono`: Bitmead monotone RDE convergence
  from contractive initializations and Loewner/trace monotonicity of the steady-state ARE solution
  with respect to measurement noise covariance.

## Source correspondence

- `\label{ricc1}`, `\label{ARE}`: arbitrary-gain prior covariance
  propagation and Riccati difference/algebraic equations (`priorCovStep`,
  `filterRiccatiStepOfGain`, `steadyStateCov`).
- `\label{RDE1}`, `\label{ARE1}`: optimal-gain filter RDE/ARE (`filterRiccatiStep`,
  `filterRiccatiStep_eq_of_kalmanGain`, `IsStabilizingFilterARE`,
  `existsUnique_isStabilizingFilterARE`, `existsUnique_isStabilizingFilterARE_of_sqrt`,
  `steadyStateFilterARE`).
- `\label{ARE-relaxed}` and Bitmead et al. (1985) Lemma 2: monotone RDE convergence from
  contractive super-solutions and noise-covariance Loewner/trace monotonicity
  (`filterRiccatiIter`, `posSemidef_filterRiccatiIter_sub_succ_of_contractive`,
  `tendsto_filterRiccatiIter_of_contractive`, `posSemidef_steadyStateFilterARE_sub_of_cov_le`,
  `trace_steadyStateCov_le_of_cov_le`, `trace_steadyStateCov_smul_mono`).
-/

@[expose] public section

namespace Papers.arxiv_2106_06906

open Filter Matrix
open scoped MatrixOrder Topology

section SteadyStateARE

/-- One-step prior covariance propagation $P^-_{k+1} = A P^+_k A^\top + B Q B^\top$. -/
def priorCovStep {nx nw : Type*} [Fintype nx] [Fintype nw]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ)
    (Pplus : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  A * Pplus * Aᵀ + B * Q * Bᵀ

/-- Definitional unfolding of `priorCovStep`. -/
lemma priorCovStep_def {nx nw : Type*} [Fintype nx] [Fintype nw]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ)
    (Pplus : Matrix nx nx ℝ) :
    priorCovStep A B Q Pplus = A * Pplus * Aᵀ + B * Q * Bᵀ := rfl

/-- Entry `(i, j)` of `priorCovStep A B Q Pplus`. -/
@[simp, grind =] lemma priorCovStep_apply {nx nw : Type*} [Fintype nx] [Fintype nw]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ)
    (Pplus : Matrix nx nx ℝ) (i j : nx) :
    priorCovStep A B Q Pplus i j = ((A * Pplus * Aᵀ + B * Q * Bᵀ) : Matrix nx nx ℝ) i j := rfl

/-- Arbitrary-gain prior Riccati difference operator
$A ((I - K C) P (I - K C)^\top + K R K^\top) A^\top + B Q B^\top$. -/
def filterRiccatiStepOfGain {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny]
    [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (K : Matrix nx ny ℝ)
    (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  priorCovStep A B Q (josephPosteriorCov C R P K)

/-- Definitional unfolding of `filterRiccatiStepOfGain`. -/
lemma filterRiccatiStepOfGain_def {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny]
    [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (K : Matrix nx ny ℝ)
    (P : Matrix nx nx ℝ) :
    filterRiccatiStepOfGain A B C Q R K P =
      A * ((1 - K * C) * P * (1 - K * C)ᵀ + K * R * Kᵀ) * Aᵀ + B * Q * Bᵀ := rfl

/-- Entry `(i, j)` of `filterRiccatiStepOfGain A B C Q R K P`. -/
@[simp, grind =] lemma filterRiccatiStepOfGain_apply {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (K : Matrix nx ny ℝ)
    (P : Matrix nx nx ℝ) (i j : nx) :
    filterRiccatiStepOfGain A B C Q R K P i j =
      ((A * ((1 - K * C) * P * (1 - K * C)ᵀ + K * R * Kᵀ) * Aᵀ + B * Q * Bᵀ) :
        Matrix nx nx ℝ) i j := rfl

/-- Extracted plant-state steady-state covariance $\Sigma_\infty = M_x P_\infty M_x^\top$. -/
def steadyStateCov (nx nw m : ℕ)
    (P : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  stateMask nx nw m * P * (stateMask nx nw m)ᵀ

/-- Definitional unfolding of `steadyStateCov`. -/
lemma steadyStateCov_def (nx nw m : ℕ)
    (P : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ) :
    steadyStateCov nx nw m P = stateMask nx nw m * P * (stateMask nx nw m)ᵀ := rfl

/-- Entry `(a, b)` of `steadyStateCov nx nw m P`. -/
@[simp, grind =] lemma steadyStateCov_apply (nx nw m : ℕ)
    (P : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (a b : Fin nx) :
    steadyStateCov nx nw m P a b =
      ((stateMask nx nw m * P * (stateMask nx nw m)ᵀ) : Matrix (Fin nx) (Fin nx) ℝ) a b := rfl

/-- Positive semidefiniteness of `filterRiccatiStepOfGain` whenever $P \succeq 0$, $Q \succeq 0$,
and $R \succeq 0$. -/
theorem posSemidef_filterRiccatiStepOfGain {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (K : Matrix nx ny ℝ) :
    (filterRiccatiStepOfGain A B C Q R K P).PosSemidef := by
  rw [filterRiccatiStepOfGain]
  exact ((posSemidef_josephPosteriorCov C hP hR K).mul_mul_conjTranspose_same A).add
    (hQ.mul_mul_conjTranspose_same B)

/-- Positive semidefiniteness of `steadyStateCov nx nw m P` whenever $P \succeq 0$. -/
theorem posSemidef_steadyStateCov (nx nw m : ℕ)
    {P : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ}
    (hP : P.PosSemidef) :
    (steadyStateCov nx nw m P).PosSemidef :=
  hP.mul_mul_conjTranspose_same (stateMask nx nw m)

/-- Optimal Kalman-gain prior Riccati difference operator
$\mathcal{F}(P) = A (P - P C^\top (C P C^\top + R)^{-1} C P) A^\top + B Q B^\top$. -/
noncomputable def filterRiccatiStep {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny]
    [DecidableEq ny] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  A * (P - P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P) * Aᵀ + B * Q * Bᵀ

/-- Definitional unfolding of `filterRiccatiStep`. -/
lemma filterRiccatiStep_def {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny]
    [DecidableEq ny] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    filterRiccatiStep A B C Q R P =
      A * (P - P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P) * Aᵀ + B * Q * Bᵀ := rfl

/-- Entry `(i, j)` of `filterRiccatiStep A B C Q R P`. -/
@[simp, grind =] lemma filterRiccatiStep_apply {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) (i j : nx) :
    filterRiccatiStep A B C Q R P i j =
      ((A * (P - P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P) * Aᵀ + B * Q * Bᵀ) :
        Matrix nx nx ℝ) i j := rfl

/-- At the Kalman filter gain, `filterRiccatiStepOfGain` coincides with `filterRiccatiStep`. -/
theorem filterRiccatiStep_eq_of_kalmanGain {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) :
    filterRiccatiStep A B C Q R P =
      filterRiccatiStepOfGain A B C Q R (ProbabilityTheory.kalmanFilterGain C R P) P := by
  rw [filterRiccatiStep_def, filterRiccatiStepOfGain, priorCovStep_def,
    josephPosteriorCov_kalmanGain_eq C hP hR, ProbabilityTheory.kalmanMeasUpdateCov_def,
    ProbabilityTheory.kalmanFilterGain_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]

/-- Loewner optimality of the Kalman filter gain for `filterRiccatiStep`: for any gain $K$,
`filterRiccatiStepOfGain A B C Q R K P - filterRiccatiStep A B C Q R P` is positive semidefinite
whenever $P \succeq 0$ and $R \succ 0$. -/
theorem filterRiccatiStep_le_of_gain {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (K : Matrix nx ny ℝ) :
    (filterRiccatiStepOfGain A B C Q R K P - filterRiccatiStep A B C Q R P).PosSemidef := by
  rw [filterRiccatiStep_eq_of_kalmanGain A B C Q hP hR]
  have hdiff : filterRiccatiStepOfGain A B C Q R K P -
      filterRiccatiStepOfGain A B C Q R (ProbabilityTheory.kalmanFilterGain C R P) P =
      A * (josephPosteriorCov C R P K -
        ProbabilityTheory.kalmanMeasUpdateCov C R P) * Aᴴ := by
    rw [filterRiccatiStepOfGain, filterRiccatiStepOfGain, priorCovStep_def, priorCovStep_def,
      ← josephPosteriorCov_kalmanGain_eq C hP hR]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hdiff]
  exact (kalmanMeasUpdateCov_le_josephPosteriorCov C hP hR K).mul_mul_conjTranspose_same A

/-- Positive semidefiniteness of `filterRiccatiStep` whenever $P \succeq 0$, $Q \succeq 0$, and
$R \succ 0$. -/
theorem posSemidef_filterRiccatiStep {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (filterRiccatiStep A B C Q R P).PosSemidef := by
  classical
  rw [filterRiccatiStep_eq_of_kalmanGain A B C Q hP hR]
  exact posSemidef_filterRiccatiStepOfGain A B C hQ hR.posSemidef hP _

/-- Exact transpose duality between the filter Riccati operator `filterRiccatiStep A B C Q R P` and
the LQR Riccati operator `Matrix.riccatiStep Aᵀ Cᵀ (B * Q * Bᵀ) R P` for symmetric `P`. -/
theorem filterRiccatiStep_eq_riccatiStep_transpose {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) {P : Matrix nx nx ℝ} (hP : P.IsSymm) :
    filterRiccatiStep A B C Q R P = Matrix.riccatiStep Aᵀ Cᵀ (B * Q * Bᵀ) R P := by
  have _ := hP
  rw [filterRiccatiStep_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.transpose_transpose]
  rw [add_comm R (C * P * Cᵀ)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Transpose duality for the closed-loop observer error matrix:
`A - A * kalmanFilterGain C R P * C = (Aᵀ - Cᵀ * Matrix.lqrGain Aᵀ Cᵀ R P)ᵀ` for symmetric `P`. -/
theorem filterClosedLoop_eq_transpose {nx ny : Type*}
    [Fintype nx] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) {R : Matrix ny ny ℝ}
    (hR : R.IsSymm) {P : Matrix nx nx ℝ} (hP : P.IsSymm) :
    A - A * ProbabilityTheory.kalmanFilterGain C R P * C =
      (Aᵀ - Cᵀ * Matrix.lqrGain Aᵀ Cᵀ R P)ᵀ := by
  have hSinv : (Matrix.lqrControlHessian Cᵀ R P)⁻¹ᵀ = (Matrix.lqrControlHessian Cᵀ R P)⁻¹ :=
    (Matrix.isSymm_lqrControlHessian Cᵀ hR hP).inv.eq
  rw [ProbabilityTheory.kalmanFilterGain_def, Matrix.lqrGain_def, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSinv,
    Matrix.lqrControlHessian_def]
  simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [add_comm R (C * (P * Cᵀ)), Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq]
  simp only [Matrix.mul_assoc]

/-- Stabilizing solution of the filter algebraic Riccati equation (ARE): $P \succeq 0$ solves
`filterRiccatiStep A B C Q R P = P` and renders `A - A * kalmanFilterGain C R P * C` Schur
stable. -/
def IsStabilizingFilterARE {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ)
    (P : Matrix nx nx ℝ) : Prop :=
  P.PosSemidef ∧ filterRiccatiStep A B C Q R P = P ∧
    (A - A * ProbabilityTheory.kalmanFilterGain C R P * C).IsSchurStable

/-- Definitional unfolding of `IsStabilizingFilterARE`. -/
lemma isStabilizingFilterARE_def {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ)
    (P : Matrix nx nx ℝ) :
    IsStabilizingFilterARE A B C Q R P =
      (P.PosSemidef ∧ filterRiccatiStep A B C Q R P = P ∧
        (A - A * ProbabilityTheory.kalmanFilterGain C R P * C).IsSchurStable) := rfl

/-- Characterization of `IsStabilizingFilterARE`. -/
@[simp, grind =] lemma isStabilizingFilterARE_iff {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ} :
    IsStabilizingFilterARE A B C Q R P ↔
      P.PosSemidef ∧ filterRiccatiStep A B C Q R P = P ∧
        (A - A * ProbabilityTheory.kalmanFilterGain C R P * C).IsSchurStable := Iff.rfl

/-- Exact equivalence between stabilizing filter ARE solutions for `(A, B, C, Q, R)` and
stabilizing LQR DARE solutions for the transposed system `(Aᵀ, Cᵀ, B * Q * Bᵀ, R)`. -/
theorem isStabilizingFilterARE_iff_isStabilizingDARE_transpose {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} (hR : R.IsSymm) {P : Matrix nx nx ℝ} :
    IsStabilizingFilterARE A B C Q R P ↔
      Matrix.IsStabilizingDARE Aᵀ Cᵀ (B * Q * Bᵀ) R P := by
  rw [isStabilizingFilterARE_iff, Matrix.isStabilizingDARE_iff]
  refine and_congr_right fun hP ↦ ?_
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  rw [filterRiccatiStep_eq_riccatiStep_transpose A B C Q R hPsymm,
    filterClosedLoop_eq_transpose A C hR hPsymm, Matrix.isSchurStable_transpose_iff]

/-- Principal continuous-functional-calculus square root `CFC.sqrt M` without requiring a
decidable-equality instance in the type signature. -/
noncomputable def matrixSqrt {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Matrix n n ℝ := by
  classical
  exact CFC.sqrt M

private lemma matrixSqrt_eq_cfc {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (inst : DecidableEq n) : matrixSqrt M = CFC.sqrt M := by
  classical
  unfold matrixSqrt
  congr

private lemma isSymm_matrixSqrt {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    (matrixSqrt M).IsSymm := by
  classical
  rw [matrixSqrt_eq_cfc M (Classical.decEq _)]
  exact (CFC.sqrt_nonneg M).posSemidef.isHermitian.isSymm

/-- Scaling the output matrix `C` on the left by `R^{1/2}` preserves detectability whenever
`R.PosDef`. -/
theorem isDetectable_sqrt_mul_iff {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    {R : Matrix ny ny ℝ} (hR : R.PosDef) :
    Matrix.IsDetectable A (matrixSqrt R * C) ↔
      Matrix.IsDetectable A C := by
  classical
  simp only [matrixSqrt_eq_cfc]
  have hsq : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt R) := isUnit_mul_self_iff.mp (hsq.symm ▸ hR.isUnit)
  have hdet : IsUnit (CFC.sqrt R).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.isDetectable_iff, Matrix.isDetectable_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L * CFC.sqrt R, by simpa [Matrix.mul_assoc] using hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨L * (CFC.sqrt R)⁻¹, ?_⟩⟩
  have hcancel : (L * (CFC.sqrt R)⁻¹) * (CFC.sqrt R * C) = L * C := by
    calc
      (L * (CFC.sqrt R)⁻¹) * (CFC.sqrt R * C)
        = L * ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * C := by simp only [Matrix.mul_assoc]
      _ = L * (1 : Matrix ny ny ℝ) * C := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = L * C := by rw [Matrix.mul_one]
  rwa [hcancel]

private lemma mul_sqrt_mul_transpose_mul_sqrt {nx nw : Type*} [Fintype nw]
    (B : Matrix nx nw ℝ) {Q : Matrix nw nw ℝ} (hQ : Q.PosSemidef) :
    (B * matrixSqrt Q) *
      (B * matrixSqrt Q)ᵀ = B * Q * Bᵀ := by
  classical
  simp only [matrixSqrt_eq_cfc]
  calc
    (B * CFC.sqrt Q) * (B * CFC.sqrt Q)ᵀ
      = B * (CFC.sqrt Q * (CFC.sqrt Q)ᵀ) * Bᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = B * Q * Bᵀ := by rw [hQ.sqrt_mul_transpose_sqrt]

private lemma sqrt_mul_transpose_sqrt {nx : Type*} [Fintype nx]
    {M : Matrix nx nx ℝ} (hM : M.PosSemidef) :
    (matrixSqrt M)ᵀ * matrixSqrt M = M := by
  classical
  have hMsymm : (matrixSqrt M)ᵀ = matrixSqrt M := isSymm_matrixSqrt M
  rw [hMsymm, matrixSqrt_eq_cfc M (Classical.decEq _)]
  exact CFC.sqrt_mul_sqrt_self M hM.nonneg

/-- Uniqueness of stabilizing filter ARE solutions when $Q \succeq 0$ and $R \succ 0$. -/
theorem eq_of_isStabilizingFilterARE {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P₁ P₂ : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (h₁ : IsStabilizingFilterARE A B C Q R P₁)
    (h₂ : IsStabilizingFilterARE A B C Q R P₂) :
    P₁ = P₂ := by
  rw [isStabilizingFilterARE_iff_isStabilizingDARE_transpose hR.isHermitian.isSymm] at h₁ h₂
  exact Matrix.eq_of_isStabilizingDARE (hQ.mul_mul_conjTranspose_same B) hR h₁ h₂

/-- Existence and uniqueness of the stabilizing filter ARE solution under detectability of
`(A, C)` and stabilizability of `(A, B * Q^{1/2})`. -/
theorem existsUnique_isStabilizingFilterARE {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q)) :
    ∃! P : Matrix nx nx ℝ, IsStabilizingFilterARE A B C Q R P := by
  have hstabT : Matrix.IsStabilizable Aᵀ Cᵀ :=
    Matrix.isDetectable_iff_isStabilizable_transpose.mp hdet
  have hdetT : Matrix.IsDetectable Aᵀ (B * matrixSqrt Q)ᵀ :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mp hstab
  have hBQB : (B * matrixSqrt Q)ᵀᵀ *
      (B * matrixSqrt Q)ᵀ = B * Q * Bᵀ := by
    rw [Matrix.transpose_transpose]
    exact mul_sqrt_mul_transpose_mul_sqrt B hQ
  obtain ⟨P, hP, huniq⟩ := Matrix.existsUnique_isStabilizingDARE hR hstabT hdetT
  rw [hBQB] at hP
  refine ⟨P,
    (isStabilizingFilterARE_iff_isStabilizingDARE_transpose hR.isHermitian.isSymm).mpr hP,
    fun P' hP' ↦ ?_⟩
  apply huniq
  rw [hBQB]
  exact (isStabilizingFilterARE_iff_isStabilizingDARE_transpose hR.isHermitian.isSymm).mp hP'

/-- Existence and uniqueness of the stabilizing filter ARE solution under the exact square-root
hypotheses `(A, R^{1/2} C)` detectable and `(A, (B Q Bᵀ)^{1/2})` stabilizable. -/
theorem existsUnique_isStabilizingFilterARE_of_sqrt {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A (matrixSqrt R * C))
    (hstab : Matrix.IsStabilizable A (matrixSqrt (B * Q * Bᵀ))) :
    ∃! P : Matrix nx nx ℝ, IsStabilizingFilterARE A B C Q R P := by
  classical
  have hBQB_psd : (B * Q * Bᵀ).PosSemidef := hQ.mul_mul_conjTranspose_same B
  have hstabT : Matrix.IsStabilizable Aᵀ Cᵀ :=
    Matrix.isDetectable_iff_isStabilizable_transpose.mp
      ((isDetectable_sqrt_mul_iff A C hR).mp hdet)
  have hsqrt_symm : (matrixSqrt (B * Q * Bᵀ))ᵀ = matrixSqrt (B * Q * Bᵀ) :=
    isSymm_matrixSqrt (B * Q * Bᵀ)
  have hdetT : Matrix.IsDetectable Aᵀ (matrixSqrt (B * Q * Bᵀ)) := by
    have h1 := Matrix.isStabilizable_iff_isDetectable_transpose.mp hstab
    rwa [hsqrt_symm] at h1
  have hcc : (matrixSqrt (B * Q * Bᵀ))ᵀ * matrixSqrt (B * Q * Bᵀ) = B * Q * Bᵀ :=
    sqrt_mul_transpose_sqrt hBQB_psd
  obtain ⟨P, hP, huniq⟩ := Matrix.existsUnique_isStabilizingDARE hR hstabT hdetT
  rw [hcc] at hP
  refine ⟨P,
    (isStabilizingFilterARE_iff_isStabilizingDARE_transpose hR.isHermitian.isSymm).mpr hP,
    fun P' hP' ↦ ?_⟩
  apply huniq
  rw [hcc]
  exact (isStabilizingFilterARE_iff_isStabilizingDARE_transpose hR.isHermitian.isSymm).mp hP'

/-- Canonical stabilizing steady-state filter ARE solution $P_\infty(R)$ constructed via monotone
zero-initialized Riccati iteration on the dual LQR system. -/
noncomputable def steadyStateFilterARE {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) : Matrix nx nx ℝ :=
  Matrix.loewnerLim (Matrix.riccatiIter Aᵀ Cᵀ (B * Q * Bᵀ) R 0)

/-- Definitional unfolding of `steadyStateFilterARE`. -/
lemma steadyStateFilterARE_def {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) :
    steadyStateFilterARE A B C Q R =
      Matrix.loewnerLim (Matrix.riccatiIter Aᵀ Cᵀ (B * Q * Bᵀ) R 0) := rfl

/-- When $Q \succeq 0$, $R \succ 0$, `(A, C)` is detectable, and `(A, B * Q^{1/2})` is
stabilizable, `steadyStateFilterARE A B C Q R` satisfies `IsStabilizingFilterARE A B C Q R`. -/
theorem steadyStateFilterARE_spec {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q)) :
    IsStabilizingFilterARE A B C Q R (steadyStateFilterARE A B C Q R) := by
  have hstabT : Matrix.IsStabilizable Aᵀ Cᵀ :=
    Matrix.isDetectable_iff_isStabilizable_transpose.mp hdet
  have hdetT : Matrix.IsDetectable Aᵀ (B * matrixSqrt Q)ᵀ :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mp hstab
  have hBQB : (B * matrixSqrt Q)ᵀᵀ *
      (B * matrixSqrt Q)ᵀ = B * Q * Bᵀ := by
    rw [Matrix.transpose_transpose]
    exact mul_sqrt_mul_transpose_mul_sqrt B hQ
  have hdare := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstabT hdetT
  rw [hBQB] at hdare
  exact (isStabilizingFilterARE_iff_isStabilizingDARE_transpose hR.isHermitian.isSymm).mpr hdare

/-- Any stabilizing filter ARE solution equals `steadyStateFilterARE A B C Q R`. -/
theorem steadyStateFilterARE_eq_of_isStabilizingFilterARE {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q))
    (hP : IsStabilizingFilterARE A B C Q R P) :
    steadyStateFilterARE A B C Q R = P :=
  eq_of_isStabilizingFilterARE hQ hR (steadyStateFilterARE_spec hQ hR hdet hstab) hP

/-- Forward Riccati difference equation (RDE) sequence
$P_{k+1} = \mathcal{F}(P_k)$ initialized at $P_0$. -/
noncomputable def filterRiccatiIter {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P₀ : Matrix nx nx ℝ) :
    ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 => filterRiccatiStep A B C Q R (filterRiccatiIter A B C Q R P₀ k)

/-- Definitional unfolding of `filterRiccatiIter`. -/
lemma filterRiccatiIter_def {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P₀ : Matrix nx nx ℝ) :
    filterRiccatiIter A B C Q R P₀ =
      Nat.rec P₀ (fun _ Pk ↦ filterRiccatiStep A B C Q R Pk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (filterRiccatiStep A B C Q R) ih

/-- Initial value `filterRiccatiIter A B C Q R P₀ 0 = P₀`. -/
@[simp, grind =] lemma filterRiccatiIter_zero {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P₀ : Matrix nx nx ℝ) :
    filterRiccatiIter A B C Q R P₀ 0 = P₀ := rfl

/-- Step recursion `filterRiccatiIter A B C Q R P₀ (k + 1) =
filterRiccatiStep A B C Q R (filterRiccatiIter A B C Q R P₀ k)`. -/
@[simp, grind =] lemma filterRiccatiIter_succ {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P₀ : Matrix nx nx ℝ) (k : ℕ) :
    filterRiccatiIter A B C Q R P₀ (k + 1) =
      filterRiccatiStep A B C Q R (filterRiccatiIter A B C Q R P₀ k) := rfl

/-- Every iterate `filterRiccatiIter A B C Q R P₀ k` is positive semidefinite whenever
$P_0 \succeq 0$, $Q \succeq 0$, and $R \succ 0$. -/
theorem posSemidef_filterRiccatiIter {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    (filterRiccatiIter A B C Q R P₀ k).PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact posSemidef_filterRiccatiStep A B C hQ hR ih

/-- Loewner monotonicity of `filterRiccatiStep` in measurement noise covariance: if $P \succeq 0$,
$R_1 \succ 0$, and $R_1 \preceq R_2$ (`(R₂ - R₁).PosSemidef`), then
$\mathcal{F}(R_1, P) \preceq \mathcal{F}(R_2, P)$. -/
theorem posSemidef_filterRiccatiStep_sub_of_cov_le {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nw nw ℝ) {R₁ R₂ : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂₁ : (R₂ - R₁).PosSemidef) :
    (filterRiccatiStep A B C Q R₂ P - filterRiccatiStep A B C Q R₁ P).PosSemidef := by
  classical
  have hR₂ : R₂.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub hR₁ hR₂₁
  let K₂ := ProbabilityTheory.kalmanFilterGain C R₂ P
  have hopt :
      (filterRiccatiStepOfGain A B C Q R₁ K₂ P - filterRiccatiStep A B C Q R₁ P).PosSemidef :=
    filterRiccatiStep_le_of_gain A B C Q hP hR₁ K₂
  have hmon :
      (filterRiccatiStep A B C Q R₂ P - filterRiccatiStepOfGain A B C Q R₁ K₂ P).PosSemidef := by
    rw [filterRiccatiStep_eq_of_kalmanGain A B C Q hP hR₂]
    have hdiff : filterRiccatiStepOfGain A B C Q R₂ K₂ P - filterRiccatiStepOfGain A B C Q R₁ K₂ P =
        (A * K₂) * (R₂ - R₁) * (A * K₂)ᴴ := by
      rw [filterRiccatiStepOfGain, filterRiccatiStepOfGain, priorCovStep_def, priorCovStep_def,
        josephPosteriorCov_def, josephPosteriorCov_def]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
        add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
      simp only [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul]
      rw [← Matrix.mul_sub, ← Matrix.mul_sub, ← Matrix.sub_mul]
    rw [hdiff]
    exact hR₂₁.mul_mul_conjTranspose_same (A * K₂)
  simpa only [sub_add_sub_cancel] using hmon.add hopt

/-- Loewner monotonicity of `filterRiccatiStep` in the covariance argument: if $0 \preceq P_1
\preceq P_2$, $Q \succeq 0$, and $R \succ 0$, then
$\mathcal{F}(P_1) \preceq \mathcal{F}(P_2)$. -/
theorem posSemidef_filterRiccatiStep_sub_of_state_le {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P₁ P₂ : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂₁ : (P₂ - P₁).PosSemidef) :
    (filterRiccatiStep A B C Q R P₂ - filterRiccatiStep A B C Q R P₁).PosSemidef := by
  have hP₂ : P₂.PosSemidef := add_sub_cancel P₁ P₂ ▸ hP₁.add hP₂₁
  rw [filterRiccatiStep_eq_riccatiStep_transpose A B C Q R hP₂.isHermitian.isSymm,
    filterRiccatiStep_eq_riccatiStep_transpose A B C Q R hP₁.isHermitian.isSymm]
  exact Matrix.posSemidef_riccatiStep_sub_riccatiStep Aᵀ Cᵀ
    (hQ.mul_mul_conjTranspose_same B) hR hP₁ hP₂₁

/-- Monotonicity of the RDE from a contractive initialization (Bitmead et al., Lemma 2): if
$P_0 \succeq 0$ satisfies $\mathcal{F}(P_0) \preceq P_0$
(`(P₀ - filterRiccatiStep A B C Q R P₀).PosSemidef`),
then the RDE sequence is monotonically non-increasing: $P_{k+1} \preceq P_k \preceq P_0$ for
all $k \in \mathbb{N}$. -/
theorem posSemidef_filterRiccatiIter_sub_succ_of_contractive {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hcontract : (P₀ - filterRiccatiStep A B C Q R P₀).PosSemidef) (k : ℕ) :
    (filterRiccatiIter A B C Q R P₀ k - filterRiccatiIter A B C Q R P₀ (k + 1)).PosSemidef := by
  induction k with
  | zero => exact hcontract
  | succ k ih =>
    rw [filterRiccatiIter_succ, filterRiccatiIter_succ]
    exact posSemidef_filterRiccatiStep_sub_of_state_le A B C hQ hR
      (posSemidef_filterRiccatiIter A B C hQ hR hP₀ (k + 1)) ih

/-- Upper Loewner bound $P_k \preceq P_0$ along any RDE sequence initialized at a contractive matrix
$P_0 \succeq \mathcal{F}(P_0)$. -/
theorem posSemidef_sub_filterRiccatiIter_of_contractive {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hcontract : (P₀ - filterRiccatiStep A B C Q R P₀).PosSemidef) (k : ℕ) :
    (P₀ - filterRiccatiIter A B C Q R P₀ k).PosSemidef := by
  induction k with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ k ih =>
    have hstep := posSemidef_filterRiccatiIter_sub_succ_of_contractive A B C hQ hR hP₀ hcontract k
    simpa only [sub_add_sub_cancel] using ih.add hstep

private lemma tendsto_riccatiStep_of_tendsto' {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : ℕ → Matrix n n ℝ} {Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hPstar : Pstar.PosSemidef) (hlim : Tendsto P atTop (𝓝 Pstar)) :
    Tendsto (fun k ↦ Matrix.riccatiStep A B Q R (P k)) atTop
      (𝓝 (Matrix.riccatiStep A B Q R Pstar)) := by
  have hSinv : ContinuousAt (fun M ↦ (Matrix.lqrControlHessian B R M)⁻¹) Pstar := by
    simp only [Matrix.lqrControlHessian_def]
    exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)).continuousAt.matrix_inv
      (Matrix.posDef_lqrControlHessian B hR hPstar).det_pos.ne'
  have hg : Continuous fun p : Matrix n n ℝ × Matrix m m ℝ ↦
      Q + Aᵀ * p.1 * A - Aᵀ * p.1 * B * p.2 * (Bᵀ * p.1 * A) :=
    (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const)).sub
      ((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_mul
        continuous_snd).matrix_mul ((continuous_const.matrix_mul continuous_fst).matrix_mul
          continuous_const))
  simpa only [Function.comp_def, Matrix.riccatiStep_def] using
    (hg.tendsto (Pstar, (Matrix.lqrControlHessian B R Pstar)⁻¹)).comp
      (hlim.prodMk_nhds (hSinv.tendsto.comp hlim))

private lemma exists_pos_posSemidef_sub_smul_one' {n : Type*} [Finite n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix n n ℝ)).PosSemidef := by
  have := Fintype.ofFinite n
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hR.isHermitian.sub (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul μ))) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
    using hlo

/-- Any positive semidefinite fixed point $P = \mathcal{F}(P)$ is automatically stabilizing
(`IsStabilizingFilterARE`) whenever $Q \succeq 0$, $R \succ 0$, and `(A, B * Q^{1/2})` is
stabilizable. -/
theorem isStabilizingFilterARE_of_are {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q))
    (hP : P.PosSemidef) (hare : filterRiccatiStep A B C Q R P = P) :
    IsStabilizingFilterARE A B C Q R P := by
  rw [isStabilizingFilterARE_iff]
  refine ⟨hP, hare, ?_⟩
  rw [filterClosedLoop_eq_transpose A C hR.isHermitian.isSymm hP.isHermitian.isSymm,
    Matrix.isSchurStable_transpose_iff]
  let A_c := Aᵀ
  let B_c := Cᵀ
  let C_c := (B * matrixSqrt Q)ᵀ
  have hBQB : C_cᵀ * C_c = B * Q * Bᵀ := by
    dsimp only [C_c]
    rw [Matrix.transpose_transpose]
    exact mul_sqrt_mul_transpose_mul_sqrt B hQ
  have hQ_c : (C_cᵀ * C_c).PosSemidef := by
    rw [hBQB]
    exact hQ.mul_mul_conjTranspose_same B
  have hdare : Matrix.riccatiStep A_c B_c (C_cᵀ * C_c) R P = P := by
    rw [hBQB, ← filterRiccatiStep_eq_riccatiStep_transpose A B C Q R hP.isHermitian.isSymm]
    exact hare
  let Kstar := Matrix.lqrGain A_c B_c R P
  let Astar := A_c - B_c * Kstar
  have hstein := Matrix.steinLinearMap_of_dare hQ_c hR hP hdare
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one' hR
  have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  have hDTD : (Matrix.fromRows C_c (√μ • Kstar))ᵀ * Matrix.fromRows C_c (√μ • Kstar) =
      C_cᵀ * C_c + μ • (Kstarᵀ * Kstar) := by
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hsteinD : (Matrix.steinLinearMap Astar P -
      (Matrix.fromRows C_c (√μ • Kstar))ᵀ * Matrix.fromRows C_c (√μ • Kstar)).PosSemidef := by
    have hdiff : Matrix.steinLinearMap Astar P -
        (Matrix.fromRows C_c (√μ • Kstar))ᵀ * Matrix.fromRows C_c (√μ • Kstar) =
        Kstarᵀ * (R - μ • 1) * Kstar := by
      rw [hstein, hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]
      abel
    rw [hdiff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hRμ.conjTranspose_mul_mul_same Kstar
  have hdet_c : Matrix.IsDetectable A_c C_c :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mp hstab
  obtain ⟨L, hL⟩ := Matrix.isDetectable_iff.mp hdet_c
  have hdetD : Matrix.IsDetectable Astar (Matrix.fromRows C_c (√μ • Kstar)) := by
    rw [Matrix.isDetectable_iff]
    refine ⟨Matrix.fromCols L (-(√μ)⁻¹ • B_c), ?_⟩
    have hLD : Matrix.fromCols L (-(√μ)⁻¹ • B_c) * Matrix.fromRows C_c (√μ • Kstar) =
        L * C_c - B_c * Kstar := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
        inv_mul_cancel₀ hsqrt_ne, neg_one_smul, sub_eq_add_neg]
    have hcl : Astar - Matrix.fromCols L (-(√μ)⁻¹ • B_c) * Matrix.fromRows C_c (√μ • Kstar) =
        A_c - L * C_c := by
      rw [hLD]
      dsimp only [Astar]
      abel
    rwa [hcl]
  exact Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable hP hsteinD hdetD

/-- Convergence of the RDE iterates initialized at a contractive matrix $P_0 \succeq
\mathcal{F}(P_0)$ to the unique stabilizing ARE solution $P_\infty$, together with the Loewner
bound $P_\infty \preceq P_0$. -/
theorem tendsto_filterRiccatiIter_of_contractive {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hcontract : (P₀ - filterRiccatiStep A B C Q R P₀).PosSemidef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q)) :
    Tendsto (filterRiccatiIter A B C Q R P₀) atTop (𝓝 (steadyStateFilterARE A B C Q R)) ∧
      (P₀ - steadyStateFilterARE A B C Q R).PosSemidef := by
  let P : ℕ → Matrix nx nx ℝ := filterRiccatiIter A B C Q R P₀
  let M : ℕ → Matrix nx nx ℝ := fun k ↦ P₀ - P k
  have hmono : ∀ k, (M (k + 1) - M k).PosSemidef := fun k ↦ by
    have hdiff : M (k + 1) - M k = P k - P (k + 1) := by
      dsimp only [M]
      abel
    rw [hdiff]
    exact posSemidef_filterRiccatiIter_sub_succ_of_contractive A B C hQ hR hP₀ hcontract k
  have hbdd : ∀ k, (P₀ - M k).PosSemidef := fun k ↦ by
    have hdiff : P₀ - M k = P k := by
      dsimp only [M]
      abel
    rw [hdiff]
    exact posSemidef_filterRiccatiIter A B C hQ hR hP₀ k
  have hM0 : (M 0).PosSemidef := by
    simp [M, P, Matrix.PosSemidef.zero]
  let Mstar := Matrix.loewnerLim M
  have hMstar_psd : Mstar.PosSemidef := Matrix.posSemidef_loewnerLim hM0 hmono hbdd
  have hsub_psd : (P₀ - Mstar).PosSemidef := Matrix.posSemidef_sub_loewnerLim hmono hbdd
  have hlimM : Tendsto M atTop (𝓝 Mstar) := Matrix.tendsto_loewnerLim hmono hbdd
  let Pstar := P₀ - Mstar
  have hPstar_psd : Pstar.PosSemidef := hsub_psd
  have hlimP : Tendsto P atTop (𝓝 Pstar) := by
    have hPeq : P = fun k ↦ P₀ - M k := funext fun k ↦ by
      dsimp only [M]
      abel
    rw [hPeq]
    exact tendsto_const_nhds.sub hlimM
  have hlimF : Tendsto (fun k ↦ filterRiccatiStep A B C Q R (P k)) atTop
      (𝓝 (filterRiccatiStep A B C Q R Pstar)) := by
    have hPk_symm : ∀ k, (P k).IsSymm := fun k ↦
      (posSemidef_filterRiccatiIter A B C hQ hR hP₀ k).isHermitian.isSymm
    have hstep_eq : (fun k ↦ filterRiccatiStep A B C Q R (P k)) =
        fun k ↦ Matrix.riccatiStep Aᵀ Cᵀ (B * Q * Bᵀ) R (P k) :=
      funext fun k ↦ filterRiccatiStep_eq_riccatiStep_transpose A B C Q R (hPk_symm k)
    rw [hstep_eq,
      filterRiccatiStep_eq_riccatiStep_transpose A B C Q R hPstar_psd.isHermitian.isSymm]
    exact tendsto_riccatiStep_of_tendsto' hR hPstar_psd hlimP
  have hare : filterRiccatiStep A B C Q R Pstar = Pstar := by
    have hsucc : (fun k ↦ filterRiccatiStep A B C Q R (P k)) = fun k ↦ P (k + 1) :=
      funext fun k ↦ (filterRiccatiIter_succ A B C Q R P₀ k).symm
    rw [hsucc] at hlimF
    exact tendsto_nhds_unique hlimF (hlimP.comp (tendsto_add_atTop_nat 1))
  have hstabARE : IsStabilizingFilterARE A B C Q R Pstar :=
    isStabilizingFilterARE_of_are hQ hR hstab hPstar_psd hare
  have hPeq_inf : Pstar = steadyStateFilterARE A B C Q R :=
    (steadyStateFilterARE_eq_of_isStabilizingFilterARE hQ hR hdet hstab hstabARE).symm
  rw [← hPeq_inf]
  refine ⟨hlimP, ?_⟩
  have hdiff : P₀ - Pstar = Mstar := by
    dsimp only [Pstar]
    abel
  rwa [hdiff]

/-- Upper Loewner bound $P_\infty \preceq P_0$ for any contractive initialization $P_0 \succeq
\mathcal{F}(P_0)$. -/
theorem posSemidef_sub_steadyStateFilterARE_of_contractive {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R : Matrix ny ny ℝ} {P₀ : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hcontract : (P₀ - filterRiccatiStep A B C Q R P₀).PosSemidef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q)) :
    (P₀ - steadyStateFilterARE A B C Q R).PosSemidef :=
  (tendsto_filterRiccatiIter_of_contractive A B C hQ hR hP₀ hcontract hdet hstab).2

/-- Loewner monotonicity of the steady-state filter ARE solution with respect to measurement noise
covariance: if $0 \prec R_1 \preceq R_2$, then $P_\infty(R_1) \preceq P_\infty(R_2)$. -/
theorem posSemidef_steadyStateFilterARE_sub_of_cov_le {nx nw ny : Type*}
    [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix ny nx ℝ)
    {Q : Matrix nw nw ℝ} {R₁ R₂ : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hR₁ : R₁.PosDef) (hR₂₁ : (R₂ - R₁).PosSemidef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q)) :
    (steadyStateFilterARE A B C Q R₂ - steadyStateFilterARE A B C Q R₁).PosSemidef := by
  have hR₂ : R₂.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub hR₁ hR₂₁
  obtain ⟨hP₂_psd, hare₂, -⟩ :=
    isStabilizingFilterARE_iff.mp (steadyStateFilterARE_spec hQ hR₂ hdet hstab)
  have hmon := posSemidef_filterRiccatiStep_sub_of_cov_le A B C Q hP₂_psd hR₁ hR₂₁
  rw [hare₂] at hmon
  exact posSemidef_sub_steadyStateFilterARE_of_contractive A B C hQ hR₁ hP₂_psd hmon hdet hstab

/-- Trace monotonicity of the steady-state plant-state covariance $\Sigma_\infty = M_x P_\infty
M_x^\top$ with respect to measurement noise covariance $0 \prec R_1 \preceq R_2$. -/
theorem trace_steadyStateCov_le_of_cov_le {nx nw m : ℕ} {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (A : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (B : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (C : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    {Q : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ} {R₁ R₂ : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hR₁ : R₁.PosDef) (hR₂₁ : (R₂ - R₁).PosSemidef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q)) :
    (steadyStateCov nx nw m (steadyStateFilterARE A B C Q R₁)).trace ≤
      (steadyStateCov nx nw m (steadyStateFilterARE A B C Q R₂)).trace := by
  rw [steadyStateCov_def, steadyStateCov_def]
  exact trace_conj_le_of_posSemidef_sub
    (posSemidef_steadyStateFilterARE_sub_of_cov_le A B C hQ hR₁ hR₂₁ hdet hstab)
    (stateMask nx nw m)

/-- Monotonicity of the steady-state trace objective $\xi \mapsto \mathrm{tr}(M_x
P_\infty(\xi R) M_x^\top)$ under positive scalar scaling $0 < \xi_1 \le \xi_2$ of a
positive-definite measurement noise covariance $R \succ 0$. -/
theorem trace_steadyStateCov_smul_mono {nx nw m : ℕ} {ny : Type*}
    [Fintype ny] [DecidableEq ny]
    (A : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (B : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (C : Matrix ny (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    {Q : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ} {R : Matrix ny ny ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q))
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hξ : ξ₁ ≤ ξ₂) :
    (steadyStateCov nx nw m (steadyStateFilterARE A B C Q (ξ₁ • R))).trace ≤
      (steadyStateCov nx nw m (steadyStateFilterARE A B C Q (ξ₂ • R))).trace := by
  have hsub : (ξ₂ • R - ξ₁ • R).PosSemidef := by
    rw [← sub_smul]
    exact hR.posSemidef.smul (sub_nonneg.mpr hξ)
  exact trace_steadyStateCov_le_of_cov_le A B C hQ (hR.smul hξ₁) hsub hdet hstab

end SteadyStateARE

end Papers.arxiv_2106_06906
