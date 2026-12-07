module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Eigen
   Value Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates", arXiv:2003.06029
   (v1), https://arxiv.org/abs/2003.06029. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Discrete-Time Kalman Filtering, DARE Reduction, and Spectral Loewner Bounds

This module formalizes the discrete-time linear time-invariant stochastic filtering equations,
Discrete Algebraic Riccati Equation (DARE) reduction, and Hermitian/singular-value Loewner
order inequalities from Niladri Das and Raktim Bhattacharya, *Eigen Value Analysis in Lower
Bounding Uncertainty of Kalman Filter Estimates* (`arXiv:2003.06029v1`).

## Main declarations

- `kalmanGain`, `kalmanPriorMean`, `kalmanPriorCov`, `kalmanPostMean`, `kalmanPostCov`,
  `KalmanFilterIterate`, `kalmanFilterSeq`: discrete-time Kalman filter recursion (Section 3).
- `kalmanPostCov_eq_joseph`, `isSymm_kalmanPostCov`, `posSemidef_kalmanPostCov`,
  `kalmanPriorCov_kalmanPostCov_eq_riccatiStep`: Joseph-form covariance update and reduction of
  prior covariance propagation to `Matrix.riccatiStep`.
- `dareResidual`, `IsDARESolution`, `dareResidual_eq_riccatiStep_sub`,
  `existsUnique_kalmanDARE_of_detectable_stabilizable`: steady-state DARE characterization and
  existence/uniqueness under detectability and stabilizability (Section 6 and Section 6.1).
- `posDef_inv_le_minEigenvalue_inv_smul_one`, `mul_transpose_le_sq_singularValues_zero`,
  `mul_posSemidef_mul_transpose_le`, `posDef_add_smul_mul_posSemidef_mul_transpose`: Loewner
  spectral and singular-value inequalities used in the UARE-R lower-bound derivation.

## Source correspondence

- `ifacconf_EALB.tex`, Section 2 (Eqs. (1)–(2)) and Section 3 (Kalman filter equations,
  lines 171–180): `kalmanGain`, `kalmanPriorMean`, `kalmanPriorCov`, `kalmanPostMean`,
  `kalmanPostCov`, `kalmanFilterSeq`, `kalmanPriorCov_kalmanPostCov_eq_riccatiStep`.
- `ifacconf_EALB.tex`, Section 5.2 (Eqs. (13)–(14), lines 332–335):
  `posDef_inv_le_minEigenvalue_inv_smul_one`, `mul_posSemidef_mul_transpose_le`.
- `ifacconf_EALB.tex`, Section 6 (unnumbered DARE display, line 387) and Section 6.1
  (detectability/stabilizability existence-uniqueness, line 405): `dareResidual`,
  `IsDARESolution`, `existsUnique_kalmanDARE_of_detectable_stabilizable`.
-/

public section

open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2003_06029

/-! ### 1. Discrete-Time Kalman Filter Recursion -/

section KalmanFilterDefs

variable {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq ny]

/-- Kalman gain `K = P⁻ Cᵀ (C P⁻ Cᵀ + R)⁻¹` at prior covariance `P⁻`. -/
noncomputable def kalmanGain (P : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (R : Matrix ny ny ℝ) : Matrix nx ny ℝ :=
  P * Cᵀ * (C * P * Cᵀ + R)⁻¹

/-- Definitional expansion of `kalmanGain`. -/
theorem kalmanGain_def (P : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) :
    kalmanGain P C R = P * Cᵀ * (C * P * Cᵀ + R)⁻¹ := by
  unfold kalmanGain; rfl

/-- Entrywise evaluation of `kalmanGain`. -/
@[simp, grind =]
lemma kalmanGain_apply (P : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (i : nx) (j : ny) :
    kalmanGain P C R i j = (P * Cᵀ * (C * P * Cᵀ + R)⁻¹) i j := by
  rw [kalmanGain_def]

omit [Fintype nw] [Fintype ny] [DecidableEq ny] in
/-- Prior state mean propagation `μ⁻ = A μ⁺`. -/
def kalmanPriorMean (A : Matrix nx nx ℝ) (μPost : nx → ℝ) : nx → ℝ :=
  A *ᵥ μPost

omit [Fintype nw] [Fintype ny] [DecidableEq ny] in
/-- Definitional expansion of `kalmanPriorMean`. -/
theorem kalmanPriorMean_def (A : Matrix nx nx ℝ) (μPost : nx → ℝ) :
    kalmanPriorMean A μPost = A *ᵥ μPost := by
  unfold kalmanPriorMean; rfl

omit [Fintype nw] [Fintype ny] [DecidableEq ny] in
/-- Entrywise evaluation of `kalmanPriorMean`. -/
@[simp, grind =]
lemma kalmanPriorMean_apply (A : Matrix nx nx ℝ) (μPost : nx → ℝ) (i : nx) :
    kalmanPriorMean A μPost i = (A *ᵥ μPost) i := by
  rw [kalmanPriorMean_def]

omit [Fintype ny] [DecidableEq ny] in
/-- Prior error covariance propagation `P⁻ = A P⁺ Aᵀ + B Q Bᵀ`. -/
def kalmanPriorCov (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ)
    (PPost : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  A * PPost * Aᵀ + B * Q * Bᵀ

omit [Fintype ny] [DecidableEq ny] in
/-- Definitional expansion of `kalmanPriorCov`. -/
theorem kalmanPriorCov_def (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ)
    (PPost : Matrix nx nx ℝ) :
    kalmanPriorCov A B Q PPost = A * PPost * Aᵀ + B * Q * Bᵀ := by
  unfold kalmanPriorCov; rfl

omit [Fintype ny] [DecidableEq ny] in
/-- Entrywise evaluation of `kalmanPriorCov`. -/
@[simp, grind =]
lemma kalmanPriorCov_apply (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ)
    (PPost : Matrix nx nx ℝ) (i j : nx) :
    kalmanPriorCov A B Q PPost i j = (A * PPost * Aᵀ + B * Q * Bᵀ) i j := by
  rw [kalmanPriorCov_def]

omit [Fintype nw] in
/-- Posterior state mean update `μ⁺ = A μ⁺ + K (y - C μ⁻)`. -/
noncomputable def kalmanPostMean (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (μPost : nx → ℝ) (PPrior : Matrix nx nx ℝ) (y : ny → ℝ) : nx → ℝ :=
  kalmanPriorMean A μPost +
    kalmanGain PPrior C R *ᵥ (y - C *ᵥ kalmanPriorMean A μPost)

omit [Fintype nw] in
/-- Definitional expansion of `kalmanPostMean`. -/
theorem kalmanPostMean_def (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (μPost : nx → ℝ) (PPrior : Matrix nx nx ℝ) (y : ny → ℝ) :
    kalmanPostMean A C R μPost PPrior y =
      kalmanPriorMean A μPost +
        kalmanGain PPrior C R *ᵥ (y - C *ᵥ kalmanPriorMean A μPost) := by
  unfold kalmanPostMean; rfl

omit [Fintype nw] in
/-- Entrywise evaluation of `kalmanPostMean`. -/
@[simp, grind =]
lemma kalmanPostMean_apply (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (μPost : nx → ℝ) (PPrior : Matrix nx nx ℝ) (y : ny → ℝ) (i : nx) :
    kalmanPostMean A C R μPost PPrior y i =
      (kalmanPriorMean A μPost +
        kalmanGain PPrior C R *ᵥ (y - C *ᵥ kalmanPriorMean A μPost)) i := by
  rw [kalmanPostMean_def]

omit [Fintype nw] in
/-- Posterior error covariance update `P⁺ = (I - K C) P⁻`. -/
noncomputable def kalmanPostCov [DecidableEq nx] (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (PPrior : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  ((1 : Matrix nx nx ℝ) - kalmanGain PPrior C R * C) * PPrior

omit [Fintype nw] in
/-- Definitional expansion of `kalmanPostCov`. -/
theorem kalmanPostCov_def [DecidableEq nx] (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (PPrior : Matrix nx nx ℝ) :
    kalmanPostCov C R PPrior = ((1 : Matrix nx nx ℝ) - kalmanGain PPrior C R * C) * PPrior := by
  unfold kalmanPostCov; rfl

omit [Fintype nw] in
/-- Entrywise evaluation of `kalmanPostCov`. -/
@[simp, grind =]
lemma kalmanPostCov_apply [DecidableEq nx] (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (PPrior : Matrix nx nx ℝ) (i j : nx) :
    kalmanPostCov C R PPrior i j =
      (((1 : Matrix nx nx ℝ) - kalmanGain PPrior C R * C) * PPrior) i j := by
  rw [kalmanPostCov_def]

/-- One-step state of the discrete-time Kalman filter at time `k`: prior and posterior means and
error covariances. -/
@[ext]
structure KalmanFilterIterate (nx : Type*) where
  /-- Prior state mean estimate `μ_k⁻`. -/
  μPrior : nx → ℝ
  /-- Posterior state mean estimate `μ_k⁺`. -/
  μPost : nx → ℝ
  /-- Prior error covariance matrix `P_k⁻`. -/
  PPrior : Matrix nx nx ℝ
  /-- Posterior error covariance matrix `P_k⁺`. -/
  PPost : Matrix nx nx ℝ

/-- Recursive sequence of Kalman filter estimates `(μ_k⁻, μ_k⁺, P_k⁻, P_k⁺)` indexed by `k : ℕ`,
initialized at `μ_0⁺ = μ₀`, `P_0⁺ = P₀`, `μ_0⁻ = A μ₀`, and `P_0⁻ = A P₀ Aᵀ + B Q Bᵀ`. -/
noncomputable def kalmanFilterSeq [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ)
    (μ₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (y : ℕ → ny → ℝ) : ℕ → KalmanFilterIterate nx
  | 0 =>
      { μPrior := kalmanPriorMean A μ₀
        μPost := μ₀
        PPrior := kalmanPriorCov A B Q P₀
        PPost := P₀ }
  | k + 1 =>
      let prev := kalmanFilterSeq A B C Q R μ₀ P₀ y k
      let PPrior := kalmanPriorCov A B Q prev.PPost
      { μPrior := kalmanPriorMean A prev.μPost
        μPost := kalmanPostMean A C R prev.μPost PPrior (y (k + 1))
        PPrior := PPrior
        PPost := kalmanPostCov C R PPrior }

/-- Zero-step evaluation of `kalmanFilterSeq`. -/
@[simp, grind =]
lemma kalmanFilterSeq_zero [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ)
    (μ₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (y : ℕ → ny → ℝ) :
    kalmanFilterSeq A B C Q R μ₀ P₀ y 0 =
      { μPrior := kalmanPriorMean A μ₀
        μPost := μ₀
        PPrior := kalmanPriorCov A B Q P₀
        PPost := P₀ } := by
  unfold kalmanFilterSeq; rfl

/-- Successor-step evaluation of `kalmanFilterSeq`. -/
@[simp, grind =]
lemma kalmanFilterSeq_succ [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ)
    (μ₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (y : ℕ → ny → ℝ) (k : ℕ) :
    kalmanFilterSeq A B C Q R μ₀ P₀ y (k + 1) =
      let prev := kalmanFilterSeq A B C Q R μ₀ P₀ y k
      let PPrior := kalmanPriorCov A B Q prev.PPost
      { μPrior := kalmanPriorMean A prev.μPost
        μPost := kalmanPostMean A C R prev.μPost PPrior (y (k + 1))
        PPrior := PPrior
        PPost := kalmanPostCov C R PPrior } := by
  rw [kalmanFilterSeq]

end KalmanFilterDefs

/-! ### 2. Joseph Form, Symmetry, and DARE Reduction of the Kalman Covariance Recursion -/

section KalmanDARE

variable {nx nw ny : Type*} [Fintype nx] [Fintype nw] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

omit [Fintype nw] in
/-- **Joseph-form covariance update identity**: when `P` and `R` are symmetric and
`C * P * Cᵀ + R` is invertible, `kalmanPostCov C R P` equals the manifestly symmetric Joseph form
`(1 - K * C) * P * (1 - K * C)ᵀ + K * R * Kᵀ`. -/
theorem kalmanPostCov_eq_joseph (C : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hP : P.IsSymm) (hS : IsUnit (C * P * Cᵀ + R)) :
    kalmanPostCov C R P =
      (1 - kalmanGain P C R * C) * P * (1 - kalmanGain P C R * C)ᵀ +
        kalmanGain P C R * R * (kalmanGain P C R)ᵀ := by
  set K := kalmanGain P C R
  set S := C * P * Cᵀ + R
  have hKS : K * S = P * Cᵀ := by
    dsimp only [K]
    rw [kalmanGain_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.mul_one]
  have hSsym : S.IsSymm := by
    dsimp only [S]
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, hR.eq, Matrix.mul_assoc]
  have hSKt : S * Kᵀ = C * P := by
    have h1 := congrArg Matrix.transpose hKS
    rw [Matrix.transpose_mul, hSsym.eq, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP.eq] at h1
    exact h1
  have hexpand :
      ((1 : Matrix nx nx ℝ) - K * C) * P * ((1 : Matrix nx nx ℝ) - K * C)ᵀ + K * R * Kᵀ =
        ((1 : Matrix nx nx ℝ) - K * C) * P - (P * Cᵀ - K * S) * Kᵀ := by
    dsimp only [S]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hexpand, hKS, sub_self, Matrix.zero_mul, sub_zero, kalmanPostCov_def]

omit [Fintype nw] in
/-- Symmetry preservation of `kalmanPostCov`. -/
theorem isSymm_kalmanPostCov (C : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hP : P.IsSymm) (hS : IsUnit (C * P * Cᵀ + R)) :
    (kalmanPostCov C R P).IsSymm := by
  rw [kalmanPostCov_eq_joseph C hR hP hS, Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq,
    Matrix.mul_assoc, Matrix.mul_assoc]

omit [Fintype nw] in
/-- Positive-semidefiniteness preservation of `kalmanPostCov` when `R ≻ 0` and `P ⪰ 0`. -/
theorem posSemidef_kalmanPostCov (C : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) :
    (kalmanPostCov C R P).PosSemidef := by
  have hS : IsUnit (C * P * Cᵀ + R) := by
    rw [add_comm]
    exact (hR.add_posSemidef (hP.mul_mul_conjTranspose_same C)).isUnit
  have hRsym : R.IsSymm := hR.isHermitian
  have hPsym : P.IsSymm := hP.isHermitian
  rw [kalmanPostCov_eq_joseph C hRsym hPsym hS]
  exact (hP.mul_mul_conjTranspose_same _).add (hR.posSemidef.mul_mul_conjTranspose_same _)

omit [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
/-- Positive-semidefiniteness preservation of `kalmanPriorCov` when `Q ⪰ 0` and `P ⪰ 0`. -/
theorem posSemidef_kalmanPriorCov (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ)
    {Q : Matrix nw nw ℝ} {P : Matrix nx nx ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef) :
    (kalmanPriorCov A B Q P).PosSemidef := by
  rw [kalmanPriorCov_def]
  exact (hP.mul_mul_conjTranspose_same A).add (hQ.mul_mul_conjTranspose_same B)

/-- **One-step prior covariance propagation equals `Matrix.riccatiStep`**:
`A * kalmanPostCov C R P * Aᵀ + B * Q * Bᵀ = Matrix.riccatiStep Aᵀ Cᵀ (B * Q * Bᵀ) R P`. -/
theorem kalmanPriorCov_kalmanPostCov_eq_riccatiStep (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ)
    (C : Matrix ny nx ℝ) (Q : Matrix nw nw ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    kalmanPriorCov A B Q (kalmanPostCov C R P) =
      Matrix.riccatiStep Aᵀ Cᵀ (B * Q * Bᵀ) R P := by
  rw [kalmanPriorCov_def, kalmanPostCov_def, kalmanGain_def, Matrix.riccatiStep_def,
    Matrix.lqrControlHessian_def]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  rw [add_comm (C * (P * Cᵀ)) R, add_comm (B * (Q * Bᵀ)) (A * (P * Aᵀ)), sub_add_eq_add_sub]

omit [Fintype nw] [DecidableEq nx] in
/-- Residual of the steady-state Kalman filter Discrete Algebraic Riccati Equation (DARE):
`A P Aᵀ - P - A P Cᵀ (R + C P Cᵀ)⁻¹ C P Aᵀ + Q`. -/
noncomputable def dareResidual (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  A * P * Aᵀ - P - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q

omit [Fintype nw] [DecidableEq nx] in
/-- Definitional expansion of `dareResidual`. -/
theorem dareResidual_def (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    dareResidual A C Q R P =
      A * P * Aᵀ - P - A * P * Cᵀ * (R + C * P * Cᵀ)⁻¹ * C * P * Aᵀ + Q := by
  unfold dareResidual; rfl

omit [Fintype nw] [DecidableEq nx] in
/-- A matrix `P` is a positive-definite DARE solution for `(A, C, Q, R)` if `P.PosDef` and
`dareResidual A C Q R P = 0`. -/
def IsDARESolution (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) : Prop :=
  P.PosDef ∧ dareResidual A C Q R P = 0

omit [Fintype nw] [DecidableEq nx] in
/-- Definitional unfolding of `IsDARESolution`. -/
theorem isDARESolution_def (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    IsDARESolution A C Q R P = (P.PosDef ∧ dareResidual A C Q R P = 0) := by
  unfold IsDARESolution; rfl

omit [Fintype nw] [DecidableEq nx] in
/-- Exact algebraic equivalence between `dareResidual A C Q R P` and
`Matrix.riccatiStep Aᵀ Cᵀ Q R P - P`. -/
theorem dareResidual_eq_riccatiStep_sub (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    dareResidual A C Q R P = Matrix.riccatiStep Aᵀ Cᵀ Q R P - P := by
  rw [dareResidual_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  abel

omit [Fintype nw] in
/-- Any positive-definite stabilizing solution of the dual Riccati equation for `(Aᵀ, Cᵀ)` is a
positive-definite DARE solution for `(A, C)`. -/
theorem isDARESolution_of_posDef_of_isStabilizingDARE {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hP : P.PosDef) (hstab : Matrix.IsStabilizingDARE Aᵀ Cᵀ Q R P) :
    IsDARESolution A C Q R P := by
  rw [Matrix.isStabilizingDARE_iff] at hstab
  refine ⟨hP, ?_⟩
  rw [dareResidual_eq_riccatiStep_sub, hstab.2.1, sub_self]

/-- **Existence and uniqueness of the steady-state Kalman covariance DARE solution** under
detectability of `(A, C)` and stabilizability of `(A, B * Q_sqrt)` (where `Q = Q_sqrt * Q_sqrtᵀ`,
matching `[A, C]` detectable and `[A, B Q^{1/2}]` stabilizable in Section 6.1). -/
theorem existsUnique_kalmanDARE_of_detectable_stabilizable {A : Matrix nx nx ℝ}
    {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ} {Q_sqrt : Matrix nw nw ℝ} {R : Matrix ny ny ℝ}
    (hR : R.PosDef) (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (B * Q_sqrt)) :
    ∃! P : Matrix nx nx ℝ,
      Matrix.IsStabilizingDARE Aᵀ Cᵀ ((B * Q_sqrt) * (B * Q_sqrt)ᵀ) R P := by
  have hdet' : Matrix.IsStabilizable Aᵀ Cᵀ :=
    Matrix.isDetectable_iff_isStabilizable_transpose.mp hdet
  have hstab' : Matrix.IsDetectable Aᵀ (B * Q_sqrt)ᵀ :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mp hstab
  simpa only [Matrix.transpose_transpose] using
    Matrix.existsUnique_isStabilizingDARE hR hdet' hstab'

end KalmanDARE

/-! ### 3. Loewner Order and Spectral / Singular-Value Bounds -/

section SpectralLoewnerBounds

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

omit [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny] in
/-- Loewner order characterization `M ≤ N ↔ (N - M).PosSemidef`. -/
private lemma le_iff_posSemidef_sub (M N : Matrix nx nx ℝ) :
    M ≤ N ↔ (N - M).PosSemidef :=
  Matrix.le_iff

omit [Fintype ny] [DecidableEq ny] in
/-- Scalar lower bound `c • 1 ≤ M` holds for symmetric `M` on a nonempty index type iff
`c ≤ λ_min(M)`. -/
theorem smul_one_le_iff_minEigenvalue [Nonempty nx] {M : Matrix nx nx ℝ}
    (hM : M.IsHermitian) (c : ℝ) :
    c • (1 : Matrix nx nx ℝ) ≤ M ↔ c ≤ hM.minEigenvalue := by
  have hsub : (M - c • (1 : Matrix nx nx ℝ)).IsHermitian :=
    hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  rw [le_iff_posSemidef_sub, hsub.posSemidef_iff_minEigenvalue_nonneg]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    have hpsd : (M - c • (1 : Matrix nx nx ℝ)).PosSemidef :=
      hsub.posSemidef_iff_minEigenvalue_nonneg.mpr h
    set v : nx → ℝ := (hM.eigenvectorBasis i).ofLp
    have hv_quad : 0 ≤ v ⬝ᵥ ((M - c • (1 : Matrix nx nx ℝ)) *ᵥ v) :=
      hpsd.dotProduct_mulVec_nonneg v
    have hvec : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn := hM.eigenvectorBasis.norm_eq_one i
      have hsq : ‖hM.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, dotProduct, Real.norm_eq_abs, sq]
      rw [← hsq, hn, one_pow]
    rw [Matrix.sub_mulVec, hvec, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul,
      dotProduct_smul, hv_norm, smul_eq_mul, mul_one, sub_nonneg] at hv_quad
    exact hv_quad.trans_eq hi
  · intro hc
    rw [← hsub.posSemidef_iff_minEigenvalue_nonneg]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsub fun x ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    exact (mul_le_mul_of_nonneg_right hc hxx).trans (hM.minEigenvalue_mul_dotProduct_le x)

omit [Fintype ny] [DecidableEq ny] in
/-- Scalar upper bound `M ≤ c • 1` holds for symmetric `M` on a nonempty index type iff
`λ_max(M) ≤ c`. -/
theorem le_smul_one_iff_maxEigenvalue [Nonempty nx] {M : Matrix nx nx ℝ}
    (hM : M.IsHermitian) (c : ℝ) :
    M ≤ c • (1 : Matrix nx nx ℝ) ↔ hM.maxEigenvalue ≤ c := by
  have hneg : (-c) • (1 : Matrix nx nx ℝ) ≤ -M ↔ -c ≤ hM.neg.minEigenvalue :=
    smul_one_le_iff_minEigenvalue hM.neg (-c)
  rw [hM.minEigenvalue_neg] at hneg
  constructor
  · intro h
    have h1 : (-c) • (1 : Matrix nx nx ℝ) ≤ -M := by
      rw [le_iff_posSemidef_sub] at h ⊢
      simpa [sub_eq_add_neg, add_comm] using h
    linarith [hneg.mp h1]
  · intro hc
    have h1 : (-c) • (1 : Matrix nx nx ℝ) ≤ -M := hneg.mpr (by linarith)
    rw [le_iff_posSemidef_sub] at h1 ⊢
    simpa [sub_eq_add_neg, add_comm] using h1

omit [Fintype ny] [DecidableEq ny] in
/-- **Inverse Loewner eigenvalue bound (Section 5.2, Eq. (13))**: for positive-definite `P` on a
nonempty index type, `P⁻¹ ≤ λ_min(P)⁻¹ • 1`. -/
theorem posDef_inv_le_minEigenvalue_inv_smul_one [Nonempty nx] {P : Matrix nx nx ℝ}
    (hP : P.PosDef) :
    P⁻¹ ≤ (hP.isHermitian.minEigenvalue)⁻¹ • (1 : Matrix nx nx ℝ) := by
  rw [le_smul_one_iff_maxEigenvalue hP.inv.isHermitian, hP.maxEigenvalue_inv]

/-- **Gram matrix singular-value upper bound**: for any matrix `B : Matrix nx ny ℝ`,
`B * Bᵀ ≤ σ₁(B)² • 1`, where `σ₁(B) = B.toEuclideanLin.singularValues 0`. -/
theorem mul_transpose_le_sq_singularValues_zero (B : Matrix nx ny ℝ) :
    B * Bᵀ ≤ ((B.toEuclideanLin.singularValues 0) ^ 2) • (1 : Matrix nx nx ℝ) := by
  rw [le_iff_posSemidef_sub]
  have hsym : (((B.toEuclideanLin.singularValues 0) ^ 2) • (1 : Matrix nx nx ℝ) -
      B * Bᵀ).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (Matrix.posSemidef_transpose_mul_self Bᵀ).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hnorm_sq : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) =
      ‖Bᵀ.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hquad : x ⬝ᵥ ((B * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  let Adj := LinearMap.adjoint (Matrix.toEuclideanLin B)
  have hadj_eq : Adj (WithLp.toLp 2 x) = Bᵀ.toEuclideanLin (WithLp.toLp 2 x) := by
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change x ⬝ᵥ (B *ᵥ y.ofLp) = (Bᵀ *ᵥ x) ⬝ᵥ y.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
  have hspan : WithLp.toLp 2 x ∈ Adj.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    exfalso
    exact hi (Nat.zero_le _)
  have hop : ‖Bᵀ.toEuclideanLin (WithLp.toLp 2 x)‖ ≤
      B.toEuclideanLin.singularValues 0 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ nx)‖ := by
    rw [← hadj_eq]
    calc ‖Adj (WithLp.toLp 2 x)‖
        ≤ Adj.singularValues 0 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ nx)‖ :=
          Adj.norm_apply_le_singularValues_mul_norm hspan
      _ = B.toEuclideanLin.singularValues 0 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ nx)‖ := by
          rw [LinearMap.singularValues_adjoint]
  have hx_norm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ nx)‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hquad, hnorm_sq, ← hx_norm]
  calc ‖Bᵀ.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2
      ≤ (B.toEuclideanLin.singularValues 0 *
          ‖(WithLp.toLp 2 x : EuclideanSpace ℝ nx)‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (mul_nonneg (B.toEuclideanLin.singularValues_nonneg 0) (norm_nonneg _))]
          exact hop)
    _ = B.toEuclideanLin.singularValues 0 ^ 2 *
          ‖(WithLp.toLp 2 x : EuclideanSpace ℝ nx)‖ ^ 2 := by ring

/-- **Congruence spectral-singular-value bound (Section 5.2, Eq. (14))**: for any
`B : Matrix nx ny ℝ` and positive-semidefinite `S : Matrix ny ny ℝ` on a nonempty index type `ny`,
`B * S * Bᵀ ≤ (λ_max(S) * σ₁(B)²) • 1`. -/
theorem mul_posSemidef_mul_transpose_le [Nonempty ny] (B : Matrix nx ny ℝ)
    {S : Matrix ny ny ℝ} (hS : S.PosSemidef) :
    B * S * Bᵀ ≤
      (hS.isHermitian.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2) •
        (1 : Matrix nx nx ℝ) := by
  have hS_le : S ≤ hS.isHermitian.maxEigenvalue • (1 : Matrix ny ny ℝ) :=
    (le_smul_one_iff_maxEigenvalue hS.isHermitian _).mpr le_rfl
  have hmax_nonneg : 0 ≤ hS.isHermitian.maxEigenvalue :=
    le_trans (hS.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hS)
      hS.isHermitian.minEigenvalue_le_maxEigenvalue
  have hconj : B * S * Bᵀ ≤
      hS.isHermitian.maxEigenvalue • (B * Bᵀ) := by
    rw [le_iff_posSemidef_sub] at hS_le ⊢
    have hrew : hS.isHermitian.maxEigenvalue • (B * Bᵀ) - B * S * Bᵀ =
        B * (hS.isHermitian.maxEigenvalue • (1 : Matrix ny ny ℝ) - S) * Bᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hrew]
    exact hS_le.mul_mul_conjTranspose_same B
  have hgram : hS.isHermitian.maxEigenvalue • (B * Bᵀ) ≤
      (hS.isHermitian.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2) •
        (1 : Matrix nx nx ℝ) := by
    have hg := mul_transpose_le_sq_singularValues_zero B
    rw [le_iff_posSemidef_sub] at hg ⊢
    have hrew : (hS.isHermitian.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2) •
        (1 : Matrix nx nx ℝ) - hS.isHermitian.maxEigenvalue • (B * Bᵀ) =
        hS.isHermitian.maxEigenvalue •
          (((B.toEuclideanLin.singularValues 0) ^ 2) • (1 : Matrix nx nx ℝ) - B * Bᵀ) := by
      rw [smul_sub, smul_smul]
    rw [hrew]
    exact hg.smul hmax_nonneg
  exact hconj.trans hgram

end SpectralLoewnerBounds

/-- Positive definiteness of `P + δ • (B * S * Bᵀ)` whenever `P ≻ 0`, `S ⪰ 0`, and `0 ≤ δ`. -/
theorem posDef_add_smul_mul_posSemidef_mul_transpose {nx ny : Type*} [Finite nx] [Fintype ny]
    {P : Matrix nx nx ℝ} {S : Matrix ny ny ℝ} (hP : P.PosDef) (hS : S.PosSemidef)
    (B : Matrix nx ny ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (P + δ • (B * S * Bᵀ)).PosDef := by
  have := Fintype.ofFinite nx
  exact hP.add_posSemidef ((hS.mul_mul_conjTranspose_same B).smul hδ)

end Papers.arxiv_2003_06029
