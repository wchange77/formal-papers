module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02777.Defs

/-!
# Trajectory Datasets, Orthogonal Projectors, and Data Estimators (`arXiv:2408.02777`)

This module defines the `TrajectoryDataset` record together with its Hankel data blocks
(`U0T`, `X0T`, `X1T`, `Ξ0T`, `Smat`), realization and persistency-of-excitation predicates
(`IsRealizationOf`, `HasPEData`), complementary orthogonal data projectors (`dataRowProj`,
`dataNullProj`), maximum-likelihood and certainty-equivalence estimators (`mleNoiseEst`,
`mleCovEst`, `ceSystemEst`, `ceEstB`, `ceEstA`, `noiseEstError`, `modelEstError`), and
data-driven mean-dynamics blocks (`dataMeanMatrix`, `dataMeanFv`, `dataMeanFμ`,
`IsDDMSConstraintValid`).

## Main declarations

- `Papers.arxiv_2408_02777.TrajectoryDataset`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.U0T`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.X0T`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.X1T`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.Ξ0T`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.Smat`.
- `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.HasPEData`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.HasPEData.Smat_mul_pinv`.
- `Papers.arxiv_2408_02777.TrajectoryDataset.dataRowProj`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.dataNullProj`.
- `Papers.arxiv_2408_02777.TrajectoryDataset.mleNoiseEst`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.mleCovEst`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.ceSystemEst`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.ceEstB`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.ceEstA`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.noiseEstError`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.modelEstError`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.dataMeanMatrix`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.dataMeanFv`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.dataMeanFμ`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsDDMSConstraintValid`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02777

open Matrix

/-- Collected $T$-step trajectory dataset $\mathbb{D} = \{u_k^{(d)}, x_k^{(d)}, \xi_k^{(d)}\}$. -/
@[ext]
structure TrajectoryDataset (n m T : ℕ) where
  /-- Collected control input samples $\{u_k^{(d)}\}_{k=0}^{T-1}$ in $\mathbb{R}^m$. -/
  uData : Fin T → Fin m → ℝ
  /-- Collected state trajectory samples $\{x_k^{(d)}\}_{k=0}^{T}$ in $\mathbb{R}^n$. -/
  xData : Fin (T + 1) → Fin n → ℝ
  /-- Realized process disturbance sequence $\{\xi_k^{(d)}\}_{k=0}^{T-1}$ in $\mathbb{R}^n$. -/
  ξData : Fin T → Fin n → ℝ

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- Depth-$1$ input data Hankel matrix $U_{0,T} \in \mathbb{R}^{m \times T}$. -/
def U0T (D : TrajectoryDataset n m T) : Matrix (Fin m) (Fin T) ℝ :=
  Matrix.of fun i k ↦ D.uData k i

/-- Definitional expansion of `TrajectoryDataset.U0T`. -/
theorem U0T_def (D : TrajectoryDataset n m T) :
    D.U0T = Matrix.of fun i k ↦ D.uData k i := rfl

@[simp, grind =]
lemma U0T_apply (D : TrajectoryDataset n m T) (i : Fin m) (k : Fin T) :
    D.U0T i k = D.uData k i := rfl

/-- Depth-$1$ state data Hankel matrix $X_{0,T} \in \mathbb{R}^{n \times T}$. -/
def X0T (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i k ↦ D.xData (Fin.castSucc k) i

/-- Definitional expansion of `TrajectoryDataset.X0T`. -/
theorem X0T_def (D : TrajectoryDataset n m T) :
    D.X0T = Matrix.of fun i k ↦ D.xData (Fin.castSucc k) i := rfl

@[simp, grind =]
lemma X0T_apply (D : TrajectoryDataset n m T) (i : Fin n) (k : Fin T) :
    D.X0T i k = D.xData (Fin.castSucc k) i := rfl

/-- Shifted depth-$1$ state data Hankel matrix $X_{1,T} \in \mathbb{R}^{n \times T}$. -/
def X1T (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i k ↦ D.xData (Fin.succ k) i

/-- Definitional expansion of `TrajectoryDataset.X1T`. -/
theorem X1T_def (D : TrajectoryDataset n m T) :
    D.X1T = Matrix.of fun i k ↦ D.xData (Fin.succ k) i := rfl

@[simp, grind =]
lemma X1T_apply (D : TrajectoryDataset n m T) (i : Fin n) (k : Fin T) :
    D.X1T i k = D.xData (Fin.succ k) i := rfl

/-- Depth-$1$ disturbance realization Hankel matrix $\Xi_{0,T} \in \mathbb{R}^{n \times T}$. -/
def Ξ0T (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i k ↦ D.ξData k i

/-- Definitional expansion of `TrajectoryDataset.Ξ0T`. -/
theorem Ξ0T_def (D : TrajectoryDataset n m T) :
    D.Ξ0T = Matrix.of fun i k ↦ D.ξData k i := rfl

@[simp, grind =]
lemma Ξ0T_apply (D : TrajectoryDataset n m T) (i : Fin n) (k : Fin T) :
    D.Ξ0T i k = D.ξData k i := rfl

/-- Augmented input-state Hankel data matrix $\mathcal{S} = [U_{0,T}^\top \ X_{0,T}^\top]^\top$. -/
def Smat (D : TrajectoryDataset n m T) : Matrix (Fin m ⊕ Fin n) (Fin T) ℝ :=
  Matrix.fromRows D.U0T D.X0T

/-- Definitional expansion of `TrajectoryDataset.Smat`. -/
theorem Smat_def (D : TrajectoryDataset n m T) :
    D.Smat = Matrix.fromRows D.U0T D.X0T := rfl

@[simp, grind =]
lemma Smat_apply_inl (D : TrajectoryDataset n m T) (i : Fin m) (k : Fin T) :
    D.Smat (Sum.inl i) k = D.uData k i := rfl

@[simp, grind =]
lemma Smat_apply_inr (D : TrajectoryDataset n m T) (i : Fin n) (k : Fin T) :
    D.Smat (Sum.inr i) k = D.xData (Fin.castSucc k) i := rfl

/-- Dataset realization predicate $x_{k+1}^{(d)} = A x_k^{(d)} + B u_k^{(d)} + \xi_k^{(d)}$. -/
def IsRealizationOf (D : TrajectoryDataset n m T) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ k : Fin T, D.xData (Fin.succ k) = A *ᵥ D.xData (Fin.castSucc k) + B *ᵥ D.uData k + D.ξData k

/-- Definitional equivalence for `TrajectoryDataset.IsRealizationOf`. -/
theorem isRealizationOf_def (D : TrajectoryDataset n m T) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    D.IsRealizationOf A B ↔
      ∀ k : Fin T,
        D.xData (Fin.succ k) = A *ᵥ D.xData (Fin.castSucc k) + B *ᵥ D.uData k + D.ξData k :=
  Iff.rfl

@[simp, grind =]
lemma isRealizationOf_iff {D : TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    D.IsRealizationOf A B ↔
      ∀ k : Fin T,
        D.xData (Fin.succ k) = A *ᵥ D.xData (Fin.castSucc k) + B *ᵥ D.uData k + D.ξData k :=
  Iff.rfl

/-- Matrix realization equation $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$. -/
theorem IsRealizationOf.X1T_eq {D : TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (h : D.IsRealizationOf A B) :
    D.X1T = A * D.X0T + B * D.U0T + D.Ξ0T := by
  ext i k
  have hk := congrFun (h k) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk

/-- Compact augmented realization equation $X_{1,T} = [B \ A] \mathcal{S} + \Xi_{0,T}$. -/
theorem IsRealizationOf.X1T_eq_fromCols_mul_Smat {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} (h : D.IsRealizationOf A B) :
    D.X1T = Matrix.fromCols B A * D.Smat + D.Ξ0T := by
  rw [h.X1T_eq, Smat_def, Matrix.fromCols_mul_fromRows, add_comm (A * D.X0T) (B * D.U0T)]

/-- Noiseless data equation $X_{1,T} - \Xi_{0,T} = [B \ A] \mathcal{S}$. -/
theorem IsRealizationOf.X1T_sub_Ξ0T_eq {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} (h : D.IsRealizationOf A B) :
    D.X1T - D.Ξ0T = Matrix.fromCols B A * D.Smat := by
  rw [h.X1T_eq_fromCols_mul_Smat, add_sub_cancel_right]

/-- Persistency of excitation condition $\mathrm{rank}(\mathcal{S}) = m + n$. -/
def HasPEData (D : TrajectoryDataset n m T) : Prop :=
  D.Smat.rank = m + n

/-- Definitional equivalence for `TrajectoryDataset.HasPEData`. -/
theorem hasPEData_def (D : TrajectoryDataset n m T) :
    D.HasPEData ↔ D.Smat.rank = m + n := Iff.rfl

@[simp, grind =]
lemma hasPEData_iff {D : TrajectoryDataset n m T} :
    D.HasPEData ↔ D.Smat.rank = m + n := Iff.rfl

/-- Under `D.HasPEData`, $\mathcal{S} \mathcal{S}^\dagger = I_{m+n}$. -/
theorem HasPEData.Smat_mul_pinv {D : TrajectoryDataset n m T} (hPE : D.HasPEData) :
    D.Smat * D.Smat.pinv = 1 := by
  have hcard : D.Smat.rank = Fintype.card (Fin m ⊕ Fin n) := by
    simpa [Fintype.card_sum, Fintype.card_fin] using hPE
  have hUnit : IsUnit (D.Smat * D.Smatᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card D.Smat).mpr hcard
  have hInj : Function.Injective D.Smat.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective D.Smat).mp hUnit
  have hdet : IsUnit (D.Smat * D.Smatᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [Matrix.pinv_eq_of_vecMul_injective hInj, ← Matrix.mul_assoc]
  exact (D.Smat * D.Smatᴴ).mul_nonsing_inv hdet

/-- Row-space orthogonal projector $\mathcal{P} = \mathcal{S}^\dagger \mathcal{S}$. -/
noncomputable def dataRowProj (D : TrajectoryDataset n m T) : Matrix (Fin T) (Fin T) ℝ :=
  D.Smat.pinv * D.Smat

/-- Definitional expansion of `TrajectoryDataset.dataRowProj`. -/
theorem dataRowProj_def (D : TrajectoryDataset n m T) :
    D.dataRowProj = D.Smat.pinv * D.Smat := rfl

/-- Right-nullspace orthogonal projector $\Gamma = I_T - \mathcal{S}^\dagger \mathcal{S}$. -/
noncomputable def dataNullProj (D : TrajectoryDataset n m T) : Matrix (Fin T) (Fin T) ℝ :=
  1 - D.Smat.pinv * D.Smat

/-- Definitional expansion of `TrajectoryDataset.dataNullProj`. -/
theorem dataNullProj_def (D : TrajectoryDataset n m T) :
    D.dataNullProj = 1 - D.Smat.pinv * D.Smat := rfl

/-- The row-space projector $\mathcal{P}$ is symmetric. -/
@[simp]
theorem dataRowProj_transpose (D : TrajectoryDataset n m T) :
    D.dataRowProjᵀ = D.dataRowProj := by
  simpa [dataRowProj] using (Matrix.isHermitian_pinv_mul D.Smat).eq

/-- The row-space projector $\mathcal{P}$ is idempotent. -/
@[simp]
theorem dataRowProj_mul_self (D : TrajectoryDataset n m T) :
    D.dataRowProj * D.dataRowProj = D.dataRowProj := by
  calc
    (D.Smat.pinv * D.Smat) * (D.Smat.pinv * D.Smat)
      = (D.Smat.pinv * D.Smat * D.Smat.pinv) * D.Smat := by simp only [Matrix.mul_assoc]
    _ = D.Smat.pinv * D.Smat := by rw [Matrix.pinv_mul_self_mul_pinv]

/-- The nullspace projector $\Gamma$ is symmetric. -/
@[simp]
theorem dataNullProj_transpose (D : TrajectoryDataset n m T) :
    D.dataNullProjᵀ = D.dataNullProj := by
  change (1 - D.dataRowProj)ᵀ = 1 - D.dataRowProj
  rw [Matrix.transpose_sub, Matrix.transpose_one, D.dataRowProj_transpose]

/-- The nullspace projector $\Gamma$ is idempotent. -/
@[simp]
theorem dataNullProj_mul_self (D : TrajectoryDataset n m T) :
    D.dataNullProj * D.dataNullProj = D.dataNullProj := by
  change (1 - D.dataRowProj) * (1 - D.dataRowProj) = 1 - D.dataRowProj
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, D.dataRowProj_mul_self,
    sub_self, sub_zero]

/-- Orthogonality $\mathcal{P} \Gamma = 0$. -/
@[simp]
theorem dataRowProj_mul_dataNullProj (D : TrajectoryDataset n m T) :
    D.dataRowProj * D.dataNullProj = 0 := by
  change D.dataRowProj * (1 - D.dataRowProj) = 0
  rw [Matrix.mul_sub, Matrix.mul_one, D.dataRowProj_mul_self, sub_self]

/-- Orthogonality $\Gamma \mathcal{P} = 0$. -/
@[simp]
theorem dataNullProj_mul_dataRowProj (D : TrajectoryDataset n m T) :
    D.dataNullProj * D.dataRowProj = 0 := by
  change (1 - D.dataRowProj) * D.dataRowProj = 0
  rw [Matrix.sub_mul, Matrix.one_mul, D.dataRowProj_mul_self, sub_self]

/-- Annihilation $\mathcal{S} \Gamma = 0$. -/
@[simp]
theorem Smat_mul_dataNullProj (D : TrajectoryDataset n m T) :
    D.Smat * D.dataNullProj = 0 := by
  rw [dataNullProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self, sub_self]

/-- Annihilation $\Gamma \mathcal{S}^\dagger = 0$. -/
@[simp]
theorem dataNullProj_mul_pinv (D : TrajectoryDataset n m T) :
    D.dataNullProj * D.Smat.pinv = 0 := by
  rw [dataNullProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.pinv_mul_self_mul_pinv, sub_self]

/-- Model-free consistency identity $(X_{1,T} - \Xi_{0,T}) \Gamma = 0$. -/
theorem IsRealizationOf.X1T_sub_Ξ0T_mul_dataNullProj {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} (h : D.IsRealizationOf A B) :
    (D.X1T - D.Ξ0T) * D.dataNullProj = 0 := by
  rw [h.X1T_sub_Ξ0T_eq, Matrix.mul_assoc, D.Smat_mul_dataNullProj, Matrix.mul_zero]

/-- Maximum-likelihood noise realization estimator $\hat{\Xi}_{0,T} = X_{1,T} \Gamma$. -/
noncomputable def mleNoiseEst (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin T) ℝ :=
  D.X1T * D.dataNullProj

/-- Definitional expansion of `TrajectoryDataset.mleNoiseEst`. -/
theorem mleNoiseEst_def (D : TrajectoryDataset n m T) :
    D.mleNoiseEst = D.X1T * D.dataNullProj := rfl

/-- Maximum-likelihood disturbance covariance estimator
$\Sigma_\xi^\star = \frac{1}{T} X_{1,T} \Gamma X_{1,T}^\top$. -/
noncomputable def mleCovEst (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (T : ℝ)) • (D.X1T * D.dataNullProj * D.X1Tᵀ)

/-- Definitional expansion of `TrajectoryDataset.mleCovEst`. -/
theorem mleCovEst_def (D : TrajectoryDataset n m T) :
    D.mleCovEst = (1 / (T : ℝ)) • (D.X1T * D.dataNullProj * D.X1Tᵀ) := rfl

/-- Certainty-equivalence least-squares system matrix estimator $[\hat{B} \ \hat{A}] =
X_{1,T} \mathcal{S}^\dagger$. -/
noncomputable def ceSystemEst (D : TrajectoryDataset n m T) :
    Matrix (Fin n) (Fin m ⊕ Fin n) ℝ :=
  D.X1T * D.Smat.pinv

/-- Definitional expansion of `TrajectoryDataset.ceSystemEst`. -/
theorem ceSystemEst_def (D : TrajectoryDataset n m T) :
    D.ceSystemEst = D.X1T * D.Smat.pinv := rfl

/-- Certainty-equivalence input matrix estimator $\hat{B}$. -/
noncomputable def ceEstB (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin m) ℝ :=
  D.ceSystemEst.submatrix id Sum.inl

/-- Definitional expansion of `TrajectoryDataset.ceEstB`. -/
theorem ceEstB_def (D : TrajectoryDataset n m T) :
    D.ceEstB = D.ceSystemEst.submatrix id Sum.inl := rfl

/-- Certainty-equivalence state matrix estimator $\hat{A}$. -/
noncomputable def ceEstA (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin n) ℝ :=
  D.ceSystemEst.submatrix id Sum.inr

/-- Definitional expansion of `TrajectoryDataset.ceEstA`. -/
theorem ceEstA_def (D : TrajectoryDataset n m T) :
    D.ceEstA = D.ceSystemEst.submatrix id Sum.inr := rfl

/-- Block concatenation identity $[\hat{B} \ \hat{A}] = X_{1,T} \mathcal{S}^\dagger$. -/
@[simp]
theorem fromCols_ceEstB_ceEstA (D : TrajectoryDataset n m T) :
    Matrix.fromCols D.ceEstB D.ceEstA = D.ceSystemEst := by
  ext i (j | j) <;> rfl

/-- Noise realization estimation error $\Delta \Xi_{0,T} = \Xi_{0,T} - \hat{\Xi}_{0,T}$. -/
noncomputable def noiseEstError (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin T) ℝ :=
  D.Ξ0T - D.mleNoiseEst

/-- Definitional expansion of `TrajectoryDataset.noiseEstError`. -/
theorem noiseEstError_def (D : TrajectoryDataset n m T) :
    D.noiseEstError = D.Ξ0T - D.mleNoiseEst := rfl

/-- System matrix estimation error $[\Delta B \ \Delta A] = [B \ A] - [\hat{B} \ \hat{A}]$. -/
noncomputable def modelEstError (D : TrajectoryDataset n m T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromCols B A - D.ceSystemEst

/-- Definitional expansion of `TrajectoryDataset.modelEstError`. -/
theorem modelEstError_def (D : TrajectoryDataset n m T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    D.modelEstError A B = Matrix.fromCols B A - D.ceSystemEst := rfl

/-- Data-driven mean dynamics matrix $F(\Xi) = (X_{1,T} - \Xi) \mathcal{S}^\dagger$. -/
noncomputable def dataMeanMatrix (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ :=
  (D.X1T - Ξ) * D.Smat.pinv

/-- Definitional expansion of `TrajectoryDataset.dataMeanMatrix`. -/
theorem dataMeanMatrix_def (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.dataMeanMatrix Ξ = (D.X1T - Ξ) * D.Smat.pinv := rfl

/-- Feedforward input block $F_v(\Xi)$ of `dataMeanMatrix D Ξ`. -/
noncomputable def dataMeanFv (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (D.dataMeanMatrix Ξ).submatrix id Sum.inl

/-- Definitional expansion of `TrajectoryDataset.dataMeanFv`. -/
theorem dataMeanFv_def (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.dataMeanFv Ξ = (D.dataMeanMatrix Ξ).submatrix id Sum.inl := rfl

/-- Mean state block $F_\mu(\Xi)$ of `dataMeanMatrix D Ξ`. -/
noncomputable def dataMeanFμ (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (D.dataMeanMatrix Ξ).submatrix id Sum.inr

/-- Definitional expansion of `TrajectoryDataset.dataMeanFμ`. -/
theorem dataMeanFμ_def (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.dataMeanFμ Ξ = (D.dataMeanMatrix Ξ).submatrix id Sum.inr := rfl

/-- Block partition identity $[F_v(\Xi) \ F_\mu(\Xi)] = F(\Xi)$. -/
@[simp]
theorem fromCols_dataMeanFv_dataMeanFμ (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    Matrix.fromCols (D.dataMeanFv Ξ) (D.dataMeanFμ Ξ) = D.dataMeanMatrix Ξ := by
  ext i (j | j) <;> rfl

/-- Data-driven mean steering constraint predicate for `DD-MS`. -/
def IsDDMSConstraintValid (D : TrajectoryDataset n m T) (N : ℕ)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) (μi μf : Fin n → ℝ)
    (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) : Prop :=
  (∀ k < N, D.dataMeanFv Ξ *ᵥ v k + D.dataMeanFμ Ξ *ᵥ μ k - μ (k + 1) = 0) ∧
    IsMeanBoundaryValid N μi μf μ

/-- Definitional equivalence for `TrajectoryDataset.IsDDMSConstraintValid`. -/
theorem isDDMSConstraintValid_def (D : TrajectoryDataset n m T) (N : ℕ)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) (μi μf : Fin n → ℝ)
    (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    D.IsDDMSConstraintValid N Ξ μi μf μ v ↔
      (∀ k < N, D.dataMeanFv Ξ *ᵥ v k + D.dataMeanFμ Ξ *ᵥ μ k - μ (k + 1) = 0) ∧
        IsMeanBoundaryValid N μi μf μ :=
  Iff.rfl

@[simp, grind =]
lemma isDDMSConstraintValid_iff {D : TrajectoryDataset n m T} {N : ℕ}
    {Ξ : Matrix (Fin n) (Fin T) ℝ} {μi μf : Fin n → ℝ}
    {μ : ℕ → Fin n → ℝ} {v : ℕ → Fin m → ℝ} :
    D.IsDDMSConstraintValid N Ξ μi μf μ v ↔
      (∀ k < N, D.dataMeanFv Ξ *ᵥ v k + D.dataMeanFμ Ξ *ᵥ μ k - μ (k + 1) = 0) ∧
        IsMeanBoundaryValid N μi μf μ :=
  Iff.rfl

end TrajectoryDataset

end Papers.arxiv_2408_02777
