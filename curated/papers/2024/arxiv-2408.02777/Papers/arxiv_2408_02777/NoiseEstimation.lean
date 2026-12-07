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

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2408_02777.DatasetDefs

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Noise Estimation Algorithms and Indirect Equivalence (`arXiv:2408.02777`)

This module formalizes Section 4 (`subsec:MLE`, `thm:MLE_solution`, `subsec:NN`,
`subsec:indirect_est`) and Appendix B of Joshua Pilipovsky and Panagiotis Tsiotras,
*"DUST: A Framework for Data-Driven Density Steering"* (`arXiv:2408.02777v1`):

1. **Consistency equation & orthogonal decomposition** (`Section 4.1`):
   `IsConsistentNoise`, consistency of `mleNoiseEst` and true noise `Ξ0T`, orthogonal projection
   splitting $\Xi = \Xi \mathcal{P} + \Xi_{0,T}^\star$, and quadratic cross-term vanishing.
2. **Constrained Gaussian MLE, KKT stationarity, and global optimality** (`Section 4.1`,
   `Appendix B`): multivariate normal density `gaussianNoisePDF`, log-likelihood
   `mleLogLikelihood`, negative log-likelihood `mleNegLogLik`, Lagrangian `mleLagrangian`, exact
   first-order directional derivatives in both $\Xi$ and $\Sigma_\xi$, KKT stationarity and
   necessity, global optimality with uniqueness for fixed $\Sigma_\xi \succ 0$ and jointly over
   $(\Xi, \Sigma_\xi)$, and the singular disturbance covariance remark when $d < n$.
3. **ReLU neural network noise estimator** (`Section 4.2`): vectorized ReLU layer step
   `reluLayerStep`, finite-depth feed-forward network `ReLUNetwork`, dataset flattening
   `nnNoiseInput`, unvectorization `unvecNoiseMatrix`, and positive semidefiniteness of the
   sample noise covariance `sampleNoiseCov`.
4. **Indirect certainty-equivalence estimation & CE-to-MLE equivalence** (`Section 4.3`):
   least-squares residual `indirectLSResidual`, Pythagorean Frobenius identity, global optimality
   of `ceEstB`/`ceEstA` (with uniqueness under `HasPEData`), and exact equivalence with
   `mleNoiseEst` and `mleCovEst`.

## Main declarations

- `Papers.arxiv_2408_02777.TrajectoryDataset.IsConsistentNoise`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsConsistentNoise.eq_rowProj_add_mleNoiseEst`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsConsistentNoise.mul_transpose_eq`.
- `Papers.arxiv_2408_02777.gaussianNoisePDF`,
  `Papers.arxiv_2408_02777.mleLogLikelihood`,
  `Papers.arxiv_2408_02777.mleNegLogLik`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.mleLagrangian`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.mle_kkt_stationarity`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.eq_mleNoiseEst_and_mleCovEst_of_kkt`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.mleNegLogLik_mleSolution_le`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.mleNegLogLik_mleSolution_eq_iff`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.mleLogLikelihood_le_mleSolution`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.mleLogLikelihood_eq_mleSolution_iff`,
  `Papers.arxiv_2408_02777.det_noiseCovariance_eq_zero_of_lt`,
  `Papers.arxiv_2408_02777.not_posDef_noiseCovariance_of_lt`.
- `Papers.arxiv_2408_02777.reluVec`,
  `Papers.arxiv_2408_02777.reluLayerStep`,
  `Papers.arxiv_2408_02777.ReLUNetwork`,
  `Papers.arxiv_2408_02777.nnNoiseForward`,
  `Papers.arxiv_2408_02777.sampleNoiseCov`,
  `Papers.arxiv_2408_02777.posSemidef_sampleNoiseCov`.
- `Papers.arxiv_2408_02777.TrajectoryDataset.indirectLSResidual`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.indirect_ceSystemEst_frobenius_min`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.indirect_ceSystemEst_frobenius_min_eq_iff`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.indirectLSResidual_ceEstB_ceEstA`,
  `Papers.arxiv_2408_02777.exists_mleCovEst_posDef_fin_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02777

open Matrix

/-! ### 1. Consistency Equation and Orthogonal Decomposition (Section 4.1) -/

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- Consistency constraint $(X_{1,T} - \Xi)(I_T - \mathcal{S}^\dagger \mathcal{S}) = 0$
for the constrained MLE noise estimation program. -/
def IsConsistentNoise (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) : Prop :=
  (D.X1T - Ξ) * D.dataNullProj = 0

/-- Definitional equivalence for `TrajectoryDataset.IsConsistentNoise`. -/
theorem isConsistentNoise_def (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.IsConsistentNoise Ξ ↔ (D.X1T - Ξ) * D.dataNullProj = 0 :=
  Iff.rfl

@[simp, grind =]
lemma isConsistentNoise_iff {D : TrajectoryDataset n m T} {Ξ : Matrix (Fin n) (Fin T) ℝ} :
    D.IsConsistentNoise Ξ ↔ (D.X1T - Ξ) * D.dataNullProj = 0 :=
  Iff.rfl

/-- Complementary projection resolution of the identity: $\mathcal{P} + \Gamma = I_T$. -/
@[simp]
theorem dataRowProj_add_dataNullProj (D : TrajectoryDataset n m T) :
    D.dataRowProj + D.dataNullProj = 1 := by
  rw [D.dataRowProj_def, D.dataNullProj_def, add_sub_cancel]

/-- The MLE noise estimator $\Xi_{0,T}^\star = X_{1,T} \Gamma$ satisfies the consistency
equation. -/
theorem isConsistentNoise_mleNoiseEst (D : TrajectoryDataset n m T) :
    D.IsConsistentNoise D.mleNoiseEst := by
  rw [isConsistentNoise_iff, D.mleNoiseEst_def, Matrix.sub_mul, Matrix.mul_assoc,
    D.dataNullProj_mul_self, sub_self]

/-- Every trajectory realization of a linear system $(A, B)$ satisfies the consistency constraint
at its true disturbance matrix $\Xi_{0,T}$. -/
theorem isConsistentNoise_of_isRealizationOf {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (h : D.IsRealizationOf A B) :
    D.IsConsistentNoise D.Ξ0T :=
  h.X1T_sub_Ξ0T_mul_dataNullProj

/-- A disturbance matrix $\Xi$ is consistent with the dataset iff its projection onto
$\ker(\mathcal{S})$ equals $\Xi_{0,T}^\star$:
$(X_{1,T} - \Xi)\Gamma = 0 \iff \Xi\Gamma = \Xi_{0,T}^\star$. -/
theorem isConsistentNoise_iff_mul_dataNullProj (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.IsConsistentNoise Ξ ↔ Ξ * D.dataNullProj = D.mleNoiseEst := by
  rw [isConsistentNoise_iff, Matrix.sub_mul, sub_eq_zero, D.mleNoiseEst_def, eq_comm]

/-- The MLE noise estimator is orthogonal to the row-space projector:
$\Xi_{0,T}^\star \mathcal{P} = 0$. -/
@[simp]
theorem mleNoiseEst_mul_dataRowProj (D : TrajectoryDataset n m T) :
    D.mleNoiseEst * D.dataRowProj = 0 := by
  rw [D.mleNoiseEst_def, Matrix.mul_assoc, D.dataNullProj_mul_dataRowProj, Matrix.mul_zero]

/-- The MLE noise estimator is annihilated on the right by $\mathcal{S}^\dagger$:
$\Xi_{0,T}^\star \mathcal{S}^\dagger = 0$. -/
@[simp]
theorem mleNoiseEst_mul_pinv (D : TrajectoryDataset n m T) :
    D.mleNoiseEst * D.Smat.pinv = 0 := by
  rw [D.mleNoiseEst_def, Matrix.mul_assoc, D.dataNullProj_mul_pinv, Matrix.mul_zero]

/-- Orthogonal projection splitting for any consistent noise realization $\Xi$:
$\Xi = \Xi \mathcal{P} + \Xi_{0,T}^\star$. -/
theorem IsConsistentNoise.eq_rowProj_add_mleNoiseEst {D : TrajectoryDataset n m T}
    {Ξ : Matrix (Fin n) (Fin T) ℝ} (hΞ : D.IsConsistentNoise Ξ) :
    Ξ = Ξ * D.dataRowProj + D.mleNoiseEst := by
  calc
    Ξ = Ξ * 1 := (Matrix.mul_one Ξ).symm
    _ = Ξ * (D.dataRowProj + D.dataNullProj) := by rw [D.dataRowProj_add_dataNullProj]
    _ = Ξ * D.dataRowProj + Ξ * D.dataNullProj := Matrix.mul_add Ξ _ _
    _ = Ξ * D.dataRowProj + D.mleNoiseEst := by
      rw [(D.isConsistentNoise_iff_mul_dataNullProj Ξ).mp hΞ]

/-- Orthogonality between row-space and nullspace components:
$(\Xi \mathcal{P}) (\Xi_{0,T}^\star)^\top = 0$. -/
@[simp]
theorem mul_dataRowProj_mul_mleNoiseEst_transpose (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    (Ξ * D.dataRowProj) * D.mleNoiseEstᵀ = 0 := by
  rw [D.mleNoiseEst_def, Matrix.transpose_mul, D.dataNullProj_transpose]
  calc
    Ξ * D.dataRowProj * (D.dataNullProj * D.X1Tᵀ)
      = Ξ * (D.dataRowProj * D.dataNullProj) * D.X1Tᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [D.dataRowProj_mul_dataNullProj, Matrix.mul_zero, Matrix.zero_mul]

/-- Transposed orthogonality between nullspace and row-space components:
$\Xi_{0,T}^\star (\Xi \mathcal{P})^\top = 0$. -/
theorem mleNoiseEst_mul_dataRowProj_transpose (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    D.mleNoiseEst * (Ξ * D.dataRowProj)ᵀ = 0 := by
  rw [Matrix.transpose_mul, D.dataRowProj_transpose, ← Matrix.mul_assoc,
    D.mleNoiseEst_mul_dataRowProj, Matrix.zero_mul]

/-- Orthogonal covariance decomposition for any consistent noise realization $\Xi$:
$\Xi \Xi^\top = (\Xi \mathcal{P}) (\Xi \mathcal{P})^\top + \Xi_{0,T}^\star (\Xi_{0,T}^\star)^\top$.
-/
theorem IsConsistentNoise.mul_transpose_eq {D : TrajectoryDataset n m T}
    {Ξ : Matrix (Fin n) (Fin T) ℝ} (hΞ : D.IsConsistentNoise Ξ) :
    Ξ * Ξᵀ =
      (Ξ * D.dataRowProj) * (Ξ * D.dataRowProj)ᵀ + D.mleNoiseEst * D.mleNoiseEstᵀ := by
  conv_lhs => rw [hΞ.eq_rowProj_add_mleNoiseEst]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    D.mul_dataRowProj_mul_mleNoiseEst_transpose Ξ,
    D.mleNoiseEst_mul_dataRowProj_transpose Ξ, add_zero, zero_add]

private lemma mleCovEst_eq_smul_mleNoiseEst_mul_transpose_aux (D : TrajectoryDataset n m T) :
    D.mleCovEst = (1 / (T : ℝ)) • (D.mleNoiseEst * D.mleNoiseEstᵀ) := by
  rw [D.mleCovEst_def, D.mleNoiseEst_def, Matrix.transpose_mul, D.dataNullProj_transpose]
  congr 1
  calc
    D.X1T * D.dataNullProj * D.X1Tᵀ
      = D.X1T * (D.dataNullProj * D.dataNullProj) * D.X1Tᵀ := by rw [D.dataNullProj_mul_self]
    _ = D.X1T * D.dataNullProj * (D.dataNullProj * D.X1Tᵀ) := by simp only [Matrix.mul_assoc]

end TrajectoryDataset

/-! ### 2. Gaussian PDF, Log-Likelihood, Appendix B KKT, and Global Optimality -/

/-- Multivariate Gaussian disturbance probability density function $\rho_\xi(\xi)$ in equation
`(eq:Gaussian)`. -/
noncomputable def gaussianNoisePDF {n : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ ((n : ℝ) / 2)) * (Pξ.det) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * (ξ ⬝ᵥ (Pξ⁻¹ *ᵥ ξ)))

/-- Definitional expansion of `gaussianNoisePDF`. -/
theorem gaussianNoisePDF_def {n : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    gaussianNoisePDF Pξ ξ =
      (1 / (2 * Real.pi) ^ ((n : ℝ) / 2)) * (Pξ.det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (ξ ⬝ᵥ (Pξ⁻¹ *ᵥ ξ))) :=
  rfl

@[simp, grind =]
lemma gaussianNoisePDF_apply {n : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    gaussianNoisePDF Pξ ξ =
      (1 / (2 * Real.pi) ^ ((n : ℝ) / 2)) * (Pξ.det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (ξ ⬝ᵥ (Pξ⁻¹ *ᵥ ξ))) :=
  rfl

/-- Constrained MLE log-likelihood objective
$\mathcal{J}_{\mathrm{ML}}(\Xi, \Sigma_\xi) = \sum_{k=0}^{T-1} \log \rho_\xi(\xi_k)$. -/
noncomputable def mleLogLikelihood {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin T, Real.log (gaussianNoisePDF Pξ (fun i ↦ Ξ i k))

/-- Definitional expansion of `mleLogLikelihood`. -/
theorem mleLogLikelihood_def {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    mleLogLikelihood Ξ Pξ = ∑ k : Fin T, Real.log (gaussianNoisePDF Pξ (fun i ↦ Ξ i k)) :=
  rfl

@[simp, grind =]
lemma mleLogLikelihood_apply {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    mleLogLikelihood Ξ Pξ = ∑ k : Fin T, Real.log (gaussianNoisePDF Pξ (fun i ↦ Ξ i k)) :=
  rfl

/-- Equivalent negative log-likelihood minimization cost
$\frac{T}{2} \log \det \Sigma_\xi + \frac{1}{2} \mathrm{tr}(\Xi^\top \Sigma_\xi^{-1} \Xi)$. -/
noncomputable def mleNegLogLik {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((T : ℝ) / 2) * Real.log Pξ.det + (1 / 2 : ℝ) * (Ξᵀ * Pξ⁻¹ * Ξ).trace

/-- Definitional expansion of `mleNegLogLik`. -/
theorem mleNegLogLik_def {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    mleNegLogLik Ξ Pξ =
      ((T : ℝ) / 2) * Real.log Pξ.det + (1 / 2 : ℝ) * (Ξᵀ * Pξ⁻¹ * Ξ).trace :=
  rfl

@[simp, grind =]
lemma mleNegLogLik_apply {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    mleNegLogLik Ξ Pξ =
      ((T : ℝ) / 2) * Real.log Pξ.det + (1 / 2 : ℝ) * (Ξᵀ * Pξ⁻¹ * Ξ).trace :=
  rfl

private lemma trace_transpose_mul_mul_eq_sum_dotProduct {n T : ℕ}
    (Ξ : Matrix (Fin n) (Fin T) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Ξᵀ * Q * Ξ).trace = ∑ k : Fin T, (fun i ↦ Ξ i k) ⬝ᵥ (Q *ᵥ (fun i ↦ Ξ i k)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ j : Fin n, (∑ i : Fin n, Ξ i k * Q i j) * Ξ j k
      = ∑ j : Fin n, ∑ i : Fin n, Ξ i k * (Q i j * Ξ j k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, ∑ j : Fin n, Ξ i k * (Q i j * Ξ j k) := Finset.sum_comm
    _ = ∑ i : Fin n, Ξ i k * ∑ j : Fin n, Q i j * Ξ j k :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Exact log-likelihood identity for positive-definite covariance $\Sigma_\xi \succ 0$:
$\mathcal{J}_{\mathrm{ML}}(\Xi, \Sigma_\xi) = -\mathcal{J}_{\mathrm{NLL}}(\Xi, \Sigma_\xi) -
\frac{n T}{2} \log(2 \pi)$. -/
theorem mleLogLikelihood_eq_neg_mleNegLogLik_sub {n T : ℕ}
    (Ξ : Matrix (Fin n) (Fin T) ℝ) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef) :
    mleLogLikelihood Ξ Pξ =
      -mleNegLogLik Ξ Pξ - ((n * T : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have h2pi : 0 < (2 * Real.pi : ℝ) := by positivity
  have hc1 : 0 < 1 / (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hc2 : 0 < (Pξ.det) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hP.det_pos _
  have hlogc1 :
      Real.log (1 / (2 * Real.pi) ^ ((n : ℝ) / 2)) =
        -((n : ℝ) / 2) * Real.log (2 * Real.pi) := by
    rw [one_div, Real.log_inv, Real.log_rpow h2pi, neg_mul]
  have hlogc2 :
      Real.log ((Pξ.det) ^ (-(1 / 2 : ℝ))) = -(1 / 2 : ℝ) * Real.log Pξ.det := by
    rw [Real.log_rpow hP.det_pos]
  have hcol : ∀ k : Fin T,
      Real.log (gaussianNoisePDF Pξ (fun i ↦ Ξ i k)) =
        -((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log Pξ.det -
          (1 / 2 : ℝ) * ((fun i ↦ Ξ i k) ⬝ᵥ (Pξ⁻¹ *ᵥ (fun i ↦ Ξ i k))) := by
    intro k
    have hc3 : 0 < Real.exp (-(1 / 2 : ℝ) * ((fun i ↦ Ξ i k) ⬝ᵥ (Pξ⁻¹ *ᵥ (fun i ↦ Ξ i k)))) :=
      Real.exp_pos _
    rw [gaussianNoisePDF_def, Real.log_mul (mul_pos hc1 hc2).ne' hc3.ne',
      Real.log_mul hc1.ne' hc2.ne', hlogc1, hlogc2, Real.log_exp]
    ring
  rw [mleLogLikelihood_def, mleNegLogLik_def]
  simp_rw [hcol, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← trace_transpose_mul_mul_eq_sum_dotProduct]
  ring

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- Lagrangian $\mathcal{L}(\Xi, \Sigma_\xi, \Lambda)$ of the constrained MLE problem in
Appendix B. -/
noncomputable def mleLagrangian (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  mleNegLogLik Ξ Pξ + (Λᵀ * (D.X1T - Ξ) * D.dataNullProj).trace

/-- Definitional expansion of `TrajectoryDataset.mleLagrangian`. -/
theorem mleLagrangian_def (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin T) ℝ) :
    D.mleLagrangian Ξ Pξ Λ =
      mleNegLogLik Ξ Pξ + (Λᵀ * (D.X1T - Ξ) * D.dataNullProj).trace :=
  rfl

/-- Directional derivative of the constrained MLE Lagrangian with respect to $\Xi$ at $\Sigma_\xi
\succ 0$: $\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0} \mathcal{L}(\Xi + t H, \Sigma_\xi, \Lambda)
= \mathrm{tr}\!\big(H^\top (\Sigma_\xi^{-1} \Xi - \Lambda \Gamma)\big)$. -/
theorem hasDerivAt_mleLagrangian_noise (D : TrajectoryDataset n m T)
    (Ξ H : Matrix (Fin n) (Fin T) ℝ) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef)
    (Λ : Matrix (Fin n) (Fin T) ℝ) :
    HasDerivAt (fun t : ℝ ↦ D.mleLagrangian (Ξ + t • H) Pξ Λ)
      ((Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace) 0 := by
  have hPinv_symm : Pξ⁻¹ᵀ = Pξ⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.inv.isHermitian
  have htr1 : (Ξᵀ * Pξ⁻¹ * H).trace = (Hᵀ * (Pξ⁻¹ * Ξ)).trace := by
    calc
      (Ξᵀ * Pξ⁻¹ * H).trace = (Ξᵀ * Pξ⁻¹ * H)ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = (Hᵀ * Pξ⁻¹ * Ξ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPinv_symm,
            Matrix.mul_assoc]
      _ = (Hᵀ * (Pξ⁻¹ * Ξ)).trace := by rw [Matrix.mul_assoc]
  have htr2 : (Λᵀ * H * D.dataNullProj).trace = (Hᵀ * (Λ * D.dataNullProj)).trace := by
    calc
      (Λᵀ * H * D.dataNullProj).trace
        = (Λᵀ * H * D.dataNullProj)ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = (D.dataNullProj * Hᵀ * Λ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, D.dataNullProj_transpose,
            Matrix.mul_assoc]
      _ = (D.dataNullProj * (Hᵀ * Λ)).trace := by rw [Matrix.mul_assoc]
      _ = (Hᵀ * Λ * D.dataNullProj).trace := Matrix.trace_mul_comm _ _
      _ = (Hᵀ * (Λ * D.dataNullProj)).trace := by rw [Matrix.mul_assoc]
  have hpoly : ∀ t : ℝ,
      D.mleLagrangian (Ξ + t • H) Pξ Λ =
        D.mleLagrangian Ξ Pξ Λ +
          t * (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace +
          t ^ 2 * ((1 / 2 : ℝ) * (Hᵀ * Pξ⁻¹ * H).trace) := by
    intro t
    have hquad :
        ((Ξ + t • H)ᵀ * Pξ⁻¹ * (Ξ + t • H)).trace =
          (Ξᵀ * Pξ⁻¹ * Ξ).trace + 2 * t * (Hᵀ * (Pξ⁻¹ * Ξ)).trace +
            t ^ 2 * (Hᵀ * Pξ⁻¹ * H).trace := by
      have hexp :
          (Ξ + t • H)ᵀ * Pξ⁻¹ * (Ξ + t • H) =
            Ξᵀ * Pξ⁻¹ * Ξ + t • (Ξᵀ * Pξ⁻¹ * H) + t • (Hᵀ * Pξ⁻¹ * Ξ) +
              (t * t) • (Hᵀ * Pξ⁻¹ * H) := by
        simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        abel
      rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, htr1]
      simp only [smul_eq_mul, Matrix.mul_assoc]
      ring
    have hlin :
        (Λᵀ * (D.X1T - (Ξ + t • H)) * D.dataNullProj).trace =
          (Λᵀ * (D.X1T - Ξ) * D.dataNullProj).trace -
            t * (Hᵀ * (Λ * D.dataNullProj)).trace := by
      have hexp :
          Λᵀ * (D.X1T - (Ξ + t • H)) * D.dataNullProj =
            Λᵀ * (D.X1T - Ξ) * D.dataNullProj - t • (Λᵀ * H * D.dataNullProj) := by
        simp only [sub_add_eq_sub_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      rw [hexp, Matrix.trace_sub, Matrix.trace_smul, htr2, smul_eq_mul]
    have hdiff :
        (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace =
          (Hᵀ * (Pξ⁻¹ * Ξ)).trace - (Hᵀ * (Λ * D.dataNullProj)).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [mleLagrangian_def, mleLagrangian_def, mleNegLogLik_def, mleNegLogLik_def, hquad, hlin,
      hdiff]
    ring
  have h1 :
      HasDerivAt (fun t : ℝ ↦
        D.mleLagrangian Ξ Pξ Λ + t * (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace)
        (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).mul_const
      (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace).const_add (D.mleLagrangian Ξ Pξ Λ)
    simpa only [id_eq, one_mul] using hd
  have h2 :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 * ((1 / 2 : ℝ) * (Hᵀ * Pξ⁻¹ * H).trace)) 0 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      ((1 / 2 : ℝ) * (Hᵀ * Pξ⁻¹ * H).trace)
    simpa using hd
  have hderiv :
      HasDerivAt
        (fun t : ℝ ↦
          D.mleLagrangian Ξ Pξ Λ +
            t * (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace +
            t ^ 2 * ((1 / 2 : ℝ) * (Hᵀ * Pξ⁻¹ * H).trace))
        ((Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace) 0 := by
    have hsum := h1.add h2
    have hadd : (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace + 0 =
        (Hᵀ * (Pξ⁻¹ * Ξ - Λ * D.dataNullProj)).trace := add_zero _
    rw [hadd] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly)

section OperatorDeriv

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_trace_inv_add_smul {n T : ℕ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef)
    (H : Matrix (Fin n) (Fin n) ℝ) (Ξmat : Matrix (Fin n) (Fin T) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Ξmatᵀ * (Pξ + t • H)⁻¹ * Ξmat).trace)
      (-(Pξ⁻¹ * Ξmat * Ξmatᵀ * Pξ⁻¹ * H).trace) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ Pξ + t • H) H 0 :=
    HasDerivAt.const_add Pξ
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const H)
  obtain ⟨u, hu⟩ := hP.isUnit
  have hinv_fderiv :
      HasFDerivAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) Pξ⁻¹ Pξ⁻¹) Pξ := by
    have hinv_eq : (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
        Ring.inverse := funext Matrix.nonsing_inv_eq_ringInverse
    rw [hinv_eq, ← hu, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hinv_at :
      HasFDerivAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) Pξ⁻¹ Pξ⁻¹)
        (Pξ + (0 : ℝ) • H) := by
    simpa only [zero_smul, add_zero] using hinv_fderiv
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (Ξmatᵀ * M * Ξmat).trace
      map_add' := fun A B ↦ by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c A ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
  have hcont : Continuous (L : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ (Ξmatᵀ * M * Ξmat).trace
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace
  let Lc : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := ⟨L, hcont⟩
  have hcomp_fderiv := Lc.hasFDerivAt.comp (Pξ + (0 : ℝ) • H) hinv_at
  have hcompL := hcomp_fderiv.comp_hasDerivAt (0 : ℝ) hline
  have hval :
      (Lc.comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) Pξ⁻¹ Pξ⁻¹)) H =
        -(Pξ⁻¹ * Ξmat * Ξmatᵀ * Pξ⁻¹ * H).trace := by
    change (Ξmatᵀ * (-(Pξ⁻¹ * H * Pξ⁻¹)) * Ξmat).trace =
      -(Pξ⁻¹ * Ξmat * Ξmatᵀ * Pξ⁻¹ * H).trace
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc
      (Ξmatᵀ * (Pξ⁻¹ * H * Pξ⁻¹) * Ξmat).trace
        = ((Ξmatᵀ * Pξ⁻¹) * (H * Pξ⁻¹ * Ξmat)).trace := by simp only [Matrix.mul_assoc]
      _ = ((H * Pξ⁻¹ * Ξmat) * (Ξmatᵀ * Pξ⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = (H * (Pξ⁻¹ * Ξmat * Ξmatᵀ * Pξ⁻¹)).trace := by simp only [Matrix.mul_assoc]
      _ = (Pξ⁻¹ * Ξmat * Ξmatᵀ * Pξ⁻¹ * H).trace := Matrix.trace_mul_comm _ _
  exact hcompL.congr_deriv hval

end OperatorDeriv

/-- Directional derivative of the constrained MLE Lagrangian with respect to $\Sigma_\xi$ at
$\Sigma_\xi \succ 0$:
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0} \mathcal{L}(\Xi, \Sigma_\xi + t H, \Lambda)
= \mathrm{tr}\!\big((\frac{T}{2}\Sigma_\xi^{-1} - \frac{1}{2}\Sigma_\xi^{-1}\Xi\Xi^\top
\Sigma_\xi^{-1}) H\big)$. -/
theorem hasDerivAt_mleLagrangian_cov (D : TrajectoryDataset n m T)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef)
    (H : Matrix (Fin n) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin T) ℝ) :
    HasDerivAt (fun t : ℝ ↦ D.mleLagrangian Ξ (Pξ + t • H) Λ)
      (((((T : ℝ) / 2) • Pξ⁻¹ - (1 / 2 : ℝ) • (Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹)) * H).trace) 0 := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (Pξ + t • H).det) ((Pξ⁻¹ * H).trace) 0 :=
    Matrix.hasDerivAt_log_det_add_smul hP H
  have hinv_trace :
      HasDerivAt (fun t : ℝ ↦ (Ξᵀ * (Pξ + t • H)⁻¹ * Ξ).trace)
        (-(Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹ * H).trace) 0 :=
    hasDerivAt_trace_inv_add_smul hP H Ξ
  have h1 :
      HasDerivAt (fun t : ℝ ↦ ((T : ℝ) / 2) * Real.log (Pξ + t • H).det)
        (((T : ℝ) / 2) * (Pξ⁻¹ * H).trace) 0 :=
    hlog.const_mul ((T : ℝ) / 2)
  have h2 :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Ξᵀ * (Pξ + t • H)⁻¹ * Ξ).trace)
        ((1 / 2 : ℝ) * (-(Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹ * H).trace)) 0 :=
    hinv_trace.const_mul (1 / 2 : ℝ)
  have hsum := (h1.add h2).add_const (Λᵀ * (D.X1T - Ξ) * D.dataNullProj).trace
  have htarget :
      ((T : ℝ) / 2) * (Pξ⁻¹ * H).trace +
          (1 / 2 : ℝ) * (-(Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹ * H).trace) =
        ((((T : ℝ) / 2) • Pξ⁻¹ - (1 / 2 : ℝ) • (Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹)) * H).trace := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [htarget] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Appendix B KKT stationarity at the MLE solution $(\Xi_{0,T}^\star, \Sigma_\xi^\star)$ with
multiplier $\Lambda^\star = (\Sigma_\xi^\star)^{-1} \Xi_{0,T}^\star$: both Lagrangian gradients
and all directional derivatives vanish, and primal consistency holds. -/
theorem mle_kkt_stationarity (D : TrajectoryDataset n m T) (hT : 0 < T)
    (hCov : D.mleCovEst.PosDef) :
    let Λ := D.mleCovEst⁻¹ * D.mleNoiseEst
    D.mleCovEst⁻¹ * D.mleNoiseEst - Λ * D.dataNullProj = 0 ∧
      ((T : ℝ) / 2) • D.mleCovEst⁻¹ -
          (1 / 2 : ℝ) • (D.mleCovEst⁻¹ * D.mleNoiseEst * D.mleNoiseEstᵀ * D.mleCovEst⁻¹) = 0 ∧
      D.IsConsistentNoise D.mleNoiseEst ∧
      (∀ H : Matrix (Fin n) (Fin T) ℝ,
        HasDerivAt (fun t : ℝ ↦ D.mleLagrangian (D.mleNoiseEst + t • H) D.mleCovEst Λ) 0 0) ∧
      (∀ H : Matrix (Fin n) (Fin n) ℝ,
        HasDerivAt (fun t : ℝ ↦ D.mleLagrangian D.mleNoiseEst (D.mleCovEst + t • H) Λ) 0 0) := by
  intro Λ
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hCovDet : IsUnit D.mleCovEst.det := IsUnit.mk0 _ hCov.det_pos.ne'
  have hstat1 : D.mleCovEst⁻¹ * D.mleNoiseEst - Λ * D.dataNullProj = 0 := by
    have hmul : D.mleNoiseEst * D.dataNullProj = D.mleNoiseEst := by
      rw [D.mleNoiseEst_def, Matrix.mul_assoc, D.dataNullProj_mul_self]
    rw [show Λ = D.mleCovEst⁻¹ * D.mleNoiseEst from rfl, Matrix.mul_assoc, hmul, sub_self]
  have hCovMul : D.mleNoiseEst * D.mleNoiseEstᵀ = (T : ℝ) • D.mleCovEst := by
    rw [D.mleCovEst_eq_smul_mleNoiseEst_mul_transpose_aux, smul_smul,
      mul_one_div_cancel hTne, one_smul]
  have hstat2 :
      ((T : ℝ) / 2) • D.mleCovEst⁻¹ -
          (1 / 2 : ℝ) • (D.mleCovEst⁻¹ * D.mleNoiseEst * D.mleNoiseEstᵀ * D.mleCovEst⁻¹) = 0 := by
    have hprod :
        D.mleCovEst⁻¹ * D.mleNoiseEst * D.mleNoiseEstᵀ * D.mleCovEst⁻¹ =
          (T : ℝ) • D.mleCovEst⁻¹ := by
      calc
        D.mleCovEst⁻¹ * D.mleNoiseEst * D.mleNoiseEstᵀ * D.mleCovEst⁻¹
          = D.mleCovEst⁻¹ * (D.mleNoiseEst * D.mleNoiseEstᵀ) * D.mleCovEst⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = D.mleCovEst⁻¹ * ((T : ℝ) • D.mleCovEst) * D.mleCovEst⁻¹ := by rw [hCovMul]
        _ = (T : ℝ) • ((D.mleCovEst⁻¹ * D.mleCovEst) * D.mleCovEst⁻¹) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (T : ℝ) • D.mleCovEst⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hCovDet, Matrix.one_mul]
    rw [hprod, smul_smul, show (1 / 2 : ℝ) * (T : ℝ) = (T : ℝ) / 2 by ring, sub_self]
  refine ⟨hstat1, hstat2, D.isConsistentNoise_mleNoiseEst, fun H ↦ ?_, fun H ↦ ?_⟩
  · simpa [hstat1] using D.hasDerivAt_mleLagrangian_noise D.mleNoiseEst H hCov Λ
  · have hd := D.hasDerivAt_mleLagrangian_cov D.mleNoiseEst hCov H Λ
    rw [hstat2, Matrix.zero_mul, Matrix.trace_zero] at hd
    exact hd

/-- Necessity of the Appendix B KKT equations: any triple $(\Xi, \Sigma_\xi, \Lambda)$ with
$\Sigma_\xi \succ 0$ and $T > 0$ satisfying primal consistency and both stationarity equations
necessarily satisfies $\Xi = \Xi_{0,T}^\star$ and $\Sigma_\xi = \Sigma_\xi^\star$. -/
theorem eq_mleNoiseEst_and_mleCovEst_of_kkt (D : TrajectoryDataset n m T) (hT : 0 < T)
    {Ξ : Matrix (Fin n) (Fin T) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ}
    {Λ : Matrix (Fin n) (Fin T) ℝ} (hP : Pξ.PosDef) (hCons : D.IsConsistentNoise Ξ)
    (hStat1 : Pξ⁻¹ * Ξ - Λ * D.dataNullProj = 0)
    (hStat2 : ((T : ℝ) / 2) • Pξ⁻¹ - (1 / 2 : ℝ) • (Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹) = 0) :
    Ξ = D.mleNoiseEst ∧ Pξ = D.mleCovEst := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hPdet : IsUnit Pξ.det := IsUnit.mk0 _ hP.det_pos.ne'
  have hPmul : Pξ * Pξ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPdet
  have hinvP : Pξ⁻¹ * Pξ = 1 := Matrix.nonsing_inv_mul _ hPdet
  have hΞ : Ξ = Pξ * Λ * D.dataNullProj := by
    have h1 : Pξ⁻¹ * Ξ = Λ * D.dataNullProj := sub_eq_zero.mp hStat1
    calc
      Ξ = (Pξ * Pξ⁻¹) * Ξ := by rw [hPmul, Matrix.one_mul]
      _ = Pξ * (Pξ⁻¹ * Ξ) := Matrix.mul_assoc _ _ _
      _ = Pξ * (Λ * D.dataNullProj) := by rw [h1]
      _ = Pξ * Λ * D.dataNullProj := (Matrix.mul_assoc _ _ _).symm
  have hΞeq : Ξ = D.mleNoiseEst := by
    calc
      Ξ = Pξ * Λ * D.dataNullProj := hΞ
      _ = Pξ * Λ * (D.dataNullProj * D.dataNullProj) := by rw [D.dataNullProj_mul_self]
      _ = (Pξ * Λ * D.dataNullProj) * D.dataNullProj := by simp only [Matrix.mul_assoc]
      _ = Ξ * D.dataNullProj := by rw [← hΞ]
      _ = D.mleNoiseEst := (D.isConsistentNoise_iff_mul_dataNullProj Ξ).mp hCons
  have h2 : ((T : ℝ) / 2) • Pξ⁻¹ = (1 / 2 : ℝ) • (Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹) :=
    sub_eq_zero.mp hStat2
  have hTcov : (T : ℝ) • Pξ = Ξ * Ξᵀ := by
    have hmul2 : (T : ℝ) • Pξ⁻¹ = Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹ := by
      have hscale := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (2 : ℝ) • M) h2
      have hLHS : (2 : ℝ) • (((T : ℝ) / 2) • Pξ⁻¹) = (T : ℝ) • Pξ⁻¹ := by
        rw [smul_smul, show (2 : ℝ) * ((T : ℝ) / 2) = (T : ℝ) by ring]
      have hRHS : (2 : ℝ) • ((1 / 2 : ℝ) • (Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹)) = Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹ := by
        rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, one_smul]
      rw [hLHS, hRHS] at hscale
      exact hscale
    calc
      (T : ℝ) • Pξ = Pξ * ((T : ℝ) • Pξ⁻¹) * Pξ := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, hPmul, Matrix.one_mul]
      _ = Pξ * (Pξ⁻¹ * Ξ * Ξᵀ * Pξ⁻¹) * Pξ := by rw [hmul2]
      _ = (Pξ * Pξ⁻¹) * (Ξ * Ξᵀ) * (Pξ⁻¹ * Pξ) := by simp only [Matrix.mul_assoc]
      _ = Ξ * Ξᵀ := by rw [hPmul, hinvP, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hΞeq, ?_⟩
  rw [D.mleCovEst_eq_smul_mleNoiseEst_mul_transpose_aux, ← hΞeq, ← hTcov, smul_smul,
    one_div_mul_cancel hTne, one_smul]

private lemma trace_transpose_mul_posDef_mul_nonneg {n T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (R : Matrix (Fin n) (Fin T) ℝ) :
    0 ≤ (Rᵀ * A * R).trace := by
  rw [trace_transpose_mul_mul_eq_sum_dotProduct]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ R i k)

private lemma trace_transpose_mul_posDef_mul_eq_zero_iff {n T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (R : Matrix (Fin n) (Fin T) ℝ) :
    (Rᵀ * A * R).trace = 0 ↔ R = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.trace_zero]⟩
  rw [trace_transpose_mul_mul_eq_sum_dotProduct] at h0
  have hall : ∀ k ∈ (Finset.univ : Finset (Fin T)),
      (fun i ↦ R i k) ⬝ᵥ (A *ᵥ (fun i ↦ R i k)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ R i k)).mp h0
  ext i k
  by_contra hne
  have hcol : (fun j ↦ R j k) ≠ 0 := fun hz ↦ hne (congrFun hz i)
  have hpos := hA.dotProduct_mulVec_pos hcol
  exact hpos.ne' (hall k (Finset.mem_univ k))

private lemma trace_transpose_mul_eq_of_isConsistentNoise (D : TrajectoryDataset n m T)
    {Ξ : Matrix (Fin n) (Fin T) ℝ} (hΞ : D.IsConsistentNoise Ξ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Ξᵀ * Q * Ξ).trace =
      ((Ξ * D.dataRowProj)ᵀ * Q * (Ξ * D.dataRowProj)).trace +
        (D.mleNoiseEstᵀ * Q * D.mleNoiseEst).trace := by
  have hcyc : ∀ A : Matrix (Fin n) (Fin T) ℝ,
      (Aᵀ * Q * A).trace = (Q * (A * Aᵀ)).trace := fun A ↦ by
    calc
      (Aᵀ * Q * A).trace = (Aᵀ * (Q * A)).trace := by rw [Matrix.mul_assoc]
      _ = (Q * A * Aᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Q * (A * Aᵀ)).trace := by rw [Matrix.mul_assoc]
  rw [hcyc Ξ, hΞ.mul_transpose_eq, Matrix.mul_add, Matrix.trace_add,
    ← hcyc (Ξ * D.dataRowProj), ← hcyc D.mleNoiseEst]

/-- Global optimality of $\Xi_{0,T}^\star$ for any fixed positive-definite covariance
$\Sigma_\xi \succ 0$: $\mathcal{J}_{\mathrm{NLL}}(\Xi_{0,T}^\star, \Sigma_\xi) \le
\mathcal{J}_{\mathrm{NLL}}(\Xi, \Sigma_\xi)$ for every consistent $\Xi$. -/
theorem mleNegLogLik_mleNoiseEst_le (D : TrajectoryDataset n m T)
    {Ξ : Matrix (Fin n) (Fin T) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleNegLogLik D.mleNoiseEst Pξ ≤ mleNegLogLik Ξ Pξ := by
  rw [mleNegLogLik_def, mleNegLogLik_def, D.trace_transpose_mul_eq_of_isConsistentNoise hΞ Pξ⁻¹]
  have hnonneg : 0 ≤ ((Ξ * D.dataRowProj)ᵀ * Pξ⁻¹ * (Ξ * D.dataRowProj)).trace :=
    trace_transpose_mul_posDef_mul_nonneg hP.inv (Ξ * D.dataRowProj)
  linarith

/-- Uniqueness of $\Xi_{0,T}^\star$ as the fixed-$\Sigma_\xi$ global minimizer among consistent
noise matrices. -/
theorem mleNegLogLik_mleNoiseEst_eq_iff (D : TrajectoryDataset n m T)
    {Ξ : Matrix (Fin n) (Fin T) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleNegLogLik D.mleNoiseEst Pξ = mleNegLogLik Ξ Pξ ↔ Ξ = D.mleNoiseEst := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [mleNegLogLik_def, mleNegLogLik_def, D.trace_transpose_mul_eq_of_isConsistentNoise hΞ Pξ⁻¹]
    at heq
  have htr0 : ((Ξ * D.dataRowProj)ᵀ * Pξ⁻¹ * (Ξ * D.dataRowProj)).trace = 0 := by linarith
  have hR0 : Ξ * D.dataRowProj = 0 :=
    (trace_transpose_mul_posDef_mul_eq_zero_iff hP.inv (Ξ * D.dataRowProj)).mp htr0
  rw [hΞ.eq_rowProj_add_mleNoiseEst, hR0, zero_add]

/-- Global log-likelihood maximization at $\Xi_{0,T}^\star$ for fixed $\Sigma_\xi \succ 0$. -/
theorem mleLogLikelihood_le_mleNoiseEst (D : TrajectoryDataset n m T)
    {Ξ : Matrix (Fin n) (Fin T) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleLogLikelihood Ξ Pξ ≤ mleLogLikelihood D.mleNoiseEst Pξ := by
  rw [mleLogLikelihood_eq_neg_mleNegLogLik_sub Ξ hP,
    mleLogLikelihood_eq_neg_mleNegLogLik_sub D.mleNoiseEst hP]
  linarith [D.mleNegLogLik_mleNoiseEst_le hP hΞ]

/-- Uniqueness of $\Xi_{0,T}^\star$ for fixed-$\Sigma_\xi$ log-likelihood maximization. -/
theorem mleLogLikelihood_eq_mleNoiseEst_iff (D : TrajectoryDataset n m T)
    {Ξ : Matrix (Fin n) (Fin T) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleLogLikelihood Ξ Pξ = mleLogLikelihood D.mleNoiseEst Pξ ↔ Ξ = D.mleNoiseEst := by
  rw [mleLogLikelihood_eq_neg_mleNegLogLik_sub Ξ hP,
    mleLogLikelihood_eq_neg_mleNegLogLik_sub D.mleNoiseEst hP,
    ← D.mleNegLogLik_mleNoiseEst_eq_iff hP hΞ]
  constructor <;> intro h <;> linarith

private lemma mleNegLogLik_mleNoiseEst_cov_step (D : TrajectoryDataset n m T) (hT : 0 < T)
    (hCov : D.mleCovEst.PosDef) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef) :
    mleNegLogLik D.mleNoiseEst D.mleCovEst ≤ mleNegLogLik D.mleNoiseEst Pξ ∧
      (mleNegLogLik D.mleNoiseEst D.mleCovEst = mleNegLogLik D.mleNoiseEst Pξ ↔
        Pξ = D.mleCovEst) := by
  open scoped MatrixOrder in
  set S := D.mleCovEst
  let R := CFC.sqrt S
  let M := R * Pξ⁻¹ * R
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
  have hR_unit : IsUnit R := hCov.isStrictlyPositive.isUnit_cfcSqrt S
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_inj : Function.Injective R.mulVec := by
    intro x y hxy
    have hv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
    calc
      x = (R⁻¹ * R) *ᵥ x := by rw [hv, Matrix.one_mulVec]
      _ = R⁻¹ *ᵥ (R *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = R⁻¹ *ᵥ (R *ᵥ y) := by rw [hxy]
      _ = (R⁻¹ * R) *ᵥ y := Matrix.mulVec_mulVec _ _ _
      _ = y := by rw [hv, Matrix.one_mulVec]
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hM : M.PosDef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm] using
      hP.inv.conjTranspose_mul_mul_same (B := R) hR_inj
  have hRsq : R * R = S := CFC.sqrt_mul_sqrt_self S hCov.posSemidef.nonneg
  have hM_det : M.det = S.det * (Pξ.det)⁻¹ := by
    calc
      M.det = R.det * Pξ⁻¹.det * R.det := by simp only [M, Matrix.det_mul]
      _ = (R * R).det * Pξ⁻¹.det := by rw [Matrix.det_mul]; ring
      _ = S.det * (Pξ.det)⁻¹ := by rw [hRsq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hM_logdet : Real.log M.det = Real.log S.det - Real.log Pξ.det := by
    rw [hM_det, Real.log_mul hCov.det_pos.ne' (inv_ne_zero hP.det_pos.ne'), Real.log_inv]
    ring
  have hM_trace : M.trace = (Pξ⁻¹ * S).trace := hCov.posSemidef.trace_sqrt_mul_mul_sqrt Pξ⁻¹
  have hCovMul : D.mleNoiseEst * D.mleNoiseEstᵀ = (T : ℝ) • S := by
    have hscaled := congrArg ((T : ℝ) • ·) D.mleCovEst_eq_smul_mleNoiseEst_mul_transpose_aux
    simpa [S, smul_smul, mul_inv_cancel₀ hTne] using hscaled.symm
  have htrace_eq : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      (D.mleNoiseEstᵀ * Q * D.mleNoiseEst).trace = (T : ℝ) * (Q * S).trace := fun Q ↦ by
    calc
      (D.mleNoiseEstᵀ * Q * D.mleNoiseEst).trace
        = (D.mleNoiseEstᵀ * (Q * D.mleNoiseEst)).trace := by rw [Matrix.mul_assoc]
      _ = (Q * D.mleNoiseEst * D.mleNoiseEstᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Q * (D.mleNoiseEst * D.mleNoiseEstᵀ)).trace := by rw [Matrix.mul_assoc]
      _ = (Q * ((T : ℝ) • S)).trace := by rw [hCovMul]
      _ = (T : ℝ) * (Q * S).trace := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hCovDet : IsUnit S.det := IsUnit.mk0 _ hCov.det_pos.ne'
  have hNLL_S :
      mleNegLogLik D.mleNoiseEst S =
        ((T : ℝ) / 2) * (Real.log S.det + Fintype.card (Fin n)) := by
    rw [mleNegLogLik_def, htrace_eq S⁻¹, Matrix.nonsing_inv_mul _ hCovDet, Matrix.trace_one]
    ring
  have hNLL_P :
      mleNegLogLik D.mleNoiseEst Pξ =
        ((T : ℝ) / 2) * (Real.log Pξ.det + (Pξ⁻¹ * S).trace) := by
    rw [mleNegLogLik_def, htrace_eq Pξ⁻¹]
    ring
  have hlog_ineq : Real.log M.det ≤ M.trace - Fintype.card (Fin n) :=
    Matrix.log_det_le_trace_sub_card hM
  have hdiff :
      mleNegLogLik D.mleNoiseEst Pξ - mleNegLogLik D.mleNoiseEst S =
        ((T : ℝ) / 2) * (M.trace - Fintype.card (Fin n) - Real.log M.det) := by
    rw [hNLL_P, hNLL_S, hM_logdet, hM_trace]
    ring
  have hle : mleNegLogLik D.mleNoiseEst S ≤ mleNegLogLik D.mleNoiseEst Pξ := by
    have hnonneg : 0 ≤ ((T : ℝ) / 2) * (M.trace - Fintype.card (Fin n) - Real.log M.det) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hlog_ineq)
    linarith
  have heq_iff : mleNegLogLik D.mleNoiseEst S = mleNegLogLik D.mleNoiseEst Pξ ↔ Pξ = S := by
    have hT2ne : (T : ℝ) / 2 ≠ 0 := by positivity
    have hM_eq_one_iff : M = 1 ↔ Pξ = S := by
      refine ⟨fun hM1 ↦ ?_, fun hPS ↦ ?_⟩
      · have hPinv : Pξ⁻¹ = S⁻¹ := by
          have h1 : R⁻¹ * M * R⁻¹ = R⁻¹ * 1 * R⁻¹ := by rw [hM1]
          have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
          have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
          have hL : R⁻¹ * M * R⁻¹ = Pξ⁻¹ := by
            calc
              R⁻¹ * (R * Pξ⁻¹ * R) * R⁻¹
                = (R⁻¹ * R) * Pξ⁻¹ * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
              _ = Pξ⁻¹ := by rw [hRinv_mul, hR_mul_inv, Matrix.one_mul, Matrix.mul_one]
          have hR : R⁻¹ * 1 * R⁻¹ = S⁻¹ := by
            refine (Matrix.inv_eq_right_inv ?_).symm
            calc
              S * (R⁻¹ * 1 * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by
                rw [hRsq, Matrix.mul_one]
              _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
              _ = R * R⁻¹ := by conv_lhs => rw [hR_mul_inv, Matrix.mul_one]
              _ = 1 := hR_mul_inv
          rw [hL, hR] at h1
          exact h1
        have hPdet : IsUnit Pξ.det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
        calc
          Pξ = (Pξ⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv _ hPdet).symm
          _ = (S⁻¹)⁻¹ := by rw [hPinv]
          _ = S := Matrix.nonsing_inv_nonsing_inv _ hCovDet
      · subst hPS
        have hSinj : R * S⁻¹ * R = 1 := by
          have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
          have hinv_eq : R * S⁻¹ * R = R * (R⁻¹ * R⁻¹) * R := by
            have hSinv : S⁻¹ = R⁻¹ * R⁻¹ := by
              refine Matrix.inv_eq_right_inv ?_
              calc
                S * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [hRsq]
                _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
                _ = R * R⁻¹ := by conv_lhs => rw [hR_mul_inv, Matrix.mul_one]
                _ = 1 := hR_mul_inv
            rw [hSinv]
          rw [hinv_eq]
          calc
            R * (R⁻¹ * R⁻¹) * R = (R * R⁻¹) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [hR_mul_inv, Matrix.nonsing_inv_mul R hRdet, Matrix.one_mul]
        exact hSinj
    constructor
    · intro hEq
      have h0 : ((T : ℝ) / 2) * (M.trace - Fintype.card (Fin n) - Real.log M.det) = 0 := by
        linarith [hdiff]
      rcases mul_eq_zero.mp h0 with hT0 | hlog0
      · exact False.elim (hT2ne hT0)
      · have hlogEq : Real.log M.det = M.trace - Fintype.card (Fin n) := by linarith
        exact hM_eq_one_iff.mp ((Matrix.log_det_eq_trace_sub_card_iff hM).mp hlogEq)
    · intro hEq
      rw [hEq]
  exact ⟨hle, heq_iff⟩

/-- **Theorem (`thm:MLE_solution`) — Joint Global Optimality**: when $T > 0$ and
$\Sigma_\xi^\star \succ 0$, $(\Xi_{0,T}^\star, \Sigma_\xi^\star)$ globally minimizes the
negative log-likelihood over all consistent $\Xi$ and positive-definite $\Sigma_\xi \succ 0$. -/
theorem mleNegLogLik_mleSolution_le (D : TrajectoryDataset n m T) (hT : 0 < T)
    (hCov : D.mleCovEst.PosDef) {Ξ : Matrix (Fin n) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleNegLogLik D.mleNoiseEst D.mleCovEst ≤ mleNegLogLik Ξ Pξ :=
  (D.mleNegLogLik_mleNoiseEst_cov_step hT hCov hP).1.trans (D.mleNegLogLik_mleNoiseEst_le hP hΞ)

/-- **Theorem (`thm:MLE_solution`) — Joint Uniqueness**: equality in
`mleNegLogLik_mleSolution_le` holds if and only if $\Xi = \Xi_{0,T}^\star$ and
$\Sigma_\xi = \Sigma_\xi^\star$. -/
theorem mleNegLogLik_mleSolution_eq_iff (D : TrajectoryDataset n m T) (hT : 0 < T)
    (hCov : D.mleCovEst.PosDef) {Ξ : Matrix (Fin n) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleNegLogLik D.mleNoiseEst D.mleCovEst = mleNegLogLik Ξ Pξ ↔
      Ξ = D.mleNoiseEst ∧ Pξ = D.mleCovEst := by
  have h1 := (D.mleNegLogLik_mleNoiseEst_cov_step hT hCov hP).1
  have h2 := D.mleNegLogLik_mleNoiseEst_le hP hΞ
  have hiff1 := (D.mleNegLogLik_mleNoiseEst_cov_step hT hCov hP).2
  have hiff2 := D.mleNegLogLik_mleNoiseEst_eq_iff hP hΞ
  refine ⟨fun heq ↦ ?_, fun ⟨hΞeq, hPeq⟩ ↦ by rw [hΞeq, hPeq]⟩
  have ha : mleNegLogLik D.mleNoiseEst D.mleCovEst = mleNegLogLik D.mleNoiseEst Pξ := by
    linarith
  have hb : mleNegLogLik D.mleNoiseEst Pξ = mleNegLogLik Ξ Pξ := by linarith
  exact ⟨hiff2.mp hb, hiff1.mp ha⟩

/-- **Theorem (`thm:MLE_solution`) — Log-Likelihood Global Maximum**: when $T > 0$ and
$\Sigma_\xi^\star \succ 0$, $(\Xi_{0,T}^\star, \Sigma_\xi^\star)$ globally maximizes the
Gaussian log-likelihood over all consistent $\Xi$ and positive-definite $\Sigma_\xi \succ 0$. -/
theorem mleLogLikelihood_le_mleSolution (D : TrajectoryDataset n m T) (hT : 0 < T)
    (hCov : D.mleCovEst.PosDef) {Ξ : Matrix (Fin n) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleLogLikelihood Ξ Pξ ≤ mleLogLikelihood D.mleNoiseEst D.mleCovEst := by
  rw [mleLogLikelihood_eq_neg_mleNegLogLik_sub Ξ hP,
    mleLogLikelihood_eq_neg_mleNegLogLik_sub D.mleNoiseEst hCov]
  linarith [D.mleNegLogLik_mleSolution_le hT hCov hP hΞ]

/-- **Theorem (`thm:MLE_solution`) — Log-Likelihood Global Uniqueness**: equality in
`mleLogLikelihood_le_mleSolution` holds iff $\Xi = \Xi_{0,T}^\star$ and
$\Sigma_\xi = \Sigma_\xi^\star$. -/
theorem mleLogLikelihood_eq_mleSolution_iff (D : TrajectoryDataset n m T) (hT : 0 < T)
    (hCov : D.mleCovEst.PosDef) {Ξ : Matrix (Fin n) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hP : Pξ.PosDef) (hΞ : D.IsConsistentNoise Ξ) :
    mleLogLikelihood Ξ Pξ = mleLogLikelihood D.mleNoiseEst D.mleCovEst ↔
      Ξ = D.mleNoiseEst ∧ Pξ = D.mleCovEst := by
  rw [mleLogLikelihood_eq_neg_mleNegLogLik_sub Ξ hP,
    mleLogLikelihood_eq_neg_mleNegLogLik_sub D.mleNoiseEst hCov,
    ← D.mleNegLogLik_mleSolution_eq_iff hT hCov hP hΞ]
  constructor <;> intro h <;> linarith

/-- The MLE covariance estimator $\Sigma_\xi^\star$ is always positive semidefinite. -/
theorem posSemidef_mleCovEst (D : TrajectoryDataset n m T) : D.mleCovEst.PosSemidef := by
  rw [D.mleCovEst_eq_smul_mleNoiseEst_mul_transpose_aux]
  have hnonneg : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose D.mleNoiseEst).smul hnonneg

end TrajectoryDataset

/-- Remark on singular disturbance covariance (Section 4.1): if $D \in \mathbb{R}^{n \times d}$,
then $\mathrm{rank}(D D^\top) \le d$. -/
theorem rank_noiseCovariance_le {n d : ℕ} (Dmat : Matrix (Fin n) (Fin d) ℝ) :
    (noiseCovariance Dmat).rank ≤ d := by
  rw [noiseCovariance_def]
  exact (Matrix.rank_mul_le_left Dmat Dmatᵀ).trans
    (by simpa [Fintype.card_fin] using Dmat.rank_le_card_width)

/-- When $d < n$, $\mathrm{rank}(\Sigma_\xi) < n$. -/
theorem rank_noiseCovariance_lt_of_lt {n d : ℕ} (hd : d < n) (Dmat : Matrix (Fin n) (Fin d) ℝ) :
    (noiseCovariance Dmat).rank < n :=
  lt_of_le_of_lt (rank_noiseCovariance_le Dmat) hd

/-- When $d < n$, the disturbance covariance $\Sigma_\xi = D D^\top$ is singular ($\det \Sigma_\xi
= 0$). -/
theorem det_noiseCovariance_eq_zero_of_lt {n d : ℕ} (hd : d < n)
    (Dmat : Matrix (Fin n) (Fin d) ℝ) :
    (noiseCovariance Dmat).det = 0 := by
  by_contra hdet
  have hrank : (noiseCovariance Dmat).rank = n := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  exact (rank_noiseCovariance_lt_of_lt hd Dmat).ne hrank

/-- When $d < n$, the disturbance covariance $\Sigma_\xi = D D^\top$ is never positive definite,
making the Gaussian MLE infeasible. -/
theorem not_posDef_noiseCovariance_of_lt {n d : ℕ} (hd : d < n)
    (Dmat : Matrix (Fin n) (Fin d) ℝ) :
    ¬ (noiseCovariance Dmat).PosDef :=
  fun hpd ↦ hpd.det_pos.ne' (det_noiseCovariance_eq_zero_of_lt hd Dmat)

/-! ### 3. ReLU Neural Network Noise Estimator (Section 4.2) -/

/-- Elementwise ReLU activation function $\max(v, 0)$ on $\mathbb{R}^p$. -/
def reluVec {p : ℕ} (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ max (v i) 0

/-- Definitional expansion of `reluVec`. -/
theorem reluVec_def {p : ℕ} (v : Fin p → ℝ) :
    reluVec v = fun i ↦ max (v i) 0 := rfl

@[simp, grind =]
lemma reluVec_apply {p : ℕ} (v : Fin p → ℝ) (i : Fin p) :
    reluVec v i = max (v i) 0 := rfl

/-- Every component of `reluVec v` is nonnegative. -/
theorem reluVec_nonneg {p : ℕ} (v : Fin p → ℝ) (i : Fin p) : 0 ≤ reluVec v i :=
  le_max_right _ _

/-- Single ReLU feed-forward layer $f_k(x) = \max(W_k x + b_k, 0)$. -/
def reluLayerStep {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  reluVec (W *ᵥ x + b)

/-- Definitional expansion of `reluLayerStep`. -/
theorem reluLayerStep_def {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (x : Fin dIn → ℝ) :
    reluLayerStep W b x = reluVec (W *ᵥ x + b) := rfl

@[simp, grind =]
lemma reluLayerStep_apply {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (x : Fin dIn → ℝ) (i : Fin dOut) :
    reluLayerStep W b x i = max ((W *ᵥ x) i + b i) 0 := rfl

/-- Every output entry of `reluLayerStep` is nonnegative. -/
theorem reluLayerStep_nonneg {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (x : Fin dIn → ℝ) (i : Fin dOut) :
    0 ≤ reluLayerStep W b x i :=
  reluVec_nonneg _ i

/-- Finite-depth feed-forward ReLU neural network mapping $\mathbb{R}^{d_{\mathrm{in}}} \to
\mathbb{R}^{d_{\mathrm{out}}}$ by finite composition of affine-ReLU layers. -/
inductive ReLUNetwork : ℕ → ℕ → Type
  | id (d : ℕ) : ReLUNetwork d d
  | layer {dIn dMid dOut : ℕ} (W : Matrix (Fin dMid) (Fin dIn) ℝ) (b : Fin dMid → ℝ)
      (rest : ReLUNetwork dMid dOut) : ReLUNetwork dIn dOut

/-- Forward pass of a finite-layer `ReLUNetwork`. -/
def nnNoiseForward : {dIn dOut : ℕ} → ReLUNetwork dIn dOut → (Fin dIn → ℝ) → (Fin dOut → ℝ)
  | _, _, .id _, x => x
  | _, _, .layer W b rest, x => nnNoiseForward rest (reluLayerStep W b x)

/-- Base case of `nnNoiseForward` on the zero-layer network. -/
@[simp, grind =]
theorem nnNoiseForward_id {d : ℕ} (x : Fin d → ℝ) :
    nnNoiseForward (.id d) x = x := rfl

/-- Recursive layer evaluation of `nnNoiseForward`. -/
@[simp, grind =]
theorem nnNoiseForward_layer {dIn dMid dOut : ℕ} (W : Matrix (Fin dMid) (Fin dIn) ℝ)
    (b : Fin dMid → ℝ) (rest : ReLUNetwork dMid dOut) (x : Fin dIn → ℝ) :
    nnNoiseForward (.layer W b rest) x = nnNoiseForward rest (reluLayerStep W b x) := rfl

/-- Flattened dataset input vector
$x = [x_0^{(d)\top}, x_1^{(d)\top}, \dots, x_T^{(d)\top}, u_0^{(d)\top}, \dots,
u_{T-1}^{(d)\top}]^\top \in \mathbb{R}^{n(T+1) + mT}$ for the NN noise estimator. -/
def nnNoiseInput {n m T : ℕ} (D : TrajectoryDataset n m T) :
    Fin (n * (T + 1) + m * T) → ℝ :=
  fun r ↦ match finSumFinEquiv.symm r with
    | Sum.inl p =>
        let ki := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n (T + 1)) p)
        D.xData ki.1 ki.2
    | Sum.inr q =>
        let ki := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m T) q)
        D.uData ki.1 ki.2

/-- Definitional expansion of `nnNoiseInput`. -/
theorem nnNoiseInput_def {n m T : ℕ} (D : TrajectoryDataset n m T) :
    nnNoiseInput D =
      fun r ↦ match finSumFinEquiv.symm r with
        | Sum.inl p =>
            let ki := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n (T + 1)) p)
            D.xData ki.1 ki.2
        | Sum.inr q =>
            let ki := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m T) q)
            D.uData ki.1 ki.2 :=
  rfl

/-- Column-major vectorization $\mathrm{vec}(\Xi) = [\xi_0^\top, \dots, \xi_{T-1}^\top]^\top \in
\mathbb{R}^{n T}$ of a disturbance matrix $\Xi \in \mathbb{R}^{n \times T}$. -/
def vecNoiseMatrix {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ) : Fin (n * T) → ℝ :=
  fun r ↦
    let ki := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n T) r)
    Ξ ki.2 ki.1

/-- Unvectorization $\mathrm{vec}^{-1}(y) \in \mathbb{R}^{n \times T}$ of a flattened disturbance
vector $y \in \mathbb{R}^{n T}$. -/
def unvecNoiseMatrix {n T : ℕ} (y : Fin (n * T) → ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i k ↦ y (Fin.cast (Nat.mul_comm T n) (finProdFinEquiv (k, i)))

/-- Definitional expansion of `unvecNoiseMatrix`. -/
theorem unvecNoiseMatrix_def {n T : ℕ} (y : Fin (n * T) → ℝ) :
    unvecNoiseMatrix y =
      Matrix.of fun i k ↦ y (Fin.cast (Nat.mul_comm T n) (finProdFinEquiv (k, i))) :=
  rfl

@[simp, grind =]
lemma unvecNoiseMatrix_apply {n T : ℕ} (y : Fin (n * T) → ℝ) (i : Fin n) (k : Fin T) :
    unvecNoiseMatrix y i k = y (Fin.cast (Nat.mul_comm T n) (finProdFinEquiv (k, i))) :=
  rfl

/-- `unvecNoiseMatrix` is left inverse to `vecNoiseMatrix`. -/
@[simp]
theorem unvecNoiseMatrix_vecNoiseMatrix {n T : ℕ} (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    unvecNoiseMatrix (vecNoiseMatrix Ξ) = Ξ := by
  ext i k
  simp [vecNoiseMatrix]

/-- `vecNoiseMatrix` is left inverse to `unvecNoiseMatrix`. -/
@[simp]
theorem vecNoiseMatrix_unvecNoiseMatrix {n T : ℕ} (y : Fin (n * T) → ℝ) :
    vecNoiseMatrix (unvecNoiseMatrix y) = y := by
  ext r
  rw [vecNoiseMatrix, unvecNoiseMatrix_apply]
  congr 1
  have hr :
      Fin.cast (Nat.mul_comm T n)
        (finProdFinEquiv (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n T) r))) = r := by
    rw [finProdFinEquiv.apply_symm_apply]
    ext
    rfl
  exact hr

/-- Unvectorized noise realization matrix estimate $\hat{\Xi}_{0,T} = \mathrm{vec}^{-1}(f(x))$
produced by a ReLU neural network `net`. -/
def nnNoiseEst {n m T : ℕ} (net : ReLUNetwork (n * (T + 1) + m * T) (n * T))
    (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin T) ℝ :=
  unvecNoiseMatrix (nnNoiseForward net (nnNoiseInput D))

/-- Definitional expansion of `nnNoiseEst`. -/
theorem nnNoiseEst_def {n m T : ℕ} (net : ReLUNetwork (n * (T + 1) + m * T) (n * T))
    (D : TrajectoryDataset n m T) :
    nnNoiseEst net D = unvecNoiseMatrix (nnNoiseForward net (nnNoiseInput D)) := rfl

/-- Sample noise covariance matrix $\hat{\Sigma}_\xi = \frac{1}{T} \hat{\Xi} \hat{\Xi}^\top$
computed from any estimated noise matrix $\hat{\Xi} \in \mathbb{R}^{n \times T}$. -/
noncomputable def sampleNoiseCov {n T : ℕ} (Ξhat : Matrix (Fin n) (Fin T) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / (T : ℝ)) • (Ξhat * Ξhatᵀ)

/-- Definitional expansion of `sampleNoiseCov`. -/
theorem sampleNoiseCov_def {n T : ℕ} (Ξhat : Matrix (Fin n) (Fin T) ℝ) :
    sampleNoiseCov Ξhat = (1 / (T : ℝ)) • (Ξhat * Ξhatᵀ) := rfl

@[simp, grind =]
lemma sampleNoiseCov_apply {n T : ℕ} (Ξhat : Matrix (Fin n) (Fin T) ℝ) (i j : Fin n) :
    sampleNoiseCov Ξhat i j = ((1 / (T : ℝ)) • (Ξhat * Ξhatᵀ)) i j := rfl

/-- The sample noise covariance `sampleNoiseCov Ξhat` is positive semidefinite for any estimated
noise matrix $\hat{\Xi}$. -/
theorem posSemidef_sampleNoiseCov {n T : ℕ} (Ξhat : Matrix (Fin n) (Fin T) ℝ) :
    (sampleNoiseCov Ξhat).PosSemidef := by
  rw [sampleNoiseCov_def]
  have hnonneg : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose Ξhat).smul hnonneg

/-- The sample noise covariance `sampleNoiseCov Ξhat` is Hermitian. -/
theorem isHermitian_sampleNoiseCov {n T : ℕ} (Ξhat : Matrix (Fin n) (Fin T) ℝ) :
    (sampleNoiseCov Ξhat).IsHermitian :=
  (posSemidef_sampleNoiseCov Ξhat).isHermitian

/-- The sample noise covariance `sampleNoiseCov Ξhat` is symmetric. -/
@[simp]
theorem isSymm_sampleNoiseCov {n T : ℕ} (Ξhat : Matrix (Fin n) (Fin T) ℝ) :
    (sampleNoiseCov Ξhat).IsSymm :=
  isHermitian_sampleNoiseCov Ξhat

/-- ReLU neural network disturbance covariance estimate $\hat{\Sigma}_\xi =
\frac{1}{T} \hat{\Xi}_{0,T} \hat{\Xi}_{0,T}^\top$. -/
noncomputable def nnCovEst {n m T : ℕ} (net : ReLUNetwork (n * (T + 1) + m * T) (n * T))
    (D : TrajectoryDataset n m T) : Matrix (Fin n) (Fin n) ℝ :=
  sampleNoiseCov (nnNoiseEst net D)

/-- Definitional expansion of `nnCovEst`. -/
theorem nnCovEst_def {n m T : ℕ} (net : ReLUNetwork (n * (T + 1) + m * T) (n * T))
    (D : TrajectoryDataset n m T) :
    nnCovEst net D = sampleNoiseCov (nnNoiseEst net D) := rfl

/-- The NN sample disturbance covariance `nnCovEst net D` is positive semidefinite. -/
theorem posSemidef_nnCovEst {n m T : ℕ} (net : ReLUNetwork (n * (T + 1) + m * T) (n * T))
    (D : TrajectoryDataset n m T) :
    (nnCovEst net D).PosSemidef :=
  posSemidef_sampleNoiseCov (nnNoiseEst net D)

/-! ### 4. Indirect Certainty-Equivalence Design and CE-to-MLE Equivalence (Section 4.3) -/

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- Indirect certainty-equivalence least-squares residual $X_{1,T} - [B' \ A'] \mathcal{S}$. -/
def indirectLSResidual (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin T) ℝ :=
  D.X1T - Matrix.fromCols B' A' * D.Smat

/-- Definitional expansion of `TrajectoryDataset.indirectLSResidual`. -/
theorem indirectLSResidual_def (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    D.indirectLSResidual B' A' = D.X1T - Matrix.fromCols B' A' * D.Smat := rfl

@[simp, grind =]
lemma indirectLSResidual_apply (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (k : Fin T) :
    D.indirectLSResidual B' A' i k = (D.X1T - Matrix.fromCols B' A' * D.Smat) i k := rfl

/-- **CE-to-MLE equivalence (noise realization)**: the indirect certainty-equivalence residual
$X_{1,T} - [\hat{B} \ \hat{A}] \mathcal{S}$ equals the MLE noise estimator
$\Xi_{0,T}^\star = X_{1,T}(I_T - \mathcal{S}^\dagger \mathcal{S})$. -/
theorem indirectLSResidual_ceEstB_ceEstA (D : TrajectoryDataset n m T) :
    D.indirectLSResidual D.ceEstB D.ceEstA = D.mleNoiseEst := by
  rw [indirectLSResidual_def, D.fromCols_ceEstB_ceEstA, D.ceSystemEst_def, D.mleNoiseEst_def,
    D.dataNullProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-- **CE-to-MLE equivalence (covariance)**: the sample covariance induced by the indirect
certainty-equivalence noise estimate equals the MLE disturbance covariance $\Sigma_\xi^\star$. -/
theorem sampleNoiseCov_indirectLSResidual_ceEst (D : TrajectoryDataset n m T) :
    sampleNoiseCov (D.indirectLSResidual D.ceEstB D.ceEstA) = D.mleCovEst := by
  rw [D.indirectLSResidual_ceEstB_ceEstA, sampleNoiseCov_def,
    D.mleCovEst_eq_smul_mleNoiseEst_mul_transpose_aux]

/-- Residual decomposition around the certainty-equivalence estimate $[\hat{B} \ \hat{A}]$:
$X_{1,T} - [B' \ A'] \mathcal{S} = \Xi_{0,T}^\star + ([\hat{B} \ \hat{A}] - [B' \ A'])
\mathcal{S}$. -/
theorem indirectLSResidual_eq_mleNoiseEst_add (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    D.indirectLSResidual B' A' =
      D.mleNoiseEst + (D.ceSystemEst - Matrix.fromCols B' A') * D.Smat := by
  have hce : D.mleNoiseEst = D.X1T - D.ceSystemEst * D.Smat := by
    rw [← D.indirectLSResidual_ceEstB_ceEstA, indirectLSResidual_def, D.fromCols_ceEstB_ceEstA]
  rw [indirectLSResidual_def, hce, Matrix.sub_mul]
  abel

/-- Right-orthogonality of $\Xi_{0,T}^\star$ and $([\hat{B} \ \hat{A}] - [B' \ A']) \mathcal{S}$:
$\Xi_{0,T}^\star \big(([\hat{B} \ \hat{A}] - [B' \ A']) \mathcal{S}\big)^\top = 0$. -/
theorem mleNoiseEst_mul_transpose_sub_mul_Smat (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    D.mleNoiseEst * ((D.ceSystemEst - Matrix.fromCols B' A') * D.Smat)ᵀ = 0 := by
  have hnull : D.dataNullProj * D.Smatᵀ = 0 := by
    have ht := congrArg Matrix.transpose D.Smat_mul_dataNullProj
    rwa [Matrix.transpose_mul, D.dataNullProj_transpose, Matrix.transpose_zero] at ht
  rw [D.mleNoiseEst_def, Matrix.transpose_mul]
  calc
    D.X1T * D.dataNullProj * (D.Smatᵀ * (D.ceSystemEst - Matrix.fromCols B' A')ᵀ)
      = D.X1T * (D.dataNullProj * D.Smatᵀ) * (D.ceSystemEst - Matrix.fromCols B' A')ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hnull, Matrix.mul_zero, Matrix.zero_mul]

/-- Frobenius inner product orthogonality:
$\mathrm{tr}\!\big((\Xi_{0,T}^\star)^\top ([\hat{B} \ \hat{A}] - [B' \ A']) \mathcal{S}\big) = 0$.
-/
theorem trace_transpose_mleNoiseEst_mul_sub_mul_Smat (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    (D.mleNoiseEstᵀ * ((D.ceSystemEst - Matrix.fromCols B' A') * D.Smat)).trace = 0 := by
  rw [Matrix.trace_mul_comm, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, D.mleNoiseEst_mul_transpose_sub_mul_Smat B' A', Matrix.trace_zero]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **Pythagorean Frobenius identity** for indirect least-squares estimation:
$\|X_{1,T} - [B' \ A'] \mathcal{S}\|_{\mathrm{F}}^2 = \|\Xi_{0,T}^\star\|_{\mathrm{F}}^2 +
\|([\hat{B} \ \hat{A}] - [B' \ A']) \mathcal{S}\|_{\mathrm{F}}^2$. -/
theorem frobenius_norm_sq_indirectLSResidual (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    ‖D.indirectLSResidual B' A'‖ ^ 2 =
      ‖D.mleNoiseEst‖ ^ 2 + ‖(D.ceSystemEst - Matrix.fromCols B' A') * D.Smat‖ ^ 2 := by
  set E := (D.ceSystemEst - Matrix.fromCols B' A') * D.Smat
  have hcross1 : (D.mleNoiseEstᵀ * E).trace = 0 :=
    D.trace_transpose_mleNoiseEst_mul_sub_mul_Smat B' A'
  have hcross2 : (Eᵀ * D.mleNoiseEst).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hcross1]
  rw [D.indirectLSResidual_eq_mleNoiseEst_add B' A',
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross1, hcross2]
  ring

/-- **Indirect certainty-equivalence Frobenius optimality** (`eq:indirect_design`):
$(\hat{B}, \hat{A})$ minimizes $\|X_{1,T} - [B' \ A'] \mathcal{S}\|_{\mathrm{F}}$ over all
$(B', A')$. -/
theorem indirect_ceSystemEst_frobenius_min (D : TrajectoryDataset n m T)
    (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    ‖D.indirectLSResidual D.ceEstB D.ceEstA‖ ≤ ‖D.indirectLSResidual B' A'‖ := by
  have hsq :
      ‖D.indirectLSResidual D.ceEstB D.ceEstA‖ ^ 2 ≤ ‖D.indirectLSResidual B' A'‖ ^ 2 := by
    rw [D.indirectLSResidual_ceEstB_ceEstA, D.frobenius_norm_sq_indirectLSResidual B' A']
    have hnonneg : 0 ≤ ‖(D.ceSystemEst - Matrix.fromCols B' A') * D.Smat‖ ^ 2 := sq_nonneg _
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Uniqueness under persistency of excitation** (`eq:indirect_design`): when `D.HasPEData`,
$\|X_{1,T} - [\hat{B} \ \hat{A}] \mathcal{S}\|_{\mathrm{F}} =
\|X_{1,T} - [B' \ A'] \mathcal{S}\|_{\mathrm{F}}$ holds if and only if
$B' = \hat{B}$ and $A' = \hat{A}$. -/
theorem indirect_ceSystemEst_frobenius_min_eq_iff {D : TrajectoryDataset n m T}
    (hPE : D.HasPEData) (B' : Matrix (Fin n) (Fin m) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    ‖D.indirectLSResidual D.ceEstB D.ceEstA‖ = ‖D.indirectLSResidual B' A'‖ ↔
      B' = D.ceEstB ∧ A' = D.ceEstA := by
  refine ⟨fun heq ↦ ?_, fun ⟨hB, hA⟩ ↦ by rw [hB, hA]⟩
  have hsq :
      ‖D.indirectLSResidual D.ceEstB D.ceEstA‖ ^ 2 = ‖D.indirectLSResidual B' A'‖ ^ 2 := by
    rw [heq]
  rw [D.indirectLSResidual_ceEstB_ceEstA, D.frobenius_norm_sq_indirectLSResidual B' A'] at hsq
  have hEnorm0 : ‖(D.ceSystemEst - Matrix.fromCols B' A') * D.Smat‖ = 0 := by
    nlinarith [sq_nonneg ‖(D.ceSystemEst - Matrix.fromCols B' A') * D.Smat‖]
  have hE0 : (D.ceSystemEst - Matrix.fromCols B' A') * D.Smat = 0 :=
    norm_eq_zero.mp hEnorm0
  have hdiff0 : D.ceSystemEst - Matrix.fromCols B' A' = 0 := by
    calc
      D.ceSystemEst - Matrix.fromCols B' A'
        = (D.ceSystemEst - Matrix.fromCols B' A') * (D.Smat * D.Smat.pinv) := by
            rw [hPE.Smat_mul_pinv, Matrix.mul_one]
      _ = ((D.ceSystemEst - Matrix.fromCols B' A') * D.Smat) * D.Smat.pinv :=
            (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hE0, Matrix.zero_mul]
  have hcols : Matrix.fromCols B' A' = Matrix.fromCols D.ceEstB D.ceEstA := by
    rw [D.fromCols_ceEstB_ceEstA]
    exact (sub_eq_zero.mp hdiff0).symm
  refine ⟨?_, ?_⟩
  · ext i j
    exact congrArg (fun M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ ↦ M i (Sum.inl j)) hcols
  · ext i j
    exact congrArg (fun M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ ↦ M i (Sum.inr j)) hcols

end Frobenius

end TrajectoryDataset

/-- Unconditional non-degenerate `Fin 2` joint-hypothesis witness for `thm:MLE_solution`
(`0 < T`, controllable `A ≠ 0`, `B ≠ 0`, `D.HasPEData`, `D.IsRealizationOf A B`,
`D.mleCovEst.PosDef`, `Pξ.PosDef`, `D.IsConsistentNoise D.mleNoiseEst`, and KKT/optimality
conclusions). -/
theorem exists_mleCovEst_posDef_fin_two_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (Pξ : Matrix (Fin 2) (Fin 2) ℝ)
      (D : TrajectoryDataset 2 2 7),
      Matrix.IsControllable A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ Pξ.PosDef ∧
        D.HasPEData ∧ D.IsRealizationOf A B ∧
        D.mleCovEst.PosDef ∧ D.IsConsistentNoise D.mleNoiseEst := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pξ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let uData : Fin 7 → Fin 2 → ℝ := fun k ↦
    if k = 0 then ![1, 0] else if k = 1 then ![0, 1] else 0
  let xData : Fin 8 → Fin 2 → ℝ := fun k ↦
    if k.val = 4 then ![1, 0]
    else if k.val = 6 then ![0, 1]
    else 0
  let ξData : Fin 7 → Fin 2 → ℝ := fun k ↦ xData k.succ - A *ᵥ xData k.castSucc - B *ᵥ uData k
  let D : TrajectoryDataset 2 2 7 := ⟨uData, xData, ξData⟩
  have hCtrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    exact fun w _ ↦ by simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B w
  have hA_ne : A ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A] at this
  have hB_ne : B ≠ 0 := one_ne_zero
  have hReal : D.IsRealizationOf A B := fun k ↦ by
    ext i
    simp [D, ξData]
  have hSS : D.Smat * D.Smatᵀ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [D, TrajectoryDataset.Smat_def, uData, xData, Matrix.mul_apply, Fin.sum_univ_seven]
  have hUnit : IsUnit (D.Smat * D.Smatᴴ) := by
    change IsUnit (D.Smat * D.Smatᵀ)
    rw [hSS]
    exact isUnit_one
  have hPE : D.HasPEData := by
    rw [TrajectoryDataset.hasPEData_iff]
    simpa [Fintype.card_sum, Fintype.card_fin] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card D.Smat).mp hUnit
  have hPinv : D.Smat.pinv = D.Smatᵀ := by
    have hInj : Function.Injective D.Smat.vecMul :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective D.Smat).mp hUnit
    rw [Matrix.pinv_eq_of_vecMul_injective hInj]
    change D.Smatᵀ * (D.Smat * D.Smatᵀ)⁻¹ = D.Smatᵀ
    rw [hSS, inv_one, Matrix.mul_one]
  have hNull : D.dataNullProj = Matrix.diagonal ![0, 0, 1, 1, 0, 1, 0] := by
    rw [TrajectoryDataset.dataNullProj_def, hPinv]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [D, TrajectoryDataset.Smat_def, uData, xData, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  have hCovEq : D.mleCovEst = (1 / 7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TrajectoryDataset.mleCovEst_def, hNull, D, xData, Matrix.mul_apply,
        Fin.sum_univ_seven]
  have hCovPD : D.mleCovEst.PosDef := by
    rw [hCovEq]
    exact Matrix.PosDef.one.smul (by norm_num)
  exact ⟨A, B, Pξ, D, hCtrl, hA_ne, hB_ne, Matrix.PosDef.one, hPE, hReal, hCovPD,
    D.isConsistentNoise_mleNoiseEst⟩

end Papers.arxiv_2408_02777
