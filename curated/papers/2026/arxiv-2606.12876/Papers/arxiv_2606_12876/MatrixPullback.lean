module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_12876.Preliminaries
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# WMSE Rate-Distortion Equivalence, Spectral Diagonalization, and Matrix Codebook Pullback

This module formalizes the probabilistic and matrix-analytic reductions of the weighted mean
squared error (WMSE) rate-distortion equivalence from *Multi-Bitwidth Quantization for LLMs Using
Additive Codebooks* (arXiv:2606.12876v2) under standard Lean axioms:

1. **Expected WMSE, Expected Matrix MSE, and Expected Vector MSE**:
   Bochner-integral expected distortions
   $d_{\mathrm{WMSE}}(\boldsymbol{\mathsf{W}}, \widehat{\boldsymbol{\mathsf{W}}}) =
   \mathbb{E}[\|(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}})\boldsymbol{X}\|_F^2]$,
   $\mathbb{E}[\|\boldsymbol{\mathsf{Y}} - \widehat{\boldsymbol{\mathsf{Y}}}\|_F^2]$, and
   $\mathbb{E}[\|\boldsymbol{\mathsf{y}} - \widehat{\boldsymbol{\mathsf{y}}}\|_2^2]$, together with
   their sample-normalized and task-normalized variants, nonnegativity, symmetry, and the matrix
   and Kronecker-vectorized distortion equivalences
   $d_{\mathrm{WMSE}}(\boldsymbol{\mathsf{W}}, \widehat{\boldsymbol{\mathsf{W}}}) =
   \mathbb{E}[\|\boldsymbol{\mathsf{W}}\boldsymbol{X} -
   \widehat{\boldsymbol{\mathsf{W}}}\boldsymbol{X}\|_F^2] =
   \mathbb{E}[\|(\boldsymbol{X}^\top \otimes \boldsymbol{I}_{d_{\mathrm{out}}})\,
   (\mathrm{vec}(\boldsymbol{\mathsf{W}}) -
   \mathrm{vec}(\widehat{\boldsymbol{\mathsf{W}}}))\|_2^2]$.
2. **Zero-Mean i.i.d. Gaussian Weight Matrix Law and Transformed Output Covariance**:
   The canonical zero-mean i.i.d. Gaussian matrix law `iidGaussianMatrixMeasure` with entry
   variance $\sigma_w^2$ built from `TauCeti.Probability.matrixNormalMeasure`, its entrywise
   marginal Gaussian laws and pairwise entry covariances $\sigma_w^2 \delta_{i k} \delta_{j l}$,
   its vectorized multivariate Gaussian law, the transformed output covariance matrix
   $\boldsymbol{\Sigma}_{\mathsf{y}} = (\sigma_w^2 \boldsymbol{X}^\top \boldsymbol{X}) \otimes
   \boldsymbol{I}_{d_{\mathrm{out}}}$, the Kronecker congruence identity
   $(\boldsymbol{X}^\top \otimes \boldsymbol{I}) (\sigma_w^2 \boldsymbol{I})
   (\boldsymbol{X} \otimes \boldsymbol{I}) = \boldsymbol{\Sigma}_{\mathsf{y}}$, positive
   semidefiniteness and symmetry of $\boldsymbol{\Sigma}_{\mathsf{y}}$, and the exact pushforward
   laws of $\boldsymbol{\mathsf{Y}} = \boldsymbol{\mathsf{W}}\boldsymbol{X}$ and
   $\boldsymbol{\mathsf{y}} = \mathrm{vec}(\boldsymbol{\mathsf{W}}\boldsymbol{X})$.
3. **Spectral Diagonalization into Independent Scalar Gaussians**:
   The orthogonal eigenbasis matrix $\boldsymbol{U}$ and nonnegative eigenvalues $\{\lambda_p\}$ of
   $\boldsymbol{\Sigma}_{\mathsf{y}}$, the spectral factorization
   $\boldsymbol{\Sigma}_{\mathsf{y}} = \boldsymbol{U} \mathrm{diag}(\lambda) \boldsymbol{U}^\top$
   and diagonalization $\boldsymbol{U}^\top \boldsymbol{\Sigma}_{\mathsf{y}} \boldsymbol{U} =
   \mathrm{diag}(\lambda)$, the orthogonal pushforward rotating
   $\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_{\mathsf{y}})$ into the diagonal-covariance
   Gaussian $\mathcal{N}(\boldsymbol{0}, \mathrm{diag}(\lambda))$ with independent scalar
   components $\mathcal{N}(0, \lambda_p)$ (and the inverse rotation), and orthogonal preservation
   of Euclidean norms and expected vector MSE with componentwise MSE decomposition.
4. **Codebook Pullback to $\widehat{\boldsymbol{\mathsf{W}}}$ Across Cases of $\boldsymbol{X}$**:
   - **Case 1 (Square invertible $\boldsymbol{X}$, $d_{\mathrm{in}} = n$)**:
     $\widehat{\boldsymbol{\mathsf{W}}} = \widehat{\boldsymbol{\mathsf{Y}}} \boldsymbol{X}^{-1}$,
     proving $\widehat{\boldsymbol{\mathsf{W}}} \boldsymbol{X} = \widehat{\boldsymbol{\mathsf{Y}}}$
     and exact equality of pointwise and expected WMSE with the output MSE.
   - **Case 2 (Tall full-column-rank $\boldsymbol{X}$, $d_{\mathrm{in}} > n$,
     $\boldsymbol{X}^\top \boldsymbol{X}$ invertible)**:
     The Moore-Penrose left inverse
     $\boldsymbol{X}^+ = (\boldsymbol{X}^\top \boldsymbol{X})^{-1} \boldsymbol{X}^\top$ satisfying
     $\boldsymbol{X}^+ \boldsymbol{X} = \boldsymbol{I}_n$, the pullback
     $\widehat{\boldsymbol{\mathsf{W}}} = \widehat{\boldsymbol{\mathsf{Y}}} \boldsymbol{X}^+$, and
     exact equality of pointwise and expected WMSE with the output MSE.
   - **Case 3 (Wide full-row-rank $\boldsymbol{X}$, $d_{\mathrm{in}} < n$,
     $\boldsymbol{X} \boldsymbol{X}^\top$ invertible)**:
     The compact singular value decomposition structure `CompactSVDFactorization X`
     ($\boldsymbol{X} = \boldsymbol{U}_d \boldsymbol{S}_d \boldsymbol{V}_d^\top$ with orthogonal
     $\boldsymbol{U}_d$, positive singular values $\sigma_i > 0$, and semi-orthogonal
     $\boldsymbol{V}_d^\top \boldsymbol{V}_d = \boldsymbol{I}_{d_{\mathrm{in}}}$), universal
     existence of a compact SVD whenever $\det(\boldsymbol{X} \boldsymbol{X}^\top)$ is a unit,
     the invertible square surrogate
     $\widetilde{\boldsymbol{X}} = \boldsymbol{U}_d \boldsymbol{S}_d$ and compressed output
     $\widetilde{\boldsymbol{\mathsf{Y}}} = \boldsymbol{\mathsf{W}} \widetilde{\boldsymbol{X}}$,
     and the pullback
     $\widehat{\boldsymbol{\mathsf{W}}} =
     \widehat{\widetilde{\boldsymbol{\mathsf{Y}}}} \widetilde{\boldsymbol{X}}^{-1}$ preserving both
     pointwise and expected WMSE.

## Main declarations

- `Papers.arxiv_2606_12876.expectedWMSE`, `Papers.arxiv_2606_12876.expectedSampleWMSE`,
  `Papers.arxiv_2606_12876.expectedTaskWMSE`, `Papers.arxiv_2606_12876.expectedMSE`,
  `Papers.arxiv_2606_12876.expectedVecMSE`.
- `Papers.arxiv_2606_12876.expectedWMSE_eq_expectedMSE_mul`,
  `Papers.arxiv_2606_12876.expectedMSE_eq_expectedVecMSE`,
  `Papers.arxiv_2606_12876.expectedWMSE_eq_expectedVecMSE_kronecker`.
- `Papers.arxiv_2606_12876.iidGaussianMatrixMeasure`,
  `Papers.arxiv_2606_12876.map_apply_iidGaussianMatrixMeasure`,
  `Papers.arxiv_2606_12876.covariance_iidGaussianMatrixMeasure`,
  `Papers.arxiv_2606_12876.map_vec_iidGaussianMatrixMeasure`.
- `Papers.arxiv_2606_12876.outputCovMatrix`,
  `Papers.arxiv_2606_12876.outputCovMatrix_eq_kronecker_conj`,
  `Papers.arxiv_2606_12876.posSemidef_outputCovMatrix`,
  `Papers.arxiv_2606_12876.isHermitian_outputCovMatrix`,
  `Papers.arxiv_2606_12876.isSymm_outputCovMatrix`,
  `Papers.arxiv_2606_12876.map_mul_iidGaussianMatrixMeasure`,
  `Papers.arxiv_2606_12876.map_vec_mul_iidGaussianMatrixMeasure`,
  `Papers.arxiv_2606_12876.covMatrix_map_vec_mul_iidGaussianMatrixMeasure`.
- `Papers.arxiv_2606_12876.outputEigenBasisMatrix`,
  `Papers.arxiv_2606_12876.outputEigenvalues`,
  `Papers.arxiv_2606_12876.outputEigenBasisMatrix_transpose_mul_self`,
  `Papers.arxiv_2606_12876.outputEigenBasisMatrix_mul_transpose_self`,
  `Papers.arxiv_2606_12876.outputCovMatrix_spectral_decomp`,
  `Papers.arxiv_2606_12876.outputEigenvalues_nonneg`,
  `Papers.arxiv_2606_12876.transpose_mul_outputCovMatrix_mul_eq_diagonal`,
  `Papers.arxiv_2606_12876.map_outputEigenBasisMatrix_transpose_multivariateGaussian`,
  `Papers.arxiv_2606_12876.map_outputEigenBasisMatrix_multivariateGaussian_diagonal`,
  `Papers.arxiv_2606_12876.expectedVecMSE_outputEigenBasisMatrix_toEuclideanLin`.
- `Papers.arxiv_2606_12876.recoverWeightSquare`,
  `Papers.arxiv_2606_12876.recoverWeightSquare_mul_cancel`,
  `Papers.arxiv_2606_12876.rawWMSE_recoverWeightSquare`,
  `Papers.arxiv_2606_12876.expectedWMSE_recoverWeightSquare`.
- `Papers.arxiv_2606_12876.tallLeftInverse`, `Papers.arxiv_2606_12876.recoverWeightTall`,
  `Papers.arxiv_2606_12876.tallLeftInverse_mul_self`,
  `Papers.arxiv_2606_12876.recoverWeightTall_mul_cancel`,
  `Papers.arxiv_2606_12876.rawWMSE_recoverWeightTall`,
  `Papers.arxiv_2606_12876.expectedWMSE_recoverWeightTall`.
- `Papers.arxiv_2606_12876.CompactSVDFactorization`,
  `Papers.arxiv_2606_12876.nonempty_compactSVDFactorization_of_isUnit_mul_transpose`,
  `Papers.arxiv_2606_12876.CompactSVDFactorization.S_d`,
  `Papers.arxiv_2606_12876.CompactSVDFactorization.surrogateX`,
  `Papers.arxiv_2606_12876.CompactSVDFactorization.surrogateXInv`,
  `Papers.arxiv_2606_12876.CompactSVDFactorization.surrogateOutput`,
  `Papers.arxiv_2606_12876.CompactSVDFactorization.recoverWeightWide`,
  `Papers.arxiv_2606_12876.CompactSVDFactorization.rawWMSE_recoverWeightWide`,
  `Papers.arxiv_2606_12876.CompactSVDFactorization.expectedWMSE_recoverWeightWide`.

## Source correspondence

In `main.tex` (arXiv:2606.12876v2):
- Section 4 (lines 360–413) and Appendix F.1 Theorem 4 (`\label{thm:Sakrison}`, lines 1477–1569,
  1947–1957): `expectedWMSE`, `expectedMSE`, `expectedVecMSE`, `expectedWMSE_eq_expectedMSE_mul`,
  `expectedMSE_eq_expectedVecMSE`, `expectedWMSE_eq_expectedVecMSE_kronecker`,
  `iidGaussianMatrixMeasure`, `outputCovMatrix`, `outputCovMatrix_eq_kronecker_conj`,
  `map_mul_iidGaussianMatrixMeasure`, `map_vec_mul_iidGaussianMatrixMeasure`,
  `covMatrix_map_vec_mul_iidGaussianMatrixMeasure`.
- Section 4 (lines 405–409) and Appendix F.1 Step 2 of Theorem 4 (lines 1571–1618):
  `outputEigenBasisMatrix`, `outputEigenvalues`, `outputCovMatrix_spectral_decomp`,
  `outputEigenvalues_nonneg`, `transpose_mul_outputCovMatrix_mul_eq_diagonal`,
  `map_outputEigenBasisMatrix_transpose_multivariateGaussian`,
  `map_outputEigenBasisMatrix_multivariateGaussian_diagonal`,
  `expectedVecMSE_outputEigenBasisMatrix_toEuclideanLin`,
  `norm_outputEigenBasisMatrix_toEuclideanLin_sq`, `expectedVecMSE_eq_sum_component_sq`.
- Appendix F.1 Step 3 of Theorem 4 (lines 1791–1990):
  - Case 1 (lines 1821–1833, 1976–1978): `recoverWeightSquare`, `recoverWeightSquare_mul_cancel`,
    `rawWMSE_recoverWeightSquare`, `expectedWMSE_recoverWeightSquare`.
  - Case 2 (lines 1834–1853, 1979–1982): `tallLeftInverse`, `recoverWeightTall`,
    `tallLeftInverse_mul_self`, `recoverWeightTall_mul_cancel`, `rawWMSE_recoverWeightTall`,
    `expectedWMSE_recoverWeightTall`.
  - Case 3 (lines 1854–1932, 1983–1988): `CompactSVDFactorization`,
    `nonempty_compactSVDFactorization_of_isUnit_mul_transpose`,
    `CompactSVDFactorization.surrogateX`, `CompactSVDFactorization.surrogateXInv`,
    `CompactSVDFactorization.surrogateOutput`, `CompactSVDFactorization.recoverWeightWide`,
    `CompactSVDFactorization.rawWMSE_recoverWeightWide`,
    `CompactSVDFactorization.expectedWMSE_recoverWeightWide`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Kronecker Matrix ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_12876

/-! ### 1. Expected WMSE and Expected MSE Distortions -/

section ExpectedDistortions

variable {Ω ι κ ν α : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]

/-- Expected weighted mean squared error
$d_{\mathrm{WMSE}}(\boldsymbol{\mathsf{W}}, \widehat{\boldsymbol{\mathsf{W}}}) =
\mathbb{E}[\|(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}})\boldsymbol{X}\|_F^2]$
of random weight matrices `W W_hat : Ω → Matrix ι κ ℝ` with respect to a measure `P` and a
deterministic data matrix `X : Matrix κ ν ℝ`. -/
noncomputable def expectedWMSE (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ)
    (X : Matrix κ ν ℝ) : ℝ :=
  ∫ ω, rawWMSE (W ω) (W_hat ω) X ∂P
/-- Definitional unfolding of `expectedWMSE`. -/
lemma expectedWMSE_def (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedWMSE P W W_hat X = ∫ ω, rawWMSE (W ω) (W_hat ω) X ∂P := by rfl
/-- The expected weighted MSE is always nonnegative. -/
theorem expectedWMSE_nonneg (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    0 ≤ expectedWMSE P W W_hat X :=
  integral_nonneg fun ω ↦ rawWMSE_nonneg (W ω) (W_hat ω) X
/-- The expected weighted MSE between a random matrix and itself is zero. -/
@[simp, grind =]
theorem expectedWMSE_self (P : Measure Ω) (W : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedWMSE P W W X = 0 := by simp [expectedWMSE]
/-- The expected weighted MSE is symmetric in `W` and `W_hat`. -/
theorem expectedWMSE_symm (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedWMSE P W W_hat X = expectedWMSE P W_hat W X := by
  simp_rw [expectedWMSE_def, rawWMSE_symm]
/-- When the calibration matrix `X` is zero, the expected weighted MSE vanishes. -/
@[simp, grind =]
theorem expectedWMSE_zero_right (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ) :
    expectedWMSE P W W_hat (0 : Matrix κ ν ℝ) = 0 := by
  simp [expectedWMSE, rawWMSE_def]

/-- Expected per-sample weighted mean squared error
$\mathbb{E}[n^{-1} \|(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}})
\boldsymbol{X}\|_F^2]$. -/
noncomputable def expectedSampleWMSE (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ)
    (X : Matrix κ ν ℝ) : ℝ :=
  ∫ ω, sampleWMSE (W ω) (W_hat ω) X ∂P
/-- Definitional unfolding of `expectedSampleWMSE`. -/
lemma expectedSampleWMSE_def (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedSampleWMSE P W W_hat X = ∫ ω, sampleWMSE (W ω) (W_hat ω) X ∂P := by rfl
/-- `expectedSampleWMSE` equals $n^{-1}$ times `expectedWMSE`. -/
theorem expectedSampleWMSE_eq_inv_card_mul_expectedWMSE (P : Measure Ω)
    (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedSampleWMSE P W W_hat X = (Fintype.card ν : ℝ)⁻¹ * expectedWMSE P W W_hat X := by
  simp only [expectedSampleWMSE_def, sampleWMSE_def, ← rawWMSE_def, integral_const_mul,
    expectedWMSE_def]
/-- Expected per-sample weighted MSE is nonnegative. -/
theorem expectedSampleWMSE_nonneg (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ)
    (X : Matrix κ ν ℝ) : 0 ≤ expectedSampleWMSE P W W_hat X :=
  integral_nonneg fun ω ↦ sampleWMSE_nonneg (W ω) (W_hat ω) X

/-- Expected task-normalized weighted mean squared error
$\mathbb{E}[(d_{\mathrm{out}} n)^{-1}
\|(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}})\boldsymbol{X}\|_F^2]$. -/
noncomputable def expectedTaskWMSE (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ)
    (X : Matrix κ ν ℝ) : ℝ :=
  ∫ ω, taskWMSE (W ω) (W_hat ω) X ∂P
/-- Definitional unfolding of `expectedTaskWMSE`. -/
lemma expectedTaskWMSE_def (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedTaskWMSE P W W_hat X = ∫ ω, taskWMSE (W ω) (W_hat ω) X ∂P := by rfl
/-- `expectedTaskWMSE` equals $(d_{\mathrm{out}} n)^{-1}$ times `expectedWMSE`. -/
theorem expectedTaskWMSE_eq_inv_card_mul_expectedWMSE (P : Measure Ω)
    (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedTaskWMSE P W W_hat X =
      ((Fintype.card ι : ℝ) * (Fintype.card ν : ℝ))⁻¹ * expectedWMSE P W W_hat X := by
  simp only [expectedTaskWMSE_def, taskWMSE_def, ← rawWMSE_def, integral_const_mul,
    expectedWMSE_def]
/-- Expected task-normalized weighted MSE is nonnegative. -/
theorem expectedTaskWMSE_nonneg (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ)
    (X : Matrix κ ν ℝ) : 0 ≤ expectedTaskWMSE P W W_hat X :=
  integral_nonneg fun ω ↦ taskWMSE_nonneg (W ω) (W_hat ω) X

/-- Expected standard matrix mean squared error
$\mathbb{E}[\|\boldsymbol{\mathsf{Y}} - \widehat{\boldsymbol{\mathsf{Y}}}\|_F^2]$
of random matrices `Y Y_hat : Ω → Matrix ι ν ℝ` under measure `P`. -/
noncomputable def expectedMSE (P : Measure Ω) (Y Y_hat : Ω → Matrix ι ν ℝ) : ℝ :=
  ∫ ω, frobeniusSq (Y ω - Y_hat ω) ∂P
/-- Definitional unfolding of `expectedMSE`. -/
lemma expectedMSE_def (P : Measure Ω) (Y Y_hat : Ω → Matrix ι ν ℝ) :
    expectedMSE P Y Y_hat = ∫ ω, frobeniusSq (Y ω - Y_hat ω) ∂P := by rfl
/-- The expected matrix MSE is always nonnegative. -/
theorem expectedMSE_nonneg (P : Measure Ω) (Y Y_hat : Ω → Matrix ι ν ℝ) :
    0 ≤ expectedMSE P Y Y_hat :=
  integral_nonneg fun ω ↦ frobeniusSq_nonneg (Y ω - Y_hat ω)
/-- The expected matrix MSE between a random matrix and itself is zero. -/
@[simp, grind =]
theorem expectedMSE_self (P : Measure Ω) (Y : Ω → Matrix ι ν ℝ) :
    expectedMSE P Y Y = 0 := by simp [expectedMSE]
/-- The expected matrix MSE is symmetric in `Y` and `Y_hat`. -/
theorem expectedMSE_symm (P : Measure Ω) (Y Y_hat : Ω → Matrix ι ν ℝ) :
    expectedMSE P Y Y_hat = expectedMSE P Y_hat Y := by
  simp_rw [expectedMSE_def, frobeniusSq_sub_comm]
/-- When the calibration matrix is the identity $X = I$, `expectedWMSE` reduces to `expectedMSE`. -/
@[simp, grind =]
theorem expectedWMSE_one [DecidableEq κ] (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ) :
    expectedWMSE P W W_hat (1 : Matrix κ κ ℝ) = expectedMSE P W W_hat := by
  simp [expectedWMSE_def, expectedMSE_def]

/-- Expected Euclidean vector mean squared error
$\mathbb{E}[\|\boldsymbol{\mathsf{y}} - \widehat{\boldsymbol{\mathsf{y}}}\|_2^2]$
of random vectors `y y_hat : Ω → EuclideanSpace ℝ α` under measure `P`. -/
noncomputable def expectedVecMSE (P : Measure Ω) (y y_hat : Ω → EuclideanSpace ℝ α) : ℝ :=
  ∫ ω, ‖y ω - y_hat ω‖ ^ 2 ∂P
/-- Definitional unfolding of `expectedVecMSE`. -/
lemma expectedVecMSE_def (P : Measure Ω) (y y_hat : Ω → EuclideanSpace ℝ α) :
    expectedVecMSE P y y_hat = ∫ ω, ‖y ω - y_hat ω‖ ^ 2 ∂P := by rfl
/-- The expected Euclidean vector MSE is always nonnegative. -/
theorem expectedVecMSE_nonneg (P : Measure Ω) (y y_hat : Ω → EuclideanSpace ℝ α) :
    0 ≤ expectedVecMSE P y y_hat :=
  integral_nonneg fun ω ↦ sq_nonneg ‖y ω - y_hat ω‖
/-- The expected Euclidean vector MSE between a random vector and itself is zero. -/
@[simp, grind =]
theorem expectedVecMSE_self (P : Measure Ω) (y : Ω → EuclideanSpace ℝ α) :
    expectedVecMSE P y y = 0 := by simp [expectedVecMSE]
/-- The expected Euclidean vector MSE is symmetric in `y` and `y_hat`. -/
theorem expectedVecMSE_symm (P : Measure Ω) (y y_hat : Ω → EuclideanSpace ℝ α) :
    expectedVecMSE P y y_hat = expectedVecMSE P y_hat y := by
  simp_rw [expectedVecMSE_def, norm_sub_rev]

/-- **Distortion Equivalence (Matrix Form)**: For the transformed source
$\boldsymbol{\mathsf{Y}} = \boldsymbol{\mathsf{W}}\boldsymbol{X}$ and transformed reconstruction
$\widehat{\boldsymbol{\mathsf{Y}}} = \widehat{\boldsymbol{\mathsf{W}}}\boldsymbol{X}$, the expected
weighted MSE on $(\boldsymbol{\mathsf{W}}, \widehat{\boldsymbol{\mathsf{W}}})$ equals the expected
standard Frobenius MSE on $(\boldsymbol{\mathsf{Y}}, \widehat{\boldsymbol{\mathsf{Y}}})$. -/
theorem expectedWMSE_eq_expectedMSE_mul (P : Measure Ω) (W W_hat : Ω → Matrix ι κ ℝ)
    (X : Matrix κ ν ℝ) :
    expectedWMSE P W W_hat X = expectedMSE P (fun ω ↦ W ω * X) (fun ω ↦ W_hat ω * X) := by
  simp_rw [expectedWMSE_def, expectedMSE_def, rawWMSE_def, Matrix.sub_mul]

/-- The expected Frobenius MSE of random matrices `Y` and `Y_hat` equals the expected Euclidean
vector MSE of their column-stacking vectorizations `WithLp.toLp 2 (Y ω).vec` and
`WithLp.toLp 2 (Y_hat ω).vec`. -/
theorem expectedMSE_eq_expectedVecMSE (P : Measure Ω) (Y Y_hat : Ω → Matrix ι ν ℝ) :
    expectedMSE P Y Y_hat =
      expectedVecMSE P (fun ω ↦ WithLp.toLp 2 (Y ω).vec)
        (fun ω ↦ WithLp.toLp 2 (Y_hat ω).vec) := by
  simp_rw [expectedMSE_def, expectedVecMSE_def, frobeniusSq_eq_norm_toLp_vec_sq, Matrix.vec_sub,
    WithLp.toLp_sub]

/-- **Distortion Equivalence (Kronecker Vectorized Form)**: Under the Kronecker change of variables
$\boldsymbol{\mathsf{y}} = (\boldsymbol{X}^\top \otimes \boldsymbol{I}_{d_{\mathrm{out}}})\,
\mathrm{vec}(\boldsymbol{\mathsf{W}})$ and
$\widehat{\boldsymbol{\mathsf{y}}} =
(\boldsymbol{X}^\top \otimes \boldsymbol{I}_{d_{\mathrm{out}}})\,
\mathrm{vec}(\widehat{\boldsymbol{\mathsf{W}}})$, the expected WMSE equals
$\mathbb{E}[\|\boldsymbol{\mathsf{y}} - \widehat{\boldsymbol{\mathsf{y}}}\|_2^2]$. -/
theorem expectedWMSE_eq_expectedVecMSE_kronecker [DecidableEq ι] (P : Measure Ω)
    (W W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    expectedWMSE P W W_hat X =
      expectedVecMSE P
        (fun ω ↦ WithLp.toLp 2 ((Xᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ (W ω).vec))
        (fun ω ↦ WithLp.toLp 2 ((Xᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ (W_hat ω).vec)) := by
  rw [expectedWMSE_eq_expectedMSE_mul, expectedMSE_eq_expectedVecMSE]
  simp_rw [vec_mul_eq_kronecker_mulVec]

end ExpectedDistortions

/-! ### 2. Zero-Mean i.i.d. Gaussian Weight Matrix Law and Transformed Output Covariance -/

section GaussianMatrixLaw

/-- Zero-mean Gaussian random matrix law on `Matrix ι κ ℝ` with independent and identically
distributed entries of standard deviation `σ_w` (variance `σ_w ^ 2`), constructed as the matrix
normal measure with mean `0`, row covariance `σ_w ^ 2 • 1`, and column covariance `1`. -/
noncomputable def iidGaussianMatrixMeasure (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) : Measure (Matrix ι κ ℝ) :=
  TauCeti.Probability.matrixNormalMeasure 0 ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (1 : Matrix κ κ ℝ)
/-- Definitional unfolding of `iidGaussianMatrixMeasure`. -/
lemma iidGaussianMatrixMeasure_def (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) :
    iidGaussianMatrixMeasure ι κ σ_w =
      TauCeti.Probability.matrixNormalMeasure 0
        ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (1 : Matrix κ κ ℝ) := by rfl

private theorem posSemidef_sq_smul_one (ι : Type*) [DecidableEq ι] (σ_w : ℝ) :
    ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ_w)

/-- `iidGaussianMatrixMeasure ι κ σ_w` is a probability measure for every standard deviation
parameter `σ_w : ℝ`. -/
scoped instance isProbabilityMeasure_iidGaussianMatrixMeasure (ι κ : Type*) [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) :
    IsProbabilityMeasure (iidGaussianMatrixMeasure ι κ σ_w) := by
  rw [iidGaussianMatrixMeasure_def]; infer_instance

/-- When `σ_w = 0`, `iidGaussianMatrixMeasure` degenerates to the point mass at the zero matrix. -/
@[simp, grind =]
theorem iidGaussianMatrixMeasure_zero (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :
    iidGaussianMatrixMeasure ι κ 0 = Measure.dirac 0 := by
  simp [iidGaussianMatrixMeasure]

/-- Each entry `(i, j)` of a matrix drawn from `iidGaussianMatrixMeasure ι κ σ_w` has marginal law
$\mathcal{N}(0, \sigma_w^2)$. -/
theorem map_apply_iidGaussianMatrixMeasure (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) (i : ι) (j : κ) :
    (iidGaussianMatrixMeasure ι κ σ_w).map (fun W ↦ W i j) =
      gaussianReal 0 (σ_w ^ 2).toNNReal := by
  rw [iidGaussianMatrixMeasure_def,
    TauCeti.Probability.map_apply_matrixNormalMeasure 0 (posSemidef_sq_smul_one ι σ_w)
      Matrix.PosSemidef.one i j]
  simp

/-- Each entry `(i, j)` of a matrix drawn from `iidGaussianMatrixMeasure ι κ σ_w` has mean zero. -/
@[simp]
theorem integral_apply_iidGaussianMatrixMeasure (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) (i : ι) (j : κ) :
    ∫ W, W i j ∂iidGaussianMatrixMeasure ι κ σ_w = 0 := by
  rw [iidGaussianMatrixMeasure_def, TauCeti.Probability.integral_apply_matrixNormalMeasure]; rfl

/-- Entries `(i, j)` and `(k, l)` under `iidGaussianMatrixMeasure ι κ σ_w` have covariance
$\sigma_w^2$ if $(i, j) = (k, l)$ and $0$ otherwise, confirming uncorrelated identically
distributed Gaussian entries. -/
theorem covariance_iidGaussianMatrixMeasure (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) (i k : ι) (j l : κ) :
    cov[fun W ↦ W i j, fun W ↦ W k l; iidGaussianMatrixMeasure ι κ σ_w] =
      if i = k ∧ j = l then σ_w ^ 2 else 0 := by
  rw [iidGaussianMatrixMeasure_def,
    TauCeti.Probability.covariance_matrixNormalMeasure 0 (posSemidef_sq_smul_one ι σ_w)
      Matrix.PosSemidef.one i k j l]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, Matrix.one_apply]

/-- The column-stacking vectorization
$\boldsymbol{\mathsf{w}} = \mathrm{vec}(\boldsymbol{\mathsf{W}})$ of
`iidGaussianMatrixMeasure ι κ σ_w` has multivariate Gaussian law with mean `0` and Kronecker
covariance $I_\kappa \otimes (\sigma_w^2 I_\iota)$. -/
theorem map_vec_iidGaussianMatrixMeasure (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) :
    (iidGaussianMatrixMeasure ι κ σ_w).map (fun W ↦ WithLp.toLp 2 W.vec) =
      multivariateGaussian 0 ((1 : Matrix κ κ ℝ) ⊗ₖ ((σ_w ^ 2) • (1 : Matrix ι ι ℝ))) := by
  have h := TauCeti.Probability.map_vec_matrixNormalMeasure (0 : Matrix ι κ ℝ)
    (posSemidef_sq_smul_one ι σ_w) (Matrix.PosSemidef.one (n := κ))
  simpa [iidGaussianMatrixMeasure_def] using h

private theorem one_kronecker_sq_smul_one (ι κ : Type*) [DecidableEq ι] [DecidableEq κ]
    (σ_w : ℝ) :
    (1 : Matrix κ κ ℝ) ⊗ₖ ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) =
      (σ_w ^ 2) • (1 : Matrix (κ × ι) (κ × ι) ℝ) := by
  rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- The column-stacking vectorization
$\boldsymbol{\mathsf{w}} = \mathrm{vec}(\boldsymbol{\mathsf{W}})$ of
`iidGaussianMatrixMeasure ι κ σ_w` has isotropic multivariate Gaussian law
$\mathcal{N}(\boldsymbol{0}, \sigma_w^2 \boldsymbol{I}_{\kappa \times \iota})$. -/
theorem map_vec_iidGaussianMatrixMeasure_eq_smul_one (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) :
    (iidGaussianMatrixMeasure ι κ σ_w).map (fun W ↦ WithLp.toLp 2 W.vec) =
      multivariateGaussian 0 ((σ_w ^ 2) • (1 : Matrix (κ × ι) (κ × ι) ℝ)) := by
  rw [map_vec_iidGaussianMatrixMeasure, one_kronecker_sq_smul_one]

/-- Covariance matrix $\boldsymbol{\Sigma}_{\mathsf{y}} =
(\sigma_w^2 \boldsymbol{X}^\top \boldsymbol{X}) \otimes \boldsymbol{I}_{d_{\mathrm{out}}}$ of the
vectorized transformed output $\boldsymbol{\mathsf{y}} = \mathrm{vec}(\boldsymbol{\mathsf{W}}
\boldsymbol{X})$. -/
def outputCovMatrix (ι : Type*) {κ ν : Type*} [Fintype κ] [DecidableEq ι]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) : Matrix (ν × ι) (ν × ι) ℝ :=
  ((σ_w ^ 2) • (Xᵀ * X)) ⊗ₖ (1 : Matrix ι ι ℝ)
/-- Definitional unfolding of `outputCovMatrix`. -/
lemma outputCovMatrix_def (ι : Type*) {κ ν : Type*} [Fintype κ] [DecidableEq ι]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    outputCovMatrix ι σ_w X = ((σ_w ^ 2) • (Xᵀ * X)) ⊗ₖ (1 : Matrix ι ι ℝ) := by rfl
/-- Entrywise formula for `outputCovMatrix ι σ_w X` at index pair `(p, q) : (ν × ι) × (ν × ι)`. -/
@[simp, grind =]
theorem outputCovMatrix_apply (ι : Type*) {κ ν : Type*} [Fintype κ] [DecidableEq ι]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) (p q : ν × ι) :
    outputCovMatrix ι σ_w X p q =
      (σ_w ^ 2 * (Xᵀ * X) p.1 q.1) * (1 : Matrix ι ι ℝ) p.2 q.2 := by rfl
/-- When `σ_w = 0`, the output covariance matrix vanishes. -/
@[simp, grind =]
theorem outputCovMatrix_zero_left (ι : Type*) {κ ν : Type*} [Fintype κ] [DecidableEq ι]
    (X : Matrix κ ν ℝ) : outputCovMatrix ι 0 X = 0 := by simp [outputCovMatrix]
/-- When `X = 0`, the output covariance matrix vanishes. -/
@[simp, grind =]
theorem outputCovMatrix_zero_right (ι : Type*) {κ ν : Type*} [Fintype κ] [DecidableEq ι]
    (σ_w : ℝ) : outputCovMatrix ι σ_w (0 : Matrix κ ν ℝ) = 0 := by simp [outputCovMatrix]

/-- Kronecker congruence identity for the transformed output covariance:
$(\boldsymbol{X}^\top \otimes \boldsymbol{I}_{d_{\mathrm{out}}})\,
(\sigma_w^2 \boldsymbol{I})\,
(\boldsymbol{X} \otimes \boldsymbol{I}_{d_{\mathrm{out}}}) =
(\sigma_w^2 \boldsymbol{X}^\top \boldsymbol{X}) \otimes \boldsymbol{I}_{d_{\mathrm{out}}}$. -/
theorem outputCovMatrix_eq_kronecker_conj (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (Xᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * ((σ_w ^ 2) • (1 : Matrix (κ × ι) (κ × ι) ℝ)) *
        (X ⊗ₖ (1 : Matrix ι ι ℝ)) =
      outputCovMatrix ι σ_w X := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, ← Matrix.smul_kronecker, outputCovMatrix_def]

private theorem posSemidef_sq_smul_transpose_mul_self {κ ν : Type*} [Fintype κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    ((σ_w ^ 2) • (Xᵀ * X)).PosSemidef := by
  have hX : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact hX.smul (sq_nonneg σ_w)

/-- The transformed output covariance matrix $\boldsymbol{\Sigma}_{\mathsf{y}}$ is positive
semidefinite. -/
theorem posSemidef_outputCovMatrix (ι : Type*) {κ ν : Type*} [Fintype κ]
    [DecidableEq ι] (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (outputCovMatrix ι σ_w X).PosSemidef :=
  (posSemidef_sq_smul_transpose_mul_self σ_w X).kronecker Matrix.PosSemidef.one
/-- The transformed output covariance matrix $\boldsymbol{\Sigma}_{\mathsf{y}}$ is Hermitian. -/
theorem isHermitian_outputCovMatrix (ι : Type*) {κ ν : Type*} [Fintype κ]
    [DecidableEq ι] (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (outputCovMatrix ι σ_w X).IsHermitian :=
  (posSemidef_outputCovMatrix ι σ_w X).isHermitian
/-- The transformed output covariance matrix $\boldsymbol{\Sigma}_{\mathsf{y}}$ is symmetric. -/
theorem isSymm_outputCovMatrix (ι : Type*) {κ ν : Type*} [Fintype κ]
    [DecidableEq ι] (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (outputCovMatrix ι σ_w X).IsSymm := by
  simpa only [Matrix.isHermitian_iff_isSymm] using isHermitian_outputCovMatrix ι σ_w X

/-- Under `iidGaussianMatrixMeasure ι κ σ_w`, the transformed matrix source
$\boldsymbol{\mathsf{Y}} = \boldsymbol{\mathsf{W}}\boldsymbol{X}$ has matrix normal law with mean
`0`, row covariance $\sigma_w^2 \boldsymbol{I}_{d_{\mathrm{out}}}$, and column covariance
$\boldsymbol{X}^\top \boldsymbol{X}$. -/
theorem map_mul_iidGaussianMatrixMeasure (ι : Type*) {κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (iidGaussianMatrixMeasure ι κ σ_w).map (fun W ↦ W * X) =
      TauCeti.Probability.matrixNormalMeasure 0
        ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (Xᵀ * X) := by
  have h := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure (0 : Matrix ι κ ℝ)
    (posSemidef_sq_smul_one ι σ_w) (Matrix.PosSemidef.one (n := κ))
    (1 : Matrix ι ι ℝ) X (0 : Matrix ι ν ℝ)
  simpa [iidGaussianMatrixMeasure_def] using h

/-- Under `iidGaussianMatrixMeasure ι κ σ_w`, the vectorized transformed output
$\boldsymbol{\mathsf{y}} = \mathrm{vec}(\boldsymbol{\mathsf{W}}\boldsymbol{X})$ has multivariate
Gaussian law $\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_{\mathsf{y}})$ with covariance
`outputCovMatrix ι σ_w X`. -/
theorem map_vec_mul_iidGaussianMatrixMeasure (ι : Type*) {κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (iidGaussianMatrixMeasure ι κ σ_w).map (fun W ↦ WithLp.toLp 2 (W * X).vec) =
      multivariateGaussian 0 (outputCovMatrix ι σ_w X) := by
  have hmeas_mul : Measurable (fun W : Matrix ι κ ℝ ↦ W * X) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hmeas_vec : Measurable (fun Y : Matrix ι ν ℝ ↦ WithLp.toLp 2 Y.vec) := by fun_prop
  have hcomp : (fun W : Matrix ι κ ℝ ↦ WithLp.toLp 2 (W * X).vec) =
      (fun Y : Matrix ι ν ℝ ↦ WithLp.toLp 2 Y.vec) ∘ (fun W : Matrix ι κ ℝ ↦ W * X) := by rfl
  have hX : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  rw [hcomp, ← Measure.map_map hmeas_vec hmeas_mul, map_mul_iidGaussianMatrixMeasure,
    TauCeti.Probability.map_vec_matrixNormalMeasure 0 (posSemidef_sq_smul_one ι σ_w) hX]
  have hkron : (Xᵀ * X) ⊗ₖ ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) = outputCovMatrix ι σ_w X := by
    rw [Matrix.kronecker_smul, ← Matrix.smul_kronecker, outputCovMatrix_def]
  simp [hkron]

/-- The covariance matrix `TauCeti.covMatrix` of the pushforward law of
$\boldsymbol{\mathsf{y}} = \mathrm{vec}(\boldsymbol{\mathsf{W}}\boldsymbol{X})$ under
`iidGaussianMatrixMeasure ι κ σ_w` equals `outputCovMatrix ι σ_w X`. -/
theorem covMatrix_map_vec_mul_iidGaussianMatrixMeasure (ι : Type*) {κ ν : Type*}
    [Fintype ι] [Fintype κ] [Finite ν] [DecidableEq ι] [DecidableEq κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    TauCeti.covMatrix
        ((iidGaussianMatrixMeasure ι κ σ_w).map (fun W ↦ WithLp.toLp 2 (W * X).vec)) =
      outputCovMatrix ι σ_w X := by
  classical
  have := Fintype.ofFinite ν
  rw [map_vec_mul_iidGaussianMatrixMeasure,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_outputCovMatrix ι σ_w X)]

end GaussianMatrixLaw

/-! ### 3. Spectral Diagonalization of $\boldsymbol{\Sigma}_{\mathsf{y}}$ into Scalar Gaussians -/

section SpectralDiagonalization

variable (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq ν]

/-- Orthogonal eigenvector matrix $\boldsymbol{U} \in \mathbb{R}^{(n \times d_{\mathrm{out}}) \times
(n \times d_{\mathrm{out}})}$ diagonalizing the transformed output covariance matrix
$\boldsymbol{\Sigma}_{\mathsf{y}} = \mathrm{outputCovMatrix}\;\iota\;\sigma_w\;\boldsymbol{X}$. -/
noncomputable def outputEigenBasisMatrix (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    Matrix (ν × ι) (ν × ι) ℝ :=
  ((isHermitian_outputCovMatrix ι σ_w X).eigenvectorUnitary : Matrix (ν × ι) (ν × ι) ℝ)
/-- Definitional unfolding of `outputEigenBasisMatrix`. -/
lemma outputEigenBasisMatrix_def (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    outputEigenBasisMatrix ι σ_w X =
      ((isHermitian_outputCovMatrix ι σ_w X).eigenvectorUnitary : Matrix (ν × ι) (ν × ι) ℝ) := by
  rfl

/-- Eigenvalue spectrum $\lambda : \nu \times \iota \to \mathbb{R}$ of the transformed output
covariance matrix $\boldsymbol{\Sigma}_{\mathsf{y}} =
\mathrm{outputCovMatrix}\;\iota\;\sigma_w\;\boldsymbol{X}$. -/
noncomputable def outputEigenvalues (σ_w : ℝ) (X : Matrix κ ν ℝ) : ν × ι → ℝ :=
  (isHermitian_outputCovMatrix ι σ_w X).eigenvalues
/-- Definitional unfolding of `outputEigenvalues`. -/
lemma outputEigenvalues_def (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    outputEigenvalues ι σ_w X = (isHermitian_outputCovMatrix ι σ_w X).eigenvalues := by rfl

/-- Orthogonality of `outputEigenBasisMatrix`:
$\boldsymbol{U}^\top \boldsymbol{U} = \boldsymbol{I}$. -/
@[simp, grind =]
theorem outputEigenBasisMatrix_transpose_mul_self (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (outputEigenBasisMatrix ι σ_w X)ᵀ * outputEigenBasisMatrix ι σ_w X = 1 := by
  simpa [outputEigenBasisMatrix_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self (isHermitian_outputCovMatrix ι σ_w X).eigenvectorUnitary
/-- Orthogonality of `outputEigenBasisMatrix`:
$\boldsymbol{U} \boldsymbol{U}^\top = \boldsymbol{I}$. -/
@[simp, grind =]
theorem outputEigenBasisMatrix_mul_transpose_self (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    outputEigenBasisMatrix ι σ_w X * (outputEigenBasisMatrix ι σ_w X)ᵀ = 1 := by
  simpa [outputEigenBasisMatrix_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self (isHermitian_outputCovMatrix ι σ_w X).eigenvectorUnitary

/-- Spectral decomposition of the transformed output covariance matrix:
$\boldsymbol{\Sigma}_{\mathsf{y}} = \boldsymbol{U}\,\mathrm{diag}(\lambda)\,\boldsymbol{U}^\top$. -/
theorem outputCovMatrix_spectral_decomp (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    outputCovMatrix ι σ_w X =
      outputEigenBasisMatrix ι σ_w X * Matrix.diagonal (outputEigenvalues ι σ_w X) *
        (outputEigenBasisMatrix ι σ_w X)ᵀ := by
  have h := (isHermitian_outputCovMatrix ι σ_w X).spectral_theorem
  simpa only [outputEigenBasisMatrix_def, outputEigenvalues_def, Unitary.conjStarAlgAut_apply,
    Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- All eigenvalues $\lambda_p$ of $\boldsymbol{\Sigma}_{\mathsf{y}}$ are nonnegative. -/
theorem outputEigenvalues_nonneg (σ_w : ℝ) (X : Matrix κ ν ℝ) (p : ν × ι) :
    0 ≤ outputEigenvalues ι σ_w X p :=
  (posSemidef_outputCovMatrix ι σ_w X).eigenvalues_nonneg p
/-- The diagonal eigenvalue matrix $\mathrm{diag}(\lambda)$ of $\boldsymbol{\Sigma}_{\mathsf{y}}$ is
positive semidefinite. -/
theorem posSemidef_diagonal_outputEigenvalues (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (Matrix.diagonal (outputEigenvalues ι σ_w X)).PosSemidef :=
  Matrix.PosSemidef.diagonal (outputEigenvalues_nonneg ι σ_w X)

/-- Orthogonal diagonalization identity:
$\boldsymbol{U}^\top \boldsymbol{\Sigma}_{\mathsf{y}} \boldsymbol{U} = \mathrm{diag}(\lambda)$. -/
theorem transpose_mul_outputCovMatrix_mul_eq_diagonal (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (outputEigenBasisMatrix ι σ_w X)ᵀ * outputCovMatrix ι σ_w X *
        outputEigenBasisMatrix ι σ_w X =
      Matrix.diagonal (outputEigenvalues ι σ_w X) := by
  have h := (isHermitian_outputCovMatrix ι σ_w X).conjStarAlgAut_star_eigenvectorUnitary
  simpa [outputEigenBasisMatrix_def, outputEigenvalues_def, Unitary.conjStarAlgAut_apply,
    Function.comp_def, Unitary.coe_star, Matrix.star_eq_conjTranspose] using h

/-- The trace of $\boldsymbol{\Sigma}_{\mathsf{y}}$ equals the sum of its eigenvalues
$\sum_p \lambda_p$. -/
theorem trace_outputCovMatrix_eq_sum_outputEigenvalues (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (outputCovMatrix ι σ_w X).trace = ∑ p : ν × ι, outputEigenvalues ι σ_w X p :=
  (isHermitian_outputCovMatrix ι σ_w X).trace_eq_sum_eigenvalues

/-- Rotating
$\boldsymbol{\mathsf{y}} \sim \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_{\mathsf{y}})$ by the
orthogonal change of basis $\boldsymbol{U}^\top$ yields the diagonal-covariance multivariate
Gaussian $\mathcal{N}(\boldsymbol{0}, \mathrm{diag}(\lambda))$ whose coordinates are independent
scalar Gaussians $\mathcal{N}(0, \lambda_p)$. -/
theorem map_outputEigenBasisMatrix_transpose_multivariateGaussian (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (multivariateGaussian 0 (outputCovMatrix ι σ_w X)).map
        (fun y ↦ (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin y) =
      multivariateGaussian 0 (Matrix.diagonal (outputEigenvalues ι σ_w X)) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ν × ι)) (posSemidef_outputCovMatrix ι σ_w X)
    (outputEigenBasisMatrix ι σ_w X)ᵀ (0 : EuclideanSpace ℝ (ν × ι))
  simpa [transpose_mul_outputCovMatrix_mul_eq_diagonal] using h

/-- Rotating the diagonal-covariance Gaussian $\mathcal{N}(\boldsymbol{0}, \mathrm{diag}(\lambda))$
by $\boldsymbol{U}$ recovers $\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_{\mathsf{y}})$. -/
theorem map_outputEigenBasisMatrix_multivariateGaussian_diagonal (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (multivariateGaussian 0 (Matrix.diagonal (outputEigenvalues ι σ_w X))).map
        (fun y_tilde ↦ (outputEigenBasisMatrix ι σ_w X).toEuclideanLin y_tilde) =
      multivariateGaussian 0 (outputCovMatrix ι σ_w X) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ν × ι)) (posSemidef_diagonal_outputEigenvalues ι σ_w X)
    (outputEigenBasisMatrix ι σ_w X) (0 : EuclideanSpace ℝ (ν × ι))
  simpa [← outputCovMatrix_spectral_decomp] using h

/-- Under `iidGaussianMatrixMeasure ι κ σ_w`, the eigenbasis-rotated vectorized output
$\widetilde{\boldsymbol{\mathsf{y}}} = \boldsymbol{U}^\top \mathrm{vec}(\boldsymbol{\mathsf{W}}
\boldsymbol{X})$ has diagonal-covariance Gaussian law
$\mathcal{N}(\boldsymbol{0}, \mathrm{diag}(\lambda))$. -/
theorem map_rotated_vec_mul_iidGaussianMatrixMeasure [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    (iidGaussianMatrixMeasure ι κ σ_w).map
        (fun W ↦ (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin
          (WithLp.toLp 2 (W * X).vec)) =
      multivariateGaussian 0 (Matrix.diagonal (outputEigenvalues ι σ_w X)) := by
  have hmeas_vec : Measurable (fun W : Matrix ι κ ℝ ↦ WithLp.toLp 2 (W * X).vec) :=
    ((by fun_prop : Measurable fun Y : Matrix ι ν ℝ ↦ WithLp.toLp 2 Y.vec).comp
      (continuous_id.matrix_mul continuous_const).measurable)
  have hmeas_rot : Measurable
      (fun y : EuclideanSpace ℝ (ν × ι) ↦ (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin y) :=
    (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin.toContinuousLinearMap.measurable
  have hcomp :
      (fun W : Matrix ι κ ℝ ↦ (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (W * X).vec)) =
      (fun y : EuclideanSpace ℝ (ν × ι) ↦ (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin y) ∘
        (fun W : Matrix ι κ ℝ ↦ WithLp.toLp 2 (W * X).vec) := by rfl
  rw [hcomp, ← Measure.map_map hmeas_rot hmeas_vec, map_vec_mul_iidGaussianMatrixMeasure,
    map_outputEigenBasisMatrix_transpose_multivariateGaussian]

/-- Each scalar component $\widetilde{\mathsf{y}}_p$ of the eigenbasis-rotated Gaussian law
$\mathcal{N}(\boldsymbol{0}, \mathrm{diag}(\lambda))$ has marginal law
$\mathcal{N}(0, \lambda_p)$. -/
theorem map_eval_multivariateGaussian_diagonal_outputEigenvalues (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (p : ν × ι) :
    (multivariateGaussian 0 (Matrix.diagonal (outputEigenvalues ι σ_w X))).map
        (fun y_tilde ↦ y_tilde p) =
      gaussianReal 0 (outputEigenvalues ι σ_w X p).toNNReal := by
  have h := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (ν × ι)))
    (posSemidef_diagonal_outputEigenvalues ι σ_w X) (i := p)).map_eq
  simpa using h

/-- Distinct scalar components $\widetilde{\mathsf{y}}_p$ and $\widetilde{\mathsf{y}}_q$ under
$\mathcal{N}(\boldsymbol{0}, \mathrm{diag}(\lambda))$ are uncorrelated, with variance $\lambda_p$
when $p = q$. -/
theorem covariance_eval_multivariateGaussian_diagonal_outputEigenvalues (σ_w : ℝ)
    (X : Matrix κ ν ℝ) (p q : ν × ι) :
    cov[fun y_tilde : EuclideanSpace ℝ (ν × ι) ↦ y_tilde p,
        fun y_tilde : EuclideanSpace ℝ (ν × ι) ↦ y_tilde q;
        multivariateGaussian 0 (Matrix.diagonal (outputEigenvalues ι σ_w X))] =
      if p = q then outputEigenvalues ι σ_w X p else 0 := by
  rw [covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (ν × ι)))
    (posSemidef_diagonal_outputEigenvalues ι σ_w X) p q, Matrix.diagonal_apply]

private theorem norm_toEuclideanLin_sq_of_transpose_mul_self_eq_one {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] {Q : Matrix β α ℝ} (hQ : Qᵀ * Q = 1)
    (v : EuclideanSpace ℝ α) :
    ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hdot : ∀ w : EuclideanSpace ℝ β, ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := fun w ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hdot_α : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hQv : (Q.toEuclideanLin v).ofLp = Q *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Q v
  rw [hdot (Q.toEuclideanLin v), hdot_α, hQv, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- Orthogonal transformation by $\boldsymbol{U} =
\mathrm{outputEigenBasisMatrix}\;\iota\;\sigma_w\;\boldsymbol{X}$ preserves the squared Euclidean
norm and expands as the sum of squared coordinates $\sum_p v_p^2$. -/
theorem norm_outputEigenBasisMatrix_toEuclideanLin_sq (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (v : EuclideanSpace ℝ (ν × ι)) :
    ‖(outputEigenBasisMatrix ι σ_w X).toEuclideanLin v‖ ^ 2 = ∑ p : ν × ι, (v p) ^ 2 := by
  rw [norm_toEuclideanLin_sq_of_transpose_mul_self_eq_one
    (outputEigenBasisMatrix_transpose_mul_self ι σ_w X) v, EuclideanSpace.real_norm_sq_eq]

/-- Orthogonal transformation by $\boldsymbol{U} =
\mathrm{outputEigenBasisMatrix}\;\iota\;\sigma_w\;\boldsymbol{X}$ preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_outputEigenBasisMatrix_toEuclideanLin (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (v : EuclideanSpace ℝ (ν × ι)) :
    ‖(outputEigenBasisMatrix ι σ_w X).toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖(outputEigenBasisMatrix ι σ_w X).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 :=
    norm_toEuclideanLin_sq_of_transpose_mul_self_eq_one
      (outputEigenBasisMatrix_transpose_mul_self ι σ_w X) v
  nlinarith [norm_nonneg ((outputEigenBasisMatrix ι σ_w X).toEuclideanLin v), norm_nonneg v]

/-- Orthogonal transformation by $\boldsymbol{U}^\top$ preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_outputEigenBasisMatrix_transpose_toEuclideanLin (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (v : EuclideanSpace ℝ (ν × ι)) :
    ‖(outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin v‖ = ‖v‖ := by
  have hT : ((outputEigenBasisMatrix ι σ_w X)ᵀ)ᵀ * (outputEigenBasisMatrix ι σ_w X)ᵀ = 1 := by
    rw [Matrix.transpose_transpose, outputEigenBasisMatrix_mul_transpose_self]
  have hsq : ‖(outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 :=
    norm_toEuclideanLin_sq_of_transpose_mul_self_eq_one hT v
  nlinarith [norm_nonneg ((outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin v), norm_nonneg v]

/-- Orthogonal invariance of `expectedVecMSE` under $\boldsymbol{U} =
\mathrm{outputEigenBasisMatrix}\;\iota\;\sigma_w\;\boldsymbol{X}$: rotating both random vectors by
$\boldsymbol{U}$ leaves their expected Euclidean MSE unchanged. -/
theorem expectedVecMSE_outputEigenBasisMatrix_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (y_tilde y_hat_tilde : Ω → EuclideanSpace ℝ (ν × ι)) :
    expectedVecMSE P
        (fun ω ↦ (outputEigenBasisMatrix ι σ_w X).toEuclideanLin (y_tilde ω))
        (fun ω ↦ (outputEigenBasisMatrix ι σ_w X).toEuclideanLin (y_hat_tilde ω)) =
      expectedVecMSE P y_tilde y_hat_tilde := by
  simp_rw [expectedVecMSE_def, ← map_sub, norm_outputEigenBasisMatrix_toEuclideanLin]

/-- Orthogonal invariance of `expectedVecMSE` under $\boldsymbol{U}^\top$: rotating both random
vectors by $\boldsymbol{U}^\top$ leaves their expected Euclidean MSE unchanged. -/
theorem expectedVecMSE_outputEigenBasisMatrix_transpose_toEuclideanLin {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (σ_w : ℝ) (X : Matrix κ ν ℝ)
    (y y_hat : Ω → EuclideanSpace ℝ (ν × ι)) :
    expectedVecMSE P
        (fun ω ↦ (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin (y ω))
        (fun ω ↦ (outputEigenBasisMatrix ι σ_w X)ᵀ.toEuclideanLin (y_hat ω)) =
      expectedVecMSE P y y_hat := by
  simp_rw [expectedVecMSE_def, ← map_sub, norm_outputEigenBasisMatrix_transpose_toEuclideanLin]

omit [DecidableEq ι] [DecidableEq ν] in
/-- Componentwise decomposition of expected vector MSE: when each scalar component squared error
$(\widetilde{\mathsf{y}}_p - \widehat{\widetilde{\mathsf{y}}}_p)^2$ is integrable, the total
expected vector MSE decomposes as $\sum_p \mathbb{E}[(\widetilde{\mathsf{y}}_p -
\widehat{\widetilde{\mathsf{y}}}_p)^2]$. -/
theorem expectedVecMSE_eq_sum_component_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (y_tilde y_hat_tilde : Ω → EuclideanSpace ℝ (ν × ι))
    (hint : ∀ p : ν × ι, Integrable (fun ω ↦ (y_tilde ω p - y_hat_tilde ω p) ^ 2) P) :
    expectedVecMSE P y_tilde y_hat_tilde =
      ∑ p : ν × ι, ∫ ω, (y_tilde ω p - y_hat_tilde ω p) ^ 2 ∂P := by
  rw [expectedVecMSE_def]
  have hnorm : (fun ω ↦ ‖y_tilde ω - y_hat_tilde ω‖ ^ 2) =
      fun ω ↦ ∑ p : ν × ι, (y_tilde ω p - y_hat_tilde ω p) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hnorm, integral_finsetSum _ fun p _ ↦ hint p]

end SpectralDiagonalization

/-! ### 4. Codebook Recovery and Pullback to $\widehat{\boldsymbol{\mathsf{W}}}$ -/

/-! #### Case 1: Square and Invertible $\boldsymbol{X}$ ($d_{\mathrm{in}} = n$) -/

section Case1Square

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]

/-- Case 1 weight recovery pullback $\widehat{\boldsymbol{\mathsf{W}}} =
\widehat{\boldsymbol{\mathsf{Y}}}\,\boldsymbol{X}^{-1}$ for a square data matrix
`X : Matrix κ κ ℝ`. -/
noncomputable def recoverWeightSquare (Y_hat : Matrix ι κ ℝ) (X : Matrix κ κ ℝ) :
    Matrix ι κ ℝ :=
  Y_hat * X⁻¹
/-- Definitional unfolding of `recoverWeightSquare`. -/
lemma recoverWeightSquare_def (Y_hat : Matrix ι κ ℝ) (X : Matrix κ κ ℝ) :
    recoverWeightSquare Y_hat X = Y_hat * X⁻¹ := by rfl

/-- When $\det \boldsymbol{X}$ is a unit, the Case 1 pullback satisfies
$\widehat{\boldsymbol{\mathsf{W}}}\boldsymbol{X} = \widehat{\boldsymbol{\mathsf{Y}}}$. -/
@[grind =]
theorem recoverWeightSquare_mul_cancel (Y_hat : Matrix ι κ ℝ) {X : Matrix κ κ ℝ}
    (hX : IsUnit X.det) :
    recoverWeightSquare Y_hat X * X = Y_hat := by
  rw [recoverWeightSquare_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul X hX, Matrix.mul_one]

/-- When $\det \boldsymbol{X}$ is a unit, the weighted residual satisfies
$(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}})\boldsymbol{X} =
\boldsymbol{\mathsf{W}}\boldsymbol{X} - \widehat{\boldsymbol{\mathsf{Y}}}$. -/
theorem sub_recoverWeightSquare_mul (W Y_hat : Matrix ι κ ℝ) {X : Matrix κ κ ℝ}
    (hX : IsUnit X.det) :
    (W - recoverWeightSquare Y_hat X) * X = W * X - Y_hat := by
  rw [Matrix.sub_mul, recoverWeightSquare_mul_cancel Y_hat hX]

/-- When $\det \boldsymbol{X}$ is a unit, the pointwise weighted MSE of the Case 1 pullback equals
the squared Frobenius output error $\|\boldsymbol{\mathsf{W}}\boldsymbol{X} -
\widehat{\boldsymbol{\mathsf{Y}}}\|_F^2$. -/
theorem rawWMSE_recoverWeightSquare [Fintype ι] (W Y_hat : Matrix ι κ ℝ) {X : Matrix κ κ ℝ}
    (hX : IsUnit X.det) :
    rawWMSE W (recoverWeightSquare Y_hat X) X = frobeniusSq (W * X - Y_hat) := by
  rw [rawWMSE_def, sub_recoverWeightSquare_mul W Y_hat hX]

/-- **Case 1 Expected WMSE Pullback**: When $\det \boldsymbol{X}$ is a unit, the expected WMSE of
$\widehat{\boldsymbol{\mathsf{W}}} = \widehat{\boldsymbol{\mathsf{Y}}}\boldsymbol{X}^{-1}$ equals
the expected output MSE $\mathbb{E}[\|\boldsymbol{\mathsf{W}}\boldsymbol{X} -
\widehat{\boldsymbol{\mathsf{Y}}}\|_F^2]$. -/
theorem expectedWMSE_recoverWeightSquare [Fintype ι] (P : Measure Ω)
    (W Y_hat : Ω → Matrix ι κ ℝ) {X : Matrix κ κ ℝ} (hX : IsUnit X.det) :
    expectedWMSE P W (fun ω ↦ recoverWeightSquare (Y_hat ω) X) X =
      expectedMSE P (fun ω ↦ W ω * X) Y_hat := by
  simp_rw [expectedWMSE_def, expectedMSE_def, rawWMSE_recoverWeightSquare _ _ hX]

end Case1Square

/-! #### Case 2: Tall Full-Column-Rank $\boldsymbol{X}$ ($d_{\mathrm{in}} > n$) -/

section Case2Tall

variable {Ω ι κ ν : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ν] [DecidableEq ν]

/-- Moore-Penrose left inverse
$\boldsymbol{X}^+ = (\boldsymbol{X}^\top \boldsymbol{X})^{-1} \boldsymbol{X}^\top$ of a tall
full-column-rank data matrix `X : Matrix κ ν ℝ`. -/
noncomputable def tallLeftInverse (X : Matrix κ ν ℝ) : Matrix ν κ ℝ :=
  (Xᵀ * X)⁻¹ * Xᵀ
/-- Definitional unfolding of `tallLeftInverse`. -/
lemma tallLeftInverse_def (X : Matrix κ ν ℝ) :
    tallLeftInverse X = (Xᵀ * X)⁻¹ * Xᵀ := by rfl

/-- Case 2 weight recovery pullback
$\widehat{\boldsymbol{\mathsf{W}}} = \widehat{\boldsymbol{\mathsf{Y}}}\,\boldsymbol{X}^+ =
\widehat{\boldsymbol{\mathsf{Y}}}\,(\boldsymbol{X}^\top \boldsymbol{X})^{-1}
\boldsymbol{X}^\top$. -/
noncomputable def recoverWeightTall (Y_hat : Matrix ι ν ℝ) (X : Matrix κ ν ℝ) :
    Matrix ι κ ℝ :=
  Y_hat * tallLeftInverse X
/-- Definitional unfolding of `recoverWeightTall`. -/
lemma recoverWeightTall_def (Y_hat : Matrix ι ν ℝ) (X : Matrix κ ν ℝ) :
    recoverWeightTall Y_hat X = Y_hat * tallLeftInverse X := by rfl

/-- When $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit, $\boldsymbol{X}^+$ is a left inverse
of $\boldsymbol{X}$: $\boldsymbol{X}^+ \boldsymbol{X} = \boldsymbol{I}_n$. -/
@[grind =]
theorem tallLeftInverse_mul_self {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    tallLeftInverse X * X = 1 := by
  rw [tallLeftInverse_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul (Xᵀ * X) hX]

/-- When $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit, the Case 2 pullback satisfies
$\widehat{\boldsymbol{\mathsf{W}}} \boldsymbol{X} = \widehat{\boldsymbol{\mathsf{Y}}}$. -/
@[grind =]
theorem recoverWeightTall_mul_cancel (Y_hat : Matrix ι ν ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    recoverWeightTall Y_hat X * X = Y_hat := by
  rw [recoverWeightTall_def, Matrix.mul_assoc, tallLeftInverse_mul_self hX, Matrix.mul_one]

/-- When $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit, the weighted residual satisfies
$(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}}) \boldsymbol{X} =
\boldsymbol{\mathsf{W}} \boldsymbol{X} - \widehat{\boldsymbol{\mathsf{Y}}}$. -/
theorem sub_recoverWeightTall_mul (W : Matrix ι κ ℝ) (Y_hat : Matrix ι ν ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    (W - recoverWeightTall Y_hat X) * X = W * X - Y_hat := by
  rw [Matrix.sub_mul, recoverWeightTall_mul_cancel Y_hat hX]

/-- When $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit, the pointwise weighted MSE of the
Case 2 pullback equals $\|\boldsymbol{\mathsf{W}}\boldsymbol{X} -
\widehat{\boldsymbol{\mathsf{Y}}}\|_F^2$. -/
theorem rawWMSE_recoverWeightTall [Fintype ι] (W : Matrix ι κ ℝ) (Y_hat : Matrix ι ν ℝ)
    {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    rawWMSE W (recoverWeightTall Y_hat X) X = frobeniusSq (W * X - Y_hat) := by
  rw [rawWMSE_def, sub_recoverWeightTall_mul W Y_hat hX]

/-- **Case 2 Expected WMSE Pullback**: When $\det(\boldsymbol{X}^\top \boldsymbol{X})$ is a unit,
the expected WMSE of $\widehat{\boldsymbol{\mathsf{W}}} =
\widehat{\boldsymbol{\mathsf{Y}}}\boldsymbol{X}^+$ equals the expected output MSE
$\mathbb{E}[\|\boldsymbol{\mathsf{W}}\boldsymbol{X} - \widehat{\boldsymbol{\mathsf{Y}}}\|_F^2]$. -/
theorem expectedWMSE_recoverWeightTall [Fintype ι] (P : Measure Ω) (W : Ω → Matrix ι κ ℝ)
    (Y_hat : Ω → Matrix ι ν ℝ) {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    expectedWMSE P W (fun ω ↦ recoverWeightTall (Y_hat ω) X) X =
      expectedMSE P (fun ω ↦ W ω * X) Y_hat := by
  simp_rw [expectedWMSE_def, expectedMSE_def, rawWMSE_recoverWeightTall _ _ hX]

end Case2Tall

/-! #### Case 3: Wide Full-Row-Rank $\boldsymbol{X}$ ($d_{\mathrm{in}} < n$) -/

section Case3Wide

variable {Ω ι κ ν : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ν] [DecidableEq κ]

/-- Compact singular value decomposition $\boldsymbol{X} =
\boldsymbol{U}_d \boldsymbol{S}_d \boldsymbol{V}_d^\top$ of a wide full-row-rank data matrix
`X : Matrix κ ν ℝ`, where $\boldsymbol{U}_d \in \mathbb{R}^{d_{\mathrm{in}} \times d_{\mathrm{in}}}$
is orthogonal, $\boldsymbol{S}_d = \mathrm{diag}(\sigma_1, \dots, \sigma_{d_{\mathrm{in}}})$ has
strictly positive singular values $\sigma_i > 0$, and
$\boldsymbol{V}_d \in \mathbb{R}^{n \times d_{\mathrm{in}}}$ has orthonormal columns
$\boldsymbol{V}_d^\top \boldsymbol{V}_d = \boldsymbol{I}_{d_{\mathrm{in}}}$. -/
structure CompactSVDFactorization (X : Matrix κ ν ℝ) where
  /-- Orthogonal left singular matrix `U_d ∈ ℝ^{d_in × d_in}`. -/
  U_d : Matrix κ κ ℝ
  /-- Positive singular values `σ_1, ..., σ_{d_in}`. -/
  sigma : κ → ℝ
  /-- Right singular matrix `V_d ∈ ℝ^{n × d_in}` with orthonormal columns. -/
  V_d : Matrix ν κ ℝ
  /-- Orthogonality `U_dᵀ * U_d = 1`. -/
  U_d_transpose_mul_self : U_dᵀ * U_d = 1
  /-- Orthogonality `U_d * U_dᵀ = 1`. -/
  U_d_mul_transpose_self : U_d * U_dᵀ = 1
  /-- Strict positivity of singular values `0 < σ_i` (invertibility of `S_d`). -/
  sigma_pos : ∀ i : κ, 0 < sigma i
  /-- Orthonormal columns `V_dᵀ * V_d = I_{d_in}`. -/
  V_d_transpose_mul_self : V_dᵀ * V_d = 1
  /-- Compact SVD factorization `X = U_d * diag(σ) * V_dᵀ`. -/
  eq_mul : X = U_d * Matrix.diagonal sigma * V_dᵀ

/-- Every matrix `X : Matrix κ ν ℝ` whose row Gram matrix $\boldsymbol{X}\boldsymbol{X}^\top$ is
invertible (`IsUnit (X * Xᵀ).det`) admits a `CompactSVDFactorization X` constructed from the
spectral decomposition of the positive-definite matrix $\boldsymbol{X}\boldsymbol{X}^\top$. -/
noncomputable def compactSVDFactorizationOfIsUnitMulTranspose {X : Matrix κ ν ℝ}
    (hX : IsUnit (X * Xᵀ).det) : CompactSVDFactorization X := by
  let hPSD : (X * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X
  let hPD : (X * Xᵀ).PosDef := hPSD.posDef_iff_det_ne_zero.mpr hX.ne_zero
  let hH : (X * Xᵀ).IsHermitian := hPSD.isHermitian
  let U_d : Matrix κ κ ℝ := (hH.eigenvectorUnitary : Matrix κ κ ℝ)
  let lam : κ → ℝ := hH.eigenvalues
  let sigma : κ → ℝ := fun i ↦ Real.sqrt (lam i)
  let S_inv : Matrix κ κ ℝ := Matrix.diagonal (fun i ↦ (sigma i)⁻¹)
  let V_d : Matrix ν κ ℝ := Xᵀ * U_d * S_inv
  have hU_trans_mul : U_dᵀ * U_d = 1 := by
    simpa [U_d, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul_trans : U_d * U_dᵀ = 1 := by
    simpa [U_d, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hlam_pos : ∀ i : κ, 0 < lam i := fun i ↦ hPD.eigenvalues_pos i
  have hsigma_pos : ∀ i : κ, 0 < sigma i := fun i ↦ Real.sqrt_pos.mpr (hlam_pos i)
  have hU_diag : U_dᵀ * (X * Xᵀ) * U_d = Matrix.diagonal lam := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U_d, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Unitary.coe_star, Matrix.star_eq_conjTranspose] using h
  have hS_mul_inv : Matrix.diagonal sigma * S_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hsigma_pos i).ne']
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hV_ortho : V_dᵀ * V_d = 1 := by
    have hS_inv_T : S_invᵀ = S_inv := Matrix.diagonal_transpose _
    have h1 : V_dᵀ * V_d = S_inv * (U_dᵀ * (X * Xᵀ) * U_d) * S_inv := by
      dsimp [V_d]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_inv_T]
      simp only [Matrix.mul_assoc]
    rw [h1, hU_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsq : sigma i * sigma i = lam i := Real.mul_self_sqrt (hlam_pos i).le
      have hne : sigma i ≠ 0 := (hsigma_pos i).ne'
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← hsq]
      field_simp [hne]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have heq_mul : X = U_d * Matrix.diagonal sigma * V_dᵀ := by
    have hS_inv_T : S_invᵀ = S_inv := Matrix.diagonal_transpose _
    have h1 : U_d * Matrix.diagonal sigma * V_dᵀ =
        U_d * (Matrix.diagonal sigma * S_inv) * U_dᵀ * X := by
      dsimp [V_d]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_inv_T]
      simp only [Matrix.mul_assoc]
    rw [h1, hS_mul_inv, Matrix.mul_one, hU_mul_trans, Matrix.one_mul]
  exact ⟨U_d, sigma, V_d, hU_trans_mul, hU_mul_trans, hsigma_pos, hV_ortho, heq_mul⟩

/-- **Universal Existence of Compact SVD in Case 3**: Whenever
$\det(\boldsymbol{X}\boldsymbol{X}^\top)$ is a unit, `CompactSVDFactorization X` is nonempty. -/
theorem nonempty_compactSVDFactorization_of_isUnit_mul_transpose {X : Matrix κ ν ℝ}
    (hX : IsUnit (X * Xᵀ).det) : Nonempty (CompactSVDFactorization X) :=
  ⟨compactSVDFactorizationOfIsUnitMulTranspose hX⟩

namespace CompactSVDFactorization

variable {X : Matrix κ ν ℝ} (svd : CompactSVDFactorization X)

/-- Diagonal singular value matrix
$\boldsymbol{S}_d = \mathrm{diag}(\sigma_1, \dots, \sigma_{d_{\mathrm{in}}})$. -/
def S_d : Matrix κ κ ℝ := Matrix.diagonal svd.sigma
/-- Definitional unfolding of `CompactSVDFactorization.S_d`. -/
lemma S_d_def : svd.S_d = Matrix.diagonal svd.sigma := by rfl

/-- Square invertible surrogate data matrix
$\widetilde{\boldsymbol{X}} \coloneqq \boldsymbol{U}_d \boldsymbol{S}_d \in
\mathbb{R}^{d_{\mathrm{in}} \times d_{\mathrm{in}}}$. -/
def surrogateX : Matrix κ κ ℝ := svd.U_d * svd.S_d
/-- Definitional unfolding of `CompactSVDFactorization.surrogateX`. -/
lemma surrogateX_def : svd.surrogateX = svd.U_d * svd.S_d := by rfl

/-- Explicit inverse $\widetilde{\boldsymbol{X}}^{-1} = \boldsymbol{S}_d^{-1} \boldsymbol{U}_d^\top$
of the square surrogate data matrix $\widetilde{\boldsymbol{X}}$. -/
noncomputable def surrogateXInv : Matrix κ κ ℝ :=
  Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.U_dᵀ
/-- Definitional unfolding of `CompactSVDFactorization.surrogateXInv`. -/
lemma surrogateXInv_def :
    svd.surrogateXInv = Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.U_dᵀ := by rfl

/-- Compressed surrogate output matrix
$\widetilde{\boldsymbol{\mathsf{Y}}} \coloneqq \boldsymbol{\mathsf{W}} \widetilde{\boldsymbol{X}}
\in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
def surrogateOutput (W : Matrix ι κ ℝ) : Matrix ι κ ℝ := W * svd.surrogateX
/-- Definitional unfolding of `CompactSVDFactorization.surrogateOutput`. -/
lemma surrogateOutput_def (W : Matrix ι κ ℝ) :
    svd.surrogateOutput W = W * svd.surrogateX := by rfl

/-- Case 3 weight recovery pullback
$\widehat{\boldsymbol{\mathsf{W}}} =
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\,\widetilde{\boldsymbol{X}}^{-1}$ from a
reconstruction $\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}$ of the compressed surrogate
output. -/
noncomputable def recoverWeightWide (Y_tilde_hat : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Y_tilde_hat * svd.surrogateXInv
/-- Definitional unfolding of `CompactSVDFactorization.recoverWeightWide`. -/
lemma recoverWeightWide_def (Y_tilde_hat : Matrix ι κ ℝ) :
    svd.recoverWeightWide Y_tilde_hat = Y_tilde_hat * svd.surrogateXInv := by rfl

/-- Every singular value $\sigma_i$ is nonzero. -/
theorem sigma_ne_zero (i : κ) : svd.sigma i ≠ 0 := (svd.sigma_pos i).ne'

/-- $\boldsymbol{S}_d \boldsymbol{S}_d^{-1} = \boldsymbol{I}_{d_{\mathrm{in}}}$. -/
@[simp, grind =]
theorem S_d_mul_diagonal_inv :
    svd.S_d * Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) = 1 := by
  rw [S_d_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (svd.sigma_ne_zero i)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- $\boldsymbol{S}_d^{-1} \boldsymbol{S}_d = \boldsymbol{I}_{d_{\mathrm{in}}}$. -/
@[simp, grind =]
theorem diagonal_inv_mul_S_d :
    Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.S_d = 1 := by
  rw [S_d_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (svd.sigma_ne_zero i)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Right inverse identity $\widetilde{\boldsymbol{X}} \widetilde{\boldsymbol{X}}^{-1} =
\boldsymbol{I}_{d_{\mathrm{in}}}$. -/
@[simp, grind =]
theorem surrogateX_mul_surrogateXInv : svd.surrogateX * svd.surrogateXInv = 1 := by
  rw [surrogateX_def, surrogateXInv_def, ← Matrix.mul_assoc,
    Matrix.mul_assoc svd.U_d svd.S_d _, svd.S_d_mul_diagonal_inv, Matrix.mul_one,
    svd.U_d_mul_transpose_self]

/-- Left inverse identity $\widetilde{\boldsymbol{X}}^{-1} \widetilde{\boldsymbol{X}} =
\boldsymbol{I}_{d_{\mathrm{in}}}$. -/
@[simp, grind =]
theorem surrogateXInv_mul_surrogateX : svd.surrogateXInv * svd.surrogateX = 1 := by
  rw [surrogateX_def, surrogateXInv_def, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ svd.U_dᵀ svd.U_d, svd.U_d_transpose_mul_self, Matrix.mul_one,
    svd.diagonal_inv_mul_S_d]

/-- Surrogate factorization of the wide data matrix:
$\boldsymbol{X} = \widetilde{\boldsymbol{X}} \boldsymbol{V}_d^\top$. -/
theorem X_eq_surrogateX_mul_V_d_transpose : X = svd.surrogateX * svd.V_dᵀ := by
  rw [surrogateX_def, S_d_def, ← svd.eq_mul]

/-- The original output $\boldsymbol{\mathsf{Y}} = \boldsymbol{\mathsf{W}}\boldsymbol{X}$ factors
through the compressed surrogate output $\widetilde{\boldsymbol{\mathsf{Y}}} =
\boldsymbol{\mathsf{W}}\widetilde{\boldsymbol{X}}$ as
$\boldsymbol{\mathsf{W}}\boldsymbol{X} =
\widetilde{\boldsymbol{\mathsf{Y}}} \boldsymbol{V}_d^\top$. -/
theorem mul_X_eq_surrogateOutput_mul_V_d_transpose (W : Matrix ι κ ℝ) :
    W * X = svd.surrogateOutput W * svd.V_dᵀ := by
  calc
    W * X = W * (svd.surrogateX * svd.V_dᵀ) := by
      rw [← svd.X_eq_surrogateX_mul_V_d_transpose]
    _ = svd.surrogateOutput W * svd.V_dᵀ := by
      rw [← Matrix.mul_assoc, ← svd.surrogateOutput_def]

/-- The Case 3 pullback satisfies $\widehat{\boldsymbol{\mathsf{W}}} \widetilde{\boldsymbol{X}} =
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}$. -/
@[simp, grind =]
theorem recoverWeightWide_mul_surrogateX (Y_tilde_hat : Matrix ι κ ℝ) :
    svd.recoverWeightWide Y_tilde_hat * svd.surrogateX = Y_tilde_hat := by
  rw [recoverWeightWide_def, Matrix.mul_assoc, svd.surrogateXInv_mul_surrogateX, Matrix.mul_one]

/-- Forward output identity for the Case 3 pullback:
$\widehat{\boldsymbol{\mathsf{W}}}\boldsymbol{X} =
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\,\boldsymbol{V}_d^\top$. -/
theorem recoverWeightWide_mul_X (Y_tilde_hat : Matrix ι κ ℝ) :
    svd.recoverWeightWide Y_tilde_hat * X = Y_tilde_hat * svd.V_dᵀ := by
  calc
    svd.recoverWeightWide Y_tilde_hat * X =
        svd.recoverWeightWide Y_tilde_hat * (svd.surrogateX * svd.V_dᵀ) := by
      rw [← svd.X_eq_surrogateX_mul_V_d_transpose]
    _ = Y_tilde_hat * svd.V_dᵀ := by
      rw [← Matrix.mul_assoc, svd.recoverWeightWide_mul_surrogateX]

/-- Output residual identity for the Case 3 pullback:
$(\boldsymbol{\mathsf{W}} - \widehat{\boldsymbol{\mathsf{W}}})\boldsymbol{X} =
(\widetilde{\boldsymbol{\mathsf{Y}}} - \widehat{\widetilde{\boldsymbol{\mathsf{Y}}}})\,
\boldsymbol{V}_d^\top$. -/
theorem sub_recoverWeightWide_mul_X (W Y_tilde_hat : Matrix ι κ ℝ) :
    (W - svd.recoverWeightWide Y_tilde_hat) * X =
      (svd.surrogateOutput W - Y_tilde_hat) * svd.V_dᵀ := by
  rw [Matrix.sub_mul, svd.mul_X_eq_surrogateOutput_mul_V_d_transpose,
    svd.recoverWeightWide_mul_X, Matrix.sub_mul]

/-- Right multiplication by $\boldsymbol{V}_d^\top$ preserves the squared Frobenius norm, so the
pointwise WMSE of the Case 3 pullback equals the surrogate squared Frobenius error
$\|\widetilde{\boldsymbol{\mathsf{Y}}} - \widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\|_F^2$. -/
theorem rawWMSE_recoverWeightWide [Fintype ι] (W Y_tilde_hat : Matrix ι κ ℝ) :
    rawWMSE W (svd.recoverWeightWide Y_tilde_hat) X =
      frobeniusSq (svd.surrogateOutput W - Y_tilde_hat) := by
  rw [rawWMSE_def, svd.sub_recoverWeightWide_mul_X,
    frobeniusSq_mul_transpose_of_transpose_mul_self_eq_one _ svd.V_d_transpose_mul_self]

/-- For $\widehat{\boldsymbol{\mathsf{Y}}} = \widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}
\boldsymbol{V}_d^\top$, the expected output MSE
$\mathbb{E}[\|\boldsymbol{\mathsf{W}}\boldsymbol{X} - \widehat{\boldsymbol{\mathsf{Y}}}\|_F^2]$
equals the expected surrogate MSE
$\mathbb{E}[\|\widetilde{\boldsymbol{\mathsf{Y}}} -
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\|_F^2]$. -/
theorem expectedMSE_mul_V_d_transpose [Fintype ι] (P : Measure Ω)
    (W Y_tilde_hat : Ω → Matrix ι κ ℝ) :
    expectedMSE P (fun ω ↦ W ω * X) (fun ω ↦ Y_tilde_hat ω * svd.V_dᵀ) =
      expectedMSE P (fun ω ↦ svd.surrogateOutput (W ω)) Y_tilde_hat := by
  simp_rw [expectedMSE_def, svd.mul_X_eq_surrogateOutput_mul_V_d_transpose, ← Matrix.sub_mul,
    frobeniusSq_mul_transpose_of_transpose_mul_self_eq_one _ svd.V_d_transpose_mul_self]

/-- **Case 3 Expected WMSE Pullback**: The expected WMSE of the Case 3 pullback
$\widehat{\boldsymbol{\mathsf{W}}} =
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\,\widetilde{\boldsymbol{X}}^{-1}$ equals the expected
surrogate MSE $\mathbb{E}[\|\widetilde{\boldsymbol{\mathsf{Y}}} -
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\|_F^2]$. -/
theorem expectedWMSE_recoverWeightWide [Fintype ι] (P : Measure Ω)
    (W Y_tilde_hat : Ω → Matrix ι κ ℝ) :
    expectedWMSE P W (fun ω ↦ svd.recoverWeightWide (Y_tilde_hat ω)) X =
      expectedMSE P (fun ω ↦ svd.surrogateOutput (W ω)) Y_tilde_hat := by
  simp_rw [expectedWMSE_def, expectedMSE_def, svd.rawWMSE_recoverWeightWide]

/-- In Case 3, the expected WMSE of $\widehat{\boldsymbol{\mathsf{W}}} =
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\,\widetilde{\boldsymbol{X}}^{-1}$ equals the expected
output MSE $\mathbb{E}[\|\boldsymbol{\mathsf{Y}} - \widehat{\boldsymbol{\mathsf{Y}}}\|_F^2]$ with
$\widehat{\boldsymbol{\mathsf{Y}}} =
\widehat{\widetilde{\boldsymbol{\mathsf{Y}}}}\,\boldsymbol{V}_d^\top$. -/
theorem expectedWMSE_recoverWeightWide_eq_expectedMSE_mul_V_d_transpose [Fintype ι]
    (P : Measure Ω) (W Y_tilde_hat : Ω → Matrix ι κ ℝ) :
    expectedWMSE P W (fun ω ↦ svd.recoverWeightWide (Y_tilde_hat ω)) X =
      expectedMSE P (fun ω ↦ W ω * X) (fun ω ↦ Y_tilde_hat ω * svd.V_dᵀ) := by
  rw [svd.expectedWMSE_recoverWeightWide, svd.expectedMSE_mul_V_d_transpose]

end CompactSVDFactorization

/-- Concrete $2 \times 3$ wide full-row-rank data matrix
$\boldsymbol{X}_{\mathrm{wide}} = [\boldsymbol{I}_2 \mid \boldsymbol{0}] \in
\mathbb{R}^{2 \times 3}$ whose row Gram matrix is
$\boldsymbol{X}_{\mathrm{wide}} \boldsymbol{X}_{\mathrm{wide}}^\top = \boldsymbol{I}_2$. -/
def benchmarkWideMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
/-- Definitional unfolding of `benchmarkWideMatrix`. -/
lemma benchmarkWideMatrix_def :
    benchmarkWideMatrix =
      Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val then 1 else 0 := by rfl

/-- The row Gram matrix of `benchmarkWideMatrix` is the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem benchmarkWideMatrix_mul_transpose_self :
    benchmarkWideMatrix * benchmarkWideMatrixᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchmarkWideMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- `benchmarkWideMatrix` satisfies the Case 3 hypothesis
`IsUnit (benchmarkWideMatrix * benchmarkWideMatrixᵀ).det` and therefore inhabits
`CompactSVDFactorization benchmarkWideMatrix`. -/
theorem nonempty_compactSVDFactorization_benchmarkWideMatrix :
    Nonempty (CompactSVDFactorization benchmarkWideMatrix) := by
  refine nonempty_compactSVDFactorization_of_isUnit_mul_transpose ?_
  rw [benchmarkWideMatrix_mul_transpose_self, Matrix.det_one]
  exact isUnit_one

end Case3Wide

end Papers.arxiv_2606_12876
