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

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2408_02777.UncertaintyQuantificationBase
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Singular Normal Ellipsoids, Strict Chi-Squared Monotonicity, and Finite-Sample Bounds

This module completes the moment-based uncertainty quantification of Section 5.2 and Appendix F
of Joshua Pilipovsky and
Panagiotis Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`), building on `Papers.arxiv_2408_02777.UncertaintyQuantificationBase`:

1. **Singular normal distributions and confidence ellipsoids**:
   spectral factorization data `SingularNormalFactorization`, existence for any PSD covariance
   `exists_of_posSemidef`, covariance `Σ = E D Eᵀ`, exact rank and affine support identification
   `supp(ℙ) = μ + range(Σ)`, Moore–Penrose pseudoinverse quadratic form, subspace density
   `subspaceDensity` and pushforward Lebesgue density theorem `eq_withDensity_subspaceDensity`,
   and the unconditional `(1 - δ)` confidence ellipsoid probability guarantee for any
   `HasLaw X (multivariateGaussian μ Σ) P`.
2. **Strict chi-squared quantile monotonicity and subspace uncertainty sets**
   (`\cite{chi_square_monotonicity}`): strict monotonicity of the
   regularized lower incomplete gamma function in the shape parameter, strict monotonicity of
   `(chiSquaredMeasure k).quantile u` in `k`, rank-sharp reduced-dimension `(1 - δ)` Frobenius and
   spectral uncertainty sets with `n(n+m)` degrees of freedom, and strict radius improvement over
   the full `nT`-dimensional MLE bound when `m + n < T`.
3. **Finite-sample uncertainty set construction**:
   right-orthonormal invariance of standard Gaussian matrices (`G V_r` has i.i.d. `N(0, 1)`
   entries and chi-squared Frobenius norm squared), unitary invariance of the Frobenius norm, the
   Rayleigh–Ritz trace inequality, stochastic-dominance quantile transfer, unconditional
   finite-sample `(1 - δ)` confidence balls for `(CFC.sqrt Pξ * G) * D.dataRowProj`, and the
   realization bridge via `TrajectoryDataset.IsRealizationOf.noiseEstError_eq_mul_dataRowProj`.

## Main declarations

- `Papers.arxiv_2408_02777.SingularNormalFactorization`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.exists_of_posSemidef`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.covMatrix`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.covMatrix_rank_eq`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.support_eq_vadd_range`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.support_multivariateGaussian_eq`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.subspaceDensity`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.eq_withDensity_subspaceDensity`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.confidenceEllipsoid`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.confidenceEllipsoid_measure_ge_of_hasLaw`.
- `Papers.arxiv_2408_02777.regularizedGamma_lt_of_lt`,
  `Papers.arxiv_2408_02777.quantile_chiSquaredMeasure_lt_of_lt`,
  `Papers.arxiv_2408_02777.subspace_uncertainty_set_frobeniusBall`,
  `Papers.arxiv_2408_02777.subspace_uncertainty_set_spectralBall`,
  `Papers.arxiv_2408_02777.subspace_uncertainty_set_subset`,
  `Papers.arxiv_2408_02777.subspace_mleUncertaintyRadius_lt`.
- `Papers.arxiv_2408_02777.lem_random_matrix_independence`,
  `Papers.arxiv_2408_02777.frobenius_norm_sq_mul_transpose_of_orthonormal`,
  `Papers.arxiv_2408_02777.frobenius_norm_sq_mul_eq_trace`,
  `Papers.arxiv_2408_02777.trace_mul_posSemidef_le_maxEig_mul_frobenius_norm_sq`,
  `Papers.arxiv_2408_02777.finite_sample_prob_bound_of_ae_le`,
  `Papers.arxiv_2408_02777.finite_sample_uncertainty_set_frobeniusBall`,
  `Papers.arxiv_2408_02777.finite_sample_uncertainty_set_spectralBall`,
  `Papers.arxiv_2408_02777.finite_sample_noiseEstError_frobeniusBall`,
  `Papers.arxiv_2408_02777.finite_sample_noiseEstError_spectralBall`.

## Source correspondence

- `\label{def:normal_dist}`,
  `\label{eq:unc_set_proper}`:
  `Papers.arxiv_2408_02777.SingularNormalFactorization`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.exists_of_posSemidef`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.ofFullRank`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.diagMatrix`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.covMatrix`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.covMatrix_pinv`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.covMatrix_rank_eq`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.support`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.mem_support_iff_sub_mem_range`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.support_eq_vadd_range`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.support_multivariateGaussian_eq`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.subspaceDensity`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.eq_withDensity_subspaceDensity`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.confidenceEllipsoid`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.sampleFromLatent`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.hasLaw_sampleFromLatent`,
  `Papers.arxiv_2408_02777.SingularNormalFactorization.confidenceEllipsoid_measure_ge_of_hasLaw`.
- `\cite{chi_square_monotonicity}`, `\label{eq:unc_set_subspace}`:
  `Papers.arxiv_2408_02777.regularizedGamma_lt_of_lt`,
  `Papers.arxiv_2408_02777.quantile_chiSquaredMeasure_lt_of_lt`,
  `Papers.arxiv_2408_02777.rank_proj_kronecker`,
  `Papers.arxiv_2408_02777.rank_constrainedMLEErrorCov_proj_compl`,
  `Papers.arxiv_2408_02777.uncertainty_set_rank_frobeniusBall`,
  `Papers.arxiv_2408_02777.subspace_uncertainty_set_frobeniusBall`,
  `Papers.arxiv_2408_02777.subspace_uncertainty_set_spectralBall`,
  `Papers.arxiv_2408_02777.subspace_uncertainty_set_subset`,
  `Papers.arxiv_2408_02777.subspace_mleUncertaintyRadius_lt`.
- Appendix `\label{AppF}`,
  `\label{lem:random_matrix_independence}`:
  `Papers.arxiv_2408_02777.vec_mul_projector_cov`,
  `Papers.arxiv_2408_02777.finite_sample_error_factorization`,
  `Papers.arxiv_2408_02777.frobenius_norm_sq_mul_transpose_of_orthonormal`,
  `Papers.arxiv_2408_02777.frobenius_norm_mul_transpose_of_orthonormal`,
  `Papers.arxiv_2408_02777.frobenius_norm_error_factorization`,
  `Papers.arxiv_2408_02777.frobenius_norm_sq_mul_eq_trace`,
  `Papers.arxiv_2408_02777.trace_mul_posSemidef_le_maxEig_mul_frobenius_norm_sq`,
  `Papers.arxiv_2408_02777.dotProduct_mulVec_le_maxEigenvalue_mul_dotProduct`,
  `Papers.arxiv_2408_02777.frobenius_norm_sq_error_factorization_le`,
  `Papers.arxiv_2408_02777.lem_random_matrix_independence`,
  `Papers.arxiv_2408_02777.measure_sublevel_le_of_ae_le`,
  `Papers.arxiv_2408_02777.finite_sample_prob_bound_of_ae_le`,
  `Papers.arxiv_2408_02777.finite_sample_uncertainty_set_frobeniusBall`,
  `Papers.arxiv_2408_02777.finite_sample_uncertainty_set_spectralBall`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.IsRealizationOf.noiseEstError_factorization`,
  `Papers.arxiv_2408_02777.finite_sample_noiseEstError_frobeniusBall`,
  `Papers.arxiv_2408_02777.finite_sample_noiseEstError_spectralBall`.
-/

public section

namespace Papers.arxiv_2408_02777

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Kronecker Matrix.Norms.Frobenius MatrixOrder
open scoped Pointwise Topology

private lemma posSemidef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hfac : A ⊗ₖ B = (CFC.sqrt A ⊗ₖ CFC.sqrt B) * (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_kronecker, ← mul_kronecker_mul,
      hA.sqrt_mul_transpose_sqrt, hB.sqrt_mul_transpose_sqrt]
  rw [hfac]; exact posSemidef_self_mul_conjTranspose _

/-! ### 1. Singular normal distributions and confidence ellipsoids -/

/-- Spectral factorization data `(μ, E, d)` of a rank-`r` singular normal distribution `N(μ, Σ)`
on `ℝ^p`, consisting of mean `μ : Fin p → ℝ`, orthonormal eigenvector matrix
`E : Matrix (Fin p) (Fin r) ℝ` with `Eᵀ * E = 1`, and positive eigenvalues `d : Fin r → ℝ` on the
diagonal of `D = diag(d)`. -/
@[ext]
structure SingularNormalFactorization (p r : ℕ) where
  /-- Mean vector `μ ∈ ℝ^p`. -/
  μ : Fin p → ℝ
  /-- Matrix `E ∈ ℝ^{p × r}` whose columns are orthonormal eigenvectors for the positive
  eigenvalues of `Σ`. -/
  E : Matrix (Fin p) (Fin r) ℝ
  /-- Vector of positive eigenvalues `d_1, ..., d_r > 0` forming `D = diag(d)`. -/
  d : Fin r → ℝ
  /-- Column orthonormality `Eᵀ E = I_r`. -/
  hE : Eᵀ * E = 1
  /-- Strict positivity `d_i > 0` of the active eigenvalues. -/
  hd : ∀ i : Fin r, 0 < d i

namespace SingularNormalFactorization

/-- Canonical full-rank normal factorization on `ℝ^p` with `E = 1` and positive diagonal spectrum
`d : Fin p → ℝ`. -/
def ofFullRank {p : ℕ} (μ : Fin p → ℝ) (d : Fin p → ℝ) (hd : ∀ i : Fin p, 0 < d i) :
    SingularNormalFactorization p p where
  μ := μ
  E := 1
  d := d
  hE := by rw [transpose_one, Matrix.mul_one]
  hd := hd

/-- Mean vector accessor for `SingularNormalFactorization.ofFullRank`. -/
@[simp, grind =]
theorem ofFullRank_μ {p : ℕ} (μ d : Fin p → ℝ) (hd : ∀ i : Fin p, 0 < d i) :
    (ofFullRank μ d hd).μ = μ := by rfl

/-- Eigenvector matrix accessor for `SingularNormalFactorization.ofFullRank`. -/
@[simp, grind =]
theorem ofFullRank_E {p : ℕ} (μ d : Fin p → ℝ) (hd : ∀ i : Fin p, 0 < d i) :
    (ofFullRank μ d hd).E = 1 := by rfl

/-- Eigenvalue vector accessor for `SingularNormalFactorization.ofFullRank`. -/
@[simp, grind =]
theorem ofFullRank_d {p : ℕ} (μ d : Fin p → ℝ) (hd : ∀ i : Fin p, 0 < d i) :
    (ofFullRank μ d hd).d = d := by rfl

/-- Diagonal matrix `D = diag(d) ∈ ℝ^{r × r}` of positive eigenvalues of `Σ`. -/
def diagMatrix {p r : ℕ} (F : SingularNormalFactorization p r) : Matrix (Fin r) (Fin r) ℝ :=
  diagonal F.d

/-- Definitional expansion of `SingularNormalFactorization.diagMatrix`. -/
theorem diagMatrix_def {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.diagMatrix = diagonal F.d := by rfl

/-- Entrywise evaluation of `SingularNormalFactorization.diagMatrix`. -/
@[simp, grind =]
lemma diagMatrix_apply {p r : ℕ} (F : SingularNormalFactorization p r) (i j : Fin r) :
    F.diagMatrix i j = if i = j then F.d i else 0 := by
  rw [diagMatrix_def, diagonal_apply]

/-- Covariance matrix `Σ = E D Eᵀ ∈ ℝ^{p × p}` of the singular normal distribution. -/
def covMatrix {p r : ℕ} (F : SingularNormalFactorization p r) : Matrix (Fin p) (Fin p) ℝ :=
  F.E * diagonal F.d * F.Eᵀ

/-- Definitional expansion of `SingularNormalFactorization.covMatrix`. -/
theorem covMatrix_def {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.covMatrix = F.E * diagonal F.d * F.Eᵀ := by rfl

/-- Covariance matrix of `SingularNormalFactorization.ofFullRank` equals `diagonal d`. -/
@[simp, grind =]
theorem ofFullRank_covMatrix {p : ℕ} (μ d : Fin p → ℝ) (hd : ∀ i : Fin p, 0 < d i) :
    (ofFullRank μ d hd).covMatrix = diagonal d := by
  rw [covMatrix_def, ofFullRank_E, ofFullRank_d, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Affine support `supp(ℙ) = {μ + E v : v ∈ ℝ^r}` of the singular normal distribution. -/
def support {p r : ℕ} (F : SingularNormalFactorization p r) : Set (Fin p → ℝ) :=
  {ξ | ∃ v : Fin r → ℝ, ξ = F.μ + F.E *ᵥ v}

/-- Definitional expansion of `SingularNormalFactorization.support`. -/
theorem support_def {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.support = {ξ | ∃ v : Fin r → ℝ, ξ = F.μ + F.E *ᵥ v} := by rfl

/-- Membership characterization for `SingularNormalFactorization.support`. -/
@[grind =]
theorem mem_support_iff {p r : ℕ} (F : SingularNormalFactorization p r) (ξ : Fin p → ℝ) :
    ξ ∈ F.support ↔ ∃ v : Fin r → ℝ, ξ = F.μ + F.E *ᵥ v := by
  rw [support_def]; rfl

/-- Density `ρ_ℙ(ξ) = ((2π)^r det(D))^{-1/2} exp(-(1/2) (ξ - μ)ᵀ E D⁻¹ Eᵀ (ξ - μ))` of the
singular normal distribution with respect to the Lebesgue measure on `supp(ℙ)`. -/
noncomputable def subspaceDensity {p r : ℕ} (F : SingularNormalFactorization p r)
    (ξ : Fin p → ℝ) : ℝ :=
  (1 / Real.sqrt ((2 * Real.pi) ^ r * F.diagMatrix.det)) *
    Real.exp (- (1 / 2 : ℝ) *
      ((ξ - F.μ) ⬝ᵥ ((F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ) *ᵥ (ξ - F.μ))))

/-- Definitional expansion of `SingularNormalFactorization.subspaceDensity`. -/
theorem subspaceDensity_def {p r : ℕ} (F : SingularNormalFactorization p r) (ξ : Fin p → ℝ) :
    F.subspaceDensity ξ =
      (1 / Real.sqrt ((2 * Real.pi) ^ r * F.diagMatrix.det)) *
        Real.exp (- (1 / 2 : ℝ) *
          ((ξ - F.μ) ⬝ᵥ ((F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ) *ᵥ (ξ - F.μ)))) := by
  rfl

/-- The determinant of `F.diagMatrix = diag(d)` is strictly positive. -/
theorem diagMatrix_det_pos {p r : ℕ} (F : SingularNormalFactorization p r) :
    0 < F.diagMatrix.det := by
  rw [diagMatrix_def, det_diagonal]
  exact Finset.prod_pos fun i _ ↦ F.hd i

/-- The covariance matrix `F.covMatrix = E D Eᵀ` is Hermitian. -/
theorem covMatrix_isHermitian {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.covMatrix.IsHermitian := by
  rw [covMatrix_def, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- The covariance matrix `F.covMatrix = E D Eᵀ` is positive semidefinite. -/
theorem covMatrix_posSemidef {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.covMatrix.PosSemidef := by
  let B : Matrix (Fin p) (Fin r) ℝ := F.E * diagonal (fun i ↦ Real.sqrt (F.d i))
  have hcov : F.covMatrix = B * Bᴴ := by
    rw [covMatrix_def, conjTranspose_eq_transpose_of_trivial]
    dsimp only [B]
    rw [transpose_mul, diagonal_transpose]
    have hsq :
        diagonal (fun i ↦ Real.sqrt (F.d i)) * diagonal (fun i ↦ Real.sqrt (F.d i)) =
          diagonal F.d := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (F.hd i).le
    calc F.E * diagonal F.d * F.Eᵀ
        = F.E * (diagonal (fun i ↦ Real.sqrt (F.d i)) *
            diagonal (fun i ↦ Real.sqrt (F.d i))) * F.Eᵀ := by rw [hsq]
      _ = F.E * diagonal (fun i ↦ Real.sqrt (F.d i)) *
            (diagonal (fun i ↦ Real.sqrt (F.d i)) * F.Eᵀ) := by
          simp only [Matrix.mul_assoc]
  rw [hcov]
  exact posSemidef_self_mul_conjTranspose B

/-- The Moore–Penrose pseudoinverse of `F.covMatrix = E D Eᵀ` is `E D⁻¹ Eᵀ`. -/
theorem covMatrix_pinv {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.covMatrix.pinv = F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ := by
  rw [covMatrix_def]
  exact pinv_orthonormal_diagonal F.d F.hE

/-- The covariance matrix `F.covMatrix = E D Eᵀ` has exact rank `r`. -/
theorem covMatrix_rank_eq {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.covMatrix.rank = r := by
  refine le_antisymm ?_ ?_
  · calc F.covMatrix.rank
        = (F.E * diagonal F.d * F.Eᵀ).rank := by rw [covMatrix_def]
      _ ≤ F.Eᵀ.rank := rank_mul_le_right _ _
      _ = F.E.rank := rank_transpose _
      _ ≤ Fintype.card (Fin r) := F.E.rank_le_card_width
      _ = r := Fintype.card_fin r
  · have hcong : F.Eᵀ * F.covMatrix * F.E = diagonal F.d := by
      calc F.Eᵀ * F.covMatrix * F.E
          = (F.Eᵀ * F.E) * diagonal F.d * (F.Eᵀ * F.E) := by
            rw [covMatrix_def]; simp only [Matrix.mul_assoc]
        _ = diagonal F.d := by rw [F.hE, Matrix.one_mul, Matrix.mul_one]
    have hinv : diagonal F.d * diagonal (fun i ↦ (F.d i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := Fin r) (α := ℝ) with i
      exact mul_inv_cancel₀ (F.hd i).ne'
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = (1 : Matrix (Fin r) (Fin r) ℝ).rank := Matrix.rank_one.symm
      _ = (diagonal F.d * diagonal (fun i ↦ (F.d i)⁻¹)).rank := by rw [hinv]
      _ ≤ (diagonal F.d).rank := rank_mul_le_left _ _
      _ = (F.Eᵀ * F.covMatrix * F.E).rank := by rw [hcong]
      _ ≤ (F.Eᵀ * F.covMatrix).rank := rank_mul_le_left _ _
      _ ≤ F.covMatrix.rank := rank_mul_le_right _ _

private lemma range_covMatrix_mulVecLin_eq {p r : ℕ} (F : SingularNormalFactorization p r) :
    LinearMap.range F.covMatrix.mulVecLin = LinearMap.range F.E.mulVecLin := by
  ext y
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(diagonal F.d * F.Eᵀ) *ᵥ w, ?_⟩
    change F.E *ᵥ ((diagonal F.d * F.Eᵀ) *ᵥ w) = y
    rw [← hw, mulVecLin_apply, covMatrix_def, Matrix.mul_assoc, mulVec_mulVec]
  · rintro ⟨v, hv⟩
    refine ⟨F.E *ᵥ (diagonal (fun i ↦ (F.d i)⁻¹) *ᵥ v), ?_⟩
    change F.covMatrix *ᵥ (F.E *ᵥ (diagonal (fun i ↦ (F.d i)⁻¹) *ᵥ v)) = y
    have hdiag : diagonal F.d * diagonal (fun i ↦ (F.d i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := Fin r) (α := ℝ) with i
      exact mul_inv_cancel₀ (F.hd i).ne'
    calc F.covMatrix *ᵥ (F.E *ᵥ (diagonal (fun i ↦ (F.d i)⁻¹) *ᵥ v))
        = (F.E * diagonal F.d * (F.Eᵀ * F.E) * diagonal (fun i ↦ (F.d i)⁻¹)) *ᵥ v := by
          rw [covMatrix_def, mulVec_mulVec, mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = (F.E * (diagonal F.d * diagonal (fun i ↦ (F.d i)⁻¹))) *ᵥ v := by
          rw [F.hE, Matrix.mul_one, Matrix.mul_assoc]
      _ = F.E *ᵥ v := by rw [hdiag, Matrix.mul_one]
      _ = y := hv

/-- A vector `ξ` belongs to `F.support` if and only if
`ξ - F.μ ∈ LinearMap.range F.covMatrix.mulVecLin`. -/
theorem mem_support_iff_sub_mem_range {p r : ℕ} (F : SingularNormalFactorization p r)
    (ξ : Fin p → ℝ) :
    ξ ∈ F.support ↔ ξ - F.μ ∈ LinearMap.range F.covMatrix.mulVecLin := by
  rw [mem_support_iff, range_covMatrix_mulVecLin_eq]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, by simp⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change F.E *ᵥ v = ξ - F.μ at hv
    rw [hv, add_sub_cancel]

/-- Exact affine-subspace identification `F.support = F.μ +ᵥ range(F.covMatrix)`. -/
theorem support_eq_vadd_range {p r : ℕ} (F : SingularNormalFactorization p r) :
    F.support = F.μ +ᵥ (LinearMap.range F.covMatrix.mulVecLin : Set (Fin p → ℝ)) := by
  ext ξ
  rw [mem_support_iff_sub_mem_range]
  constructor
  · intro h
    exact ⟨ξ - F.μ, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

/-- The subspace Gaussian density `F.subspaceDensity ξ` is strictly positive for all `ξ ∈ ℝ^p`. -/
theorem subspaceDensity_pos {p r : ℕ} (F : SingularNormalFactorization p r) (ξ : Fin p → ℝ) :
    0 < F.subspaceDensity ξ := by
  rw [subspaceDensity_def]
  have hpi : 0 < (2 * Real.pi) ^ r := pow_pos (mul_pos two_pos Real.pi_pos) r
  have hsqrt : 0 < Real.sqrt ((2 * Real.pi) ^ r * F.diagMatrix.det) :=
    Real.sqrt_pos.mpr (mul_pos hpi F.diagMatrix_det_pos)
  exact mul_pos (one_div_pos.mpr hsqrt) (Real.exp_pos _)

/-- On the affine support `ξ = μ + E v`, the quadratic form `(ξ - μ)ᵀ Σ† (ξ - μ)` simplifies to
`∑ i : Fin r, (v i) ^ 2 / d i`. -/
theorem quadForm_support_eq_sum {p r : ℕ} (F : SingularNormalFactorization p r)
    (v : Fin r → ℝ) :
    ((F.μ + F.E *ᵥ v) - F.μ) ⬝ᵥ (F.covMatrix.pinv *ᵥ ((F.μ + F.E *ᵥ v) - F.μ)) =
      ∑ i : Fin r, (v i) ^ 2 / F.d i := by
  rw [add_sub_cancel_left, F.covMatrix_pinv, mulVec_mulVec]
  have h1 :
      F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ * F.E =
        F.E * diagonal (fun i ↦ (F.d i)⁻¹) := by
    rw [Matrix.mul_assoc (F.E * diagonal (fun i ↦ (F.d i)⁻¹)) F.Eᵀ F.E, F.hE, Matrix.mul_one]
  have hEv : F.E *ᵥ v = v ᵥ* F.Eᵀ := by
    rw [← mulVec_transpose, transpose_transpose]
  rw [h1, ← mulVec_mulVec, hEv, dotProduct_mulVec, vecMul_vecMul, F.hE, vecMul_one, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec_diagonal, div_eq_mul_inv, sq]
  ring

/-- Confidence ellipsoid `U_N = {ξ ∈ supp(ℙ) : (ξ - μ)ᵀ Σ† (ξ - μ) ≤ Qval}` for the singular
normal distribution (`\eqref{eq:unc_set_proper}`). -/
def confidenceEllipsoid {p r : ℕ} (F : SingularNormalFactorization p r) (Qval : ℝ) :
    Set (Fin p → ℝ) :=
  {ξ ∈ F.support | (ξ - F.μ) ⬝ᵥ (F.covMatrix.pinv *ᵥ (ξ - F.μ)) ≤ Qval}

/-- Definitional expansion of `SingularNormalFactorization.confidenceEllipsoid`. -/
theorem confidenceEllipsoid_def {p r : ℕ} (F : SingularNormalFactorization p r) (Qval : ℝ) :
    F.confidenceEllipsoid Qval =
      {ξ ∈ F.support | (ξ - F.μ) ⬝ᵥ (F.covMatrix.pinv *ᵥ (ξ - F.μ)) ≤ Qval} := by
  rfl

/-- Membership characterization for `SingularNormalFactorization.confidenceEllipsoid`. -/
@[simp, grind =]
theorem mem_confidenceEllipsoid_iff {p r : ℕ} (F : SingularNormalFactorization p r) (Qval : ℝ)
    (ξ : Fin p → ℝ) :
    ξ ∈ F.confidenceEllipsoid Qval ↔
      ξ ∈ F.support ∧ (ξ - F.μ) ⬝ᵥ (F.covMatrix.pinv *ᵥ (ξ - F.μ)) ≤ Qval := by
  rw [confidenceEllipsoid_def]; rfl

/-- Generative affine map `z ↦ μ + E D^{1/2} z` mapping an `r`-dimensional standard normal latent
vector `z ∈ ℝ^r` into `supp(ℙ)`. -/
noncomputable def sampleFromLatent {p r : ℕ} (F : SingularNormalFactorization p r)
    (z : Fin r → ℝ) : Fin p → ℝ :=
  F.μ + F.E *ᵥ (diagonal (fun i ↦ Real.sqrt (F.d i)) *ᵥ z)

/-- Definitional expansion of `SingularNormalFactorization.sampleFromLatent`. -/
theorem sampleFromLatent_def {p r : ℕ} (F : SingularNormalFactorization p r) (z : Fin r → ℝ) :
    F.sampleFromLatent z = F.μ + F.E *ᵥ (diagonal (fun i ↦ Real.sqrt (F.d i)) *ᵥ z) := by
  rfl

/-- Every latent sample `F.sampleFromLatent z` belongs to `F.support`. -/
theorem sampleFromLatent_mem_support {p r : ℕ} (F : SingularNormalFactorization p r)
    (z : Fin r → ℝ) :
    F.sampleFromLatent z ∈ F.support := by
  rw [sampleFromLatent_def]
  exact ⟨diagonal (fun i ↦ Real.sqrt (F.d i)) *ᵥ z, rfl⟩

/-- Under the latent parametrization `ξ = μ + E D^{1/2} z`, the Moore–Penrose quadratic form
`(ξ - μ)ᵀ Σ† (ξ - μ)` equals the squared Euclidean norm `z ⬝ᵥ z` in `ℝ^r`. -/
theorem quadForm_sampleFromLatent {p r : ℕ} (F : SingularNormalFactorization p r)
    (z : Fin r → ℝ) :
    (F.sampleFromLatent z - F.μ) ⬝ᵥ (F.covMatrix.pinv *ᵥ (F.sampleFromLatent z - F.μ)) =
      z ⬝ᵥ z := by
  rw [sampleFromLatent_def, F.quadForm_support_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdi : F.d i ≠ 0 := (F.hd i).ne'
  simp only [mulVec_diagonal]
  rw [mul_pow, Real.sq_sqrt (F.hd i).le, mul_div_cancel_left₀ _ hdi, sq]

/-- A latent sample `F.sampleFromLatent z` belongs to `F.confidenceEllipsoid Qval` if and only if
`z ⬝ᵥ z ≤ Qval`. -/
@[grind =]
theorem sampleFromLatent_mem_confidenceEllipsoid_iff {p r : ℕ}
    (F : SingularNormalFactorization p r) (Qval : ℝ) (z : Fin r → ℝ) :
    F.sampleFromLatent z ∈ F.confidenceEllipsoid Qval ↔ z ⬝ᵥ z ≤ Qval := by
  rw [mem_confidenceEllipsoid_iff, F.quadForm_sampleFromLatent]
  exact and_iff_right (F.sampleFromLatent_mem_support z)

/-- If `Z` is a standard `r`-dimensional Gaussian vector, then `F.sampleFromLatent (Z ω).ofLp`
has multivariate Gaussian distribution `N(μ, E D Eᵀ)` on `ℝ^p`. -/
theorem hasLaw_sampleFromLatent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p r : ℕ} (F : SingularNormalFactorization p r) {Z : Ω → EuclideanSpace ℝ (Fin r)}
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (F.sampleFromLatent (Z ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix) P := by
  let B : Matrix (Fin p) (Fin r) ℝ := F.E * diagonal (fun i ↦ Real.sqrt (F.d i))
  have hBB : B * (1 : Matrix (Fin r) (Fin r) ℝ) * Bᵀ = F.covMatrix := by
    rw [Matrix.mul_one]
    dsimp only [B]
    rw [transpose_mul, diagonal_transpose, covMatrix_def]
    have hsq :
        diagonal (fun i ↦ Real.sqrt (F.d i)) * diagonal (fun i ↦ Real.sqrt (F.d i)) =
          diagonal F.d := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (F.hd i).le
    calc F.E * diagonal (fun i ↦ Real.sqrt (F.d i)) *
          (diagonal (fun i ↦ Real.sqrt (F.d i)) * F.Eᵀ)
        = F.E * (diagonal (fun i ↦ Real.sqrt (F.d i)) *
            diagonal (fun i ↦ Real.sqrt (F.d i))) * F.Eᵀ := by
          simp only [Matrix.mul_assoc]
      _ = F.E * diagonal F.d * F.Eᵀ := by rw [hsq]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin r)) PosSemidef.one B (WithLp.toLp 2 F.μ)
  simp only [map_zero, zero_add, hBB] at hmap
  have haff :
      HasLaw (fun z : EuclideanSpace ℝ (Fin r) ↦ B.toEuclideanLin z + WithLp.toLp 2 F.μ)
        (multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix)
        (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) :=
    ⟨(B.toEuclideanLin.toContinuousLinearMap.continuous.add
        continuous_const).measurable.aemeasurable,
      hmap⟩
  refine (haff.comp hZ).congr ?_
  filter_upwards with ω
  apply WithLp.ofLp_injective 2
  dsimp [Function.comp_def]
  rw [sampleFromLatent_def]
  change F.μ + F.E *ᵥ (diagonal (fun i ↦ Real.sqrt (F.d i)) *ᵥ (Z ω).ofLp) =
    B *ᵥ (Z ω).ofLp + F.μ
  dsimp only [B]
  rw [add_comm, mulVec_mulVec]

/-- Unconditional confidence ellipsoid guarantee (`\label{def:conf_ellipsoid}`,
`\eqref{eq:unc_set_proper}`): if `X` has singular Gaussian law `N(μ, Σ)` with `Σ = E D Eᵀ` of
positive rank `r`, then `X` lies in
`F.confidenceEllipsoid ((chiSquaredMeasure r).quantile (1 - δ))` with probability at least
`1 - δ`. -/
theorem confidenceEllipsoid_measure_ge_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p r : ℕ} (F : SingularNormalFactorization p r) (hr : 0 < r)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hX : HasLaw X (multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (X ω).ofLp ∈ F.confidenceEllipsoid ((chiSquaredMeasure r).quantile (1 - δ))} := by
  let Y : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ X ω - WithLp.toLp 2 F.μ
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (WithLp.toLp 2 F.μ) F.covMatrix_posSemidef
    (1 : Matrix (Fin p) (Fin p) ℝ) (-WithLp.toLp 2 F.μ)
  have hmean :
      (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (WithLp.toLp 2 F.μ) +
        (-WithLp.toLp 2 F.μ) = 0 := by
    simp
  have hcov :
      (1 : Matrix (Fin p) (Fin p) ℝ) * F.covMatrix *
        (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ = F.covMatrix := by
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
  rw [hmean, hcov] at hmap
  have hsub :
      HasLaw (fun x : EuclideanSpace ℝ (Fin p) ↦
          (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x + (-WithLp.toLp 2 F.μ))
        (multivariateGaussian 0 F.covMatrix)
        (multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix) :=
    ⟨(((1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin.toContinuousLinearMap.continuous.add
        continuous_const).measurable).aemeasurable, hmap⟩
  have hY : HasLaw Y (multivariateGaussian 0 F.covMatrix) P := by
    refine (hsub.comp hX).congr ?_
    filter_upwards with ω
    simp [Y, sub_eq_add_neg]
  have hae_range := ae_mem_range_of_hasLaw_multivariateGaussian F.covMatrix_posSemidef hY
  have hae_supp : ∀ᵐ ω ∂P, (X ω).ofLp ∈ F.support := by
    filter_upwards [hae_range] with ω hω
    exact (F.mem_support_iff_sub_mem_range (X ω).ofLp).mpr hω
  have hQ :
      HasLaw (fun ω ↦ (Y ω).ofLp ⬝ᵥ (F.covMatrix.pinv *ᵥ (Y ω).ofLp))
        (chiSquaredMeasure r) P := by
    have h := hasLaw_quadForm_pinv_multivariateGaussian F.covMatrix_posSemidef hY
    rwa [F.covMatrix_rank_eq] at h
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [← measure_le_quantile_chiSquaredMeasure hr_pos hδ hQ]
  refine measure_mono_ae ?_
  filter_upwards [hae_supp] with ω hω_supp hω_q
  rw [mem_confidenceEllipsoid_iff]
  exact ⟨hω_supp, hω_q⟩

/-- Spectral existence: every positive-semidefinite covariance matrix
`S : Matrix (Fin p) (Fin p) ℝ` with mean `μ : Fin p → ℝ` admits a `SingularNormalFactorization`
of rank `S.rank` with `F.μ = μ` and `F.covMatrix = S`. -/
theorem exists_of_posSemidef {p : ℕ} (μ : Fin p → ℝ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) :
    ∃ F : SingularNormalFactorization p S.rank, F.μ = μ ∧ F.covMatrix = S := by
  obtain ⟨E, d, hE, hd, hS_eq⟩ := exists_orthonormal_pos_eigenvalues hS
  exact ⟨⟨μ, E, d, hE, hd⟩, rfl, hS_eq.symm⟩

/-- Measure-theoretic support of `multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix`
coincides with `WithLp.toLp 2 '' F.support`. -/
theorem support_multivariateGaussian_eq {p r : ℕ} (F : SingularNormalFactorization p r) :
    (multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix).support =
      WithLp.toLp 2 '' F.support := by
  rw [TauCeti.Probability.support_multivariateGaussian F.covMatrix_posSemidef]
  ext ξ
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_range,
    Set.mem_image, mem_support_iff_sub_mem_range]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨ξ.ofLp, ⟨v.ofLp, ?_⟩, WithLp.toLp_ofLp 2 ξ⟩
    change F.covMatrix *ᵥ v.ofLp = ξ.ofLp - F.μ
    have hv' := congrArg WithLp.ofLp hv
    simpa [Matrix.toLpLin_apply] using hv'
  · rintro ⟨η, ⟨v, hv⟩, rfl⟩
    refine ⟨WithLp.toLp 2 v, WithLp.ofLp_injective 2 ?_⟩
    simpa [Matrix.toLpLin_apply] using hv

/-- Density formula (`\label{def:normal_dist}`, `\eqref{eq:normal_dist}`): the singular normal
distribution `multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix` has density
`ξ ↦ ENNReal.ofReal (F.subspaceDensity ξ.ofLp)` with respect to the `r`-dimensional Lebesgue
measure pushed forward onto `F.support` via `v ↦ WithLp.toLp 2 (F.μ + F.E *ᵥ v)`. -/
theorem eq_withDensity_subspaceDensity {p r : ℕ}
    (F : SingularNormalFactorization p r) :
    multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix =
      ((volume : Measure (Fin r → ℝ)).map
        (fun v ↦ WithLp.toLp 2 (F.μ + F.E *ᵥ v))).withDensity
          (fun ξ : EuclideanSpace ℝ (Fin p) ↦ ENNReal.ofReal (F.subspaceDensity ξ.ofLp)) := by
  let φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin p) :=
    fun v ↦ F.E.toEuclideanLin v + WithLp.toLp 2 F.μ
  have hφ_cont : Continuous φ :=
    F.E.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hD_pd : F.diagMatrix.PosDef := Matrix.PosDef.diagonal F.hd
  have hD_inv : F.diagMatrix⁻¹ = diagonal (fun i ↦ (F.d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagMatrix_def, diagonal_mul_diagonal]
    convert diagonal_one (n := Fin r) (α := ℝ) with i
    exact mul_inv_cancel₀ (F.hd i).ne'
  have hmap : multivariateGaussian (WithLp.toLp 2 F.μ) F.covMatrix =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) F.diagMatrix).map φ := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin r)) hD_pd.posSemidef F.E (WithLp.toLp 2 F.μ)
    simpa [φ, covMatrix_def, diagMatrix_def] using h.symm
  have hdens_eq : multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin r)) F.diagMatrix =
      (fun ξ : EuclideanSpace ℝ (Fin p) ↦
        ENNReal.ofReal (F.subspaceDensity ξ.ofLp)) ∘ φ := by
    funext v
    rw [Function.comp_apply, TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def, subspaceDensity_def]
    dsimp only
    congr 1
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hpir : 0 < (2 * Real.pi) ^ r := pow_pos hpi r
    have hdet : 0 < F.diagMatrix.det := F.diagMatrix_det_pos
    have hpref :
        (2 * Real.pi) ^ (-(Fintype.card (Fin r) : ℝ) / 2) * F.diagMatrix.det ^ (-(1 : ℝ) / 2) =
          1 / Real.sqrt ((2 * Real.pi) ^ r * F.diagMatrix.det) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (mul_pos hpir hdet).le,
        Real.mul_rpow hpir.le hdet.le, ← Real.rpow_natCast (2 * Real.pi) r,
        ← Real.rpow_mul hpi.le, Fintype.card_fin]
      congr 2
      · ring
      · ring
    have hexp :
        -⟪v - 0, F.diagMatrix⁻¹.toEuclideanLin (v - 0)⟫_ℝ / 2 =
          -(1 / 2 : ℝ) *
            (((φ v).ofLp - F.μ) ⬝ᵥ
              ((F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ) *ᵥ ((φ v).ofLp - F.μ))) := by
      have hsub : (φ v).ofLp - F.μ = F.E *ᵥ v.ofLp := by
        ext i
        simp [φ, Matrix.toLpLin_apply]
      have hquad_rhs :
          (F.E *ᵥ v.ofLp) ⬝ᵥ
              ((F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ) *ᵥ (F.E *ᵥ v.ofLp)) =
            v.ofLp ⬝ᵥ (diagonal (fun i ↦ (F.d i)⁻¹) *ᵥ v.ofLp) := by
        have h1 : F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ * F.E =
            F.E * diagonal (fun i ↦ (F.d i)⁻¹) := by
          rw [Matrix.mul_assoc (F.E * diagonal (fun i ↦ (F.d i)⁻¹)) F.Eᵀ F.E, F.hE,
            Matrix.mul_one]
        have hEv : F.E *ᵥ v.ofLp = v.ofLp ᵥ* F.Eᵀ := by
          rw [← mulVec_transpose, transpose_transpose]
        rw [mulVec_mulVec, h1, ← mulVec_mulVec, hEv, dotProduct_mulVec, vecMul_vecMul, F.hE,
          vecMul_one]
      have hquad_lhs :
          ⟪v - 0, F.diagMatrix⁻¹.toEuclideanLin (v - 0)⟫_ℝ =
            v.ofLp ⬝ᵥ (diagonal (fun i ↦ (F.d i)⁻¹) *ᵥ v.ofLp) := by
        rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
          hD_inv]
        rfl
      rw [hsub, hquad_rhs, hquad_lhs]
      ring
    rw [hpref, hexp]
  let M : Matrix (Fin p) (Fin p) ℝ := F.E * diagonal (fun i ↦ (F.d i)⁻¹) * F.Eᵀ
  have hg_eq :
      (fun ξ : EuclideanSpace ℝ (Fin p) ↦ F.subspaceDensity ξ.ofLp) =
        fun ξ ↦ (1 / Real.sqrt ((2 * Real.pi) ^ r * F.diagMatrix.det)) *
          Real.exp (-(1 / 2 : ℝ) *
            ⟪ξ - WithLp.toLp 2 F.μ, M.toEuclideanLin (ξ - WithLp.toLp 2 F.μ)⟫_ℝ) := by
    funext ξ
    rw [subspaceDensity_def]
    congr 3
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hg_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin p) ↦ F.subspaceDensity ξ.ofLp) := by
    rw [hg_eq]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.sub continuous_const).inner
        (M.toEuclideanLin.toContinuousLinearMap.continuous.comp
          (continuous_id.sub continuous_const)))))
  have hg_meas :
      Measurable (fun ξ : EuclideanSpace ℝ (Fin p) ↦ ENNReal.ofReal (F.subspaceDensity ξ.ofLp)) :=
    ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable
  rw [hmap, TauCeti.Probability.multivariateGaussian_eq_withDensity hD_pd, hdens_eq,
    Measure.map_withDensity_comp hφ_meas hg_meas]
  congr 1
  have hvol : (volume : Measure (Fin r → ℝ)).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin r))) :=
    (PiLp.volume_preserving_toLp (Fin r)).map_eq
  rw [← hvol, Measure.map_map hφ_meas (PiLp.continuous_toLp 2 _).measurable]
  congr 1
  funext v
  apply WithLp.ofLp_injective 2
  simp [φ, Matrix.toLpLin_apply, add_comm]

end SingularNormalFactorization

/-! ### 2. Strict chi-squared monotonicity and reduced-rank subspace uncertainty sets -/

/-- Strict monotonicity of the regularized lower incomplete gamma function in the shape
parameter (`0 < a < b`, `0 < x` implies `regularizedGamma b x < regularizedGamma a x`): adding
an independent positive `gammaMeasure (b - a) 1` increment strictly reduces staying below `x`. -/
theorem regularizedGamma_lt_of_lt {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : 0 < x) :
    regularizedGamma b x < regularizedGamma a x := by
  have hc : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := ha.trans hab
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let μ : Measure (ℝ × ℝ) := (gammaMeasure a 1).prod (gammaMeasure (b - a) 1)
  have hconv : gammaMeasure b 1 = μ.map (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
    have h := gammaMeasure_conv_gammaMeasure ha hc zero_lt_one
    rw [add_sub_cancel] at h
    exact h.symm
  have hB_meas : MeasurableSet (Set.Ioc (x / 2) x ×ˢ Set.Ioi (x / 2)) :=
    measurableSet_Ioc.prod measurableSet_Ioi
  let S₁ : Set (ℝ × ℝ) := {z | z.1 + z.2 ≤ x}
  let S₂ : Set (ℝ × ℝ) := {z | z.1 ≤ x}
  let A : Set (ℝ × ℝ) := S₁ ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
  let B : Set (ℝ × ℝ) := Set.Ioc (x / 2) x ×ˢ Set.Ioi (x / 2)
  have hS₁_meas : MeasurableSet S₁ := measurableSet_le measurable_add measurable_const
  have hS₂_meas : MeasurableSet S₂ := measurableSet_le measurable_fst measurable_const
  have hA_meas : MeasurableSet A := hS₁_meas.inter (measurableSet_Ioi.prod measurableSet_Ioi)
  have hS₁_eq : μ.real S₁ = μ.real A := by
    have hcompl : μ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ = 0 :=
      ae_iff.mp ae_mem_prod_Ioi_gammaMeasure
    refine measureReal_congr ?_
    filter_upwards [ae_iff.mpr hcompl] with z hz
    simp only [A, Set.mem_inter_iff, hz, and_true]
  have hA_sub : A ⊆ S₂ := fun z hz ↦ by
    have hz12 : z.1 + z.2 ≤ x := hz.1
    have hz2 : 0 < z.2 := hz.2.2
    change z.1 ≤ x
    linarith
  have hB_sub : B ⊆ S₂ := fun z hz ↦ hz.1.2
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hz12 : z.1 + z.2 ≤ x := hzA.1
    have hz1 : x / 2 < z.1 := hzB.1.1
    have hz2 : x / 2 < z.2 := hzB.2
    linarith
  have hB_pos : 0 < μ.real B := by
    have hB_prod : μ.real B =
        (gammaMeasure a 1).real (Set.Ioc (x / 2) x) *
          (gammaMeasure (b - a) 1).real (Set.Ioi (x / 2)) := by
      dsimp only [B, μ]
      rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
        ← Measure.real_def]
    have h1 : 0 < (gammaMeasure a 1).real (Set.Ioc (x / 2) x) := by
      rw [measureReal_Ioc_gammaMeasure ha zero_lt_one (by linarith : x / 2 ≤ x), one_mul, one_mul,
        sub_pos]
      exact (strictMonoOn_regularizedGamma ha) (by linarith : (0 : ℝ) ≤ x / 2) hx.le (by linarith)
    have h2 : 0 < (gammaMeasure (b - a) 1).real (Set.Ioi (x / 2)) := by
      rw [measureReal_Ioi_gammaMeasure hc zero_lt_one (x / 2), one_mul, sub_pos]
      exact regularizedGamma_lt_one (b - a) (x / 2)
    rw [hB_prod]
    exact mul_pos h1 h2
  have hle_union : μ.real A + μ.real B ≤ μ.real S₂ := by
    rw [← measureReal_union hdisj hB_meas]
    exact measureReal_mono (Set.union_subset hA_sub hB_sub)
  have hLHS : regularizedGamma b x = μ.real S₁ := by
    rw [← one_mul x, ← measureReal_Iic_gammaMeasure hb zero_lt_one x, hconv, Measure.real_def,
      Measure.map_apply measurable_add measurableSet_Iic, ← Measure.real_def]
    rfl
  have hRHS : regularizedGamma a x = μ.real S₂ := by
    have hS₂_prod : S₂ = Set.Iic x ×ˢ Set.univ := by ext z; simp [S₂]
    rw [← one_mul x, ← measureReal_Iic_gammaMeasure ha zero_lt_one x, hS₂_prod]
    simp only [μ, Measure.real_def, Measure.prod_prod, measure_univ, mul_one]
  linarith

/-- Strict monotonicity of the chi-squared quantile function (`\cite{chi_square_monotonicity}`):
for `0 < k₁ < k₂` and `u ∈ (0, 1)`,
`(chiSquaredMeasure k₁).quantile u < (chiSquaredMeasure k₂).quantile u`.
-/
theorem quantile_chiSquaredMeasure_lt_of_lt {k₁ k₂ u : ℝ}
    (hk₁ : 0 < k₁) (hlt : k₁ < k₂) (hu : u ∈ Set.Ioo 0 1) :
    (chiSquaredMeasure k₁).quantile u < (chiSquaredMeasure k₂).quantile u := by
  have hk₂ : 0 < k₂ := hk₁.trans hlt
  rw [quantile_chiSquaredMeasure hk₁.le hu, quantile_chiSquaredMeasure hk₂.le hu]
  refine mul_lt_mul_of_pos_left ?_ two_pos
  have hk₁2 : 0 < k₁ / 2 := half_pos hk₁
  have hk₂2 : 0 < k₂ / 2 := half_pos hk₂
  have hx₁_pos : 0 < inverseRegularizedGamma (k₁ / 2) u := inverseRegularizedGamma_pos hk₁2 hu
  have hreg : regularizedGamma (k₁ / 2) (inverseRegularizedGamma (k₁ / 2) u) = u :=
    regularizedGamma_inverseRegularizedGamma hk₁2 hu
  have hlt_reg :
      regularizedGamma (k₂ / 2) (inverseRegularizedGamma (k₁ / 2) u) < u := by
    calc regularizedGamma (k₂ / 2) (inverseRegularizedGamma (k₁ / 2) u)
        < regularizedGamma (k₁ / 2) (inverseRegularizedGamma (k₁ / 2) u) :=
          regularizedGamma_lt_of_lt hk₁2 (div_lt_div_of_pos_right hlt two_pos) hx₁_pos
      _ = u := hreg
  exact (lt_inverseRegularizedGamma_iff hk₂2 hu).mpr hlt_reg

/-- Effective rank of the Kronecker error covariance `(S.pinv * S) ⊗ Sigma_xi`: since `S.pinv` is
an inner inverse of `S`, `(S.pinv * S).rank = S.rank`, so
`((S.pinv * S) ⊗ Sigma_xi).rank = S.rank * Sigma_xi.rank`. -/
theorem rank_proj_kronecker {n T : ℕ} {k : Type*} [Fintype k]
    (S : Matrix k (Fin T) ℝ) (Sigma_xi : Matrix (Fin n) (Fin n) ℝ) :
    ((S.pinv * S) ⊗ₖ Sigma_xi).rank = S.rank * Sigma_xi.rank := by
  rw [rank_kronecker, (isMoorePenroseInverse_pinv S).isInnerInverse.rank_mul_right]

/-- Under persistent excitation (`S.rank = m + n`) and full-rank disturbance covariance
(`Sigma_xi.rank = n` with `IsUnit Sigma_xi`), the constrained MLE error covariance
`constrainedMLEErrorCov (1 - S.pinv * S) Sigma_xi` has effective rank `(m + n) * n`. -/
theorem rank_constrainedMLEErrorCov_proj_compl {n m T : ℕ} {k : Type*} [Fintype k]
    {S : Matrix k (Fin T) ℝ} {Sigma_xi : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.rank = m + n) (hSigma : IsUnit Sigma_xi) :
    (constrainedMLEErrorCov (1 - S.pinv * S) Sigma_xi).rank = (m + n) * n := by
  have hdet : IsUnit Sigma_xi.det := (isUnit_iff_isUnit_det Sigma_xi).mp hSigma
  have hR : Sigma_xi * Sigma_xi⁻¹ = 1 := mul_nonsing_inv Sigma_xi hdet
  have hSigma_rank : Sigma_xi.rank = n := by
    refine le_antisymm ?_ ?_
    · simpa only [Fintype.card_fin] using Sigma_xi.rank_le_card_width
    · calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        _ = (1 : Matrix (Fin n) (Fin n) ℝ).rank := Matrix.rank_one.symm
        _ = (Sigma_xi * Sigma_xi⁻¹).rank := by rw [hR]
        _ ≤ Sigma_xi.rank := rank_mul_le_left Sigma_xi Sigma_xi⁻¹
  rw [constrainedMLEErrorCov_eq_sub_kronecker, sub_sub_cancel, rank_proj_kronecker, hS,
    hSigma_rank]
  · have hP_symm : (S.pinv * S)ᵀ = S.pinv * S := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul S).eq
    rw [transpose_sub, transpose_one, hP_symm]
  · have hP_idem : (S.pinv * S) * (S.pinv * S) = S.pinv * S := by
      rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP_idem, sub_self, sub_zero]
  · exact hSigma

/-- Rank-sharp general uncertainty set confidence bound (Frobenius ball form) using the exact
effective rank `SigmaΔ.rank` as the chi-squared degrees of freedom. -/
theorem uncertainty_set_rank_frobeniusBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n T : ℕ}
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ}
    {SigmaΔ : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ} {δ : ℝ}
    (hS : SigmaΔ.PosSemidef) (hrank : 0 < SigmaΔ.rank) (hδ : δ ∈ Set.Ioo 0 1)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec) (multivariateGaussian 0 SigmaΔ) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ frobeniusBall n T
        (Real.sqrt ((chiSquaredMeasure (SigmaΔ.rank : ℝ)).quantile (1 - δ) /
          minPosEigenvalue SigmaΔ.pinv))} := by
  have hae_range := ae_mem_range_of_hasLaw_multivariateGaussian hS hlaw
  have hQ_law := hasLaw_quadForm_pinv_multivariateGaussian hS hlaw
  have hrank_pos : 0 < (SigmaΔ.rank : ℝ) := Nat.cast_pos.mpr hrank
  have hpinv_psd : SigmaΔ.pinv.PosSemidef := posSemidef_pinv hS
  have hpinv_rank : 0 < SigmaΔ.pinv.rank := by rwa [rank_pinv]
  have hlam_pos : 0 < minPosEigenvalue SigmaΔ.pinv := minPosEigenvalue_pos hpinv_psd hpinv_rank
  rw [← measure_le_quantile_chiSquaredMeasure hrank_pos hδ hQ_law]
  refine measure_mono_ae ?_
  filter_upwards [hae_range] with ω hω_range hω_q
  rw [mem_frobeniusBall_iff]
  have hω_pinv_range : (ΔΞ ω).vec ∈ LinearMap.range SigmaΔ.pinv.mulVecLin := by
    rwa [range_pinv_mulVecLin_eq hS.isHermitian]
  have hray := minPosEigenvalue_mul_dotProduct_le_of_mem_range hpinv_psd hpinv_rank hω_pinv_range
  have hnorm_le : ‖ΔΞ ω‖ ^ 2 ≤
      (chiSquaredMeasure (SigmaΔ.rank : ℝ)).quantile (1 - δ) / minPosEigenvalue SigmaΔ.pinv := by
    rw [frobenius_norm_sq_eq_vec_dotProduct, le_div_iff₀' hlam_pos]
    exact hray.trans hω_q
  calc ‖ΔΞ ω‖ = Real.sqrt (‖ΔΞ ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((chiSquaredMeasure (SigmaΔ.rank : ℝ)).quantile (1 - δ) /
          minPosEigenvalue SigmaΔ.pinv) := Real.sqrt_le_sqrt hnorm_le

/-- Reduced-rank subspace uncertainty set (`\eqref{eq:unc_set_subspace}`, Frobenius ball form):
under persistent excitation `D.HasPEData` (`Smat.rank = m + n`) and `Pξ.PosDef`, the constrained
MLE error covariance has effective rank `n * (m + n)`, yielding the `(1 - δ)` confidence bound
with `n * (m + n)` degrees of freedom. -/
theorem subspace_uncertainty_set_frobeniusBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n)
    (D : TrajectoryDataset n m T) (hPE : D.HasPEData)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ} {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec)
      (multivariateGaussian 0 (constrainedMLEErrorCov D.dataNullProj Pξ)) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ frobeniusBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)))} := by
  have hS_rank_pos : 0 < m + n := Nat.add_pos_right m hn
  have hP_rank : 0 < D.dataRowProj.rank := by
    rw [D.dataRowProj_def, (isMoorePenroseInverse_pinv D.Smat).isInnerInverse.rank_mul_right,
      D.hasPEData_iff.mp hPE]
    exact hS_rank_pos
  have hP_psd : D.dataRowProj.PosSemidef := by
    have hfac : D.dataRowProj = D.dataRowProj * D.dataRowProjᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, D.dataRowProj_transpose, D.dataRowProj_mul_self]
    rw [hfac]; exact posSemidef_self_mul_conjTranspose D.dataRowProj
  have hS_psd : (D.dataRowProj ⊗ₖ Pξ).PosSemidef :=
    posSemidef_kronecker hP_psd hPξ.posSemidef
  have hcov_rank : (constrainedMLEErrorCov D.dataNullProj Pξ).rank = (m + n) * n := by
    rw [D.dataNullProj_def]
    exact rank_constrainedMLEErrorCov_proj_compl (D.hasPEData_iff.mp hPE) hPξ.isUnit
  rw [D.constrainedMLEErrorCov_dataNullProj hPξ] at hlaw hcov_rank
  have hSigma_rank_pos : 0 < (D.dataRowProj ⊗ₖ Pξ).rank := by
    rw [hcov_rank]; exact Nat.mul_pos hS_rank_pos hn
  have hminPos := (minPosEigenvalue_pinv_kronecker_projector hn D.dataRowProj_transpose
    D.dataRowProj_mul_self hP_rank hPξ).2.2
  have hgen := uncertainty_set_rank_frobeniusBall hS_psd hSigma_rank_pos hδ hlaw
  rw [hcov_rank, mul_comm (m + n) n, hminPos,
    sqrt_div_inv_sq_eq_mleUncertaintyRadius (Matrix.spectralNorm_nonneg _)] at hgen
  exact hgen

/-- Reduced-rank subspace uncertainty set (`\eqref{eq:unc_set_subspace}`, spectral ball form):
unconditional `(1 - δ)` confidence bound with `n * (m + n)` degrees of freedom. -/
theorem subspace_uncertainty_set_spectralBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n)
    (D : TrajectoryDataset n m T) (hPE : D.HasPEData)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ} {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec)
      (multivariateGaussian 0 (constrainedMLEErrorCov D.dataNullProj Pξ)) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ spectralBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)))} :=
  (subspace_uncertainty_set_frobeniusBall hn D hPE hPξ hδ hlaw).trans
    (measure_mono fun _ h ↦ frobeniusBall_subset_spectralBall _ h)

/-- Monotonicity of `mleUncertaintyRadius` with respect to the chi-square quantile `Qval`. -/
theorem mleUncertaintyRadius_mono {normSigmaHalf Q_sub Q_full : ℝ}
    (hσ : 0 ≤ normSigmaHalf) (hQ : Q_sub ≤ Q_full) :
    mleUncertaintyRadius normSigmaHalf Q_sub ≤ mleUncertaintyRadius normSigmaHalf Q_full := by
  rw [mleUncertaintyRadius_def, mleUncertaintyRadius_def]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) hσ

/-- The reduced-rank subspace uncertainty set `Δ*` with quantile `Q_sub` is a subset of the full
`nT`-dimensional uncertainty set `Δ` with quantile `Q_full` whenever `Q_sub ≤ Q_full`. -/
theorem subspace_uncertainty_set_subset {n T : ℕ} {normSigmaHalf Q_sub Q_full : ℝ}
    (hσ : 0 ≤ normSigmaHalf) (hQ : Q_sub ≤ Q_full) :
    spectralBall n T (mleUncertaintyRadius normSigmaHalf Q_sub) ⊆
      spectralBall n T (mleUncertaintyRadius normSigmaHalf Q_full) :=
  spectralBall_mono (mleUncertaintyRadius_mono hσ hQ)

/-- Strict radius improvement of the reduced-rank subspace uncertainty set over the full
`nT`-dimensional MLE bound when `0 < n`, `m + n < T`, `Pξ.PosDef`, and `δ ∈ (0, 1)`. -/
theorem subspace_mleUncertaintyRadius_lt {n m T : ℕ} (hn : 0 < n) (hmnT : m + n < T)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
        ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)) <
      mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
        ((chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ)) := by
  have hPξ_rank : 0 < Pξ.rank := by
    have hrank_eq : Pξ.rank = n := by
      refine le_antisymm (by simpa only [Fintype.card_fin] using Pξ.rank_le_card_width) ?_
      calc n = (Pξ * Pξ⁻¹).rank := by
            rw [mul_nonsing_inv Pξ ((isUnit_iff_isUnit_det Pξ).mp hPξ.isUnit)]; simp
        _ ≤ Pξ.rank := rank_mul_le_left Pξ Pξ⁻¹
    rwa [hrank_eq]
  have hmax_pos : 0 < maxEigenvalue Pξ := maxEigenvalue_pos_of_rank_pos hPξ.posSemidef hPξ_rank
  rw [maxEigenvalue_eq_spectralNorm_sqrt_sq hn hPξ.posSemidef] at hmax_pos
  have hnorm_pos : 0 < Matrix.spectralNorm (CFC.sqrt Pξ) :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hmax_pos
      exact lt_irrefl 0 hmax_pos
  have hk₁ : (0 : ℝ) < (n * (m + n) : ℕ) := by
    exact_mod_cast Nat.mul_pos hn (Nat.add_pos_right m hn)
  have hlt_k : ((n * (m + n) : ℕ) : ℝ) < (n * T : ℕ) := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hmnT hn
  have h1δ : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hδ.2, by linarith [hδ.1]⟩
  have hQ_lt := quantile_chiSquaredMeasure_lt_of_lt hk₁ hlt_k h1δ
  have hQ₁_nonneg : 0 ≤ (chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ) := by
    rw [quantile_chiSquaredMeasure hk₁.le h1δ]
    exact mul_nonneg two_pos.le (inverseRegularizedGamma_nonneg _ _)
  have hQ_pos : 0 < (chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ) := hQ₁_nonneg.trans_lt hQ_lt
  rw [mleUncertaintyRadius_def, mleUncertaintyRadius_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hQ₁_nonneg hQ_lt) hnorm_pos

/-! ### 3. Finite-sample uncertainty set construction and orthonormal projection invariance -/

/-- Exact finite-sample vectorization and covariance identity: right multiplication `Ξ ↦ Ξ * P` by
an orthogonal projector `P` (`Pᵀ = P`, `P * P = P`) transforms `I_T ⊗ Sigma_xi` into
`P ⊗ Sigma_xi`. -/
theorem vec_mul_projector_cov {n T : ℕ}
    (Ξ : Matrix (Fin n) (Fin T) ℝ) {P : Matrix (Fin T) (Fin T) ℝ}
    (Sigma_xi : Matrix (Fin n) (Fin n) ℝ) (hP_symm : Pᵀ = P) (hP_idem : P * P = P) :
    (Ξ * P).vec = (P ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Ξ.vec ∧
      (P ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Sigma_xi) *
          (P ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
        P ⊗ₖ Sigma_xi := by
  refine ⟨?_, ?_⟩
  · rw [kronecker_mulVec_vec, Matrix.one_mul, hP_symm]
  · rw [transpose_kronecker, hP_symm, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, hP_idem, Matrix.one_mul, Matrix.mul_one]

/-- Finite-sample estimation error factorization: if `Ξ = Sigma_half * G` and `P = V_r * V_rᵀ`,
then `Ξ * P = Sigma_half * (G * V_r) * V_rᵀ` (`\eqref{eq:random_matrix_uncertainty}`). -/
theorem finite_sample_error_factorization {n T r : ℕ}
    {Ξ : Matrix (Fin n) (Fin T) ℝ} {Sigma_half : Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin T) ℝ} {P : Matrix (Fin T) (Fin T) ℝ}
    {V_r : Matrix (Fin T) (Fin r) ℝ}
    (hΞ : Ξ = Sigma_half * G) (hP : P = V_r * V_rᵀ) :
    Ξ * P = Sigma_half * (G * V_r) * V_rᵀ := by
  rw [hΞ, hP]
  simp only [Matrix.mul_assoc]

private lemma frobenius_norm_sq_eq_trace_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_sum_prod {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    ‖M‖ ^ 2 = ∑ p : Fin n × Fin r, M p.1 p.2 ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul, trace, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, sq]

/-- Right multiplication by `V_rᵀ` preserves the squared Frobenius norm whenever `V_r` has
orthonormal columns (`V_rᵀ * V_r = 1`). -/
theorem frobenius_norm_sq_mul_transpose_of_orthonormal {n T r : ℕ}
    (M : Matrix (Fin n) (Fin r) ℝ) {V_r : Matrix (Fin T) (Fin r) ℝ}
    (hV : V_rᵀ * V_r = 1) :
    ‖M * V_rᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul, frobenius_norm_sq_eq_trace_mul, transpose_mul,
    transpose_transpose]
  calc (V_r * Mᵀ * (M * V_rᵀ)).trace
      = (V_r * (Mᵀ * M * V_rᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (Mᵀ * M * V_rᵀ * V_r).trace := trace_mul_comm V_r (Mᵀ * M * V_rᵀ)
    _ = (Mᵀ * M * (V_rᵀ * V_r)).trace := by simp only [Matrix.mul_assoc]
    _ = (Mᵀ * M).trace := by rw [hV, Matrix.mul_one]

/-- Right multiplication by `V_rᵀ` preserves the Frobenius norm whenever `V_rᵀ * V_r = 1`. -/
theorem frobenius_norm_mul_transpose_of_orthonormal {n T r : ℕ}
    (M : Matrix (Fin n) (Fin r) ℝ) {V_r : Matrix (Fin T) (Fin r) ℝ}
    (hV : V_rᵀ * V_r = 1) :
    ‖M * V_rᵀ‖ = ‖M‖ := by
  have hsq : ‖M * V_rᵀ‖ ^ 2 = ‖M‖ ^ 2 := frobenius_norm_sq_mul_transpose_of_orthonormal M hV
  nlinarith [norm_nonneg (M * V_rᵀ), norm_nonneg M]

/-- Finite-sample dimension reduction of the Frobenius norm
(`\eqref{eq:normed_estimation_error_matrix}`): for `V_rᵀ * V_r = 1`,
`‖Sigma_half G V_r V_rᵀ‖ = ‖Sigma_half (G V_r)‖`. -/
theorem frobenius_norm_error_factorization {n T r : ℕ}
    (Sigma_half : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin T) ℝ)
    {V_r : Matrix (Fin T) (Fin r) ℝ} (hV : V_rᵀ * V_r = 1) :
    ‖Sigma_half * G * V_r * V_rᵀ‖ = ‖Sigma_half * (G * V_r)‖ := by
  have hassoc : Sigma_half * G * V_r * V_rᵀ = (Sigma_half * (G * V_r)) * V_rᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, frobenius_norm_mul_transpose_of_orthonormal _ hV]

/-- If `Sigma_xi = Sigma_half * Sigma_half` with `Sigma_halfᵀ = Sigma_half`, then
`‖Sigma_half * G_r‖ ^ 2 = tr(G_rᵀ Sigma_xi G_r)`. -/
theorem frobenius_norm_sq_mul_eq_trace {n r : ℕ}
    {Sigma_xi Sigma_half : Matrix (Fin n) (Fin n) ℝ} (G_r : Matrix (Fin n) (Fin r) ℝ)
    (hSigma_factor : Sigma_xi = Sigma_half * Sigma_half)
    (hSigma_symm : Sigma_halfᵀ = Sigma_half) :
    ‖Sigma_half * G_r‖ ^ 2 = (G_rᵀ * Sigma_xi * G_r).trace := by
  rw [frobenius_norm_sq_eq_trace_mul, transpose_mul, hSigma_symm, hSigma_factor]
  simp only [Matrix.mul_assoc]

/-- Rayleigh–Ritz trace inequality: if `∀ x, x ⬝ᵥ (Sigma_xi *ᵥ x) ≤ lam_max * (x ⬝ᵥ x)`, then
`tr(G_rᵀ Sigma_xi G_r) ≤ lam_max * ‖G_r‖ ^ 2`. -/
theorem trace_mul_posSemidef_le_maxEig_mul_frobenius_norm_sq {n r : ℕ}
    {Sigma_xi : Matrix (Fin n) (Fin n) ℝ} (G_r : Matrix (Fin n) (Fin r) ℝ) {lam_max : ℝ}
    (hlam : ∀ x : Fin n → ℝ, x ⬝ᵥ (Sigma_xi *ᵥ x) ≤ lam_max * (x ⬝ᵥ x)) :
    (G_rᵀ * Sigma_xi * G_r).trace ≤ lam_max * ‖G_r‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul, trace, trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let col : Fin n → ℝ := fun i ↦ G_r i j
  have hLHS : (G_rᵀ * Sigma_xi * G_r) j j = col ⬝ᵥ (Sigma_xi *ᵥ col) := by
    rw [Matrix.mul_assoc]
    simp only [col, Matrix.mul_apply, transpose_apply, dotProduct, mulVec]
  have hRHS : (G_rᵀ * G_r) j j = col ⬝ᵥ col := by
    simp only [col, Matrix.mul_apply, transpose_apply, dotProduct]
  rw [diag_apply, diag_apply, hLHS, hRHS]
  exact hlam col

/-- Upper Rayleigh bound for any positive-semidefinite matrix `Pξ` on `Fin n` (`0 < n`):
`x ⬝ᵥ (Pξ *ᵥ x) ≤ maxEigenvalue Pξ * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_maxEigenvalue_mul_dotProduct {n : ℕ} (hn : 0 < n)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosSemidef) (x : Fin n → ℝ) :
    x ⬝ᵥ (Pξ *ᵥ x) ≤ maxEigenvalue Pξ * (x ⬝ᵥ x) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let b := hPξ.isHermitian.eigenvectorBasis
  let xL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hnorm_sq : x ⬝ᵥ x = ∑ i : Fin n, ⟪b i, xL⟫_ℝ ^ 2 := by
    have hxnorm : ‖xL‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [xL, dotProduct, Real.norm_eq_abs, sq]
    rw [← hxnorm, ← b.sum_sq_norm_inner_right xL]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hquad : x ⬝ᵥ (Pξ *ᵥ x) =
      ∑ i : Fin n, hPξ.isHermitian.eigenvalues i * ⟪b i, xL⟫_ℝ ^ 2 := by
    rw [← inner_toEuclideanCLM Pξ xL xL]
    change ⟪xL, Pξ.toEuclideanLin xL⟫_ℝ = _
    conv_lhs => rw [← b.sum_repr' xL, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : Pξ.toEuclideanLin (b i) = hPξ.isHermitian.eigenvalues i • b i :=
      WithLp.ofLp_injective 2 (hPξ.isHermitian.mulVec_eigenvectorBasis i)
    have horth : ⟪∑ j : Fin n, ⟪b j, xL⟫_ℝ • b j, b i⟫_ℝ = ⟪b i, xL⟫_ℝ := by
      rw [sum_inner]; simp [inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
    rw [map_smul, hbi, smul_smul, inner_smul_right, horth]; ring
  rw [hquad, maxEigenvalue_eq_isHermitian hPξ.isHermitian, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hPξ.isHermitian.eigenvalues_le_maxEigenvalue i) (sq_nonneg _)

/-- Combined finite-sample Rayleigh–Ritz bound: when `V_rᵀ * V_r = 1`,
`Sigma_xi = Sigma_half * Sigma_half` with `Sigma_halfᵀ = Sigma_half`, and
`∀ x, x ⬝ᵥ (Sigma_xi *ᵥ x) ≤ lam_max * (x ⬝ᵥ x)`,
`‖Sigma_half * G * V_r * V_rᵀ‖ ^ 2 ≤ lam_max * ‖G * V_r‖ ^ 2`. -/
theorem frobenius_norm_sq_error_factorization_le {n T r : ℕ}
    {Sigma_xi Sigma_half : Matrix (Fin n) (Fin n) ℝ} (G : Matrix (Fin n) (Fin T) ℝ)
    {V_r : Matrix (Fin T) (Fin r) ℝ} {lam_max : ℝ}
    (hV : V_rᵀ * V_r = 1) (hSigma_factor : Sigma_xi = Sigma_half * Sigma_half)
    (hSigma_symm : Sigma_halfᵀ = Sigma_half)
    (hlam : ∀ x : Fin n → ℝ, x ⬝ᵥ (Sigma_xi *ᵥ x) ≤ lam_max * (x ⬝ᵥ x)) :
    ‖Sigma_half * G * V_r * V_rᵀ‖ ^ 2 ≤ lam_max * ‖G * V_r‖ ^ 2 := by
  have hassoc : Sigma_half * G * V_r * V_rᵀ = (Sigma_half * (G * V_r)) * V_rᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, frobenius_norm_sq_mul_transpose_of_orthonormal _ hV,
    frobenius_norm_sq_mul_eq_trace (G * V_r) hSigma_factor hSigma_symm]
  exact trace_mul_posSemidef_le_maxEig_mul_frobenius_norm_sq (G * V_r) hlam

/-- Lemma `\ref{lem:random_matrix_independence}` (Appendix F): if `G` is a standard `n × T`
Gaussian random matrix (`HasLaw G (stdGaussianMatrix n T) P`) and `V_r : Matrix (Fin T) (Fin r) ℝ`
has orthonormal columns (`V_rᵀ * V_r = 1`), then `G * V_r` is a standard `n × r` Gaussian random
matrix, its entries `(i, j) : Fin n × Fin r` are mutually independent `N(0, 1)` random variables,
and its squared Frobenius norm `‖G * V_r‖ ^ 2` follows `chiSquaredMeasure (n * r)`. -/
theorem lem_random_matrix_independence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T r : ℕ} {G : Ω → Matrix (Fin n) (Fin T) ℝ} {V_r : Matrix (Fin T) (Fin r) ℝ}
    (hG : HasLaw G (stdGaussianMatrix n T) P) (hV : V_rᵀ * V_r = 1) :
    HasLaw (fun ω ↦ G ω * V_r) (stdGaussianMatrix n r) P ∧
      iIndepFun (fun (p : Fin n × Fin r) ω ↦ (G ω * V_r) p.1 p.2) P ∧
      (∀ p : Fin n × Fin r, HasLaw (fun ω ↦ (G ω * V_r) p.1 p.2) (gaussianReal 0 1) P) ∧
      HasLaw (fun ω ↦ ‖G ω * V_r‖ ^ 2) (chiSquaredMeasure (n * r : ℕ)) P := by
  let _ := hG.isProbabilityMeasure
  have hGV : HasLaw (fun ω ↦ G ω * V_r) (stdGaussianMatrix n r) P :=
    (measurePreserving_mul_right_stdGaussianMatrix (m := n) hV).hasLaw.comp hG
  have hpi : HasLaw (fun ω (p : Fin n × Fin r) ↦ (G ω * V_r) p.1 p.2)
      (Measure.pi fun _ : Fin n × Fin r ↦ gaussianReal 0 1) P :=
    (measurePreserving_entry_stdGaussianMatrix n r).hasLaw.comp hGV
  have h_entries :
      ∀ p : Fin n × Fin r, HasLaw (fun ω ↦ (G ω * V_r) p.1 p.2) (gaussianReal 0 1) P :=
    fun p ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n × Fin r ↦ gaussianReal 0 1) p).hasLaw.comp hpi
  have hindep : iIndepFun (fun (p : Fin n × Fin r) ω ↦ (G ω * V_r) p.1 p.2) P :=
    (iIndepFun_iff_hasLaw_pi_pi h_entries).mpr hpi
  have hsum_sq : HasLaw (fun ω ↦ ‖G ω * V_r‖ ^ 2) (chiSquaredMeasure (n * r : ℕ)) P := by
    have h1 := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep h_entries
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1.congr
      (Filter.Eventually.of_forall fun ω ↦ frobenius_norm_sq_eq_sum_prod (G ω * V_r))
  exact ⟨hGV, hindep, h_entries, hsum_sq⟩

/-- Pointwise dominance `∀ ω, X ω ≤ Y ω` implies sublevel event inclusion
`{ω | Y ω ≤ t} ⊆ {ω | X ω ≤ t}`. -/
theorem sublevel_subset_of_le {Ω : Type*} {X Y : Ω → ℝ} (hle : ∀ ω, X ω ≤ Y ω) (t : ℝ) :
    {ω | Y ω ≤ t} ⊆ {ω | X ω ≤ t} :=
  fun ω hY ↦ (hle ω).trans hY

/-- Pointwise dominance `∀ ω, X ω ≤ Y ω` implies CDF monotonicity
`μ {ω | Y ω ≤ t} ≤ μ {ω | X ω ≤ t}`. -/
theorem measure_sublevel_le_of_le {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {X Y : Ω → ℝ} (hle : ∀ ω, X ω ≤ Y ω) (t : ℝ) :
    μ {ω | Y ω ≤ t} ≤ μ {ω | X ω ≤ t} :=
  measure_mono (sublevel_subset_of_le hle t)

/-- Almost-everywhere dominance `X ≤ᶠ[ae μ] Y` implies CDF monotonicity
`μ {ω | Y ω ≤ t} ≤ μ {ω | X ω ≤ t}`. -/
theorem measure_sublevel_le_of_ae_le {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {X Y : Ω → ℝ} (hle : X ≤ᶠ[ae μ] Y) (t : ℝ) :
    μ {ω | Y ω ≤ t} ≤ μ {ω | X ω ≤ t} :=
  measure_mono_ae (hle.mono fun _ hxy hy ↦ hxy.trans hy)

/-- Stochastic dominance quantile transfer (pointwise form): if `∀ ω, X ω ≤ Y ω` and `Y ≤ t_star`
with probability at least `1 - δ`, then `X ≤ t_star` with probability at least `1 - δ`. -/
theorem finite_sample_prob_bound_of_le {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {X Y : Ω → ℝ} {t_star δ : ℝ} (hle : ∀ ω, X ω ≤ Y ω)
    (hprob : ENNReal.ofReal (1 - δ) ≤ μ {ω | Y ω ≤ t_star}) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω | X ω ≤ t_star} :=
  hprob.trans (measure_sublevel_le_of_le μ hle t_star)

/-- Stochastic dominance quantile transfer (almost-everywhere form): if `X ≤ᶠ[ae μ] Y` and
`Y ≤ t_star` with probability at least `1 - δ`, then `X ≤ t_star` with probability at least
`1 - δ`. -/
theorem finite_sample_prob_bound_of_ae_le {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {X Y : Ω → ℝ} {t_star δ : ℝ} (hle : X ≤ᶠ[ae μ] Y)
    (hprob : ENNReal.ofReal (1 - δ) ≤ μ {ω | Y ω ≤ t_star}) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω | X ω ≤ t_star} :=
  hprob.trans (measure_sublevel_le_of_ae_le μ hle t_star)

/-- Finite-sample squared Frobenius error probability bound: for any random matrix `G`,
orthonormal basis `V_r` (`V_rᵀ * V_r = 1`), and symmetric square-root factorization
`Sigma_xi = Sigma_half * Sigma_half` with Rayleigh bound `lam_max`, if
`lam_max * ‖G ω * V_r‖ ^ 2 ≤ lam_max * Qval` holds with probability at least `1 - δ`, then
`‖Sigma_half * G ω * V_r * V_rᵀ‖ ^ 2 ≤ lam_max * Qval` holds with probability at least `1 - δ`. -/
theorem finite_sample_error_norm_sq_prob_bound {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {n T r : ℕ} {Sigma_xi Sigma_half : Matrix (Fin n) (Fin n) ℝ}
    (G : Ω → Matrix (Fin n) (Fin T) ℝ) {V_r : Matrix (Fin T) (Fin r) ℝ}
    {lam_max Qval δ : ℝ}
    (hV : V_rᵀ * V_r = 1) (hSigma_factor : Sigma_xi = Sigma_half * Sigma_half)
    (hSigma_symm : Sigma_halfᵀ = Sigma_half)
    (hlam : ∀ x : Fin n → ℝ, x ⬝ᵥ (Sigma_xi *ᵥ x) ≤ lam_max * (x ⬝ᵥ x))
    (hprob :
      ENNReal.ofReal (1 - δ) ≤
        μ {ω | lam_max * ‖G ω * V_r‖ ^ 2 ≤ lam_max * Qval}) :
    ENNReal.ofReal (1 - δ) ≤
      μ {ω | ‖Sigma_half * G ω * V_r * V_rᵀ‖ ^ 2 ≤ lam_max * Qval} :=
  finite_sample_prob_bound_of_le μ
    (fun ω ↦ frobenius_norm_sq_error_factorization_le (G ω) hV hSigma_factor hSigma_symm hlam)
    hprob

/-- Unconditional finite-sample uncertainty set theorem (Appendix `\label{AppF}`, Frobenius ball
form): under persistent excitation `D.HasPEData` (`0 < n`), `Pξ.PosDef`, and a standard Gaussian
noise matrix `HasLaw G (stdGaussianMatrix n T) P`, the projected finite-sample estimation error
`ΔΞ ω = (CFC.sqrt Pξ * G ω) * D.dataRowProj` lies in the reduced-rank Frobenius uncertainty ball
with probability at least `1 - δ`. -/
theorem finite_sample_uncertainty_set_frobeniusBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n) (D : TrajectoryDataset n m T)
    (hPE : D.HasPEData) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {G : Ω → Matrix (Fin n) (Fin T) ℝ} (hG : HasLaw G (stdGaussianMatrix n T) P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (CFC.sqrt Pξ * G ω) * D.dataRowProj ∈ frobeniusBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)))} := by
  obtain ⟨V_r, _, hVr_orth, hVr_proj, _, _, _⟩ := D.exists_orthonormal_row_and_null_bases hPE
  have hsqrt_psd : (CFC.sqrt Pξ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Pξ)
  have hsqrt_symm : (CFC.sqrt Pξ)ᵀ = CFC.sqrt Pξ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hsqrt_psd.isHermitian.eq
  have hSigma_factor : Pξ = CFC.sqrt Pξ * CFC.sqrt Pξ := by
    calc Pξ = CFC.sqrt Pξ * (CFC.sqrt Pξ)ᵀ := hPξ.posSemidef.sqrt_mul_transpose_sqrt.symm
      _ = CFC.sqrt Pξ * CFC.sqrt Pξ := by rw [hsqrt_symm]
  have hlam : ∀ x : Fin n → ℝ, x ⬝ᵥ (Pξ *ᵥ x) ≤ maxEigenvalue Pξ * (x ⬝ᵥ x) :=
    dotProduct_mulVec_le_maxEigenvalue_mul_dotProduct hn hPξ.posSemidef
  have h_indep := lem_random_matrix_independence hG hVr_orth
  have hchi2 := h_indep.2.2.2
  have hk_pos : (0 : ℝ) < (n * (m + n) : ℕ) := by
    exact_mod_cast Nat.mul_pos hn (Nat.add_pos_right m hn)
  have hQ_cov := measure_le_quantile_chiSquaredMeasure hk_pos hδ hchi2
  rw [← hQ_cov]
  refine measure_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq] at hω
  rw [Set.mem_ofPred_eq, mem_frobeniusBall_iff]
  have hfac : (CFC.sqrt Pξ * G ω) * D.dataRowProj = CFC.sqrt Pξ * G ω * V_r * V_rᵀ := by
    rw [← hVr_proj]; simp only [Matrix.mul_assoc]
  have hle_sq :
      ‖(CFC.sqrt Pξ * G ω) * D.dataRowProj‖ ^ 2 ≤
        maxEigenvalue Pξ * ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)) := by
    rw [hfac]
    have h1 :=
      frobenius_norm_sq_error_factorization_le (G ω) hVr_orth hSigma_factor hsqrt_symm hlam
    have hmax_nonneg : 0 ≤ maxEigenvalue Pξ := by
      rw [maxEigenvalue_eq_spectralNorm_sqrt_sq hn hPξ.posSemidef]
      exact sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left hω hmax_nonneg)
  rw [maxEigenvalue_eq_spectralNorm_sqrt_sq hn hPξ.posSemidef] at hle_sq
  calc ‖(CFC.sqrt Pξ * G ω) * D.dataRowProj‖
      = Real.sqrt (‖(CFC.sqrt Pξ * G ω) * D.dataRowProj‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 *
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ))) := Real.sqrt_le_sqrt hle_sq
    _ = mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Matrix.spectralNorm_nonneg _),
          mleUncertaintyRadius_def]

/-- Unconditional finite-sample uncertainty set theorem (Appendix `\label{AppF}`, spectral ball
form): under persistent excitation `D.HasPEData`, `Pξ.PosDef`, and
`HasLaw G (stdGaussianMatrix n T) P`, `(CFC.sqrt Pξ * G ω) * D.dataRowProj` lies in the
reduced-rank spectral uncertainty ball with probability at least `1 - δ`. -/
theorem finite_sample_uncertainty_set_spectralBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n) (D : TrajectoryDataset n m T)
    (hPE : D.HasPEData) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {G : Ω → Matrix (Fin n) (Fin T) ℝ} (hG : HasLaw G (stdGaussianMatrix n T) P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (CFC.sqrt Pξ * G ω) * D.dataRowProj ∈ spectralBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)))} :=
  (finite_sample_uncertainty_set_frobeniusBall hn D hPE hPξ hG hδ).trans
    (measure_mono fun _ h ↦ frobeniusBall_subset_spectralBall _ h)

/-- Deterministic realization bridge via `IsRealizationOf.noiseEstError_eq_mul_dataRowProj`:
for any dataset `D` realized from `(A, B)` whose disturbance matrix satisfies
`D.Ξ0T = CFC.sqrt Pξ * G`, and any orthonormal column basis `V_r` of `range(D.dataRowProj)`,
`D.noiseEstError = CFC.sqrt Pξ * (G * V_r) * V_rᵀ` and
`‖D.noiseEstError‖ = ‖CFC.sqrt Pξ * (G * V_r)‖`. -/
theorem TrajectoryDataset.IsRealizationOf.noiseEstError_factorization {n m T r : ℕ}
    {D : TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hreal : D.IsRealizationOf A B)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin T) ℝ}
    (hΞ : D.Ξ0T = CFC.sqrt Pξ * G) {V_r : Matrix (Fin T) (Fin r) ℝ}
    (hV_orth : V_rᵀ * V_r = 1) (hV_proj : V_r * V_rᵀ = D.dataRowProj) :
    D.noiseEstError = CFC.sqrt Pξ * (G * V_r) * V_rᵀ ∧
      ‖D.noiseEstError‖ = ‖CFC.sqrt Pξ * (G * V_r)‖ := by
  have herr : D.noiseEstError = CFC.sqrt Pξ * (G * V_r) * V_rᵀ := by
    rw [hreal.noiseEstError_eq_mul_dataRowProj, hΞ, ← hV_proj]
    simp only [Matrix.mul_assoc]
  refine ⟨herr, ?_⟩
  rw [herr, frobenius_norm_mul_transpose_of_orthonormal _ hV_orth]

/-- Finite-sample confidence guarantee for `TrajectoryDataset.noiseEstError` (Frobenius ball
form): when a random trajectory dataset `D ω` is almost surely a realization of `(A, B)` with
disturbance `D ω.Ξ0T = CFC.sqrt Pξ * G ω` and row-space projector `D_ref.dataRowProj`,
`(D ω).noiseEstError` lies in the reduced-rank Frobenius uncertainty ball with probability at
least `1 - δ`. -/
theorem finite_sample_noiseEstError_frobeniusBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n) (D_ref : TrajectoryDataset n m T)
    (hPE : D_ref.HasPEData) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {G : Ω → Matrix (Fin n) (Fin T) ℝ} (hG : HasLaw G (stdGaussianMatrix n T) P)
    {D : Ω → TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ}
    (hreal : ∀ᵐ ω ∂P, (D ω).IsRealizationOf A B)
    (hΞ : ∀ᵐ ω ∂P, (D ω).Ξ0T = CFC.sqrt Pξ * G ω)
    (hproj : ∀ᵐ ω ∂P, (D ω).dataRowProj = D_ref.dataRowProj)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (D ω).noiseEstError ∈ frobeniusBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)))} := by
  refine (finite_sample_uncertainty_set_frobeniusBall hn D_ref hPE hPξ hG hδ).trans ?_
  refine measure_mono_ae ?_
  filter_upwards [hreal, hΞ, hproj] with ω hω_real hω_Ξ hω_proj hmem
  rwa [hω_real.noiseEstError_eq_mul_dataRowProj, hω_Ξ, hω_proj]

/-- Finite-sample confidence guarantee for `TrajectoryDataset.noiseEstError` (spectral ball form).
-/
theorem finite_sample_noiseEstError_spectralBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n) (D_ref : TrajectoryDataset n m T)
    (hPE : D_ref.HasPEData) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {G : Ω → Matrix (Fin n) (Fin T) ℝ} (hG : HasLaw G (stdGaussianMatrix n T) P)
    {D : Ω → TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ}
    (hreal : ∀ᵐ ω ∂P, (D ω).IsRealizationOf A B)
    (hΞ : ∀ᵐ ω ∂P, (D ω).Ξ0T = CFC.sqrt Pξ * G ω)
    (hproj : ∀ᵐ ω ∂P, (D ω).dataRowProj = D_ref.dataRowProj)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (D ω).noiseEstError ∈ spectralBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * (m + n) : ℕ)).quantile (1 - δ)))} :=
  (finite_sample_noiseEstError_frobeniusBall hn D_ref hPE hPξ hG hreal hΞ hproj hδ).trans
    (measure_mono fun _ h ↦ frobeniusBall_subset_spectralBall _ h)

end Papers.arxiv_2408_02777
