module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2404_15359.AnalyticalLinearization

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Statistical Linearization and MSE Optimality

Formalization of statistical linearization with respect to a multivariate Gaussian distribution
`ProbabilityTheory.multivariateGaussian xhat P` on `EuclideanSpace ℝ nx` and its weighted/unweighted
mean-squared error (MSE) optimality theory, from Section II-B3 of Kullberg, Skoglund, Skog, and
Hendeby,
*Dynamically Iterated Filters: A unified framework for improved iterated filtering via smoothing*
(`arXiv:2404.15359`).

## Main declarations

* **Statistical linearization moments and parameters**:
  `Papers.arxiv_2404_15359.slMean`, `Papers.arxiv_2404_15359.slMean_def`,
  `Papers.arxiv_2404_15359.slMean_apply`,
  `Papers.arxiv_2404_15359.slCrossCov`, `Papers.arxiv_2404_15359.slCrossCov_def`,
  `Papers.arxiv_2404_15359.slCrossCov_apply`, `Papers.arxiv_2404_15359.slCrossCov_eq_integral`,
  `Papers.arxiv_2404_15359.slOutputCov`, `Papers.arxiv_2404_15359.slOutputCov_def`,
  `Papers.arxiv_2404_15359.slOutputCov_apply`, `Papers.arxiv_2404_15359.isSymm_slOutputCov`,
  `Papers.arxiv_2404_15359.isHermitian_slOutputCov`,
  `Papers.arxiv_2404_15359.slOutputCov_eq_integral`,
  `Papers.arxiv_2404_15359.posSemidef_slOutputCov`,
  `Papers.arxiv_2404_15359.slMatrix`, `Papers.arxiv_2404_15359.slMatrix_def`,
  `Papers.arxiv_2404_15359.slMatrix_apply`,
  `Papers.arxiv_2404_15359.slOffset`, `Papers.arxiv_2404_15359.slOffset_def`,
  `Papers.arxiv_2404_15359.slOffset_apply`,
  `Papers.arxiv_2404_15359.slErrorCov`, `Papers.arxiv_2404_15359.slErrorCov_def`,
  `Papers.arxiv_2404_15359.slErrorCov_apply`.
* **Residual structure, MSE optimality, and affine exactness**:
  `Papers.arxiv_2404_15359.integral_sl_residual_eq_zero`,
  `Papers.arxiv_2404_15359.slErrorCov_eq_residual_cov`,
  `Papers.arxiv_2404_15359.posSemidef_slErrorCov`,
  `Papers.arxiv_2404_15359.sl_weighted_mse_decomposition`,
  `Papers.arxiv_2404_15359.sl_mse_decomposition`,
  `Papers.arxiv_2404_15359.integral_norm_sq_sl_residual`,
  `Papers.arxiv_2404_15359.sl_mse_optimality`,
  `Papers.arxiv_2404_15359.sl_mse_unique_min`,
  `Papers.arxiv_2404_15359.sl_eq_of_affine`.

## Source correspondence

* `sections/linearization.tex`,
  : all definitions, residual properties, MSE decomposition,
  unique optimality, and affine exactness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder RealInnerProductSpace

section StatisticalLinearizationDefs

private lemma posSemidef_covMatrix_of_memLp {nx nz : Type*} [Fintype nz]
    {μ : Measure (EuclideanSpace ℝ nx)} [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} (hf : MemLp f 2 μ) :
    (Matrix.of fun i j : nz ↦ cov[fun x ↦ f x i, fun x ↦ f x j; μ]).PosSemidef := by
  have hsym : (Matrix.of fun i j : nz ↦ cov[fun x ↦ f x i, fun x ↦ f x j; μ]).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ covariance_comm _ _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
  have hcoord : ∀ i : nz, MemLp (fun x ↦ f x i) 2 μ := fun i ↦ hf.eval_piLp i
  have hquad : star v ⬝ᵥ
      ((Matrix.of fun i j : nz ↦ cov[fun x ↦ f x i, fun x ↦ f x j; μ]) *ᵥ v) =
      cov[fun x ↦ ∑ i, v i * f x i, fun x ↦ ∑ j, v j * f x j; μ] := by
    rw [covariance_fun_sum_fun_sum (fun i ↦ (hcoord i).const_mul (v i))
      (fun j ↦ (hcoord j).const_mul (v j))]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      covariance_const_mul_left, covariance_const_mul_right]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx]

/-- Output mean `z̄ = ∫ x, g x ∂(multivariateGaussian xhat P)` for statistical linearization. -/
noncomputable def slMean [Fintype nz]
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : EuclideanSpace ℝ nz :=
  ∫ x, g x ∂(multivariateGaussian xhat P)

/-- Definitional unfolding of `slMean`. -/
lemma slMean_def [Fintype nz]
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) :
    slMean g xhat P = ∫ x, g x ∂(multivariateGaussian xhat P) := rfl

/-- Coordinate `j` of `slMean g xhat P` when `g` is integrable under
`multivariateGaussian xhat P`. -/
lemma slMean_apply [Fintype nz]
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hg : Integrable g (multivariateGaussian xhat P)) (j : nz) :
    slMean g xhat P j = ∫ x, g x j ∂(multivariateGaussian xhat P) := by
  rw [slMean_def, eval_integral_piLp (fun k ↦ (integrable_piLp_iff.mp hg) k) j]

/-- Input-output cross-covariance matrix `Ψ` whose `(i, j)` entry is
`cov[fun x ↦ x i, fun x ↦ g x j; multivariateGaussian xhat P]`. -/
noncomputable def slCrossCov
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : Matrix nx nz ℝ :=
  fun i j ↦ cov[fun x ↦ x i, fun x ↦ g x j; multivariateGaussian xhat P]

/-- Definitional unfolding of `slCrossCov`. -/
lemma slCrossCov_def
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) :
    slCrossCov g xhat P =
      fun i j ↦ cov[fun x ↦ x i, fun x ↦ g x j; multivariateGaussian xhat P] := rfl

/-- Entry `(i, j)` of `slCrossCov g xhat P`. -/
@[simp, grind =]
lemma slCrossCov_apply
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) (i : nx) (j : nz) :
    slCrossCov g xhat P i j =
      cov[fun x ↦ x i, fun x ↦ g x j; multivariateGaussian xhat P] := rfl

/-- Integral representation of `slCrossCov g xhat P` when `g` is square-integrable under
`multivariateGaussian xhat P`. -/
theorem slCrossCov_eq_integral [Fintype nz]
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hg : MemLp g 2 (multivariateGaussian xhat P)) (i : nx) (j : nz) :
    slCrossCov g xhat P i j =
      ∫ x, (x i - xhat i) * (g x j - slMean g xhat P j) ∂(multivariateGaussian xhat P) := by
  rw [slCrossCov_apply, covariance]
  have hx : (multivariateGaussian xhat P)[fun x ↦ x i] = xhat i :=
    TauCeti.Probability.integral_eval_multivariateGaussian xhat P i
  have hz : (multivariateGaussian xhat P)[fun x ↦ g x j] = slMean g xhat P j :=
    (slMean_apply (hg.integrable one_le_two) j).symm
  simp_rw [hx, hz]

/-- Output covariance matrix `Φ` whose `(i, j)` entry is
`cov[fun x ↦ g x i, fun x ↦ g x j; multivariateGaussian xhat P]`. -/
noncomputable def slOutputCov
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : Matrix nz nz ℝ :=
  fun i j ↦ cov[fun x ↦ g x i, fun x ↦ g x j; multivariateGaussian xhat P]

/-- Definitional unfolding of `slOutputCov`. -/
lemma slOutputCov_def
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) :
    slOutputCov g xhat P =
      fun i j ↦ cov[fun x ↦ g x i, fun x ↦ g x j; multivariateGaussian xhat P] := rfl

/-- Entry `(i, j)` of `slOutputCov g xhat P`. -/
@[simp, grind =]
lemma slOutputCov_apply
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) (i j : nz) :
    slOutputCov g xhat P i j =
      cov[fun x ↦ g x i, fun x ↦ g x j; multivariateGaussian xhat P] := rfl

/-- Symmetry of the statistical linearization output covariance `slOutputCov g xhat P`. -/
theorem isSymm_slOutputCov
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : (slOutputCov g xhat P).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦
    covariance_comm (fun x ↦ g x j) (fun x ↦ g x i)

/-- Hermitian property of `slOutputCov g xhat P`. -/
theorem isHermitian_slOutputCov
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : (slOutputCov g xhat P).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_slOutputCov g xhat P)

/-- Integral representation of `slOutputCov g xhat P` when `g` is square-integrable under
`multivariateGaussian xhat P`. -/
theorem slOutputCov_eq_integral [Fintype nz]
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hg : MemLp g 2 (multivariateGaussian xhat P)) (i j : nz) :
    slOutputCov g xhat P i j =
      ∫ x, (g x i - slMean g xhat P i) * (g x j - slMean g xhat P j)
        ∂(multivariateGaussian xhat P) := by
  rw [slOutputCov_apply, covariance]
  have hi : (multivariateGaussian xhat P)[fun x ↦ g x i] = slMean g xhat P i :=
    (slMean_apply (hg.integrable one_le_two) i).symm
  have hj : (multivariateGaussian xhat P)[fun x ↦ g x j] = slMean g xhat P j :=
    (slMean_apply (hg.integrable one_le_two) j).symm
  simp_rw [hi, hj]

/-- Positive semidefiniteness of `slOutputCov g xhat P` when `g` is square-integrable under
`multivariateGaussian xhat P`. -/
theorem posSemidef_slOutputCov [Fintype nz]
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hg : MemLp g 2 (multivariateGaussian xhat P)) :
    (slOutputCov g xhat P).PosSemidef :=
  posSemidef_covMatrix_of_memLp hg

/-- Statistical linearization matrix `A = Ψᵀ P⁻¹`. -/
noncomputable def slMatrix
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : Matrix nz nx ℝ :=
  (slCrossCov g xhat P)ᵀ * P⁻¹

/-- Definitional unfolding of `slMatrix`. -/
lemma slMatrix_def
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) :
    slMatrix g xhat P = (slCrossCov g xhat P)ᵀ * P⁻¹ := rfl

/-- Entry `(i, j)` of `slMatrix g xhat P`. -/
@[simp, grind =]
lemma slMatrix_apply
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) (i : nz) (j : nx) :
    slMatrix g xhat P i j = ((slCrossCov g xhat P)ᵀ * P⁻¹) i j := rfl

/-- Statistical linearization affine offset `b = z̄ - A x̂`. -/
noncomputable def slOffset [Fintype nz]
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : EuclideanSpace ℝ nz :=
  slMean g xhat P - (slMatrix g xhat P).toEuclideanLin xhat

/-- Definitional unfolding of `slOffset`. -/
lemma slOffset_def [Fintype nz]
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) :
    slOffset g xhat P = slMean g xhat P - (slMatrix g xhat P).toEuclideanLin xhat := rfl

/-- Coordinate `i` of `slOffset g xhat P`. -/
@[simp, grind =]
lemma slOffset_apply [Fintype nz]
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) (i : nz) :
    slOffset g xhat P i = slMean g xhat P i - (slMatrix g xhat P).toEuclideanLin xhat i := rfl

/-- Statistical linearization error covariance `Ω = Φ - A P Aᵀ`. -/
noncomputable def slErrorCov
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) : Matrix nz nz ℝ :=
  slOutputCov g xhat P - slMatrix g xhat P * P * (slMatrix g xhat P)ᵀ

/-- Definitional unfolding of `slErrorCov`. -/
lemma slErrorCov_def
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) :
    slErrorCov g xhat P =
      slOutputCov g xhat P - slMatrix g xhat P * P * (slMatrix g xhat P)ᵀ := rfl

/-- Entry `(i, j)` of `slErrorCov g xhat P`. -/
@[simp, grind =]
lemma slErrorCov_apply
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    (P : Matrix nx nx ℝ) (i j : nz) :
    slErrorCov g xhat P i j =
      (slOutputCov g xhat P - slMatrix g xhat P * P * (slMatrix g xhat P)ᵀ) i j := rfl

end StatisticalLinearizationDefs

section StatisticalLinearizationTheory

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx]

private lemma slCrossCov_eq_mul_transpose_slMatrix
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz) (xhat : EuclideanSpace ℝ nx)
    {P : Matrix nx nx ℝ} (hP : P.PosDef) :
    P * (slMatrix g xhat P)ᵀ = slCrossCov g xhat P := by
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hPinv_sym : (P⁻¹)ᵀ = P⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.inv.isHermitian.eq
  rw [slMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, hPinv_sym,
    ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]

variable [Fintype nz]

private lemma memLp_affine {μ : Measure (EuclideanSpace ℝ nx)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix nz nx ℝ) (b : EuclideanSpace ℝ nz) :
    MemLp (fun x : EuclideanSpace ℝ nx ↦ A.toEuclideanLin x + b) 2 μ :=
  (hμ.continuousLinearMap_comp (𝕜 := ℝ)
    (LinearMap.toContinuousLinearMap A.toEuclideanLin)).add (memLp_const b)

private lemma memLp_sl_residual
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hg : MemLp g 2 (multivariateGaussian xhat P)) :
    MemLp (fun x ↦ g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)) 2
      (multivariateGaussian xhat P) :=
  hg.sub (memLp_affine IsGaussian.memLp_two_id (slMatrix g xhat P) (slOffset g xhat P))

/-- The statistical linearization residual `g x - (A x + b)` has zero mean under
`multivariateGaussian xhat P`. -/
theorem integral_sl_residual_eq_zero
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hg : MemLp g 2 (multivariateGaussian xhat P)) :
    ∫ x, (g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P))
      ∂(multivariateGaussian xhat P) = 0 := by
  set p := multivariateGaussian xhat P
  set A := slMatrix g xhat P
  have hA : Integrable (fun x ↦ A.toEuclideanLin x) p :=
    ((LinearMap.toContinuousLinearMap A.toEuclideanLin).comp_memLp'
      (IsGaussian.memLp_two_id (μ := p))).integrable one_le_two
  have hlin : ∫ x, A.toEuclideanLin x ∂p = A.toEuclideanLin xhat := by
    have hc := ContinuousLinearMap.integral_comp_comm
      (LinearMap.toContinuousLinearMap A.toEuclideanLin) (IsGaussian.integrable_id (μ := p))
    simpa [p, integral_id_multivariateGaussian] using hc
  have hAb : Integrable (fun x ↦ A.toEuclideanLin x + slOffset g xhat P) p :=
    hA.add (integrable_const _)
  rw [integral_sub (hg.integrable one_le_two) hAb,
    integral_add hA (integrable_const _), hlin, integral_const, probReal_univ, one_smul,
    ← slMean_def, slOffset_def]
  abel

private lemma cov_eval_sl_residual_eq_zero
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    (i : nx) (j : nz) :
    cov[fun x ↦ x i,
      fun x ↦ (g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)) j;
      multivariateGaussian xhat P] = 0 := by
  set p := multivariateGaussian xhat P
  set A := slMatrix g xhat P
  set b := slOffset g xhat P
  have hx : ∀ k : nx, MemLp (fun x : EuclideanSpace ℝ nx ↦ x k) 2 p :=
    fun k ↦ (IsGaussian.memLp_two_id (μ := p)).eval_piLp k
  have hgj : MemLp (fun x ↦ g x j) 2 p := hg.eval_piLp j
  have hAxj : MemLp (fun x ↦ A.toEuclideanLin x j) 2 p :=
    ((IsGaussian.memLp_two_id (μ := p)).continuousLinearMap_comp (𝕜 := ℝ)
      (LinearMap.toContinuousLinearMap A.toEuclideanLin)).eval_piLp j
  have hsub_int : Integrable (fun x ↦ g x j - A.toEuclideanLin x j) p :=
    (hgj.integrable one_le_two).sub (hAxj.integrable one_le_two)
  have hfun : (fun x ↦ (g x - (A.toEuclideanLin x + b)) j) =
      fun x ↦ (g x j - A.toEuclideanLin x j) - b j := by
    ext x
    simp [sub_sub]
  have hcov_Ax : cov[fun x ↦ x i, fun x ↦ A.toEuclideanLin x j; p] =
      (P * Aᵀ) i j := by
    have hsum : (fun x ↦ A.toEuclideanLin x j) = fun x ↦ ∑ k : nx, A j k * x k :=
      funext fun x ↦ toEuclideanLin_eval_eq_sum A x j
    rw [hsum, covariance_fun_sum_right (fun k ↦ (hx k).const_mul (A j k)) (hx i)]
    have hterm : ∀ k : nx, cov[fun x ↦ x i, fun x ↦ A j k * x k; p] = P i k * Aᵀ k j :=
      fun k ↦ by
        rw [covariance_const_mul_right, covariance_eval_multivariateGaussian hP.posSemidef i k,
          Matrix.transpose_apply, mul_comm]
    simp_rw [hterm]
    rfl
  rw [hfun, covariance_sub_const_right hsub_int (b j),
    covariance_fun_sub_right (hx i) hgj hAxj, hcov_Ax,
    slCrossCov_eq_mul_transpose_slMatrix g xhat hP, slCrossCov_apply, sub_self]

private lemma integral_sub_mul_sl_residual_eq_zero
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    (i : nx) (j : nz) :
    ∫ x, (x i - xhat i) *
        (g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)) j
      ∂(multivariateGaussian xhat P) = 0 := by
  set p := multivariateGaussian xhat P
  set r := fun x ↦ g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)
  have hcov : cov[fun x ↦ x i, fun x ↦ r x j; p] = 0 :=
    cov_eval_sl_residual_eq_zero hP hg i j
  have hx : p[fun x ↦ x i] = xhat i :=
    TauCeti.Probability.integral_eval_multivariateGaussian xhat P i
  have hr : p[fun x ↦ r x j] = 0 := by
    have hr_int := (memLp_sl_residual hg).integrable one_le_two
    have hrj := eval_integral_piLp (fun k ↦ (integrable_piLp_iff.mp hr_int) k) j
    rw [integral_sl_residual_eq_zero hg] at hrj
    exact hrj.symm
  rw [covariance, hx, hr] at hcov
  simpa only [sub_zero, r] using hcov

/-- The error covariance matrix `slErrorCov g xhat P` equals the coordinate covariance matrix of
the statistical linearization residual `g x - (A x + b)` under `multivariateGaussian xhat P`. -/
theorem slErrorCov_eq_residual_cov
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P)) :
    slErrorCov g xhat P = fun i j ↦
      cov[fun x ↦ (g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)) i,
        fun x ↦ (g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)) j;
        multivariateGaussian xhat P] := by
  set p := multivariateGaussian xhat P
  set A := slMatrix g xhat P
  set b := slOffset g xhat P
  have hx : ∀ k : nx, MemLp (fun x : EuclideanSpace ℝ nx ↦ x k) 2 p :=
    fun k ↦ (IsGaussian.memLp_two_id (μ := p)).eval_piLp k
  have hg_eval : ∀ k : nz, MemLp (fun x ↦ g x k) 2 p := fun k ↦ hg.eval_piLp k
  have hAx : ∀ k : nz, MemLp (fun x ↦ A.toEuclideanLin x k) 2 p := fun k ↦
    ((IsGaussian.memLp_two_id (μ := p)).continuousLinearMap_comp (𝕜 := ℝ)
      (LinearMap.toContinuousLinearMap A.toEuclideanLin)).eval_piLp k
  have hsub_int : ∀ k : nz, Integrable (fun x ↦ g x k - A.toEuclideanLin x k) p := fun k ↦
    ((hg_eval k).integrable one_le_two).sub ((hAx k).integrable one_le_two)
  have hΨ : P * Aᵀ = slCrossCov g xhat P := slCrossCov_eq_mul_transpose_slMatrix g xhat hP
  have hPt : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hΨt : A * P = (slCrossCov g xhat P)ᵀ := by
    have h := congrArg Matrix.transpose hΨ
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hPt] using h
  ext i j
  have hshift_l : (fun x ↦ (g x - (A.toEuclideanLin x + b)) i) =
      fun x ↦ (g x i - A.toEuclideanLin x i) - b i := by
    ext x; simp [sub_sub]
  have hshift_r : (fun x ↦ (g x - (A.toEuclideanLin x + b)) j) =
      fun x ↦ (g x j - A.toEuclideanLin x j) - b j := by
    ext x; simp [sub_sub]
  rw [hshift_l, hshift_r, covariance_sub_const_left (hsub_int i) (b i),
    covariance_sub_const_right (hsub_int j) (b j),
    covariance_fun_sub_fun_sub (hg_eval i) (hAx i) (hg_eval j) (hAx j)]
  have h1 : cov[fun x ↦ g x i, fun x ↦ A.toEuclideanLin x j; p] = (A * P * Aᵀ) i j := by
    have hsum : (fun x ↦ A.toEuclideanLin x j) = fun x ↦ ∑ k : nx, A j k * x k :=
      funext fun x ↦ toEuclideanLin_eval_eq_sum A x j
    rw [hsum, covariance_fun_sum_right (fun k ↦ (hx k).const_mul (A j k)) (hg_eval i)]
    have hterm : ∀ k : nx, cov[fun x ↦ g x i, fun x ↦ A j k * x k; p] =
        slCrossCov g xhat P k i * Aᵀ k j := fun k ↦ by
      rw [covariance_const_mul_right, covariance_comm, ← slCrossCov_apply,
        Matrix.transpose_apply, mul_comm]
    simp_rw [hterm]
    calc ∑ k : nx, slCrossCov g xhat P k i * Aᵀ k j
        = ∑ k : nx, (slCrossCov g xhat P)ᵀ i k * Aᵀ k j := rfl
      _ = ((slCrossCov g xhat P)ᵀ * Aᵀ) i j := (Matrix.mul_apply).symm
      _ = (A * P * Aᵀ) i j := by rw [← hΨt]
  have h2 : cov[fun x ↦ A.toEuclideanLin x i, fun x ↦ g x j; p] = (A * P * Aᵀ) i j := by
    have hsum : (fun x ↦ A.toEuclideanLin x i) = fun x ↦ ∑ k : nx, A i k * x k :=
      funext fun x ↦ toEuclideanLin_eval_eq_sum A x i
    rw [hsum, covariance_fun_sum_left (fun k ↦ (hx k).const_mul (A i k)) (hg_eval j)]
    have hterm : ∀ k : nx, cov[fun x ↦ A i k * x k, fun x ↦ g x j; p] =
        A i k * slCrossCov g xhat P k j := fun k ↦ by
      rw [covariance_const_mul_left, ← slCrossCov_apply]
    simp_rw [hterm]
    calc ∑ k : nx, A i k * slCrossCov g xhat P k j
        = (A * slCrossCov g xhat P) i j := (Matrix.mul_apply).symm
      _ = (A * (P * Aᵀ)) i j := by rw [hΨ]
      _ = (A * P * Aᵀ) i j := by rw [Matrix.mul_assoc]
  have h3 : cov[fun x ↦ A.toEuclideanLin x i, fun x ↦ A.toEuclideanLin x j; p] =
      (A * P * Aᵀ) i j := by
    have hsum_i : (fun x ↦ A.toEuclideanLin x i) = fun x ↦ ∑ k : nx, A i k * x k :=
      funext fun x ↦ toEuclideanLin_eval_eq_sum A x i
    have hsum_j : (fun x ↦ A.toEuclideanLin x j) = fun x ↦ ∑ l : nx, A j l * x l :=
      funext fun x ↦ toEuclideanLin_eval_eq_sum A x j
    rw [hsum_i, hsum_j, covariance_fun_sum_fun_sum (fun k ↦ (hx k).const_mul (A i k))
      (fun l ↦ (hx l).const_mul (A j l))]
    have hterm : ∀ k l : nx, cov[fun x ↦ A i k * x k, fun x ↦ A j l * x l; p] =
        A i k * P k l * Aᵀ l j := fun k l ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_eval_multivariateGaussian hP.posSemidef, Matrix.transpose_apply]
      ring
    simp_rw [hterm]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [← slOutputCov_apply, h1, h2, h3, slErrorCov_apply, Matrix.sub_apply]
  ring

/-- Positive semidefiniteness of `slErrorCov g xhat P` for `P.PosDef` and `MemLp g 2 p`. -/
theorem posSemidef_slErrorCov
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P)) :
    (slErrorCov g xhat P).PosSemidef := by
  rw [slErrorCov_eq_residual_cov hP hg]
  exact posSemidef_covMatrix_of_memLp (memLp_sl_residual hg)

private lemma integral_inner_toEuclideanLin_sl_residual [DecidableEq nz]
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    (B : Matrix nz nz ℝ) :
    ∫ x, ⟪g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P),
        B.toEuclideanLin (g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P))⟫
      ∂(multivariateGaussian xhat P) =
      (B * slErrorCov g xhat P).trace := by
  set p := multivariateGaussian xhat P
  set r := fun x ↦ g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)
  have hr_mem : MemLp r 2 p := memLp_sl_residual hg
  have hr_eval : ∀ k : nz, MemLp (fun x ↦ r x k) 2 p := fun k ↦ hr_mem.eval_piLp k
  have hr0 : ∀ k : nz, p[fun x ↦ r x k] = 0 := fun k ↦ by
    have hr_int := hr_mem.integrable one_le_two
    have hrk := eval_integral_piLp (fun l ↦ (integrable_piLp_iff.mp hr_int) l) k
    rw [integral_sl_residual_eq_zero hg] at hrk
    exact hrk.symm
  have hcov_int : ∀ i j : nz, ∫ x, r x i * r x j ∂p = slErrorCov g xhat P i j := fun i j ↦ by
    have hcov : cov[fun x ↦ r x i, fun x ↦ r x j; p] = slErrorCov g xhat P i j :=
      (congrFun (congrFun (slErrorCov_eq_residual_cov hP hg) i) j).symm
    rw [covariance, hr0 i, hr0 j] at hcov
    simpa only [sub_zero] using hcov
  have hint : ∀ i j : nz, Integrable (fun x ↦ B i j * (r x i * r x j)) p := fun i j ↦
    ((hr_eval i).integrable_mul (hr_eval j)).const_mul (B i j)
  have hpt : (fun x ↦ ⟪r x, B.toEuclideanLin (r x)⟫) =
      fun x ↦ ∑ i : nz, ∑ j : nz, B i j * (r x i * r x j) := by
    ext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, toEuclideanLin_eval_eq_sum B (r x) i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym_err : slErrorCov g xhat P j i = slErrorCov g xhat P i j := by
    have h := (posSemidef_slErrorCov hP hg).isHermitian.apply i j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  rw [integral_const_mul, hcov_int i j, hsym_err]

private lemma integral_inner_sl_residual_toEuclideanLin_sub
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    (M : Matrix nz nx ℝ) :
    ∫ x, ⟪g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P),
        M.toEuclideanLin (x - xhat)⟫ ∂(multivariateGaussian xhat P) = 0 := by
  set p := multivariateGaussian xhat P
  set r := fun x ↦ g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)
  have hx_sub : ∀ i : nx, MemLp (fun x : EuclideanSpace ℝ nx ↦ x i - xhat i) 2 p :=
    fun i ↦ ((IsGaussian.memLp_two_id (μ := p)).eval_piLp i).sub (memLp_const _)
  have hr_eval : ∀ j : nz, MemLp (fun x ↦ r x j) 2 p :=
    fun j ↦ (memLp_sl_residual hg).eval_piLp j
  have hint : ∀ (j : nz) (i : nx), Integrable (fun x ↦ M j i * ((x i - xhat i) * r x j)) p :=
    fun j i ↦ ((hx_sub i).integrable_mul (hr_eval j)).const_mul (M j i)
  have hpt : (fun x ↦ ⟪r x, M.toEuclideanLin (x - xhat)⟫) =
      fun x ↦ ∑ j : nz, ∑ i : nx, M j i * ((x i - xhat i) * r x j) := by
    ext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (M.toEuclideanLin (x - xhat)).ofLp j * r x j =
      ∑ i : nx, M j i * ((x i - xhat i) * r x j)
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change M j i * (x i - xhat i) * r x j = M j i * ((x i - xhat i) * r x j)
    ring
  rw [hpt, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦ hint j i]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint j i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_sub_mul_sl_residual_eq_zero hP hg i j, mul_zero]

/-- **Weighted MSE decomposition** of an arbitrary affine approximation `A' x + b'` relative to
statistical linearization `(slMatrix g xhat P, slOffset g xhat P)` under symmetric weight `B`. -/
theorem sl_weighted_mse_decomposition [DecidableEq nz]
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    {B : Matrix nz nz ℝ} (hB : B.IsHermitian)
    (A' : Matrix nz nx ℝ) (b' : EuclideanSpace ℝ nz) :
    ∫ x, ⟪g x - (A'.toEuclideanLin x + b'),
        B.toEuclideanLin (g x - (A'.toEuclideanLin x + b'))⟫
      ∂(multivariateGaussian xhat P) =
      (B * slErrorCov g xhat P).trace +
        ⟪slMean g xhat P - (A'.toEuclideanLin xhat + b'),
          B.toEuclideanLin (slMean g xhat P - (A'.toEuclideanLin xhat + b'))⟫ +
        (B * ((A' - slMatrix g xhat P) * P * (A' - slMatrix g xhat P)ᵀ)).trace := by
  set p := multivariateGaussian xhat P
  set A := slMatrix g xhat P
  set b := slOffset g xhat P
  set r : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz := fun x ↦ g x - (A.toEuclideanLin x + b)
  set v : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz :=
    fun x ↦ (A - A').toEuclideanLin (x - xhat)
  set c : EuclideanSpace ℝ nz := slMean g xhat P - (A'.toEuclideanLin xhat + b')
  have hsym : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hr_mem : MemLp r 2 p := memLp_sl_residual hg
  have hv_mem : MemLp v 2 p :=
    ((IsGaussian.memLp_two_id (μ := p)).sub (memLp_const xhat)).continuousLinearMap_comp (𝕜 := ℝ)
      (LinearMap.toContinuousLinearMap (A - A').toEuclideanLin)
  let hB_clm : EuclideanSpace ℝ nz →L[ℝ] EuclideanSpace ℝ nz :=
    LinearMap.toContinuousLinearMap B.toEuclideanLin
  have hBr_mem : MemLp (fun x ↦ B.toEuclideanLin (r x)) 2 p :=
    hr_mem.continuousLinearMap_comp (𝕜 := ℝ) hB_clm
  have hBv_mem : MemLp (fun x ↦ B.toEuclideanLin (v x)) 2 p :=
    hv_mem.continuousLinearMap_comp (𝕜 := ℝ) hB_clm
  have hrr_int : Integrable (fun x ↦ ⟪r x, B.toEuclideanLin (r x)⟫) p :=
    hr_mem.integrable_inner hBr_mem
  have hvv_int : Integrable (fun x ↦ ⟪v x, B.toEuclideanLin (v x)⟫) p :=
    hv_mem.integrable_inner hBv_mem
  have hrv_int : Integrable (fun x ↦ (2 : ℝ) * ⟪r x, B.toEuclideanLin (v x)⟫) p :=
    (hr_mem.integrable_inner hBv_mem).const_mul (2 : ℝ)
  have hrc_int : Integrable (fun x ↦ (2 : ℝ) * ⟪r x, B.toEuclideanLin c⟫) p :=
    ((hr_mem.integrable one_le_two).inner_const (B.toEuclideanLin c)).const_mul (2 : ℝ)
  have hvc_int : Integrable (fun x ↦ (2 : ℝ) * ⟪v x, B.toEuclideanLin c⟫) p :=
    ((hv_mem.integrable one_le_two).inner_const (B.toEuclideanLin c)).const_mul (2 : ℝ)
  have hpt_split : ∀ x : EuclideanSpace ℝ nx,
      g x - (A'.toEuclideanLin x + b') = r x + v x + c := fun x ↦ by
    have hA_sub : (A - A').toEuclideanLin (x - xhat) =
        A.toEuclideanLin x - A.toEuclideanLin xhat -
          (A'.toEuclideanLin x - A'.toEuclideanLin xhat) := by
      rw [map_sub (Matrix.toEuclideanLin (𝕜 := ℝ) (m := nz) (n := nx)) A A',
        LinearMap.sub_apply, map_sub, map_sub]
    dsimp only [r, v, c, b]
    rw [slOffset_def, hA_sub]
    abel
  have hpt : ∀ x : EuclideanSpace ℝ nx,
      ⟪g x - (A'.toEuclideanLin x + b'),
          B.toEuclideanLin (g x - (A'.toEuclideanLin x + b'))⟫ =
        ((((⟪r x, B.toEuclideanLin (r x)⟫ + ⟪v x, B.toEuclideanLin (v x)⟫) +
            ⟪c, B.toEuclideanLin c⟫) +
          (2 : ℝ) * ⟪r x, B.toEuclideanLin (v x)⟫) +
          (2 : ℝ) * ⟪r x, B.toEuclideanLin c⟫) +
          (2 : ℝ) * ⟪v x, B.toEuclideanLin c⟫ := fun x ↦ by
    rw [hpt_split x]
    have h1 : ⟪v x, B.toEuclideanLin (r x)⟫ = ⟪r x, B.toEuclideanLin (v x)⟫ :=
      (real_inner_comm _ _).trans (hsym (r x) (v x))
    have h2 : ⟪c, B.toEuclideanLin (r x)⟫ = ⟪r x, B.toEuclideanLin c⟫ :=
      (real_inner_comm _ _).trans (hsym (r x) c)
    have h3 : ⟪c, B.toEuclideanLin (v x)⟫ = ⟪v x, B.toEuclideanLin c⟫ :=
      (real_inner_comm _ _).trans (hsym (v x) c)
    simp only [map_add, inner_add_left, inner_add_right, h1, h2, h3]
    ring
  have hrr_eq : ∫ x, ⟪r x, B.toEuclideanLin (r x)⟫ ∂p = (B * slErrorCov g xhat P).trace :=
    integral_inner_toEuclideanLin_sl_residual hP hg B
  have hrv_eq : ∫ x, ⟪r x, B.toEuclideanLin (v x)⟫ ∂p = 0 := by
    have hBv : ∀ x, B.toEuclideanLin (v x) = (B * (A - A')).toEuclideanLin (x - xhat) :=
      fun x ↦ by
        dsimp only [v]
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    simp_rw [hBv]
    exact integral_inner_sl_residual_toEuclideanLin_sub hP hg (B * (A - A'))
  have hrc_eq : ∫ x, ⟪r x, B.toEuclideanLin c⟫ ∂p = 0 := by
    rw [integral_inner_left (hr_mem.integrable one_le_two) (B.toEuclideanLin c),
      integral_sl_residual_eq_zero hg, inner_zero_left]
  have hvc_eq : ∫ x, ⟪v x, B.toEuclideanLin c⟫ ∂p = 0 := by
    have hv0 : ∫ x, v x ∂p = 0 := by
      have hid : Integrable (fun x : EuclideanSpace ℝ nx ↦ x) p := IsGaussian.integrable_id
      have hsub : Integrable (fun x : EuclideanSpace ℝ nx ↦ x - xhat) p :=
        hid.sub (integrable_const xhat)
      have hc := ContinuousLinearMap.integral_comp_comm
        (LinearMap.toContinuousLinearMap (A - A').toEuclideanLin) hsub
      have h0 : ∫ x, x - xhat ∂p = 0 := by
        rw [integral_sub hid (integrable_const xhat), integral_id_multivariateGaussian,
          integral_const, probReal_univ, one_smul, sub_self]
      change ∫ x, (LinearMap.toContinuousLinearMap (A - A').toEuclideanLin) (x - xhat) ∂p = 0
      rw [hc, h0, map_zero]
    rw [integral_inner_left (hv_mem.integrable one_le_two) (B.toEuclideanLin c), hv0,
      inner_zero_left]
  have hvv_eq : ∫ x, ⟪v x, B.toEuclideanLin (v x)⟫ ∂p =
      (B * ((A' - A) * P * (A' - A)ᵀ)).trace := by
    set D := A' - A
    have hneg : A - A' = -D := (neg_sub A' A).symm
    have hpt_v : (fun x ↦ ⟪v x, B.toEuclideanLin (v x)⟫) =
        fun x ↦ ⟪(Dᵀ * B * D).toEuclideanLin (x - xhat), x - xhat⟫ := by
      ext x
      have hv_eq : v x = -(D.toEuclideanLin (x - xhat)) := by
        dsimp only [v]
        rw [hneg, map_neg, LinearMap.neg_apply]
      rw [hv_eq, map_neg, inner_neg_left, inner_neg_right, neg_neg,
        ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_comm]
      simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hpt_v]
    have hint_cov := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      p IsGaussian.memLp_two_id (Dᵀ * B * D)
    rw [integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian xhat hP.posSemidef] at hint_cov
    rw [hint_cov, Matrix.mul_assoc Dᵀ B D, Matrix.mul_assoc Dᵀ (B * D) P,
      Matrix.trace_mul_comm Dᵀ (B * D * P)]
    simp only [Matrix.mul_assoc]
  have hc_int : Integrable (fun _ : EuclideanSpace ℝ nx ↦ ⟪c, B.toEuclideanLin c⟫) p :=
    integrable_const _
  have hint12 : Integrable (fun x ↦
      ⟪r x, B.toEuclideanLin (r x)⟫ + ⟪v x, B.toEuclideanLin (v x)⟫) p := hrr_int.add hvv_int
  have hint123 : Integrable (fun x ↦
      (⟪r x, B.toEuclideanLin (r x)⟫ + ⟪v x, B.toEuclideanLin (v x)⟫) +
        ⟪c, B.toEuclideanLin c⟫) p := hint12.add hc_int
  have hint1234 : Integrable (fun x ↦
      ((⟪r x, B.toEuclideanLin (r x)⟫ + ⟪v x, B.toEuclideanLin (v x)⟫) +
        ⟪c, B.toEuclideanLin c⟫) + (2 : ℝ) * ⟪r x, B.toEuclideanLin (v x)⟫) p :=
    hint123.add hrv_int
  have hint12345 : Integrable (fun x ↦
      (((⟪r x, B.toEuclideanLin (r x)⟫ + ⟪v x, B.toEuclideanLin (v x)⟫) +
        ⟪c, B.toEuclideanLin c⟫) + (2 : ℝ) * ⟪r x, B.toEuclideanLin (v x)⟫) +
        (2 : ℝ) * ⟪r x, B.toEuclideanLin c⟫) p := hint1234.add hrc_int
  rw [integral_congr_ae (.of_forall hpt),
    integral_add hint12345 hvc_int, integral_add hint1234 hrc_int,
    integral_add hint123 hrv_int, integral_add hint12 hc_int, integral_add hrr_int hvv_int,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hrr_eq, hvv_eq, hrv_eq, hrc_eq, hvc_eq, integral_const, probReal_univ, one_smul]
  ring

/-- **Exact MSE decomposition** of an arbitrary affine approximation `A' x + b'` relative to
statistical linearization `(slMatrix g xhat P, slOffset g xhat P)` when `P.PosDef` and
`MemLp g 2 (multivariateGaussian xhat P)`. -/
theorem sl_mse_decomposition
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    (A' : Matrix nz nx ℝ) (b' : EuclideanSpace ℝ nz) :
    ∫ x, ‖g x - (A'.toEuclideanLin x + b')‖ ^ 2 ∂(multivariateGaussian xhat P) =
      (slErrorCov g xhat P).trace +
        ‖slMean g xhat P - (A'.toEuclideanLin xhat + b')‖ ^ 2 +
        ((A' - slMatrix g xhat P) * P * (A' - slMatrix g xhat P)ᵀ).trace := by
  classical
  have h := sl_weighted_mse_decomposition hP hg (B := (1 : Matrix nz nz ℝ))
    Matrix.isHermitian_one A' b'
  simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, real_inner_self_eq_norm_sq,
    Matrix.one_mul] using h

/-- The minimum mean-squared error achieved by statistical linearization equals
`(slErrorCov g xhat P).trace`. -/
theorem integral_norm_sq_sl_residual
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P)) :
    ∫ x, ‖g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)‖ ^ 2
      ∂(multivariateGaussian xhat P) = (slErrorCov g xhat P).trace := by
  rw [sl_mse_decomposition hP hg (slMatrix g xhat P) (slOffset g xhat P)]
  have h0 : slMean g xhat P -
      ((slMatrix g xhat P).toEuclideanLin xhat + slOffset g xhat P) = 0 := by
    rw [slOffset_def]; abel
  simp [h0]

/-- **Global MSE optimality** of statistical linearization among all affine maps `x ↦ A' x + b'`
when `P.PosDef` and `MemLp g 2 (multivariateGaussian xhat P)`. -/
theorem sl_mse_optimality
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    (A' : Matrix nz nx ℝ) (b' : EuclideanSpace ℝ nz) :
    ∫ x, ‖g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)‖ ^ 2
        ∂(multivariateGaussian xhat P) ≤
      ∫ x, ‖g x - (A'.toEuclideanLin x + b')‖ ^ 2 ∂(multivariateGaussian xhat P) := by
  rw [integral_norm_sq_sl_residual hP hg, sl_mse_decomposition hP hg A' b']
  have hnorm : 0 ≤ ‖slMean g xhat P - (A'.toEuclideanLin xhat + b')‖ ^ 2 := sq_nonneg _
  have htr : 0 ≤ ((A' - slMatrix g xhat P) * P * (A' - slMatrix g xhat P)ᵀ).trace := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hP.posSemidef.mul_mul_conjTranspose_same (A' - slMatrix g xhat P)).trace_nonneg
  linarith

omit [DecidableEq nx] in
private lemma eq_zero_of_mul_posDef_mul_transpose_trace_eq_zero
    {P : Matrix nx nx ℝ} (hP : P.PosDef) {D : Matrix nz nx ℝ}
    (htr : (D * P * Dᵀ).trace = 0) : D = 0 := by
  have hpsd : (D * P * Dᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.mul_mul_conjTranspose_same D
  have hmat0 : D * P * Dᵀ = 0 := hpsd.trace_eq_zero_iff.mp htr
  ext i j
  have hdiag : (D * P * Dᵀ) i i = 0 := by rw [hmat0]; rfl
  have hrow_quad : star (D i) ⬝ᵥ (P *ᵥ D i) = 0 := by
    rw [← hdiag]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  by_contra hij
  have hrow_ne : D i ≠ 0 := fun h0 ↦ hij (congrFun h0 j)
  linarith [hP.dotProduct_mulVec_pos hrow_ne, hrow_quad]

/-- **Unique global MSE optimality** of statistical linearization: an affine approximation
`A' x + b'` achieves the minimum MSE if and only if `A' = slMatrix g xhat P` and
`b' = slOffset g xhat P`. -/
theorem sl_mse_unique_min
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    (A' : Matrix nz nx ℝ) (b' : EuclideanSpace ℝ nz) :
    ∫ x, ‖g x - (A'.toEuclideanLin x + b')‖ ^ 2 ∂(multivariateGaussian xhat P) =
        ∫ x, ‖g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)‖ ^ 2
          ∂(multivariateGaussian xhat P) ↔
      A' = slMatrix g xhat P ∧ b' = slOffset g xhat P := by
  refine ⟨fun heq ↦ ?_, fun ⟨hA, hb⟩ ↦ by rw [hA, hb]⟩
  rw [sl_mse_decomposition hP hg A' b', integral_norm_sq_sl_residual hP hg] at heq
  have hnorm_nn : 0 ≤ ‖slMean g xhat P - (A'.toEuclideanLin xhat + b')‖ ^ 2 := sq_nonneg _
  have htr_nn : 0 ≤ ((A' - slMatrix g xhat P) * P * (A' - slMatrix g xhat P)ᵀ).trace := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hP.posSemidef.mul_mul_conjTranspose_same (A' - slMatrix g xhat P)).trace_nonneg
  have hnorm0 : ‖slMean g xhat P - (A'.toEuclideanLin xhat + b')‖ ^ 2 = 0 := by linarith
  have htr0 : ((A' - slMatrix g xhat P) * P * (A' - slMatrix g xhat P)ᵀ).trace = 0 := by linarith
  have hA : A' = slMatrix g xhat P :=
    sub_eq_zero.mp (eq_zero_of_mul_posDef_mul_transpose_trace_eq_zero hP htr0)
  have hvec0 : slMean g xhat P - (A'.toEuclideanLin xhat + b') = 0 := by
    rwa [sq_eq_zero_iff, norm_eq_zero] at hnorm0
  have hb : b' = slOffset g xhat P := by
    rw [slOffset_def, ← hA]
    exact eq_sub_of_add_eq' (sub_eq_zero.mp hvec0).symm
  exact ⟨hA, hb⟩

/-- **Affine exactness of statistical linearization**: when `g x = A₀.toEuclideanLin x + b₀` is
affine and `P.PosDef`, statistical linearization recovers `slMatrix g xhat P = A₀`,
`slOffset g xhat P = b₀`, and `slErrorCov g xhat P = 0`. -/
theorem sl_eq_of_affine
    (A₀ : Matrix nz nx ℝ) (b₀ : EuclideanSpace ℝ nz)
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz}
    (hg_eq : ∀ x, g x = A₀.toEuclideanLin x + b₀)
    (xhat : EuclideanSpace ℝ nx) {P : Matrix nx nx ℝ} (hP : P.PosDef) :
    slMatrix g xhat P = A₀ ∧ slOffset g xhat P = b₀ ∧ slErrorCov g xhat P = 0 := by
  have hg_fun : g = fun x ↦ A₀.toEuclideanLin x + b₀ := funext hg_eq
  have hg_mem : MemLp g 2 (multivariateGaussian xhat P) := by
    rw [hg_fun]
    exact memLp_affine IsGaussian.memLp_two_id A₀ b₀
  have hmse0 : ∫ x, ‖g x - (A₀.toEuclideanLin x + b₀)‖ ^ 2
      ∂(multivariateGaussian xhat P) = 0 := by
    simp [hg_eq]
  have hopt_le := sl_mse_optimality hP hg_mem A₀ b₀
  have hnn : 0 ≤ ∫ x, ‖g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)‖ ^ 2
      ∂(multivariateGaussian xhat P) := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hmse0] at hopt_le
  have hmin_eq : ∫ x, ‖g x - (A₀.toEuclideanLin x + b₀)‖ ^ 2 ∂(multivariateGaussian xhat P) =
      ∫ x, ‖g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)‖ ^ 2
        ∂(multivariateGaussian xhat P) := by
    linarith
  obtain ⟨hA, hb⟩ := (sl_mse_unique_min hP hg_mem A₀ b₀).mp hmin_eq
  refine ⟨hA.symm, hb.symm, ?_⟩
  rw [slErrorCov_eq_residual_cov hP hg_mem]
  ext i j
  simp [hg_eq, hA.symm, hb.symm]

end StatisticalLinearizationTheory

end Papers.arxiv_2404_15359
