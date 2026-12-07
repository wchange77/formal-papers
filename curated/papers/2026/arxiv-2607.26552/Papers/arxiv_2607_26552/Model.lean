module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoji Toyota and Yuto Miyatake, "Bayesian
   Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering",
   arXiv:2607.26552v1
   (2026-07-29), https://arxiv.org/abs/2607.26552v1. Original paper copyright (c) 2026 the
   author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26552.WoodburyBayes
public import TauCeti.Dynamics.Flow.OfLipschitz

import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# State-Space Formulation of Discretization Error Mean Inference

Formalization of Sections 2.1–2.3 of Shoji Toyota and Yuto Miyatake, *Bayesian Inference of
Discretization Error Means in ODEs via Ensemble Kalman Filtering* (`arXiv:2607.26552v1`), covering:
- Section 2.1 (Problem Setting): exact solutions of autonomous ODEs (`IsExactODESolution`),
  globally Lipschitz flows via `TauCeti.flowOfLipschitz`, full row rank observation matrices
  (`IsFullRowRank`), and positive definiteness of `H * errCov * Hᵀ`;
- Section 2.2 (Discretization Error Mean): the observation covariance
  `discretizationObsCov H errCov Γ = H * errCov * Hᵀ + Γ`, equivalence of the discretization-error
  law `X - xNum ~ N(μ, errCov)` and state law `X ~ N(xNum + μ, errCov)`, linear-Gaussian
  observation law `H X + ε`, and Gaussian likelihood density `discretizationLikelihoodPDF` with
  `HasPDF` and `MeasureTheory.pdf` bridges;
- Section 2.3 (State-Space Model Interpretation): reduction to the linear-Gaussian observation
  process `H μ + ε_red`, joint observation likelihood product `jointObsLikelihoodProd`, Markov
  prior joint density `markovPriorJointDensity`, unnormalized joint posterior density
  `unnormPosteriorJointDensity`, sequential step factorizations, single-step Gaussian Bayesian
  density factorization and conditional distribution bridge via
  `condDistrib_linearGaussianObs_ae_eq`, and a non-degenerate coupled finite-dimensional witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_26552`:

- Section 2.1:
  - `IsExactODESolution`, `isExactODESolution_def`, `isExactODESolution_iff`,
    `isExactODESolution_flowOfLipschitz`, `eq_flowOfLipschitz_of_isExactODESolution`.
  - `IsFullRowRank`, `isFullRowRank_def`, `isFullRowRank_iff`,
    `vecMul_injective_of_isFullRowRank`, `posDef_mul_mul_transpose_of_isFullRowRank`,
    `isFullRowRank_of_det_ne_zero`.
- Section 2.2:
  - `discretizationObsCov`, `discretizationObsCov_def`, `discretizationObsCov_apply`,
    `discretizationObsCov_eq_kalmanInnovCov`, `posSemidef_discretizationObsCov`,
    `posDef_discretizationObsCov`, `posDef_discretizationObsCov_of_isFullRowRank`.
  - `hasLaw_sub_const_multivariateGaussian_iff`, `hasLaw_discretizationObs`.
  - `discretizationLikelihoodPDF`, `discretizationLikelihoodPDF_def`,
    `discretizationLikelihoodPDF_apply`, `discretizationLikelihoodPDF_nonneg`,
    `discretizationLikelihoodPDF_pos`, `measurable_discretizationLikelihoodPDF`,
    `hasPDF_discretizationObs`, `pdf_discretizationObs_eq`.
- Section 2.3:
  - `hasLaw_reducedObs_eq_discretizationObs`, `hasLaw_reducedNoise_of_error_add_obsNoise`.
  - `jointObsLikelihoodProd`, `jointObsLikelihoodProd_def`, `jointObsLikelihoodProd_apply`,
    `jointObsLikelihoodProd_zero`, `jointObsLikelihoodProd_succ`,
    `jointObsLikelihoodProd_nonneg`, `jointObsLikelihoodProd_pos`.
  - `markovPriorJointDensity`, `markovPriorJointDensity_def`, `markovPriorJointDensity_apply`,
    `markovPriorJointDensity_zero`, `markovPriorJointDensity_succ`,
    `markovPriorJointDensity_nonneg`, `markovPriorJointDensity_pos`.
  - `unnormPosteriorJointDensity`, `unnormPosteriorJointDensity_def`,
    `unnormPosteriorJointDensity_apply`, `unnormPosteriorJointDensity_zero`,
    `unnormPosteriorJointDensity_succ`, `unnormPosteriorJointDensity_nonneg`,
    `unnormPosteriorJointDensity_pos`.
  - `gaussianBayesMean_discretizationObs`, `hasLaw_reducedObs_of_gaussianPrior`,
    `discretizationLikelihoodPDF_mul_gaussianPrior_eq`,
    `hasLaw_cond_discretizationErrorMean_of_gaussianPrior`,
    `exists_nondegenerate_discretizationObsModel`.

## Source correspondence

- Section 1 & Section 2.1, Eq. (1): `IsExactODESolution`, `isExactODESolution_flowOfLipschitz`,
  `eq_flowOfLipschitz_of_isExactODESolution`.
- Section 2.1, Eq. (2): `IsFullRowRank`, `posDef_mul_mul_transpose_of_isFullRowRank`,
  `isFullRowRank_of_det_ne_zero`, `hasLaw_discretizationObs`.
- Section 2.2, Eqs. (3)–(4): `hasLaw_sub_const_multivariateGaussian_iff`.
- Section 2.2, Eq. (5): `discretizationObsCov`, `discretizationLikelihoodPDF`,
  `hasPDF_discretizationObs`, `pdf_discretizationObs_eq`, `jointObsLikelihoodProd`.
- Section 2.3, Eqs. (7)–(8): `markovPriorJointDensity`, `unnormPosteriorJointDensity`.
- Section 2.3, Eq. (9): `hasLaw_reducedObs_eq_discretizationObs`,
  `hasLaw_reducedNoise_of_error_add_obsNoise`, `hasLaw_reducedObs_of_gaussianPrior`,
  `discretizationLikelihoodPDF_mul_gaussianPrior_eq`,
  `hasLaw_cond_discretizationErrorMean_of_gaussianPrior`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26552

/-! ### Section 2.1: Problem Setting -/

section ProblemSetting

open scoped Matrix NNReal

/-- A trajectory `x : ℝ → E` is an exact solution to the autonomous ODE with vector field
`f : E → E` if `x` has derivative `f (x t)` at every time `t : ℝ`. -/
def IsExactODESolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (f (x t)) t

/-- Definitional unfolding of `IsExactODESolution`. -/
lemma isExactODESolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : ℝ → E) :
    IsExactODESolution f x = ∀ t : ℝ, HasDerivAt x (f (x t)) t := rfl

/-- Characterization of `IsExactODESolution` as pointwise differentiability with derivative
`f (x t)`. -/
@[simp, grind =]
lemma isExactODESolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : ℝ → E} :
    IsExactODESolution f x ↔ ∀ t : ℝ, HasDerivAt x (f (x t)) t := Iff.rfl

/-- Every orbit of `TauCeti.flowOfLipschitz` for a globally Lipschitz vector field on a Banach
space is an exact ODE solution. -/
theorem isExactODESolution_flowOfLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : E) :
    IsExactODESolution f (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀) :=
  fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hf x₀ t

/-- Every global exact solution of a globally Lipschitz vector field on a Banach space coincides
with the `TauCeti.flowOfLipschitz` orbit through `x 0`. -/
theorem eq_flowOfLipschitz_of_isExactODESolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {x : ℝ → E} (hx : IsExactODESolution f x) (t : ℝ) :
    x t = TauCeti.flowOfLipschitz f hf t (x 0) :=
  TauCeti.eq_flowOfLipschitz hf hx t

/-- A real `dY × dX` matrix `H` has full row rank if `H.mulVec` is surjective. -/
def IsFullRowRank {dY dX : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ) : Prop :=
  Function.Surjective H.mulVec

/-- Definitional unfolding of `IsFullRowRank`. -/
lemma isFullRowRank_def {dY dX : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ) :
    IsFullRowRank H = Function.Surjective H.mulVec := rfl

/-- Characterization of `IsFullRowRank` via surjectivity of `H.mulVec`. -/
@[simp, grind =]
lemma isFullRowRank_iff {dY dX : ℕ} {H : Matrix (Fin dY) (Fin dX) ℝ} :
    IsFullRowRank H ↔ Function.Surjective H.mulVec := Iff.rfl

/-- If `H` has full row rank, then left multiplication `H.vecMul` is injective. -/
theorem vecMul_injective_of_isFullRowRank {dY dX : ℕ} {H : Matrix (Fin dY) (Fin dX) ℝ}
    (hH : IsFullRowRank H) : Function.Injective H.vecMul := by
  intro v₁ v₂ hv
  change v₁ ᵥ* H = v₂ ᵥ* H at hv
  have hv_sub : (v₁ - v₂) ᵥ* H = 0 := by
    rw [Matrix.sub_vecMul, hv, sub_self]
  obtain ⟨u, hu⟩ := hH (v₁ - v₂)
  have hdot : (v₁ - v₂) ⬝ᵥ (v₁ - v₂) = 0 := by
    calc
      (v₁ - v₂) ⬝ᵥ (v₁ - v₂) = (v₁ - v₂) ⬝ᵥ (H *ᵥ u) := by rw [hu]
      _ = ((v₁ - v₂) ᵥ* H) ⬝ᵥ u := Matrix.dotProduct_mulVec (v₁ - v₂) H u
      _ = 0 := by rw [hv_sub, zero_dotProduct]
  have hzero : v₁ - v₂ = 0 := by
    ext i
    have hsum : ∑ j : Fin dY, (v₁ - v₂) j * (v₁ - v₂) j = 0 := hdot
    have hi : (v₁ - v₂) i * (v₁ - v₂) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)).mp hsum i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  exact sub_eq_zero.mp hzero

/-- If `errCov` is positive definite and `H` has full row rank, then `H * errCov * Hᵀ` is
positive definite. -/
theorem posDef_mul_mul_transpose_of_isFullRowRank {dY dX : ℕ}
    {H : Matrix (Fin dY) (Fin dX) ℝ} {errCov : Matrix (Fin dX) (Fin dX) ℝ}
    (herr : errCov.PosDef) (hH : IsFullRowRank H) :
    (H * errCov * Hᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    herr.mul_mul_conjTranspose_same (vecMul_injective_of_isFullRowRank hH)

/-- A square real matrix with nonzero determinant has full row rank. -/
theorem isFullRowRank_of_det_ne_zero {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hdet : H.det ≠ 0) : IsFullRowRank H := by
  intro y
  refine ⟨H⁻¹ *ᵥ y, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H (Ne.isUnit hdet), Matrix.one_mulVec]

end ProblemSetting

section StateSpaceModel

open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### Section 2.2: Discretization Error Mean and Observation Likelihood -/

section DiscretizationObs

variable {dX dY : ℕ}

/-- Observation covariance `H * errCov * Hᵀ + Γ` combining propagated state discretization error
covariance `errCov` and additive observation noise covariance `Γ`. -/
def discretizationObsCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ) :
    Matrix (Fin dY) (Fin dY) ℝ :=
  H * errCov * Hᵀ + Γ

/-- Definitional unfolding of `discretizationObsCov`. -/
lemma discretizationObsCov_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ) :
    discretizationObsCov H errCov Γ = H * errCov * Hᵀ + Γ := rfl

/-- Entry `(i, j)` of `discretizationObsCov H errCov Γ`. -/
@[simp, grind =]
lemma discretizationObsCov_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (i j : Fin dY) :
    discretizationObsCov H errCov Γ i j = (H * errCov * Hᵀ + Γ) i j := rfl

/-- Identification of `discretizationObsCov H errCov Γ` with `kalmanInnovCov H Γ errCov`. -/
theorem discretizationObsCov_eq_kalmanInnovCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ) :
    discretizationObsCov H errCov Γ = kalmanInnovCov H Γ errCov := by
  rw [discretizationObsCov_def, kalmanInnovCov_def]

/-- Positive semidefiniteness of `discretizationObsCov` when `errCov` and `Γ` are positive
semidefinite. -/
theorem posSemidef_discretizationObsCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosSemidef) :
    (discretizationObsCov H errCov Γ).PosSemidef := by
  rw [discretizationObsCov_def]
  have hH : (H * errCov * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      herr.mul_mul_conjTranspose_same H
  exact hH.add hΓ

/-- Positive definiteness of `discretizationObsCov` when `errCov` is positive semidefinite and `Γ`
is positive definite. -/
theorem posDef_discretizationObsCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosDef) :
    (discretizationObsCov H errCov Γ).PosDef := by
  rw [discretizationObsCov_eq_kalmanInnovCov]
  exact posDef_kalmanInnovCov H herr hΓ

/-- Positive definiteness of `discretizationObsCov` when `errCov` is positive definite, `H` has
full row rank, and `Γ` is positive semidefinite. -/
theorem posDef_discretizationObsCov_of_isFullRowRank {H : Matrix (Fin dY) (Fin dX) ℝ}
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (herr : errCov.PosDef) (hH : IsFullRowRank H) (hΓ : Γ.PosSemidef) :
    (discretizationObsCov H errCov Γ).PosDef := by
  rw [discretizationObsCov_def]
  exact (posDef_mul_mul_transpose_of_isFullRowRank herr hH).add_posSemidef hΓ

private lemma map_add_const_multivariateGaussian (m c : EuclideanSpace ℝ (Fin dX))
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) :
    (multivariateGaussian m errCov).map (fun x ↦ x + c) =
      multivariateGaussian (m + c) errCov := by
  by_cases herr : errCov.PosSemidef
  · simpa using TauCeti.Probability.map_affine_multivariateGaussian m herr
      (1 : Matrix (Fin dX) (Fin dX) ℝ) c
  · rw [multivariateGaussian_of_not_posSemidef m herr,
      multivariateGaussian_of_not_posSemidef (m + c) herr]
    exact Measure.map_dirac m

/-- Equivalence between modeling the discretization error `X - xNum` as `N(μ, errCov)` and
modeling the state `X` as `N(xNum + μ, errCov)`. -/
theorem hasLaw_sub_const_multivariateGaussian_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin dX)}
    {xNum μ : EuclideanSpace ℝ (Fin dX)} {errCov : Matrix (Fin dX) (Fin dX) ℝ} :
    HasLaw (fun ω ↦ X ω - xNum) (multivariateGaussian μ errCov) P ↔
      HasLaw X (multivariateGaussian (xNum + μ) errCov) P := by
  constructor
  · intro hsub
    have hshift :
        HasLaw (fun y : EuclideanSpace ℝ (Fin dX) ↦ y + xNum)
          (multivariateGaussian (xNum + μ) errCov) (multivariateGaussian μ errCov) :=
      ⟨by fun_prop, by
        rw [add_comm xNum μ]
        exact map_add_const_multivariateGaussian μ xNum errCov⟩
    have hcomp := hshift.comp hsub
    have hfun : (fun y : EuclideanSpace ℝ (Fin dX) ↦ y + xNum) ∘ (fun ω ↦ X ω - xNum) = X := by
      funext ω
      exact sub_add_cancel (X ω) xNum
    rwa [hfun] at hcomp
  · intro hX
    have hshift :
        HasLaw (fun x : EuclideanSpace ℝ (Fin dX) ↦ x + (-xNum))
          (multivariateGaussian μ errCov) (multivariateGaussian (xNum + μ) errCov) :=
      ⟨by fun_prop, by
        rw [map_add_const_multivariateGaussian (xNum + μ) (-xNum) errCov,
          show xNum + μ + (-xNum) = μ by abel]⟩
    have hcomp := hshift.comp hX
    have hfun : (fun x : EuclideanSpace ℝ (Fin dX) ↦ x + (-xNum)) ∘ X =
        fun ω ↦ X ω - xNum := by
      funext ω
      exact (sub_eq_add_neg (X ω) xNum).symm
    rwa [hfun] at hcomp

/-- Observation law induced by the Gaussian discretization-error state model
`X - xNum ~ N(μ, errCov)` and independent observation noise `ε ~ N(0, Γ)`: the observation
`H X + ε` has law `N(H (xNum + μ), H * errCov * Hᵀ + Γ)`. -/
theorem hasLaw_discretizationObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {xNum μ : EuclideanSpace ℝ (Fin dX)}
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {ε : Ω → EuclideanSpace ℝ (Fin dY)}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosSemidef)
    (hXsub : HasLaw (fun ω ↦ X ω - xNum) (multivariateGaussian μ errCov) P)
    (hε : HasLaw ε (multivariateGaussian 0 Γ) P) (hind : X ⟂ᵢ[P] ε) :
    HasLaw (fun ω ↦ H.toEuclideanLin (X ω) + ε ω)
      (multivariateGaussian (H.toEuclideanLin (xNum + μ))
        (discretizationObsCov H errCov Γ)) P := by
  have hX : HasLaw X (multivariateGaussian (xNum + μ) errCov) P :=
    hasLaw_sub_const_multivariateGaussian_iff.mp hXsub
  have hmapH :
      HasLaw (fun x : EuclideanSpace ℝ (Fin dX) ↦ H.toEuclideanLin x)
        (multivariateGaussian (H.toEuclideanLin (xNum + μ)) (H * errCov * Hᵀ))
        (multivariateGaussian (xNum + μ) errCov) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [add_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian (xNum + μ) herr H 0
  have hHX :
      HasLaw (fun ω ↦ H.toEuclideanLin (X ω))
        (multivariateGaussian (H.toEuclideanLin (xNum + μ)) (H * errCov * Hᵀ)) P :=
    hmapH.comp hX
  have hindHX : (fun ω ↦ H.toEuclideanLin (X ω)) ⟂ᵢ[P] ε :=
    hind.comp (H.toEuclideanLin.continuous_of_finiteDimensional.measurable) measurable_id
  have hsum := hindHX.hasLaw_fun_add hHX hε
  have hHerr : (H * errCov * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      herr.mul_mul_conjTranspose_same H
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hHerr hΓ,
    add_zero, ← discretizationObsCov_def] at hsum
  exact hsum

/-- Real-valued single-step Gaussian observation likelihood density for `y` given `μ`, with
mean `H (xNum + μ)` and covariance `discretizationObsCov H errCov Γ`. -/
noncomputable def discretizationLikelihoodPDF (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum μ : EuclideanSpace ℝ (Fin dX)) (y : EuclideanSpace ℝ (Fin dY)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (H.toEuclideanLin (xNum + μ))
    (discretizationObsCov H errCov Γ) y

/-- Definitional unfolding of `discretizationLikelihoodPDF`. -/
lemma discretizationLikelihoodPDF_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum μ : EuclideanSpace ℝ (Fin dX)) :
    discretizationLikelihoodPDF H errCov Γ xNum μ =
      TauCeti.Probability.multivariateGaussianPDFReal (H.toEuclideanLin (xNum + μ))
        (discretizationObsCov H errCov Γ) := rfl

/-- Evaluation formula for `discretizationLikelihoodPDF`. -/
@[simp, grind =]
lemma discretizationLikelihoodPDF_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum μ : EuclideanSpace ℝ (Fin dX)) (y : EuclideanSpace ℝ (Fin dY)) :
    discretizationLikelihoodPDF H errCov Γ xNum μ y =
      TauCeti.Probability.multivariateGaussianPDFReal (H.toEuclideanLin (xNum + μ))
        (discretizationObsCov H errCov Γ) y := rfl

/-- Nonnegativity of `discretizationLikelihoodPDF`. -/
theorem discretizationLikelihoodPDF_nonneg (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum μ : EuclideanSpace ℝ (Fin dX)) (y : EuclideanSpace ℝ (Fin dY)) :
    0 ≤ discretizationLikelihoodPDF H errCov Γ xNum μ y :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ y

/-- Strict positivity of `discretizationLikelihoodPDF` when `errCov` is positive semidefinite and
`Γ` is positive definite. -/
theorem discretizationLikelihoodPDF_pos (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (xNum μ : EuclideanSpace ℝ (Fin dX)) (y : EuclideanSpace ℝ (Fin dY)) :
    0 < discretizationLikelihoodPDF H errCov Γ xNum μ y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (posDef_discretizationObsCov H herr hΓ).det_pos _ y

/-- Measurability of `discretizationLikelihoodPDF` in the observation argument. -/
@[fun_prop]
theorem measurable_discretizationLikelihoodPDF (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum μ : EuclideanSpace ℝ (Fin dX)) :
    Measurable (discretizationLikelihoodPDF H errCov Γ xNum μ) :=
  TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _

/-- Existence of a Lebesgue probability density for the observation `H X + ε` when `errCov` is
positive semidefinite and `Γ` is positive definite. -/
theorem hasPDF_discretizationObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {xNum μ : EuclideanSpace ℝ (Fin dX)}
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {ε : Ω → EuclideanSpace ℝ (Fin dY)}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (hXsub : HasLaw (fun ω ↦ X ω - xNum) (multivariateGaussian μ errCov) P)
    (hε : HasLaw ε (multivariateGaussian 0 Γ) P) (hind : X ⟂ᵢ[P] ε) :
    HasPDF (fun ω ↦ H.toEuclideanLin (X ω) + ε ω) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussian
    (posDef_discretizationObsCov H herr hΓ)
    (hasLaw_discretizationObs H herr hΓ.posSemidef hXsub hε hind)

/-- Identification of the Lebesgue density of `H X + ε` with `ENNReal.ofReal` applied to
`discretizationLikelihoodPDF`. -/
theorem pdf_discretizationObs_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {xNum μ : EuclideanSpace ℝ (Fin dX)}
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {ε : Ω → EuclideanSpace ℝ (Fin dY)}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (hXsub : HasLaw (fun ω ↦ X ω - xNum) (multivariateGaussian μ errCov) P)
    (hε : HasLaw ε (multivariateGaussian 0 Γ) P) (hind : X ⟂ᵢ[P] ε) :
    pdf (fun ω ↦ H.toEuclideanLin (X ω) + ε ω) P =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (discretizationLikelihoodPDF H errCov Γ xNum μ y) := by
  have hpdf :=
    TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian
      (posDef_discretizationObsCov H herr hΓ)
      (hasLaw_discretizationObs H herr hΓ.posSemidef hXsub hε hind)
  refine hpdf.trans (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDF_def, discretizationLikelihoodPDF_apply]

end DiscretizationObs

/-! ### Section 2.3: State-Space Model Formulation -/

section ReducedObservationAndJointModel

variable {dX dY : ℕ}

/-- Reduced observation-process law: if `ε_red ~ N(H xNum, discretizationObsCov H errCov Γ)`,
then `H μ + ε_red ~ N(H (xNum + μ), discretizationObsCov H errCov Γ)`. -/
theorem hasLaw_reducedObs_eq_discretizationObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {xNum : EuclideanSpace ℝ (Fin dX)}
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {ε_red : Ω → EuclideanSpace ℝ (Fin dY)}
    (hε : HasLaw ε_red
      (multivariateGaussian (H.toEuclideanLin xNum) (discretizationObsCov H errCov Γ)) P)
    (μ : EuclideanSpace ℝ (Fin dX)) :
    HasLaw (fun ω ↦ H.toEuclideanLin μ + ε_red ω)
      (multivariateGaussian (H.toEuclideanLin (xNum + μ))
        (discretizationObsCov H errCov Γ)) P := by
  have hshift :
      HasLaw (fun e : EuclideanSpace ℝ (Fin dY) ↦ H.toEuclideanLin μ + e)
        (multivariateGaussian (H.toEuclideanLin (xNum + μ))
          (discretizationObsCov H errCov Γ))
        (multivariateGaussian (H.toEuclideanLin xNum) (discretizationObsCov H errCov Γ)) := by
    refine ⟨by fun_prop, ?_⟩
    have hfun : (fun e : EuclideanSpace ℝ (Fin dY) ↦ H.toEuclideanLin μ + e) =
        fun e ↦ e + H.toEuclideanLin μ := by
      funext e
      exact add_comm _ _
    rw [hfun, map_add_const_multivariateGaussian, ← map_add]
  exact hshift.comp hε

/-- Combining centered Gaussian discretization error `η ~ N(0, errCov)` and independent
observation noise `ε ~ N(0, Γ)` produces the reduced observation noise
`H (xNum + η) + ε ~ N(H xNum, discretizationObsCov H errCov Γ)`. -/
theorem hasLaw_reducedNoise_of_error_add_obsNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (xNum : EuclideanSpace ℝ (Fin dX))
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {η : Ω → EuclideanSpace ℝ (Fin dX)} {ε : Ω → EuclideanSpace ℝ (Fin dY)}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosSemidef)
    (hη : HasLaw η (multivariateGaussian 0 errCov) P)
    (hε : HasLaw ε (multivariateGaussian 0 Γ) P) (hind : η ⟂ᵢ[P] ε) :
    HasLaw (fun ω ↦ H.toEuclideanLin (xNum + η ω) + ε ω)
      (multivariateGaussian (H.toEuclideanLin xNum) (discretizationObsCov H errCov Γ)) P := by
  have hsub : HasLaw (fun ω ↦ (xNum + η ω) - xNum) (multivariateGaussian 0 errCov) P := by
    simpa only [add_sub_cancel_left] using hη
  have hind' : (fun ω ↦ xNum + η ω) ⟂ᵢ[P] ε :=
    hind.comp (measurable_const_add xNum) measurable_id
  simpa only [add_zero] using
    hasLaw_discretizationObs H herr hΓ hsub hε hind'

/-- Joint Gaussian observation likelihood product across times `t₁, …, t_N`. -/
noncomputable def jointObsLikelihoodProd {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY)) : ℝ :=
  ∏ i : Fin N, discretizationLikelihoodPDF H errCov Γ (xNum i) (μ i.succ) (yObs i)

/-- Definitional unfolding of `jointObsLikelihoodProd`. -/
lemma jointObsLikelihoodProd_def {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY)) :
    jointObsLikelihoodProd H errCov Γ xNum μ yObs =
      ∏ i : Fin N, discretizationLikelihoodPDF H errCov Γ (xNum i) (μ i.succ) (yObs i) := rfl

/-- Evaluation formula for `jointObsLikelihoodProd`. -/
@[simp, grind =]
lemma jointObsLikelihoodProd_apply {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY)) :
    jointObsLikelihoodProd H errCov Γ xNum μ yObs =
      ∏ i : Fin N, discretizationLikelihoodPDF H errCov Γ (xNum i) (μ i.succ) (yObs i) := rfl

/-- With `N = 0` observations, the empty observation likelihood product equals `1`. -/
theorem jointObsLikelihoodProd_zero (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin 0 → EuclideanSpace ℝ (Fin dX))
    (μ : Fin 1 → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin 0 → EuclideanSpace ℝ (Fin dY)) :
    jointObsLikelihoodProd H errCov Γ xNum μ yObs = 1 := by
  simp

/-- Sequential factorization of `jointObsLikelihoodProd` peeling off the final observation at
index `Fin.last N`. -/
theorem jointObsLikelihoodProd_succ {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin (N + 1) → EuclideanSpace ℝ (Fin dX))
    (μ : Fin (N + 2) → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin (N + 1) → EuclideanSpace ℝ (Fin dY)) :
    jointObsLikelihoodProd H errCov Γ xNum μ yObs =
      jointObsLikelihoodProd H errCov Γ (fun i ↦ xNum i.castSucc) (fun i ↦ μ i.castSucc)
          (fun i ↦ yObs i.castSucc) *
        discretizationLikelihoodPDF H errCov Γ (xNum (Fin.last N)) (μ (Fin.last (N + 1)))
          (yObs (Fin.last N)) := by
  rw [jointObsLikelihoodProd_apply, Fin.prod_univ_castSucc, jointObsLikelihoodProd_apply]
  simp only [Fin.succ_castSucc, Fin.succ_last]

/-- Nonnegativity of `jointObsLikelihoodProd`. -/
theorem jointObsLikelihoodProd_nonneg {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY)) :
    0 ≤ jointObsLikelihoodProd H errCov Γ xNum μ yObs :=
  Finset.prod_nonneg fun i _ ↦
    discretizationLikelihoodPDF_nonneg H errCov Γ (xNum i) (μ i.succ) (yObs i)

/-- Strict positivity of `jointObsLikelihoodProd` when `errCov` is positive semidefinite and `Γ`
is positive definite. -/
theorem jointObsLikelihoodProd_pos {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY)) :
    0 < jointObsLikelihoodProd H errCov Γ xNum μ yObs :=
  Finset.prod_pos fun i _ ↦
    discretizationLikelihoodPDF_pos H herr hΓ (xNum i) (μ i.succ) (yObs i)

/-- Joint Markov prior density `p₀(μ₀) * ∏ᵢ pTrans i (μᵢ) (μᵢ₊₁)` over a trajectory of
discretization error means. -/
def markovPriorJointDensity {N : ℕ}
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)) : ℝ :=
  p₀ (μ 0) * ∏ i : Fin N, pTrans i (μ i.castSucc) (μ i.succ)

/-- Definitional unfolding of `markovPriorJointDensity`. -/
lemma markovPriorJointDensity_def {N : ℕ}
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)) :
    markovPriorJointDensity p₀ pTrans μ =
      p₀ (μ 0) * ∏ i : Fin N, pTrans i (μ i.castSucc) (μ i.succ) := rfl

/-- Evaluation formula for `markovPriorJointDensity`. -/
@[simp, grind =]
lemma markovPriorJointDensity_apply {N : ℕ}
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)) :
    markovPriorJointDensity p₀ pTrans μ =
      p₀ (μ 0) * ∏ i : Fin N, pTrans i (μ i.castSucc) (μ i.succ) := rfl

/-- At `N = 0`, `markovPriorJointDensity` reduces to the initial prior density `p₀ (μ 0)`. -/
theorem markovPriorJointDensity_zero
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin 0 → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin 1 → EuclideanSpace ℝ (Fin dX)) :
    markovPriorJointDensity p₀ pTrans μ = p₀ (μ 0) := by
  simp

/-- Sequential factorization of `markovPriorJointDensity` peeling off the final transition
`Fin.last N`. -/
theorem markovPriorJointDensity_succ {N : ℕ}
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin (N + 1) → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 2) → EuclideanSpace ℝ (Fin dX)) :
    markovPriorJointDensity p₀ pTrans μ =
      markovPriorJointDensity p₀ (fun i ↦ pTrans i.castSucc) (fun i ↦ μ i.castSucc) *
        pTrans (Fin.last N) (μ (Fin.last N).castSucc) (μ (Fin.last (N + 1))) := by
  rw [markovPriorJointDensity_apply, Fin.prod_univ_castSucc, markovPriorJointDensity_apply]
  simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
  ring

/-- Nonnegativity of `markovPriorJointDensity` when initial and transition densities are
nonnegative along the trajectory. -/
theorem markovPriorJointDensity_nonneg {N : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin dX) → ℝ}
    {pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ}
    {μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)}
    (hp₀ : 0 ≤ p₀ (μ 0)) (hpTrans : ∀ i : Fin N, 0 ≤ pTrans i (μ i.castSucc) (μ i.succ)) :
    0 ≤ markovPriorJointDensity p₀ pTrans μ :=
  mul_nonneg hp₀ (Finset.prod_nonneg fun i _ ↦ hpTrans i)

/-- Strict positivity of `markovPriorJointDensity` when initial and transition densities are
strictly positive along the trajectory. -/
theorem markovPriorJointDensity_pos {N : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin dX) → ℝ}
    {pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ}
    {μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)}
    (hp₀ : 0 < p₀ (μ 0)) (hpTrans : ∀ i : Fin N, 0 < pTrans i (μ i.castSucc) (μ i.succ)) :
    0 < markovPriorJointDensity p₀ pTrans μ :=
  mul_pos hp₀ (Finset.prod_pos fun i _ ↦ hpTrans i)

/-- Unnormalized joint Bayesian posterior density
`jointObsLikelihoodProd H errCov Γ xNum μ yObs * markovPriorJointDensity p₀ pTrans μ`. -/
noncomputable def unnormPosteriorJointDensity {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY))
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)) : ℝ :=
  jointObsLikelihoodProd H errCov Γ xNum μ yObs * markovPriorJointDensity p₀ pTrans μ

/-- Definitional unfolding of `unnormPosteriorJointDensity`. -/
lemma unnormPosteriorJointDensity_def {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY))
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)) :
    unnormPosteriorJointDensity H errCov Γ xNum yObs p₀ pTrans μ =
      jointObsLikelihoodProd H errCov Γ xNum μ yObs *
        markovPriorJointDensity p₀ pTrans μ := rfl

/-- Evaluation formula for `unnormPosteriorJointDensity`. -/
@[simp, grind =]
lemma unnormPosteriorJointDensity_apply {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY))
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)) :
    unnormPosteriorJointDensity H errCov Γ xNum yObs p₀ pTrans μ =
      jointObsLikelihoodProd H errCov Γ xNum μ yObs *
        markovPriorJointDensity p₀ pTrans μ := rfl

/-- At `N = 0`, `unnormPosteriorJointDensity` reduces to `p₀ (μ 0)`. -/
theorem unnormPosteriorJointDensity_zero (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin 0 → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin 0 → EuclideanSpace ℝ (Fin dY))
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin 0 → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin 1 → EuclideanSpace ℝ (Fin dX)) :
    unnormPosteriorJointDensity H errCov Γ xNum yObs p₀ pTrans μ = p₀ (μ 0) := by
  simp

/-- Sequential state-space update factorization of `unnormPosteriorJointDensity` at horizon
`N + 1`. -/
theorem unnormPosteriorJointDensity_succ {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin (N + 1) → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin (N + 1) → EuclideanSpace ℝ (Fin dY))
    (p₀ : EuclideanSpace ℝ (Fin dX) → ℝ)
    (pTrans : Fin (N + 1) → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ)
    (μ : Fin (N + 2) → EuclideanSpace ℝ (Fin dX)) :
    unnormPosteriorJointDensity H errCov Γ xNum yObs p₀ pTrans μ =
      unnormPosteriorJointDensity H errCov Γ (fun i ↦ xNum i.castSucc)
          (fun i ↦ yObs i.castSucc) p₀ (fun i ↦ pTrans i.castSucc) (fun i ↦ μ i.castSucc) *
        (discretizationLikelihoodPDF H errCov Γ (xNum (Fin.last N)) (μ (Fin.last (N + 1)))
            (yObs (Fin.last N)) *
          pTrans (Fin.last N) (μ (Fin.last N).castSucc) (μ (Fin.last (N + 1)))) := by
  rw [unnormPosteriorJointDensity_apply, jointObsLikelihoodProd_succ, markovPriorJointDensity_succ,
    unnormPosteriorJointDensity_apply]
  ring

/-- Nonnegativity of `unnormPosteriorJointDensity` when the Markov prior densities are
nonnegative along the trajectory. -/
theorem unnormPosteriorJointDensity_nonneg {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY))
    {p₀ : EuclideanSpace ℝ (Fin dX) → ℝ}
    {pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ}
    {μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)}
    (hp₀ : 0 ≤ p₀ (μ 0)) (hpTrans : ∀ i : Fin N, 0 ≤ pTrans i (μ i.castSucc) (μ i.succ)) :
    0 ≤ unnormPosteriorJointDensity H errCov Γ xNum yObs p₀ pTrans μ :=
  mul_nonneg (jointObsLikelihoodProd_nonneg H errCov Γ xNum μ yObs)
    (markovPriorJointDensity_nonneg hp₀ hpTrans)

/-- Strict positivity of `unnormPosteriorJointDensity` when `errCov` is positive semidefinite,
`Γ` is positive definite, and the Markov prior densities are strictly positive along the
trajectory. -/
theorem unnormPosteriorJointDensity_pos {N : ℕ} (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (herr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (xNum : Fin N → EuclideanSpace ℝ (Fin dX))
    (yObs : Fin N → EuclideanSpace ℝ (Fin dY))
    {p₀ : EuclideanSpace ℝ (Fin dX) → ℝ}
    {pTrans : Fin N → EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dX) → ℝ}
    {μ : Fin (N + 1) → EuclideanSpace ℝ (Fin dX)}
    (hp₀ : 0 < p₀ (μ 0)) (hpTrans : ∀ i : Fin N, 0 < pTrans i (μ i.castSucc) (μ i.succ)) :
    0 < unnormPosteriorJointDensity H errCov Γ xNum yObs p₀ pTrans μ :=
  mul_pos (jointObsLikelihoodProd_pos H herr hΓ xNum μ yObs)
    (markovPriorJointDensity_pos hp₀ hpTrans)

/-- Innovation form of the Gaussian Bayesian posterior mean for the reduced observation model
`y = H μ + ε_red` with `ε_red ~ N(H xNum, discretizationObsCov H errCov Γ)`:
`gaussianBayesMean H mPrior covPrior (H xNum) (discretizationObsCov H errCov Γ) y =
mPrior + K (y - H (xNum + mPrior))`. -/
lemma gaussianBayesMean_discretizationObs (H : Matrix (Fin dY) (Fin dX) ℝ)
    (mPrior : EuclideanSpace ℝ (Fin dX)) (covPrior : Matrix (Fin dX) (Fin dX) ℝ)
    (xNum : EuclideanSpace ℝ (Fin dX)) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (y : EuclideanSpace ℝ (Fin dY)) :
    gaussianBayesMean H mPrior covPrior (H.toEuclideanLin xNum)
        (discretizationObsCov H errCov Γ) y =
      mPrior +
        (gaussianBayesGain H covPrior (discretizationObsCov H errCov Γ)).toEuclideanLin
          (y - H.toEuclideanLin (xNum + mPrior)) := by
  rw [gaussianBayesMean_def, sub_sub, ← map_add, add_comm mPrior xNum]

/-- Marginal law of the reduced observation `H μRV + ε_red` under a Gaussian prior
`μRV ~ N(mPrior, covPrior)` and independent reduced noise
`ε_red ~ N(H xNum, discretizationObsCov H errCov Γ)`. -/
theorem hasLaw_reducedObs_of_gaussianPrior {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {mPrior : EuclideanSpace ℝ (Fin dX)} {covPrior : Matrix (Fin dX) (Fin dX) ℝ}
    {xNum : EuclideanSpace ℝ (Fin dX)}
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {μRV : Ω → EuclideanSpace ℝ (Fin dX)} {ε_red : Ω → EuclideanSpace ℝ (Fin dY)}
    (hPrior : covPrior.PosSemidef) (herr : errCov.PosSemidef) (hΓ : Γ.PosSemidef)
    (hμ : HasLaw μRV (multivariateGaussian mPrior covPrior) P)
    (hε : HasLaw ε_red
      (multivariateGaussian (H.toEuclideanLin xNum) (discretizationObsCov H errCov Γ)) P)
    (hind : μRV ⟂ᵢ[P] ε_red) :
    HasLaw (fun ω ↦ H.toEuclideanLin (μRV ω) + ε_red ω)
      (multivariateGaussian (H.toEuclideanLin (xNum + mPrior))
        (H * covPrior * Hᵀ + discretizationObsCov H errCov Γ)) P := by
  have hmapH :
      HasLaw (fun x : EuclideanSpace ℝ (Fin dX) ↦ H.toEuclideanLin x)
        (multivariateGaussian (H.toEuclideanLin mPrior) (H * covPrior * Hᵀ))
        (multivariateGaussian mPrior covPrior) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [add_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian mPrior hPrior H 0
  have hHμ := hmapH.comp hμ
  have hind' : (fun ω ↦ H.toEuclideanLin (μRV ω)) ⟂ᵢ[P] ε_red :=
    hind.comp H.toEuclideanLin.continuous_of_finiteDimensional.measurable measurable_id
  have hsum := hind'.hasLaw_fun_add hHμ hε
  have hHPrior : (H * covPrior * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPrior.mul_mul_conjTranspose_same H
  have hS : (discretizationObsCov H errCov Γ).PosSemidef :=
    posSemidef_discretizationObsCov H herr hΓ
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hHPrior hS,
    ← map_add, add_comm mPrior xNum] at hsum
  exact hsum

/-- Single-step Gaussian Bayesian density factorization for `discretizationLikelihoodPDF` against a
nondegenerate Gaussian prior `N(mPrior, covPrior)`. -/
theorem discretizationLikelihoodPDF_mul_gaussianPrior_eq (H : Matrix (Fin dY) (Fin dX) ℝ)
    (mPrior : EuclideanSpace ℝ (Fin dX)) {covPrior : Matrix (Fin dX) (Fin dX) ℝ}
    (xNum : EuclideanSpace ℝ (Fin dX))
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    (hPrior : covPrior.PosDef) (herr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (μ : EuclideanSpace ℝ (Fin dX)) (y : EuclideanSpace ℝ (Fin dY)) :
    discretizationLikelihoodPDF H errCov Γ xNum μ y *
        TauCeti.Probability.multivariateGaussianPDFReal mPrior covPrior μ =
      TauCeti.Probability.multivariateGaussianPDFReal (H.toEuclideanLin (xNum + mPrior))
          (H * covPrior * Hᵀ + discretizationObsCov H errCov Γ) y *
        TauCeti.Probability.multivariateGaussianPDFReal
          (gaussianBayesMean H mPrior covPrior (H.toEuclideanLin xNum)
            (discretizationObsCov H errCov Γ) y)
          (gaussianBayesCov H covPrior (discretizationObsCov H errCov Γ)) μ := by
  have hfac := multivariateGaussianPDFReal_bayes_factorization H mPrior (H.toEuclideanLin xNum)
    hPrior (posDef_discretizationObsCov H herr hΓ) μ y
  rw [discretizationLikelihoodPDF_apply]
  simpa only [← map_add, add_comm xNum μ, add_comm xNum mPrior] using hfac

/-- Single-step Gaussian Bayesian posterior update for the discretization error mean `μRV` under a
Gaussian prior `N(mPrior, covPrior)` and independent reduced observation noise
`ε_red ~ N(H xNum, discretizationObsCov H errCov Γ)`. -/
theorem hasLaw_cond_discretizationErrorMean_of_gaussianPrior {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (H : Matrix (Fin dY) (Fin dX) ℝ)
    {mPrior : EuclideanSpace ℝ (Fin dX)} {covPrior : Matrix (Fin dX) (Fin dX) ℝ}
    {xNum : EuclideanSpace ℝ (Fin dX)}
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {μRV : Ω → EuclideanSpace ℝ (Fin dX)} {ε_red : Ω → EuclideanSpace ℝ (Fin dY)}
    (hPrior : covPrior.PosSemidef) (herr : errCov.PosSemidef) (hΓ : Γ.PosDef)
    (hμ : HasLaw μRV (multivariateGaussian mPrior covPrior) P)
    (hε : HasLaw ε_red
      (multivariateGaussian (H.toEuclideanLin xNum) (discretizationObsCov H errCov Γ)) P)
    (hind : μRV ⟂ᵢ[P] ε_red) :
    condDistrib μRV (fun ω ↦ H.toEuclideanLin (μRV ω) + ε_red ω) P =ᵐ[
        P.map (fun ω ↦ H.toEuclideanLin (μRV ω) + ε_red ω)]
      fun y ↦ multivariateGaussian
        (gaussianBayesMean H mPrior covPrior (H.toEuclideanLin xNum)
          (discretizationObsCov H errCov Γ) y)
        (gaussianBayesCov H covPrior (discretizationObsCov H errCov Γ)) :=
  condDistrib_linearGaussianObs_ae_eq H hPrior (posDef_discretizationObsCov H herr hΓ)
    hμ hε hind

/-- Coupled non-degenerate finite-dimensional witness (`dX = dY = 2`, `N = 1`) exhibiting a
globally Lipschitz vector field and exact flow solution, a coupled full-row-rank observation matrix
`H`, non-diagonal positive-definite covariances `errCov`, `Γ`, `covPrior`, positive-definite
`discretizationObsCov`, and strictly positive `unnormPosteriorJointDensity`. -/
theorem exists_nondegenerate_discretizationObsModel :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (K : ℝ≥0)
      (hf : LipschitzWith K f) (x₀ : EuclideanSpace ℝ (Fin 2))
      (H errCov Γ covPrior : Matrix (Fin 2) (Fin 2) ℝ)
      (xNum : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (yObs : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (mPrior : EuclideanSpace ℝ (Fin 2))
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsExactODESolution f (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀) ∧
      IsFullRowRank H ∧
      errCov.PosDef ∧
      Γ.PosDef ∧
      covPrior.PosDef ∧
      (discretizationObsCov H errCov Γ).PosDef ∧
      0 < unnormPosteriorJointDensity H errCov Γ xNum yObs
        (TauCeti.Probability.multivariateGaussianPDFReal mPrior covPrior)
        (fun _ prev next ↦ TauCeti.Probability.multivariateGaussianPDFReal prev covPrior next)
        μ := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
  have hf : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp [f, dist_neg_neg]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => 1 | 1 => 0
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  let vOne : Fin 2 → ℝ := fun _ ↦ 1
  let errCov : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec vOne vOne
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec vOne vOne
  let covPrior : Matrix (Fin 2) (Fin 2) ℝ := 1 + Matrix.vecMulVec vOne vOne
  have hDetH : H.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [H]
  have hH : IsFullRowRank H := isFullRowRank_of_det_ne_zero hDetH
  have herr : errCov.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star vOne)
  have hΓ : Γ.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star vOne)
  have hPrior : covPrior.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star vOne)
  have hObsCov : (discretizationObsCov H errCov Γ).PosDef :=
    posDef_discretizationObsCov H herr.posSemidef hΓ
  let xNum : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀
  let yObs : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 fun | 0 => 2 | 1 => 1
  let mPrior : EuclideanSpace ℝ (Fin 2) := 0
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  refine ⟨f, 1, hf, x₀, H, errCov, Γ, covPrior, xNum, yObs, mPrior, μ,
    isExactODESolution_flowOfLipschitz hf x₀,
    hH, herr, hΓ, hPrior, hObsCov, ?_⟩
  exact unnormPosteriorJointDensity_pos H herr.posSemidef hΓ xNum yObs
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hPrior.det_pos mPrior (μ 0))
    (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hPrior.det_pos
      (μ i.castSucc) (μ i.succ))

end ReducedObservationAndJointModel

end StateSpaceModel

end Papers.arxiv_2607_26552
