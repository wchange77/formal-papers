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

public import Papers.arxiv_2606_12876.MatrixPullback

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Orthogonal-Complement Gaussian Lift for Tall Full-Column-Rank Calibration Matrices

Provides the column-space orthogonal projection $\boldsymbol{P}_{\boldsymbol{X}} =
\boldsymbol{X}(\boldsymbol{X}^\top\boldsymbol{X})^{-1}\boldsymbol{X}^\top$ and the
orthogonal-complement Gaussian lifting machinery for Case 2 (tall full-column-rank
$\boldsymbol{X} \in \mathbb{R}^{d_{\mathrm{in}} \times n}$ with $\det(\boldsymbol{X}^\top
\boldsymbol{X}) \ne 0$) of Theorem 5 (`\label{thm:WMSE-SR}`, Appendix F.2) in Liza Babaoglu,
Shuangyi Chen, and Ashish Khisti, *"Multi-Bitwidth Quantization for LLMs Using Additive
Codebooks"*, `arXiv:2606.12876v2`, under standard Lean axioms.

When $d_{\mathrm{in}} > n$, the minimum-norm pullback $\boldsymbol{\mathsf{Y}}\boldsymbol{X}^+$
lies entirely in the column space of $\boldsymbol{X}$ and vanishes on $\ker(\boldsymbol{X}^\top)$.
Adding an independent Gaussian component $\boldsymbol{\mathsf{Z}}(\boldsymbol{I} -
\boldsymbol{P}_{\boldsymbol{X}})$ supported on $\ker(\boldsymbol{X}^\top)$ restores the exact
i.i.d. Gaussian weight matrix law $\boldsymbol{\mathsf{W}} \sim \mathcal{MN}(\boldsymbol{0},
\sigma_w^2 \boldsymbol{I}, \boldsymbol{I})$ while leaving $\boldsymbol{\mathsf{W}}\boldsymbol{X}
= \boldsymbol{\mathsf{Y}}$, the weighted MSE distortion, and Markov-chain prefix error independence
unchanged.

## Main definitions

- `colProjTall`

## Main results

- `colProjTall_isSymm`, `colProjTall_mul_self`, `colProjTall_mul`, `one_sub_colProjTall_mul`,
  `posSemidef_colProjTall`, `posSemidef_one_sub_colProjTall`,
  `recoverWeightTall_add_orthComp_mul`
- `map_add_matrixNormalMeasure_prod`, `map_recoverWeightTall_matrixNormalMeasure`,
  `map_mul_one_sub_colProjTall_iidGaussianMatrixMeasure`,
  `hasLaw_recoverWeightTall_add_orthComp`
- `indepFun_prod_add_left`, `expectedWMSE_prod_recoverWeightTall_add_orthComp`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Kronecker Matrix ENNReal NNReal Papers.arxiv_2606_12876

namespace Papers.arxiv_2606_12876

section TallColumnProjection

variable {ι κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]

/-- Column-space orthogonal projection
$\boldsymbol{P}_{\boldsymbol{X}} = \boldsymbol{X}\boldsymbol{X}^+ =
\boldsymbol{X}(\boldsymbol{X}^\top\boldsymbol{X})^{-1}\boldsymbol{X}^\top \in
\mathbb{R}^{\kappa \times \kappa}$ for a tall full-column-rank matrix `X : Matrix κ ν ℝ`. -/
def colProjTall (X : Matrix κ ν ℝ) : Matrix κ κ ℝ := X * tallLeftInverse X

/-- Definitional unfolding of `colProjTall`. -/
theorem colProjTall_def (X : Matrix κ ν ℝ) : colProjTall X = X * tallLeftInverse X := by rfl

private lemma gram_inv_isSymm (X : Matrix κ ν ℝ) : ((Xᵀ * X)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `colProjTall X` is symmetric: `(colProjTall X)ᵀ = colProjTall X`. -/
theorem colProjTall_isSymm (X : Matrix κ ν ℝ) : (colProjTall X).IsSymm := by
  rw [Matrix.IsSymm, colProjTall_def, tallLeftInverse_def, ← Matrix.mul_assoc,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    gram_inv_isSymm X, Matrix.mul_assoc]

/-- When `IsUnit (Xᵀ * X).det`, `colProjTall X` is idempotent. -/
@[grind =]
theorem colProjTall_mul_self {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    colProjTall X * colProjTall X = colProjTall X := by
  rw [colProjTall_def, Matrix.mul_assoc, ← Matrix.mul_assoc (tallLeftInverse X) X,
    tallLeftInverse_mul_self hX, Matrix.one_mul]

/-- When `IsUnit (Xᵀ * X).det`, `colProjTall X` fixes `X` on the left. -/
@[grind =]
theorem colProjTall_mul {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    colProjTall X * X = X := by
  rw [colProjTall_def, Matrix.mul_assoc, tallLeftInverse_mul_self hX, Matrix.mul_one]

/-- When `IsUnit (Xᵀ * X).det`, the orthogonal complement `1 - colProjTall X` annihilates `X`. -/
@[grind =]
theorem one_sub_colProjTall_mul [DecidableEq κ] {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (1 - colProjTall X) * X = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, colProjTall_mul hX, sub_self]

/-- `1 - colProjTall X` is symmetric. -/
theorem one_sub_colProjTall_isSymm [DecidableEq κ] (X : Matrix κ ν ℝ) :
    (1 - colProjTall X).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, colProjTall_isSymm X]

/-- When `IsUnit (Xᵀ * X).det`, `1 - colProjTall X` is idempotent. -/
@[grind =]
theorem one_sub_colProjTall_mul_self [DecidableEq κ] {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    (1 - colProjTall X) * (1 - colProjTall X) = 1 - colProjTall X := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, colProjTall_mul_self hX]
  abel

/-- When `IsUnit (Xᵀ * X).det`, `colProjTall X` is positive semidefinite. -/
theorem posSemidef_colProjTall {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (colProjTall X).PosSemidef := by
  have h : (colProjTall X)ᴴ * colProjTall X = colProjTall X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, colProjTall_isSymm X,
      colProjTall_mul_self hX]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self (colProjTall X)

/-- When `IsUnit (Xᵀ * X).det`, `1 - colProjTall X` is positive semidefinite. -/
theorem posSemidef_one_sub_colProjTall [DecidableEq κ] {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    (1 - colProjTall X).PosSemidef := by
  have h : (1 - colProjTall X)ᴴ * (1 - colProjTall X) = 1 - colProjTall X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, one_sub_colProjTall_isSymm X,
      one_sub_colProjTall_mul_self hX]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - colProjTall X)

/-- Adding any orthogonal-complement matrix `Z * (1 - colProjTall X)` to `recoverWeightTall Y X`
preserves right multiplication by `X`. -/
@[grind =]
theorem recoverWeightTall_add_orthComp_mul [DecidableEq κ] (Y : Matrix ι ν ℝ) (Z : Matrix ι κ ℝ)
    {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (recoverWeightTall Y X + Z * (1 - colProjTall X)) * X = Y := by
  rw [Matrix.add_mul, recoverWeightTall_mul_cancel Y hX, Matrix.mul_assoc,
    one_sub_colProjTall_mul hX, Matrix.mul_zero, add_zero]

end TallColumnProjection

/-- Joint measurability of matrix addition on `Matrix ι' κ' ℝ`. -/
theorem measurable_matrix_add {ι' κ' : Type*} :
    Measurable (fun p : Matrix ι' κ' ℝ × Matrix ι' κ' ℝ ↦ p.1 + p.2) :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    (Matrix.measurable_apply.comp measurable_fst).add
      (Matrix.measurable_apply.comp measurable_snd)

/-- Joint measurability of matrix subtraction on `Matrix ι' κ' ℝ`. -/
theorem measurable_matrix_sub {ι' κ' : Type*} :
    Measurable (fun p : Matrix ι' κ' ℝ × Matrix ι' κ' ℝ ↦ p.1 - p.2) :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    (Matrix.measurable_apply.comp measurable_fst).sub
      (Matrix.measurable_apply.comp measurable_snd)

/-- Pushing forward a product of independent zero-mean scalar Gaussians `𝒩(0, v i)` via
`WithLp.toLp 2` yields the diagonal multivariate Gaussian `multivariateGaussian 0 (diagonal v)`. -/
theorem map_toLp_pi_gaussianReal {α : Type*} [Fintype α] [DecidableEq α]
    {v : α → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (Measure.pi fun i : α ↦ gaussianReal 0 (v i).toNNReal).map (WithLp.toLp 2) =
      multivariateGaussian 0 (Matrix.diagonal v) := by
  let L : Matrix α α ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (v i))
  have hpi : (Measure.pi fun _ : α ↦ gaussianReal 0 1).map
      (fun (z : α → ℝ) (i : α) ↦ Real.sqrt (v i) * z i) =
      Measure.pi fun i : α ↦ gaussianReal 0 (v i).toNNReal := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    have hnn : NNReal.mk (Real.sqrt (v i) ^ 2) (sq_nonneg _) = (v i).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mk, Real.sq_sqrt (hv i), Real.coe_toNNReal _ (hv i)]
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, hnn]
  have hL_apply : (fun x : EuclideanSpace ℝ α ↦ L.toEuclideanLin x + 0) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ (fun (z : α → ℝ) (i : α) ↦ Real.sqrt (v i) * z i) := by
    funext z; ext i; simp [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hL_cov : L * (1 : Matrix α α ℝ) * Lᵀ = Matrix.diagonal v := by
    dsimp only [L]
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hv i)]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ α) Matrix.PosSemidef.one L 0
  rw [map_zero, add_zero, hL_cov,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ α)] at haff
  have hzero : (fun i : α ↦ gaussianReal ((0 : EuclideanSpace ℝ α) i) 1) =
      fun _ : α ↦ gaussianReal 0 1 := by ext i; simp
  rw [hzero, Measure.map_map (by fun_prop) (by fun_prop), hL_apply,
    ← Measure.map_map (by fun_prop) (by fun_prop), hpi] at haff
  exact haff

private lemma matrixVecMeasurableEquiv_symm_add {ι' κ' : Type*}
    (x y : EuclideanSpace ℝ (κ' × ι')) :
    (TauCeti.matrixVecMeasurableEquiv 2 : Matrix ι' κ' ℝ ≃ᵐ EuclideanSpace ℝ (κ' × ι')).symm
        (x + y) =
      (TauCeti.matrixVecMeasurableEquiv 2 : Matrix ι' κ' ℝ ≃ᵐ EuclideanSpace ℝ (κ' × ι')).symm x +
        (TauCeti.matrixVecMeasurableEquiv 2 : Matrix ι' κ' ℝ ≃ᵐ EuclideanSpace ℝ (κ' × ι')).symm
          y := by
  let e : Matrix ι' κ' ℝ ≃ᵐ EuclideanSpace ℝ (κ' × ι') := TauCeti.matrixVecMeasurableEquiv 2
  apply e.injective
  rw [MeasurableEquiv.apply_symm_apply, TauCeti.matrixVecMeasurableEquiv_apply 2,
    Matrix.vec_add, WithLp.toLp_add, ← TauCeti.matrixVecMeasurableEquiv_apply 2,
    ← TauCeti.matrixVecMeasurableEquiv_apply 2,
    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]

section MatrixNormalGaussianLift

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

/-- The sum of two independent zero-mean matrix-normal random matrices sharing the same row
covariance `U` has matrix-normal law with column covariance `V₁ + V₂`. -/
theorem map_add_matrixNormalMeasure_prod {U : Matrix ι ι ℝ} {V₁ V₂ : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    ((TauCeti.Probability.matrixNormalMeasure 0 U V₁).prod
        (TauCeti.Probability.matrixNormalMeasure 0 U V₂)).map (fun p ↦ p.1 + p.2) =
      TauCeti.Probability.matrixNormalMeasure 0 U (V₁ + V₂) := by
  let e : Matrix ι κ ℝ ≃ᵐ EuclideanSpace ℝ (κ × ι) := TauCeti.matrixVecMeasurableEquiv 2
  have h0 : WithLp.toLp 2 (0 : Matrix ι κ ℝ).vec = (0 : EuclideanSpace ℝ (κ × ι)) := by
    ext p; simp
  have h1 : TauCeti.Probability.matrixNormalMeasure 0 U V₁ =
      (multivariateGaussian 0 (V₁ ⊗ₖ U)).map e.symm := by
    rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0 hU hV₁, h0]
  have h2 : TauCeti.Probability.matrixNormalMeasure 0 U V₂ =
      (multivariateGaussian 0 (V₂ ⊗ₖ U)).map e.symm := by
    rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0 hU hV₂, h0]
  have h12 : TauCeti.Probability.matrixNormalMeasure 0 U (V₁ + V₂) =
      (multivariateGaussian 0 ((V₁ + V₂) ⊗ₖ U)).map e.symm := by
    rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0 hU (hV₁.add hV₂), h0]
  have hcomp : (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ p.1 + p.2) ∘ Prod.map e.symm e.symm =
      ⇑e.symm ∘ (fun p : EuclideanSpace ℝ (κ × ι) × EuclideanSpace ℝ (κ × ι) ↦ p.1 + p.2) := by
    funext p
    exact (matrixVecMeasurableEquiv_symm_add p.1 p.2).symm
  rw [h1, h2, h12, Measure.map_prod_map _ _ e.symm.measurable e.symm.measurable,
    Measure.map_map measurable_matrix_add (e.symm.measurable.prodMap e.symm.measurable),
    hcomp, ← Measure.map_map e.symm.measurable measurable_add]
  have hconv : ((multivariateGaussian 0 (V₁ ⊗ₖ U)).prod
        (multivariateGaussian 0 (V₂ ⊗ₖ U))).map (fun p ↦ p.1 + p.2) =
      multivariateGaussian (0 + 0) (V₁ ⊗ₖ U + V₂ ⊗ₖ U) :=
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (hV₁.kronecker hU) (hV₂.kronecker hU)
  rw [hconv, add_zero, ← Matrix.add_kronecker]

/-- Pushing forward the output matrix-normal law $\mathcal{MN}(\boldsymbol{0}, \sigma_w^2
\boldsymbol{I}, \boldsymbol{X}^\top\boldsymbol{X})$ by the tall left inverse
$\boldsymbol{Y} \mapsto \boldsymbol{Y}\boldsymbol{X}^+$ produces
$\mathcal{MN}(\boldsymbol{0}, \sigma_w^2 \boldsymbol{I}, \boldsymbol{P}_{\boldsymbol{X}})$. -/
theorem map_recoverWeightTall_matrixNormalMeasure (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    (TauCeti.Probability.matrixNormalMeasure 0 ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (Xᵀ * X)).map
        (fun Y ↦ recoverWeightTall Y X) =
      TauCeti.Probability.matrixNormalMeasure 0
        ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (colProjTall X) := by
  have hU : ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ_w)
  have hV : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hcov : (tallLeftInverse X)ᵀ * (Xᵀ * X) * tallLeftInverse X = colProjTall X := by
    calc (tallLeftInverse X)ᵀ * (Xᵀ * X) * tallLeftInverse X
        = (X * (Xᵀ * X)⁻¹) * (Xᵀ * X) * tallLeftInverse X := by
          rw [tallLeftInverse_def, Matrix.transpose_mul, Matrix.transpose_transpose,
            gram_inv_isSymm X]
      _ = X * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * tallLeftInverse X := by
          rw [Matrix.mul_assoc X ((Xᵀ * X)⁻¹) (Xᵀ * X)]
      _ = colProjTall X := by
          rw [Matrix.nonsing_inv_mul (Xᵀ * X) hX, Matrix.mul_one, colProjTall_def]
  have h := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure (0 : Matrix ι ν ℝ)
    hU hV (1 : Matrix ι ι ℝ) (tallLeftInverse X) (0 : Matrix ι κ ℝ)
  simpa [recoverWeightTall_def, hcov] using h

/-- Projecting an i.i.d. Gaussian matrix $\boldsymbol{\mathsf{Z}} \sim \mathcal{MN}(\boldsymbol{0},
\sigma_w^2 \boldsymbol{I}, \boldsymbol{I})$ onto the orthogonal complement
$\ker(\boldsymbol{X}^\top)$ produces
$\mathcal{MN}(\boldsymbol{0}, \sigma_w^2 \boldsymbol{I},
\boldsymbol{I} - \boldsymbol{P}_{\boldsymbol{X}})$. -/
theorem map_mul_one_sub_colProjTall_iidGaussianMatrixMeasure (σ_w : ℝ) {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) :
    (iidGaussianMatrixMeasure ι κ σ_w).map (fun Z ↦ Z * (1 - colProjTall X)) =
      TauCeti.Probability.matrixNormalMeasure 0
        ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (1 - colProjTall X) := by
  have hU : ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ_w)
  have hcov : (1 - colProjTall X)ᵀ * (1 : Matrix κ κ ℝ) * (1 - colProjTall X) =
      1 - colProjTall X := by
    rw [one_sub_colProjTall_isSymm X, Matrix.mul_one, one_sub_colProjTall_mul_self hX]
  have h := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure (0 : Matrix ι κ ℝ)
    hU (Matrix.PosSemidef.one (n := κ)) (1 : Matrix ι ι ℝ) (1 - colProjTall X) (0 : Matrix ι κ ℝ)
  rw [hcov] at h
  simpa [iidGaussianMatrixMeasure_def] using h

/-- **Exact i.i.d. Gaussian Matrix Law via Orthogonal-Complement Lift (Tall Full-Column-Rank `X`)**:
Given any measurable random matrix `Y` on `(Ω, P)` with law
$\mathcal{MN}(\boldsymbol{0}, \sigma_w^2 \boldsymbol{I}, \boldsymbol{X}^\top\boldsymbol{X})$,
lifting to `Ω × Matrix ι κ ℝ` under `P.prod (iidGaussianMatrixMeasure ι κ σ_w)` via
`ω ↦ recoverWeightTall (Y ω.1) X + ω.2 * (1 - colProjTall X)` yields the exact zero-mean i.i.d.
Gaussian weight matrix law `iidGaussianMatrixMeasure ι κ σ_w`. -/
theorem hasLaw_recoverWeightTall_add_orthComp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → Matrix ι ν ℝ} {σ_w : ℝ} {X : Matrix κ ν ℝ}
    (hX : IsUnit (Xᵀ * X).det) (hY_meas : Measurable Y)
    (hY : HasLaw Y
      (TauCeti.Probability.matrixNormalMeasure 0 ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (Xᵀ * X)) P) :
    HasLaw (fun ω : Ω × Matrix ι κ ℝ ↦ recoverWeightTall (Y ω.1) X + ω.2 * (1 - colProjTall X))
      (iidGaussianMatrixMeasure ι κ σ_w) (P.prod (iidGaussianMatrixMeasure ι κ σ_w)) := by
  have hmeas_rec : Measurable (fun M : Matrix ι ν ℝ ↦ recoverWeightTall M X) := by
    simp_rw [recoverWeightTall_def]
    exact (continuous_id.matrix_mul continuous_const).measurable
  have hmeas₁ : Measurable (fun ω₁ : Ω ↦ recoverWeightTall (Y ω₁) X) := hmeas_rec.comp hY_meas
  have hmeas₂ : Measurable (fun Z : Matrix ι κ ℝ ↦ Z * (1 - colProjTall X)) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hmeas_sum : Measurable
      (fun ω : Ω × Matrix ι κ ℝ ↦ recoverWeightTall (Y ω.1) X + ω.2 * (1 - colProjTall X)) :=
    measurable_matrix_add.comp ((hmeas₁.comp measurable_fst).prodMk (hmeas₂.comp measurable_snd))
  refine ⟨hmeas_sum.aemeasurable, ?_⟩
  have hcomp :
      (fun ω : Ω × Matrix ι κ ℝ ↦ recoverWeightTall (Y ω.1) X + ω.2 * (1 - colProjTall X)) =
        (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ p.1 + p.2) ∘
          Prod.map (fun ω₁ : Ω ↦ recoverWeightTall (Y ω₁) X)
            (fun Z : Matrix ι κ ℝ ↦ Z * (1 - colProjTall X)) := rfl
  have hmap₁ : P.map (fun ω₁ : Ω ↦ recoverWeightTall (Y ω₁) X) =
      TauCeti.Probability.matrixNormalMeasure 0
        ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)) (colProjTall X) := by
    have hc : (fun ω₁ : Ω ↦ recoverWeightTall (Y ω₁) X) =
        (fun M : Matrix ι ν ℝ ↦ recoverWeightTall M X) ∘ Y := rfl
    rw [hc, ← Measure.map_map hmeas_rec hY_meas, hY.map_eq,
      map_recoverWeightTall_matrixNormalMeasure σ_w hX]
  have hU : ((σ_w ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ_w)
  rw [hcomp, ← Measure.map_map measurable_matrix_add (hmeas₁.prodMap hmeas₂),
    ← Measure.map_prod_map P (iidGaussianMatrixMeasure ι κ σ_w) hmeas₁ hmeas₂,
    hmap₁, map_mul_one_sub_colProjTall_iidGaussianMatrixMeasure σ_w hX,
    map_add_matrixNormalMeasure_prod hU (posSemidef_colProjTall hX)
      (posSemidef_one_sub_colProjTall hX),
    add_sub_cancel, iidGaussianMatrixMeasure_def]

end MatrixNormalGaussianLift

section ProductSpaceLifts

private lemma map_reassoc_prod_triple {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite τ] :
    ((μ.prod ν).prod τ).map (fun p : (α × β) × γ ↦ ((p.1.1, p.2), p.1.2)) =
      (μ.prod τ).prod ν := by
  have hstep1 : ((μ.prod ν).prod τ).map (⇑MeasurableEquiv.prodAssoc) = μ.prod (ν.prod τ) :=
    Measure.prodAssoc_prod
  have hstep2 : (μ.prod (ν.prod τ)).map (Prod.map id Prod.swap) = μ.prod (τ.prod ν) := by
    rw [← Measure.map_prod_map μ (ν.prod τ) measurable_id measurable_swap, Measure.map_id,
      Measure.prod_swap]
  have hstep3 : (μ.prod (τ.prod ν)).map (⇑MeasurableEquiv.prodAssoc.symm) = (μ.prod τ).prod ν := by
    rw [← Measure.prodAssoc_prod (μ := μ) (ν := τ) (τ := ν),
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    simp
  have hcomp :
      ((⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap) ∘ ⇑MeasurableEquiv.prodAssoc :
        (α × β) × γ → (α × γ) × β) =
      fun p ↦ ((p.1.1, p.2), p.1.2) := by
    funext ⟨⟨a, b⟩, c⟩; rfl
  rw [← hstep3, ← hstep2, ← hstep1,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap measurable_swap),
    Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.comp
      (measurable_id.prodMap measurable_swap)) MeasurableEquiv.prodAssoc.measurable,
    hcomp]

/-- Adding an independent second-coordinate random variable `h ω.2` to `f₁ ω.1` on the product
space `(Ω₁ × Ω₂, P.prod Q)` preserves independence from `g ω.1`. -/
theorem indepFun_prod_add_left {Ω₁ Ω₂ E F : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] [MeasurableSpace F] [Add E]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {f₁ : Ω₁ → E} {g : Ω₁ → F} {h : Ω₂ → E}
    (hf₁ : Measurable f₁) (hg : Measurable g) (hh : Measurable h)
    (hadd : Measurable (fun p : E × E ↦ p.1 + p.2)) (hind : IndepFun f₁ g P) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1 + h ω.2) (fun ω : Ω₁ × Ω₂ ↦ g ω.1) (P.prod Q) := by
  have hf_prod : Measurable (fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, h ω.2)) :=
    (hf₁.comp measurable_fst).prodMk (hh.comp measurable_snd)
  have hg_fst : Measurable (fun ω : Ω₁ × Ω₂ ↦ g ω.1) := hg.comp measurable_fst
  have hpair : IndepFun (fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, h ω.2)) (fun ω : Ω₁ × Ω₂ ↦ g ω.1)
      (P.prod Q) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hf_prod.aemeasurable hg_fst.aemeasurable]
    have hmap_pair : (P.prod Q).map (fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, h ω.2)) =
        (P.map f₁).prod (Q.map h) :=
      (Measure.map_prod_map P Q hf₁ hh).symm
    have hmap_g : (P.prod Q).map (fun ω : Ω₁ × Ω₂ ↦ g ω.1) = P.map g := by
      have hc : (fun ω : Ω₁ × Ω₂ ↦ g ω.1) = g ∘ Prod.fst := rfl
      rw [hc, ← Measure.map_map hg measurable_fst, ← Measure.fst, Measure.fst_prod]
    have hcomp : (fun ω : Ω₁ × Ω₂ ↦ ((f₁ ω.1, h ω.2), g ω.1)) =
        (fun p : (E × F) × E ↦ ((p.1.1, p.2), p.1.2)) ∘
          Prod.map (fun ω₁ : Ω₁ ↦ (f₁ ω₁, g ω₁)) h := rfl
    have hmeas_reassoc : Measurable (fun p : (E × F) × E ↦ ((p.1.1, p.2), p.1.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
    have hind_map : P.map (fun ω₁ ↦ (f₁ ω₁, g ω₁)) = (P.map f₁).prod (P.map g) :=
      (indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hg.aemeasurable).mp hind
    have : IsProbabilityMeasure (P.map f₁) :=
      (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (Q.map h) :=
      (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).mpr inferInstance
    rw [hmap_pair, hmap_g, hcomp,
      ← Measure.map_map hmeas_reassoc ((hf₁.prodMk hg).prodMap hh),
      ← Measure.map_prod_map P Q (hf₁.prodMk hg) hh, hind_map,
      map_reassoc_prod_triple (P.map f₁) (P.map g) (Q.map h)]
  exact hpair.comp hadd measurable_id

/-- On `(Ω × Matrix ι κ ℝ, P.prod Q)` with probability measure `Q`, lifting `Y` via
`recoverWeightTall (Y ω.1) X + ω.2 * (1 - colProjTall X)` and `Y_hat` via
`recoverWeightTall (Y_hat ω.1) X` yields expected WMSE equal to `expectedMSE P Y Y_hat`. -/
theorem expectedWMSE_prod_recoverWeightTall_add_orthComp {Ω ι κ ν : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    {P : Measure Ω} {Q : Measure (Matrix ι κ ℝ)} [IsProbabilityMeasure Q]
    {Y Y_hat : Ω → Matrix ι ν ℝ} (hY : Measurable Y) (hY_hat : Measurable Y_hat)
    {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    expectedWMSE (P.prod Q)
        (fun ω : Ω × Matrix ι κ ℝ ↦ recoverWeightTall (Y ω.1) X + ω.2 * (1 - colProjTall X))
        (fun ω : Ω × Matrix ι κ ℝ ↦ recoverWeightTall (Y_hat ω.1) X) X =
      expectedMSE P Y Y_hat := by
  have hpt : (fun ω : Ω × Matrix ι κ ℝ ↦
      rawWMSE (recoverWeightTall (Y ω.1) X + ω.2 * (1 - colProjTall X))
        (recoverWeightTall (Y_hat ω.1) X) X) =
      (fun ω₁ : Ω ↦ frobeniusSq (Y ω₁ - Y_hat ω₁)) ∘ Prod.fst := by
    funext ω
    rw [rawWMSE_def, Matrix.sub_mul, recoverWeightTall_add_orthComp_mul (Y ω.1) ω.2 hX,
      recoverWeightTall_mul_cancel (Y_hat ω.1) hX]
    rfl
  have hmeas_sub : Measurable (fun p : Matrix ι ν ℝ × Matrix ι ν ℝ ↦ p.1 - p.2) :=
    Measurable.of_eval_matrix _ fun _ _ ↦
      (Matrix.measurable_apply.comp measurable_fst).sub
        (Matrix.measurable_apply.comp measurable_snd)
  have hmeas_frob : Measurable (fun ω₁ : Ω ↦ frobeniusSq (Y ω₁ - Y_hat ω₁)) := by
    have hF : Measurable (frobeniusSq (ι := ι) (κ := ν)) := by
      rw [show frobeniusSq (ι := ι) (κ := ν) = fun A ↦ ∑ i : ι, ∑ j : ν, (A i j) ^ 2 from
        funext frobeniusSq_def]
      exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp (continuous_apply i)).pow 2).measurable
    exact hF.comp (hmeas_sub.comp (hY.prodMk hY_hat))
  rw [expectedWMSE_def, expectedMSE_def, hpt]
  have hfst : (P.prod Q).map Prod.fst = P := Measure.fst_prod
  have hint := integral_map (μ := P.prod Q) measurable_fst.aemeasurable
    (by rw [hfst]; exact hmeas_frob.aestronglyMeasurable)
  rw [hfst] at hint
  exact hint.symm

end ProductSpaceLifts

end Papers.arxiv_2606_12876
