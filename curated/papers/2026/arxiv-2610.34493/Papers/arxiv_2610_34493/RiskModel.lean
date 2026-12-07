module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Projection Observation Model and Distributionally Robust Risk

Formalization of the linear projection moment maps, Gaussian observation law, and worst-case
mean-plus-standard-deviation risk objective in Section 3 of Ahadi and
Paynabar, *Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Linear projection mean and variance**: `projMean` and `projVar`, with nonnegativity and
   square-root factorization under positive-semidefinite covariance, joint continuity, Loewner
   monotonicity, and linear/affine representations in `(μ, S)`.
2. **Projection observation law**: `projLaw`, pushforward and `HasLaw`
   characterization of linear projections of `ProbabilityTheory.multivariateGaussian`, and
   query-feature instantiations `queryMean`, `queryVar`, and `queryLaw`.
3. **Worst-case mean-plus-standard-deviation risk**: `droRisk`, joint
   continuity, positive homogeneity in direction, Loewner monotonicity, and subadditivity.

## Main declarations

- `Papers.arxiv_2610_34493.projMean`, `Papers.arxiv_2610_34493.projVar`,
  `Papers.arxiv_2610_34493.projVar_nonneg`, `Papers.arxiv_2610_34493.projVar_eq_norm_sq_sqrt`,
  `Papers.arxiv_2610_34493.projMeanAffine`, `Papers.arxiv_2610_34493.projVarAffine`.
- `Papers.arxiv_2610_34493.projLaw`,
  `Papers.arxiv_2610_34493.map_inner_multivariateGaussian`,
  `Papers.arxiv_2610_34493.hasLaw_inner_multivariateGaussian`,
  `Papers.arxiv_2610_34493.queryMean`, `Papers.arxiv_2610_34493.queryVar`,
  `Papers.arxiv_2610_34493.queryLaw`.
- `Papers.arxiv_2610_34493.droRisk`, `Papers.arxiv_2610_34493.continuous_droRisk`,
  `Papers.arxiv_2610_34493.droRisk_const_mul`, `Papers.arxiv_2610_34493.droRisk_add_le`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`, Section 3 `\label{sec:model}`):

- `\label{eq:observation}` (lines 107–115): `projMean`, `projVar`, `projLaw`,
  `map_inner_multivariateGaussian`, `hasLaw_inner_multivariateGaussian`, `queryMean`, `queryVar`,
  `queryLaw`.
- `\label{eq:risk}` (lines 136–143): `droRisk`, `continuous_droRisk`, `droRisk_const_mul`,
  `droRisk_add_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

/-! ### 1. Linear Projection Mean and Variance -/

section ProjectionMoments

/-- Linear projection mean `wᵀ μ` of a latent mean vector `μ` along direction `w`. -/
def projMean {M : ℕ} (μ w : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ⟪w, μ⟫_ℝ

theorem projMean_def {M : ℕ} (μ w : EuclideanSpace ℝ (Fin M)) :
    projMean μ w = ⟪w, μ⟫_ℝ := by
  rfl

@[simp, grind =]
theorem projMean_apply {M : ℕ} (μ w : EuclideanSpace ℝ (Fin M)) :
    projMean μ w = ⟪w, μ⟫_ℝ := by
  rfl

theorem projMean_zero_left {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    projMean 0 w = 0 := by
  simp only [projMean_apply, inner_zero_right]

theorem projMean_zero_right {M : ℕ} (μ : EuclideanSpace ℝ (Fin M)) :
    projMean μ 0 = 0 := by
  simp only [projMean_apply, inner_zero_left]

theorem projMean_add_left {M : ℕ} (μ₁ μ₂ w : EuclideanSpace ℝ (Fin M)) :
    projMean (μ₁ + μ₂) w = projMean μ₁ w + projMean μ₂ w := by
  simp only [projMean_apply, inner_add_right]

theorem projMean_sub_left {M : ℕ} (μ₁ μ₂ w : EuclideanSpace ℝ (Fin M)) :
    projMean (μ₁ - μ₂) w = projMean μ₁ w - projMean μ₂ w := by
  simp only [projMean_apply, inner_sub_right]

theorem projMean_neg_left {M : ℕ} (μ w : EuclideanSpace ℝ (Fin M)) :
    projMean (-μ) w = -projMean μ w := by
  simp only [projMean_apply, inner_neg_right]

theorem projMean_smul_left {M : ℕ} (a : ℝ) (μ w : EuclideanSpace ℝ (Fin M)) :
    projMean (a • μ) w = a * projMean μ w := by
  simp only [projMean_apply, inner_smul_right]

theorem projMean_add_right {M : ℕ} (μ w₁ w₂ : EuclideanSpace ℝ (Fin M)) :
    projMean μ (w₁ + w₂) = projMean μ w₁ + projMean μ w₂ := by
  simp only [projMean_apply, inner_add_left]

theorem projMean_sub_right {M : ℕ} (μ w₁ w₂ : EuclideanSpace ℝ (Fin M)) :
    projMean μ (w₁ - w₂) = projMean μ w₁ - projMean μ w₂ := by
  simp only [projMean_apply, inner_sub_left]

theorem projMean_neg_right {M : ℕ} (μ w : EuclideanSpace ℝ (Fin M)) :
    projMean μ (-w) = -projMean μ w := by
  simp only [projMean_apply, inner_neg_left]

theorem projMean_smul_right {M : ℕ} (a : ℝ) (μ w : EuclideanSpace ℝ (Fin M)) :
    projMean μ (a • w) = a * projMean μ w := by
  simp only [projMean_apply, inner_smul_left, RCLike.conj_to_real]

theorem projMean_affine {M : ℕ} (t : ℝ) (μ₁ μ₂ w : EuclideanSpace ℝ (Fin M)) :
    projMean ((1 - t) • μ₁ + t • μ₂) w = (1 - t) * projMean μ₁ w + t * projMean μ₂ w := by
  rw [projMean_add_left, projMean_smul_left, projMean_smul_left]

/-- Linear map `μ ↦ projMean μ w` for a fixed projection vector `w`. -/
def projMeanLinear {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] ℝ where
  toFun μ := projMean μ w
  map_add' μ₁ μ₂ := projMean_add_left μ₁ μ₂ w
  map_smul' a μ := projMean_smul_left a μ w

@[simp]
theorem projMeanLinear_apply {M : ℕ} (w μ : EuclideanSpace ℝ (Fin M)) :
    projMeanLinear w μ = projMean μ w := by
  rfl

/-- Affine map `(μ, S) ↦ projMean μ w` on the moment parameter space. -/
def projMeanAffine {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) →ᵃ[ℝ] ℝ :=
  (projMeanLinear w).toAffineMap.comp (LinearMap.fst ℝ _ _).toAffineMap

@[simp]
theorem projMeanAffine_apply {M : ℕ} (w : EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    projMeanAffine w θ = projMean θ.1 w := by
  rfl

/-- Joint continuity of `projMean` in `(μ, w)`. -/
theorem continuous_projMean {M : ℕ} :
    Continuous fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦
      projMean p.1 p.2 := by
  simp only [projMean_apply]
  fun_prop

theorem continuous_projMean_left {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    Continuous fun μ ↦ projMean μ w :=
  continuous_projMean.comp (continuous_id.prodMk continuous_const)

theorem continuous_projMean_right {M : ℕ} (μ : EuclideanSpace ℝ (Fin M)) :
    Continuous (projMean μ) :=
  continuous_projMean.comp (continuous_const.prodMk continuous_id)

/-- Linear projection variance `wᵀ S w` of a covariance matrix `S` along direction `w`. -/
def projVar {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) (w : EuclideanSpace ℝ (Fin M)) : ℝ :=
  w ⬝ᵥ S *ᵥ w

theorem projVar_def {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar S w = w ⬝ᵥ S *ᵥ w := by
  rfl

@[simp, grind =]
theorem projVar_apply {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar S w = w ⬝ᵥ S *ᵥ w := by
  rfl

/-- Nonnegativity of `projVar S w` for any positive-semidefinite matrix `S`. -/
theorem projVar_nonneg {M : ℕ} {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef)
    (w : EuclideanSpace ℝ (Fin M)) :
    0 ≤ projVar S w := by
  simpa only [projVar_apply, star_trivial] using hS.dotProduct_mulVec_nonneg w.ofLp

private lemma isSelfAdjoint_toEuclideanCLM_sqrt {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) := by
  simpa using (CFC.sqrt_nonneg S).isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℝ))

/-- Euclidean norm-squared factorization `wᵀ S w = ‖S^{1/2} w‖²` for positive-semidefinite `S`. -/
theorem projVar_eq_norm_sq_sqrt {M : ℕ} {S : Matrix (Fin M) (Fin M) ℝ}
    (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin M)) :
    projVar S w = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) w‖ ^ 2 := by
  set R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hsa : IsSelfAdjoint R := isSelfAdjoint_toEuclideanCLM_sqrt S
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.inner_toEuclideanCLM]
  rfl

theorem projVar_zero {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    projVar 0 w = 0 := by
  simp only [projVar_apply, Matrix.zero_mulVec, dotProduct_zero]

theorem projVar_zero_right {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) :
    projVar S 0 = 0 := by
  simp only [projVar_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero]

theorem projVar_add {M : ℕ} (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar (S₁ + S₂) w = projVar S₁ w + projVar S₂ w := by
  simp only [projVar_apply, Matrix.add_mulVec, dotProduct_add]

theorem projVar_sub {M : ℕ} (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar (S₁ - S₂) w = projVar S₁ w - projVar S₂ w := by
  simp only [projVar_apply, Matrix.sub_mulVec, dotProduct_sub]

theorem projVar_neg {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar (-S) w = -projVar S w := by
  simp only [projVar_apply, Matrix.neg_mulVec, dotProduct_neg]

theorem projVar_smul {M : ℕ} (a : ℝ) (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar (a • S) w = a * projVar S w := by
  simp only [projVar_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem projVar_affine {M : ℕ} (t : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar ((1 - t) • S₁ + t • S₂) w = (1 - t) * projVar S₁ w + t * projVar S₂ w := by
  rw [projVar_add, projVar_smul, projVar_smul]

theorem projVar_smul_right {M : ℕ} (a : ℝ) (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar S (a • w) = a ^ 2 * projVar S w := by
  rw [projVar_apply, projVar_apply]
  change (a • w.ofLp) ⬝ᵥ S *ᵥ (a • w.ofLp) = a ^ 2 * (w.ofLp ⬝ᵥ S *ᵥ w.ofLp)
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem projVar_neg_right {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar S (-w) = projVar S w := by
  simpa using projVar_smul_right (-1) S w

theorem projVar_mono {M : ℕ} {S₁ S₂ : Matrix (Fin M) (Fin M) ℝ}
    (hS : (S₂ - S₁).PosSemidef) (w : EuclideanSpace ℝ (Fin M)) :
    projVar S₁ w ≤ projVar S₂ w := by
  have h0 : 0 ≤ projVar (S₂ - S₁) w := projVar_nonneg hS w
  rw [projVar_sub] at h0
  linarith

/-- Linear map `S ↦ projVar S w` for a fixed projection vector `w`. -/
def projVarLinear {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin M) (Fin M) ℝ →ₗ[ℝ] ℝ where
  toFun S := projVar S w
  map_add' S₁ S₂ := projVar_add S₁ S₂ w
  map_smul' a S := projVar_smul a S w

@[simp]
theorem projVarLinear_apply {M : ℕ} (w : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) :
    projVarLinear w S = projVar S w := by
  rfl

/-- Affine map `(μ, S) ↦ projVar S w` on the moment parameter space. -/
def projVarAffine {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) →ᵃ[ℝ] ℝ :=
  (projVarLinear w).toAffineMap.comp (LinearMap.snd ℝ _ _).toAffineMap

@[simp]
theorem projVarAffine_apply {M : ℕ} (w : EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    projVarAffine w θ = projVar θ.2 w := by
  rfl

/-- Joint continuity of `projVar` in `(S, w)`. -/
theorem continuous_projVar {M : ℕ} :
    Continuous fun p : Matrix (Fin M) (Fin M) ℝ × EuclideanSpace ℝ (Fin M) ↦
      projVar p.1 p.2 := by
  simp only [projVar_apply, dotProduct, Matrix.mulVec]
  fun_prop

theorem continuous_projVar_left {M : ℕ} (w : EuclideanSpace ℝ (Fin M)) :
    Continuous fun S : Matrix (Fin M) (Fin M) ℝ ↦ projVar S w :=
  continuous_projVar.comp (continuous_id.prodMk continuous_const)

theorem continuous_projVar_right {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) :
    Continuous (projVar S) :=
  continuous_projVar.comp (continuous_const.prodMk continuous_id)

end ProjectionMoments

/-! ### 2. Projection Observation Law -/

section ObservationLaw

/-- Scalar Gaussian observation law `N(wᵀ μ, wᵀ S w)` of a projection along `w`. -/
def projLaw {M : ℕ} (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) : Measure ℝ :=
  gaussianReal (projMean μ w) (projVar S w).toNNReal

theorem projLaw_def {M : ℕ} (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projLaw μ S w = gaussianReal (projMean μ w) (projVar S w).toNNReal := by
  rfl

@[simp, grind =]
theorem projLaw_apply {M : ℕ} (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projLaw μ S w = gaussianReal ⟪w, μ⟫_ℝ (w ⬝ᵥ S *ᵥ w).toNNReal := by
  rfl

instance instIsProbabilityMeasureProjLaw {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (w : EuclideanSpace ℝ (Fin M)) :
    IsProbabilityMeasure (projLaw μ S w) := by
  rw [projLaw_def]
  infer_instance

theorem integral_id_projLaw {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (w : EuclideanSpace ℝ (Fin M)) :
    ∫ y, y ∂projLaw μ S w = projMean μ w := by
  simp only [projLaw_def, integral_id_gaussianReal]

theorem variance_id_projLaw {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) (w : EuclideanSpace ℝ (Fin M)) :
    Var[id; projLaw μ S w] = projVar S w := by
  rw [projLaw_def, variance_id_gaussianReal, Real.coe_toNNReal _ (projVar_nonneg hS w)]

/-- Pushforward law of `ξ ↦ ⟪w, ξ⟫_ℝ` under `multivariateGaussian μ S` equals `projLaw μ S w`. -/
theorem map_inner_multivariateGaussian {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef)
    (w : EuclideanSpace ℝ (Fin M)) :
    (multivariateGaussian μ S).map (fun ξ ↦ ⟪w, ξ⟫_ℝ) = projLaw μ S w := by
  have hmean : (∫ ξ, ⟪w, ξ⟫_ℝ ∂multivariateGaussian μ S) = projMean μ w := by
    simpa [projMean_apply] using
      (innerSL ℝ w).integral_comp_id_comm (IsGaussian.integrable_id (μ := multivariateGaussian μ S))
  have hvar : Var[fun ξ ↦ ⟪w, ξ⟫_ℝ; multivariateGaussian μ S] = projVar S w := by
    rw [← covariance_self (by fun_prop),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS w w, projVar_apply]
  simpa only [coe_innerSL_apply, hmean, hvar, projLaw_def] using
    (IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian μ S) (innerSL ℝ w))

/-- Canonical `HasLaw` statement for the linear projection `ξ ↦ ⟪w, ξ⟫_ℝ` under
`multivariateGaussian μ S`. -/
theorem hasLaw_inner_multivariateGaussian {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef)
    (w : EuclideanSpace ℝ (Fin M)) :
    HasLaw (fun ξ ↦ ⟪w, ξ⟫_ℝ) (projLaw μ S w) (multivariateGaussian μ S) :=
  ⟨by fun_prop, map_inner_multivariateGaussian μ hS w⟩

/-- Transfer of `HasLaw` from a multivariate Gaussian latent vector `ξ` to its scalar projection
`ω ↦ ⟪w, ξ ω⟫_ℝ`. -/
theorem HasLaw.inner_multivariateGaussian {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin M)}
    {μ : EuclideanSpace ℝ (Fin M)} {S : Matrix (Fin M) (Fin M) ℝ}
    (hξ : HasLaw ξ (multivariateGaussian μ S) P) (hS : S.PosSemidef)
    (w : EuclideanSpace ℝ (Fin M)) :
    HasLaw (fun ω ↦ ⟪w, ξ ω⟫_ℝ) (projLaw μ S w) P :=
  (hasLaw_inner_multivariateGaussian μ hS w).comp hξ

/-- Query mean `m_q = φQ(q)ᵀ μ` for a query feature map `φQ`. -/
def queryMean {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) (q : Q) : ℝ :=
  projMean μ (φQ q)

theorem queryMean_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) (q : Q) :
    queryMean φQ μ q = projMean μ (φQ q) := by
  rfl

@[simp, grind =]
theorem queryMean_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) (q : Q) :
    queryMean φQ μ q = ⟪φQ q, μ⟫_ℝ := by
  rfl

/-- Query variance `v_q = φQ(q)ᵀ S φQ(q)` for a query feature map `φQ`. -/
def queryVar {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (q : Q) : ℝ :=
  projVar S (φQ q)

theorem queryVar_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (q : Q) :
    queryVar φQ S q = projVar S (φQ q) := by
  rfl

@[simp, grind =]
theorem queryVar_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (q : Q) :
    queryVar φQ S q = φQ q ⬝ᵥ S *ᵥ φQ q := by
  rfl

/-- Query observation law `N(m_q, v_q)` for a query feature map `φQ`. -/
def queryLaw {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ) (q : Q) : Measure ℝ :=
  projLaw μ S (φQ q)

theorem queryLaw_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ) (q : Q) :
    queryLaw φQ μ S q = projLaw μ S (φQ q) := by
  rfl

@[simp, grind =]
theorem queryLaw_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ) (q : Q) :
    queryLaw φQ μ S q = gaussianReal ⟪φQ q, μ⟫_ℝ (φQ q ⬝ᵥ S *ᵥ φQ q).toNNReal := by
  rfl

instance instIsProbabilityMeasureQueryLaw {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ) (q : Q) :
    IsProbabilityMeasure (queryLaw φQ μ S q) :=
  instIsProbabilityMeasureProjLaw μ S (φQ q)

/-- Pushforward law of the query observation `ξ ↦ ⟪φQ q, ξ⟫_ℝ` under
`multivariateGaussian μ S`. -/
theorem map_query_multivariateGaussian {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ : EuclideanSpace ℝ (Fin M)) {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) (q : Q) :
    (multivariateGaussian μ S).map (fun ξ ↦ ⟪φQ q, ξ⟫_ℝ) = queryLaw φQ μ S q :=
  map_inner_multivariateGaussian μ hS (φQ q)

/-- Canonical `HasLaw` statement for the query observation `ξ ↦ ⟪φQ q, ξ⟫_ℝ`. -/
theorem hasLaw_query_multivariateGaussian {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) (q : Q) :
    HasLaw (fun ξ ↦ ⟪φQ q, ξ⟫_ℝ) (queryLaw φQ μ S q) (multivariateGaussian μ S) :=
  hasLaw_inner_multivariateGaussian μ hS (φQ q)

/-- Two positive-semidefinite models yield the same query observation law at `q` iff their query
means and query variances agree. -/
theorem queryLaw_eq_iff {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin M)) {S₁ S₂ : Matrix (Fin M) (Fin M) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (q : Q) :
    queryLaw φQ μ₁ S₁ q = queryLaw φQ μ₂ S₂ q ↔
      queryMean φQ μ₁ q = queryMean φQ μ₂ q ∧ queryVar φQ S₁ q = queryVar φQ S₂ q := by
  rw [queryLaw_def, queryLaw_def, projLaw_def, projLaw_def, gaussianReal_ext_iff,
    ← queryMean_def, ← queryMean_def, ← queryVar_def, ← queryVar_def]
  refine and_congr_right fun _ ↦ ?_
  have h1 : 0 ≤ queryVar φQ S₁ q := projVar_nonneg hS₁ (φQ q)
  have h2 : 0 ≤ queryVar φQ S₂ q := projVar_nonneg hS₂ (φQ q)
  rw [← NNReal.coe_inj, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]

end ObservationLaw

/-! ### 3. Worst-Case Mean-Plus-Standard-Deviation Risk -/

section DRORisk

/-- Worst-case mean-plus-standard-deviation risk `wᵀ μ + c √(wᵀ S w)`. -/
def droRisk {M : ℕ} (c : ℝ) (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (w : EuclideanSpace ℝ (Fin M)) : ℝ :=
  projMean μ w + c * Real.sqrt (projVar S w)

theorem droRisk_def {M : ℕ} (c : ℝ) (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (w : EuclideanSpace ℝ (Fin M)) :
    droRisk c μ S w = projMean μ w + c * Real.sqrt (projVar S w) := by
  rfl

@[simp, grind =]
theorem droRisk_apply {M : ℕ} (c : ℝ) (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (w : EuclideanSpace ℝ (Fin M)) :
    droRisk c μ S w = ⟪w, μ⟫_ℝ + c * Real.sqrt (w ⬝ᵥ S *ᵥ w) := by
  rfl

/-- Joint continuity of `droRisk c θ.1 θ.2 w` in `(μ, S)`. -/
theorem continuous_droRisk {M : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin M)) :
    Continuous fun θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ ↦
      droRisk c θ.1 θ.2 w := by
  simp only [droRisk_def]
  exact (continuous_projMean_left w).comp continuous_fst |>.add
    (continuous_const.mul ((continuous_projVar_left w).comp continuous_snd).sqrt)

/-- Joint continuity of `droRisk` in all arguments `(c, μ, S, w)`. -/
theorem continuous_droRisk_prod {M : ℕ} :
    Continuous fun p :
      ℝ × EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ × EuclideanSpace ℝ (Fin M) ↦
      droRisk p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [droRisk_def]
  have hmean : Continuous fun p :
      ℝ × EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ × EuclideanSpace ℝ (Fin M) ↦
      projMean p.2.1 p.2.2.2 :=
    continuous_projMean.comp (continuous_snd.fst.prodMk continuous_snd.snd.snd)
  have hvar : Continuous fun p :
      ℝ × EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ × EuclideanSpace ℝ (Fin M) ↦
      projVar p.2.2.1 p.2.2.2 :=
    continuous_projVar.comp (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd)
  exact hmean.add (continuous_fst.mul hvar.sqrt)

/-- Positive homogeneity of `droRisk` in the direction vector `w` for `0 ≤ a`. -/
theorem droRisk_const_mul {M : ℕ} (c : ℝ) (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) {a : ℝ} (ha : 0 ≤ a)
    (w : EuclideanSpace ℝ (Fin M)) :
    droRisk c μ S (a • w) = a * droRisk c μ S w := by
  rw [droRisk_def, droRisk_def, projMean_smul_right, projVar_smul_right,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  ring

theorem droRisk_add_left {M : ℕ} (c : ℝ) (μ b : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (w : EuclideanSpace ℝ (Fin M)) :
    droRisk c (μ + b) S w = droRisk c μ S w + ⟪w, b⟫_ℝ := by
  rw [droRisk_def, droRisk_def, projMean_add_left, projMean_apply, projMean_apply]
  ring

theorem droRisk_mono_c {M : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (μ : EuclideanSpace ℝ (Fin M)) (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    droRisk c₁ μ S w ≤ droRisk c₂ μ S w := by
  rw [droRisk_def, droRisk_def]
  gcongr

theorem droRisk_mono_cov {M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (μ : EuclideanSpace ℝ (Fin M)) {S₁ S₂ : Matrix (Fin M) (Fin M) ℝ}
    (hS : (S₂ - S₁).PosSemidef) (w : EuclideanSpace ℝ (Fin M)) :
    droRisk c μ S₁ w ≤ droRisk c μ S₂ w := by
  rw [droRisk_def, droRisk_def]
  have hv := projVar_mono hS w
  gcongr

/-- Subadditivity of `droRisk` in `w` for `0 ≤ c` and positive-semidefinite `S`. -/
theorem droRisk_add_le {M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (μ : EuclideanSpace ℝ (Fin M)) {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef)
    (w₁ w₂ : EuclideanSpace ℝ (Fin M)) :
    droRisk c μ S (w₁ + w₂) ≤ droRisk c μ S w₁ + droRisk c μ S w₂ := by
  rw [droRisk_def, droRisk_def, droRisk_def, projMean_add_right,
    projVar_eq_norm_sq_sqrt hS (w₁ + w₂), projVar_eq_norm_sq_sqrt hS w₁,
    projVar_eq_norm_sq_sqrt hS w₂, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), map_add]
  have htri := norm_add_le
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) w₁)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) w₂)
  nlinarith

end DRORisk

end Papers.arxiv_2610_34493
