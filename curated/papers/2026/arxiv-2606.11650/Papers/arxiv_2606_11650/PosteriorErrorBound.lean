module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Handi Zhang, Adrienne M. Propp, Brooks
   Kinch, Houman Owhadi, Nathaniel Trask, "Structure-Preserving Neural Surrogates with Tractable
   Uncertainty Quantification", arXiv:2606.11650 (v1), https://arxiv.org/abs/2606.11650.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Process Optimal Recovery and RKHS Posterior Flux Error Bounds

Formalizes Subsections 2.3 and 4.4 of `arXiv:2606.11650v1`: scalar kernels and cross-Gram matrices
of `RKHS ℝ H X ℝ`, GP conditional mean and Schur-complement covariance, RKHS regularized optimal
recovery and the Representer theorem via Pythagorean completion of squares, weighted boundary flux
functionals and estimators, and multivariate Gaussian MSE bounds (full posterior covariance and
diagonal standard-deviation forms), specialized also to `RKHS.OfKernel` over subsets `𝒳 ⊆ ℝ^p`.

## Main declarations

* `Papers.arxiv_2606_11650.rkhsScalarKernel`, `Papers.arxiv_2606_11650.rkhsCrossMatrix`,
  `Papers.arxiv_2606_11650.inner_sum_kerFun_eq_dotProduct_mulVec`,
  `Papers.arxiv_2606_11650.posSemidef_rkhsCrossMatrix_self`: scalar kernel, cross-Gram matrix,
  finite reproducing identity, and Gram positive semidefiniteness.
* `Papers.arxiv_2606_11650.gpJointCov`, `Papers.arxiv_2606_11650.gpJointCov_condMean`,
  `Papers.arxiv_2606_11650.gpJointCov_condCov`,
  `Papers.arxiv_2606_11650.gpJointCov_condKernel_noisy`,
  `Papers.arxiv_2606_11650.gpJointCov_condKernel_noiseless`,
  `Papers.arxiv_2606_11650.rkhsRegMatrix`,
  `Papers.arxiv_2606_11650.optimalRecoveryEstimator`,
  `Papers.arxiv_2606_11650.optimalRecoveryObjective`,
  `Papers.arxiv_2606_11650.optimalRecoveryObjective_eq_pythagorean`,
  `Papers.arxiv_2606_11650.isUniqueMinimizer_optimalRecoveryEstimator`: GP conditioning and RKHS
  regularized optimal recovery / Representer theorem.
* `Papers.arxiv_2606_11650.boundaryFluxFunctional`,
  `Papers.arxiv_2606_11650.boundaryFluxEstimator`,
  `Papers.arxiv_2606_11650.boundaryFluxError`: weighted boundary flux functional, estimator,
  error, and row-vector specialization.
* `Papers.arxiv_2606_11650.posteriorCovMatrix`,
  `Papers.arxiv_2606_11650.posteriorPointwiseStd`, `Papers.arxiv_2606_11650.detFluxError`,
  `Papers.arxiv_2606_11650.noiseFluxError`, `Papers.arxiv_2606_11650.detErrorRepresenter`,
  `Papers.arxiv_2606_11650.norm_sq_detErrorRepresenter_eq`,
  `Papers.arxiv_2606_11650.posSemidef_posteriorCovMatrix`,
  `Papers.arxiv_2606_11650.quadForm_posteriorCovMatrix_le_sq_sum_std`,
  `Papers.arxiv_2606_11650.integrable_sq_boundaryFluxError`,
  `Papers.arxiv_2606_11650.integral_sq_boundaryFluxError_eq`,
  `Papers.arxiv_2606_11650.integral_sq_boundaryFluxError_le_posteriorCov`,
  `Papers.arxiv_2606_11650.integral_sq_boundaryFluxError_le_diagStd`,
  `Papers.arxiv_2606_11650.integral_sq_boundaryFluxError_ofKernel_le_posteriorCov`,
  `Papers.arxiv_2606_11650.integral_sq_boundaryFluxError_ofKernel_le_diagStd`: deterministic
  error representer, Gaussian MSE identities, posterior covariance and diagonal MSE bounds, and
  concrete `𝒳 ⊆ ℝ^p` kernel specialization.

## Source correspondence

* `main.tex` (`arXiv:2606.11650v1`): `\label{subsec:orp_gp}`, `\label{eq:gp_post_noise}`
  (`main.tex:253-316`); `\label{prop:F}`
  (`main.tex:857-869`); `\label{theorem:error}`, `\label{eq:post_std}`
  (`main.tex:872-1038`).

## Formalization Notes
None in this module.
-/
public section
namespace Papers.arxiv_2606_11650
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace

/-! ### 1. Scalar Kernel and Cross-Gram Matrices of a Real RKHS -/
section ScalarKernel
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Scalar reproducing kernel `K(x, y) = (RKHS.kernel H x y) 1` of `RKHS ℝ H X ℝ`. -/
noncomputable def rkhsScalarKernel (x y : X) : ℝ := RKHS.kernel H x y 1
theorem rkhsScalarKernel_def (x y : X) : rkhsScalarKernel H x y = RKHS.kernel H x y 1 := by rfl
/-- Evaluation of the unit scalar kernel section `RKHS.kerFun H y 1` at `x` equals
`rkhsScalarKernel H x y`. -/
theorem kerFun_one_eval (y x : X) :
    RKHS.kerFun H y 1 x = rkhsScalarKernel H x y := by rw [RKHS.kerFun_apply, rkhsScalarKernel_def]

private lemma inner_kerFun_one_right (f : H) (x : X) : ⟪f, RKHS.kerFun H x 1⟫_ℝ = f x := by
  simp [RKHS.inner_kerFun]

/-- Symmetry `K(x, y) = K(y, x)` of the scalar reproducing kernel of `H`. -/
theorem rkhsScalarKernel_symm (x y : X) : rkhsScalarKernel H x y = rkhsScalarKernel H y x := by
  rw [← kerFun_one_eval H y x, ← inner_kerFun_one_right H (RKHS.kerFun H y 1) x,
    ← kerFun_one_eval H x y, ← inner_kerFun_one_right H (RKHS.kerFun H x 1) y, real_inner_comm]

/-- Inner product of two scalar kernel sections `⟪K(x, ·), K(y, ·)⟫_H = K(x, y)`. -/
theorem inner_kerFun_one_kerFun_one_eq (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = rkhsScalarKernel H x y := by
  rw [inner_kerFun_one_right, kerFun_one_eval, rkhsScalarKernel_symm]

/-- Cross-Gram matrix `K(Z, X)` on index types `ι` and `κ` with `(i, j)`-entry `K(Z i, X_pts j)`. -/
noncomputable def rkhsCrossMatrix {ι κ : Type*} (Z : ι → X) (X_pts : κ → X) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ rkhsScalarKernel H (Z i) (X_pts j)
theorem rkhsCrossMatrix_def {ι κ : Type*} (Z : ι → X) (X_pts : κ → X) :
    rkhsCrossMatrix H Z X_pts = Matrix.of fun i j ↦ rkhsScalarKernel H (Z i) (X_pts j) := by rfl
@[simp, grind =] theorem rkhsCrossMatrix_apply {ι κ : Type*} (Z : ι → X) (X_pts : κ → X) (i : ι)
    (j : κ) : rkhsCrossMatrix H Z X_pts i j = rkhsScalarKernel H (Z i) (X_pts j) := by rfl

/-- Transpose relation `K(Z, X)ᵀ = K(X, Z)` for cross-Gram matrices. -/
@[simp] theorem transpose_rkhsCrossMatrix {ι κ : Type*} (Z : ι → X) (X_pts : κ → X) :
    (rkhsCrossMatrix H Z X_pts)ᵀ = rkhsCrossMatrix H X_pts Z := by
  ext j i; simp [rkhsScalarKernel_symm H]

/-- Conjugate-transpose relation `K(Z, X)ᴴ = K(X, Z)` for real cross-Gram matrices. -/
theorem conjTranspose_rkhsCrossMatrix {ι κ : Type*} (Z : ι → X) (X_pts : κ → X) :
    (rkhsCrossMatrix H Z X_pts)ᴴ = rkhsCrossMatrix H X_pts Z := by
  rw [conjTranspose_eq_transpose_of_trivial, transpose_rkhsCrossMatrix]

/-- Finite reproducing identity (`eq:finite-reproducing-identity`):
`⟪∑_i a_i K(z_i, ·), ∑_j b_j K(x_j, ·)⟫_H = aᵀ K_{ZX} b`. -/
theorem inner_sum_kerFun_eq_dotProduct_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Z : ι → X) (X_pts : κ → X) (a : ι → ℝ) (b : κ → ℝ) :
    ⟪∑ i : ι, a i • RKHS.kerFun H (Z i) 1, ∑ j : κ, b j • RKHS.kerFun H (X_pts j) 1⟫_ℝ =
      a ⬝ᵥ (rkhsCrossMatrix H Z X_pts *ᵥ b) := by
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_kerFun_one_kerFun_one_eq, dotProduct, mulVec, rkhsCrossMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of the diagonal Gram matrix `K(X, X)` for any finite point family. -/
theorem posSemidef_rkhsCrossMatrix_self {ι : Type*} [Finite ι] (X_pts : ι → X) :
    (rkhsCrossMatrix H X_pts X_pts).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg (conjTranspose_rkhsCrossMatrix H X_pts X_pts)
    fun a ↦ ?_
  rw [star_trivial, ← inner_sum_kerFun_eq_dotProduct_mulVec H X_pts X_pts a a,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The scalar reproducing kernel `rkhsScalarKernel H` satisfies `RKHS.IsPsdKernel`. -/
theorem isPsdKernel_rkhsScalarKernel : RKHS.IsPsdKernel (rkhsScalarKernel H) := by
  rw [RKHS.isPsdKernel_iff]; refine ⟨rkhsScalarKernel_symm H, fun _ X_pts ↦ ?_⟩
  have heq : RKHS.gramMatrix (rkhsScalarKernel H) X_pts = rkhsCrossMatrix H X_pts X_pts := by
    ext i j; simp
  rw [heq]; exact posSemidef_rkhsCrossMatrix_self H X_pts
end ScalarKernel

/-! ### 2. GP Posterior Conditioning and RKHS Regularized Optimal Recovery -/
section GPConditioning
variable {M N : ℕ} (K_ZZ : Matrix (Fin M) (Fin M) ℝ) (K_ZX : Matrix (Fin M) (Fin N) ℝ)
  (K_XZ : Matrix (Fin N) (Fin M) ℝ)

/-- Joint covariance matrix `[[K_ZZ, K_ZX], [K_XZ, K_XX + σ_ε^2 I]]` on `(Fin M) ⊕ (Fin N)` for
test vector `f_* = f(Z)` (`Sum.inl`) and training observations `Y` (`Sum.inr`). -/
def gpJointCov (K_XX : Matrix (Fin N) (Fin N) ℝ) (σ_ε : ℝ) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℝ :=
  Matrix.fromBlocks K_ZZ K_ZX K_XZ (K_XX + σ_ε ^ 2 • 1)
theorem gpJointCov_def (K_XX : Matrix (Fin N) (Fin N) ℝ) (σ_ε : ℝ) :
    gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε =
      Matrix.fromBlocks K_ZZ K_ZX K_XZ (K_XX + σ_ε ^ 2 • 1) := by rfl

/-- Zero-prior GP conditional mean `μ_* = K_ZX (K_XX + σ_ε^2 I)⁻¹ Y` when `K_XX + σ_ε^2 I > 0`. -/
theorem gpJointCov_condMean {K_XX : Matrix (Fin N) (Fin N) ℝ} {σ_ε : ℝ}
    (hA : (K_XX + σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef) (Y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace.gaussianCondMean 0 (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε) Y =
      toLp 2 ((K_ZX * (K_XX + σ_ε ^ 2 • 1)⁻¹) *ᵥ Y.ofLp) := by
  have h12 : (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε).submatrix Sum.inl Sum.inr = K_ZX := by
    ext i j; rfl
  have h22 : (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε).submatrix Sum.inr Sum.inr =
      K_XX + σ_ε ^ 2 • 1 := by ext i j; rfl
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 (h22 ▸ hA) Y, map_zero, Prod.fst_zero,
    Prod.snd_zero, zero_add, sub_zero, h12, h22]; rfl

/-- GP Schur-complement posterior covariance `Σ_* = K_ZZ - K_ZX (K_XX + σ_ε^2 I)⁻¹ K_XZ`. -/
theorem gpJointCov_condCov {K_XX : Matrix (Fin N) (Fin N) ℝ} {σ_ε : ℝ}
    (hA : (K_XX + σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef) :
    Matrix.gaussianCondCov (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε) =
      K_ZZ - K_ZX * (K_XX + σ_ε ^ 2 • 1)⁻¹ * K_XZ := by
  have h11 : (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε).submatrix Sum.inl Sum.inl = K_ZZ := by
    ext i j; rfl
  have h12 : (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε).submatrix Sum.inl Sum.inr = K_ZX := by
    ext i j; rfl
  have h21 : (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε).submatrix Sum.inr Sum.inl = K_XZ := by
    ext i j; rfl
  have h22 : (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε).submatrix Sum.inr Sum.inr =
      K_XX + σ_ε ^ 2 • 1 := by ext i j; rfl
  rw [Matrix.gaussianCondCov_of_posDef (h22 ▸ hA), h11, h12, h22, h21]

/-- Noisy GP posterior mean and covariance (`eq:gp_post_noise`, `0 < σ_ε`) for PSD `K_XX`. -/
theorem gpJointCov_noisy {K_XX : Matrix (Fin N) (Fin N) ℝ} (hK : K_XX.PosSemidef) {σ_ε : ℝ}
    (hσ : 0 < σ_ε) (Y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace.gaussianCondMean 0 (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε) Y =
        toLp 2 ((K_ZX * (K_XX + σ_ε ^ 2 • 1)⁻¹) *ᵥ Y.ofLp) ∧
      Matrix.gaussianCondCov (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε) =
        K_ZZ - K_ZX * (K_XX + σ_ε ^ 2 • 1)⁻¹ * K_XZ := by
  have hA := Matrix.PosDef.posSemidef_add hK (PosDef.one.smul (sq_pos_of_pos hσ))
  exact ⟨gpJointCov_condMean K_ZZ K_ZX K_XZ hA Y, gpJointCov_condCov K_ZZ K_ZX K_XZ hA⟩

/-- Noiseless GP posterior mean and covariance (`eq:gp_post`, `σ_ε = 0`) when `K_XX.PosDef`. -/
theorem gpJointCov_noiseless {K_XX : Matrix (Fin N) (Fin N) ℝ} (hK : K_XX.PosDef)
    (Y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace.gaussianCondMean 0 (gpJointCov K_ZZ K_ZX K_XZ K_XX 0) Y =
        toLp 2 ((K_ZX * K_XX⁻¹) *ᵥ Y.ofLp) ∧
      Matrix.gaussianCondCov (gpJointCov K_ZZ K_ZX K_XZ K_XX 0) = K_ZZ - K_ZX * K_XX⁻¹ * K_XZ := by
  have hA : (K_XX + (0 : ℝ) ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by simpa using hK
  exact ⟨by simpa using gpJointCov_condMean K_ZZ K_ZX K_XZ hA Y,
    by simpa using gpJointCov_condCov K_ZZ K_ZX K_XZ hA⟩

/-- Conditional GP posterior law `gaussianCondKernel 0 (gpJointCov ...) Y = N(μ_*, Σ_*)` in the
noisy setting (`eq:gp_post_noise`, `0 < σ_ε`). -/
theorem gpJointCov_condKernel_noisy {K_XX : Matrix (Fin N) (Fin N) ℝ} (hK : K_XX.PosSemidef)
    {σ_ε : ℝ} (hσ : 0 < σ_ε) (Y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace.gaussianCondKernel 0 (gpJointCov K_ZZ K_ZX K_XZ K_XX σ_ε) Y =
      multivariateGaussian (toLp 2 ((K_ZX * (K_XX + σ_ε ^ 2 • 1)⁻¹) *ᵥ Y.ofLp))
        (K_ZZ - K_ZX * (K_XX + σ_ε ^ 2 • 1)⁻¹ * K_XZ) := by
  rw [EuclideanSpace.gaussianCondKernel_apply]
  have h := gpJointCov_noisy K_ZZ K_ZX K_XZ hK hσ Y
  rw [h.1, h.2]

/-- Conditional GP posterior law `gaussianCondKernel 0 (gpJointCov ...) Y = N(μ_*, Σ_*)` in the
noiseless setting (`eq:gp_post`, `K_XX.PosDef`). -/
theorem gpJointCov_condKernel_noiseless {K_XX : Matrix (Fin N) (Fin N) ℝ} (hK : K_XX.PosDef)
    (Y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace.gaussianCondKernel 0 (gpJointCov K_ZZ K_ZX K_XZ K_XX 0) Y =
      multivariateGaussian (toLp 2 ((K_ZX * K_XX⁻¹) *ᵥ Y.ofLp))
        (K_ZZ - K_ZX * K_XX⁻¹ * K_XZ) := by
  rw [EuclideanSpace.gaussianCondKernel_apply]
  have h := gpJointCov_noiseless K_ZZ K_ZX K_XZ hK Y
  rw [h.1, h.2]
end GPConditioning

section RKHSObjective
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
/-- Regularized RKHS optimal recovery objective `J(g) = ‖g‖_H^2 + σ_ε⁻² ∑_i (g(x_i) - Y_i)^2`. -/
noncomputable def optimalRecoveryObjective {N : ℕ} (X_pts : Fin N → X) (σ_ε : ℝ)
    (Y : Fin N → ℝ) (g : H) : ℝ := ‖g‖ ^ 2 + (σ_ε ^ 2)⁻¹ * ∑ i : Fin N, (g (X_pts i) - Y i) ^ 2
theorem optimalRecoveryObjective_def {N : ℕ} (X_pts : Fin N → X) (σ_ε : ℝ) (Y : Fin N → ℝ)
    (g : H) : optimalRecoveryObjective H X_pts σ_ε Y g =
      ‖g‖ ^ 2 + (σ_ε ^ 2)⁻¹ * ∑ i : Fin N, (g (X_pts i) - Y i) ^ 2 := by rfl
end RKHSObjective

section OptimalRecovery
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] {N : ℕ}

/-- Regularized training kernel matrix `A = K(X, X) + σ_ε^2 I` on `Fin N`. -/
noncomputable def rkhsRegMatrix (X_pts : Fin N → X) (σ_ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  rkhsCrossMatrix H X_pts X_pts + σ_ε ^ 2 • 1
theorem rkhsRegMatrix_def (X_pts : Fin N → X) (σ_ε : ℝ) :
    rkhsRegMatrix H X_pts σ_ε = rkhsCrossMatrix H X_pts X_pts + σ_ε ^ 2 • 1 := by rfl

/-- Symmetry of `(rkhsRegMatrix H X_pts σ_ε)⁻¹`. -/
theorem transpose_inv_rkhsRegMatrix (X_pts : Fin N → X) (σ_ε : ℝ) :
    (rkhsRegMatrix H X_pts σ_ε)⁻¹ᵀ = (rkhsRegMatrix H X_pts σ_ε)⁻¹ := by
  rw [transpose_nonsing_inv]
  have hsymm : (rkhsRegMatrix H X_pts σ_ε)ᵀ = rkhsRegMatrix H X_pts σ_ε := by
    rw [rkhsRegMatrix_def, transpose_add, transpose_rkhsCrossMatrix, transpose_smul, transpose_one]
  rw [hsymm]

/-- Positive definiteness of `A = K(X, X) + σ_ε^2 I` for `0 < σ_ε`. -/
theorem posDef_rkhsRegMatrix (X_pts : Fin N → X) {σ_ε : ℝ} (hσ : 0 < σ_ε) :
    (rkhsRegMatrix H X_pts σ_ε).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_rkhsCrossMatrix_self H X_pts)
    (PosDef.one.smul (sq_pos_of_pos hσ))

/-- Invertibility (`IsUnit`) of `rkhsRegMatrix H X_pts σ_ε` for `0 < σ_ε`. -/
theorem isUnit_rkhsRegMatrix (X_pts : Fin N → X) {σ_ε : ℝ} (hσ : 0 < σ_ε) :
    IsUnit (rkhsRegMatrix H X_pts σ_ε) := (posDef_rkhsRegMatrix H X_pts hσ).isUnit

/-- RKHS optimal recovery estimator `f̂ = ∑_{i=1}^N (A⁻¹ Y)_i K(x_i, ·)` in `H`. -/
noncomputable def optimalRecoveryEstimator (X_pts : Fin N → X) (σ_ε : ℝ) (Y : Fin N → ℝ) : H :=
  ∑ i : Fin N, ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) i • RKHS.kerFun H (X_pts i) 1
theorem optimalRecoveryEstimator_def {N : ℕ} (X_pts : Fin N → X) (σ_ε : ℝ) (Y : Fin N → ℝ) :
    optimalRecoveryEstimator H X_pts σ_ε Y =
      ∑ i : Fin N, ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) i • RKHS.kerFun H (X_pts i) 1 := by rfl

/-- Pointwise evaluation formula `f̂(z) = K(z, X) (K(X, X) + σ_ε^2 I)⁻¹ Y`. -/
theorem optimalRecoveryEstimator_apply {N : ℕ} (X_pts : Fin N → X) (σ_ε : ℝ) (Y : Fin N → ℝ)
    (z : X) : optimalRecoveryEstimator H X_pts σ_ε Y z =
      (fun i ↦ rkhsScalarKernel H z (X_pts i)) ⬝ᵥ ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) := by
  rw [← inner_kerFun_one_right H _ z, optimalRecoveryEstimator_def, sum_inner]
  simp only [real_inner_smul_left, inner_kerFun_one_kerFun_one_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [rkhsScalarKernel_symm H (X_pts i) z, mul_comm]

/-- Vectorized evaluation `f̂(Z) = K(Z, X) (K(X, X) + σ_ε^2 I)⁻¹ Y` on `Z : Fin M → X`. -/
theorem optimalRecoveryEstimator_comp_eq_mulVec {M N : ℕ} (Z : Fin M → X) (X_pts : Fin N → X)
    (σ_ε : ℝ) (Y : Fin N → ℝ) : (fun m ↦ optimalRecoveryEstimator H X_pts σ_ε Y (Z m)) =
      rkhsCrossMatrix H Z X_pts *ᵥ ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) := by
  ext m; rw [optimalRecoveryEstimator_apply]; rfl

private theorem dotProduct_self_eq_sum_sq {N : ℕ} (u : Fin N → ℝ) :
    u ⬝ᵥ u = ∑ i : Fin N, (u i) ^ 2 := by simp [dotProduct, sq]

/-- Exact Pythagorean completion-of-squares identity for regularized RKHS optimal recovery:
`J(g) = Yᵀ A⁻¹ Y + ‖g - f̂‖_H^2 + σ_ε⁻² ∑_i ((g - f̂)(x_i))^2` for `0 < σ_ε` and all `g : H`. -/
theorem optimalRecoveryObjective_eq_pythagorean {N : ℕ} (X_pts : Fin N → X) {σ_ε : ℝ}
    (hσ : 0 < σ_ε) (Y : Fin N → ℝ) (g : H) :
    optimalRecoveryObjective H X_pts σ_ε Y g = Y ⬝ᵥ ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) +
      ‖g - optimalRecoveryEstimator H X_pts σ_ε Y‖ ^ 2 +
      (σ_ε ^ 2)⁻¹ * ∑ i : Fin N, ((g - optimalRecoveryEstimator H X_pts σ_ε Y) (X_pts i)) ^ 2 := by
  let A := rkhsRegMatrix H X_pts σ_ε; let K := rkhsCrossMatrix H X_pts X_pts; let c := A⁻¹ *ᵥ Y
  let f_hat := optimalRecoveryEstimator H X_pts σ_ε Y; let δ := g - f_hat
  have hA_det := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_rkhsRegMatrix H X_pts hσ)
  have hσ2 : σ_ε ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hAc : K *ᵥ c + σ_ε ^ 2 • c = Y := by
    calc K *ᵥ c + σ_ε ^ 2 • c
        = (K + σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ c := by
            rw [add_mulVec, smul_mulVec, one_mulVec]
      _ = (A * A⁻¹) *ᵥ Y := by dsimp [A, K, c, rkhsRegMatrix]; rw [mulVec_mulVec]
      _ = Y := by rw [mul_nonsing_inv A hA_det, one_mulVec]
  have hf_eval := optimalRecoveryEstimator_comp_eq_mulVec H X_pts X_pts σ_ε Y
  have hg_eq : g = f_hat + δ := (add_sub_cancel f_hat g).symm
  have hnorm_g : ‖g‖ ^ 2 = c ⬝ᵥ (K *ᵥ c) + 2 * (c ⬝ᵥ fun i ↦ δ (X_pts i)) + ‖δ‖ ^ 2 := by
    rw [hg_eq, norm_add_sq_real, ← real_inner_self_eq_norm_sq]; dsimp [f_hat, c, K, A]
    rw [optimalRecoveryEstimator_def, inner_sum_kerFun_eq_dotProduct_mulVec, sum_inner]
    simp only [real_inner_smul_left, dotProduct]
    have hsum_inner :
        (∑ x : Fin N, ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) x *
          ⟪RKHS.kerFun H (X_pts x) 1, δ⟫_ℝ) =
          ∑ x : Fin N, ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) x * δ (X_pts x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [real_inner_comm, inner_kerFun_one_right]
    rw [hsum_inner]
  have hmisfit : ∑ i : Fin N, (g (X_pts i) - Y i) ^ 2 =
      σ_ε ^ 4 * (c ⬝ᵥ c) - 2 * σ_ε ^ 2 * (c ⬝ᵥ fun i ↦ δ (X_pts i)) +
        ∑ i : Fin N, (δ (X_pts i)) ^ 2 := by
    have hpt : ∀ i : Fin N, g (X_pts i) - Y i = δ (X_pts i) - σ_ε ^ 2 * c i := fun i ↦ by
      have hi := congrFun hAc i; have hfi := congrFun hf_eval i
      have hgi : g (X_pts i) = f_hat (X_pts i) + δ (X_pts i) := by
        simpa [RKHS.coe_add] using congrFun (congrArg DFunLike.coe hg_eq) (X_pts i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hfi; linarith
    simp_rw [hpt]
    have hsum : ∑ i : Fin N, (δ (X_pts i) - σ_ε ^ 2 * c i) ^ 2 = ∑ i : Fin N,
        ((σ_ε ^ 2) ^ 2 * (c i) ^ 2 - 2 * σ_ε ^ 2 * (c i * δ (X_pts i)) + (δ (X_pts i)) ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← dotProduct_self_eq_sum_sq c]; simp only [dotProduct]; ring
  have hquad : c ⬝ᵥ (K *ᵥ c) + σ_ε ^ 2 * (c ⬝ᵥ c) = Y ⬝ᵥ c := by
    have h1 : c ⬝ᵥ (K *ᵥ c + σ_ε ^ 2 • c) = c ⬝ᵥ Y := by rw [hAc]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm c Y] at h1; exact h1
  rw [optimalRecoveryObjective_def, hnorm_g, hmisfit]
  change c ⬝ᵥ (K *ᵥ c) + 2 * (c ⬝ᵥ fun i ↦ δ (X_pts i)) + ‖δ‖ ^ 2 +
      (σ_ε ^ 2)⁻¹ * (σ_ε ^ 4 * (c ⬝ᵥ c) - 2 * σ_ε ^ 2 * (c ⬝ᵥ fun i ↦ δ (X_pts i)) +
        ∑ i : Fin N, (δ (X_pts i)) ^ 2) =
      Y ⬝ᵥ c + ‖δ‖ ^ 2 + (σ_ε ^ 2)⁻¹ * ∑ i : Fin N, (δ (X_pts i)) ^ 2
  have hlin : c ⬝ᵥ (K *ᵥ c) + 2 * (c ⬝ᵥ fun i ↦ δ (X_pts i)) + ‖δ‖ ^ 2 +
      (σ_ε ^ 2)⁻¹ * (σ_ε ^ 4 * (c ⬝ᵥ c) - 2 * σ_ε ^ 2 * (c ⬝ᵥ fun i ↦ δ (X_pts i)) +
        ∑ i : Fin N, (δ (X_pts i)) ^ 2) =
      (c ⬝ᵥ (K *ᵥ c) + σ_ε ^ 2 * (c ⬝ᵥ c)) + ‖δ‖ ^ 2 +
        (σ_ε ^ 2)⁻¹ * ∑ i : Fin N, (δ (X_pts i)) ^ 2 := by field_simp [hσ2]; ring
  rw [hlin, hquad]

/-- Closed-form minimum value `J(f̂) = Yᵀ (K(X, X) + σ_ε^2 I)⁻¹ Y` for `0 < σ_ε`. -/
theorem optimalRecoveryObjective_optimalRecoveryEstimator {N : ℕ} (X_pts : Fin N → X) {σ_ε : ℝ}
    (hσ : 0 < σ_ε) (Y : Fin N → ℝ) :
    optimalRecoveryObjective H X_pts σ_ε Y (optimalRecoveryEstimator H X_pts σ_ε Y) =
      Y ⬝ᵥ ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) := by
  rw [optimalRecoveryObjective_eq_pythagorean H X_pts hσ Y]; simp

/-- Global optimality `Yᵀ A⁻¹ Y ≤ J(g)` of `optimalRecoveryEstimator` for `0 < σ_ε`. -/
theorem le_optimalRecoveryObjective {N : ℕ} (X_pts : Fin N → X) {σ_ε : ℝ} (hσ : 0 < σ_ε)
    (Y : Fin N → ℝ) (g : H) :
    Y ⬝ᵥ ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) ≤ optimalRecoveryObjective H X_pts σ_ε Y g := by
  rw [optimalRecoveryObjective_eq_pythagorean H X_pts hσ Y g]
  have h1 : 0 ≤ ‖g - optimalRecoveryEstimator H X_pts σ_ε Y‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (σ_ε ^ 2)⁻¹ *
      ∑ i : Fin N, ((g - optimalRecoveryEstimator H X_pts σ_ε Y) (X_pts i)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg σ_ε)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Representer and unique global optimality theorem: for `0 < σ_ε`, `optimalRecoveryEstimator`
is the unique global minimizer of `optimalRecoveryObjective` over `H`. -/
theorem isUniqueMinimizer_optimalRecoveryEstimator {N : ℕ} (X_pts : Fin N → X) {σ_ε : ℝ}
    (hσ : 0 < σ_ε) (Y : Fin N → ℝ) :
    IsLeast (Set.range (optimalRecoveryObjective H X_pts σ_ε Y))
        (Y ⬝ᵥ ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y)) ∧
      ∀ g : H, (∀ h : H, optimalRecoveryObjective H X_pts σ_ε Y g ≤
        optimalRecoveryObjective H X_pts σ_ε Y h) ↔ g = optimalRecoveryEstimator H X_pts σ_ε Y := by
  refine ⟨⟨⟨optimalRecoveryEstimator H X_pts σ_ε Y,
    optimalRecoveryObjective_optimalRecoveryEstimator H X_pts hσ Y⟩, ?_⟩,
    fun g ↦ ⟨fun hg ↦ ?_, fun hg h ↦ ?_⟩⟩
  · rintro _ ⟨g, rfl⟩; exact le_optimalRecoveryObjective H X_pts hσ Y g
  · have hle : optimalRecoveryObjective H X_pts σ_ε Y g ≤
        Y ⬝ᵥ ((rkhsRegMatrix H X_pts σ_ε)⁻¹ *ᵥ Y) := by
      simpa [optimalRecoveryObjective_optimalRecoveryEstimator H X_pts hσ Y] using
        hg (optimalRecoveryEstimator H X_pts σ_ε Y)
    rw [optimalRecoveryObjective_eq_pythagorean H X_pts hσ Y g] at hle
    have h2 : 0 ≤ (σ_ε ^ 2)⁻¹ *
        ∑ i : Fin N, ((g - optimalRecoveryEstimator H X_pts σ_ε Y) (X_pts i)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg σ_ε)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnorm0 : ‖g - optimalRecoveryEstimator H X_pts σ_ε Y‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  · subst hg; rw [optimalRecoveryObjective_optimalRecoveryEstimator H X_pts hσ Y]
    exact le_optimalRecoveryObjective H X_pts hσ Y h
end OptimalRecovery

/-! ### 3. Weighted Boundary Flux Functionals and Estimators -/
section BoundaryFluxFunctional
variable {X : Type*}

/-- Weighted linear boundary flux functional `F_Γ = L_v(f) = vᵀ f(Z) = ∑_{m=1}^M v_m f(z_m)`. -/
def boundaryFluxFunctional {M : ℕ} (v : Fin M → ℝ) (Z : Fin M → X) (f : X → ℝ) : ℝ :=
  ∑ m : Fin M, v m * f (Z m)
theorem boundaryFluxFunctional_def {M : ℕ} (v : Fin M → ℝ) (Z : Fin M → X) (f : X → ℝ) :
    boundaryFluxFunctional v Z f = ∑ m : Fin M, v m * f (Z m) := by rfl
@[simp, grind =] theorem boundaryFluxFunctional_eq_dotProduct {M : ℕ} (v : Fin M → ℝ)
    (Z : Fin M → X) (f : X → ℝ) : boundaryFluxFunctional v Z f = v ⬝ᵥ fun m ↦ f (Z m) := by rfl

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Plug-in RKHS optimal recovery estimator `F̂_Γ = vᵀ f̂(Z)` for the boundary flux functional. -/
noncomputable def boundaryFluxEstimator {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X)
    (σ_ε : ℝ) (v : Fin M → ℝ) (Y : Fin N → ℝ) : ℝ :=
  boundaryFluxFunctional v Z (optimalRecoveryEstimator H X_pts σ_ε Y)
theorem boundaryFluxEstimator_def {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (Y : Fin N → ℝ) : boundaryFluxEstimator H X_pts Z σ_ε v Y =
      boundaryFluxFunctional v Z (optimalRecoveryEstimator H X_pts σ_ε Y) := by rfl

/-- Closed-form matrix-vector expression `F̂_Γ = (vᵀ K_{ZX} A⁻¹) Y`. -/
theorem boundaryFluxEstimator_eq_vecMul_dotProduct {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X)
    (σ_ε : ℝ) (v : Fin M → ℝ) (Y : Fin N → ℝ) : boundaryFluxEstimator H X_pts Z σ_ε v Y =
      (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) ⬝ᵥ Y := by
  rw [boundaryFluxEstimator_def, boundaryFluxFunctional_eq_dotProduct,
    optimalRecoveryEstimator_comp_eq_mulVec, mulVec_mulVec, dotProduct_mulVec]

/-- Estimation error `e = F_Γ - F̂_Γ` of the weighted boundary flux functional. -/
noncomputable def boundaryFluxError {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (f : H) (Y : Fin N → ℝ) : ℝ :=
  boundaryFluxFunctional v Z f - boundaryFluxEstimator H X_pts Z σ_ε v Y
theorem boundaryFluxError_def {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (f : H) (Y : Fin N → ℝ) : boundaryFluxError H X_pts Z σ_ε v f Y =
      boundaryFluxFunctional v Z f - boundaryFluxEstimator H X_pts Z σ_ε v Y := by rfl

/-- Row-vector specialization of `boundaryFluxFunctional`, `boundaryFluxEstimator`, and
`boundaryFluxError` to row `v = R_Γ k` (`main.tex:865`). -/
theorem boundaryFlux_row {K : Type*} {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (R_Γ : Matrix K (Fin M) ℝ) (k : K) (f : H) (Y : Fin N → ℝ) :
    boundaryFluxFunctional (R_Γ k) Z f = (R_Γ *ᵥ fun m ↦ f (Z m)) k ∧
      boundaryFluxEstimator H X_pts Z σ_ε (R_Γ k) Y =
        (R_Γ *ᵥ fun m ↦ optimalRecoveryEstimator H X_pts σ_ε Y (Z m)) k ∧
      boundaryFluxError H X_pts Z σ_ε (R_Γ k) f Y = (R_Γ *ᵥ fun m ↦ f (Z m)) k -
        (R_Γ *ᵥ fun m ↦ optimalRecoveryEstimator H X_pts σ_ε Y (Z m)) k := ⟨rfl, rfl, rfl⟩
end BoundaryFluxFunctional

/-! ### 4. RKHS Posterior Covariance and Gaussian Mean-Squared Flux Error Bounds -/
section PosteriorErrorBound
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Posterior covariance matrix `Σ_Z = K(Z, Z) - K(Z, X) (K(X, X) + σ_ε^2 I)⁻¹ K(X, Z)` on `Z`. -/
noncomputable def posteriorCovMatrix {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  rkhsCrossMatrix H Z Z -
    rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹ * rkhsCrossMatrix H X_pts Z
theorem posteriorCovMatrix_def {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ) :
    posteriorCovMatrix H X_pts Z σ_ε = rkhsCrossMatrix H Z Z -
      rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹ * rkhsCrossMatrix H X_pts Z := by
  rfl

/-- Identification of `posteriorCovMatrix` with `Matrix.gaussianCondCov` of `gpJointCov`. -/
theorem posteriorCovMatrix_eq_gaussianCondCov {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X)
    {σ_ε : ℝ} (hA : (rkhsRegMatrix H X_pts σ_ε).PosDef) : posteriorCovMatrix H X_pts Z σ_ε =
      Matrix.gaussianCondCov (gpJointCov (rkhsCrossMatrix H Z Z) (rkhsCrossMatrix H Z X_pts)
        (rkhsCrossMatrix H X_pts Z) (rkhsCrossMatrix H X_pts X_pts) σ_ε) :=
  (gpJointCov_condCov (rkhsCrossMatrix H Z Z) (rkhsCrossMatrix H Z X_pts)
    (rkhsCrossMatrix H X_pts Z) hA).symm

/-- For any RKHS `H` and noise `σ_ε`, the joint prior-plus-noise covariance matrix `gpJointCov`
over test points `Z` and training points `X_pts` is positive semidefinite. -/
theorem posSemidef_gpJointCov_rkhs {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ) :
    (gpJointCov (rkhsCrossMatrix H Z Z) (rkhsCrossMatrix H Z X_pts)
      (rkhsCrossMatrix H X_pts Z) (rkhsCrossMatrix H X_pts X_pts) σ_ε).PosSemidef := by
  have hsum :
      gpJointCov (rkhsCrossMatrix H Z Z) (rkhsCrossMatrix H Z X_pts)
        (rkhsCrossMatrix H X_pts Z) (rkhsCrossMatrix H X_pts X_pts) σ_ε =
        rkhsCrossMatrix H (Sum.elim Z X_pts) (Sum.elim Z X_pts) +
          Matrix.fromBlocks (0 : Matrix (Fin M) (Fin M) ℝ) 0 0
            (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    ext (i | i) (j | j) <;>
      simp [gpJointCov_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hnoise :
      (Matrix.fromBlocks (0 : Matrix (Fin M) (Fin M) ℝ) 0 0
        (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext (i | i) (j | j) <;>
        simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    · simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, zero_add,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, ite_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hsq : v (Sum.inr i) * (σ_ε ^ 2 * v (Sum.inr i)) =
          σ_ε ^ 2 * (v (Sum.inr i) * v (Sum.inr i)) := by ring
      rw [hsq]
      exact mul_nonneg (sq_nonneg σ_ε) (mul_self_nonneg _)
  rw [hsum]
  exact (posSemidef_rkhsCrossMatrix_self H (Sum.elim Z X_pts)).add hnoise

/-- Regular conditional law of the test GP values `f_*` given noisy observations `Y` (`0 < σ_ε`)
equals the closed-form multivariate Gaussian `N(K_{ZX} A⁻¹ Y, Σ_Z)` almost surely (`eq:gp_post`,
`eq:gp_post_noise`). -/
theorem condDistrib_rkhs_eq_multivariateGaussian {M N : ℕ} {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsFiniteMeasure P]
    (X_pts : Fin N → X) (Z : Fin M → X) {σ_ε : ℝ} (hσ : 0 < σ_ε)
    {W_gp : Ω_prob → EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hW : HasLaw W_gp (multivariateGaussian 0 (gpJointCov (rkhsCrossMatrix H Z Z)
      (rkhsCrossMatrix H Z X_pts) (rkhsCrossMatrix H X_pts Z)
      (rkhsCrossMatrix H X_pts X_pts) σ_ε)) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (W_gp ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (W_gp ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (W_gp ω)).2)] fun y ↦
        multivariateGaussian
          (toLp 2 ((rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹) *ᵥ y.ofLp))
          (posteriorCovMatrix H X_pts Z σ_ε) := by
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian W_gp 0 hW
    (posSemidef_gpJointCov_rkhs H X_pts Z σ_ε)
  filter_upwards [hcond] with y hy
  rw [hy, gpJointCov_condKernel_noisy (rkhsCrossMatrix H Z Z) (rkhsCrossMatrix H Z X_pts)
    (rkhsCrossMatrix H X_pts Z) (posSemidef_rkhsCrossMatrix_self H X_pts) hσ y]
  rfl

/-- Pointwise posterior standard deviation `σ(z_m) = √((Σ_Z)_{m,m})`. -/
noncomputable def posteriorPointwiseStd {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X)
    (σ_ε : ℝ) (m : Fin M) : ℝ := Real.sqrt (posteriorCovMatrix H X_pts Z σ_ε m m)
theorem posteriorPointwiseStd_def {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (m : Fin M) : posteriorPointwiseStd H X_pts Z σ_ε m =
      Real.sqrt (posteriorCovMatrix H X_pts Z σ_ε m m) := by rfl

/-- Deterministic component `e_{det, v}(f) = vᵀ f(Z) - vᵀ K_{ZX} A⁻¹ f(X)` of flux error. -/
noncomputable def detFluxError {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (f : H) : ℝ := boundaryFluxFunctional v Z f -
  (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) ⬝ᵥ fun i ↦ f (X_pts i)
theorem detFluxError_def {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (f : H) : detFluxError H X_pts Z σ_ε v f = boundaryFluxFunctional v Z f -
      (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) ⬝ᵥ
        fun i ↦ f (X_pts i) := by rfl

/-- Observation-noise component `e_{noise, v}(ε) = vᵀ K_{ZX} A⁻¹ ε` of flux error. -/
noncomputable def noiseFluxError {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (ε : Fin N → ℝ) : ℝ :=
  (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) ⬝ᵥ ε
theorem noiseFluxError_def {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (ε : Fin N → ℝ) : noiseFluxError H X_pts Z σ_ε v ε =
      (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) ⬝ᵥ ε := by rfl

/-- Decomposition `e = e_{det, v}(f) - e_{noise, v}(ε)` (`eq:e-def`) for `Y = f(X) + ε`. -/
theorem boundaryFluxError_eq_det_sub_noise {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X)
    (σ_ε : ℝ) (v : Fin M → ℝ) (f : H) (ε : Fin N → ℝ) :
    boundaryFluxError H X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε i) =
      detFluxError H X_pts Z σ_ε v f - noiseFluxError H X_pts Z σ_ε v ε := by
  rw [boundaryFluxError_def, boundaryFluxEstimator_eq_vecMul_dotProduct, detFluxError_def,
    noiseFluxError_def]
  change boundaryFluxFunctional v Z f -
    (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) ⬝ᵥ
      ((fun i ↦ f (X_pts i)) + ε) = _
  rw [dotProduct_add]; ring

/-- Deterministic error representer `r_v = vᵀ K(Z, ·) - (vᵀ K_{ZX} A⁻¹) K(X, ·)` in `H`. -/
noncomputable def detErrorRepresenter {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) : H :=
  (∑ m : Fin M, v m • RKHS.kerFun H (Z m) 1) -
    ∑ i : Fin N, (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) i •
      RKHS.kerFun H (X_pts i) 1
theorem detErrorRepresenter_def {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) : detErrorRepresenter H X_pts Z σ_ε v =
      (∑ m : Fin M, v m • RKHS.kerFun H (Z m) 1) -
        ∑ i : Fin N, (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)) i •
          RKHS.kerFun H (X_pts i) 1 := by rfl

/-- Sum-over-`m` expansion `r_v = ∑_m v_m [K(z_m, ·) - K(z_m, X) A⁻¹ K(X, ·)]`. -/
theorem detErrorRepresenter_eq_sum {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) : detErrorRepresenter H X_pts Z σ_ε v = ∑ m : Fin M, v m •
      (RKHS.kerFun H (Z m) 1 - ∑ i : Fin N,
        (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹) m i •
          RKHS.kerFun H (X_pts i) 1) := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, detErrorRepresenter_def]
  congr 1; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_smul]; rfl

/-- Reproducing representation `e_{det, v}(f) = ⟪f, r_v⟫_H` (`main.tex:956`). -/
theorem detFluxError_eq_inner_detErrorRepresenter {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X)
    (σ_ε : ℝ) (v : Fin M → ℝ) (f : H) :
    detFluxError H X_pts Z σ_ε v f = ⟪f, detErrorRepresenter H X_pts Z σ_ε v⟫_ℝ := by
  rw [detErrorRepresenter_def, inner_sub_right, inner_sum, inner_sum, detFluxError_def,
    boundaryFluxFunctional_def]
  simp only [real_inner_smul_right, inner_kerFun_one_right, dotProduct]

/-- Cauchy--Schwarz bound `(e_{det, v}(f))^2 ≤ ‖f‖_H^2 ‖r_v‖_H^2`. -/
theorem sq_detFluxError_le {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (v : Fin M → ℝ) (f : H) : (detFluxError H X_pts Z σ_ε v f) ^ 2 ≤
      ‖f‖ ^ 2 * ‖detErrorRepresenter H X_pts Z σ_ε v‖ ^ 2 := by
  rw [detFluxError_eq_inner_detErrorRepresenter, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f _) 2

/-- Exact norm-squared identity (`eq:det-cauchy`) whenever `A = rkhsRegMatrix H X_pts σ_ε` is a
unit: `‖r_v‖_H^2 = vᵀ Σ_Z v - σ_ε^2 ∑_i ((A⁻¹ K_{XZ} v)_i)^2`. -/
theorem norm_sq_detErrorRepresenter_eq {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (hA : IsUnit (rkhsRegMatrix H X_pts σ_ε)) (v : Fin M → ℝ) :
    ‖detErrorRepresenter H X_pts Z σ_ε v‖ ^ 2 =
      v ⬝ᵥ (posteriorCovMatrix H X_pts Z σ_ε *ᵥ v) - σ_ε ^ 2 *
        ∑ i : Fin N,
          ((((rkhsRegMatrix H X_pts σ_ε)⁻¹ * rkhsCrossMatrix H X_pts Z) *ᵥ v) i) ^ 2 := by
  let A := rkhsRegMatrix H X_pts σ_ε; let K_ZZ := rkhsCrossMatrix H Z Z
  let K_ZX := rkhsCrossMatrix H Z X_pts; let K_XZ := rkhsCrossMatrix H X_pts Z
  let K_XX := rkhsCrossMatrix H X_pts X_pts; let α := (A⁻¹ * K_XZ) *ᵥ v
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hα_eq : v ᵥ* (K_ZX * A⁻¹) = α := by
    dsimp [α, K_ZX, K_XZ, A]
    rw [← mulVec_transpose, transpose_mul, transpose_inv_rkhsRegMatrix, transpose_rkhsCrossMatrix]
  let gZ : H := ∑ m : Fin M, v m • RKHS.kerFun H (Z m) 1
  let gX : H := ∑ i : Fin N, α i • RKHS.kerFun H (X_pts i) 1
  have hrv : detErrorRepresenter H X_pts Z σ_ε v = gZ - gX := by
    dsimp [gZ, gX]; rw [detErrorRepresenter_def, hα_eq]
  have hgZ : ‖gZ‖ ^ 2 = v ⬝ᵥ (K_ZZ *ᵥ v) := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_kerFun_eq_dotProduct_mulVec]
  have hcross : ⟪gZ, gX⟫_ℝ = v ⬝ᵥ ((K_ZX * A⁻¹ * K_XZ) *ᵥ v) := by
    rw [inner_sum_kerFun_eq_dotProduct_mulVec]
    dsimp [α, K_ZX]; rw [mulVec_mulVec, Matrix.mul_assoc]
  have hgX : ‖gX‖ ^ 2 = α ⬝ᵥ (K_XX *ᵥ α) := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_kerFun_eq_dotProduct_mulVec]
  have hKXX_mul : K_XX *ᵥ α = K_XZ *ᵥ v - σ_ε ^ 2 • α := by
    have hAα : A *ᵥ α = K_XZ *ᵥ v := by
      dsimp [α]; rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv A hA_det, Matrix.one_mul]
    have hexp : A *ᵥ α = K_XX *ᵥ α + σ_ε ^ 2 • α := by
      dsimp [A, K_XX]; rw [rkhsRegMatrix_def, add_mulVec, smul_mulVec, one_mulVec]
    ext i; have h1 := congrFun hAα i; have h2 := congrFun hexp i
    simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢; linarith
  have hαKXX : α ⬝ᵥ (K_XX *ᵥ α) = v ⬝ᵥ ((K_ZX * A⁻¹ * K_XZ) *ᵥ v) - σ_ε ^ 2 * (α ⬝ᵥ α) := by
    rw [hKXX_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul]; congr 1
    calc α ⬝ᵥ (K_XZ *ᵥ v) = (v ᵥ* (K_ZX * A⁻¹)) ⬝ᵥ (K_XZ *ᵥ v) := by rw [hα_eq]
      _ = v ⬝ᵥ ((K_ZX * A⁻¹ * K_XZ) *ᵥ v) := by
            rw [dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
  have hpost : v ⬝ᵥ (posteriorCovMatrix H X_pts Z σ_ε *ᵥ v) =
      v ⬝ᵥ (K_ZZ *ᵥ v) - v ⬝ᵥ ((K_ZX * A⁻¹ * K_XZ) *ᵥ v) := by
    rw [posteriorCovMatrix_def, sub_mulVec, dotProduct_sub]
  rw [hrv, norm_sub_sq_real, hgZ, hcross, hgX, hαKXX, hpost, ← dotProduct_self_eq_sum_sq α]; ring

/-- Upper bound `‖r_v‖_H^2 ≤ vᵀ Σ_Z v` when `rkhsRegMatrix` is invertible. -/
theorem norm_sq_detErrorRepresenter_le_posteriorCov {M N : ℕ} (X_pts : Fin N → X)
    (Z : Fin M → X) (σ_ε : ℝ) (hA : IsUnit (rkhsRegMatrix H X_pts σ_ε)) (v : Fin M → ℝ) :
    ‖detErrorRepresenter H X_pts Z σ_ε v‖ ^ 2 ≤
      v ⬝ᵥ (posteriorCovMatrix H X_pts Z σ_ε *ᵥ v) := by
  rw [norm_sq_detErrorRepresenter_eq H X_pts Z σ_ε hA v]
  have hnonneg : 0 ≤ σ_ε ^ 2 *
      ∑ i : Fin N, ((((rkhsRegMatrix H X_pts σ_ε)⁻¹ * rkhsCrossMatrix H X_pts Z) *ᵥ v) i) ^ 2 :=
    mul_nonneg (sq_nonneg σ_ε) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Positive semidefiniteness of `posteriorCovMatrix` when `rkhsRegMatrix` is invertible. -/
theorem posSemidef_posteriorCovMatrix {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X)
    (σ_ε : ℝ) (hA : IsUnit (rkhsRegMatrix H X_pts σ_ε)) :
    (posteriorCovMatrix H X_pts Z σ_ε).PosSemidef := by
  have hHerm : (posteriorCovMatrix H X_pts Z σ_ε).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, posteriorCovMatrix_def, transpose_sub,
      transpose_rkhsCrossMatrix, transpose_mul, transpose_mul, transpose_rkhsCrossMatrix,
      transpose_rkhsCrossMatrix, transpose_inv_rkhsRegMatrix, Matrix.mul_assoc]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  simpa [star_trivial] using (sq_nonneg _).trans
    (norm_sq_detErrorRepresenter_le_posteriorCov H X_pts Z σ_ε hA v)

/-- Nonnegativity `(Σ_Z)_{m,m} ≥ 0` and `σ(z_m)^2 = (Σ_Z)_{m,m}` when `A` is invertible. -/
theorem sq_posteriorPointwiseStd {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (hA : IsUnit (rkhsRegMatrix H X_pts σ_ε)) (m : Fin M) :
    0 ≤ posteriorCovMatrix H X_pts Z σ_ε m m ∧
      (posteriorPointwiseStd H X_pts Z σ_ε m) ^ 2 = posteriorCovMatrix H X_pts Z σ_ε m m := by
  have hnn := (posSemidef_posteriorCovMatrix H X_pts Z σ_ε hA).diag_nonneg (i := m)
  exact ⟨hnn, Real.sq_sqrt hnn⟩

/-- Off-diagonal posterior covariance bound `|(Σ_Z)_{m,n}| ≤ σ(z_m) σ(z_n)`. -/
theorem abs_posteriorCovMatrix_le_mul_std {M N : ℕ} (X_pts : Fin N → X) (Z : Fin M → X) (σ_ε : ℝ)
    (hA : IsUnit (rkhsRegMatrix H X_pts σ_ε)) (m n : Fin M) :
    |posteriorCovMatrix H X_pts Z σ_ε m n| ≤
      posteriorPointwiseStd H X_pts Z σ_ε m * posteriorPointwiseStd H X_pts Z σ_ε n := by
  let S := posteriorCovMatrix H X_pts Z σ_ε
  have hS : S.PosSemidef := posSemidef_posteriorCovMatrix H X_pts Z σ_ε hA
  have hmm : 0 ≤ S m m := hS.diag_nonneg; have hnn : 0 ≤ S n n := hS.diag_nonneg
  have hsymm : S n m = S m n := by
    simpa [conjTranspose_apply, star_trivial] using hS.isHermitian.apply m n
  suffices hsq : (S m n) ^ 2 ≤ S m m * S n n by
    rw [posteriorPointwiseStd_def, posteriorPointwiseStd_def, ← Real.sqrt_mul hmm,
      ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  by_cases h0 : S n n = 0
  · have hq0 : star (Pi.single n (1 : ℝ)) ⬝ᵥ (S *ᵥ Pi.single n 1) = 0 := by
      simpa [star_trivial, mulVec_single, single_dotProduct] using h0
    have hmn0 : S m n = 0 := by
      simpa [mulVec_single] using congrFun (hS.dotProduct_mulVec_zero_iff.mp hq0) m
    simp [hmn0, h0]
  · have hpos : 0 < S n n := lt_of_le_of_ne hnn (Ne.symm h0)
    have hw := (hS.submatrix ![m, n]).dotProduct_mulVec_nonneg ![S n n, -S m n]
    have hexp : star (![S n n, -S m n] : Fin 2 → ℝ) ⬝ᵥ
        ((S.submatrix ![m, n] ![m, n]) *ᵥ ![S n n, -S m n]) =
        S n n * (S m m * S n n - (S m n) ^ 2) := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hsymm]; ring
    rw [hexp] at hw; nlinarith

/-- Diagonal Cauchy--Schwarz bound `vᵀ Σ_Z v ≤ (∑_{m=1}^M |v_m| σ(z_m))^2` (`eq:post_std`). -/
theorem quadForm_posteriorCovMatrix_le_sq_sum_std {M N : ℕ} (X_pts : Fin N → X)
    (Z : Fin M → X) (σ_ε : ℝ) (hA : IsUnit (rkhsRegMatrix H X_pts σ_ε)) (v : Fin M → ℝ) :
    v ⬝ᵥ (posteriorCovMatrix H X_pts Z σ_ε *ᵥ v) ≤
      (∑ m : Fin M, |v m| * posteriorPointwiseStd H X_pts Z σ_ε m) ^ 2 := by
  calc v ⬝ᵥ (posteriorCovMatrix H X_pts Z σ_ε *ᵥ v)
      = ∑ m : Fin M, ∑ n : Fin M, v m * v n * posteriorCovMatrix H X_pts Z σ_ε m n := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ m : Fin M, ∑ n : Fin M, |v m| * |v n| *
          (posteriorPointwiseStd H X_pts Z σ_ε m * posteriorPointwiseStd H X_pts Z σ_ε n) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
          refine (le_abs_self _).trans ?_; rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_posteriorCovMatrix_le_mul_std H X_pts Z σ_ε hA m n)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ m : Fin M, |v m| * posteriorPointwiseStd H X_pts Z σ_ε m) ^ 2 := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem gaussian_linear_moments {N : ℕ} {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ε : Ω_prob → EuclideanSpace ℝ (Fin N)} (σ_ε : ℝ)
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P)
    (u : Fin N → ℝ) :
    Integrable (fun ω ↦ u ⬝ᵥ (ε ω).ofLp) P ∧ Integrable (fun ω ↦ (u ⬝ᵥ (ε ω).ofLp) ^ 2) P ∧
      (∫ ω, u ⬝ᵥ (ε ω).ofLp ∂P) = 0 ∧
      (∫ ω, (u ⬝ᵥ (ε ω).ofLp) ^ 2 ∂P) = σ_ε ^ 2 * ‖toLp 2 u‖ ^ 2 := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
    (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))
  let _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hS : (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
    PosSemidef.one.smul (sq_nonneg σ_ε)
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := innerSL ℝ (toLp 2 u)
  have hL_eq : ∀ z : EuclideanSpace ℝ (Fin N), L z = u ⬝ᵥ z.ofLp := fun z ↦ by
    simp [L, PiLp.inner_apply, dotProduct, mul_comm]
  have hMem_μ : MemLp L 2 μ := IsGaussian.memLp_dual μ L 2 (by simp)
  have hMem_P : MemLp (fun ω ↦ u ⬝ᵥ (ε ω).ofLp) 2 P := by
    refine (hε.memLp_comp hMem_μ).congr_norm ?_
      (Filter.Eventually.of_forall fun ω ↦ by simp [Function.comp_apply, hL_eq])
    exact (L.continuous.measurable.aemeasurable.comp_aemeasurable
      hε.aemeasurable).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun ω ↦ hL_eq (ε ω))
  have hMean : ∫ ω, u ⬝ᵥ (ε ω).ofLp ∂P = 0 := by
    have heq : (fun ω ↦ u ⬝ᵥ (ε ω).ofLp) = L ∘ ε := funext fun ω ↦ (hL_eq (ε ω)).symm
    rw [heq, hε.integral_comp L.continuous.aestronglyMeasurable,
      L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
  have hVar_μ : Var[L; μ] = σ_ε ^ 2 * ‖toLp 2 u‖ ^ 2 := by
    have hcov : Var[L; μ] = covarianceBilin μ (toLp 2 u) (toLp 2 u) :=
      (covarianceBilin_self IsGaussian.memLp_two_id (toLp 2 u)).symm
    rw [hcov, covarianceBilin_multivariateGaussian hS, EuclideanSpace.real_norm_sq_eq, smul_mulVec,
      one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_sum_sq]
  have hVar_P : Var[fun ω ↦ u ⬝ᵥ (ε ω).ofLp; P] = Var[L; μ] := by
    rw [← covariance_self hMem_P.aemeasurable, ← covariance_self hMem_μ.aemeasurable]
    simpa [hL_eq] using hε.covariance_fun_comp (f := L) (g := L) L.continuous.aemeasurable
      L.continuous.aemeasurable
  have hSq : ∫ ω, (u ⬝ᵥ (ε ω).ofLp) ^ 2 ∂P = σ_ε ^ 2 * ‖toLp 2 u‖ ^ 2 := by
    have hsub := variance_eq_sub hMem_P
    change Var[fun ω ↦ u ⬝ᵥ (ε ω).ofLp; P] =
      (∫ ω, (u ⬝ᵥ (ε ω).ofLp) ^ 2 ∂P) - (∫ ω, u ⬝ᵥ (ε ω).ofLp ∂P) ^ 2 at hsub
    rw [hVar_P, hVar_μ, hMean] at hsub; linarith
  exact ⟨hMem_P.integrable one_le_two, hMem_P.integrable_sq, hMean, hSq⟩

section GaussianMSE
variable {M N : ℕ} {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob}
  (X_pts : Fin N → X) (Z : Fin M → X)

/-- Integrability of `e^2` under Gaussian observation noise `ε ~ N(0, σ_ε^2 I)`. -/
theorem integrable_sq_boundaryFluxError (σ_ε : ℝ) (v : Fin M → ℝ) (f : H)
    {ε : Ω_prob → EuclideanSpace ℝ (Fin N)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P) :
    Integrable
      (fun ω ↦ (boundaryFluxError H X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2) P := by
  let _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let u := v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)
  let d := detFluxError H X_pts Z σ_ε v f
  obtain ⟨hInt1, hInt2, _, _⟩ := gaussian_linear_moments σ_ε hε u
  have hexp : (fun ω ↦ (boundaryFluxError H X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2) =
      fun ω ↦ d ^ 2 - 2 * d * (u ⬝ᵥ (ε ω).ofLp) + (u ⬝ᵥ (ε ω).ofLp) ^ 2 := by
    ext ω; rw [boundaryFluxError_eq_det_sub_noise]; dsimp [d, u, noiseFluxError]; ring
  rw [hexp]; exact ((integrable_const (d ^ 2)).sub (hInt1.const_mul (2 * d))).add hInt2

/-- Zero-mean and variance identities for `noiseFluxError` under `ε ~ N(0, σ_ε^2 I)`. -/
theorem integral_and_variance_noiseFluxError (σ_ε : ℝ) (v : Fin M → ℝ)
    {ε : Ω_prob → EuclideanSpace ℝ (Fin N)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P) :
    (∫ ω, noiseFluxError H X_pts Z σ_ε v (ε ω).ofLp ∂P) = 0 ∧
      (∫ ω, (noiseFluxError H X_pts Z σ_ε v (ε ω).ofLp) ^ 2 ∂P) = σ_ε ^ 2 *
        ‖toLp 2 (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹))‖ ^ 2 :=
  let ⟨_, _, hMean, hSq⟩ := gaussian_linear_moments σ_ε hε
    (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹))
  ⟨hMean, hSq⟩

/-- Exact MSE decomposition `E_ε[e^2] = ⟪f, r_v⟫_H^2 + σ_ε^2 ‖vᵀ K_{ZX} A⁻¹‖_2^2` (`eq:det`). -/
theorem integral_sq_boundaryFluxError_eq (σ_ε : ℝ) (v : Fin M → ℝ) (f : H)
    {ε : Ω_prob → EuclideanSpace ℝ (Fin N)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P) :
    (∫ ω, (boundaryFluxError H X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2 ∂P) =
      ⟪f, detErrorRepresenter H X_pts Z σ_ε v⟫_ℝ ^ 2 + σ_ε ^ 2 *
        ‖toLp 2 (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹))‖ ^ 2 := by
  let _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let u := v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹)
  let d := detFluxError H X_pts Z σ_ε v f
  obtain ⟨hInt1, hInt2, hMean, hSq⟩ := gaussian_linear_moments σ_ε hε u
  have h1 : Integrable (fun _ : Ω_prob ↦ d ^ 2) P := integrable_const (d ^ 2)
  have h2 : Integrable (fun ω : Ω_prob ↦ 2 * d * (u ⬝ᵥ (ε ω).ofLp)) P := hInt1.const_mul (2 * d)
  have hexp : (fun ω ↦ (boundaryFluxError H X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2) =
      fun ω ↦ (d ^ 2 - 2 * d * (u ⬝ᵥ (ε ω).ofLp)) + (u ⬝ᵥ (ε ω).ofLp) ^ 2 := by
    ext ω; rw [boundaryFluxError_eq_det_sub_noise]; dsimp [d, u, noiseFluxError]; ring
  have hadd := integral_add (h1.sub h2) hInt2; have hsub := integral_sub h1 h2
  simp only [Pi.sub_apply] at hadd hsub
  rw [hexp, hadd, hsub, integral_const, probReal_univ, one_smul, integral_const_mul, hMean,
    mul_zero, sub_zero, hSq]; dsimp [d, u]; rw [detFluxError_eq_inner_detErrorRepresenter]

/-- Posterior covariance MSE bound (`eq:post-cov-bound`):
`E_ε[e^2] ≤ ‖f‖_H^2 (vᵀ Σ_Z v) + σ_ε^2 ‖vᵀ K_{ZX} A⁻¹‖_2^2`. -/
theorem integral_sq_boundaryFluxError_le_posteriorCov {σ_ε : ℝ} (hσ : 0 < σ_ε) (v : Fin M → ℝ)
    (f : H) {ε : Ω_prob → EuclideanSpace ℝ (Fin N)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P) :
    (∫ ω, (boundaryFluxError H X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2 ∂P) ≤
      ‖f‖ ^ 2 * (v ⬝ᵥ (posteriorCovMatrix H X_pts Z σ_ε *ᵥ v)) + σ_ε ^ 2 *
        ‖toLp 2 (v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹))‖ ^ 2 := by
  rw [integral_sq_boundaryFluxError_eq H X_pts Z σ_ε v f hε]
  have hcs : ⟪f, detErrorRepresenter H X_pts Z σ_ε v⟫_ℝ ^ 2 ≤
      ‖f‖ ^ 2 * ‖detErrorRepresenter H X_pts Z σ_ε v‖ ^ 2 := by
    rw [← detFluxError_eq_inner_detErrorRepresenter]; exact sq_detFluxError_le H X_pts Z σ_ε v f
  have hrep := mul_le_mul_of_nonneg_left
    (norm_sq_detErrorRepresenter_le_posteriorCov H X_pts Z σ_ε (isUnit_rkhsRegMatrix H X_pts hσ) v)
    (sq_nonneg ‖f‖)
  linarith

/-- Diagonal posterior standard-deviation MSE bound (`eq:mse_error_bound`):
`E_ε[e^2] ≤ ‖f‖_H^2 (∑_{m=1}^M |v_m| σ(z_m))^2 + σ_ε^2 ‖∑_{m=1}^M v_m K(z_m, X) A⁻¹‖_2^2`. -/
theorem integral_sq_boundaryFluxError_le_diagStd {σ_ε : ℝ} (hσ : 0 < σ_ε) (v : Fin M → ℝ) (f : H)
    {ε : Ω_prob → EuclideanSpace ℝ (Fin N)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P) :
    (∫ ω, (boundaryFluxError H X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2 ∂P) ≤
      ‖f‖ ^ 2 * (∑ m : Fin M, |v m| * posteriorPointwiseStd H X_pts Z σ_ε m) ^ 2 +
        σ_ε ^ 2 * ‖toLp 2 (∑ m : Fin M, v m • fun j : Fin N ↦
          (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹) m j)‖ ^ 2 := by
  have hrow : v ᵥ* (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹) =
      ∑ m : Fin M, v m • fun j : Fin N ↦
        (rkhsCrossMatrix H Z X_pts * (rkhsRegMatrix H X_pts σ_ε)⁻¹) m j := by
    ext j; simp [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hrow]; refine (integral_sq_boundaryFluxError_le_posteriorCov H X_pts Z hσ v f hε).trans ?_
  have hdiag := mul_le_mul_of_nonneg_left
    (quadForm_posteriorCovMatrix_le_sq_sum_std H X_pts Z σ_ε (isUnit_rkhsRegMatrix H X_pts hσ) v)
    (sq_nonneg ‖f‖)
  linarith
end GaussianMSE
end PosteriorErrorBound

/-! ### 5. Concrete Specialization to Subset Domains `𝒳 ⊆ ℝ^p` and `RKHS.OfKernel` -/
section ConcreteSubsetOfKernel
variable {p M N : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin p))} {Ω_prob : Type*}
  [MeasurableSpace Ω_prob] {P : Measure Ω_prob} (K : 𝒳 → 𝒳 → ℝ)
  [Fact (RKHS.toOpKernel K).PosSemidef]

local notation "H_K" => RKHS.OfKernel (RKHS.toOpKernel K)

/-- For any positive-semidefinite scalar kernel `K : 𝒳 → 𝒳 → ℝ` lifted via `RKHS.toOpKernel`,
`rkhsScalarKernel` on `RKHS.OfKernel (RKHS.toOpKernel K)` recovers `K` identically. -/
@[simp] theorem rkhsScalarKernel_ofKernel (x y : 𝒳) : rkhsScalarKernel H_K x y = K x y := by
  simp [rkhsScalarKernel_def, RKHS.OfKernel.kernel_ofKernel]

/-- Concrete posterior covariance MSE bound on `H_K = RKHS.OfKernel (RKHS.toOpKernel K)` over
`𝒳 ⊆ ℝ^p`. -/
theorem integral_sq_boundaryFluxError_ofKernel_le_posteriorCov (X_pts : Fin N → 𝒳)
    (Z : Fin M → 𝒳) {σ_ε : ℝ} (hσ : 0 < σ_ε) (v : Fin M → ℝ) (f : H_K)
    {ε : Ω_prob → EuclideanSpace ℝ (Fin N)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P) :
    (∫ ω, (boundaryFluxError H_K X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2 ∂P) ≤
      ‖f‖ ^ 2 * (v ⬝ᵥ (posteriorCovMatrix H_K X_pts Z σ_ε *ᵥ v)) + σ_ε ^ 2 *
        ‖toLp 2 (v ᵥ* (rkhsCrossMatrix H_K Z X_pts * (rkhsRegMatrix H_K X_pts σ_ε)⁻¹))‖ ^ 2 :=
  integral_sq_boundaryFluxError_le_posteriorCov H_K X_pts Z hσ v f hε

/-- Concrete diagonal posterior standard-deviation MSE bound on
`H_K = RKHS.OfKernel (RKHS.toOpKernel K)` over `𝒳 ⊆ ℝ^p`. -/
theorem integral_sq_boundaryFluxError_ofKernel_le_diagStd (X_pts : Fin N → 𝒳) (Z : Fin M → 𝒳)
    {σ_ε : ℝ} (hσ : 0 < σ_ε) (v : Fin M → ℝ) (f : H_K) {ε : Ω_prob → EuclideanSpace ℝ (Fin N)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P) :
    (∫ ω, (boundaryFluxError H_K X_pts Z σ_ε v f (fun i ↦ f (X_pts i) + ε ω i)) ^ 2 ∂P) ≤
      ‖f‖ ^ 2 * (∑ m : Fin M, |v m| * posteriorPointwiseStd H_K X_pts Z σ_ε m) ^ 2 +
        σ_ε ^ 2 * ‖toLp 2 (∑ m : Fin M, v m • fun j : Fin N ↦
          (rkhsCrossMatrix H_K Z X_pts * (rkhsRegMatrix H_K X_pts σ_ε)⁻¹) m j)‖ ^ 2 :=
  integral_sq_boundaryFluxError_le_diagStd H_K X_pts Z hσ v f hε
end ConcreteSubsetOfKernel
end Papers.arxiv_2606_11650
