module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Spatial Vectorization, Sampling Masks, and Linear-Gaussian Observation Model

This module formalizes the 2D PSD map vectorization, binary diagonal and row-selection
partial-isometry masks, linear-Gaussian observation kernel, and LMMSE Kalman operators from
Sections II-A, III, and Appendix A of *Generative Spectrum Cartography: Unified Reconstruction and
Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.psdMapToVec`, `vecToPsdMap`, `psdMapVecEquiv`: PSD map vectorization.
* `Papers.arxiv_2512_20108.maskMatrix`, `rowSelectionMatrix`, `IsPartialIsometryMask`: binary
  diagonal masks, row-selection matrices, and $\mathbf{H} \mathbf{H}^T \mathbf{H} = \mathbf{H}$.
* `Papers.arxiv_2512_20108.linearObsMap`, `linearObsMeasure`, `linearObsKernel`: linear Gaussian
  observation model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$,
  $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma_y^2 \mathbf{I})$.
* `Papers.arxiv_2512_20108.lmmseInnovCov`, `lmmseGainMatrix`, `lmmsePosteriorCov`,
  `maskedGainMatrix`, `lmmsePosteriorMean`, `linearPosteriorMean`: LMMSE innovation covariance,
  Kalman bridges, and closed-form gain $\frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2} \mathbf{H}^T$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2512_20108

/-! ### 1. Two-dimensional spatial PSD map and vectorization -/

/-- Vectorizes a two-dimensional spatial power spectral density (PSD) map
$\mathbf{X} \in \mathbb{R}^{\iota_1 \times \iota_2}$ into a Euclidean vector in
$\mathbb{R}^{\iota_1 \times \iota_2}$. -/
def psdMapToVec {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) : EuclideanSpace ℝ (ι₁ × ι₂) :=
  WithLp.toLp 2 (fun p : ι₁ × ι₂ ↦ X p.1 p.2)

theorem psdMapToVec_def {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) :
    psdMapToVec X = WithLp.toLp 2 (fun p : ι₁ × ι₂ ↦ X p.1 p.2) := by rfl

@[simp, grind =]
theorem psdMapToVec_apply {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) (p : ι₁ × ι₂) :
    psdMapToVec X p = X p.1 p.2 := by rfl

/-- Reshapes a Euclidean vector in $\mathbb{R}^{\iota_1 \times \iota_2}$ back into a
two-dimensional spatial PSD matrix $\mathbf{X} \in \mathbb{R}^{\iota_1 \times \iota_2}$. -/
def vecToPsdMap {ι₁ ι₂ : Type*} (x : EuclideanSpace ℝ (ι₁ × ι₂)) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of (fun i j ↦ x (i, j))

theorem vecToPsdMap_def {ι₁ ι₂ : Type*} (x : EuclideanSpace ℝ (ι₁ × ι₂)) :
    vecToPsdMap x = Matrix.of (fun i j ↦ x (i, j)) := by rfl

@[simp, grind =]
theorem vecToPsdMap_apply {ι₁ ι₂ : Type*} (x : EuclideanSpace ℝ (ι₁ × ι₂)) (i : ι₁) (j : ι₂) :
    vecToPsdMap x i j = x (i, j) := by rfl

@[simp, grind =]
theorem vecToPsdMap_psdMapToVec {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) :
    vecToPsdMap (psdMapToVec X) = X := by
  ext i j; rfl

@[simp, grind =]
theorem psdMapToVec_vecToPsdMap {ι₁ ι₂ : Type*} (x : EuclideanSpace ℝ (ι₁ × ι₂)) :
    psdMapToVec (vecToPsdMap x) = x := by
  ext ⟨i, j⟩; rfl

/-- Linear equivalence between two-dimensional spatial PSD maps
$\mathbf{X} \in \mathbb{R}^{\iota_1 \times \iota_2}$ and vectorized spectrum states
$\mathbf{x} \in \mathbb{R}^{\iota_1 \times \iota_2}$. -/
def psdMapVecEquiv (ι₁ ι₂ : Type*) : Matrix ι₁ ι₂ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι₁ × ι₂) where
  toFun := psdMapToVec
  invFun := vecToPsdMap
  map_add' _ _ := by ext ⟨i, j⟩; rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl
  left_inv := vecToPsdMap_psdMapToVec
  right_inv := psdMapToVec_vecToPsdMap

@[simp, grind =]
theorem psdMapVecEquiv_apply {ι₁ ι₂ : Type*} (X : Matrix ι₁ ι₂ ℝ) :
    psdMapVecEquiv ι₁ ι₂ X = psdMapToVec X := by rfl

@[simp, grind =]
theorem psdMapVecEquiv_symm_apply {ι₁ ι₂ : Type*} (x : EuclideanSpace ℝ (ι₁ × ι₂)) :
    (psdMapVecEquiv ι₁ ι₂).symm x = vecToPsdMap x := by rfl

/-- The squared Euclidean norm of the vectorized PSD map equals the sum of squared matrix entries
(the squared Frobenius norm of $\mathbf{X}$). -/
theorem norm_psdMapToVec_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (X : Matrix ι₁ ι₂ ℝ) :
    ‖psdMapToVec X‖ ^ 2 = ∑ i : ι₁, ∑ j : ι₂, (X i j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa [psdMapToVec_apply] using
    (Fintype.sum_prod_type (fun p : ι₁ × ι₂ ↦ (X p.1 p.2) ^ 2))

/-! ### 2. Sampling masks and partial-isometry mask unification -/

/-- The binary diagonal spatial mask matrix $\mathbf{H}_S \in \mathbb{R}^{\iota \times \iota}$
associated with an observed index set $S \subseteq \iota$, having $1$ on diagonal entries in $S$
and $0$ elsewhere. -/
def maskMatrix {ι : Type*} [DecidableEq ι] (S : Finset ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0)

theorem maskMatrix_def {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    maskMatrix S = Matrix.diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) := by rfl

@[simp, grind =]
theorem maskMatrix_apply_same {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    maskMatrix S i i = if i ∈ S then 1 else 0 := by simp [maskMatrix]

@[grind =]
theorem maskMatrix_apply_of_mem {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∈ S) :
    maskMatrix S i i = 1 := by simp [maskMatrix, hi]

@[grind =]
theorem maskMatrix_apply_of_notMem {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι}
    (hi : i ∉ S) : maskMatrix S i i = 0 := by simp [maskMatrix, hi]

@[simp, grind =]
theorem maskMatrix_apply_of_ne {ι : Type*} [DecidableEq ι] (S : Finset ι) {i j : ι} (h : i ≠ j) :
    maskMatrix S i j = 0 := by simp [maskMatrix, h]

@[simp, grind =]
theorem transpose_maskMatrix {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (maskMatrix S)ᵀ = maskMatrix S := by simp [maskMatrix]

theorem isSymm_maskMatrix {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (maskMatrix S).IsSymm :=
  transpose_maskMatrix S

@[simp, grind =]
theorem maskMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    maskMatrix S * maskMatrix S = maskMatrix S := by
  rw [maskMatrix, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]

@[grind =]
theorem maskMatrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    maskMatrix S * (maskMatrix S)ᵀ = maskMatrix S := by
  rw [transpose_maskMatrix, maskMatrix_mul_self]

@[grind =]
theorem transpose_mul_maskMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (maskMatrix S)ᵀ * maskMatrix S = maskMatrix S := by
  rw [transpose_maskMatrix, maskMatrix_mul_self]

@[simp, grind =]
theorem maskMatrix_empty {ι : Type*} [DecidableEq ι] :
    maskMatrix (∅ : Finset ι) = 0 := by simp [maskMatrix]

@[simp, grind =]
theorem maskMatrix_univ {ι : Type*} [Fintype ι] [DecidableEq ι] :
    maskMatrix (Finset.univ : Finset ι) = 1 := by simp [maskMatrix]

@[simp, grind =]
theorem toEuclideanLin_maskMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    (maskMatrix S).toEuclideanLin x i = if i ∈ S then x i else 0 := by
  change ((maskMatrix S).mulVec x.ofLp) i = if i ∈ S then x i else 0
  rw [maskMatrix, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ S <;> simp [hi]

/-- The rectangular row-selection sampling matrix
$\mathbf{H}_e \in \mathbb{R}^{\kappa \times \iota}$ associated with an injective sensor-location
embedding $e : \kappa \hookrightarrow \iota$. -/
def rowSelectionMatrix {κ ι : Type*} [DecidableEq ι] (e : κ ↪ ι) : Matrix κ ι ℝ :=
  Matrix.of (fun k i ↦ if e k = i then (1 : ℝ) else 0)

theorem rowSelectionMatrix_def {κ ι : Type*} [DecidableEq ι] (e : κ ↪ ι) :
    rowSelectionMatrix e = Matrix.of (fun k i ↦ if e k = i then (1 : ℝ) else 0) := by rfl

@[simp, grind =]
theorem rowSelectionMatrix_apply {κ ι : Type*} [DecidableEq ι] (e : κ ↪ ι) (k : κ) (i : ι) :
    rowSelectionMatrix e k i = if e k = i then 1 else 0 := by rfl

@[grind =]
theorem transpose_rowSelectionMatrix_apply {κ ι : Type*} [DecidableEq ι] (e : κ ↪ ι)
    (i : ι) (k : κ) : (rowSelectionMatrix e)ᵀ i k = if e k = i then 1 else 0 := by rfl

/-- A row-selection matrix associated with an injective sensor embedding has orthonormal rows:
$\mathbf{H}_e \mathbf{H}_e^T = \mathbf{I}_\kappa$. -/
@[simp, grind =]
theorem rowSelectionMatrix_mul_transpose {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) : rowSelectionMatrix e * (rowSelectionMatrix e)ᵀ = 1 := by
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [rowSelectionMatrix_apply, transpose_rowSelectionMatrix_apply]
  have hsum : (∑ i : ι, (if e k₁ = i then (1 : ℝ) else 0) * (if e k₂ = i then 1 else 0)) =
      if e k₂ = e k₁ then 1 else 0 := by
    rw [Fintype.sum_eq_single (e k₁)]
    · simp
    · intro i hi; simp [hi.symm]
  rw [hsum]; simp [e.injective.eq_iff, eq_comm]

@[simp, grind =]
theorem toEuclideanLin_rowSelectionMatrix_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (x : EuclideanSpace ℝ ι) (k : κ) :
    (rowSelectionMatrix e).toEuclideanLin x k = x (e k) := by
  change ((rowSelectionMatrix e).mulVec x.ofLp) k = x (e k)
  simp [Matrix.mulVec, dotProduct, rowSelectionMatrix_apply]

/-- A sampling matrix $\mathbf{H} \in \mathbb{R}^{\kappa \times \iota}$ is a partial-isometry mask
if $\mathbf{H} \mathbf{H}^T \mathbf{H} = \mathbf{H}$. This unifies square diagonal binary masks
($\mathbf{H}^2 = \mathbf{H} = \mathbf{H}^T$) and rectangular row-selection masks
($\mathbf{H} \mathbf{H}^T = \mathbf{I}$). -/
def IsPartialIsometryMask {κ ι : Type*} [Fintype κ] [Fintype ι] (H : Matrix κ ι ℝ) : Prop :=
  H * Hᵀ * H = H

theorem isPartialIsometryMask_def {κ ι : Type*} [Fintype κ] [Fintype ι] (H : Matrix κ ι ℝ) :
    IsPartialIsometryMask H = (H * Hᵀ * H = H) := by rfl

@[simp, grind =]
theorem isPartialIsometryMask_iff {κ ι : Type*} [Fintype κ] [Fintype ι] (H : Matrix κ ι ℝ) :
    IsPartialIsometryMask H ↔ H * Hᵀ * H = H := Iff.rfl

theorem IsPartialIsometryMask.mul_transpose_mul {κ ι : Type*} [Fintype κ] [Fintype ι]
    {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) : H * Hᵀ * H = H := hH

theorem IsPartialIsometryMask.transpose_mul_self_mul_transpose {κ ι : Type*} [Fintype κ]
    [Fintype ι] {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) : Hᵀ * H * Hᵀ = Hᵀ := by
  simpa [Matrix.transpose_mul,
    Matrix.mul_assoc] using congrArg Matrix.transpose hH.mul_transpose_mul

theorem IsPartialIsometryMask.transpose_mul_mul_transpose {κ ι : Type*} [Fintype κ]
    [Fintype ι] {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) : Hᵀ * (H * Hᵀ) = Hᵀ := by
  rw [← Matrix.mul_assoc]; exact hH.transpose_mul_self_mul_transpose

theorem IsPartialIsometryMask.mul_transpose_idempotent {κ ι : Type*} [Fintype κ] [Fintype ι]
    {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) : (H * Hᵀ) * (H * Hᵀ) = H * Hᵀ := by
  rw [← Matrix.mul_assoc (H * Hᵀ) H Hᵀ, hH.mul_transpose_mul]

theorem IsPartialIsometryMask.transpose_mul_idempotent {κ ι : Type*} [Fintype κ] [Fintype ι]
    {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) : (Hᵀ * H) * (Hᵀ * H) = Hᵀ * H := by
  rw [← Matrix.mul_assoc (Hᵀ * H) Hᵀ H, hH.transpose_mul_self_mul_transpose]

/-- Every diagonal binary spatial mask $\mathbf{H}_S$ is a partial-isometry mask. -/
theorem isPartialIsometryMask_maskMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    IsPartialIsometryMask (maskMatrix S) := by simp [IsPartialIsometryMask]

/-- Every injective row-selection sampling matrix $\mathbf{H}_e$ is a partial-isometry mask. -/
theorem isPartialIsometryMask_rowSelectionMatrix {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (e : κ ↪ ι) : IsPartialIsometryMask (rowSelectionMatrix e) := by
  classical
  rw [isPartialIsometryMask_iff, rowSelectionMatrix_mul_transpose, Matrix.one_mul]

theorem isPartialIsometryMask_zero {κ ι : Type*} [Fintype κ] [Fintype ι] :
    IsPartialIsometryMask (0 : Matrix κ ι ℝ) := by simp [IsPartialIsometryMask]

theorem isPartialIsometryMask_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsPartialIsometryMask (1 : Matrix ι ι ℝ) := by simp [IsPartialIsometryMask]

/-! ### 3. Linear observation model and LMMSE posterior operators -/

/-- The linear observation map $(\mathbf{x}, \mathbf{n}) \mapsto \mathbf{H}\mathbf{x} + \mathbf{n}$
for a sampling matrix $\mathbf{H} \in \mathbb{R}^{\kappa \times \iota}$. -/
def linearObsMap {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (n : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  H.toEuclideanLin x + n

theorem linearObsMap_def {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (n : EuclideanSpace ℝ κ) :
    linearObsMap H x n = H.toEuclideanLin x + n := by rfl

@[simp, grind =]
theorem linearObsMap_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (n : EuclideanSpace ℝ κ) (k : κ) :
    linearObsMap H x n k = H.toEuclideanLin x k + n k := by rfl

@[simp, grind =]
theorem linearObsMap_zero_noise {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) : linearObsMap H x 0 = H.toEuclideanLin x :=
  add_zero _

/-- The Gaussian measurement distribution
$p(\mathbf{y} \mid \mathbf{x}) = \mathcal{N}(\mathbf{H}\mathbf{x}, \sigma_y^2 \mathbf{I})$ of the
linear observation model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$. -/
def linearObsMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (σ_y : ℝ) (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ κ) :=
  ProbabilityTheory.multivariateGaussian (H.toEuclideanLin x) ((σ_y ^ 2) • (1 : Matrix κ κ ℝ))

theorem linearObsMeasure_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (σ_y : ℝ) (x : EuclideanSpace ℝ ι) :
    linearObsMeasure H σ_y x =
      ProbabilityTheory.multivariateGaussian (H.toEuclideanLin x)
        ((σ_y ^ 2) • (1 : Matrix κ κ ℝ)) := by rfl

scoped instance isProbabilityMeasure_linearObsMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (H : Matrix κ ι ℝ) (σ_y : ℝ) (x : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (linearObsMeasure H σ_y x) := by
  rw [linearObsMeasure_def]; infer_instance

/-- The Markov transition kernel $\mathbf{x} \mapsto \mathcal{N}(\mathbf{H}\mathbf{x},
\sigma_y^2 \mathbf{I})$ associated with the linear observation model. -/
def linearObsKernel {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (σ_y : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) where
  toFun := linearObsMeasure H σ_y
  measurable' :=
    ProbabilityTheory.measurable_multivariateGaussian.comp
      ((H.toEuclideanLin.toContinuousLinearMap.measurable).prodMk measurable_const)

@[simp, grind =]
theorem linearObsKernel_apply {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (σ_y : ℝ) (x : EuclideanSpace ℝ ι) :
    linearObsKernel H σ_y x = linearObsMeasure H σ_y x := by rfl

scoped instance isMarkovKernel_linearObsKernel {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (H : Matrix κ ι ℝ) (σ_y : ℝ) :
    ProbabilityTheory.IsMarkovKernel (linearObsKernel H σ_y) :=
  ⟨fun x ↦ isProbabilityMeasure_linearObsMeasure H σ_y x⟩

@[simp, grind =]
theorem integral_id_linearObsMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (σ_y : ℝ) (x : EuclideanSpace ℝ ι) :
    ∫ y, y ∂(linearObsMeasure H σ_y x) = H.toEuclideanLin x := by simp [linearObsMeasure]

private theorem posSemidef_smul_sq_one {κ : Type*} [DecidableEq κ] (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix κ κ ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)

@[simp, grind =]
theorem covarianceBilin_linearObsMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (σ_y : ℝ) (x : EuclideanSpace ℝ ι)
    (u v : EuclideanSpace ℝ κ) :
    ProbabilityTheory.covarianceBilin (linearObsMeasure H σ_y x) u v =
      σ_y ^ 2 * (u.ofLp ⬝ᵥ v.ofLp) := by
  rw [linearObsMeasure_def, ProbabilityTheory.covarianceBilin_multivariateGaussian
    (posSemidef_smul_sq_one σ_y)]
  simp [Matrix.smul_mulVec, dotProduct_smul]

/-- Pushing forward the thermal noise law $\mathbf{n} \sim \mathcal{N}(\mathbf{0},
\sigma_y^2 \mathbf{I})$ under $\mathbf{n} \mapsto \mathbf{H}\mathbf{x} + \mathbf{n}$ yields
`linearObsMeasure H σ_y x`. -/
theorem map_linearObsMap_noise {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (σ_y : ℝ) (x : EuclideanSpace ℝ ι) :
    (ProbabilityTheory.multivariateGaussian 0 ((σ_y ^ 2) • (1 : Matrix κ κ ℝ))).map
      (linearObsMap H x) = linearObsMeasure H σ_y x := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ κ) (posSemidef_smul_sq_one σ_y) (H.toEuclideanLin x) 1
  have hfun : (fun z : EuclideanSpace ℝ κ ↦ H.toEuclideanLin x + (1 : ℝ) • z) =
      linearObsMap H x := by funext z; simp [linearObsMap_def]
  rw [hfun] at h; simpa [linearObsMeasure_def] using h

/-- The innovation covariance matrix $\gamma_t^2 \mathbf{H}\mathbf{H}^T + \sigma_y^2 \mathbf{I}$
appearing in the LMMSE posterior update under the linear observation model. -/
def lmmseInnovCov {κ ι : Type*} [DecidableEq κ] [Fintype ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) : Matrix κ κ ℝ :=
  (γ_t ^ 2) • (H * Hᵀ) + (σ_y ^ 2) • (1 : Matrix κ κ ℝ)

theorem lmmseInnovCov_def {κ ι : Type*} [DecidableEq κ] [Fintype ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) :
    lmmseInnovCov H γ_t σ_y = (γ_t ^ 2) • (H * Hᵀ) + (σ_y ^ 2) • (1 : Matrix κ κ ℝ) := by rfl

/-- The general LMMSE Kalman gain matrix
$\mathbf{K}_t = \gamma_t^2 \mathbf{H}^T (\gamma_t^2 \mathbf{H}\mathbf{H}^T +
\sigma_y^2 \mathbf{I})^{-1}$. -/
def lmmseGainMatrix {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) : Matrix ι κ ℝ :=
  (γ_t ^ 2) • (Hᵀ * (lmmseInnovCov H γ_t σ_y)⁻¹)

theorem lmmseGainMatrix_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) :
    lmmseGainMatrix H γ_t σ_y = (γ_t ^ 2) • (Hᵀ * (lmmseInnovCov H γ_t σ_y)⁻¹) := by rfl

/-- The simplified closed-form masked gain matrix
$\mathbf{K}_t = \frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2} \mathbf{H}^T$. -/
def maskedGainMatrix {κ ι : Type*} (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) : Matrix ι κ ℝ :=
  (γ_t ^ 2 / (γ_t ^ 2 + σ_y ^ 2)) • Hᵀ

theorem maskedGainMatrix_def {κ ι : Type*} (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) :
    maskedGainMatrix H γ_t σ_y = (γ_t ^ 2 / (γ_t ^ 2 + σ_y ^ 2)) • Hᵀ := by rfl

/-- The general LMMSE posterior mean update
$\hat{\mathbf{x}}_0^{\mathrm{post}} = \hat{\mathbf{x}}_{0|t} +
\gamma_t^2 \mathbf{H}^T (\gamma_t^2 \mathbf{H}\mathbf{H}^T + \sigma_y^2 \mathbf{I})^{-1}
(\mathbf{y} - \mathbf{H}\hat{\mathbf{x}}_{0|t})$. -/
def lmmsePosteriorMean {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  x0Hat + (lmmseGainMatrix H γ_t σ_y).toEuclideanLin (y - H.toEuclideanLin x0Hat)

theorem lmmsePosteriorMean_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    lmmsePosteriorMean H γ_t σ_y x0Hat y =
      x0Hat + (lmmseGainMatrix H γ_t σ_y).toEuclideanLin (y - H.toEuclideanLin x0Hat) := by rfl

/-- The simplified closed-form posterior mean update
$\hat{\mathbf{x}}_0^{\mathrm{post}} = \hat{\mathbf{x}}_{0|t} +
\frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2} \mathbf{H}^T
(\mathbf{y} - \mathbf{H}\hat{\mathbf{x}}_{0|t})$. -/
def linearPosteriorMean {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  x0Hat + (maskedGainMatrix H γ_t σ_y).toEuclideanLin (y - H.toEuclideanLin x0Hat)

theorem linearPosteriorMean_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    linearPosteriorMean H γ_t σ_y x0Hat y =
      x0Hat + (maskedGainMatrix H γ_t σ_y).toEuclideanLin (y - H.toEuclideanLin x0Hat) := by rfl

/-- The LMMSE innovation covariance $\gamma_t^2 \mathbf{H}\mathbf{H}^T + \sigma_y^2 \mathbf{I}$
is positive semidefinite for all $\gamma_t, \sigma_y \in \mathbb{R}$. -/
theorem posSemidef_lmmseInnovCov {κ ι : Type*} [DecidableEq κ] [Fintype ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) : (lmmseInnovCov H γ_t σ_y).PosSemidef := by
  have hHH : (H * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose H
  exact (hHH.smul (sq_nonneg γ_t)).add (posSemidef_smul_sq_one σ_y)

/-- For $\sigma_y \neq 0$, the LMMSE innovation covariance
$\gamma_t^2 \mathbf{H}\mathbf{H}^T + \sigma_y^2 \mathbf{I}$ is strictly positive definite. -/
theorem posDef_lmmseInnovCov {κ ι : Type*} [DecidableEq κ] [Fintype ι]
    (H : Matrix κ ι ℝ) (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0) :
    (lmmseInnovCov H γ_t σ_y).PosDef := by
  have hHH : (H * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose H
  exact Matrix.PosDef.posSemidef_add (hHH.smul (sq_nonneg γ_t))
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ))

/-- For $\sigma_y \neq 0$, the LMMSE innovation covariance
$\gamma_t^2 \mathbf{H}\mathbf{H}^T + \sigma_y^2 \mathbf{I}$ is invertible. -/
theorem isUnit_lmmseInnovCov {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (H : Matrix κ ι ℝ) (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0) :
    IsUnit (lmmseInnovCov H γ_t σ_y) := (posDef_lmmseInnovCov H γ_t hσ).isUnit

/-- For any partial-isometry mask $\mathbf{H}$ ($\mathbf{H}\mathbf{H}^T\mathbf{H} = \mathbf{H}$),
multiplying $\mathbf{H}^T$ by the innovation covariance scales $\mathbf{H}^T$ by
$\gamma_t^2 + \sigma_y^2$. -/
theorem transpose_mul_lmmseInnovCov {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) (γ_t σ_y : ℝ) :
    Hᵀ * lmmseInnovCov H γ_t σ_y = (γ_t ^ 2 + σ_y ^ 2) • Hᵀ := by
  rw [lmmseInnovCov, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    hH.transpose_mul_mul_transpose, ← add_smul]

/-- Under the partial-isometry mask condition $\mathbf{H}\mathbf{H}^T\mathbf{H} = \mathbf{H}$ and
$\sigma_y \neq 0$, the LMMSE gain matrix simplifies identically to
$\mathbf{K}_t = \frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2} \mathbf{H}^T$. -/
theorem lmmseGainMatrix_eq_maskedGainMatrix {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0) :
    lmmseGainMatrix H γ_t σ_y = maskedGainMatrix H γ_t σ_y := by
  have hdenom_pos : 0 < γ_t ^ 2 + σ_y ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg γ_t) (sq_pos_of_ne_zero hσ)
  have hunit : IsUnit (lmmseInnovCov H γ_t σ_y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lmmseInnovCov H γ_t hσ)
  have hmul : Hᵀ = (γ_t ^ 2 + σ_y ^ 2) • (Hᵀ * (lmmseInnovCov H γ_t σ_y)⁻¹) := by
    calc Hᵀ = Hᵀ * (lmmseInnovCov H γ_t σ_y * (lmmseInnovCov H γ_t σ_y)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      _ = (Hᵀ * lmmseInnovCov H γ_t σ_y) * (lmmseInnovCov H γ_t σ_y)⁻¹ :=
        (Matrix.mul_assoc _ _ _).symm
      _ = ((γ_t ^ 2 + σ_y ^ 2) • Hᵀ) * (lmmseInnovCov H γ_t σ_y)⁻¹ := by
        rw [transpose_mul_lmmseInnovCov hH]
      _ = (γ_t ^ 2 + σ_y ^ 2) • (Hᵀ * (lmmseInnovCov H γ_t σ_y)⁻¹) := Matrix.smul_mul _ _ _
  calc lmmseGainMatrix H γ_t σ_y
      = (γ_t ^ 2 / (γ_t ^ 2 + σ_y ^ 2)) •
          ((γ_t ^ 2 + σ_y ^ 2) • (Hᵀ * (lmmseInnovCov H γ_t σ_y)⁻¹)) := by
        rw [lmmseGainMatrix, smul_smul, div_mul_cancel₀ _ hdenom_pos.ne']
    _ = (γ_t ^ 2 / (γ_t ^ 2 + σ_y ^ 2)) • Hᵀ := by rw [← hmul]
    _ = maskedGainMatrix H γ_t σ_y := by rfl

/-- Under the partial-isometry mask condition $\mathbf{H}\mathbf{H}^T\mathbf{H} = \mathbf{H}$ and
$\sigma_y \neq 0$, the general LMMSE posterior mean update equals the simplified masked linear
posterior mean update. -/
theorem lmmsePosteriorMean_eq_linearPosteriorMean {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H) (γ_t : ℝ)
    {σ_y : ℝ} (hσ : σ_y ≠ 0) (x0Hat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    lmmsePosteriorMean H γ_t σ_y x0Hat y = linearPosteriorMean H γ_t σ_y x0Hat y := by
  rw [lmmsePosteriorMean_def, linearPosteriorMean_def,
    lmmseGainMatrix_eq_maskedGainMatrix hH γ_t hσ]

/-- Exact bridge from `lmmseInnovCov` to the canonical Kalman innovation covariance
`ProbabilityTheory.kalmanInnovCov`. -/
theorem lmmseInnovCov_eq_kalmanInnovCov {κ ι : Type*} [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) :
    lmmseInnovCov H γ_t σ_y =
      ProbabilityTheory.kalmanInnovCov H ((σ_y ^ 2) • (1 : Matrix κ κ ℝ))
        ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rw [lmmseInnovCov_def, ProbabilityTheory.kalmanInnovCov_def, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]

/-- Exact bridge from `lmmseGainMatrix` to the canonical Kalman filter gain
`ProbabilityTheory.kalmanFilterGain`. -/
theorem lmmseGainMatrix_eq_kalmanFilterGain {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) :
    lmmseGainMatrix H γ_t σ_y =
      ProbabilityTheory.kalmanFilterGain H ((σ_y ^ 2) • (1 : Matrix κ κ ℝ))
        ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rw [lmmseGainMatrix_def, lmmseInnovCov_eq_kalmanInnovCov,
    ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul]

/-- The LMMSE posterior covariance matrix
$\boldsymbol{\Sigma}_{0 \mid t, y} = (\mathbf{I} - \mathbf{K}_t \mathbf{H})(\gamma_t^2 \mathbf{I})$,
defined via the canonical `ProbabilityTheory.kalmanMeasUpdateCov`. -/
def lmmsePosteriorCov {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) : Matrix ι ι ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov H ((σ_y ^ 2) • (1 : Matrix κ κ ℝ))
    ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))

theorem lmmsePosteriorCov_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) :
    lmmsePosteriorCov H γ_t σ_y =
      ProbabilityTheory.kalmanMeasUpdateCov H ((σ_y ^ 2) • (1 : Matrix κ κ ℝ))
        ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)) := by rfl

/-- For $\sigma_y \neq 0$, the LMMSE posterior covariance `lmmsePosteriorCov H γ_t σ_y` is
symmetric positive semidefinite. -/
theorem posSemidef_lmmsePosteriorCov {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0) :
    (lmmsePosteriorCov H γ_t σ_y).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanMeasUpdateCov H (posSemidef_smul_sq_one γ_t)
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ))

/-- For a binary diagonal spatial mask $\mathbf{H}_S$, the LMMSE gain matrix reduces via
idempotence $\mathbf{H}_S \mathbf{H}_S^T = \mathbf{H}_S$ to
$\gamma_t^2 \mathbf{H}_S^T (\gamma_t^2 \mathbf{H}_S + \sigma_y^2 \mathbf{I})^{-1}$. -/
theorem lmmseGainMatrix_maskMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t σ_y : ℝ) :
    lmmseGainMatrix (maskMatrix S) γ_t σ_y =
      (γ_t ^ 2) • ((maskMatrix S)ᵀ *
        ((γ_t ^ 2) • maskMatrix S + (σ_y ^ 2) • (1 : Matrix ι ι ℝ))⁻¹) := by
  rw [lmmseGainMatrix_def, lmmseInnovCov_def, maskMatrix_mul_transpose]

end Papers.arxiv_2512_20108
