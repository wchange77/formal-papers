module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Medina, "Integrating Product
   Coefficients for Improved 3D LiDAR Data Classification", arXiv:2503.11943 (v1),
   https://arxiv.org/abs/2503.11943v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11943.LidarPointCloud
public import PaperLib.Statistics.Nonparametric.NearestNeighbors
public import PaperLib.Statistics.Whitening.PCAOptimality
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feature Normalization, PCA Dimensionality Reduction, and KNN Classification

Formalization of Section 3.3 (`\label{subsec: PCA and PCs experients}`, lines 376–498) of
`arXiv:2503.11943v1`:
* **Step 1 (feature generation & unit-cube normalization)**: assembling the $N \times 10$
  augmented feature matrix `lidarRawFeatureMatrix` from `lidarAugmentedFeatureVecAtRadiusTwo` and
  applying columnwise min-max normalization `minMaxNormalizeFeatureMatrix` into $[0, 1]^{10}$
  (`lidarNormalizedFeatureMatrix`).
* **Step 2 (PCA dimensionality reduction for $n \in \{3, \dots, 10\}$)**: row centering
  `centerMatrixRows` via `TauCeti.finiteMean`, empirical sample covariance `sampleCovOfRows` via
  `Matrix.sampleCovariance`, sorted orthogonal eigendecomposition `Matrix.IsSortedEigenDecomp`,
  truncated principal-component loading matrix $M \in \mathbb{R}^{10 \times n}$
  (`pcaLoadingMatrix`), and projected feature matrix $Z = X M$ (`pcaTransform`).
* **Step 3 (covariance diagonalization, Ky Fan variance optimality, & KNN with $k = 10$)**:
  proof that `sampleCovOfRows (X * M)` is diagonal with eigenvalues
  $\lambda_0, \dots, \lambda_{n-1}$ (vanishing off-diagonal covariance), Ky Fan prefix-sum
  optimality among all $n$-dimensional orthonormal projections via
  `Matrix.IsSortedEigenDecomp.pcaCompVec_prefix_sum_le`, monotonic variance capture across the $8$
  setups $n = 3, \dots, 10$ with full trace recovery at $n = 10$, $10$-nearest-neighbor
  classification on $Z$ via `ProbabilityTheory.knnSet` and `knnWeight`, and non-degenerate
  witnesses.

## Main declarations

* `Papers.arxiv_2503_11943.LidarClass`.
* `Papers.arxiv_2503_11943.lidarRawFeatureMatrix`,
  `Papers.arxiv_2503_11943.minMaxNormalizeFeatureMatrix`,
  `Papers.arxiv_2503_11943.lidarNormalizedFeatureMatrix`.
* `Papers.arxiv_2503_11943.centerMatrixRows`, `Papers.arxiv_2503_11943.sampleCovOfRows`,
  `Papers.arxiv_2503_11943.pcaLoadingMatrix`, `Papers.arxiv_2503_11943.pcaTransform`,
  `Papers.arxiv_2503_11943.pcaCapturedVariance`.
* `Papers.arxiv_2503_11943.sampleCovOfRows_pcaTransform`,
  `Papers.arxiv_2503_11943.pcaCapturedVariance_optimal`,
  `Papers.arxiv_2503_11943.pcaCapturedVariance_mono_of_posSemidef`,
  `Papers.arxiv_2503_11943.trace_sampleCovOfRows_pcaTransform_full`.
* `Papers.arxiv_2503_11943.lidarKnnNeighbors`, `Papers.arxiv_2503_11943.lidarKnnNeighborsTen`,
  `Papers.arxiv_2503_11943.lidarKnnWeights`, `Papers.arxiv_2503_11943.lidarKnnClassVote`.
* `Papers.arxiv_2503_11943.exists_nontrivial_lidarNormalizedFeatureMatrix_witness`,
  `Papers.arxiv_2503_11943.exists_strictly_decreasing_ten_feature_pca_witness`.

## Source correspondence

* `IntegratingProductCoefficientsforImproved3DLiDARDataClassificationL.tex` (`arXiv:2503.11943v1`):
  - Section 3.2 & 3.3 (lines 325, 380): `LidarClass`.
  - Section 3.3 Step 1 (line 395): `lidarRawFeatureMatrix`, `minMaxNormalizeFeatureMatrix`,
    `lidarNormalizedFeatureMatrix`, `lidarNormalizedFeatureMatrix_mem_unitCube10`.
  - Section 3.3 Step 2 (line 397): `centerMatrixRows`, `sampleCovOfRows`,
    `exists_isSortedEigenDecomp_sampleCovOfRows`, `pcaLoadingMatrix`, `pcaTransform`,
    `eight_pca_experimental_setups`.
  - Section 3.3 Step 3 (lines 380, 399, 493, 506): `sampleCovOfRows_pcaTransform`,
    `pcaTransform_uncorrelated`, `pcaCapturedVariance_optimal`,
    `pcaCapturedVariance_mono_of_posSemidef`, `trace_sampleCovOfRows_pcaTransform_full`,
    `lidarKnnNeighborsTen`, `lidarKnnClassVote`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_11943

open Matrix
open scoped BigOperators

/-! ### 1. LiDAR Classes and 10-Dimensional Feature Matrix Normalization (Step 1) -/

/-- The four LiDAR-derived point-cloud classification labels evaluated in Sections 3.2 and 3.3
(lines 325 and 380): ground, low vegetation, high vegetation, and building. (Section 2 line 119
additionally notes water points in the broader LAS dataset.) -/
inductive LidarClass : Type
  | ground
  | lowVegetation
  | highVegetation
  | building
  deriving DecidableEq, Repr

instance : Fintype LidarClass :=
  ⟨{.ground, .lowVegetation, .highVegetation, .building}, fun c ↦ by cases c <;> simp⟩

theorem card_lidarClass : Fintype.card LidarClass = 4 := by
  decide

/-- The $N \times 10$ raw augmented feature matrix whose $i$-th row is the $10$-dimensional vector
$(x_i, y_i, z_i, a_{S_i}, a_{L(S_i)}, a_{R(S_i)}, a_{LL(S_i)}, a_{RL(S_i)}, a_{LR(S_i)},
a_{RR(S_i)})$ generated at neighborhood radius $r = 2$ (Section 3.2 line 347; Section 3.3
Step 1). -/
noncomputable def lidarRawFeatureMatrix {N : ℕ} (P : Finset Point3D) (pts : Fin N → Point3D) :
    Matrix (Fin N) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ lidarAugmentedFeatureVecAtRadiusTwo P (pts i) j

theorem lidarRawFeatureMatrix_def {N : ℕ} (P : Finset Point3D) (pts : Fin N → Point3D) :
    lidarRawFeatureMatrix P pts =
      Matrix.of fun i j ↦ lidarAugmentedFeatureVecAtRadiusTwo P (pts i) j := by
  rw [lidarRawFeatureMatrix]

@[simp] theorem lidarRawFeatureMatrix_apply {N : ℕ} (P : Finset Point3D) (pts : Fin N → Point3D)
    (i : Fin N) (j : Fin 10) :
    lidarRawFeatureMatrix P pts i j = lidarAugmentedFeatureVecAtRadiusTwo P (pts i) j := by
  rw [lidarRawFeatureMatrix_def, Matrix.of_apply]

theorem lidarRawFeatureMatrix_spatial_mem_Icc {N : ℕ} (P : Finset Point3D) (pts : Fin N → Point3D)
    (i : Fin N) (hi : pts i ∈ closedUnitCube3D) (c : Fin 3) :
    lidarRawFeatureMatrix P pts i (Fin.castAdd 7 c) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_closedUnitCube3D] at hi
  rw [lidarRawFeatureMatrix_apply, lidarAugmentedFeatureVecAtRadiusTwo_def,
    lidarAugmentedFeatureVec_def]
  fin_cases c <;> exact hi _

theorem lidarRawFeatureMatrix_coeff_mem_Icc {N : ℕ} (P : Finset Point3D) (pts : Fin N → Point3D)
    (i : Fin N) (j : Fin 10) (hj : 3 ≤ j.1) :
    lidarRawFeatureMatrix P pts i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hc := lidar_seven_coeffs_mem_Icc P (pts i) lidarSphereRadius_pos
  rw [lidarRawFeatureMatrix_apply, lidarAugmentedFeatureVecAtRadiusTwo_def,
    lidarAugmentedFeatureVec_def]
  fin_cases j <;> dsimp only
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1
  · exact hc.2.2.2.2.1
  · exact hc.2.2.2.2.2.1
  · exact hc.2.2.2.2.2.2

/-- Minimum value of column `j` across a matrix `X` with `0 < N` rows. -/
noncomputable def colMin {N d : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) : ℝ :=
  (Finset.univ.image fun i : Fin N ↦ X i j).min'
    (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

/-- Maximum value of column `j` across a matrix `X` with `0 < N` rows. -/
noncomputable def colMax {N d : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) : ℝ :=
  (Finset.univ.image fun i : Fin N ↦ X i j).max'
    (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

theorem colMin_le {N d : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j : Fin d) : colMin hN X j ≤ X i j := by
  rw [colMin]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun r : Fin N ↦ X r j) (Finset.mem_univ i))

theorem le_colMax {N d : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j : Fin d) : X i j ≤ colMax hN X j := by
  rw [colMax]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun r : Fin N ↦ X r j) (Finset.mem_univ i))

theorem colMin_le_colMax {N d : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) :
    colMin hN X j ≤ colMax hN X j :=
  (colMin_le hN X ⟨0, hN⟩ j).trans (le_colMax hN X ⟨0, hN⟩ j)

/-- Columnwise min-max normalization of a feature matrix $X \in \mathbb{R}^{N \times d}$ into the
unit cube $[0, 1]^d$ (Section 3.3 Step 1, line 395). Constant columns normalize to `0`. -/
noncomputable def minMaxNormalizeFeatureMatrix {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    let hN : 0 < N := Nat.zero_lt_of_lt i.2
    if colMax hN X j = colMin hN X j then 0
    else (X i j - colMin hN X j) / (colMax hN X j - colMin hN X j)

theorem minMaxNormalizeFeatureMatrix_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    minMaxNormalizeFeatureMatrix X =
      Matrix.of fun i j ↦
        let hN : 0 < N := Nat.zero_lt_of_lt i.2
        if colMax hN X j = colMin hN X j then 0
        else (X i j - colMin hN X j) / (colMax hN X j - colMin hN X j) := by
  rw [minMaxNormalizeFeatureMatrix]

theorem minMaxNormalizeFeatureMatrix_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j : Fin d) :
    minMaxNormalizeFeatureMatrix X i j =
      let hN : 0 < N := Nat.zero_lt_of_lt i.2
      if colMax hN X j = colMin hN X j then 0
      else (X i j - colMin hN X j) / (colMax hN X j - colMin hN X j) := by
  rw [minMaxNormalizeFeatureMatrix_def, Matrix.of_apply]

theorem minMaxNormalizeFeatureMatrix_mem_Icc {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j : Fin d) :
    minMaxNormalizeFeatureMatrix X i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minMaxNormalizeFeatureMatrix_apply]
  dsimp only
  set hN : 0 < N := Nat.zero_lt_of_lt i.2
  split_ifs with heq
  · exact ⟨le_rfl, zero_le_one⟩
  · have hmin := colMin_le hN X i j
    have hmax := le_colMax hN X i j
    have hlt : colMin hN X j < colMax hN X j :=
      lt_of_le_of_ne (colMin_le_colMax hN X j) (Ne.symm heq)
    have hden : 0 < colMax hN X j - colMin hN X j := sub_pos.mpr hlt
    exact ⟨div_nonneg (sub_nonneg.mpr hmin) hden.le,
      (div_le_one hden).mpr (sub_le_sub_right hmax _)⟩

theorem minMaxNormalizeFeatureMatrix_lt_of_lt {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {i₁ i₂ : Fin N} {j : Fin d} (hspread : colMin (Nat.zero_lt_of_lt i₁.2) X j <
      colMax (Nat.zero_lt_of_lt i₁.2) X j) (hlt : X i₁ j < X i₂ j) :
    minMaxNormalizeFeatureMatrix X i₁ j < minMaxNormalizeFeatureMatrix X i₂ j := by
  have hN : 0 < N := Nat.zero_lt_of_lt i₁.2
  rw [minMaxNormalizeFeatureMatrix_apply, minMaxNormalizeFeatureMatrix_apply]
  dsimp only
  have hne : colMax hN X j ≠ colMin hN X j := hspread.ne'
  simp only [hne, ↓reduceIte]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt _) (sub_pos.mpr hspread)

/-- The unit-cube normalized $N \times 10$ LiDAR augmented feature matrix generated in Section 3.3
Step 1 (`\label{subsec: PCA and PCs experients}`, line 395). -/
noncomputable def lidarNormalizedFeatureMatrix {N : ℕ} (P : Finset Point3D)
    (pts : Fin N → Point3D) : Matrix (Fin N) (Fin 10) ℝ :=
  minMaxNormalizeFeatureMatrix (lidarRawFeatureMatrix P pts)

theorem lidarNormalizedFeatureMatrix_def {N : ℕ} (P : Finset Point3D) (pts : Fin N → Point3D) :
    lidarNormalizedFeatureMatrix P pts =
      minMaxNormalizeFeatureMatrix (lidarRawFeatureMatrix P pts) := by
  rw [lidarNormalizedFeatureMatrix]

/-- Every entry of `lidarNormalizedFeatureMatrix P pts` lies in $[0, 1]$, so every sample vector
fits inside the $10$-dimensional unit cube $[0, 1]^{10}$. -/
theorem lidarNormalizedFeatureMatrix_mem_unitCube10 {N : ℕ} (P : Finset Point3D)
    (pts : Fin N → Point3D) (i : Fin N) (j : Fin 10) :
    lidarNormalizedFeatureMatrix P pts i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [lidarNormalizedFeatureMatrix_def]
  exact minMaxNormalizeFeatureMatrix_mem_Icc _ i j

/-! ### 2. Row Centering, Sample Covariance, and Principal Component Projection (Step 2) -/

/-- Empirical sample mean of column `j` across the $N$ row samples of `X`. -/
noncomputable def featureColMean {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) : ℝ :=
  TauCeti.finiteMean ℝ fun i : Fin N ↦ X i j

theorem featureColMean_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) :
    featureColMean X j = TauCeti.finiteMean ℝ fun i : Fin N ↦ X i j := by
  rw [featureColMean]

theorem featureColMean_eq_inv_mul_sum {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) :
    featureColMean X j = (N : ℝ)⁻¹ * ∑ i : Fin N, X i j := by
  rw [featureColMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]

/-- Centered feature matrix obtained by subtracting each feature's empirical sample mean from every
row. -/
noncomputable def centerMatrixRows {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦ X i j - featureColMean X j

theorem centerMatrixRows_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    centerMatrixRows X = Matrix.of fun i j ↦ X i j - featureColMean X j := by
  rw [centerMatrixRows]

@[simp] theorem centerMatrixRows_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j : Fin d) :
    centerMatrixRows X i j = X i j - featureColMean X j := by
  rw [centerMatrixRows_def, Matrix.of_apply]

theorem sum_centerMatrixRows_eq_zero {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) :
    ∑ i : Fin N, centerMatrixRows X i j = 0 := by
  simp only [centerMatrixRows_apply, featureColMean_def]
  exact TauCeti.sum_sub_finiteMean fun i : Fin N ↦ X i j

theorem featureColMean_mul {N d n : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin n) ℝ) (k : Fin n) :
    featureColMean (X * M) k = ∑ j : Fin d, featureColMean X j * M j k := by
  simp only [featureColMean_eq_inv_mul_sum, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem centerMatrixRows_mul {N d n : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin n) ℝ) :
    centerMatrixRows (X * M) = centerMatrixRows X * M := by
  ext i k
  rw [centerMatrixRows_apply, Matrix.mul_apply, featureColMean_mul, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [centerMatrixRows_apply]
  ring

/-- Empirical sample covariance matrix $\Sigma = \frac{1}{N} X_c^T X_c \in \mathbb{R}^{d \times d}$
of the $N$ sample rows of $X$, instantiated directly via `Matrix.sampleCovariance` on the centered
transposed matrix `((centerMatrixRows X)ᵀ)`. -/
noncomputable def sampleCovOfRows {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.sampleCovariance ((centerMatrixRows X)ᵀ)

theorem sampleCovOfRows_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    sampleCovOfRows X = Matrix.sampleCovariance ((centerMatrixRows X)ᵀ) := by
  rw [sampleCovOfRows]

@[simp] theorem sampleCovOfRows_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (j k : Fin d) :
    sampleCovOfRows X j k =
      (1 / (N : ℝ)) * ∑ i : Fin N, centerMatrixRows X i j * centerMatrixRows X i k := by
  rw [sampleCovOfRows_def, Matrix.sampleCovariance_apply, Fintype.card_fin, smul_eq_mul]
  simp only [Matrix.transpose_apply, star_trivial]

theorem isHermitian_sampleCovOfRows {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    (sampleCovOfRows X).IsHermitian := by
  rw [sampleCovOfRows_def]
  exact Matrix.isHermitian_sampleCovariance _

theorem posSemidef_sampleCovOfRows {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    (sampleCovOfRows X).PosSemidef := by
  rw [sampleCovOfRows_def]
  exact Matrix.posSemidef_sampleCovariance _

theorem sampleCovOfRows_mul {N d n : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin n) ℝ) :
    sampleCovOfRows (X * M) = Mᵀ * sampleCovOfRows X * M := by
  rw [sampleCovOfRows_def, sampleCovOfRows_def, Matrix.sampleCovariance_def,
    Matrix.sampleCovariance_def, Fintype.card_fin, centerMatrixRows_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hsmul :
      Mᵀ * ((1 / (N : ℝ)) • ((centerMatrixRows X)ᵀ * centerMatrixRows X)) * M =
        (1 / (N : ℝ)) • (Mᵀ * ((centerMatrixRows X)ᵀ * centerMatrixRows X) * M) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul]
  congr 1
  simp only [Matrix.mul_assoc]

/-- Every feature matrix $X \in \mathbb{R}^{N \times d}$ admits a sorted orthogonal
eigendecomposition $\Sigma = U \Lambda U^T$ of its empirical sample covariance matrix with
eigenvalues $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{d-1} \ge 0$. -/
theorem exists_isSortedEigenDecomp_sampleCovOfRows {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    ∃ (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ),
      Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U :=
  (isHermitian_sampleCovOfRows X).exists_isSortedEigenDecomp

/-- Every eigenvalue in a sorted orthogonal eigendecomposition of a positive-semidefinite matrix is
non-negative. -/
theorem isSortedEigenDecomp_eigenvalues_nonneg_of_posSemidef {d : ℕ}
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} (hS : S.PosSemidef)
    (heig : Matrix.IsSortedEigenDecomp S lam U) (j : Fin d) :
    0 ≤ lam j := by
  have hUtU : Uᵀ * U = 1 := by
    have h := heig.1
    rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hdiag : Uᵀ * S * U = Matrix.diagonal lam := by
    rw [heig.2.2]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, one_mul, mul_one]
  have hDpsd : (Matrix.diagonal lam).PosSemidef := by
    rw [← hdiag]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same Uᵀ
  have hq := hDpsd.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
  have hval : (star (Pi.single j (1 : ℝ)) ⬝ᵥ (Matrix.diagonal lam) *ᵥ (Pi.single j (1 : ℝ))) =
      lam j := by
    simp
  rw [hval] at hq
  exact hq

/-- The $d \times n$ truncated principal-component loading matrix $M$ extracting the first
$n \le d$ orthonormal eigenvector columns of $U$ (Section 3.3 Steps 2–3, lines 397–399). -/
def pcaLoadingMatrix {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (hn : n ≤ d) :
    Matrix (Fin d) (Fin n) ℝ :=
  U.submatrix id (Fin.castLE hn)

theorem pcaLoadingMatrix_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (hn : n ≤ d) :
    pcaLoadingMatrix U n hn = U.submatrix id (Fin.castLE hn) := by
  rw [pcaLoadingMatrix]

@[simp] theorem pcaLoadingMatrix_apply {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (hn : n ≤ d) (j : Fin d) (k : Fin n) :
    pcaLoadingMatrix U n hn j k = U j (Fin.castLE hn k) := by
  rw [pcaLoadingMatrix_def, Matrix.submatrix_apply, id_eq]

/-- The columns of `pcaLoadingMatrix U n hn` are orthonormal ($M^T M = I_n$) whenever `U` is
orthogonal. -/
theorem pcaLoadingMatrix_transpose_mul_self {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) (n : ℕ) (hn : n ≤ d) :
    (pcaLoadingMatrix U n hn)ᵀ * pcaLoadingMatrix U n hn = 1 := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, pcaLoadingMatrix_apply]
  have hjk := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ ↦
    A (Fin.castLE hn j) (Fin.castLE hn k)) hUtU
  rw [Matrix.mul_apply] at hjk
  simp only [Matrix.transpose_apply] at hjk
  rw [hjk]
  by_cases h : j = k
  · subst h; simp
  · have hne : Fin.castLE hn j ≠ Fin.castLE hn k := fun heq ↦
      h (Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq))
    simp [h, hne]

/-- The $n$-component PCA-transformed input matrix $Z = X M \in \mathbb{R}^{N \times n}$ from
Section 3.3 Steps 2–3 (lines 397–399). -/
noncomputable def pcaTransform {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (hn : n ≤ d) : Matrix (Fin N) (Fin n) ℝ :=
  X * pcaLoadingMatrix U n hn

theorem pcaTransform_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (hn : n ≤ d) :
    pcaTransform X U n hn = X * pcaLoadingMatrix U n hn := by
  rw [pcaTransform]

/-- Section 3.3 Step 2 (line 397) constructs exactly $8$ experimental PCA dimensionalities
$n \in \{3, 4, 5, 6, 7, 8, 9, 10\}$. -/
theorem eight_pca_experimental_setups : (Finset.Icc 3 10).card = 8 := by
  decide

/-! ### 3. Covariance Diagonalization, Ky Fan Variance Optimality, and Trace Recovery (Step 3) -/

private lemma submatrix_transpose_mul_matrix_mul_submatrix {d n : ℕ}
    (Q S : Matrix (Fin d) (Fin d) ℝ) (f : Fin n → Fin d) (j k : Fin n) :
    ((Q.submatrix id f)ᵀ * S * Q.submatrix id f) j k = (Qᵀ * S * Q) (f j) (f k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]

/-- **Covariance diagonalization** (Section 3.3 Step 3, lines 493 and 506): projecting the
$N \times d$ data matrix $X$ onto the first $n \le d$ principal components via $Z = X M$
diagonalizes the empirical sample covariance matrix of $Z$ into
$\mathrm{diag}(\lambda_0, \dots, \lambda_{n-1})$. -/
theorem sampleCovOfRows_pcaTransform {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U) (n : ℕ) (hn : n ≤ d) :
    sampleCovOfRows (pcaTransform X U n hn) =
      Matrix.diagonal (fun k : Fin n ↦ lam (Fin.castLE hn k)) := by
  rw [pcaTransform_def, sampleCovOfRows_mul, pcaLoadingMatrix_def]
  have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hdiag : Uᵀ * sampleCovOfRows X * U = Matrix.diagonal lam := by
    rw [heig.2.2]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, one_mul, mul_one]
  ext j k
  rw [submatrix_transpose_mul_matrix_mul_submatrix, hdiag]
  by_cases h : j = k
  · subst h; simp
  · have hne : Fin.castLE hn j ≠ Fin.castLE hn k := fun heq ↦
      h (Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq))
    simp [h, hne]

/-- Distinct principal components in $Z = X M$ are empirically uncorrelated: all off-diagonal
entries of `sampleCovOfRows (pcaTransform X U n hn)` vanish (Section 3.3 lines 493 and 506). -/
theorem pcaTransform_uncorrelated {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U) (n : ℕ) (hn : n ≤ d)
    {j k : Fin n} (hjk : j ≠ k) :
    sampleCovOfRows (pcaTransform X U n hn) j k = 0 := by
  rw [sampleCovOfRows_pcaTransform X heig n hn, Matrix.diagonal_apply_ne _ hjk]

/-- Total sample variance captured by the first $n \le d$ principal components. -/
def pcaCapturedVariance {d : ℕ} (lam : Fin d → ℝ) (n : ℕ) (hn : n ≤ d) : ℝ :=
  ∑ k : Fin n, lam (Fin.castLE hn k)

theorem pcaCapturedVariance_def {d : ℕ} (lam : Fin d → ℝ) (n : ℕ) (hn : n ≤ d) :
    pcaCapturedVariance lam n hn = ∑ k : Fin n, lam (Fin.castLE hn k) := by
  rw [pcaCapturedVariance]

private lemma sum_fin_castLE_eq_sum_filter {d n : ℕ} (hn : n ≤ d) (f : Fin d → ℝ) :
    ∑ k : Fin n, f (Fin.castLE hn k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < n), f i := by
  symm
  refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro a _ b _ h
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  · intro k _
    refine ⟨Fin.castLE hn k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
  · intro i _
    rfl

/-- The trace of the projected sample covariance `sampleCovOfRows (pcaTransform X U n hn)` equals
`pcaCapturedVariance lam n hn`. -/
theorem trace_sampleCovOfRows_pcaTransform {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U) (n : ℕ) (hn : n ≤ d) :
    (sampleCovOfRows (pcaTransform X U n hn)).trace = pcaCapturedVariance lam n hn := by
  rw [sampleCovOfRows_pcaTransform X heig n hn, Matrix.trace_diagonal, pcaCapturedVariance_def]

/-- **Ky Fan / PCA Variance-Capture Optimality**: among all $n$-dimensional orthonormal projections
$X M_{\mathrm{alt}}$ extracted from any orthogonal basis $Q_1 \in O(d)$ via
$M_{\mathrm{alt}} = \mathrm{pcaLoadingMatrix}\, Q_1^T\, n$, the $n$-component PCA projection
$Z = X M$ achieves the maximum captured sample variance (and equivalently minimizes the discarded
residual variance). -/
theorem pcaCapturedVariance_optimal {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U)
    (Q₁ : Matrix (Fin d) (Fin d) ℝ) (hQ₁ : Q₁ ∈ orthogonalGroup (Fin d) ℝ)
    (n : ℕ) (hn : n ≤ d) :
    ((sampleCovOfRows (X * pcaLoadingMatrix Q₁ᵀ n hn)).trace =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < n),
        Matrix.pcaCompVec (sampleCovOfRows X) Q₁ i) ∧
    ((sampleCovOfRows (X * pcaLoadingMatrix Q₁ᵀ n hn)).trace ≤
      (sampleCovOfRows (pcaTransform X U n hn)).trace) := by
  have htrace_alt :
      (sampleCovOfRows (X * pcaLoadingMatrix Q₁ᵀ n hn)).trace =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < n),
          Matrix.pcaCompVec (sampleCovOfRows X) Q₁ i := by
    rw [← sum_fin_castLE_eq_sum_filter hn]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sampleCovOfRows_mul, pcaLoadingMatrix_def, submatrix_transpose_mul_matrix_mul_submatrix,
      Matrix.transpose_transpose, Matrix.pcaCompVec_apply]
  refine ⟨htrace_alt, ?_⟩
  rw [htrace_alt, trace_sampleCovOfRows_pcaTransform X heig n hn, pcaCapturedVariance_def,
    sum_fin_castLE_eq_sum_filter hn]
  exact heig.pcaCompVec_prefix_sum_le hQ₁ hn

/-- Captured variance increases monotonically as the number of retained principal components grows
from $n_1$ to $n_2$ ($n_1 \le n_2 \le d$, e.g. $3 \le n_1 \le n_2 \le 10$ in Section 3.3). -/
theorem pcaCapturedVariance_mono_of_posSemidef {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U)
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (hn₂ : n₂ ≤ d) :
    (sampleCovOfRows (pcaTransform X U n₁ (h12.trans hn₂))).trace ≤
      (sampleCovOfRows (pcaTransform X U n₂ hn₂)).trace := by
  rw [trace_sampleCovOfRows_pcaTransform X heig n₁ (h12.trans hn₂),
    trace_sampleCovOfRows_pcaTransform X heig n₂ hn₂, pcaCapturedVariance_def,
    pcaCapturedVariance_def, sum_fin_castLE_eq_sum_filter, sum_fin_castLE_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi h12
  · exact isSortedEigenDecomp_eigenvalues_nonneg_of_posSemidef
      (posSemidef_sampleCovOfRows X) heig i

/-- Captured variance is always bounded above by the total sample variance $\mathrm{tr}(\Sigma)$
and is recovered completely at $n = d$ ($n = 10$ for the $10$-dimensional LiDAR feature set). -/
theorem trace_sampleCovOfRows_pcaTransform_le_and_full {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U) (n : ℕ) (hn : n ≤ d) :
    (sampleCovOfRows (pcaTransform X U n hn)).trace ≤ (sampleCovOfRows X).trace ∧
    (sampleCovOfRows (pcaTransform X U d le_rfl)).trace = (sampleCovOfRows X).trace := by
  have hUt : Uᵀ ∈ orthogonalGroup (Fin d) ℝ := by
    have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [Matrix.mem_orthogonalGroup_iff'] at h
    rwa [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  have hfull : (sampleCovOfRows (pcaTransform X U d le_rfl)).trace = (sampleCovOfRows X).trace := by
    rw [trace_sampleCovOfRows_pcaTransform X heig d le_rfl, pcaCapturedVariance_def]
    have hsum : ∑ k : Fin d, lam (Fin.castLE le_rfl k) = ∑ i : Fin d, lam i :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum, ← heig.pcaCompVec_transpose, Matrix.sum_pcaCompVec_eq_trace hUt]
  exact ⟨hfull ▸ pcaCapturedVariance_mono_of_posSemidef X heig hn le_rfl, hfull⟩

/-- Full trace recovery at $n = 10$ principal components for the $10$-dimensional LiDAR feature
representation (Section 3.3 Step 2–3). -/
theorem trace_sampleCovOfRows_pcaTransform_ten {N : ℕ} (X : Matrix (Fin N) (Fin 10) ℝ)
    {lam : Fin 10 → ℝ} {U : Matrix (Fin 10) (Fin 10) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X) lam U) :
    (sampleCovOfRows (pcaTransform X U 10 le_rfl)).trace = (sampleCovOfRows X).trace :=
  (trace_sampleCovOfRows_pcaTransform_le_and_full X heig 10 le_rfl).2

/-! ### 4. K-Nearest Neighbors ($k = 10$) on PCA-Transformed Features $Z = X M$ (Step 3) -/

/-- The $k$-nearest neighbor index set in `Fin N` of a query vector $x \in \mathbb{R}^n$ among the
rows of a PCA-transformed feature matrix $Z \in \mathbb{R}^{N \times n}$, instantiated via
`ProbabilityTheory.knnSet` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lidarKnnNeighbors {N n : ℕ} (k : ℕ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin N) :=
  ProbabilityTheory.knnSet k (fun i ↦ WithLp.toLp 2 (Z i)) x

theorem lidarKnnNeighbors_def {N n : ℕ} (k : ℕ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lidarKnnNeighbors k Z x = ProbabilityTheory.knnSet k (fun i ↦ WithLp.toLp 2 (Z i)) x := by
  rw [lidarKnnNeighbors]

/-- The $10$-nearest neighbor set used in Section 3.3 (line 380: "K-Nearest Neighbors (KNN, with
$k = 10$)"). -/
noncomputable def lidarKnnNeighborsTen {N n : ℕ} (Z : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin N) :=
  lidarKnnNeighbors 10 Z x

theorem lidarKnnNeighborsTen_def {N n : ℕ} (Z : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lidarKnnNeighborsTen Z x = lidarKnnNeighbors 10 Z x := by
  rw [lidarKnnNeighborsTen]

/-- Self-normalized $k$-nearest neighbor weights over the rows of $Z = X M$. -/
noncomputable def lidarKnnWeights {N n : ℕ} (k : ℕ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) : ℝ :=
  ProbabilityTheory.knnWeight k (fun j ↦ WithLp.toLp 2 (Z j)) x i

theorem lidarKnnWeights_def {N n : ℕ} (k : ℕ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    lidarKnnWeights k Z x i =
      ProbabilityTheory.knnWeight k (fun j ↦ WithLp.toLp 2 (Z j)) x i := by
  rw [lidarKnnWeights]

/-- Weighted KNN class vote score for LiDAR class `c` using `lidarKnnWeights`. -/
noncomputable def lidarKnnClassVote {N n : ℕ} (k : ℕ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (labels : Fin N → LidarClass) (x : EuclideanSpace ℝ (Fin n)) (c : LidarClass) : ℝ :=
  ∑ i : Fin N, if labels i = c then lidarKnnWeights k Z x i else 0

theorem lidarKnnClassVote_def {N n : ℕ} (k : ℕ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (labels : Fin N → LidarClass) (x : EuclideanSpace ℝ (Fin n)) (c : LidarClass) :
    lidarKnnClassVote k Z labels x c =
      ∑ i : Fin N, if labels i = c then lidarKnnWeights k Z x i else 0 := by
  rw [lidarKnnClassVote]

theorem card_lidarKnnNeighborsTen_le {N n : ℕ} (Z : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (lidarKnnNeighborsTen Z x).card ≤ 10 := by
  rw [lidarKnnNeighborsTen_def, lidarKnnNeighbors_def]
  exact ProbabilityTheory.card_knnSet_le 10 _ x

theorem card_lidarKnnNeighborsTen_eq_of_injective_dist {N n : ℕ} (hN : 10 ≤ N)
    (Z : Matrix (Fin N) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective fun i : Fin N ↦ dist x (WithLp.toLp 2 (Z i))) :
    (lidarKnnNeighborsTen Z x).card = 10 := by
  rw [lidarKnnNeighborsTen_def, lidarKnnNeighbors_def]
  exact ProbabilityTheory.card_knnSet_eq_of_injective_dist (by simpa using hN) hinj

theorem lidarKnnClassVote_nonneg {N n : ℕ} (k : ℕ) (Z : Matrix (Fin N) (Fin n) ℝ)
    (labels : Fin N → LidarClass) (x : EuclideanSpace ℝ (Fin n)) (c : LidarClass) :
    0 ≤ lidarKnnClassVote k Z labels x c := by
  rw [lidarKnnClassVote_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · rw [lidarKnnWeights_def]
    exact ProbabilityTheory.knnWeight_nonneg k _ x i
  · exact le_rfl

theorem sum_lidarKnnClassVote_eq_one {N n : ℕ} {k : ℕ} (Z : Matrix (Fin N) (Fin n) ℝ)
    (labels : Fin N → LidarClass) (x : EuclideanSpace ℝ (Fin n))
    (hne : (lidarKnnNeighbors k Z x).Nonempty) :
    ∑ c : LidarClass, lidarKnnClassVote k Z labels x c = 1 := by
  simp only [lidarKnnClassVote_def, lidarKnnWeights_def]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin N,
      (∑ c : LidarClass, if labels i = c then
        ProbabilityTheory.knnWeight k (fun j ↦ WithLp.toLp 2 (Z j)) x i else 0) =
      ProbabilityTheory.knnWeight k (fun j ↦ WithLp.toLp 2 (Z j)) x i := fun i ↦ by
    rw [Finset.sum_eq_single (labels i)]
    · simp
    · intro c _ hne_c
      simp [hne_c.symm]
    · simp
  simp_rw [hrow]
  rw [lidarKnnNeighbors_def] at hne
  exact ProbabilityTheory.sum_knnWeight_eq_one hne

/-! ### 5. Non-Degenerate Concrete Witnesses -/

/-- Non-degenerate 3D LiDAR point-cloud feature-normalization and PCA witness on $[0, 1]^3$:
the normalized $4 \times 10$ feature matrix generated by `lidarNormalizedFeatureMatrix` on the
$4$-point cloud $P = \{p, q_1, q_2, q_3\} \subset [0, 1]^3$ has all entries in $[0, 1]$, strictly
positive sample covariance trace, and a sorted orthogonal PCA eigendecomposition whose leading
eigenvalue satisfies $\lambda_0 > 0$. -/
theorem exists_nontrivial_lidarNormalizedFeatureMatrix_witness :
    ∃ (P : Finset Point3D) (pts : Fin 4 → Point3D) (lam : Fin 10 → ℝ)
      (U : Matrix (Fin 10) (Fin 10) ℝ),
      (P : Set Point3D) ⊆ closedUnitCube3D ∧
      (∀ i j, lidarNormalizedFeatureMatrix P pts i j ∈ Set.Icc (0 : ℝ) 1) ∧
      Matrix.IsSortedEigenDecomp
        (sampleCovOfRows (lidarNormalizedFeatureMatrix P pts)) lam U ∧
      0 < (sampleCovOfRows (lidarNormalizedFeatureMatrix P pts)).trace ∧
      0 < lam 0 ∧
      ∑ j : Fin 10, lam j = (sampleCovOfRows (lidarNormalizedFeatureMatrix P pts)).trace := by
  let p : Point3D := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
  let q₁ : Point3D := WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4]
  let q₂ : Point3D := WithLp.toLp 2 ![1 / 4, 3 / 4, 3 / 4]
  let q₃ : Point3D := WithLp.toLp 2 ![3 / 4, 1 / 4, 1 / 4]
  let P : Finset Point3D := {p, q₁, q₂, q₃}
  let pts : Fin 4 → Point3D := ![p, q₁, q₂, q₃]
  let X := lidarNormalizedFeatureMatrix P pts
  have hp_cube : p ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [p]
  have hq1_cube : q₁ ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [q₁]
  have hq2_cube : q₂ ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [q₂]
  have hq3_cube : q₃ ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [q₃]
  have hPcube : (P : Set Point3D) ⊆ closedUnitCube3D := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, P] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hRaw0 : ∀ i : Fin 4, lidarRawFeatureMatrix P pts i 0 = (pts i) 0 := fun i ↦ by
    rw [lidarRawFeatureMatrix_apply, lidarAugmentedFeatureVecAtRadiusTwo_def,
      lidarAugmentedFeatureVec_def]
    rfl
  have hmin0_le : colMin (by decide : 0 < 4) (lidarRawFeatureMatrix P pts) 0 ≤ 1 / 4 := by
    have h := colMin_le (by decide : 0 < 4) (lidarRawFeatureMatrix P pts) 1 0
    rw [hRaw0] at h
    simpa [pts, q₁] using h
  have hle_max0 : 3 / 4 ≤ colMax (by decide : 0 < 4) (lidarRawFeatureMatrix P pts) 0 := by
    have h := le_colMax (by decide : 0 < 4) (lidarRawFeatureMatrix P pts) 3 0
    rw [hRaw0] at h
    simpa [pts, q₃] using h
  have hspread0 :
      colMin (by decide : 0 < 4) (lidarRawFeatureMatrix P pts) 0 <
        colMax (by decide : 0 < 4) (lidarRawFeatureMatrix P pts) 0 := by
    linarith
  have hdiff_x : X 1 0 < X 0 0 := by
    refine minMaxNormalizeFeatureMatrix_lt_of_lt (lidarRawFeatureMatrix P pts) hspread0 ?_
    rw [hRaw0, hRaw0]
    norm_num [pts, p, q₁]
  have hcov00_pos : 0 < sampleCovOfRows X 0 0 := by
    rw [sampleCovOfRows_apply]
    have hsum_pos :
        0 < ∑ i : Fin 4, centerMatrixRows X i 0 * centerMatrixRows X i 0 := by
      have h01 : 0 < centerMatrixRows X 0 0 * centerMatrixRows X 0 0 +
          centerMatrixRows X 1 0 * centerMatrixRows X 1 0 := by
        simp only [centerMatrixRows_apply]
        have hne : X 0 0 - featureColMean X 0 ≠ X 1 0 - featureColMean X 0 := by linarith
        rcases ne_or_eq (X 0 0 - featureColMean X 0) 0 with ha | ha
        · have hpos0 : 0 < (X 0 0 - featureColMean X 0) * (X 0 0 - featureColMean X 0) :=
            mul_self_pos.mpr ha
          linarith [mul_self_nonneg (X 1 0 - featureColMean X 0)]
        · have hb : X 1 0 - featureColMean X 0 ≠ 0 := by rw [ha] at hne; exact hne.symm
          have hpos1 : 0 < (X 1 0 - featureColMean X 0) * (X 1 0 - featureColMean X 0) :=
            mul_self_pos.mpr hb
          linarith [mul_self_nonneg (X 0 0 - featureColMean X 0)]
      have hnonneg : ∀ i : Fin 4,
          0 ≤ centerMatrixRows X i 0 * centerMatrixRows X i 0 := fun i ↦ mul_self_nonneg _
      have hsplit : ∑ i : Fin 4, centerMatrixRows X i 0 * centerMatrixRows X i 0 =
          (centerMatrixRows X 0 0 * centerMatrixRows X 0 0 +
            centerMatrixRows X 1 0 * centerMatrixRows X 1 0) +
          (centerMatrixRows X 2 0 * centerMatrixRows X 2 0 +
            centerMatrixRows X 3 0 * centerMatrixRows X 3 0) := by
        rw [Fin.sum_univ_four]
        ring
      rw [hsplit]
      linarith [hnonneg 2, hnonneg 3]
    positivity
  have htrace_pos : 0 < (sampleCovOfRows X).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag_nn : ∀ j : Fin 10, 0 ≤ sampleCovOfRows X j j := fun j ↦ by
      rw [sampleCovOfRows_apply]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    have hsingle := Finset.single_le_sum (fun j _ ↦ hdiag_nn j) (Finset.mem_univ (0 : Fin 10))
    exact lt_of_lt_of_le hcov00_pos hsingle
  obtain ⟨lam, U, heig⟩ := exists_isSortedEigenDecomp_sampleCovOfRows X
  have hUt : Uᵀ ∈ orthogonalGroup (Fin 10) ℝ := by
    have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [Matrix.mem_orthogonalGroup_iff'] at h
    rwa [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  have hsum_lam : ∑ j : Fin 10, lam j = (sampleCovOfRows X).trace := by
    rw [← heig.pcaCompVec_transpose, Matrix.sum_pcaCompVec_eq_trace hUt]
  have hlam0_pos : 0 < lam 0 := by
    by_contra hle
    push Not at hle
    have hall : ∀ j : Fin 10, lam j ≤ 0 := fun j ↦
      (heig.2.1 (Fin.zero_le j)).trans hle
    have hsum_le : ∑ j : Fin 10, lam j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hall j
    linarith
  exact ⟨P, pts, lam, U, hPcube, fun i j ↦ lidarNormalizedFeatureMatrix_mem_unitCube10 P pts i j,
    heig, htrace_pos, hlam0_pos, hsum_lam⟩

private lemma fin_twenty_sum_split {f : Fin 20 → ℝ} :
    ∑ i : Fin 20, f i = ∑ k : Fin 10, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
  let g : Fin 10 × Fin 2 → Fin 20 := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
  have hbij : ∑ p : Fin 10 × Fin 2, f (g p) = ∑ i : Fin 20, f i := by
    refine Fintype.sum_equiv
      { toFun := g
        invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨⟨k, hk⟩, ⟨b, hb⟩⟩ ↦ by
          ext <;> dsimp [g] <;> omega
        right_inv := fun ⟨i, hi⟩ ↦ by
          ext; dsimp [g]; omega }
      _ f (fun _ ↦ rfl)
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Non-degenerate full-rank $10$-feature PCA and $10$-NN witness with entries in $[0, 1]^{10}$:
there exists a $20 \times 10$ normalized feature matrix $X_0$ whose empirical sample covariance is
strictly positive definite with strictly decreasing positive eigenvalues
$\lambda_0 > \lambda_1 > \dots > \lambda_9 > 0$, strictly increasing captured variance across
$n = 3, 4, \dots, 10$, full trace recovery at $n = 10$, and a query point admitting exact
$10$-nearest neighbors (`(lidarKnnNeighborsTen Z x₀).card = 10`) on the projected features. -/
theorem exists_strictly_decreasing_ten_feature_pca_witness :
    ∃ (X₀ : Matrix (Fin 20) (Fin 10) ℝ) (lam : Fin 10 → ℝ)
      (U : Matrix (Fin 10) (Fin 10) ℝ) (x₀ : EuclideanSpace ℝ (Fin 10)),
      (∀ i j, X₀ i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (sampleCovOfRows X₀).PosDef ∧
      Matrix.IsSortedEigenDecomp (sampleCovOfRows X₀) lam U ∧
      StrictAnti lam ∧
      (∀ j, 0 < lam j) ∧
      (sampleCovOfRows (pcaTransform X₀ U 3 (by decide))).trace <
        (sampleCovOfRows (pcaTransform X₀ U 10 le_rfl)).trace ∧
      (sampleCovOfRows (pcaTransform X₀ U 10 le_rfl)).trace = (sampleCovOfRows X₀).trace ∧
      (lidarKnnNeighborsTen (pcaTransform X₀ U 10 le_rfl) x₀).card = 10 := by
  let c : Fin 10 → ℝ := fun k ↦ (10 - (k.1 : ℝ)) / 20
  let X₀ : Matrix (Fin 20) (Fin 10) ℝ := Matrix.of fun i j ↦
    if i.1 / 2 = j.1 then
      if i.1 % 2 = 0 then (1 / 2 : ℝ) + c j else (1 / 2 : ℝ) - c j
    else 1 / 2
  let lam : Fin 10 → ℝ := fun k ↦ c k ^ 2 / 10
  have hc_pos : ∀ k : Fin 10, 0 < c k := fun k ↦ by
    have hk : (k.1 : ℝ) < 10 := by exact_mod_cast k.2
    dsimp [c]; linarith
  have hc_le : ∀ k : Fin 10, c k ≤ 1 / 2 := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    dsimp [c]; linarith
  have hc_strictAnti : StrictAnti c := fun k₁ k₂ hlt ↦ by
    have hlt_r : (k₁.1 : ℝ) < (k₂.1 : ℝ) := by exact_mod_cast hlt
    dsimp [c]; linarith
  have hX₀_mem : ∀ i j, X₀ i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
    dsimp [X₀]
    split_ifs
    · exact ⟨by linarith [hc_pos j], by linarith [hc_le j]⟩
    · exact ⟨by linarith [hc_le j], by linarith [hc_pos j]⟩
    · norm_num
  have hmean : ∀ j : Fin 10, featureColMean X₀ j = 1 / 2 := fun j ↦ by
    rw [featureColMean_eq_inv_mul_sum]
    have hsum : ∑ i : Fin 20, X₀ i j = 10 := by
      rw [fin_twenty_sum_split]
      have hterm : ∀ k : Fin 10,
          X₀ ⟨2 * k.1, by omega⟩ j + X₀ ⟨2 * k.1 + 1, by omega⟩ j = 1 := fun k ↦ by
        dsimp [X₀]
        have hd0 : (2 * k.1) / 2 = k.1 := by omega
        have hd1 : (2 * k.1 + 1) / 2 = k.1 := by omega
        have hm0 : (2 * k.1) % 2 = 0 := by omega
        have hm1 : (2 * k.1 + 1) % 2 = 1 := by omega
        rw [hd0, hd1, hm0, hm1]
        by_cases hkj : k.1 = j.1 <;> simp [hkj] <;> ring
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    rw [hsum]
    norm_num
  have hcenter : ∀ i : Fin 20, ∀ j : Fin 10,
      centerMatrixRows X₀ i j =
        if i.1 / 2 = j.1 then (if i.1 % 2 = 0 then c j else -c j) else 0 := fun i j ↦ by
    rw [centerMatrixRows_apply, hmean j]
    dsimp [X₀]
    split_ifs <;> ring
  have hce : ∀ m l : Fin 10,
      centerMatrixRows X₀ ⟨2 * m.1, by omega⟩ l = if m = l then c l else 0 := fun m l ↦ by
    rw [hcenter]
    have hd0 : (2 * m.1) / 2 = m.1 := by omega
    have hm0 : (2 * m.1) % 2 = 0 := by omega
    rw [hd0, hm0]
    by_cases hml : m = l
    · subst hml; simp
    · have hne : m.1 ≠ l.1 := fun h ↦ hml (Fin.ext h)
      simp [hml, hne]
  have hco : ∀ m l : Fin 10,
      centerMatrixRows X₀ ⟨2 * m.1 + 1, by omega⟩ l = if m = l then -c l else 0 := fun m l ↦ by
    rw [hcenter]
    have hd1 : (2 * m.1 + 1) / 2 = m.1 := by omega
    have hm1 : (2 * m.1 + 1) % 2 = 1 := by omega
    rw [hd1, hm1]
    by_cases hml : m = l
    · subst hml; simp
    · have hne : m.1 ≠ l.1 := fun h ↦ hml (Fin.ext h)
      simp [hml, hne]
  have hcov : sampleCovOfRows X₀ = Matrix.diagonal lam := by
    ext j k
    rw [sampleCovOfRows_apply]
    have hsum : ∑ i : Fin 20, centerMatrixRows X₀ i j * centerMatrixRows X₀ i k =
        if j = k then 2 * c j ^ 2 else 0 := by
      rw [fin_twenty_sum_split]
      have hterm : ∀ m : Fin 10,
          centerMatrixRows X₀ ⟨2 * m.1, by omega⟩ j *
              centerMatrixRows X₀ ⟨2 * m.1, by omega⟩ k +
            centerMatrixRows X₀ ⟨2 * m.1 + 1, by omega⟩ j *
              centerMatrixRows X₀ ⟨2 * m.1 + 1, by omega⟩ k =
          if m = j ∧ m = k then 2 * c j ^ 2 else 0 := fun m ↦ by
        rw [hce m j, hce m k, hco m j, hco m k]
        by_cases hmj : m = j
        · by_cases hmk : m = k
          · have hjk : j = k := hmj.symm.trans hmk
            simp [hmj, hjk]
            ring
          · simp [hmk]
        · simp [hmj]
      simp_rw [hterm]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, and_self]
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj
          simp [hmj]
        · simp
      · simp only [hjk, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : ¬ (m = j ∧ m = k) := fun ⟨h1, h2⟩ ↦ hjk (h1.symm.trans h2)
        simp [hnot]
    rw [hsum]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, lam]
      ring
    · simp [hjk]
  have hlam_pos : ∀ j : Fin 10, 0 < lam j := fun j ↦ by
    dsimp [lam]; exact div_pos (sq_pos_of_pos (hc_pos j)) (by norm_num)
  have hpd : (sampleCovOfRows X₀).PosDef := by
    rw [hcov]
    exact Matrix.PosDef.diagonal hlam_pos
  have hlam_anti : StrictAnti lam := fun k₁ k₂ hlt ↦ by
    dsimp [lam]
    have hsq : c k₂ ^ 2 < c k₁ ^ 2 := by
      have hlt_c := hc_strictAnti hlt
      nlinarith [hc_pos k₂]
    linarith
  have heig : Matrix.IsSortedEigenDecomp (sampleCovOfRows X₀) lam 1 := by
    refine ⟨Submonoid.one_mem _, hlam_anti.antitone, ?_⟩
    rw [hcov, Matrix.transpose_one, one_mul, mul_one]
  have hgap : (sampleCovOfRows (pcaTransform X₀ 1 3 (by decide))).trace <
      (sampleCovOfRows (pcaTransform X₀ 1 10 le_rfl)).trace := by
    rw [trace_sampleCovOfRows_pcaTransform X₀ heig 3 (by decide),
      trace_sampleCovOfRows_pcaTransform X₀ heig 10 le_rfl,
      pcaCapturedVariance_def, pcaCapturedVariance_def,
      sum_fin_castLE_eq_sum_filter (by decide), sum_fin_castLE_eq_sum_filter le_rfl]
    have hsub : Finset.univ.filter (fun i : Fin 10 ↦ i.1 < 3) ⊂
        Finset.univ.filter (fun i : Fin 10 ↦ i.1 < 10) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨⟨3, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
          by simp⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
    have hlt_lam : 0 < ∑ i ∈ (Finset.univ.filter (fun i : Fin 10 ↦ i.1 < 10)) \
        (Finset.univ.filter (fun i : Fin 10 ↦ i.1 < 3)), lam i :=
      Finset.sum_pos (fun i _ ↦ hlam_pos i) (Finset.sdiff_nonempty.mpr hsub.not_subset)
    have hsdiff := Finset.sum_sdiff hsub.subset (f := lam)
    linarith
  have hfull : (sampleCovOfRows (pcaTransform X₀ 1 10 le_rfl)).trace =
      (sampleCovOfRows X₀).trace :=
    trace_sampleCovOfRows_pcaTransform_ten X₀ heig
  let x₀ : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 (fun _ : Fin 10 ↦ (3 / 2 : ℝ))
  have hZ_eq : pcaTransform X₀ 1 10 le_rfl = X₀ := by
    rw [pcaTransform_def, pcaLoadingMatrix_def]
    have hsub1 : (1 : Matrix (Fin 10) (Fin 10) ℝ).submatrix id (Fin.castLE le_rfl) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [hsub1, Matrix.mul_one]
  let score : Fin 20 → ℝ := fun i ↦
    if i.1 % 2 = 0 then 1 - c ⟨i.1 / 2, by omega⟩ else 1 + c ⟨i.1 / 2, by omega⟩
  have hdist_sq : ∀ i : Fin 20,
      dist x₀ (WithLp.toLp 2 (X₀ i)) ^ 2 = 9 + score i ^ 2 := fun i ↦ by
    rw [EuclideanSpace.dist_sq_eq]
    let k₀ : Fin 10 := ⟨i.1 / 2, by omega⟩
    have hsplit : ∑ j : Fin 10, dist (x₀ j) (X₀ i j) ^ 2 =
        dist (x₀ k₀) (X₀ i k₀) ^ 2 +
          ∑ j ∈ Finset.univ.erase k₀, dist (x₀ j) (X₀ i j) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hrest : ∀ j ∈ Finset.univ.erase k₀, dist (x₀ j) (X₀ i j) ^ 2 = 1 := fun j hj ↦ by
      have hne : k₀.1 ≠ j.1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq).symm
      dsimp [X₀, x₀, k₀] at hne ⊢
      simp only [hne, ↓reduceIte]
      rw [Real.dist_eq]
      norm_num
    have hcard : (Finset.univ.erase k₀).card = 9 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
    have hdiag : dist (x₀ k₀) (X₀ i k₀) ^ 2 = score i ^ 2 := by
      dsimp [X₀, x₀, score, k₀]
      simp only [↓reduceIte]
      split_ifs <;> rw [Real.dist_eq, sq_abs] <;> ring
    rw [hsplit, hdiag, Finset.sum_congr rfl hrest, Finset.sum_const, hcard, nsmul_eq_mul,
      mul_one, add_comm]
    norm_num
  have hscore_pos : ∀ i : Fin 20, 0 < score i := fun i ↦ by
    dsimp [score]
    split_ifs
    · linarith [hc_le ⟨i.1 / 2, by omega⟩]
    · linarith [hc_pos ⟨i.1 / 2, by omega⟩]
  have hscore_inj : Function.Injective score := by
    intro i₁ i₂ heq
    have hhalf1 : c ⟨i₁.1 / 2, by omega⟩ ≤ 1 / 2 := hc_le _
    have hhalf2 : c ⟨i₂.1 / 2, by omega⟩ ≤ 1 / 2 := hc_le _
    have hpos1 : 0 < c ⟨i₁.1 / 2, by omega⟩ := hc_pos _
    have hpos2 : 0 < c ⟨i₂.1 / 2, by omega⟩ := hc_pos _
    dsimp [score] at heq
    by_cases hm1 : i₁.1 % 2 = 0 <;> by_cases hm2 : i₂.1 % 2 = 0
    · simp only [hm1, hm2, ↓reduceIte] at heq
      have hceq : c ⟨i₁.1 / 2, by omega⟩ = c ⟨i₂.1 / 2, by omega⟩ := by linarith
      have hk := hc_strictAnti.injective hceq
      have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val hk
      exact Fin.ext (by omega)
    · simp only [hm1, hm2, ↓reduceIte] at heq
      exfalso; linarith
    · simp only [hm1, hm2, ↓reduceIte] at heq
      exfalso; linarith
    · simp only [hm1, hm2, ↓reduceIte] at heq
      have hceq : c ⟨i₁.1 / 2, by omega⟩ = c ⟨i₂.1 / 2, by omega⟩ := by linarith
      have hk := hc_strictAnti.injective hceq
      have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val hk
      exact Fin.ext (by omega)
  have hinj_dist :
      Function.Injective
        (fun i : Fin 20 ↦ dist x₀ (WithLp.toLp 2 (pcaTransform X₀ 1 10 le_rfl i))) := by
    intro i₁ i₂ heq
    rw [hZ_eq] at heq
    have hsq := congrArg (· ^ 2) heq
    dsimp only at hsq
    rw [hdist_sq i₁, hdist_sq i₂] at hsq
    have hsc_sq : score i₁ ^ 2 = score i₂ ^ 2 := by linarith
    have hsc_eq : score i₁ = score i₂ := by
      nlinarith [hscore_pos i₁, hscore_pos i₂]
    exact hscore_inj hsc_eq
  have hknn : (lidarKnnNeighborsTen (pcaTransform X₀ 1 10 le_rfl) x₀).card = 10 :=
    card_lidarKnnNeighborsTen_eq_of_injective_dist (by decide) _ x₀ hinj_dist
  exact ⟨X₀, lam, 1, x₀, hX₀_mem, hpd, heig, hlam_anti, hlam_pos, hgap, hfull, hknn⟩

end Papers.arxiv_2503_11943
