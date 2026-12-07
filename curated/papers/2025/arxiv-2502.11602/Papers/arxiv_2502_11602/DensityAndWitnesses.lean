module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Laso, Miguel Yermo, "Cheesemap: A
   High-Performance Point-Indexing Data Structure for Neighbor Search in LiDAR Data",
   arXiv:2502.11602, https://arxiv.org/abs/2502.11602. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11602.KnnSearch

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Point-Cloud Density Metrics and Concrete 3D Non-Vacuity Witnesses

Formalization of the point-cloud density metrics in Section 4.1 (`main.tex:847-852`) together
with concrete, non-degenerate 3D witnesses on `EuclideanSpace ℝ (Fin 3)` simultaneously
inhabiting the voxel grid, Dense/Sparse/Mixed Cheesemap representations (with one promoted dense
slice and one unpromoted sparse slice at the paper's default `80%` threshold), Algorithm 1
kernel-based queries, repaired Algorithm 2 `k`-NN queries, and Section 4.1 density metrics.

## Main definitions

* `Papers.arxiv_2502_11602.bboxArea2D`, `Papers.arxiv_2502_11602.pointCloudDensity`:
  horizontal bounding-box area and global point-cloud density (`main.tex:847`).
* `Papers.arxiv_2502_11602.localCircularNeighbors2D`,
  `Papers.arxiv_2502_11602.localDensity2D`: 2D circular local neighborhood (default `R = 1 m`)
  and local point density (`main.tex:848-849`).
* `Papers.arxiv_2502_11602.histogramFreq`, `Papers.arxiv_2502_11602.weightedDensity`:
  histogram-frequency-weighted density over `numBins` integer bins (`256` in `main.tex:850-852`).

## Main results

* `pointCloudDensity_pos`, `localDensity2D_pos`: strict positivity under positive area/radius.
* `sum_histogramFreq_eq_card`, `weightedDensity_eq_mean`, `weightedDensity_bounds`: exact
  frequency conservation, identity with the pointwise bin average, and `[lo, hi]` bounds.
* `exists_cheesemap_nondegenerate_3d_witness`: unconditional joint non-vacuity witness on a
  concrete 5-point cloud in `EuclideanSpace ℝ (Fin 3)` forming a `2 × 2 × 2` voxel grid (`s = 1`),
  verifying Dense (`8` slots), Sparse (`5` slots), Mixed at `80%` (slice `0` promoted dense,
  slice `1` kept sparse, strictly lower byte cost than Sparse when `denseCost = 1, sparseCost = 2`),
  exact spherical Algorithm 1 filtering (`4` of `5` points), exact repaired Algorithm 2 `3`-NN
  retrieval across all three flavors, and positive global/local densities.
-/

public section

namespace Papers.arxiv_2502_11602

/-! ### Point-Cloud Density and Weighted Density Metrics (§4.1, `main.tex:847-852`) -/

section DensityMetrics

/-- Horizontal `(x, y)` bounding-box area `(p⁺_x - p⁻_x) * (p⁺_y - p⁻_y)` (`main.tex:847`). -/
noncomputable def bboxArea2D (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) : ℝ :=
  (bboxMax P hP 0 - bboxMin P hP 0) * (bboxMax P hP 1 - bboxMin P hP 1)

/-- `bboxArea2D` is always nonnegative. -/
theorem bboxArea2D_nonneg (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    0 ≤ bboxArea2D P hP := by
  unfold bboxArea2D
  exact mul_nonneg (sub_nonneg.mpr (bboxMin_le_bboxMax P hP 0))
    (sub_nonneg.mpr (bboxMin_le_bboxMax P hP 1))

/-- Global point-cloud density `|P| / area(bbox_2D(P))` (`main.tex:847`). -/
noncomputable def pointCloudDensity (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    ℝ :=
  (P.card : ℝ) / bboxArea2D P hP

/-- Global point-cloud density is strictly positive whenever `bboxArea2D P hP > 0`. -/
theorem pointCloudDensity_pos (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (harea : 0 < bboxArea2D P hP) : 0 < pointCloudDensity P hP := by
  unfold pointCloudDensity
  have hcard : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  exact div_pos hcard harea

/-- 2D circular neighborhood `{q ∈ P | (q_x - p_x)^2 + (q_y - p_y)^2 ≤ R^2}`
(`main.tex:848-849`). -/
noncomputable def localCircularNeighbors2D (P : Finset (EuclideanSpace ℝ (Fin 3))) (R : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact P.filter fun q ↦ (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≤ R ^ 2

/-- Every point `p ∈ P` belongs to its own 2D circular neighborhood for any `R`. -/
theorem mem_localCircularNeighbors2D_self {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P) (R : ℝ) :
    p ∈ localCircularNeighbors2D P R p := by
  classical
  simp only [localCircularNeighbors2D, Finset.mem_filter]
  refine ⟨hp, ?_⟩
  have h0 : (p 0 - p 0) ^ 2 + (p 1 - p 1) ^ 2 = 0 := by ring
  rw [h0]
  exact sq_nonneg R

/-- Local 2D circular density `|N_{2D}(p, R)| / (π * R^2)` (`main.tex:848-849`). -/
noncomputable def localDensity2D (P : Finset (EuclideanSpace ℝ (Fin 3))) (R : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((localCircularNeighbors2D P R p).card : ℝ) / (Real.pi * R ^ 2)

/-- Local 2D circular density is strictly positive at every point `p ∈ P` for `R > 0`. -/
theorem localDensity2D_pos {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P) {R : ℝ} (hR : 0 < R) :
    0 < localDensity2D P R p := by
  unfold localDensity2D
  have hne : (localCircularNeighbors2D P R p).Nonempty :=
    ⟨p, mem_localCircularNeighbors2D_self hp R⟩
  have hnum : (0 : ℝ) < ((localCircularNeighbors2D P R p).card : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  exact div_pos hnum (by positivity)

/-- Frequency of integer density bin `b` in the histogram of `P` (`main.tex:850`). -/
noncomputable def histogramFreq (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (bin : EuclideanSpace ℝ (Fin 3) → ℕ) (b : ℕ) : ℕ := by
  classical
  exact (P.filter fun p ↦ bin p = b).card

/-- Histogram-weighted density over `numBins` integer bins (`numBins = 256` in `main.tex:850-852`):
`(∑_{b < numBins} freq(b) * b) / (∑_{b < numBins} freq(b))`. -/
noncomputable def weightedDensity (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (bin : EuclideanSpace ℝ (Fin 3) → ℕ) (numBins : ℕ) : ℝ :=
  (∑ b ∈ Finset.range numBins, (histogramFreq P bin b : ℝ) * (b : ℝ)) /
    (∑ b ∈ Finset.range numBins, (histogramFreq P bin b : ℝ))

/-- When all points fall into `Finset.range numBins`, histogram frequencies sum to `P.card`. -/
theorem sum_histogramFreq_eq_card (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (bin : EuclideanSpace ℝ (Fin 3) → ℕ) (numBins : ℕ)
    (hbin : ∀ p ∈ P, bin p < numBins) :
    ∑ b ∈ Finset.range numBins, histogramFreq P bin b = P.card := by
  classical
  unfold histogramFreq
  have hpart :
      (Finset.range numBins).biUnion (fun b ↦ P.filter fun p ↦ bin p = b) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩
      exact hp
    · intro hp
      exact ⟨bin p, hbin p hp, hp, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range numBins))
      (fun b ↦ P.filter fun p ↦ bin p = b) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  rw [← Finset.card_biUnion hdisj, hpart]

/-- Histogram-weighted density equals the arithmetic mean of bin values across `P`. -/
theorem weightedDensity_eq_mean (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (bin : EuclideanSpace ℝ (Fin 3) → ℕ) (numBins : ℕ)
    (hbin : ∀ p ∈ P, bin p < numBins) :
    weightedDensity P bin numBins = (∑ p ∈ P, (bin p : ℝ)) / (P.card : ℝ) := by
  classical
  unfold weightedDensity
  have hdenom :
      (∑ b ∈ Finset.range numBins, (histogramFreq P bin b : ℝ)) = (P.card : ℝ) := by
    exact_mod_cast sum_histogramFreq_eq_card P bin numBins hbin
  rw [hdenom]
  congr 1
  have hnum :
      ∑ b ∈ Finset.range numBins, (histogramFreq P bin b : ℝ) * (b : ℝ) =
        ∑ b ∈ Finset.range numBins, ∑ p ∈ P.filter (fun q ↦ bin q = b), (bin p : ℝ) := by
    apply Finset.sum_congr rfl
    intro b _
    have hconst :
        ∑ p ∈ P.filter (fun q ↦ bin q = b), (bin p : ℝ) =
          ∑ _p ∈ P.filter (fun q ↦ bin q = b), (b : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, histogramFreq]
  rw [hnum]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range numBins))
      (fun b ↦ P.filter fun p ↦ bin p = b) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hpart :
      (Finset.range numBins).biUnion (fun b ↦ P.filter fun p ↦ bin p = b) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩
      exact hp
    · intro hp
      exact ⟨bin p, hbin p hp, hp, rfl⟩
  rw [← Finset.sum_biUnion hdisj, hpart]

/-- Weighted density lies between any lower and upper bounds `[lo, hi]` on the point bins. -/
theorem weightedDensity_bounds {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : P.Nonempty)
    (bin : EuclideanSpace ℝ (Fin 3) → ℕ) (numBins lo hi : ℕ)
    (hbin : ∀ p ∈ P, bin p < numBins) (hbnd : ∀ p ∈ P, lo ≤ bin p ∧ bin p ≤ hi) :
    (lo : ℝ) ≤ weightedDensity P bin numBins ∧ weightedDensity P bin numBins ≤ (hi : ℝ) := by
  rw [weightedDensity_eq_mean P bin numBins hbin]
  have hcard : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  constructor
  · rw [le_div_iff₀ hcard]
    have hlo : (lo : ℝ) * (P.card : ℝ) = ∑ _p ∈ P, (lo : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hlo]
    exact Finset.sum_le_sum fun p hp ↦ Nat.cast_le.mpr (hbnd p hp).1
  · rw [div_le_iff₀ hcard]
    have hhi : (hi : ℝ) * (P.card : ℝ) = ∑ _p ∈ P, (hi : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hhi]
    exact Finset.sum_le_sum fun p hp ↦ Nat.cast_le.mpr (hbnd p hp).2

end DensityMetrics

/-! ### Unconditional Non-Degenerate 3D Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate 3D joint-hypothesis witness on `EuclideanSpace ℝ (Fin 3)`:
constructs a concrete 5-point 3D cloud `P` spanning a `2 × 2 × 2` voxel grid (`s = 1`, `8` total
voxels) with `4 / 4 = 100%` occupancy in slice `z = 0` and `1 / 4 = 25%` occupancy in slice
`z = 1`, simultaneously verifying:
1. Grid dimensions `(2, 2, 2)` and `P.card = 5`, with all points in grid (`InGrid`).
2. Dense stores `8` voxels, Sparse stores `5` voxels, and Mixed at the default `80%` threshold
   promotes slice `0` to dense while keeping slice `1` sparse (`5` stored slots total, and strictly
   lower byte cost than Sparse for `denseCost = 1, sparseCost = 2`).
3. Algorithm 1 spherical search (`B(0, 1)`) returns the exact 4-point proper nonempty subset
   excluding `!₂[1, 1, 0]` and agrees across Dense, Sparse, and Mixed.
4. Repaired Algorithm 2 (`alg2GuardedNextRadius`) for `k = 3` around a strictly interior query
   center returns an exact 3-nearest-neighbor subset agreeing across Dense, Sparse, and Mixed.
5. Global density equals `5` (`bboxArea2D = 1 > 0`) and local 2D circular density at the origin
   (`R = 1`) is strictly positive. -/
theorem exists_cheesemap_nondegenerate_3d_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty),
      let G := GridSpec.ofPointCloudUniform P hP 1 (by norm_num)
      let D := DenseCheesemap3D.ofPointCloud G P
      let S := SparseCheesemap3D.ofPointCloud G P
      let M := MixedCheesemap3D.ofPointCloudDefault G P
      P.card = 5 ∧
      G.dims 0 = 2 ∧ G.dims 1 = 2 ∧ G.dims 2 = 2 ∧
      D.storedVoxelCount = 8 ∧
      S.storedVoxelCount = 5 ∧
      M.storedVoxelCount = 5 ∧
      (∀ (hk0 : 0 < G.dims 2), (M.slices ⟨0, hk0⟩).isDense = true) ∧
      (∀ (hk1 : 1 < G.dims 2), (M.slices ⟨1, hk1⟩).isDense = false) ∧
      M.voxelByteCost 1 2 < (S.storedVoxelCount : ℝ) * 2 ∧
      (D.kernelSearch (sphericalKernel !₂[0, 0, 0] 1)).card = 4 ∧
      S.kernelSearch (sphericalKernel !₂[0, 0, 0] 1) =
        D.kernelSearch (sphericalKernel !₂[0, 0, 0] 1) ∧
      M.kernelSearch (sphericalKernel !₂[0, 0, 0] 1) =
        D.kernelSearch (sphericalKernel !₂[0, 0, 0] 1) ∧
      IsKNearestNeighbors P !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3
        (D.knnSearch !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3 (5 / 100) 1
          ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius) ∧
      S.knnSearch !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3 (5 / 100) 1
        ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius =
        D.knnSearch !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3 (5 / 100) 1
          ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius ∧
      M.knnSearch !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3 (5 / 100) 1
        ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius =
        D.knnSearch !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3 (5 / 100) 1
          ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius ∧
      pointCloudDensity P hP = 5 ∧
      0 < localDensity2D P 1 !₂[0, 0, 0] := by
  classical
  let q₀₀₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let q₁₀₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let q₀₁₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let q₁₁₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
  let q₀₀₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  have hne01 : q₀₀₀ ≠ q₁₀₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [q₀₀₀, q₁₀₀] at h0
  have hne02 : q₀₀₀ ≠ q₀₁₀ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num [q₀₀₀, q₀₁₀] at h1
  have hne03 : q₀₀₀ ≠ q₁₁₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [q₀₀₀, q₁₁₀] at h0
  have hne04 : q₀₀₀ ≠ q₀₀₁ := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; norm_num [q₀₀₀, q₀₀₁] at h2
  have hne12 : q₁₀₀ ≠ q₀₁₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [q₁₀₀, q₀₁₀] at h0
  have hne13 : q₁₀₀ ≠ q₁₁₀ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num [q₁₀₀, q₁₁₀] at h1
  have hne14 : q₁₀₀ ≠ q₀₀₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [q₁₀₀, q₀₀₁] at h0
  have hne23 : q₀₁₀ ≠ q₁₁₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [q₀₁₀, q₁₁₀] at h0
  have hne24 : q₀₁₀ ≠ q₀₀₁ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num [q₀₁₀, q₀₀₁] at h1
  have hne34 : q₁₁₀ ≠ q₀₀₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [q₁₁₀, q₀₀₁] at h0
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {q₀₀₀, q₁₀₀, q₀₁₀, q₁₁₀, q₀₀₁}
  have hP : P.Nonempty := ⟨q₀₀₀, by simp [P]⟩
  have hcard : P.card = 5 := by
    simp [P, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34]
  set G := GridSpec.ofPointCloudUniform P hP 1 (by norm_num)
  have hmin0 : bboxMin P hP 0 = 0 := by
    rw [bboxMin_apply]; simp only [P]; norm_num [q₀₀₀, q₁₀₀, q₀₁₀, q₁₁₀, q₀₀₁]
  have hmin1 : bboxMin P hP 1 = 0 := by
    rw [bboxMin_apply]; simp only [P]; norm_num [q₀₀₀, q₁₀₀, q₀₁₀, q₁₁₀, q₀₀₁]
  have hmin2 : bboxMin P hP 2 = 0 := by
    rw [bboxMin_apply]; simp only [P]; norm_num [q₀₀₀, q₁₀₀, q₀₁₀, q₁₁₀, q₀₀₁]
  have hmax0 : bboxMax P hP 0 = 1 := by
    rw [bboxMax_apply]; simp only [P]; norm_num [q₀₀₀, q₁₀₀, q₀₁₀, q₁₁₀, q₀₀₁]
  have hmax1 : bboxMax P hP 1 = 1 := by
    rw [bboxMax_apply]; simp only [P]; norm_num [q₀₀₀, q₁₀₀, q₀₁₀, q₁₁₀, q₀₀₁]
  have hmax2 : bboxMax P hP 2 = 1 := by
    rw [bboxMax_apply]; simp only [P]; norm_num [q₀₀₀, q₁₀₀, q₀₁₀, q₁₁₀, q₀₀₁]
  have hd0 : G.dims 0 = 2 := by
    simp only [G, GridSpec.ofPointCloudUniform_dims, hmax0, hmin0]; norm_num
  have hd1 : G.dims 1 = 2 := by
    simp only [G, GridSpec.ofPointCloudUniform_dims, hmax1, hmin1]; norm_num
  have hd2 : G.dims 2 = 2 := by
    simp only [G, GridSpec.ofPointCloudUniform_dims, hmax2, hmin2]; norm_num
  have hP_inGrid : ∀ p ∈ P, G.InGrid p := fun p hp ↦
    GridSpec.inGrid_ofPointCloudUniform_of_mem hP 1 (by norm_num) hp
  -- Exact voxel coordinates of the 5 points.
  have hcoord : ∀ (p : EuclideanSpace ℝ (Fin 3)) (i : Fin (G.dims 0)) (j : Fin (G.dims 1))
      (k : Fin (G.dims 2)),
      p 0 = (i : ℝ) → p 1 = (j : ℝ) → p 2 = (k : ℝ) →
      G.voxelCoord? p = some (G.voxelCoord3DEquiv.symm
        (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (i, j, k))) := by
    intro p i j k hx hy hz
    rw [G.voxelCoord?_eq_some_iff]
    intro a
    rw [G.voxelMin_eq, G.voxelMax_eq, GridSpec.ofPointCloudUniform_origin,
      GridSpec.ofPointCloudUniform_cellSize]
    set idx := G.voxelCoord3DEquiv.symm
      (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (i, j, k))
    have h0 : idx 0 = i := G.voxelCoord3DEquiv_symm_zero i j k
    have h1 : idx 1 = j := G.voxelCoord3DEquiv_symm_one i j k
    have h2 : idx 2 = k := G.voxelCoord3DEquiv_symm_two i j k
    fin_cases a
    · change bboxMin P hP 0 + (idx 0 : ℝ) * 1 ≤ p 0 ∧
        p 0 < bboxMin P hP 0 + ((idx 0 : ℕ) + 1 : ℝ) * 1
      rw [h0, hmin0, hx]; constructor <;> linarith
    · change bboxMin P hP 1 + (idx 1 : ℝ) * 1 ≤ p 1 ∧
        p 1 < bboxMin P hP 1 + ((idx 1 : ℕ) + 1 : ℝ) * 1
      rw [h1, hmin1, hy]; constructor <;> linarith
    · change bboxMin P hP 2 + (idx 2 : ℝ) * 1 ≤ p 2 ∧
        p 2 < bboxMin P hP 2 + ((idx 2 : ℕ) + 1 : ℝ) * 1
      rw [h2, hmin2, hz]; constructor <;> linarith
  -- Evaluate sliceNonEmptyCount on slices 0 and 1.
  have hslice0 : MixedCheesemap3D.sliceNonEmptyCount G P ⟨0, by omega⟩ = 4 := by
    rw [MixedCheesemap3D.sliceNonEmptyCount_eq]
    have hall :
        (Finset.univ.filter (fun p : Fin (G.dims 0) × Fin (G.dims 1) ↦
          (G.voxelPoints P (G.voxelCoord3DEquiv.symm
            (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2)
              (p.1, p.2, ⟨0, by omega⟩)))).Nonempty)).card =
          (Finset.univ : Finset (Fin (G.dims 0) × Fin (G.dims 1))).card := by
      congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
      · refine ⟨q₀₀₀, (G.mem_voxelPoints_iff P _ q₀₀₀).mpr ⟨by simp [P], ?_⟩⟩
        exact hcoord q₀₀₀ i j ⟨0, by omega⟩ (by norm_num [q₀₀₀, hi0])
          (by norm_num [q₀₀₀, hj0]) (by norm_num [q₀₀₀])
      · refine ⟨q₀₁₀, (G.mem_voxelPoints_iff P _ q₀₁₀).mpr ⟨by simp [P], ?_⟩⟩
        exact hcoord q₀₁₀ i j ⟨0, by omega⟩ (by norm_num [q₀₁₀, hi0])
          (by norm_num [q₀₁₀, hj1]) (by norm_num [q₀₁₀])
      · refine ⟨q₁₀₀, (G.mem_voxelPoints_iff P _ q₁₀₀).mpr ⟨by simp [P], ?_⟩⟩
        exact hcoord q₁₀₀ i j ⟨0, by omega⟩ (by norm_num [q₁₀₀, hi1])
          (by norm_num [q₁₀₀, hj0]) (by norm_num [q₁₀₀])
      · refine ⟨q₁₁₀, (G.mem_voxelPoints_iff P _ q₁₁₀).mpr ⟨by simp [P], ?_⟩⟩
        exact hcoord q₁₁₀ i j ⟨0, by omega⟩ (by norm_num [q₁₁₀, hi1])
          (by norm_num [q₁₁₀, hj1]) (by norm_num [q₁₁₀])
    have h4 : (Finset.univ : Finset (Fin (G.dims 0) × Fin (G.dims 1))).card = 4 := by
      simp [hd0, hd1]
    convert hall.trans h4
  have hslice1 : MixedCheesemap3D.sliceNonEmptyCount G P ⟨1, by omega⟩ = 1 := by
    rw [MixedCheesemap3D.sliceNonEmptyCount_eq]
    have hsing :
        (Finset.univ.filter (fun p : Fin (G.dims 0) × Fin (G.dims 1) ↦
          (G.voxelPoints P (G.voxelCoord3DEquiv.symm
            (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2)
              (p.1, p.2, ⟨1, by omega⟩)))).Nonempty)).card =
          ({(⟨0, by omega⟩, ⟨0, by omega⟩)} : Finset (Fin (G.dims 0) × Fin (G.dims 1))).card := by
      congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨p, hp⟩
        rw [G.mem_voxelPoints_iff] at hp
        have hbox := (G.voxelCoord?_eq_some_iff p _).mp hp.2
        have h2 := hbox 2
        rw [G.voxelMin_eq, G.voxelMax_eq, GridSpec.ofPointCloudUniform_origin,
          GridSpec.ofPointCloudUniform_cellSize, G.voxelCoord3DEquiv_symm_two, hmin2] at h2
        have hp_eq : p = q₀₀₁ := by
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp.1 with rfl | rfl | rfl | rfl | rfl
          · norm_num [q₀₀₀] at h2
          · norm_num [q₁₀₀] at h2
          · norm_num [q₀₁₀] at h2
          · norm_num [q₁₁₀] at h2
          · rfl
        subst hp_eq
        have h0 := hbox 0
        have h1 := hbox 1
        rw [G.voxelMin_eq, G.voxelMax_eq, GridSpec.ofPointCloudUniform_origin,
          GridSpec.ofPointCloudUniform_cellSize, G.voxelCoord3DEquiv_symm_zero, hmin0] at h0
        rw [G.voxelMin_eq, G.voxelMax_eq, GridSpec.ofPointCloudUniform_origin,
          GridSpec.ofPointCloudUniform_cellSize, G.voxelCoord3DEquiv_symm_one, hmin1] at h1
        norm_num [q₀₀₁] at h0 h1
        have hi0 : i.val = 0 := by exact_mod_cast h0.1
        have hj0 : j.val = 0 := by exact_mod_cast h1.1
        exact ⟨Fin.ext hi0, Fin.ext hj0⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨q₀₀₁, (G.mem_voxelPoints_iff P _ q₀₀₁).mpr ⟨by simp [P], ?_⟩⟩
        exact hcoord q₀₀₁ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
          (by norm_num [q₀₀₁]) (by norm_num [q₀₀₁]) (by norm_num [q₀₀₁])
    have h1 :
        ({(⟨0, by omega⟩, ⟨0, by omega⟩)} : Finset (Fin (G.dims 0) × Fin (G.dims 1))).card = 1 := by
      simp
    convert hsing.trans h1
  -- Non-empty voxel count = 4 + 1 = 5.
  have hnonempty_card : (G.nonEmptyVoxels P).card = 5 := by
    rw [← MixedCheesemap3D.sum_sliceNonEmptyCount G P]
    have huniv2 : (Finset.univ : Finset (Fin (G.dims 2))) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hk : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    have hne01_fin : (⟨0, by omega⟩ : Fin (G.dims 2)) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [huniv2, Finset.sum_pair hne01_fin, hslice0, hslice1]
  have hD_count : (DenseCheesemap3D.ofPointCloud G P).storedVoxelCount = 8 := by
    rw [DenseCheesemap3D.storedVoxelCount_eq_totalVoxels, G.totalVoxels_three, hd0, hd1, hd2]
  have hS_count : (SparseCheesemap3D.ofPointCloud G P).storedVoxelCount = 5 := by
    rw [SparseCheesemap3D.storedVoxelCount_ofPointCloud, hnonempty_card]
  have hM_s0_dense : ∀ hk0 : 0 < G.dims 2,
      ((MixedCheesemap3D.ofPointCloudDefault G P).slices ⟨0, hk0⟩).isDense = true := by
    intro hk0
    rw [MixedCheesemap3D.ofPointCloudDefault_eq, MixedCheesemap3D.slice_isDense_iff, hslice0,
      hd0, hd1, defaultMixedThreshold_eq]
    norm_num
  have hM_s1_sparse : ∀ hk1 : 1 < G.dims 2,
      ((MixedCheesemap3D.ofPointCloudDefault G P).slices ⟨1, hk1⟩).isDense = false := by
    intro hk1
    have hnot : ¬ ((MixedCheesemap3D.ofPointCloudDefault G P).slices ⟨1, hk1⟩).isDense = true := by
      rw [MixedCheesemap3D.ofPointCloudDefault_eq, MixedCheesemap3D.slice_isDense_iff, hslice1,
        hd0, hd1, defaultMixedThreshold_eq]
      norm_num
    cases h : ((MixedCheesemap3D.ofPointCloudDefault G P).slices ⟨1, hk1⟩).isDense
    · rfl
    · exact absurd h hnot
  have hM_count : (MixedCheesemap3D.ofPointCloudDefault G P).storedVoxelCount = 5 := by
    have hge := mixed_storedVoxelCount_ge_sparse G P defaultMixedThreshold
      defaultMixedThreshold_pos defaultMixedThreshold_le_one
    rw [← MixedCheesemap3D.ofPointCloudDefault_eq, hS_count] at hge
    have hle : (MixedCheesemap3D.ofPointCloudDefault G P).storedVoxelCount ≤ 5 := by
      rw [MixedCheesemap3D.storedVoxelCount_eq_sum]
      have huniv2 : (Finset.univ : Finset (Fin (G.dims 2))) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hk : k.val = 0 ∨ k.val = 1 := by omega
        rcases hk with h0 | h1
        · left; exact Fin.ext h0
        · right; exact Fin.ext h1
      have hne01_fin : (⟨0, by omega⟩ : Fin (G.dims 2)) ≠ ⟨1, by omega⟩ := by
        simp [Fin.ext_iff]
      rw [huniv2, Finset.sum_pair hne01_fin]
      set M0 := MixedCheesemap3D.ofPointCloudDefault G P
      have h0_le : (M0.slices ⟨0, by omega⟩).storedVoxelCount ≤ 4 := by
        have hb := ((M0.slices ⟨0, by omega⟩).storedVoxelCount_bounds).2
        have hmul : G.dims 0 * G.dims 1 = 4 := by rw [hd0, hd1]
        omega
      have h1_eq : (M0.slices ⟨1, by omega⟩).storedVoxelCount = 1 := by
        rw [SliceStorage.storedVoxelCount_eq_nonEmptyCount_of_not_isDense
          (hM_s1_sparse (by omega))]
        dsimp only [M0]
        rw [MixedCheesemap3D.ofPointCloudDefault_eq,
          MixedCheesemap3D.slice_nonEmptyCount_ofPointCloud, hslice1]
      omega
    omega
  have hM_cost :
      (MixedCheesemap3D.ofPointCloudDefault G P).voxelByteCost 1 2 <
        ((SparseCheesemap3D.ofPointCloud G P).storedVoxelCount : ℝ) * 2 := by
    rw [MixedCheesemap3D.ofPointCloudDefault_eq]
    exact mixed_voxelByteCost_lt_sparse_of_dense_slice G P
      defaultMixedThreshold_pos defaultMixedThreshold_le_one (by norm_num)
      (by rw [defaultMixedThreshold_eq]; norm_num) ⟨0, by omega⟩
      (by rw [← MixedCheesemap3D.ofPointCloudDefault_eq]; exact hM_s0_dense (by omega))
  -- Spherical kernel B(0, 1) returns exactly {q₀₀₀, q₁₀₀, q₀₁₀, q₀₀₁} (card = 4).
  have hker_card :
      ((DenseCheesemap3D.ofPointCloud G P).kernelSearch
        (sphericalKernel !₂[0, 0, 0] 1)).card = 4 := by
    rw [dense_kernelSearch_eq_filter G hP_inGrid]
    have hfilt : P.filter (sphericalKernel !₂[0, 0, 0] 1).isInside = {q₀₀₀, q₁₀₀, q₀₁₀, q₀₀₁} := by
      ext p
      simp only [Finset.mem_filter, sphericalKernel_isInside, Finset.mem_insert,
        Finset.mem_singleton, P]
      have hd000 : dist q₀₀₀ !₂[0, 0, 0] ≤ 1 := by simp [q₀₀₀]
      have hd100 : dist q₁₀₀ !₂[0, 0, 0] ≤ 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; norm_num [q₁₀₀, Real.dist_eq]
      have hd010 : dist q₀₁₀ !₂[0, 0, 0] ≤ 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; norm_num [q₀₁₀, Real.dist_eq]
      have hd001 : dist q₀₀₁ !₂[0, 0, 0] ≤ 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; norm_num [q₀₀₁, Real.dist_eq]
      have hd110 : 1 < dist q₁₁₀ !₂[0, 0, 0] := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        have hsq : dist (q₁₁₀ 0) ((!₂[(0 : ℝ), 0, 0]) 0) ^ 2 +
            dist (q₁₁₀ 1) ((!₂[(0 : ℝ), 0, 0]) 1) ^ 2 +
            dist (q₁₁₀ 2) ((!₂[(0 : ℝ), 0, 0]) 2) ^ 2 = 2 := by
          norm_num [q₁₁₀, Real.dist_eq]
        rw [hsq]
        have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
        rw [h1]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hle⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · linarith [hd110]
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, hd000⟩
        · exact ⟨Or.inr (Or.inl rfl), hd100⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hd010⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hd001⟩
    rw [hfilt]
    simp [hne01, hne02, hne04, hne12, hne14, hne24]
  have hknn :
      IsKNearestNeighbors P !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3
        ((DenseCheesemap3D.ofPointCloud G P).knnSearch !₂[(2 : ℝ) / 10, 1 / 10, 5 / 100] 3
          (5 / 100) 1 ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius) :=
    dense_knnSearch_alg2Guarded_isKNearestNeighbors G hP_inGrid _ 3 (by norm_num) (by norm_num)
  have hdens : pointCloudDensity P hP = 5 := by
    unfold pointCloudDensity bboxArea2D
    rw [hcard, hmax0, hmin0, hmax1, hmin1]
    norm_num
  have hloc : 0 < localDensity2D P 1 !₂[0, 0, 0] :=
    localDensity2D_pos (p := q₀₀₀) (by simp [P]) (by norm_num)
  refine ⟨P, hP, hcard, hd0, hd1, hd2, hD_count, hS_count, hM_count, hM_s0_dense, hM_s1_sparse,
    hM_cost, hker_card, sparse_kernelSearch_eq_dense G P _,
    by rw [MixedCheesemap3D.ofPointCloudDefault_eq]; exact mixed_kernelSearch_eq_dense G P _ _ _ _,
    hknn, sparse_knnSearch_eq_dense G P _ _ _ _ _ _,
    by
      rw [MixedCheesemap3D.ofPointCloudDefault_eq]
      exact mixed_knnSearch_eq_dense G P _ _ _ _ _ _ _ _ _,
    hdens, hloc⟩

end Papers.arxiv_2502_11602
