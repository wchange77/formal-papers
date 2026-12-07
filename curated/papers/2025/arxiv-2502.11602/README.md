# Cheesemap: A High-Performance Point-Indexing Data Structure for Neighbor Search in LiDAR Data

Lean 4 (`v4.36.0`) formalization of the data structures, spatial indexing algorithms, correctness
proofs, complexity and memory-overhead bounds, and point-cloud density definitions from Ruben Laso
and Miguel Yermo, *"Cheesemap: A High-Performance Point-Indexing Data Structure for Neighbor Search
in LiDAR Data"* (`arXiv:2502.11602`).

## Source & Attribution

- **Title**: *Cheesemap: A High-Performance Point-Indexing Data Structure for Neighbor Search in LiDAR Data*
- **Author(s)**: Ruben Laso, Miguel Yermo
- **Copyright**: Copyright © 2025 Ruben Laso, Miguel Yermo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11602 (`arXiv:2502.11602`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2502_11602`, are exported by
`Papers/arxiv_2502_11602.lean`, and are proved unconditionally under standard Lean axioms.

This formalization covers all mathematical definitions, data-structure representations, algorithms,
invariants, exactness and termination guarantees, visited-voxel and memory-overhead bounds, and
density metrics in Sections 3, 4.1, and 5.2 of `main.tex`
(`arXiv:2502.11602`). Empirical C++ benchmark timings, hardware configurations, and dataset
measurement tables (Sections 4.2–4.4 and 5.1–5.3) are experimental evaluations outside the scope of
formal proof.

### Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_11602/Grid.lean` | Bounding box (`bboxMin`, `bboxMax`), voxel grid (`GridSpec`), 0-based coordinate mapping (`rawVoxelCoord`, `voxelCoord?`, `voxelPoints`), voxel partition theorem, and 2D/3D row-major global index bijections (`globalIndex2D`, `globalIndex3D`). |
| `Papers/arxiv_2502_11602/Flavors.lean` | Dense (`DenseCheesemap2D`, `DenseCheesemap3D`), Sparse (`Std.HashMap`-backed `SparseCheesemap2D`, `SparseCheesemap3D`), and Mixed (`z`-sliced `SliceStorage`, `MixedCheesemap3D` with dynamic sparse-to-dense promotion at threshold `τ`, default `4 / 5 = 80%`) representations, global-index reordering (`reorderedPoints`), representation equivalence, and stored-voxel / memory-footprint bounds. |
| `Papers/arxiv_2502_11602/KernelSearch.lean` | General `SearchKernel` interface (`box()` / `is_inside()`), canonical spherical, open-spherical, cubic (`L_∞`), `L_1`, and 2D cylindrical kernels, and Algorithm 1 (`kernelSearch`) soundness, completeness, flavor invariance, and worst-case visited-voxel bounds. |
| `Papers/arxiv_2502_11602/KnnSearch.lean` | Exact `k`-NN specification (`IsKNearestNeighbors`), distance-sorted candidate extraction (`takeKNearest`), inscribed-ball initial radius (`initialRadius`), taboo-list bounding-box compression (`biUnion_ballVoxelBox_eq_last`), stopping-criterion soundness, compiled-source discrepancy witnesses, and termination and exact `k`-NN correctness of repaired Algorithm 2 (`knnSearch`). |
| `Papers/arxiv_2502_11602/DensityAndWitnesses.lean` | Global, 2D circular local, and histogram-weighted density metrics (`pointCloudDensity`, `localDensity2D`, `weightedDensity`) and an unconditional non-degenerate 3D joint-hypothesis witness (`exists_cheesemap_nondegenerate_3d_witness`). |

### Statement Correspondence (`main.tex`)

| Source item (`main.tex` lines) | Lean declaration(s) in `Papers.arxiv_2502_11602` |
| :--- | :--- |
| Bounding box `p⁻`, `p⁺` (§3.1, L518–522) | `bboxMin`, `bboxMax`, `bboxMin_le_apply`, `apply_le_bboxMax`, `exists_mem_eq_bboxMin`, `exists_mem_eq_bboxMax` |
| Grid dimensions `\label{eq:grid-size}` (§3.2, L536) & 2D projection (L529–531) | `GridSpec`, `GridSpec.ofPointCloud`, `GridSpec.ofPointCloudUniform`, `GridSpec.project2D` |
| Point-to-voxel indices `\label{eq:chs-point-to-idcs}` (§3.2, L544) | `GridSpec.rawVoxelCoord`, `GridSpec.inGrid_ofPointCloud_of_mem`, `GridSpec.voxelCoord?_eq_some_iff`, `GridSpec.biUnion_voxelPoints_eq`, `GridSpec.sum_card_voxelPoints_eq` |
| Global indices `\label{eq:indices-to-global-2D}`, `\label{eq:indices-to-global-3D}` (§3.3.1, L557–559) | `globalIndex2D`, `globalIndex2D_val`, `globalIndex3D`, `globalIndex3D_val`, `globalIndex3D_symm_val`, `GridSpec.voxelCoord2DEquiv`, `GridSpec.voxelCoord3DEquiv` |
| Dense, Sparse, and Mixed flavors & reordering (§3.3, L547–617; §3.5, L793–803) | `DenseCheesemap2D`, `DenseCheesemap3D`, `DenseCheesemap3D.reorderedPoints`, `SparseCheesemap2D`, `SparseCheesemap3D`, `SliceStorage`, `MixedCheesemap3D`, `MixedCheesemap3D.slice_isDense_iff`, `sparse_lookup_eq_dense_lookup`, `mixed_lookup_eq_dense_lookup` |
| Kernel interface & canonical kernels (§2, L360–363; §3.4.1, L623–693) | `SearchKernel`, `sphericalKernel`, `openSphericalKernel`, `cubicKernel`, `l1Kernel`, `cylindricalKernel2D` |
| Algorithm 1 `\label{alg:chs-kernel-search}` (§3.4.1, L696–716) | `kernelSearch`, `kernelSearch_eq_filter`, `dense_kernelSearch_eq_filter`, `sparse_kernelSearch_eq_filter`, `mixed_kernelSearch_eq_filter`, `GridSpec.card_kernelCoordRange_le`, `GridSpec.card_kernelCoordRange_spherical_le` |
| Candidate filtering `\label{eq:chs-knn-cand-within-radius}`, initial radius, & taboo-box compression (§3.4.2, L724–740; §3.5, L805–818) | `IsKNearestNeighbors`, `takeKNearest`, `isKNearestNeighbors_takeKNearest`, `initialRadius`, `mem_voxel_of_dist_lt_initialRadius`, `GridSpec.biUnion_ballVoxelBox_eq_last`, `candWithinRadius_eq_filter_of_ballVoxelBox_subset`, `isKNearestNeighbors_takeKNearest_of_knn_exit` |
| Algorithm 2 `\label{alg:chs-knn-search}` (§3.4.2, L743–788) | `knnSearch`, `knnSearch_isKNearestNeighbors`, `knnSearch_alg2Guarded_isKNearestNeighbors`, `knnSearch_volumeMatched_isKNearestNeighbors`, `knnSearch_monotonic_isKNearestNeighbors`, `sparse_knnSearch_eq_dense`, `mixed_knnSearch_eq_dense` |
| Dataset density & weighted density (§4.1, L847–852) | `bboxArea2D`, `pointCloudDensity`, `localCircularNeighbors2D`, `localDensity2D`, `histogramFreq`, `weightedDensity`, `weightedDensity_eq_mean`, `weightedDensity_bounds` |
| Memory footprint & stored-voxel bounds (§5.2, L978–995) | `theoreticalMinMemory`, `memoryFootprint`, `sparse_storedVoxelCount_le_card`, `mixed_storedVoxelCount_ge_sparse`, `mixed_storedVoxelCount_le_dense`, `mixed_storedVoxelCount_le_div_threshold`, `mixed_voxelByteCost_lt_sparse_of_dense_slice` |

## Formalization Notes

Four localized statement discrepancies in the compiled source (`main.tex`,
`arXiv:2502.11602`) were identified and resolved with compiling standard-Lean-axioms witnesses:

1. **Zero-based vs. one-based voxel indexing (`\label{eq:grid}`, `main.tex:538` vs. `\label{eq:chs-point-to-idcs}`, `main.tex:544`, and `\label{eq:indices-to-global-3D}`, `main.tex:559`)**:
   Equation `\label{eq:grid}` writes `i = 1, ..., n_x`, `j = 1, ..., n_y`, `k = 1, ..., n_k` (with
   `n_k` denoting `n_z`), whereas `\label{eq:chs-point-to-idcs}` produces `0`-based floor indices
   `0 ≤ i < n_x`, `0 ≤ j < n_y`, `0 ≤ k < n_z` and `\label{eq:indices-to-global-3D}` maps
   `(i, j, k) ↦ i (n_y n_z) + j n_z + k` into an array of length `n_x n_y n_z`. Theorem
   `Papers.arxiv_2502_11602.oneBased_globalIndex3D_overflow` confirms that `1`-based endpoints
   overflow `n_x n_y n_z`; the formalization uses `0`-based coordinates `Fin (G.dims a)`, under
   which `globalIndex2D` and `globalIndex3D` are exact bijections.

2. **Density-based radius update in Section 3.4.2 prose (`main.tex:747`) vs. Algorithm 2 (`main.tex:780`)**:
   With `ρ = |P̂_cand| / ((4/3) π r^3)` (`main.tex:745, 779`), the prose equation at `main.tex:747`
   writes `r = (ρ / k)^(1/3)` (inverted ratio), while Algorithm 2 at `main.tex:780` writes
   `r = (k / ρ)^(1/3)` (omitting the sphere-volume constant `(4/3) π` when inverting
   `(4/3) π r'^3 = k / ρ`).
   - Theorem `Papers.arxiv_2502_11602.proseNextRadius_shrinks_counterexample` shows that
     `proseNextRadius 1 10 1 < 1`, so the prose formula can shrink the search radius instead of
     expanding it.
   - Theorems `Papers.arxiv_2502_11602.alg2NextRadius_eq`, `alg2NextRadius_gt_mul`, and
     `alg2NextRadius_volume_mismatch` show that Algorithm 2's `(k / ρ)^(1/3)` equals
     `r * ((4/3) π k / m)^(1/3)`, which overestimates the target ball volume `k / ρ` by factor
     `(4/3) π` yet strictly expands `r` whenever `0 < m ≤ k` and `r > 0`.
   - Theorems `Papers.arxiv_2502_11602.volumeMatchedNextRadius_sphereVolume` and
     `volumeMatchedNextRadius_ge_mul` verify the exact volume-matched formula
     `r' = (k / ((4/3) π ρ))^(1/3) = r * (k / m)^(1/3)`.

3. **Zero initial radius on voxel faces (`main.tex:738, 764, 779`)**:
   Whenever the query center `c` lies on a boundary face of its voxel (including any point
   attaining a bounding-box minimum `p⁻_a`), `initialRadius` vanishes (`initialRadius_eq_zero_of_boundary`)
   and `sphereVolume3D 0 = 0` (`alg2NextRadius_at_zero`), causing division by zero in
   `main.tex:779`. In the repaired `knnSearch`, both `alg2GuardedNextRadius` and
   `volumeMatchedGuardedNextRadius` fall back to the monotonic step `r + s` when `r ≤ 0`, `m = 0`,
   or `k ≤ m`, guaranteeing strict positive progress and finite termination.

4. **Algorithm 2 return value when exiting via `T = G` (`main.tex:765, 777-785`)**:
   In Algorithm 2, if `T` becomes equal to the full grid `G` during an iteration whose current
   radius `r` still has `|P̂_cand| < k`, the loop updates `r` and then exits because `T ≠ G` is
   false, returning the pre-update set `P̂_cand` with fewer than `k` points even though `P_cand = P`
   contains at least `k` points. Theorem
   `Papers.arxiv_2502_11602.alg2Literal_returns_fewer_than_k_counterexample` constructs an
   explicit 3-point cloud in `EuclideanSpace ℝ (Fin 3)` with positive initial radius `r₀ = 1 / 10`
   and `k = 2` where the literal loop exits in one iteration and returns only `1` point. Finalizing
   with `takeKNearest finalSt.Pcand c k` (matching Section 3.5's distance-sorted candidate list,
   `main.tex:811-818`) repairs both exit cases (`k ≤ |P̂_cand|` and `T = G`), as proved in
   `knnSearch_isKNearestNeighbors`.
