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

public import Papers.arxiv_2502_11602.Grid
public import Std.Data.HashMap.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Std.Data.HashMap.Lemmas

/-!
# Dense, Sparse, and Mixed Cheesemap Flavors

Formalization of Section 3.3 (Dense, Sparse, and Mixed Cheesemap representations), Section 3.5
(point reordering by global index and dense voxel existence), and Section 5.2 (voxel-count and
memory-footprint bounds) of Ruben Laso and Miguel Yermo, *"Cheesemap: A High-Performance
Point-Indexing Data Structure for Neighbor Search in LiDAR Data"* (`arXiv:2502.11602`,
`main.tex`, lines 547–617, 793–803, and 975–995).

## Main definitions

* `Papers.arxiv_2502_11602.DenseCheesemap2D`, `Papers.arxiv_2502_11602.DenseCheesemap3D`:
  flat global-index arrays of voxels (`main.tex:552-563`), with cache-friendly global-index
  reordering `DenseCheesemap3D.reorderedPoints` (`main.tex:793-796`).
* `Papers.arxiv_2502_11602.SparseCheesemap2D`, `Papers.arxiv_2502_11602.SparseCheesemap3D`:
  hash-map-backed (`Std.HashMap`) storage containing exclusively non-empty voxels keyed by global
  index (`main.tex:564-598`, `main.tex:800-803`).
* `Papers.arxiv_2502_11602.SliceStorage`, `Papers.arxiv_2502_11602.MixedCheesemap3D`,
  `Papers.arxiv_2502_11602.defaultMixedThreshold`: `z`-sliced hybrid storage starting all
  slices sparse and dynamically promoting any slice reaching occupancy threshold `τ` (default
  `4 / 5 = 80%`) to dense (`main.tex:599-617`).
* `Papers.arxiv_2502_11602.theoreticalMinMemory`, `Papers.arxiv_2502_11602.memoryFootprint`:
  pointer-plus-voxel memory decomposition (`main.tex:978-995`).

## Main results

* `DenseCheesemap3D.mem_reorderedPoints_iff`, `DenseCheesemap3D.nodup_reorderedPoints`,
  `DenseCheesemap3D.length_reorderedPoints`: global-index reordering preserves the exact point
  cloud without duplication.
* `sparse_lookup_eq_dense_lookup`, `mixed_lookup_eq_dense_lookup`,
  `mixed_lookup_eq_sparse_lookup`: exact observational equivalence of Dense, Sparse, and Mixed
  Cheesemaps built from the same point cloud.
* `MixedCheesemap3D.slice_isDense_iff`: exact occupancy characterization of sparse-to-dense slice
  promotion after incremental insertion.
* `sparse_storedVoxelCount_eq`, `mixed_storedVoxelCount_ge_sparse`,
  `mixed_storedVoxelCount_le_dense`, `mixed_storedVoxelCount_le_div_threshold`: exact stored-voxel
  bounds showing Mixed sits between Sparse and Dense and within factor `1 / τ` of Sparse.
* `mixed_voxelMemory_lt_sparse_of_dense_slice`: proves when Mixed uses strictly less memory than
  Sparse (`main.tex:993-994`).
-/

public section

namespace Papers.arxiv_2502_11602

/-! ### Dense Cheesemap (2D and 3D; §3.3.1, `main.tex:552-563`) -/

/-- Dense 2D Cheesemap storing a flat array of `n_x * n_y` voxels indexed by `globalIndex2D`
(`main.tex:552-563`). -/
@[ext]
structure DenseCheesemap2D (G : GridSpec 2) where
  /-- Flat array of voxel point sets indexed by global index `i * n_y + j`. -/
  cells : Fin (G.dims 0 * G.dims 1) → Finset (EuclideanSpace ℝ (Fin 2))

namespace DenseCheesemap2D

/-- Build a 2D dense Cheesemap from a point cloud `P`. -/
noncomputable def ofPointCloud (G : GridSpec 2) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    DenseCheesemap2D G where
  cells g := G.voxelPoints P (G.voxelCoord2DEquiv.symm g)

/-- Lookup the voxel at 2D coordinate `idx` in `O(1)` array access via `globalIndex2D`. -/
def lookup {G : GridSpec 2} (M : DenseCheesemap2D G) (idx : VoxelCoord G) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  M.cells (G.voxelCoord2DEquiv idx)

/-- Number of voxel slots allocated by a 2D dense Cheesemap (`n_x * n_y`). -/
def storedVoxelCount {G : GridSpec 2} (_M : DenseCheesemap2D G) : ℕ :=
  G.dims 0 * G.dims 1

/-- Lookup in `DenseCheesemap2D.ofPointCloud` returns `G.voxelPoints P idx`. -/
@[simp]
theorem lookup_ofPointCloud (G : GridSpec 2) (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (idx : VoxelCoord G) :
    (ofPointCloud G P).lookup idx = G.voxelPoints P idx := by
  simp [lookup, ofPointCloud]

/-- `storedVoxelCount` of a 2D dense Cheesemap equals `G.totalVoxels`. -/
theorem storedVoxelCount_eq_totalVoxels {G : GridSpec 2} (M : DenseCheesemap2D G) :
    M.storedVoxelCount = G.totalVoxels := by
  rw [storedVoxelCount, G.totalVoxels_two]

end DenseCheesemap2D

/-- Dense 3D Cheesemap storing a flat array of `n_x * n_y * n_z` voxels indexed by
`globalIndex3D` (`main.tex:552-563`). -/
@[ext]
structure DenseCheesemap3D (G : GridSpec 3) where
  /-- Flat array of voxel point sets indexed by global index `i * (n_y * n_z) + j * n_z + k`. -/
  cells : Fin (G.dims 0 * (G.dims 1 * G.dims 2)) → Finset (EuclideanSpace ℝ (Fin 3))

namespace DenseCheesemap3D

/-- Build a 3D dense Cheesemap from a point cloud `P`. -/
noncomputable def ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    DenseCheesemap3D G where
  cells g := G.voxelPoints P (G.voxelCoord3DEquiv.symm g)

/-- Lookup the voxel at 3D coordinate `idx` in `O(1)` array access via `globalIndex3D`
(`main.tex:798`: every grid voxel exists without an existence branch). -/
def lookup {G : GridSpec 3} (M : DenseCheesemap3D G) (idx : VoxelCoord G) :
    Finset (EuclideanSpace ℝ (Fin 3)) :=
  M.cells (G.voxelCoord3DEquiv idx)

/-- Number of voxel slots allocated by a 3D dense Cheesemap (`n_x * n_y * n_z`). -/
def storedVoxelCount {G : GridSpec 3} (_M : DenseCheesemap3D G) : ℕ :=
  G.dims 0 * (G.dims 1 * G.dims 2)

/-- Lookup in `DenseCheesemap3D.ofPointCloud` returns `G.voxelPoints P idx`. -/
@[simp]
theorem lookup_ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (idx : VoxelCoord G) :
    (ofPointCloud G P).lookup idx = G.voxelPoints P idx := by
  simp [lookup, ofPointCloud]

/-- `storedVoxelCount` of a 3D dense Cheesemap equals `G.totalVoxels`. -/
theorem storedVoxelCount_eq_totalVoxels {G : GridSpec 3} (M : DenseCheesemap3D G) :
    M.storedVoxelCount = G.totalVoxels := by
  rw [storedVoxelCount, G.totalVoxels_three, Nat.mul_assoc]

/-- Reorder all points in a dense Cheesemap by increasing global voxel index `g(i, j, k)` so
points in the same voxel occupy contiguous positions (`main.tex:793-796`). -/
noncomputable def reorderedPoints {G : GridSpec 3} (M : DenseCheesemap3D G) :
    List (EuclideanSpace ℝ (Fin 3)) :=
  (List.finRange (G.dims 0 * (G.dims 1 * G.dims 2))).flatMap fun g ↦ (M.cells g).toList

/-- Membership in `reorderedPoints` of `DenseCheesemap3D.ofPointCloud G P` coincides with
membership in `P` whenever `P` lies in `G` (`main.tex:793-796`). -/
theorem mem_reorderedPoints_iff (G : GridSpec 3) {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ p ∈ P, G.InGrid p) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ (ofPointCloud G P).reorderedPoints ↔ p ∈ P := by
  simp only [reorderedPoints, ofPointCloud, List.mem_flatMap, List.mem_finRange, true_and,
    Finset.mem_toList, G.mem_voxelPoints_iff]
  constructor
  · rintro ⟨_, hp, _⟩
    exact hp
  · intro hp
    exact ⟨G.voxelCoord3DEquiv (G.voxelCoordOf p (hP p hp)), hp, by
      simpa using G.voxelCoord?_of_inGrid (hP p hp)⟩

/-- `reorderedPoints` contains no duplicate points. -/
theorem nodup_reorderedPoints (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    (ofPointCloud G P).reorderedPoints.Nodup := by
  unfold reorderedPoints
  rw [List.nodup_flatMap]
  refine ⟨fun g _ ↦ Finset.nodup_toList _, ?_⟩
  have hnodup : (List.finRange (G.dims 0 * (G.dims 1 * G.dims 2))).Nodup := List.nodup_finRange _
  refine hnodup.imp_of_mem fun {g₁ g₂} _ _ hne ↦ ?_
  intro p hp₁ hp₂
  rw [Finset.mem_toList] at hp₁ hp₂
  have hdisj := G.voxelPoints_disjoint P (G.voxelCoord3DEquiv.symm.injective.ne hne)
  exact Finset.disjoint_left.mp hdisj hp₁ hp₂

/-- The reordered list has exact length `P.card`, confirming it is a permutation of `P`. -/
theorem length_reorderedPoints (G : GridSpec 3) {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ p ∈ P, G.InGrid p) :
    (ofPointCloud G P).reorderedPoints.length = P.card := by
  classical
  have hset : (ofPointCloud G P).reorderedPoints.toFinset = P := by
    ext p
    rw [List.mem_toFinset, mem_reorderedPoints_iff G hP]
  rw [← List.toFinset_card_of_nodup (nodup_reorderedPoints G P), hset]

end DenseCheesemap3D

/-! ### Sparse Cheesemap (2D and 3D; §3.3.2, `main.tex:564-598`) -/

/-- Sparse 2D Cheesemap storing only non-empty voxels in a `Std.HashMap` keyed by 2D global index
(`main.tex:564-598`). -/
structure SparseCheesemap2D (G : GridSpec 2) where
  /-- Hash map from 2D global voxel index to its non-empty point set. -/
  table : Std.HashMap (Fin (G.dims 0 * G.dims 1)) (Finset (EuclideanSpace ℝ (Fin 2)))
  /-- Sparsity invariant: every stored voxel contains at least one point (`main.tex:565`). -/
  nonempty_values : ∀ (g : Fin (G.dims 0 * G.dims 1)) (v : Finset (EuclideanSpace ℝ (Fin 2))),
    table[g]? = some v → v.Nonempty

namespace SparseCheesemap2D

/-- Empty 2D sparse Cheesemap storing zero voxels. -/
def empty (G : GridSpec 2) : SparseCheesemap2D G where
  table := ∅
  nonempty_values _ _ h := by simp at h

/-- Lookup the point set at 2D voxel coordinate `idx` (returning `∅` if absent). -/
def lookup {G : GridSpec 2} (M : SparseCheesemap2D G) (idx : VoxelCoord G) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  (M.table[G.voxelCoord2DEquiv idx]?).getD ∅

/-- Number of non-empty voxels currently stored in the hash map. -/
def storedVoxelCount {G : GridSpec 2} (M : SparseCheesemap2D G) : ℕ :=
  M.table.size

/-- Insert a single point `p` into a 2D sparse Cheesemap, preserving `nonempty_values`. -/
noncomputable def insertPoint {G : GridSpec 2} (M : SparseCheesemap2D G)
    (p : EuclideanSpace ℝ (Fin 2)) : SparseCheesemap2D G := by
  classical
  exact match G.voxelCoord? p with
  | none => M
  | some idx =>
    let g := G.voxelCoord2DEquiv idx
    let nextSet := insert p ((M.table[g]?).getD ∅)
    { table := M.table.insert g nextSet
      nonempty_values := fun g' v hv ↦ by
        rw [Std.HashMap.getElem?_insert] at hv
        split_ifs at hv with hgg'
        · cases hv
          exact Finset.insert_nonempty p _
        · exact M.nonempty_values g' v hv }

/-- Build a 2D sparse Cheesemap from `P` by incremental insertion. -/
noncomputable def ofPointCloud (G : GridSpec 2) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    SparseCheesemap2D G :=
  P.toList.foldl insertPoint (empty G)

/-- Lookup in `empty` is always `∅`. -/
@[simp]
theorem lookup_empty (G : GridSpec 2) (idx : VoxelCoord G) :
    (empty G).lookup idx = ∅ := by
  simp [lookup, empty]

/-- Exact effect of `insertPoint` on voxel lookup. -/
theorem lookup_insertPoint {G : GridSpec 2} (M : SparseCheesemap2D G)
    (p : EuclideanSpace ℝ (Fin 2)) (idx : VoxelCoord G) :
    (M.insertPoint p).lookup idx =
      if G.voxelCoord? p = some idx then insert p (M.lookup idx) else M.lookup idx := by
  classical
  unfold insertPoint lookup
  cases h : G.voxelCoord? p with
  | none =>
    simp
  | some idx₀ =>
    simp only [Option.some.injEq]
    rw [Std.HashMap.getElem?_insert]
    by_cases heq : idx₀ = idx
    · subst heq
      simp
    · have hne : (G.voxelCoord2DEquiv idx₀ == G.voxelCoord2DEquiv idx) = false := by
        rw [beq_eq_false_iff_ne]
        exact G.voxelCoord2DEquiv.injective.ne heq
      simp [heq, hne]

private theorem lookup_foldl_insertPoint {G : GridSpec 2} (l : List (EuclideanSpace ℝ (Fin 2)))
    (M : SparseCheesemap2D G) (idx : VoxelCoord G) :
    (l.foldl insertPoint M).lookup idx =
      M.lookup idx ∪ (l.toFinset.filter (fun p ↦ G.voxelCoord? p = some idx)) := by
  classical
  induction l generalizing M with
  | nil =>
    simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, lookup_insertPoint, List.toFinset_cons]
    ext q
    by_cases hp : G.voxelCoord? p = some idx
    · simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ((rfl | hM) | ⟨hq, hidx⟩)
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inl hM
        · exact Or.inr ⟨Or.inr hq, hidx⟩
      · rintro (hM | ⟨rfl | hq, hidx⟩)
        · exact Or.inl (Or.inr hM)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hq, hidx⟩
    · simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (hM | ⟨hq, hidx⟩)
        · exact Or.inl hM
        · exact Or.inr ⟨Or.inr hq, hidx⟩
      · rintro (hM | ⟨rfl | hq, hidx⟩)
        · exact Or.inl hM
        · exact (hp hidx).elim
        · exact Or.inr ⟨hq, hidx⟩

/-- Lookup in `SparseCheesemap2D.ofPointCloud` returns `G.voxelPoints P idx`. -/
@[simp]
theorem lookup_ofPointCloud (G : GridSpec 2) (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (idx : VoxelCoord G) :
    (ofPointCloud G P).lookup idx = G.voxelPoints P idx := by
  classical
  rw [ofPointCloud, lookup_foldl_insertPoint, lookup_empty, Finset.empty_union]
  ext p
  simp [G.mem_voxelPoints_iff]

end SparseCheesemap2D

/-- Sparse 3D Cheesemap storing only non-empty voxels in a `Std.HashMap` keyed by 3D global index
(`main.tex:564-598`, `main.tex:800-803`). -/
structure SparseCheesemap3D (G : GridSpec 3) where
  /-- Hash map from 3D global voxel index to its non-empty point set. -/
  table : Std.HashMap (Fin (G.dims 0 * (G.dims 1 * G.dims 2))) (Finset (EuclideanSpace ℝ (Fin 3)))
  /-- Sparsity invariant: every stored voxel contains at least one point (`main.tex:565`). -/
  nonempty_values :
    ∀ (g : Fin (G.dims 0 * (G.dims 1 * G.dims 2))) (v : Finset (EuclideanSpace ℝ (Fin 3))),
      table[g]? = some v → v.Nonempty

namespace SparseCheesemap3D

/-- Empty 3D sparse Cheesemap storing zero voxels. -/
def empty (G : GridSpec 3) : SparseCheesemap3D G where
  table := ∅
  nonempty_values _ _ h := by simp at h

/-- Lookup the point set at 3D voxel coordinate `idx` (returning `∅` if absent). -/
def lookup {G : GridSpec 3} (M : SparseCheesemap3D G) (idx : VoxelCoord G) :
    Finset (EuclideanSpace ℝ (Fin 3)) :=
  (M.table[G.voxelCoord3DEquiv idx]?).getD ∅

/-- Whether the hash map contains a voxel entry at `idx` (`\exists v_{ijk}` in Algorithm 1–2). -/
def containsVoxel {G : GridSpec 3} (M : SparseCheesemap3D G) (idx : VoxelCoord G) : Bool :=
  M.table.contains (G.voxelCoord3DEquiv idx)

/-- Number of non-empty voxels currently stored in the hash map. -/
def storedVoxelCount {G : GridSpec 3} (M : SparseCheesemap3D G) : ℕ :=
  M.table.size

/-- A key is present in a sparse Cheesemap iff its `lookup` is nonempty. -/
theorem containsVoxel_eq_true_iff {G : GridSpec 3} (M : SparseCheesemap3D G)
    (idx : VoxelCoord G) :
    M.containsVoxel idx = true ↔ (M.lookup idx).Nonempty := by
  unfold containsVoxel lookup
  rw [Std.HashMap.contains_iff_mem, Std.HashMap.mem_iff_isSome_getElem?]
  cases h : M.table[G.voxelCoord3DEquiv idx]? with
  | none =>
    simp
  | some v =>
    simp [M.nonempty_values _ _ h]

/-- Insert a single point `p` into a 3D sparse Cheesemap, preserving `nonempty_values`. -/
noncomputable def insertPoint {G : GridSpec 3} (M : SparseCheesemap3D G)
    (p : EuclideanSpace ℝ (Fin 3)) : SparseCheesemap3D G := by
  classical
  exact match G.voxelCoord? p with
  | none => M
  | some idx =>
    let g := G.voxelCoord3DEquiv idx
    let nextSet := insert p ((M.table[g]?).getD ∅)
    { table := M.table.insert g nextSet
      nonempty_values := fun g' v hv ↦ by
        rw [Std.HashMap.getElem?_insert] at hv
        split_ifs at hv with hgg'
        · cases hv
          exact Finset.insert_nonempty p _
        · exact M.nonempty_values g' v hv }

/-- Build a 3D sparse Cheesemap from `P` by incremental insertion. -/
noncomputable def ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    SparseCheesemap3D G :=
  P.toList.foldl insertPoint (empty G)

/-- Lookup in `empty` is always `∅`. -/
@[simp]
theorem lookup_empty (G : GridSpec 3) (idx : VoxelCoord G) :
    (empty G).lookup idx = ∅ := by
  simp [lookup, empty]

/-- Exact effect of `insertPoint` on voxel lookup. -/
theorem lookup_insertPoint {G : GridSpec 3} (M : SparseCheesemap3D G)
    (p : EuclideanSpace ℝ (Fin 3)) (idx : VoxelCoord G) :
    (M.insertPoint p).lookup idx =
      if G.voxelCoord? p = some idx then insert p (M.lookup idx) else M.lookup idx := by
  classical
  unfold insertPoint lookup
  cases h : G.voxelCoord? p with
  | none =>
    simp
  | some idx₀ =>
    simp only [Option.some.injEq]
    rw [Std.HashMap.getElem?_insert]
    by_cases heq : idx₀ = idx
    · subst heq
      simp
    · have hne : (G.voxelCoord3DEquiv idx₀ == G.voxelCoord3DEquiv idx) = false := by
        rw [beq_eq_false_iff_ne]
        exact G.voxelCoord3DEquiv.injective.ne heq
      simp [heq, hne]

private theorem lookup_foldl_insertPoint {G : GridSpec 3} (l : List (EuclideanSpace ℝ (Fin 3)))
    (M : SparseCheesemap3D G) (idx : VoxelCoord G) :
    (l.foldl insertPoint M).lookup idx =
      M.lookup idx ∪ (l.toFinset.filter (fun p ↦ G.voxelCoord? p = some idx)) := by
  classical
  induction l generalizing M with
  | nil =>
    simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, lookup_insertPoint, List.toFinset_cons]
    ext q
    by_cases hp : G.voxelCoord? p = some idx
    · simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ((rfl | hM) | ⟨hq, hidx⟩)
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inl hM
        · exact Or.inr ⟨Or.inr hq, hidx⟩
      · rintro (hM | ⟨rfl | hq, hidx⟩)
        · exact Or.inl (Or.inr hM)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hq, hidx⟩
    · simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (hM | ⟨hq, hidx⟩)
        · exact Or.inl hM
        · exact Or.inr ⟨Or.inr hq, hidx⟩
      · rintro (hM | ⟨rfl | hq, hidx⟩)
        · exact Or.inl hM
        · exact (hp hidx).elim
        · exact Or.inr ⟨hq, hidx⟩

/-- Lookup in `SparseCheesemap3D.ofPointCloud` returns `G.voxelPoints P idx`. -/
@[simp]
theorem lookup_ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (idx : VoxelCoord G) :
    (ofPointCloud G P).lookup idx = G.voxelPoints P idx := by
  classical
  rw [ofPointCloud, lookup_foldl_insertPoint, lookup_empty, Finset.empty_union]
  ext p
  simp [G.mem_voxelPoints_iff]

/-- The hash map size of any `SparseCheesemap3D` equals the number of coordinates with nonempty
lookup. -/
theorem storedVoxelCount_eq_card_nonempty {G : GridSpec 3} (M : SparseCheesemap3D G) :
    M.storedVoxelCount =
      (Finset.univ.filter (fun idx : VoxelCoord G ↦ (M.lookup idx).Nonempty)).card := by
  classical
  have hkeys : M.table.keys.toFinset =
      Finset.univ.filter (fun g : Fin (G.dims 0 * (G.dims 1 * G.dims 2)) ↦
        (M.table[g]?).isSome) := by
    ext g
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?]
  have hnodup : M.table.keys.Nodup :=
    M.table.distinct_keys.imp fun h ↦ by simpa [beq_eq_false_iff_ne] using h
  have hcard_keys : M.table.size = M.table.keys.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, Std.HashMap.length_keys]
  rw [storedVoxelCount, hcard_keys, hkeys]
  refine Finset.card_bij (fun g _ ↦ G.voxelCoord3DEquiv.symm g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [← M.containsVoxel_eq_true_iff, containsVoxel, Equiv.apply_symm_apply,
      Std.HashMap.contains_iff_mem, Std.HashMap.mem_iff_isSome_getElem?]
    exact hg
  · intro g₁ _ g₂ _ h
    exact G.voxelCoord3DEquiv.symm.injective h
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    refine ⟨G.voxelCoord3DEquiv idx, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Std.HashMap.mem_iff_isSome_getElem?, ← Std.HashMap.contains_iff_mem]
    exact (M.containsVoxel_eq_true_iff idx).mpr hidx

/-- The number of voxels stored by `SparseCheesemap3D.ofPointCloud G P` equals the exact number
of non-empty voxels of `P` in `G` (`main.tex:565`, `main.tex:991`). -/
theorem storedVoxelCount_ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    (ofPointCloud G P).storedVoxelCount = (G.nonEmptyVoxels P).card := by
  classical
  rw [storedVoxelCount_eq_card_nonempty]
  congr 1
  ext idx
  simp [G.mem_nonEmptyVoxels_iff]

end SparseCheesemap3D

/-! ### Mixed Cheesemap with Dynamic Slice Promotion (§3.3.3, `main.tex:599-617`) -/

/-- Default sparse-to-dense slice occupancy threshold `80% = 4 / 5` (`main.tex:612`). -/
noncomputable def defaultMixedThreshold : ℝ := 4 / 5

/-- Value of `defaultMixedThreshold` (`4 / 5 = 80%`). -/
theorem defaultMixedThreshold_eq : defaultMixedThreshold = 4 / 5 := by rfl

/-- Positivity of `defaultMixedThreshold`. -/
theorem defaultMixedThreshold_pos : 0 < defaultMixedThreshold := by
  rw [defaultMixedThreshold_eq]; norm_num

/-- Upper bound `defaultMixedThreshold ≤ 1`. -/
theorem defaultMixedThreshold_le_one : defaultMixedThreshold ≤ 1 := by
  rw [defaultMixedThreshold_eq]; norm_num

/-- Storage mode of a single horizontal `(x, y)` slice in a mixed 3D Cheesemap: either a flat
dense 2D array or a sparse 2D hash map storing only non-empty voxels (`main.tex:600-614`). -/
inductive SliceStorage (nx ny : ℕ) where
  /-- Dense 2D slice storing all `n_x * n_y` voxel slots. -/
  | dense (cells : Fin (nx * ny) → Finset (EuclideanSpace ℝ (Fin 3)))
  /-- Sparse 2D slice storing only non-empty voxels in a hash map. -/
  | sparse (table : Std.HashMap (Fin (nx * ny)) (Finset (EuclideanSpace ℝ (Fin 3))))
      (nonempty_values : ∀ (g : Fin (nx * ny)) (v : Finset (EuclideanSpace ℝ (Fin 3))),
        table[g]? = some v → v.Nonempty)

namespace SliceStorage

/-- Initial empty sparse slice (`main.tex:609`: all slices begin in sparse form). -/
def empty (nx ny : ℕ) : SliceStorage nx ny :=
  .sparse ∅ fun _ _ h ↦ by simp at h

/-- Whether a slice is currently stored in dense form. -/
def isDense {nx ny : ℕ} : SliceStorage nx ny → Bool
  | .dense _ => true
  | .sparse _ _ => false

/-- Lookup the point set at `(i, j)` in a slice. -/
def lookup {nx ny : ℕ} (s : SliceStorage nx ny) (i : Fin nx) (j : Fin ny) :
    Finset (EuclideanSpace ℝ (Fin 3)) :=
  match s with
  | .dense cells => cells (globalIndex2D nx ny (i, j))
  | .sparse table _ => (table[globalIndex2D nx ny (i, j)]?).getD ∅

/-- Number of voxel slots stored by a slice (`n_x * n_y` if dense, `table.size` if sparse). -/
def storedVoxelCount {nx ny : ℕ} : SliceStorage nx ny → ℕ
  | .dense _ => nx * ny
  | .sparse table _ => table.size

/-- Convert any slice to dense form while preserving all voxel contents (`main.tex:611`). -/
def toDense {nx ny : ℕ} (s : SliceStorage nx ny) : SliceStorage nx ny :=
  match s with
  | .dense cells => .dense cells
  | .sparse table _ => .dense fun g ↦ (table[g]?).getD ∅

/-- Converting a slice to dense form preserves lookup at every `(i, j)`. -/
@[simp]
theorem lookup_toDense {nx ny : ℕ} (s : SliceStorage nx ny) (i : Fin nx) (j : Fin ny) :
    s.toDense.lookup i j = s.lookup i j := by
  cases s <;> rfl

/-- Converting a slice to dense form produces a dense slice. -/
@[simp]
theorem isDense_toDense {nx ny : ℕ} (s : SliceStorage nx ny) : s.toDense.isDense = true := by
  cases s <;> rfl

/-- Number of non-empty voxels currently present in a slice. -/
noncomputable def nonEmptyCount {nx ny : ℕ} (s : SliceStorage nx ny) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin nx × Fin ny ↦ (s.lookup p.1 p.2).Nonempty)).card

/-- For a sparse slice, `table.size` equals `nonEmptyCount`. -/
theorem sparse_size_eq_nonEmptyCount {nx ny : ℕ}
    (table : Std.HashMap (Fin (nx * ny)) (Finset (EuclideanSpace ℝ (Fin 3))))
    (hne : ∀ (g : Fin (nx * ny)) (v : Finset (EuclideanSpace ℝ (Fin 3))),
      table[g]? = some v → v.Nonempty) :
    table.size = (SliceStorage.sparse table hne).nonEmptyCount := by
  classical
  have hkeys : table.keys.toFinset =
      Finset.univ.filter (fun g : Fin (nx * ny) ↦ (table[g]?).isSome) := by
    ext g
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?]
  have hnodup : table.keys.Nodup :=
    table.distinct_keys.imp fun h ↦ by simpa [beq_eq_false_iff_ne] using h
  have hcard : table.size = table.keys.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, Std.HashMap.length_keys]
  rw [hcard, hkeys, nonEmptyCount]
  refine Finset.card_bij (fun g _ ↦ (globalIndex2D nx ny).symm g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    cases h : table[g]? with
    | none => simp [h] at hg
    | some v =>
      simp only [lookup, Prod.mk.eta, Equiv.apply_symm_apply, h, Option.getD_some]
      exact hne g v h
  · intro g₁ _ g₂ _ h
    exact (globalIndex2D nx ny).symm.injective h
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hp⟩
    simp only [lookup, Prod.mk.eta] at hp
    refine ⟨globalIndex2D nx ny p, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : table[globalIndex2D nx ny p]? with
    | none => simp [h] at hp
    | some v => simp

/-- Insert point `p` at `(i, j)` in a slice, dynamically promoting a sparse slice to dense as soon
as its occupancy reaches `τ * (n_x * n_y)` (`main.tex:609-613`). -/
noncomputable def insertWithThreshold {nx ny : ℕ} (τ : ℝ) (s : SliceStorage nx ny)
    (i : Fin nx) (j : Fin ny) (p : EuclideanSpace ℝ (Fin 3)) : SliceStorage nx ny := by
  classical
  exact match s with
  | .dense cells =>
    let g := globalIndex2D nx ny (i, j)
    .dense fun g' ↦ if g' = g then insert p (cells g') else cells g'
  | .sparse table hne =>
    let g := globalIndex2D nx ny (i, j)
    let table' := table.insert g (insert p ((table[g]?).getD ∅))
    let hne' : ∀ (g' : Fin (nx * ny)) (v : Finset (EuclideanSpace ℝ (Fin 3))),
        table'[g']? = some v → v.Nonempty := fun g' v hv ↦ by
      rw [Std.HashMap.getElem?_insert] at hv
      split_ifs at hv with hgg'
      · cases hv
        exact Finset.insert_nonempty p _
      · exact hne g' v hv
    let s' := SliceStorage.sparse table' hne'
    if (table'.size : ℝ) ≥ τ * (nx * ny : ℝ) then s'.toDense else s'

/-- `insertWithThreshold` preserves exact voxel contents regardless of promotion. -/
theorem lookup_insertWithThreshold {nx ny : ℕ} (τ : ℝ) (s : SliceStorage nx ny)
    (i i' : Fin nx) (j j' : Fin ny) (p : EuclideanSpace ℝ (Fin 3)) :
    (s.insertWithThreshold τ i j p).lookup i' j' =
      if i' = i ∧ j' = j then insert p (s.lookup i' j') else s.lookup i' j' := by
  classical
  cases s with
  | dense cells =>
    unfold insertWithThreshold lookup
    by_cases h : i' = i ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have hne : globalIndex2D nx ny (i', j') ≠ globalIndex2D nx ny (i, j) := by
        intro heq
        have hp := (globalIndex2D nx ny).injective heq
        exact h ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      simp [h, hne]
  | sparse table hne =>
    unfold insertWithThreshold
    dsimp only
    set g := globalIndex2D nx ny (i, j)
    set table' := table.insert g (insert p ((table[g]?).getD ∅))
    have hcore :
        (table'[globalIndex2D nx ny (i', j')]?).getD ∅ =
          if i' = i ∧ j' = j then insert p ((table[globalIndex2D nx ny (i', j')]?).getD ∅)
          else (table[globalIndex2D nx ny (i', j')]?).getD ∅ := by
      dsimp only [table', g]
      rw [Std.HashMap.getElem?_insert]
      by_cases h : i' = i ∧ j' = j
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have hne' : (globalIndex2D nx ny (i, j) == globalIndex2D nx ny (i', j')) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hp := (globalIndex2D nx ny).injective heq
          exact h ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
        simp [h, hne']
    by_cases hprom :
        ((table.insert (globalIndex2D nx ny (i, j))
          (insert p ((table[globalIndex2D nx ny (i, j)]?).getD ∅))).size : ℝ) ≥
          τ * (nx * ny : ℝ)
    · simp only [hprom, ↓reduceIte, lookup_toDense]
      simpa [lookup] using hcore
    · simp only [hprom, ↓reduceIte]
      simpa [lookup] using hcore

/-- Threshold invariant for dynamically promoted slices: a slice is dense iff its non-empty voxel
count is at least `τ * (n_x * n_y)` (when `0 < τ`). -/
def ThresholdInvariant {nx ny : ℕ} (τ : ℝ) (s : SliceStorage nx ny) : Prop :=
  s.isDense = true ↔ τ * (nx * ny : ℝ) ≤ (s.nonEmptyCount : ℝ)

/-- An empty slice satisfies `ThresholdInvariant τ` whenever `0 < τ` and `0 < nx * ny`. -/
theorem thresholdInvariant_empty {nx ny : ℕ} {τ : ℝ} (hτ : 0 < τ) (hpos : 0 < nx * ny) :
    (empty nx ny).ThresholdInvariant τ := by
  classical
  have hempty : (empty nx ny).nonEmptyCount = 0 := by
    simp [nonEmptyCount, empty, lookup]
  constructor
  · intro h
    simp [empty, isDense] at h
  · intro hle
    rw [hempty, Nat.cast_zero] at hle
    have hmul : 0 < τ * (nx * ny : ℝ) := by
      have hpos' : (0 : ℝ) < (nx * ny : ℝ) := by exact_mod_cast hpos
      exact mul_pos hτ hpos'
    exact absurd hle (not_le_of_gt hmul)

/-- `insertWithThreshold` preserves `ThresholdInvariant τ`. -/
theorem thresholdInvariant_insertWithThreshold {nx ny : ℕ} {τ : ℝ} {s : SliceStorage nx ny}
    (hs : s.ThresholdInvariant τ) (i : Fin nx) (j : Fin ny) (p : EuclideanSpace ℝ (Fin 3)) :
    (s.insertWithThreshold τ i j p).ThresholdInvariant τ := by
  classical
  have hmono : s.nonEmptyCount ≤ (s.insertWithThreshold τ i j p).nonEmptyCount := by
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [lookup_insertWithThreshold]
    split_ifs
    · exact Finset.insert_nonempty p _
    · exact hq
  cases s with
  | dense cells =>
    have hge : τ * (nx * ny : ℝ) ≤ (SliceStorage.dense cells).nonEmptyCount := hs.mp rfl
    have hge' : τ * (nx * ny : ℝ) ≤
        ((SliceStorage.dense cells).insertWithThreshold τ i j p).nonEmptyCount := by
      exact le_trans hge (Nat.cast_le.mpr hmono)
    constructor
    · intro _
      exact hge'
    · intro _
      simp [insertWithThreshold, isDense]
  | sparse table hne =>
    unfold insertWithThreshold ThresholdInvariant
    dsimp only
    set g := globalIndex2D nx ny (i, j)
    set table' := table.insert g (insert p ((table[g]?).getD ∅))
    have hne' : ∀ (g' : Fin (nx * ny)) (v : Finset (EuclideanSpace ℝ (Fin 3))),
        table'[g']? = some v → v.Nonempty := fun g' v hv ↦ by
      rw [Std.HashMap.getElem?_insert] at hv
      split_ifs at hv with hgg'
      · cases hv
        exact Finset.insert_nonempty p _
      · exact hne g' v hv
    have hsize : table'.size = (SliceStorage.sparse table' hne').nonEmptyCount :=
      sparse_size_eq_nonEmptyCount table' hne'
    have hcount_toDense :
        (SliceStorage.sparse table' hne').toDense.nonEmptyCount =
          (SliceStorage.sparse table' hne').nonEmptyCount := by
      simp [nonEmptyCount]
    split_ifs with hprom
    · constructor
      · intro _
        rw [hcount_toDense, ← hsize]
        exact hprom
      · intro _
        exact isDense_toDense _
    · push Not at hprom
      constructor
      · intro hd
        simp [isDense] at hd
      · intro hge
        rw [← hsize] at hge
        linarith

/-- A non-dense (sparse) slice stores exactly `nonEmptyCount` voxel slots. -/
theorem storedVoxelCount_eq_nonEmptyCount_of_not_isDense {nx ny : ℕ} {s : SliceStorage nx ny}
    (hs : s.isDense = false) : s.storedVoxelCount = s.nonEmptyCount := by
  cases s with
  | dense _ => simp [isDense] at hs
  | sparse table hne =>
    rw [storedVoxelCount, sparse_size_eq_nonEmptyCount table hne]

/-- Under `ThresholdInvariant τ`, a slice stores at least `nonEmptyCount` and at most `nx * ny`
voxel slots. -/
theorem storedVoxelCount_bounds {nx ny : ℕ} (s : SliceStorage nx ny) :
    s.nonEmptyCount ≤ s.storedVoxelCount ∧ s.storedVoxelCount ≤ nx * ny := by
  classical
  cases s with
  | dense cells =>
    refine ⟨?_, le_rfl⟩
    calc (SliceStorage.dense cells).nonEmptyCount
        ≤ Fintype.card (Fin nx × Fin ny) := Finset.card_le_univ _
      _ = nx * ny := by simp
  | sparse table hne =>
    rw [storedVoxelCount, sparse_size_eq_nonEmptyCount table hne]
    refine ⟨le_rfl, ?_⟩
    calc (SliceStorage.sparse table hne).nonEmptyCount
        ≤ Fintype.card (Fin nx × Fin ny) := Finset.card_le_univ _
      _ = nx * ny := by simp

/-- Under `ThresholdInvariant τ` with `0 < τ ≤ 1`, a slice stores at most `nonEmptyCount / τ`
voxel slots (`main.tex:612`, `main.tex:992-994`). -/
theorem storedVoxelCount_le_div_threshold {nx ny : ℕ} {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {s : SliceStorage nx ny} (hs : s.ThresholdInvariant τ) :
    (s.storedVoxelCount : ℝ) ≤ (s.nonEmptyCount : ℝ) / τ := by
  cases s with
  | dense cells =>
    have hge : τ * (nx * ny : ℝ) ≤ (SliceStorage.dense cells).nonEmptyCount := hs.mp rfl
    rw [storedVoxelCount, le_div_iff₀ hτ₀]
    push_cast
    linarith
  | sparse table hne =>
    rw [storedVoxelCount, sparse_size_eq_nonEmptyCount table hne, le_div_iff₀ hτ₀]
    nlinarith [Nat.cast_nonneg (α := ℝ) (SliceStorage.sparse table hne).nonEmptyCount]

end SliceStorage

/-- Mixed 3D Cheesemap dividing the grid into `n_z` horizontal slices along the `z`-axis, each
dynamically represented in sparse or dense form (`main.tex:599-617`). -/
structure MixedCheesemap3D (G : GridSpec 3) where
  /-- Occupancy promotion threshold `τ ∈ (0, 1]` (default `4 / 5 = 80%`, `main.tex:612`). -/
  threshold : ℝ
  /-- Positivity of the promotion threshold. -/
  threshold_pos : 0 < threshold
  /-- Promotion threshold is at most `1`. -/
  threshold_le_one : threshold ≤ 1
  /-- One 2D slice storage per `z`-level `k ∈ Fin (G.dims 2)`. -/
  slices : Fin (G.dims 2) → SliceStorage (G.dims 0) (G.dims 1)
  /-- Every slice obeys the dynamic sparse-to-dense threshold invariant. -/
  slices_inv : ∀ k, (slices k).ThresholdInvariant threshold

namespace MixedCheesemap3D

/-- Empty mixed 3D Cheesemap with all `n_z` slices initialized in sparse form (`main.tex:609`). -/
def empty (G : GridSpec 3) (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) : MixedCheesemap3D G where
  threshold := τ
  threshold_pos := hτ₀
  threshold_le_one := hτ₁
  slices _ := SliceStorage.empty (G.dims 0) (G.dims 1)
  slices_inv _ := SliceStorage.thresholdInvariant_empty hτ₀
    (Nat.mul_pos (G.dims_pos 0) (G.dims_pos 1))

/-- Lookup the point set at 3D voxel coordinate `idx` via its `z`-slice. -/
def lookup {G : GridSpec 3} (M : MixedCheesemap3D G) (idx : VoxelCoord G) :
    Finset (EuclideanSpace ℝ (Fin 3)) :=
  (M.slices (idx 2)).lookup (idx 0) (idx 1)

/-- Total number of voxel slots stored across all `n_z` slices. -/
def storedVoxelCount {G : GridSpec 3} (M : MixedCheesemap3D G) : ℕ :=
  ∑ k : Fin (G.dims 2), (M.slices k).storedVoxelCount

/-- Sum representation of `MixedCheesemap3D.storedVoxelCount`. -/
theorem storedVoxelCount_eq_sum {G : GridSpec 3} (M : MixedCheesemap3D G) :
    M.storedVoxelCount = ∑ k : Fin (G.dims 2), (M.slices k).storedVoxelCount := by rfl

/-- Insert a point `p` into the appropriate `z`-slice, promoting that slice to dense if its
occupancy reaches `M.threshold` (`main.tex:610-613`). -/
noncomputable def insertPoint {G : GridSpec 3} (M : MixedCheesemap3D G)
    (p : EuclideanSpace ℝ (Fin 3)) : MixedCheesemap3D G := by
  classical
  exact match G.voxelCoord? p with
  | none => M
  | some idx =>
    { threshold := M.threshold
      threshold_pos := M.threshold_pos
      threshold_le_one := M.threshold_le_one
      slices := fun k ↦
        if k = idx 2 then
          (M.slices k).insertWithThreshold M.threshold (idx 0) (idx 1) p
        else
          M.slices k
      slices_inv := fun k ↦ by
        split_ifs with hk
        · exact SliceStorage.thresholdInvariant_insertWithThreshold (M.slices_inv k) _ _ p
        · exact M.slices_inv k }

/-- Incrementally construct a mixed 3D Cheesemap from point cloud `P` at threshold `τ`. -/
noncomputable def ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) : MixedCheesemap3D G :=
  P.toList.foldl insertPoint (empty G τ hτ₀ hτ₁)

/-- Construct a mixed 3D Cheesemap using the paper's default `80%` threshold (`main.tex:612`). -/
noncomputable def ofPointCloudDefault (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    MixedCheesemap3D G :=
  ofPointCloud G P defaultMixedThreshold defaultMixedThreshold_pos defaultMixedThreshold_le_one

/-- `ofPointCloudDefault` equals `ofPointCloud` at `defaultMixedThreshold`. -/
theorem ofPointCloudDefault_eq (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    ofPointCloudDefault G P =
      ofPointCloud G P defaultMixedThreshold defaultMixedThreshold_pos
        defaultMixedThreshold_le_one := by rfl

/-- Lookup in `empty` is always `∅`. -/
@[simp]
theorem lookup_empty (G : GridSpec 3) (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (idx : VoxelCoord G) :
    (empty G τ hτ₀ hτ₁).lookup idx = ∅ := by
  simp [lookup, empty, SliceStorage.empty, SliceStorage.lookup]

/-- Exact effect of `insertPoint` on `MixedCheesemap3D.lookup`. -/
theorem lookup_insertPoint {G : GridSpec 3} (M : MixedCheesemap3D G)
    (p : EuclideanSpace ℝ (Fin 3)) (idx : VoxelCoord G) :
    (M.insertPoint p).lookup idx =
      if G.voxelCoord? p = some idx then insert p (M.lookup idx) else M.lookup idx := by
  classical
  unfold insertPoint lookup
  cases h : G.voxelCoord? p with
  | none =>
    simp
  | some idx₀ =>
    simp only [Option.some.injEq]
    by_cases h2 : idx 2 = idx₀ 2
    · simp only [h2, ↓reduceIte, SliceStorage.lookup_insertWithThreshold]
      by_cases h01 : idx 0 = idx₀ 0 ∧ idx 1 = idx₀ 1
      · have heq : idx₀ = idx := by
          funext a
          fin_cases a
          · exact h01.1.symm
          · exact h01.2.symm
          · exact h2.symm
        simp [h01, heq]
      · have hne : idx₀ ≠ idx := by
          intro heq
          apply h01
          exact ⟨congrFun heq.symm 0, congrFun heq.symm 1⟩
        simp [h01, hne]
    · have hne : idx₀ ≠ idx := by
        intro heq
        exact h2 (congrFun heq.symm 2)
      simp [h2, hne]

private theorem lookup_foldl_insertPoint {G : GridSpec 3} (l : List (EuclideanSpace ℝ (Fin 3)))
    (M : MixedCheesemap3D G) (idx : VoxelCoord G) :
    (l.foldl insertPoint M).lookup idx =
      M.lookup idx ∪ (l.toFinset.filter (fun p ↦ G.voxelCoord? p = some idx)) := by
  classical
  induction l generalizing M with
  | nil =>
    simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, lookup_insertPoint, List.toFinset_cons]
    ext q
    by_cases hp : G.voxelCoord? p = some idx
    · simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ((rfl | hM) | ⟨hq, hidx⟩)
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inl hM
        · exact Or.inr ⟨Or.inr hq, hidx⟩
      · rintro (hM | ⟨rfl | hq, hidx⟩)
        · exact Or.inl (Or.inr hM)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hq, hidx⟩
    · simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (hM | ⟨hq, hidx⟩)
        · exact Or.inl hM
        · exact Or.inr ⟨Or.inr hq, hidx⟩
      · rintro (hM | ⟨rfl | hq, hidx⟩)
        · exact Or.inl hM
        · exact (hp hidx).elim
        · exact Or.inr ⟨hq, hidx⟩

/-- `insertPoint` preserves the promotion threshold `M.threshold`. -/
@[simp]
theorem threshold_insertPoint {G : GridSpec 3} (M : MixedCheesemap3D G)
    (p : EuclideanSpace ℝ (Fin 3)) : (M.insertPoint p).threshold = M.threshold := by
  classical
  unfold insertPoint
  cases G.voxelCoord? p <;> rfl

private theorem threshold_foldl_insertPoint {G : GridSpec 3}
    (l : List (EuclideanSpace ℝ (Fin 3))) (M : MixedCheesemap3D G) :
    (l.foldl insertPoint M).threshold = M.threshold := by
  induction l generalizing M with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, threshold_insertPoint]

/-- `ofPointCloud` preserves the supplied threshold `τ`. -/
@[simp]
theorem threshold_ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (ofPointCloud G P τ hτ₀ hτ₁).threshold = τ := by
  rw [ofPointCloud, threshold_foldl_insertPoint]
  rfl

/-- Lookup in `MixedCheesemap3D.ofPointCloud` returns `G.voxelPoints P idx`. -/
@[simp]
theorem lookup_ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (idx : VoxelCoord G) :
    (ofPointCloud G P τ hτ₀ hτ₁).lookup idx = G.voxelPoints P idx := by
  classical
  rw [ofPointCloud, lookup_foldl_insertPoint, lookup_empty, Finset.empty_union]
  ext p
  simp [G.mem_voxelPoints_iff]

/-- Number of non-empty voxels of `P` lying in horizontal slice `k`. -/
noncomputable def sliceNonEmptyCount (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (k : Fin (G.dims 2)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin (G.dims 0) × Fin (G.dims 1) ↦
    (G.voxelPoints P (G.voxelCoord3DEquiv.symm
      (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (p.1, p.2, k)))).Nonempty)).card

/-- Cardinality characterization of `sliceNonEmptyCount`. -/
theorem sliceNonEmptyCount_eq (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (k : Fin (G.dims 2)) :
    sliceNonEmptyCount G P k =
      (@Finset.filter (Fin (G.dims 0) × Fin (G.dims 1))
        (fun p ↦ (G.voxelPoints P (G.voxelCoord3DEquiv.symm
          (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (p.1, p.2, k)))).Nonempty)
        (Classical.decPred _) Finset.univ).card := by
  classical
  unfold sliceNonEmptyCount
  congr 1
  ext p
  simp

/-- Helper equating a slice's `nonEmptyCount` in `ofPointCloud` with `sliceNonEmptyCount`. -/
theorem slice_nonEmptyCount_ofPointCloud (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (k : Fin (G.dims 2)) :
    ((ofPointCloud G P τ hτ₀ hτ₁).slices k).nonEmptyCount = sliceNonEmptyCount G P k := by
  classical
  unfold SliceStorage.nonEmptyCount sliceNonEmptyCount
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  set idx : VoxelCoord G :=
    G.voxelCoord3DEquiv.symm (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (i, j, k))
  have h0 : idx 0 = i := G.voxelCoord3DEquiv_symm_zero i j k
  have h1 : idx 1 = j := G.voxelCoord3DEquiv_symm_one i j k
  have h2 : idx 2 = k := G.voxelCoord3DEquiv_symm_two i j k
  have hlook := lookup_ofPointCloud G P τ hτ₀ hτ₁ idx
  unfold lookup at hlook
  rw [h0, h1, h2] at hlook
  rw [hlook]

/-- Exact promotion characterization (`main.tex:611-612`): slice `k` of `ofPointCloud` is dense iff
its non-empty voxel count is at least `τ * (n_x * n_y)`. -/
theorem slice_isDense_iff (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (k : Fin (G.dims 2)) :
    ((ofPointCloud G P τ hτ₀ hτ₁).slices k).isDense = true ↔
      τ * (G.dims 0 * G.dims 1 : ℝ) ≤ (sliceNonEmptyCount G P k : ℝ) := by
  have hinv := (ofPointCloud G P τ hτ₀ hτ₁).slices_inv k
  rw [threshold_ofPointCloud] at hinv
  rw [SliceStorage.ThresholdInvariant] at hinv
  rw [hinv, slice_nonEmptyCount_ofPointCloud]

/-- Sum of `sliceNonEmptyCount` across all `z`-slices equals `(G.nonEmptyVoxels P).card`. -/
theorem sum_sliceNonEmptyCount (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    ∑ k : Fin (G.dims 2), sliceNonEmptyCount G P k = (G.nonEmptyVoxels P).card := by
  classical
  have hcard :
      ∑ k : Fin (G.dims 2), sliceNonEmptyCount G P k =
        (Finset.univ.sigma fun k : Fin (G.dims 2) ↦
          Finset.univ.filter (fun p : Fin (G.dims 0) × Fin (G.dims 1) ↦
            (G.voxelPoints P (G.voxelCoord3DEquiv.symm
              (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (p.1, p.2, k)))).Nonempty)).card := by
    rw [Finset.card_sigma]
    rfl
  rw [hcard]
  refine Finset.card_bij
    (fun s _ ↦ G.voxelCoord3DEquiv.symm
      (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (s.2.1, s.2.2, s.1))) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
    exact (G.mem_nonEmptyVoxels_iff P _).mpr hs
  · intro s₁ _ s₂ _ h
    have h1 := (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2)).injective
      (G.voxelCoord3DEquiv.symm.injective h)
    rcases s₁ with ⟨k₁, i₁, j₁⟩
    rcases s₂ with ⟨k₂, i₂, j₂⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    rfl
  · intro idx hidx
    have hne : (G.voxelPoints P idx).Nonempty := (G.mem_nonEmptyVoxels_iff P idx).mp hidx
    have hidx_eq : G.voxelCoord3DEquiv.symm
        (globalIndex3D (G.dims 0) (G.dims 1) (G.dims 2) (idx 0, idx 1, idx 2)) = idx := by
      rw [← G.voxelCoord3DEquiv_apply idx, G.voxelCoord3DEquiv.symm_apply_apply idx]
    refine ⟨⟨idx 2, (idx 0, idx 1)⟩, ?_, hidx_eq⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    rw [hidx_eq]
    exact hne

/-- 2D mixed specialization (`main.tex:615-616`): when `n_z = 1`, there is a single slice whose
non-empty count equals `(G.nonEmptyVoxels P).card`. -/
theorem sliceNonEmptyCount_single_slice (G : GridSpec 3) (hz : G.dims 2 = 1)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    sliceNonEmptyCount G P ⟨0, by omega⟩ = (G.nonEmptyVoxels P).card := by
  have hsum := sum_sliceNonEmptyCount G P
  have huniv : (Finset.univ : Finset (Fin (G.dims 2))) = {⟨0, by omega⟩} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext
    have := k.isLt
    omega
  rw [huniv, Finset.sum_singleton] at hsum
  exact hsum

end MixedCheesemap3D

/-! ### Representation Equivalence & Stored-Voxel / Memory Footprint Bounds (§3.3, §5.2) -/

/-- Exact equivalence of Sparse and Dense 2D Cheesemaps on every voxel coordinate. -/
theorem sparse2D_lookup_eq_dense2D_lookup (G : GridSpec 2)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (idx : VoxelCoord G) :
    (SparseCheesemap2D.ofPointCloud G P).lookup idx =
      (DenseCheesemap2D.ofPointCloud G P).lookup idx := by
  simp

/-- Exact equivalence of Sparse and Dense 3D Cheesemaps on every voxel coordinate. -/
theorem sparse_lookup_eq_dense_lookup (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (idx : VoxelCoord G) :
    (SparseCheesemap3D.ofPointCloud G P).lookup idx =
      (DenseCheesemap3D.ofPointCloud G P).lookup idx := by
  simp

/-- Exact equivalence of Mixed and Dense 3D Cheesemaps on every voxel coordinate for any threshold
`τ ∈ (0, 1]`. -/
theorem mixed_lookup_eq_dense_lookup (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (idx : VoxelCoord G) :
    (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).lookup idx =
      (DenseCheesemap3D.ofPointCloud G P).lookup idx := by
  simp

/-- Exact equivalence of Mixed and Sparse 3D Cheesemaps on every voxel coordinate. -/
theorem mixed_lookup_eq_sparse_lookup (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (idx : VoxelCoord G) :
    (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).lookup idx =
      (SparseCheesemap3D.ofPointCloud G P).lookup idx := by
  simp

/-- Sparse stores at most `P.card` voxels whenever `P` lies in `G`. -/
theorem sparse_storedVoxelCount_le_card (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : ∀ p ∈ P, G.InGrid p) :
    (SparseCheesemap3D.ofPointCloud G P).storedVoxelCount ≤ P.card := by
  rw [SparseCheesemap3D.storedVoxelCount_ofPointCloud]
  exact G.card_nonEmptyVoxels_le_card hP

/-- Sparse stores at most as many voxels as Dense (`main.tex:989-991`). -/
theorem sparse_storedVoxelCount_le_dense (G : GridSpec 3)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    (SparseCheesemap3D.ofPointCloud G P).storedVoxelCount ≤
      (DenseCheesemap3D.ofPointCloud G P).storedVoxelCount := by
  rw [SparseCheesemap3D.storedVoxelCount_ofPointCloud,
    DenseCheesemap3D.storedVoxelCount_eq_totalVoxels]
  exact G.card_nonEmptyVoxels_le_totalVoxels P

/-- Mixed stores at least as many voxel slots as Sparse (`main.tex:991-994`). -/
theorem mixed_storedVoxelCount_ge_sparse (G : GridSpec 3)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (SparseCheesemap3D.ofPointCloud G P).storedVoxelCount ≤
      (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).storedVoxelCount := by
  rw [SparseCheesemap3D.storedVoxelCount_ofPointCloud, ← MixedCheesemap3D.sum_sliceNonEmptyCount,
    MixedCheesemap3D.storedVoxelCount]
  apply Finset.sum_le_sum
  intro k _
  rw [← MixedCheesemap3D.slice_nonEmptyCount_ofPointCloud G P τ hτ₀ hτ₁ k]
  exact (((MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).slices k).storedVoxelCount_bounds).1

/-- Mixed stores at most as many voxel slots as Dense (`main.tex:989-992`). -/
theorem mixed_storedVoxelCount_le_dense (G : GridSpec 3)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).storedVoxelCount ≤
      (DenseCheesemap3D.ofPointCloud G P).storedVoxelCount := by
  rw [MixedCheesemap3D.storedVoxelCount, DenseCheesemap3D.storedVoxelCount]
  set M := MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁
  calc ∑ k : Fin (G.dims 2), (M.slices k).storedVoxelCount
      ≤ ∑ _k : Fin (G.dims 2), (G.dims 0 * G.dims 1) := by
        apply Finset.sum_le_sum
        intro k _
        exact ((M.slices k).storedVoxelCount_bounds).2
    _ = G.dims 2 * (G.dims 0 * G.dims 1) := by simp
    _ = G.dims 0 * (G.dims 1 * G.dims 2) := by ring

/-- Quantitative Mixed-to-Sparse slot ratio bound: Mixed stores at most `1 / τ` times the number of
non-empty voxels stored by Sparse (`5 / 4` at the default `80%` threshold, `main.tex:612, 992`). -/
theorem mixed_storedVoxelCount_le_div_threshold (G : GridSpec 3)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ((MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).storedVoxelCount : ℝ) ≤
      ((SparseCheesemap3D.ofPointCloud G P).storedVoxelCount : ℝ) / τ := by
  rw [SparseCheesemap3D.storedVoxelCount_ofPointCloud, ← MixedCheesemap3D.sum_sliceNonEmptyCount,
    MixedCheesemap3D.storedVoxelCount]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  rw [← MixedCheesemap3D.slice_nonEmptyCount_ofPointCloud G P τ hτ₀ hτ₁ k]
  have hinv := (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).slices_inv k
  rw [MixedCheesemap3D.threshold_ofPointCloud] at hinv
  exact SliceStorage.storedVoxelCount_le_div_threshold hτ₀ hτ₁ hinv

/-- Theoretical minimum pointer memory overhead `b * n` bytes (`8n` on 64-bit systems,
`main.tex:978-979`). -/
def theoreticalMinMemory (numPoints ptrBytes : ℕ) : ℕ :=
  numPoints * ptrBytes

/-- Total memory footprint decomposed into point-pointer storage plus voxel-structure overhead
(`main.tex:981-984`). -/
def memoryFootprint (numPoints ptrBytes voxelBytes : ℕ) : ℕ :=
  theoreticalMinMemory numPoints ptrBytes + voxelBytes

/-- Any data structure storing pointers to all `n` points uses at least `theoreticalMinMemory`. -/
theorem theoreticalMinMemory_le_memoryFootprint (numPoints ptrBytes voxelBytes : ℕ) :
    theoreticalMinMemory numPoints ptrBytes ≤ memoryFootprint numPoints ptrBytes voxelBytes :=
  Nat.le_add_right _ _

/-- Two representations indexing the same `n` points differ in memory footprint exclusively by
their voxel-structure overhead (`main.tex:984`). -/
theorem memoryFootprint_sub_eq_voxelBytes_sub {numPoints ptrBytes v₁ v₂ : ℕ} :
    (memoryFootprint numPoints ptrBytes v₁ : ℤ) - memoryFootprint numPoints ptrBytes v₂ =
      (v₁ : ℤ) - v₂ := by
  unfold memoryFootprint
  push_cast
  ring

/-- Slice-level byte cost of a `SliceStorage` under dense slot cost `denseCost` and sparse
hash-entry cost `sparseCost`. -/
noncomputable def SliceStorage.byteCost {nx ny : ℕ} (denseCost sparseCost : ℝ)
    (s : SliceStorage nx ny) : ℝ :=
  match s with
  | .dense _ => (nx * ny : ℝ) * denseCost
  | .sparse table _ => (table.size : ℝ) * sparseCost

/-- Total voxel byte cost of a mixed Cheesemap across all `z`-slices. -/
noncomputable def MixedCheesemap3D.voxelByteCost {G : GridSpec 3} (denseCost sparseCost : ℝ)
    (M : MixedCheesemap3D G) : ℝ :=
  ∑ k : Fin (G.dims 2), (M.slices k).byteCost denseCost sparseCost

/-- Explains `main.tex:993-994`: whenever dense slot cost `denseCost` is strictly smaller than
`τ * sparseCost` and at least one slice is promoted to dense, Mixed achieves strictly lower voxel
memory cost than Sparse. -/
theorem mixed_voxelByteCost_lt_sparse_of_dense_slice (G : GridSpec 3)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) {τ denseCost sparseCost : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (hdense_pos : 0 ≤ denseCost) (hcost : denseCost < τ * sparseCost)
    (k₀ : Fin (G.dims 2))
    (hk₀ : ((MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).slices k₀).isDense = true) :
    (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).voxelByteCost denseCost sparseCost <
      ((SparseCheesemap3D.ofPointCloud G P).storedVoxelCount : ℝ) * sparseCost := by
  set M := MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁
  rw [SparseCheesemap3D.storedVoxelCount_ofPointCloud, ← MixedCheesemap3D.sum_sliceNonEmptyCount,
    MixedCheesemap3D.voxelByteCost]
  push_cast
  rw [Finset.sum_mul]
  have hle : ∀ k : Fin (G.dims 2),
      (M.slices k).byteCost denseCost sparseCost ≤
        (MixedCheesemap3D.sliceNonEmptyCount G P k : ℝ) * sparseCost := by
    intro k
    rw [← MixedCheesemap3D.slice_nonEmptyCount_ofPointCloud G P τ hτ₀ hτ₁ k]
    have hinv := M.slices_inv k
    rw [MixedCheesemap3D.threshold_ofPointCloud] at hinv
    cases hs : M.slices k with
    | sparse table hne =>
      simp only [SliceStorage.byteCost]
      rw [SliceStorage.sparse_size_eq_nonEmptyCount table hne]
    | dense cells =>
      simp only [SliceStorage.byteCost]
      rw [hs] at hinv
      have hge : τ * (G.dims 0 * G.dims 1 : ℝ) ≤
          (SliceStorage.dense cells).nonEmptyCount := hinv.mp rfl
      have hsp_pos : 0 < sparseCost := by nlinarith
      have h1 : (G.dims 0 * G.dims 1 : ℝ) * denseCost ≤
          (G.dims 0 * G.dims 1 : ℝ) * (τ * sparseCost) := by
        apply mul_le_mul_of_nonneg_left (le_of_lt hcost)
        positivity
      nlinarith
  have hlt : (M.slices k₀).byteCost denseCost sparseCost <
      (MixedCheesemap3D.sliceNonEmptyCount G P k₀ : ℝ) * sparseCost := by
    rw [← MixedCheesemap3D.slice_nonEmptyCount_ofPointCloud G P τ hτ₀ hτ₁ k₀]
    have hinv := M.slices_inv k₀
    rw [MixedCheesemap3D.threshold_ofPointCloud] at hinv
    cases hs : M.slices k₀ with
    | sparse table hne =>
      simp [hs, SliceStorage.isDense] at hk₀
    | dense cells =>
      simp only [SliceStorage.byteCost]
      rw [hs] at hinv
      have hge : τ * (G.dims 0 * G.dims 1 : ℝ) ≤
          (SliceStorage.dense cells).nonEmptyCount := hinv.mp rfl
      have hsp_pos : 0 < sparseCost := by nlinarith
      have hdim_pos : (0 : ℝ) < (G.dims 0 * G.dims 1 : ℝ) := by
        exact_mod_cast Nat.mul_pos (G.dims_pos 0) (G.dims_pos 1)
      have h1 : (G.dims 0 * G.dims 1 : ℝ) * denseCost <
          (G.dims 0 * G.dims 1 : ℝ) * (τ * sparseCost) :=
        mul_lt_mul_of_pos_left hcost hdim_pos
      nlinarith
  exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hlt⟩

end Papers.arxiv_2502_11602
