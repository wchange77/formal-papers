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

public import Papers.arxiv_2502_11602.KernelSearch

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# k-Nearest Neighbors Search (Algorithm 2), Taboo-Box Optimization, and Source Notes

Formalization of Section 3.4.2, Algorithm 2, and Section 3.5
(taboo-list bounding-box compression and sorted candidate list) of Ruben Laso and Miguel Yermo,
*"Cheesemap: A High-Performance Point-Indexing Data Structure for Neighbor Search in LiDAR Data"*
(`arXiv:2502.11602`, `main.tex`, lines 718–788 and 805–825).

## Main definitions

* `Papers.arxiv_2502_11602.IsKNearestNeighbors`, `Papers.arxiv_2502_11602.takeKNearest`:
  exact `k`-NN specification and distance-sorted extraction (`main.tex:365, 811-818`).
* `Papers.arxiv_2502_11602.initialRadius`: inscribed-ball initial radius
  `min_a { |c_a - p⁻_{v,a}|, |c_a - p⁺_{v,a}| }` (`main.tex:738, 764`).
* `GridSpec.ballVoxelBox`, `GridSpec.gridCoverRadius`: spherical bounding-box voxel set and
  explicit full-grid coverage radius (`main.tex:766-769, 805-809`).
* `candWithinRadius`, `sphereVolume3D`, `estimatedDensity`, `proseNextRadius`, `alg2NextRadius`,
  `volumeMatchedNextRadius`: candidate filtering (`\label{eq:chs-knn-cand-within-radius}`,
  `main.tex:726`) and density-based radius updates (`main.tex:745-747, 779-780`).
* `KnnState`, `alg2LiteralStep`, `alg2LiteralRun`: literal execution model of Algorithm 2
  (`main.tex:754-788`).
* `alg2GuardedNextRadius`, `volumeMatchedGuardedNextRadius`, `monotonicNextRadius`,
  `knnSearch`, `DenseCheesemap3D.knnSearch`, `SparseCheesemap3D.knnSearch`,
  `MixedCheesemap3D.knnSearch`: repaired Algorithm 2 with guarded radius growth and `takeKNearest`
  finalization.

## Main results

* `isKNearestNeighbors_takeKNearest`: sorting by distance and taking `k` elements yields an exact
  `k`-nearest-neighbor subset.
* `mem_voxel_of_dist_lt_initialRadius`, `initialRadius_eq_zero_of_boundary`: open inscribed-ball
  containment and boundary vanishing of `initialRadius`.
* `GridSpec.ballVoxelBox_mono`, `GridSpec.biUnion_ballVoxelBox_eq_last`,
  `GridSpec.disjoint_ballVoxelBox_sdiff`: exactness of storing only the last bounding box as the
  taboo set `T` under non-decreasing radii (`main.tex:805-809`).
* `isKNearestNeighbors_takeKNearest_of_knn_exit`: unified soundness of both stopping criteria
  (`k ≤ |P̂_cand|` and `T = G`).
* `proseNextRadius_shrinks_counterexample`, `alg2NextRadius_volume_mismatch`,
  `alg2NextRadius_at_zero`, `alg2Literal_returns_fewer_than_k_counterexample`: compiling
  counterexamples documenting the four source-formula/pseudocode discrepancies in Section 3.4.2
  and Algorithm 2 (see `Papers/arxiv_2502_11602/README.md` `## Formalization Notes`).
* `knnSearch_isKNearestNeighbors`, `knnSearch_alg2Guarded_isKNearestNeighbors`,
  `knnSearch_volumeMatched_isKNearestNeighbors`, `knnSearch_monotonic_isKNearestNeighbors`,
  `sparse_knnSearch_eq_dense`, `mixed_knnSearch_eq_dense`: termination, exact `k`-NN correctness,
  and flavor invariance of the repaired Algorithm 2 across all three Cheesemap representations.
-/

public section

namespace Papers.arxiv_2502_11602

/-! ### Exact k-Nearest Neighbors Specification and Sorted Extraction (§2, §3.5) -/

section KNearestSpec

variable {d : ℕ}

/-- Exact `k`-nearest-neighbor predicate: `S ⊆ P` has cardinality `min k P.card`, and every
selected point is at least as close to `c` as every unselected point of `P`. -/
def IsKNearestNeighbors (P : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (k : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  S ⊆ P ∧ S.card = min k P.card ∧ ∀ p ∈ S, ∀ q ∈ P \ S, dist p c ≤ dist q c

/-- Extract up to `k` closest points from `Q` to `c` by sorting `Q` by distance to `c` and
keeping the first `k` elements (`main.tex:811-818`). -/
noncomputable def takeKNearest (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact ((Q.toList.mergeSort fun p q ↦ decide (dist p c ≤ dist q c)).take k).toFinset

/-- `takeKNearest Q c k` always satisfies `IsKNearestNeighbors Q c k`. -/
theorem isKNearestNeighbors_takeKNearest (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsKNearestNeighbors Q c k (takeKNearest Q c k) := by
  classical
  let le : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Bool :=
    fun p q ↦ decide (dist p c ≤ dist q c)
  let L := Q.toList.mergeSort le
  have hperm : L.Perm Q.toList := List.mergeSort_perm Q.toList le
  have hnodup : L.Nodup := hperm.nodup_iff.mpr Q.nodup_toList
  have hlen : L.length = Q.card := hperm.length_eq.trans Q.length_toList
  have hpair : L.Pairwise (fun p q ↦ le p q = true) := by
    apply List.pairwise_mergeSort
    · intro a b c' hab hbc
      simp only [le, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (dist a c) (dist b c)
  have hsplit : L.take k ++ L.drop k = L := List.take_append_drop k L
  have hnodup_split : (L.take k).Nodup ∧ (L.drop k).Nodup ∧ (L.take k).Disjoint (L.drop k) := by
    have hnd := hnodup
    rw [← hsplit, List.nodup_append] at hnd
    exact ⟨hnd.1, hnd.2.1, fun x hx1 hx2 ↦ hnd.2.2 x hx1 x hx2 rfl⟩
  have hpair_split : ∀ p ∈ L.take k, ∀ q ∈ L.drop k, dist p c ≤ dist q c := by
    have hp := hpair
    rw [← hsplit, List.pairwise_append] at hp
    intro p hp1 q hq2
    have hle := hp.2.2 p hp1 q hq2
    simpa [le] using hle
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [takeKNearest, List.mem_toFinset] at hp
    have hpL : p ∈ L := List.mem_of_mem_take hp
    exact Finset.mem_toList.mp (hperm.subset hpL)
  · simp only [takeKNearest]
    rw [List.toFinset_card_of_nodup hnodup_split.1, List.length_take, hlen]
  · intro p hp q hq
    simp only [Finset.mem_sdiff, takeKNearest, List.mem_toFinset] at hp hq
    have hqL : q ∈ L := hperm.symm.subset (Finset.mem_toList.mpr hq.1)
    rw [← hsplit, List.mem_append] at hqL
    rcases hqL with hq1 | hq2
    · exact absurd hq1 hq.2
    · exact hpair_split p hp q hq2

/-- `takeKNearest Q c k` is a subset of `Q`. -/
theorem takeKNearest_subset (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (k : ℕ) : takeKNearest Q c k ⊆ Q :=
  (isKNearestNeighbors_takeKNearest Q c k).1

/-- Cardinality of `takeKNearest Q c k` equals `min k Q.card`. -/
theorem card_takeKNearest (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (k : ℕ) : (takeKNearest Q c k).card = min k Q.card :=
  (isKNearestNeighbors_takeKNearest Q c k).2.1

end KNearestSpec

/-! ### Initial Inscribed-Ball Radius (§3.4.2, `main.tex:736-740, 764`) -/

section InitialRadius

/-- Initial `k`-NN search radius (`main.tex:738, 764`): closest distance from `c` to any face of
voxel `idx`. -/
noncomputable def initialRadius {d : ℕ} (hd : 0 < d) (G : GridSpec d)
    (c : EuclideanSpace ℝ (Fin d)) (idx : VoxelCoord G) : ℝ :=
  (Finset.univ : Finset (Fin d)).inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    fun a ↦ min |c a - G.voxelMin idx a| |c a - G.voxelMax idx a|

/-- `initialRadius` is always nonnegative. -/
theorem initialRadius_nonneg {d : ℕ} (hd : 0 < d) (G : GridSpec d)
    (c : EuclideanSpace ℝ (Fin d)) (idx : VoxelCoord G) :
    0 ≤ initialRadius hd G c idx := by
  unfold initialRadius
  rw [Finset.le_inf'_iff]
  intro a _
  exact le_min (abs_nonneg _) (abs_nonneg _)

/-- `initialRadius` is at most the distance from `c a` to the lower voxel face `voxelMin`. -/
theorem initialRadius_le_lower {d : ℕ} (hd : 0 < d) (G : GridSpec d)
    (c : EuclideanSpace ℝ (Fin d)) (idx : VoxelCoord G) (a : Fin d) :
    initialRadius hd G c idx ≤ |c a - G.voxelMin idx a| :=
  le_trans (Finset.inf'_le _ (Finset.mem_univ a)) (min_le_left _ _)

/-- `initialRadius` is at most the distance from `c a` to the upper voxel face `voxelMax`. -/
theorem initialRadius_le_upper {d : ℕ} (hd : 0 < d) (G : GridSpec d)
    (c : EuclideanSpace ℝ (Fin d)) (idx : VoxelCoord G) (a : Fin d) :
    initialRadius hd G c idx ≤ |c a - G.voxelMax idx a| :=
  le_trans (Finset.inf'_le _ (Finset.mem_univ a)) (min_le_right _ _)

/-- Inscribed-ball property: if `c` lies in the closed voxel `idx`, every point strictly within
`initialRadius` of `c` lies inside voxel `idx` (`main.tex:736-740`). -/
theorem mem_voxel_of_dist_lt_initialRadius {d : ℕ} (hd : 0 < d) (G : GridSpec d)
    {c p : EuclideanSpace ℝ (Fin d)} {idx : VoxelCoord G}
    (hc : ∀ a : Fin d, G.voxelMin idx a ≤ c a ∧ c a ≤ G.voxelMax idx a)
    (hdist : dist p c < initialRadius hd G c idx) :
    G.voxelCoord? p = some idx := by
  rw [G.voxelCoord?_eq_some_iff]
  intro a
  have hcoord : |p a - c a| < initialRadius hd G c idx := by
    have hnorm : ‖(p - c) a‖ ≤ ‖p - c‖ := PiLp.norm_apply_le (p - c) a
    rw [Real.norm_eq_abs, PiLp.sub_apply, ← dist_eq_norm] at hnorm
    exact lt_of_le_of_lt hnorm hdist
  have hlo : initialRadius hd G c idx ≤ c a - G.voxelMin idx a := by
    have h1 := initialRadius_le_lower hd G c idx a
    rwa [abs_of_nonneg (sub_nonneg.mpr (hc a).1)] at h1
  have hhi : initialRadius hd G c idx ≤ G.voxelMax idx a - c a := by
    have h1 := initialRadius_le_upper hd G c idx a
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hc a).2)] at h1
    exact h1
  have habs := abs_lt.mp hcoord
  constructor <;> linarith

/-- Boundary vanishing (`main.tex:738, 764, 779`): if `c` lies on any face of voxel `idx` (in
particular, if `c` attains `bboxMin` along any axis), then `initialRadius = 0`. -/
theorem initialRadius_eq_zero_of_boundary {d : ℕ} (hd : 0 < d) (G : GridSpec d)
    {c : EuclideanSpace ℝ (Fin d)} {idx : VoxelCoord G} {a : Fin d}
    (hface : c a = G.voxelMin idx a ∨ c a = G.voxelMax idx a) :
    initialRadius hd G c idx = 0 := by
  apply le_antisymm _ (initialRadius_nonneg hd G c idx)
  rcases hface with hlo | hhi
  · calc initialRadius hd G c idx
        ≤ |c a - G.voxelMin idx a| := initialRadius_le_lower hd G c idx a
      _ = 0 := by simp [hlo]
  · calc initialRadius hd G c idx
        ≤ |c a - G.voxelMax idx a| := initialRadius_le_upper hd G c idx a
      _ = 0 := by simp [hhi]

end InitialRadius

/-! ### Taboo-List Bounding-Box Compression (§3.5, `main.tex:805-809`) -/

namespace GridSpec

section TabooBox

variable {d : ℕ}

/-- Set of grid voxel coordinates intersecting the bounding box of `B(c, r)`. -/
noncomputable def ballVoxelBox (G : GridSpec d) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Finset (VoxelCoord G) :=
  G.kernelCoordRange (sphericalKernel c r)

/-- Monotonicity of `ballVoxelBox` in radius `r`:
`r₁ ≤ r₂ → ballVoxelBox c r₁ ⊆ ballVoxelBox c r₂`. -/
theorem ballVoxelBox_mono (G : GridSpec d) (c : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : G.ballVoxelBox c r₁ ⊆ G.ballVoxelBox c r₂ := by
  intro idx hidx
  rw [ballVoxelBox, G.mem_kernelCoordRange_iff] at hidx ⊢
  intro a
  have ⟨h1, h2⟩ := hidx a
  have hlo : G.rawVoxelCoord (sphericalKernel c r₂).boxMin a ≤
      G.rawVoxelCoord (sphericalKernel c r₁).boxMin a := by
    apply G.rawVoxelCoord_mono
    simp only [sphericalKernel_boxMin]
    linarith
  have hhi : G.rawVoxelCoord (sphericalKernel c r₁).boxMax a ≤
      G.rawVoxelCoord (sphericalKernel c r₂).boxMax a := by
    apply G.rawVoxelCoord_mono
    simp only [sphericalKernel_boxMax]
    linarith
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

/-- Exactness of the taboo-list bounding-box compression (`main.tex:805-809`): for any
non-decreasing radius sequence `r`, the union of all visited voxel boxes through step `m` equals
the single last voxel box `ballVoxelBox G c (r m)`. -/
theorem biUnion_ballVoxelBox_eq_last (G : GridSpec d) (c : EuclideanSpace ℝ (Fin d))
    {r : ℕ → ℝ} (hmono : Monotone r) (m : ℕ) :
    (Finset.range (m + 1)).biUnion (fun t ↦ G.ballVoxelBox c (r t)) =
      G.ballVoxelBox c (r m) := by
  ext idx
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, hidx⟩
    exact G.ballVoxelBox_mono c (hmono (Nat.lt_succ_iff.mp ht)) hidx
  · intro hidx
    exact ⟨m, Nat.lt_succ_self m, hidx⟩

/-- Incremental shell disjointness (`main.tex:808`): for `r₁ ≤ r₂`, the incremental shell
`ballVoxelBox c r₂ \ ballVoxelBox c r₁` is disjoint from `ballVoxelBox c r₁` and their union
is `ballVoxelBox c r₂`. -/
theorem disjoint_ballVoxelBox_sdiff (G : GridSpec d) (c : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) :
    Disjoint (G.ballVoxelBox c r₁) (G.ballVoxelBox c r₂ \ G.ballVoxelBox c r₁) ∧
      G.ballVoxelBox c r₁ ∪ (G.ballVoxelBox c r₂ \ G.ballVoxelBox c r₁) =
        G.ballVoxelBox c r₂ :=
  ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (G.ballVoxelBox_mono c hr)⟩

/-- Explicit finite radius guaranteed to cover the entire voxel grid `G` from center `c`. -/
noncomputable def gridCoverRadius (G : GridSpec d) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + ∑ a : Fin d, (|c a - G.origin a| + (G.dims a : ℝ) * G.cellSize a)

/-- `gridCoverRadius` is strictly positive. -/
theorem gridCoverRadius_pos (G : GridSpec d) (c : EuclideanSpace ℝ (Fin d)) :
    0 < G.gridCoverRadius c := by
  unfold gridCoverRadius
  have hsum : 0 ≤ ∑ a : Fin d, (|c a - G.origin a| + (G.dims a : ℝ) * G.cellSize a) := by
    apply Finset.sum_nonneg
    intro a _
    have hs := le_of_lt (G.cellSize_pos a)
    positivity
  linarith

/-- Whenever `r ≥ G.gridCoverRadius c`, `G.ballVoxelBox c r` covers every voxel in `G`. -/
theorem ballVoxelBox_eq_univ_of_le (G : GridSpec d) (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : G.gridCoverRadius c ≤ r) : G.ballVoxelBox c r = Finset.univ := by
  ext idx
  simp only [ballVoxelBox, G.mem_kernelCoordRange_iff, Finset.mem_univ, iff_true]
  intro a
  have hterm : |c a - G.origin a| + (G.dims a : ℝ) * G.cellSize a ≤ r := by
    have hle : |c a - G.origin a| + (G.dims a : ℝ) * G.cellSize a ≤
        ∑ b : Fin d, (|c b - G.origin b| + (G.dims b : ℝ) * G.cellSize b) := by
      apply Finset.single_le_sum (f := fun b : Fin d ↦
        |c b - G.origin b| + (G.dims b : ℝ) * G.cellSize b)
      · intro b _
        have hs := le_of_lt (G.cellSize_pos b)
        positivity
      · exact Finset.mem_univ a
    unfold gridCoverRadius at hr
    linarith
  have habs := le_abs_self (c a - G.origin a)
  have habs' := neg_le_abs (c a - G.origin a)
  have hs := G.cellSize_pos a
  have hmin_le : G.rawVoxelCoord (sphericalKernel c r).boxMin a ≤ 0 := by
    have hle_zero : ((sphericalKernel c r).boxMin a - G.origin a) / G.cellSize a ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hs)
      simp only [sphericalKernel_boxMin]
      have hdim_nonneg : 0 ≤ (G.dims a : ℝ) * G.cellSize a := by positivity
      linarith
    have hfl : G.rawVoxelCoord (sphericalKernel c r).boxMin a ≤ 0 := by
      have h1 := G.rawVoxelCoord_le (sphericalKernel c r).boxMin a
      have h2 : (G.rawVoxelCoord (sphericalKernel c r).boxMin a : ℝ) ≤ 0 := le_trans h1 hle_zero
      exact_mod_cast h2
    exact hfl
  have hmax_ge : ((G.dims a : ℕ) : ℤ) ≤ G.rawVoxelCoord (sphericalKernel c r).boxMax a := by
    have hge_dim : (G.dims a : ℝ) ≤
        ((sphericalKernel c r).boxMax a - G.origin a) / G.cellSize a := by
      rw [le_div_iff₀ hs]
      simp only [sphericalKernel_boxMax]
      linarith
    have hlt := G.lt_rawVoxelCoord_add_one (sphericalKernel c r).boxMax a
    have hlt' : (G.dims a : ℝ) < (G.rawVoxelCoord (sphericalKernel c r).boxMax a : ℝ) + 1 :=
      lt_of_le_of_lt hge_dim hlt
    have hlt_int : ((G.dims a : ℕ) : ℤ) < G.rawVoxelCoord (sphericalKernel c r).boxMax a + 1 := by
      exact_mod_cast hlt'
    omega
  have hidx_lt : ((idx a : ℕ) : ℤ) < ((G.dims a : ℕ) : ℤ) := Int.ofNat_lt.mpr (idx a).isLt
  omega

end TabooBox

end GridSpec

/-! ### Candidate Filtering and Stopping-Criterion Soundness (§3.4.2, `main.tex:724-733`) -/

section StoppingSoundness

variable {d : ℕ}

/-- Points of `Pcand` within closed distance `r` of `c`
(`\label{eq:chs-knn-cand-within-radius}`, `main.tex:726`). -/
noncomputable def candWithinRadius (Pcand : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact Pcand.filter fun p ↦ dist p c ≤ r

/-- Membership characterization of `candWithinRadius`. -/
theorem mem_candWithinRadius_iff (Pcand : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    p ∈ candWithinRadius Pcand c r ↔ p ∈ Pcand ∧ dist p c ≤ r := by
  classical
  simp [candWithinRadius]

/-- Ball-containment completeness: once `G.ballVoxelBox c r ⊆ T` and `Pcand` holds all points
from visited voxels `T`, `candWithinRadius Pcand c r` contains every point of `P` within radius
`r` of `c`. -/
theorem candWithinRadius_eq_filter_of_ballVoxelBox_subset (G : GridSpec d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : ∀ p ∈ P, G.InGrid p)
    {T : Finset (VoxelCoord G)} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hT : G.ballVoxelBox c r ⊆ T) :
    candWithinRadius (T.biUnion fun idx ↦ G.voxelPoints P idx) c r =
      @Finset.filter _ (fun p : EuclideanSpace ℝ (Fin d) ↦ dist p c ≤ r)
        (Classical.decPred _) P := by
  classical
  ext p
  simp only [mem_candWithinRadius_iff, Finset.mem_biUnion, G.mem_voxelPoints_iff,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, _, hp, _⟩, hdist⟩
    exact ⟨hp, hdist⟩
  · rintro ⟨hp, hdist⟩
    have hcoord := G.voxelCoord?_of_inGrid (hP p hp)
    have hbox : G.voxelCoordOf p (hP p hp) ∈ G.ballVoxelBox c r :=
      G.mem_kernelCoordRange_of_isInside (sphericalKernel c r) hcoord
        ((sphericalKernel_isInside c r p).mpr hdist)
    exact ⟨⟨G.voxelCoordOf p (hP p hp), hT hbox, hp, hcoord⟩, hdist⟩

/-- Unified stopping-criterion soundness theorem (`main.tex:733, 750`): if `Pcand` is the union of
visited voxels `T` and either (a) `G.ballVoxelBox c r ⊆ T` with `k ≤ |P̂_cand|` or (b) `T = univ`,
then `takeKNearest Pcand c k` is an exact `k`-nearest-neighbor subset of `P`. -/
theorem isKNearestNeighbors_takeKNearest_of_knn_exit (G : GridSpec d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : ∀ p ∈ P, G.InGrid p)
    {T : Finset (VoxelCoord G)} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} {k : ℕ}
    (hexit : (G.ballVoxelBox c r ⊆ T ∧
        k ≤ (candWithinRadius (T.biUnion fun idx ↦ G.voxelPoints P idx) c r).card) ∨
      T = Finset.univ) :
    IsKNearestNeighbors P c k (takeKNearest (T.biUnion fun idx ↦ G.voxelPoints P idx) c k) := by
  classical
  set Pcand := T.biUnion fun idx ↦ G.voxelPoints P idx
  have hPcand_sub : Pcand ⊆ P := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨idx, _, hmem⟩
    exact G.voxelPoints_subset P idx hmem
  rcases hexit with ⟨hT, hk⟩ | rfl
  · set Q := candWithinRadius Pcand c r
    set S := takeKNearest Pcand c k
    have hS : IsKNearestNeighbors Pcand c k S := isKNearestNeighbors_takeKNearest Pcand c k
    have hQ_eq : Q = P.filter (fun p ↦ dist p c ≤ r) :=
      candWithinRadius_eq_filter_of_ballVoxelBox_subset G hP hT
    have hQ_sub : Q ⊆ Pcand := fun p hp ↦ ((mem_candWithinRadius_iff Pcand c r p).mp hp).1
    have hQ_le_Pcand : Q.card ≤ Pcand.card := Finset.card_le_card hQ_sub
    have hPcand_le_P : Pcand.card ≤ P.card := Finset.card_le_card hPcand_sub
    have hS_card : S.card = k := by
      rw [hS.2.1]
      exact min_eq_left (le_trans hk hQ_le_Pcand)
    have hS_dist_le : ∀ p ∈ S, dist p c ≤ r := by
      intro p hp
      by_contra hgt
      push Not at hgt
      have hp_not_Q : p ∉ Q := by
        intro hpQ
        exact not_lt_of_ge ((mem_candWithinRadius_iff Pcand c r p).mp hpQ).2 hgt
      have hex_q' : ∃ q' ∈ Q, q' ∉ S := by
        by_contra hall
        push Not at hall
        have hQ_sub_S : Q ⊆ S := fun q' hq' ↦ hall q' hq'
        have hlt : Q.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hQ_sub_S, fun heq ↦
            hp_not_Q (heq ▸ hp)⟩)
        omega
      rcases hex_q' with ⟨q', hq'Q, hq'S⟩
      have hq'_sdiff : q' ∈ Pcand \ S := Finset.mem_sdiff.mpr ⟨hQ_sub hq'Q, hq'S⟩
      have hle := hS.2.2 p hp q' hq'_sdiff
      have hq'r := ((mem_candWithinRadius_iff Pcand c r q').mp hq'Q).2
      linarith
    refine ⟨Finset.Subset.trans hS.1 hPcand_sub, ?_, ?_⟩
    · rw [hS_card, min_eq_left (le_trans hk (le_trans hQ_le_Pcand hPcand_le_P))]
    · intro p hp q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqP, hqS⟩
      by_cases hqC : q ∈ Pcand
      · exact hS.2.2 p hp q (Finset.mem_sdiff.mpr ⟨hqC, hqS⟩)
      · have hq_not_Q : q ∉ Q := fun hqQ ↦ hqC (hQ_sub hqQ)
        rw [hQ_eq, Finset.mem_filter] at hq_not_Q
        have hr_lt : r < dist q c := by
          by_contra hle
          push Not at hle
          exact hq_not_Q ⟨hqP, hle⟩
        exact le_trans (hS_dist_le p hp) (le_of_lt hr_lt)
  · have hPcand_eq : Pcand = P := G.biUnion_voxelPoints_eq hP
    rw [hPcand_eq]
    exact isKNearestNeighbors_takeKNearest P c k

end StoppingSoundness

/-! ### Density-Based Radius Formulas & Compiled-Source Discrepancy Analysis (§3.4.2) -/

section DensityFormulas

/-- Volume `(4 / 3) * π * r^3` of a 3D Euclidean ball of radius `r` (`main.tex:745, 779`). -/
noncomputable def sphereVolume3D (r : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * r ^ 3

/-- Estimated local point density `ρ = m / ((4 / 3) * π * r^3)` (`main.tex:745, 779`). -/
noncomputable def estimatedDensity (m : ℕ) (r : ℝ) : ℝ :=
  (m : ℝ) / sphereVolume3D r

/-- Literal prose radius update `(ρ / k)^(1/3)` from Section 3.4.2 (`main.tex:747`). -/
noncomputable def proseNextRadius (m k : ℕ) (r : ℝ) : ℝ :=
  (estimatedDensity m r / (k : ℝ)) ^ ((1 : ℝ) / 3)

/-- Algorithm 2 pseudocode radius update `(k / ρ)^(1/3)` (`main.tex:780`). -/
noncomputable def alg2NextRadius (m k : ℕ) (r : ℝ) : ℝ :=
  ((k : ℝ) / estimatedDensity m r) ^ ((1 : ℝ) / 3)

/-- Exact volume-matched radius update `(k / ((4/3) * π * ρ))^(1/3)` solving
`(4/3) * π * r'^3 = k / ρ`. -/
noncomputable def volumeMatchedNextRadius (m k : ℕ) (r : ℝ) : ℝ :=
  ((k : ℝ) / ((4 / 3 : ℝ) * Real.pi * estimatedDensity m r)) ^ ((1 : ℝ) / 3)

/-- **Source note counterexample (`main.tex:747`)**: the prose formula `r = (ρ / k)^(1/3)`
strictly shrinks the search radius at the valid non-degenerate state `m = 1 < k = 10`, `r = 1`. -/
theorem proseNextRadius_shrinks_counterexample : proseNextRadius 1 10 1 < 1 := by
  unfold proseNextRadius estimatedDensity sphereVolume3D
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbase_lt : ((1 : ℕ) : ℝ) / ((4 / 3 : ℝ) * Real.pi * (1 : ℝ) ^ 3) / (10 : ℕ) < 1 := by
    have hdenom_gt : (4 : ℝ) < (4 / 3 : ℝ) * Real.pi * (1 : ℝ) ^ 3 := by nlinarith
    have h1 : (1 : ℝ) / ((4 / 3 : ℝ) * Real.pi * (1 : ℝ) ^ 3) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    push_cast
    linarith
  have hbase_nonneg :
      0 ≤ ((1 : ℕ) : ℝ) / ((4 / 3 : ℝ) * Real.pi * (1 : ℝ) ^ 3) / (10 : ℕ) := by
    positivity
  calc (((1 : ℕ) : ℝ) / ((4 / 3 : ℝ) * Real.pi * (1 : ℝ) ^ 3) / (10 : ℕ)) ^ ((1 : ℝ) / 3)
      < (1 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow hbase_nonneg hbase_lt (by norm_num)
    _ = 1 := Real.one_rpow _

/-- Closed-form simplification of Algorithm 2's radius update (`main.tex:779-780`):
`(k / ρ)^(1/3) = r * ((4/3) * π * k / m)^(1/3)`. -/
theorem alg2NextRadius_eq {m k : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    alg2NextRadius m k r = r * ((4 / 3 : ℝ) * Real.pi * (k : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 3) := by
  unfold alg2NextRadius estimatedDensity sphereVolume3D
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hvol : 0 < (4 / 3 : ℝ) * Real.pi * r ^ 3 := by positivity
  have harg :
      (k : ℝ) / ((m : ℝ) / ((4 / 3 : ℝ) * Real.pi * r ^ 3)) =
        r ^ 3 * ((4 / 3 : ℝ) * Real.pi * (k : ℝ) / (m : ℝ)) := by
    field_simp
  rw [harg, Real.mul_rpow (by positivity) (by positivity)]
  have hr3 : (r ^ 3) ^ ((1 : ℝ) / 3) = r := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul (le_of_lt hr)]
    norm_num
  rw [hr3]

/-- Algorithm 2's update (`main.tex:780`) strictly expands `r` by at least factor `4^(1/3) > 1`
whenever `0 < m ≤ k` and `0 < r`. -/
theorem alg2NextRadius_gt_mul {m k : ℕ} {r : ℝ} (hm : 0 < m) (hmk : m ≤ k) (hr : 0 < r) :
    r * (4 : ℝ) ^ ((1 : ℝ) / 3) < alg2NextRadius m k r := by
  rw [alg2NextRadius_eq hm hr]
  apply mul_lt_mul_of_pos_left _ hr
  apply Real.rpow_lt_rpow (by norm_num) _ (by norm_num)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmk' : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
  rw [lt_div_iff₀ hm']
  nlinarith

/-- **Source note (`main.tex:780`)**: because Algorithm 2 sets `r' = (k / ρ)^(1/3)` instead of
`(k / ((4/3) * π * ρ))^(1/3)`, the resulting ball volume `(4/3) * π * r'^3` exceeds the target
volume `k / ρ` by factor `(4 / 3) * π`. -/
theorem alg2NextRadius_volume_mismatch {m k : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    sphereVolume3D (alg2NextRadius m k r) =
      ((4 / 3 : ℝ) * Real.pi) * ((k : ℝ) / estimatedDensity m r) := by
  unfold sphereVolume3D alg2NextRadius
  have hrho_nonneg : 0 ≤ (k : ℝ) / estimatedDensity m r := by
    unfold estimatedDensity sphereVolume3D
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  have hcube : (((k : ℝ) / estimatedDensity m r) ^ ((1 : ℝ) / 3)) ^ 3 =
      (k : ℝ) / estimatedDensity m r := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hrho_nonneg]
    norm_num
  rw [hcube]

/-- Closed-form simplification of the exact volume-matched radius update:
`volumeMatchedNextRadius m k r = r * (k / m)^(1/3)`. -/
theorem volumeMatchedNextRadius_eq {m k : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    volumeMatchedNextRadius m k r = r * ((k : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 3) := by
  unfold volumeMatchedNextRadius estimatedDensity sphereVolume3D
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have harg :
      (k : ℝ) / ((4 / 3 : ℝ) * Real.pi * ((m : ℝ) / ((4 / 3 : ℝ) * Real.pi * r ^ 3))) =
        r ^ 3 * ((k : ℝ) / (m : ℝ)) := by
    field_simp
  rw [harg, Real.mul_rpow (by positivity) (by positivity)]
  have hr3 : (r ^ 3) ^ ((1 : ℝ) / 3) = r := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul (le_of_lt hr)]
    norm_num
  rw [hr3]

/-- Exact sphere-volume identity for `volumeMatchedNextRadius`: its ball volume equals `k / ρ`. -/
theorem volumeMatchedNextRadius_sphereVolume {m k : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    sphereVolume3D (volumeMatchedNextRadius m k r) = (k : ℝ) / estimatedDensity m r := by
  unfold sphereVolume3D volumeMatchedNextRadius
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbase : 0 ≤ (k : ℝ) / ((4 / 3 : ℝ) * Real.pi * estimatedDensity m r) := by
    unfold estimatedDensity sphereVolume3D
    positivity
  have hcube :
      (((k : ℝ) / ((4 / 3 : ℝ) * Real.pi * estimatedDensity m r)) ^ ((1 : ℝ) / 3)) ^ 3 =
        (k : ℝ) / ((4 / 3 : ℝ) * Real.pi * estimatedDensity m r) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase]
    norm_num
  rw [hcube]
  field_simp

/-- Strict growth of `volumeMatchedNextRadius` whenever `0 < m < k` and `0 < r`. -/
theorem volumeMatchedNextRadius_ge_mul {m k : ℕ} {r : ℝ} (hm : 0 < m) (hmk : m < k) (hr : 0 < r) :
    r * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) ≤ volumeMatchedNextRadius m k r := by
  rw [volumeMatchedNextRadius_eq hm hr]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hr)
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmk1 : (m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt hmk
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) hm' hmk1

/-- **Source note (`main.tex:764, 779-780`)**: at `r = 0` (which occurs whenever `c` lies on a
voxel face), `sphereVolume3D 0 = 0`, so `estimatedDensity m 0` hits division by zero (and
evaluates to `0` under Lean's totalized real division, causing `alg2NextRadius m k 0 = 0`). -/
theorem alg2NextRadius_at_zero (m k : ℕ) :
    sphereVolume3D 0 = 0 ∧ estimatedDensity m 0 = 0 ∧ alg2NextRadius m k 0 = 0 := by
  unfold alg2NextRadius estimatedDensity sphereVolume3D
  norm_num

end DensityFormulas

/-! ### Literal Algorithm 2 Execution & Premature-Exit Counterexample (`main.tex:754-788`) -/

section LiteralAlg2

/-- State maintained across iterations of Algorithm 2 (`main.tex:761-784`). -/
@[ext]
structure KnnState (G : GridSpec 3) where
  /-- Candidate points whose distances to `c` have been evaluated (`P_cand`). -/
  Pcand : Finset (EuclideanSpace ℝ (Fin 3))
  /-- Candidate points currently within radius `r` (`P̂_cand`). -/
  Phat : Finset (EuclideanSpace ℝ (Fin 3))
  /-- Taboo set of already visited voxels (`T`). -/
  taboo : Finset (VoxelCoord G)
  /-- Current search radius (`r`). -/
  radius : ℝ

/-- One iteration of the literal `while` body of Algorithm 2 (`main.tex:766-783`). -/
noncomputable def alg2LiteralStep (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (s : ℝ) (st : KnnState G) : KnnState G := by
  classical
  let box := G.ballVoxelBox c st.radius
  let newlyVisited := box \ st.taboo
  let taboo' := st.taboo ∪ newlyVisited
  let Pcand' := st.Pcand ∪ newlyVisited.biUnion lookup
  let Phat' := candWithinRadius Pcand' c st.radius
  let r' := if Phat'.Nonempty then alg2NextRadius Phat'.card k st.radius else st.radius + s
  exact ⟨Pcand', Phat', taboo', r'⟩

/-- Bounded execution of literal Algorithm 2's `while |P̂_cand| < k ∧ T ≠ G` loop
(`main.tex:765-785`), returning `st.Phat` once the loop condition becomes false. -/
noncomputable def alg2LiteralLoop (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (s : ℝ) :
    ℕ → KnnState G → Finset (EuclideanSpace ℝ (Fin 3))
  | 0, st => st.Phat
  | fuel + 1, st =>
    @ite _ (st.Phat.card < k ∧ st.taboo ≠ Finset.univ) (Classical.dec _)
      (alg2LiteralLoop G lookup c k s fuel (alg2LiteralStep G lookup c k s st))
      st.Phat

/-- **Source note counterexample (`main.tex:765, 777-785`)**: there exists a concrete 3-point
cloud `P` in `ℝ^3`, uniform Cheesemap grid `G` (`s = 1`, `1 × 1 × 1` voxel), strictly interior
query point `c ∈ P` with positive initial radius `r₀ = 1 / 10 > 0` (so no division by zero
occurs), and `k = 2`, such that literal Algorithm 2 exits after 1 iteration (because `T = G`)
and returns `P̂_cand = {c}` of cardinality `1 < 2 = min k P.card`, failing `IsKNearestNeighbors`. -/
theorem alg2Literal_returns_fewer_than_k_counterexample :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
      (c : EuclideanSpace ℝ (Fin 3))
      (idx : VoxelCoord (GridSpec.ofPointCloudUniform P hP 1 (by norm_num))),
      let G := GridSpec.ofPointCloudUniform P hP 1 (by norm_num)
      P.card = 3 ∧ c ∈ P ∧ G.voxelCoord? c = some idx ∧
        initialRadius (by norm_num) G c idx = 1 / 10 ∧
        ∀ fuel : ℕ, 1 ≤ fuel →
          let init : KnnState G := ⟨∅, ∅, ∅, initialRadius (by norm_num) G c idx⟩
          let out := alg2LiteralLoop G (DenseCheesemap3D.ofPointCloud G P).lookup c 2 1 fuel init
          out.card = 1 ∧ ¬ IsKNearestNeighbors P c 2 out := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[(2 : ℝ) / 10, 5 / 10, 5 / 10]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[(3 : ℝ) / 10, 6 / 10, 6 / 10]
  let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[(9 : ℝ) / 10, 6 / 10, 6 / 10]
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [p₀, p₁] at h0
  have hp₀₂ : p₀ ≠ p₂ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [p₀, p₂] at h0
  have hp₁₂ : p₁ ≠ p₂ := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [p₁, p₂] at h0
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁, p₂}
  have hP : P.Nonempty := ⟨p₀, by simp [P]⟩
  have hcard : P.card = 3 := by simp [P, hp₀₁, hp₀₂, hp₁₂]
  set G := GridSpec.ofPointCloudUniform P hP 1 (by norm_num)
  have hmin0 : bboxMin P hP 0 = 2 / 10 := by
    rw [bboxMin_apply]
    simp only [P]
    norm_num [p₀, p₁, p₂]
  have hmin1 : bboxMin P hP 1 = 5 / 10 := by
    rw [bboxMin_apply]
    simp only [P]
    norm_num [p₀, p₁, p₂]
  have hmin2 : bboxMin P hP 2 = 5 / 10 := by
    rw [bboxMin_apply]
    simp only [P]
    norm_num [p₀, p₁, p₂]
  have hmax0 : bboxMax P hP 0 = 9 / 10 := by
    rw [bboxMax_apply]
    simp only [P]
    norm_num [p₀, p₁, p₂]
  have hmax1 : bboxMax P hP 1 = 6 / 10 := by
    rw [bboxMax_apply]
    simp only [P]
    norm_num [p₀, p₁, p₂]
  have hmax2 : bboxMax P hP 2 = 6 / 10 := by
    rw [bboxMax_apply]
    simp only [P]
    norm_num [p₀, p₁, p₂]
  have hdims : ∀ a : Fin 3, G.dims a = 1 := by
    have hd0 : G.dims 0 = 1 := by
      simp only [G, GridSpec.ofPointCloudUniform_dims, hmax0, hmin0]
      have hfl : ⌊((9 : ℝ) / 10 - 2 / 10) / 1⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
      rw [hfl]; norm_num
    have hd1 : G.dims 1 = 1 := by
      simp only [G, GridSpec.ofPointCloudUniform_dims, hmax1, hmin1]
      have hfl : ⌊((6 : ℝ) / 10 - 5 / 10) / 1⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
      rw [hfl]; norm_num
    have hd2 : G.dims 2 = 1 := by
      simp only [G, GridSpec.ofPointCloudUniform_dims, hmax2, hmin2]
      have hfl : ⌊((6 : ℝ) / 10 - 5 / 10) / 1⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
      rw [hfl]; norm_num
    intro a
    fin_cases a
    · exact hd0
    · exact hd1
    · exact hd2
  have hp₁_mem : p₁ ∈ P := by simp [P]
  have hp₁_grid : G.InGrid p₁ := GridSpec.inGrid_ofPointCloudUniform_of_mem hP _ _ hp₁_mem
  let idx₀ : VoxelCoord G := G.voxelCoordOf p₁ hp₁_grid
  have hidx₀_zero : ∀ a : Fin 3, (idx₀ a : ℕ) = 0 := by
    intro a
    have hlt := (idx₀ a).isLt
    have hd1 := hdims a
    omega
  have huniv : (Finset.univ : Finset (VoxelCoord G)) = {idx₀} := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext a
    apply Fin.ext
    have hlt := (idx a).isLt
    have hd1 := hdims a
    have h0 := hidx₀_zero a
    omega
  have hr₀ : initialRadius (by norm_num) G p₁ idx₀ = 1 / 10 := by
    have hvmin0 : G.voxelMin idx₀ 0 = 2 / 10 := by
      rw [G.voxelMin_eq, GridSpec.ofPointCloudUniform_origin, hidx₀_zero 0, hmin0]; norm_num
    have hvmin1 : G.voxelMin idx₀ 1 = 5 / 10 := by
      rw [G.voxelMin_eq, GridSpec.ofPointCloudUniform_origin, hidx₀_zero 1, hmin1]; norm_num
    have hvmin2 : G.voxelMin idx₀ 2 = 5 / 10 := by
      rw [G.voxelMin_eq, GridSpec.ofPointCloudUniform_origin, hidx₀_zero 2, hmin2]; norm_num
    have hvmax0 : G.voxelMax idx₀ 0 = 12 / 10 := by
      rw [G.voxelMax_eq, GridSpec.ofPointCloudUniform_origin, GridSpec.ofPointCloudUniform_cellSize,
        hidx₀_zero 0, hmin0]
      norm_num
    have hvmax1 : G.voxelMax idx₀ 1 = 15 / 10 := by
      rw [G.voxelMax_eq, GridSpec.ofPointCloudUniform_origin, GridSpec.ofPointCloudUniform_cellSize,
        hidx₀_zero 1, hmin1]
      norm_num
    have hvmax2 : G.voxelMax idx₀ 2 = 15 / 10 := by
      rw [G.voxelMax_eq, GridSpec.ofPointCloudUniform_origin, GridSpec.ofPointCloudUniform_cellSize,
        hidx₀_zero 2, hmin2]
      norm_num
    apply le_antisymm
    · calc initialRadius (by norm_num) G p₁ idx₀
          ≤ |p₁ 0 - G.voxelMin idx₀ 0| := initialRadius_le_lower (by norm_num) G p₁ idx₀ 0
        _ = 1 / 10 := by rw [hvmin0]; norm_num [p₁]
    · unfold initialRadius
      rw [Finset.le_inf'_iff]
      intro a _
      fin_cases a
      · change (1 / 10 : ℝ) ≤ min |p₁ 0 - G.voxelMin idx₀ 0| |p₁ 0 - G.voxelMax idx₀ 0|
        rw [hvmin0, hvmax0]; norm_num [p₁]
      · change (1 / 10 : ℝ) ≤ min |p₁ 1 - G.voxelMin idx₀ 1| |p₁ 1 - G.voxelMax idx₀ 1|
        rw [hvmin1, hvmax1]; norm_num [p₁]
      · change (1 / 10 : ℝ) ≤ min |p₁ 2 - G.voxelMin idx₀ 2| |p₁ 2 - G.voxelMax idx₀ 2|
        rw [hvmin2, hvmax2]; norm_num [p₁]
  have hd_p₀_p₁ : (1 / 10 : ℝ) < dist p₀ p₁ := by
    have hsq : dist p₀ p₁ = Real.sqrt (3 / 100) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
      norm_num [p₀, p₁, Real.dist_eq]
    rw [hsq]
    have h1 : Real.sqrt (1 / 100) = 1 / 10 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [← h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd_p₂_p₁ : (1 / 10 : ℝ) < dist p₂ p₁ := by
    have hnorm : ‖(p₂ - p₁) 0‖ ≤ ‖p₂ - p₁‖ := PiLp.norm_apply_le (p₂ - p₁) 0
    rw [Real.norm_eq_abs, PiLp.sub_apply, ← dist_eq_norm] at hnorm
    have h0 : |p₂ 0 - p₁ 0| = 6 / 10 := by norm_num [p₁, p₂]
    linarith
  have hP_inGrid : ∀ p ∈ P, G.InGrid p := fun p hp ↦
    GridSpec.inGrid_ofPointCloudUniform_of_mem hP _ _ hp
  have hvoxel_all : G.voxelPoints P idx₀ = P := by
    have hbi := G.biUnion_voxelPoints_eq hP_inGrid
    rw [huniv, Finset.singleton_biUnion] at hbi
    exact hbi
  have hbox_all : G.ballVoxelBox p₁ (1 / 10) = Finset.univ := by
    rw [huniv]
    ext idx
    simp only [Finset.mem_singleton]
    constructor
    · intro _
      have hmem : idx ∈ (Finset.univ : Finset (VoxelCoord G)) := Finset.mem_univ idx
      rw [huniv, Finset.mem_singleton] at hmem
      exact hmem
    · rintro rfl
      exact G.mem_kernelCoordRange_of_isInside (sphericalKernel p₁ (1 / 10))
        (G.voxelCoord?_of_inGrid hp₁_grid) ((sphericalKernel_isInside _ _ _).mpr (by simp))
  have hPhat1 : candWithinRadius P p₁ (1 / 10) = {p₁} := by
    ext p
    simp only [mem_candWithinRadius_iff, Finset.mem_insert, Finset.mem_singleton, P]
    constructor
    · rintro ⟨rfl | rfl | rfl, hle⟩
      · linarith [hd_p₀_p₁]
      · rfl
      · linarith [hd_p₂_p₁]
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), by simp⟩
  refine ⟨P, hP, p₁, idx₀, hcard, hp₁_mem, G.voxelCoord?_of_inGrid hp₁_grid, hr₀, ?_⟩
  intro fuel hfuel
  obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  have hempty_ne : (∅ : Finset (VoxelCoord G)) ≠ Finset.univ := by
    intro h
    have : idx₀ ∈ (∅ : Finset (VoxelCoord G)) := h ▸ Finset.mem_univ idx₀
    simp at this
  have hcond0 : (∅ : Finset (EuclideanSpace ℝ (Fin 3))).card < 2 ∧
      (∅ : Finset (VoxelCoord G)) ≠ Finset.univ := ⟨by simp, hempty_ne⟩
  have hstep1 :
      let init : KnnState G := ⟨∅, ∅, ∅, initialRadius (by norm_num) G p₁ idx₀⟩
      let st1 := alg2LiteralStep G (DenseCheesemap3D.ofPointCloud G P).lookup p₁ 2 1 init
      st1.taboo = Finset.univ ∧ st1.Phat = {p₁} := by
    dsimp only [alg2LiteralStep]
    rw [hr₀, hbox_all, Finset.sdiff_empty, Finset.empty_union, Finset.empty_union, huniv,
      Finset.singleton_biUnion, DenseCheesemap3D.lookup_ofPointCloud, hvoxel_all, hPhat1]
    exact ⟨rfl, rfl⟩
  have hout :
      let init : KnnState G := ⟨∅, ∅, ∅, initialRadius (by norm_num) G p₁ idx₀⟩
      alg2LiteralLoop G (DenseCheesemap3D.ofPointCloud G P).lookup p₁ 2 1 (m + 1) init = {p₁} := by
    dsimp only [alg2LiteralLoop]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond0)]
    cases m with
    | zero =>
      dsimp only [alg2LiteralLoop]
      exact hstep1.2
    | succ m' =>
      dsimp only [alg2LiteralLoop]
      have hnot : ¬ ((alg2LiteralStep G (DenseCheesemap3D.ofPointCloud G P).lookup p₁ 2 1
            ⟨∅, ∅, ∅, initialRadius (by norm_num) G p₁ idx₀⟩).Phat.card < 2 ∧
          (alg2LiteralStep G (DenseCheesemap3D.ofPointCloud G P).lookup p₁ 2 1
            ⟨∅, ∅, ∅, initialRadius (by norm_num) G p₁ idx₀⟩).taboo ≠ Finset.univ) := by
        intro h
        exact h.2 hstep1.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      exact hstep1.2
  dsimp only
  rw [hout]
  refine ⟨by simp, ?_⟩
  intro hknn
  have hcard_eq := hknn.2.1
  rw [hcard] at hcard_eq
  norm_num at hcard_eq

end LiteralAlg2

/-! ### Repaired Algorithm 2: Guarded Growth, Termination, and Exact k-NN Correctness -/

section RepairedAlg2

/-- Guarded Algorithm 2 density growth (`main.tex:779-782`): uses `(k / ρ)^(1/3)` whenever
`0 < m < k` and `0 < r`, and falls back to monotonic `r + s` when `m = 0`, `r ≤ 0`, or `k ≤ m`. -/
noncomputable def alg2GuardedNextRadius (m k : ℕ) (r s : ℝ) : ℝ :=
  if 0 < m ∧ m < k ∧ 0 < r then alg2NextRadius m k r else r + s

/-- Guarded exact volume-matched growth: uses `r * (k / m)^(1/3)` whenever `0 < m < k` and
`0 < r`, and falls back to `r + s` otherwise. -/
noncomputable def volumeMatchedGuardedNextRadius (m k : ℕ) (r s : ℝ) : ℝ :=
  if 0 < m ∧ m < k ∧ 0 < r then volumeMatchedNextRadius m k r else r + s

/-- Pure monotonic growth policy `r ↦ r + s` (`main.tex:741, 749, 782`). -/
def monotonicNextRadius (_m _k : ℕ) (r s : ℝ) : ℝ :=
  r + s

/-- Lower-bound growth certificate ensuring every step either expands additively by `s > 0` or
geometrically by factor `γ > 1` once `r > 0`. -/
def ValidGrowthPolicy (k : ℕ) (s γ : ℝ) (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  1 < γ ∧ ∀ m r, 0 ≤ r → r + s ≤ nextR m k r s ∨ (0 < r ∧ γ * r ≤ nextR m k r s)

/-- `alg2GuardedNextRadius` satisfies `ValidGrowthPolicy` with `γ = 4^(1/3) > 1`. -/
theorem validGrowthPolicy_alg2Guarded (k : ℕ) (s : ℝ) :
    ValidGrowthPolicy k s ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius := by
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 3) := (Real.one_rpow _).symm
      _ < (4 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  · intro m r _
    unfold alg2GuardedNextRadius
    split_ifs with h
    · right
      refine ⟨h.2.2, ?_⟩
      have hgt := alg2NextRadius_gt_mul h.1 (le_of_lt h.2.1) h.2.2
      linarith
    · left
      exact le_rfl

/-- `volumeMatchedGuardedNextRadius` satisfies `ValidGrowthPolicy` with
`γ = (k / (k - 1))^(1/3) > 1` (for `k ≥ 2`) or `γ = 2` (for `k ≤ 1`). -/
theorem validGrowthPolicy_volumeMatched (k : ℕ) (s : ℝ) :
    ValidGrowthPolicy k s
      (if 2 ≤ k then ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) else 2)
      volumeMatchedGuardedNextRadius := by
  by_cases hk : 2 ≤ k
  · simp only [hk, ↓reduceIte]
    have hgt1 : (1 : ℝ) < (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k - 1 by omega)
      rw [one_lt_div hk1_pos]
      have : k - 1 < k := by omega
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 3) := (Real.one_rpow _).symm
        _ < ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_lt_rpow (by norm_num) hgt1 (by norm_num)
    · intro m r _
      unfold volumeMatchedGuardedNextRadius
      split_ifs with h
      · right
        refine ⟨h.2.2, ?_⟩
        have hge := volumeMatchedNextRadius_ge_mul h.1 h.2.1 h.2.2
        linarith
      · left
        exact le_rfl
  · simp only [hk, ↓reduceIte]
    refine ⟨by norm_num, ?_⟩
    intro m r _
    unfold volumeMatchedGuardedNextRadius
    have hnot : ¬ (0 < m ∧ m < k ∧ 0 < r) := by omega
    simp [hnot]

/-- `monotonicNextRadius` satisfies `ValidGrowthPolicy` with `γ = 2`. -/
theorem validGrowthPolicy_monotonic (k : ℕ) (s : ℝ) :
    ValidGrowthPolicy k s 2 monotonicNextRadius :=
  ⟨by norm_num, fun _ _ _ ↦ Or.inl le_rfl⟩

/-- One step of repaired Algorithm 2 using taboo-box incremental expansion and growth policy
`nextR`. -/
noncomputable def knnStep (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (s : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) (st : KnnState G) : KnnState G := by
  classical
  let box := G.ballVoxelBox c st.radius
  let newlyVisited := box \ st.taboo
  let taboo' := st.taboo ∪ newlyVisited
  let Pcand' := st.Pcand ∪ newlyVisited.biUnion lookup
  let Phat' := candWithinRadius Pcand' c st.radius
  let r' := nextR Phat'.card k st.radius s
  exact ⟨Pcand', Phat', taboo', r'⟩

/-- Bounded state transition loop for repaired Algorithm 2: stops as soon as `k ≤ |P̂_cand|` or
`T = univ`, preserving loop invariants at every step. -/
noncomputable def knnLoopState (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (s : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) : ℕ → KnnState G → KnnState G
  | 0, st => st
  | fuel + 1, st =>
    @ite _ (st.Phat.card < k ∧ st.taboo ≠ Finset.univ) (Classical.dec _)
      (knnLoopState G lookup c k s nextR fuel (knnStep G lookup c k s nextR st))
      st

/-- Explicit finite iteration bound guaranteeing `knnLoopState` reaches a valid stopping state
under any `ValidGrowthPolicy k s γ nextR` with `0 ≤ r₀`, `0 < s`, `1 < γ`. -/
noncomputable def knnFuel (G : GridSpec 3) (c : EuclideanSpace ℝ (Fin 3))
    (r₀ s γ : ℝ) : ℕ :=
  let r₁ := if 0 < r₀ then r₀ else s
  let δ := min s ((γ - 1) * r₁)
  Nat.ceil (G.gridCoverRadius c / δ) + 2

/-- Repaired Algorithm 2: runs `knnLoopState` for `knnFuel` steps
starting from `r₀ ≥ 0`, then returns `takeKNearest finalState.Pcand c k`. -/
noncomputable def knnSearch (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (r₀ s γ : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  let init : KnnState G := ⟨∅, ∅, ∅, r₀⟩
  let finalSt := knnLoopState G lookup c k s nextR (knnFuel G c r₀ s γ) init
  takeKNearest finalSt.Pcand c k

/-- Loop invariant for repaired Algorithm 2. -/
private def KnnInvariant (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r₀ : ℝ) (st : KnnState G) : Prop :=
  st.Pcand = st.taboo.biUnion (fun idx ↦ G.voxelPoints P idx) ∧
    (st.Phat.Nonempty → ∃ rPrev, G.ballVoxelBox c rPrev ⊆ st.taboo ∧
      st.Phat = candWithinRadius st.Pcand c rPrev) ∧
    r₀ ≤ st.radius ∧
    0 ≤ st.radius

private theorem knnStep_preserves_invariant (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {r₀ s γ : ℝ} (hs : 0 < s)
    {nextR : ℕ → ℕ → ℝ → ℝ → ℝ} (hpol : ValidGrowthPolicy k s γ nextR)
    {st : KnnState G} (hinv : KnnInvariant G P c r₀ st) :
    KnnInvariant G P c r₀ (knnStep G lookup c k s nextR st) := by
  classical
  rcases hinv with ⟨hPcand, _, hr₀_le, hr_nonneg⟩
  set box := G.ballVoxelBox c st.radius
  set newlyVisited := box \ st.taboo
  set taboo' := st.taboo ∪ newlyVisited
  set Pcand' := st.Pcand ∪ newlyVisited.biUnion lookup
  set Phat' := candWithinRadius Pcand' c st.radius
  have hPcand'_eq : Pcand' = taboo'.biUnion (fun idx ↦ G.voxelPoints P idx) := by
    dsimp only [Pcand', taboo']
    rw [Finset.union_biUnion, hPcand]
    congr 1
    apply Finset.biUnion_congr rfl
    intro idx _
    exact hlookup idx
  have hbox_sub : box ⊆ taboo' := by
    intro idx hidx
    dsimp only [taboo', newlyVisited]
    by_cases hmem : idx ∈ st.taboo
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hidx, hmem⟩)
  have hnext_ge : st.radius ≤ nextR Phat'.card k st.radius s := by
    rcases hpol.2 Phat'.card st.radius hr_nonneg with hadd | ⟨hrpos, hmul⟩
    · linarith
    · nlinarith [hpol.1]
  refine ⟨hPcand'_eq, ?_, le_trans hr₀_le hnext_ge, le_trans hr_nonneg hnext_ge⟩
  intro _
  exact ⟨st.radius, hbox_sub, rfl⟩

private theorem knnLoopState_succ_pos (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (s : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) (n : ℕ) {st : KnnState G}
    (hcond : st.Phat.card < k ∧ st.taboo ≠ Finset.univ) :
    knnLoopState G lookup c k s nextR (n + 1) st =
      knnLoopState G lookup c k s nextR n (knnStep G lookup c k s nextR st) := by
  dsimp only [knnLoopState]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]

private theorem knnLoopState_succ_neg (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (s : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) (n : ℕ) {st : KnnState G}
    (hcond : ¬ (st.Phat.card < k ∧ st.taboo ≠ Finset.univ)) :
    knnLoopState G lookup c k s nextR (n + 1) st = st := by
  dsimp only [knnLoopState]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]

private theorem knnLoopState_add (G : GridSpec 3)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (s : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) (a b : ℕ) (st : KnnState G) :
    knnLoopState G lookup c k s nextR (a + b) st =
      knnLoopState G lookup c k s nextR b (knnLoopState G lookup c k s nextR a st) := by
  induction a generalizing st with
  | zero =>
    simp [knnLoopState]
  | succ a' iha =>
    have hsucc : a' + 1 + b = a' + b + 1 := by omega
    rw [hsucc]
    by_cases hc : st.Phat.card < k ∧ st.taboo ≠ Finset.univ
    · rw [knnLoopState_succ_pos _ _ _ _ _ _ _ hc, knnLoopState_succ_pos _ _ _ _ _ _ _ hc]
      exact iha (knnStep G lookup c k s nextR st)
    · rw [knnLoopState_succ_neg _ _ _ _ _ _ _ hc, knnLoopState_succ_neg _ _ _ _ _ _ _ hc]
      cases b with
      | zero => rfl
      | succ b' => exact (knnLoopState_succ_neg _ _ _ _ _ _ _ hc).symm

/-- Clean inductive progress lemma for `knnLoopState`: if `st` starts with `r₁ ≤ st.radius`,
then either `knnLoopState` halts cleanly (meaning `k ≤ Phat.card` or `taboo = univ`) OR after
`n` steps the radius has grown by at least `n * δ`. -/
private theorem knnLoopState_progress (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {r₀ s γ : ℝ} (hs : 0 < s)
    {nextR : ℕ → ℕ → ℝ → ℝ → ℝ} (hpol : ValidGrowthPolicy k s γ nextR) :
    ∀ (n : ℕ) (st : KnnState G),
      KnnInvariant G P c r₀ st →
      (if 0 < r₀ then r₀ else s) ≤ st.radius →
      let final := knnLoopState G lookup c k s nextR n st
      KnnInvariant G P c r₀ final ∧
        ((¬ (final.Phat.card < k ∧ final.taboo ≠ Finset.univ)) ∨
          st.radius + (n : ℝ) * min s ((γ - 1) * (if 0 < r₀ then r₀ else s)) ≤
            final.radius) := by
  intro n
  induction n with
  | zero =>
    intro st hinv _
    refine ⟨hinv, Or.inr ?_⟩
    simp [knnLoopState]
  | succ m ih =>
    intro st hinv hr₁_le
    by_cases hcond : st.Phat.card < k ∧ st.taboo ≠ Finset.univ
    · dsimp only
      rw [knnLoopState_succ_pos _ _ _ _ _ _ _ hcond]
      set st' := knnStep G lookup c k s nextR st
      have hinv' : KnnInvariant G P c r₀ st' :=
        knnStep_preserves_invariant G lookup hlookup c k hs hpol hinv
      set r₁ := if 0 < r₀ then r₀ else s
      set δ := min s ((γ - 1) * r₁)
      have hr₁_pos : 0 < r₁ := by
        dsimp only [r₁]
        split_ifs with h <;> assumption
      have hδ_pos : 0 < δ := lt_min hs (mul_pos (sub_pos.mpr hpol.1) hr₁_pos)
      have hstep_grow : st.radius + δ ≤ st'.radius := by
        dsimp only [st', knnStep]
        set Phat' := candWithinRadius
          (st.Pcand ∪ (G.ballVoxelBox c st.radius \ st.taboo).biUnion lookup) c st.radius
        rcases hpol.2 Phat'.card st.radius hinv.2.2.2 with hadd | ⟨_, hmul⟩
        · have hδ_le : δ ≤ s := min_le_left _ _
          linarith
        · have hδ_le : δ ≤ (γ - 1) * r₁ := min_le_right _ _
          nlinarith [hpol.1]
      have hr₁_le' : r₁ ≤ st'.radius := by linarith
      obtain ⟨hinv_fin, hdisj⟩ := ih st' hinv' hr₁_le'
      refine ⟨hinv_fin, ?_⟩
      rcases hdisj with hstop | hgrow
      · exact Or.inl hstop
      · right
        push_cast
        linarith
    · dsimp only
      rw [knnLoopState_succ_neg _ _ _ _ _ _ _ hcond]
      exact ⟨hinv, Or.inl hcond⟩

/-- Main termination and exactness theorem for repaired Algorithm 2:
for any point cloud `P` inside `G`, any faithful lookup (Dense, Sparse, or Mixed), any query
point `c`, any `k : ℕ`, any `r₀ ≥ 0`, `s > 0`, and any `ValidGrowthPolicy k s γ nextR`,
`knnSearch` terminates within `knnFuel` steps and returns an exact `k`-nearest-neighbor subset
of `P`. -/
theorem knnSearch_isKNearestNeighbors (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {r₀ s γ : ℝ} (hr₀ : 0 ≤ r₀) (hs : 0 < s)
    {nextR : ℕ → ℕ → ℝ → ℝ → ℝ} (hpol : ValidGrowthPolicy k s γ nextR) :
    IsKNearestNeighbors P c k (knnSearch G lookup c k r₀ s γ nextR) := by
  classical
  unfold knnSearch
  set init : KnnState G := ⟨∅, ∅, ∅, r₀⟩
  set r₁ := if 0 < r₀ then r₀ else s
  set δ := min s ((γ - 1) * r₁)
  set N := Nat.ceil (G.gridCoverRadius c / δ)
  have hfuel : knnFuel G c r₀ s γ = N + 2 := rfl
  rw [hfuel]
  have hinv0 : KnnInvariant G P c r₀ init := by
    refine ⟨by simp [init], ?_, le_rfl, hr₀⟩
    intro hne
    simp [init] at hne
  have hr₁_pos : 0 < r₁ := by
    dsimp only [r₁]
    split_ifs with h <;> assumption
  have hδ_pos : 0 < δ := lt_min hs (mul_pos (sub_pos.mpr hpol.1) hr₁_pos)
  have hstop_ok : ∀ st : KnnState G, KnnInvariant G P c r₀ st →
      ¬ (st.Phat.card < k ∧ st.taboo ≠ Finset.univ) →
      IsKNearestNeighbors P c k (takeKNearest st.Pcand c k) := by
    intro st hinv hstop
    rcases hinv with ⟨hPcand, hPhat, _, _⟩
    rw [hPcand]
    by_cases hT : st.taboo = Finset.univ
    · exact isKNearestNeighbors_takeKNearest_of_knn_exit (r := 0) G hP (Or.inr hT)
    · have hk_le : k ≤ st.Phat.card := by
        by_contra hlt
        push Not at hlt
        exact hstop ⟨hlt, hT⟩
      by_cases hk0 : k = 0
      · subst hk0
        have : takeKNearest (st.taboo.biUnion fun idx ↦ G.voxelPoints P idx) c 0 = ∅ := by
          simp [takeKNearest]
        rw [this]
        refine ⟨Finset.empty_subset _, by simp, by simp⟩
      · have hne : st.Phat.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨rPrev, hbox, hPhat_eq⟩ := hPhat hne
        rw [hPhat_eq, hPcand] at hk_le
        exact isKNearestNeighbors_takeKNearest_of_knn_exit G hP (Or.inl ⟨hbox, hk_le⟩)
  change IsKNearestNeighbors P c k
    (takeKNearest (knnLoopState G lookup c k s nextR (N + 1 + 1) init).Pcand c k)
  by_cases hcond0 : init.Phat.card < k ∧ init.taboo ≠ Finset.univ
  · rw [knnLoopState_succ_pos _ _ _ _ _ _ _ hcond0]
    set st1 := knnStep G lookup c k s nextR init
    have hinv1 : KnnInvariant G P c r₀ st1 :=
      knnStep_preserves_invariant G lookup hlookup c k hs hpol hinv0
    have hr₁_le1 : r₁ ≤ st1.radius := by
      dsimp only [st1, knnStep, init]
      set Phat1 := candWithinRadius
        (∅ ∪ (G.ballVoxelBox c r₀ \ ∅).biUnion lookup) c r₀
      by_cases hpos0 : 0 < r₀
      · dsimp only [r₁]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpos0)]
        exact hinv1.2.2.1
      · have hr0_eq : r₀ = 0 := le_antisymm (not_lt.mp hpos0) hr₀
        dsimp only [r₁]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hpos0)]
        rcases hpol.2 Phat1.card r₀ hr₀ with hadd | ⟨hpos', _⟩
        · linarith
        · linarith
    rw [knnLoopState_add G lookup c k s nextR N 1 st1]
    set stN := knnLoopState G lookup c k s nextR N st1
    obtain ⟨hinvN, hprog⟩ :=
      knnLoopState_progress G lookup hlookup c k hs hpol N st1 hinv1 hr₁_le1
    by_cases hcondN : stN.Phat.card < k ∧ stN.taboo ≠ Finset.univ
    · rw [knnLoopState_succ_pos _ _ _ _ _ _ _ hcondN]
      dsimp only [knnLoopState]
      rcases hprog with hstopN | hgrowN
      · exact absurd hcondN hstopN
      · set stFinal := knnStep G lookup c k s nextR stN
        have hinvF : KnnInvariant G P c r₀ stFinal :=
          knnStep_preserves_invariant G lookup hlookup c k hs hpol hinvN
        have hcover : G.gridCoverRadius c ≤ stN.radius := by
          have hN : G.gridCoverRadius c / δ ≤ (N : ℝ) := Nat.le_ceil _
          have hmul : G.gridCoverRadius c ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hN
          have hr1_nonneg : 0 ≤ st1.radius := hinv1.2.2.2
          linarith
        have htaboo_univ : stFinal.taboo = Finset.univ := by
          have hbox_univ : G.ballVoxelBox c stN.radius = Finset.univ :=
            G.ballVoxelBox_eq_univ_of_le c hcover
          dsimp only [stFinal, knnStep]
          rw [hbox_univ]
          ext idx
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
          exact Classical.em (idx ∈ stN.taboo)
        exact hstop_ok stFinal hinvF fun h ↦ h.2 htaboo_univ
    · rw [knnLoopState_succ_neg _ _ _ _ _ _ _ hcondN]
      exact hstop_ok stN hinvN hcondN
  · rw [knnLoopState_succ_neg _ _ _ _ _ _ _ hcond0]
    exact hstop_ok init hinv0 hcond0

/-- Specialization: repaired Algorithm 2 with guarded Algorithm 2 density growth `(k / ρ)^(1/3)`
returns exact `k`-nearest neighbors for any point cloud `P` inside `G`. -/
theorem knnSearch_alg2Guarded_isKNearestNeighbors (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {r₀ s : ℝ} (hr₀ : 0 ≤ r₀) (hs : 0 < s) :
    IsKNearestNeighbors P c k
      (knnSearch G lookup c k r₀ s ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius) :=
  knnSearch_isKNearestNeighbors G hP lookup hlookup c k hr₀ hs
    (validGrowthPolicy_alg2Guarded k s)

/-- Specialization: repaired Algorithm 2 with exact volume-matched density growth
`r * (k / m)^(1/3)` returns exact `k`-nearest neighbors. -/
theorem knnSearch_volumeMatched_isKNearestNeighbors (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {r₀ s : ℝ} (hr₀ : 0 ≤ r₀) (hs : 0 < s) :
    IsKNearestNeighbors P c k
      (knnSearch G lookup c k r₀ s
        (if 2 ≤ k then ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) else 2)
        volumeMatchedGuardedNextRadius) :=
  knnSearch_isKNearestNeighbors G hP lookup hlookup c k hr₀ hs
    (validGrowthPolicy_volumeMatched k s)

/-- Specialization: repaired Algorithm 2 with pure monotonic growth `r + s` returns exact
`k`-nearest neighbors. -/
theorem knnSearch_monotonic_isKNearestNeighbors (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin 3)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {r₀ s : ℝ} (hr₀ : 0 ≤ r₀) (hs : 0 < s) :
    IsKNearestNeighbors P c k (knnSearch G lookup c k r₀ s 2 monotonicNextRadius) :=
  knnSearch_isKNearestNeighbors G hP lookup hlookup c k hr₀ hs
    (validGrowthPolicy_monotonic k s)

/-- `k`-NN search executed on a 3D dense Cheesemap. -/
noncomputable def DenseCheesemap3D.knnSearch {G : GridSpec 3} (M : DenseCheesemap3D G)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (r₀ s γ : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Papers.arxiv_2502_11602.knnSearch G M.lookup c k r₀ s γ nextR

/-- `k`-NN search executed on a 3D sparse Cheesemap. -/
noncomputable def SparseCheesemap3D.knnSearch {G : GridSpec 3} (M : SparseCheesemap3D G)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (r₀ s γ : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Papers.arxiv_2502_11602.knnSearch G M.lookup c k r₀ s γ nextR

/-- `k`-NN search executed on a 3D mixed Cheesemap. -/
noncomputable def MixedCheesemap3D.knnSearch {G : GridSpec 3} (M : MixedCheesemap3D G)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (r₀ s γ : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Papers.arxiv_2502_11602.knnSearch G M.lookup c k r₀ s γ nextR

/-- Exact `k`-NN correctness of repaired Algorithm 2 on `DenseCheesemap3D.ofPointCloud`. -/
theorem dense_knnSearch_alg2Guarded_isKNearestNeighbors (G : GridSpec 3)
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : ∀ p ∈ P, G.InGrid p)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {r₀ s : ℝ} (hr₀ : 0 ≤ r₀) (hs : 0 < s) :
    IsKNearestNeighbors P c k
      ((DenseCheesemap3D.ofPointCloud G P).knnSearch c k r₀ s
        ((4 : ℝ) ^ ((1 : ℝ) / 3)) alg2GuardedNextRadius) :=
  knnSearch_alg2Guarded_isKNearestNeighbors G hP _ (DenseCheesemap3D.lookup_ofPointCloud G P)
    c k hr₀ hs

/-- Sparse and Dense 3D Cheesemaps return identical `k`-NN results. -/
theorem sparse_knnSearch_eq_dense (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (r₀ s γ : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) :
    (SparseCheesemap3D.ofPointCloud G P).knnSearch c k r₀ s γ nextR =
      (DenseCheesemap3D.ofPointCloud G P).knnSearch c k r₀ s γ nextR := by
  unfold SparseCheesemap3D.knnSearch DenseCheesemap3D.knnSearch
  have hfun : (SparseCheesemap3D.ofPointCloud G P).lookup =
      (DenseCheesemap3D.ofPointCloud G P).lookup :=
    funext (sparse_lookup_eq_dense_lookup G P)
  rw [hfun]

/-- Mixed and Dense 3D Cheesemaps return identical `k`-NN results. -/
theorem mixed_knnSearch_eq_dense (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (r₀ s γ : ℝ)
    (nextR : ℕ → ℕ → ℝ → ℝ → ℝ) :
    (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).knnSearch c k r₀ s γ nextR =
      (DenseCheesemap3D.ofPointCloud G P).knnSearch c k r₀ s γ nextR := by
  unfold MixedCheesemap3D.knnSearch DenseCheesemap3D.knnSearch
  have hfun : (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).lookup =
      (DenseCheesemap3D.ofPointCloud G P).lookup :=
    funext (mixed_lookup_eq_dense_lookup G P τ hτ₀ hτ₁)
  rw [hfun]

end RepairedAlg2

end Papers.arxiv_2502_11602
