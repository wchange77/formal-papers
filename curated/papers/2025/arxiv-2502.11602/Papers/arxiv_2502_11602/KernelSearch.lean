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

public import Papers.arxiv_2502_11602.Flavors

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kernel-Based Neighborhood Search (Algorithm 1)

Formalization of Section 3.4.1 and Algorithm 1 of Ruben Laso
and Miguel Yermo, *"Cheesemap: A High-Performance Point-Indexing Data Structure for Neighbor Search
in LiDAR Data"* (`arXiv:2502.11602`, `main.tex`, lines 360–363 and
622–716).

## Main definitions

* `Papers.arxiv_2502_11602.SearchKernel`: general kernel concept requiring `isInside` and an
  enclosing bounding box `(boxMin, boxMax)` (`main.tex:691-692`).
* `sphericalKernel`, `openSphericalKernel`, `cubicKernel`, `l1Kernel`, `cylindricalKernel2D`:
  canonical Euclidean, `L_∞`, `L_1`, and 2D cylindrical kernels (`main.tex:360-363, 623-630`).
* `GridSpec.axisCoordRange`, `GridSpec.kernelCoordRange`: clamped Cartesian box of candidate voxel
  indices intersecting a kernel's bounding box (`main.tex:702-705`).
* `kernelSearch`, `DenseCheesemap3D.kernelSearch`, `SparseCheesemap3D.kernelSearch`,
  `MixedCheesemap3D.kernelSearch`: Algorithm 1 (`\label{alg:chs-kernel-search}`,
  `main.tex:696-716`).

## Main results

* `GridSpec.kernelCoordRange_eq_piFinset`: `kernelCoordRange` is the exact Cartesian product of
  per-axis clamped index ranges (`main.tex:705`).
* `kernelSearch_eq_filter`: soundness and completeness of Algorithm 1 for any valid voxel
  representation and any `SearchKernel d`.
* `dense_kernelSearch_eq_filter`, `sparse_kernelSearch_eq_filter`,
  `mixed_kernelSearch_eq_filter`, `sparse_kernelSearch_eq_dense`, `mixed_kernelSearch_eq_dense`:
  exactness and flavor invariance across Dense, Sparse, and Mixed Cheesemaps.
* `GridSpec.card_kernelCoordRange_le`, `GridSpec.card_kernelCoordRange_spherical_le`: worst-case
  visited-voxel bound `∏_a min(n_a, ⌊(boxMax_a - boxMin_a) / s_a⌋ + 2)`, specializing to
  `(⌊2r / s⌋ + 2)^d` independently of the point-cloud size `|P|`.
-/

public section

namespace Papers.arxiv_2502_11602

/-! ### Search Kernel Concept and Canonical Kernels (§2, §3.4.1, `main.tex:360-363, 623-693`) -/

/-- General neighborhood search kernel complying with the paper's `box()` and `is_inside()`
interface (`main.tex:691-692`): every point inside the kernel lies within `[boxMin, boxMax]`. -/
@[ext]
structure SearchKernel (d : ℕ) where
  /-- Membership predicate `is_inside(p)`. -/
  isInside : EuclideanSpace ℝ (Fin d) → Prop
  /-- Lower bounding-box corner `p⁻_ker`. -/
  boxMin : EuclideanSpace ℝ (Fin d)
  /-- Upper bounding-box corner `p⁺_ker`. -/
  boxMax : EuclideanSpace ℝ (Fin d)
  /-- Bounding-box soundness: every point satisfying `isInside` lies in `[boxMin, boxMax]`. -/
  box_sound : ∀ p, isInside p → ∀ a : Fin d, boxMin a ≤ p a ∧ p a ≤ boxMax a

section CanonicalKernels

variable {d : ℕ}

private theorem coord_bounds_of_dist_le {c p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (h : dist p c ≤ r) (a : Fin d) : c a - r ≤ p a ∧ p a ≤ c a + r := by
  have h1 : |p a - c a| ≤ r := by
    have hnorm : ‖(p - c) a‖ ≤ ‖p - c‖ := PiLp.norm_apply_le (p - c) a
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hnorm
    rw [← dist_eq_norm] at hnorm
    exact le_trans hnorm h
  rw [abs_le] at h1
  constructor <;> linarith

/-- Closed spherical kernel `B(c, r) = {p | dist p c ≤ r}` with bounding box
`(c - r, c + r)` (`main.tex:623-630`). -/
noncomputable def sphericalKernel (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : SearchKernel d where
  isInside p := dist p c ≤ r
  boxMin := WithLp.toLp 2 (fun a ↦ c a - r)
  boxMax := WithLp.toLp 2 (fun a ↦ c a + r)
  box_sound _ hp a := coord_bounds_of_dist_le hp a

/-- Open spherical kernel `{p | dist p c < r}` (`main.tex:360`). -/
noncomputable def openSphericalKernel (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    SearchKernel d where
  isInside p := dist p c < r
  boxMin := WithLp.toLp 2 (fun a ↦ c a - r)
  boxMax := WithLp.toLp 2 (fun a ↦ c a + r)
  box_sound _ hp a := coord_bounds_of_dist_le (le_of_lt hp) a

/-- Cubic (`L_∞`) kernel `{p | ∀ a, |p a - c a| ≤ r}` with bounding box `(c - r, c + r)`
(`main.tex:361, 623`). -/
noncomputable def cubicKernel (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : SearchKernel d where
  isInside p := ∀ a : Fin d, |p a - c a| ≤ r
  boxMin := WithLp.toLp 2 (fun a ↦ c a - r)
  boxMax := WithLp.toLp 2 (fun a ↦ c a + r)
  box_sound p hp a := by
    have ha := abs_le.mp (hp a)
    constructor <;> linarith

/-- `L_1` diamond kernel `{p | ∑ a, |p a - c a| ≤ r}` (`main.tex:361`). -/
noncomputable def l1Kernel (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : SearchKernel d where
  isInside p := ∑ a : Fin d, |p a - c a| ≤ r
  boxMin := WithLp.toLp 2 (fun a ↦ c a - r)
  boxMax := WithLp.toLp 2 (fun a ↦ c a + r)
  box_sound p hp a := by
    have hle : |p a - c a| ≤ ∑ b : Fin d, |p b - c b| :=
      Finset.single_le_sum (fun b _ ↦ abs_nonneg (p b - c b)) (Finset.mem_univ a)
    have ha := abs_le.mp (le_trans hle hp)
    constructor <;> linarith

/-- 2D circular / cylindrical kernel ignoring the vertical `z` axis (`main.tex:362, 849`). -/
noncomputable def cylindricalKernel2D (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : SearchKernel 2 :=
  sphericalKernel c r

/-- `isInside` evaluation for `sphericalKernel`. -/
@[simp]
theorem sphericalKernel_isInside (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    (sphericalKernel c r).isInside p ↔ dist p c ≤ r := by rfl

/-- `boxMin` coordinate evaluation for `sphericalKernel`. -/
@[simp]
theorem sphericalKernel_boxMin (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (a : Fin d) :
    (sphericalKernel c r).boxMin a = c a - r := by rfl

/-- `boxMax` coordinate evaluation for `sphericalKernel`. -/
@[simp]
theorem sphericalKernel_boxMax (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (a : Fin d) :
    (sphericalKernel c r).boxMax a = c a + r := by rfl

/-- `isInside` evaluation for `openSphericalKernel`. -/
@[simp]
theorem openSphericalKernel_isInside (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    (openSphericalKernel c r).isInside p ↔ dist p c < r := by rfl

/-- `isInside` evaluation for `cubicKernel`. -/
@[simp]
theorem cubicKernel_isInside (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    (cubicKernel c r).isInside p ↔ ∀ a : Fin d, |p a - c a| ≤ r := by rfl

/-- `isInside` evaluation for `l1Kernel`. -/
@[simp]
theorem l1Kernel_isInside (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    (l1Kernel c r).isInside p ↔ ∑ a : Fin d, |p a - c a| ≤ r := by rfl

end CanonicalKernels

/-! ### Candidate Voxel Index Box and Complexity Bounds (Algorithm 1, `main.tex:702-705`) -/

namespace GridSpec

section CoordRange

variable {d : ℕ}

/-- Clamped 1D range of valid voxel indices along axis `a` between integer bounds `[lo, hi]`
(`main.tex:703-705`). -/
noncomputable def axisCoordRange (G : GridSpec d) (lo hi : ℤ) (a : Fin d) :
    Finset (Fin (G.dims a)) := by
  classical
  exact Finset.univ.filter fun i : Fin (G.dims a) ↦ lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ hi

/-- Membership characterization of `axisCoordRange`. -/
theorem mem_axisCoordRange_iff (G : GridSpec d) (lo hi : ℤ) (a : Fin d) (i : Fin (G.dims a)) :
    i ∈ G.axisCoordRange lo hi a ↔ lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ hi := by
  classical
  simp [axisCoordRange]

/-- Set of valid voxel coordinates intersecting a kernel's bounding box `[K.boxMin, K.boxMax]`
(`main.tex:703-705`). -/
noncomputable def kernelCoordRange (G : GridSpec d) (K : SearchKernel d) :
    Finset (VoxelCoord G) := by
  classical
  exact Finset.univ.filter fun idx : VoxelCoord G ↦
    ∀ a : Fin d, G.rawVoxelCoord K.boxMin a ≤ (idx a : ℤ) ∧
      (idx a : ℤ) ≤ G.rawVoxelCoord K.boxMax a

/-- Membership characterization of `kernelCoordRange`. -/
theorem mem_kernelCoordRange_iff (G : GridSpec d) (K : SearchKernel d) (idx : VoxelCoord G) :
    idx ∈ G.kernelCoordRange K ↔
      ∀ a : Fin d, G.rawVoxelCoord K.boxMin a ≤ (idx a : ℤ) ∧
        (idx a : ℤ) ≤ G.rawVoxelCoord K.boxMax a := by
  classical
  simp [kernelCoordRange]

/-- `kernelCoordRange` is the exact Cartesian product of per-axis clamped ranges
(`main.tex:705`: `(i⁻, ..., i⁺) × (j⁻, ..., j⁺) × (k⁻, ..., k⁺)`). -/
theorem kernelCoordRange_eq_piFinset (G : GridSpec d) (K : SearchKernel d) :
    G.kernelCoordRange K =
      Fintype.piFinset fun a : Fin d ↦
        G.axisCoordRange (G.rawVoxelCoord K.boxMin a) (G.rawVoxelCoord K.boxMax a) a := by
  ext idx
  simp only [G.mem_kernelCoordRange_iff, Fintype.mem_piFinset, G.mem_axisCoordRange_iff]

/-- Any grid point satisfying `K.isInside` belongs to a voxel inside `G.kernelCoordRange K`. -/
theorem mem_kernelCoordRange_of_isInside (G : GridSpec d) (K : SearchKernel d)
    {p : EuclideanSpace ℝ (Fin d)} {idx : VoxelCoord G}
    (hidx : G.voxelCoord? p = some idx) (hp : K.isInside p) :
    idx ∈ G.kernelCoordRange K := by
  rw [G.mem_kernelCoordRange_iff]
  intro a
  have hraw : G.rawVoxelCoord p a = (idx a : ℤ) := (G.voxelCoord?_eq_some_iff_raw p idx).mp hidx a
  have ⟨hlo, hhi⟩ := K.box_sound p hp a
  rw [← hraw]
  exact ⟨G.rawVoxelCoord_mono hlo, G.rawVoxelCoord_mono hhi⟩

/-- Per-axis cardinality bound for `axisCoordRange` between two points `pLo`, `pHi` with
`pLo a ≤ pHi a`: at most `min (G.dims a) (⌊(pHi a - pLo a) / s_a⌋.toNat + 2)` voxels along axis
`a` are inspected. -/
theorem card_axisCoordRange_le (G : GridSpec d) {pLo pHi : EuclideanSpace ℝ (Fin d)} (a : Fin d)
    (hlo : pLo a ≤ pHi a) :
    (G.axisCoordRange (G.rawVoxelCoord pLo a) (G.rawVoxelCoord pHi a) a).card ≤
      min (G.dims a) (Int.toNat ⌊(pHi a - pLo a) / G.cellSize a⌋ + 2) := by
  refine le_min ?_ ?_
  · calc (G.axisCoordRange (G.rawVoxelCoord pLo a) (G.rawVoxelCoord pHi a) a).card
        ≤ Fintype.card (Fin (G.dims a)) := Finset.card_le_univ _
      _ = G.dims a := Fintype.card_fin _
  · set A : ℤ := G.rawVoxelCoord pLo a
    set B : ℤ := G.rawVoxelCoord pHi a
    have hs : 0 < G.cellSize a := G.cellSize_pos a
    have hdiff_nonneg : 0 ≤ ⌊(pHi a - pLo a) / G.cellSize a⌋ := by
      apply Int.floor_nonneg.mpr
      exact div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hs)
    have hBA : B - A ≤ ⌊(pHi a - pLo a) / G.cellSize a⌋ + 1 := by
      have hB : (B : ℝ) ≤ (pHi a - G.origin a) / G.cellSize a := G.rawVoxelCoord_le pHi a
      have hA : (pLo a - G.origin a) / G.cellSize a < (A : ℝ) + 1 :=
        G.lt_rawVoxelCoord_add_one pLo a
      have hsub : ((B - A - 1 : ℤ) : ℝ) < (pHi a - pLo a) / G.cellSize a := by
        push_cast
        have heq : (pHi a - G.origin a) / G.cellSize a - (pLo a - G.origin a) / G.cellSize a =
            (pHi a - pLo a) / G.cellSize a := by ring
        linarith
      have hle : B - A - 1 ≤ ⌊(pHi a - pLo a) / G.cellSize a⌋ := Int.le_floor.mpr (le_of_lt hsub)
      omega
    have htoNat :
        ((Int.toNat ⌊(pHi a - pLo a) / G.cellSize a⌋ : ℕ) : ℤ) =
          ⌊(pHi a - pLo a) / G.cellSize a⌋ :=
      Int.toNat_of_nonneg hdiff_nonneg
    have hcard_range :
        (G.axisCoordRange A B a).card ≤
          (Finset.range (Int.toNat ⌊(pHi a - pLo a) / G.cellSize a⌋ + 2)).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin (G.dims a) ↦ ((i : ℤ) - A).toNat) ?_ ?_
      · intro i hi_mem
        rw [Finset.mem_coe] at hi_mem ⊢
        have ⟨hAi, hiB⟩ := (G.mem_axisCoordRange_iff A B a i).mp hi_mem
        rw [Finset.mem_range]
        dsimp only
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_coe] at hi₁ hi₂
        have ⟨hAi₁, _⟩ := (G.mem_axisCoordRange_iff A B a i₁).mp hi₁
        have ⟨hAi₂, _⟩ := (G.mem_axisCoordRange_iff A B a i₂).mp hi₂
        dsimp only at heq
        apply Fin.ext
        omega
    simpa [Finset.card_range] using hcard_range

/-- Worst-case number of voxels inspected by Algorithm 1: bounded by
`∏ a, min (G.dims a) (⌊(K.boxMax a - K.boxMin a) / G.cellSize a⌋.toNat + 2)`. -/
theorem card_kernelCoordRange_le (G : GridSpec d) (K : SearchKernel d)
    (hbox : ∀ a : Fin d, K.boxMin a ≤ K.boxMax a) :
    (G.kernelCoordRange K).card ≤
      ∏ a : Fin d, min (G.dims a) (Int.toNat ⌊(K.boxMax a - K.boxMin a) / G.cellSize a⌋ + 2) := by
  rw [G.kernelCoordRange_eq_piFinset, Fintype.card_piFinset]
  exact Finset.prod_le_prod fun a _ ↦ G.card_axisCoordRange_le a (hbox a)

/-- Specialization of the visited-voxel complexity bound to a spherical kernel of radius `r ≥ 0`
on a uniform grid of cell size `s > 0`: at most `(⌊2r / s⌋ + 2)^d` voxels are inspected,
independently of point-cloud cardinality `|P|`. -/
theorem card_kernelCoordRange_spherical_le (G : GridSpec d) {s : ℝ}
    (hs_eq : ∀ a : Fin d, G.cellSize a = s) (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (G.kernelCoordRange (sphericalKernel c r)).card ≤ (Int.toNat ⌊2 * r / s⌋ + 2) ^ d := by
  have hbox : ∀ a : Fin d, (sphericalKernel c r).boxMin a ≤ (sphericalKernel c r).boxMax a := by
    intro a
    simp only [sphericalKernel_boxMin, sphericalKernel_boxMax]
    linarith
  calc (G.kernelCoordRange (sphericalKernel c r)).card
      ≤ ∏ a : Fin d, min (G.dims a)
          (Int.toNat ⌊((sphericalKernel c r).boxMax a - (sphericalKernel c r).boxMin a) /
            G.cellSize a⌋ + 2) := G.card_kernelCoordRange_le _ hbox
    _ ≤ ∏ a : Fin d,
          (Int.toNat ⌊((sphericalKernel c r).boxMax a - (sphericalKernel c r).boxMin a) /
            G.cellSize a⌋ + 2) :=
        Finset.prod_le_prod fun _ _ ↦ min_le_right _ _
    _ = ∏ _a : Fin d, (Int.toNat ⌊2 * r / s⌋ + 2) := by
        apply Finset.prod_congr rfl
        intro a _
        simp only [sphericalKernel_boxMin, sphericalKernel_boxMax, hs_eq a]
        have hsub : c a + r - (c a - r) = 2 * r := by ring
        rw [hsub]
    _ = (Int.toNat ⌊2 * r / s⌋ + 2) ^ d := by simp

end CoordRange

end GridSpec

/-! ### Algorithm 1: Kernel-Based Neighborhood Search (`main.tex:696-716`) -/

section Algorithm1

variable {d : ℕ}

/-- Algorithm 1 (`\label{alg:chs-kernel-search}`, `main.tex:696-716`): traverse all candidate
voxels in `G.kernelCoordRange K`, inspect their stored points via `lookup`, and collect those
satisfying `K.isInside`. -/
noncomputable def kernelSearch (G : GridSpec d)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin d))) (K : SearchKernel d) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (G.kernelCoordRange K).biUnion fun idx ↦ (lookup idx).filter K.isInside

/-- Soundness and completeness of Algorithm 1: for any grid `G`,
any point cloud `P` contained in `G`, any storage `lookup` faithful to `G.voxelPoints P`, and any
kernel `K : SearchKernel d`, `kernelSearch G lookup K` returns `P.filter K.isInside`. -/
theorem kernelSearch_eq_filter (G : GridSpec d) {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin d)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (K : SearchKernel d) :
    kernelSearch G lookup K = @Finset.filter _ K.isInside (Classical.decPred _) P := by
  classical
  ext p
  simp only [kernelSearch, Finset.mem_biUnion, Finset.mem_filter, hlookup, G.mem_voxelPoints_iff]
  constructor
  · rintro ⟨_, _, ⟨hp, _⟩, hin⟩
    exact ⟨hp, hin⟩
  · rintro ⟨hp, hin⟩
    refine ⟨G.voxelCoordOf p (hP p hp), ?_, ⟨hp, G.voxelCoord?_of_inGrid (hP p hp)⟩, hin⟩
    exact G.mem_kernelCoordRange_of_isInside K (G.voxelCoord?_of_inGrid (hP p hp)) hin

/-- Exactness of Algorithm 1 for spherical queries `B(c, r)` (`main.tex:623-630`). -/
theorem kernelSearch_spherical_eq (G : GridSpec d) {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin d)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kernelSearch G lookup (sphericalKernel c r) =
      @Finset.filter _ (fun p : EuclideanSpace ℝ (Fin d) ↦ dist p c ≤ r)
        (Classical.decPred _) P := by
  classical
  ext p
  rw [kernelSearch_eq_filter G hP lookup hlookup (sphericalKernel c r)]
  simp [sphericalKernel_isInside]

/-- Exactness of Algorithm 1 for open spherical queries `{p | dist p c < r}` (`main.tex:360`). -/
theorem kernelSearch_openSpherical_eq (G : GridSpec d) {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin d)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kernelSearch G lookup (openSphericalKernel c r) =
      @Finset.filter _ (fun p : EuclideanSpace ℝ (Fin d) ↦ dist p c < r)
        (Classical.decPred _) P := by
  classical
  ext p
  rw [kernelSearch_eq_filter G hP lookup hlookup (openSphericalKernel c r)]
  simp [openSphericalKernel_isInside]

/-- Exactness of Algorithm 1 for cubic (`L_∞`) queries (`main.tex:361, 623`). -/
theorem kernelSearch_cubic_eq (G : GridSpec d) {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin d)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kernelSearch G lookup (cubicKernel c r) =
      @Finset.filter _ (fun p : EuclideanSpace ℝ (Fin d) ↦ ∀ a : Fin d, |p a - c a| ≤ r)
        (Classical.decPred _) P := by
  classical
  ext p
  rw [kernelSearch_eq_filter G hP lookup hlookup (cubicKernel c r)]
  simp [cubicKernel_isInside]

/-- Exactness of Algorithm 1 for `L_1` queries (`main.tex:361`). -/
theorem kernelSearch_l1_eq (G : GridSpec d) {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ p ∈ P, G.InGrid p)
    (lookup : VoxelCoord G → Finset (EuclideanSpace ℝ (Fin d)))
    (hlookup : ∀ idx : VoxelCoord G, lookup idx = G.voxelPoints P idx)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    kernelSearch G lookup (l1Kernel c r) =
      @Finset.filter _ (fun p : EuclideanSpace ℝ (Fin d) ↦ ∑ a : Fin d, |p a - c a| ≤ r)
        (Classical.decPred _) P := by
  classical
  ext p
  rw [kernelSearch_eq_filter G hP lookup hlookup (l1Kernel c r)]
  simp [l1Kernel_isInside]

end Algorithm1

/-! ### Flavor-Specific Entry Points and Representation Invariance -/

/-- Algorithm 1 executed on a 3D dense Cheesemap. -/
noncomputable def DenseCheesemap3D.kernelSearch {G : GridSpec 3} (M : DenseCheesemap3D G)
    (K : SearchKernel 3) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Papers.arxiv_2502_11602.kernelSearch G M.lookup K

/-- Algorithm 1 executed on a 3D sparse Cheesemap (only existing hash-map voxels contribute). -/
noncomputable def SparseCheesemap3D.kernelSearch {G : GridSpec 3} (M : SparseCheesemap3D G)
    (K : SearchKernel 3) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Papers.arxiv_2502_11602.kernelSearch G M.lookup K

/-- Algorithm 1 executed on a 3D mixed Cheesemap. -/
noncomputable def MixedCheesemap3D.kernelSearch {G : GridSpec 3} (M : MixedCheesemap3D G)
    (K : SearchKernel 3) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Papers.arxiv_2502_11602.kernelSearch G M.lookup K

/-- Exactness of Algorithm 1 on `DenseCheesemap3D.ofPointCloud`. -/
theorem dense_kernelSearch_eq_filter (G : GridSpec 3) {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ p ∈ P, G.InGrid p) (K : SearchKernel 3) :
    (DenseCheesemap3D.ofPointCloud G P).kernelSearch K =
      @Finset.filter _ K.isInside (Classical.decPred _) P :=
  kernelSearch_eq_filter G hP _ (DenseCheesemap3D.lookup_ofPointCloud G P) K

/-- Exactness of Algorithm 1 on `SparseCheesemap3D.ofPointCloud`. -/
theorem sparse_kernelSearch_eq_filter (G : GridSpec 3) {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ p ∈ P, G.InGrid p) (K : SearchKernel 3) :
    (SparseCheesemap3D.ofPointCloud G P).kernelSearch K =
      @Finset.filter _ K.isInside (Classical.decPred _) P :=
  kernelSearch_eq_filter G hP _ (SparseCheesemap3D.lookup_ofPointCloud G P) K

/-- Exactness of Algorithm 1 on `MixedCheesemap3D.ofPointCloud`. -/
theorem mixed_kernelSearch_eq_filter (G : GridSpec 3) {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ p ∈ P, G.InGrid p) (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (K : SearchKernel 3) :
    (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).kernelSearch K =
      @Finset.filter _ K.isInside (Classical.decPred _) P :=
  kernelSearch_eq_filter G hP _ (MixedCheesemap3D.lookup_ofPointCloud G P τ hτ₀ hτ₁) K

/-- Sparse and Dense 3D Cheesemaps return identical results for every kernel search. -/
theorem sparse_kernelSearch_eq_dense (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (K : SearchKernel 3) :
    (SparseCheesemap3D.ofPointCloud G P).kernelSearch K =
      (DenseCheesemap3D.ofPointCloud G P).kernelSearch K := by
  unfold SparseCheesemap3D.kernelSearch DenseCheesemap3D.kernelSearch kernelSearch
  congr 1
  funext idx
  rw [sparse_lookup_eq_dense_lookup]

/-- Mixed and Dense 3D Cheesemaps return identical results for every kernel search. -/
theorem mixed_kernelSearch_eq_dense (G : GridSpec 3) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (τ : ℝ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (K : SearchKernel 3) :
    (MixedCheesemap3D.ofPointCloud G P τ hτ₀ hτ₁).kernelSearch K =
      (DenseCheesemap3D.ofPointCloud G P).kernelSearch K := by
  unfold MixedCheesemap3D.kernelSearch DenseCheesemap3D.kernelSearch kernelSearch
  congr 1
  funext idx
  rw [mixed_lookup_eq_dense_lookup]

end Papers.arxiv_2502_11602
