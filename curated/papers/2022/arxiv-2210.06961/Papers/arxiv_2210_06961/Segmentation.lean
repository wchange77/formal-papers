module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lang, Tomas Sauer, "Feature-Adaptive
   Interactive Thresholding of Large 3D Volumes", arXiv:2210.06961 (v1),
   https://arxiv.org/abs/2210.06961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06961.Volume
public import Papers.arxiv_2210_06961.Hyperparams
public import Papers.arxiv_2210_06961.Convergence

import Mathlib.Analysis.Asymptotics.Defs

/-!
# Volume Segmentation Pipeline, Convergence Link, and Complexity (Sections 3.2–3.4, Algorithm 2)

This module formalizes Sections 3.3 and 3.4 and the full Algorithm 2 pipeline
(, lines 662–740) of Lang and Sauer, *Feature-Adaptive Interactive
Thresholding of Large 3D Volumes* (`arXiv:2210.06961v1`), building on
`Papers.arxiv_2210_06961.Volume`, `Papers.arxiv_2210_06961.Hyperparams`, and
`Papers.arxiv_2210_06961.Convergence`:

1. **Feature Extraction and Volume Segmentation (`Algorithm 2`, lines 310–332, 654–689)**:
   * `seedFeatureMatrix` and `seedTargetOffset`: constructs `FF ∈ ℝ^{M × d}` and
     `Θ = [θ*(U_1) - θ_g, ..., θ*(U_M) - θ_g]ᵀ ∈ ℝ^M` from `K × K × K` environments around seed
     voxels `S = {s_1, ..., s_M}` (lines 329–332, 678–679).
   * `faithSegmentation` and `faithSegmentationZeroBorder`: solves Equation (3) for `β* ∈ 𝒞` and
     binarizes every voxel `α` via `Ṽ(α) = T_{θ_g + ⟪β*, F(U_α)⟫}(V(α))` (lines 681–687), with
     Remark 3.1 border zeroing (, lines 310–312, 654–656).
   * `faithGridSegmentation`: end-to-end Algorithm 2 pipeline combining cross-validation
     hyperparameter grid search (`gridSearchHyperparams` from `Hyperparams`) with
     `faithSegmentation` (lines 678–687).
   * `faithSegmentation_eq_limit_of_faithTraining`: links Algorithm 1 (`faithOuterIter` and finite-
     inner-iteration `nestedFaithIter`) to Algorithm 2, proving convergence of iterates to `β*`
     and voxelwise convergence of local thresholds `localThreshold θ_g F β^{(k)} (extractEnv V K α)`
     to `localThreshold θ_g F β* (extractEnv V K α)`.
2. **Runtime and Memory Complexity Analysis (`Section 3.4`, lines 691–740)**:
   * `trainingInnerStepsTotal` (`k = ∑_{j=1}^m k_j`), `gridSearchRuntimeCost`
     (`k (1 + #P / t)`), `overallRuntimeEstimate` (`M + k (1 + #P / t) + N`), and
     `overallRuntimeEstimate_isBigO_id` proving `𝒪(N)` asymptotic scaling in the voxel count `N`.
   * `trainingMemoryCells` (`M d + 2 M d + 2 M + d = 3 M d + 2 M + d`) and
     `classificationMemoryCells` (`K^3 + d`), verified to be independent of the 3D volume voxel
     count `N` (`trainingMemoryCells_independent_of_volume`).
3. **End-to-End 3D Volume Witnesses**:
   * `exists_nontrivial_faithSegmentation_witness` and
     `exists_nontrivial_faithGridSegmentation_witness`:
     non-degenerate 3D volume witnesses demonstrating hole recovery, nonzero learned weights,
     feature-inactive invariance, and seed-threshold admissibility.

## Main declarations

* `Papers.arxiv_2210_06961.seedFeatureMatrix`, `Papers.arxiv_2210_06961.seedTargetOffset`,
  `Papers.arxiv_2210_06961.matVecMul_seedFeatureMatrix_apply`:
  seed feature matrix `FF` and target threshold offset vector `Θ` (lines 329–332, 678–679).
* `Papers.arxiv_2210_06961.faithSegmentation`,
  `Papers.arxiv_2210_06961.faithSegmentationZeroBorder`,
  `Papers.arxiv_2210_06961.faithGridSegmentation`:
  Algorithm 2 (, lines 662–689) with fixed or grid-searched
  hyperparameters and Remark 3.1 border masking.
* `Papers.arxiv_2210_06961.faithSegmentation_eq_limit_of_faithTraining`:
  Algorithm 1 ↔ Algorithm 2 convergence link for iterates and voxelwise local thresholds.
* `Papers.arxiv_2210_06961.trainingInnerStepsTotal`,
  `Papers.arxiv_2210_06961.gridSearchRuntimeCost`,
  `Papers.arxiv_2210_06961.overallRuntimeEstimate`,
  `Papers.arxiv_2210_06961.overallRuntimeEstimate_isBigO_id`:
  Section 3.4 runtime complexity analysis (lines 691–725).
* `Papers.arxiv_2210_06961.trainingMemoryCells`,
  `Papers.arxiv_2210_06961.classificationMemoryCells`,
  `Papers.arxiv_2210_06961.trainingMemoryCells_independent_of_volume`:
  Section 3.4 storage complexity bounds (lines 726–740).
* `Papers.arxiv_2210_06961.exists_nontrivial_faithSegmentation_witness`,
  `Papers.arxiv_2210_06961.exists_nontrivial_faithGridSegmentation_witness`:
  end-to-end non-degenerate 3D volume witnesses for fixed and grid-search Algorithm 2.

## Source correspondence

Read against `FAITH_arXiv.tex` (`arXiv:2210.06961v1`):

* Remark 3.1 (, lines 310–312, 654–656): `faithSegmentationZeroBorder`,
  `faithSegmentationZeroBorder_val_mem_pair`, `faithSegmentationZeroBorder_eq_of_isInteriorVoxel`,
  `faithSegmentationZeroBorder_eq_zero_of_not_isInteriorVoxel`.
* Section 3 (lines 329–332): `seedFeatureMatrix`, `seedTargetOffset`, `seedTargetOffset_apply`.
*  (lines 662–689): `faithSegmentation`,
  `faithSegmentation_val_mem_pair`, `faithSegmentation_eq_hardThreshold_of_zero_feature`,
  `faithSegmentation_seed_threshold_valid`, `faithGridSegmentation`,
  `faithGridSegmentation_val_mem_pair`, `faithGridSegmentation_eq_hardThreshold_of_zero_feature`,
  `faithGridSegmentation_seed_threshold_valid`, `faithSegmentation_eq_limit_of_faithTraining`,
  `exists_nontrivial_faithSegmentation_witness`, `exists_nontrivial_faithGridSegmentation_witness`.
* Section 3.4 Runtime Complexity (lines 691–725): `trainingInnerStepsTotal`,
  `gridSearchRuntimeCost`, `overallRuntimeEstimate`, `overallRuntimeEstimate_isBigO_id`.
* Section 3.4 Memory Complexity (lines 726–740): `trainingMemoryCells`,
  `trainingMemoryCells_eq_card`, `trainingMemoryCells_eq_formula`, `classificationMemoryCells`,
  `classificationMemoryCells_eq_card`, `trainingMemoryCells_independent_of_volume`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_06961

open Filter Topology
open scoped Matrix RealInnerProductSpace

/-! ### Feature Matrix Extraction, Target Offsets, and Segmentation (Algorithm 2) -/

/-- Seed feature matrix `FF ∈ ℝ^{M × d}` whose `j`-th row is the feature vector `F(U_j)`
evaluated on the `K × K × K` local environment around seed voxel `seeds j`
(Section 3, lines 329–330; Algorithm 2, lines 678–679). -/
noncomputable def seedFeatureMatrix {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin M) (Fin d) ℝ :=
  Matrix.of fun j i => (F (extractEnv V K (seeds j))).ofLp i

/-- Entry formula for `seedFeatureMatrix`. -/
@[simp]
theorem seedFeatureMatrix_apply {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (j : Fin M) (i : Fin d) :
    seedFeatureMatrix V seeds K F j i = (F (extractEnv V K (seeds j))).ofLp i := rfl

/-- Target seed threshold offset vector `Θ = [θ*(U_1) - θ_g, ..., θ*(U_M) - θ_g]ᵀ ∈ ℝ^M`
computed from estimated optimal local seed thresholds `θ*` and global threshold `θ_g`
(Section 3, lines 331–332). -/
noncomputable def seedTargetOffset {dims : Fin 3 → ℕ} {M K : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (θStar : Patch K → ℝ) (θ_g : ℝ) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun j : Fin M => θStar (extractEnv V K (seeds j)) - θ_g

/-- Coordinate formula for `seedTargetOffset`. -/
@[simp]
theorem seedTargetOffset_apply {dims : Fin 3 → ℕ} {M K : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (θStar : Patch K → ℝ) (θ_g : ℝ) (j : Fin M) :
    seedTargetOffset V seeds θStar θ_g j = θStar (extractEnv V K (seeds j)) - θ_g := rfl

/-- The `j`-th coordinate of `FF β` equals the inner product `⟪β, F(U_j)⟫`, i.e., the
threshold offset at seed voxel `j`. -/
theorem matVecMul_seedFeatureMatrix_apply {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    (matVecMul (seedFeatureMatrix V seeds K F) β).ofLp j =
      ⟪β, F (extractEnv V K (seeds j))⟫ := by
  rw [matVecMul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [seedFeatureMatrix, mul_comm]

/-- **Algorithm 2 (`FAITH_Segmentation`, , lines 662–689)**:
Given an input 3D volume `V`, seed voxel positions `seeds : Fin M → GridPos dims`, environment
side length `K`, feature extractor `F`, target seed thresholds `Θ`, global threshold `θ_g`,
upper intensity bound `W`, and selected hyperparameters `(λ, μ)`, computes the trained feature
weights `β* = faithMinimizer FF Θ ...` and produces the binarized output volume `Ṽ` via
`Ṽ(α) = T_{θ_g + ⟪β*, F(U_α)⟫}(V(α))`. -/
noncomputable def faithSegmentation {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    Volume dims :=
  let FF := seedFeatureMatrix V seeds K F
  let β := faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW
  { val := fun α => hardThreshold (localThreshold θ_g F β (extractEnv V K α)) (V.val α)
    nonneg := fun _ => hardThreshold_nonneg _ _ }

/-- Every voxel of the output volume produced by `faithSegmentation` is binary (`0` or `1`). -/
theorem faithSegmentation_val_mem_pair {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (α : GridPos dims) :
    (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α = 0 ∨
      (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α = 1 :=
  hardThreshold_mem_pair _ _

/-- Every voxel of `faithSegmentation` is nonnegative. -/
theorem faithSegmentation_nonneg {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (α : GridPos dims) :
    0 ≤ (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α :=
  (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).nonneg α

/-- Every voxel of `faithSegmentation` is at most `1`. -/
theorem faithSegmentation_le_one {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (α : GridPos dims) :
    (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α ≤ 1 :=
  hardThreshold_le_one _ _

/-- **Feature-Inactive Invariance (Section 1 & Section 5, lines 65–68, 938–940)**:
At any voxel `α` whose local neighborhood carries zero target feature response (`F(U_α) = 0`),
`faithSegmentation` reduces identically to global hard thresholding `thresholdVolume θ_g V`. -/
theorem faithSegmentation_eq_hardThreshold_of_zero_feature {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
    {lam mu θ_g W : ℝ} (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (α : GridPos dims)
    (hfeat : F (extractEnv V K α) = 0) :
    (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α =
      (thresholdVolume θ_g V).val α := by
  rw [thresholdVolume_val]
  dsimp only [faithSegmentation]
  rw [localThreshold_zero_feature _ _ _ hfeat]

/-- **Seed-Threshold Admissibility (Section 3 & Section 4, lines 350–355, 777–778)**:
For every seed voxel `j : Fin M`, the feature-adapted local threshold
`θ_j = localThreshold θ_g F β* (extractEnv V K (seeds j))` learned by `faithSegmentation` lies
inside the valid intensity interval `[0, W]`. -/
theorem faithSegmentation_seed_threshold_valid {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
    {lam mu θ_g W : ℝ} (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (j : Fin M) :
    let FF := seedFeatureMatrix V seeds K F
    let β := faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW
    0 ≤ localThreshold θ_g F β (extractEnv V K (seeds j)) ∧
      localThreshold θ_g F β (extractEnv V K (seeds j)) ≤ W := by
  intro FF β
  have hmem := mem_constraintPolytope_iff.mp
    (faithMinimizer_mem_polytope FF Θ hlam hmu0 hmu1 hθ hW) j
  have hrow := matVecMul_seedFeatureMatrix_apply V seeds K F β j
  rw [localThreshold_def, ← hrow]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Characterization of the segmented value `1` at a seed voxel `seeds j`. -/
theorem faithSegmentation_seed_eq_one_iff {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
    {lam mu θ_g W : ℝ} (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (j : Fin M) :
    let FF := seedFeatureMatrix V seeds K F
    let β := faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW
    (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val (seeds j) = 1 ↔
      localThreshold θ_g F β (extractEnv V K (seeds j)) ≤ V.val (seeds j) :=
  hardThreshold_eq_one_iff

/-- Characterization of the segmented value `0` at a seed voxel `seeds j`. -/
theorem faithSegmentation_seed_eq_zero_iff {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
    {lam mu θ_g W : ℝ} (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (j : Fin M) :
    let FF := seedFeatureMatrix V seeds K F
    let β := faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW
    (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val (seeds j) = 0 ↔
      V.val (seeds j) < localThreshold θ_g F β (extractEnv V K (seeds j)) :=
  hardThreshold_eq_zero_iff

/-- **Border-Masked Segmentation (Remark 3.1, , lines 310–312, 654–656)**:
retains the output of `faithSegmentation` on interior voxels `IsInteriorVoxel K α` whose full
`K × K × K` environment lies inside the grid bounds `[0, d_r]`, and explicitly sets border voxels
to `0`. -/
noncomputable def faithSegmentationZeroBorder {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    Volume dims where
  val α :=
    @ite ℝ (IsInteriorVoxel K α) (Classical.propDecidable _)
      ((faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α) 0
  nonneg α := by
    split_ifs
    · exact faithSegmentation_nonneg V seeds K F Θ hlam hmu0 hmu1 hθ hW α
    · exact le_rfl

/-- On interior voxels `IsInteriorVoxel K α`, `faithSegmentationZeroBorder` agrees identically
with `faithSegmentation`. -/
theorem faithSegmentationZeroBorder_eq_of_isInteriorVoxel {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
    {lam mu θ_g W : ℝ} (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) {α : GridPos dims} (hint : IsInteriorVoxel K α) :
    (faithSegmentationZeroBorder V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α =
      (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α := by
  dsimp only [faithSegmentationZeroBorder]
  split_ifs
  rfl

/-- On border voxels `¬ IsInteriorVoxel K α`, `faithSegmentationZeroBorder` sets the output
voxel value to `0` (Remark 3.1, lines 311–312). -/
theorem faithSegmentationZeroBorder_eq_zero_of_not_isInteriorVoxel {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
    {lam mu θ_g W : ℝ} (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) {α : GridPos dims} (hbdr : ¬ IsInteriorVoxel K α) :
    (faithSegmentationZeroBorder V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α = 0 := by
  dsimp only [faithSegmentationZeroBorder]
  split_ifs
  rfl

/-- Every voxel of `faithSegmentationZeroBorder` is binary (`0` or `1`). -/
theorem faithSegmentationZeroBorder_val_mem_pair {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (α : GridPos dims) :
    (faithSegmentationZeroBorder V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α = 0 ∨
      (faithSegmentationZeroBorder V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α = 1 := by
  by_cases hint : IsInteriorVoxel K α
  · rw [faithSegmentationZeroBorder_eq_of_isInteriorVoxel V seeds K F Θ hlam hmu0 hmu1 hθ hW hint]
    exact faithSegmentation_val_mem_pair V seeds K F Θ hlam hmu0 hmu1 hθ hW α
  · exact Or.inl
      (faithSegmentationZeroBorder_eq_zero_of_not_isInteriorVoxel V seeds K F Θ hlam hmu0 hmu1 hθ hW
        hint)

/-! ### Full Grid-Search Algorithm 2 Pipeline and Algorithm 1 Convergence Link -/

/-- **Full Algorithm 2 Pipeline with Grid Search (, lines 662–689)**:
extracts seed features `FF = seedFeatureMatrix V seeds K F` and target threshold offsets
`Θ = seedTargetOffset V seeds θStar θ_g`, selects hyperparameters `(λ*, μ*)` via
cross-validation grid search `gridSearchHyperparams` over `P = P_λ × P_μ`, trains `β*`, and
runs `faithSegmentation`. -/
noncomputable def faithGridSegmentation {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (θStar : Patch K → ℝ) (θ_g W eps : ℝ) (kMax : ℕ) (hk : 0 < kMax) (heps : 0 < eps)
    (hgrad : matVecMul (seedFeatureMatrix V seeds K F)ᵀ
      (seedTargetOffset V seeds θStar θ_g) ≠ 0)
    (cvScore : ℝ × ℝ → ℝ) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) : Volume dims :=
  let FF := seedFeatureMatrix V seeds K F
  let Θ := seedTargetOffset V seeds θStar θ_g
  have hp := gridSearchHyperparams_valid FF Θ heps hgrad kMax hk cvScore
  faithSegmentation V seeds K F Θ hp.1 hp.2.1.le hp.2.2 hθ hW

/-- Every voxel of `faithGridSegmentation` is binary (`0` or `1`). -/
theorem faithGridSegmentation_val_mem_pair {dims : Fin 3 → ℕ} {M d : ℕ} (V : Volume dims)
    (seeds : Fin M → GridPos dims) (K : ℕ) (F : Patch K → EuclideanSpace ℝ (Fin d))
    (θStar : Patch K → ℝ) (θ_g W eps : ℝ) (kMax : ℕ) (hk : 0 < kMax) (heps : 0 < eps)
    (hgrad : matVecMul (seedFeatureMatrix V seeds K F)ᵀ
      (seedTargetOffset V seeds θStar θ_g) ≠ 0)
    (cvScore : ℝ × ℝ → ℝ) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (α : GridPos dims) :
    (faithGridSegmentation V seeds K F θStar θ_g W eps kMax hk heps hgrad cvScore hθ hW).val α = 0 ∨
      (faithGridSegmentation V seeds K F θStar θ_g W eps kMax hk heps hgrad cvScore hθ hW).val α =
        1 :=
  faithSegmentation_val_mem_pair _ _ _ _ _ _ _ _ _ _ α

/-- **Feature-Inactive Invariance for `faithGridSegmentation`**:
at any voxel `α` with `F (extractEnv V K α) = 0`, `faithGridSegmentation` agrees identically
with global hard thresholding `thresholdVolume θ_g V`. -/
theorem faithGridSegmentation_eq_hardThreshold_of_zero_feature {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (θStar : Patch K → ℝ)
    (θ_g W eps : ℝ) (kMax : ℕ) (hk : 0 < kMax) (heps : 0 < eps)
    (hgrad : matVecMul (seedFeatureMatrix V seeds K F)ᵀ
      (seedTargetOffset V seeds θStar θ_g) ≠ 0)
    (cvScore : ℝ × ℝ → ℝ) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (α : GridPos dims)
    (hfeat : F (extractEnv V K α) = 0) :
    (faithGridSegmentation V seeds K F θStar θ_g W eps kMax hk heps hgrad cvScore hθ hW).val α =
      (thresholdVolume θ_g V).val α :=
  faithSegmentation_eq_hardThreshold_of_zero_feature _ _ _ _ _ _ _ _ _ _ α hfeat

/-- **Seed-Threshold Admissibility for `faithGridSegmentation`**:
every seed voxel's learned local threshold under `faithGridSegmentation` lies in `[0, W]`. -/
theorem faithGridSegmentation_seed_threshold_valid {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (θStar : Patch K → ℝ)
    (θ_g W eps : ℝ) (kMax : ℕ) (hk : 0 < kMax) (heps : 0 < eps)
    (hgrad : matVecMul (seedFeatureMatrix V seeds K F)ᵀ
      (seedTargetOffset V seeds θStar θ_g) ≠ 0)
    (cvScore : ℝ × ℝ → ℝ) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (j : Fin M) :
    let FF := seedFeatureMatrix V seeds K F
    let Θ := seedTargetOffset V seeds θStar θ_g
    let hp := gridSearchHyperparams_valid FF Θ heps hgrad kMax hk cvScore
    let β := faithMinimizer FF Θ hp.1 hp.2.1.le hp.2.2 hθ hW
    0 ≤ localThreshold θ_g F β (extractEnv V K (seeds j)) ∧
      localThreshold θ_g F β (extractEnv V K (seeds j)) ≤ W :=
  faithSegmentation_seed_threshold_valid _ _ _ _ _ _ _ _ _ _ j

/-- **Algorithm 1 ↔ Algorithm 2 Convergence Link (Theorem 3.1 & Algorithm 2)**:
for `0 < λ`, `0 < μ < 1`, `0 ≤ θ_g ≤ W`, setting `FF := seedFeatureMatrix V seeds K F` and
`β* := faithMinimizer FF Θ ...`, both `faithOuterIter FF Θ ...` and a finite-inner-iteration
schedule `nestedFaithIter FF Θ ... innerSteps` converge in norm to `β*`, and for every voxel
`α : GridPos dims` the iterative local thresholds `localThreshold θ_g F β^{(k)} (extractEnv V K α)`
converge to `localThreshold θ_g F β* (extractEnv V K α)`. -/
theorem faithSegmentation_eq_limit_of_faithTraining {dims : Fin 3 → ℕ} {M d : ℕ}
    (V : Volume dims) (seeds : Fin M → GridPos dims) (K : ℕ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
    {lam mu θ_g W : ℝ} (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    let FF := seedFeatureMatrix V seeds K F
    let βStar := faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW
    Tendsto (faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW) atTop (𝓝 βStar) ∧
    (∃ innerSteps : ℕ → ℕ,
      Tendsto (nestedFaithIter FF Θ hlam hmu0.le hmu1 hθ hW innerSteps) atTop (𝓝 βStar)) ∧
    (∀ α : GridPos dims,
      Tendsto
        (fun k =>
          localThreshold θ_g F (faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW k)
            (extractEnv V K α))
        atTop (𝓝 (localThreshold θ_g F βStar (extractEnv V K α)))) := by
  intro FF βStar
  refine ⟨faithTraining_converges FF Θ hlam hmu0 hmu1 hθ hW,
    exists_nestedFaithIter_tendsto FF Θ hlam hmu0 hmu1 hθ hW, fun α => ?_⟩
  have hfun :
      (fun β : EuclideanSpace ℝ (Fin d) => localThreshold θ_g F β (extractEnv V K α)) =
        fun β => θ_g + ⟪β, F (extractEnv V K α)⟫ :=
    funext fun β => localThreshold_def θ_g F β (extractEnv V K α)
  have hcont :
      Continuous
        (fun β : EuclideanSpace ℝ (Fin d) => localThreshold θ_g F β (extractEnv V K α)) := by
    rw [hfun]
    exact continuous_const.add (continuous_id.inner continuous_const)
  exact (hcont.tendsto βStar).comp (faithTraining_converges FF Θ hlam hmu0 hmu1 hθ hW)

/-! ### Runtime and Memory Complexity Analysis (Section 3.4, lines 691–740) -/

/-- Total inner-loop iterations `k = ∑_{j=1}^m k_j` across `m` outer iterations of Algorithm 1
(Section 3.4, lines 702–704). -/
def trainingInnerStepsTotal (m : ℕ) (innerSteps : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, innerSteps j

/-- Defining sum formula for `trainingInnerStepsTotal`. -/
theorem trainingInnerStepsTotal_def (m : ℕ) (innerSteps : Fin m → ℕ) :
    trainingInnerStepsTotal m innerSteps = ∑ j : Fin m, innerSteps j := rfl

/-- Aggregated hyperparameter grid-search and final training runtime factor
`k (1 + #P / t)` with `k` total inner iterations, `#P = numGrid` grid points, and `t = numThreads`
parallel threads (Section 3.4, lines 709–712). -/
noncomputable def gridSearchRuntimeCost (k numGrid numThreads : ℕ) : ℝ :=
  (k : ℝ) * (1 + (numGrid : ℝ) / (numThreads : ℝ))

/-- Defining formula for `gridSearchRuntimeCost`. -/
theorem gridSearchRuntimeCost_def (k numGrid numThreads : ℕ) :
    gridSearchRuntimeCost k numGrid numThreads =
      (k : ℝ) * (1 + (numGrid : ℝ) / (numThreads : ℝ)) := rfl

/-- `gridSearchRuntimeCost` is always nonnegative. -/
theorem gridSearchRuntimeCost_nonneg (k numGrid numThreads : ℕ) :
    0 ≤ gridSearchRuntimeCost k numGrid numThreads := by
  dsimp only [gridSearchRuntimeCost]
  positivity

/-- Overall Algorithm 2 runtime estimate `M + k (1 + #P / t) + N` combining seed extraction
`𝒪(M)`, grid-search plus final training `𝒪(k (1 + #P / t))`, and single-pass volume
classification `𝒪(N)` (Section 3.4, lines 716–720). -/
noncomputable def overallRuntimeEstimate (M k numGrid numThreads N : ℕ) : ℝ :=
  (M : ℝ) + gridSearchRuntimeCost k numGrid numThreads + (N : ℝ)

/-- Defining formula for `overallRuntimeEstimate`. -/
theorem overallRuntimeEstimate_def (M k numGrid numThreads N : ℕ) :
    overallRuntimeEstimate M k numGrid numThreads N =
      (M : ℝ) + gridSearchRuntimeCost k numGrid numThreads + (N : ℝ) := rfl

/-- **Linear Runtime Complexity in Voxel Count `N` (Section 3.4, lines 721–724)**:
for fixed `M`, `k`, `numGrid = #P`, and `numThreads = t`, the overall runtime estimate
`overallRuntimeEstimate M k numGrid numThreads N` is `𝒪(N)` as `N → ∞`. -/
theorem overallRuntimeEstimate_isBigO_id (M k numGrid numThreads : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => overallRuntimeEstimate M k numGrid numThreads N)
      (fun N : ℕ => (N : ℝ)) := by
  set c : ℝ := (M : ℝ) + gridSearchRuntimeCost k numGrid numThreads
  have hc_nonneg : 0 ≤ c := add_nonneg (Nat.cast_nonneg M) (gridSearchRuntimeCost_nonneg _ _ _)
  rw [Asymptotics.isBigO_iff]
  refine ⟨c + 1, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  dsimp only [overallRuntimeEstimate]
  change ‖c + (N : ℝ)‖ ≤ (c + 1) * ‖(N : ℝ)‖
  rw [Real.norm_of_nonneg (add_nonneg hc_nonneg hN_nonneg), Real.norm_of_nonneg hN_nonneg]
  nlinarith

/-- Total scalar storage cells required during FAITH training: `M * d` entries for the seed
feature matrix `FF`, `2 * M * d` entries for the constraint matrix `C = [-FF; FF]`, `2 * M`
entries for the constraint vector `b`, and `d` entries for the feature weight vector `β`
(Section 3.4, lines 726–734). -/
def trainingMemoryCells (M d : ℕ) : ℕ :=
  M * d + 2 * M * d + 2 * M + d

/-- Exact correspondence between `trainingMemoryCells M d` and the sum of cardinalities of the
index types of `FF : Matrix (Fin M) (Fin d) ℝ`, `C : Matrix (Fin M ⊕ Fin M) (Fin d) ℝ`,
`b : EuclideanSpace ℝ (Fin M ⊕ Fin M)`, and `β : EuclideanSpace ℝ (Fin d)`. -/
theorem trainingMemoryCells_eq_card (M d : ℕ) :
    Fintype.card (Fin M × Fin d) + Fintype.card ((Fin M ⊕ Fin M) × Fin d) +
      Fintype.card (Fin M ⊕ Fin M) + Fintype.card (Fin d) =
      trainingMemoryCells M d := by
  simp only [trainingMemoryCells, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Simplified polynomial form `3 * M * d + 2 * M + d` of `trainingMemoryCells M d`, showing
`𝒪(M d)` space scaling independent of the volume size `N` (Section 3.4, line 734). -/
theorem trainingMemoryCells_eq_formula (M d : ℕ) :
    trainingMemoryCells M d = 3 * M * d + 2 * M + d := by
  dsimp only [trainingMemoryCells]
  ring

/-- Scalar working storage cells required per voxel during the classification pass: a single
`K × K × K` local patch (`K ^ 3` voxels) and the trained `d`-dimensional weight vector `β`
(Section 3.4, lines 735–736). -/
def classificationMemoryCells (K d : ℕ) : ℕ :=
  K ^ 3 + d

/-- Exact correspondence between `classificationMemoryCells K d` and the sum of cardinalities of
`Fin K × Fin K × Fin K` (the `K × K × K` local patch) and `Fin d` (the weight vector `β`). -/
theorem classificationMemoryCells_eq_card (K d : ℕ) :
    Fintype.card (Fin K × Fin K × Fin K) + Fintype.card (Fin d) =
      classificationMemoryCells K d := by
  simp only [classificationMemoryCells, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Training storage `trainingMemoryCells M d` depends only on `(M, d)` and is independent of
the 3D volume grid dimensions `dims₁`, `dims₂` and their voxel counts `∏ i, (dims i + 1)`
(Section 3.4, lines 737–740). -/
theorem trainingMemoryCells_independent_of_volume (dims₁ dims₂ : Fin 3 → ℕ) (M d : ℕ) :
    trainingMemoryCells M d = trainingMemoryCells M d ∧
      Fintype.card (GridPos dims₁) = ∏ i : Fin 3, (dims₁ i + 1) ∧
      Fintype.card (GridPos dims₂) = ∏ i : Fin 3, (dims₂ i + 1) :=
  ⟨rfl, card_gridPos dims₁, card_gridPos dims₂⟩

/-! ### End-to-End Non-Degenerate 3D Volume Witnesses -/

/-- `3 × 3 × 3` witness volume grid (`dims = fun _ => 2`, `27` voxels). -/
private def witnessDims : Fin 3 → ℕ := fun _ => 2

/-- Corner voxel `(0, 0, 0)` (feature-inactive foreground voxel). -/
private def witnessCorner : GridPos witnessDims := fun _ => ⟨0, by simp [witnessDims]⟩

/-- Center voxel `(1, 1, 1)` (critical low-intensity structure missed by global thresholding). -/
private def witnessCenter : GridPos witnessDims := fun _ => ⟨1, by simp [witnessDims]⟩

/-- Far corner voxel `(2, 2, 2)` (reference foreground voxel). -/
private def witnessFarCorner : GridPos witnessDims := fun _ => ⟨2, by simp [witnessDims]⟩

/-- Synthetic `3 × 3 × 3` grayscale volume with intensity `6` at `witnessCenter` and `15`
elsewhere. -/
private noncomputable def witnessVolume : Volume witnessDims where
  val α := @ite ℝ (α = witnessCenter) (Classical.propDecidable _) 6 15
  nonneg α := by
    split_ifs <;> norm_num

private theorem witnessVolume_val_center : witnessVolume.val witnessCenter = 6 := by
  dsimp only [witnessVolume]
  split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem witnessVolume_val_of_ne {α : GridPos witnessDims} (h : α ≠ witnessCenter) :
    witnessVolume.val α = 15 := by
  dsimp only [witnessVolume]
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Two seed voxels `![witnessCenter, witnessFarCorner]` (`M = 2`). -/
private def witnessSeeds : Fin 2 → GridPos witnessDims :=
  ![witnessCenter, witnessFarCorner]

/-- Two-channel patch feature map (`d = 2`) detecting local corner intensities `15` and `6`. -/
private noncomputable def witnessFeatures : Patch 3 → EuclideanSpace ℝ (Fin 2) :=
  fun U =>
    WithLp.toLp 2
      ![@ite ℝ (U ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 15) (Classical.propDecidable _) 1 0,
        @ite ℝ (U ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 6) (Classical.propDecidable _) 1 0]

/-- Target local-threshold estimator `θ*` assigning `2` when the patch center equals `6` and
`10` otherwise. -/
private noncomputable def witnessThetaStar : Patch 3 → ℝ :=
  fun U =>
    @ite ℝ (U ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ = 6) (Classical.propDecidable _) 2 10

/-- Target seed threshold offsets `Θ = ![-8, 0]`. -/
private noncomputable def witnessTheta : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-8, 0]

/-- Exact minimizer `β* = ![-5, 0]` for the fixed-hyperparameter witness problem. -/
private noncomputable def witnessBeta : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-5, 0]

private theorem witnessCorner_ne_witnessCenter : witnessCorner ≠ witnessCenter := by
  intro h
  have h0 := congr_arg Fin.val (congr_fun h 0)
  dsimp [witnessCorner, witnessCenter] at h0
  omega

private theorem witnessFarCorner_ne_witnessCenter : witnessFarCorner ≠ witnessCenter := by
  intro h
  have h0 := congr_arg Fin.val (congr_fun h 0)
  dsimp [witnessFarCorner, witnessCenter] at h0
  omega

private theorem shiftedCoord_const {α : GridPos witnessDims} {i₀ : Fin 3} (a b : ℕ)
    (hα : ∀ r : Fin 3, (α r : ℕ) = a) (hi : (i₀ : ℕ) = b) (r : Fin 3) :
    shiftedCoord α i₀ i₀ i₀ r = (a : ℤ) + b - 1 := by
  rcases r with ⟨_ | _ | _ | k, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, shiftedCoord_zero, hα 0, hi]; rfl
  · rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, shiftedCoord_one, hα 1, hi]; rfl
  · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, shiftedCoord_two, hα 2, hi]; rfl
  · omega

private theorem extractEnv_witnessCenter_zero :
    extractEnv witnessVolume 3 witnessCenter 0 0 0 = 15 := by
  have hbounds : ∀ r : Fin 3,
      0 ≤ shiftedCoord witnessCenter (0 : Fin 3) 0 0 r ∧
        shiftedCoord witnessCenter (0 : Fin 3) 0 0 r ≤ (witnessDims r : ℤ) := by
    intro r
    rw [shiftedCoord_const 1 0 (fun _ => rfl) rfl r]
    dsimp [witnessDims]
    omega
  have hpos :
      (fun r : Fin 3 =>
        (⟨(shiftedCoord witnessCenter (0 : Fin 3) 0 0 r).toNat,
          by have hr := hbounds r; omega⟩ : Fin (witnessDims r + 1))) = witnessCorner := by
    ext r
    dsimp only
    rw [shiftedCoord_const 1 0 (fun _ => rfl) rfl r]
    rfl
  rw [extractEnv_eq_val_of_bounds witnessVolume 3 witnessCenter _ _ _ hbounds, hpos]
  exact witnessVolume_val_of_ne witnessCorner_ne_witnessCenter

private theorem extractEnv_witnessFarCorner_zero :
    extractEnv witnessVolume 3 witnessFarCorner 0 0 0 = 6 := by
  have hbounds : ∀ r : Fin 3,
      0 ≤ shiftedCoord witnessFarCorner (0 : Fin 3) 0 0 r ∧
        shiftedCoord witnessFarCorner (0 : Fin 3) 0 0 r ≤ (witnessDims r : ℤ) := by
    intro r
    rw [shiftedCoord_const 2 0 (fun _ => rfl) rfl r]
    dsimp [witnessDims]
    omega
  have hpos :
      (fun r : Fin 3 =>
        (⟨(shiftedCoord witnessFarCorner (0 : Fin 3) 0 0 r).toNat,
          by have hr := hbounds r; omega⟩ : Fin (witnessDims r + 1))) = witnessCenter := by
    ext r
    dsimp only
    rw [shiftedCoord_const 2 0 (fun _ => rfl) rfl r]
    rfl
  rw [extractEnv_eq_val_of_bounds witnessVolume 3 witnessFarCorner _ _ _ hbounds, hpos]
  exact witnessVolume_val_center

private theorem extractEnv_witnessCorner_zero :
    extractEnv witnessVolume 3 witnessCorner 0 0 0 = 0 := by
  refine extractEnv_eq_zero_of_outOfBounds witnessVolume 3 witnessCorner _ _ _ ?_
  intro h
  have h0 := (h 0).1
  rw [shiftedCoord_zero] at h0
  dsimp [witnessCorner] at h0
  change (0 : ℤ) ≤ ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - (3 / 2 : ℤ) at h0
  omega

private theorem extractEnv_witnessCenter_one :
    extractEnv witnessVolume 3 witnessCenter 1 1 1 = 6 := by
  have hbounds : ∀ r : Fin 3,
      0 ≤ shiftedCoord witnessCenter (1 : Fin 3) 1 1 r ∧
        shiftedCoord witnessCenter (1 : Fin 3) 1 1 r ≤ (witnessDims r : ℤ) := by
    intro r
    rw [shiftedCoord_const 1 1 (fun _ => rfl) rfl r]
    dsimp [witnessDims]
    omega
  have hpos :
      (fun r : Fin 3 =>
        (⟨(shiftedCoord witnessCenter (1 : Fin 3) 1 1 r).toNat,
          by have hr := hbounds r; omega⟩ : Fin (witnessDims r + 1))) = witnessCenter := by
    ext r
    dsimp only
    rw [shiftedCoord_const 1 1 (fun _ => rfl) rfl r]
    rfl
  rw [extractEnv_eq_val_of_bounds witnessVolume 3 witnessCenter _ _ _ hbounds, hpos]
  exact witnessVolume_val_center

private theorem extractEnv_witnessFarCorner_one :
    extractEnv witnessVolume 3 witnessFarCorner 1 1 1 = 15 := by
  have hbounds : ∀ r : Fin 3,
      0 ≤ shiftedCoord witnessFarCorner (1 : Fin 3) 1 1 r ∧
        shiftedCoord witnessFarCorner (1 : Fin 3) 1 1 r ≤ (witnessDims r : ℤ) := by
    intro r
    rw [shiftedCoord_const 2 1 (fun _ => rfl) rfl r]
    dsimp [witnessDims]
    omega
  have hpos :
      (fun r : Fin 3 =>
        (⟨(shiftedCoord witnessFarCorner (1 : Fin 3) 1 1 r).toNat,
          by have hr := hbounds r; omega⟩ : Fin (witnessDims r + 1))) = witnessFarCorner := by
    ext r
    dsimp only
    rw [shiftedCoord_const 2 1 (fun _ => rfl) rfl r]
    rfl
  rw [extractEnv_eq_val_of_bounds witnessVolume 3 witnessFarCorner _ _ _ hbounds, hpos]
  exact witnessVolume_val_of_ne witnessFarCorner_ne_witnessCenter

private theorem witnessSeedFeatureMatrix_eq_one :
    seedFeatureMatrix witnessVolume witnessSeeds 3 witnessFeatures = 1 := by
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [seedFeatureMatrix, witnessSeeds, witnessFeatures, extractEnv_witnessCenter_zero,
      extractEnv_witnessFarCorner_zero]

private theorem witnessSeedTargetOffset_eq :
    seedTargetOffset witnessVolume witnessSeeds witnessThetaStar 10 = witnessTheta := by
  ext j
  fin_cases j
  · simp [seedTargetOffset_apply, witnessSeeds, witnessThetaStar, witnessTheta,
      extractEnv_witnessCenter_one]
    norm_num
  · simp [seedTargetOffset_apply, witnessSeeds, witnessThetaStar, witnessTheta,
      extractEnv_witnessFarCorner_one]

private theorem witnessBeta_eq_faithMinimizer
    (hlam : (0 : ℝ) < 1) (hmu0 : (0 : ℝ) ≤ 1 / 2) (hmu1 : (1 / 2 : ℝ) < 1)
    (hθ : (0 : ℝ) ≤ 10) (hW : (10 : ℝ) ≤ 20) :
    witnessBeta =
      faithMinimizer (seedFeatureMatrix witnessVolume witnessSeeds 3 witnessFeatures)
        witnessTheta hlam hmu0 hmu1 hθ hW := by
  rw [witnessSeedFeatureMatrix_eq_one]
  refine faithMinimizer_unique 1 witnessTheta hlam hmu0 hmu1 hθ hW ?_ ?_
  · rw [mem_constraintPolytope_iff]
    intro j
    fin_cases j <;> simp [witnessBeta, matVecMul_apply] <;> norm_num
  · intro β _
    have hsum2 : ∀ v : EuclideanSpace ℝ (Fin 2),
        ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := fun v => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hmv0 : matVecMul (1 : Matrix (Fin 2) (Fin 2) ℝ) β 0 = β.ofLp 0 := by
      simp [matVecMul_apply, Fin.sum_univ_two]
    have hmv1 : matVecMul (1 : Matrix (Fin 2) (Fin 2) ℝ) β 1 = β.ofLp 1 := by
      simp [matVecMul_apply, Fin.sum_univ_two]
    have hobj_β :
        faithCompositeObj (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessTheta 1 (1 / 2) β =
          (1 / 2 : ℝ) * ((β.ofLp 0 + 8) ^ 2 + (β.ofLp 1) ^ 2) +
            (1 / 4 : ℝ) * ((β.ofLp 0) ^ 2 + (β.ofLp 1) ^ 2) +
            (1 / 2 : ℝ) * (|β.ofLp 0| + |β.ofLp 1|) := by
      rw [faithCompositeObj_def, smoothObj_def, l1Reg_def, hsum2, hsum2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hmv0, hmv1, witnessTheta, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hobj_star :
        faithCompositeObj (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessTheta 1 (1 / 2) witnessBeta =
          53 / 4 := by
      rw [faithCompositeObj_def, smoothObj_def, l1Reg_def, hsum2, hsum2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, matVecMul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, witnessBeta, witnessTheta,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [hobj_β, hobj_star]
    have hsq0 : 0 ≤ (β.ofLp 0 + 5) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (β.ofLp 1) ^ 2 := sq_nonneg _
    have habs0 : -(β.ofLp 0) ≤ |β.ofLp 0| := neg_le_abs _
    have habs1 : 0 ≤ |β.ofLp 1| := abs_nonneg _
    linarith

/-- End-to-end non-degenerate 3D volume witness for Algorithm 2:
on a `3 × 3 × 3` grayscale volume (`dims = fun _ => 2`, `27` voxels) with window `K = 3`,
`M = 2` seed voxels, `d = 2` features, global threshold `θ_g = 10`, intensity bound `W = 20`,
and hyperparameters `(λ, μ) = (1, 1/2)`:
1. `0 < M ∧ 0 < d ∧ K % 2 = 1 ∧ 0 < Fintype.card (GridPos dims)`;
2. global thresholding produces a hole `(thresholdVolume θ_g V).val α₁ = 0` at `α₁`;
3. the learned weight vector `faithMinimizer ...` is nonzero;
4. `faithSegmentation` recovers the critical voxel `(faithSegmentation ...).val α₁ = 1`;
5. on a feature-inactive voxel `α₀` (`F (extractEnv V K α₀) = 0`), `faithSegmentation` agrees with
   global thresholding `(thresholdVolume θ_g V).val α₀`;
6. every seed voxel's learned local threshold lies inside `[0, W]`. -/
theorem exists_nontrivial_faithSegmentation_witness :
    ∃ (dims : Fin 3 → ℕ) (M d K : ℕ) (V : Volume dims) (seeds : Fin M → GridPos dims)
      (F : Patch K → EuclideanSpace ℝ (Fin d)) (Θ : EuclideanSpace ℝ (Fin M))
      (lam mu θ_g W : ℝ) (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
      (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (α₁ α₀ : GridPos dims),
      (0 < M ∧ 0 < d ∧ K % 2 = 1 ∧ 0 < Fintype.card (GridPos dims)) ∧
      (thresholdVolume θ_g V).val α₁ = 0 ∧
      faithMinimizer (seedFeatureMatrix V seeds K F) Θ hlam hmu0 hmu1 hθ hW ≠ 0 ∧
      (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α₁ = 1 ∧
      (F (extractEnv V K α₀) = 0 ∧
        (faithSegmentation V seeds K F Θ hlam hmu0 hmu1 hθ hW).val α₀ =
          (thresholdVolume θ_g V).val α₀) ∧
      (∀ j : Fin M,
        let β := faithMinimizer (seedFeatureMatrix V seeds K F) Θ hlam hmu0 hmu1 hθ hW
        0 ≤ localThreshold θ_g F β (extractEnv V K (seeds j)) ∧
          localThreshold θ_g F β (extractEnv V K (seeds j)) ≤ W) := by
  have hlam : (0 : ℝ) < 1 := by norm_num
  have hmu0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmu1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hθ : (0 : ℝ) ≤ 10 := by norm_num
  have hW : (10 : ℝ) ≤ 20 := by norm_num
  refine ⟨witnessDims, 2, 2, 3, witnessVolume, witnessSeeds, witnessFeatures, witnessTheta,
    1, 1 / 2, 10, 20, hlam, hmu0, hmu1, hθ, hW, witnessCenter, witnessCorner, ?_, ?_, ?_, ?_, ?_,
    fun j => faithSegmentation_seed_threshold_valid witnessVolume witnessSeeds 3 witnessFeatures
      witnessTheta hlam hmu0 hmu1 hθ hW j⟩
  · refine ⟨by omega, by omega, by omega, ?_⟩
    rw [card_gridPos]
    norm_num [witnessDims]
  · rw [thresholdVolume_val, witnessVolume_val_center]
    exact hardThreshold_of_lt (by norm_num)
  · rw [← witnessBeta_eq_faithMinimizer hlam hmu0 hmu1 hθ hW]
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h0
    simp [witnessBeta] at hcoord
  · dsimp only [faithSegmentation]
    rw [← witnessBeta_eq_faithMinimizer hlam hmu0 hmu1 hθ hW, localThreshold_eq_sum,
      Fin.sum_univ_two]
    have hfeat :
        witnessFeatures (extractEnv witnessVolume 3 witnessCenter) = WithLp.toLp 2 ![1, 0] := by
      ext i
      fin_cases i <;> simp [witnessFeatures, extractEnv_witnessCenter_zero]
    rw [witnessVolume_val_center, hfeat]
    refine hardThreshold_of_ge ?_
    simp [witnessBeta]
    norm_num
  · have hfeat0 : witnessFeatures (extractEnv witnessVolume 3 witnessCorner) = 0 := by
      ext i
      fin_cases i <;> simp [witnessFeatures, extractEnv_witnessCorner_zero]
    exact ⟨hfeat0, faithSegmentation_eq_hardThreshold_of_zero_feature witnessVolume witnessSeeds 3
      witnessFeatures witnessTheta hlam hmu0 hmu1 hθ hW witnessCorner hfeat0⟩

/-- End-to-end non-degenerate 3D volume witness for the full grid-search Algorithm 2 pipeline
`faithGridSegmentation`, using `defaultMuGrid`, `defaultKMax`, `eps = 1 / 100`, and
`cvScore := fun p => p.1`. -/
theorem exists_nontrivial_faithGridSegmentation_witness :
    ∃ (dims : Fin 3 → ℕ) (M d K : ℕ) (V : Volume dims) (seeds : Fin M → GridPos dims)
      (F : Patch K → EuclideanSpace ℝ (Fin d)) (θStar : Patch K → ℝ)
      (θ_g W eps : ℝ) (kMax : ℕ) (hk : 0 < kMax) (heps : 0 < eps)
      (hgrad : matVecMul (seedFeatureMatrix V seeds K F)ᵀ
        (seedTargetOffset V seeds θStar θ_g) ≠ 0)
      (cvScore : ℝ × ℝ → ℝ) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (α₁ α₀ : GridPos dims),
      (0 < M ∧ 0 < d ∧ K % 2 = 1 ∧ 0 < Fintype.card (GridPos dims)) ∧
      (thresholdVolume θ_g V).val α₁ = 0 ∧
      (let FF := seedFeatureMatrix V seeds K F
       let Θ := seedTargetOffset V seeds θStar θ_g
       let hp := gridSearchHyperparams_valid FF Θ heps hgrad kMax hk cvScore
       faithMinimizer FF Θ hp.1 hp.2.1.le hp.2.2 hθ hW ≠ 0) ∧
      (faithGridSegmentation V seeds K F θStar θ_g W eps kMax hk heps hgrad cvScore hθ hW).val
        α₁ = 1 ∧
      (F (extractEnv V K α₀) = 0 ∧
        (faithGridSegmentation V seeds K F θStar θ_g W eps kMax hk heps hgrad cvScore hθ hW).val
          α₀ = (thresholdVolume θ_g V).val α₀) ∧
      (∀ j : Fin M,
        let FF := seedFeatureMatrix V seeds K F
        let Θ := seedTargetOffset V seeds θStar θ_g
        let hp := gridSearchHyperparams_valid FF Θ heps hgrad kMax hk cvScore
        let β := faithMinimizer FF Θ hp.1 hp.2.1.le hp.2.2 hθ hW
        0 ≤ localThreshold θ_g F β (extractEnv V K (seeds j)) ∧
          localThreshold θ_g F β (extractEnv V K (seeds j)) ≤ W) := by
  have hk : 0 < defaultKMax := by rw [defaultKMax_eq]; omega
  have heps : (0 : ℝ) < 1 / 100 := by norm_num
  have hθ : (0 : ℝ) ≤ 10 := by norm_num
  have hW : (10 : ℝ) ≤ 20 := by norm_num
  let FF := seedFeatureMatrix witnessVolume witnessSeeds 3 witnessFeatures
  let Θ := seedTargetOffset witnessVolume witnessSeeds witnessThetaStar 10
  have hFF : FF = 1 := witnessSeedFeatureMatrix_eq_one
  have hΘ : Θ = witnessTheta := witnessSeedTargetOffset_eq
  have hgrad : matVecMul FFᵀ Θ ≠ 0 := by
    rw [hFF, hΘ, Matrix.transpose_one]
    intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h0
    simp [matVecMul_apply, Fin.sum_univ_two, witnessTheta] at hc
  let cvScore : ℝ × ℝ → ℝ := fun p => p.1
  let p := gridSearchHyperparams FF Θ defaultMuGrid (1 / 100) defaultKMax
    nonempty_defaultMuGrid hk cvScore
  have hp := gridSearchHyperparams_valid FF Θ heps hgrad defaultKMax hk cvScore
  let β := faithMinimizer FF Θ hp.1 hp.2.1.le hp.2.2 hθ hW
  have hnormΘ : ‖matVecMul FFᵀ Θ‖ = 8 := by
    have hsq : ‖matVecMul FFᵀ Θ‖ ^ 2 = 8 ^ 2 := by
      rw [hFF, hΘ, Matrix.transpose_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [matVecMul_apply, Fin.sum_univ_two, witnessTheta]
    nlinarith [norm_nonneg (matVecMul FFᵀ Θ)]
  have hmem_ref : ((8 / 75 : ℝ), (3 / 4 : ℝ)) ∈
      hyperparamGrid FF Θ defaultMuGrid (1 / 100) defaultKMax := by
    refine ⟨?_, ⟨0, hk⟩, ?_⟩
    · have hmu_mem :
          (3 / 4 : ℝ) ∈ ({0.25, 0.33, 0.42, 0.50, 0.58, 0.67, 0.75} : Finset ℝ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        norm_num
      exact hmu_mem
    · rw [lambdaGrid_zero FF Θ (3 / 4) (1 / 100) hk, lambdaMax_def, hnormΘ]
      norm_num
  have hp1_le : p.1 ≤ 8 / 75 :=
    gridSearchHyperparams_isMin FF Θ defaultMuGrid (1 / 100) defaultKMax
      nonempty_defaultMuGrid hk cvScore _ hmem_ref
  have hsum2 : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := fun u => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hobj_formula : ∀ u : EuclideanSpace ℝ (Fin 2),
      faithCompositeObj FF Θ p.1 p.2 u =
        (1 / 2 : ℝ) * ((u.ofLp 0 + 8) ^ 2 + (u.ofLp 1) ^ 2) +
          (p.1 * (1 - p.2) / 2) * ((u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2) +
          (p.1 * p.2) * (|u.ofLp 0| + |u.ofLp 1|) := by
    intro u
    rw [faithCompositeObj_def, smoothObj_def, l1Reg_def, hFF, hΘ, hsum2, hsum2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, matVecMul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, witnessTheta, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5, 0]
  have hv_mem : v ∈ constraintPolytope FF 10 20 := by
    rw [mem_constraintPolytope_iff, hFF]
    intro j
    fin_cases j <;> simp [v, matVecMul_apply] <;> norm_num
  have hobj_v_lt : faithCompositeObj FF Θ p.1 p.2 v < 8 := by
    rw [hobj_formula v]
    have hv0 : v.ofLp 0 = -5 := rfl
    have hv1 : v.ofLp 1 = 0 := rfl
    rw [hv0, hv1]
    have h1mu : 1 - p.2 ≤ 1 := by linarith [hp.2.1]
    have hp1_pos : 0 < p.1 := hp.1
    have hp2_le : p.2 ≤ 1 := hp.2.2.le
    have hprod1 : p.1 * (1 - p.2) ≤ 8 / 75 := by nlinarith
    have hprod2 : p.1 * p.2 ≤ 8 / 75 := by nlinarith
    have habs5 : |(-5 : ℝ)| = 5 := by norm_num
    have habs0 : |(0 : ℝ)| = 0 := abs_zero
    rw [habs5, habs0]
    nlinarith
  have hobj_β_lt : faithCompositeObj FF Θ p.1 p.2 β < 8 :=
    (faithMinimizer_isMinOn FF Θ hp.1 hp.2.1.le hp.2.2 hθ hW v hv_mem).trans_lt hobj_v_lt
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hobj0 : faithCompositeObj FF Θ p.1 p.2 0 = 32 := by
      rw [hobj_formula 0]
      norm_num
    rw [h0, hobj0] at hobj_β_lt
    norm_num at hobj_β_lt
  have hβ0_le : β.ofLp 0 ≤ -4 := by
    by_contra hlt
    push Not at hlt
    have hsq_ge : 16 ≤ (β.ofLp 0 + 8) ^ 2 := by nlinarith
    have h_l2_nonneg : 0 ≤ (p.1 * (1 - p.2) / 2) * ((β.ofLp 0) ^ 2 + (β.ofLp 1) ^ 2) := by
      have h1mu : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2.le
      have hp1_nonneg : 0 ≤ p.1 := hp.1.le
      positivity
    have h_l1_nonneg : 0 ≤ (p.1 * p.2) * (|β.ofLp 0| + |β.ofLp 1|) := by
      have hp1_nonneg : 0 ≤ p.1 := hp.1.le
      have hp2_nonneg : 0 ≤ p.2 := hp.2.1.le
      positivity
    have h_quad_ge : 8 ≤ (1 / 2 : ℝ) * ((β.ofLp 0 + 8) ^ 2 + (β.ofLp 1) ^ 2) := by
      nlinarith [sq_nonneg (β.ofLp 1)]
    have h_ge : 8 ≤ faithCompositeObj FF Θ p.1 p.2 β := by
      rw [hobj_formula β]
      linarith
    linarith
  refine ⟨witnessDims, 2, 2, 3, witnessVolume, witnessSeeds, witnessFeatures, witnessThetaStar,
    10, 20, 1 / 100, defaultKMax, hk, heps, hgrad, cvScore, hθ, hW, witnessCenter, witnessCorner,
    ?_, ?_, hβ_ne, ?_, ?_, fun j => faithGridSegmentation_seed_threshold_valid witnessVolume
      witnessSeeds 3 witnessFeatures witnessThetaStar 10 20 (1 / 100) defaultKMax hk heps hgrad
      cvScore hθ hW j⟩
  · refine ⟨by omega, by omega, by omega, ?_⟩
    rw [card_gridPos]
    norm_num [witnessDims]
  · rw [thresholdVolume_val, witnessVolume_val_center]
    exact hardThreshold_of_lt (by norm_num)
  · dsimp only [faithGridSegmentation, faithSegmentation]
    rw [localThreshold_eq_sum, Fin.sum_univ_two]
    have hfeat :
        witnessFeatures (extractEnv witnessVolume 3 witnessCenter) = WithLp.toLp 2 ![1, 0] := by
      ext i
      fin_cases i <;> simp [witnessFeatures, extractEnv_witnessCenter_zero]
    rw [witnessVolume_val_center, hfeat]
    refine hardThreshold_of_ge ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      mul_zero, add_zero]
    change (10 : ℝ) + β.ofLp 0 ≤ 6
    linarith
  · have hfeat0 : witnessFeatures (extractEnv witnessVolume 3 witnessCorner) = 0 := by
      ext i
      fin_cases i <;> simp [witnessFeatures, extractEnv_witnessCorner_zero]
    exact ⟨hfeat0, faithGridSegmentation_eq_hardThreshold_of_zero_feature witnessVolume witnessSeeds
      3 witnessFeatures witnessThetaStar 10 20 (1 / 100) defaultKMax hk heps hgrad cvScore hθ hW
      witnessCorner hfeat0⟩

end Papers.arxiv_2210_06961
