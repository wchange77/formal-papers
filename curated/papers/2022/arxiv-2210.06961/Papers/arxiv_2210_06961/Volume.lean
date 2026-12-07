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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic

/-!
# 3D Voxel Volumes, Local Environments, and Weighted Local Thresholding

This module formalizes the foundational image-processing definitions of Lang and Sauer,
*Feature-Adaptive Interactive Thresholding of Large 3D Volumes* (`arXiv:2210.06961v1`):

* Regular 3D voxel grids `GridPos d`, nonnegative voxel volumes `Volume d`, and cubic local
  environments `localEnvSet d K α` of odd side length `K`.
* Zero-padded cubic environment patch extraction `extractEnv V K α` handling volume boundaries
  as specified in .
* Global hard thresholding `hardThreshold θ x` and weighted
  feature-adaptive local thresholding `localThreshold θ_g F β U`.

## Main declarations

* `Papers.arxiv_2210_06961.GridPos`, `Papers.arxiv_2210_06961.Volume`:
  3D grid coordinates `∀ i : Fin 3, Fin (d i + 1)` and nonnegative voxel intensity maps.
* `Papers.arxiv_2210_06961.localEnvSet`:
  finite set of grid voxels within `ℓ^∞` distance `K / 2` of a center voxel.
* `Papers.arxiv_2210_06961.Patch`, `Papers.arxiv_2210_06961.shiftedCoord`,
  `Papers.arxiv_2210_06961.extractEnv`, `Papers.arxiv_2210_06961.extractEnv_eq_val_of_bounds`,
  `Papers.arxiv_2210_06961.extractEnv_eq_zero_of_outOfBounds`,
  `Papers.arxiv_2210_06961.IsInteriorVoxel`, `Papers.arxiv_2210_06961.isInteriorVoxel_iff`,
  `Papers.arxiv_2210_06961.isInteriorVoxel_iff_of_odd`:
  `K × K × K` local patch with zero-padding outside grid bounds.
* `Papers.arxiv_2210_06961.hardThreshold`, `Papers.arxiv_2210_06961.thresholdVolume`:
  pointwise hard thresholding `T_θ(x)`.
* `Papers.arxiv_2210_06961.localThreshold`:
  feature-weighted local threshold `θ_g + ⟪β, F(U)⟫`.

## Source correspondence

Read against `FAITH_arXiv.tex` (`arXiv:2210.06961v1`):

*  (lines 163–178): `GridPos`, `Volume`, `localEnvSet`, `mem_localEnvSet_self`,
  `mem_localEnvSet_comm`.
*  (lines 185–188): `hardThreshold`, `hardThreshold_mem_pair`,
  `hardThreshold_monotone_val`, `hardThreshold_antitone_thresh`.
*  (lines 295–303): `localThreshold`, `localThreshold_zero_weights`,
  `localThreshold_zero_feature`.
*  (lines 305–313): `shiftedCoord`, `extractEnv`, `extractEnv_eq_val_of_bounds`,
  `extractEnv_eq_zero_of_outOfBounds`, `IsInteriorVoxel`, `isInteriorVoxel_iff`,
  `isInteriorVoxel_iff_of_odd`, `extractEnv_of_isInteriorVoxel`, `extractEnv_nonneg`.

## Formalization notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2210_06961

/-! ### Regular 3D Voxel Grids and Volumes -/

/-- A voxel position on a regular 3D grid `0 ≤ α_i ≤ d_i` (`i ∈ {0, 1, 2}`). -/
abbrev GridPos (d : Fin 3 → ℕ) : Type :=
  ∀ i : Fin 3, Fin (d i + 1)

/-- A 3D grayscale volume of dimensions `d : Fin 3 → ℕ` assigning a nonnegative intensity
`val α ≥ 0` to each grid position `α : GridPos d`. -/
@[ext]
structure Volume (d : Fin 3 → ℕ) : Type where
  /-- Voxel grayscale intensity at grid position `α`. -/
  val : GridPos d → ℝ
  /-- Voxel intensities are nonnegative. -/
  nonneg : ∀ α : GridPos d, 0 ≤ val α

/-- Cardinality of the 3D grid `GridPos d` equals `∏ i, (d i + 1)`. -/
theorem card_gridPos (d : Fin 3 → ℕ) :
    Fintype.card (GridPos d) = ∏ i : Fin 3, (d i + 1) := by
  simp [GridPos]

/-! ### Local Environments and Zero-Padded Extraction -/

/-- The local environment of cubic side length `K` centered at `α : GridPos d`, consisting of
all grid voxels `β` whose `ℓ^∞` distance `max_i |β_i - α_i|` is at most `K / 2`. -/
def localEnvSet (d : Fin 3 → ℕ) (K : ℕ) (α : GridPos d) : Finset (GridPos d) :=
  Finset.univ.filter fun β : GridPos d =>
    ∀ i : Fin 3, Int.natAbs (((β i : ℕ) : ℤ) - ((α i : ℕ) : ℤ)) ≤ K / 2

/-- Defining characterization of membership in `localEnvSet d K α`. -/
theorem localEnvSet_def (d : Fin 3 → ℕ) (K : ℕ) (α : GridPos d) :
    localEnvSet d K α = Finset.univ.filter fun β : GridPos d =>
      ∀ i : Fin 3, Int.natAbs (((β i : ℕ) : ℤ) - ((α i : ℕ) : ℤ)) ≤ K / 2 := rfl

/-- Membership characterization for `localEnvSet d K α`. -/
@[simp]
theorem mem_localEnvSet_iff {d : Fin 3 → ℕ} {K : ℕ} {α β : GridPos d} :
    β ∈ localEnvSet d K α ↔
      ∀ i : Fin 3, Int.natAbs (((β i : ℕ) : ℤ) - ((α i : ℕ) : ℤ)) ≤ K / 2 := by
  simp [localEnvSet_def]

/-- Every voxel belongs to its own local environment. -/
theorem mem_localEnvSet_self (d : Fin 3 → ℕ) (K : ℕ) (α : GridPos d) :
    α ∈ localEnvSet d K α := by
  simp

/-- The local environment relation is symmetric in `α` and `β`. -/
theorem mem_localEnvSet_comm {d : Fin 3 → ℕ} {K : ℕ} {α β : GridPos d} :
    β ∈ localEnvSet d K α ↔ α ∈ localEnvSet d K β := by
  simp only [mem_localEnvSet_iff]
  refine forall_congr' fun i => ?_
  rw [← Int.natAbs_neg (((β i : ℕ) : ℤ) - ((α i : ℕ) : ℤ)), neg_sub]

/-- A cubic `K × K × K` voxel patch of real grayscale values. -/
abbrev Patch (K : ℕ) : Type :=
  Fin K → Fin K → Fin K → ℝ

/-- Shifted 3D integer coordinate for offset `(i₀, i₁, i₂)` around `α`. -/
def shiftedCoord {d : Fin 3 → ℕ} {K : ℕ} (α : GridPos d)
    (i₀ i₁ i₂ : Fin K) (r : Fin 3) : ℤ :=
  match r with
  | ⟨0, _⟩ => ((α 0 : ℕ) : ℤ) + (i₀.1 : ℤ) - (K / 2 : ℤ)
  | ⟨1, _⟩ => ((α 1 : ℕ) : ℤ) + (i₁.1 : ℤ) - (K / 2 : ℤ)
  | ⟨2, _⟩ => ((α 2 : ℕ) : ℤ) + (i₂.1 : ℤ) - (K / 2 : ℤ)

/-- Defining formula for `shiftedCoord`. -/
theorem shiftedCoord_def {d : Fin 3 → ℕ} {K : ℕ} (α : GridPos d)
    (i₀ i₁ i₂ : Fin K) (r : Fin 3) :
    shiftedCoord α i₀ i₁ i₂ r =
      match r with
      | ⟨0, _⟩ => ((α 0 : ℕ) : ℤ) + (i₀.1 : ℤ) - (K / 2 : ℤ)
      | ⟨1, _⟩ => ((α 1 : ℕ) : ℤ) + (i₁.1 : ℤ) - (K / 2 : ℤ)
      | ⟨2, _⟩ => ((α 2 : ℕ) : ℤ) + (i₂.1 : ℤ) - (K / 2 : ℤ) := rfl

/-- First coordinate (`r = 0`) of `shiftedCoord`. -/
@[simp]
theorem shiftedCoord_zero {d : Fin 3 → ℕ} {K : ℕ} (α : GridPos d)
    (i₀ i₁ i₂ : Fin K) :
    shiftedCoord α i₀ i₁ i₂ 0 = ((α 0 : ℕ) : ℤ) + (i₀.1 : ℤ) - (K / 2 : ℤ) := rfl

/-- Second coordinate (`r = 1`) of `shiftedCoord`. -/
@[simp]
theorem shiftedCoord_one {d : Fin 3 → ℕ} {K : ℕ} (α : GridPos d)
    (i₀ i₁ i₂ : Fin K) :
    shiftedCoord α i₀ i₁ i₂ 1 = ((α 1 : ℕ) : ℤ) + (i₁.1 : ℤ) - (K / 2 : ℤ) := rfl

/-- Third coordinate (`r = 2`) of `shiftedCoord`. -/
@[simp]
theorem shiftedCoord_two {d : Fin 3 → ℕ} {K : ℕ} (α : GridPos d)
    (i₀ i₁ i₂ : Fin K) :
    shiftedCoord α i₀ i₁ i₂ 2 = ((α 2 : ℕ) : ℤ) + (i₂.1 : ℤ) - (K / 2 : ℤ) := rfl

/-- Zero-padded extraction of a `K × K × K` patch centered at `α : GridPos d`. Offsets falling
outside the volume bounds `[0, d_i]` evaluate to `0` in accordance with Remark 3.1. -/
noncomputable def extractEnv {d : Fin 3 → ℕ} (V : Volume d) (K : ℕ) (α : GridPos d) : Patch K :=
  fun i₀ i₁ i₂ =>
    @dite ℝ (∀ r : Fin 3, 0 ≤ shiftedCoord α i₀ i₁ i₂ r ∧ shiftedCoord α i₀ i₁ i₂ r ≤ (d r : ℤ))
      (Classical.propDecidable _)
      (fun h => V.val fun r => ⟨(shiftedCoord α i₀ i₁ i₂ r).toNat, by
        have hr0 := (h r).1
        have hr1 := (h r).2
        omega⟩)
      (fun _ => 0)

/-- Defining formula for `extractEnv`. -/
theorem extractEnv_def {d : Fin 3 → ℕ} (V : Volume d) (K : ℕ) (α : GridPos d) :
    extractEnv V K α = fun i₀ i₁ i₂ =>
      @dite ℝ
        (∀ r : Fin 3,
          0 ≤ shiftedCoord α i₀ i₁ i₂ r ∧ shiftedCoord α i₀ i₁ i₂ r ≤ (d r : ℤ))
        (Classical.propDecidable _)
        (fun h => V.val fun r => ⟨(shiftedCoord α i₀ i₁ i₂ r).toNat, by
          have hr0 := (h r).1
          have hr1 := (h r).2
          omega⟩)
        (fun _ => 0) := rfl

/-- Pointwise evaluation formula for `extractEnv`. -/
theorem extractEnv_apply {d : Fin 3 → ℕ} (V : Volume d) (K : ℕ) (α : GridPos d)
    (i₀ i₁ i₂ : Fin K) :
    extractEnv V K α i₀ i₁ i₂ =
      @dite ℝ
        (∀ r : Fin 3,
          0 ≤ shiftedCoord α i₀ i₁ i₂ r ∧ shiftedCoord α i₀ i₁ i₂ r ≤ (d r : ℤ))
        (Classical.propDecidable _)
        (fun h => V.val fun r => ⟨(shiftedCoord α i₀ i₁ i₂ r).toNat, by
          have hr0 := (h r).1
          have hr1 := (h r).2
          omega⟩)
        (fun _ => 0) := rfl

/-- Inside the grid bounds `[0, d_r]`, `extractEnv V K α` evaluates directly to `V.val` at the
shifted grid position. -/
theorem extractEnv_eq_val_of_bounds {d : Fin 3 → ℕ} (V : Volume d) (K : ℕ)
    (α : GridPos d) (i₀ i₁ i₂ : Fin K)
    (hbounds : ∀ r : Fin 3,
      0 ≤ shiftedCoord α i₀ i₁ i₂ r ∧ shiftedCoord α i₀ i₁ i₂ r ≤ (d r : ℤ)) :
    extractEnv V K α i₀ i₁ i₂ =
      V.val (fun r => ⟨(shiftedCoord α i₀ i₁ i₂ r).toNat, by
        have hr := hbounds r
        omega⟩) := by
  rw [extractEnv_apply]
  exact dite_eq_left hbounds

/-- Every entry of an extracted zero-padded patch is nonnegative. -/
theorem extractEnv_nonneg {d : Fin 3 → ℕ} (V : Volume d) (K : ℕ) (α : GridPos d)
    (i₀ i₁ i₂ : Fin K) :
    0 ≤ extractEnv V K α i₀ i₁ i₂ := by
  rw [extractEnv_apply]
  split_ifs with h
  · exact V.nonneg _
  · exact le_rfl

/-- Outside the grid bounds `[0, d_r]`, `extractEnv V K α` evaluates to `0`
in accordance with Remark 3.1. -/
theorem extractEnv_eq_zero_of_outOfBounds {d : Fin 3 → ℕ} (V : Volume d) (K : ℕ)
    (α : GridPos d) (i₀ i₁ i₂ : Fin K)
    (hout : ¬ ∀ r : Fin 3,
      0 ≤ shiftedCoord α i₀ i₁ i₂ r ∧ shiftedCoord α i₀ i₁ i₂ r ≤ (d r : ℤ)) :
    extractEnv V K α i₀ i₁ i₂ = 0 := by
  rw [extractEnv_apply]
  exact dite_eq_right hout

/-- A voxel `α : GridPos d` is interior for window size `K` when the full `K × K × K` box
centered at `α` lies within the grid `[0, d_r]`. -/
def IsInteriorVoxel {d : Fin 3 → ℕ} (K : ℕ) (α : GridPos d) : Prop :=
  ∀ r : Fin 3, K / 2 ≤ (α r : ℕ) ∧ (α r : ℕ) + (K - 1 - K / 2) ≤ d r

/-- Characterization of interior voxels `IsInteriorVoxel K α`. -/
@[simp]
theorem isInteriorVoxel_iff {d : Fin 3 → ℕ} {K : ℕ} {α : GridPos d} :
    IsInteriorVoxel K α ↔
      ∀ r : Fin 3, K / 2 ≤ (α r : ℕ) ∧ (α r : ℕ) + (K - 1 - K / 2) ≤ d r :=
  Iff.rfl

/-- For odd window size `K` (`K % 2 = 1`), `IsInteriorVoxel K α` simplifies to symmetric bounds
`K / 2 ≤ α_r` and `α_r + K / 2 ≤ d_r` (Definition 1.1). -/
theorem isInteriorVoxel_iff_of_odd {d : Fin 3 → ℕ} {K : ℕ} (hK : K % 2 = 1)
    {α : GridPos d} :
    IsInteriorVoxel K α ↔
      ∀ r : Fin 3, K / 2 ≤ (α r : ℕ) ∧ (α r : ℕ) + K / 2 ≤ d r := by
  have hsub : K - 1 - K / 2 = K / 2 := by omega
  simp only [isInteriorVoxel_iff, hsub]

/-- On interior voxels, `extractEnv V K α` reads directly from `V.val` with no zero-padding. -/
theorem extractEnv_of_isInteriorVoxel {d : Fin 3 → ℕ} (V : Volume d) {K : ℕ} {α : GridPos d}
    (hint : IsInteriorVoxel K α) (i₀ i₁ i₂ : Fin K) :
    ∃ h : ∀ r : Fin 3, (shiftedCoord α i₀ i₁ i₂ r).toNat < d r + 1,
      extractEnv V K α i₀ i₁ i₂ = V.val fun r => ⟨(shiftedCoord α i₀ i₁ i₂ r).toNat, h r⟩ := by
  have hbounds : ∀ r : Fin 3, 0 ≤ shiftedCoord α i₀ i₁ i₂ r ∧
      shiftedCoord α i₀ i₁ i₂ r ≤ (d r : ℤ) := by
    intro r
    rcases r with ⟨_ | _ | _ | k, hk⟩
    · have hr := hint 0
      have hi : i₀.1 ≤ K - 1 := Nat.le_pred_of_lt i₀.2
      rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, shiftedCoord_zero]
      omega
    · have hr := hint 1
      have hi : i₁.1 ≤ K - 1 := Nat.le_pred_of_lt i₁.2
      rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, shiftedCoord_one]
      omega
    · have hr := hint 2
      have hi : i₂.1 ≤ K - 1 := Nat.le_pred_of_lt i₂.2
      rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, shiftedCoord_two]
      omega
    · omega
  exact ⟨fun r => by have hr := hbounds r; omega,
    extractEnv_eq_val_of_bounds V K α i₀ i₁ i₂ hbounds⟩

/-! ### Global Hard Thresholding and Weighted Local Thresholding -/

/-- Global hard thresholding operator `T_θ(x)` returning `1` when `x ≥ θ` and `0` otherwise. -/
noncomputable def hardThreshold (θ x : ℝ) : ℝ :=
  @ite ℝ (θ ≤ x) (Classical.propDecidable _) 1 0

/-- Defining formula for `hardThreshold`. -/
theorem hardThreshold_def (θ x : ℝ) :
    hardThreshold θ x = @ite ℝ (θ ≤ x) (Classical.propDecidable _) 1 0 := rfl

/-- `hardThreshold θ x` equals `1` when `θ ≤ x`. -/
@[simp]
theorem hardThreshold_of_ge {θ x : ℝ} (hx : θ ≤ x) :
    hardThreshold θ x = 1 := by
  unfold hardThreshold
  split_ifs
  rfl

/-- `hardThreshold θ x` equals `0` when `x < θ`. -/
@[simp]
theorem hardThreshold_of_lt {θ x : ℝ} (hx : x < θ) :
    hardThreshold θ x = 0 := by
  unfold hardThreshold
  split_ifs with h
  · exact absurd h (not_le.mpr hx)
  · rfl

/-- `hardThreshold θ x = 1` if and only if `θ ≤ x`. -/
@[simp]
theorem hardThreshold_eq_one_iff {θ x : ℝ} :
    hardThreshold θ x = 1 ↔ θ ≤ x := by
  unfold hardThreshold
  split_ifs with h <;> simp [h]

/-- `hardThreshold θ x = 0` if and only if `x < θ`. -/
@[simp]
theorem hardThreshold_eq_zero_iff {θ x : ℝ} :
    hardThreshold θ x = 0 ↔ x < θ := by
  unfold hardThreshold
  split_ifs with h <;> simp [h, not_le.mp]

/-- Every output of `hardThreshold` lies in `{0, 1}`. -/
theorem hardThreshold_mem_pair (θ x : ℝ) :
    hardThreshold θ x = 0 ∨ hardThreshold θ x = 1 := by
  by_cases h : θ ≤ x
  · exact Or.inr (hardThreshold_of_ge h)
  · exact Or.inl (hardThreshold_of_lt (not_le.mp h))

/-- `hardThreshold θ x` is nonnegative. -/
theorem hardThreshold_nonneg (θ x : ℝ) :
    0 ≤ hardThreshold θ x := by
  rcases hardThreshold_mem_pair θ x with h | h <;> simp [h]

/-- `hardThreshold θ x` is at most `1`. -/
theorem hardThreshold_le_one (θ x : ℝ) :
    hardThreshold θ x ≤ 1 := by
  rcases hardThreshold_mem_pair θ x with h | h <;> simp [h]

/-- `hardThreshold θ` is monotone in the voxel intensity `x`. -/
theorem hardThreshold_monotone_val (θ : ℝ) :
    Monotone (hardThreshold θ) := by
  intro x y hxy
  by_cases hx : θ ≤ x
  · rw [hardThreshold_of_ge hx, hardThreshold_of_ge (hx.trans hxy)]
  · rw [hardThreshold_of_lt (not_le.mp hx)]
    exact hardThreshold_nonneg θ y

/-- `hardThreshold · x` is antitone in the threshold parameter `θ`. -/
theorem hardThreshold_antitone_thresh (x : ℝ) :
    Antitone (fun θ => hardThreshold θ x) := by
  intro θ₁ θ₂ hθ
  dsimp only
  by_cases h₂ : θ₂ ≤ x
  · rw [hardThreshold_of_ge h₂, hardThreshold_of_ge (hθ.trans h₂)]
  · rw [hardThreshold_of_lt (not_le.mp h₂)]
    exact hardThreshold_nonneg θ₁ x

/-- Pointwise hard thresholding of a 3D volume `V` at threshold `θ`. -/
noncomputable def thresholdVolume {d : Fin 3 → ℕ} (θ : ℝ) (V : Volume d) : Volume d where
  val α := hardThreshold θ (V.val α)
  nonneg α := hardThreshold_nonneg θ (V.val α)

/-- Evaluation of `thresholdVolume θ V` at voxel `α`. -/
@[simp]
theorem thresholdVolume_val {d : Fin 3 → ℕ} (θ : ℝ) (V : Volume d) (α : GridPos d) :
    (thresholdVolume θ V).val α = hardThreshold θ (V.val α) := rfl

/-- Feature-adaptive weighted local threshold `θ(U) = θ_g + ⟪β, F(U)⟫` for a local patch `U`,
global threshold `θ_g`, feature map `F`, and feature weight vector `β`. -/
noncomputable def localThreshold {K d : ℕ} (θ_g : ℝ)
    (F : Patch K → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) (U : Patch K) : ℝ :=
  θ_g + ⟪β, F U⟫

/-- Defining formula for `localThreshold`. -/
theorem localThreshold_def {K d : ℕ} (θ_g : ℝ)
    (F : Patch K → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) (U : Patch K) :
    localThreshold θ_g F β U = θ_g + ⟪β, F U⟫ := rfl

/-- Coordinate expansion of `localThreshold` as `θ_g + ∑ i, β i * F U i`. -/
theorem localThreshold_eq_sum {K d : ℕ} (θ_g : ℝ)
    (F : Patch K → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) (U : Patch K) :
    localThreshold θ_g F β U = θ_g + ∑ i : Fin d, β i * F U i := by
  rw [localThreshold_def, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- With zero feature weights `β = 0`, `localThreshold` reduces to the global threshold `θ_g`. -/
@[simp]
theorem localThreshold_zero_weights {K d : ℕ} (θ_g : ℝ)
    (F : Patch K → EuclideanSpace ℝ (Fin d)) (U : Patch K) :
    localThreshold θ_g F 0 U = θ_g := by
  simp [localThreshold_def]

/-- In regions where no trained geometric structure is present (`F U = 0`), `localThreshold`
leaves the global threshold `θ_g` unchanged. -/
@[simp]
theorem localThreshold_zero_feature {K d : ℕ} (θ_g : ℝ)
    (F : Patch K → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) {U : Patch K} (hU : F U = 0) :
    localThreshold θ_g F β U = θ_g := by
  simp [localThreshold_def, hU]

end Papers.arxiv_2210_06961
