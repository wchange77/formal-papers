module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari,
   "Multi-Dimensional Unlimited Sampling and Robust Reconstruction", arXiv:2209.06426 (v1),
   https://arxiv.org/abs/2209.06426. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import PaperLib.Analysis.Fourier.BandLimited

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multi-Dimensional Unlimited Sampling: Lattice Geometry, Paley–Wiener Spaces, and Modulo Operators

Foundational geometric, spectral, and operator definitions for multi-dimensional unlimited sampling
on lattices (`arXiv:2209.06426v1`, Sections 1–3):

1. **Coordinates and lattice geometry**: head/tail coordinate splittings on
   `EuclideanSpace ℝ (Fin D)` and `Fin D → ℤ`, `samplingLattice`, and `dualSamplingLattice`.
2. **Finite-difference kernels and sequence inner product**: `bwdDiffKernel`, `fwdDiffKernel`,
   binomial formula `fwdDiffKernel_eq_choose`, zero-sum, Vandermonde square-sum, and `seqInner`.
3. **Lattice Paley–Wiener spaces**: `latticeSpectralRegion`, `IsLatticePaleyWiener`, smoothness and
   decay at infinity, `supNorm`, and equivalence with `MeasureTheory.IsRealBandLimited` for `D = 1`.
4. **Ideal modulo and 1D modulo-hysteresis**: `idealModulo` and `moduloHysteresis1D`.
5. **Multi-dimensional bands, slices, and modulo-hysteresis**: slices `latticePullback`,
   `firstSlice`, `coordSlice`, `reflectFirst`, band partitions `rectBand`, `latticePolytope`,
   `moduloBand`, variations `bandOscillation` and `intraBandVar`, `moduloHysteresisMD` with `M * h`
   shift invariance, and `neighboringBands`.

## Main declarations

* `Papers.«arxiv-2209.06426».headCoord`, `Papers.«arxiv-2209.06426».tailCoords`,
  `Papers.«arxiv-2209.06426».joinCoords`, `Papers.«arxiv-2209.06426».latticePoint`,
  `Papers.«arxiv-2209.06426».samplingLattice`, `Papers.«arxiv-2209.06426».dualSamplingLattice`
* `Papers.«arxiv-2209.06426».bwdDiffKernel`, `Papers.«arxiv-2209.06426».fwdDiffKernel`,
  `Papers.«arxiv-2209.06426».fwdDiffKernel_eq_choose`,
  `Papers.«arxiv-2209.06426».sum_sq_fwdDiffKernel`, `Papers.«arxiv-2209.06426».seqInner`
* `Papers.«arxiv-2209.06426».latticeSpectralRegion`,
  `Papers.«arxiv-2209.06426».IsLatticePaleyWiener`, `Papers.«arxiv-2209.06426».supNorm`
* `Papers.«arxiv-2209.06426».idealModulo`, `Papers.«arxiv-2209.06426».moduloHysteresis1D`
* `Papers.«arxiv-2209.06426».firstSlice`, `Papers.«arxiv-2209.06426».coordSlice`,
  `Papers.«arxiv-2209.06426».rectBand`, `Papers.«arxiv-2209.06426».moduloBand`,
  `Papers.«arxiv-2209.06426».bandOscillation`, `Papers.«arxiv-2209.06426».intraBandVar`,
  `Papers.«arxiv-2209.06426».moduloHysteresisMD`, `Papers.«arxiv-2209.06426».neighboringBands`

## Source correspondence

From `arXiv:2209.06426v1` (`0Notation.tex`, `1script.tex`):
* Notation and `\label{eq:pwd}`: `latticePoint`, `samplingLattice`, `dualLatticeMatrix`,
  `dualSamplingLattice`, `bwdDiffKernel`, `fwdDiffKernel`, `seqInner`, `latticeSpectralRegion`,
  `IsLatticePaleyWiener`, `isLatticePaleyWiener_one_iff_real`.
* `\label{eq:ideal_mod}`, `\label{def:cont_modulo}`, `\label{eq:zt}`, `\label{eq:folds_signs}`:
  `idealModulo`, `initConst1D`, `foldTimeSign1DPos`, `moduloResidual1DPos`, `moduloHysteresis1D`.
* `\label{eq:multiD_intervals}`, `\label{eq:multiD_rectangular_intervals}`,
  `\label{def:cont_moduloMD}`, `\label{eq:zt_MD}`, `\label{eq:eps}`, `\label{eq:tau_recurrent}`,
  `\label{eq:sign_recurrent}`, `\label{eq:eps_recurrent}`, `\label{eq:Rmax}`,
  `\label{eq:DelfB}`, `\label{eq:up_to_constant}`, `\label{def:neighboring_bands}`:
  `rectBand`, `latticePolytope`, `moduloBand`, `bandOscillation`, `intraBandVar`,
  `bandInitConst`, `foldTimeMD`, `foldSignMD`, `partialResidualMD`, `IsTerminalFoldCount`,
  `maxFoldCountPos`, `moduloResidualMD`, `moduloHysteresisMD`,
  `moduloHysteresisMD_add_int_mul`, `neighboringBands`.
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06426

open MeasureTheory Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Coordinates and Lattice Geometry -/

section Coordinates
variable {D : ℕ}

/-- First coordinate `x 0` of `x ∈ ℝ^D` (`[NeZero D]`). -/
def headCoord [NeZero D] (x : EuclideanSpace ℝ (Fin D)) : ℝ := x 0
theorem headCoord_def [NeZero D] (x : EuclideanSpace ℝ (Fin D)) : headCoord x = x 0 := by rfl

/-- Last `D - 1` coordinates `(x_2, ..., x_D)` of `x ∈ ℝ^D`. -/
def tailCoords (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin (D - 1)) :=
  WithLp.toLp 2 fun j ↦ x ⟨j.1 + 1, by omega⟩
theorem tailCoords_def (x : EuclideanSpace ℝ (Fin D)) :
    tailCoords x = WithLp.toLp 2 fun j ↦ x ⟨j.1 + 1, by omega⟩ := by rfl
@[simp] theorem tailCoords_apply (x : EuclideanSpace ℝ (Fin D)) (j : Fin (D - 1)) :
    tailCoords x j = x ⟨j.1 + 1, by omega⟩ := by rfl

/-- Concatenates head coordinate `x₁ ∈ ℝ` with tail coordinates `xbar ∈ ℝ^{D-1}`. -/
def joinCoords (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i ↦ if h : i.1 = 0 then x₁ else xbar ⟨i.1 - 1, by have := i.isLt; omega⟩
theorem joinCoords_def (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    joinCoords x₁ xbar = WithLp.toLp 2 fun i ↦
      if h : i.1 = 0 then x₁ else xbar ⟨i.1 - 1, by have := i.isLt; omega⟩ := by rfl

@[simp] theorem joinCoords_apply_zero [NeZero D] (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    joinCoords x₁ xbar 0 = x₁ := by simp [joinCoords]
@[simp] theorem joinCoords_apply_succ (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1)))
    (j : Fin (D - 1)) : joinCoords x₁ xbar ⟨j.1 + 1, by omega⟩ = xbar j := by simp [joinCoords]
@[simp] theorem headCoord_toLp [NeZero D] (u : Fin D → ℝ) :
    headCoord (WithLp.toLp 2 u) = u 0 := by rfl
@[simp] theorem headCoord_zero [NeZero D] : headCoord (0 : EuclideanSpace ℝ (Fin D)) = 0 := by rfl
@[simp] theorem headCoord_add [NeZero D] (x y : EuclideanSpace ℝ (Fin D)) :
    headCoord (x + y) = headCoord x + headCoord y := by rfl
@[simp] theorem headCoord_sub [NeZero D] (x y : EuclideanSpace ℝ (Fin D)) :
    headCoord (x - y) = headCoord x - headCoord y := by rfl
@[simp] theorem headCoord_neg [NeZero D] (x : EuclideanSpace ℝ (Fin D)) :
    headCoord (-x) = -headCoord x := by rfl
@[simp] theorem headCoord_smul [NeZero D] (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    headCoord (c • x) = c * headCoord x := by rfl
@[simp] theorem headCoord_joinCoords [NeZero D] (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    headCoord (joinCoords x₁ xbar) = x₁ := by simp [headCoord, joinCoords]
@[simp] theorem tailCoords_joinCoords (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    tailCoords (joinCoords x₁ xbar) = xbar := by ext j; simp
@[simp] theorem joinCoords_headCoord_tailCoords [NeZero D] (x : EuclideanSpace ℝ (Fin D)) :
    joinCoords (headCoord x) (tailCoords x) = x := by
  ext ⟨i, hi⟩; rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rfl
  · simp [joinCoords, tailCoords, Nat.ne_of_gt hpos, Nat.sub_add_cancel hpos]

/-- Continuity of `headCoord`. -/
theorem continuous_headCoord [NeZero D] : Continuous (headCoord (D := D)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin D)).continuous

/-- Continuity of `tailCoords`. -/
theorem continuous_tailCoords : Continuous (tailCoords (D := D)) :=
  (EuclideanSpace.equiv (Fin (D - 1)) ℝ).symm.continuous.comp <| continuous_pi fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1 + 1, by omega⟩ : Fin D)).continuous

/-- Joint continuity of `joinCoords`. -/
theorem continuous_joinCoords :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (D - 1)) ↦ joinCoords (D := D) p.1 p.2 := by
  refine (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp (continuous_pi fun ⟨i, hi⟩ ↦ ?_)
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simpa [joinCoords] using continuous_fst
  · have h : (fun p : ℝ × EuclideanSpace ℝ (Fin (D - 1)) ↦ (joinCoords p.1 p.2).ofLp ⟨i, hi⟩) =
        fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) (⟨i - 1, by omega⟩ : Fin (D - 1))) p.2 := by
      ext p; simp [joinCoords, Nat.ne_of_gt hpos]
    exact h ▸ ((EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp continuous_snd)

theorem joinCoords_sub (x₁ y₁ : ℝ) (xbar ybar : EuclideanSpace ℝ (Fin (D - 1))) :
    joinCoords x₁ xbar - joinCoords y₁ ybar = joinCoords (x₁ - y₁) (xbar - ybar) := by
  ext ⟨i, hi⟩; rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [joinCoords]
  · simp [joinCoords, Nat.ne_of_gt hpos]

/-- Squared Euclidean norm of `joinCoords x₁ xbar`. -/
@[simp] theorem norm_joinCoords_sq [NeZero D] (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    ‖joinCoords x₁ xbar‖ ^ 2 = x₁ ^ 2 + ‖xbar‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [joinCoords_apply_zero, Real.norm_eq_abs, sq_abs]
  exact congrArg (x₁ ^ 2 + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [joinCoords, Fin.succ])

/-- Squared Euclidean distance between two `joinCoords` vectors. -/
theorem dist_joinCoords_sq [NeZero D] (x₁ y₁ : ℝ) (xbar ybar : EuclideanSpace ℝ (Fin (D - 1))) :
    dist (joinCoords x₁ xbar) (joinCoords y₁ ybar) ^ 2 = (x₁ - y₁) ^ 2 + dist xbar ybar ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, joinCoords_sub, norm_joinCoords_sq]

/-- First coordinate `k 0` of an integer lattice index `k ∈ ℤ^D`. -/
def headIntCoord [NeZero D] (k : Fin D → ℤ) : ℤ := k 0
theorem headIntCoord_def [NeZero D] (k : Fin D → ℤ) : headIntCoord k = k 0 := by rfl

/-- Last `D - 1` coordinates of an integer lattice index `k ∈ ℤ^D`. -/
def tailIntCoords (k : Fin D → ℤ) : Fin (D - 1) → ℤ := fun j ↦ k ⟨j.1 + 1, by omega⟩
theorem tailIntCoords_def (k : Fin D → ℤ) : tailIntCoords k = fun j ↦ k ⟨j.1 + 1, by omega⟩ := by
  rfl
@[simp] theorem tailIntCoords_apply (k : Fin D → ℤ) (j : Fin (D - 1)) :
    tailIntCoords k j = k ⟨j.1 + 1, by omega⟩ := by rfl

/-- Concatenates `k₁ ∈ ℤ` with tail lattice indices `kbar ∈ ℤ^{D-1}`. -/
def joinIntCoords (k₁ : ℤ) (kbar : Fin (D - 1) → ℤ) : Fin D → ℤ :=
  fun i ↦ if h : i.1 = 0 then k₁ else kbar ⟨i.1 - 1, by have := i.isLt; omega⟩
theorem joinIntCoords_def (k₁ : ℤ) (kbar : Fin (D - 1) → ℤ) :
    joinIntCoords k₁ kbar = fun i ↦
      if h : i.1 = 0 then k₁ else kbar ⟨i.1 - 1, by have := i.isLt; omega⟩ := by rfl

@[simp] theorem joinIntCoords_apply_zero [NeZero D] (k₁ : ℤ) (kbar : Fin (D - 1) → ℤ) :
    joinIntCoords k₁ kbar 0 = k₁ := by simp [joinIntCoords]
@[simp] theorem joinIntCoords_apply_succ (k₁ : ℤ) (kbar : Fin (D - 1) → ℤ)
    (j : Fin (D - 1)) : joinIntCoords k₁ kbar ⟨j.1 + 1, by omega⟩ = kbar j := by
  simp [joinIntCoords]
@[simp] theorem headIntCoord_joinIntCoords [NeZero D] (k₁ : ℤ) (kbar : Fin (D - 1) → ℤ) :
    headIntCoord (joinIntCoords k₁ kbar) = k₁ := by simp [headIntCoord, joinIntCoords]
@[simp] theorem tailIntCoords_joinIntCoords (k₁ : ℤ) (kbar : Fin (D - 1) → ℤ) :
    tailIntCoords (joinIntCoords k₁ kbar) = kbar := by ext j; simp
@[simp] theorem joinIntCoords_headIntCoord_tailIntCoords [NeZero D] (k : Fin D → ℤ) :
    joinIntCoords (headIntCoord k) (tailIntCoords k) = k := by
  ext ⟨i, hi⟩; rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rfl
  · simp [joinIntCoords, tailIntCoords, Nat.ne_of_gt hpos, Nat.sub_add_cancel hpos]

/-- Lattice point `V T k ∈ ℝ^D` associated to `k ∈ ℤ^D`. -/
def latticePoint (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) (k : Fin D → ℤ) :
    EuclideanSpace ℝ (Fin D) := V.toEuclideanLin (WithLp.toLp 2 fun d ↦ T d * (k d : ℝ))
theorem latticePoint_def (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) (k : Fin D → ℤ) :
    latticePoint V T k = V.toEuclideanLin (WithLp.toLp 2 fun d ↦ T d * (k d : ℝ)) := by rfl

/-- The sampling lattice `Λ = {V T k : k ∈ ℤ^D}`. -/
def samplingLattice (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) := Set.range (latticePoint V T)
theorem samplingLattice_def (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) :
    samplingLattice V T = Set.range (latticePoint V T) := by rfl
@[simp] theorem mem_samplingLattice_iff {V : Matrix (Fin D) (Fin D) ℝ} {T : Fin D → ℝ}
    {y : EuclideanSpace ℝ (Fin D)} :
    y ∈ samplingLattice V T ↔ ∃ k : Fin D → ℤ, latticePoint V T k = y := by rfl

/-- Dual lattice generator matrix `V̂ = (V⁻¹)ᵀ`. -/
def dualLatticeMatrix (V : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ := (V⁻¹)ᵀ
theorem dualLatticeMatrix_def (V : Matrix (Fin D) (Fin D) ℝ) : dualLatticeMatrix V = (V⁻¹)ᵀ := by
  rfl
@[simp] theorem dualLatticeMatrix_one : dualLatticeMatrix (1 : Matrix (Fin D) (Fin D) ℝ) = 1 := by
  simp [dualLatticeMatrix]

/-- Dual lattice point `V̂ T⁻¹ k ∈ ℝ^D` associated to `k ∈ ℤ^D`. -/
def dualLatticePoint (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) (k : Fin D → ℤ) :
    EuclideanSpace ℝ (Fin D) :=
  (dualLatticeMatrix V).toEuclideanLin (WithLp.toLp 2 fun d ↦ (k d : ℝ) / T d)
theorem dualLatticePoint_def (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) (k : Fin D → ℤ) :
    dualLatticePoint V T k =
      (dualLatticeMatrix V).toEuclideanLin (WithLp.toLp 2 fun d ↦ (k d : ℝ) / T d) := by rfl

/-- The dual sampling lattice `Λ̂ = {V̂ T⁻¹ k : k ∈ ℤ^D}`. -/
def dualSamplingLattice (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) := Set.range (dualLatticePoint V T)
theorem dualSamplingLattice_def (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ) :
    dualSamplingLattice V T = Set.range (dualLatticePoint V T) := by rfl
@[simp] theorem mem_dualSamplingLattice_iff {V : Matrix (Fin D) (Fin D) ℝ} {T : Fin D → ℝ}
    {ω : EuclideanSpace ℝ (Fin D)} :
    ω ∈ dualSamplingLattice V T ↔ ∃ k : Fin D → ℤ, dualLatticePoint V T k = ω := by rfl

/-- Scaled tail vector `T̄ k̄ = (T_2 k_2, ..., T_D k_D) ∈ ℝ^{D-1}`. -/
def tailScaledVec (T : Fin D → ℝ) (kbar : Fin (D - 1) → ℤ) : EuclideanSpace ℝ (Fin (D - 1)) :=
  WithLp.toLp 2 fun j ↦ T ⟨j.1 + 1, by omega⟩ * (kbar j : ℝ)
theorem tailScaledVec_def (T : Fin D → ℝ) (kbar : Fin (D - 1) → ℤ) :
    tailScaledVec T kbar = WithLp.toLp 2 fun j ↦ T ⟨j.1 + 1, by omega⟩ * (kbar j : ℝ) := by rfl
@[simp] theorem tailScaledVec_apply (T : Fin D → ℝ) (kbar : Fin (D - 1) → ℤ) (j : Fin (D - 1)) :
    tailScaledVec T kbar j = T ⟨j.1 + 1, by omega⟩ * (kbar j : ℝ) := by rfl

/-- Decomposition of `latticePoint V T (joinIntCoords k₁ kbar)` into head and tail coordinates. -/
theorem latticePoint_joinIntCoords [NeZero D] (V : Matrix (Fin D) (Fin D) ℝ) (T : Fin D → ℝ)
    (k₁ : ℤ) (kbar : Fin (D - 1) → ℤ) :
    latticePoint V T (joinIntCoords k₁ kbar) =
      V.toEuclideanLin (joinCoords (T 0 * (k₁ : ℝ)) (tailScaledVec T kbar)) := by
  rw [latticePoint_def]; congr 1; ext ⟨i, hi⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [joinCoords, joinIntCoords]
  · simp [joinCoords, joinIntCoords, tailScaledVec, Nat.ne_of_gt hpos, Nat.sub_add_cancel hpos]

/-- Left inverse action of `V⁻¹.toEuclideanLin` on `V.toEuclideanLin` when `IsUnit V.det`. -/
theorem inv_toEuclideanLin_apply {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    (x : EuclideanSpace ℝ (Fin D)) : V⁻¹.toEuclideanLin (V.toEuclideanLin x) = x := by
  have hcomp : V⁻¹.toEuclideanLin.comp V.toEuclideanLin = (V⁻¹ * V).toEuclideanLin := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  simpa [Matrix.nonsing_inv_mul V hV] using LinearMap.congr_fun hcomp x

/-- Right inverse action of `V.toEuclideanLin` on `V⁻¹.toEuclideanLin` when `IsUnit V.det`. -/
theorem toEuclideanLin_inv_apply {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    (y : EuclideanSpace ℝ (Fin D)) : V.toEuclideanLin (V⁻¹.toEuclideanLin y) = y := by
  have hcomp : V.toEuclideanLin.comp V⁻¹.toEuclideanLin = (V * V⁻¹).toEuclideanLin := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  simpa [Matrix.mul_nonsing_inv V hV] using LinearMap.congr_fun hcomp y

end Coordinates

/-! ### 2. Finite Differences and Sequence Inner Product -/

/-- First-order backward finite-difference step `Δ_-^1[k]`. -/
def bwdDiffStep (k : ℤ) : ℝ := if k = -1 then 1 else if k = 0 then -1 else 0
theorem bwdDiffStep_def (k : ℤ) : bwdDiffStep k = if k = -1 then 1 else if k = 0 then -1 else 0 :=
  by rfl

/-- `N`-th order backward finite-difference kernel `Δ_-^N[k]` via discrete convolution. -/
def bwdDiffKernel : ℕ → ℤ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | N + 1, k => ∑' m : ℤ, bwdDiffKernel N (k - m) * bwdDiffStep m
@[simp] theorem bwdDiffKernel_zero (k : ℤ) : bwdDiffKernel 0 k = if k = 0 then 1 else 0 := by rfl

/-- Explicit recurrence `Δ_-^{N+1}[k] = Δ_-^N[k + 1] - Δ_-^N[k]`. -/
theorem bwdDiffKernel_succ (N : ℕ) (k : ℤ) :
    bwdDiffKernel (N + 1) k = bwdDiffKernel N (k + 1) - bwdDiffKernel N k := by
  change (∑' m : ℤ, bwdDiffKernel N (k - m) * bwdDiffStep m) = _
  rw [tsum_eq_sum (s := ({-1, 0} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide)]; norm_num [bwdDiffStep]; ring
  · intro m hm
    simp [bwdDiffStep, show m ≠ -1 from fun h ↦ hm (by simp [h]),
      show m ≠ 0 from fun h ↦ hm (by simp [h])]

@[simp] theorem bwdDiffKernel_one (k : ℤ) : bwdDiffKernel 1 k = bwdDiffStep k := by
  rw [bwdDiffKernel_succ]
  by_cases h1 : k = -1
  · subst h1; norm_num [bwdDiffStep]
  · by_cases h0 : k = 0
    · subst h0; norm_num [bwdDiffStep]
    · simp [bwdDiffStep, h1, h0, show k + 1 ≠ 0 by omega]

/-- `N`-th order forward finite-difference kernel `Δ^N[k] = Δ_-^N[-k]`. -/
def fwdDiffKernel (N : ℕ) (k : ℤ) : ℝ := bwdDiffKernel N (-k)
theorem fwdDiffKernel_def (N : ℕ) (k : ℤ) : fwdDiffKernel N k = bwdDiffKernel N (-k) := by rfl

/-- Recurrence `Δ^{N+1}[k] = Δ^N[k - 1] - Δ^N[k]`. -/
theorem fwdDiffKernel_succ (N : ℕ) (k : ℤ) :
    fwdDiffKernel (N + 1) k = fwdDiffKernel N (k - 1) - fwdDiffKernel N k := by
  rw [fwdDiffKernel_def, bwdDiffKernel_succ, show -k + 1 = -(k - 1) by ring, ← fwdDiffKernel_def,
    ← fwdDiffKernel_def]

/-- Explicit binomial formula for `fwdDiffKernel N k`:
`Δ^N[k] = (N.choose k) * (-1)^(N - k)` for `0 ≤ k ≤ N`, and `0` otherwise. -/
theorem fwdDiffKernel_eq_choose (N : ℕ) (k : ℤ) :
    fwdDiffKernel N k =
      if 0 ≤ k ∧ k ≤ (N : ℤ) then (N.choose k.toNat : ℝ) * (-1 : ℝ) ^ (N - k.toNat) else 0 := by
  induction N generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst hk; simp [fwdDiffKernel]
    · simp [fwdDiffKernel, hk, show ¬ (0 ≤ k ∧ k ≤ (0 : ℤ)) by omega]
  | succ N ih =>
    rw [fwdDiffKernel_succ, ih, ih]
    push_cast
    split_ifs with h1 h2 h3
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      rw [add_sub_cancel_right, Int.toNat_natCast, show ((j : ℤ) + 1).toNat = j + 1 by omega,
        Nat.choose_succ_succ, Nat.cast_add, show N + 1 - (j + 1) = N - j by omega,
        show N - j = (N - (j + 1)) + 1 by omega, pow_succ]
      ring
    · omega
    · have hk : k = (N : ℤ) + 1 := by omega
      subst hk; simp [show ((N : ℤ) + 1).toNat = N + 1 by omega]
    · omega
    · have hk : k = 0 := by omega
      subst hk; simp only [Int.toNat_zero, Nat.choose_zero_right, Nat.cast_one, tsub_zero,
        one_mul, zero_sub, pow_succ]; ring
    · omega
    · omega
    · ring

theorem fwdDiffKernel_of_le {N j : ℕ} (hj : j ≤ N) :
    fwdDiffKernel N (j : ℤ) = (N.choose j : ℝ) * (-1 : ℝ) ^ (N - j) := by
  rw [fwdDiffKernel_eq_choose]; simp [Nat.cast_nonneg j, Nat.cast_le.mpr hj]

theorem fwdDiffKernel_eq_zero_of_lt_zero {N : ℕ} {k : ℤ} (hk : k < 0) :
    fwdDiffKernel N k = 0 := by rw [fwdDiffKernel_eq_choose, ite_eq_right_iff.mpr (by omega)]
theorem fwdDiffKernel_eq_zero_of_gt {N : ℕ} {k : ℤ} (hk : (N : ℤ) < k) :
    fwdDiffKernel N k = 0 := by rw [fwdDiffKernel_eq_choose, ite_eq_right_iff.mpr (by omega)]
@[simp] theorem fwdDiffKernel_zero (N : ℕ) : fwdDiffKernel N 0 = (-1 : ℝ) ^ N := by
  simpa using fwdDiffKernel_of_le (Nat.zero_le N)
@[simp] theorem fwdDiffKernel_self (N : ℕ) : fwdDiffKernel N (N : ℤ) = 1 := by
  simpa using fwdDiffKernel_of_le (le_refl N)

/-- For `1 ≤ N`, the coefficients of `fwdDiffKernel N` sum to zero. -/
theorem sum_fwdDiffKernel_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range (N + 1), fwdDiffKernel N (j : ℤ) = 0 := by
  have hpow : ((1 : ℝ) + (-1 : ℝ)) ^ N = 0 := by rw [add_neg_cancel, zero_pow (Nat.ne_of_gt hN)]
  rw [add_pow] at hpow; rw [← hpow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [fwdDiffKernel_of_le (Finset.mem_range_succ_iff.mp hj), one_pow, one_mul, mul_comm]

/-- Vandermonde identity `∑_{j=0}^N (Δ^N[j])^2 = (2 * N).choose N`. -/
theorem sum_sq_fwdDiffKernel (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (fwdDiffKernel N (j : ℤ)) ^ 2 = ((2 * N).choose N : ℝ) := by
  have hsq : ∀ j ∈ Finset.range (N + 1),
      (fwdDiffKernel N (j : ℤ)) ^ 2 = (((N.choose j) ^ 2 : ℕ) : ℝ) := fun j hj ↦ by
    rw [fwdDiffKernel_of_le (Finset.mem_range_succ_iff.mp hj), mul_pow, ← pow_mul,
      mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one, Nat.cast_pow]
  rw [Finset.sum_congr rfl hsq, ← Nat.cast_sum, Nat.sum_range_choose_sq]

/-- Real sequence pairing `⟪γ, ψ⟫ = ∑' k, γ k * ψ k`. -/
def seqInner {ι : Type*} (γ ψ : ι → ℝ) : ℝ := ∑' k : ι, γ k * ψ k
theorem seqInner_def {ι : Type*} (γ ψ : ι → ℝ) : seqInner γ ψ = ∑' k : ι, γ k * ψ k := by rfl
theorem seqInner_comm {ι : Type*} (γ ψ : ι → ℝ) : seqInner γ ψ = seqInner ψ γ := by
  simp only [seqInner_def, mul_comm]

/-- Finite-support reduction for `seqInner`. -/
theorem seqInner_eq_sum_of_support_subset {ι : Type*} (γ ψ : ι → ℝ) (s : Finset ι)
    (hs : ∀ k, k ∉ s → ψ k = 0) : seqInner γ ψ = ∑ k ∈ s, γ k * ψ k :=
  tsum_eq_sum fun k hk ↦ by simp [hs k hk]

/-! ### 3. Multi-Dimensional Paley–Wiener Space -/

section PaleyWiener
variable {D : ℕ}

/-- Angular spectral region `V̂ (-Ω, Ω) ⊆ ℝ^D` associated to `V` and bandwidth vector `Ω`. -/
def latticeSpectralRegion (V : Matrix (Fin D) (Fin D) ℝ) (Ω : Fin D → ℝ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {ω | ∃ u : Fin D → ℝ, (∀ d, |u d| < Ω d) ∧
    ω = (dualLatticeMatrix V).toEuclideanLin (WithLp.toLp 2 u)}
theorem latticeSpectralRegion_def (V : Matrix (Fin D) (Fin D) ℝ) (Ω : Fin D → ℝ) :
    latticeSpectralRegion V Ω = {ω | ∃ u : Fin D → ℝ, (∀ d, |u d| < Ω d) ∧
      ω = (dualLatticeMatrix V).toEuclideanLin (WithLp.toLp 2 u)} := by rfl
@[simp] theorem mem_latticeSpectralRegion_iff {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {ω : EuclideanSpace ℝ (Fin D)} :
    ω ∈ latticeSpectralRegion V Ω ↔ ∃ u : Fin D → ℝ, (∀ d, |u d| < Ω d) ∧
      ω = (dualLatticeMatrix V).toEuclideanLin (WithLp.toLp 2 u) := by rfl

/-- `latticeSpectralRegion V Ω` is bounded in `EuclideanSpace ℝ (Fin D)`. -/
theorem isBounded_latticeSpectralRegion (V : Matrix (Fin D) (Fin D) ℝ) (Ω : Fin D → ℝ) :
    Bornology.IsBounded (latticeSpectralRegion V Ω) := by
  let L := ((dualLatticeMatrix V).toEuclideanLin).toContinuousLinearMap
  let R₀ : ℝ := Real.sqrt (∑ d : Fin D, max (Ω d) 0 ^ 2)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin D)))
    (r := ‖L‖ * R₀)).subset fun ω hω ↦ ?_
  obtain ⟨u, hu, rfl⟩ := hω
  rw [Metric.mem_closedBall, dist_zero_right]
  have hu_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin D))‖ ≤ R₀ := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun d _ ↦ ?_)
    have hud : |u d| ≤ max (Ω d) 0 := (hu d).le.trans (le_max_left _ _)
    have hnn : 0 ≤ max (Ω d) 0 := le_max_right (Ω d) 0
    rw [Real.norm_eq_abs]
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hnn])
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg L))

/-- Multi-dimensional lattice Paley–Wiener predicate `f ∈ PW_Ω(ℝ^D)`. -/
def IsLatticePaleyWiener (V : Matrix (Fin D) (Fin D) ℝ) (Ω : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  Continuous f ∧ ∃ hf : MemLp (fun x ↦ (f x : ℂ)) 2 volume,
    ∀ᵐ ω ∂volume, ω ∉ latticeSpectralRegion V Ω →
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin D)) ℂ
        (hf.toLp (fun x ↦ (f x : ℂ)))) ω = 0
theorem isLatticePaleyWiener_def (V : Matrix (Fin D) (Fin D) ℝ) (Ω : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    IsLatticePaleyWiener V Ω f = (Continuous f ∧ ∃ hf : MemLp (fun x ↦ (f x : ℂ)) 2 volume,
      ∀ᵐ ω ∂volume, ω ∉ latticeSpectralRegion V Ω →
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin D)) ℂ
          (hf.toLp (fun x ↦ (f x : ℂ)))) ω = 0) := by rfl
@[simp] theorem isLatticePaleyWiener_iff {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} :
    IsLatticePaleyWiener V Ω f ↔ Continuous f ∧ ∃ hf : MemLp (fun x ↦ (f x : ℂ)) 2 volume,
      ∀ᵐ ω ∂volume, ω ∉ latticeSpectralRegion V Ω →
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin D)) ℂ
          (hf.toLp (fun x ↦ (f x : ℂ)))) ω = 0 := by rfl

theorem IsLatticePaleyWiener.continuous {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) : Continuous f := hf.1
theorem IsLatticePaleyWiener.memLp_complex {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    MemLp (fun x ↦ (f x : ℂ)) 2 volume := hf.2.choose
theorem IsLatticePaleyWiener.memLp_two {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) : MemLp f 2 volume := by
  simpa [Function.comp_def] using Complex.reCLM.comp_memLp' hf.memLp_complex

/-- Every `IsLatticePaleyWiener V Ω f` satisfies `IsRealBandLimited R f` for some `R ≥ 0`. -/
theorem IsLatticePaleyWiener.exists_isRealBandLimited {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    ∃ R : ℝ, 0 ≤ R ∧ IsRealBandLimited R f := by
  obtain ⟨r, hr⟩ := (isBounded_latticeSpectralRegion V Ω).subset_closedBall 0
  obtain ⟨_, hmem, hvan⟩ := hf
  refine ⟨max r 0, le_max_right r 0, ?_⟩
  rw [isRealBandLimited_iff, isBandLimited_iff_lp hmem, Lp.isBandLimited_iff]
  filter_upwards [hvan] with ω hω hlt
  refine hω fun hmemΩ ↦ ?_
  have hle : ‖ω‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hmemΩ
  linarith [le_max_left r 0]

/-- Every `IsLatticePaleyWiener V Ω f` is `C^k` smooth of every order `k : ℕ`. -/
theorem IsLatticePaleyWiener.contDiff {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) (k : ℕ) :
    ContDiff ℝ k f := by
  obtain ⟨R, _, hR⟩ := hf.exists_isRealBandLimited; exact hR.contDiff_of_continuous hf.continuous k

/-- Every `IsLatticePaleyWiener V Ω f` vanishes at infinity (`cocompact`). -/
theorem IsLatticePaleyWiener.tendsto_cocompact {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    Tendsto f (cocompact (EuclideanSpace ℝ (Fin D))) (nhds 0) := by
  obtain ⟨R, _, hR⟩ := hf.exists_isRealBandLimited
  exact hR.tendsto_cocompact_of_continuous hf.continuous

/-- Every `IsLatticePaleyWiener V Ω f` is uniformly bounded on `ℝ^D`. -/
theorem IsLatticePaleyWiener.bddAbove_range_abs {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    BddAbove (Set.range fun x ↦ |f x|) := by
  have hlim : Tendsto (fun x ↦ |f x|) (cocompact (EuclideanSpace ℝ (Fin D))) (nhds 0) := by
    simpa using hf.tendsto_cocompact.abs
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := (hK.image hf.continuous.abs).bddAbove
  refine ⟨max M 1, ?_⟩; rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ K
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left M 1)
  · exact (hKc hx).le.trans (le_max_right M 1)

end PaleyWiener

/-- Uniform supremum norm `‖f‖_∞ = ⨆ x, |f x|` for real-valued functions. -/
def supNorm {α : Type*} (f : α → ℝ) : ℝ := ⨆ x : α, |f x|
theorem supNorm_def {α : Type*} (f : α → ℝ) : supNorm f = ⨆ x : α, |f x| := by rfl
@[simp] theorem supNorm_zero {α : Type*} : supNorm (0 : α → ℝ) = 0 := by
  simp [supNorm, Real.iSup_const_zero]
theorem supNorm_nonneg {α : Type*} (f : α → ℝ) : 0 ≤ supNorm f :=
  Real.iSup_nonneg fun x ↦ abs_nonneg (f x)
theorem abs_le_supNorm {α : Type*} {f : α → ℝ} (hbdd : BddAbove (Set.range fun x ↦ |f x|))
    (x : α) : |f x| ≤ supNorm f := le_ciSup hbdd x
theorem supNorm_le_iff {α : Type*} [Nonempty α] {f : α → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |f x|)) {M : ℝ} : supNorm f ≤ M ↔ ∀ x : α, |f x| ≤ M :=
  ciSup_le_iff hbdd
theorem IsLatticePaleyWiener.abs_le_supNorm {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} {Ω : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (x : EuclideanSpace ℝ (Fin D)) : |f x| ≤ supNorm f :=
  Papers.arxiv_2209_06426.abs_le_supNorm hf.bddAbove_range_abs x

private def finOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv x := by ext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Fintype.sum_unique, Fin.default_eq_zero]

private theorem finOneEquiv_apply (ω : EuclideanSpace ℝ (Fin 1)) : finOneEquiv ω = ω 0 := rfl

private theorem isBandLimited_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {σ : ℝ} {g : E₂ → ℂ} (hg : IsBandLimited σ g) :
    IsBandLimited σ (g ∘ e) := by
  rw [isBandLimited_def] at hg ⊢
  obtain ⟨gHat, hvan, hae⟩ := hg
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  let fHat : Lp (α := E₁) ℂ 2 volume := Lp.compMeasurePreserving e hmp gHat
  have hfcoe := Lp.coeFn_compMeasurePreserving gHat hmp
  have hfvan : ∀ᵐ ξ ∂volume, σ < ‖ξ‖ → fHat ξ = 0 := by
    filter_upwards [hfcoe, hmp.quasiMeasurePreserving.tendsto_ae.eventually hvan] with ξ h1 h2 hlt
    exact h1.trans (h2 (by rwa [e.norm_map]))
  refine ⟨fHat, hfvan, ?_⟩
  have hfinv_f := Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv fHat hfvan
  have hfinv_g := Lp.coeFn_bochnerPlancherelEquiv_symm_ae_eq_bochnerFourierInv gHat hvan
  have hbf_eq : ∀ x : E₁,
      bochnerFourierInv (fHat : E₁ → ℂ) x = bochnerFourierInv (gHat : E₂ → ℂ) (e x) := fun x ↦ by
    rw [bochnerFourierInv_def, bochnerFourierInv_def, e.toLinearEquiv.finrank_eq]; congr 1
    have hcongr : ∫ ξ : E₁, Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • fHat ξ =
        ∫ ξ : E₁, Complex.exp ((⟪e ξ, e x⟫_ℝ : ℂ) * Complex.I) • gHat (e ξ) :=
      integral_congr_ae (hfcoe.mono fun ξ hξ ↦ by
        dsimp only [Function.comp_apply] at hξ ⊢; rw [hξ, ← e.inner_map_map])
    rw [hcongr]
    exact hmp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun η : E₂ ↦ Complex.exp ((⟪η, e x⟫_ℝ : ℂ) * Complex.I) • gHat η)
  filter_upwards [hfinv_f,
    hmp.quasiMeasurePreserving.tendsto_ae.eventually (hfinv_g.symm.trans hae)] with x hx1 hx2
  exact hx1.trans ((hbf_eq x).trans hx2)

/-- For `D = 1` and `V = 1`, `IsLatticePaleyWiener` on `EuclideanSpace ℝ (Fin 1)` is equivalent to
continuity plus `IsRealBandLimited (Ω 0)`. -/
theorem isLatticePaleyWiener_one_iff_isRealBandLimited (Ω : Fin 1 → ℝ)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsLatticePaleyWiener (1 : Matrix (Fin 1) (Fin 1) ℝ) Ω f ↔
      Continuous f ∧ IsRealBandLimited (Ω 0) f := by
  have hnorm : ∀ ω : EuclideanSpace ℝ (Fin 1), ‖ω‖ = |ω 0| := fun ω ↦ by
    rw [← finOneEquiv.norm_map ω, finOneEquiv_apply, Real.norm_eq_abs]
  have hmem_iff : ∀ ω : EuclideanSpace ℝ (Fin 1),
      ω ∈ latticeSpectralRegion (1 : Matrix (Fin 1) (Fin 1) ℝ) Ω ↔ ‖ω‖ < Ω 0 := fun ω ↦ by
    rw [hnorm ω, mem_latticeSpectralRegion_iff, dualLatticeMatrix_one]
    exact ⟨fun ⟨u, hu, h⟩ ↦ by subst h; simpa using hu 0, fun hlt ↦ ⟨fun _ ↦ ω 0,
      fun d ↦ by rw [Subsingleton.elim d 0]; exact hlt, by ext d; rw [Subsingleton.elim d 0]; simp⟩⟩
  have hne : ∀ᵐ ω : EuclideanSpace ℝ (Fin 1) ∂volume, ‖ω‖ ≠ Ω 0 := by
    simp only [ae_iff, Classical.not_not]
    have hfin : ({Ω 0, -Ω 0} : Set ℝ).Finite := (Set.finite_singleton (-Ω 0)).insert (Ω 0)
    have hsub : {ω : EuclideanSpace ℝ (Fin 1) | ‖ω‖ = Ω 0} ⊆ finOneEquiv ⁻¹' {Ω 0, -Ω 0} :=
      fun ω hω ↦ by
        have habs : |ω 0| = Ω 0 := (hnorm ω).symm.trans hω
        change finOneEquiv ω = Ω 0 ∨ finOneEquiv ω = -Ω 0
        rw [finOneEquiv_apply]
        rcases le_or_gt 0 (ω 0) with h0 | h0
        · exact Or.inl (by rw [abs_of_nonneg h0] at habs; exact habs)
        · exact Or.inr (by rw [abs_of_neg h0] at habs; linarith)
    exact measure_mono_null hsub
      ((finOneEquiv.measurePreserving.measure_preimage hfin.measurableSet.nullMeasurableSet).trans
        (hfin.measure_zero volume))
  rw [isLatticePaleyWiener_iff, isRealBandLimited_iff, isBandLimited_iff_memLp_and_ae]
  refine and_congr_right fun _ ↦ exists_congr fun hf ↦ ?_
  rw [Lp.isBandLimited_iff]
  exact ⟨fun h ↦ by
      filter_upwards [h, hne] with ω hω _ hlt
      exact hω fun hm ↦ not_lt.mpr hlt.le ((hmem_iff ω).mp hm),
    fun h ↦ by
      filter_upwards [h, hne] with ω hω hneq hnot
      exact hω (lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot ((hmem_iff ω).mpr hlt)) hneq.symm)⟩

/-- One-dimensional reduction (`D = 1`, `V = 1`) to `IsRealBandLimited (Ω 0)` on `ℝ`. -/
theorem isLatticePaleyWiener_one_iff_real (Ω : Fin 1 → ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsLatticePaleyWiener (1 : Matrix (Fin 1) (Fin 1) ℝ) Ω f ↔
      Continuous f ∧ IsRealBandLimited (Ω 0) (fun t : ℝ ↦ f (WithLp.toLp 2 fun _ ↦ t)) := by
  rw [isLatticePaleyWiener_one_iff_isRealBandLimited, isRealBandLimited_iff, isRealBandLimited_iff]
  refine and_congr_right fun _ ↦ ⟨isBandLimited_comp_linearIsometryEquiv finOneEquiv.symm,
    fun hf ↦ (isBandLimited_comp_linearIsometryEquiv finOneEquiv hf).of_ae_eq (.of_forall fun x ↦ by
      dsimp only [Function.comp_apply]; congr 2; exact finOneEquiv.symm_apply_apply x)⟩

/-! ### 4. Ideal Modulo and One-Dimensional Modulo-Hysteresis -/

/-- Centered ideal modulo nonlinearity `M_λ(x) = 2λ (fract(x / (2λ) + 1/2) - 1/2)`. -/
def idealModulo (lam x : ℝ) : ℝ :=
  2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2)

theorem idealModulo_def (lam x : ℝ) :
    idealModulo lam x = 2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2) := by rfl

/-- For `0 < lam`, `idealModulo lam x` lies in `[-lam, lam)`. -/
theorem idealModulo_mem_Ico {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    idealModulo lam x ∈ Set.Ico (-lam) lam := by
  rw [idealModulo_def, Set.mem_Ico]
  have h0 : 0 ≤ Int.fract (x / (2 * lam) + 1 / 2) := Int.fract_nonneg _
  have h1 : Int.fract (x / (2 * lam) + 1 / 2) < 1 := Int.fract_lt_one _
  constructor <;> nlinarith

/-- For `0 < lam`, `idealModulo lam x` lies in `[-lam, lam]`. -/
theorem idealModulo_mem_Icc {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    idealModulo lam x ∈ Set.Icc (-lam) lam := Set.Ico_subset_Icc_self (idealModulo_mem_Ico hlam x)

theorem abs_idealModulo_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : |idealModulo lam x| ≤ lam := by
  obtain ⟨hlo, hhi⟩ := idealModulo_mem_Icc hlam x
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Exact grid decomposition `x - idealModulo lam x = 2 * lam * ⌊x / (2 * lam) + 1 / 2⌋`. -/
theorem sub_idealModulo_eq {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    x - idealModulo lam x = 2 * lam * (⌊x / (2 * lam) + 1 / 2⌋ : ℝ) := by
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  rw [idealModulo_def, Int.fract]; field_simp [h2lam]; ring

/-- The ideal-modulo residual `x - idealModulo lam x` takes values in `2λ ℤ` for `lam ≠ 0`. -/
theorem sub_idealModulo_mem_range {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    x - idealModulo lam x ∈ Set.range (fun k : ℤ ↦ 2 * lam * (k : ℝ)) :=
  ⟨⌊x / (2 * lam) + 1 / 2⌋, (sub_idealModulo_eq hlam x).symm⟩

/-- Periodicity of `idealModulo lam` under shifts by integer multiples of `2 * lam`. -/
theorem idealModulo_add_two_mul_lam_zsmul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (k : ℤ) :
    idealModulo lam (x + k • (2 * lam)) = idealModulo lam x := by
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam.ne'
  rw [idealModulo_def, idealModulo_def, zsmul_eq_mul, add_div,
    mul_div_cancel_right₀ _ h2lam, add_right_comm, Int.fract_add_intCast]

/-- On `[-lam, lam)`, `idealModulo lam` acts as the identity. -/
theorem idealModulo_eq_self {lam x : ℝ} (hlo : -lam ≤ x) (hhi : x < lam) :
    idealModulo lam x = x := by
  have hlam : 0 < lam := by linarith
  have h2lam : 0 < 2 * lam := by linarith
  have h1 : 0 ≤ x / (2 * lam) + 1 / 2 := by
    have hdiv : (-lam) / (2 * lam) ≤ x / (2 * lam) := div_le_div_of_nonneg_right hlo h2lam.le
    have heq : (-lam) / (2 * lam) = -1 / 2 := by field_simp [hlam.ne']
    linarith
  have h2 : x / (2 * lam) + 1 / 2 < 1 := by
    have hdiv : x / (2 * lam) < lam / (2 * lam) := div_lt_div_of_pos_right hhi h2lam
    have heq : lam / (2 * lam) = 1 / 2 := by field_simp [hlam.ne']
    linarith
  have hfl : ⌊x / (2 * lam) + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h1, h2⟩
  have hsub := sub_idealModulo_eq hlam.ne' x
  rw [hfl, Int.cast_zero, mul_zero] at hsub
  linarith

/-- Initial integer offset `M = ⌊(g 0 + λ) / h⌋ - 1` for 1D modulo-hysteresis. -/
def initConst1D (lam h : ℝ) (g : ℝ → ℝ) : ℤ := ⌊(g 0 + lam) / h⌋ - 1
theorem initConst1D_def (lam h : ℝ) (g : ℝ → ℝ) : initConst1D lam h g = ⌊(g 0 + lam) / h⌋ - 1 := by
  rfl

/-- Positive-axis recursive folding time and sign pair `(τ_r, s_r)` for 1D modulo-hysteresis. -/
def foldTimeSign1DPos (lam h : ℝ) (g : ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 =>
      let τ₁ := sInf {t : ℝ | 0 < t ∧ idealModulo lam (g t + lam) = 0}
      (τ₁, Real.sign (g τ₁ - g 0))
  | r + 2 =>
      let prev := foldTimeSign1DPos lam h g (r + 1)
      let τNext := sInf {t : ℝ | prev.1 < t ∧ idealModulo lam (g t - g prev.1 + h * prev.2) = 0}
      (τNext, Real.sign (g τNext - g prev.1))

@[simp] theorem foldTimeSign1DPos_zero (lam h : ℝ) (g : ℝ → ℝ) :
    foldTimeSign1DPos lam h g 0 = (0, 0) := by rfl
theorem foldTimeSign1DPos_one (lam h : ℝ) (g : ℝ → ℝ) :
    foldTimeSign1DPos lam h g 1 =
      let τ₁ := sInf {t : ℝ | 0 < t ∧ idealModulo lam (g t + lam) = 0}
      (τ₁, Real.sign (g τ₁ - g 0)) := by rfl
theorem foldTimeSign1DPos_succ_succ (lam h : ℝ) (g : ℝ → ℝ) (r : ℕ) :
    foldTimeSign1DPos lam h g (r + 2) =
      let prev := foldTimeSign1DPos lam h g (r + 1)
      let τNext := sInf {t : ℝ | prev.1 < t ∧ idealModulo lam (g t - g prev.1 + h * prev.2) = 0}
      (τNext, Real.sign (g τNext - g prev.1)) := by rfl

private def foldLevelSet1DPos (lam h : ℝ) (g : ℝ → ℝ) : ℕ → Set ℝ
  | 0 => {t : ℝ | 0 < t ∧ idealModulo lam (g t + lam) = 0}
  | r + 1 =>
      let prev := foldTimeSign1DPos lam h g (r + 1)
      {t : ℝ | prev.1 < t ∧ idealModulo lam (g t - g prev.1 + h * prev.2) = 0}

/-- Terminal positive-axis fold count predicate for 1D modulo-hysteresis. -/
def IsTerminalFoldCount1D (lam h : ℝ) (g : ℝ → ℝ) (R : ℕ) : Prop :=
  (∀ r < R, (foldLevelSet1DPos lam h g r).Nonempty) ∧ foldLevelSet1DPos lam h g R = ∅

/-- Total positive-axis fold count `R` for 1D modulo-hysteresis (`0` if unbounded). -/
def maxFoldCount1DPos (lam h : ℝ) (g : ℝ → ℝ) : ℕ := by
  classical exact if hR : ∃ R, IsTerminalFoldCount1D lam h g R then Nat.find hR else 0

/-- Positive-axis residual `ε_g(t)` for 1D modulo-hysteresis on `t ≥ 0`. -/
def moduloResidual1DPos (lam h : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (lam - h / 2) * (∑ r ∈ Finset.Icc 1 (maxFoldCount1DPos lam h g),
    if (foldTimeSign1DPos lam h g r).1 ≤ t then (foldTimeSign1DPos lam h g r).2 else 0) +
    h * (initConst1D lam h g : ℝ)
theorem moduloResidual1DPos_def (lam h : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    moduloResidual1DPos lam h g t = 2 * (lam - h / 2) *
      (∑ r ∈ Finset.Icc 1 (maxFoldCount1DPos lam h g),
        if (foldTimeSign1DPos lam h g r).1 ≤ t then (foldTimeSign1DPos lam h g r).2 else 0) +
      h * (initConst1D lam h g : ℝ) := by rfl

/-- Two-sided 1D modulo-hysteresis operator `M_H g(t)`. -/
def moduloHysteresis1D (lam h : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then g t - moduloResidual1DPos lam h g t
  else g t - moduloResidual1DPos lam h (fun u ↦ g (-u)) (-t)
theorem moduloHysteresis1D_def (lam h : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    moduloHysteresis1D lam h g t = if 0 ≤ t then g t - moduloResidual1DPos lam h g t
      else g t - moduloResidual1DPos lam h (fun u ↦ g (-u)) (-t) := by rfl

/-! ### 5. Multi-Dimensional Bands, Slices, and Modulo-Hysteresis -/

/-- Integer sign helper returning `-1` for `x < 0`, `1` for `x > 0`, and `0` for `x = 0`. -/
def intSign (x : ℝ) : ℤ := if x < 0 then -1 else if 0 < x then 1 else 0
theorem intSign_def (x : ℝ) : intSign x = if x < 0 then -1 else if 0 < x then 1 else 0 := by rfl
theorem intSign_of_neg {x : ℝ} (hx : x < 0) : intSign x = -1 := by simp [intSign, hx]
theorem intSign_of_pos {x : ℝ} (hx : 0 < x) : intSign x = 1 := by simp [intSign, hx, hx.not_gt]
@[simp] theorem intSign_zero : intSign 0 = 0 := by simp [intSign]
@[simp] theorem cast_intSign (x : ℝ) : (intSign x : ℝ) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [intSign_of_neg hx, Real.sign_of_neg hx]; norm_num
  · simp
  · rw [intSign_of_pos hx, Real.sign_of_pos hx]; norm_num

section MultiDimBands
variable {D : ℕ}

/-- Pullback `f_V(x) = f(V x)` of `f : ℝ^D → ℝ` to lattice coordinates. -/
def latticePullback (V : Matrix (Fin D) (Fin D) ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := f (V.toEuclideanLin x)
theorem latticePullback_def (V : Matrix (Fin D) (Fin D) ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : latticePullback V f x = f (V.toEuclideanLin x) := by rfl
@[simp] theorem latticePullback_apply (V : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    latticePullback V f x = f (V.toEuclideanLin x) := by rfl

/-- Coordinate slice `g_d(t) = f(V (update x d t))` along lattice direction `d : Fin D`. -/
def coordSlice (V : Matrix (Fin D) (Fin D) ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) (d : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) : ℝ :=
  latticePullback V f (WithLp.toLp 2 (Function.update x.ofLp d t))
theorem coordSlice_def (V : Matrix (Fin D) (Fin D) ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (d : Fin D) (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    coordSlice V f d x t = latticePullback V f (WithLp.toLp 2 (Function.update x.ofLp d t)) := by
  rfl

/-- Rectangular box `R_b = ∏_{j} [b_j B, (b_j + 1) B) ⊆ ℝ^{D-1}`. -/
def rectBand (B : ℝ) (b : Fin (D - 1) → ℤ) : Set (EuclideanSpace ℝ (Fin (D - 1))) :=
  {xbar | ∀ j : Fin (D - 1), (b j : ℝ) * B ≤ xbar j ∧ xbar j < ((b j : ℝ) + 1) * B}
theorem rectBand_def (B : ℝ) (b : Fin (D - 1) → ℤ) : rectBand B b =
    {xbar | ∀ j : Fin (D - 1), (b j : ℝ) * B ≤ xbar j ∧ xbar j < ((b j : ℝ) + 1) * B} := by rfl
@[simp] theorem mem_rectBand_iff {B : ℝ} {b : Fin (D - 1) → ℤ}
    {xbar : EuclideanSpace ℝ (Fin (D - 1))} : xbar ∈ rectBand B b ↔
      ∀ j : Fin (D - 1), (b j : ℝ) * B ≤ xbar j ∧ xbar j < ((b j : ℝ) + 1) * B := by rfl

/-- Lower corner `B b ∈ ℝ^{D-1}` of `rectBand B b`. -/
def bandOrigin (B : ℝ) (b : Fin (D - 1) → ℤ) : EuclideanSpace ℝ (Fin (D - 1)) :=
  WithLp.toLp 2 fun j ↦ (b j : ℝ) * B
theorem bandOrigin_def (B : ℝ) (b : Fin (D - 1) → ℤ) :
    bandOrigin B b = WithLp.toLp 2 fun j ↦ (b j : ℝ) * B := by rfl
@[simp] theorem bandOrigin_apply (B : ℝ) (b : Fin (D - 1) → ℤ) (j : Fin (D - 1)) :
    bandOrigin B b j = (b j : ℝ) * B := by rfl

/-- Band index vector `b_j = ⌊x̄_j / B⌋` containing `x̄ ∈ ℝ^{D-1}`. -/
def bandOfTail (B : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) : Fin (D - 1) → ℤ :=
  fun j ↦ ⌊xbar j / B⌋
theorem bandOfTail_def (B : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    bandOfTail B xbar = fun j ↦ ⌊xbar j / B⌋ := by rfl
@[simp] theorem bandOfTail_apply (B : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1)))
    (j : Fin (D - 1)) : bandOfTail B xbar j = ⌊xbar j / B⌋ := by rfl

theorem bandOrigin_mem_rectBand {B : ℝ} (hB : 0 < B) (b : Fin (D - 1) → ℤ) :
    bandOrigin B b ∈ rectBand B b := by
  rw [mem_rectBand_iff]; intro j; rw [bandOrigin_apply]; exact ⟨le_refl _, by nlinarith⟩

theorem rectBand_nonempty {B : ℝ} (hB : 0 < B) (b : Fin (D - 1) → ℤ) : (rectBand B b).Nonempty :=
  ⟨bandOrigin B b, bandOrigin_mem_rectBand hB b⟩

theorem mem_rectBand_bandOfTail {B : ℝ} (hB : 0 < B) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    xbar ∈ rectBand B (bandOfTail B xbar) := fun _ ↦
  ⟨(le_div_iff₀ hB).mp (Int.floor_le _), (div_lt_iff₀ hB).mp (Int.lt_floor_add_one _)⟩

theorem eq_bandOfTail_of_mem_rectBand {B : ℝ} (hB : 0 < B) {b : Fin (D - 1) → ℤ}
    {xbar : EuclideanSpace ℝ (Fin (D - 1))} (hx : xbar ∈ rectBand B b) :
    b = bandOfTail B xbar := by
  ext j; obtain ⟨hlo, hhi⟩ := hx j
  exact (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hB).mpr hlo, (div_lt_iff₀ hB).mpr hhi⟩).symm

/-- For `0 < B`, the rectangular bands `rectBand B b` cover `ℝ^{D-1}`. -/
theorem iUnion_rectBand_eq_univ {B : ℝ} (hB : 0 < B) :
    (⋃ b : Fin (D - 1) → ℤ, rectBand B b) = Set.univ :=
  Set.eq_univ_of_forall fun xbar ↦ Set.mem_iUnion.mpr ⟨bandOfTail B xbar,
    mem_rectBand_bandOfTail hB xbar⟩

private theorem isBounded_rectBand (B : ℝ) (b : Fin (D - 1) → ℤ) :
    Bornology.IsBounded (rectBand B b) := by
  let c : Fin (D - 1) → ℝ := fun j ↦ max (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (D - 1))))
    (r := Real.sqrt (∑ j : Fin (D - 1), c j ^ 2))).subset fun xbar hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  obtain ⟨hlo, hhi⟩ := hx j
  have hc0 : 0 ≤ c j := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : -c j ≤ (b j : ℝ) * B := by
    linarith [neg_abs_le ((b j : ℝ) * B), le_max_left (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)]
  have h2 : ((b j : ℝ) + 1) * B ≤ c j := by
    linarith [le_abs_self (((b j : ℝ) + 1) * B),
      le_max_right (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)]
  rw [Real.norm_eq_abs]; refine sq_le_sq.mpr ?_
  rw [abs_abs, abs_of_nonneg hc0]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Set of neighboring band index vectors `b* ∈ ℤ^{D-1}` differing from `b` by `±1` in one entry. -/
def neighboringBands (b : Fin (D - 1) → ℤ) : Set (Fin (D - 1) → ℤ) :=
  {bstar | ∃ jstar : Fin (D - 1), |bstar jstar - b jstar| = 1 ∧
    ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j}
theorem neighboringBands_def (b : Fin (D - 1) → ℤ) :
    neighboringBands b = {bstar | ∃ jstar : Fin (D - 1), |bstar jstar - b jstar| = 1 ∧
      ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j} := by rfl
@[simp] theorem mem_neighboringBands_iff {b bstar : Fin (D - 1) → ℤ} :
    bstar ∈ neighboringBands b ↔ ∃ jstar : Fin (D - 1), |bstar jstar - b jstar| = 1 ∧
      ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j := by rfl

/-- Symmetry of the `neighboringBands` adjacency relation. -/
theorem mem_neighboringBands_comm {b bstar : Fin (D - 1) → ℤ} :
    bstar ∈ neighboringBands b ↔ b ∈ neighboringBands bstar := by
  simp only [mem_neighboringBands_iff]
  exact exists_congr fun _ ↦ and_congr (by rw [abs_sub_comm]) (forall₂_congr fun _ _ ↦ eq_comm)

end MultiDimBands

section ModuloHysteresisMD
variable {D : ℕ}

/-- First-axis 1D slice `f_{x̄}(x₁) = f(V (x₁, x̄))` for fixed `x̄ ∈ ℝ^{D-1}`. -/
def firstSlice (V : Matrix (Fin D) (Fin D) ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (xbar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ : ℝ) : ℝ := latticePullback V f (joinCoords x₁ xbar)
theorem firstSlice_def (V : Matrix (Fin D) (Fin D) ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (xbar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ : ℝ) :
    firstSlice V f xbar x₁ = latticePullback V f (joinCoords x₁ xbar) := by rfl

@[simp] theorem coordSlice_zero_joinCoords [NeZero D] (V : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x₀ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ : ℝ) :
    coordSlice V f 0 (joinCoords x₀ xbar) x₁ = firstSlice V f xbar x₁ := by
  rw [coordSlice_def, firstSlice_def]; congr 2; ext ⟨i, hi⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [joinCoords]
  · have hne : (⟨i, hi⟩ : Fin D) ≠ 0 := fun h ↦ Nat.ne_of_gt hpos (congrArg Fin.val h)
    simp [hne, joinCoords, Nat.ne_of_gt hpos]

/-- First-coordinate reflection `f⁻(y) = f(V (-x₁, x̄))` where `x = V⁻¹ y`. -/
def reflectFirst [NeZero D] (V : Matrix (Fin D) (Fin D) ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  f (V.toEuclideanLin
    (joinCoords (-headCoord (V⁻¹.toEuclideanLin y)) (tailCoords (V⁻¹.toEuclideanLin y))))
theorem reflectFirst_def [NeZero D] (V : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    reflectFirst V f y = f (V.toEuclideanLin
      (joinCoords (-headCoord (V⁻¹.toEuclideanLin y)) (tailCoords (V⁻¹.toEuclideanLin y)))) := by
  rfl

/-- When `IsUnit V.det`, the first slice of `reflectFirst V f` reverses `x₁`. -/
theorem firstSlice_reflectFirst [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ : ℝ) :
    firstSlice V (reflectFirst V f) xbar x₁ = firstSlice V f xbar (-x₁) := by
  simp [firstSlice_def, reflectFirst_def, inv_toEuclideanLin_apply hV]

/-- Lattice polytope `P_b = {V (0, x̄) : x̄ ∈ R_b} ⊆ ℝ^D`. -/
def latticePolytope (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ) (b : Fin (D - 1) → ℤ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  (fun xbar ↦ V.toEuclideanLin (joinCoords 0 xbar)) '' rectBand B b
theorem latticePolytope_def (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ) (b : Fin (D - 1) → ℤ) :
    latticePolytope V B b = (fun xbar ↦ V.toEuclideanLin (joinCoords 0 xbar)) '' rectBand B b := by
  rfl

/-- Modulo band `B_b = {V (x₁, x̄) : x₁ ∈ ℝ, x̄ ∈ R_b} ⊆ ℝ^D`. -/
def moduloBand (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ) (b : Fin (D - 1) → ℤ) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {y | ∃ x₁ : ℝ, ∃ xbar ∈ rectBand B b, y = V.toEuclideanLin (joinCoords x₁ xbar)}
theorem moduloBand_def (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ) (b : Fin (D - 1) → ℤ) :
    moduloBand V B b =
      {y | ∃ x₁ : ℝ, ∃ xbar ∈ rectBand B b, y = V.toEuclideanLin (joinCoords x₁ xbar)} := by rfl
@[simp] theorem mem_moduloBand_iff {V : Matrix (Fin D) (Fin D) ℝ} {B : ℝ} {b : Fin (D - 1) → ℤ}
    {y : EuclideanSpace ℝ (Fin D)} : y ∈ moduloBand V B b ↔
      ∃ x₁ : ℝ, ∃ xbar ∈ rectBand B b, y = V.toEuclideanLin (joinCoords x₁ xbar) := by rfl

/-- For `IsUnit V.det` and `0 < B`, the modulo bands `moduloBand V B b` cover `ℝ^D`. -/
theorem iUnion_moduloBand_eq_univ [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {B : ℝ} (hB : 0 < B) : (⋃ b : Fin (D - 1) → ℤ, moduloBand V B b) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ?_
  let x := V⁻¹.toEuclideanLin y
  exact ⟨bandOfTail B (tailCoords x), headCoord x, tailCoords x,
    mem_rectBand_bandOfTail hB (tailCoords x),
    by rw [joinCoords_headCoord_tailCoords, toEuclideanLin_inv_apply hV]⟩

/-- Intra-band oscillation `sup_{x̄ ∈ R_b} f_{x̄}(x₁) - inf_{x̄ ∈ R_b} f_{x̄}(x₁)`. -/
def bandOscillation (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (b : Fin (D - 1) → ℤ) (x₁ : ℝ) : ℝ :=
  sSup ((fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b) -
    sInf ((fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b)
theorem bandOscillation_def (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    bandOscillation V B f b x₁ = sSup ((fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b) -
      sInf ((fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b) := by rfl

/-- Global intra-band variation `D f = sup_{b, x₁} bandOscillation V B f b x₁`. -/
def intraBandVar (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  sSup (Set.range fun p : (Fin (D - 1) → ℤ) × ℝ ↦ bandOscillation V B f p.1 p.2)
theorem intraBandVar_def (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : intraBandVar V B f =
      sSup (Set.range fun p : (Fin (D - 1) → ℤ) × ℝ ↦ bandOscillation V B f p.1 p.2) := by rfl

section BandSeq
variable (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
  (b : Fin (D - 1) → ℤ)

/-- Initial integer offset `M_b = ⌊(inf_{x̄ ∈ R_b} f_{x̄}(0) + λ) / h⌋ - 1` in band `b`. -/
def bandInitConst : ℤ := ⌊(sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b) + lam) / h⌋ - 1
theorem bandInitConst_def : bandInitConst V B lam h f b =
    ⌊(sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b) + lam) / h⌋ - 1 := by rfl

/-- Bundled positive-axis folding sequence `(τ_{b,r}, s_{b,r}, ε_{b,r})` in band `b`. -/
def foldStateMD : ℕ → ℝ × ℤ × (ℝ → ℝ)
  | 0 => (0, 0, fun _ ↦ h * (bandInitConst V B lam h f b : ℝ))
  | r + 1 =>
      let prev := foldStateMD r
      let τNext := sInf {x₁ : ℝ | prev.1 < x₁ ∧
        sSup ((fun xbar ↦ |firstSlice V f xbar x₁ - prev.2.2 x₁|) '' rectBand B b) = lam}
      let sNext := intSign (firstSlice V f (bandOrigin B b) τNext - prev.2.2 τNext)
      (τNext, sNext, fun x₁ ↦ prev.2.2 x₁ + if τNext ≤ x₁ then h * (sNext : ℝ) else 0)

/-- Positive-axis `r`-th folding time `τ_{b,r}` in band `b`. -/
def foldTimeMD (r : ℕ) : ℝ := (foldStateMD V B lam h f b r).1
/-- Positive-axis `r`-th folding sign `s_{b,r} ∈ {-1, 0, 1}` in band `b`. -/
def foldSignMD (r : ℕ) : ℤ := (foldStateMD V B lam h f b r).2.1
/-- Partial residual `ε_{b,r}(x₁)` after `r` folds in band `b`. -/
def partialResidualMD (r : ℕ) (x₁ : ℝ) : ℝ := (foldStateMD V B lam h f b r).2.2 x₁

/-- Shifted slice difference `g_{x̄, r+1}(x₁) = f_{x̄}(x₁) - ε_{b,r}(x₁)`. -/
def bandShiftedDiff (r : ℕ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ : ℝ) : ℝ :=
  firstSlice V f xbar x₁ - partialResidualMD V B lam h f b r x₁
theorem bandShiftedDiff_def (r : ℕ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ : ℝ) :
    bandShiftedDiff V B lam h f b r xbar x₁ =
      firstSlice V f xbar x₁ - partialResidualMD V B lam h f b r x₁ := by rfl

/-- Supremum `g_{r+1}(x₁) = sup_{x̄ ∈ R_b} |g_{x̄, r+1}(x₁)|`. -/
def bandSupAbsDiff (r : ℕ) (x₁ : ℝ) : ℝ :=
  sSup ((fun xbar ↦ |bandShiftedDiff V B lam h f b r xbar x₁|) '' rectBand B b)
theorem bandSupAbsDiff_def (r : ℕ) (x₁ : ℝ) : bandSupAbsDiff V B lam h f b r x₁ =
    sSup ((fun xbar ↦ |bandShiftedDiff V B lam h f b r xbar x₁|) '' rectBand B b) := by rfl

/-- Level set `{x₁ > τ_{b,r} : g_{r+1}(x₁) = λ}` defining `τ_{b,r+1}`. -/
def foldLevelSet (r : ℕ) : Set ℝ :=
  {x₁ : ℝ | foldTimeMD V B lam h f b r < x₁ ∧ bandSupAbsDiff V B lam h f b r x₁ = lam}
theorem foldLevelSet_def (r : ℕ) : foldLevelSet V B lam h f b r =
    {x₁ : ℝ | foldTimeMD V B lam h f b r < x₁ ∧ bandSupAbsDiff V B lam h f b r x₁ = lam} := by rfl

@[simp] theorem foldTimeMD_zero : foldTimeMD V B lam h f b 0 = 0 := by rfl
@[simp] theorem foldSignMD_zero : foldSignMD V B lam h f b 0 = 0 := by rfl
@[simp] theorem partialResidualMD_zero (x₁ : ℝ) :
    partialResidualMD V B lam h f b 0 x₁ = h * (bandInitConst V B lam h f b : ℝ) := by rfl
theorem foldTimeMD_succ (r : ℕ) :
    foldTimeMD V B lam h f b (r + 1) = sInf (foldLevelSet V B lam h f b r) := by rfl
theorem foldSignMD_succ (r : ℕ) : foldSignMD V B lam h f b (r + 1) =
    intSign (bandShiftedDiff V B lam h f b r (bandOrigin B b)
      (foldTimeMD V B lam h f b (r + 1))) := by rfl
theorem partialResidualMD_succ (r : ℕ) (x₁ : ℝ) :
    partialResidualMD V B lam h f b (r + 1) x₁ = partialResidualMD V B lam h f b r x₁ +
      if foldTimeMD V B lam h f b (r + 1) ≤ x₁ then h * (foldSignMD V B lam h f b (r + 1) : ℝ)
      else 0 := by rfl

/-- Explicit summation formula for `partialResidualMD`. -/
theorem partialResidualMD_eq_sum (R : ℕ) (x₁ : ℝ) :
    partialResidualMD V B lam h f b R x₁ = h * ((bandInitConst V B lam h f b : ℝ) +
      ∑ r ∈ Finset.Icc 1 R,
        if foldTimeMD V B lam h f b r ≤ x₁ then (foldSignMD V B lam h f b r : ℝ) else 0) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [partialResidualMD_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 R)]
    split_ifs <;> ring

/-- Terminal fold-count predicate for band `b`. -/
def IsTerminalFoldCount (R : ℕ) : Prop :=
  (∀ r < R, (foldLevelSet V B lam h f b r).Nonempty) ∧ foldLevelSet V B lam h f b R = ∅
theorem isTerminalFoldCount_def (R : ℕ) : IsTerminalFoldCount V B lam h f b R =
    ((∀ r < R, (foldLevelSet V B lam h f b r).Nonempty) ∧ foldLevelSet V B lam h f b R = ∅) := by
  rfl

/-- Terminal positive-axis fold count `R_b^+` in band `b` (`0` if none exists). -/
def maxFoldCountPos : ℕ := by
  classical exact if hR : ∃ R, IsTerminalFoldCount V B lam h f b R then Nat.find hR else 0

/-- Two-sided integer-indexed folding times `τ_{b,r}` (`r ∈ ℤ`) in band `b`. -/
def foldTimeMDInt [NeZero D] (r : ℤ) : ℝ :=
  if 0 < r then foldTimeMD V B lam h f b r.toNat
  else if r < 0 then -foldTimeMD V B lam h (reflectFirst V f) b (-r).toNat else 0
theorem foldTimeMDInt_def [NeZero D] (r : ℤ) : foldTimeMDInt V B lam h f b r =
    if 0 < r then foldTimeMD V B lam h f b r.toNat
    else if r < 0 then -foldTimeMD V B lam h (reflectFirst V f) b (-r).toNat else 0 := by rfl

/-- Two-sided integer-indexed folding signs `s_{b,r}` (`r ∈ ℤ`) in band `b`. -/
def foldSignMDInt [NeZero D] (r : ℤ) : ℤ :=
  if 0 < r then foldSignMD V B lam h f b r.toNat
  else if r < 0 then foldSignMD V B lam h (reflectFirst V f) b (-r).toNat else 0
theorem foldSignMDInt_def [NeZero D] (r : ℤ) : foldSignMDInt V B lam h f b r =
    if 0 < r then foldSignMD V B lam h f b r.toNat
    else if r < 0 then foldSignMD V B lam h (reflectFirst V f) b (-r).toNat else 0 := by rfl

end BandSeq

@[simp] theorem mem_foldLevelSet_iff {V : Matrix (Fin D) (Fin D) ℝ} {B lam h : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {b : Fin (D - 1) → ℤ} {r : ℕ} {x₁ : ℝ} :
    x₁ ∈ foldLevelSet V B lam h f b r ↔
      foldTimeMD V B lam h f b r < x₁ ∧ bandSupAbsDiff V B lam h f b r x₁ = lam := by rfl

/-- Uniqueness of the terminal fold count `R_b^+`. -/
theorem IsTerminalFoldCount.unique {V : Matrix (Fin D) (Fin D) ℝ} {B lam h : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {b : Fin (D - 1) → ℤ} {R₁ R₂ : ℕ}
    (h₁ : IsTerminalFoldCount V B lam h f b R₁) (h₂ : IsTerminalFoldCount V B lam h f b R₂) :
    R₁ = R₂ := by
  rcases lt_trichotomy R₁ R₂ with hlt | rfl | hgt
  · exact False.elim ((Set.not_nonempty_iff_eq_empty.mpr h₁.2) (h₂.1 R₁ hlt))
  · rfl
  · exact False.elim ((Set.not_nonempty_iff_eq_empty.mpr h₂.2) (h₁.1 R₂ hgt))

theorem IsTerminalFoldCount.maxFoldCountPos_eq {V : Matrix (Fin D) (Fin D) ℝ} {B lam h : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {b : Fin (D - 1) → ℤ} {R : ℕ}
    (hR : IsTerminalFoldCount V B lam h f b R) : maxFoldCountPos V B lam h f b = R := by
  classical
  have hex : ∃ R', IsTerminalFoldCount V B lam h f b R' := ⟨R, hR⟩
  exact (show IsTerminalFoldCount V B lam h f b (maxFoldCountPos V B lam h f b) by
    simpa [maxFoldCountPos, hex] using Nat.find_spec hex).unique hR

private theorem bddBelow_image_firstSlice_of_continuous (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    BddBelow ((fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b) := by
  have hcont : Continuous fun xbar : EuclideanSpace ℝ (Fin (D - 1)) ↦ firstSlice V f xbar x₁ :=
    hf.comp ((V.toEuclideanLin).toContinuousLinearMap.continuous.comp
      (continuous_joinCoords.comp (continuous_const.prodMk continuous_id)))
  exact ((isBounded_rectBand B b).isCompact_closure.image hcont).bddBelow.mono
    (Set.image_mono subset_closure)

private theorem sInf_add_const_of_nonempty_bddBelow {S : Set ℝ} (hne : S.Nonempty)
    (hbdd : BddBelow S) (c : ℝ) : sInf ((fun z ↦ z + c) '' S) = sInf S + c := by
  have hbdd' : BddBelow ((fun z ↦ z + c) '' S) := by
    obtain ⟨m, hm⟩ := hbdd; exact ⟨m + c, by rintro _ ⟨z, hz, rfl⟩; linarith [hm hz]⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf (hne.image _) ?_)
  · obtain ⟨z, hz, hlt⟩ := Real.lt_sInf_add_pos hne hε
    exact (csInf_le hbdd' ⟨z, hz, rfl⟩).trans_lt (by linarith)
  · rintro _ ⟨z, hz, rfl⟩; linarith [csInf_le hbdd hz]

variable [NeZero D]

/-- Positive-axis residual `ε_f^+(x)` evaluated in lattice coordinates `x = (x₁, x̄)`. -/
def moduloResidualMDPos (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  let b := bandOfTail B (tailCoords x)
  partialResidualMD V B lam h f b (maxFoldCountPos V B lam h f b) (headCoord x)
theorem moduloResidualMDPos_def (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    moduloResidualMDPos V B lam h f x = partialResidualMD V B lam h f (bandOfTail B (tailCoords x))
      (maxFoldCountPos V B lam h f (bandOfTail B (tailCoords x))) (headCoord x) := by rfl

/-- Multi-dimensional modulo-hysteresis operator `M_H^D f(y)` in Cartesian coordinates `y ∈ ℝ^D`. -/
def moduloHysteresisMD (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  let x := V⁻¹.toEuclideanLin y
  if 0 ≤ headCoord x then f y - moduloResidualMDPos V B lam h f x
  else
    let yRefl := V.toEuclideanLin (joinCoords (-headCoord x) (tailCoords x))
    reflectFirst V f yRefl -
      moduloResidualMDPos V B lam h (reflectFirst V f) (V⁻¹.toEuclideanLin yRefl)
theorem moduloHysteresisMD_def (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    moduloHysteresisMD V B lam h f y =
      let x := V⁻¹.toEuclideanLin y
      if 0 ≤ headCoord x then f y - moduloResidualMDPos V B lam h f x
      else
        let yRefl := V.toEuclideanLin (joinCoords (-headCoord x) (tailCoords x))
        reflectFirst V f yRefl -
          moduloResidualMDPos V B lam h (reflectFirst V f) (V⁻¹.toEuclideanLin yRefl) := by rfl

/-- Multi-dimensional modulo-hysteresis residual `ε_f(y) = f(y) - M_H^D f(y)`. -/
def moduloResidualMD (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  f y - moduloHysteresisMD V B lam h f y
theorem moduloResidualMD_def (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    moduloResidualMD V B lam h f y = f y - moduloHysteresisMD V B lam h f y := by rfl

/-- For `x₁ < 0` and `IsUnit V.det`, `moduloHysteresisMD` reduces to `reflectFirst V f` at `-x₁`. -/
theorem moduloHysteresisMD_of_neg {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) {x₁ : ℝ} (hx₁ : x₁ < 0)
    (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    moduloHysteresisMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar)) =
      moduloHysteresisMD V B lam h (reflectFirst V f)
        (V.toEuclideanLin (joinCoords (-x₁) xbar)) := by
  simp [moduloHysteresisMD_def, inv_toEuclideanLin_apply hV, not_le.mpr hx₁,
    show (0 : ℝ) ≤ -x₁ by linarith]

/-- Explicit piecewise formula for `moduloResidualMD` in lattice coordinates `(x₁, x̄)`. -/
theorem moduloResidualMD_toEuclideanLin_joinCoords {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) (B lam h : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) (x₁ : ℝ)
    (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    moduloResidualMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar)) =
      if 0 ≤ x₁ then moduloResidualMDPos V B lam h f (joinCoords x₁ xbar)
      else moduloResidualMDPos V B lam h (reflectFirst V f) (joinCoords (-x₁) xbar) := by
  rw [moduloResidualMD_def, moduloHysteresisMD_def]
  simp only [inv_toEuclideanLin_apply hV, headCoord_joinCoords, tailCoords_joinCoords]
  by_cases hx₁ : 0 ≤ x₁ <;> simp [hx₁, reflectFirst_def, inv_toEuclideanLin_apply hV]

private theorem moduloResidualMDPos_add_int_mul (V : Matrix (Fin D) (Fin D) ℝ) {B lam h : ℝ}
    (hB : 0 < B) (hh : 0 < h) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (M : ℤ)
    (x : EuclideanSpace ℝ (Fin D)) :
    moduloResidualMDPos V B lam h (fun y ↦ f y + (M : ℝ) * h) x =
      moduloResidualMDPos V B lam h f x + (M : ℝ) * h := by
  set fM : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ f y + (M : ℝ) * h
  let b := bandOfTail B (tailCoords x)
  have hcomp : (fun xbar ↦ firstSlice V fM xbar 0) =
      (fun z ↦ z + (M : ℝ) * h) ∘ (fun xbar ↦ firstSlice V f xbar 0) :=
    funext fun xbar ↦ by simp [fM, firstSlice_def]
  have hinit : bandInitConst V B lam h fM b = bandInitConst V B lam h f b + M := by
    rw [bandInitConst_def, bandInitConst_def, hcomp, Set.image_comp,
      sInf_add_const_of_nonempty_bddBelow ((rectBand_nonempty hB b).image _)
        (bddBelow_image_firstSlice_of_continuous V B hf b 0),
      show (sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b) + (M : ℝ) * h + lam) / h =
        (sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b) + lam) / h + (M : ℝ) by
        field_simp [hh.ne']; ring,
      Int.floor_add_intCast]
    omega
  have hstate : ∀ r : ℕ, foldTimeMD V B lam h fM b r = foldTimeMD V B lam h f b r ∧
      foldSignMD V B lam h fM b r = foldSignMD V B lam h f b r ∧
      ∀ x₁ : ℝ, partialResidualMD V B lam h fM b r x₁ =
        partialResidualMD V B lam h f b r x₁ + (M : ℝ) * h := fun r ↦ by
    induction r with
    | zero => exact ⟨rfl, rfl, fun _ ↦ by simp [hinit]; ring⟩
    | succ r ih =>
      obtain ⟨hτ, hs, hε⟩ := ih
      have hdiff : ∀ xbar x₁, bandShiftedDiff V B lam h fM b r xbar x₁ =
          bandShiftedDiff V B lam h f b r xbar x₁ := fun xbar x₁ ↦ by
        simp only [bandShiftedDiff_def, firstSlice_def, latticePullback_apply, fM, hε x₁]; ring
      have hlev : foldLevelSet V B lam h fM b r = foldLevelSet V B lam h f b r := by
        ext x₁; simp [foldLevelSet_def, hτ, bandSupAbsDiff_def, hdiff]
      have hτ' : foldTimeMD V B lam h fM b (r + 1) = foldTimeMD V B lam h f b (r + 1) := by
        rw [foldTimeMD_succ, foldTimeMD_succ, hlev]
      have hs' : foldSignMD V B lam h fM b (r + 1) = foldSignMD V B lam h f b (r + 1) := by
        rw [foldSignMD_succ, foldSignMD_succ, hτ', hdiff]
      refine ⟨hτ', hs', fun x₁ ↦ ?_⟩
      rw [partialResidualMD_succ, partialResidualMD_succ, hε x₁, hτ', hs']; ring
  have hlev_all :
      ∀ r : ℕ, foldLevelSet V B lam h fM b r = foldLevelSet V B lam h f b r := fun r ↦ by
    ext x₁
    have hdiff : ∀ xbar, bandShiftedDiff V B lam h fM b r xbar x₁ =
        bandShiftedDiff V B lam h f b r xbar x₁ := fun xbar ↦ by
      simp only [bandShiftedDiff_def, firstSlice_def, latticePullback_apply, fM,
        (hstate r).2.2 x₁]; ring
    simp [foldLevelSet_def, (hstate r).1, bandSupAbsDiff_def, hdiff]
  have hpred : IsTerminalFoldCount V B lam h fM b = IsTerminalFoldCount V B lam h f b :=
    funext fun R ↦ propext (by simp [isTerminalFoldCount_def, hlev_all])
  have hmax : maxFoldCountPos V B lam h fM b = maxFoldCountPos V B lam h f b := by
    unfold maxFoldCountPos; rw [hpred]
  rw [moduloResidualMDPos_def, moduloResidualMDPos_def,
    show bandOfTail B (tailCoords x) = b from rfl, hmax]
  exact (hstate (maxFoldCountPos V B lam h f b)).2.2 (headCoord x)

/-- Shift-by-`M * h` invariance of `moduloHysteresisMD` for continuous `f`, `0 < B`, and `0 < h`:
`M_H^D (f + M h) = M_H^D f`. -/
theorem moduloHysteresisMD_add_int_mul (V : Matrix (Fin D) (Fin D) ℝ) {B lam h : ℝ}
    (hB : 0 < B) (hh : 0 < h) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (M : ℤ) :
    moduloHysteresisMD V B lam h (fun y ↦ f y + (M : ℝ) * h) = moduloHysteresisMD V B lam h f := by
  ext y; rw [moduloHysteresisMD_def, moduloHysteresisMD_def]; dsimp only
  split_ifs with hx
  · rw [moduloResidualMDPos_add_int_mul V hB hh hf M]; ring
  · have hrefl_eq : reflectFirst V (fun z ↦ f z + (M : ℝ) * h) =
        fun z ↦ reflectFirst V f z + (M : ℝ) * h := rfl
    have hrefl_cont : Continuous (reflectFirst V f) := by
      have hVlin := (V.toEuclideanLin).toContinuousLinearMap.continuous
      have hVinv := (V⁻¹.toEuclideanLin).toContinuousLinearMap.continuous
      exact hf.comp (hVlin.comp (continuous_joinCoords.comp
        ((continuous_headCoord.comp hVinv).neg.prodMk (continuous_tailCoords.comp hVinv))))
    rw [hrefl_eq, moduloResidualMDPos_add_int_mul V hB hh hrefl_cont M]; ring

end ModuloHysteresisMD

end Papers.arxiv_2209_06426
