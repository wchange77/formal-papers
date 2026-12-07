module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonin Clerc, Michael Quellmalz, Moritz Piening, Philipp Flotho, Gregor Kornhardt, and Gabriele
Steidl, "HOT-POT: Optimal Transport for Sparse Stereo Matching", arXiv:2601.12423 (v2),
https://arxiv.org/abs/2601.12423, published in Journal of Mathematical Imaging and Vision 68(6),
pages 951-976, 2026, https://doi.org/10.1007/s10851-026-01336-3. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12423.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.LinearAlgebra.Projectivization.AffineChart

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Normalized Projective Plane and Calibrated Stereo Camera Model

Geometric camera model of Section 2 of Clerc, Quellmalz, Piening, Flotho, Kornhardt, and Steidl
(*HOT-POT: Optimal Transport for Sparse Stereo Matching*, `arXiv:2601.12423v2`):
Euclidean 3D/2D and $\mathrm{SO}(3)$ lemmas, the normalized projective plane `ImagePlane` as an
affine chart of `Projectivization ℝ (EuclideanSpace ℝ (Fin 3))`, upper-triangular
positive-diagonal intrinsic matrices `Matrix.IsUpperTriangularPosDiag`, the calibrated stereo
camera model `StereoCameraPair`, and the general two-camera reduction `GeneralCameraPair`
(Remark 2.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix WithLp
open scoped RealInnerProductSpace

/-! ### 1. Euclidean 3D/2D and $\mathrm{SO}(3)$ Lemmas -/

/-- Extensionality for vectors in `EuclideanSpace ℝ (Fin 3)` by their three coordinates. -/
theorem euclideanSpace_fin3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

/-- Extensionality for vectors in `EuclideanSpace ℝ (Fin 2)` by their two coordinates. -/
theorem euclideanSpace_fin2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

/-- Inner product in `EuclideanSpace ℝ (Fin 3)` expanded in coordinates. -/
theorem inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

/-- Inner product in `EuclideanSpace ℝ (Fin 2)` expanded in coordinates. -/
theorem inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin 3)` expanded in coordinates. -/
theorem norm_sq_fin3_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq]
  ring

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin 2)` expanded in coordinates. -/
theorem norm_sq_fin2_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2_eq]
  ring

/-- Inner product with $e_3$ extracts the third coordinate. -/
@[simp] theorem inner_e3 (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, e3⟫ = v 2 := by
  rw [inner_fin3_eq]
  simp

/-- Inner product with $e_3$ on the left extracts the third coordinate. -/
@[simp] theorem e3_inner (v : EuclideanSpace ℝ (Fin 3)) : ⟪e3, v⟫ = v 2 := by
  rw [real_inner_comm, inner_e3]

/-- `proj2 v = 0` holds if and only if both `v 0 = 0` and `v 1 = 0`. -/
theorem proj2_eq_zero_iff (v : EuclideanSpace ℝ (Fin 3)) :
    proj2 v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · intro h
    exact ⟨congrFun (congrArg ofLp h) 0, congrFun (congrArg ofLp h) 1⟩
  · rintro ⟨h0, h1⟩
    exact euclideanSpace_fin2_ext h0 h1

/-- If `proj2 v = 0`, then `v = (v 2) • e3`. -/
theorem eq_smul_e3_of_proj2_eq_zero {v : EuclideanSpace ℝ (Fin 3)} (h : proj2 v = 0) :
    v = (v 2) • e3 := by
  obtain ⟨h0, h1⟩ := (proj2_eq_zero_iff v).1 h
  apply euclideanSpace_fin3_ext <;> simp [h0, h1]

/-- Definitional unfolding of `mulVec3`. -/
theorem mulVec3_def (M : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 M v = toLp 2 (M *ᵥ ofLp v) := rfl

/-- Unwrapping `ofLp` from `mulVec3`. -/
@[simp] theorem ofLp_mulVec3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ofLp (mulVec3 M v) = M *ᵥ ofLp v := rfl

/-- Identification of `mulVec3 M` with Mathlib's `Matrix.toEuclideanLin M`. -/
theorem mulVec3_eq_toEuclideanLin (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 M v = M.toEuclideanLin v := rfl

/-- Coordinate evaluation of `mulVec3`. -/
theorem mulVec3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    mulVec3 M v i = ∑ j : Fin 3, M i j * v j := by
  simp [mulVec3_def, Matrix.mulVec, dotProduct]

/-- Identity matrix acts trivially under `mulVec3`. -/
@[simp] theorem mulVec3_one (v : EuclideanSpace ℝ (Fin 3)) : mulVec3 1 v = v := by
  ext i
  simp [mulVec3_def]

/-- Matrix multiplication of zero vector under `mulVec3`. -/
@[simp] theorem mulVec3_zero (M : Matrix (Fin 3) (Fin 3) ℝ) : mulVec3 M 0 = 0 := by
  ext i
  simp [mulVec3_def]

/-- Associativity of `mulVec3` with matrix multiplication. -/
theorem mulVec3_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 (M * N) v = mulVec3 M (mulVec3 N v) := by
  ext i
  simp [mulVec3_def, Matrix.mulVec_mulVec]

/-- Additivity of `mulVec3` in the vector argument. -/
theorem mulVec3_add (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 M (u + v) = mulVec3 M u + mulVec3 M v := by
  ext i
  simp [mulVec3_def, Matrix.mulVec_add]

/-- Subtractivity of `mulVec3` in the vector argument. -/
theorem mulVec3_sub (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 M (u - v) = mulVec3 M u - mulVec3 M v := by
  ext i
  simp [mulVec3_def, Matrix.mulVec_sub]

/-- Negation compatibility of `mulVec3`. -/
theorem mulVec3_neg (M : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 M (-v) = -mulVec3 M v := by
  ext i
  simp [mulVec3_def, Matrix.mulVec_neg]

/-- Scalar multiplication compatibility of `mulVec3`. -/
theorem mulVec3_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 M (c • v) = c • mulVec3 M v := by
  ext i
  simp [mulVec3_def, Matrix.mulVec_smul]

/-- Adjoint identity $\langle u, M v \rangle = \langle M^\top u, v \rangle$. -/
theorem inner_mulVec3_left (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, mulVec3 M v⟫ = ⟪mulVec3 Mᵀ u, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVec3_def]
  rw [dotProduct_mulVec, vecMul_transpose]

/-- Adjoint identity $\langle M u, v \rangle = \langle u, M^\top v \rangle$. -/
theorem inner_mulVec3_right (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪mulVec3 M u, v⟫ = ⟪u, mulVec3 Mᵀ v⟫ := by
  rw [real_inner_comm, inner_mulVec3_left, real_inner_comm]

/-- For $R \in \mathrm{SO}(3)$, $R R^\top = I_3$. -/
theorem rot_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R * Rᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR.1

/-- For $R \in \mathrm{SO}(3)$, $R^\top R = I_3$. -/
theorem transpose_mul_rot {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Rᵀ * R = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR.1

/-- For $R \in \mathrm{SO}(3)$, $\det R = 1$. -/
theorem rot_det_eq_one {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2

/-- Special orthogonal matrices preserve inner products under `mulVec3`. -/
theorem inner_mulVec3_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪mulVec3 R u, mulVec3 R v⟫ = ⟪u, v⟫ := by
  rw [inner_mulVec3_left, ← mulVec3_mul, transpose_mul_rot hR, mulVec3_one]

/-- Special orthogonal matrices preserve Euclidean norms under `mulVec3`. -/
theorem norm_mulVec3_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖mulVec3 R v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_mulVec3_of_mem_SO3 hR]

/-- For $R \in \mathrm{SO}(3)$, $R^\top$ also lies in $\mathrm{SO}(3)$. -/
theorem transpose_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨Matrix.transpose_mem_unitaryGroup_iff.2 hR.1,
      by rw [Matrix.det_transpose, rot_det_eq_one hR]⟩

/-- Right-transpose cancellation of `mulVec3 R` when $R \in \mathrm{SO}(3)$. -/
theorem mulVec3_rot_cancel {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 R (mulVec3 Rᵀ v) = v := by
  rw [← mulVec3_mul, rot_mul_transpose hR, mulVec3_one]

/-- Left-transpose cancellation of `mulVec3 R` when $R \in \mathrm{SO}(3)$. -/
theorem mulVec3_rot_transpose_cancel {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 Rᵀ (mulVec3 R v) = v := by
  rw [← mulVec3_mul, transpose_mul_rot hR, mulVec3_one]

/-! ### 2. Normalized Projective Plane $\mathbb{P}^2$ and Projectivization Chart -/

/-- Every point of `ImagePlane` is nonzero in $\mathbb{R}^3$. -/
theorem ImagePlane.coe_ne_zero (x : ImagePlane) : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have h2 := congrFun (congrArg ofLp h) 2
  simp [x.third_eq_one] at h2

/-- Extensionality for `ImagePlane` via its first two coordinates. -/
theorem ImagePlane.ext_xy {x y : ImagePlane}
    (h0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = (y : EuclideanSpace ℝ (Fin 3)) 0)
    (h1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = (y : EuclideanSpace ℝ (Fin 3)) 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact x.third_eq_one.trans y.third_eq_one.symm

/-- Canonical equivalence $\mathbb{P}^2 \simeq \mathbb{R}^2$ via
$(x_1, x_2, 1) \leftrightarrow (x_1, x_2)$. -/
@[expose] def imagePlaneEquiv : ImagePlane ≃ EuclideanSpace ℝ (Fin 2) where
  toFun x := proj2 x
  invFun u := ImagePlane.mkXY (u 0) (u 1)
  left_inv _ := ImagePlane.ext_xy rfl rfl
  right_inv _ := euclideanSpace_fin2_ext rfl rfl

/-- Canonical equivalence $\mathbb{P}^2 \simeq \mathbb{R} \times \mathbb{R}$. -/
@[expose] def imagePlaneProdEquiv : ImagePlane ≃ ℝ × ℝ where
  toFun x := ((x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1)
  invFun p := ImagePlane.mkXY p.1 p.2
  left_inv _ := ImagePlane.ext_xy rfl rfl
  right_inv _ := rfl

/-- Embedding `ImagePlane` into `EuclideanSpace ℝ (Fin 3)` is injective. -/
theorem ImagePlane.val_injective :
    Function.Injective (fun x : ImagePlane ↦ (x : EuclideanSpace ℝ (Fin 3))) :=
  fun _ _ h ↦ ImagePlane.ext h

instance : TopologicalSpace ImagePlane :=
  TopologicalSpace.induced (fun x : ImagePlane ↦ (x : EuclideanSpace ℝ (Fin 3))) inferInstance

instance : MetricSpace ImagePlane :=
  MetricSpace.induced (fun x : ImagePlane ↦ (x : EuclideanSpace ℝ (Fin 3)))
    ImagePlane.val_injective inferInstance

instance : MeasurableSpace ImagePlane :=
  borel ImagePlane

instance : BorelSpace ImagePlane := ⟨rfl⟩

instance : MeasurableSingletonClass ImagePlane := inferInstance

/-- Continuous embedding of `ImagePlane` into `EuclideanSpace ℝ (Fin 3)`. -/
theorem ImagePlane.continuous_val :
    Continuous (fun x : ImagePlane ↦ (x : EuclideanSpace ℝ (Fin 3))) :=
  continuous_induced_dom

/-- Measurable embedding of `ImagePlane` into `EuclideanSpace ℝ (Fin 3)`. -/
theorem ImagePlane.measurable_val :
    Measurable (fun x : ImagePlane ↦ (x : EuclideanSpace ℝ (Fin 3))) :=
  ImagePlane.continuous_val.measurable

/-- Canonical embedding of the normalized affine chart `ImagePlane` into Mathlib's
projectivization `Projectivization ℝ (EuclideanSpace ℝ (Fin 3))`. -/
@[expose] def ImagePlane.toProjectivization (x : ImagePlane) :
    Projectivization ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Projectivization.mk ℝ x.val x.coe_ne_zero

/-- Definitional unfolding of `ImagePlane.toProjectivization`. -/
theorem ImagePlane.toProjectivization_def (x : ImagePlane) :
    x.toProjectivization = Projectivization.mk ℝ x.val x.coe_ne_zero := rfl

/-- `ImagePlane.toProjectivization` is injective. -/
theorem ImagePlane.toProjectivization_injective :
    Function.Injective ImagePlane.toProjectivization := by
  intro x y h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ x.val y.val x.coe_ne_zero y.coe_ne_zero).1 h
  have ha2 := congrFun (congrArg ofLp ha) 2
  simp only [ofLp_smul, Pi.smul_apply, y.third_eq_one, x.third_eq_one, Units.smul_def,
    smul_eq_mul, mul_one] at ha2
  have ha1 : a = 1 := Units.ext ha2
  apply ImagePlane.ext
  rw [← ha, ha1, one_smul]

/-- The image of `ImagePlane.toProjectivization` is the affine chart of projective lines whose
representative has nonzero third coordinate. -/
theorem ImagePlane.mem_range_toProjectivization_iff
    (p : Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) :
    p ∈ Set.range ImagePlane.toProjectivization ↔ Projectivization.rep p 2 ≠ 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    have hmk : Projectivization.mk ℝ x.toProjectivization.rep x.toProjectivization.rep_ne_zero =
        Projectivization.mk ℝ x.val x.coe_ne_zero :=
      Projectivization.mk_rep x.toProjectivization
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).1 hmk
    have ha2 := congrFun (congrArg ofLp ha) 2
    simp only [ofLp_smul, Pi.smul_apply, x.third_eq_one, Units.smul_def, smul_eq_mul,
      mul_one] at ha2
    rw [← ha2]
    exact a.ne_zero
  · intro hp2
    have hv2 : ((Projectivization.rep p 2)⁻¹ • Projectivization.rep p) 2 = 1 := by
      simp [inv_mul_cancel₀ hp2]
    refine ⟨⟨(Projectivization.rep p 2)⁻¹ • Projectivization.rep p, hv2⟩, ?_⟩
    exact ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
      ⟨(Projectivization.rep p 2)⁻¹, rfl⟩).trans (Projectivization.mk_rep p)

/-- Canonical embedding of `ImagePlane` into `Projectivization ℝ (Fin 3 → ℝ)` via TauCeti's
`Projectivization.affineChart 2`. -/
@[expose] def ImagePlane.toAffineChartPoint (x : ImagePlane) :
    Projectivization ℝ (Fin 3 → ℝ) :=
  (Projectivization.affineChart (K := ℝ) (2 : Fin 3)).symm
    (fun i : Fin 2 ↦ (x : EuclideanSpace ℝ (Fin 3)) i.castSucc)

/-- Every point of `ImagePlane` maps into `Projectivization.affineOpen (2 : Fin 3)`. -/
theorem ImagePlane.toAffineChartPoint_mem_affineOpen (x : ImagePlane) :
    x.toAffineChartPoint ∈ Projectivization.affineOpen (K := ℝ) (2 : Fin 3) := by
  rw [← Projectivization.affineChart_source (K := ℝ) (2 : Fin 3)]
  refine (Projectivization.affineChart (K := ℝ) (2 : Fin 3)).map_target ?_
  rw [Projectivization.affineChart_target]
  exact Set.mem_univ _

/-- `Projectivization.affineChart 2` recovers the 2D coordinates `(x 0, x 1)`
of `x : ImagePlane`. -/
theorem ImagePlane.affineChart_toAffineChartPoint (x : ImagePlane) :
    Projectivization.affineChart (K := ℝ) (2 : Fin 3) x.toAffineChartPoint =
      fun i : Fin 2 ↦ (x : EuclideanSpace ℝ (Fin 3)) i.castSucc := by
  refine (Projectivization.affineChart (K := ℝ) (2 : Fin 3)).right_inv ?_
  rw [Projectivization.affineChart_target]
  exact Set.mem_univ _

/-- `ImagePlane.toAffineChartPoint` is injective. -/
theorem ImagePlane.toAffineChartPoint_injective :
    Function.Injective ImagePlane.toAffineChartPoint := by
  intro x y h
  have hcoord :
      (fun i : Fin 2 ↦ (x : EuclideanSpace ℝ (Fin 3)) i.castSucc) =
        fun i : Fin 2 ↦ (y : EuclideanSpace ℝ (Fin 3)) i.castSucc := by
    simpa only [ImagePlane.affineChart_toAffineChartPoint] using
      congrArg (Projectivization.affineChart (K := ℝ) (2 : Fin 3)) h
  exact ImagePlane.ext_xy (congrFun hcoord 0) (congrFun hcoord 1)

/-- The image of `ImagePlane.toAffineChartPoint` is the entire affine chart
`Projectivization.affineOpen (2 : Fin 3)`. -/
theorem ImagePlane.range_toAffineChartPoint :
    Set.range ImagePlane.toAffineChartPoint =
      Projectivization.affineOpen (K := ℝ) (2 : Fin 3) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.toAffineChartPoint_mem_affineOpen
  · intro hp
    rw [← Projectivization.affineChart_source (K := ℝ) (2 : Fin 3)] at hp
    let z := Projectivization.affineChart (K := ℝ) (2 : Fin 3) p
    refine ⟨ImagePlane.mkXY (z 0) (z 1), ?_⟩
    have hz :
        (fun i : Fin 2 ↦ (ImagePlane.mkXY (z 0) (z 1) : EuclideanSpace ℝ (Fin 3)) i.castSucc) =
          z := by
      ext i
      fin_cases i <;> rfl
    rw [ImagePlane.toAffineChartPoint, hz]
    exact (Projectivization.affineChart (K := ℝ) (2 : Fin 3)).left_inv hp

/-! ### 3. Camera Intrinsic Matrices (`Matrix.IsUpperTriangularPosDiag`) -/

namespace IsUpperTriangularPosDiag

variable {K : Matrix (Fin 3) (Fin 3) ℝ}

/-- Diagonal entries of an upper-triangular positive-diagonal matrix are nonzero. -/
theorem diag_ne_zero (hK : K.IsUpperTriangularPosDiag) (i : Fin 3) : K i i ≠ 0 :=
  (hK.diag_pos i).ne'

/-- Right inverse identity $K K^{-1} = I_3$. -/
theorem mul_inv (hK : K.IsUpperTriangularPosDiag) : K * K⁻¹ = 1 :=
  Matrix.mul_nonsing_inv K hK.isUnit_det

/-- Left inverse identity $K^{-1} K = I_3$. -/
theorem inv_mul (hK : K.IsUpperTriangularPosDiag) : K⁻¹ * K = 1 :=
  Matrix.nonsing_inv_mul K hK.isUnit_det

/-- Transpose right inverse identity $K^\top (K^{-1})^\top = I_3$. -/
theorem transpose_mul_inv_transpose (hK : K.IsUpperTriangularPosDiag) : Kᵀ * (K⁻¹)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, inv_mul hK, Matrix.transpose_one]

/-- Transpose left inverse identity $(K^{-1})^\top K^\top = I_3$. -/
theorem inv_transpose_mul_transpose (hK : K.IsUpperTriangularPosDiag) : (K⁻¹)ᵀ * Kᵀ = 1 := by
  rw [← Matrix.transpose_mul, mul_inv hK, Matrix.transpose_one]

/-- Left multiplication by $K$ scales the third coordinate by $K_{3,3}$. -/
theorem mulVec3_apply_two (hK : K.IsUpperTriangularPosDiag) (w : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 K w 2 = K 2 2 * w 2 := by
  rw [mulVec3_apply, Fin.sum_univ_three]
  have h20 : K 2 0 = 0 := hK.isUpperTriangular (by decide)
  have h21 : K 2 1 = 0 := hK.isUpperTriangular (by decide)
  simp [h20, h21]

/-- Left multiplication by $K^{-1}$ scales the third coordinate by $K_{3,3}^{-1}$. -/
theorem inv_mulVec3_apply_two (hK : K.IsUpperTriangularPosDiag) (x : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 K⁻¹ x 2 = (K 2 2)⁻¹ * x 2 := by
  have h := mulVec3_apply_two hK (mulVec3 K⁻¹ x)
  rw [← mulVec3_mul, mul_inv hK, mulVec3_one] at h
  calc
    mulVec3 K⁻¹ x 2 = (K 2 2)⁻¹ * (K 2 2 * mulVec3 K⁻¹ x 2) := by
      rw [inv_mul_cancel_left₀ (diag_ne_zero hK 2)]
    _ = (K 2 2)⁻¹ * x 2 := by rw [← h]

/-- For $x \in \mathbb{P}^2$, the back-projected ray direction $K^{-1} x$ has strictly positive
third coordinate $(K_{3,3})^{-1} > 0$. -/
theorem inv_mulVec3_pos_of_imagePlane (hK : K.IsUpperTriangularPosDiag) (x : ImagePlane) :
    0 < mulVec3 K⁻¹ x 2 := by
  rw [inv_mulVec3_apply_two hK, x.coe_apply_two, mul_one]
  exact inv_pos.2 (hK.diag_pos 2)

/-- For $x \in \mathbb{P}^2$, $K^{-1} x \neq 0$. -/
theorem inv_mulVec3_ne_zero_of_imagePlane (hK : K.IsUpperTriangularPosDiag) (x : ImagePlane) :
    mulVec3 K⁻¹ x ≠ 0 := by
  intro h
  have hpos := inv_mulVec3_pos_of_imagePlane hK x
  rw [h] at hpos
  simp at hpos

/-- Cancellation of `mulVec3 K` on the left by `mulVec3 K⁻¹`. -/
theorem inv_mulVec3_cancel (hK : K.IsUpperTriangularPosDiag) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 K⁻¹ (mulVec3 K v) = v := by
  rw [← mulVec3_mul, inv_mul hK, mulVec3_one]

/-- Cancellation of `mulVec3 K⁻¹` on the left by `mulVec3 K`. -/
theorem mulVec3_inv_cancel (hK : K.IsUpperTriangularPosDiag) (v : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 K (mulVec3 K⁻¹ v) = v := by
  rw [← mulVec3_mul, mul_inv hK, mulVec3_one]

end IsUpperTriangularPosDiag

/-! ### 4. Calibrated Stereo Camera Pair Projection Model -/

namespace StereoCameraPair

/-- Every positive-depth projection satisfies `IsProjectiveRel`. -/
theorem IsProjection.toIsProjectiveRel {cam : StereoCameraPair} {w : EuclideanSpace ℝ (Fin 3)}
    {x y : ImagePlane} {lamL lamR : ℝ} (h : cam.IsProjection w x y lamL lamR) :
    cam.IsProjectiveRel w x y lamL lamR := by
  obtain ⟨_, _, hL, hR⟩ := (cam.isProjection_iff w x y lamL lamR).1 h
  exact (cam.isProjectiveRel_iff w x y lamL lamR).2 ⟨hL, hR⟩

/-- Equivalent coordinate characterization of `visibleRegion`. -/
theorem mem_visibleRegion_iff_coord (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ cam.visibleRegion ↔ 0 < w 2 ∧ 0 < (mulVec3 cam.rot w + cam.trans) 2 := by
  simp only [mem_visibleRegion_iff, inner_e3]

/-- Left projective depth $\lambda_l(w) := (K_l w)_3 = (K_l)_{3,3} w_3$. -/
@[expose] def depthLeft (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  mulVec3 cam.kl w 2

/-- Definitional unfolding of `depthLeft`. -/
theorem depthLeft_def (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    cam.depthLeft w = mulVec3 cam.kl w 2 := rfl

/-- Right projective depth $\lambda_r(w) := (K_r (R w + t))_3 = (K_r)_{3,3} (R w + t)_3$. -/
@[expose] def depthRight (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans) 2

/-- Definitional unfolding of `depthRight`. -/
theorem depthRight_def (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    cam.depthRight w = mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans) 2 := rfl

/-- Positivity of $\lambda_l(w)$ is equivalent to $\langle w, e_3 \rangle > 0$. -/
theorem depthLeft_pos_iff (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    0 < cam.depthLeft w ↔ 0 < ⟪w, e3⟫ := by
  rw [depthLeft, IsUpperTriangularPosDiag.mulVec3_apply_two cam.kl_spec, inner_e3]
  exact mul_pos_iff_of_pos_left (cam.kl_spec.diag_pos 2)

/-- Positivity of $\lambda_r(w)$ is equivalent to $\langle R w + t, e_3 \rangle > 0$. -/
theorem depthRight_pos_iff (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    0 < cam.depthRight w ↔ 0 < ⟪mulVec3 cam.rot w + cam.trans, e3⟫ := by
  rw [depthRight, IsUpperTriangularPosDiag.mulVec3_apply_two cam.kr_spec, inner_e3]
  exact mul_pos_iff_of_pos_left (cam.kr_spec.diag_pos 2)

/-- Forward projection of a visible 3D point $w$ onto the left image plane $\mathbb{P}^2$. -/
@[expose] def projectLeft (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) : ImagePlane :=
  let v := mulVec3 cam.kl w
  ImagePlane.mkXY (v 0 / v 2) (v 1 / v 2)

/-- Definitional unfolding of `projectLeft`. -/
theorem projectLeft_def (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    cam.projectLeft w =
      let v := mulVec3 cam.kl w
      ImagePlane.mkXY (v 0 / v 2) (v 1 / v 2) := rfl

/-- Forward projection of a visible 3D point $w$ onto the right image plane $\mathbb{P}^2$. -/
@[expose] def projectRight (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) : ImagePlane :=
  let v := mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans)
  ImagePlane.mkXY (v 0 / v 2) (v 1 / v 2)

/-- Definitional unfolding of `projectRight`. -/
theorem projectRight_def (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    cam.projectRight w =
      let v := mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans)
      ImagePlane.mkXY (v 0 / v 2) (v 1 / v 2) := rfl

/-- Any point $w \in \mathcal{W}$ projects via `\eqref{eq:model}` to `projectLeft cam w` and
`projectRight cam w` with positive depths `depthLeft cam w` and `depthRight cam w`. -/
theorem isProjection_project (cam : StereoCameraPair) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ cam.visibleRegion) :
    cam.IsProjection w (cam.projectLeft w) (cam.projectRight w)
      (cam.depthLeft w) (cam.depthRight w) := by
  obtain ⟨hwL, hwR⟩ := (cam.mem_visibleRegion_iff w).1 hw
  have hl : 0 < cam.depthLeft w := (cam.depthLeft_pos_iff w).2 hwL
  have hr : 0 < cam.depthRight w := (cam.depthRight_pos_iff w).2 hwR
  refine (cam.isProjection_iff w _ _ _ _).2 ⟨hl, hr, ?_, ?_⟩
  · apply euclideanSpace_fin3_ext
    · dsimp [projectLeft, depthLeft]
      exact mul_div_cancel₀ _ hl.ne'
    · dsimp [projectLeft, depthLeft]
      exact mul_div_cancel₀ _ hl.ne'
    · simp [projectLeft, depthLeft]
  · apply euclideanSpace_fin3_ext
    · dsimp [projectRight, depthRight]
      exact mul_div_cancel₀ _ hr.ne'
    · dsimp [projectRight, depthRight]
      exact mul_div_cancel₀ _ hr.ne'
    · simp [projectRight, depthRight]

/-- Uniqueness of the projective depths and image points in `\eqref{eq:model}`. -/
theorem isProjection_unique {cam : StereoCameraPair} {w : EuclideanSpace ℝ (Fin 3)}
    {x x' y y' : ImagePlane} {lamL lamL' lamR lamR' : ℝ}
    (h1 : cam.IsProjection w x y lamL lamR) (h2 : cam.IsProjection w x' y' lamL' lamR') :
    x = x' ∧ y = y' ∧ lamL = lamL' ∧ lamR = lamR' := by
  obtain ⟨hlamL1, hlamR1, heqL1, heqR1⟩ := (cam.isProjection_iff w x y lamL lamR).1 h1
  obtain ⟨_, _, heqL2, heqR2⟩ := (cam.isProjection_iff w x' y' lamL' lamR').1 h2
  have hlamL : lamL = lamL' := by
    have h12 := congrFun (congrArg ofLp heqL1) 2
    have h22 := congrFun (congrArg ofLp heqL2) 2
    simp only [ofLp_smul, Pi.smul_apply, ImagePlane.coe_apply_two, smul_eq_mul, mul_one] at h12 h22
    exact h12.trans h22.symm
  have hlamR : lamR = lamR' := by
    have h12 := congrFun (congrArg ofLp heqR1) 2
    have h22 := congrFun (congrArg ofLp heqR2) 2
    simp only [ofLp_smul, Pi.smul_apply, ImagePlane.coe_apply_two, smul_eq_mul, mul_one] at h12 h22
    exact h12.trans h22.symm
  subst hlamL; subst hlamR
  have hx : x = x' :=
    ImagePlane.ext (smul_right_injective _ hlamL1.ne' (heqL1.trans heqL2.symm))
  have hy : y = y' :=
    ImagePlane.ext (smul_right_injective _ hlamR1.ne' (heqR1.trans heqR2.symm))
  exact ⟨hx, hy, rfl, rfl⟩

/-- A 3D point $w \in \mathbb{R}^3$ admits positive-depth projections `\eqref{eq:model}` onto
$\mathbb{P}^2$ if and only if $w \in \mathcal{W}$ (`\eqref{eq:front}`). -/
theorem exists_projection_iff_mem_visibleRegion (cam : StereoCameraPair)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (∃ x y lamL lamR, cam.IsProjection w x y lamL lamR) ↔ w ∈ cam.visibleRegion := by
  constructor
  · rintro ⟨x, y, lamL, lamR, hproj⟩
    obtain ⟨hlamL, hlamR, heqL, heqR⟩ := (cam.isProjection_iff w x y lamL lamR).1 hproj
    have hl2 : lamL = cam.depthLeft w := by
      have h := congrFun (congrArg ofLp heqL) 2
      simpa [depthLeft] using h
    have hr2 : lamR = cam.depthRight w := by
      have h := congrFun (congrArg ofLp heqR) 2
      simpa [depthRight] using h
    exact (cam.mem_visibleRegion_iff w).2
      ⟨(cam.depthLeft_pos_iff w).1 (hl2 ▸ hlamL),
        (cam.depthRight_pos_iff w).1 (hr2 ▸ hlamR)⟩
  · intro hw
    exact ⟨cam.projectLeft w, cam.projectRight w, cam.depthLeft w, cam.depthRight w,
      cam.isProjection_project hw⟩

/-- Swapping the left and right cameras transforms $(K_l, K_r, R, t)$ into
$(K_r, K_l, R^\top, -R^\top t)$. -/
@[expose] def swap (cam : StereoCameraPair) : StereoCameraPair where
  kl := cam.kr
  kr := cam.kl
  rot := cam.rotᵀ
  trans := -mulVec3 cam.rotᵀ cam.trans
  kl_spec := cam.kr_spec
  kr_spec := cam.kl_spec
  rot_mem_SO3 := transpose_mem_SO3 cam.rot_mem_SO3
  trans_ne_zero := by
    intro h
    have h0 : mulVec3 cam.rotᵀ cam.trans = 0 := neg_eq_zero.1 h
    have h1 := congrArg (mulVec3 cam.rot) h0
    rw [mulVec3_rot_cancel cam.rot_mem_SO3, mulVec3_zero] at h1
    exact cam.trans_ne_zero h1

@[simp] theorem swap_kl (cam : StereoCameraPair) : cam.swap.kl = cam.kr := rfl
@[simp] theorem swap_kr (cam : StereoCameraPair) : cam.swap.kr = cam.kl := rfl
@[simp] theorem swap_rot (cam : StereoCameraPair) : cam.swap.rot = cam.rotᵀ := rfl
@[simp] theorem swap_trans (cam : StereoCameraPair) :
    cam.swap.trans = -mulVec3 cam.rotᵀ cam.trans := rfl

/-- Left-right camera swap transforms $w$ to $w' := R w + t$ and exchanges $\lambda_l$ and
$\lambda_r$ in `\eqref{eq:model}`. -/
theorem isProjection_swap_iff (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3))
    (x y : ImagePlane) (lamL lamR : ℝ) :
    cam.swap.IsProjection (mulVec3 cam.rot w + cam.trans) y x lamR lamL ↔
      cam.IsProjection w x y lamL lamR := by
  have hback :
      mulVec3 cam.rotᵀ (mulVec3 cam.rot w + cam.trans) + (-mulVec3 cam.rotᵀ cam.trans) = w := by
    rw [mulVec3_add, mulVec3_rot_transpose_cancel cam.rot_mem_SO3]
    abel
  simp only [isProjection_iff, swap_kl, swap_kr, swap_rot, swap_trans, hback]
  tauto

/-- Left-right camera swap maps $\mathcal{W}$ onto $\mathcal{W}_{\mathrm{swap}}$ via
$w \mapsto R w + t$. -/
theorem mem_visibleRegion_swap_iff (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    mulVec3 cam.rot w + cam.trans ∈ cam.swap.visibleRegion ↔ w ∈ cam.visibleRegion := by
  have hback :
      mulVec3 cam.rotᵀ (mulVec3 cam.rot w + cam.trans) + (-mulVec3 cam.rotᵀ cam.trans) = w := by
    rw [mulVec3_add, mulVec3_rot_transpose_cancel cam.rot_mem_SO3]
    abel
  simp only [mem_visibleRegion_iff, swap_rot, swap_trans, hback]
  tauto

end StereoCameraPair

/-! ### 5. General Two-Camera Model Reduction (Remark 2.1) -/

namespace GeneralCameraPair

/-- Reduction of a general camera pair to canonical left-centered coordinates (Remark 2.1):
$R = R_r R_l^\top$ and $t = t_r - R_r R_l^\top t_l$. -/
@[expose] def toStereoCameraPair (gcam : GeneralCameraPair) : StereoCameraPair where
  kl := gcam.kl
  kr := gcam.kr
  rot := gcam.rotR * gcam.rotLᵀ
  trans := gcam.transR - mulVec3 (gcam.rotR * gcam.rotLᵀ) gcam.transL
  kl_spec := gcam.kl_spec
  kr_spec := gcam.kr_spec
  rot_mem_SO3 :=
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ).mul_mem gcam.rotR_mem_SO3
      (transpose_mem_SO3 gcam.rotL_mem_SO3)
  trans_ne_zero := sub_ne_zero.2 gcam.centers_distinct

@[simp] theorem toStereoCameraPair_kl (gcam : GeneralCameraPair) :
    gcam.toStereoCameraPair.kl = gcam.kl := rfl
@[simp] theorem toStereoCameraPair_kr (gcam : GeneralCameraPair) :
    gcam.toStereoCameraPair.kr = gcam.kr := rfl
@[simp] theorem toStereoCameraPair_rot (gcam : GeneralCameraPair) :
    gcam.toStereoCameraPair.rot = gcam.rotR * gcam.rotLᵀ := rfl
@[simp] theorem toStereoCameraPair_trans (gcam : GeneralCameraPair) :
    gcam.toStereoCameraPair.trans =
      gcam.transR - mulVec3 (gcam.rotR * gcam.rotLᵀ) gcam.transL := rfl

/-- Change of 3D coordinates $\tilde{w} = R_l^\top (w - t_l)$ reduces `\eqref{eq:model_general}` to
canonical form `\eqref{eq:model}` for `toStereoCameraPair`. -/
theorem isGeneralProjection_iff_isProjection (gcam : GeneralCameraPair)
    (w : EuclideanSpace ℝ (Fin 3)) (x y : ImagePlane) (lamL lamR : ℝ) :
    gcam.IsGeneralProjection (mulVec3 gcam.rotLᵀ (w - gcam.transL)) x y lamL lamR ↔
      gcam.toStereoCameraPair.IsProjection w x y lamL lamR := by
  have hleft :
      mulVec3 gcam.rotL (mulVec3 gcam.rotLᵀ (w - gcam.transL)) + gcam.transL = w := by
    rw [mulVec3_rot_cancel gcam.rotL_mem_SO3, sub_add_cancel]
  have hright :
      mulVec3 gcam.rotR (mulVec3 gcam.rotLᵀ (w - gcam.transL)) + gcam.transR =
        mulVec3 (gcam.rotR * gcam.rotLᵀ) w +
          (gcam.transR - mulVec3 (gcam.rotR * gcam.rotLᵀ) gcam.transL) := by
    ext i
    simp [mulVec3_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    ring
  simp only [isGeneralProjection_iff, StereoCameraPair.isProjection_iff,
    toStereoCameraPair_kl, toStereoCameraPair_kr, toStereoCameraPair_rot,
    toStereoCameraPair_trans, hleft, hright]

/-- World-coordinate form $w = R_l \tilde{w} + t_l$ of the reduction of `\eqref{eq:model_general}`
to canonical form `\eqref{eq:model}` for `toStereoCameraPair`. -/
theorem isGeneralProjection_iff_isProjection_world (gcam : GeneralCameraPair)
    (wTilde : EuclideanSpace ℝ (Fin 3)) (x y : ImagePlane) (lamL lamR : ℝ) :
    gcam.IsGeneralProjection wTilde x y lamL lamR ↔
      gcam.toStereoCameraPair.IsProjection (mulVec3 gcam.rotL wTilde + gcam.transL)
        x y lamL lamR := by
  have hw :
      mulVec3 gcam.rotLᵀ ((mulVec3 gcam.rotL wTilde + gcam.transL) - gcam.transL) = wTilde := by
    rw [add_sub_cancel_right, mulVec3_rot_transpose_cancel gcam.rotL_mem_SO3]
  simpa only [hw] using gcam.isGeneralProjection_iff_isProjection
    (mulVec3 gcam.rotL wTilde + gcam.transL) x y lamL lamR

/-- Distinctness of canonical relative translation $t_r \neq R_r R_l^\top t_l$ is equivalent to
distinctness of the two camera optical centers $-R_l^\top t_l \neq -R_r^\top t_r$ in world
coordinates. -/
theorem centers_distinct_iff_opticalCenters_ne (gcam : GeneralCameraPair) :
    gcam.transR ≠ mulVec3 (gcam.rotR * gcam.rotLᵀ) gcam.transL ↔
      -mulVec3 gcam.rotLᵀ gcam.transL ≠ -mulVec3 gcam.rotRᵀ gcam.transR := by
  constructor
  · intro h heq
    apply h
    have h1 := congrArg (fun v ↦ -mulVec3 gcam.rotR v) heq
    rw [mulVec3_neg, neg_neg, mulVec3_neg, neg_neg, mulVec3_rot_cancel gcam.rotR_mem_SO3,
      ← mulVec3_mul] at h1
    exact h1.symm
  · intro h heq
    apply h
    have h1 := congrArg (fun v ↦ -mulVec3 gcam.rotRᵀ v) heq
    rw [← mulVec3_mul, ← Matrix.mul_assoc, transpose_mul_rot gcam.rotR_mem_SO3,
      Matrix.one_mul] at h1
    exact h1.symm

end GeneralCameraPair

end Papers.arxiv_2601_12423
