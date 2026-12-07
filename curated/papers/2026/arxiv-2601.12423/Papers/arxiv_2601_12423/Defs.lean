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

public import PaperLib.Analysis.Calculus.VectorCalculus.CrossProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnPermutedQR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Basic

/-!
# Core Definitions for HOT-POT Sparse Stereo Matching (`arXiv:2601.12423v2`)

Shared canonical carriers and geometric camera structures in `Papers.arxiv_2601_12423`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix WithLp
open scoped RealInnerProductSpace

/-! ### 1. Euclidean 3D/2D Helpers, Cross Product, and Skew-Symmetric Matrix -/

/-- Constructs a vector in `EuclideanSpace ℝ (Fin 3)` from three Cartesian coordinates. -/
@[expose] def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![a, b, c]

/-- Constructs a vector in `EuclideanSpace ℝ (Fin 2)` from two Cartesian coordinates. -/
@[expose] def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![a, b]

/-- First standard basis vector $e_1 = (1, 0, 0)^\top \in \mathbb{R}^3$. -/
@[expose] def e1 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

/-- Second standard basis vector $e_2 = (0, 1, 0)^\top \in \mathbb{R}^3$. -/
@[expose] def e2 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 1 1

/-- Third standard basis vector $e_3 = (0, 0, 1)^\top \in \mathbb{R}^3$. -/
@[expose] def e3 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1

/-- Left multiplication of a vector in `EuclideanSpace ℝ (Fin 3)` by a $3 \times 3$ real matrix. -/
@[expose] def mulVec3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (M *ᵥ ofLp v)

/-- Orthogonal projection $P_2(x_1, x_2, x_3) = (x_1, x_2)$ onto the first two coordinates. -/
@[expose] def proj2 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (v 0) (v 1)

/-- 3D vector cross product on `EuclideanSpace ℝ (Fin 3)` via `EuclideanSpace.cross3`. -/
abbrev cross3 := EuclideanSpace.cross3

/-- Skew-symmetric cross-product matrix $T = [t]_\times \in \mathbb{R}^{3 \times 3}$
(`\eqref{eq:epi-cross}`) via `TauCeti.crossProductMatrix`. -/
@[expose] def crossMatrix (t : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ (ofLp t)

@[simp] theorem vec3_apply_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_apply_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_apply_two (a b c : ℝ) : vec3 a b c 2 = c := rfl
@[simp] theorem vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] theorem vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := rfl
@[simp] theorem proj2_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : proj2 v 0 = v 0 := rfl
@[simp] theorem proj2_apply_one (v : EuclideanSpace ℝ (Fin 3)) : proj2 v 1 = v 1 := rfl
@[simp] theorem e1_apply_zero : e1 0 = 1 := by simp [e1]
@[simp] theorem e1_apply_one : e1 1 = 0 := by simp [e1]
@[simp] theorem e1_apply_two : e1 2 = 0 := by simp [e1]
@[simp] theorem e2_apply_zero : e2 0 = 0 := by simp [e2]
@[simp] theorem e2_apply_one : e2 1 = 1 := by simp [e2]
@[simp] theorem e2_apply_two : e2 2 = 0 := by simp [e2]
@[simp] theorem e3_apply_zero : e3 0 = 0 := by simp [e3]
@[simp] theorem e3_apply_one : e3 1 = 0 := by simp [e3]
@[simp] theorem e3_apply_two : e3 2 = 1 := by simp [e3]

/-! ### 2. Normalized Projective Plane $\mathbb{P}^2$ -/

/-- Normalized projective plane $\mathbb{P}^2 := \{(x_1, x_2, 1) \mid (x_1, x_2) \in \mathbb{R}^2\}$
modeled as the affine chart $\{x \in \mathbb{R}^3 \mid x_3 = 1\}$. -/
@[ext]
structure ImagePlane where
  /-- Underlying 3D homogeneous coordinate vector with third coordinate equal to `1`. -/
  val : EuclideanSpace ℝ (Fin 3)
  /-- Normalization condition $x_3 = 1$. -/
  third_eq_one : val 2 = 1

instance : CoeOut ImagePlane (EuclideanSpace ℝ (Fin 3)) where
  coe := ImagePlane.val

/-- Constructs a point $(x_1, x_2, 1) \in \mathbb{P}^2$ from image-plane coordinates
$(x_1, x_2)$. -/
@[expose] def ImagePlane.mkXY (x₁ x₂ : ℝ) : ImagePlane where
  val := vec3 x₁ x₂ 1
  third_eq_one := rfl

@[simp] theorem ImagePlane.coe_mk (v : EuclideanSpace ℝ (Fin 3)) (hv : v 2 = 1) :
    ((⟨v, hv⟩ : ImagePlane) : EuclideanSpace ℝ (Fin 3)) = v := rfl

@[simp] theorem ImagePlane.coe_mkXY (x₁ x₂ : ℝ) :
    (ImagePlane.mkXY x₁ x₂ : EuclideanSpace ℝ (Fin 3)) = vec3 x₁ x₂ 1 := rfl

@[simp] theorem ImagePlane.coe_apply_two (x : ImagePlane) :
    (x : EuclideanSpace ℝ (Fin 3)) 2 = 1 := x.third_eq_one

@[simp] theorem ImagePlane.mkXY_apply_zero (x₁ x₂ : ℝ) :
    (ImagePlane.mkXY x₁ x₂ : EuclideanSpace ℝ (Fin 3)) 0 = x₁ := rfl

@[simp] theorem ImagePlane.mkXY_apply_one (x₁ x₂ : ℝ) :
    (ImagePlane.mkXY x₁ x₂ : EuclideanSpace ℝ (Fin 3)) 1 = x₂ := rfl

/-! ### 3. Calibrated Stereo Camera Model -/

/-- Calibrated stereo camera pair with upper-triangular positive-diagonal intrinsic matrices
$K_l, K_r$, relative rotation $R \in \mathrm{SO}(3)$, and nonzero translation
$t \in \mathbb{R}^3 \setminus \{0\}$. -/
structure StereoCameraPair where
  /-- Left camera intrinsic matrix $K_l \in \mathbb{R}^{3 \times 3}$. -/
  kl : Matrix (Fin 3) (Fin 3) ℝ
  /-- Right camera intrinsic matrix $K_r \in \mathbb{R}^{3 \times 3}$. -/
  kr : Matrix (Fin 3) (Fin 3) ℝ
  /-- Relative rotation matrix $R \in \mathrm{SO}(3)$. -/
  rot : Matrix (Fin 3) (Fin 3) ℝ
  /-- Relative translation vector $t \in \mathbb{R}^3 \setminus \{0\}$. -/
  trans : EuclideanSpace ℝ (Fin 3)
  kl_spec : kl.IsUpperTriangularPosDiag
  kr_spec : kr.IsUpperTriangularPosDiag
  rot_mem_SO3 : rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  trans_ne_zero : trans ≠ 0

namespace StereoCameraPair

/-- Positive-depth perspective projection relation `\eqref{eq:model}`. -/
def IsProjection (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3))
    (x y : ImagePlane) (lamL lamR : ℝ) : Prop :=
  0 < lamL ∧ 0 < lamR ∧
    lamL • (x : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kl w ∧
    lamR • (y : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans)

@[simp] theorem isProjection_iff (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3))
    (x y : ImagePlane) (lamL lamR : ℝ) :
    cam.IsProjection w x y lamL lamR ↔
      0 < lamL ∧ 0 < lamR ∧
        lamL • (x : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kl w ∧
        lamR • (y : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans) :=
  Iff.rfl

/-- Unoriented projective incidence relation `\eqref{eq:model}` allowing arbitrary real scales. -/
def IsProjectiveRel (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3))
    (x y : ImagePlane) (lamL lamR : ℝ) : Prop :=
  lamL • (x : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kl w ∧
    lamR • (y : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans)

@[simp] theorem isProjectiveRel_iff (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3))
    (x y : ImagePlane) (lamL lamR : ℝ) :
    cam.IsProjectiveRel w x y lamL lamR ↔
      lamL • (x : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kl w ∧
        lamR • (y : EuclideanSpace ℝ (Fin 3)) = mulVec3 cam.kr (mulVec3 cam.rot w + cam.trans) :=
  Iff.rfl

/-- Visible 3D region $\mathcal{W} := \{w \in \mathbb{R}^3 : \langle w, e_3 \rangle > 0, \;
\langle R w + t, e_3 \rangle > 0\}$ (`\eqref{eq:front}`). -/
def visibleRegion (cam : StereoCameraPair) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | 0 < ⟪w, e3⟫ ∧ 0 < ⟪mulVec3 cam.rot w + cam.trans, e3⟫}

@[simp] theorem mem_visibleRegion_iff (cam : StereoCameraPair) (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ cam.visibleRegion ↔ 0 < ⟪w, e3⟫ ∧ 0 < ⟪mulVec3 cam.rot w + cam.trans, e3⟫ :=
  Iff.rfl

/-- Fundamental matrix $F := K_r^{-\top} T R K_l^{-1}$ (`\eqref{eq:fundamental_constraint}`). -/
@[expose] def fundamentalMatrix (cam : StereoCameraPair) : Matrix (Fin 3) (Fin 3) ℝ :=
  (cam.kr⁻¹)ᵀ * crossMatrix cam.trans * cam.rot * cam.kl⁻¹

theorem fundamentalMatrix_def (cam : StereoCameraPair) :
    cam.fundamentalMatrix = (cam.kr⁻¹)ᵀ * crossMatrix cam.trans * cam.rot * cam.kl⁻¹ := rfl

end StereoCameraPair

/-- General calibrated two-camera model `\eqref{eq:model_general}` (Remark 2.1). -/
structure GeneralCameraPair where
  /-- Left camera intrinsic matrix $K_l \in \mathbb{R}^{3 \times 3}$. -/
  kl : Matrix (Fin 3) (Fin 3) ℝ
  /-- Right camera intrinsic matrix $K_r \in \mathbb{R}^{3 \times 3}$. -/
  kr : Matrix (Fin 3) (Fin 3) ℝ
  /-- Left camera rotation matrix $R_l \in \mathrm{SO}(3)$. -/
  rotL : Matrix (Fin 3) (Fin 3) ℝ
  /-- Right camera rotation matrix $R_r \in \mathrm{SO}(3)$. -/
  rotR : Matrix (Fin 3) (Fin 3) ℝ
  /-- Left camera translation vector $t_l \in \mathbb{R}^3$. -/
  transL : EuclideanSpace ℝ (Fin 3)
  /-- Right camera translation vector $t_r \in \mathbb{R}^3$. -/
  transR : EuclideanSpace ℝ (Fin 3)
  kl_spec : kl.IsUpperTriangularPosDiag
  kr_spec : kr.IsUpperTriangularPosDiag
  rotL_mem_SO3 : rotL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  rotR_mem_SO3 : rotR ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  centers_distinct : transR ≠ mulVec3 (rotR * rotLᵀ) transL

/-- General perspective projection `\eqref{eq:model_general}` (Remark 2.1). -/
def GeneralCameraPair.IsGeneralProjection (gcam : GeneralCameraPair)
    (wTilde : EuclideanSpace ℝ (Fin 3)) (x y : ImagePlane) (lamL lamR : ℝ) : Prop :=
  0 < lamL ∧ 0 < lamR ∧
    lamL • (x : EuclideanSpace ℝ (Fin 3)) =
      mulVec3 gcam.kl (mulVec3 gcam.rotL wTilde + gcam.transL) ∧
    lamR • (y : EuclideanSpace ℝ (Fin 3)) =
      mulVec3 gcam.kr (mulVec3 gcam.rotR wTilde + gcam.transR)

@[simp] theorem GeneralCameraPair.isGeneralProjection_iff (gcam : GeneralCameraPair)
    (wTilde : EuclideanSpace ℝ (Fin 3)) (x y : ImagePlane) (lamL lamR : ℝ) :
    gcam.IsGeneralProjection wTilde x y lamL lamR ↔
      0 < lamL ∧ 0 < lamR ∧
        lamL • (x : EuclideanSpace ℝ (Fin 3)) =
          mulVec3 gcam.kl (mulVec3 gcam.rotL wTilde + gcam.transL) ∧
        lamR • (y : EuclideanSpace ℝ (Fin 3)) =
          mulVec3 gcam.kr (mulVec3 gcam.rotR wTilde + gcam.transR) :=
  Iff.rfl

end Papers.arxiv_2601_12423
