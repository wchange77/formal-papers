module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailin Xu, Hongxia Wang, Renmin Han,
   and Huanshui Zhang, "A novel algorithm for optimizing bundle adjustment in image sequence
   alignment", arXiv:2411.06343 (v2, 2025-04-01), https://arxiv.org/abs/2411.06343v2.
   Original paper copyright (c) 2024-2025 Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui
   Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical models, algorithms, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cryo-ET Camera Projection Model, Bundle Adjustment Cost, and Tilt-Series Triangulation

This module formalizes the cryo-electron tomography (cryo-ET) fiducial marker projection geometry,
reprojection residual, bundle adjustment nonlinear least-squares objective, average `L₁` evaluation
metric, gauge invariances, and multi-view triangulation positive-definiteness theory from
arXiv:2411.06343v2, together with the concrete Centriole and VEEV tilt-series schedules. All proofs
are carried out under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_06343.orthoProjP`: the `2 × 3` orthogonal projection matrix onto the first
  two
  coordinates, satisfying `orthoProjP * orthoProjPᵀ = 1` and `‖P p‖ ≤ ‖p‖`.
* `Papers.arxiv_2411_06343.rotAlpha`, `Papers.arxiv_2411_06343.rotBeta`,
  `Papers.arxiv_2411_06343.rotGamma`: the
  one-parameter rotation matrices in `SO(3)` and `SO(2)` governing cryo-ET projection geometry,
  together with orthogonality, determinant, group-homomorphism, inverse, and Euclidean isometry
  laws.
* `Papers.arxiv_2411_06343.CameraParams` and `Papers.arxiv_2411_06343.cryoProject`: the
  6-parameter cryo-ET
  camera vector `x_c = (s, α, β, γ, t₀, t₁)ᵀ`, its Euclidean coordinate equivalence, the 3D-to-2D
  projection map `h(x_c, x_p)`, smooth dependence (`ContDiff ℝ ⊤` in `x_p` and joint
  `ContDiffAt ℝ ⊤` away from `s = 0`), and exact 3D translation and global scale gauge invariances.
* `Papers.arxiv_2411_06343.reprojError`, `Papers.arxiv_2411_06343.IsVisibilityMask`,
  `Papers.arxiv_2411_06343.baCost`,
  `Papers.arxiv_2411_06343.baResidualVec`, `Papers.arxiv_2411_06343.baAvgL1Residual`: the 2D
  reprojection error,
  `{0, 1}` visibility indicator predicate, masked bundle adjustment objective, stacked residual
  vector representation, and average `L₁` residual bounded via Cauchy-Schwarz by `baCost`.
* `Papers.arxiv_2411_06343.baCameraLinear`, `Papers.arxiv_2411_06343.baPointHessian`,
  `Papers.arxiv_2411_06343.posDef_baPointHessian_of_tilt_pair`,
  `Papers.arxiv_2411_06343.centrioleUnitCameras`, `Papers.arxiv_2411_06343.veevUnitCameras`: the
  linear camera
  matrix, normal-equation `3 × 3` point Hessian, two-view tilt-angle positive-definiteness and
  triangulation injectivity criterion, and verification on the 64-view Centriole and 21-view VEEV
  tilt-series schedules.

## Source correspondence

* Orthogonal projection `P` and rotation matrices `R_α, R_β, R_γ` (Section 3.1, lines 161-190):
  `Papers.arxiv_2411_06343.orthoProjP`, `Papers.arxiv_2411_06343.rotAlpha`,
  `Papers.arxiv_2411_06343.rotBeta`,
  `Papers.arxiv_2411_06343.rotGamma`.
* Cryo-ET projection and reprojection equations `\label{op}` and `\label{rep}` (Section 3.1,
  lines 147-212): `Papers.arxiv_2411_06343.CameraParams`, `Papers.arxiv_2411_06343.cryoProject`.
* Reprojection error `\label{reperror}`, bundle adjustment objective `\label{BAcost}`, and average
  `L₁` residual `\label{l1res}` (Section 3.1, lines 214-239):
  `Papers.arxiv_2411_06343.reprojError`,
  `Papers.arxiv_2411_06343.IsVisibilityMask`, `Papers.arxiv_2411_06343.baCost`,
  `Papers.arxiv_2411_06343.baResidualVec`,
  `Papers.arxiv_2411_06343.baAvgL1Residual`.
* Multi-view triangulation and real tilt-series schedules (Section 3.1 line 196 and Section 4.1-4.2
  lines 398-441): `Papers.arxiv_2411_06343.baCameraLinear`,
  `Papers.arxiv_2411_06343.baPointHessian`,
  `Papers.arxiv_2411_06343.posDef_baPointHessian_of_tilt_pair`,
  `Papers.arxiv_2411_06343.cryoProject_injective_of_tilt_pair`,
  `Papers.arxiv_2411_06343.centrioleTiltDeg`, `Papers.arxiv_2411_06343.centrioleUnitCameras`,
  `Papers.arxiv_2411_06343.posDef_baPointHessian_centrioleUnitCameras`,
  `Papers.arxiv_2411_06343.veevTiltDeg`, `Papers.arxiv_2411_06343.veevUnitCameras`,
  `Papers.arxiv_2411_06343.posDef_baPointHessian_veevUnitCameras`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06343

open Matrix

/-! ### 1. Orthogonal Projection and Rotation Matrices -/

/-- The `2 × 3` orthogonal projection matrix `P` mapping `(X, Y, Z)ᵀ` to `(X, Y)ᵀ`. -/
def orthoProjP : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

theorem orthoProjP_def :
    orthoProjP = Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 :=
  rfl

@[simp, grind =]
theorem orthoProjP_apply (i : Fin 2) (j : Fin 3) :
    orthoProjP i j = if (i : ℕ) = (j : ℕ) then 1 else 0 :=
  rfl

/-- Explicit `(0, 0)` entry of `orthoProjP`. -/
theorem orthoProjP_zero_zero : orthoProjP 0 0 = 1 := rfl

/-- Explicit `(0, 1)` entry of `orthoProjP`. -/
theorem orthoProjP_zero_one : orthoProjP 0 1 = 0 := rfl

/-- Explicit `(0, 2)` entry of `orthoProjP`. -/
theorem orthoProjP_zero_two : orthoProjP 0 2 = 0 := rfl

/-- Explicit `(1, 0)` entry of `orthoProjP`. -/
theorem orthoProjP_one_zero : orthoProjP 1 0 = 0 := rfl

/-- Explicit `(1, 1)` entry of `orthoProjP`. -/
theorem orthoProjP_one_one : orthoProjP 1 1 = 1 := rfl

/-- Explicit `(1, 2)` entry of `orthoProjP`. -/
theorem orthoProjP_one_two : orthoProjP 1 2 = 0 := rfl

/-- The rows of `orthoProjP` are orthonormal: `P Pᵀ = I₂`. -/
@[simp]
theorem orthoProjP_mul_transpose : orthoProjP * orthoProjPᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =]
theorem orthoProjP_toEuclideanLin_zero (p : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin orthoProjP p 0 = p 0 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem orthoProjP_toEuclideanLin_one (p : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin orthoProjP p 1 = p 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Orthogonal projection onto the first two coordinates is a contraction in Euclidean norm. -/
theorem norm_orthoProjP_toEuclideanLin_le (p : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanLin orthoProjP p‖ ≤ ‖p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [orthoProjP_toEuclideanLin_zero, orthoProjP_toEuclideanLin_one]
  linarith [sq_nonneg (p 2)]

/-- Three-dimensional rotation matrix `R_α` around the first coordinate axis:
row 0 is `(1, 0, 0)`, row 1 is `(0, cos α, sin α)`, and row 2 is `(0, -sin α, cos α)`. -/
noncomputable def rotAlpha (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => Real.cos α
    | ⟨1, _⟩, ⟨2, _⟩ => Real.sin α
    | ⟨2, _⟩, ⟨1, _⟩ => -Real.sin α
    | ⟨2, _⟩, ⟨2, _⟩ => Real.cos α
    | _, _ => 0

theorem rotAlpha_def (α : ℝ) :
    rotAlpha α = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => Real.cos α
      | ⟨1, _⟩, ⟨2, _⟩ => Real.sin α
      | ⟨2, _⟩, ⟨1, _⟩ => -Real.sin α
      | ⟨2, _⟩, ⟨2, _⟩ => Real.cos α
      | _, _ => 0 :=
  rfl

@[simp, grind =] theorem rotAlpha_zero_zero (α : ℝ) : rotAlpha α 0 0 = 1 := rfl
@[simp, grind =] theorem rotAlpha_zero_one (α : ℝ) : rotAlpha α 0 1 = 0 := rfl
@[simp, grind =] theorem rotAlpha_zero_two (α : ℝ) : rotAlpha α 0 2 = 0 := rfl
@[simp, grind =] theorem rotAlpha_one_zero (α : ℝ) : rotAlpha α 1 0 = 0 := rfl
@[simp, grind =] theorem rotAlpha_one_one (α : ℝ) : rotAlpha α 1 1 = Real.cos α := rfl
@[simp, grind =] theorem rotAlpha_one_two (α : ℝ) : rotAlpha α 1 2 = Real.sin α := rfl
@[simp, grind =] theorem rotAlpha_two_zero (α : ℝ) : rotAlpha α 2 0 = 0 := rfl
@[simp, grind =] theorem rotAlpha_two_one (α : ℝ) : rotAlpha α 2 1 = -Real.sin α := rfl
@[simp, grind =] theorem rotAlpha_two_two (α : ℝ) : rotAlpha α 2 2 = Real.cos α := rfl

/-- Three-dimensional tilt rotation matrix `R_β` around the second coordinate axis:
row 0 is `(cos β, 0, -sin β)`, row 1 is `(0, 1, 0)`, and row 2 is `(sin β, 0, cos β)`. -/
noncomputable def rotBeta (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos β
    | ⟨0, _⟩, ⟨2, _⟩ => -Real.sin β
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨2, _⟩, ⟨0, _⟩ => Real.sin β
    | ⟨2, _⟩, ⟨2, _⟩ => Real.cos β
    | _, _ => 0

theorem rotBeta_def (β : ℝ) :
    rotBeta β = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => Real.cos β
      | ⟨0, _⟩, ⟨2, _⟩ => -Real.sin β
      | ⟨1, _⟩, ⟨1, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => Real.sin β
      | ⟨2, _⟩, ⟨2, _⟩ => Real.cos β
      | _, _ => 0 :=
  rfl

@[simp, grind =] theorem rotBeta_zero_zero (β : ℝ) : rotBeta β 0 0 = Real.cos β := rfl
@[simp, grind =] theorem rotBeta_zero_one (β : ℝ) : rotBeta β 0 1 = 0 := rfl
@[simp, grind =] theorem rotBeta_zero_two (β : ℝ) : rotBeta β 0 2 = -Real.sin β := rfl
@[simp, grind =] theorem rotBeta_one_zero (β : ℝ) : rotBeta β 1 0 = 0 := rfl
@[simp, grind =] theorem rotBeta_one_one (β : ℝ) : rotBeta β 1 1 = 1 := rfl
@[simp, grind =] theorem rotBeta_one_two (β : ℝ) : rotBeta β 1 2 = 0 := rfl
@[simp, grind =] theorem rotBeta_two_zero (β : ℝ) : rotBeta β 2 0 = Real.sin β := rfl
@[simp, grind =] theorem rotBeta_two_one (β : ℝ) : rotBeta β 2 1 = 0 := rfl
@[simp, grind =] theorem rotBeta_two_two (β : ℝ) : rotBeta β 2 2 = Real.cos β := rfl

/-- Two-dimensional in-plane rotation matrix `R_γ`:
row 0 is `(cos γ, sin γ)` and row 1 is `(-sin γ, cos γ)`. -/
noncomputable def rotGamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos γ
    | ⟨0, _⟩, ⟨1, _⟩ => Real.sin γ
    | ⟨1, _⟩, ⟨0, _⟩ => -Real.sin γ
    | ⟨1, _⟩, ⟨1, _⟩ => Real.cos γ

theorem rotGamma_def (γ : ℝ) :
    rotGamma γ = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => Real.cos γ
      | ⟨0, _⟩, ⟨1, _⟩ => Real.sin γ
      | ⟨1, _⟩, ⟨0, _⟩ => -Real.sin γ
      | ⟨1, _⟩, ⟨1, _⟩ => Real.cos γ :=
  rfl

@[simp, grind =] theorem rotGamma_zero_zero (γ : ℝ) : rotGamma γ 0 0 = Real.cos γ := rfl
@[simp, grind =] theorem rotGamma_zero_one (γ : ℝ) : rotGamma γ 0 1 = Real.sin γ := rfl
@[simp, grind =] theorem rotGamma_one_zero (γ : ℝ) : rotGamma γ 1 0 = -Real.sin γ := rfl
@[simp, grind =] theorem rotGamma_one_one (γ : ℝ) : rotGamma γ 1 1 = Real.cos γ := rfl

/-- Transposing `rotAlpha α` negates the angle. -/
theorem rotAlpha_transpose (α : ℝ) : (rotAlpha α)ᵀ = rotAlpha (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Transposing `rotBeta β` negates the angle. -/
theorem rotBeta_transpose (β : ℝ) : (rotBeta β)ᵀ = rotBeta (-β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Transposing `rotGamma γ` negates the angle. -/
theorem rotGamma_transpose (γ : ℝ) : (rotGamma γ)ᵀ = rotGamma (-γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- One-parameter identity law `R_α(0) = I₃`. -/
@[simp]
theorem rotAlpha_zero : rotAlpha 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- One-parameter group law `R_α(α₁ + α₂) = R_α(α₁) R_α(α₂)`. -/
theorem rotAlpha_add (α₁ α₂ : ℝ) : rotAlpha (α₁ + α₂) = rotAlpha α₁ * rotAlpha α₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- Right orthogonality `R_α R_αᵀ = I₃`. -/
@[simp]
theorem rotAlpha_mul_transpose (α : ℝ) : rotAlpha α * (rotAlpha α)ᵀ = 1 := by
  rw [rotAlpha_transpose, ← rotAlpha_add, add_neg_cancel, rotAlpha_zero]

/-- Left orthogonality `R_αᵀ R_α = I₃`. -/
@[simp]
theorem transpose_mul_rotAlpha (α : ℝ) : (rotAlpha α)ᵀ * rotAlpha α = 1 := by
  rw [rotAlpha_transpose, ← rotAlpha_add, neg_add_cancel, rotAlpha_zero]

/-- Unit determinant `det(R_α) = 1`. -/
@[simp]
theorem det_rotAlpha (α : ℝ) : (rotAlpha α).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotAlpha_zero_zero, rotAlpha_zero_one, rotAlpha_zero_two, rotAlpha_one_zero,
    rotAlpha_one_one, rotAlpha_one_two, rotAlpha_two_zero, rotAlpha_two_one, rotAlpha_two_two]
  linear_combination Real.cos_sq_add_sin_sq α

/-- Membership of `rotAlpha α` in `SO(3)`. -/
theorem rotAlpha_mem_specialOrthogonalGroup (α : ℝ) :
    rotAlpha α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rotAlpha_mul_transpose α, det_rotAlpha α⟩

/-- Unconditional invertibility of `rotAlpha α`. -/
theorem isUnit_rotAlpha (α : ℝ) : IsUnit (rotAlpha α) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rotAlpha]
  exact isUnit_one

/-- Matrix inverse of `rotAlpha α` equals its transpose. -/
theorem rotAlpha_inv_eq_transpose (α : ℝ) : (rotAlpha α)⁻¹ = (rotAlpha α)ᵀ :=
  Matrix.inv_eq_right_inv (rotAlpha_mul_transpose α)

/-- Matrix inverse of `rotAlpha α` equals `rotAlpha (-α)`. -/
@[simp]
theorem rotAlpha_inv (α : ℝ) : (rotAlpha α)⁻¹ = rotAlpha (-α) := by
  rw [rotAlpha_inv_eq_transpose, rotAlpha_transpose]

/-- One-parameter identity law `R_β(0) = I₃`. -/
@[simp]
theorem rotBeta_zero : rotBeta 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- One-parameter group law `R_β(β₁ + β₂) = R_β(β₁) R_β(β₂)`. -/
theorem rotBeta_add (β₁ β₂ : ℝ) : rotBeta (β₁ + β₂) = rotBeta β₁ * rotBeta β₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- Right orthogonality `R_β R_βᵀ = I₃`. -/
@[simp]
theorem rotBeta_mul_transpose (β : ℝ) : rotBeta β * (rotBeta β)ᵀ = 1 := by
  rw [rotBeta_transpose, ← rotBeta_add, add_neg_cancel, rotBeta_zero]

/-- Left orthogonality `R_βᵀ R_β = I₃`. -/
@[simp]
theorem transpose_mul_rotBeta (β : ℝ) : (rotBeta β)ᵀ * rotBeta β = 1 := by
  rw [rotBeta_transpose, ← rotBeta_add, neg_add_cancel, rotBeta_zero]

/-- Unit determinant `det(R_β) = 1`. -/
@[simp]
theorem det_rotBeta (β : ℝ) : (rotBeta β).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotBeta_zero_zero, rotBeta_zero_one, rotBeta_zero_two, rotBeta_one_zero,
    rotBeta_one_one, rotBeta_one_two, rotBeta_two_zero, rotBeta_two_one, rotBeta_two_two]
  linear_combination Real.cos_sq_add_sin_sq β

/-- Membership of `rotBeta β` in `SO(3)`. -/
theorem rotBeta_mem_specialOrthogonalGroup (β : ℝ) :
    rotBeta β ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rotBeta_mul_transpose β, det_rotBeta β⟩

/-- Unconditional invertibility of `rotBeta β`. -/
theorem isUnit_rotBeta (β : ℝ) : IsUnit (rotBeta β) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rotBeta]
  exact isUnit_one

/-- Matrix inverse of `rotBeta β` equals its transpose. -/
theorem rotBeta_inv_eq_transpose (β : ℝ) : (rotBeta β)⁻¹ = (rotBeta β)ᵀ :=
  Matrix.inv_eq_right_inv (rotBeta_mul_transpose β)

/-- Matrix inverse of `rotBeta β` equals `rotBeta (-β)`. -/
@[simp]
theorem rotBeta_inv (β : ℝ) : (rotBeta β)⁻¹ = rotBeta (-β) := by
  rw [rotBeta_inv_eq_transpose, rotBeta_transpose]

/-- One-parameter identity law `R_γ(0) = I₂`. -/
@[simp]
theorem rotGamma_zero : rotGamma 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- One-parameter group law `R_γ(γ₁ + γ₂) = R_γ(γ₁) R_γ(γ₂)`. -/
theorem rotGamma_add (γ₁ γ₂ : ℝ) : rotGamma (γ₁ + γ₂) = rotGamma γ₁ * rotGamma γ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Right orthogonality `R_γ R_γᵀ = I₂`. -/
@[simp]
theorem rotGamma_mul_transpose (γ : ℝ) : rotGamma γ * (rotGamma γ)ᵀ = 1 := by
  rw [rotGamma_transpose, ← rotGamma_add, add_neg_cancel, rotGamma_zero]

/-- Left orthogonality `R_γᵀ R_γ = I₂`. -/
@[simp]
theorem transpose_mul_rotGamma (γ : ℝ) : (rotGamma γ)ᵀ * rotGamma γ = 1 := by
  rw [rotGamma_transpose, ← rotGamma_add, neg_add_cancel, rotGamma_zero]

/-- Unit determinant `det(R_γ) = 1`. -/
@[simp]
theorem det_rotGamma (γ : ℝ) : (rotGamma γ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotGamma_zero_zero, rotGamma_zero_one, rotGamma_one_zero, rotGamma_one_one]
  linear_combination Real.cos_sq_add_sin_sq γ

/-- Membership of `rotGamma γ` in `SO(2)`. -/
theorem rotGamma_mem_specialOrthogonalGroup (γ : ℝ) :
    rotGamma γ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rotGamma_mul_transpose γ, det_rotGamma γ⟩

/-- Unconditional invertibility of `rotGamma γ` for every real angle `γ`. -/
theorem isUnit_rotGamma (γ : ℝ) : IsUnit (rotGamma γ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rotGamma]
  exact isUnit_one

/-- Matrix inverse of `rotGamma γ` equals its transpose. -/
theorem rotGamma_inv_eq_transpose (γ : ℝ) : (rotGamma γ)⁻¹ = (rotGamma γ)ᵀ :=
  Matrix.inv_eq_right_inv (rotGamma_mul_transpose γ)

/-- Matrix inverse of `rotGamma γ` equals `rotGamma (-γ)`. -/
@[simp]
theorem rotGamma_inv (γ : ℝ) : (rotGamma γ)⁻¹ = rotGamma (-γ) := by
  rw [rotGamma_inv_eq_transpose, rotGamma_transpose]

private lemma norm_toEuclideanLin_of_transpose_mul_self {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * A = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hdot : (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hA,
      Matrix.vecMul_one]
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct, sq] using hdot

/-- Applying `(rotGamma γ)⁻¹` preserves the 2D Euclidean norm. -/
theorem norm_rotGamma_inv_toEuclideanLin (γ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin (rotGamma γ)⁻¹ q‖ = ‖q‖ := by
  rw [rotGamma_inv]
  exact norm_toEuclideanLin_of_transpose_mul_self (transpose_mul_rotGamma (-γ)) q

/-- Applying the combined 3D rotation `rotBeta β * rotAlpha α` preserves the 3D Euclidean norm. -/
theorem norm_rotBeta_mul_rotAlpha_toEuclideanLin (β α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanLin (rotBeta β * rotAlpha α) p‖ = ‖p‖ := by
  refine norm_toEuclideanLin_of_transpose_mul_self ?_ p
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotBeta β)ᵀ,
    transpose_mul_rotBeta, Matrix.one_mul, transpose_mul_rotAlpha]

/-! ### 2. Camera Parameters and Cryo-ET Projection Map -/

/-- Six-dimensional camera parameter tuple `x_c = (s, α, β, γ, t₀, t₁)ᵀ` in the cryo-electron
tomography projection model. -/
@[ext]
structure CameraParams where
  /-- Image scale change parameter `s`. -/
  s : ℝ
  /-- First 3D Euler angle `α`. -/
  α : ℝ
  /-- Second 3D tilt Euler angle `β`. -/
  β : ℝ
  /-- In-plane 2D rotation angle `γ`. -/
  γ : ℝ
  /-- First component `t₀` of the 2D translation vector `t`. -/
  t₀ : ℝ
  /-- Second component `t₁` of the 2D translation vector `t`. -/
  t₁ : ℝ

namespace CameraParams

/-- Two-dimensional translation vector `t = (t₀, t₁)ᵀ` in `EuclideanSpace ℝ (Fin 2)`. -/
def translationVec (xc : CameraParams) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![xc.t₀, xc.t₁]

theorem translationVec_def (xc : CameraParams) :
    xc.translationVec = WithLp.toLp 2 ![xc.t₀, xc.t₁] :=
  rfl

@[simp, grind =]
theorem translationVec_zero (xc : CameraParams) : xc.translationVec 0 = xc.t₀ := rfl

@[simp, grind =]
theorem translationVec_one (xc : CameraParams) : xc.translationVec 1 = xc.t₁ := rfl

/-- Embeds `CameraParams` into `EuclideanSpace ℝ (Fin 6)` in the canonical parameter order
`(s, α, β, γ, t₀, t₁)`. -/
def toEuclidean (xc : CameraParams) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![xc.s, xc.α, xc.β, xc.γ, xc.t₀, xc.t₁]

theorem toEuclidean_def (xc : CameraParams) :
    xc.toEuclidean = WithLp.toLp 2 ![xc.s, xc.α, xc.β, xc.γ, xc.t₀, xc.t₁] :=
  rfl

@[simp, grind =] theorem toEuclidean_zero (xc : CameraParams) : xc.toEuclidean 0 = xc.s := rfl
@[simp, grind =] theorem toEuclidean_one (xc : CameraParams) : xc.toEuclidean 1 = xc.α := rfl
@[simp, grind =] theorem toEuclidean_two (xc : CameraParams) : xc.toEuclidean 2 = xc.β := rfl
@[simp, grind =] theorem toEuclidean_three (xc : CameraParams) : xc.toEuclidean 3 = xc.γ := rfl
@[simp, grind =] theorem toEuclidean_four (xc : CameraParams) : xc.toEuclidean 4 = xc.t₀ := rfl
@[simp, grind =] theorem toEuclidean_five (xc : CameraParams) : xc.toEuclidean 5 = xc.t₁ := rfl

/-- Reconstructs `CameraParams` from a vector in `EuclideanSpace ℝ (Fin 6)`. -/
def ofEuclidean (v : EuclideanSpace ℝ (Fin 6)) : CameraParams where
  s := v 0
  α := v 1
  β := v 2
  γ := v 3
  t₀ := v 4
  t₁ := v 5

theorem ofEuclidean_def (v : EuclideanSpace ℝ (Fin 6)) :
    ofEuclidean v = ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩ :=
  rfl

@[simp, grind =] theorem ofEuclidean_s (v : EuclideanSpace ℝ (Fin 6)) : (ofEuclidean v).s = v 0 :=
  rfl
@[simp, grind =] theorem ofEuclidean_α (v : EuclideanSpace ℝ (Fin 6)) : (ofEuclidean v).α = v 1 :=
  rfl
@[simp, grind =] theorem ofEuclidean_β (v : EuclideanSpace ℝ (Fin 6)) : (ofEuclidean v).β = v 2 :=
  rfl
@[simp, grind =] theorem ofEuclidean_γ (v : EuclideanSpace ℝ (Fin 6)) : (ofEuclidean v).γ = v 3 :=
  rfl
@[simp, grind =] theorem ofEuclidean_t₀ (v : EuclideanSpace ℝ (Fin 6)) :
    (ofEuclidean v).t₀ = v 4 := rfl
@[simp, grind =] theorem ofEuclidean_t₁ (v : EuclideanSpace ℝ (Fin 6)) :
    (ofEuclidean v).t₁ = v 5 := rfl

/-- Left inverse identity `ofEuclidean (toEuclidean xc) = xc`. -/
@[simp, grind =]
theorem ofEuclidean_toEuclidean (xc : CameraParams) : ofEuclidean xc.toEuclidean = xc := by
  ext <;> rfl

/-- Right inverse identity `toEuclidean (ofEuclidean v) = v`. -/
@[simp, grind =]
theorem toEuclidean_ofEuclidean (v : EuclideanSpace ℝ (Fin 6)) :
    (ofEuclidean v).toEuclidean = v := by
  ext i
  fin_cases i <;> rfl

end CameraParams

/-- Cryo-ET camera projection map `h(x_c, x_p) = R_γ⁻¹ ((1 / s) P R_β R_α x_p - t)` mapping a 3D
fiducial marker `xp` to its 2D image coordinates under camera parameters `xc`. -/
noncomputable def cryoProject (xc : CameraParams) (xp : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (rotGamma xc.γ)⁻¹
    ((1 / xc.s) • Matrix.toEuclideanLin (orthoProjP * rotBeta xc.β * rotAlpha xc.α) xp -
      xc.translationVec)

theorem cryoProject_def (xc : CameraParams) (xp : EuclideanSpace ℝ (Fin 3)) :
    cryoProject xc xp =
      Matrix.toEuclideanLin (rotGamma xc.γ)⁻¹
        ((1 / xc.s) • Matrix.toEuclideanLin (orthoProjP * rotBeta xc.β * rotAlpha xc.α) xp -
          xc.translationVec) :=
  rfl

/-- Rewriting `cryoProject` using `R_γ⁻¹ = R_{-γ}` without matrix inversion. -/
theorem cryoProject_eq_rotGamma_neg (xc : CameraParams) (xp : EuclideanSpace ℝ (Fin 3)) :
    cryoProject xc xp =
      Matrix.toEuclideanLin (rotGamma (-xc.γ))
        ((1 / xc.s) • Matrix.toEuclideanLin (orthoProjP * rotBeta xc.β * rotAlpha xc.α) xp -
          xc.translationVec) := by
  rw [cryoProject_def, rotGamma_inv]

/-- Explicit first image coordinate `u = (cryoProject xc xp) 0`. -/
theorem cryoProject_zero (xc : CameraParams) (xp : EuclideanSpace ℝ (Fin 3)) :
    cryoProject xc xp 0 =
      Real.cos xc.γ *
          ((1 / xc.s) *
              (Real.cos xc.β * xp 0 + Real.sin xc.β * Real.sin xc.α * xp 1 -
                Real.sin xc.β * Real.cos xc.α * xp 2) -
            xc.t₀) -
        Real.sin xc.γ *
          ((1 / xc.s) * (Real.cos xc.α * xp 1 + Real.sin xc.α * xp 2) - xc.t₁) := by
  rw [cryoProject_eq_rotGamma_neg]
  simp only [Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    CameraParams.translationVec_zero, CameraParams.translationVec_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, WithLp.ofLp_toLp]
  simp only [rotGamma_zero_zero, rotGamma_zero_one, Real.cos_neg, Real.sin_neg,
    orthoProjP_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, reduceIte,
    Nat.reduceEqDiff, rotBeta_zero_zero, rotBeta_zero_one, rotBeta_zero_two, rotBeta_one_zero,
    rotBeta_one_one, rotBeta_one_two, rotAlpha_zero_zero, rotAlpha_zero_one, rotAlpha_zero_two,
    rotAlpha_one_zero, rotAlpha_one_one, rotAlpha_one_two, rotAlpha_two_zero, rotAlpha_two_one,
    rotAlpha_two_two]
  ring

/-- Explicit second image coordinate `v = (cryoProject xc xp) 1`. -/
theorem cryoProject_one (xc : CameraParams) (xp : EuclideanSpace ℝ (Fin 3)) :
    cryoProject xc xp 1 =
      Real.sin xc.γ *
          ((1 / xc.s) *
              (Real.cos xc.β * xp 0 + Real.sin xc.β * Real.sin xc.α * xp 1 -
                Real.sin xc.β * Real.cos xc.α * xp 2) -
            xc.t₀) +
        Real.cos xc.γ *
          ((1 / xc.s) * (Real.cos xc.α * xp 1 + Real.sin xc.α * xp 2) - xc.t₁) := by
  rw [cryoProject_eq_rotGamma_neg]
  simp only [Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    CameraParams.translationVec_zero, CameraParams.translationVec_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, WithLp.ofLp_toLp]
  simp only [rotGamma_one_zero, rotGamma_one_one, Real.cos_neg, Real.sin_neg,
    orthoProjP_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, reduceIte,
    Nat.reduceEqDiff, rotBeta_zero_zero, rotBeta_zero_one, rotBeta_zero_two, rotBeta_one_zero,
    rotBeta_one_one, rotBeta_one_two, rotAlpha_zero_zero, rotAlpha_zero_one, rotAlpha_zero_two,
    rotAlpha_one_zero, rotAlpha_one_one, rotAlpha_one_two, rotAlpha_two_zero, rotAlpha_two_one,
    rotAlpha_two_two]
  ring

/-- For fixed camera parameters `xc`, the projection map `xp ↦ cryoProject xc xp` is smooth
(`ContDiff ℝ ⊤`, i.e., real-analytic) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_cryoProject (xc : CameraParams) :
    ContDiff ℝ ⊤ (fun xp ↦ cryoProject xc xp) := by
  refine contDiff_piLp' 2 (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp_rw [cryoProject_zero, one_div]
    fun_prop
  · simp_rw [cryoProject_one, one_div]
    fun_prop

/-- Joint smoothness (`ContDiffAt ℝ ⊤`) of `(xcVec, xp) ↦ cryoProject (ofEuclidean xcVec) xp` at
every point `(xcVec, xp)` with nonzero scale `xcVec 0 ≠ 0`. -/
theorem contDiffAt_cryoProject (xcVec : EuclideanSpace ℝ (Fin 6))
    (xp : EuclideanSpace ℝ (Fin 3)) (hs : xcVec 0 ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 3) ↦
        cryoProject (CameraParams.ofEuclidean q.1) q.2)
      (xcVec, xp) := by
  refine contDiffAt_piLp' 2 (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp_rw [cryoProject_zero, one_div, CameraParams.ofEuclidean_s, CameraParams.ofEuclidean_α,
      CameraParams.ofEuclidean_β, CameraParams.ofEuclidean_γ, CameraParams.ofEuclidean_t₀,
      CameraParams.ofEuclidean_t₁]
    fun_prop (disch := exact hs)
  · simp_rw [cryoProject_one, one_div, CameraParams.ofEuclidean_s, CameraParams.ofEuclidean_α,
      CameraParams.ofEuclidean_β, CameraParams.ofEuclidean_γ, CameraParams.ofEuclidean_t₀,
      CameraParams.ofEuclidean_t₁]
    fun_prop (disch := exact hs)

/-- **3D translation gauge invariance** of `cryoProject`: translating all 3D point coordinates by
`Δp` and shifting the 2D camera translation `t` by `(1 / s) P R_β R_α Δp` leaves every projected
2D coordinate unchanged. -/
theorem cryoProject_translation_gauge (xc : CameraParams)
    (xp Δp : EuclideanSpace ℝ (Fin 3)) :
    cryoProject
        { xc with
          t₀ := xc.t₀ +
            ((1 / xc.s) • Matrix.toEuclideanLin (orthoProjP * rotBeta xc.β * rotAlpha xc.α) Δp) 0
          t₁ := xc.t₁ +
            ((1 / xc.s) • Matrix.toEuclideanLin (orthoProjP * rotBeta xc.β * rotAlpha xc.α) Δp) 1 }
        (xp + Δp) =
      cryoProject xc xp := by
  simp only [cryoProject_def]
  congr 1
  ext i
  fin_cases i <;>
    simp [map_add, smul_add, CameraParams.translationVec_zero, CameraParams.translationVec_one]

/-- **Global scale gauge invariance** of `cryoProject`: simultaneously scaling camera scale
`s ↦ κ * s` and 3D point coordinates `xp ↦ κ • xp` for any nonzero `κ ≠ 0` leaves every projected
2D coordinate unchanged. -/
theorem cryoProject_scale_gauge {κ : ℝ} (hκ : κ ≠ 0) (xc : CameraParams)
    (xp : EuclideanSpace ℝ (Fin 3)) :
    cryoProject { xc with s := κ * xc.s } (κ • xp) = cryoProject xc xp := by
  simp only [cryoProject_def]
  congr 1
  have hscale : (1 / (κ * xc.s)) * κ = 1 / xc.s := by
    rw [one_div_mul_eq_div, mul_comm κ xc.s, div_mul_eq_div_div_swap, div_self hκ, one_div]
  rw [map_smul, smul_smul, hscale]
  rfl

/-! ### 3. Reprojection Error, Bundle Adjustment Cost, and L1 Residual -/

/-- Two-dimensional reprojection error `e = z - h(x_c, x_p)` between an observed marker position `z`
and its model reprojection `cryoProject xc xp`. -/
noncomputable def reprojError (z : EuclideanSpace ℝ (Fin 2)) (xc : CameraParams)
    (xp : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  z - cryoProject xc xp

theorem reprojError_def (z : EuclideanSpace ℝ (Fin 2)) (xc : CameraParams)
    (xp : EuclideanSpace ℝ (Fin 3)) :
    reprojError z xc xp = z - cryoProject xc xp :=
  rfl

@[simp, grind =]
theorem reprojError_apply (z : EuclideanSpace ℝ (Fin 2)) (xc : CameraParams)
    (xp : EuclideanSpace ℝ (Fin 3)) (r : Fin 2) :
    reprojError z xc xp r = z r - cryoProject xc xp r :=
  rfl

@[simp]
theorem reprojError_eq_zero_iff (z : EuclideanSpace ℝ (Fin 2)) (xc : CameraParams)
    (xp : EuclideanSpace ℝ (Fin 3)) :
    reprojError z xc xp = 0 ↔ cryoProject xc xp = z := by
  rw [reprojError_def, sub_eq_zero, eq_comm]

/-- Predicate asserting that `δ : Fin n → Fin m → ℝ` is a binary `{0, 1}` visibility indicator mask
across `n` 3D fiducial markers and `m` projection images. -/
def IsVisibilityMask {n m : ℕ} (δ : Fin n → Fin m → ℝ) : Prop :=
  ∀ i j, δ i j = 0 ∨ δ i j = 1

theorem isVisibilityMask_def {n m : ℕ} (δ : Fin n → Fin m → ℝ) :
    IsVisibilityMask δ = ∀ i j, δ i j = 0 ∨ δ i j = 1 :=
  rfl

@[simp, grind =]
theorem isVisibilityMask_iff {n m : ℕ} {δ : Fin n → Fin m → ℝ} :
    IsVisibilityMask δ ↔ ∀ i j, δ i j = 0 ∨ δ i j = 1 :=
  Iff.rfl

/-- The all-ones array (full visibility of every marker in every image) is a valid visibility
mask. -/
theorem isVisibilityMask_const_one {n m : ℕ} :
    IsVisibilityMask (fun (_ : Fin n) (_ : Fin m) ↦ (1 : ℝ)) :=
  fun _ _ ↦ Or.inr rfl

/-- Every entry of a `{0, 1}` visibility mask is nonnegative. -/
theorem IsVisibilityMask.nonneg {n m : ℕ} {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (i : Fin n) (j : Fin m) : 0 ≤ δ i j := by
  rcases hδ i j with h | h <;> simp [h]

/-- Every entry of a `{0, 1}` visibility mask is idempotent: `(δ i j)² = δ i j`. -/
theorem IsVisibilityMask.sq_eq_self {n m : ℕ} {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (i : Fin n) (j : Fin m) : (δ i j) ^ 2 = δ i j := by
  rcases hδ i j with h | h <;> simp [h]

/-- Bundle adjustment nonlinear least-squares cost function
`(1 / 2) ∑_{i=1}^n ∑_{j=1}^m ‖z_{ij} - h(x_{c_j}, x_{p_i})‖² δ_{ij}`. -/
noncomputable def baCost {n m : ℕ} (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    (δ : Fin n → Fin m → ℝ) (xc : Fin m → CameraParams)
    (xp : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin m, ‖reprojError (z i j) (xc j) (xp i)‖ ^ 2 * δ i j

theorem baCost_def {n m : ℕ} (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    (δ : Fin n → Fin m → ℝ) (xc : Fin m → CameraParams)
    (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    baCost z δ xc xp =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin m, ‖reprojError (z i j) (xc j) (xp i)‖ ^ 2 * δ i j :=
  rfl

/-- Under a `{0, 1}` visibility mask, the bundle adjustment cost is nonnegative. -/
theorem baCost_nonneg {n m : ℕ} (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    {δ : Fin n → Fin m → ℝ} (hδ : IsVisibilityMask δ) (xc : Fin m → CameraParams)
    (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ baCost z δ xc xp := by
  rw [baCost_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hδ.nonneg i j)

/-- Under a `{0, 1}` visibility mask, the bundle adjustment cost vanishes if and only if every
visible observation (`δ i j = 1`) has zero reprojection error
(`cryoProject (xc j) (xp i) = z i j`). -/
theorem baCost_eq_zero_iff {n m : ℕ} (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    {δ : Fin n → Fin m → ℝ} (hδ : IsVisibilityMask δ) (xc : Fin m → CameraParams)
    (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    baCost z δ xc xp = 0 ↔ ∀ i j, δ i j = 1 → cryoProject (xc j) (xp i) = z i j := by
  rw [baCost_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hδ.nonneg i j)]
  simp_rw [Finset.mem_univ, true_imp_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i ↦ ?_⟩
  · have hij0 := (Finset.sum_eq_zero_iff_of_nonneg
      fun j' _ ↦ mul_nonneg (sq_nonneg _) (hδ.nonneg i j')).mp (h i) j (Finset.mem_univ j)
    rw [hij, mul_one, sq_eq_zero_iff, norm_eq_zero, reprojError_eq_zero_iff] at hij0
    exact hij0
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hδ i j with h0 | h1
    · simp [h0]
    · simp [h1, h i j h1]

/-- Canonical equivalence flattening `(point, image, coord)` triples in `(Fin n × Fin m) × Fin 2`
into `Fin (n * m * 2)`. -/
def baResidualIndexEquiv (n m : ℕ) : (Fin n × Fin m) × Fin 2 ≃ Fin (n * m * 2) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- Stacked `2 m n`-dimensional residual vector `φ(x) ∈ EuclideanSpace ℝ (Fin (n * m * 2))` whose
`(i, j, r)` coordinate is `δ i j * reprojError (z i j) (xc j) (xp i) r`. -/
noncomputable def baResidualVec {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin (n * m * 2)) :=
  WithLp.toLp 2 fun k ↦
    let ijr := (baResidualIndexEquiv n m).symm k
    δ ijr.1.1 ijr.1.2 * reprojError (z ijr.1.1 ijr.1.2) (xc ijr.1.2) (xp ijr.1.1) ijr.2

theorem baResidualVec_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    baResidualVec z δ xc xp =
      WithLp.toLp 2 fun k ↦
        let ijr := (baResidualIndexEquiv n m).symm k
        δ ijr.1.1 ijr.1.2 * reprojError (z ijr.1.1 ijr.1.2) (xc ijr.1.2) (xp ijr.1.1) ijr.2 :=
  rfl

@[simp, grind =]
theorem baResidualVec_apply_equiv {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) (δ : Fin n → Fin m → ℝ)
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3))
    (i : Fin n) (j : Fin m) (r : Fin 2) :
    baResidualVec z δ xc xp (baResidualIndexEquiv n m ((i, j), r)) =
      δ i j * reprojError (z i j) (xc j) (xp i) r := by
  simp [baResidualVec_def]

/-- Whenever `δ` is a `{0, 1}` visibility mask, the standard nonlinear least-squares objective
`(1 / 2) ‖φ(x)‖²` on `baResidualVec` equals `baCost`. -/
theorem half_norm_baResidualVec_sq_eq_baCost {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2)) {δ : Fin n → Fin m → ℝ}
    (hδ : IsVisibilityMask δ) (xc : Fin m → CameraParams)
    (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) * ‖baResidualVec z δ xc xp‖ ^ 2 = baCost z δ xc xp := by
  rw [baCost_def, EuclideanSpace.real_norm_sq_eq]
  congr 1
  rw [← (baResidualIndexEquiv n m).sum_comp (fun k ↦ (baResidualVec z δ xc xp k) ^ 2)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [baResidualVec_apply_equiv, mul_pow, ← Finset.mul_sum, hδ.sq_eq_self i j]
  rw [EuclideanSpace.real_norm_sq_eq, mul_comm]

/-- Average `L₁` reprojection residual metric
`L₁ = (1 / (2 m n)) ∑_{i=1}^n ∑_{j=1}^m ‖z_{ij} - h(x_{c_j}, x_{p_i})‖₁`. -/
noncomputable def baAvgL1Residual {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (2 * (m : ℝ) * (n : ℝ))) *
    ∑ i : Fin n, ∑ j : Fin m,
      (|reprojError (z i j) (xc j) (xp i) 0| + |reprojError (z i j) (xc j) (xp i) 1|)

theorem baAvgL1Residual_def {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    baAvgL1Residual z xc xp =
      (1 / (2 * (m : ℝ) * (n : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin m,
          (|reprojError (z i j) (xc j) (xp i) 0| + |reprojError (z i j) (xc j) (xp i) 1|) :=
  rfl

/-- The average `L₁` residual is always nonnegative. -/
theorem baAvgL1Residual_nonneg {n m : ℕ}
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ baAvgL1Residual z xc xp := by
  rw [baAvgL1Residual_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- For nonempty point and image sets (`0 < m` and `0 < n`), `baAvgL1Residual` vanishes if and only
if every marker-image pair has exact reprojection `cryoProject (xc j) (xp i) = z i j`. -/
theorem baAvgL1Residual_eq_zero_iff {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    baAvgL1Residual z xc xp = 0 ↔ ∀ i j, cryoProject (xc j) (xp i) = z i j := by
  have hden : (1 / (2 * (m : ℝ) * (n : ℝ))) ≠ 0 := by positivity
  rw [baAvgL1Residual_def, mul_eq_zero, or_iff_right hden]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)]
  simp_rw [Finset.mem_univ, true_imp_iff]
  refine ⟨fun h i j ↦ ?_, fun h i ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hij := (Finset.sum_eq_zero_iff_of_nonneg
      fun j' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)).mp (h i) j (Finset.mem_univ j)
    have ha0 := abs_nonneg (reprojError (z i j) (xc j) (xp i) 0)
    have ha1 := abs_nonneg (reprojError (z i j) (xc j) (xp i) 1)
    have h0 : reprojError (z i j) (xc j) (xp i) 0 = 0 := abs_eq_zero.mp (by linarith)
    have h1 : reprojError (z i j) (xc j) (xp i) 1 = 0 := abs_eq_zero.mp (by linarith)
    rw [← reprojError_eq_zero_iff]
    ext r
    fin_cases r
    · exact h0
    · exact h1
  · rw [reprojError_def, h i j, sub_self]
    simp

/-- **Cauchy-Schwarz `L₁`-to-BA-cost bound**: for `0 < m` and `0 < n`, the average `L₁` residual is
bounded above by `√(baCost z 1 xc xp / (m n))`. -/
theorem baAvgL1Residual_le_sqrt_baCost {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (z : Fin n → Fin m → EuclideanSpace ℝ (Fin 2))
    (xc : Fin m → CameraParams) (xp : Fin n → EuclideanSpace ℝ (Fin 3)) :
    baAvgL1Residual z xc xp ≤
      Real.sqrt (baCost z (fun _ _ ↦ 1) xc xp / ((m : ℝ) * (n : ℝ))) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
  let g : Fin n × Fin m → ℝ := fun p ↦
    |reprojError (z p.1 p.2) (xc p.2) (xp p.1) 0| +
      |reprojError (z p.1 p.2) (xc p.2) (xp p.1) 1|
  have hcs : (∑ p : Fin n × Fin m, g p) ^ 2 ≤
      ((n : ℝ) * (m : ℝ)) * ∑ p : Fin n × Fin m, g p ^ 2 := by
    simpa [Fintype.card_prod, Nat.cast_mul] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := g))
  have hpoint : ∀ p : Fin n × Fin m,
      g p ^ 2 ≤ 2 * ‖reprojError (z p.1 p.2) (xc p.2) (xp p.1)‖ ^ 2 := by
    intro p
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hdiff : 0 ≤ (|reprojError (z p.1 p.2) (xc p.2) (xp p.1) 0| -
        |reprojError (z p.1 p.2) (xc p.2) (xp p.1) 1|) ^ 2 := sq_nonneg _
    have hsq0 : |reprojError (z p.1 p.2) (xc p.2) (xp p.1) 0| ^ 2 =
        (reprojError (z p.1 p.2) (xc p.2) (xp p.1) 0) ^ 2 := sq_abs _
    have hsq1 : |reprojError (z p.1 p.2) (xc p.2) (xp p.1) 1| ^ 2 =
        (reprojError (z p.1 p.2) (xc p.2) (xp p.1) 1) ^ 2 := sq_abs _
    dsimp only [g]
    linarith
  have hsum : (∑ p : Fin n × Fin m, g p) ^ 2 ≤
      4 * ((m : ℝ) * (n : ℝ)) * baCost z (fun _ _ ↦ 1) xc xp := by
    calc
      (∑ p : Fin n × Fin m, g p) ^ 2
          ≤ ((n : ℝ) * (m : ℝ)) * ∑ p : Fin n × Fin m, g p ^ 2 := hcs
      _ ≤ ((n : ℝ) * (m : ℝ)) *
          ∑ p : Fin n × Fin m, 2 * ‖reprojError (z p.1 p.2) (xc p.2) (xp p.1)‖ ^ 2 := by
        gcongr with p
        exact hpoint p
      _ = 4 * ((m : ℝ) * (n : ℝ)) * baCost z (fun _ _ ↦ 1) xc xp := by
        rw [baCost_def, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, mul_one]
        ring
  have hrew : baAvgL1Residual z xc xp =
      (∑ p : Fin n × Fin m, g p) / (2 * ((m : ℝ) * (n : ℝ))) := by
    rw [baAvgL1Residual_def, Fintype.sum_prod_type]
    ring
  rw [hrew, div_pow, div_le_div_iff₀ (by positivity) hmn_pos]
  nlinarith

/-! ### 4. Multi-View Cryo-ET Triangulation and Tilt-Series Geometry -/

/-- The `2 × 3` linear part `(1 / s) R_γ⁻¹ P R_β R_α` of the cryo-ET camera projection map. -/
noncomputable def baCameraLinear (xc : CameraParams) : Matrix (Fin 2) (Fin 3) ℝ :=
  (1 / xc.s) • ((rotGamma xc.γ)⁻¹ * orthoProjP * rotBeta xc.β * rotAlpha xc.α)

theorem baCameraLinear_def (xc : CameraParams) :
    baCameraLinear xc =
      (1 / xc.s) • ((rotGamma xc.γ)⁻¹ * orthoProjP * rotBeta xc.β * rotAlpha xc.α) :=
  rfl

/-- Affine decomposition of `cryoProject` into its linear matrix part `baCameraLinear xc` and
rotated translation offset. -/
theorem cryoProject_eq_baCameraLinear (xc : CameraParams) (xp : EuclideanSpace ℝ (Fin 3)) :
    cryoProject xc xp =
      Matrix.toEuclideanLin (baCameraLinear xc) xp -
        Matrix.toEuclideanLin (rotGamma xc.γ)⁻¹ xc.translationVec := by
  rw [cryoProject_def, baCameraLinear_def, map_sub, map_smul]
  congr 1
  ext r
  simp only [PiLp.smul_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.smul_apply]

/-- The `3 × 3` multi-view point normal matrix (Gauss-Newton / exact point-block Hessian under full
visibility) `∑_{j=1}^m A_jᵀ A_j` governing 3D point triangulation from `m` views. -/
noncomputable def baPointHessian {m : ℕ} (xc : Fin m → CameraParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ j : Fin m, (baCameraLinear (xc j))ᵀ * baCameraLinear (xc j)

theorem baPointHessian_def {m : ℕ} (xc : Fin m → CameraParams) :
    baPointHessian xc = ∑ j : Fin m, (baCameraLinear (xc j))ᵀ * baCameraLinear (xc j) :=
  rfl

/-- The multi-view point Hessian `baPointHessian xc` is always positive semidefinite. -/
theorem posSemidef_baPointHessian {m : ℕ} (xc : Fin m → CameraParams) :
    (baPointHessian xc).PosSemidef := by
  rw [baPointHessian_def]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (baCameraLinear (xc j))

/-- In-plane rotations `rotGamma (xc j).γ` cancel out of `baPointHessian` by orthogonality. -/
theorem baPointHessian_eq {m : ℕ} (xc : Fin m → CameraParams) :
    baPointHessian xc =
      ∑ j : Fin m,
        (1 / (xc j).s ^ 2) •
          (orthoProjP * rotBeta (xc j).β * rotAlpha (xc j).α)ᵀ *
          (orthoProjP * rotBeta (xc j).β * rotAlpha (xc j).α) := by
  rw [baPointHessian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set M := orthoProjP * rotBeta (xc j).β * rotAlpha (xc j).α
  have hassoc :
      (rotGamma (xc j).γ)⁻¹ * orthoProjP * rotBeta (xc j).β * rotAlpha (xc j).α =
        (rotGamma (xc j).γ)⁻¹ * M := by
    simp only [M, Matrix.mul_assoc]
  rw [baCameraLinear_def, hassoc]
  calc ((1 / (xc j).s) • ((rotGamma (xc j).γ)⁻¹ * M))ᵀ *
        ((1 / (xc j).s) • ((rotGamma (xc j).γ)⁻¹ * M))
      = ((1 / (xc j).s) * (1 / (xc j).s)) •
          (Mᵀ * (((rotGamma (xc j).γ)⁻¹)ᵀ * (rotGamma (xc j).γ)⁻¹ * M)) := by
        simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (1 / (xc j).s ^ 2) • Mᵀ * M := by
        have horth : ((rotGamma (xc j).γ)⁻¹)ᵀ * (rotGamma (xc j).γ)⁻¹ = 1 := by
          rw [rotGamma_inv_eq_transpose, Matrix.transpose_transpose, rotGamma_mul_transpose]
        have hs : (1 / (xc j).s) * (1 / (xc j).s) = 1 / (xc j).s ^ 2 := by ring
        rw [horth, Matrix.one_mul, hs, ← Matrix.smul_mul]

private lemma mulVec_baPointHessian_eq_zero_iff {m : ℕ} (xc : Fin m → CameraParams)
    (v : Fin 3 → ℝ) :
    baPointHessian xc *ᵥ v = 0 ↔ ∀ j : Fin m, baCameraLinear (xc j) *ᵥ v = 0 := by
  rw [← (posSemidef_baPointHessian xc).dotProduct_mulVec_zero_iff]
  have hquad : star v ⬝ᵥ (baPointHessian xc *ᵥ v) =
      ∑ j : Fin m, (baCameraLinear (xc j) *ᵥ v) ⬝ᵥ (baCameraLinear (xc j) *ᵥ v) := by
    simp only [baPointHessian_def, star_trivial, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (baCameraLinear (xc j) *ᵥ v)]
  simp only [Finset.mem_univ, true_imp_iff, dotProduct_self_eq_zero]

/-- Positive-definiteness of `baPointHessian xc` is equivalent to multi-view triangulation
injectivity of `xp ↦ (j ↦ cryoProject (xc j) xp)`. -/
theorem posDef_baPointHessian_iff_injective {m : ℕ} (xc : Fin m → CameraParams) :
    (baPointHessian xc).PosDef ↔
      Function.Injective (fun (xp : EuclideanSpace ℝ (Fin 3)) (j : Fin m) ↦
        cryoProject (xc j) xp) := by
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective,
    and_iff_right (posSemidef_baPointHessian xc)]
  refine ⟨fun hinj xp₁ xp₂ hproj ↦ ?_, fun hinj v₁ v₂ hv ↦ ?_⟩
  · have hzero : baPointHessian xc *ᵥ (xp₁ - xp₂).ofLp = 0 := by
      rw [mulVec_baPointHessian_eq_zero_iff]
      intro j
      have hj := congr_fun hproj j
      simp only [cryoProject_eq_baCameraLinear, sub_left_inj] at hj
      have hlin : Matrix.toEuclideanLin (baCameraLinear (xc j)) (xp₁ - xp₂) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hj
      simpa only [Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using hlin
    have hdiff : (xp₁ - xp₂).ofLp = 0 := hinj (by simpa only [Matrix.mulVec_zero] using hzero)
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hdiff)
  · have hsub : baPointHessian xc *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    rw [mulVec_baPointHessian_eq_zero_iff] at hsub
    have hproj :
        (fun j : Fin m ↦ cryoProject (xc j) (WithLp.toLp 2 v₁)) =
          (fun j : Fin m ↦ cryoProject (xc j) (WithLp.toLp 2 v₂)) := by
      ext j r
      have hj : baCameraLinear (xc j) *ᵥ v₁ = baCameraLinear (xc j) *ᵥ v₂ :=
        sub_eq_zero.mp (by rw [← Matrix.mulVec_sub]; exact hsub j)
      simp only [cryoProject_eq_baCameraLinear, Matrix.toLpLin_apply, hj]
    have hlp := hinj hproj
    exact congr_arg WithLp.ofLp hlp

/-- **Two-view cryo-ET tilt triangulation theorem (Hessian positive-definiteness)**: if two views
`j₁, j₂` have nonzero scales `s ≠ 0`, zero first Euler angles `α = 0`, and non-collinear tilt
angles satisfying `sin (β₁ - β₂) ≠ 0`, then `baPointHessian xc` is positive definite. -/
theorem posDef_baPointHessian_of_tilt_pair {m : ℕ} {xc : Fin m → CameraParams} {j₁ j₂ : Fin m}
    (hs₁ : (xc j₁).s ≠ 0) (hs₂ : (xc j₂).s ≠ 0)
    (hα₁ : (xc j₁).α = 0) (hα₂ : (xc j₂).α = 0)
    (hβ : Real.sin ((xc j₁).β - (xc j₂).β) ≠ 0) :
    (baPointHessian xc).PosDef := by
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
  refine ⟨posSemidef_baPointHessian xc, fun v₁ v₂ hv ↦ ?_⟩
  set v := v₁ - v₂
  have hv0 : baPointHessian xc *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, hv, sub_self]
  rw [mulVec_baPointHessian_eq_zero_iff] at hv0
  have hcam : ∀ {j : Fin m}, (xc j).s ≠ 0 → (xc j).α = 0 →
      Real.cos (xc j).β * v 0 - Real.sin (xc j).β * v 2 = 0 ∧ v 1 = 0 := by
    intro j hsj hαj
    have hj := hv0 j
    rw [baCameraLinear_def, hαj, rotAlpha_zero, Matrix.mul_one, Matrix.smul_mulVec,
      smul_eq_zero, or_iff_right (one_div_ne_zero hsj)] at hj
    have hj' : (orthoProjP * rotBeta (xc j).β) *ᵥ v = 0 := by
      have hmul := congr_arg (rotGamma (xc j).γ).mulVec hj
      have hprod :
          rotGamma (xc j).γ * ((rotGamma (xc j).γ)⁻¹ * orthoProjP * rotBeta (xc j).β) =
            orthoProjP * rotBeta (xc j).β := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rotGamma_inv, ← rotGamma_add,
          add_neg_cancel, rotGamma_zero, Matrix.one_mul]
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hprod] at hmul
    have h0 := congr_fun hj' 0
    have h1 := congr_fun hj' 1
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      orthoProjP_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, rotBeta_zero_zero,
      rotBeta_zero_one, rotBeta_zero_two, rotBeta_one_zero, rotBeta_one_one, rotBeta_one_two]
      at h0 h1
    norm_num at h0 h1
    constructor <;> linarith
  obtain ⟨heq₁, hv1⟩ := hcam hs₁ hα₁
  obtain ⟨heq₂, _⟩ := hcam hs₂ hα₂
  have hsin_x0 : Real.sin ((xc j₁).β - (xc j₂).β) * v 0 = 0 := by
    rw [Real.sin_sub]
    linear_combination -Real.sin (xc j₂).β * heq₁ + Real.sin (xc j₁).β * heq₂
  have hsin_x2 : Real.sin ((xc j₁).β - (xc j₂).β) * v 2 = 0 := by
    rw [Real.sin_sub]
    linear_combination -Real.cos (xc j₂).β * heq₁ + Real.cos (xc j₁).β * heq₂
  have hv0_eq : v 0 = 0 := (mul_eq_zero.mp hsin_x0).resolve_left hβ
  have hv2_eq : v 2 = 0 := (mul_eq_zero.mp hsin_x2).resolve_left hβ
  have hv_zero : v = 0 := by
    ext i
    fin_cases i
    · exact hv0_eq
    · exact hv1
    · exact hv2_eq
  exact sub_eq_zero.mp hv_zero

/-- **Two-view cryo-ET tilt triangulation theorem (injectivity)**: if two views `j₁, j₂` have
nonzero scales `s ≠ 0`, zero first Euler angles `α = 0`, and `sin (β₁ - β₂) ≠ 0`, then the
multi-view projection map `xp ↦ (j ↦ cryoProject (xc j) xp)` uniquely determines every 3D point. -/
theorem cryoProject_injective_of_tilt_pair {m : ℕ} {xc : Fin m → CameraParams} {j₁ j₂ : Fin m}
    (hs₁ : (xc j₁).s ≠ 0) (hs₂ : (xc j₂).s ≠ 0)
    (hα₁ : (xc j₁).α = 0) (hα₂ : (xc j₂).α = 0)
    (hβ : Real.sin ((xc j₁).β - (xc j₂).β) ≠ 0) :
    Function.Injective (fun (xp : EuclideanSpace ℝ (Fin 3)) (j : Fin m) ↦
      cryoProject (xc j) xp) :=
  (posDef_baPointHessian_iff_injective xc).mp
    (posDef_baPointHessian_of_tilt_pair hs₁ hs₂ hα₁ hα₂ hβ)

/-! ### 5. Concrete Real-World Cryo-ET Tilt-Series Schedules (Centriole and VEEV) -/

/-- Tilt angle schedule (in degrees) of the 64-projection Centriole cryo-ET dataset, ranging from
`-61°` to `+65°` in `2°` increments. -/
def centrioleTiltDeg (j : Fin 64) : ℝ :=
  -61 + 2 * (j : ℝ)

theorem centrioleTiltDeg_def (j : Fin 64) : centrioleTiltDeg j = -61 + 2 * (j : ℝ) :=
  rfl

@[simp, grind =]
theorem centrioleTiltDeg_zero : centrioleTiltDeg 0 = -61 := by
  norm_num [centrioleTiltDeg_def]

@[simp, grind =]
theorem centrioleTiltDeg_last : centrioleTiltDeg ⟨63, by omega⟩ = 65 := by
  norm_num [centrioleTiltDeg_def]

/-- Canonical unit-scale camera sequence for the 64-projection Centriole tilt series
(`s = 1`, `α = 0`, `β = centrioleTiltDeg j * π / 180`, `γ = 0`, `t = 0`). -/
noncomputable def centrioleUnitCameras (j : Fin 64) : CameraParams where
  s := 1
  α := 0
  β := centrioleTiltDeg j * Real.pi / 180
  γ := 0
  t₀ := 0
  t₁ := 0

theorem centrioleUnitCameras_def (j : Fin 64) :
    centrioleUnitCameras j =
      { s := 1, α := 0, β := centrioleTiltDeg j * Real.pi / 180, γ := 0, t₀ := 0, t₁ := 0 } :=
  rfl

@[simp, grind =] theorem centrioleUnitCameras_s (j : Fin 64) : (centrioleUnitCameras j).s = 1 :=
  rfl
@[simp, grind =] theorem centrioleUnitCameras_α (j : Fin 64) : (centrioleUnitCameras j).α = 0 :=
  rfl
@[simp, grind =] theorem centrioleUnitCameras_β (j : Fin 64) :
    (centrioleUnitCameras j).β = centrioleTiltDeg j * Real.pi / 180 := rfl
@[simp, grind =] theorem centrioleUnitCameras_γ (j : Fin 64) : (centrioleUnitCameras j).γ = 0 :=
  rfl
@[simp, grind =] theorem centrioleUnitCameras_t₀ (j : Fin 64) : (centrioleUnitCameras j).t₀ = 0 :=
  rfl
@[simp, grind =] theorem centrioleUnitCameras_t₁ (j : Fin 64) : (centrioleUnitCameras j).t₁ = 0 :=
  rfl

/-- Positive-definiteness of the 3D triangulation Hessian on the 64-view Centriole tilt series. -/
theorem posDef_baPointHessian_centrioleUnitCameras :
    (baPointHessian centrioleUnitCameras).PosDef := by
  refine posDef_baPointHessian_of_tilt_pair (j₁ := ⟨0, by omega⟩) (j₂ := ⟨45, by omega⟩)
    one_ne_zero one_ne_zero rfl rfl ?_
  have hangle : (centrioleUnitCameras ⟨0, by omega⟩).β -
      (centrioleUnitCameras ⟨45, by omega⟩).β = -(Real.pi / 2) := by
    simp only [centrioleUnitCameras_β, centrioleTiltDeg_def]
    norm_num
    ring
  rw [hangle, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Multi-view projection injectivity on the 64-view Centriole tilt series. -/
theorem cryoProject_injective_centrioleUnitCameras :
    Function.Injective (fun xp j ↦ cryoProject (centrioleUnitCameras j) xp) :=
  (posDef_baPointHessian_iff_injective centrioleUnitCameras).mp
    posDef_baPointHessian_centrioleUnitCameras

/-- Tilt angle schedule (in degrees) of the 21-projection VEEV cryo-ET dataset, ranging from
`-50°` to `+50°` in `5°` increments. -/
def veevTiltDeg (j : Fin 21) : ℝ :=
  -50 + 5 * (j : ℝ)

theorem veevTiltDeg_def (j : Fin 21) : veevTiltDeg j = -50 + 5 * (j : ℝ) :=
  rfl

@[simp, grind =]
theorem veevTiltDeg_zero : veevTiltDeg 0 = -50 := by
  norm_num [veevTiltDeg_def]

@[simp, grind =]
theorem veevTiltDeg_last : veevTiltDeg ⟨20, by omega⟩ = 50 := by
  norm_num [veevTiltDeg_def]

/-- Canonical unit-scale camera sequence for the 21-projection VEEV tilt series
(`s = 1`, `α = 0`, `β = veevTiltDeg j * π / 180`, `γ = 0`, `t = 0`). -/
noncomputable def veevUnitCameras (j : Fin 21) : CameraParams where
  s := 1
  α := 0
  β := veevTiltDeg j * Real.pi / 180
  γ := 0
  t₀ := 0
  t₁ := 0

theorem veevUnitCameras_def (j : Fin 21) :
    veevUnitCameras j =
      { s := 1, α := 0, β := veevTiltDeg j * Real.pi / 180, γ := 0, t₀ := 0, t₁ := 0 } :=
  rfl

@[simp, grind =] theorem veevUnitCameras_s (j : Fin 21) : (veevUnitCameras j).s = 1 := rfl
@[simp, grind =] theorem veevUnitCameras_α (j : Fin 21) : (veevUnitCameras j).α = 0 := rfl
@[simp, grind =] theorem veevUnitCameras_β (j : Fin 21) :
    (veevUnitCameras j).β = veevTiltDeg j * Real.pi / 180 := rfl
@[simp, grind =] theorem veevUnitCameras_γ (j : Fin 21) : (veevUnitCameras j).γ = 0 := rfl
@[simp, grind =] theorem veevUnitCameras_t₀ (j : Fin 21) : (veevUnitCameras j).t₀ = 0 := rfl
@[simp, grind =] theorem veevUnitCameras_t₁ (j : Fin 21) : (veevUnitCameras j).t₁ = 0 := rfl

/-- Positive-definiteness of the 3D triangulation Hessian on the 21-view VEEV tilt series. -/
theorem posDef_baPointHessian_veevUnitCameras :
    (baPointHessian veevUnitCameras).PosDef := by
  refine posDef_baPointHessian_of_tilt_pair (j₁ := ⟨0, by omega⟩) (j₂ := ⟨18, by omega⟩)
    one_ne_zero one_ne_zero rfl rfl ?_
  have hangle : (veevUnitCameras ⟨0, by omega⟩).β -
      (veevUnitCameras ⟨18, by omega⟩).β = -(Real.pi / 2) := by
    simp only [veevUnitCameras_β, veevTiltDeg_def]
    norm_num
    ring
  rw [hangle, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Multi-view projection injectivity on the 21-view VEEV tilt series. -/
theorem cryoProject_injective_veevUnitCameras :
    Function.Injective (fun xp j ↦ cryoProject (veevUnitCameras j) xp) :=
  (posDef_baPointHessian_iff_injective veevUnitCameras).mp
    posDef_baPointHessian_veevUnitCameras

end Papers.arxiv_2411_06343
