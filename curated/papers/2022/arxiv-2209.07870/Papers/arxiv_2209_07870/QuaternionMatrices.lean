module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongming Chen, Chen Ling, Liqun Qi, Hong
   Yan, "A regularization-patching dual quaternion optimization method for solving the hand-eye
   calibration problem", arXiv:2209.07870 (v1), https://arxiv.org/abs/2209.07870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07870.DualPrelims
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quaternion Matrix Representations, Rotations, and Homogeneous Transformations

This module formalizes Section 2.2 and the $SE(3)$ matrix representations in Section 2.3 of
Chen, Ling, Qi, and Yan (`arXiv:2209.07870v1`) on canonical `Mathlib` and `PaperLib` carriers:

1. **Quaternion vectorization and $4 \times 4$ matrix representations (`quatToVec`, `vecToQuat`,
   `leftQuatMat`, `rightQuatMat`)**:
   - The real-vector isomorphism `quatToVec : ℍ[ℝ] → (Fin 4 → ℝ)` and its inverse `vecToQuat`,
     together with linearity and norm-squared identities.
   - The left and right multiplication matrices `leftQuatMat a` ($M(a)$) and `rightQuatMat a`
     ($W(a)$), their linearity, and **Proposition 2.1** (`prop_2_1_i`–`prop_2_1_v`, `prop_2_1`).
   - **Proposition 2.2** (`prop_2_2`): conjugation invariance of orthogonality `Sc(a^* b) = 0`.
2. **Rotation matrices and $SE(3)$ homogeneous transformation matrices (`quatToRot`, `homMatrix`,
   `dqToTransVec`, `dqToHomMatrix`, `rotTransToDQ`)**:
   - Conversion `quatToRot` from quaternions to $3 \times 3$ matrices, Rodrigues's axis–angle
     formula `quatToRot_axisAngleQuat`, agreement with `Quaternion.rotateVec`
     (`quatToRot_mulVec_eq_rotateVec`), orthogonality and unit determinant on unit quaternions,
     and multiplicativity `quatToRot_mul`.
   - The $4 \times 4$ homogeneous transformation matrix `homMatrix R t`, translation vector
     extraction `dqToTransVec`, rigid-body matrix representation `dqToHomMatrix`, inverse
     construction `rotTransToDQ`, the norm identity `normSq_dqToTransVec`, and composition
     homomorphism `dqToHomMatrix_mul`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_2209_07870

/-! ### 1. Quaternion Vectorization and 4 × 4 Matrix Representations -/

section QuatMatrices

/-- Vectorization `a ↦ (a₀, a₁, a₂, a₃)ᵀ ∈ ℝ⁴` of a real quaternion `a : ℍ[ℝ]` (Section 2.2). -/
def quatToVec (a : ℍ[ℝ]) : Fin 4 → ℝ :=
  ![a.re, a.imI, a.imJ, a.imK]

/-- Inverse vectorization `(v₀, v₁, v₂, v₃)ᵀ ↦ v₀ + v₁ i + v₂ j + v₃ k ∈ ℍ[ℝ]`. -/
def vecToQuat (v : Fin 4 → ℝ) : ℍ[ℝ] :=
  ⟨v 0, v 1, v 2, v 3⟩

/-- Unfolding formula for `quatToVec`. -/
theorem quatToVec_def (a : ℍ[ℝ]) : quatToVec a = ![a.re, a.imI, a.imJ, a.imK] := by
  rw [quatToVec]

/-- Unfolding formula for `vecToQuat`. -/
theorem vecToQuat_def (v : Fin 4 → ℝ) : vecToQuat v = ⟨v 0, v 1, v 2, v 3⟩ := by
  rw [vecToQuat]

@[simp] theorem quatToVec_zero_idx (a : ℍ[ℝ]) : quatToVec a 0 = a.re := by
  rw [quatToVec_def]; rfl

@[simp] theorem quatToVec_one_idx (a : ℍ[ℝ]) : quatToVec a 1 = a.imI := by
  rw [quatToVec_def]; rfl

@[simp] theorem quatToVec_two_idx (a : ℍ[ℝ]) : quatToVec a 2 = a.imJ := by
  rw [quatToVec_def]; rfl

@[simp] theorem quatToVec_three_idx (a : ℍ[ℝ]) : quatToVec a 3 = a.imK := by
  rw [quatToVec_def]; rfl

@[simp] theorem re_vecToQuat (v : Fin 4 → ℝ) : (vecToQuat v).re = v 0 := by
  rw [vecToQuat_def]

@[simp] theorem imI_vecToQuat (v : Fin 4 → ℝ) : (vecToQuat v).imI = v 1 := by
  rw [vecToQuat_def]

@[simp] theorem imJ_vecToQuat (v : Fin 4 → ℝ) : (vecToQuat v).imJ = v 2 := by
  rw [vecToQuat_def]

@[simp] theorem imK_vecToQuat (v : Fin 4 → ℝ) : (vecToQuat v).imK = v 3 := by
  rw [vecToQuat_def]

@[simp] theorem vecToQuat_quatToVec (a : ℍ[ℝ]) : vecToQuat (quatToVec a) = a := by
  ext <;> simp

@[simp] theorem quatToVec_vecToQuat (v : Fin 4 → ℝ) : quatToVec (vecToQuat v) = v := by
  ext i; fin_cases i <;> simp

@[simp] theorem quatToVec_zero : quatToVec 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem quatToVec_one : quatToVec 1 = ![1, 0, 0, 0] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem quatToVec_add (a b : ℍ[ℝ]) : quatToVec (a + b) = quatToVec a + quatToVec b := by
  ext i; fin_cases i <;> simp

@[simp] theorem quatToVec_sub (a b : ℍ[ℝ]) : quatToVec (a - b) = quatToVec a - quatToVec b := by
  ext i; fin_cases i <;> simp

@[simp] theorem quatToVec_neg (a : ℍ[ℝ]) : quatToVec (-a) = -quatToVec a := by
  ext i; fin_cases i <;> simp

@[simp] theorem quatToVec_smul (r : ℝ) (a : ℍ[ℝ]) : quatToVec (r • a) = r • quatToVec a := by
  ext i; fin_cases i <;> simp

/-- Explicit dot-product expansion `dotProduct (quatToVec a) (quatToVec b)`. -/
theorem dotProduct_quatToVec (a b : ℍ[ℝ]) :
    dotProduct (quatToVec a) (quatToVec b) =
      a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp only [dotProduct, Fin.sum_univ_four, quatToVec_zero_idx, quatToVec_one_idx,
    quatToVec_two_idx, quatToVec_three_idx]

/-- Squared Euclidean norm `‖quatToVec a‖₂²` equals `normSq a`. -/
@[simp] theorem dotProduct_quatToVec_self (a : ℍ[ℝ]) :
    dotProduct (quatToVec a) (quatToVec a) = normSq a := by
  rw [dotProduct_quatToVec, Quaternion.normSq_def']
  ring

/-- Left quaternion multiplication matrix `M(a) ∈ ℝ^{4 × 4}` (Section 2.2). -/
def leftQuatMat (a : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![a.re, -a.imI, -a.imJ, -a.imK],
    ![a.imI, a.re, -a.imK, a.imJ],
    ![a.imJ, a.imK, a.re, -a.imI],
    ![a.imK, -a.imJ, a.imI, a.re]
  ]

/-- Right quaternion multiplication matrix `W(a) ∈ ℝ^{4 × 4}` (Section 2.2). -/
def rightQuatMat (a : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![a.re, -a.imI, -a.imJ, -a.imK],
    ![a.imI, a.re, a.imK, -a.imJ],
    ![a.imJ, -a.imK, a.re, a.imI],
    ![a.imK, a.imJ, -a.imI, a.re]
  ]

/-- Unfolding formula for `leftQuatMat`. -/
theorem leftQuatMat_def (a : ℍ[ℝ]) :
    leftQuatMat a = Matrix.of ![
      ![a.re, -a.imI, -a.imJ, -a.imK],
      ![a.imI, a.re, -a.imK, a.imJ],
      ![a.imJ, a.imK, a.re, -a.imI],
      ![a.imK, -a.imJ, a.imI, a.re]
    ] := by
  rw [leftQuatMat]

/-- Unfolding formula for `rightQuatMat`. -/
theorem rightQuatMat_def (a : ℍ[ℝ]) :
    rightQuatMat a = Matrix.of ![
      ![a.re, -a.imI, -a.imJ, -a.imK],
      ![a.imI, a.re, a.imK, -a.imJ],
      ![a.imJ, -a.imK, a.re, a.imI],
      ![a.imK, a.imJ, -a.imI, a.re]
    ] := by
  rw [rightQuatMat]

@[simp] theorem leftQuatMat_apply (a : ℍ[ℝ]) (i j : Fin 4) :
    leftQuatMat a i j =
      (![
        ![a.re, -a.imI, -a.imJ, -a.imK],
        ![a.imI, a.re, -a.imK, a.imJ],
        ![a.imJ, a.imK, a.re, -a.imI],
        ![a.imK, -a.imJ, a.imI, a.re]
      ] : Fin 4 → Fin 4 → ℝ) i j := by
  rw [leftQuatMat_def, Matrix.of_apply]

@[simp] theorem rightQuatMat_apply (a : ℍ[ℝ]) (i j : Fin 4) :
    rightQuatMat a i j =
      (![
        ![a.re, -a.imI, -a.imJ, -a.imK],
        ![a.imI, a.re, a.imK, -a.imJ],
        ![a.imJ, -a.imK, a.re, a.imI],
        ![a.imK, a.imJ, -a.imI, a.re]
      ] : Fin 4 → Fin 4 → ℝ) i j := by
  rw [rightQuatMat_def, Matrix.of_apply]

@[simp] theorem leftQuatMat_zero : leftQuatMat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem leftQuatMat_one : leftQuatMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem leftQuatMat_add (a b : ℍ[ℝ]) :
    leftQuatMat (a + b) = leftQuatMat a + leftQuatMat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem leftQuatMat_sub (a b : ℍ[ℝ]) :
    leftQuatMat (a - b) = leftQuatMat a - leftQuatMat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem leftQuatMat_neg (a : ℍ[ℝ]) : leftQuatMat (-a) = -leftQuatMat a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem leftQuatMat_smul (r : ℝ) (a : ℍ[ℝ]) :
    leftQuatMat (r • a) = r • leftQuatMat a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem rightQuatMat_zero : rightQuatMat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem rightQuatMat_one : rightQuatMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem rightQuatMat_add (a b : ℍ[ℝ]) :
    rightQuatMat (a + b) = rightQuatMat a + rightQuatMat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem rightQuatMat_sub (a b : ℍ[ℝ]) :
    rightQuatMat (a - b) = rightQuatMat a - rightQuatMat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem rightQuatMat_neg (a : ℍ[ℝ]) : rightQuatMat (-a) = -rightQuatMat a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem rightQuatMat_smul (r : ℝ) (a : ℍ[ℝ]) :
    rightQuatMat (r • a) = r • rightQuatMat a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Proposition 2.1 (`\label{p2-1}`, item (i))**: `ℝ`-linearity of the scalar part `Sc`. -/
theorem prop_2_1_i (r₁ r₂ : ℝ) (a b : ℍ[ℝ]) :
    (r₁ • a + r₂ • b).re = r₁ * a.re + r₂ * b.re := by
  simp

/-- **Proposition 2.1 (`\label{p2-1}`, item (ii))**: scalar part of quaternion products with
conjugates equals the Euclidean inner product `dotProduct (quatToVec a) (quatToVec b)`. -/
theorem prop_2_1_ii (a b : ℍ[ℝ]) :
    (star a * b).re = dotProduct (quatToVec a) (quatToVec b) ∧
      (a * star b).re = dotProduct (quatToVec a) (quatToVec b) ∧
      (star b * a).re = dotProduct (quatToVec a) (quatToVec b) ∧
      (b * star a).re = dotProduct (quatToVec a) (quatToVec b) := by
  rw [dotProduct_quatToVec]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero] <;>
    ring

/-- **Proposition 2.1 (`\label{p2-1}`, item (iii))**: `M(a^*) = M(a)ᵀ` and `W(a^*) = W(a)ᵀ`. -/
theorem prop_2_1_iii (a : ℍ[ℝ]) :
    leftQuatMat (star a) = (leftQuatMat a)ᵀ ∧ rightQuatMat (star a) = (rightQuatMat a)ᵀ := by
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- **Proposition 2.1 (`\label{p2-1}`, item (iv))**: matrix-vector representation of quaternion
multiplication `quatToVec (a * b) = M(a) quatToVec b = W(b) quatToVec a`. -/
theorem prop_2_1_iv (a b : ℍ[ℝ]) :
    quatToVec (a * b) = leftQuatMat a *ᵥ quatToVec b ∧
      quatToVec (a * b) = rightQuatMat b *ᵥ quatToVec a := by
  constructor <;>
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, leftQuatMat_apply,
          rightQuatMat_apply] <;>
        ring

/-- Multiplicativity `M(a * b) = M(a) * M(b)` of the left quaternion matrix representation. -/
theorem leftQuatMat_mul (a b : ℍ[ℝ]) :
    leftQuatMat (a * b) = leftQuatMat a * leftQuatMat b := by
  ext i j
  have h := congrFun ((prop_2_1_iv a (b * vecToQuat (Pi.single j 1))).1) i
  rw [← mul_assoc, (prop_2_1_iv (a * b) (vecToQuat (Pi.single j 1))).1,
    (prop_2_1_iv b (vecToQuat (Pi.single j 1))).1, quatToVec_vecToQuat,
    Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single] using h

/-- Anti-multiplicativity `W(a * b) = W(b) * W(a)` of the right quaternion matrix
representation. -/
theorem rightQuatMat_mul (a b : ℍ[ℝ]) :
    rightQuatMat (a * b) = rightQuatMat b * rightQuatMat a := by
  ext i j
  have h := congrFun ((prop_2_1_iv (vecToQuat (Pi.single j 1) * a) b).2) i
  rw [mul_assoc, (prop_2_1_iv (vecToQuat (Pi.single j 1)) (a * b)).2,
    (prop_2_1_iv (vecToQuat (Pi.single j 1)) a).2, quatToVec_vecToQuat,
    Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single] using h

/-- **Proposition 2.1 (`\label{p2-1}`, item (v))**:
`M(a)ᵀ M(a) = W(a)ᵀ W(a) = ‖quatToVec a‖₂² I₄`. -/
theorem prop_2_1_v (a : ℍ[ℝ]) :
    (leftQuatMat a)ᵀ * leftQuatMat a = normSq a • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      (rightQuatMat a)ᵀ * rightQuatMat a = normSq a • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hscalar : ((normSq a : ℝ) : ℍ[ℝ]) = normSq a • (1 : ℍ[ℝ]) := by
    ext <;> simp
  refine ⟨?_, ?_⟩
  · rw [← (prop_2_1_iii a).1, ← leftQuatMat_mul, Quaternion.star_mul_self, hscalar,
      leftQuatMat_smul, leftQuatMat_one]
  · rw [← (prop_2_1_iii a).2, ← rightQuatMat_mul, Quaternion.self_mul_star, hscalar,
      rightQuatMat_smul, rightQuatMat_one]

/-- **Proposition 2.1**: summary of properties (i)–(v) of scalar parts and
$4 \times 4$ matrix representations of quaternions. -/
theorem prop_2_1 (a b : ℍ[ℝ]) :
    (∀ r₁ r₂ : ℝ, (r₁ • a + r₂ • b).re = r₁ * a.re + r₂ * b.re) ∧
      ((star a * b).re = dotProduct (quatToVec a) (quatToVec b) ∧
        (a * star b).re = dotProduct (quatToVec a) (quatToVec b) ∧
        (star b * a).re = dotProduct (quatToVec a) (quatToVec b) ∧
        (b * star a).re = dotProduct (quatToVec a) (quatToVec b)) ∧
      (leftQuatMat (star a) = (leftQuatMat a)ᵀ ∧ rightQuatMat (star a) = (rightQuatMat a)ᵀ) ∧
      (quatToVec (a * b) = leftQuatMat a *ᵥ quatToVec b ∧
        quatToVec (a * b) = rightQuatMat b *ᵥ quatToVec a) ∧
      ((leftQuatMat a)ᵀ * leftQuatMat a = normSq a • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
        (rightQuatMat a)ᵀ * rightQuatMat a = normSq a • (1 : Matrix (Fin 4) (Fin 4) ℝ)) :=
  ⟨fun r₁ r₂ ↦ prop_2_1_i r₁ r₂ a b, prop_2_1_ii a b, prop_2_1_iii a, prop_2_1_iv a b,
    prop_2_1_v a⟩

/-- **Proposition 2.2**: if `Sc(a^* b) = 0`, then `Sc(q^* a^* b q) = 0` and
`Sc(q^* b^* a q) = 0` for every quaternion `q : ℍ[ℝ]`. -/
theorem prop_2_2 {a b : ℍ[ℝ]} (hab : (star a * b).re = 0) (q : ℍ[ℝ]) :
    (star q * star a * b * q).re = 0 ∧ (star q * star b * a * q).re = 0 := by
  have horth : star a * b + star b * a = 0 := by
    have hsum : star a * b + star b * a = ((2 * (star a * b).re : ℝ) : ℍ[ℝ]) := by
      ext <;> simp <;> ring
    rw [hsum, hab, mul_zero]
    simp
  have hconj_sum : star q * star a * b * q + star q * star b * a * q = 0 := by
    calc
      star q * star a * b * q + star q * star b * a * q
          = star q * (star a * b + star b * a) * q := by
              simp only [mul_add, add_mul, mul_assoc]
      _ = 0 := by rw [horth, mul_zero, zero_mul]
  have hstar : star (star q * star a * b * q) = star q * star b * a * q := by
    simp [mul_assoc]
  have hre1 : (star q * star a * b * q).re = 0 := by
    have hdiag := congrArg QuaternionAlgebra.re hconj_sum
    rw [← hstar] at hdiag
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_star, QuaternionAlgebra.re_zero,
      zero_mul, add_zero] at hdiag
    linarith
  have hre2 : (star q * star b * a * q).re = 0 := by
    rw [← hstar]
    simp only [QuaternionAlgebra.re_star, zero_mul, add_zero]
    exact hre1
  exact ⟨hre1, hre2⟩

end QuatMatrices

/-! ### 2. Rotation Matrices and SE(3) Homogeneous Transformation Matrices -/

section HomogeneousTransformations

/-- $3 \times 3$ rotation matrix associated to a quaternion `q = q₀ + q₁ i + q₂ j + q₃ k ∈ ℍ[ℝ]`
(Eq. `\eqref{eq_q2rot}`). -/
def quatToRot (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ)],
    ![2 * (q.imI * q.imJ + q.re * q.imK),
      q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI)],
    ![2 * (q.imI * q.imK - q.re * q.imJ),
      2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]
  ]

/-- Unfolding formula for `quatToRot`. -/
theorem quatToRot_def (q : ℍ[ℝ]) :
    quatToRot q = Matrix.of ![
      ![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
        2 * (q.imI * q.imJ - q.re * q.imK),
        2 * (q.imI * q.imK + q.re * q.imJ)],
      ![2 * (q.imI * q.imJ + q.re * q.imK),
        q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
        2 * (q.imJ * q.imK - q.re * q.imI)],
      ![2 * (q.imI * q.imK - q.re * q.imJ),
        2 * (q.imJ * q.imK + q.re * q.imI),
        q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]
    ] := by
  rw [quatToRot]

@[simp] theorem quatToRot_apply (q : ℍ[ℝ]) (i j : Fin 3) :
    quatToRot q i j =
      (![
        ![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
          2 * (q.imI * q.imJ - q.re * q.imK),
          2 * (q.imI * q.imK + q.re * q.imJ)],
        ![2 * (q.imI * q.imJ + q.re * q.imK),
          q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
          2 * (q.imJ * q.imK - q.re * q.imI)],
        ![2 * (q.imI * q.imK - q.re * q.imJ),
          2 * (q.imJ * q.imK + q.re * q.imI),
          q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]
      ] : Fin 3 → Fin 3 → ℝ) i j := by
  rw [quatToRot_def, Matrix.of_apply]

/-- Matrix-vector multiplication by `quatToRot q` agrees with `Quaternion.rotateVec q`. -/
theorem quatToRot_mulVec_eq_rotateVec (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    WithLp.toLp 2 (quatToRot q *ᵥ v) = Quaternion.rotateVec q (WithLp.toLp 2 v) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quatToRot_apply,
      Quaternion.rotateVec_def, Quaternion.vecPart_def, Quaternion.ofVec_def,
      Quaternion.mkVec_def] <;>
    ring

/-- Rodrigues's rotation matrix formula for the axis–angle unit quaternion
`Quaternion.axisAngleQuat n (θ / 2)` with unit axis `‖n‖ = 1` and rotation angle `θ`
(Section 2.2). -/
theorem quatToRot_axisAngleQuat {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (θ : ℝ) :
    quatToRot (Quaternion.axisAngleQuat n (θ / 2)) =
      Matrix.of ![
        ![Real.cos θ + (1 - Real.cos θ) * n 0 ^ 2,
          (1 - Real.cos θ) * n 0 * n 1 - Real.sin θ * n 2,
          (1 - Real.cos θ) * n 0 * n 2 + Real.sin θ * n 1],
        ![(1 - Real.cos θ) * n 0 * n 1 + Real.sin θ * n 2,
          Real.cos θ + (1 - Real.cos θ) * n 1 ^ 2,
          (1 - Real.cos θ) * n 1 * n 2 - Real.sin θ * n 0],
        ![(1 - Real.cos θ) * n 0 * n 2 - Real.sin θ * n 1,
          (1 - Real.cos θ) * n 1 * n 2 + Real.sin θ * n 0,
          Real.cos θ + (1 - Real.cos θ) * n 2 ^ 2]
      ] := by
  have hvec_eq : ∀ v : Fin 3 → ℝ,
      quatToRot (Quaternion.axisAngleQuat n (θ / 2)) *ᵥ v =
        Matrix.of ![
          ![Real.cos θ + (1 - Real.cos θ) * n 0 ^ 2,
            (1 - Real.cos θ) * n 0 * n 1 - Real.sin θ * n 2,
            (1 - Real.cos θ) * n 0 * n 2 + Real.sin θ * n 1],
          ![(1 - Real.cos θ) * n 0 * n 1 + Real.sin θ * n 2,
            Real.cos θ + (1 - Real.cos θ) * n 1 ^ 2,
            (1 - Real.cos θ) * n 1 * n 2 - Real.sin θ * n 0],
          ![(1 - Real.cos θ) * n 0 * n 2 - Real.sin θ * n 1,
            (1 - Real.cos θ) * n 1 * n 2 + Real.sin θ * n 0,
            Real.cos θ + (1 - Real.cos θ) * n 2 ^ 2]
        ] *ᵥ v := by
    intro v
    have hrot := (quatToRot_mulVec_eq_rotateVec (Quaternion.axisAngleQuat n (θ / 2)) v).trans
      (Quaternion.rotateVec_axisAngleQuat hn (θ / 2) (WithLp.toLp 2 v))
    rw [mul_div_cancel₀ θ two_ne_zero] at hrot
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i) hrot
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.inner_apply,
        cross_apply] at hi ⊢ <;>
      linarith
  ext i j
  have hij := congrFun (hvec_eq (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hij

/-- Conjugating a quaternion transposes its rotation matrix:
`quatToRot (star q) = (quatToRot q)ᵀ`. -/
theorem quatToRot_star (q : ℍ[ℝ]) : quatToRot (star q) = (quatToRot q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For every unit quaternion `normSq q = 1`, `quatToRot q` is orthogonal:
`(quatToRot q)ᵀ * quatToRot q = 1`. -/
theorem quatToRot_transpose_mul_self {q : ℍ[ℝ]} (hq : normSq q = 1) :
    (quatToRot q)ᵀ * quatToRot q = 1 := by
  have hns : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def'] at hq
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, quatToRot_apply] <;>
    nlinarith [sq_nonneg (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 - 1)]

/-- For every unit quaternion `normSq q = 1`, `quatToRot q * (quatToRot q)ᵀ = 1`. -/
theorem quatToRot_mul_transpose_self {q : ℍ[ℝ]} (hq : normSq q = 1) :
    quatToRot q * (quatToRot q)ᵀ = 1 := by
  have hstar : normSq (star q) = 1 := by simpa using hq
  have h := quatToRot_transpose_mul_self hstar
  simpa [quatToRot_star] using h

/-- For every unit quaternion `normSq q = 1`, `(quatToRot q).det = 1`. -/
theorem det_quatToRot {q : ℍ[ℝ]} (hq : normSq q = 1) : (quatToRot q).det = 1 := by
  have hns : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def'] at hq
    linarith
  suffices hdet : (quatToRot q).det = (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 3 by
    rw [hdet, hns, one_pow]
  rw [Matrix.det_fin_three]
  simp [quatToRot_apply]
  ring

/-- `quatToRot 1 = 1`. -/
@[simp] theorem quatToRot_one : quatToRot 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplicativity `quatToRot (p * q) = quatToRot p * quatToRot q` of the rotation matrix map. -/
theorem quatToRot_mul (p q : ℍ[ℝ]) : quatToRot (p * q) = quatToRot p * quatToRot q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToRot_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- $4 \times 4$ homogeneous transformation matrix `[[R, t], [0ᵀ, 1]]` representing a rigid motion
`(R, t) ∈ SE(3)` (Eq. `\eqref{eq_HTM}`). -/
def homMatrix (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![R 0 0, R 0 1, R 0 2, t 0],
    ![R 1 0, R 1 1, R 1 2, t 1],
    ![R 2 0, R 2 1, R 2 2, t 2],
    ![0, 0, 0, 1]
  ]

/-- Unfolding formula for `homMatrix`. -/
theorem homMatrix_def (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) :
    homMatrix R t = Matrix.of ![
      ![R 0 0, R 0 1, R 0 2, t 0],
      ![R 1 0, R 1 1, R 1 2, t 1],
      ![R 2 0, R 2 1, R 2 2, t 2],
      ![0, 0, 0, 1]
    ] := by
  rw [homMatrix]

@[simp] theorem homMatrix_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) (i j : Fin 4) :
    homMatrix R t i j =
      (![
        ![R 0 0, R 0 1, R 0 2, t 0],
        ![R 1 0, R 1 1, R 1 2, t 1],
        ![R 2 0, R 2 1, R 2 2, t 2],
        ![0, 0, 0, 1]
      ] : Fin 4 → Fin 4 → ℝ) i j := by
  rw [homMatrix_def, Matrix.of_apply]

/-- `homMatrix 1 0 = 1`. -/
@[simp] theorem homMatrix_one_zero : homMatrix 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Composition law `homMatrix R₁ t₁ * homMatrix R₂ t₂ = homMatrix (R₁ * R₂) (R₁ *ᵥ t₂ + t₁)` in
`SE(3)`. -/
theorem homMatrix_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ : Fin 3 → ℝ) :
    homMatrix R₁ t₁ * homMatrix R₂ t₂ = homMatrix (R₁ * R₂) (R₁ *ᵥ t₂ + t₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [homMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four]

/-- Translation vector `t ∈ ℝ³` extracted from a dual quaternion `q = q_st + q_I ε` via
`(0, t)ᵀ = 2 q_I q_st^*` (Eq. `\eqref{eq_q2tv}`). -/
def dqToTransVec (q : DQ) : Fin 3 → ℝ :=
  ![(2 * (dqInf q * star (dqSt q))).imI,
    (2 * (dqInf q * star (dqSt q))).imJ,
    (2 * (dqInf q * star (dqSt q))).imK]

/-- Unfolding formula for `dqToTransVec`. -/
theorem dqToTransVec_def (q : DQ) :
    dqToTransVec q =
      ![(2 * (dqInf q * star (dqSt q))).imI,
        (2 * (dqInf q * star (dqSt q))).imJ,
        (2 * (dqInf q * star (dqSt q))).imK] := by
  rw [dqToTransVec]

@[simp] theorem dqToTransVec_zero_idx (q : DQ) :
    dqToTransVec q 0 = (2 * (dqInf q * star (dqSt q))).imI := by
  rw [dqToTransVec_def]; rfl

@[simp] theorem dqToTransVec_one_idx (q : DQ) :
    dqToTransVec q 1 = (2 * (dqInf q * star (dqSt q))).imJ := by
  rw [dqToTransVec_def]; rfl

@[simp] theorem dqToTransVec_two_idx (q : DQ) :
    dqToTransVec q 2 = (2 * (dqInf q * star (dqSt q))).imK := by
  rw [dqToTransVec_def]; rfl

/-- Homogeneous transformation matrix `T ∈ ℝ^{4 × 4}` associated to a dual quaternion `q : DQ`
(Eqs. `\eqref{eq_HTM}`, `\eqref{eq_q2rot}`, `\eqref{eq_q2tv}`). -/
def dqToHomMatrix (q : DQ) : Matrix (Fin 4) (Fin 4) ℝ :=
  homMatrix (quatToRot (dqSt q)) (dqToTransVec q)

/-- Unfolding formula for `dqToHomMatrix`. -/
theorem dqToHomMatrix_def (q : DQ) :
    dqToHomMatrix q = homMatrix (quatToRot (dqSt q)) (dqToTransVec q) := by
  rw [dqToHomMatrix]

/-- Dual quaternion `q_st + (1/2) t q_st ε` constructed from a rotation quaternion `q_st` and
translation vector `t ∈ ℝ³` (Section 2.3). -/
noncomputable def rotTransToDQ (q_st : ℍ[ℝ]) (t : Fin 3 → ℝ) : DQ :=
  mkDQ q_st ((1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ * q_st))

/-- Unfolding formula for `rotTransToDQ`. -/
theorem rotTransToDQ_def (q_st : ℍ[ℝ]) (t : Fin 3 → ℝ) :
    rotTransToDQ q_st t = mkDQ q_st ((1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ * q_st)) := by
  rw [rotTransToDQ]

@[simp] theorem dqSt_rotTransToDQ (q_st : ℍ[ℝ]) (t : Fin 3 → ℝ) :
    dqSt (rotTransToDQ q_st t) = q_st := by
  rw [rotTransToDQ_def, dqSt_mkDQ]

@[simp] theorem dqInf_rotTransToDQ (q_st : ℍ[ℝ]) (t : Fin 3 → ℝ) :
    dqInf (rotTransToDQ q_st t) = (1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ * q_st) := by
  rw [rotTransToDQ_def, dqInf_mkDQ]

private lemma quat_self_mul_star_one {u : ℍ[ℝ]} (hu : normSq u = 1) : u * star u = 1 := by
  rw [Quaternion.self_mul_star, hu]
  ext <;> simp

private lemma quat_star_mul_self_one {u : ℍ[ℝ]} (hu : normSq u = 1) : star u * u = 1 := by
  rw [Quaternion.star_mul_self, hu]
  ext <;> simp

private lemma two_mul_quat_eq_smul (x : ℍ[ℝ]) : (2 : ℍ[ℝ]) * x = (2 : ℝ) • x := by
  rw [← one_add_one_eq_two, add_mul, one_mul, two_smul]

/-- If `q_st` is a unit quaternion (`normSq q_st = 1`), then `rotTransToDQ q_st t` is a unit dual
quaternion (Section 2.3, line 294). -/
theorem isUnitDQ_rotTransToDQ {q_st : ℍ[ℝ]} (hq : normSq q_st = 1) (t : Fin 3 → ℝ) :
    IsUnitDQ (rotTransToDQ q_st t) := by
  rw [isUnitDQ_iff_normSq_and_re, dqSt_rotTransToDQ, dqInf_rotTransToDQ]
  refine ⟨hq, ?_⟩
  have hmul : q_st * star ((1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ * q_st)) =
      (1 / 2 : ℝ) • star (⟨0, t 0, t 1, t 2⟩ : ℍ[ℝ]) := by
    calc
      q_st * star ((1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ * q_st))
          = (1 / 2 : ℝ) • ((q_st * star q_st) * star ⟨0, t 0, t 1, t 2⟩) := by
              rw [Quaternion.star_smul, mul_smul_comm, star_mul, mul_assoc]
      _ = (1 / 2 : ℝ) • star (⟨0, t 0, t 1, t 2⟩ : ℍ[ℝ]) := by
              rw [quat_self_mul_star_one hq, one_mul]
  rw [hmul]
  simp

/-- Converting a unit-quaternion rigid motion `(q_st, t)` to `DQ` and back to a homogeneous matrix
recovers `homMatrix (quatToRot q_st) t`. -/
theorem dqToHomMatrix_rotTransToDQ {q_st : ℍ[ℝ]} (hq : normSq q_st = 1) (t : Fin 3 → ℝ) :
    dqToHomMatrix (rotTransToDQ q_st t) = homMatrix (quatToRot q_st) t := by
  rw [dqToHomMatrix_def, dqSt_rotTransToDQ]
  congr 1
  have hprod : 2 * (dqInf (rotTransToDQ q_st t) * star q_st) = (⟨0, t 0, t 1, t 2⟩ : ℍ[ℝ]) := by
    rw [dqInf_rotTransToDQ, two_mul_quat_eq_smul]
    calc
      (2 : ℝ) • ((1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ * q_st) * star q_st)
          = (2 : ℝ) • ((1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ * (q_st * star q_st))) := by
              rw [smul_mul_assoc, mul_assoc]
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • (⟨0, t 0, t 1, t 2⟩ : ℍ[ℝ])) := by
              rw [quat_self_mul_star_one hq, mul_one]
      _ = ⟨0, t 0, t 1, t 2⟩ := by
              rw [smul_smul]
              norm_num
  ext i
  fin_cases i <;>
    simp only [dqToTransVec_def, dqSt_rotTransToDQ, hprod] <;>
    rfl

/-- Converting a unit dual quaternion `q` to `(dqSt q, dqToTransVec q)` and back recovers `q`. -/
theorem rotTransToDQ_dqToHomMatrix {q : DQ} (hq : IsUnitDQ q) :
    rotTransToDQ (dqSt q) (dqToTransVec q) = q := by
  have hre_zero : (dqInf q * star (dqSt q)).re = 0 := by
    rw [← re_star_mul_eq_re_mul_star]
    exact (cor_2_3_sc_zero hq).2
  have hpure : (⟨0, dqToTransVec q 0, dqToTransVec q 1, dqToTransVec q 2⟩ : ℍ[ℝ]) =
      2 * (dqInf q * star (dqSt q)) := by
    rw [two_mul_quat_eq_smul]
    ext <;> simp only [dqToTransVec_zero_idx, dqToTransVec_one_idx, dqToTransVec_two_idx,
      two_mul_quat_eq_smul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
    linarith
  apply dq_ext
  · exact dqSt_rotTransToDQ (dqSt q) (dqToTransVec q)
  · rw [dqInf_rotTransToDQ, hpure, two_mul_quat_eq_smul]
    calc
      (1 / 2 : ℝ) • ((2 : ℝ) • (dqInf q * star (dqSt q)) * dqSt q)
          = (1 / 2 : ℝ) • ((2 : ℝ) • (dqInf q * (star (dqSt q) * dqSt q))) := by
              rw [smul_mul_assoc, mul_assoc]
      _ = (1 / 2 : ℝ) • ((2 : ℝ) • dqInf q) := by
              rw [quat_star_mul_self_one hq.normSq_dqSt, mul_one]
      _ = dqInf q := by
              rw [smul_smul]
              norm_num

/-- For every unit dual quaternion `q`, the squared length of its translation vector equals
`4 |q_I|^2` (Section 2.3, line 303). -/
theorem normSq_dqToTransVec {q : DQ} (hq : IsUnitDQ q) :
    dotProduct (dqToTransVec q) (dqToTransVec q) = 4 * normSq (dqInf q) := by
  have hre_zero : (dqInf q * star (dqSt q)).re = 0 := by
    rw [← re_star_mul_eq_re_mul_star]
    exact (cor_2_3_sc_zero hq).2
  have hns : normSq (2 * (dqInf q * star (dqSt q))) =
      dotProduct (dqToTransVec q) (dqToTransVec q) := by
    rw [two_mul_quat_eq_smul, Quaternion.normSq_def', dotProduct, Fin.sum_univ_three]
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul, hre_zero, mul_zero,
      dqToTransVec_zero_idx, dqToTransVec_one_idx, dqToTransVec_two_idx, two_mul_quat_eq_smul]
    ring
  rw [← hns, two_mul_quat_eq_smul, Quaternion.normSq_smul, map_mul, Quaternion.normSq_star,
    hq.normSq_dqSt, mul_one]
  norm_num

/-- `dqToHomMatrix 1 = 1`. -/
@[simp] theorem dqToHomMatrix_one : dqToHomMatrix 1 = 1 := by
  rw [dqToHomMatrix_def, dqSt_one, quatToRot_one]
  have ht : dqToTransVec 1 = 0 := by
    ext i; fin_cases i <;> simp
  rw [ht, homMatrix_one_zero]

/-- Unit dual quaternion multiplication corresponds to composition of $4 \times 4$ homogeneous
transformation matrices: `dqToHomMatrix (p * q) = dqToHomMatrix p * dqToHomMatrix q`. -/
theorem dqToHomMatrix_mul {p q : DQ} (hp : IsUnitDQ p) (hq : IsUnitDQ q) :
    dqToHomMatrix (p * q) = dqToHomMatrix p * dqToHomMatrix q := by
  have hst_norm : normSq (dqSt p * dqSt q) = 1 := by
    rw [map_mul, hp.normSq_dqSt, hq.normSq_dqSt, mul_one]
  have hre_q : (dqInf q * star (dqSt q)).re = 0 := by
    rw [← re_star_mul_eq_re_mul_star]
    exact (cor_2_3_sc_zero hq).2
  have hq_pure : 2 * (dqInf q * star (dqSt q)) =
      Quaternion.ofVec (WithLp.toLp 2 (dqToTransVec q)) := by
    rw [two_mul_quat_eq_smul]
    ext
    · simp only [QuaternionAlgebra.re_smul, smul_eq_mul, hre_q, mul_zero, Quaternion.re_ofVec]
    · simp [Quaternion.ofVec_def, Quaternion.mkVec_def, two_mul_quat_eq_smul]
    · simp [Quaternion.ofVec_def, Quaternion.mkVec_def, two_mul_quat_eq_smul]
    · simp [Quaternion.ofVec_def, Quaternion.mkVec_def, two_mul_quat_eq_smul]
  have hprod : 2 * (dqInf (p * q) * star (dqSt (p * q))) =
      Quaternion.ofVec (WithLp.toLp 2 (quatToRot (dqSt p) *ᵥ dqToTransVec q)) +
        2 * (dqInf p * star (dqSt p)) := by
    rw [dqSt_mul, dqInf_mul, star_mul, two_mul_quat_eq_smul, two_mul_quat_eq_smul]
    calc
      (2 : ℝ) • ((dqSt p * dqInf q + dqInf p * dqSt q) * (star (dqSt q) * star (dqSt p)))
          = dqSt p * (2 * (dqInf q * star (dqSt q))) * star (dqSt p) +
              (2 : ℝ) • (dqInf p * (dqSt q * star (dqSt q)) * star (dqSt p)) := by
              rw [two_mul_quat_eq_smul, add_mul, smul_add, mul_smul_comm, smul_mul_assoc]
              simp only [mul_assoc]
      _ = dqSt p * Quaternion.ofVec (WithLp.toLp 2 (dqToTransVec q)) * star (dqSt p) +
              (2 : ℝ) • (dqInf p * star (dqSt p)) := by
              rw [hq_pure, quat_self_mul_star_one hq.normSq_dqSt, mul_one]
      _ = Quaternion.ofVec (WithLp.toLp 2 (quatToRot (dqSt p) *ᵥ dqToTransVec q)) +
              (2 : ℝ) • (dqInf p * star (dqSt p)) := by
              rw [quatToRot_mulVec_eq_rotateVec, Quaternion.ofVec_rotateVec]
  have ht_eq : quatToRot (dqSt p) *ᵥ dqToTransVec q + dqToTransVec p = dqToTransVec (p * q) := by
    ext i
    fin_cases i <;>
      simp only [dqToTransVec_def, hprod, Pi.add_apply, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, Quaternion.ofVec_def,
        Quaternion.mkVec_def] <;>
      rfl
  rw [dqToHomMatrix_def, dqToHomMatrix_def, dqToHomMatrix_def, homMatrix_mul, ← quatToRot_mul,
    ← dqToHomMatrix_rotTransToDQ hst_norm, ht_eq, ← dqSt_mul,
    rotTransToDQ_dqToHomMatrix (hp.mul hq), ← dqToHomMatrix_def]

end HomogeneousTransformations

end Papers.arxiv_2209_07870
