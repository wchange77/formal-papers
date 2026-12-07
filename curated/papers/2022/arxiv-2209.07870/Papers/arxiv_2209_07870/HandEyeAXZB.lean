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

public import Papers.arxiv_2209_07870.QuaternionMatrices
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Quaternion Optimization for the Hand-Eye Calibration Equation $AX = ZB$

This module formalizes Section 4 and the relative-motion reduction in Section 5 of Chen, Ling, Qi,
and Yan (`arXiv:2209.07870v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Dual quaternion model and relative-motion reduction (`\eqref{eq3-9}`–`\eqref{eq3-11}`)**:
   - The residual ${\bf g}(x, z) = {\bf a} x - z {\bf b}$ (`residualAXZB`), its standard and
     infinitesimal parts (`residualAXZBSt`, `residualAXZBInf`), the exact relative-motion
     reductions `axzb_rel_motion_axxb`, `axzb_rel_motion_homMatrix`, and
     `axzb_rel_motion_homMatrix_eq` (with explicit $4 \times 4$ inverse `homMatrixInv`) from
     $AX = ZB$ to $AX = XB$, optimality predicates `IsOptimalAXZB` and `IsOptimalRotAXZB`,
     `IsRotationwiseNoiselessAXZB`, and the $AX = ZB$ counterpart of Proposition 3.1
     (`optimalAXZB_implies_optimalRotAXZB`, `noiselessAXZB_iff`, and the non-degenerate witness
     `axzb_noiseless_nondegenerate_witness`).
2. **Bilinear forms $K_{11}, K_{12}, K_{21}$ and SVD characterization (`\eqref{eq3-12}`)**:
   - Matrices `matK11`, `matK12`, `matK21` (`\eqref{eq_K11}`, `\eqref{eq_K12}`, `\eqref{eq_K21}`),
     the squared residual expansion `normSq_residualAXZBSt_eq`, equivalence
     `isOptimalRotAXZB_iff_eq3_12`, and the SVD characterization of $\overrightarrow{\Omega_{st}}$
     (`bilinForm_matK11_le_sig1`, `bilinForm_matK11_eq_sig1_iff`, `noiselessAXZB_iff_sig1_eq_n`).
3. **Regularized QCQP `\eqref{eq3-14}`, noisy case `\eqref{eq3-16}`, patching `\eqref{eq3-16+}`,
   and Algorithm 2**:
   - Objective and constraint equivalences `regObjAXZB_eq_eq3_14` and `eq3_13_feasible_iff_eq3_14`
     of `\eqref{eq3-13}` and `\eqref{eq3-14}`, cross-term reductions `sc_residualAXZB_st_inf_eq`
     and `sc_residualAXZB_st_inf_eq_of_svd` via Corollary 2.3, symmetrized objective
     `bilinForm_K12_add_K21_param_sym`, repaired minimization objective
     `patchingObjAXZB_eq_normSq_inf`, and Algorithm 2 (`algorithm2SolDQs`,
     `algorithm2SolMatrices`, `isUnitDQ_algorithm2SolDQs`, `algorithm2SolMatrices_valid`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open TrivSqZeroExt DualNumber Quaternion
open scoped Matrix Quaternion BigOperators

namespace Papers.arxiv_2209_07870

/-! ### 1. Bilinear Forms, Quadratic Forms, and Symmetric Part -/

section BilinearForms

/-- Bilinear form `uᵀ A v` on finite real coordinate vectors. -/
def axzbBilinForm {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (u : Fin m → ℝ) (v : Fin p → ℝ) : ℝ :=
  dotProduct u (A *ᵥ v)

/-- Quadratic form `yᵀ A y` on `Fin m → ℝ`. -/
def axzbQuadForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) : ℝ :=
  axzbBilinForm A y y

/-- Symmetric part `(A + Aᵀ) / 2` of a square real matrix `A`. -/
noncomputable def axzbSymPart {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Unfolding formula for `axzbBilinForm`. -/
theorem axzbBilinForm_def {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (u : Fin m → ℝ) (v : Fin p → ℝ) :
    axzbBilinForm A u v = dotProduct u (A *ᵥ v) := by
  rw [axzbBilinForm]

/-- Unfolding formula for `axzbQuadForm`. -/
theorem axzbQuadForm_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    axzbQuadForm A y = dotProduct y (A *ᵥ y) := by
  rw [axzbQuadForm, axzbBilinForm_def]

/-- Unfolding formula for `axzbSymPart`. -/
theorem axzbSymPart_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    axzbSymPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by
  rw [axzbSymPart]

@[simp] theorem axzbSymPart_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    axzbSymPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  rw [axzbSymPart_def]; simp

private lemma axzbBilinForm_transpose {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (u : Fin m → ℝ) (v : Fin p → ℝ) :
    axzbBilinForm Aᵀ v u = axzbBilinForm A u v := by
  rw [axzbBilinForm_def, axzbBilinForm_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm]

private lemma axzbBilinForm_mulVec_left_right {m p q r : ℕ}
    (Q1 : Matrix (Fin m) (Fin p) ℝ) (A : Matrix (Fin m) (Fin q) ℝ)
    (Q2 : Matrix (Fin q) (Fin r) ℝ) (u : Fin p → ℝ) (v : Fin r → ℝ) :
    axzbBilinForm A (Q1 *ᵥ u) (Q2 *ᵥ v) = axzbBilinForm (Q1ᵀ * A * Q2) u v := by
  rw [axzbBilinForm_def, axzbBilinForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (v := u), Matrix.vecMul_transpose]

private lemma axzbQuadForm_axzbSymPart {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    axzbQuadForm (axzbSymPart A) y = axzbQuadForm A y := by
  rw [axzbQuadForm_def, axzbSymPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add]
  have hT : dotProduct y (Aᵀ *ᵥ y) = axzbQuadForm A y := by
    rw [← axzbBilinForm_def, axzbBilinForm_transpose, axzbQuadForm]
  rw [← axzbBilinForm_def, hT, axzbQuadForm]; ring

end BilinearForms

/-! ### 2. Dual Quaternion Formulation and Relative-Motion Reduction -/

section ResidualAndOptimality

/-- Dual quaternion residual vector `g(x, z) = a x - z b ∈ DQ^n` (`\eqref{eq3-9}`). -/
def residualAXZB {n : ℕ} (a b : DQVec n) (x z : DQ) : DQVec n :=
  fun i ↦ a i * x - z * b i

/-- Standard quaternion residual `g_st(x_st, z_st) = a_st x_st - z_st b_st ∈ ℍ[ℝ]^n`
(`\eqref{eq3-11}`). -/
def residualAXZBSt {n : ℕ} (a b : DQVec n) (x_st z_st : ℍ[ℝ]) : QVec n :=
  fun i ↦ dqSt (a i) * x_st - z_st * dqSt (b i)

/-- Infinitesimal quaternion residual
`g_I(x, z) = a_st x_I + a_I x_st - z_st b_I - z_I b_st ∈ ℍ[ℝ]^n` (line 579). -/
def residualAXZBInf {n : ℕ} (a b : DQVec n) (x z : DQ) : QVec n :=
  fun i ↦ dqSt (a i) * dqInf x + dqInf (a i) * dqSt x -
    dqSt z * dqInf (b i) - dqInf z * dqSt (b i)

/-- Unfolding formula for `residualAXZB`. -/
theorem residualAXZB_def {n : ℕ} (a b : DQVec n) (x z : DQ) :
    residualAXZB a b x z = fun i ↦ a i * x - z * b i := by
  funext i; rw [residualAXZB]

/-- Unfolding formula for `residualAXZBSt`. -/
theorem residualAXZBSt_def {n : ℕ} (a b : DQVec n) (x_st z_st : ℍ[ℝ]) :
    residualAXZBSt a b x_st z_st = fun i ↦ dqSt (a i) * x_st - z_st * dqSt (b i) := by
  funext i; rw [residualAXZBSt]

/-- Unfolding formula for `residualAXZBInf`. -/
theorem residualAXZBInf_def {n : ℕ} (a b : DQVec n) (x z : DQ) :
    residualAXZBInf a b x z = fun i ↦
      dqSt (a i) * dqInf x + dqInf (a i) * dqSt x -
        dqSt z * dqInf (b i) - dqInf z * dqSt (b i) := by
  funext i; rw [residualAXZBInf]

@[simp] theorem residualAXZB_apply {n : ℕ} (a b : DQVec n) (x z : DQ) (i : Fin n) :
    residualAXZB a b x z i = a i * x - z * b i := by
  rw [residualAXZB_def]

@[simp] theorem residualAXZBSt_apply {n : ℕ} (a b : DQVec n) (x_st z_st : ℍ[ℝ]) (i : Fin n) :
    residualAXZBSt a b x_st z_st i = dqSt (a i) * x_st - z_st * dqSt (b i) := by
  rw [residualAXZBSt_def]

@[simp] theorem residualAXZBInf_apply {n : ℕ} (a b : DQVec n) (x z : DQ) (i : Fin n) :
    residualAXZBInf a b x z i =
      dqSt (a i) * dqInf x + dqInf (a i) * dqSt x -
        dqSt z * dqInf (b i) - dqInf z * dqSt (b i) := by
  rw [residualAXZBInf_def]

/-- Standard part of `residualAXZB a b x z` equals `residualAXZBSt a b (dqSt x) (dqSt z)`. -/
@[simp] theorem dqVecSt_residualAXZB {n : ℕ} (a b : DQVec n) (x z : DQ) :
    dqVecSt (residualAXZB a b x z) = residualAXZBSt a b (dqSt x) (dqSt z) := by
  funext i; simp

/-- Infinitesimal part of `residualAXZB a b x z` equals `residualAXZBInf a b x z`. -/
@[simp] theorem dqVecInf_residualAXZB {n : ℕ} (a b : DQVec n) (x z : DQ) :
    dqVecInf (residualAXZB a b x z) = residualAXZBInf a b x z := by
  funext i; simp [sub_add_eq_sub_sub]

/-- Vectorized form of `residualAXZBSt` via `leftQuatMat` and `rightQuatMat`. -/
theorem quatToVec_residualAXZBSt {n : ℕ} (a b : DQVec n) (x_st z_st : ℍ[ℝ]) (i : Fin n) :
    quatToVec (residualAXZBSt a b x_st z_st i) =
      leftQuatMat (dqSt (a i)) *ᵥ quatToVec x_st -
        rightQuatMat (dqSt (b i)) *ᵥ quatToVec z_st := by
  rw [residualAXZBSt_apply, quatToVec_sub, (prop_2_1_iv (dqSt (a i)) x_st).1,
    (prop_2_1_iv z_st (dqSt (b i))).2]

/-- Vectorized form of `residualAXZBInf` via `leftQuatMat` and `rightQuatMat` (line 579). -/
theorem quatToVec_residualAXZBInf {n : ℕ} (a b : DQVec n) (x z : DQ) (i : Fin n) :
    quatToVec (residualAXZBInf a b x z i) =
      leftQuatMat (dqSt (a i)) *ᵥ quatToVec (dqInf x) +
        leftQuatMat (dqInf (a i)) *ᵥ quatToVec (dqSt x) -
        rightQuatMat (dqInf (b i)) *ᵥ quatToVec (dqSt z) -
        rightQuatMat (dqSt (b i)) *ᵥ quatToVec (dqInf z) := by
  rw [residualAXZBInf_apply, quatToVec_sub, quatToVec_sub, quatToVec_add,
    (prop_2_1_iv (dqSt (a i)) (dqInf x)).1, (prop_2_1_iv (dqInf (a i)) (dqSt x)).1,
    (prop_2_1_iv (dqSt z) (dqInf (b i))).2, (prop_2_1_iv (dqInf z) (dqSt (b i))).2]

private lemma star_mul_self_of_isUnitDQ {q : DQ} (hq : IsUnitDQ q) : star q * q = 1 :=
  Unitary.star_mul_self_of_mem ((isUnitDQ_iff_mem_unitary q).mp hq)

private lemma mul_star_self_of_isUnitDQ {q : DQ} (hq : IsUnitDQ q) : q * star q = 1 :=
  Unitary.mul_star_self_of_mem ((isUnitDQ_iff_mem_unitary q).mp hq)

/-- **Relative-motion reduction from $AX = ZB$ to $AX = XB$ (Section 5, line 701)**:
if `a₁ x = z b₁` and `a₂ x = z b₂` with `a₁, b₁` unit dual quaternions, then
`(a₁^* a₂) x = x (b₁^* b₂)`. -/
theorem axzb_rel_motion_axxb {a₁ a₂ b₁ b₂ x z : DQ}
    (ha₁ : IsUnitDQ a₁) (hb₁ : IsUnitDQ b₁)
    (h₁ : a₁ * x = z * b₁) (h₂ : a₂ * x = z * b₂) :
    (star a₁ * a₂) * x = x * (star b₁ * b₂) := by
  have hxb₁ : x * star b₁ = star a₁ * z := by
    calc
      x * star b₁ = ((star a₁ * a₁) * x) * star b₁ := by
        rw [star_mul_self_of_isUnitDQ ha₁, one_mul]
      _ = star a₁ * ((a₁ * x) * star b₁) := by simp only [mul_assoc]
      _ = star a₁ * ((z * b₁) * star b₁) := by rw [h₁]
      _ = star a₁ * (z * (b₁ * star b₁)) := by simp only [mul_assoc]
      _ = star a₁ * z := by rw [mul_star_self_of_isUnitDQ hb₁, mul_one]
  calc
    (star a₁ * a₂) * x = star a₁ * (a₂ * x) := by rw [mul_assoc]
    _ = star a₁ * (z * b₂) := by rw [h₂]
    _ = (star a₁ * z) * b₂ := by rw [← mul_assoc]
    _ = (x * star b₁) * b₂ := by rw [hxb₁]
    _ = x * (star b₁ * b₂) := by rw [mul_assoc]

/-- $SE(3)$ homogeneous matrix counterpart of `axzb_rel_motion_axxb`:
`(A₁^* A₂) X = X (B₁^* B₂)`. -/
theorem axzb_rel_motion_homMatrix {a₁ a₂ b₁ b₂ x z : DQ}
    (ha₁ : IsUnitDQ a₁) (ha₂ : IsUnitDQ a₂) (hb₁ : IsUnitDQ b₁) (hb₂ : IsUnitDQ b₂)
    (hx : IsUnitDQ x) (h₁ : a₁ * x = z * b₁) (h₂ : a₂ * x = z * b₂) :
    dqToHomMatrix (star a₁ * a₂) * dqToHomMatrix x =
      dqToHomMatrix x * dqToHomMatrix (star b₁ * b₂) := by
  rw [← dqToHomMatrix_mul (ha₁.star.mul ha₂) hx,
    axzb_rel_motion_axxb ha₁ hb₁ h₁ h₂,
    dqToHomMatrix_mul hx (hb₁.star.mul hb₂)]

/-- Explicit $4 \times 4$ homogeneous matrix inverse `[[Rᵀ, -Rᵀ t], [0ᵀ, 1]]` for an orthogonal
rotation `R` and translation `t ∈ ℝ³`. -/
def homMatrixInv (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  homMatrix Rᵀ (-(Rᵀ *ᵥ t))

/-- Unfolding formula for `homMatrixInv`. -/
theorem homMatrixInv_def (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) :
    homMatrixInv R t = homMatrix Rᵀ (-(Rᵀ *ᵥ t)) := by
  rw [homMatrixInv]

/-- Right inverse identity `homMatrix R t * homMatrixInv R t = 1` when `R * Rᵀ = 1`. -/
theorem homMatrix_mul_inv {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1) (t : Fin 3 → ℝ) :
    homMatrix R t * homMatrixInv R t = 1 := by
  rw [homMatrixInv_def, homMatrix_mul, hR, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hR,
    Matrix.one_mulVec, neg_add_cancel, homMatrix_one_zero]

/-- Left inverse identity `homMatrixInv R t * homMatrix R t = 1` when `Rᵀ * R = 1`. -/
theorem homMatrix_inv_mul {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (t : Fin 3 → ℝ) :
    homMatrixInv R t * homMatrix R t = 1 := by
  rw [homMatrixInv_def, homMatrix_mul, hR, add_neg_cancel, homMatrix_one_zero]

/-- **Matrix-level relative-motion reduction from $AX = ZB$ to $AX = XB$ (Section 5, line 701)**:
if `A₁ X = Z B₁` and `A₂ X = Z B₂` for rigid-body homogeneous matrices `(R_*, t_*)` with orthogonal
rotations, then `(A₁⁻¹ A₂) X = X (B₁⁻¹ B₂)`. -/
theorem axzb_rel_motion_homMatrix_eq
    {R_A1 R_A2 R_B1 R_B2 R_X R_Z : Matrix (Fin 3) (Fin 3) ℝ}
    {t_A1 t_A2 t_B1 t_B2 t_X t_Z : Fin 3 → ℝ}
    (hA1 : R_A1ᵀ * R_A1 = 1) (_hA2 : R_A2ᵀ * R_A2 = 1)
    (hB1 : R_B1ᵀ * R_B1 = 1) (_hB2 : R_B2ᵀ * R_B2 = 1)
    (_hX : R_Xᵀ * R_X = 1) (_hZ : R_Zᵀ * R_Z = 1)
    (h₁ : homMatrix R_A1 t_A1 * homMatrix R_X t_X = homMatrix R_Z t_Z * homMatrix R_B1 t_B1)
    (h₂ : homMatrix R_A2 t_A2 * homMatrix R_X t_X = homMatrix R_Z t_Z * homMatrix R_B2 t_B2) :
    (homMatrixInv R_A1 t_A1 * homMatrix R_A2 t_A2) * homMatrix R_X t_X =
      homMatrix R_X t_X * (homMatrixInv R_B1 t_B1 * homMatrix R_B2 t_B2) := by
  have hXB1 : homMatrix R_X t_X * homMatrixInv R_B1 t_B1 =
      homMatrixInv R_A1 t_A1 * homMatrix R_Z t_Z := by
    calc
      homMatrix R_X t_X * homMatrixInv R_B1 t_B1
          = ((homMatrixInv R_A1 t_A1 * homMatrix R_A1 t_A1) * homMatrix R_X t_X) *
              homMatrixInv R_B1 t_B1 := by
            rw [homMatrix_inv_mul hA1 t_A1, one_mul]
      _ = homMatrixInv R_A1 t_A1 *
            ((homMatrix R_A1 t_A1 * homMatrix R_X t_X) * homMatrixInv R_B1 t_B1) := by
            simp only [Matrix.mul_assoc]
      _ = homMatrixInv R_A1 t_A1 *
            ((homMatrix R_Z t_Z * homMatrix R_B1 t_B1) * homMatrixInv R_B1 t_B1) := by
            rw [h₁]
      _ = homMatrixInv R_A1 t_A1 *
            (homMatrix R_Z t_Z * (homMatrix R_B1 t_B1 * homMatrixInv R_B1 t_B1)) := by
            simp only [Matrix.mul_assoc]
      _ = homMatrixInv R_A1 t_A1 * homMatrix R_Z t_Z := by
            rw [homMatrix_mul_inv (mul_eq_one_comm.mp hB1) t_B1, Matrix.mul_one]
  calc
    (homMatrixInv R_A1 t_A1 * homMatrix R_A2 t_A2) * homMatrix R_X t_X
        = homMatrixInv R_A1 t_A1 * (homMatrix R_A2 t_A2 * homMatrix R_X t_X) := by
          rw [Matrix.mul_assoc]
    _ = homMatrixInv R_A1 t_A1 * (homMatrix R_Z t_Z * homMatrix R_B2 t_B2) := by
          rw [h₂]
    _ = (homMatrixInv R_A1 t_A1 * homMatrix R_Z t_Z) * homMatrix R_B2 t_B2 := by
          rw [← Matrix.mul_assoc]
    _ = (homMatrix R_X t_X * homMatrixInv R_B1 t_B1) * homMatrix R_B2 t_B2 := by
          rw [hXB1]
    _ = homMatrix R_X t_X * (homMatrixInv R_B1 t_B1 * homMatrix R_B2 t_B2) := by
          rw [Matrix.mul_assoc]

/-- Global optimality predicate for the dual quaternion optimization problem `\eqref{eq3-10}`. -/
def IsOptimalAXZB {n : ℕ} (a b : DQVec n) (xhat zhat : DQ) : Prop :=
  IsUnitDQ xhat ∧ IsUnitDQ zhat ∧
    ∀ x z : DQ, IsUnitDQ x → IsUnitDQ z →
      dualLe (dqVecNorm (residualAXZB a b xhat zhat)) (dqVecNorm (residualAXZB a b x z))

/-- Optimality predicate for the quaternion rotational subproblem `\eqref{eq3-11}`. -/
def IsOptimalRotAXZB {n : ℕ} (a b : DQVec n) (x_st z_st : ℍ[ℝ]) : Prop :=
  normSq x_st = 1 ∧ normSq z_st = 1 ∧
    ∀ u v : ℍ[ℝ], normSq u = 1 → normSq v = 1 →
      quatVecNorm (residualAXZBSt a b x_st z_st) ^ 2 ≤ quatVecNorm (residualAXZBSt a b u v) ^ 2

/-- Rotationwise noiseless predicate for $AX = ZB$ (lines 535–536): existence of unit
quaternions `u, v` with zero rotational residual `‖a_st u - v b_st‖₂ = 0`. -/
def IsRotationwiseNoiselessAXZB {n : ℕ} (a b : DQVec n) : Prop :=
  ∃ u v : ℍ[ℝ], normSq u = 1 ∧ normSq v = 1 ∧ quatVecNorm (residualAXZBSt a b u v) = 0

/-- Unfolding formula for `IsOptimalAXZB`. -/
theorem isOptimalAXZB_def {n : ℕ} (a b : DQVec n) (xhat zhat : DQ) :
    IsOptimalAXZB a b xhat zhat ↔
      IsUnitDQ xhat ∧ IsUnitDQ zhat ∧
        ∀ x z : DQ, IsUnitDQ x → IsUnitDQ z →
          dualLe (dqVecNorm (residualAXZB a b xhat zhat)) (dqVecNorm (residualAXZB a b x z)) :=
  Iff.rfl

/-- Unfolding formula for `IsOptimalRotAXZB`. -/
theorem isOptimalRotAXZB_def {n : ℕ} (a b : DQVec n) (x_st z_st : ℍ[ℝ]) :
    IsOptimalRotAXZB a b x_st z_st ↔
      normSq x_st = 1 ∧ normSq z_st = 1 ∧
        ∀ u v : ℍ[ℝ], normSq u = 1 → normSq v = 1 →
          quatVecNorm (residualAXZBSt a b x_st z_st) ^ 2 ≤
            quatVecNorm (residualAXZBSt a b u v) ^ 2 :=
  Iff.rfl

/-- Unfolding formula for `IsRotationwiseNoiselessAXZB`. -/
theorem isRotationwiseNoiselessAXZB_def {n : ℕ} (a b : DQVec n) :
    IsRotationwiseNoiselessAXZB a b ↔
      ∃ u v : ℍ[ℝ], normSq u = 1 ∧ normSq v = 1 ∧ quatVecNorm (residualAXZBSt a b u v) = 0 :=
  Iff.rfl

/-- **$AX = ZB$ counterpart of Proposition 3.1 (first part)**: if `(xhat, zhat)` is an optimal
solution of `\eqref{eq3-10}`, then `(dqSt xhat, dqSt zhat)` is an optimal solution of
`\eqref{eq3-11}`. -/
theorem optimalAXZB_implies_optimalRotAXZB {n : ℕ} {a b : DQVec n} {xhat zhat : DQ}
    (hopt : IsOptimalAXZB a b xhat zhat) :
    IsOptimalRotAXZB a b (dqSt xhat) (dqSt zhat) := by
  rcases hopt with ⟨hx, hz, hmin⟩
  refine ⟨hx.normSq_dqSt, hz.normSq_dqSt, fun u v hu hv ↦ ?_⟩
  have hle := fst_le_of_dualLe (hmin (mkDQ u 0) (mkDQ v 0) (IsUnitDQ.of_st hu) (IsUnitDQ.of_st hv))
  simp only [fst_dqVecNorm, dqVecSt_residualAXZB, dqSt_mkDQ] at hle
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (quatVecNorm_nonneg _), abs_of_nonneg (quatVecNorm_nonneg _)]
    exact hle)

/-- **$AX = ZB$ counterpart of Proposition 3.1 (squared-norm characterization)**:
the system is rotationwise noiseless if and only if `\eqref{eq3-11}` attains value `0`. -/
theorem noiselessAXZB_iff {n : ℕ} (a b : DQVec n) :
    IsRotationwiseNoiselessAXZB a b ↔
      ∃ u v : ℍ[ℝ], normSq u = 1 ∧ normSq v = 1 ∧ quatVecNorm (residualAXZBSt a b u v) ^ 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hu, hv, h0⟩; exact ⟨u, v, hu, hv, by rw [h0]; ring⟩
  · rintro ⟨u, v, hu, hv, h0⟩; exact ⟨u, v, hu, hv, sq_eq_zero_iff.mp h0⟩

/-- Equivalence of `IsRotationwiseNoiselessAXZB` with vanishing of the standard part of the
optimal objective value of `\eqref{eq3-10}` (lines 535–536). -/
theorem noiselessAXZB_iff_optimal_fst_zero {n : ℕ} {a b : DQVec n} {xhat zhat : DQ}
    (hopt : IsOptimalAXZB a b xhat zhat) :
    IsRotationwiseNoiselessAXZB a b ↔ (dqVecNorm (residualAXZB a b xhat zhat)).fst = 0 := by
  have hrot := optimalAXZB_implies_optimalRotAXZB hopt
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hu, hv, h0⟩
    have hle := hrot.2.2 u v hu hv
    rw [h0] at hle
    have hsq0 : quatVecNorm (residualAXZBSt a b (dqSt xhat) (dqSt zhat)) ^ 2 = 0 :=
      le_antisymm (by simpa using hle) (sq_nonneg _)
    simpa [fst_dqVecNorm, dqVecSt_residualAXZB] using sq_eq_zero_iff.mp hsq0
  · intro hfst
    simp only [fst_dqVecNorm, dqVecSt_residualAXZB] at hfst
    exact ⟨dqSt xhat, dqSt zhat, hopt.1.normSq_dqSt, hopt.2.1.normSq_dqSt, hfst⟩

end ResidualAndOptimality

/-! ### 3. Matrices $K_{11}, K_{12}, K_{21}$ and Equivalence `\eqref{eq3-11}` vs `\eqref{eq3-12}` -/

section MatricesK

/-- Matrix $K_{11} = \sum_{i=1}^n M(a_{st}^{(i)})^\top W(b_{st}^{(i)}) \in \mathbb{R}^{4 \times 4}$
(`\eqref{eq_K11}`). -/
def matK11 {n : ℕ} (a b : DQVec n) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin n, (leftQuatMat (dqSt (a i)))ᵀ * rightQuatMat (dqSt (b i))

/-- Matrix $K_{12} = \sum_{i=1}^n M(a_{st}^{(i)})^\top W(b_{\I}^{(i)}) \in \mathbb{R}^{4 \times 4}$
(`\eqref{eq_K12}`). -/
def matK12 {n : ℕ} (a b : DQVec n) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin n, (leftQuatMat (dqSt (a i)))ᵀ * rightQuatMat (dqInf (b i))

/-- Matrix $K_{21} = \sum_{i=1}^n M(a_{\I}^{(i)})^\top W(b_{st}^{(i)}) \in \mathbb{R}^{4 \times 4}$
(`\eqref{eq_K21}`). -/
def matK21 {n : ℕ} (a b : DQVec n) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin n, (leftQuatMat (dqInf (a i)))ᵀ * rightQuatMat (dqSt (b i))

/-- Unfolding formula for `matK11`. -/
theorem matK11_def {n : ℕ} (a b : DQVec n) :
    matK11 a b = ∑ i : Fin n, (leftQuatMat (dqSt (a i)))ᵀ * rightQuatMat (dqSt (b i)) := by
  rw [matK11]

/-- Unfolding formula for `matK12`. -/
theorem matK12_def {n : ℕ} (a b : DQVec n) :
    matK12 a b = ∑ i : Fin n, (leftQuatMat (dqSt (a i)))ᵀ * rightQuatMat (dqInf (b i)) := by
  rw [matK12]

/-- Unfolding formula for `matK21`. -/
theorem matK21_def {n : ℕ} (a b : DQVec n) :
    matK21 a b = ∑ i : Fin n, (leftQuatMat (dqInf (a i)))ᵀ * rightQuatMat (dqSt (b i)) := by
  rw [matK21]

private lemma re_star_mul_prod_eq_bilinForm (p q x z : ℍ[ℝ]) :
    (star (p * x) * (z * q)).re =
      axzbBilinForm ((leftQuatMat p)ᵀ * rightQuatMat q) (quatToVec x) (quatToVec z) := by
  have h1 : (star (p * x) * (z * q)).re = (star x * (star p * (z * q))).re := by
    rw [star_mul, mul_assoc]
  rw [h1, (prop_2_1_ii x (star p * (z * q))).1, (prop_2_1_iv (star p) (z * q)).1,
    (prop_2_1_iv z q).2, (prop_2_1_iii p).1, Matrix.mulVec_mulVec, axzbBilinForm_def]

private lemma normSq_sub_quat_prod (p q x z : ℍ[ℝ]) :
    normSq (p * x - z * q) =
      normSq p * normSq x + normSq z * normSq q -
        2 * axzbBilinForm ((leftQuatMat p)ᵀ * rightQuatMat q) (quatToVec x) (quatToVec z) := by
  have hre : normSq (p * x - z * q) = (star (p * x - z * q) * (p * x - z * q)).re := by
    rw [Quaternion.star_mul_self]; simp
  rw [hre, star_sub, sub_mul, mul_sub, mul_sub, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.re_sub, QuaternionAlgebra.re_sub]
  have hpx : (star (p * x) * (p * x)).re = normSq p * normSq x := by
    rw [Quaternion.star_mul_self, map_mul]; simp
  have hzq : (star (z * q) * (z * q)).re = normSq z * normSq q := by
    rw [Quaternion.star_mul_self, map_mul]; simp
  have hcross1 := re_star_mul_prod_eq_bilinForm p q x z
  have hcross2 : (star (z * q) * (p * x)).re =
      axzbBilinForm ((leftQuatMat p)ᵀ * rightQuatMat q) (quatToVec x) (quatToVec z) := by
    rw [re_star_mul_eq_re_mul_star, re_mul_comm_quat]; exact hcross1
  linarith

/-- Squared rotational residual expansion (lines 550–562):
`‖a_st x_st - z_st b_st‖₂² = 2n - 2 \overrightarrow{x_st}ᵀ K_{11} \overrightarrow{z_st}`. -/
theorem normSq_residualAXZBSt_eq {n : ℕ} (a b : DQVec n) (x_st z_st : ℍ[ℝ])
    (ha : ∀ i, normSq (dqSt (a i)) = 1) (hb : ∀ i, normSq (dqSt (b i)) = 1)
    (hx : normSq x_st = 1) (hz : normSq z_st = 1) :
    quatVecNorm (residualAXZBSt a b x_st z_st) ^ 2 =
      2 * (n : ℝ) - 2 * axzbBilinForm (matK11 a b) (quatToVec x_st) (quatToVec z_st) := by
  rw [quatVecNorm_sq]
  simp only [residualAXZBSt_apply, normSq_sub_quat_prod, ha, hb, hx, hz, mul_one,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, axzbBilinForm_def, matK11_def,
    Matrix.sum_mulVec, dotProduct_sum]
  ring

/-- **Equivalence of `\eqref{eq3-11}` and `\eqref{eq3-12}` (lines 563–569)**:
minimizing `‖a_st x_st - z_st b_st‖₂²` over unit quaternions is equivalent to maximizing
`\overrightarrow{x_st}ᵀ K_{11} \overrightarrow{z_st}` over unit vectors in `ℝ⁴`. -/
theorem isOptimalRotAXZB_iff_eq3_12 {n : ℕ} {a b : DQVec n}
    (ha : ∀ i, normSq (dqSt (a i)) = 1) (hb : ∀ i, normSq (dqSt (b i)) = 1)
    (x_st z_st : ℍ[ℝ]) :
    IsOptimalRotAXZB a b x_st z_st ↔
      dotProduct (quatToVec x_st) (quatToVec x_st) = 1 ∧
        dotProduct (quatToVec z_st) (quatToVec z_st) = 1 ∧
        ∀ u v : Fin 4 → ℝ, dotProduct u u = 1 → dotProduct v v = 1 →
          axzbBilinForm (matK11 a b) u v ≤
            axzbBilinForm (matK11 a b) (quatToVec x_st) (quatToVec z_st) := by
  rw [isOptimalRotAXZB_def]
  simp only [dotProduct_quatToVec_self]
  refine and_congr_right fun hx ↦ and_congr_right fun hz ↦
    ⟨fun h u v hu hv ↦ ?_, fun h u v hu hv ↦ ?_⟩
  · have hu' : normSq (vecToQuat u) = 1 := by
      rw [← dotProduct_quatToVec_self, quatToVec_vecToQuat, hu]
    have hv' : normSq (vecToQuat v) = 1 := by
      rw [← dotProduct_quatToVec_self, quatToVec_vecToQuat, hv]
    have hle := h (vecToQuat u) (vecToQuat v) hu' hv'
    rw [normSq_residualAXZBSt_eq a b x_st z_st ha hb hx hz,
      normSq_residualAXZBSt_eq a b (vecToQuat u) (vecToQuat v) ha hb hu' hv',
      quatToVec_vecToQuat, quatToVec_vecToQuat] at hle
    linarith
  · have hle := h (quatToVec u) (quatToVec v)
      (by rw [dotProduct_quatToVec_self, hu]) (by rw [dotProduct_quatToVec_self, hv])
    rw [normSq_residualAXZBSt_eq a b x_st z_st ha hb hx hz,
      normSq_residualAXZBSt_eq a b u v ha hb hu hv]
    linarith

end MatricesK

/-! ### 4. SVD Characterization of $\overrightarrow{\Omega_{st}}$ -/

section SVDCharacterization

/-- Submatrix consisting of the first `k` columns of a square matrix `M` (`k ≤ m`). -/
def axzbFirstCols {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (hk : k ≤ m) :
    Matrix (Fin m) (Fin k) ℝ :=
  fun i r ↦ M i ⟨r.val, lt_of_lt_of_le r.isLt hk⟩

/-- Unfolding formula for `axzbFirstCols`. -/
theorem axzbFirstCols_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (hk : k ≤ m) :
    axzbFirstCols M k hk = fun i r ↦ M i ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
  funext i r; rw [axzbFirstCols]

@[simp] theorem axzbFirstCols_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (hk : k ≤ m)
    (i : Fin m) (r : Fin k) :
    axzbFirstCols M k hk i r = M i ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
  rw [axzbFirstCols_def]

/-- If `M` is orthogonal (`Mᵀ * M = 1`), then its first `k` columns are orthonormal:
`(axzbFirstCols M k hk)ᵀ * axzbFirstCols M k hk = 1`. -/
theorem axzbFirstCols_transpose_mul_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Mᵀ * M = 1) (k : ℕ) (hk : k ≤ m) :
    (axzbFirstCols M k hk)ᵀ * axzbFirstCols M k hk = 1 := by
  ext r s
  have hentry := congrFun (congrFun hM ⟨r.val, lt_of_lt_of_le r.isLt hk⟩)
    ⟨s.val, lt_of_lt_of_le s.isLt hk⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, axzbFirstCols_apply, Matrix.one_apply,
    Fin.ext_iff] at hentry ⊢
  exact hentry

private lemma dotProduct_mulVec_of_transpose_mul_self {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) (y : Fin k → ℝ) :
    dotProduct (Q *ᵥ y) (Q *ᵥ y) = dotProduct y y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

/-- Multiplication by `axzbFirstCols M k hk` preserves Euclidean norm squared
when `Mᵀ * M = 1`. -/
theorem dotProduct_axzbFirstCols_mulVec {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Mᵀ * M = 1) (k : ℕ) (hk : k ≤ m) (y : Fin k → ℝ) :
    dotProduct (axzbFirstCols M k hk *ᵥ y) (axzbFirstCols M k hk *ᵥ y) = dotProduct y y :=
  dotProduct_mulVec_of_transpose_mul_self (axzbFirstCols_transpose_mul_self hM k hk) y

private lemma dotProduct_transpose_mulVec_of_orth {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Mᵀ * M = 1) (u : Fin m → ℝ) :
    dotProduct (Mᵀ *ᵥ u) (Mᵀ *ᵥ u) = dotProduct u u := by
  have hMM : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]

private lemma bilinForm_svd_eq_sum {U V : Matrix (Fin 4) (Fin 4) ℝ} (sig : Fin 4 → ℝ)
    (u v : Fin 4 → ℝ) :
    axzbBilinForm (U * Matrix.diagonal sig * Vᵀ) u v =
      ∑ j : Fin 4, sig j * (Uᵀ *ᵥ u) j * (Vᵀ *ᵥ v) j := by
  rw [axzbBilinForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct, Finset.sum_congr rfl]
  intro j _
  rw [Matrix.mulVec_diagonal]
  ring

private lemma transpose_mulVec_axzbFirstCols_of_orth {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Mᵀ * M = 1) (k : ℕ) (hk : k ≤ m) (y : Fin k → ℝ) (j : Fin m) :
    (Mᵀ *ᵥ (axzbFirstCols M k hk *ᵥ y)) j =
      if hj : j.val < k then y ⟨j.val, hj⟩ else 0 := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    axzbFirstCols_apply]
  have hcol : ∀ r : Fin k, ∑ i : Fin m, M i j * M i ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ =
      if j.val = r.val then 1 else 0 := by
    intro r
    have h := congrFun (congrFun hM j) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] at h
    exact h
  simp only [hcol]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
    · simp
    · intro r _ hne
      have hne' : j.val ≠ r.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hne']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · apply Finset.sum_eq_zero
    intro r _
    have hne' : j.val ≠ r.val := fun h ↦ hj (h ▸ r.isLt)
    simp [hne']

private lemma sum_filter_lt_eq_sum_fin {m k : ℕ} (hk : k ≤ m) (f : Fin m → ℝ)
    (hrest : ∀ j : Fin m, k ≤ j.val → f j = 0) :
    ∑ j : Fin m, f j = ∑ r : Fin k, f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.val < k)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val < k), f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact hrest j (Nat.not_lt.mp (Finset.mem_filter.mp hj).2)
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (r : Fin k) _ ↦ (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin m))
    ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
  · intro r₁ _ r₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  · intro j hj
    exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro _ _; rfl

/-- **Upper bound `\overrightarrow{u}ᵀ K_{11} \overrightarrow{v} ≤ σ₁` (line 581)**:
for any unit vectors `u, v ∈ ℝ⁴`, the bilinear form of `K_{11}` is bounded above by the largest
singular value `σ₁`. -/
theorem bilinForm_matK11_le_sig1 {n k : ℕ} {a b : DQVec n}
    {U V : Matrix (Fin 4) (Fin 4) ℝ} {sig : Fin 4 → ℝ} {sig1 : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : matK11 a b = U * Matrix.diagonal sig * Vᵀ)
    (hsig1_pos : 0 < sig1)
    (hsig_top : ∀ j : Fin 4, j.val < k → sig j = sig1)
    (hsig_rest : ∀ j : Fin 4, k ≤ j.val → 0 ≤ sig j ∧ sig j < sig1)
    {u v : Fin 4 → ℝ} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    axzbBilinForm (matK11 a b) u v ≤ sig1 := by
  rw [hSVD, bilinForm_svd_eq_sum]
  set α := Uᵀ *ᵥ u
  set β := Vᵀ *ᵥ v
  have hα : ∑ j : Fin 4, α j ^ 2 = 1 := by
    simpa [dotProduct, sq] using (dotProduct_transpose_mulVec_of_orth hU u).trans hu
  have hβ : ∑ j : Fin 4, β j ^ 2 = 1 := by
    simpa [dotProduct, sq] using (dotProduct_transpose_mulVec_of_orth hV v).trans hv
  have hterm : ∀ j : Fin 4, 2 * (sig j * α j * β j) ≤ sig1 * (α j ^ 2 + β j ^ 2) := by
    intro j
    have hsig_bounds : 0 ≤ sig j ∧ sig j ≤ sig1 := by
      by_cases hj : j.val < k
      · rw [hsig_top j hj]; exact ⟨le_of_lt hsig1_pos, le_rfl⟩
      · push Not at hj; exact ⟨(hsig_rest j hj).1, le_of_lt (hsig_rest j hj).2⟩
    nlinarith [sq_nonneg (α j - β j), sq_nonneg (α j), sq_nonneg (β j)]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) ↦ hterm j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hα, hβ] at hsum
  linarith

/-- **SVD characterization of $\overrightarrow{\Omega_{st}}$ (lines 580–581)**:
unit vectors `(u, v)` achieve `\overrightarrow{u}ᵀ K_{11} \overrightarrow{v} = σ₁` if and only
if `(u, v) = (Q₁ y, Q₂ y)` for a unit vector `y ∈ ℝ^k`. -/
theorem bilinForm_matK11_eq_sig1_iff {n k : ℕ} {a b : DQVec n}
    {U V : Matrix (Fin 4) (Fin 4) ℝ} {sig : Fin 4 → ℝ} {sig1 : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : matK11 a b = U * Matrix.diagonal sig * Vᵀ)
    (hk_le : k ≤ 4) (hsig1_pos : 0 < sig1)
    (hsig_top : ∀ j : Fin 4, j.val < k → sig j = sig1)
    (hsig_rest : ∀ j : Fin 4, k ≤ j.val → 0 ≤ sig j ∧ sig j < sig1)
    {u v : Fin 4 → ℝ} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    axzbBilinForm (matK11 a b) u v = sig1 ↔
      ∃ y : Fin k → ℝ, dotProduct y y = 1 ∧
        u = axzbFirstCols U k hk_le *ᵥ y ∧ v = axzbFirstCols V k hk_le *ᵥ y := by
  refine ⟨?_, ?_⟩
  · intro heq
    rw [hSVD, bilinForm_svd_eq_sum] at heq
    set α := Uᵀ *ᵥ u
    set β := Vᵀ *ᵥ v
    have hα : ∑ j : Fin 4, α j ^ 2 = 1 := by
      simpa [dotProduct, sq] using (dotProduct_transpose_mulVec_of_orth hU u).trans hu
    have hβ : ∑ j : Fin 4, β j ^ 2 = 1 := by
      simpa [dotProduct, sq] using (dotProduct_transpose_mulVec_of_orth hV v).trans hv
    have hzero_sum :
        ∑ j : Fin 4,
          (sig j * (α j - β j) ^ 2 + (sig1 - sig j) * (α j ^ 2 + β j ^ 2)) = 0 := by
      have hid : ∀ j : Fin 4,
          sig j * (α j - β j) ^ 2 + (sig1 - sig j) * (α j ^ 2 + β j ^ 2) =
            sig1 * (α j ^ 2 + β j ^ 2) - 2 * (sig j * α j * β j) := fun j ↦ by ring
      simp only [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hα, hβ, heq]
      ring
    have hterm_nonneg : ∀ j : Fin 4,
        0 ≤ sig j * (α j - β j) ^ 2 + (sig1 - sig j) * (α j ^ 2 + β j ^ 2) := by
      intro j
      by_cases hj : j.val < k
      · rw [hsig_top j hj]; nlinarith [sq_nonneg (α j - β j)]
      · push Not at hj
        exact add_nonneg (mul_nonneg (hsig_rest j hj).1 (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr (le_of_lt (hsig_rest j hj).2))
            (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp hzero_sum
    have hαβ_eq : ∀ j : Fin 4, j.val < k → α j = β j := by
      intro j hj
      have hj0 := hterm_zero j (Finset.mem_univ j)
      rw [hsig_top j hj, sub_self, zero_mul, add_zero] at hj0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hj0).resolve_left (ne_of_gt hsig1_pos)))
    have hαβ_rest : ∀ j : Fin 4, k ≤ j.val → α j = 0 ∧ β j = 0 := by
      intro j hj
      have hj0 := hterm_zero j (Finset.mem_univ j)
      have h1 : 0 ≤ sig j * (α j - β j) ^ 2 := mul_nonneg (hsig_rest j hj).1 (sq_nonneg _)
      have h2 : 0 ≤ (sig1 - sig j) * (α j ^ 2 + β j ^ 2) :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt (hsig_rest j hj).2))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hpos : sig1 - sig j ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hsig_rest j hj).2)
      have hsum_sq : α j ^ 2 + β j ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hpos
      refine ⟨sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_⟩ <;>
        nlinarith [sq_nonneg (α j), sq_nonneg (β j)]
    let y : Fin k → ℝ := fun r ↦ α ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩
    have hu_eq : u = axzbFirstCols U k hk_le *ᵥ y := by
      have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
      have hα_first : axzbFirstCols U k hk_le *ᵥ y = U *ᵥ α := by
        ext i
        simp only [Matrix.mulVec, dotProduct, axzbFirstCols_apply, y]
        exact (sum_filter_lt_eq_sum_fin hk_le (fun j ↦ U i j * α j)
          (fun j hj ↦ by rw [(hαβ_rest j hj).1, mul_zero])).symm
      rw [hα_first, show α = Uᵀ *ᵥ u from rfl, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hv_eq : v = axzbFirstCols V k hk_le *ᵥ y := by
      have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
      have hβ_first : axzbFirstCols V k hk_le *ᵥ y = V *ᵥ β := by
        ext i
        simp only [Matrix.mulVec, dotProduct, axzbFirstCols_apply, y]
        rw [sum_filter_lt_eq_sum_fin hk_le (fun j ↦ V i j * β j)
          (fun j hj ↦ by rw [(hαβ_rest j hj).2, mul_zero])]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hαβ_eq ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ r.isLt]
      rw [hβ_first, show β = Vᵀ *ᵥ v from rfl, Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
    exact ⟨y, by rw [← dotProduct_axzbFirstCols_mulVec hU k hk_le y, ← hu_eq, hu], hu_eq, hv_eq⟩
  · rintro ⟨y, hy, rfl, rfl⟩
    rw [hSVD, bilinForm_svd_eq_sum]
    simp only [transpose_mulVec_axzbFirstCols_of_orth hU k hk_le y,
      transpose_mulVec_axzbFirstCols_of_orth hV k hk_le y]
    rw [sum_filter_lt_eq_sum_fin hk_le _ (fun j hj ↦ by simp [Nat.not_lt.mpr hj])]
    simp only [Fin.isLt, dite_true]
    calc
      ∑ r : Fin k, sig ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ * y r * y r
          = sig1 * dotProduct y y := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hsig_top ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ r.isLt]; ring
      _ = sig1 := by rw [hy, mul_one]

/-- **Rotationwise noiseless criterion `IsRotationwiseNoiselessAXZB a b ↔ σ₁ = n` (line 572)**. -/
theorem noiselessAXZB_iff_sig1_eq_n {n k : ℕ} {a b : DQVec n}
    {U V : Matrix (Fin 4) (Fin 4) ℝ} {sig : Fin 4 → ℝ} {sig1 : ℝ}
    (ha : ∀ i, normSq (dqSt (a i)) = 1) (hb : ∀ i, normSq (dqSt (b i)) = 1)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : matK11 a b = U * Matrix.diagonal sig * Vᵀ)
    (hk_pos : 0 < k) (hk_le : k ≤ 4) (hsig1_pos : 0 < sig1)
    (hsig_top : ∀ j : Fin 4, j.val < k → sig j = sig1)
    (hsig_rest : ∀ j : Fin 4, k ≤ j.val → 0 ≤ sig j ∧ sig j < sig1) :
    IsRotationwiseNoiselessAXZB a b ↔ sig1 = (n : ℝ) := by
  let y₀ : Fin k → ℝ := Pi.single ⟨0, hk_pos⟩ 1
  have hy₀ : dotProduct y₀ y₀ = 1 := by simp [y₀]
  let u₀ : ℍ[ℝ] := vecToQuat (axzbFirstCols U k hk_le *ᵥ y₀)
  let v₀ : ℍ[ℝ] := vecToQuat (axzbFirstCols V k hk_le *ᵥ y₀)
  have hu₀ : normSq u₀ = 1 := by
    rw [← dotProduct_quatToVec_self]
    simp [u₀, dotProduct_axzbFirstCols_mulVec hU k hk_le y₀, hy₀]
  have hv₀ : normSq v₀ = 1 := by
    rw [← dotProduct_quatToVec_self]
    simp [v₀, dotProduct_axzbFirstCols_mulVec hV k hk_le y₀, hy₀]
  have hbilin₀ : axzbBilinForm (matK11 a b) (quatToVec u₀) (quatToVec v₀) = sig1 := by
    simp only [u₀, v₀, quatToVec_vecToQuat]
    exact (bilinForm_matK11_eq_sig1_iff hU hV hSVD hk_le hsig1_pos hsig_top hsig_rest
      (by rw [dotProduct_axzbFirstCols_mulVec hU k hk_le y₀, hy₀])
      (by rw [dotProduct_axzbFirstCols_mulVec hV k hk_le y₀, hy₀])).mpr ⟨y₀, hy₀, rfl, rfl⟩
  rw [noiselessAXZB_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hu, hv, h0⟩
    have hupper := bilinForm_matK11_le_sig1 hU hV hSVD hsig1_pos hsig_top hsig_rest
      (by rw [dotProduct_quatToVec_self, hu]) (by rw [dotProduct_quatToVec_self, hv])
    have heq_n : axzbBilinForm (matK11 a b) (quatToVec u) (quatToVec v) = (n : ℝ) := by
      rw [normSq_residualAXZBSt_eq a b u v ha hb hu hv] at h0; linarith
    have hlower : 0 ≤ quatVecNorm (residualAXZBSt a b u₀ v₀) ^ 2 := sq_nonneg _
    rw [normSq_residualAXZBSt_eq a b u₀ v₀ ha hb hu₀ hv₀, hbilin₀] at hlower
    linarith
  · intro hsig_eq
    refine ⟨u₀, v₀, hu₀, hv₀, ?_⟩
    rw [normSq_residualAXZBSt_eq a b u₀ v₀ ha hb hu₀ hv₀, hbilin₀, hsig_eq]; ring

end SVDCharacterization

/-! ### 5. Regularized QCQP `\eqref{eq3-13}` $\iff$ `\eqref{eq3-14}` -/

section RegularizedQCQP

/-- Objective function of the regularized optimization problem `\eqref{eq3-13}`:
`‖g_I(x, z)‖₂² + γ (|x_st|² + |x_I|² + |z_st|² + |z_I|²)`. -/
noncomputable def regObjAXZB {n : ℕ} (a b : DQVec n) (γ : ℝ) (x z : DQ) : ℝ :=
  quatVecNorm (residualAXZBInf a b x z) ^ 2 +
    γ * (normSq (dqSt x) + normSq (dqInf x) + normSq (dqSt z) + normSq (dqInf z))

/-- Objective function of the QCQP `\eqref{eq3-14}` (line 585). -/
def eq3_14_obj {n k : ℕ} (a b : DQVec n)
    (Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ) (γ : ℝ)
    (y : Fin k → ℝ) (x_inf z_inf : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin n,
    dotProduct
      (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ (Q1 *ᵥ y) -
        rightQuatMat (dqInf (b i)) *ᵥ (Q2 *ᵥ y) - rightQuatMat (dqSt (b i)) *ᵥ z_inf)
      (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ (Q1 *ᵥ y) -
        rightQuatMat (dqInf (b i)) *ᵥ (Q2 *ᵥ y) - rightQuatMat (dqSt (b i)) *ᵥ z_inf)) +
    γ * (dotProduct x_inf x_inf + dotProduct z_inf z_inf + 2 * dotProduct y y)

/-- Unfolding formula for `regObjAXZB`. -/
theorem regObjAXZB_def {n : ℕ} (a b : DQVec n) (γ : ℝ) (x z : DQ) :
    regObjAXZB a b γ x z =
      quatVecNorm (residualAXZBInf a b x z) ^ 2 +
        γ * (normSq (dqSt x) + normSq (dqInf x) + normSq (dqSt z) + normSq (dqInf z)) := by
  rw [regObjAXZB]

/-- Unfolding formula for `eq3_14_obj`. -/
theorem eq3_14_obj_def {n k : ℕ} (a b : DQVec n)
    (Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ) (γ : ℝ)
    (y : Fin k → ℝ) (x_inf z_inf : Fin 4 → ℝ) :
    eq3_14_obj a b Q1 Q2 γ y x_inf z_inf =
      (∑ i : Fin n,
        dotProduct
          (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ (Q1 *ᵥ y) -
            rightQuatMat (dqInf (b i)) *ᵥ (Q2 *ᵥ y) - rightQuatMat (dqSt (b i)) *ᵥ z_inf)
          (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ (Q1 *ᵥ y) -
            rightQuatMat (dqInf (b i)) *ᵥ (Q2 *ᵥ y) - rightQuatMat (dqSt (b i)) *ᵥ z_inf)) +
        γ * (dotProduct x_inf x_inf + dotProduct z_inf z_inf + 2 * dotProduct y y) := by
  rw [eq3_14_obj]

/-- **Equivalence of objectives `\eqref{eq3-13}` and `\eqref{eq3-14}` (lines 582–587)**:
when `\overrightarrow{x_st} = Q₁ y`, `\overrightarrow{z_st} = Q₂ y`, `Q₁ᵀ Q₁ = I_k`,
`Q₂ᵀ Q₂ = I_k`, and `yᵀ y = 1`, `regObjAXZB` equals `eq3_14_obj`. -/
theorem regObjAXZB_eq_eq3_14 {n k : ℕ} (a b : DQVec n)
    {Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ} (hQ1 : Q1ᵀ * Q1 = 1) (hQ2 : Q2ᵀ * Q2 = 1)
    (γ : ℝ) {x z : DQ} {y : Fin k → ℝ}
    (hx : quatToVec (dqSt x) = Q1 *ᵥ y) (hz : quatToVec (dqSt z) = Q2 *ᵥ y)
    (hy : dotProduct y y = 1) :
    regObjAXZB a b γ x z =
      eq3_14_obj a b Q1 Q2 γ y (quatToVec (dqInf x)) (quatToVec (dqInf z)) := by
  rw [regObjAXZB_def, eq3_14_obj_def, quatVecNorm_sq]
  have hsum : (∑ i : Fin n, normSq (residualAXZBInf a b x z i)) =
      ∑ i : Fin n,
        dotProduct
          (leftQuatMat (dqSt (a i)) *ᵥ quatToVec (dqInf x) +
            leftQuatMat (dqInf (a i)) *ᵥ (Q1 *ᵥ y) -
            rightQuatMat (dqInf (b i)) *ᵥ (Q2 *ᵥ y) -
            rightQuatMat (dqSt (b i)) *ᵥ quatToVec (dqInf z))
          (leftQuatMat (dqSt (a i)) *ᵥ quatToVec (dqInf x) +
            leftQuatMat (dqInf (a i)) *ᵥ (Q1 *ᵥ y) -
            rightQuatMat (dqInf (b i)) *ᵥ (Q2 *ᵥ y) -
            rightQuatMat (dqSt (b i)) *ᵥ quatToVec (dqInf z)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← dotProduct_quatToVec_self, quatToVec_residualAXZBInf, hx, hz]
  have hxst : normSq (dqSt x) = 1 := by
    rw [← dotProduct_quatToVec_self, hx, dotProduct_mulVec_of_transpose_mul_self hQ1 y, hy]
  have hzst : normSq (dqSt z) = 1 := by
    rw [← dotProduct_quatToVec_self, hz, dotProduct_mulVec_of_transpose_mul_self hQ2 y, hy]
  rw [hsum, hxst, hzst, hy, ← dotProduct_quatToVec_self (dqInf x),
    ← dotProduct_quatToVec_self (dqInf z)]
  ring

/-- **Equivalence of feasible sets for `\eqref{eq3-13}` and `\eqref{eq3-14}` (lines 582–587)**:
a dual quaternion pair `(x, z)` satisfies the unit dual quaternion and rotational optimality
constraints of `\eqref{eq3-13}` if and only if there exists a unit vector `y ∈ ℝ^k` parameterizing
`(\overrightarrow{x_st}, \overrightarrow{z_st}) = (Q₁ y, Q₂ y)` and satisfying the linear
orthogonality constraints `yᵀ Q₁ᵀ \overrightarrow{x_I} = 0` and `yᵀ Q₂ᵀ \overrightarrow{z_I} =
  0`. -/
theorem eq3_13_feasible_iff_eq3_14 {n k : ℕ} {a b : DQVec n}
    {U V : Matrix (Fin 4) (Fin 4) ℝ} {sig : Fin 4 → ℝ} {sig1 : ℝ}
    (ha : ∀ i, normSq (dqSt (a i)) = 1) (hb : ∀ i, normSq (dqSt (b i)) = 1)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : matK11 a b = U * Matrix.diagonal sig * Vᵀ)
    (hk_pos : 0 < k) (hk_le : k ≤ 4) (hsig1_pos : 0 < sig1)
    (hsig_top : ∀ j : Fin 4, j.val < k → sig j = sig1)
    (hsig_rest : ∀ j : Fin 4, k ≤ j.val → 0 ≤ sig j ∧ sig j < sig1)
    (x z : DQ) :
    (IsUnitDQ x ∧ IsUnitDQ z ∧ IsOptimalRotAXZB a b (dqSt x) (dqSt z)) ↔
      ∃ y : Fin k → ℝ,
        dotProduct y y = 1 ∧
        quatToVec (dqSt x) = axzbFirstCols U k hk_le *ᵥ y ∧
        quatToVec (dqSt z) = axzbFirstCols V k hk_le *ᵥ y ∧
        dotProduct y ((axzbFirstCols U k hk_le)ᵀ *ᵥ quatToVec (dqInf x)) = 0 ∧
        dotProduct y ((axzbFirstCols V k hk_le)ᵀ *ᵥ quatToVec (dqInf z)) = 0 := by
  let Q1 := axzbFirstCols U k hk_le
  let Q2 := axzbFirstCols V k hk_le
  have hQ1 : Q1ᵀ * Q1 = 1 := axzbFirstCols_transpose_mul_self hU k hk_le
  have hQ2 : Q2ᵀ * Q2 = 1 := axzbFirstCols_transpose_mul_self hV k hk_le
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hz, hopt⟩
    have hx_vec : dotProduct (quatToVec (dqSt x)) (quatToVec (dqSt x)) = 1 := by
      rw [dotProduct_quatToVec_self, hx.normSq_dqSt]
    have hz_vec : dotProduct (quatToVec (dqSt z)) (quatToVec (dqSt z)) = 1 := by
      rw [dotProduct_quatToVec_self, hz.normSq_dqSt]
    let y₀ : Fin k → ℝ := Pi.single ⟨0, hk_pos⟩ 1
    have hy₀ : dotProduct y₀ y₀ = 1 := by simp [y₀]
    have hu₀ : dotProduct (Q1 *ᵥ y₀) (Q1 *ᵥ y₀) = 1 := by
      rw [dotProduct_mulVec_of_transpose_mul_self hQ1 y₀, hy₀]
    have hv₀ : dotProduct (Q2 *ᵥ y₀) (Q2 *ᵥ y₀) = 1 := by
      rw [dotProduct_mulVec_of_transpose_mul_self hQ2 y₀, hy₀]
    have hbilin₀ : axzbBilinForm (matK11 a b) (Q1 *ᵥ y₀) (Q2 *ᵥ y₀) = sig1 :=
      (bilinForm_matK11_eq_sig1_iff hU hV hSVD hk_le hsig1_pos hsig_top hsig_rest hu₀ hv₀).mpr
        ⟨y₀, hy₀, rfl, rfl⟩
    have hle_sig1 := bilinForm_matK11_le_sig1 hU hV hSVD hsig1_pos hsig_top hsig_rest
      hx_vec hz_vec
    have hge_sig1 : sig1 ≤
      axzbBilinForm (matK11 a b) (quatToVec (dqSt x)) (quatToVec (dqSt z)) := by
      rw [← hbilin₀]
      exact ((isOptimalRotAXZB_iff_eq3_12 ha hb (dqSt x) (dqSt z)).mp hopt).2.2
        (Q1 *ᵥ y₀) (Q2 *ᵥ y₀) hu₀ hv₀
    have heq_sig1 : axzbBilinForm (matK11 a b) (quatToVec (dqSt x)) (quatToVec (dqSt z)) = sig1 :=
      le_antisymm hle_sig1 hge_sig1
    rcases (bilinForm_matK11_eq_sig1_iff hU hV hSVD hk_le hsig1_pos hsig_top hsig_rest
      hx_vec hz_vec).mp heq_sig1 with ⟨y, hy, hxy, hzy⟩
    have hx_orth : dotProduct y (Q1ᵀ *ᵥ quatToVec (dqInf x)) = 0 := by
      have hre : (dqSt x * star (dqInf x)).re = 0 := ((isUnitDQ_iff_normSq_and_re x).mp hx).2
      rw [(prop_2_1_ii (dqSt x) (dqInf x)).2.1, hxy, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm] at hre
      exact hre
    have hz_orth : dotProduct y (Q2ᵀ *ᵥ quatToVec (dqInf z)) = 0 := by
      have hre : (dqSt z * star (dqInf z)).re = 0 := ((isUnitDQ_iff_normSq_and_re z).mp hz).2
      rw [(prop_2_1_ii (dqSt z) (dqInf z)).2.1, hzy, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm] at hre
      exact hre
    exact ⟨y, hy, hxy, hzy, hx_orth, hz_orth⟩
  · rintro ⟨y, hy, hxy, hzy, hx_orth, hz_orth⟩
    have hx_vec : dotProduct (quatToVec (dqSt x)) (quatToVec (dqSt x)) = 1 := by
      rw [hxy, dotProduct_mulVec_of_transpose_mul_self hQ1 y, hy]
    have hz_vec : dotProduct (quatToVec (dqSt z)) (quatToVec (dqSt z)) = 1 := by
      rw [hzy, dotProduct_mulVec_of_transpose_mul_self hQ2 y, hy]
    have hx : IsUnitDQ x := by
      rw [isUnitDQ_iff_normSq_and_re, ← dotProduct_quatToVec_self,
        (prop_2_1_ii (dqSt x) (dqInf x)).2.1, hxy]
      refine ⟨hxy ▸ hx_vec, ?_⟩
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact hx_orth
    have hz : IsUnitDQ z := by
      rw [isUnitDQ_iff_normSq_and_re, ← dotProduct_quatToVec_self,
        (prop_2_1_ii (dqSt z) (dqInf z)).2.1, hzy]
      refine ⟨hzy ▸ hz_vec, ?_⟩
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact hz_orth
    have heq_sig1 : axzbBilinForm (matK11 a b) (quatToVec (dqSt x)) (quatToVec (dqSt z)) = sig1 :=
      (bilinForm_matK11_eq_sig1_iff hU hV hSVD hk_le hsig1_pos hsig_top hsig_rest
        hx_vec hz_vec).mpr ⟨y, hy, hxy, hzy⟩
    have hopt : IsOptimalRotAXZB a b (dqSt x) (dqSt z) := by
      rw [isOptimalRotAXZB_iff_eq3_12 ha hb (dqSt x) (dqSt z), heq_sig1]
      exact ⟨hx_vec, hz_vec, fun u v hu hv ↦
        bilinForm_matK11_le_sig1 hU hV hSVD hsig1_pos hsig_top hsig_rest hu hv⟩
    exact ⟨hx, hz, hopt⟩

end RegularizedQCQP

/-! ### 6. Noisy Case `\eqref{eq3-15}` vs `\eqref{eq3-16}` and Patching `\eqref{eq3-16+}` -/

section NoisyAndPatching

private lemma sc_residualAXZB_term_eq {ai bi x z : DQ}
    (ha : IsUnitDQ ai) (hb : IsUnitDQ bi) (hx : IsUnitDQ x) (hz : IsUnitDQ z) :
    (star (dqSt ai * dqSt x - dqSt z * dqSt bi) *
      (dqSt ai * dqInf x + dqInf ai * dqSt x - dqSt z * dqInf bi - dqInf z * dqSt bi)).re =
      -(axzbBilinForm ((leftQuatMat (dqSt ai))ᵀ * rightQuatMat (dqInf bi) +
          (leftQuatMat (dqInf ai))ᵀ * rightQuatMat (dqSt bi))
        (quatToVec (dqSt x)) (quatToVec (dqSt z)) +
        axzbBilinForm ((leftQuatMat (dqSt ai))ᵀ * rightQuatMat (dqSt bi))
          (quatToVec (dqSt x)) (quatToVec (dqInf z)) +
        axzbBilinForm ((leftQuatMat (dqSt ai))ᵀ * rightQuatMat (dqSt bi))
          (quatToVec (dqInf x)) (quatToVec (dqSt z))) := by
  have hast : star (dqSt ai) * dqSt ai = 1 := by
    rw [Quaternion.star_mul_self, ha.normSq_dqSt]; ext <;> simp
  have hzst : star (dqSt z) * dqSt z = 1 := by
    rw [Quaternion.star_mul_self, hz.normSq_dqSt]; ext <;> simp
  have hd1 : (star (dqSt ai * dqSt x) * (dqSt ai * dqInf x)).re = 0 := by
    have hmul : star (dqSt ai * dqSt x) * (dqSt ai * dqInf x) = star (dqSt x) * dqInf x := by
      calc
        star (dqSt ai * dqSt x) * (dqSt ai * dqInf x)
            = star (dqSt x) * (star (dqSt ai) * dqSt ai) * dqInf x := by
              rw [star_mul]; simp only [mul_assoc]
        _ = star (dqSt x) * dqInf x := by rw [hast, mul_one]
    rw [hmul]; exact (cor_2_3_sc_zero hx).1
  have hd2 : (star (dqSt ai * dqSt x) * (dqInf ai * dqSt x)).re = 0 := by
    rw [star_mul, ← mul_assoc]
    exact (cor_2_3_conj_sc_zero ha (dqSt x)).1
  have hd3 : (star (dqSt z * dqSt bi) * (dqSt z * dqInf bi)).re = 0 := by
    have hmul : star (dqSt z * dqSt bi) * (dqSt z * dqInf bi) = star (dqSt bi) * dqInf bi := by
      calc
        star (dqSt z * dqSt bi) * (dqSt z * dqInf bi)
            = star (dqSt bi) * (star (dqSt z) * dqSt z) * dqInf bi := by
              rw [star_mul]; simp only [mul_assoc]
        _ = star (dqSt bi) * dqInf bi := by rw [hzst, mul_one]
    rw [hmul]; exact (cor_2_3_sc_zero hb).1
  have hd4 : (star (dqSt z * dqSt bi) * (dqInf z * dqSt bi)).re = 0 := by
    rw [star_mul, ← mul_assoc]
    exact (cor_2_3_conj_sc_zero hz (dqSt bi)).1
  have hc1 := re_star_mul_prod_eq_bilinForm (dqSt ai) (dqInf bi) (dqSt x) (dqSt z)
  have hc2 := re_star_mul_prod_eq_bilinForm (dqSt ai) (dqSt bi) (dqSt x) (dqInf z)
  have hc3 : (star (dqSt z * dqSt bi) * (dqSt ai * dqInf x)).re =
      axzbBilinForm ((leftQuatMat (dqSt ai))ᵀ * rightQuatMat (dqSt bi))
        (quatToVec (dqInf x)) (quatToVec (dqSt z)) := by
    rw [re_star_mul_eq_re_mul_star, re_mul_comm_quat]
    exact re_star_mul_prod_eq_bilinForm (dqSt ai) (dqSt bi) (dqInf x) (dqSt z)
  have hc4 : (star (dqSt z * dqSt bi) * (dqInf ai * dqSt x)).re =
      axzbBilinForm ((leftQuatMat (dqInf ai))ᵀ * rightQuatMat (dqSt bi))
        (quatToVec (dqSt x)) (quatToVec (dqSt z)) := by
    rw [re_star_mul_eq_re_mul_star, re_mul_comm_quat]
    exact re_star_mul_prod_eq_bilinForm (dqInf ai) (dqSt bi) (dqSt x) (dqSt z)
  rw [star_sub, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_add, mul_add,
    QuaternionAlgebra.re_sub, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.re_add, hd1, hd2, hd3, hd4, hc1, hc2, hc3, hc4,
    axzbBilinForm_def, axzbBilinForm_def, axzbBilinForm_def, axzbBilinForm_def,
    axzbBilinForm_def, Matrix.add_mulVec, dotProduct_add]
  ring

/-- **Cross-term identity for `\eqref{eq3-15}` (lines 598–629)**:
when `a i, b i, x, z` are unit dual quaternions,
`Sc(g_st^*(x, z) g_I(x, z)) = -(x_stᵀ (K_{12} + K_{21}) z_st + x_stᵀ K_{11} z_I +
x_Iᵀ K_{11} z_st)`. -/
theorem sc_residualAXZB_st_inf_eq {n : ℕ} {a b : DQVec n} {x z : DQ}
    (ha : ∀ i, IsUnitDQ (a i)) (hb : ∀ i, IsUnitDQ (b i))
    (hx : IsUnitDQ x) (hz : IsUnitDQ z) :
    quatVecInner (residualAXZBSt a b (dqSt x) (dqSt z)) (residualAXZBInf a b x z) =
      -(axzbBilinForm (matK12 a b + matK21 a b) (quatToVec (dqSt x)) (quatToVec (dqSt z)) +
        axzbBilinForm (matK11 a b) (quatToVec (dqSt x)) (quatToVec (dqInf z)) +
        axzbBilinForm (matK11 a b) (quatToVec (dqInf x)) (quatToVec (dqSt z))) := by
  rw [quatVecInner_def]
  simp only [residualAXZBSt_apply, residualAXZBInf_apply,
    sc_residualAXZB_term_eq (ha _) (hb _) hx hz, Finset.sum_neg_distrib,
    axzbBilinForm_def, matK11_def, matK12_def, matK21_def, ← Finset.sum_add_distrib,
    Matrix.sum_mulVec, dotProduct_sum]

/-- **Reduction from `\eqref{eq3-15}` to `\eqref{eq3-16}` (lines 630–635)**:
when `(x_st, z_st)` is a singular vector pair for `σ₁` (`K_{11} z_st = σ₁ x_st` and
`K_{11}ᵀ x_st = σ₁ z_st`) and `x, z` are unit dual quaternions,
`Sc(g_st^*(x, z) g_I(x, z)) = -x_stᵀ (K_{12} + K_{21}) z_st`. -/
theorem sc_residualAXZB_st_inf_eq_of_svd {n : ℕ} {a b : DQVec n} {x z : DQ} {sig1 : ℝ}
    (ha : ∀ i, IsUnitDQ (a i)) (hb : ∀ i, IsUnitDQ (b i))
    (hx : IsUnitDQ x) (hz : IsUnitDQ z)
    (hKz : matK11 a b *ᵥ quatToVec (dqSt z) = sig1 • quatToVec (dqSt x))
    (hKtx : (matK11 a b)ᵀ *ᵥ quatToVec (dqSt x) = sig1 • quatToVec (dqSt z)) :
    quatVecInner (residualAXZBSt a b (dqSt x) (dqSt z)) (residualAXZBInf a b x z) =
      -axzbBilinForm (matK12 a b + matK21 a b) (quatToVec (dqSt x)) (quatToVec (dqSt z)) := by
  have hx_orth : dotProduct (quatToVec (dqSt x)) (quatToVec (dqInf x)) = 0 := by
    rw [← (prop_2_1_ii (dqSt x) (dqInf x)).1]; exact (cor_2_3_sc_zero hx).1
  have hz_orth : dotProduct (quatToVec (dqSt z)) (quatToVec (dqInf z)) = 0 := by
    rw [← (prop_2_1_ii (dqSt z) (dqInf z)).1]; exact (cor_2_3_sc_zero hz).1
  have h1 : axzbBilinForm (matK11 a b) (quatToVec (dqSt x)) (quatToVec (dqInf z)) = 0 := by
    rw [axzbBilinForm_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKtx,
      smul_dotProduct, smul_eq_mul, hz_orth, mul_zero]
  have h2 : axzbBilinForm (matK11 a b) (quatToVec (dqInf x)) (quatToVec (dqSt z)) = 0 := by
    rw [axzbBilinForm_def, hKz, dotProduct_smul, smul_eq_mul, dotProduct_comm, hx_orth, mul_zero]
  rw [sc_residualAXZB_st_inf_eq ha hb hx hz, h1, h2]
  ring

/-- **Symmetrized reduced quadratic form for `\eqref{eq3-16}` (line 642)**:
for `u = Q₁ y` and `v = Q₂ y`,
`uᵀ (K_{12} + K_{21}) v = yᵀ Sym(Q₁ᵀ (K_{12} + K_{21}) Q₂) y`. -/
theorem bilinForm_K12_add_K21_param_sym {n k : ℕ} (a b : DQVec n)
    (Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ) (y : Fin k → ℝ) :
    axzbBilinForm (matK12 a b + matK21 a b) (Q1 *ᵥ y) (Q2 *ᵥ y) =
      axzbQuadForm (axzbSymPart (Q1ᵀ * (matK12 a b + matK21 a b) * Q2)) y := by
  rw [axzbBilinForm_mulVec_left_right, axzbQuadForm_axzbSymPart, axzbQuadForm]

/-- Objective function of the repaired patching minimization problem `\eqref{eq3-16+}`
(lines 643–648, minimizing `‖g_I(x, z)‖₂²` over orthogonal `(x_I, z_I)`). -/
def patchingObjAXZB {n : ℕ} (a b : DQVec n) (x_st z_st x_inf z_inf : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin n,
    dotProduct
      (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ x_st -
        rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ z_inf)
      (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ x_st -
        rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ z_inf)

/-- Unfolding formula for `patchingObjAXZB`. -/
theorem patchingObjAXZB_def {n : ℕ} (a b : DQVec n) (x_st z_st x_inf z_inf : Fin 4 → ℝ) :
    patchingObjAXZB a b x_st z_st x_inf z_inf =
      ∑ i : Fin n,
        dotProduct
          (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ x_st -
            rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ z_inf)
          (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ x_st -
            rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ z_inf) := by
  rw [patchingObjAXZB]

/-- The repaired patching objective `patchingObjAXZB` equals `‖g_I(x, z)‖₂²`. -/
theorem patchingObjAXZB_eq_normSq_inf {n : ℕ} (a b : DQVec n) (x z : DQ) :
    patchingObjAXZB a b (quatToVec (dqSt x)) (quatToVec (dqSt z))
      (quatToVec (dqInf x)) (quatToVec (dqInf z)) =
      quatVecNorm (residualAXZBInf a b x z) ^ 2 := by
  rw [patchingObjAXZB_def, quatVecNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← dotProduct_quatToVec_self, quatToVec_residualAXZBInf]

end NoisyAndPatching

/-! ### 7. Algorithm 2 -/

section Algorithm2

/-- Dual quaternion solution pair `(x, z)` returned by **Algorithm 2 (`\label{alg_2}`,
lines 658–664)**, branching on whether `σ₁ = n` (regularized QCQP `\eqref{eq3-14}`) or
`σ₁ ≠ n` (eigenvector of `Sym(Q₁ᵀ (K_{12} + K_{21}) Q₂)` plus patching `\eqref{eq3-16+}`). -/
noncomputable def algorithm2SolDQs {k : ℕ} (n : ℕ) (sig1 : ℝ)
    (Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (xInfNoiseless zInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (xInfNoisy zInfNoisy : Fin 4 → ℝ) : DQ × DQ :=
  if sig1 = (n : ℝ) then
    (mkDQ (vecToQuat (Q1 *ᵥ yNoiseless)) (vecToQuat xInfNoiseless),
     mkDQ (vecToQuat (Q2 *ᵥ yNoiseless)) (vecToQuat zInfNoiseless))
  else
    (mkDQ (vecToQuat (Q1 *ᵥ yNoisy)) (vecToQuat xInfNoisy),
     mkDQ (vecToQuat (Q2 *ᵥ yNoisy)) (vecToQuat zInfNoisy))

/-- Homogeneous transformation matrix pair `(X, Z)` returned by **Algorithm 2 (`\label{alg_2}`,
line 664)** via `dqToHomMatrix`. -/
noncomputable def algorithm2SolMatrices {k : ℕ} (n : ℕ) (sig1 : ℝ)
    (Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (xInfNoiseless zInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (xInfNoisy zInfNoisy : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ :=
  let xz := algorithm2SolDQs n sig1 Q1 Q2 yNoiseless xInfNoiseless zInfNoiseless
    yNoisy xInfNoisy zInfNoisy
  (dqToHomMatrix xz.1, dqToHomMatrix xz.2)

/-- Unfolding formula for `algorithm2SolDQs`. -/
theorem algorithm2SolDQs_def {k : ℕ} (n : ℕ) (sig1 : ℝ)
    (Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (xInfNoiseless zInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (xInfNoisy zInfNoisy : Fin 4 → ℝ) :
    algorithm2SolDQs n sig1 Q1 Q2 yNoiseless xInfNoiseless zInfNoiseless
        yNoisy xInfNoisy zInfNoisy =
      if sig1 = (n : ℝ) then
        (mkDQ (vecToQuat (Q1 *ᵥ yNoiseless)) (vecToQuat xInfNoiseless),
         mkDQ (vecToQuat (Q2 *ᵥ yNoiseless)) (vecToQuat zInfNoiseless))
      else
        (mkDQ (vecToQuat (Q1 *ᵥ yNoisy)) (vecToQuat xInfNoisy),
         mkDQ (vecToQuat (Q2 *ᵥ yNoisy)) (vecToQuat zInfNoisy)) := by
  rw [algorithm2SolDQs]

/-- Unfolding formula for `algorithm2SolMatrices`. -/
theorem algorithm2SolMatrices_def {k : ℕ} (n : ℕ) (sig1 : ℝ)
    (Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (xInfNoiseless zInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (xInfNoisy zInfNoisy : Fin 4 → ℝ) :
    algorithm2SolMatrices n sig1 Q1 Q2 yNoiseless xInfNoiseless zInfNoiseless
        yNoisy xInfNoisy zInfNoisy =
      let xz := algorithm2SolDQs n sig1 Q1 Q2 yNoiseless xInfNoiseless zInfNoiseless
        yNoisy xInfNoisy zInfNoisy
      (dqToHomMatrix xz.1, dqToHomMatrix xz.2) := by
  rw [algorithm2SolMatrices]

private lemma isUnitDQ_mkDQ_vecToQuat {k : ℕ} {Q : Matrix (Fin 4) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) {y : Fin k → ℝ} {w : Fin 4 → ℝ}
    (hy : dotProduct y y = 1) (horth : dotProduct (Q *ᵥ y) w = 0) :
    IsUnitDQ (mkDQ (vecToQuat (Q *ᵥ y)) (vecToQuat w)) := by
  rw [isUnitDQ_iff_normSq_and_re, dqSt_mkDQ, dqInf_mkDQ]
  refine ⟨?_, ?_⟩
  · rw [← dotProduct_quatToVec_self, quatToVec_vecToQuat,
      dotProduct_mulVec_of_transpose_mul_self hQ y, hy]
  · rw [(prop_2_1_ii (vecToQuat (Q *ᵥ y)) (vecToQuat w)).2.1,
      quatToVec_vecToQuat, quatToVec_vecToQuat, horth]

/-- **Unit dual quaternion validity of Algorithm 2**: under the feasibility constraints of
`\eqref{eq3-14}` (when `σ₁ = n`) and `\eqref{eq3-16}`–`\eqref{eq3-16+}` (when `σ₁ ≠ n`), both
dual quaternions `(x, z)` returned by `algorithm2SolDQs` are unit dual quaternions. -/
theorem isUnitDQ_algorithm2SolDQs {k : ℕ} (n : ℕ) (sig1 : ℝ)
    {Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ} (hQ1 : Q1ᵀ * Q1 = 1) (hQ2 : Q2ᵀ * Q2 = 1)
    {yNoiseless : Fin k → ℝ} {xInfNoiseless zInfNoiseless : Fin 4 → ℝ}
    (hy_nl : dotProduct yNoiseless yNoiseless = 1)
    (hx_nl : dotProduct yNoiseless (Q1ᵀ *ᵥ xInfNoiseless) = 0)
    (hz_nl : dotProduct yNoiseless (Q2ᵀ *ᵥ zInfNoiseless) = 0)
    {yNoisy : Fin k → ℝ} {xInfNoisy zInfNoisy : Fin 4 → ℝ}
    (hy_ns : dotProduct yNoisy yNoisy = 1)
    (hx_ns : dotProduct (Q1 *ᵥ yNoisy) xInfNoisy = 0)
    (hz_ns : dotProduct (Q2 *ᵥ yNoisy) zInfNoisy = 0) :
    let xz := algorithm2SolDQs n sig1 Q1 Q2 yNoiseless xInfNoiseless zInfNoiseless
      yNoisy xInfNoisy zInfNoisy
    IsUnitDQ xz.1 ∧ IsUnitDQ xz.2 := by
  dsimp only
  rw [algorithm2SolDQs_def]
  split_ifs with hcase
  · have hx_nl' : dotProduct (Q1 *ᵥ yNoiseless) xInfNoiseless = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact hx_nl
    have hz_nl' : dotProduct (Q2 *ᵥ yNoiseless) zInfNoiseless = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact hz_nl
    exact ⟨isUnitDQ_mkDQ_vecToQuat hQ1 hy_nl hx_nl', isUnitDQ_mkDQ_vecToQuat hQ2 hy_nl hz_nl'⟩
  · exact ⟨isUnitDQ_mkDQ_vecToQuat hQ1 hy_ns hx_ns, isUnitDQ_mkDQ_vecToQuat hQ2 hy_ns hz_ns⟩

/-- **Rigid-body transformation validity of Algorithm 2**: the matrices `(X, Z)` returned by
`algorithm2SolMatrices` have the homogeneous block form `homMatrix (quatToRot _) (dqToTransVec _)`
with proper orthogonal rotation blocks (`Rᵀ R = I₃` and `det R = 1`). -/
theorem algorithm2SolMatrices_valid {k : ℕ} (n : ℕ) (sig1 : ℝ)
    {Q1 Q2 : Matrix (Fin 4) (Fin k) ℝ} (hQ1 : Q1ᵀ * Q1 = 1) (hQ2 : Q2ᵀ * Q2 = 1)
    {yNoiseless : Fin k → ℝ} {xInfNoiseless zInfNoiseless : Fin 4 → ℝ}
    (hy_nl : dotProduct yNoiseless yNoiseless = 1)
    (hx_nl : dotProduct yNoiseless (Q1ᵀ *ᵥ xInfNoiseless) = 0)
    (hz_nl : dotProduct yNoiseless (Q2ᵀ *ᵥ zInfNoiseless) = 0)
    {yNoisy : Fin k → ℝ} {xInfNoisy zInfNoisy : Fin 4 → ℝ}
    (hy_ns : dotProduct yNoisy yNoisy = 1)
    (hx_ns : dotProduct (Q1 *ᵥ yNoisy) xInfNoisy = 0)
    (hz_ns : dotProduct (Q2 *ᵥ yNoisy) zInfNoisy = 0) :
    let xz := algorithm2SolDQs n sig1 Q1 Q2 yNoiseless xInfNoiseless zInfNoiseless
      yNoisy xInfNoisy zInfNoisy
    let XZ := algorithm2SolMatrices n sig1 Q1 Q2 yNoiseless xInfNoiseless zInfNoiseless
      yNoisy xInfNoisy zInfNoisy
    XZ.1 = homMatrix (quatToRot (dqSt xz.1)) (dqToTransVec xz.1) ∧
      XZ.2 = homMatrix (quatToRot (dqSt xz.2)) (dqToTransVec xz.2) ∧
      ((quatToRot (dqSt xz.1))ᵀ * quatToRot (dqSt xz.1) = 1 ∧
        (quatToRot (dqSt xz.1)).det = 1) ∧
      ((quatToRot (dqSt xz.2))ᵀ * quatToRot (dqSt xz.2) = 1 ∧
        (quatToRot (dqSt xz.2)).det = 1) := by
  have hunit := isUnitDQ_algorithm2SolDQs n sig1 hQ1 hQ2 hy_nl hx_nl hz_nl hy_ns hx_ns hz_ns
  dsimp only at hunit ⊢
  rw [algorithm2SolMatrices_def]
  exact ⟨dqToHomMatrix_def _, dqToHomMatrix_def _,
    ⟨quatToRot_transpose_mul_self hunit.1.normSq_dqSt, det_quatToRot hunit.1.normSq_dqSt⟩,
    ⟨quatToRot_transpose_mul_self hunit.2.normSq_dqSt, det_quatToRot hunit.2.normSq_dqSt⟩⟩

end Algorithm2

/-! ### 8. Non-Degenerate Joint-Hypothesis Witness -/

section NondegenerateWitness

/-- **Unconditional non-degenerate joint-hypothesis witness**: an explicit `n = 2` noiseless
$AX = ZB$ instance with non-identity rigid motions `x, z, a 0, a 1` and nonzero translations
`dqToTransVec x`, `dqToTransVec z`, satisfying all unit dual quaternion, zero-residual, and
global/rotational optimality predicates simultaneously. -/
theorem axzb_noiseless_nondegenerate_witness :
    let x : DQ := rotTransToDQ ⟨0, 1, 0, 0⟩ ![1, 0, 0]
    let z : DQ := rotTransToDQ ⟨0, 0, 1, 0⟩ ![0, 1, 0]
    let a : DQVec 2 := ![rotTransToDQ ⟨0, 0, 0, 1⟩ ![0, 0, 2],
      rotTransToDQ ⟨0, 1, 0, 0⟩ ![3, 0, 0]]
    let b : DQVec 2 := fun i ↦ star z * a i * x
    (dqSt x ≠ 1 ∧ dqSt z ≠ 1 ∧ dqToTransVec x ≠ 0 ∧ dqToTransVec z ≠ 0 ∧
      a 0 ≠ 1 ∧ a 1 ≠ 1) ∧
      ((∀ i, IsUnitDQ (a i)) ∧ (∀ i, IsUnitDQ (b i)) ∧ IsUnitDQ x ∧ IsUnitDQ z) ∧
      residualAXZB a b x z = 0 ∧
      (IsOptimalAXZB a b x z ∧ IsOptimalRotAXZB a b (dqSt x) (dqSt z) ∧
        IsRotationwiseNoiselessAXZB a b) := by
  dsimp only
  let qx : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qz : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let qa0 : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  let qa1 : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hqx : normSq qx = 1 := by simp [qx, Quaternion.normSq_def']
  have hqz : normSq qz = 1 := by simp [qz, Quaternion.normSq_def']
  have hqa0 : normSq qa0 = 1 := by simp [qa0, Quaternion.normSq_def']
  have hqa1 : normSq qa1 = 1 := by simp [qa1, Quaternion.normSq_def']
  let x : DQ := rotTransToDQ qx ![1, 0, 0]
  let z : DQ := rotTransToDQ qz ![0, 1, 0]
  let a : DQVec 2 := ![rotTransToDQ qa0 ![0, 0, 2], rotTransToDQ qa1 ![3, 0, 0]]
  let b : DQVec 2 := fun i ↦ star z * a i * x
  have hx : IsUnitDQ x := isUnitDQ_rotTransToDQ hqx ![1, 0, 0]
  have hz : IsUnitDQ z := isUnitDQ_rotTransToDQ hqz ![0, 1, 0]
  have ha : ∀ i, IsUnitDQ (a i) := by
    intro i
    fin_cases i
    · exact isUnitDQ_rotTransToDQ hqa0 ![0, 0, 2]
    · exact isUnitDQ_rotTransToDQ hqa1 ![3, 0, 0]
  have hb : ∀ i, IsUnitDQ (b i) := fun i ↦ (hz.star.mul (ha i)).mul hx
  have hres : residualAXZB a b x z = 0 := by
    funext i
    simp only [residualAXZB_apply, b, Pi.zero_apply]
    have hmul : z * (star z * a i * x) = a i * x := by
      calc
        z * (star z * a i * x) = (z * star z) * (a i * x) := by simp only [mul_assoc]
        _ = a i * x := by rw [mul_star_self_of_isUnitDQ hz, one_mul]
    rw [hmul, sub_self]
  have hopt : IsOptimalAXZB a b x z := by
    refine ⟨hx, hz, fun u v _ _ ↦ ?_⟩
    rw [hres, dqVecNorm_zero]
    exact dqVecNorm_nonneg (residualAXZB a b u v)
  have hrot_opt : IsOptimalRotAXZB a b (dqSt x) (dqSt z) :=
    optimalAXZB_implies_optimalRotAXZB hopt
  have hnoiseless : IsRotationwiseNoiselessAXZB a b := by
    refine ⟨dqSt x, dqSt z, hx.normSq_dqSt, hz.normSq_dqSt, ?_⟩
    have hst0 : residualAXZBSt a b (dqSt x) (dqSt z) = 0 := by
      rw [← dqVecSt_residualAXZB, hres, dqVecSt_zero]
    rw [hst0, quatVecNorm_zero]
  have hnondeg : dqSt x ≠ 1 ∧ dqSt z ≠ 1 ∧ dqToTransVec x ≠ 0 ∧ dqToTransVec z ≠ 0 ∧
      a 0 ≠ 1 ∧ a 1 ≠ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have hre := congrArg QuaternionAlgebra.re h; simp [x, qx] at hre
    · intro h; have hre := congrArg QuaternionAlgebra.re h; simp [z, qz] at hre
    · intro h
      have h0 := congrFun h 0
      have hmat := congrFun (congrFun (dqToHomMatrix_rotTransToDQ hqx ![1, 0, 0]) 0) 3
      rw [dqToHomMatrix_def] at hmat
      simp [x] at h0 hmat
      linarith
    · intro h
      have h1 := congrFun h 1
      have hmat := congrFun (congrFun (dqToHomMatrix_rotTransToDQ hqz ![0, 1, 0]) 1) 3
      rw [dqToHomMatrix_def] at hmat
      simp [z] at h1 hmat
      linarith
    · intro h
      have hst := congrArg (fun q ↦ (dqSt q).re) h
      simp [a, qa0] at hst
    · intro h
      have hst := congrArg (fun q ↦ (dqSt q).re) h
      simp [a, qa1] at hst
  exact ⟨hnondeg, ⟨ha, hb, hx, hz⟩, hres, ⟨hopt, hrot_opt, hnoiseless⟩⟩

end NondegenerateWitness

end Papers.arxiv_2209_07870
