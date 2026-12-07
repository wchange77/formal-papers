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
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hand-Eye Calibration Equation AX = XB via Dual Quaternion Optimization

This module formalizes Section 3 of Chen, Ling, Qi, and Yan (`arXiv:2209.07870v1`) on canonical
`Mathlib`, `PaperLib`, and project carriers:

1. **Dual quaternion optimization model (`\eqref{eq3-1}`–`\eqref{eq3-3}`)**:
   - Residuals `residualAXXB`, `residualAXXBSt`, `residualAXXBInf`, optimality predicates
     `IsOptimalAXXB` and `IsOptimalRotAXXB`, `IsRotationwiseNoiselessAXXB`, and **Proposition 3.1**
     (`prop_3_1_optimal_st`, `prop_3_1_noiseless_iff`, `prop_3_1_noiseless_iff_of_optimal`,
     `prop_3_1_noiseless_iff_forall_optimal`).
2. **Matrix reformulation and eigenspace parametrization (`\eqref{eq_L11}`–`\eqref{eq_L12}`)**:
   - The $4 \times 4$ matrices `matL11`, `matL22`, `matL12`, quadratic-form expansions of
     `‖f_st(x_st)‖₂²` and `‖f_I(x)‖₂²`, and minimal eigenspace parametrization
     (`quadForm_matL11_ge_lam0`, `quadForm_matL11_eq_lam0_iff`, `isOptimalRotAXXB_iff_param`).
3. **Regularized QCQP (`\eqref{eq3-4}`–`\eqref{eq3-7}`), patching
   (`\eqref{eq3-5}`–`\eqref{eq3-8+}`), Algorithm 1, and non-degenerate witness:**
   - Objective and constraint equivalences (`regObjAXXB_eq_eq3_6`, `regObjAXXB_eq_eq3_7`,
     `eq3_4_feasible_iff_eq3_6`, `isUnitDQ_and_optimalRot_iff_eq3_6`,
     `isUnitDQ_and_optimalRot_iff_eq3_7`), patching identities (`sc_residualAXXB_st_inf_eq`,
     `sc_residualAXXB_st_inf_eq_of_eig`, `quadForm_matL12_param_sym`,
     `patchingObjAXXB_eq_normSq_inf`), two-branch Algorithm 1 reconstruction (`algorithm1SolDQ`,
     `algorithm1SolMatrix`, `isUnitDQ_algorithm1SolDQ`, `algorithm1_homMatrix_valid`,
     `isOptimalRotAXXB_dqSt_algorithm1SolDQ`), and `axxb_noiseless_nondegenerate_witness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Quaternion
open scoped Matrix Quaternion BigOperators

namespace Papers.arxiv_2209_07870

/-! ### 1. Bilinear and Quadratic Forms on `Fin m → ℝ` -/

section QuadraticForms

/-- Euclidean bilinear form `uᵀ A v = dotProduct u (A *ᵥ v)`. -/
def bilinForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : ℝ :=
  dotProduct u (A *ᵥ v)

/-- Euclidean quadratic form `vᵀ A v = dotProduct v (A *ᵥ v)`. -/
def quadForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
  dotProduct v (A *ᵥ v)

/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a square real matrix `A`. -/
noncomputable def symPart {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

theorem bilinForm_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    bilinForm A u v = dotProduct u (A *ᵥ v) := by
  rw [bilinForm]

theorem quadForm_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    quadForm A v = dotProduct v (A *ᵥ v) := by
  rw [quadForm]

theorem symPart_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    symPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by
  rw [symPart]

theorem quadForm_eq_bilinForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    quadForm A v = bilinForm A v v := by
  rw [quadForm_def, bilinForm_def]

private lemma dotProduct_transpose_mulVec {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin k → ℝ) (v : Fin m → ℝ) :
    dotProduct u (Bᵀ *ᵥ v) = dotProduct (B *ᵥ u) v := by
  rw [dotProduct_comm u, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
    ← Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma dotProduct_mulVec_left {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) :
    dotProduct u (B *ᵥ v) = dotProduct (Bᵀ *ᵥ u) v := by
  rw [← dotProduct_transpose_mulVec, Matrix.transpose_transpose]

private lemma dotProduct_mulVec_mulVec {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (u v : Fin k → ℝ) :
    dotProduct (A *ᵥ u) (B *ᵥ v) = dotProduct u ((Aᵀ * B) *ᵥ v) := by
  rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]

/-- Transpose identity `bilinForm Aᵀ u v = bilinForm A v u`. -/
theorem bilinForm_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    bilinForm Aᵀ u v = bilinForm A v u := by
  rw [bilinForm_def, bilinForm_def, dotProduct_transpose_mulVec, dotProduct_comm]

/-- Symmetry of `bilinForm A` when `A.IsSymm`. -/
theorem bilinForm_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    (u v : Fin m → ℝ) : bilinForm A u v = bilinForm A v u := by
  conv_lhs => rw [← hA.eq]
  exact bilinForm_transpose A u v

/-- `symPart A` is symmetric. -/
theorem symPart_isSymm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : (symPart A).IsSymm := by
  rw [Matrix.IsSymm, symPart_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- Quadratic form of `symPart A` equals quadratic form of `A`. -/
theorem quadForm_symPart {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    quadForm (symPart A) v = quadForm A v := by
  rw [quadForm_def, symPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, ← quadForm_def, ← bilinForm_def, bilinForm_transpose,
    ← quadForm_eq_bilinForm, smul_eq_mul]
  ring

/-- Congruence identity `quadForm (Bᵀ * A * B) y = quadForm A (B *ᵥ y)`. -/
theorem quadForm_mul_left {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (y : Fin k → ℝ) :
    quadForm (Bᵀ * A * B) y = quadForm A (B *ᵥ y) := by
  rw [quadForm_def, quadForm_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec]

/-- Scalar part orthogonality `(a * star b).re = 0` iff
`dotProduct (quatToVec a) (quatToVec b) = 0`. -/
theorem re_mul_star_eq_zero_iff_dotProduct (a b : ℍ[ℝ]) :
    (a * star b).re = 0 ↔ dotProduct (quatToVec a) (quatToVec b) = 0 := by
  rw [(prop_2_1_ii a b).2.1]

end QuadraticForms

/-! ### 2. Dual Quaternion Optimization Model and Proposition 3.1 -/

section ModelAndProp31

/-- Dual quaternion residual vector `f(x) = a x - x b ∈ DQVec n` (Eq. `\eqref{eq3-1}`). -/
def residualAXXB {n : ℕ} (a b : DQVec n) (x : DQ) : DQVec n :=
  fun i ↦ a i * x - x * b i

/-- Standard (rotation) residual vector `f_st(x_st) = a_st x_st - x_st b_st ∈ QVec n`. -/
def residualAXXBSt {n : ℕ} (a b : DQVec n) (x_st : ℍ[ℝ]) : QVec n :=
  fun i ↦ dqSt (a i) * x_st - x_st * dqSt (b i)

/-- Infinitesimal residual vector `f_I(x) = a_st x_I + a_I x_st - x_st b_I - x_I b_st ∈ QVec n`. -/
def residualAXXBInf {n : ℕ} (a b : DQVec n) (x : DQ) : QVec n :=
  fun i ↦
    dqSt (a i) * dqInf x + dqInf (a i) * dqSt x - dqSt x * dqInf (b i) - dqInf x * dqSt (b i)

theorem residualAXXB_def {n : ℕ} (a b : DQVec n) (x : DQ) :
    residualAXXB a b x = fun i ↦ a i * x - x * b i := by
  funext i; rw [residualAXXB]

theorem residualAXXBSt_def {n : ℕ} (a b : DQVec n) (x_st : ℍ[ℝ]) :
    residualAXXBSt a b x_st = fun i ↦ dqSt (a i) * x_st - x_st * dqSt (b i) := by
  funext i; rw [residualAXXBSt]

theorem residualAXXBInf_def {n : ℕ} (a b : DQVec n) (x : DQ) :
    residualAXXBInf a b x = fun i ↦
      dqSt (a i) * dqInf x + dqInf (a i) * dqSt x -
        dqSt x * dqInf (b i) - dqInf x * dqSt (b i) := by
  funext i; rw [residualAXXBInf]

@[simp] theorem residualAXXB_apply {n : ℕ} (a b : DQVec n) (x : DQ) (i : Fin n) :
    residualAXXB a b x i = a i * x - x * b i := by
  rw [residualAXXB_def]

@[simp] theorem residualAXXBSt_apply {n : ℕ} (a b : DQVec n) (x_st : ℍ[ℝ]) (i : Fin n) :
    residualAXXBSt a b x_st i = dqSt (a i) * x_st - x_st * dqSt (b i) := by
  rw [residualAXXBSt_def]

@[simp] theorem residualAXXBInf_apply {n : ℕ} (a b : DQVec n) (x : DQ) (i : Fin n) :
    residualAXXBInf a b x i =
      dqSt (a i) * dqInf x + dqInf (a i) * dqSt x -
        dqSt x * dqInf (b i) - dqInf x * dqSt (b i) := by
  rw [residualAXXBInf_def]

@[simp] theorem dqVecSt_residualAXXB {n : ℕ} (a b : DQVec n) (x : DQ) :
    dqVecSt (residualAXXB a b x) = residualAXXBSt a b (dqSt x) := by
  funext i; simp

@[simp] theorem dqVecInf_residualAXXB {n : ℕ} (a b : DQVec n) (x : DQ) :
    dqVecInf (residualAXXB a b x) = residualAXXBInf a b x := by
  funext i; simp [sub_add_eq_sub_sub]

/-- Optimality predicate for Eq. `\eqref{eq3-2}`: unit dual quaternion minimizing `‖a x - x b‖₂`. -/
def IsOptimalAXXB {n : ℕ} (a b : DQVec n) (xhat : DQ) : Prop :=
  IsUnitDQ xhat ∧
    ∀ x : DQ, IsUnitDQ x →
      dualLe (dqVecNorm (residualAXXB a b xhat)) (dqVecNorm (residualAXXB a b x))

theorem isOptimalAXXB_def {n : ℕ} (a b : DQVec n) (xhat : DQ) :
    IsOptimalAXXB a b xhat ↔
      IsUnitDQ xhat ∧
        ∀ x : DQ, IsUnitDQ x →
          dualLe (dqVecNorm (residualAXXB a b xhat)) (dqVecNorm (residualAXXB a b x)) :=
  Iff.rfl

/-- Optimality predicate for Eq. `\eqref{eq3-3}`: unit quaternion minimizing `‖f_st(x_st)‖₂²`. -/
def IsOptimalRotAXXB {n : ℕ} (a b : DQVec n) (x_st : ℍ[ℝ]) : Prop :=
  normSq x_st = 1 ∧
    ∀ u : ℍ[ℝ], normSq u = 1 →
      quatVecNorm (residualAXXBSt a b x_st) ^ 2 ≤ quatVecNorm (residualAXXBSt a b u) ^ 2

theorem isOptimalRotAXXB_def {n : ℕ} (a b : DQVec n) (x_st : ℍ[ℝ]) :
    IsOptimalRotAXXB a b x_st ↔
      normSq x_st = 1 ∧
        ∀ u : ℍ[ℝ], normSq u = 1 →
          quatVecNorm (residualAXXBSt a b x_st) ^ 2 ≤ quatVecNorm (residualAXXBSt a b u) ^ 2 :=
  Iff.rfl

/-- Rotationwise noiseless predicate: existence of a unit quaternion `u` with `f_st(u) = 0`. -/
def IsRotationwiseNoiselessAXXB {n : ℕ} (a b : DQVec n) : Prop :=
  ∃ u : ℍ[ℝ], normSq u = 1 ∧ quatVecNorm (residualAXXBSt a b u) = 0

theorem isRotationwiseNoiselessAXXB_def {n : ℕ} (a b : DQVec n) :
    IsRotationwiseNoiselessAXXB a b ↔
      ∃ u : ℍ[ℝ], normSq u = 1 ∧ quatVecNorm (residualAXXBSt a b u) = 0 :=
  Iff.rfl

/-- **Proposition 3.1**: the standard part `dqSt xhat` of an optimal solution
`xhat` of `\eqref{eq3-2}` is an optimal solution of `\eqref{eq3-3}`. -/
theorem prop_3_1_optimal_st {n : ℕ} {a b : DQVec n} {xhat : DQ}
    (hxhat : IsOptimalAXXB a b xhat) :
    IsOptimalRotAXXB a b (dqSt xhat) := by
  refine ⟨hxhat.1.normSq_dqSt, fun u hu ↦ ?_⟩
  have hle := fst_le_of_dualLe (hxhat.2 (mkDQ u 0) (IsUnitDQ.of_st hu))
  simp only [fst_dqVecNorm, dqVecSt_residualAXXB, dqSt_mkDQ] at hle
  have h0 := quatVecNorm_nonneg (residualAXXBSt a b (dqSt xhat))
  nlinarith

/-- **Proposition 3.1**: `(a, b)` is rotationwise noiseless iff `\eqref{eq3-3}`
has optimal value zero. -/
theorem prop_3_1_noiseless_iff {n : ℕ} (a b : DQVec n) :
    IsRotationwiseNoiselessAXXB a b ↔
      ∃ u : ℍ[ℝ], normSq u = 1 ∧ quatVecNorm (residualAXXBSt a b u) ^ 2 = 0 := by
  constructor
  · rintro ⟨u, hu, hnorm⟩
    exact ⟨u, hu, by rw [hnorm, sq, mul_zero]⟩
  · rintro ⟨u, hu, hsq⟩
    exact ⟨u, hu, sq_eq_zero_iff.mp hsq⟩

/-- **Proposition 3.1**: given an optimal solution `xhat` of `\eqref{eq3-2}`,
`(a, b)` is rotationwise noiseless iff `(dqVecNorm (residualAXXB a b xhat)).fst = 0`. -/
theorem prop_3_1_noiseless_iff_of_optimal {n : ℕ} {a b : DQVec n} {xhat : DQ}
    (hxhat : IsOptimalAXXB a b xhat) :
    IsRotationwiseNoiselessAXXB a b ↔ (dqVecNorm (residualAXXB a b xhat)).fst = 0 := by
  have hrot := prop_3_1_optimal_st hxhat
  simp only [fst_dqVecNorm, dqVecSt_residualAXXB]
  constructor
  · rintro ⟨u, hu, hnorm⟩
    have hsq := hrot.2 u hu
    rw [hnorm] at hsq
    have h0 := quatVecNorm_nonneg (residualAXXBSt a b (dqSt xhat))
    nlinarith
  · intro hzero
    exact ⟨dqSt xhat, hxhat.1.normSq_dqSt, hzero⟩

/-- **Proposition 3.1**: when `\eqref{eq3-2}` has an optimal solution, `(a, b)` is
rotationwise noiseless iff every optimal solution has zero standard residual norm. -/
theorem prop_3_1_noiseless_iff_forall_optimal {n : ℕ} {a b : DQVec n}
    (hex : ∃ xhat : DQ, IsOptimalAXXB a b xhat) :
    IsRotationwiseNoiselessAXXB a b ↔
      ∀ xhat : DQ, IsOptimalAXXB a b xhat → (dqVecNorm (residualAXXB a b xhat)).fst = 0 := by
  rcases hex with ⟨x₀, hx₀⟩
  exact ⟨fun hnl xhat hxhat ↦ (prop_3_1_noiseless_iff_of_optimal hxhat).mp hnl,
    fun hall ↦ (prop_3_1_noiseless_iff_of_optimal hx₀).mpr (hall x₀ hx₀)⟩

end ModelAndProp31

/-! ### 3. Matrices `L₁₁`, `L₂₂`, `L₁₂` and Quadratic Form Identities -/

section MatricesL

/-- Matrix `L₁₁ ∈ ℝ^{4 × 4}` governing the rotation subproblem (Eq. `\eqref{eq_L11}`). -/
def matL11 {n : ℕ} (a b : DQVec n) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin n,
    (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i)))ᵀ *
      (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i)))

/-- Matrix `L₂₂ ∈ ℝ^{4 × 4}` governing the translation subproblem (Eq. `\eqref{eq_L22}`). -/
def matL22 {n : ℕ} (a b : DQVec n) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin n,
    (leftQuatMat (dqInf (a i)) - rightQuatMat (dqInf (b i)))ᵀ *
      (leftQuatMat (dqInf (a i)) - rightQuatMat (dqInf (b i)))

/-- Cross matrix `L₁₂ ∈ ℝ^{4 × 4}` coupling rotation and translation (Eq. `\eqref{eq_L12}`). -/
def matL12 {n : ℕ} (a b : DQVec n) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin n,
    (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i)))ᵀ *
      (leftQuatMat (dqInf (a i)) - rightQuatMat (dqInf (b i)))

theorem matL11_def {n : ℕ} (a b : DQVec n) :
    matL11 a b = ∑ i : Fin n,
      (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i)))ᵀ *
        (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i))) := by
  rw [matL11]

theorem matL22_def {n : ℕ} (a b : DQVec n) :
    matL22 a b = ∑ i : Fin n,
      (leftQuatMat (dqInf (a i)) - rightQuatMat (dqInf (b i)))ᵀ *
        (leftQuatMat (dqInf (a i)) - rightQuatMat (dqInf (b i))) := by
  rw [matL22]

theorem matL12_def {n : ℕ} (a b : DQVec n) :
    matL12 a b = ∑ i : Fin n,
      (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i)))ᵀ *
        (leftQuatMat (dqInf (a i)) - rightQuatMat (dqInf (b i))) := by
  rw [matL12]

/-- Symmetry of `matL11 a b`. -/
theorem matL11_isSymm {n : ℕ} (a b : DQVec n) : (matL11 a b).IsSymm := by
  rw [Matrix.IsSymm, matL11_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of `matL22 a b`. -/
theorem matL22_isSymm {n : ℕ} (a b : DQVec n) : (matL22 a b).IsSymm := by
  rw [Matrix.IsSymm, matL22_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness `0 ≤ vᵀ L₁₁ v` of `matL11 a b`. -/
theorem matL11_quadForm_nonneg {n : ℕ} (a b : DQVec n) (v : Fin 4 → ℝ) :
    0 ≤ quadForm (matL11 a b) v := by
  rw [quadForm_def, matL11_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← dotProduct_mulVec_mulVec]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

private lemma quatToVec_residualAXXBSt_apply {n : ℕ} (a b : DQVec n) (x_st : ℍ[ℝ]) (i : Fin n) :
    quatToVec (residualAXXBSt a b x_st i) =
      (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i))) *ᵥ quatToVec x_st := by
  rw [residualAXXBSt_apply, quatToVec_sub, (prop_2_1_iv _ _).1, (prop_2_1_iv _ _).2,
    Matrix.sub_mulVec]

private lemma quatToVec_residualAXXBInf_apply {n : ℕ} (a b : DQVec n) (x : DQ) (i : Fin n) :
    quatToVec (residualAXXBInf a b x i) =
      (leftQuatMat (dqSt (a i)) - rightQuatMat (dqSt (b i))) *ᵥ quatToVec (dqInf x) +
        (leftQuatMat (dqInf (a i)) - rightQuatMat (dqInf (b i))) *ᵥ quatToVec (dqSt x) := by
  rw [residualAXXBInf_apply, quatToVec_sub, quatToVec_sub, quatToVec_add,
    (prop_2_1_iv _ _).1, (prop_2_1_iv _ _).1, (prop_2_1_iv _ _).2, (prop_2_1_iv _ _).2,
    Matrix.sub_mulVec, Matrix.sub_mulVec]
  abel

/-- Quadratic-form identity `‖f_st(x_st)‖₂² = v_stᵀ L₁₁ v_st` (Section 3, line 409). -/
theorem normSq_residualAXXBSt_eq_quadForm {n : ℕ} (a b : DQVec n) (x_st : ℍ[ℝ]) :
    quatVecNorm (residualAXXBSt a b x_st) ^ 2 = quadForm (matL11 a b) (quatToVec x_st) := by
  rw [quatVecNorm_sq, quadForm_def, matL11_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← dotProduct_quatToVec_self, quatToVec_residualAXXBSt_apply, dotProduct_mulVec_mulVec]

/-- Quadratic-form expansion of `‖f_I(x)‖₂²` via `L₁₁`, `L₁₂`, and `L₂₂` (Section 3, line 427). -/
theorem normSq_residualAXXBInf_eq_quadForm {n : ℕ} (a b : DQVec n) (x : DQ) :
    quatVecNorm (residualAXXBInf a b x) ^ 2 =
      quadForm (matL11 a b) (quatToVec (dqInf x)) +
        2 * bilinForm (matL12 a b) (quatToVec (dqInf x)) (quatToVec (dqSt x)) +
        quadForm (matL22 a b) (quatToVec (dqSt x)) := by
  rw [quatVecNorm_sq, quadForm_def, bilinForm_def, quadForm_def, matL11_def, matL12_def,
    matL22_def, Matrix.sum_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_sum,
    dotProduct_sum, dotProduct_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← dotProduct_quatToVec_self, quatToVec_residualAXXBInf_apply, add_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_mulVec_mulVec, dotProduct_mulVec_mulVec,
    dotProduct_comm (_ *ᵥ quatToVec (dqSt x)), dotProduct_mulVec_mulVec, dotProduct_mulVec_mulVec]
  ring

end MatricesL

/-! ### 4. Spectral Decomposition and Minimal Eigenspace Parametrization -/

section SpectralParam

/-- First `k` columns `Q ∈ ℝ^{4 × k}` of a $4 \times 4$ matrix `U` (`k ≤ 4`). -/
def firstCols {k : ℕ} (hk : k ≤ 4) (U : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin k) ℝ :=
  Matrix.of fun i j ↦ U i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

theorem firstCols_def {k : ℕ} (hk : k ≤ 4) (U : Matrix (Fin 4) (Fin 4) ℝ) :
    firstCols hk U = Matrix.of fun i j ↦ U i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by
  rw [firstCols]

@[simp] theorem firstCols_apply {k : ℕ} (hk : k ≤ 4) (U : Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 4) (j : Fin k) :
    firstCols hk U i j = U i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by
  rw [firstCols_def, Matrix.of_apply]

/-- Orthonormality `Qᵀ * Q = 1` of the first `k` columns of an orthogonal matrix `U`. -/
theorem firstCols_transpose_mul_self {k : ℕ} (hk : k ≤ 4) {U : Matrix (Fin 4) (Fin 4) ℝ}
    (hU : Uᵀ * U = 1) :
    (firstCols hk U)ᵀ * firstCols hk U = 1 := by
  ext r s
  have hrs := congrFun (congrFun hU ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩)
    ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, firstCols_apply, Matrix.one_apply,
    Fin.ext_iff] at hrs ⊢
  exact hrs

private def extendFinK {k : ℕ} (y : Fin k → ℝ) (j : Fin 4) : ℝ :=
  if h : j.val < k then y ⟨j.val, h⟩ else 0

private lemma sum_fin_four_dite_lt {k : ℕ} (hk : k ≤ 4) (g : Fin k → ℝ) :
    (∑ j : Fin 4, if h : j.val < k then g ⟨j.val, h⟩ else 0) = ∑ r : Fin k, g r := by
  let f : ℕ → ℝ := fun m ↦ if h : m < k then g ⟨m, h⟩ else 0
  have h4 : (∑ j : Fin 4, if h : j.val < k then g ⟨j.val, h⟩ else 0) =
      ∑ m ∈ Finset.range 4, f m :=
    Fin.sum_univ_eq_sum_range f 4
  have hk_sum : (∑ r : Fin k, g r) = ∑ m ∈ Finset.range k, f m := by
    have heq : (∑ r : Fin k, g r) = ∑ r : Fin k, f r.val :=
      Finset.sum_congr rfl fun r _ ↦
        (dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot r.isLt)).symm
    rw [heq, Fin.sum_univ_eq_sum_range f k]
  rw [h4, hk_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hk) fun m _ hm ↦ ?_
  have hnot : ¬ m < k := by simpa [Finset.mem_range] using hm
  exact dite_eq_right_iff.mpr fun hlt ↦ False.elim (hnot hlt)

private lemma firstCols_mulVec_eq_mulVec_extend {k : ℕ} (hk : k ≤ 4)
    (U : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin k → ℝ) :
    firstCols hk U *ᵥ y = U *ᵥ extendFinK y := by
  ext i
  simp only [Matrix.mulVec, dotProduct, firstCols_apply, extendFinK]
  rw [← sum_fin_four_dite_lt hk
    (fun r : Fin k ↦ U i ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ * y r)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Every vector `Q *ᵥ y` in the span of `Q` is an eigenvector of `matL11 a b` with eigenvalue
`lam0`. -/
theorem matL11_mulVec_firstCols {n k : ℕ} (a b : DQVec n)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1) {lam : Fin 4 → ℝ} {lam0 : ℝ}
    (hdiag : matL11 a b = U * Matrix.diagonal lam * Uᵀ) (hk4 : k ≤ 4)
    (hmin : ∀ j : Fin 4, j.val < k → lam j = lam0) (y : Fin k → ℝ) :
    matL11 a b *ᵥ (firstCols hk4 U *ᵥ y) = lam0 • (firstCols hk4 U *ᵥ y) := by
  rw [firstCols_mulVec_eq_mulVec_extend, hdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hUz : Uᵀ *ᵥ (U *ᵥ extendFinK y) = extendFinK y := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [hUz]
  have hdiag_z : Matrix.diagonal lam *ᵥ extendFinK y = lam0 • extendFinK y := by
    ext j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, extendFinK]
    by_cases h : j.val < k
    · simp [h, hmin j h]
    · simp [h]
  rw [hdiag_z, Matrix.mulVec_smul]

/-- Lower bound `lam0 ≤ quadForm (matL11 a b) v` for every unit vector `v : Fin 4 → ℝ`. -/
theorem quadForm_matL11_ge_lam0 {n k : ℕ} (a b : DQVec n)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1) {lam : Fin 4 → ℝ} {lam0 : ℝ}
    (hdiag : matL11 a b = U * Matrix.diagonal lam * Uᵀ)
    (hmin : ∀ j : Fin 4, j.val < k → lam j = lam0)
    (hstrict : ∀ j : Fin 4, k ≤ j.val → lam0 < lam j)
    {v : Fin 4 → ℝ} (hv : dotProduct v v = 1) :
    lam0 ≤ quadForm (matL11 a b) v := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  set z : Fin 4 → ℝ := Uᵀ *ᵥ v
  have hz_norm : dotProduct z z = 1 := by
    rw [dotProduct_transpose_mulVec U, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec, hv]
  have hquad : quadForm (matL11 a b) v = ∑ j : Fin 4, lam j * z j ^ 2 := by
    rw [quadForm_def, hdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_left U]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiff : quadForm (matL11 a b) v - lam0 = ∑ j : Fin 4, (lam j - lam0) * z j ^ 2 := by
    have hsum1 : ∑ j : Fin 4, z j ^ 2 = 1 := by simpa only [dotProduct, sq] using hz_norm
    rw [hquad]
    conv_lhs => rw [← mul_one lam0, ← hsum1]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hnonneg : 0 ≤ ∑ j : Fin 4, (lam j - lam0) * z j ^ 2 := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hlt : j.val < k
    · simp [hmin j hlt]
    · push Not at hlt
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hstrict j hlt))) (sq_nonneg _)
  linarith

/-- Characterization of unit vectors attaining the minimal eigenvalue `lam0` of `L₁₁`. -/
theorem quadForm_matL11_eq_lam0_iff {n k : ℕ} (a b : DQVec n)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1) {lam : Fin 4 → ℝ} {lam0 : ℝ}
    (hdiag : matL11 a b = U * Matrix.diagonal lam * Uᵀ) (hk4 : k ≤ 4)
    (hmin : ∀ j : Fin 4, j.val < k → lam j = lam0)
    (hstrict : ∀ j : Fin 4, k ≤ j.val → lam0 < lam j)
    {v : Fin 4 → ℝ} (hv : dotProduct v v = 1) :
    quadForm (matL11 a b) v = lam0 ↔
      ∃ y : Fin k → ℝ, dotProduct y y = 1 ∧ v = firstCols hk4 U *ᵥ y := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  constructor
  · intro heq
    set z : Fin 4 → ℝ := Uᵀ *ᵥ v
    have hz_norm : dotProduct z z = 1 := by
      rw [dotProduct_transpose_mulVec U, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec, hv]
    have hquad : quadForm (matL11 a b) v = ∑ j : Fin 4, lam j * z j ^ 2 := by
      rw [quadForm_def, hdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_left U]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_zero : ∑ j : Fin 4, (lam j - lam0) * z j ^ 2 = 0 := by
      have hsum1 : ∑ j : Fin 4, z j ^ 2 = 1 := by simpa only [dotProduct, sq] using hz_norm
      have hdiff : quadForm (matL11 a b) v - lam0 = ∑ j : Fin 4, (lam j - lam0) * z j ^ 2 := by
        rw [hquad]
        conv_lhs => rw [← mul_one lam0, ← hsum1]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hterms : ∀ j ∈ Finset.univ, 0 ≤ (lam j - lam0) * z j ^ 2 := by
      intro j _
      by_cases hlt : j.val < k
      · simp [hmin j hlt]
      · push Not at hlt
        exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hstrict j hlt))) (sq_nonneg _)
    have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum_zero
    have hz_tail : ∀ j : Fin 4, k ≤ j.val → z j = 0 := by
      intro j hge
      have hj := hzero_each j (Finset.mem_univ j)
      have hpos : 0 < lam j - lam0 := sub_pos.mpr (hstrict j hge)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left (ne_of_gt hpos))
    let y : Fin k → ℝ := fun r ↦ z ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk4⟩
    refine ⟨y, ?_, ?_⟩
    · simp only [dotProduct, y]
      rw [← sum_fin_four_dite_lt hk4 (fun r : Fin k ↦ z ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk4⟩ *
        z ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk4⟩), ← hz_norm]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : j.val < k
      · simp [h]
      · push Not at h
        have hnot : ¬ j.val < k := Nat.not_lt.mpr h
        simp [hnot, hz_tail j h]
    · have hz_ext : extendFinK y = z := by
        ext j
        simp only [extendFinK, y]
        by_cases h : j.val < k
        · simp [h]
        · push Not at h
          have hnot : ¬ j.val < k := Nat.not_lt.mpr h
          simp [hnot, hz_tail j h]
      rw [firstCols_mulVec_eq_mulVec_extend, hz_ext]
      simp only [z]
      rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  · rintro ⟨y, hy, rfl⟩
    rw [quadForm_def, matL11_mulVec_firstCols a b hU hdiag hk4 hmin y, dotProduct_smul,
      dotProduct_mulVec_mulVec, firstCols_transpose_mul_self hk4 hU, Matrix.one_mulVec,
      smul_eq_mul, hy, mul_one]

/-- Exact parametrization of `IsOptimalRotAXXB a b u` by unit vectors in the minimal eigenspace
of `L₁₁` (Section 3, line 438). -/
theorem isOptimalRotAXXB_iff_param {n k : ℕ} (a b : DQVec n)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1) {lam : Fin 4 → ℝ} {lam0 : ℝ}
    (hdiag : matL11 a b = U * Matrix.diagonal lam * Uᵀ) (hk0 : 0 < k) (hk4 : k ≤ 4)
    (hmin : ∀ j : Fin 4, j.val < k → lam j = lam0)
    (hstrict : ∀ j : Fin 4, k ≤ j.val → lam0 < lam j) (u : ℍ[ℝ]) :
    IsOptimalRotAXXB a b u ↔
      ∃ y : Fin k → ℝ, dotProduct y y = 1 ∧ quatToVec u = firstCols hk4 U *ᵥ y := by
  set Q := firstCols hk4 U
  have hQ : Qᵀ * Q = 1 := firstCols_transpose_mul_self hk4 hU
  constructor
  · intro hopt
    let y₀ : Fin k → ℝ := Pi.single ⟨0, hk0⟩ 1
    have hy₀ : dotProduct y₀ y₀ = 1 := by simp [y₀, dotProduct, Pi.single_apply]
    let u₀ : ℍ[ℝ] := vecToQuat (Q *ᵥ y₀)
    have hu₀_vec : quatToVec u₀ = Q *ᵥ y₀ := quatToVec_vecToQuat _
    have hu₀ : normSq u₀ = 1 := by
      rw [← dotProduct_quatToVec_self, hu₀_vec, dotProduct_mulVec_mulVec, hQ, Matrix.one_mulVec,
        hy₀]
    have hlam0_u₀ : quadForm (matL11 a b) (quatToVec u₀) = lam0 :=
      (quadForm_matL11_eq_lam0_iff a b hU hdiag hk4 hmin hstrict
        (by rw [dotProduct_quatToVec_self, hu₀])).mpr ⟨y₀, hy₀, hu₀_vec⟩
    have hv_unit : dotProduct (quatToVec u) (quatToVec u) = 1 := by
      rw [dotProduct_quatToVec_self, hopt.1]
    have hle1 : quadForm (matL11 a b) (quatToVec u) ≤ lam0 := by
      have h := hopt.2 u₀ hu₀
      rw [normSq_residualAXXBSt_eq_quadForm, normSq_residualAXXBSt_eq_quadForm, hlam0_u₀] at h
      exact h
    have hge1 : lam0 ≤ quadForm (matL11 a b) (quatToVec u) :=
      quadForm_matL11_ge_lam0 a b hU hdiag hmin hstrict hv_unit
    exact (quadForm_matL11_eq_lam0_iff a b hU hdiag hk4 hmin hstrict hv_unit).mp
      (le_antisymm hle1 hge1)
  · rintro ⟨y, hy, hvec⟩
    have hu : normSq u = 1 := by
      rw [← dotProduct_quatToVec_self, hvec, dotProduct_mulVec_mulVec, hQ, Matrix.one_mulVec, hy]
    have heq : quadForm (matL11 a b) (quatToVec u) = lam0 :=
      (quadForm_matL11_eq_lam0_iff a b hU hdiag hk4 hmin hstrict
        (by rw [dotProduct_quatToVec_self, hu])).mpr ⟨y, hy, hvec⟩
    refine ⟨hu, fun w hw ↦ ?_⟩
    rw [normSq_residualAXXBSt_eq_quadForm, normSq_residualAXXBSt_eq_quadForm, heq]
    exact quadForm_matL11_ge_lam0 a b hU hdiag hmin hstrict
      (by rw [dotProduct_quatToVec_self, hw])

end SpectralParam

/-! ### 5. Regularized QCQP (`\eqref{eq3-4}`–`\eqref{eq3-7}`) and Patching -/

section RegularizationAndPatching

/-- Objective function of the regularized subproblem Eq. `\eqref{eq3-4}`. -/
noncomputable def regObjAXXB {n : ℕ} (a b : DQVec n) (gamma : ℝ) (x : DQ) : ℝ :=
  quatVecNorm (residualAXXBInf a b x) ^ 2 + gamma * (normSq (dqSt x) + normSq (dqInf x))

/-- Objective function of the matrix QCQP Eq. `\eqref{eq3-6}`. -/
def eq3_6_obj {n : ℕ} (a b : DQVec n) (gamma : ℝ) (v_st v_inf : Fin 4 → ℝ) : ℝ :=
  quadForm (matL11 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v_inf +
    2 * bilinForm (matL12 a b) v_inf v_st +
    quadForm (matL22 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v_st

/-- Objective function of the reduced QCQP Eq. `\eqref{eq3-7}` on the minimal eigenspace. -/
def eq3_7_obj {n k : ℕ} (a b : DQVec n) (gamma : ℝ) (Q : Matrix (Fin 4) (Fin k) ℝ)
    (v_inf : Fin 4 → ℝ) (y : Fin k → ℝ) : ℝ :=
  quadForm (matL11 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v_inf +
    2 * bilinForm (matL12 a b) v_inf (Q *ᵥ y) +
    quadForm (Qᵀ * (matL22 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * Q) y

theorem regObjAXXB_def {n : ℕ} (a b : DQVec n) (gamma : ℝ) (x : DQ) :
    regObjAXXB a b gamma x =
      quatVecNorm (residualAXXBInf a b x) ^ 2 + gamma * (normSq (dqSt x) + normSq (dqInf x)) := by
  rw [regObjAXXB]

theorem eq3_6_obj_def {n : ℕ} (a b : DQVec n) (gamma : ℝ) (v_st v_inf : Fin 4 → ℝ) :
    eq3_6_obj a b gamma v_st v_inf =
      quadForm (matL11 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v_inf +
        2 * bilinForm (matL12 a b) v_inf v_st +
        quadForm (matL22 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v_st := by
  rw [eq3_6_obj]

theorem eq3_7_obj_def {n k : ℕ} (a b : DQVec n) (gamma : ℝ) (Q : Matrix (Fin 4) (Fin k) ℝ)
    (v_inf : Fin 4 → ℝ) (y : Fin k → ℝ) :
    eq3_7_obj a b gamma Q v_inf y =
      quadForm (matL11 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v_inf +
        2 * bilinForm (matL12 a b) v_inf (Q *ᵥ y) +
        quadForm (Qᵀ * (matL22 a b + gamma • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * Q) y := by
  rw [eq3_7_obj]

/-- Equivalence of the objective functions in Eq. `\eqref{eq3-4}` and Eq. `\eqref{eq3-6}`. -/
theorem regObjAXXB_eq_eq3_6 {n : ℕ} (a b : DQVec n) (gamma : ℝ) (x : DQ) :
    regObjAXXB a b gamma x = eq3_6_obj a b gamma (quatToVec (dqSt x)) (quatToVec (dqInf x)) := by
  rw [regObjAXXB_def, eq3_6_obj_def, normSq_residualAXXBInf_eq_quadForm,
    ← dotProduct_quatToVec_self (dqSt x), ← dotProduct_quatToVec_self (dqInf x)]
  simp only [quadForm_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Equivalence of the objective functions in Eq. `\eqref{eq3-4}` and Eq. `\eqref{eq3-7}`. -/
theorem regObjAXXB_eq_eq3_7 {n k : ℕ} (a b : DQVec n) (gamma : ℝ)
    (Q : Matrix (Fin 4) (Fin k) ℝ) (x : DQ) {y : Fin k → ℝ}
    (hv : quatToVec (dqSt x) = Q *ᵥ y) :
    regObjAXXB a b gamma x = eq3_7_obj a b gamma Q (quatToVec (dqInf x)) y := by
  rw [regObjAXXB_eq_eq3_6, eq3_6_obj_def, eq3_7_obj_def, hv, quadForm_mul_left]

/-- Feasibility equivalence between the quaternion-level regularized problem Eq. `\eqref{eq3-4}`
and the vectorized QCQP Eq. `\eqref{eq3-6}`. -/
theorem eq3_4_feasible_iff_eq3_6 {n : ℕ} (a b : DQVec n) (x : DQ) :
    (IsOptimalRotAXXB a b (dqSt x) ∧
      star (dqSt x) * dqInf x + star (dqInf x) * dqSt x = 0) ↔
    (IsOptimalRotAXXB a b (vecToQuat (quatToVec (dqSt x))) ∧
      dotProduct (quatToVec (dqSt x)) (quatToVec (dqInf x)) = 0) := by
  rw [vecToQuat_quatToVec]
  refine and_congr_right fun _ ↦ ?_
  have hsum : star (dqSt x) * dqInf x + star (dqInf x) * dqSt x =
      ((2 * (star (dqSt x) * dqInf x).re : ℝ) : ℍ[ℝ]) := by
    ext <;> simp <;> ring
  rw [hsum, ← re_mul_star_eq_zero_iff_dotProduct, ← re_star_mul_eq_re_mul_star]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]; simp⟩
  have hre := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_zero] at hre
  exact (mul_eq_zero.mp hre).resolve_left two_ne_zero

/-- Feasibility equivalence `IsUnitDQ x ∧ IsOptimalRotAXXB a b (dqSt x)` iff
`IsOptimalRotAXXB a b (dqSt x)` together with orthogonality `v_stᵀ v_I = 0` in `\eqref{eq3-6}`. -/
theorem isUnitDQ_and_optimalRot_iff_eq3_6 {n : ℕ} (a b : DQVec n) (x : DQ) :
    (IsUnitDQ x ∧ IsOptimalRotAXXB a b (dqSt x)) ↔
      (IsOptimalRotAXXB a b (dqSt x) ∧
        dotProduct (quatToVec (dqSt x)) (quatToVec (dqInf x)) = 0) := by
  rw [isUnitDQ_iff_normSq_and_re, re_mul_star_eq_zero_iff_dotProduct]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1⟩⟩

/-- Reduced feasibility equivalence for Eq. `\eqref{eq3-7}`: `x` is a unit dual quaternion with
rotation-optimal `dqSt x` iff `quatToVec (dqSt x) = Q *ᵥ y` for a unit `y : Fin k → ℝ`
satisfying `yᵀ (Qᵀ v_I) = 0`. -/
theorem isUnitDQ_and_optimalRot_iff_eq3_7 {n k : ℕ} (a b : DQVec n)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1) {lam : Fin 4 → ℝ} {lam0 : ℝ}
    (hdiag : matL11 a b = U * Matrix.diagonal lam * Uᵀ) (hk0 : 0 < k) (hk4 : k ≤ 4)
    (hmin : ∀ j : Fin 4, j.val < k → lam j = lam0)
    (hstrict : ∀ j : Fin 4, k ≤ j.val → lam0 < lam j) (x : DQ) :
    (IsUnitDQ x ∧ IsOptimalRotAXXB a b (dqSt x)) ↔
      ∃ y : Fin k → ℝ,
        dotProduct y y = 1 ∧
        quatToVec (dqSt x) = firstCols hk4 U *ᵥ y ∧
        dotProduct y ((firstCols hk4 U)ᵀ *ᵥ quatToVec (dqInf x)) = 0 := by
  rw [isUnitDQ_and_optimalRot_iff_eq3_6,
    isOptimalRotAXXB_iff_param a b hU hdiag hk0 hk4 hmin hstrict (dqSt x)]
  constructor
  · rintro ⟨⟨y, hy, hvec⟩, horth⟩
    refine ⟨y, hy, hvec, ?_⟩
    rw [dotProduct_transpose_mulVec, ← hvec]
    exact horth
  · rintro ⟨y, hy, hvec, horth⟩
    refine ⟨⟨y, hy, hvec⟩, ?_⟩
    rw [hvec, ← dotProduct_transpose_mulVec]
    exact horth

/-- Inner product `Sc(f_st(x_st)^* f_I(x))` expressed via `L₁₁` and `L₁₂` (line 462). -/
theorem sc_residualAXXB_st_inf_eq {n : ℕ} (a b : DQVec n) (x : DQ) :
    quatVecInner (residualAXXBSt a b (dqSt x)) (residualAXXBInf a b x) =
      bilinForm (matL11 a b) (quatToVec (dqSt x)) (quatToVec (dqInf x)) +
        quadForm (matL12 a b) (quatToVec (dqSt x)) := by
  rw [quatVecInner_def, bilinForm_def, quadForm_def, matL11_def, matL12_def, Matrix.sum_mulVec,
    Matrix.sum_mulVec, dotProduct_sum, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(prop_2_1_ii _ _).1, quatToVec_residualAXXBSt_apply, quatToVec_residualAXXBInf_apply,
    dotProduct_add, dotProduct_mulVec_mulVec, dotProduct_mulVec_mulVec]

/-- Simplification `Sc(f_st(x_st)^* f_I(x)) = v_stᵀ L₁₂ v_st` on the `lam0`-eigenspace of `L₁₁`
when `v_stᵀ v_I = 0` (Eq. `\eqref{eq3-8}`, line 467). -/
theorem sc_residualAXXB_st_inf_eq_of_eig {n : ℕ} (a b : DQVec n) (x : DQ) {lam0 : ℝ}
    (heig : matL11 a b *ᵥ quatToVec (dqSt x) = lam0 • quatToVec (dqSt x))
    (horth : dotProduct (quatToVec (dqSt x)) (quatToVec (dqInf x)) = 0) :
    quatVecInner (residualAXXBSt a b (dqSt x)) (residualAXXBInf a b x) =
      quadForm (matL12 a b) (quatToVec (dqSt x)) := by
  rw [sc_residualAXXB_st_inf_eq, bilinForm_symm (matL11_isSymm a b), bilinForm_def, heig,
    dotProduct_smul, dotProduct_comm, horth, smul_eq_mul, mul_zero, zero_add]

/-- Symmetrized eigenspace quadratic form `vᵀ L₁₂ v = yᵀ Sym(Qᵀ L₁₂ Q) y` (line 476). -/
theorem quadForm_matL12_param_sym {n k : ℕ} (a b : DQVec n)
    (Q : Matrix (Fin 4) (Fin k) ℝ) {v : Fin 4 → ℝ} {y : Fin k → ℝ} (hv : v = Q *ᵥ y) :
    quadForm (matL12 a b) v = quadForm (symPart (Qᵀ * matL12 a b * Q)) y := by
  rw [hv, ← quadForm_mul_left, quadForm_symPart]

/-- Objective function of the patching subproblem Eq. `\eqref{eq3-8+}`. -/
def patchingObjAXXB {n : ℕ} (a b : DQVec n) (v_st v_inf : Fin 4 → ℝ) : ℝ :=
  quadForm (matL11 a b) v_inf + 2 * bilinForm (matL12 a b) v_inf v_st + quadForm (matL22 a b) v_st

theorem patchingObjAXXB_def {n : ℕ} (a b : DQVec n) (v_st v_inf : Fin 4 → ℝ) :
    patchingObjAXXB a b v_st v_inf =
      quadForm (matL11 a b) v_inf +
        2 * bilinForm (matL12 a b) v_inf v_st +
        quadForm (matL22 a b) v_st := by
  rw [patchingObjAXXB]

/-- Equivalence of the patching objective Eq. `\eqref{eq3-8+}` with `‖f_I(x)‖₂²`. -/
theorem patchingObjAXXB_eq_normSq_inf {n : ℕ} (a b : DQVec n) (x : DQ) :
    patchingObjAXXB a b (quatToVec (dqSt x)) (quatToVec (dqInf x)) =
      quatVecNorm (residualAXXBInf a b x) ^ 2 := by
  rw [patchingObjAXXB_def, normSq_residualAXXBInf_eq_quadForm]

end RegularizationAndPatching

/-! ### 6. Algorithm 1 Solution Reconstruction -/

section Algorithm1

/-- Dual quaternion `x = x_st + x_I ε` reconstructed in Algorithm 1,
branching on whether `λ₀ = 0` (regularized QCQP `\eqref{eq3-7}`) or `λ₀ ≠ 0`
(eigenvector of `Sym(Qᵀ L₁₂ Q)` plus patching `\eqref{eq3-8+}`). -/
noncomputable def algorithm1SolDQ {k : ℕ} (lam0 : ℝ) (Q : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (vInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (vInfNoisy : Fin 4 → ℝ) : DQ :=
  if lam0 = 0 then
    mkDQ (vecToQuat (Q *ᵥ yNoiseless)) (vecToQuat vInfNoiseless)
  else
    mkDQ (vecToQuat (Q *ᵥ yNoisy)) (vecToQuat vInfNoisy)

/-- Homogeneous transformation matrix `X = dqToHomMatrix x` reconstructed in Step 9 of
Algorithm 1. -/
noncomputable def algorithm1SolMatrix {k : ℕ} (lam0 : ℝ) (Q : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (vInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (vInfNoisy : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  dqToHomMatrix
    (algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy)

/-- Unfolding formula for `algorithm1SolDQ`. -/
theorem algorithm1SolDQ_def {k : ℕ} (lam0 : ℝ) (Q : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (vInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (vInfNoisy : Fin 4 → ℝ) :
    algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy =
      if lam0 = 0 then
        mkDQ (vecToQuat (Q *ᵥ yNoiseless)) (vecToQuat vInfNoiseless)
      else
        mkDQ (vecToQuat (Q *ᵥ yNoisy)) (vecToQuat vInfNoisy) := by
  rw [algorithm1SolDQ]

/-- Unfolding formula for `algorithm1SolMatrix`. -/
theorem algorithm1SolMatrix_def {k : ℕ} (lam0 : ℝ) (Q : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (vInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (vInfNoisy : Fin 4 → ℝ) :
    algorithm1SolMatrix lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy =
      dqToHomMatrix
        (algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy) := by
  rw [algorithm1SolMatrix]

/-- Evaluation of `algorithm1SolDQ` in the rotationwise noiseless branch `λ₀ = 0`. -/
@[simp] theorem algorithm1SolDQ_of_eq_zero {k : ℕ} {lam0 : ℝ} (h : lam0 = 0)
    (Q : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (vInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (vInfNoisy : Fin 4 → ℝ) :
    algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy =
      mkDQ (vecToQuat (Q *ᵥ yNoiseless)) (vecToQuat vInfNoiseless) := by
  rw [algorithm1SolDQ_def, h]
  simp

/-- Evaluation of `algorithm1SolDQ` in the noisy patching branch `λ₀ ≠ 0`. -/
@[simp] theorem algorithm1SolDQ_of_ne_zero {k : ℕ} {lam0 : ℝ} (h : lam0 ≠ 0)
    (Q : Matrix (Fin 4) (Fin k) ℝ)
    (yNoiseless : Fin k → ℝ) (vInfNoiseless : Fin 4 → ℝ)
    (yNoisy : Fin k → ℝ) (vInfNoisy : Fin 4 → ℝ) :
    algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy =
      mkDQ (vecToQuat (Q *ᵥ yNoisy)) (vecToQuat vInfNoisy) := by
  rw [algorithm1SolDQ_def]
  simp [h]

private lemma isUnitDQ_mkDQ_vecToQuat {k : ℕ} {Q : Matrix (Fin 4) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) {y : Fin k → ℝ} {w : Fin 4 → ℝ}
    (hy : dotProduct y y = 1) (horth : dotProduct (Q *ᵥ y) w = 0) :
    IsUnitDQ (mkDQ (vecToQuat (Q *ᵥ y)) (vecToQuat w)) := by
  rw [isUnitDQ_iff_normSq_and_re, dqSt_mkDQ, dqInf_mkDQ,
    ← dotProduct_quatToVec_self, quatToVec_vecToQuat,
    re_mul_star_eq_zero_iff_dotProduct, quatToVec_vecToQuat, quatToVec_vecToQuat]
  refine ⟨?_, horth⟩
  rw [dotProduct_mulVec_mulVec, hQ, Matrix.one_mulVec, hy]

/-- Feasibility certificate: under the constraints of `\eqref{eq3-7}` (when `λ₀ = 0`) and
`\eqref{eq3-8+}` (when `λ₀ ≠ 0`), `algorithm1SolDQ` is a unit dual quaternion (`IsUnitDQ`). -/
theorem isUnitDQ_algorithm1SolDQ {k : ℕ} (lam0 : ℝ) {Q : Matrix (Fin 4) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1)
    {yNoiseless : Fin k → ℝ} {vInfNoiseless : Fin 4 → ℝ}
    (hy_nl : dotProduct yNoiseless yNoiseless = 1)
    (horth_nl : dotProduct yNoiseless (Qᵀ *ᵥ vInfNoiseless) = 0)
    {yNoisy : Fin k → ℝ} {vInfNoisy : Fin 4 → ℝ}
    (hy_ns : dotProduct yNoisy yNoisy = 1)
    (horth_ns : dotProduct (Q *ᵥ yNoisy) vInfNoisy = 0) :
    IsUnitDQ (algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy) := by
  rw [algorithm1SolDQ_def]
  split_ifs with hcase
  · rw [dotProduct_transpose_mulVec] at horth_nl
    exact isUnitDQ_mkDQ_vecToQuat hQ hy_nl horth_nl
  · exact isUnitDQ_mkDQ_vecToQuat hQ hy_ns horth_ns

/-- Feasibility certificate when both branches satisfy the `\eqref{eq3-7}` orthogonality
constraint `yᵀ (Qᵀ v_inf) = 0`. -/
theorem isUnitDQ_algorithm1SolDQ_of_regConstraint {k : ℕ} (lam0 : ℝ)
    {Q : Matrix (Fin 4) (Fin k) ℝ} (hQ : Qᵀ * Q = 1)
    {yNoiseless : Fin k → ℝ} {vInfNoiseless : Fin 4 → ℝ}
    (hy_nl : dotProduct yNoiseless yNoiseless = 1)
    (horth_nl : dotProduct yNoiseless (Qᵀ *ᵥ vInfNoiseless) = 0)
    {yNoisy : Fin k → ℝ} {vInfNoisy : Fin 4 → ℝ}
    (hy_ns : dotProduct yNoisy yNoisy = 1)
    (horth_ns : dotProduct yNoisy (Qᵀ *ᵥ vInfNoisy) = 0) :
    IsUnitDQ (algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy) := by
  refine isUnitDQ_algorithm1SolDQ lam0 hQ hy_nl horth_nl hy_ns ?_
  rwa [dotProduct_transpose_mulVec] at horth_ns

/-- Rigid-motion validity certificate for Step 9 of Algorithm 1. -/
theorem algorithm1_homMatrix_valid {k : ℕ} (lam0 : ℝ) {Q : Matrix (Fin 4) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1)
    {yNoiseless : Fin k → ℝ} {vInfNoiseless : Fin 4 → ℝ}
    (hy_nl : dotProduct yNoiseless yNoiseless = 1)
    (horth_nl : dotProduct yNoiseless (Qᵀ *ᵥ vInfNoiseless) = 0)
    {yNoisy : Fin k → ℝ} {vInfNoisy : Fin 4 → ℝ}
    (hy_ns : dotProduct yNoisy yNoisy = 1)
    (horth_ns : dotProduct (Q *ᵥ yNoisy) vInfNoisy = 0) :
    let x := algorithm1SolDQ lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy
    let x_st := dqSt x
    let X := algorithm1SolMatrix lam0 Q yNoiseless vInfNoiseless yNoisy vInfNoisy
    X = homMatrix (quatToRot x_st) (dqToTransVec x) ∧
      (quatToRot x_st)ᵀ * quatToRot x_st = 1 ∧
      quatToRot x_st * (quatToRot x_st)ᵀ = 1 ∧
      (quatToRot x_st).det = 1 := by
  have hunit := isUnitDQ_algorithm1SolDQ lam0 hQ hy_nl horth_nl hy_ns horth_ns
  dsimp only at hunit ⊢
  rw [algorithm1SolMatrix_def]
  exact ⟨dqToHomMatrix_def _, quatToRot_transpose_mul_self hunit.normSq_dqSt,
    quatToRot_mul_transpose_self hunit.normSq_dqSt, det_quatToRot hunit.normSq_dqSt⟩

/-- Rotation optimality of `dqSt (algorithm1SolDQ ...)` in both branches of Algorithm 1
whenever `Q = firstCols hk4 U` spans the minimal eigenspace of `matL11 a b` and both
`yNoiseless`, `yNoisy` are unit vectors in `Fin k → ℝ`. -/
theorem isOptimalRotAXXB_dqSt_algorithm1SolDQ {n k : ℕ} (a b : DQVec n)
    {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1) {lam : Fin 4 → ℝ} {lam0 : ℝ}
    (hdiag : matL11 a b = U * Matrix.diagonal lam * Uᵀ) (hk0 : 0 < k) (hk4 : k ≤ 4)
    (hmin : ∀ j : Fin 4, j.val < k → lam j = lam0)
    (hstrict : ∀ j : Fin 4, k ≤ j.val → lam0 < lam j)
    {yNoiseless : Fin k → ℝ} (hy_nl : dotProduct yNoiseless yNoiseless = 1)
    (vInfNoiseless : Fin 4 → ℝ)
    {yNoisy : Fin k → ℝ} (hy_ns : dotProduct yNoisy yNoisy = 1)
    (vInfNoisy : Fin 4 → ℝ) :
    IsOptimalRotAXXB a b
      (dqSt (algorithm1SolDQ lam0 (firstCols hk4 U)
        yNoiseless vInfNoiseless yNoisy vInfNoisy)) := by
  rw [algorithm1SolDQ_def]
  split_ifs with hcase
  · rw [dqSt_mkDQ]
    exact (isOptimalRotAXXB_iff_param a b hU hdiag hk0 hk4 hmin hstrict _).mpr
      ⟨yNoiseless, hy_nl, quatToVec_vecToQuat _⟩
  · rw [dqSt_mkDQ]
    exact (isOptimalRotAXXB_iff_param a b hU hdiag hk0 hk4 hmin hstrict _).mpr
      ⟨yNoisy, hy_ns, quatToVec_vecToQuat _⟩

end Algorithm1

/-! ### 7. Non-Degenerate Joint-Hypothesis Witness -/

section NondegenerateWitness

/-- Unconditional non-degenerate joint-hypothesis witness for $AX = XB$ (`n = 2`):
a $180^\circ$ rotation around `i` with unit translation `(1, 0, 0)` and two non-identity
rigid motions `(a, b)` satisfying `a i * x = x * b i` (`residualAXXB a b x = 0`), witnessing
simultaneously unit dual quaternion validity, non-degeneracy, global optimality in
`\eqref{eq3-2}`, rotation optimality in `\eqref{eq3-3}`, and rotationwise noiselessness. -/
theorem axxb_noiseless_nondegenerate_witness :
    ∃ (a b : DQVec 2) (x : DQ),
      (dqSt x ≠ 1 ∧ dqToTransVec x ≠ 0 ∧ a 0 ≠ 1 ∧ a 1 ≠ 1) ∧
      ((∀ i, IsUnitDQ (a i)) ∧ (∀ i, IsUnitDQ (b i)) ∧ IsUnitDQ x) ∧
      residualAXXB a b x = 0 ∧
      (IsOptimalAXXB a b x ∧ IsOptimalRotAXXB a b (dqSt x) ∧ IsRotationwiseNoiselessAXXB a b) := by
  let x : DQ := rotTransToDQ ⟨0, 1, 0, 0⟩ ![1, 0, 0]
  let a : DQVec 2 :=
    ![rotTransToDQ ⟨0, 0, 1, 0⟩ ![0, 2, 0], rotTransToDQ ⟨0, 0, 0, 1⟩ ![0, 0, 3]]
  let b : DQVec 2 := fun i ↦ star x * a i * x
  have hx_st : normSq (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = 1 := by
    simp [Quaternion.normSq_def']
  have ha0_st : normSq (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = 1 := by
    simp [Quaternion.normSq_def']
  have ha1_st : normSq (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) = 1 := by
    simp [Quaternion.normSq_def']
  have hx_unit : IsUnitDQ x := isUnitDQ_rotTransToDQ hx_st ![1, 0, 0]
  have ha_unit : ∀ i : Fin 2, IsUnitDQ (a i) := by
    intro i
    fin_cases i
    · exact isUnitDQ_rotTransToDQ ha0_st ![0, 2, 0]
    · exact isUnitDQ_rotTransToDQ ha1_st ![0, 0, 3]
  have hb_unit : ∀ i : Fin 2, IsUnitDQ (b i) := fun i ↦
    (hx_unit.star.mul (ha_unit i)).mul hx_unit
  have hx_st_ne : dqSt x ≠ 1 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [x] at hre
  have hx_trans_ne : dqToTransVec x ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have hmat := congrFun (congrFun (dqToHomMatrix_rotTransToDQ hx_st ![1, 0, 0]) 0) 3
    rw [dqToHomMatrix_def] at hmat
    simp [x] at h0 hmat
    linarith
  have ha0_ne : a 0 ≠ 1 := by
    intro h
    have hre := congrArg (fun q ↦ (dqSt q).re) h
    simp [a] at hre
  have ha1_ne : a 1 ≠ 1 := by
    intro h
    have hre := congrArg (fun q ↦ (dqSt q).re) h
    simp [a] at hre
  have hxx : x * star x = 1 :=
    Unitary.mul_star_self_of_mem ((isUnitDQ_iff_mem_unitary x).mp hx_unit)
  have hres0 : residualAXXB a b x = 0 := by
    funext i
    simp only [residualAXXB_apply, Pi.zero_apply, b]
    calc
      a i * x - x * (star x * a i * x)
          = a i * x - ((x * star x) * a i) * x := by simp only [mul_assoc]
      _ = 0 := by rw [hxx, one_mul, sub_self]
  have hopt : IsOptimalAXXB a b x :=
    ⟨hx_unit, fun y _ ↦ by rw [hres0, dqVecNorm_zero]; exact dqVecNorm_nonneg _⟩
  have hopt_rot : IsOptimalRotAXXB a b (dqSt x) := prop_3_1_optimal_st hopt
  have hnl : IsRotationwiseNoiselessAXXB a b :=
    ⟨dqSt x, hx_unit.normSq_dqSt,
      by rw [← dqVecSt_residualAXXB, hres0, dqVecSt_zero, quatVecNorm_zero]⟩
  exact ⟨a, b, x,
    ⟨hx_st_ne, hx_trans_ne, ha0_ne, ha1_ne⟩,
    ⟨ha_unit, hb_unit, hx_unit⟩,
    hres0,
    ⟨hopt, hopt_rot, hnl⟩⟩

end NondegenerateWitness

end Papers.arxiv_2209_07870
