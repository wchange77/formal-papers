module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dingling Yao, Adeel Pervez, Dan
   Alistarh, Francesco Locatello, "Scalable Mechanistic Neural Networks for Differential
   Equations and Machine Learning", arXiv:2410.06074 (v1), https://arxiv.org/abs/2410.06074v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2410_06074.ComplexityAnalysis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Original MNN Primal-Dual Formulation and Slack Non-Bandedness

This module formalizes the primal-dual quadratic programming analysis of the original Mechanistic
Neural Network (MNN) constraint system, including smoothness approximation errors, constraint-count
overdetermination, primal KKT singularity, dual KKT equivalence and closed-form solution, and
slack-induced dense coupling that breaks block-tridiagonal sparsity, proved under standard Lean
axioms.

## Main declarations

* `mnnForwardError`, `mnnBackwardError`, `mnnCentralError`, `mnnConstraintCount`,
  `mnnConstraintCount_gt_of_ge_three`, `mnnConstraintCount_gt_of_ge_five`: original MNN
  smoothness approximation errors and constraint-count overdetermination bounds.
* `primalKKTMatrix`, `exists_ne_zero_mulVec_primalKKTMatrix`, `not_isUnit_primalKKTMatrix`,
  `det_primalKKTMatrix_eq_zero`, `not_isUnit_primalKKTMatrix_fin`,
  `det_primalKKTMatrix_fin_eq_zero`: singularity of the primal KKT matrix whenever `n_vars < m'`.
* `dualKKTMatrix`, `dualKKTMatrix_mulVec_imp`, `dualKKTMatrix_mulVec_of_eq`,
  `dualKKTMatrix_mulVec_iff`, `isUnit_dualKKTMatrix_iff`, `dualKKTMatrix_sol_eq`,
  `dualKKTMatrix_exists_unique_sol`: dual KKT reformulation equivalence and closed-form solution
  `(A'ᵀ * A')⁻¹ *ᵥ (A'ᵀ *ᵥ b' + γ • Delta)`.
* `MnnRow`, `MnnCol`, `mnnFwdCoeff`, `mnnBwdCoeff`, `mnnCentCoeff`, `mnnConstraintMatrix`,
  `mnnVec`, `mnnConstraintMatrix_mulVec_gov`, `mnnConstraintMatrix_mulVec_init`,
  `mnnConstraintMatrix_mulVec_fwd`, `mnnConstraintMatrix_mulVec_bwd`,
  `mnnConstraintMatrix_mulVec_cent`: full original MNN constraint matrix with slack variable `ε`.
* `mnnNormalMatrix_slack_first_eq`, `mnnNormalMatrix_slack_last_eq`,
  `mnnNormalMatrix_slack_interior_eq`, `mnnNormalMatrix_slack_uniform_ne_zero`,
  `MnnBlockFiber`, `mnnColBlockEquiv`, `mnnBlockedMatrix`,
  `mnnNormalMatrix_not_isBlockTridiagonal_head`,
  `mnnNormalMatrix_not_isBlockTridiagonal_any_block`, `not_isUnit_primalKKTMatrix_mnn`,
  `mnn_original_nonDegenerate_witness`: slack-induced dense coupling breaking
  `Matrix.IsBlockTridiagonal` and a concrete non-degenerate `T = 3` witness exhibiting primal
  singularity, dual invertibility, and non-bandedness jointly.

## Source correspondence

Formalizes `arXiv:2410.06074v1` (`main.tex`):
* Appendix C (`\label{appendix:original_mnn_components}`, lines 1042–1135): original MNN
  smoothness errors, constraint count, primal KKT
  singularity, dual KKT equivalence and solution, and slack-induced non-bandedness of `A'ᵀ A'`
  (`line 1134`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Matrix

/-! ### Part 1: Original MNN Smoothness Errors and Constraint Count -/

/-- Forward Taylor smoothness approximation error `E_{t,v,r}^{forward}`. -/
noncomputable def mnnForwardError {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin (T - 1)) (v : Fin V)
    (r : Fin (R + 1)) : ℝ :=
  y ⟨t.1 + 1, by omega⟩ v r -
    ∑ r' ∈ Finset.Ici r,
      (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y ⟨t.1, by omega⟩ v r'

/-- Definitional equation for `mnnForwardError`. -/
theorem mnnForwardError_def {T V R : ℕ} :
    @mnnForwardError T V R = fun s y t v r ↦
      y ⟨t.1 + 1, by omega⟩ v r -
        ∑ r' ∈ Finset.Ici r,
          (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y ⟨t.1, by omega⟩ v r' := by
  rfl

/-- Applied formula for `mnnForwardError`. -/
@[simp]
theorem mnnForwardError_apply {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin (T - 1)) (v : Fin V)
    (r : Fin (R + 1)) :
    mnnForwardError s y t v r =
      y ⟨t.1 + 1, by omega⟩ v r -
        ∑ r' ∈ Finset.Ici r,
          (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y ⟨t.1, by omega⟩ v r' := by
  rfl

/-- Backward Taylor smoothness approximation error `E_{t,v,r}^{backward}`. -/
noncomputable def mnnBackwardError {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin (T - 1)) (v : Fin V)
    (r : Fin (R + 1)) : ℝ :=
  y ⟨t.1, by omega⟩ v r -
    ∑ r' ∈ Finset.Ici r,
      ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y ⟨t.1 + 1, by omega⟩ v r'

/-- Definitional equation for `mnnBackwardError`. -/
theorem mnnBackwardError_def {T V R : ℕ} :
    @mnnBackwardError T V R = fun s y t v r ↦
      y ⟨t.1, by omega⟩ v r -
        ∑ r' ∈ Finset.Ici r,
          ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) *
            y ⟨t.1 + 1, by omega⟩ v r' := by
  rfl

/-- Applied formula for `mnnBackwardError`. -/
@[simp]
theorem mnnBackwardError_apply {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin (T - 1)) (v : Fin V)
    (r : Fin (R + 1)) :
    mnnBackwardError s y t v r =
      y ⟨t.1, by omega⟩ v r -
        ∑ r' ∈ Finset.Ici r,
          ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) *
            y ⟨t.1 + 1, by omega⟩ v r' := by
  rfl

/-- Central difference smoothness approximation error `E_{t,v,r}^{central}`. -/
def mnnCentralError {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin (T - 2)) (v : Fin V) (r : Fin R) : ℝ :=
  (y ⟨t.1 + 2, by omega⟩ v r.castSucc - y ⟨t.1, by omega⟩ v r.castSucc) -
    (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y ⟨t.1 + 1, by omega⟩ v r.succ

/-- Definitional equation for `mnnCentralError`. -/
theorem mnnCentralError_def {T V R : ℕ} :
    @mnnCentralError T V R = fun s y t v r ↦
      (y ⟨t.1 + 2, by omega⟩ v r.castSucc - y ⟨t.1, by omega⟩ v r.castSucc) -
        (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y ⟨t.1 + 1, by omega⟩ v r.succ := by
  rfl

/-- Applied formula for `mnnCentralError`. -/
@[simp]
theorem mnnCentralError_apply {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin (T - 2)) (v : Fin V) (r : Fin R) :
    mnnCentralError s y t v r =
      (y ⟨t.1 + 2, by omega⟩ v r.castSucc - y ⟨t.1, by omega⟩ v r.castSucc) -
        (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y ⟨t.1 + 1, by omega⟩ v r.succ := by
  rfl

/-- Total number of equality constraints `m'` in the original MNN quadratic program. -/
def mnnConstraintCount (T V Q R T_init R_init : ℕ) : ℕ :=
  T * Q + T_init * V * (R_init + 1) + 2 * (T - 1) * V * R + (T - 2) * V

/-- Definitional equation for `mnnConstraintCount`. -/
theorem mnnConstraintCount_def :
    mnnConstraintCount = fun T V Q R T_init R_init ↦
      T * Q + T_init * V * (R_init + 1) + 2 * (T - 1) * V * R + (T - 2) * V := by
  rfl

/-- Applied formula for `mnnConstraintCount`. -/
@[simp]
theorem mnnConstraintCount_apply (T V Q R T_init R_init : ℕ) :
    mnnConstraintCount T V Q R T_init R_init =
      T * Q + T_init * V * (R_init + 1) + 2 * (T - 1) * V * R + (T - 2) * V := by
  rfl

/-- Under `3 ≤ T` and positive dimensions (`1 ≤ V, 1 ≤ Q, 1 ≤ R, 1 ≤ T_init`), the original
MNN QP constraint count strictly exceeds `T * V * (R + 1) + 1`. -/
theorem mnnConstraintCount_gt_of_ge_three {T V Q R T_init R_init : ℕ}
    (hT : 3 ≤ T) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hTi : 1 ≤ T_init) :
    T * V * (R + 1) + 1 < mnnConstraintCount T V Q R T_init R_init := by
  simp only [mnnConstraintCount_apply]
  rcases T with _ | _ | _ | T <;> try omega
  have h1 : T + 3 ≤ (T + 3) * Q := Nat.le_mul_of_pos_right _ hQ
  have h2 : V ≤ T_init * V * (R_init + 1) := by
    calc V = 1 * V * 1 := by ring
      _ ≤ T_init * V * (R_init + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right V hTi) (Nat.succ_pos R_init)
  have hVR : V ≤ V * R := Nat.le_mul_of_pos_right V hR
  have h3 : (T + 1) * V ≤ (T + 1) * (V * R) := Nat.mul_le_mul_left (T + 1) hVR
  have heq1 : (T + 3) * V * (R + 1) = (T + 3) * (V * R) + (T + 3) * V := by ring
  have heq2 : 2 * (T + 3 - 1) * V * R = (T + 3) * (V * R) + (T + 1) * (V * R) := by
    rw [show T + 3 - 1 = T + 2 by omega]; ring
  have heq3 : (T + 3 - 2) * V = (T + 1) * V := by rw [show T + 3 - 2 = T + 1 by omega]
  rw [heq1, heq2, heq3]
  have hVpos : 1 ≤ 1 * V := by simpa using hV
  nlinarith

/-- Even with `Q = 0`, for `5 ≤ T` and `1 ≤ V, 1 ≤ R, 1 ≤ T_init`, the original MNN QP
constraint count strictly exceeds `T * V * (R + 1) + 1`. -/
theorem mnnConstraintCount_gt_of_ge_five {T V Q R T_init R_init : ℕ}
    (hT : 5 ≤ T) (hV : 1 ≤ V) (hR : 1 ≤ R) (hTi : 1 ≤ T_init) :
    T * V * (R + 1) + 1 < mnnConstraintCount T V Q R T_init R_init := by
  simp only [mnnConstraintCount_apply]
  rcases T with _ | _ | _ | _ | _ | T <;> try omega
  have h2 : V ≤ T_init * V * (R_init + 1) := by
    calc V = 1 * V * 1 := by ring
      _ ≤ T_init * V * (R_init + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right V hTi) (Nat.succ_pos R_init)
  have hVR : V ≤ V * R := Nat.le_mul_of_pos_right V hR
  have h3 : (T + 3) * V ≤ (T + 3) * (V * R) := Nat.mul_le_mul_left (T + 3) hVR
  have heq1 : (T + 5) * V * (R + 1) = (T + 5) * (V * R) + (T + 5) * V := by ring
  have heq2 : 2 * (T + 5 - 1) * V * R = (T + 5) * (V * R) + (T + 3) * (V * R) := by
    rw [show T + 5 - 1 = T + 4 by omega]; ring
  have heq3 : (T + 5 - 2) * V = (T + 3) * V := by rw [show T + 5 - 2 = T + 3 by omega]
  rw [heq1, heq2, heq3]
  nlinarith

/-! ### Part 2: Primal KKT Singularity and Dual KKT Equivalence -/

/-- Primal KKT block matrix `[[γ I, A'ᵀ], [A', 0]]` for the original MNN quadratic program. -/
def primalKKTMatrix {ι κ : Type*} [DecidableEq κ] (γ : ℝ) (A' : Matrix ι κ ℝ) :
    Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
  Matrix.stabilizedSaddleMatrix (γ • (1 : Matrix κ κ ℝ)) A' 0

/-- Definitional equation for `primalKKTMatrix`. -/
theorem primalKKTMatrix_def {ι κ : Type*} [DecidableEq κ] :
    @primalKKTMatrix ι κ _ = fun γ A' ↦
      Matrix.stabilizedSaddleMatrix (γ • (1 : Matrix κ κ ℝ)) A' 0 := by rfl

/-- Block-vector action of `primalKKTMatrix`. -/
@[simp]
theorem primalKKTMatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (γ : ℝ) (A' : Matrix ι κ ℝ) (x : κ → ℝ) (v : ι → ℝ) :
    primalKKTMatrix γ A' *ᵥ Sum.elim x v = Sum.elim (γ • x + A'ᵀ *ᵥ v) (A' *ᵥ x) := by
  rw [primalKKTMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
  simp [Matrix.smul_mulVec]

/-- Whenever `Fintype.card κ < Fintype.card ι`, `primalKKTMatrix γ A'` has a nontrivial kernel
vector of the form `Sum.elim 0 v`. -/
theorem exists_ne_zero_mulVec_primalKKTMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (hcard : Fintype.card κ < Fintype.card ι) (γ : ℝ) (A' : Matrix ι κ ℝ) :
    ∃ x : κ ⊕ ι → ℝ, x ≠ 0 ∧ primalKKTMatrix γ A' *ᵥ x = 0 := by
  have hdim : Module.finrank ℝ (κ → ℝ) < Module.finrank ℝ (ι → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hcard
  obtain ⟨v, hv_mem, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := A'ᵀ.mulVecLin) hdim)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_mem
  refine ⟨Sum.elim 0 v, ?_, ?_⟩
  · intro hzero; apply hv_ne; ext i; simpa using congr_fun hzero (Sum.inr i)
  · rw [primalKKTMatrix_mulVec, hv_mem]; simp

/-- Whenever `Fintype.card κ < Fintype.card ι`, `primalKKTMatrix γ A'` is not invertible. -/
theorem not_isUnit_primalKKTMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (hcard : Fintype.card κ < Fintype.card ι)
    (γ : ℝ) (A' : Matrix ι κ ℝ) : ¬ IsUnit (primalKKTMatrix γ A') := by
  intro ⟨u, hu_eq⟩
  obtain ⟨x, hx_ne, hx_mul⟩ := exists_ne_zero_mulVec_primalKKTMatrix hcard γ A'
  apply hx_ne
  have h1 : (↑u⁻¹ : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) *ᵥ (primalKKTMatrix γ A' *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, ← hu_eq]; simp
  rw [hx_mul, Matrix.mulVec_zero] at h1
  exact h1.symm

/-- Whenever `Fintype.card κ < Fintype.card ι`, `primalKKTMatrix γ A'` has determinant `0`. -/
theorem det_primalKKTMatrix_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (hcard : Fintype.card κ < Fintype.card ι)
    (γ : ℝ) (A' : Matrix ι κ ℝ) : (primalKKTMatrix γ A').det = 0 := by
  by_contra hdet
  exact not_isUnit_primalKKTMatrix hcard γ A'
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))

/-- `Fin`-indexed specialization of `not_isUnit_primalKKTMatrix` for `n_vars < m'`. -/
theorem not_isUnit_primalKKTMatrix_fin {m' n_vars : ℕ} (h : n_vars < m')
    (γ : ℝ) (A' : Matrix (Fin m') (Fin n_vars) ℝ) : ¬ IsUnit (primalKKTMatrix γ A') :=
  not_isUnit_primalKKTMatrix (by simpa using h) γ A'

/-- `Fin`-indexed specialization of `det_primalKKTMatrix_eq_zero` for `n_vars < m'`. -/
theorem det_primalKKTMatrix_fin_eq_zero {m' n_vars : ℕ} (h : n_vars < m')
    (γ : ℝ) (A' : Matrix (Fin m') (Fin n_vars) ℝ) : (primalKKTMatrix γ A').det = 0 :=
  det_primalKKTMatrix_eq_zero (by simpa using h) γ A'

/-- Dual KKT block matrix `[[γ I, A'], [A'ᵀ, 0]]` for the original MNN quadratic program. -/
def dualKKTMatrix {ι κ : Type*} [DecidableEq ι] (γ : ℝ) (A' : Matrix ι κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.stabilizedSaddleMatrix (γ • (1 : Matrix ι ι ℝ)) A'ᵀ 0

/-- Definitional equation for `dualKKTMatrix`. -/
theorem dualKKTMatrix_def {ι κ : Type*} [DecidableEq ι] :
    @dualKKTMatrix ι κ _ = fun γ A' ↦
      Matrix.stabilizedSaddleMatrix (γ • (1 : Matrix ι ι ℝ)) A'ᵀ 0 := by rfl

/-- Block-vector action of `dualKKTMatrix`. -/
@[simp]
theorem dualKKTMatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (γ : ℝ) (A' : Matrix ι κ ℝ) (u : ι → ℝ) (y' : κ → ℝ) :
    dualKKTMatrix γ A' *ᵥ Sum.elim u y' = Sum.elim (γ • u + A' *ᵥ y') (A'ᵀ *ᵥ u) := by
  rw [dualKKTMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
  simp [Matrix.smul_mulVec]

/-- Forward implication from the dual KKT system to `(A'ᵀ * A') *ᵥ y' = A'ᵀ *ᵥ b' + γ • Delta`
(valid for all `γ : ℝ`). -/
theorem dualKKTMatrix_mulVec_imp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (γ : ℝ) (A' : Matrix ι κ ℝ) (lam b' : ι → ℝ) (y' Delta : κ → ℝ)
    (h : dualKKTMatrix γ A' *ᵥ Sum.elim (-lam) y' = Sum.elim b' (-Delta)) :
    (A'ᵀ * A') *ᵥ y' = A'ᵀ *ᵥ b' + γ • Delta := by
  rw [dualKKTMatrix_mulVec] at h
  have h1 : γ • (-lam) + A' *ᵥ y' = b' := by ext i; simpa using congr_fun h (Sum.inl i)
  have h2 : A'ᵀ *ᵥ (-lam) = -Delta := by ext j; simpa using congr_fun h (Sum.inr j)
  have hlam : A'ᵀ *ᵥ lam = Delta := neg_inj.mp (by rw [← Matrix.mulVec_neg]; exact h2)
  have h3 : A'ᵀ *ᵥ (γ • (-lam) + A' *ᵥ y') = A'ᵀ *ᵥ b' := congrArg (A'ᵀ *ᵥ ·) h1
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hlam] at h3
  rw [add_comm]
  exact eq_add_of_neg_add_eq (by simpa [smul_neg] using h3)

/-- Converse construction for `γ ≠ 0`: any `y'` solving `(A'ᵀ * A') *ᵥ y' = A'ᵀ *ᵥ b' + γ • Delta`
extends via `lam := γ⁻¹ • (A' *ᵥ y' - b')` to a solution of the dual KKT system. -/
theorem dualKKTMatrix_mulVec_of_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {γ : ℝ} (hγ : γ ≠ 0) (A' : Matrix ι κ ℝ) (b' : ι → ℝ) (y' Delta : κ → ℝ)
    (h : (A'ᵀ * A') *ᵥ y' = A'ᵀ *ᵥ b' + γ • Delta) :
    dualKKTMatrix γ A' *ᵥ Sum.elim (-(γ⁻¹ • (A' *ᵥ y' - b'))) y' = Sum.elim b' (-Delta) := by
  rw [dualKKTMatrix_mulVec]
  congr 1
  · rw [smul_neg, smul_smul, mul_inv_cancel₀ hγ, one_smul]; abel
  · rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, h]
    have hsub : A'ᵀ *ᵥ b' + γ • Delta - A'ᵀ *ᵥ b' = γ • Delta := by abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hγ, one_smul]

/-- Complete equivalence between the dual KKT linear system and the normal equation when `γ ≠ 0`.
-/
theorem dualKKTMatrix_mulVec_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {γ : ℝ} (hγ : γ ≠ 0) (A' : Matrix ι κ ℝ) (lam b' : ι → ℝ) (y' Delta : κ → ℝ) :
    dualKKTMatrix γ A' *ᵥ Sum.elim (-lam) y' = Sum.elim b' (-Delta) ↔
      (A'ᵀ * A') *ᵥ y' = A'ᵀ *ᵥ b' + γ • Delta ∧ lam = γ⁻¹ • (A' *ᵥ y' - b') := by
  constructor
  · intro h
    refine ⟨dualKKTMatrix_mulVec_imp γ A' lam b' y' Delta h, ?_⟩
    rw [dualKKTMatrix_mulVec] at h
    have h1 : γ • (-lam) + A' *ᵥ y' = b' := by ext i; simpa using congr_fun h (Sum.inl i)
    have hlam : γ • lam = A' *ᵥ y' - b' := by
      rw [smul_neg] at h1
      exact eq_sub_of_add_eq (eq_add_of_neg_add_eq h1).symm
    calc lam = (γ⁻¹ * γ) • lam := by rw [inv_mul_cancel₀ hγ, one_smul]
      _ = γ⁻¹ • (γ • lam) := by rw [smul_smul]
      _ = γ⁻¹ • (A' *ᵥ y' - b') := by rw [hlam]
  · rintro ⟨hy, rfl⟩
    exact dualKKTMatrix_mulVec_of_eq hγ A' b' y' Delta hy

/-- For `γ ≠ 0`, the dual KKT matrix is invertible if and only if `A'ᵀ * A'` is invertible. -/
theorem isUnit_dualKKTMatrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {γ : ℝ} (hγ : γ ≠ 0) (A' : Matrix ι κ ℝ) :
    IsUnit (dualKKTMatrix γ A') ↔ IsUnit (A'ᵀ * A') := by
  have hinv : (γ • (1 : Matrix ι ι ℝ))⁻¹ = γ⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hγ, one_smul]
  have hA : IsUnit (γ • (1 : Matrix ι ι ℝ)) := by
    refine isUnit_iff_exists_inv.mpr ⟨γ⁻¹ • (1 : Matrix ι ι ℝ), ?_⟩
    rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hγ, one_smul]
  rw [dualKKTMatrix_def, Matrix.isUnit_stabilizedSaddleMatrix_iff A'ᵀ 0 hA,
    Matrix.stabilizedSchur_def, hinv, Matrix.transpose_transpose, add_zero,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
    IsUnit.mul_iff]
  have hc : IsUnit ((γ⁻¹) ^ Fintype.card κ) := ((inv_ne_zero hγ).isUnit).pow _
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩

/-- Closed-form solution for `y'` in the dual KKT system whenever `A'ᵀ * A'` is invertible. -/
theorem dualKKTMatrix_sol_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (γ : ℝ) (A' : Matrix ι κ ℝ)
    (hATA : IsUnit (A'ᵀ * A')) (lam b' : ι → ℝ) (y' Delta : κ → ℝ)
    (h : dualKKTMatrix γ A' *ᵥ Sum.elim (-lam) y' = Sum.elim b' (-Delta)) :
    y' = (A'ᵀ * A')⁻¹ *ᵥ (A'ᵀ *ᵥ b' + γ • Delta) := by
  have heq := dualKKTMatrix_mulVec_imp γ A' lam b' y' Delta h
  have hdet : IsUnit (A'ᵀ * A').det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  calc y' = ((A'ᵀ * A')⁻¹ * (A'ᵀ * A')) *ᵥ y' := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (A'ᵀ * A')⁻¹ *ᵥ ((A'ᵀ * A') *ᵥ y') := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (A'ᵀ * A')⁻¹ *ᵥ (A'ᵀ *ᵥ b' + γ • Delta) := by rw [heq]

/-- Existence and uniqueness of the dual KKT solution `(lam, y')` when `γ ≠ 0` and
`IsUnit (A'ᵀ * A')`, with `y'` given explicitly by `(A'ᵀ * A')⁻¹ *ᵥ (A'ᵀ *ᵥ b' + γ • Delta)`. -/
theorem dualKKTMatrix_exists_unique_sol {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {γ : ℝ} (hγ : γ ≠ 0) (A' : Matrix ι κ ℝ)
    (hATA : IsUnit (A'ᵀ * A')) (b' : ι → ℝ) (Delta : κ → ℝ) :
    ∃! p : (ι → ℝ) × (κ → ℝ),
      dualKKTMatrix γ A' *ᵥ Sum.elim (-p.1) p.2 = Sum.elim b' (-Delta) ∧
        p.2 = (A'ᵀ * A')⁻¹ *ᵥ (A'ᵀ *ᵥ b' + γ • Delta) := by
  let y₀ : κ → ℝ := (A'ᵀ * A')⁻¹ *ᵥ (A'ᵀ *ᵥ b' + γ • Delta)
  let lam₀ : ι → ℝ := γ⁻¹ • (A' *ᵥ y₀ - b')
  have hdet : IsUnit (A'ᵀ * A').det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  have hy₀ : (A'ᵀ * A') *ᵥ y₀ = A'ᵀ *ᵥ b' + γ • Delta := by
    dsimp [y₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨(lam₀, y₀), ⟨dualKKTMatrix_mulVec_of_eq hγ A' b' y₀ Delta hy₀, rfl⟩, ?_⟩
  rintro ⟨lam, y⟩ ⟨hsol, hy_eq⟩
  have hpair := (dualKKTMatrix_mulVec_iff hγ A' lam b' y Delta).mp hsol
  refine Prod.ext ?_ hy_eq
  dsimp at hy_eq ⊢
  rw [hpair.2, hy_eq]

/-! ### Part 3: Original MNN Constraint Matrix and Slack Non-Bandedness -/

/-- Row index type for the `mnnConstraintCount T V Q R T_init R_init` equality constraints of the
original MNN QP formulation. -/
abbrev MnnRow (T V Q R T_init R_init : ℕ) :=
  (Fin T × Fin Q) ⊕
    (Fin T_init × Fin V × Fin (R_init + 1)) ⊕
    (Fin (T - 1) × Fin V × Fin R) ⊕
    (Fin (T - 1) × Fin V × Fin R) ⊕
    (Fin (T - 2) × Fin V)

/-- Column index type `(ε, y_{t, v, r})` of size `T * V * (R + 1) + 1`. -/
abbrev MnnCol (T V R : ℕ) := Unit ⊕ (Fin T × Fin V × Fin (R + 1))

/-- Cardinality of `MnnRow` equals `mnnConstraintCount`. -/
theorem card_mnnRow (T V Q R T_init R_init : ℕ) :
    Fintype.card (MnnRow T V Q R T_init R_init) = mnnConstraintCount T V Q R T_init R_init := by
  simp only [MnnRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    mnnConstraintCount_apply]
  ring

/-- Cardinality of `MnnCol` equals `T * V * (R + 1) + 1`. -/
theorem card_mnnCol (T V R : ℕ) :
    Fintype.card (MnnCol T V R) = T * V * (R + 1) + 1 := by
  simp only [MnnCol, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Row coefficients of a forward Taylor smoothness constraint in `mnnConstraintMatrix`. -/
noncomputable def mnnFwdCoeff {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (row : Fin (T - 1) × Fin V × Fin R) (col : MnnCol T V R) : ℝ :=
  match col with
  | Sum.inl () => -1
  | Sum.inr (t', v', r') =>
    if v' = row.2.1 then
      (if t'.1 = row.1.1 + 1 ∧ r' = row.2.2.castSucc then s row.1 ^ row.2.2.1 else 0) -
        (if t'.1 = row.1.1 ∧ row.2.2.1 ≤ r'.1 then
          s row.1 ^ row.2.2.1 *
            (s row.1 ^ (r'.1 - row.2.2.1) / ((r'.1 - row.2.2.1).factorial : ℝ))
        else 0)
    else 0

/-- Definitional equation for `mnnFwdCoeff`. -/
theorem mnnFwdCoeff_def {T V R : ℕ} :
    @mnnFwdCoeff T V R = fun s row col ↦
      match col with
      | Sum.inl () => -1
      | Sum.inr (t', v', r') =>
        if v' = row.2.1 then
          (if t'.1 = row.1.1 + 1 ∧ r' = row.2.2.castSucc then s row.1 ^ row.2.2.1 else 0) -
            (if t'.1 = row.1.1 ∧ row.2.2.1 ≤ r'.1 then
              s row.1 ^ row.2.2.1 *
                (s row.1 ^ (r'.1 - row.2.2.1) / ((r'.1 - row.2.2.1).factorial : ℝ))
            else 0)
        else 0 := by
  rfl

/-- Applied formula for `mnnFwdCoeff`. -/
@[simp]
theorem mnnFwdCoeff_apply {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (row : Fin (T - 1) × Fin V × Fin R) (col : MnnCol T V R) :
    mnnFwdCoeff s row col =
      match col with
      | Sum.inl () => -1
      | Sum.inr (t', v', r') =>
        if v' = row.2.1 then
          (if t'.1 = row.1.1 + 1 ∧ r' = row.2.2.castSucc then s row.1 ^ row.2.2.1 else 0) -
            (if t'.1 = row.1.1 ∧ row.2.2.1 ≤ r'.1 then
              s row.1 ^ row.2.2.1 *
                (s row.1 ^ (r'.1 - row.2.2.1) / ((r'.1 - row.2.2.1).factorial : ℝ))
            else 0)
        else 0 := by
  rfl

/-- Row coefficients of a backward Taylor smoothness constraint in `mnnConstraintMatrix`. -/
noncomputable def mnnBwdCoeff {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (row : Fin (T - 1) × Fin V × Fin R) (col : MnnCol T V R) : ℝ :=
  match col with
  | Sum.inl () => -1
  | Sum.inr (t', v', r') =>
    if v' = row.2.1 then
      (if t'.1 = row.1.1 ∧ r' = row.2.2.castSucc then s row.1 ^ row.2.2.1 else 0) -
        (if t'.1 = row.1.1 + 1 ∧ row.2.2.1 ≤ r'.1 then
          s row.1 ^ row.2.2.1 *
            ((-s row.1) ^ (r'.1 - row.2.2.1) / ((r'.1 - row.2.2.1).factorial : ℝ))
        else 0)
    else 0

/-- Definitional equation for `mnnBwdCoeff`. -/
theorem mnnBwdCoeff_def {T V R : ℕ} :
    @mnnBwdCoeff T V R = fun s row col ↦
      match col with
      | Sum.inl () => -1
      | Sum.inr (t', v', r') =>
        if v' = row.2.1 then
          (if t'.1 = row.1.1 ∧ r' = row.2.2.castSucc then s row.1 ^ row.2.2.1 else 0) -
            (if t'.1 = row.1.1 + 1 ∧ row.2.2.1 ≤ r'.1 then
              s row.1 ^ row.2.2.1 *
                ((-s row.1) ^ (r'.1 - row.2.2.1) / ((r'.1 - row.2.2.1).factorial : ℝ))
            else 0)
        else 0 := by
  rfl

/-- Applied formula for `mnnBwdCoeff`. -/
@[simp]
theorem mnnBwdCoeff_apply {T V R : ℕ} (s : Fin (T - 1) → ℝ)
    (row : Fin (T - 1) × Fin V × Fin R) (col : MnnCol T V R) :
    mnnBwdCoeff s row col =
      match col with
      | Sum.inl () => -1
      | Sum.inr (t', v', r') =>
        if v' = row.2.1 then
          (if t'.1 = row.1.1 ∧ r' = row.2.2.castSucc then s row.1 ^ row.2.2.1 else 0) -
            (if t'.1 = row.1.1 + 1 ∧ row.2.2.1 ≤ r'.1 then
              s row.1 ^ row.2.2.1 *
                ((-s row.1) ^ (r'.1 - row.2.2.1) / ((r'.1 - row.2.2.1).factorial : ℝ))
            else 0)
        else 0 := by
  rfl

/-- Row coefficients of a central difference smoothness constraint in `mnnConstraintMatrix`. -/
noncomputable def mnnCentCoeff {T V R : ℕ} (hR : 1 ≤ R) (s : Fin (T - 1) → ℝ)
    (row : Fin (T - 2) × Fin V) (col : MnnCol T V R) : ℝ :=
  let r0 : Fin R := ⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩
  match col with
  | Sum.inl () => -1
  | Sum.inr (t', v', r') =>
    if v' = row.2 then
      (s ⟨row.1.1, by omega⟩ + s ⟨row.1.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
        ((if t'.1 = row.1.1 + 2 ∧ r' = r0.castSucc then 1 else 0) -
         (if t'.1 = row.1.1 ∧ r' = r0.castSucc then 1 else 0) -
         (if t'.1 = row.1.1 + 1 ∧ r' = r0.succ then
            s ⟨row.1.1, by omega⟩ + s ⟨row.1.1 + 1, by omega⟩ else 0))
    else 0

/-- Definitional equation for `mnnCentCoeff`. -/
theorem mnnCentCoeff_def {T V R : ℕ} (hR : 1 ≤ R) :
    @mnnCentCoeff T V R hR = fun s row col ↦
      let r0 : Fin R := ⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩
      match col with
      | Sum.inl () => -1
      | Sum.inr (t', v', r') =>
        if v' = row.2 then
          (s ⟨row.1.1, by omega⟩ + s ⟨row.1.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
            ((if t'.1 = row.1.1 + 2 ∧ r' = r0.castSucc then 1 else 0) -
             (if t'.1 = row.1.1 ∧ r' = r0.castSucc then 1 else 0) -
             (if t'.1 = row.1.1 + 1 ∧ r' = r0.succ then
                s ⟨row.1.1, by omega⟩ + s ⟨row.1.1 + 1, by omega⟩ else 0))
        else 0 := by
  rfl

/-- Applied formula for `mnnCentCoeff`. -/
@[simp]
theorem mnnCentCoeff_apply {T V R : ℕ} (hR : 1 ≤ R) (s : Fin (T - 1) → ℝ)
    (row : Fin (T - 2) × Fin V) (col : MnnCol T V R) :
    mnnCentCoeff hR s row col =
      match col with
      | Sum.inl () => -1
      | Sum.inr (t', v', r') =>
        if v' = row.2 then
          (s ⟨row.1.1, by omega⟩ + s ⟨row.1.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
            ((if t'.1 = row.1.1 + 2 ∧
                r' = (⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩ : Fin R).castSucc then 1 else 0) -
             (if t'.1 = row.1.1 ∧
                r' = (⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩ : Fin R).castSucc then 1 else 0) -
             (if t'.1 = row.1.1 + 1 ∧
                r' = (⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩ : Fin R).succ then
                s ⟨row.1.1, by omega⟩ + s ⟨row.1.1 + 1, by omega⟩ else 0))
        else 0 := by
  rfl

/-- Full constraint matrix `A'` of the relaxed QP formulation of the original MNN, coupling the
slack variable `ε` (`Sum.inl ()`) across all forward, backward, and central smoothness rows. -/
noncomputable def mnnConstraintMatrix {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ) :
    Matrix (MnnRow T V Q R T_init R_init) (MnnCol T V R) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl (t, q) =>
      match col with
      | Sum.inl () => 0
      | Sum.inr (t', v', r') => if t' = t then c t q v' r' else 0
    | Sum.inr (Sum.inl (t, v, r)) =>
      match col with
      | Sum.inl () => 0
      | Sum.inr (t', v', r') =>
        if t' = Fin.castLE hTinit t ∧ v' = v ∧ r' = Fin.castLE (Nat.succ_le_succ hRinit) r
        then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl row_f)) => mnnFwdCoeff s row_f col
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl row_b))) => mnnBwdCoeff s row_b col
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr row_c))) => mnnCentCoeff hR s row_c col

/-- Definitional equation for `mnnConstraintMatrix`. -/
theorem mnnConstraintMatrix_def {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R) :
    @mnnConstraintMatrix T V Q R T_init R_init hR hTinit hRinit = fun c s ↦
      Matrix.of fun row col ↦
        match row with
        | Sum.inl (t, q) =>
          match col with
          | Sum.inl () => 0
          | Sum.inr (t', v', r') => if t' = t then c t q v' r' else 0
        | Sum.inr (Sum.inl (t, v, r)) =>
          match col with
          | Sum.inl () => 0
          | Sum.inr (t', v', r') =>
            if t' = Fin.castLE hTinit t ∧ v' = v ∧ r' = Fin.castLE (Nat.succ_le_succ hRinit) r
            then 1 else 0
        | Sum.inr (Sum.inr (Sum.inl row_f)) => mnnFwdCoeff s row_f col
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl row_b))) => mnnBwdCoeff s row_b col
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr row_c))) => mnnCentCoeff hR s row_c col := by
  rfl

/-- Stacked decision vector `(ε, y)` indexed by `MnnCol T V R`. -/
def mnnVec {T V R : ℕ} (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ) :
    MnnCol T V R → ℝ :=
  Sum.elim (fun _ ↦ ε) (fun p ↦ y p.1 p.2.1 p.2.2)

/-- Definitional equation for `mnnVec`. -/
theorem mnnVec_def {T V R : ℕ} :
    @mnnVec T V R = fun ε y ↦ Sum.elim (fun _ ↦ ε) (fun p ↦ y p.1 p.2.1 p.2.2) := by
  rfl

/-- Applied formula for `mnnVec` on the slack entry. -/
@[simp]
theorem mnnVec_inl {T V R : ℕ} (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ) (u : Unit) :
    mnnVec ε y (Sum.inl u) = ε := by
  rfl

/-- Applied formula for `mnnVec` on a state/derivative entry. -/
@[simp]
theorem mnnVec_inr {T V R : ℕ} (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin T) (v : Fin V) (r : Fin (R + 1)) :
    mnnVec ε y (Sum.inr (t, v, r)) = y t v r := by
  rfl

private lemma sum_fin_ite_val {N : ℕ} (k : ℕ) (hk : k < N) (f : Fin N → ℝ) :
    (∑ t : Fin N, if t.1 = k then f t else 0) = f ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro t _ ht; simp [show t.1 ≠ k from fun h ↦ ht (Fin.ext h)]
  · simp

private lemma sum_fin_ite_pair_eq {N M : ℕ} (k : ℕ) (hk : k < N) (j : Fin M)
    (f : Fin N → Fin M → ℝ) :
    (∑ t : Fin N, ∑ r : Fin M, (if t.1 = k ∧ r = j then f t r else 0)) = f ⟨k, hk⟩ j := by
  have hinner : ∀ t : Fin N,
      (∑ r : Fin M, if t.1 = k ∧ r = j then f t r else 0) =
        if t.1 = k then f t j else 0 := fun t ↦ by by_cases ht : t.1 = k <;> simp [ht]
  simp_rw [hinner]
  exact sum_fin_ite_val k hk (fun t ↦ f t j)

private lemma sum_tail_taylor {R : ℕ} (r : Fin R) (a : ℝ) (f : Fin (R + 1) → ℝ) :
    (∑ r' : Fin (R + 1), (if r.1 ≤ r'.1 then a ^ (r'.1 - r.1) /
      ((r'.1 - r.1).factorial : ℝ) else 0) * f r') =
      ∑ r' ∈ Finset.Ici r.castSucc,
        (a ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * f r' := by
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp [Fin.le_def]

/-- Governing-equation row evaluation of `mnnConstraintMatrix`. -/
theorem mnnConstraintMatrix_mulVec_gov {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin T) (q : Fin Q) :
    (mnnConstraintMatrix hR hTinit hRinit c s *ᵥ mnnVec ε y) (Sum.inl (t, q)) =
      ∑ v : Fin V, ∑ r : Fin (R + 1), c t q v r * y t v r := by
  rw [Matrix.mulVec, dotProduct, mnnConstraintMatrix_def]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- Initial-condition row evaluation of `mnnConstraintMatrix`. -/
theorem mnnConstraintMatrix_mulVec_init {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin T_init) (v : Fin V) (r : Fin (R_init + 1)) :
    (mnnConstraintMatrix hR hTinit hRinit c s *ᵥ mnnVec ε y) (Sum.inr (Sum.inl (t, v, r))) =
      y (Fin.castLE hTinit t) v (Fin.castLE (Nat.succ_le_succ hRinit) r) := by
  rw [Matrix.mulVec, dotProduct, mnnConstraintMatrix_def]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add]
  refine (Finset.sum_eq_single
    (Fin.castLE hTinit t, v, Fin.castLE (Nat.succ_le_succ hRinit) r) ?_ (by simp)).trans (by simp)
  rintro ⟨t', v', r'⟩ _ hp
  simp [show ¬(t' = Fin.castLE hTinit t ∧ v' = v ∧ r' = Fin.castLE (Nat.succ_le_succ hRinit) r)
    from fun ⟨h1, h2, h3⟩ ↦ hp (Prod.ext h1 (Prod.ext h2 h3))]

/-- Forward-smoothness row evaluation of `mnnConstraintMatrix`, returning
`s_t^r * mnnForwardError s y t v r.castSucc - ε`. -/
theorem mnnConstraintMatrix_mulVec_fwd {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin R) :
    (mnnConstraintMatrix hR hTinit hRinit c s *ᵥ mnnVec ε y)
        (Sum.inr (Sum.inr (Sum.inl (t, v, r)))) =
      s t ^ r.1 * mnnForwardError s y t v r.castSucc - ε := by
  rw [Matrix.mulVec, dotProduct, mnnConstraintMatrix_def]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    mnnVec_inl, mnnVec_inr]
  change -1 * ε + ∑ t' : Fin T, ∑ v' : Fin V, ∑ r' : Fin (R + 1),
      mnnFwdCoeff s (t, v, r) (Sum.inr (t', v', r')) * y t' v' r' = _
  have hv : ∀ t' : Fin T, (∑ v' : Fin V, ∑ r' : Fin (R + 1),
      mnnFwdCoeff s (t, v, r) (Sum.inr (t', v', r')) * y t' v' r') =
      ∑ r' : Fin (R + 1),
        ((if t'.1 = t.1 + 1 ∧ r' = r.castSucc then s t ^ r.1 else 0) -
          (if t'.1 = t.1 ∧ r.1 ≤ r'.1 then
            s t ^ r.1 * (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) else 0)) *
          y t' v r' := fun t' ↦ by
    refine (Finset.sum_eq_single v
      (fun v' _ hv' ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [mnnFwdCoeff_apply, hv'])
      (by simp)).trans ?_
    simp [mnnFwdCoeff_apply]
  simp_rw [hv, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ t' : Fin T, ∑ r' : Fin (R + 1),
      (if t'.1 = t.1 + 1 ∧ r' = r.castSucc then s t ^ r.1 else 0) * y t' v r') =
      s t ^ r.1 * y ⟨t.1 + 1, by omega⟩ v r.castSucc := by
    have hrw : ∀ t' r', (if t'.1 = t.1 + 1 ∧ r' = r.castSucc then s t ^ r.1 else 0) * y t' v r' =
        if t'.1 = t.1 + 1 ∧ r' = r.castSucc then s t ^ r.1 * y t' v r' else 0 :=
      fun _ _ ↦ by split_ifs <;> ring
    simp_rw [hrw]
    exact sum_fin_ite_pair_eq (t.1 + 1) (by omega) r.castSucc (fun t' r' ↦ s t ^ r.1 * y t' v r')
  have h2 : (∑ t' : Fin T, ∑ r' : Fin (R + 1),
      (if t'.1 = t.1 ∧ r.1 ≤ r'.1 then
        s t ^ r.1 * (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) else 0) * y t' v r') =
      s t ^ r.1 * ∑ r' ∈ Finset.Ici r.castSucc,
        (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y ⟨t.1, by omega⟩ v r' := by
    have hinner : ∀ t' : Fin T, (∑ r' : Fin (R + 1),
        (if t'.1 = t.1 ∧ r.1 ≤ r'.1 then
          s t ^ r.1 * (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) else 0) *
          y t' v r') =
        if t'.1 = t.1 then s t ^ r.1 * ∑ r' ∈ Finset.Ici r.castSucc,
          (s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y t' v r' else 0 := fun t' ↦ by
      by_cases ht : t'.1 = t.1
      · simp only [ht, true_and, ↓reduceIte]
        rw [← sum_tail_taylor r (s t) (fun r' ↦ y t' v r'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        split_ifs <;> ring
      · simp [ht]
    simp_rw [hinner]
    exact sum_fin_ite_val t.1 (by omega) _
  rw [h1, h2]; simp only [mnnForwardError_apply, Fin.val_castSucc, mul_sub]; ring

/-- Backward-smoothness row evaluation of `mnnConstraintMatrix`, returning
`s_t^r * mnnBackwardError s y t v r.castSucc - ε`. -/
theorem mnnConstraintMatrix_mulVec_bwd {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin R) :
    (mnnConstraintMatrix hR hTinit hRinit c s *ᵥ mnnVec ε y)
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, v, r))))) =
      s t ^ r.1 * mnnBackwardError s y t v r.castSucc - ε := by
  rw [Matrix.mulVec, dotProduct, mnnConstraintMatrix_def]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    mnnVec_inl, mnnVec_inr]
  change -1 * ε + ∑ t' : Fin T, ∑ v' : Fin V, ∑ r' : Fin (R + 1),
      mnnBwdCoeff s (t, v, r) (Sum.inr (t', v', r')) * y t' v' r' = _
  have hv : ∀ t' : Fin T, (∑ v' : Fin V, ∑ r' : Fin (R + 1),
      mnnBwdCoeff s (t, v, r) (Sum.inr (t', v', r')) * y t' v' r') =
      ∑ r' : Fin (R + 1),
        ((if t'.1 = t.1 ∧ r' = r.castSucc then s t ^ r.1 else 0) -
          (if t'.1 = t.1 + 1 ∧ r.1 ≤ r'.1 then
            s t ^ r.1 * ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) else 0)) *
          y t' v r' := fun t' ↦ by
    refine (Finset.sum_eq_single v
      (fun v' _ hv' ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [mnnBwdCoeff_apply, hv'])
      (by simp)).trans ?_
    simp [mnnBwdCoeff_apply]
  simp_rw [hv, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ t' : Fin T, ∑ r' : Fin (R + 1),
      (if t'.1 = t.1 ∧ r' = r.castSucc then s t ^ r.1 else 0) * y t' v r') =
      s t ^ r.1 * y ⟨t.1, by omega⟩ v r.castSucc := by
    have hrw : ∀ t' r', (if t'.1 = t.1 ∧ r' = r.castSucc then s t ^ r.1 else 0) * y t' v r' =
        if t'.1 = t.1 ∧ r' = r.castSucc then s t ^ r.1 * y t' v r' else 0 :=
      fun _ _ ↦ by split_ifs <;> ring
    simp_rw [hrw]
    exact sum_fin_ite_pair_eq t.1 (by omega) r.castSucc (fun t' r' ↦ s t ^ r.1 * y t' v r')
  have h2 : (∑ t' : Fin T, ∑ r' : Fin (R + 1),
      (if t'.1 = t.1 + 1 ∧ r.1 ≤ r'.1 then
        s t ^ r.1 * ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) else 0) *
          y t' v r') =
      s t ^ r.1 * ∑ r' ∈ Finset.Ici r.castSucc,
        ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y ⟨t.1 + 1, by omega⟩ v r' := by
    have hinner : ∀ t' : Fin T, (∑ r' : Fin (R + 1),
        (if t'.1 = t.1 + 1 ∧ r.1 ≤ r'.1 then
          s t ^ r.1 * ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) else 0) *
          y t' v r') =
        if t'.1 = t.1 + 1 then s t ^ r.1 * ∑ r' ∈ Finset.Ici r.castSucc,
          ((-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)) * y t' v r' else 0 := fun t' ↦ by
      by_cases ht : t'.1 = t.1 + 1
      · simp only [ht, true_and, ↓reduceIte]
        rw [← sum_tail_taylor r (-s t) (fun r' ↦ y t' v r'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        split_ifs <;> ring
      · simp [ht]
    simp_rw [hinner]
    exact sum_fin_ite_val (t.1 + 1) (by omega) _
  rw [h1, h2]; simp only [mnnBackwardError_apply, Fin.val_castSucc, mul_sub]; ring

/-- Central-smoothness row evaluation of `mnnConstraintMatrix`, returning
`(s_t + s_{t+1})^(R-2) * mnnCentralError s y t v ⟨R - 1, _⟩ - ε`. -/
theorem mnnConstraintMatrix_mulVec_cent {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (ε : ℝ) (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin (T - 2)) (v : Fin V) :
    (mnnConstraintMatrix hR hTinit hRinit c s *ᵥ mnnVec ε y)
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, v))))) =
      (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
        mnnCentralError s y t v ⟨R - 1, by omega⟩ - ε := by
  rw [Matrix.mulVec, dotProduct, mnnConstraintMatrix_def]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    mnnVec_inl, mnnVec_inr]
  change -1 * ε + ∑ t' : Fin T, ∑ v' : Fin V, ∑ r' : Fin (R + 1),
      mnnCentCoeff hR s (t, v) (Sum.inr (t', v', r')) * y t' v' r' = _
  let r0 : Fin R := ⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩
  have hv : ∀ t' : Fin T, (∑ v' : Fin V, ∑ r' : Fin (R + 1),
      mnnCentCoeff hR s (t, v) (Sum.inr (t', v', r')) * y t' v' r') =
      (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
        ∑ r' : Fin (R + 1),
          ((if t'.1 = t.1 + 2 ∧ r' = r0.castSucc then 1 else 0) -
           (if t'.1 = t.1 ∧ r' = r0.castSucc then 1 else 0) -
           (if t'.1 = t.1 + 1 ∧ r' = r0.succ then
              s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩ else 0)) * y t' v r' := fun t' ↦ by
    refine (Finset.sum_eq_single v
      (fun v' _ hv' ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [mnnCentCoeff_apply, hv'])
      (by simp)).trans ?_
    simp only [mnnCentCoeff_apply, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r' _ ↦ by dsimp [r0]; ring
  simp_rw [hv, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  have ha : (∑ t' : Fin T, ∑ r' : Fin (R + 1),
      (if t'.1 = t.1 + 2 ∧ r' = r0.castSucc then (1 : ℝ) else 0) * y t' v r') =
      y ⟨t.1 + 2, by omega⟩ v r0.castSucc := by
    have hrw : ∀ t' r',
        (if t'.1 = t.1 + 2 ∧ r' = r0.castSucc then (1 : ℝ) else 0) * y t' v r' =
        if t'.1 = t.1 + 2 ∧ r' = r0.castSucc then y t' v r' else 0 := fun t' r' ↦ by
      split_ifs <;> ring
    simp_rw [hrw]
    exact sum_fin_ite_pair_eq (t.1 + 2) (by omega) r0.castSucc (fun t' r' ↦ y t' v r')
  have hb : (∑ t' : Fin T, ∑ r' : Fin (R + 1),
      (if t'.1 = t.1 ∧ r' = r0.castSucc then (1 : ℝ) else 0) * y t' v r') =
      y ⟨t.1, by omega⟩ v r0.castSucc := by
    have hrw : ∀ t' r', (if t'.1 = t.1 ∧ r' = r0.castSucc then (1 : ℝ) else 0) * y t' v r' =
        if t'.1 = t.1 ∧ r' = r0.castSucc then y t' v r' else 0 := fun t' r' ↦ by
      split_ifs <;> ring
    simp_rw [hrw]
    exact sum_fin_ite_pair_eq t.1 (by omega) r0.castSucc (fun t' r' ↦ y t' v r')
  have hc : (∑ t' : Fin T, ∑ r' : Fin (R + 1),
      (if t'.1 = t.1 + 1 ∧ r' = r0.succ then
        s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩ else 0) * y t' v r') =
      (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y ⟨t.1 + 1, by omega⟩ v r0.succ := by
    have hrw : ∀ t' r', (if t'.1 = t.1 + 1 ∧ r' = r0.succ then
        s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩ else 0) * y t' v r' =
        if t'.1 = t.1 + 1 ∧ r' = r0.succ then
          (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y t' v r' else 0 := fun t' r' ↦ by
      split_ifs <;> ring
    simp_rw [hrw]
    exact sum_fin_ite_pair_eq (t.1 + 1) (by omega) r0.succ
      (fun t' r' ↦ (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y t' v r')
  simp only [ha, hb, hc, mnnCentralError_apply]
  change -1 * ε + (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
      (y ⟨t.1 + 2, by omega⟩ v r0.castSucc - y ⟨t.1, by omega⟩ v r0.castSucc -
        (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y ⟨t.1 + 1, by omega⟩ v r0.succ) =
    (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
      (y ⟨t.1 + 2, by omega⟩ v r0.castSucc - y ⟨t.1, by omega⟩ v r0.castSucc -
        (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) * y ⟨t.1 + 1, by omega⟩ v r0.succ) - ε
  ring

private lemma sum_fin_rev_shift {R : ℕ} (f : ℕ → ℝ) :
    (∑ r : Fin R, f (R - r.1)) = ∑ k : Fin R, f (k.1 + 1) := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
  have hrev : R - r.1 = (Fin.revPerm r).1 + 1 := by
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hrev]

private lemma mnnNormalMatrix_slack_entry_formula {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (hs : ∀ t, 0 < s t) (t' : Fin T) (v : Fin V) :
    ((mnnConstraintMatrix hR hTinit hRinit c s)ᵀ *
        mnnConstraintMatrix hR hTinit hRinit c s)
      (Sum.inl ()) (Sum.inr (t', v, ⟨R, Nat.lt_succ_self R⟩)) =
      (∑ t : Fin (T - 1),
        if t.1 = t'.1 then s t ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) else 0) +
      (∑ t : Fin (T - 1),
        if t.1 + 1 = t'.1 then
          s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ)
        else 0) +
      (∑ t : Fin (T - 2),
        if t.1 + 1 = t'.1 then
          (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1)
        else 0) := by
  rw [Matrix.mul_apply, mnnConstraintMatrix_def]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
    zero_mul, Finset.sum_const_zero, zero_add]
  have hfwd : (∑ x : Fin (T - 1) × Fin V × Fin R,
      mnnFwdCoeff s x (Sum.inl ()) *
        mnnFwdCoeff s x (Sum.inr (t', v, ⟨R, Nat.lt_succ_self R⟩))) =
      ∑ t : Fin (T - 1),
        if t.1 = t'.1 then s t ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ)
        else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine (Finset.sum_eq_single v
      (fun v' _ hv' ↦ Finset.sum_eq_zero fun r _ ↦ by simp [mnnFwdCoeff_apply, hv'.symm])
      (by simp)).trans ?_
    simp only [mnnFwdCoeff_apply, ↓reduceIte]
    by_cases ht : t.1 = t'.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
      have hterm : ∀ r : Fin R, (-1 : ℝ) *
            ((if t'.1 = t.1 + 1 ∧ (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) = r.castSucc then
              s t ^ r.1 else 0) -
              (if t'.1 = t.1 ∧ r.1 ≤ R then
                s t ^ r.1 * (s t ^ (R - r.1) / ((R - r.1).factorial : ℝ)) else 0)) =
            s t ^ R * ((1 : ℝ) / ((R - r.1).factorial : ℝ)) := fun r ↦ by
        have hr1 : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) ≠ r.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hr2 : r.1 ≤ R := Nat.le_of_lt r.isLt
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hr1),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht.symm, hr2⟩ h), zero_sub, neg_one_mul, neg_neg]
        have hpow : s t ^ r.1 * s t ^ (R - r.1) = s t ^ R := by
          rw [← pow_add, Nat.add_sub_of_le hr2]
        calc s t ^ r.1 * (s t ^ (R - r.1) / ((R - r.1).factorial : ℝ))
            = (s t ^ r.1 * s t ^ (R - r.1)) / ((R - r.1).factorial : ℝ) := by ring
          _ = s t ^ R * ((1 : ℝ) / ((R - r.1).factorial : ℝ)) := by rw [hpow]; ring
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      exact sum_fin_rev_shift (fun m ↦ (1 : ℝ) / (m.factorial : ℝ))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hr1 : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) ≠ r.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hr1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm ht), sub_zero, mul_zero]
  have hbwd : (∑ x : Fin (T - 1) × Fin V × Fin R,
      mnnBwdCoeff s x (Sum.inl ()) *
        mnnBwdCoeff s x (Sum.inr (t', v, ⟨R, Nat.lt_succ_self R⟩))) =
      ∑ t : Fin (T - 1),
        if t.1 + 1 = t'.1 then
          s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ)
        else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine (Finset.sum_eq_single v
      (fun v' _ hv' ↦ Finset.sum_eq_zero fun r _ ↦ by simp [mnnBwdCoeff_apply, hv'.symm])
      (by simp)).trans ?_
    simp only [mnnBwdCoeff_apply, ↓reduceIte]
    by_cases ht : t.1 + 1 = t'.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
      have hterm : ∀ r : Fin R, (-1 : ℝ) *
            ((if t'.1 = t.1 ∧ (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) = r.castSucc then
              s t ^ r.1 else 0) -
              (if t'.1 = t.1 + 1 ∧ r.1 ≤ R then
                s t ^ r.1 * ((-s t) ^ (R - r.1) / ((R - r.1).factorial : ℝ)) else 0)) =
            s t ^ R * ((-1 : ℝ) ^ (R - r.1) / ((R - r.1).factorial : ℝ)) := fun r ↦ by
        have hr1 : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) ≠ r.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hr2 : r.1 ≤ R := Nat.le_of_lt r.isLt
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hr1),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht.symm, hr2⟩ h), zero_sub, neg_one_mul, neg_neg]
        have hneg : (-s t) ^ (R - r.1) = (-1 : ℝ) ^ (R - r.1) * s t ^ (R - r.1) := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hpow : s t ^ r.1 * s t ^ (R - r.1) = s t ^ R := by
          rw [← pow_add, Nat.add_sub_of_le hr2]
        rw [hneg]
        calc s t ^ r.1 * ((-1 : ℝ) ^ (R - r.1) * s t ^ (R - r.1) / ((R - r.1).factorial : ℝ))
            = (s t ^ r.1 * s t ^ (R - r.1)) *
                ((-1 : ℝ) ^ (R - r.1) / ((R - r.1).factorial : ℝ)) := by ring
          _ = s t ^ R * ((-1 : ℝ) ^ (R - r.1) / ((R - r.1).factorial : ℝ)) := by rw [hpow]
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      exact sum_fin_rev_shift (fun m ↦ (-1 : ℝ) ^ m / (m.factorial : ℝ))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hr1 : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) ≠ r.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hr1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm ht), sub_zero, mul_zero]
  have hcent : (∑ x : Fin (T - 2) × Fin V,
      mnnCentCoeff hR s x (Sum.inl ()) *
        mnnCentCoeff hR s x (Sum.inr (t', v, ⟨R, Nat.lt_succ_self R⟩))) =
      ∑ t : Fin (T - 2),
        if t.1 + 1 = t'.1 then
          (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1)
        else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine (Finset.sum_eq_single v
      (fun v' _ hv' ↦ by simp [mnnCentCoeff_apply, hv'.symm])
      (by simp)).trans ?_
    simp only [mnnCentCoeff_apply, ↓reduceIte]
    have hRsucc :
        (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) =
          (⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩ : Fin R).succ := by
      ext
      simp only [Fin.val_succ]
      omega
    by_cases ht : t.1 + 1 = t'.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
      have hpos : 0 < s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩ := add_pos (hs _) (hs _)
      have h1 : ((R : ℤ) - 2) + 1 = ((R - 1 : ℕ) : ℤ) := by omega
      have hzpow :
          (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
            (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) =
            (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1) := by
        calc (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
              (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩)
            = (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ ((R : ℤ) - 2) *
                (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (1 : ℤ) := by simp
          _ = (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (((R : ℤ) - 2) + 1) := by
              rw [← zpow_add₀ hpos.ne']
          _ = (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1) := by rw [h1, zpow_natCast]
      have hne1 : t'.1 ≠ t.1 + 2 := by omega
      have hne2 : t'.1 ≠ t.1 := by omega
      rw [hRsucc, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne2),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht.symm, rfl⟩ h),
        sub_zero, zero_sub, mul_neg, neg_one_mul, neg_neg, hzpow]
    · rw [hRsucc]
      simp [show t'.1 ≠ t.1 + 1 from fun h ↦ ht h.symm, ht]
  rw [hfwd, hbwd, hcent]; ring

private lemma sum_alt_inv_factorial_neg {R : ℕ} (hR : 1 ≤ R) :
    ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) < 0 := by
  have heven : ∀ m : ℕ,
      ∑ k : Fin (2 * m + 2), (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) ≤ -1 / 2 := by
    intro m
    induction m with
    | zero => simp [Fin.sum_univ_two, Nat.factorial]; norm_num
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hodd : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
        rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]; norm_num
      have hev : (-1 : ℝ) ^ (2 * m + 2 + 1 + 1) = 1 := by
        rw [show 2 * m + 2 + 1 + 1 = 2 * (m + 2) by omega, pow_mul]; norm_num
      have hfac : ((2 * m + 2 + 1).factorial : ℝ) ≤ ((2 * m + 2 + 1 + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hpos : (0 : ℝ) < ((2 * m + 2 + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      have hinv := one_div_le_one_div_of_le hpos hfac
      have hpair : (-1 : ℝ) / ((2 * m + 2 + 1).factorial : ℝ) +
          1 / ((2 * m + 2 + 1 + 1).factorial : ℝ) ≤ 0 := by
        rw [neg_div]; linarith
      rw [hodd, hev]
      linarith
  rcases Nat.even_or_odd R with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m
    · omega
    · have := heven m; rw [show m + 1 + (m + 1) = 2 * m + 2 by omega]; linarith
  · rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := heven m
      have hp : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
        rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]; norm_num
      have hpos : (0 : ℝ) < ((2 * m + 2 + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      have hodd : (-1 : ℝ) / ((2 * m + 2 + 1).factorial : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) hpos
      rw [hp]; linarith

/-- Explicit positive value of the entry in `A'ᵀ * A'` coupling the slack variable `ε` to
the initial-time highest derivative `y_{0, v, R}`. -/
theorem mnnNormalMatrix_slack_first_eq {T V Q R T_init R_init : ℕ} (hT : 2 ≤ T) (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (hs : ∀ t, 0 < s t) (v : Fin V) :
    ((mnnConstraintMatrix hR hTinit hRinit c s)ᵀ *
        mnnConstraintMatrix hR hTinit hRinit c s)
      (Sum.inl ()) (Sum.inr (⟨0, by omega⟩, v, ⟨R, Nat.lt_succ_self R⟩)) =
      s ⟨0, by omega⟩ ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) := by
  rw [mnnNormalMatrix_slack_entry_formula hR hTinit hRinit c s hs ⟨0, by omega⟩ v,
    sum_fin_ite_val 0 (by omega)
      (fun t ↦ s t ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ))]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const_zero,
    add_zero]

/-- Explicit negative value of the entry in `A'ᵀ * A'` coupling the slack variable `ε` to
the final-time highest derivative `y_{T-1, v, R}`. -/
theorem mnnNormalMatrix_slack_last_eq {T V Q R T_init R_init : ℕ} (hT : 2 ≤ T) (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (hs : ∀ t, 0 < s t) (v : Fin V) :
    ((mnnConstraintMatrix hR hTinit hRinit c s)ᵀ *
        mnnConstraintMatrix hR hTinit hRinit c s)
      (Sum.inl ()) (Sum.inr (⟨T - 1, by omega⟩, v, ⟨R, Nat.lt_succ_self R⟩)) =
      s ⟨T - 2, by omega⟩ ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) := by
  rw [mnnNormalMatrix_slack_entry_formula hR hTinit hRinit c s hs ⟨T - 1, by omega⟩ v]
  have hf : (∑ t : Fin (T - 1),
      if t.1 = T - 1 then s t ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) else 0) =
      0 := Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt t.isLt)
  have hb : (∑ t : Fin (T - 1), if t.1 + 1 = T - 1 then
        s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) else 0) =
      s ⟨T - 2, by omega⟩ ^ R *
        ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) := by
    have hrw : ∀ t : Fin (T - 1), (if t.1 + 1 = T - 1 then
          s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) else 0) =
        if t.1 = T - 2 then
          s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) else 0 :=
      fun t ↦ by congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    simp_rw [hrw]; exact sum_fin_ite_val (T - 2) (by omega) _
  have hc : (∑ t : Fin (T - 2),
      if t.1 + 1 = T - 1 then (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1) else 0) =
      0 := Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := t.isLt; omega
  rw [hf, hb, hc]; ring

/-- Explicit formula for the entry in `A'ᵀ * A'` coupling `ε` to an interior highest derivative
`y_{t', v, R}` (`1 ≤ t'.1`, `t'.1 + 1 < T`). -/
theorem mnnNormalMatrix_slack_interior_eq {T V Q R T_init R_init : ℕ} (hR : 1 ≤ R)
    (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (hs : ∀ t, 0 < s t) (t' : Fin T) (ht1 : 1 ≤ t'.1) (ht2 : t'.1 + 1 < T) (v : Fin V) :
    ((mnnConstraintMatrix hR hTinit hRinit c s)ᵀ *
        mnnConstraintMatrix hR hTinit hRinit c s)
      (Sum.inl ()) (Sum.inr (t', v, ⟨R, Nat.lt_succ_self R⟩)) =
      s ⟨t'.1, by omega⟩ ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) +
      s ⟨t'.1 - 1, by omega⟩ ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) +
      (s ⟨t'.1 - 1, by omega⟩ + s ⟨t'.1, by omega⟩) ^ (R - 1) := by
  rw [mnnNormalMatrix_slack_entry_formula hR hTinit hRinit c s hs t' v]
  have hf := sum_fin_ite_val t'.1 (by omega)
    (fun t : Fin (T - 1) ↦ s t ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ))
  have hb : (∑ t : Fin (T - 1), if t.1 + 1 = t'.1 then
        s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) else 0) =
      s ⟨t'.1 - 1, by omega⟩ ^ R *
        ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) := by
    have hrw : ∀ t : Fin (T - 1), (if t.1 + 1 = t'.1 then
          s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) else 0) =
        if t.1 = t'.1 - 1 then
          s t ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) else 0 :=
      fun t ↦ by congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    simp_rw [hrw]; exact sum_fin_ite_val (t'.1 - 1) (by omega) _
  have hc : (∑ t : Fin (T - 2),
      if t.1 + 1 = t'.1 then (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1) else 0) =
      (s ⟨t'.1 - 1, by omega⟩ + s ⟨t'.1, by omega⟩) ^ (R - 1) := by
    have hrw : ∀ t : Fin (T - 2), (if t.1 + 1 = t'.1 then
          (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1) else 0) =
        if t.1 = t'.1 - 1 then
          (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1) else 0 :=
      fun t ↦ by congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    simp_rw [hrw]
    simpa [Nat.sub_add_cancel ht1] using sum_fin_ite_val (t'.1 - 1) (by omega)
      (fun t : Fin (T - 2) ↦ (s ⟨t.1, by omega⟩ + s ⟨t.1 + 1, by omega⟩) ^ (R - 1))
  rw [hf, hb, hc]

/-- Under uniform positive step size `s _ = h`, the slack column of `M' = A'ᵀ * A'` has a
strictly nonzero coupling entry at every single time block `t' : Fin T`. -/
theorem mnnNormalMatrix_slack_uniform_ne_zero {T V Q R T_init R_init : ℕ} (hT : 2 ≤ T)
    (hR : 1 ≤ R) (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) {h : ℝ} (hh : 0 < h)
    (t' : Fin T) (v : Fin V) :
    ((mnnConstraintMatrix hR hTinit hRinit c (fun _ ↦ h))ᵀ *
        mnnConstraintMatrix hR hTinit hRinit c (fun _ ↦ h))
      (Sum.inl ()) (Sum.inr (t', v, ⟨R, Nat.lt_succ_self R⟩)) ≠ 0 := by
  have hs : ∀ t : Fin (T - 1), 0 < (fun _ : Fin (T - 1) ↦ h) t := fun _ ↦ hh
  by_cases ht0 : t'.1 = 0
  · rw [show t' = ⟨0, by omega⟩ from Fin.ext ht0,
      mnnNormalMatrix_slack_first_eq hT hR hTinit hRinit c _ hs v]
    have hsum : 0 < ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) :=
      Finset.sum_pos (fun k _ ↦ by positivity) ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    exact (mul_pos (pow_pos hh R) hsum).ne'
  · by_cases htL : t'.1 = T - 1
    · rw [show t' = ⟨T - 1, by omega⟩ from Fin.ext htL,
        mnnNormalMatrix_slack_last_eq hT hR hTinit hRinit c _ hs v]
      exact (mul_neg_of_pos_of_neg (pow_pos hh R) (sum_alt_inv_factorial_neg hR)).ne
    · rw [mnnNormalMatrix_slack_interior_eq hR hTinit hRinit c _ hs t' (by omega) (by omega) v]
      have hcomb :
          0 ≤ h ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) +
            h ^ R * ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_nonneg (pow_nonneg hh.le R) (Finset.sum_nonneg fun k _ ↦ ?_)
        rw [← add_div]
        refine div_nonneg ?_ (by positivity)
        rcases neg_one_pow_eq_or ℝ (k.1 + 1) with hp | hp <;> linarith
      have hcent : 0 < (h + h) ^ (R - 1) := pow_pos (add_pos hh hh) (R - 1)
      linarith

/-- Dependent block fiber at time `t` when placing the slack variable `ε` in block `b₀`:
only block `b₀` contains the slack coordinate `{ _u : Unit // t = b₀ }`, avoiding dummy
zero-padding in other blocks. -/
abbrev MnnBlockFiber (V R : ℕ) {T : ℕ} (b₀ t : Fin T) : Type :=
  { _u : Unit // t = b₀ } ⊕ (Fin V × Fin (R + 1))

/-- Exact equivalence between the dependent block-partitioned index space
`Σ t : Fin T, MnnBlockFiber V R b₀ t` and `MnnCol T V R`, placing the slack coordinate
`Sum.inl ()` in block `b₀`. -/
@[expose]
def mnnColBlockEquiv {T V R : ℕ} (b₀ : Fin T) :
    (Σ t : Fin T, MnnBlockFiber V R b₀ t) ≃ MnnCol T V R where
  toFun
    | ⟨_, Sum.inl ⟨u, _⟩⟩ => Sum.inl u
    | ⟨t, Sum.inr (v, r)⟩ => Sum.inr (t, v, r)
  invFun
    | Sum.inl u => ⟨b₀, Sum.inl ⟨u, rfl⟩⟩
    | Sum.inr (t, v, r) => ⟨t, Sum.inr (v, r)⟩
  left_inv x := by
    rcases x with ⟨t, ⟨u, rfl⟩ | ⟨v, r⟩⟩ <;> rfl
  right_inv y := by
    rcases y with u | ⟨t, v, r⟩ <;> rfl

/-- Reindexing of a matrix on `MnnCol T V R` into the dependent block-partitioned space
`Σ t : Fin T, MnnBlockFiber V R b₀ t`, placing `ε` in block `b₀` and `y_{t, v, r}` in block `t`.
-/
@[expose]
def mnnBlockedMatrix {T V R : ℕ} (b₀ : Fin T)
    (M : Matrix (MnnCol T V R) (MnnCol T V R) ℝ) :
    Matrix (Σ t : Fin T, MnnBlockFiber V R b₀ t)
      (Σ t : Fin T, MnnBlockFiber V R b₀ t) ℝ :=
  M.submatrix (mnnColBlockEquiv b₀) (mnnColBlockEquiv b₀)

/-- Definitional equation for `mnnBlockedMatrix`. -/
theorem mnnBlockedMatrix_def {T V R : ℕ} (b₀ : Fin T) :
    @mnnBlockedMatrix T V R b₀ = fun M ↦
      M.submatrix (mnnColBlockEquiv b₀) (mnnColBlockEquiv b₀) := by
  rfl

/-- Applied formula for the slack-to-state block entry of `mnnBlockedMatrix`. -/
@[simp]
theorem mnnBlockedMatrix_slack_apply {T V R : ℕ} (b₀ : Fin T)
    (M : Matrix (MnnCol T V R) (MnnCol T V R) ℝ) (t : Fin T) (v : Fin V) (r : Fin (R + 1)) :
    mnnBlockedMatrix b₀ M ⟨b₀, Sum.inl ⟨(), rfl⟩⟩ ⟨t, Sum.inr (v, r)⟩ =
      M (Sum.inl ()) (Sum.inr (t, v, r)) := by
  rfl

/-- When `T ≥ 3`, `1 ≤ V`, `1 ≤ R`, and `0 < s`, placing the slack variable `ε` in block `0`
yields a normal matrix `M' = A'ᵀ * A'` that is not block-tridiagonal. -/
theorem mnnNormalMatrix_not_isBlockTridiagonal_head {T V Q R T_init R_init : ℕ}
    (hT : 3 ≤ T) (hV : 1 ≤ V) (hR : 1 ≤ R) (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (hs : ∀ t, 0 < s t) :
    ¬ (mnnBlockedMatrix ⟨0, by omega⟩
        ((mnnConstraintMatrix hR hTinit hRinit c s)ᵀ *
          mnnConstraintMatrix hR hTinit hRinit c s)).IsBlockTridiagonal Fin.val := by
  intro htri
  have hdist :
      1 < Nat.dist (⟨0, by omega⟩ : Fin T).val (⟨T - 1, by omega⟩ : Fin T).val := by
    rw [Nat.dist_eq_max_sub_min]; simp; omega
  have hzero := htri ⟨0, by omega⟩ ⟨T - 1, by omega⟩
    (Sum.inl ⟨(), rfl⟩) (Sum.inr (⟨0, hV⟩, ⟨R, Nat.lt_succ_self R⟩)) hdist
  rw [mnnBlockedMatrix_slack_apply,
    mnnNormalMatrix_slack_last_eq (by omega) hR hTinit hRinit c s hs ⟨0, hV⟩] at hzero
  have hneg : s ⟨T - 2, by omega⟩ ^ R *
      ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos (hs _) R) (sum_alt_inv_factorial_neg hR)
  linarith

/-- For `T ≥ 4`, `1 ≤ V`, `1 ≤ R`, and `0 < s`, NO choice of time block `b₀ : Fin T` for the
slack variable `ε` can make `M' = A'ᵀ * A'` block-tridiagonal. -/
theorem mnnNormalMatrix_not_isBlockTridiagonal_any_block {T V Q R T_init R_init : ℕ}
    (hT : 4 ≤ T) (hV : 1 ≤ V) (hR : 1 ≤ R) (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (hs : ∀ t, 0 < s t) (b₀ : Fin T) :
    ¬ (mnnBlockedMatrix b₀
        ((mnnConstraintMatrix hR hTinit hRinit c s)ᵀ *
          mnnConstraintMatrix hR hTinit hRinit c s)).IsBlockTridiagonal Fin.val := by
  intro htri
  by_cases hb : b₀.1 ≤ 1
  · have hdist : 1 < Nat.dist b₀.val (⟨T - 1, by omega⟩ : Fin T).val := by
      rw [Nat.dist_eq_max_sub_min]; simp; omega
    have hzero := htri b₀ ⟨T - 1, by omega⟩
      (Sum.inl ⟨(), rfl⟩) (Sum.inr (⟨0, hV⟩, ⟨R, Nat.lt_succ_self R⟩)) hdist
    rw [mnnBlockedMatrix_slack_apply,
      mnnNormalMatrix_slack_last_eq (by omega) hR hTinit hRinit c s hs ⟨0, hV⟩] at hzero
    have hneg : s ⟨T - 2, by omega⟩ ^ R *
        ∑ k : Fin R, (-1 : ℝ) ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos (hs _) R) (sum_alt_inv_factorial_neg hR)
    linarith
  · have hdist : 1 < Nat.dist b₀.val (⟨0, by omega⟩ : Fin T).val := by
      rw [Nat.dist_eq_max_sub_min]; simp; omega
    have hzero := htri b₀ ⟨0, by omega⟩
      (Sum.inl ⟨(), rfl⟩) (Sum.inr (⟨0, hV⟩, ⟨R, Nat.lt_succ_self R⟩)) hdist
    rw [mnnBlockedMatrix_slack_apply,
      mnnNormalMatrix_slack_first_eq (by omega) hR hTinit hRinit c s hs ⟨0, hV⟩] at hzero
    have hsum : 0 < ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) :=
      Finset.sum_pos (fun k _ ↦ by positivity) ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    have hpos : 0 < s ⟨0, by omega⟩ ^ R * ∑ k : Fin R, (1 : ℝ) / ((k.1 + 1).factorial : ℝ) :=
      mul_pos (pow_pos (hs _) R) hsum
    linarith

/-- Combined singularity theorem for the original MNN primal KKT matrix when `3 ≤ T` and all
system dimensions are positive. -/
theorem not_isUnit_primalKKTMatrix_mnn {T V Q R T_init R_init : ℕ}
    (hT : 3 ≤ T) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hTi : 1 ≤ T_init) (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (γ : ℝ) (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ) :
    let _ : DecidableEq (MnnRow T V Q R T_init R_init) := Classical.decEq _
    ¬ IsUnit (primalKKTMatrix γ (mnnConstraintMatrix hR hTinit hRinit c s)) ∧
      (primalKKTMatrix γ (mnnConstraintMatrix hR hTinit hRinit c s)).det = 0 := by
  intro _dec
  have hcard : Fintype.card (MnnCol T V R) < Fintype.card (MnnRow T V Q R T_init R_init) := by
    rw [card_mnnCol, card_mnnRow]
    exact mnnConstraintCount_gt_of_ge_three hT hV hQ hR hTi
  exact ⟨not_isUnit_primalKKTMatrix hcard γ _, det_primalKKTMatrix_eq_zero hcard γ _⟩

/-- Concrete non-degenerate `T = 3, V = 1, Q = 1, R = 1, T_init = 1, R_init = 0` witness on
the ODE `y' - y = d` with `s = 1`, jointly exhibiting primal KKT singularity, dual KKT
invertibility (`IsUnit (A'ᵀ * A')` and `IsUnit (dualKKTMatrix γ A')`), and slack-induced
non-bandedness. -/
theorem mnn_original_nonDegenerate_witness (γ : ℝ) (hγ : γ ≠ 0) :
    let c : Fin 3 → Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ _ r ↦ if r.1 = 0 then -1 else 1
    let s : Fin 2 → ℝ := fun _ ↦ 1
    let A' := mnnConstraintMatrix (T := 3) (V := 1) (Q := 1) (R := 1) (T_init := 1)
      (R_init := 0) (by omega) (by omega) (by omega) c s
    let _ : DecidableEq (MnnRow 3 1 1 1 1 0) := Classical.decEq _
    ¬ IsUnit (primalKKTMatrix γ A') ∧ (primalKKTMatrix γ A').det = 0 ∧
      IsUnit (A'ᵀ * A') ∧ IsUnit (dualKKTMatrix γ A') ∧
      ¬ (mnnBlockedMatrix ⟨0, by omega⟩ (A'ᵀ * A')).IsBlockTridiagonal Fin.val := by
  intro c s A' _dec
  have hprimal := not_isUnit_primalKKTMatrix_mnn (T := 3) (V := 1) (Q := 1) (R := 1)
    (T_init := 1) (R_init := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) γ c s
  have hATA : IsUnit (A'ᵀ * A') := by
    have hker : LinearMap.ker (A'ᵀ * A').mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hdot : (A' *ᵥ x) ⬝ᵥ (A' *ᵥ x) = 0 := by
        calc (A' *ᵥ x) ⬝ᵥ (A' *ᵥ x) = ((A' *ᵥ x) ᵥ* A') ⬝ᵥ x := by
              rw [Matrix.dotProduct_mulVec]
          _ = x ⬝ᵥ ((A' *ᵥ x) ᵥ* A') := dotProduct_comm _ _
          _ = x ⬝ᵥ (A'ᵀ *ᵥ (A' *ᵥ x)) := by rw [Matrix.mulVec_transpose]
          _ = x ⬝ᵥ ((A'ᵀ * A') *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hx, dotProduct_zero]
      have hAx : A' *ᵥ x = 0 := by
        ext row
        have hsq : ∑ i, (A' *ᵥ x) i ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
        exact sq_eq_zero_iff.mp (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ ↦ sq_nonneg ((A' *ᵥ x) i)) |>.mp hsq row (Finset.mem_univ row))
      let ε : ℝ := x (Sum.inl ())
      let y : Fin 3 → Fin 1 → Fin 2 → ℝ := fun t v r ↦ x (Sum.inr (t, v, r))
      have hx_eq : x = mnnVec ε y := by ext k; rcases k with ⟨⟩ | ⟨t, v, r⟩ <;> rfl
      rw [hx_eq] at hAx
      have hinit0 : y 0 0 0 = 0 := by
        have h0 := congr_fun hAx (Sum.inr (Sum.inl (0, 0, 0)))
        rwa [mnnConstraintMatrix_mulVec_init] at h0
      have hgov0 : -y 0 0 0 + y 0 0 1 = 0 := by
        have h0 := congr_fun hAx (Sum.inl (0, 0))
        rw [mnnConstraintMatrix_mulVec_gov] at h0; simpa [c, Fin.sum_univ_two] using h0
      have hIci : (Finset.Ici (0 : Fin 2)) = Finset.univ := Finset.Ici_bot
      have hfwd0 : y 1 0 0 - (y 0 0 0 + y 0 0 1) - ε = 0 := by
        have h0 := congr_fun hAx (Sum.inr (Sum.inr (Sum.inl (0, 0, 0))))
        rw [mnnConstraintMatrix_mulVec_fwd] at h0
        simpa [s, mnnForwardError_apply, hIci, Fin.sum_univ_two, Nat.factorial] using h0
      have hbwd0 : y 0 0 0 - (y 1 0 0 - y 1 0 1) - ε = 0 := by
        have h0 := congr_fun hAx (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 0, 0)))))
        rw [mnnConstraintMatrix_mulVec_bwd] at h0
        simpa [s, mnnBackwardError_apply, hIci, Fin.sum_univ_two, Nat.factorial,
          sub_eq_add_neg] using h0
      have hgov1 : -y 1 0 0 + y 1 0 1 = 0 := by
        have h0 := congr_fun hAx (Sum.inl (1, 0))
        rw [mnnConstraintMatrix_mulVec_gov] at h0; simpa [c, Fin.sum_univ_two] using h0
      have hε : ε = 0 := by linarith
      have hy01 : y 0 0 1 = 0 := by linarith
      have hy10 : y 1 0 0 = 0 := by linarith
      have hy11 : y 1 0 1 = 0 := by linarith
      have hfwd1 : y 2 0 0 - (y 1 0 0 + y 1 0 1) - ε = 0 := by
        have h0 := congr_fun hAx (Sum.inr (Sum.inr (Sum.inl (1, 0, 0))))
        rw [mnnConstraintMatrix_mulVec_fwd] at h0
        simpa [s, mnnForwardError_apply, hIci, Fin.sum_univ_two, Nat.factorial] using h0
      have hy20 : y 2 0 0 = 0 := by linarith
      have hgov2 : -y 2 0 0 + y 2 0 1 = 0 := by
        have h0 := congr_fun hAx (Sum.inl (2, 0))
        rw [mnnConstraintMatrix_mulVec_gov] at h0; simpa [c, Fin.sum_univ_two] using h0
      have hy21 : y 2 0 1 = 0 := by linarith
      rw [hx_eq]; ext k
      rcases k with ⟨⟩ | ⟨t, v, r⟩
      · simp [hε]
      · fin_cases t <;> fin_cases v <;> fin_cases r <;> simp [*]
    have hinj : Function.Injective (A'ᵀ * A').mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective (A'ᵀ * A').mulVecLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    let B : Matrix (MnnCol 3 1 1) (MnnCol 3 1 1) ℝ :=
      Matrix.of (fun i j ↦ Classical.choose (hsurj (Pi.single j 1)) i)
    have hAB : (A'ᵀ * A') * B = 1 := by
      ext i j
      have hcol : (A'ᵀ * A') *ᵥ Classical.choose (hsurj (Pi.single j 1)) = Pi.single j 1 :=
        Classical.choose_spec (hsurj (Pi.single j 1))
      have hi := congr_fun hcol i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Pi.single_apply, Matrix.one_apply,
        eq_comm] using hi
    have hBA : B * (A'ᵀ * A') = 1 := by
      ext i j
      have hinj' : (B * (A'ᵀ * A')) *ᵥ Pi.single j 1 = Pi.single j 1 := by
        apply hinj
        dsimp [Matrix.mulVecLin_apply]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc (A'ᵀ * A') B, hAB, Matrix.one_mul]
      have hi := congr_fun hinj' i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hi
    exact ⟨⟨A'ᵀ * A', B, hAB, hBA⟩, rfl⟩
  have hdual := (isUnit_dualKKTMatrix_iff hγ A').mpr hATA
  have hnonband := mnnNormalMatrix_not_isBlockTridiagonal_head (T := 3) (V := 1) (Q := 1)
    (R := 1) (T_init := 1) (R_init := 0) (by omega) (by omega) (by omega) (by omega)
    (by omega) c s (fun _ ↦ by norm_num)
  exact ⟨hprimal.1, hprimal.2, hATA, hdual, hnonband⟩

end Papers.arxiv_2410_06074

end
