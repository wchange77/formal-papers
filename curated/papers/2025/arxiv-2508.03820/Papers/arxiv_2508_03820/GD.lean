/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2508_03820.SmoothDescent

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bernoulli-LoRA-GD: Subproblem Reformulation and Smooth Convergence

Formalizes Section 7 and Appendix C.1 (`\label{sec:Bernoulli-LoRA}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **Subproblem reformulation (`\label{le:smooth_left_right_sketch}`)**: quadratic Left and Right
  sketch subproblem objectives (`leftSketchObj`, `rightSketchObj`), closed-form Moore–Penrose
  minimizers (`leftSketchSol`, `rightSketchSol`), completing-the-square identities via `leftProj`
  and `rightProj`, global optimality (`isMinOn_leftSketchSol`, `isMinOn_rightSketchSol`), unique
  projected step characterization for arbitrary global minimizers (`leftSketch_mul_eq_of_isMinOn`,
  `rightSketch_mul_eq_of_isMinOn`), and equivalence with `bernoulliLoraStep`
  (`smooth_left_right_sketch_eq`).
- **Uniform iterate sampling (`uniformIndexMeasure`)**: uniform discrete measure on
  `Finset.range T` and product-measure integration for the random iterate `\widetilde{W}^T`.
- **Smooth non-convex convergence (`\label{thm:smooth_non_cvx}`)**: inductive `L²` stability
  (`matMemLpTwo_gd_iter`), one-step almost-sure conditional and unconditional descent
  (`gd_condExp_descent_ae_le`, `gd_integral_descent_le`), telescoping bound
  (`smooth_non_cvx_telescope`), average squared gradient norm rate (`smooth_non_cvx_avg`), random
  iterate expectation bound (`smooth_non_cvx`), deterministic initialization specialization
  (`smooth_non_cvx_det`), and subproblem-minimizer corollary (`smooth_non_cvx_subproblem`).
- **Smooth Polyak–Łojasiewicz linear convergence (`\label{thm:smooth_pl}`)**: one-step PL recursion
  (`gd_pl_one_step_le`), unrolled contraction (`smooth_pl`), deterministic initialization
  specialization (`smooth_pl_det`), and subproblem-minimizer corollary (`smooth_pl_subproblem`).

## Source correspondence

Corresponds to Theorem `\label{thm:smooth_non_cvx}`, Lemma `\label{le:smooth_left_right_sketch}`,
and Theorem `\label{thm:smooth_pl}` of `arXiv_p-lora.tex`
(`arXiv:2508.03820v1`, lines 367–374 and 764–1022).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section SubproblemReformulation

open scoped Matrix.Norms.Frobenius

/-- Left-sketch quadratic subproblem objective (`\label{le:smooth_left_right_sketch}`):
`f W + (α / r) * ⟪grad W, B_S * A⟫_ℝ + (α ^ 2 / (2 * γ * r ^ 2)) * ‖B_S * A‖ ^ 2`. -/
def leftSketchObj {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (W : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  f W + (α / (r : ℝ)) * ⟪grad W, B_S * A⟫_ℝ +
    (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B_S * A‖ ^ 2

/-- Definitional formula for `leftSketchObj`. -/
theorem leftSketchObj_def {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (W : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) :
    leftSketchObj f grad α γ r W B_S A =
      f W + (α / (r : ℝ)) * ⟪grad W, B_S * A⟫_ℝ +
        (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B_S * A‖ ^ 2 :=
  rfl

/-- Closed-form minimizer of the Left-sketch quadratic subproblem:
`-((γ * r / α) • ((B_Sᵀ * B_S).pinv * B_Sᵀ * gradW))`. -/
def leftSketchSol {m n : ℕ} (gradW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (B_S : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  -((γ * (r : ℝ) / α) • ((B_Sᵀ * B_S).pinv * B_Sᵀ * gradW))

/-- Definitional formula for `leftSketchSol`. -/
theorem leftSketchSol_def {m n : ℕ} (gradW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (B_S : Matrix (Fin m) (Fin r) ℝ) :
    leftSketchSol gradW α γ r B_S =
      -((γ * (r : ℝ) / α) • ((B_Sᵀ * B_S).pinv * B_Sᵀ * gradW)) :=
  rfl

/-- Right-sketch quadratic subproblem objective (`\label{le:smooth_left_right_sketch}`):
`f W + (α / r) * ⟪grad W, B * A_S⟫_ℝ + (α ^ 2 / (2 * γ * r ^ 2)) * ‖B * A_S‖ ^ 2`. -/
def rightSketchObj {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (W : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  f W + (α / (r : ℝ)) * ⟪grad W, B * A_S⟫_ℝ +
    (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B * A_S‖ ^ 2

/-- Definitional formula for `rightSketchObj`. -/
theorem rightSketchObj_def {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (W : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) :
    rightSketchObj f grad α γ r W A_S B =
      f W + (α / (r : ℝ)) * ⟪grad W, B * A_S⟫_ℝ +
        (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B * A_S‖ ^ 2 :=
  rfl

/-- Closed-form minimizer of the Right-sketch quadratic subproblem:
`-((γ * r / α) • (gradW * A_Sᵀ * (A_S * A_Sᵀ).pinv))`. -/
def rightSketchSol {m n : ℕ} (gradW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (A_S : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  -((γ * (r : ℝ) / α) • (gradW * A_Sᵀ * (A_S * A_Sᵀ).pinv))

/-- Definitional formula for `rightSketchSol`. -/
theorem rightSketchSol_def {m n : ℕ} (gradW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (A_S : Matrix (Fin r) (Fin n) ℝ) :
    rightSketchSol gradW α γ r A_S =
      -((γ * (r : ℝ) / α) • (gradW * A_Sᵀ * (A_S * A_Sᵀ).pinv)) :=
  rfl

private lemma inner_grad_mul_leftProj_eq {m n r : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) :
    ⟪G, B_S * A⟫_ℝ = ⟪B_S * A, leftProj B_S * G⟫_ℝ := by
  have hproj : leftProj B_S * (B_S * A) = B_S * A := by
    rw [← Matrix.mul_assoc, leftProj_mul_eq_self]
  calc
    ⟪G, B_S * A⟫_ℝ = ⟪G, leftProj B_S * (B_S * A)⟫_ℝ := by rw [hproj]
    _ = ⟪leftProj B_S * G, leftProj B_S * (B_S * A)⟫_ℝ :=
      inner_leftProj_mul_eq B_S G (B_S * A)
    _ = ⟪B_S * A, leftProj B_S * G⟫_ℝ := by rw [hproj, real_inner_comm]

private lemma inner_grad_mul_rightProj_eq {m n r : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ)
    (A_S : Matrix (Fin r) (Fin n) ℝ) :
    ⟪G, B * A_S⟫_ℝ = ⟪B * A_S, G * rightProj A_S⟫_ℝ := by
  have hproj : (B * A_S) * rightProj A_S = B * A_S := by
    rw [Matrix.mul_assoc, mul_rightProj_eq_self]
  calc
    ⟪G, B * A_S⟫_ℝ = ⟪G, (B * A_S) * rightProj A_S⟫_ℝ := by rw [hproj]
    _ = ⟪G * rightProj A_S, (B * A_S) * rightProj A_S⟫_ℝ :=
      inner_mul_rightProj_eq A_S G (B * A_S)
    _ = ⟪B * A_S, G * rightProj A_S⟫_ℝ := by rw [hproj, real_inner_comm]

private lemma inner_smul_left_mat {m n : ℕ} (a : ℝ) (U V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪a • U, V⟫_ℝ = a * ⟪U, V⟫_ℝ := by
  rw [← inner_matToEucl, map_smul, real_inner_smul_left, inner_matToEucl]

private lemma inner_smul_right_mat {m n : ℕ} (a : ℝ) (U V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪U, a • V⟫_ℝ = a * ⟪U, V⟫_ℝ := by
  rw [← inner_matToEucl, map_smul, real_inner_smul_right, inner_matToEucl]

/-- Completing-the-square identity for the Left-sketch quadratic subproblem objective. -/
theorem leftSketchObj_eq_complete_sq {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (W : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) (hγ : γ ≠ 0) :
    leftSketchObj f grad α γ r W B_S A =
      f W - (γ / 2) * ‖leftProj B_S * grad W‖ ^ 2 +
        (2 * γ)⁻¹ * ‖(α / (r : ℝ)) • (B_S * A) + γ • (leftProj B_S * grad W)‖ ^ 2 := by
  rw [leftSketchObj_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left_mat, inner_smul_right_mat,
    inner_grad_mul_leftProj_eq]
  by_cases hr0 : (r : ℝ) = 0
  · simp [hr0]; field_simp [hγ]; ring
  · field_simp [hγ, hr0]; ring

/-- Completing-the-square identity for the Right-sketch quadratic subproblem objective. -/
theorem rightSketchObj_eq_complete_sq {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ) (r : ℕ)
    (W : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (hγ : γ ≠ 0) :
    rightSketchObj f grad α γ r W A_S B =
      f W - (γ / 2) * ‖grad W * rightProj A_S‖ ^ 2 +
        (2 * γ)⁻¹ * ‖(α / (r : ℝ)) • (B * A_S) + γ • (grad W * rightProj A_S)‖ ^ 2 := by
  rw [rightSketchObj_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left_mat,
    inner_smul_right_mat, inner_grad_mul_rightProj_eq]
  by_cases hr0 : (r : ℝ) = 0
  · simp [hr0]; field_simp [hγ]; ring
  · field_simp [hγ, hr0]; ring

/-- Left multiplication of `leftSketchSol` by `B_S` yields the scaled projected gradient. -/
theorem mul_leftSketchSol_eq {m n : ℕ} (gradW : Matrix (Fin m) (Fin n) ℝ)
    (α γ : ℝ) (r : ℕ) (B_S : Matrix (Fin m) (Fin r) ℝ) :
    B_S * leftSketchSol gradW α γ r B_S = -((γ * (r : ℝ) / α) • (leftProj B_S * gradW)) := by
  rw [leftSketchSol_def, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← leftProj_def]

/-- Right multiplication of `rightSketchSol` by `A_S` yields the scaled projected gradient. -/
theorem rightSketchSol_mul_eq {m n : ℕ} (gradW : Matrix (Fin m) (Fin n) ℝ)
    (α γ : ℝ) (r : ℕ) (A_S : Matrix (Fin r) (Fin n) ℝ) :
    rightSketchSol gradW α γ r A_S * A_S = -((γ * (r : ℝ) / α) • (gradW * rightProj A_S)) := by
  rw [rightSketchSol_def, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc gradW,
    Matrix.mul_assoc gradW, ← rightProj_def]

/-- Value of `leftSketchObj` at `leftSketchSol`. -/
theorem leftSketchObj_leftSketchSol_eq {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {α γ : ℝ} {r : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : γ ≠ 0) :
    leftSketchObj f grad α γ r W B_S (leftSketchSol (grad W) α γ r B_S) =
      f W - (γ / 2) * ‖leftProj B_S * grad W‖ ^ 2 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hcoef : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr0]
  rw [leftSketchObj_eq_complete_sq f grad α γ r W B_S _ hγ, mul_leftSketchSol_eq, smul_neg,
    smul_smul, hcoef, neg_add_cancel, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Value of `rightSketchObj` at `rightSketchSol`. -/
theorem rightSketchObj_rightSketchSol_eq {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {α γ : ℝ} {r : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : γ ≠ 0) :
    rightSketchObj f grad α γ r W A_S (rightSketchSol (grad W) α γ r A_S) =
      f W - (γ / 2) * ‖grad W * rightProj A_S‖ ^ 2 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hcoef : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr0]
  rw [rightSketchObj_eq_complete_sq f grad α γ r W A_S _ hγ, rightSketchSol_mul_eq, smul_neg,
    smul_smul, hcoef, neg_add_cancel, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Global optimality of `leftSketchSol` for `leftSketchObj` when `α ≠ 0`, `r ≠ 0`, `0 < γ`. -/
theorem isMinOn_leftSketchSol {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {α γ : ℝ} {r : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ) :
    IsMinOn (leftSketchObj f grad α γ r W B_S) Set.univ (leftSketchSol (grad W) α γ r B_S) := by
  rw [isMinOn_univ_iff]
  intro A
  rw [leftSketchObj_leftSketchSol_eq f grad W B_S hα hr hγ.ne',
    leftSketchObj_eq_complete_sq f grad α γ r W B_S A hγ.ne']
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _))

/-- Global optimality of `rightSketchSol` for `rightSketchObj` when `α ≠ 0`, `r ≠ 0`, `0 < γ`. -/
theorem isMinOn_rightSketchSol {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {α γ : ℝ} {r : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ) :
    IsMinOn (rightSketchObj f grad α γ r W A_S) Set.univ
      (rightSketchSol (grad W) α γ r A_S) := by
  rw [isMinOn_univ_iff]
  intro B
  rw [rightSketchObj_rightSketchSol_eq f grad W A_S hα hr hγ.ne',
    rightSketchObj_eq_complete_sq f grad α γ r W A_S B hγ.ne']
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _))

/-- Any global minimizer `Ahat` of `leftSketchObj` satisfies
`B_S * Ahat = -((γ * r / α) • (leftProj B_S * grad W))`. -/
theorem leftSketch_mul_eq_of_isMinOn {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {α γ : ℝ} {r : ℕ} {W : Matrix (Fin m) (Fin n) ℝ} {B_S : Matrix (Fin m) (Fin r) ℝ}
    {Ahat : Matrix (Fin r) (Fin n) ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    (hmin : IsMinOn (leftSketchObj f grad α γ r W B_S) Set.univ Ahat) :
    B_S * Ahat = -((γ * (r : ℝ) / α) • (leftProj B_S * grad W)) := by
  have hle := isMinOn_univ_iff.mp hmin (leftSketchSol (grad W) α γ r B_S)
  rw [leftSketchObj_eq_complete_sq f grad α γ r W B_S Ahat hγ.ne',
    leftSketchObj_leftSketchSol_eq f grad W B_S hα hr hγ.ne'] at hle
  have hsq_le : (2 * γ)⁻¹ *
      ‖(α / (r : ℝ)) • (B_S * Ahat) + γ • (leftProj B_S * grad W)‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero :
      ‖(α / (r : ℝ)) • (B_S * Ahat) + γ • (leftProj B_S * grad W)‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_le (by positivity)) (sq_nonneg _)
  have hvec_zero : (α / (r : ℝ)) • (B_S * Ahat) + γ • (leftProj B_S * grad W) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hsmul_eq : (α / (r : ℝ)) • (B_S * Ahat) = -(γ • (leftProj B_S * grad W)) :=
    eq_neg_of_add_eq_zero_left hvec_zero
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have h1 : ((r : ℝ) / α) * (α / (r : ℝ)) = 1 := by field_simp [hα, hr0]
  have h2 : ((r : ℝ) / α) * γ = γ * (r : ℝ) / α := by ring
  have hcongr := congrArg (((r : ℝ) / α) • ·) hsmul_eq
  simpa only [smul_smul, h1, one_smul, smul_neg, h2] using hcongr

/-- Left-sketch update identity for any global minimizer `Ahat` of `leftSketchObj`
(`\label{le:smooth_left_right_sketch}`). -/
theorem leftSketch_update_eq {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {α γ : ℝ} {r : ℕ} {W : Matrix (Fin m) (Fin n) ℝ} {B_S : Matrix (Fin m) (Fin r) ℝ}
    {Ahat : Matrix (Fin r) (Fin n) ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    (hmin : IsMinOn (leftSketchObj f grad α γ r W B_S) Set.univ Ahat) :
    W + (α / (r : ℝ)) • (B_S * Ahat) = W - γ • (leftProj B_S * grad W) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hcoef : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr0]
  rw [leftSketch_mul_eq_of_isMinOn hα hr hγ hmin, smul_neg, smul_smul, hcoef, ← sub_eq_add_neg]

/-- Left-sketch update identity at the closed-form minimizer `leftSketchSol`. -/
theorem leftSketchSol_update_eq {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {α γ : ℝ} {r : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ) :
    W + (α / (r : ℝ)) • (B_S * leftSketchSol (grad W) α γ r B_S) =
      W - γ • (leftProj B_S * grad W) :=
  leftSketch_update_eq hα hr hγ (isMinOn_leftSketchSol f grad W B_S hα hr hγ)

/-- Any global minimizer `Bhat` of `rightSketchObj` satisfies
`Bhat * A_S = -((γ * r / α) • (grad W * rightProj A_S))`. -/
theorem rightSketch_mul_eq_of_isMinOn {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {α γ : ℝ} {r : ℕ} {W : Matrix (Fin m) (Fin n) ℝ} {A_S : Matrix (Fin r) (Fin n) ℝ}
    {Bhat : Matrix (Fin m) (Fin r) ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    (hmin : IsMinOn (rightSketchObj f grad α γ r W A_S) Set.univ Bhat) :
    Bhat * A_S = -((γ * (r : ℝ) / α) • (grad W * rightProj A_S)) := by
  have hle := isMinOn_univ_iff.mp hmin (rightSketchSol (grad W) α γ r A_S)
  rw [rightSketchObj_eq_complete_sq f grad α γ r W A_S Bhat hγ.ne',
    rightSketchObj_rightSketchSol_eq f grad W A_S hα hr hγ.ne'] at hle
  have hsq_le : (2 * γ)⁻¹ *
      ‖(α / (r : ℝ)) • (Bhat * A_S) + γ • (grad W * rightProj A_S)‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero :
      ‖(α / (r : ℝ)) • (Bhat * A_S) + γ • (grad W * rightProj A_S)‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_le (by positivity)) (sq_nonneg _)
  have hvec_zero : (α / (r : ℝ)) • (Bhat * A_S) + γ • (grad W * rightProj A_S) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hsmul_eq : (α / (r : ℝ)) • (Bhat * A_S) = -(γ • (grad W * rightProj A_S)) :=
    eq_neg_of_add_eq_zero_left hvec_zero
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have h1 : ((r : ℝ) / α) * (α / (r : ℝ)) = 1 := by field_simp [hα, hr0]
  have h2 : ((r : ℝ) / α) * γ = γ * (r : ℝ) / α := by ring
  have hcongr := congrArg (((r : ℝ) / α) • ·) hsmul_eq
  simpa only [smul_smul, h1, one_smul, smul_neg, h2] using hcongr

/-- Right-sketch update identity for any global minimizer `Bhat` of `rightSketchObj`
(`\label{le:smooth_left_right_sketch}`). -/
theorem rightSketch_update_eq {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {α γ : ℝ} {r : ℕ} {W : Matrix (Fin m) (Fin n) ℝ} {A_S : Matrix (Fin r) (Fin n) ℝ}
    {Bhat : Matrix (Fin m) (Fin r) ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    (hmin : IsMinOn (rightSketchObj f grad α γ r W A_S) Set.univ Bhat) :
    W + (α / (r : ℝ)) • (Bhat * A_S) = W - γ • (grad W * rightProj A_S) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hcoef : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr0]
  rw [rightSketch_mul_eq_of_isMinOn hα hr hγ hmin, smul_neg, smul_smul, hcoef, ← sub_eq_add_neg]

/-- Right-sketch update identity at the closed-form minimizer `rightSketchSol`. -/
theorem rightSketchSol_update_eq {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {α γ : ℝ} {r : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ) :
    W + (α / (r : ℝ)) • (rightSketchSol (grad W) α γ r A_S * A_S) =
      W - γ • (grad W * rightProj A_S) :=
  rightSketch_update_eq hα hr hγ (isMinOn_rightSketchSol f grad W A_S hα hr hγ)

/-- Combined reformulation of Left and Right sketch subproblem updates as a projected gradient
step `bernoulliLoraStep` (`\label{le:smooth_left_right_sketch}`). -/
theorem smooth_left_right_sketch_eq {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {α γ : ℝ} {r : ℕ} {W : Matrix (Fin m) (Fin n) ℝ}
    {B_S : Matrix (Fin m) (Fin r) ℝ} {A_S : Matrix (Fin r) (Fin n) ℝ}
    {Ahat : Matrix (Fin r) (Fin n) ℝ} {Bhat : Matrix (Fin m) (Fin r) ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    (hA : IsMinOn (leftSketchObj f grad α γ r W B_S) Set.univ Ahat)
    (hB : IsMinOn (rightSketchObj f grad α γ r W A_S) Set.univ Bhat) (c : Bool) :
    (if c then W + (α / (r : ℝ)) • (B_S * Ahat) else W + (α / (r : ℝ)) • (Bhat * A_S)) =
      bernoulliLoraStep γ W c B_S A_S (grad W) := by
  rw [bernoulliLoraStep_def]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, projEstimator_false]
    exact rightSketch_update_eq hα hr hγ hB
  · simp only [↓reduceIte, projEstimator_true]
    exact leftSketch_update_eq hα hr hγ hA

/-- Closed-form specialization of `smooth_left_right_sketch_eq` at `leftSketchSol` and
`rightSketchSol`. -/
theorem smooth_left_right_sketch_sol_eq {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {α γ : ℝ} {r : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B_S : Matrix (Fin m) (Fin r) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ) (c : Bool) :
    (if c then W + (α / (r : ℝ)) • (B_S * leftSketchSol (grad W) α γ r B_S)
      else W + (α / (r : ℝ)) • (rightSketchSol (grad W) α γ r A_S * A_S)) =
      bernoulliLoraStep γ W c B_S A_S (grad W) :=
  smooth_left_right_sketch_eq hα hr hγ
    (isMinOn_leftSketchSol f grad W B_S hα hr hγ)
    (isMinOn_rightSketchSol f grad W A_S hα hr hγ) c

end SubproblemReformulation

section UniformIterateMeasure

/-- Uniform discrete measure on `Finset.range T` used to select the random iterate
`\widetilde{W}^T`. -/
def uniformIndexMeasure (T : ℕ) : Measure ℕ :=
  Measure.uniformOfFinset (Finset.range T)

/-- Definitional formula for `uniformIndexMeasure`. -/
theorem uniformIndexMeasure_def (T : ℕ) :
    uniformIndexMeasure T = Measure.uniformOfFinset (Finset.range T) :=
  rfl

/-- `uniformIndexMeasure T` is a probability measure whenever `0 < T`. -/
theorem isProbabilityMeasure_uniformIndexMeasure {T : ℕ} (hT : 0 < T) :
    IsProbabilityMeasure (uniformIndexMeasure T) := by
  refine ⟨?_⟩
  rw [uniformIndexMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_range]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hT.ne') (ENNReal.natCast_ne_top T)

/-- `uniformIndexMeasure T` is a finite measure for every `T : ℕ`. -/
instance isFiniteMeasure_uniformIndexMeasure (T : ℕ) :
    IsFiniteMeasure (uniformIndexMeasure T) := by
  refine ⟨?_⟩
  rw [uniformIndexMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_range]
  by_cases hT : T = 0
  · simp [hT]
  · rw [ENNReal.div_self (Nat.cast_ne_zero.mpr hT) (ENNReal.natCast_ne_top T)]
    exact ENNReal.one_lt_top

/-- Every real-valued sequence `g : ℕ → ℝ` is integrable against `uniformIndexMeasure T`. -/
theorem integrable_uniformIndexMeasure (T : ℕ) (g : ℕ → ℝ) :
    Integrable g (uniformIndexMeasure T) := by
  let C : ℝ := ∑ t ∈ Finset.range T, ‖g t‖
  have hcompl : (uniformIndexMeasure T) {t : ℕ | t ∉ Finset.range T} = 0 := by
    rw [uniformIndexMeasure_def, Measure.uniformOfFinset_apply]
    simp [Finset.filter_eq_empty_iff]
  have hae_mem : ∀ᵐ t ∂(uniformIndexMeasure T), t ∈ Finset.range T := by
    rw [ae_iff]
    exact hcompl
  refine Integrable.of_bound (measurable_of_countable g).stronglyMeasurable.aestronglyMeasurable
    C ?_
  filter_upwards [hae_mem] with t ht
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) ht

/-- Expectation against `uniformIndexMeasure T` equals the uniform average over `Finset.range T`. -/
theorem integral_uniformIndexMeasure (T : ℕ) (g : ℕ → ℝ) :
    ∫ t, g t ∂(uniformIndexMeasure T) = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, g t := by
  rw [integral_countable (integrable_uniformIndexMeasure T g)]
  have hterm : ∀ t : ℕ, (uniformIndexMeasure T).real {t} • g t =
      if t ∈ Finset.range T then (T : ℝ)⁻¹ * g t else 0 := fun t ↦ by
    rw [smul_eq_mul, measureReal_def, uniformIndexMeasure_def,
      Measure.uniformOfFinset_apply_singleton]
    split_ifs with ht
    · simp only [Finset.card_range, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · simp
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range T) (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Product-measure integrability for a measurable family `φ : ℕ → Ω → ℝ` whose slices are
integrable. -/
theorem integrable_prod_uniformIndexMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (T : ℕ) {φ : ℕ → Ω → ℝ} (hφ_m : ∀ t, Measurable (φ t))
    (hφ_int : ∀ t, Integrable (φ t) P) :
    Integrable (fun p : ℕ × Ω ↦ φ p.1 p.2) ((uniformIndexMeasure T).prod P) := by
  have hae : AEStronglyMeasurable (fun p : ℕ × Ω ↦ φ p.1 p.2)
      ((uniformIndexMeasure T).prod P) :=
    (measurable_from_prod_countable_right hφ_m).stronglyMeasurable.aestronglyMeasurable
  rw [integrable_prod_iff hae]
  exact ⟨ae_of_all _ hφ_int, integrable_uniformIndexMeasure T _⟩

/-- Product-measure integral against `(uniformIndexMeasure T).prod P` equals the uniform average
of slice expectations over `Finset.range T`. -/
theorem integral_prod_uniformIndexMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (T : ℕ) {φ : ℕ → Ω → ℝ} (hφ_m : ∀ t, Measurable (φ t))
    (hφ_int : ∀ t, Integrable (φ t) P) :
    ∫ p : ℕ × Ω, φ p.1 p.2 ∂((uniformIndexMeasure T).prod P) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, φ t ω ∂P := by
  rw [integral_prod _ (integrable_prod_uniformIndexMeasure T hφ_m hφ_int),
    integral_uniformIndexMeasure]

end UniformIterateMeasure

section BernoulliLoraGD

open scoped Matrix.Norms.Frobenius

private lemma matMinEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

private lemma lambdaMinP_congr {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    {HB₁ HB₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : HB₁.IsHermitian) (hB₂ : HB₂.IsHermitian)
    {HA₁ HA₂ : Matrix (Fin n) (Fin n) ℝ} (hA₁ : HA₁.IsHermitian) (hA₂ : HA₂.IsHermitian)
    (heqB : HB₁ = HB₂) (heqA : HA₁ = HA₂) :
    lambdaMinP p HB₁ hB₁ HA₁ hA₁ = lambdaMinP p HB₂ hB₂ HA₂ hA₂ := by
  rw [lambdaMinP_def, lambdaMinP_def, matMinEig_congr hB₁ hB₂ heqB,
    matMinEig_congr hA₁ hA₂ heqA]

/-- Expected left projection matrix `matIntegral (fun ω ↦ leftProj (B ω)) P` is Hermitian,
positive semidefinite, and `≤ 1`. -/
theorem matIntegral_leftProj_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B) :
    (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian ∧
      (matIntegral (fun ω ↦ leftProj (B ω)) P).PosSemidef ∧
      matIntegral (fun ω ↦ leftProj (B ω)) P ≤ 1 :=
  matIntegral_proj_isHermitian_posSemidef_le_one _ (matIntegrable_leftProj hB)
    (fun ω ↦ leftProj_transpose (B ω)) (fun ω ↦ posSemidef_leftProj (B ω))
    (fun ω ↦ leftProj_le_one (B ω))

/-- Expected right projection matrix `matIntegral (fun ω ↦ rightProj (A ω)) P` is Hermitian,
positive semidefinite, and `≤ 1`. -/
theorem matIntegral_rightProj_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r n : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A) :
    (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian ∧
      (matIntegral (fun ω ↦ rightProj (A ω)) P).PosSemidef ∧
      matIntegral (fun ω ↦ rightProj (A ω)) P ≤ 1 :=
  matIntegral_proj_isHermitian_posSemidef_le_one _ (matIntegrable_rightProj hA)
    (fun ω ↦ rightProj_transpose (A ω)) (fun ω ↦ posSemidef_rightProj (A ω))
    (fun ω ↦ rightProj_le_one (A ω))

/-- Upper bound `lambdaMinP p HbarB hHB HbarA hHA ≤ 1` when `p ∈ [0, 1]`, `HbarB ≤ 1`, and
`HbarA ≤ 1`. -/
theorem lambdaMinP_le_one_of_expected_proj {m n : ℕ} [NeZero m] [NeZero n] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian) (hHB_le : HbarB ≤ 1)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian) (hHA_le : HbarA ≤ 1) :
    lambdaMinP p HbarB hHB HbarA hHA ≤ 1 := by
  have hB1 : matMinEig HbarB hHB ≤ 1 :=
    (matMinEig_le_matMaxEig hHB).trans (matMaxEig_le_one_of_le_one hHB hHB_le)
  have hA1 : matMinEig HbarA hHA ≤ 1 :=
    (matMinEig_le_matMaxEig hHA).trans (matMaxEig_le_one_of_le_one hHA hHA_le)
  rw [lambdaMinP_def]
  have h1 := mul_le_mul_of_nonneg_left hB1 hp0
  have h2 := mul_le_mul_of_nonneg_left hA1 (sub_nonneg.mpr hp1)
  linarith

/-- Inductive `L²` stability for iterates of `Bernoulli-LoRA-GD`. -/
theorem matMemLpTwo_gd_iter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m n r : ℕ} {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} (hW0 : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω))) :
    ∀ t : ℕ, MatMemLpTwo (W t) P := by
  intro t
  induction t with
  | zero => exact hW0
  | succ t ih =>
    have hgrad : MatMemLpTwo (fun ω ↦ grad (W t ω)) P :=
      (integrable_sub_of_hasLipschitzGrad hsmooth hlow ih).2
    have hnext := matMemLpTwo_bernoulliLoraStep γ ih (hc t) (hB t) (hA t) hgrad
    have heq : W (t + 1) =
        fun ω ↦ bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω)) :=
      funext (hstep t)
    rw [heq]
    exact hnext

private lemma step_sq_coeff_nonneg {γ L : ℝ} (hγ : 0 < γ) (hγL : γ * L ≤ 1) :
    0 ≤ 1 / (2 * γ) - L / 2 := by
  rw [sub_nonneg, div_le_div_iff₀ zero_lt_two (mul_pos zero_lt_two hγ)]
  linarith

/-- One-step almost-sure conditional-expectation descent for `Bernoulli-LoRA-GD` when
`0 < γ` and `γ * L ≤ 1`. -/
theorem gd_condExp_descent_ae_le {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {mℱ m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hm : mℱ ≤ m₀) {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : Measurable[mℱ] W) (hW_lp : MatMemLpTwo W P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (c ω, B ω, A ω)) inferInstance) mℱ P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian) :
    P[fun ω ↦ f (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (grad (W ω))) - fStar | mℱ] ≤ᵐ[P]
      fun ω ↦ (f (W ω) - fStar) -
        (γ * lambdaMinP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
          (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA / 2) * ‖grad (W ω)‖ ^ 2 := by
  have hGm : Measurable[mℱ] (fun ω ↦ grad (W ω)) :=
    (measurable_of_hasLipschitzGrad hsmooth).2.comp hWm
  have hG_lp : MatMemLpTwo (fun ω ↦ grad (W ω)) P :=
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow hW_lp).2
  have hce := condExp_bernoulliLora_descent_ae_le hm hsmooth hlow hγ hWm hGm hW_lp hG_lp
    hc hB hA hp0 hp1 hpc hcB hcA hind hHB hHA
  have hnn : 0 ≤ᵐ[P] P[fun ω' ↦
      ‖bernoulliLoraStep γ (W ω') (c ω') (B ω') (A ω') (grad (W ω')) - W ω'‖ ^ 2 | mℱ] :=
    condExp_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
  filter_upwards [hce, hnn] with ω hω1 hω2
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hω1
  have hdrop := mul_nonneg (step_sq_coeff_nonneg hγ hγL) hω2
  linarith

/-- One-step unconditional integral descent for `Bernoulli-LoRA-GD` when `0 < γ` and
`γ * L ≤ 1`. -/
theorem gd_integral_descent_le {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {mℱ m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hm : mℱ ≤ m₀) {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : Measurable[mℱ] W) (hW_lp : MatMemLpTwo W P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (c ω, B ω, A ω)) inferInstance) mℱ P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian) :
    ∫ ω, (f (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (grad (W ω))) - fStar) ∂P ≤
      (∫ ω, (f (W ω) - fStar) ∂P) -
        (γ * lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2) *
          (∫ ω, ‖grad (W ω)‖ ^ 2 ∂P) := by
  have hGm : Measurable[mℱ] (fun ω ↦ grad (W ω)) :=
    (measurable_of_hasLipschitzGrad hsmooth).2.comp hWm
  have hG_lp : MatMemLpTwo (fun ω ↦ grad (W ω)) P :=
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow hW_lp).2
  have hint := integral_bernoulliLora_descent_le hm hsmooth hlow hγ hWm hGm hW_lp hG_lp
    hc hB hA hp0 hp1 hpc hcB hcA hind hHB hHA
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero, add_zero] at hint
  have hsq : 0 ≤
      ∫ ω, ‖bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (grad (W ω)) - W ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [mul_nonneg (step_sq_coeff_nonneg hγ hγL) hsq]

/-- Telescoping descent bound for `Bernoulli-LoRA-GD` over `T` iterations without division
(`\label{thm:smooth_non_cvx}`). -/
theorem smooth_non_cvx_telescope {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω)))
    (T : ℕ) :
    (γ * lambdaMinP p HbarB hHB HbarA hHA / 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
      ∫ ω, (f (W 0 ω) - fStar) ∂P := by
  have hW_lp := matMemLpTwo_gd_iter hsmooth hlow hW0_lp hc hB hA hstep
  have hstep_desc : ∀ t : ℕ,
      (γ * lambdaMinP p HbarB hHB HbarA hHA / 2) * ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
        ∫ ω, (f (W t ω) - fStar) ∂P - ∫ ω, (f (W (t + 1) ω) - fStar) ∂P := fun t ↦ by
    have hd := gd_integral_descent_le (hmℱ t) hsmooth hlow hγ hγL (hWm t) (hW_lp t)
      (hc t) (hB t) (hA t) hp0 hp1 (hpc t) (hcB t) (hcA t) (hind t)
      ((hHB_eq t).symm ▸ hHB) ((hHA_eq t).symm ▸ hHA)
    have hlam := lambdaMinP_congr p ((hHB_eq t).symm ▸ hHB) hHB ((hHA_eq t).symm ▸ hHA) hHA
      (hHB_eq t) (hHA_eq t)
    have hfn : (fun ω ↦ f (W (t + 1) ω) - fStar) =
        fun ω ↦ f (bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω))) - fStar :=
      funext fun ω ↦ by rw [hstep t ω]
    rw [hfn]
    rw [hlam] at hd
    linarith
  have htel : (γ * lambdaMinP p HbarB hHB HbarA hHA / 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
      ∫ ω, (f (W 0 ω) - fStar) ∂P - ∫ ω, (f (W T ω) - fStar) ∂P := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [ih, hstep_desc T]
  have hT_nn : 0 ≤ ∫ ω, (f (W T ω) - fStar) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (W T ω))
  linarith

/-- Uniform-average expected squared gradient bound for `Bernoulli-LoRA-GD`
(`\label{thm:smooth_non_cvx}`). -/
theorem smooth_non_cvx_avg {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω)))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lambdaMinP p HbarB hHB HbarA hHA * T) := by
  have htel := smooth_non_cvx_telescope hmℱ hsmooth hlow hγ hγL hWm hW0_lp hc hB hA
    hp0 hp1 hpc hcB hcA hind hHB hHA hHB_eq hHA_eq hstep T
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [le_div_iff₀ (by positivity)]
  have halg : ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) *
        (γ * lambdaMinP p HbarB hHB HbarA hHA * T) =
      2 * ((γ * lambdaMinP p HbarB hHB HbarA hHA / 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P) := by
    field_simp [hTpos.ne']
  linarith

/-- Smooth non-convex convergence for `Bernoulli-LoRA-GD` (`\label{thm:smooth_non_cvx}`) expressed
as the expectation over the uniformly sampled iterate `\widetilde{W}^T = W^k` with
`k ~ uniformIndexMeasure T`. -/
theorem smooth_non_cvx {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω)))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA) :
    ∫ x : ℕ × Ω, ‖grad (W x.1 x.2)‖ ^ 2 ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lambdaMinP p HbarB hHB HbarA hHA * T) := by
  have hW_lp := matMemLpTwo_gd_iter hsmooth hlow hW0_lp hc hB hA hstep
  have hgrad_m : ∀ t : ℕ, Measurable (fun ω ↦ ‖grad (W t ω)‖ ^ 2) := fun t ↦ by
    have hcomp : (fun ω ↦ ‖grad (W t ω)‖ ^ 2) =
        fun ω ↦ ‖matToEucl m n (grad (W t ω))‖ ^ 2 := by
      funext ω; rw [norm_matToEucl]
    rw [hcomp]
    exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp
      ((measurable_of_hasLipschitzGrad hsmooth).2.comp ((hWm t).mono (hmℱ t) le_rfl)))
  have hgrad_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖grad (W t ω)‖ ^ 2) P := fun t ↦
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow (hW_lp t)).2.integrable_norm_sq
  rw [integral_prod_uniformIndexMeasure T hgrad_m hgrad_int]
  exact smooth_non_cvx_avg hmℱ hsmooth hlow hγ hγL hWm hW0_lp hc hB hA
    hp0 hp1 hpc hcB hcA hind hHB hHA hHB_eq hHA_eq hstep hT hlam

/-- Deterministic initialization specialization of `smooth_non_cvx` (`W 0 ω = W₀`). -/
theorem smooth_non_cvx_det {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : ∀ t, Measurable[mℱ t] (W t))
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hW0 : ∀ ω, W 0 ω = W₀)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω)))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA) :
    ∫ x : ℕ × Ω, ‖grad (W x.1 x.2)‖ ^ 2 ∂((uniformIndexMeasure T).prod P) ≤
      2 * (f W₀ - fStar) / (γ * lambdaMinP p HbarB hHB HbarA hHA * T) := by
  have hW0_eq : W 0 = fun _ ↦ W₀ := funext hW0
  have hW0_lp : MatMemLpTwo (W 0) P := by
    rw [hW0_eq, matMemLpTwo_iff_memLp_matToEucl]
    exact memLp_const _
  have hmain := smooth_non_cvx hmℱ hsmooth hlow hγ hγL hWm hW0_lp hc hB hA
    hp0 hp1 hpc hcB hcA hind hHB hHA hHB_eq hHA_eq hstep hT hlam
  simpa only [hW0_eq, integral_const, probReal_univ, one_smul] using hmain

/-- Subproblem-minimizer form of Theorem `\label{thm:smooth_non_cvx}` connecting Lemma
`\label{le:smooth_left_right_sketch}` directly to `smooth_non_cvx`. -/
theorem smooth_non_cvx_subproblem {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L fStar α γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {Ahat : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} {Bhat : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ}
    (hAhat : ∀ t ω, IsMinOn (leftSketchObj f grad α γ r (W t ω) (B t ω)) Set.univ (Ahat t ω))
    (hBhat : ∀ t ω, IsMinOn (rightSketchObj f grad α γ r (W t ω) (A t ω)) Set.univ (Bhat t ω))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω = if c t ω then W t ω + (α / (r : ℝ)) • (B t ω * Ahat t ω)
      else W t ω + (α / (r : ℝ)) • (Bhat t ω * A t ω))
    {T : ℕ} (hT : 0 < T) (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA) :
    ∫ x : ℕ × Ω, ‖grad (W x.1 x.2)‖ ^ 2 ∂((uniformIndexMeasure T).prod P) ≤
      2 * (∫ ω, (f (W 0 ω) - fStar) ∂P) / (γ * lambdaMinP p HbarB hHB HbarA hHA * T) :=
  smooth_non_cvx hmℱ hsmooth hlow hγ hγL hWm hW0_lp hc hB hA hp0 hp1 hpc hcB hcA hind
    hHB hHA hHB_eq hHA_eq (fun t ω ↦ (hstep t ω).trans
      (smooth_left_right_sketch_eq hα hr hγ (hAhat t ω) (hBhat t ω) (c t ω))) hT hlam

/-- One-step Polyak–Łojasiewicz contraction inequality for `Bernoulli-LoRA-GD`. -/
theorem gd_pl_one_step_le {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {mℱ m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hm : mℱ ≤ m₀) {L μ fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : Measurable[mℱ] W) (hW_lp : MatMemLpTwo W P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (c ω, B ω, A ω)) inferInstance) mℱ P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian) :
    ∫ ω, (f (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (grad (W ω))) - fStar) ∂P ≤
      (1 - γ * μ * lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA) *
        ∫ ω, (f (W ω) - fStar) ∂P := by
  have hdesc := gd_integral_descent_le hm hsmooth hpl.le_apply hγ hγL hWm hW_lp
    hc hB hA hp0 hp1 hpc hcB hcA hind hHB hHA
  have hfg := integrable_sub_of_hasLipschitzGrad hsmooth hpl.le_apply hW_lp
  have hpl_int : 2 * μ * ∫ ω, (f (W ω) - fStar) ∂P ≤ ∫ ω, ‖grad (W ω)‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hfg.1.const_mul _) hfg.2.integrable_norm_sq
      fun ω ↦ hpl.two_mul_sub_le_norm_sq (W ω)
  have hlam_nn : 0 ≤ lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
      (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA :=
    lambdaMinP_nonneg hp0 hp1 (matIntegral_leftProj_props hB).2.1
      (matIntegral_rightProj_props hA).2.1
  have hmul := mul_le_mul_of_nonneg_left hpl_int (by positivity :
    0 ≤ γ * lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
      (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2)
  linarith

/-- Smooth Polyak–Łojasiewicz linear convergence for `Bernoulli-LoRA-GD`
(`\label{thm:smooth_pl}`). -/
theorem smooth_pl {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L μ fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω)))
    (T : ℕ) :
    ∫ ω, (f (W T ω) - fStar) ∂P ≤
      (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ T * ∫ ω, (f (W 0 ω) - fStar) ∂P := by
  by_cases hnc : ∃ W₀, fStar < f W₀
  · have hlam1 : lambdaMinP p HbarB hHB HbarA hHA ≤ 1 := by
      have hB1 : HbarB ≤ 1 := hHB_eq 0 ▸ (matIntegral_leftProj_props (hB 0)).2.2
      have hA1 : HbarA ≤ 1 := hHA_eq 0 ▸ (matIntegral_rightProj_props (hA 0)).2.2
      exact lambdaMinP_le_one_of_expected_proj hp0 hp1 hHB hB1 hHA hA1
    have h1sub : 0 ≤ 1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA :=
      one_sub_step_mu_lam_nonneg hsmooth hpl hγ.le hγL hlam1 hnc
    have hW_lp := matMemLpTwo_gd_iter hsmooth hpl.le_apply hW0_lp hc hB hA hstep
    induction T with
    | zero => simp
    | succ t ih =>
      have h1 := gd_pl_one_step_le (hmℱ t) hsmooth hpl hγ hγL (hWm t) (hW_lp t)
        (hc t) (hB t) (hA t) hp0 hp1 (hpc t) (hcB t) (hcA t) (hind t)
        ((hHB_eq t).symm ▸ hHB) ((hHA_eq t).symm ▸ hHA)
      have hlam := lambdaMinP_congr p ((hHB_eq t).symm ▸ hHB) hHB ((hHA_eq t).symm ▸ hHA) hHA
        (hHB_eq t) (hHA_eq t)
      have hfn : (fun ω ↦ f (W (t + 1) ω) - fStar) =
          fun ω ↦ f (bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω))) -
            fStar :=
        funext fun ω ↦ by rw [hstep t ω]
      rw [hfn]
      rw [hlam] at h1
      calc
        ∫ ω, (f (bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω))) - fStar)
            ∂P
            ≤ (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) * ∫ ω, (f (W t ω) - fStar) ∂P :=
          h1
        _ ≤ (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) *
              ((1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ t *
                ∫ ω, (f (W 0 ω) - fStar) ∂P) :=
          mul_le_mul_of_nonneg_left ih h1sub
        _ = (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ (t + 1) *
              ∫ ω, (f (W 0 ω) - fStar) ∂P := by
          rw [pow_succ']; ring
  · have hconst : ∀ W₀, f W₀ = fStar := fun W₀ ↦
      le_antisymm (not_lt.mp fun hlt ↦ hnc ⟨W₀, hlt⟩) (hpl.le_apply W₀)
    simp [hconst]

/-- Deterministic initialization specialization of `smooth_pl` (`W 0 ω = W₀`). -/
theorem smooth_pl_det {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L μ fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : ∀ t, Measurable[mℱ t] (W t))
    {W₀ : Matrix (Fin m) (Fin n) ℝ} (hW0 : ∀ ω, W 0 ω = W₀)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω =
      bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (grad (W t ω)))
    (T : ℕ) :
    ∫ ω, (f (W T ω) - fStar) ∂P ≤
      (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ T * (f W₀ - fStar) := by
  have hW0_eq : W 0 = fun _ ↦ W₀ := funext hW0
  have hW0_lp : MatMemLpTwo (W 0) P := by
    rw [hW0_eq, matMemLpTwo_iff_memLp_matToEucl]
    exact memLp_const _
  have hmain := smooth_pl hmℱ hsmooth hpl hγ hγL hWm hW0_lp hc hB hA
    hp0 hp1 hpc hcB hcA hind hHB hHA hHB_eq hHA_eq hstep T
  simpa only [hW0_eq, integral_const, probReal_univ, one_smul] using hmain

/-- Subproblem-minimizer form of Theorem `\label{thm:smooth_pl}` connecting Lemma
`\label{le:smooth_left_right_sketch}` directly to `smooth_pl`. -/
theorem smooth_pl_subproblem {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ : ℕ → MeasurableSpace Ω} (hmℱ : ∀ t, mℱ t ≤ m₀)
    {L μ fStar α γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad)
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hW0_lp : MatMemLpTwo (W 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    {Ahat : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} {Bhat : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ}
    (hAhat : ∀ t ω, IsMinOn (leftSketchObj f grad α γ r (W t ω) (B t ω)) Set.univ (Ahat t ω))
    (hBhat : ∀ t ω, IsMinOn (rightSketchObj f grad α γ r (W t ω) (A t ω)) Set.univ (Bhat t ω))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hstep : ∀ t ω, W (t + 1) ω = if c t ω then W t ω + (α / (r : ℝ)) • (B t ω * Ahat t ω)
      else W t ω + (α / (r : ℝ)) • (Bhat t ω * A t ω))
    (T : ℕ) :
    ∫ ω, (f (W T ω) - fStar) ∂P ≤
      (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ T * ∫ ω, (f (W 0 ω) - fStar) ∂P :=
  smooth_pl hmℱ hsmooth hpl hγ hγL hWm hW0_lp hc hB hA hp0 hp1 hpc hcB hcA hind
    hHB hHA hHB_eq hHA_eq (fun t ω ↦ (hstep t ω).trans
      (smooth_left_right_sketch_eq hα hr hγ (hAhat t ω) (hBhat t ω) (c t ω))) T

end BernoulliLoraGD

end Papers.arxiv_2508_03820
