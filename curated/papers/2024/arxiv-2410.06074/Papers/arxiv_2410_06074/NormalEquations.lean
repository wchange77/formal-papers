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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2410_06074.BlockTridiagSolver
public import Papers.arxiv_2410_06074.LinearSystem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_06074.ComplexityAnalysis

/-!
# Block-Tridiagonal Normal Equations, Positive Definiteness, and Least-Squares Optimality

Formalization of the weighted normal-equation assembly (`Appendix A.2`), positive
semidefiniteness and positive definiteness of the normal matrix `Aᵀ W A` and block-tridiagonal
matrix `M`, closed-form and variational weighted least-squares optimality (`Section 3.1`,
`eq:least_squares`), and integration with `solverForwardPass` (`Algorithm 1`) under standard
Lean axioms (`arXiv:2410.06074v1`):

1. **Block-tridiagonal normal-equation assembly (`Aᵀ W A = M` and `Aᵀ W b = β`)**:
   `smnnNormalMatrix_submatrix_eq_blockTridiag`, `smnnNormalMatrix_isBlockTridiagonal`,
   `smnnNormalMatrix_eq_zero_on_offBand`, and `smnnNormalRhs_comp_symm_eq_smnnBetaVec`.
2. **Positive semidefiniteness, positive definiteness, and weighted least squares**:
   `smnnNormalMatrix_posSemidef`, `smnnBlockTridiag_posSemidef`, `smnnNormalMatrix_posDef`,
   `smnnBlockTridiag_posDef`, `smnnSolve`, `smnnSolve_normal_mulVec`, `smnnSolve_eq_inv_mulVec`,
   `smnnSolve_isLeastSquaresSol`, and `smnnSolve_minimizes_weighted_residual`.
3. **Non-degenerate ODE witness**:
   `smnnLinearOde_fin_two_witness` instantiating
   `T = 2, V = 1, R = 1, Q = 1, T_init = 1, R_init = 0` for `y' - y = 0, y(0) = 1`.

## Main declarations

* `smnnNormalMatrix_submatrix_eq_blockTridiag`, `smnnNormalMatrix_isBlockTridiagonal`,
  `smnnNormalMatrix_eq_zero_on_offBand`, `smnnNormalRhs_comp_symm_eq_smnnBetaVec`.
* `smnnNormalMatrix_posSemidef`, `smnnBlockTridiag_posSemidef`, `smnnNormalMatrix_posDef`,
  `smnnBlockTridiag_posDef`.
* `smnnSolve`, `smnnSolve_def`, `smnnSolve_normal_mulVec`, `smnnSolve_eq_inv_mulVec`,
  `smnnSolve_isLeastSquaresSol`, `smnnSolve_minimizes_weighted_residual`.
* `smnnLinearOde_fin_two_witness`.

## Source correspondence

Corresponds to `arXiv:2410.06074v1` (`main.tex`), Section 3.1
(`\\label{sec:method:linear_system}`, `\\label{eq:least_squares}`) and Appendix A.2
(`\\label{appendix:compute_m_and_beta}`, `\\label{eq:m_partition}`):
* `\\label{appendix:compute_m_and_beta}`, `\\label{eq:m_partition}`:
  `smnnNormalMatrix_submatrix_eq_blockTridiag`, `smnnNormalRhs_comp_symm_eq_smnnBetaVec`.
* `\\label{eq:least_squares}`: `smnnSolve`, `smnnSolve_normal_mulVec`, `smnnSolve_eq_inv_mulVec`,
  `smnnSolve_isLeastSquaresSol`, `smnnSolve_minimizes_weighted_residual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Matrix
open scoped Matrix

/-! ### 1. Block-Tridiagonal Assembly Proofs (`Aᵀ W A = M` and `Aᵀ W b = β`) -/

section BlockAssembly

section AssemblyProofs

private noncomputable def tayCoeff (a : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then a ^ (j - i) / ((j - i).factorial : ℝ) else 0

private lemma factorialUpperMat_mul_diag (R : ℕ) (a : ℝ) (i j : Fin (R + 1)) :
    (factorialUpperMat R * Matrix.diagonal fun k : Fin (R + 1) ↦ a ^ k.1) i j =
      if i.1 ≤ j.1 then a ^ j.1 / ((j.1 - i.1).factorial : ℝ) else 0 := by
  simp only [Matrix.mul_apply, factorialUpperMat_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp [div_eq_mul_inv, mul_comm]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma diag_gram_factorial_apply (R : ℕ) (a : ℝ) (r r' : Fin (R + 1)) :
    ((Matrix.diagonal fun k : Fin (R + 1) ↦ a ^ k.1)ᵀ * (factorialUpperMat R)ᵀ *
        factorialUpperMat R * (Matrix.diagonal fun k : Fin (R + 1) ↦ a ^ k.1)) r r' =
      ∑ k : Fin (R + 1), a ^ (2 * k.1) * tayCoeff a k.1 r.1 * tayCoeff a k.1 r'.1 := by
  have hassoc :
      (Matrix.diagonal fun k : Fin (R + 1) ↦ a ^ k.1)ᵀ * (factorialUpperMat R)ᵀ *
          factorialUpperMat R * (Matrix.diagonal fun k : Fin (R + 1) ↦ a ^ k.1) =
        (factorialUpperMat R * Matrix.diagonal fun k : Fin (R + 1) ↦ a ^ k.1)ᵀ *
          (factorialUpperMat R * Matrix.diagonal fun k : Fin (R + 1) ↦ a ^ k.1) := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [transpose_apply, factorialUpperMat_mul_diag, tayCoeff]
  by_cases hkr : k.1 ≤ r.1 <;> by_cases hkr' : k.1 ≤ r'.1
  · simp only [hkr, hkr', ↓reduceIte]
    have hr : r.1 = k.1 + (r.1 - k.1) := (Nat.add_sub_of_le hkr).symm
    have hr' : r'.1 = k.1 + (r'.1 - k.1) := (Nat.add_sub_of_le hkr').symm
    conv_lhs => rw [hr, hr']
    simp only [Nat.add_sub_cancel_left, pow_add, two_mul]; ring
  · simp only [hkr, hkr', ↓reduceIte, mul_zero]
  · simp only [hkr, hkr', ↓reduceIte, mul_zero, zero_mul]
  · simp only [hkr, hkr', ↓reduceIte, mul_zero]

private lemma smoothOffDiagBlock_apply (R : ℕ) (s_t : ℝ) (r r' : Fin (R + 1)) :
    smoothOffDiagBlock R s_t r r' =
      -(s_t ^ (2 * r.1) * tayCoeff s_t r.1 r'.1) -
        (-s_t) ^ (2 * r'.1) * tayCoeff (-s_t) r'.1 r.1 := by
  have hassoc : smoothOffDiagBlock R s_t =
      -((stepDiagPos R s_t)ᵀ * (factorialUpperMat R * stepDiagPos R s_t)) -
        (factorialUpperMat R * stepDiagNeg R s_t)ᵀ * stepDiagNeg R s_t := by
    rw [smoothOffDiagBlock_def, Matrix.mul_assoc, Matrix.transpose_mul]
  rw [hassoc, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [stepDiagPos_def, stepDiagNeg_def, factorialUpperMat_mul_diag,
    Matrix.diagonal_apply, transpose_apply, tayCoeff]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      by_cases hrr' : r.1 ≤ r'.1
      · simp only [hrr', ↓reduceIte]
        have hr' : r'.1 = r.1 + (r'.1 - r.1) := (Nat.add_sub_of_le hrr').symm
        conv_lhs => rw [hr']
        simp only [Nat.add_sub_cancel_left, pow_add, two_mul]; ring
      · simp only [hrr', ↓reduceIte, mul_zero]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single r']
    · simp only [↓reduceIte]
      by_cases hr'r : r'.1 ≤ r.1
      · simp only [hr'r, ↓reduceIte]
        have hr : r.1 = r'.1 + (r.1 - r'.1) := (Nat.add_sub_of_le hr'r).symm
        conv_lhs => rw [hr]
        simp only [Nat.add_sub_cancel_left, pow_add, two_mul]; ring
      · simp only [hr'r, ↓reduceIte, mul_zero, zero_mul]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def sfCoeff {R : ℕ} (s_t : ℝ) (t₁ : ℕ) (r₁ r : Fin (R + 1)) (t : ℕ) : ℝ :=
  if t = t₁ ∧ r₁ ≤ r then tayCoeff s_t r₁.1 r.1
  else if t = t₁ + 1 ∧ r = r₁ then -1 else 0

private noncomputable def sbCoeff {R : ℕ} (s_t : ℝ) (t₁ : ℕ) (r₁ r : Fin (R + 1)) (t : ℕ) : ℝ :=
  if t = t₁ ∧ r = r₁ then -1
  else if t = t₁ + 1 ∧ r₁ ≤ r then tayCoeff (-s_t) r₁.1 r.1 else 0

private lemma sf_step_diag0 (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 * sfCoeff s_t t₁ r₁ r t₁ * sfCoeff s_t t₁ r₁ r' t₁) =
    w_smooth ^ 2 * ((stepDiagPos R s_t)ᵀ * (factorialUpperMat R)ᵀ *
      factorialUpperMat R * stepDiagPos R s_t) r r' := by
  have hne : t₁ ≠ t₁ + 1 := by omega
  simp only [sfCoeff, true_and, hne, false_and, ↓reduceIte, stepDiagPos_def,
    diag_gram_factorial_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  by_cases hr1 : r₁ ≤ r <;> by_cases hr1' : r₁ ≤ r'
  · have h1 : r₁.1 ≤ r.1 := hr1
    have h2 : r₁.1 ≤ r'.1 := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, ↓reduceIte]; ring
  · have h1 : r₁.1 ≤ r.1 := hr1
    have h2 : ¬(r₁.1 ≤ r'.1) := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, ↓reduceIte, mul_zero]
  · have h1 : ¬(r₁.1 ≤ r.1) := hr1
    have h2 : r₁.1 ≤ r'.1 := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, ↓reduceIte, mul_zero, zero_mul]
  · have h1 : ¬(r₁.1 ≤ r.1) := hr1
    have h2 : ¬(r₁.1 ≤ r'.1) := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, ↓reduceIte, mul_zero]

private lemma sf_step_diag1 (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 *
        sfCoeff s_t t₁ r₁ r (t₁ + 1) * sfCoeff s_t t₁ r₁ r' (t₁ + 1)) =
    w_smooth ^ 2 * stepDiagSq R s_t r r' := by
  have hne : t₁ + 1 ≠ t₁ := by omega
  simp only [sfCoeff, hne, false_and, ↓reduceIte, true_and, stepDiagSq_apply]
  by_cases hrr' : r = r'
  · subst hrr'; rw [Finset.sum_eq_single r]
    · simp; ring
    · intro r₁ _ hr₁; simp [hr₁.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_eq_right hrr', mul_zero]
    refine Finset.sum_eq_zero fun (r₁ : Fin (R + 1)) _ ↦ ?_
    by_cases hr : r = r₁
    · subst hr; simp [Ne.symm hrr']
    · simp [hr]

private lemma sf_step_sub (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 *
        sfCoeff s_t t₁ r₁ r (t₁ + 1) * sfCoeff s_t t₁ r₁ r' t₁) =
    w_smooth ^ 2 * -(s_t ^ (2 * r.1) * tayCoeff s_t r.1 r'.1) := by
  have hne : t₁ + 1 ≠ t₁ := by omega
  have hne0 : t₁ ≠ t₁ + 1 := by omega
  simp only [sfCoeff, hne, hne0, false_and, ↓reduceIte, true_and]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    by_cases hrr' : r ≤ r'
    · have h1 : r.1 ≤ r'.1 := hrr'
      simp only [tayCoeff, hrr', h1, ↓reduceIte]; ring
    · have h1 : ¬(r.1 ≤ r'.1) := hrr'
      simp only [tayCoeff, hrr', h1, ↓reduceIte, mul_zero, neg_zero]
  · intro r₁ _ hr₁; simp [hr₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sf_step_sup (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 *
        sfCoeff s_t t₁ r₁ r t₁ * sfCoeff s_t t₁ r₁ r' (t₁ + 1)) =
    w_smooth ^ 2 * -(s_t ^ (2 * r'.1) * tayCoeff s_t r'.1 r.1) := by
  have hne : t₁ + 1 ≠ t₁ := by omega
  have hne0 : t₁ ≠ t₁ + 1 := by omega
  simp only [sfCoeff, hne, hne0, false_and, ↓reduceIte, true_and]
  rw [Finset.sum_eq_single r']
  · simp only [↓reduceIte]
    by_cases hr'r : r' ≤ r
    · have h1 : r'.1 ≤ r.1 := hr'r
      simp only [tayCoeff, hr'r, h1, ↓reduceIte]; ring
    · have h1 : ¬(r'.1 ≤ r.1) := hr'r
      simp only [tayCoeff, hr'r, h1, ↓reduceIte, mul_zero, zero_mul, neg_zero]
  · intro r₁ _ hr₁; simp [hr₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sb_step_diag0 (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 * sbCoeff s_t t₁ r₁ r t₁ * sbCoeff s_t t₁ r₁ r' t₁) =
    w_smooth ^ 2 * stepDiagSq R s_t r r' := by
  have hne : t₁ ≠ t₁ + 1 := by omega
  simp only [sbCoeff, true_and, hne, false_and, ↓reduceIte, stepDiagSq_apply]
  by_cases hrr' : r = r'
  · subst hrr'; rw [Finset.sum_eq_single r]
    · simp; ring
    · intro r₁ _ hr₁; simp [hr₁.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_eq_right hrr', mul_zero]
    refine Finset.sum_eq_zero fun (r₁ : Fin (R + 1)) _ ↦ ?_
    by_cases hr : r = r₁
    · subst hr; simp [Ne.symm hrr']
    · simp [hr]

private lemma sb_step_diag1 (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 *
        sbCoeff s_t t₁ r₁ r (t₁ + 1) * sbCoeff s_t t₁ r₁ r' (t₁ + 1)) =
    w_smooth ^ 2 * ((stepDiagNeg R s_t)ᵀ * (factorialUpperMat R)ᵀ *
      factorialUpperMat R * stepDiagNeg R s_t) r r' := by
  have hne : t₁ + 1 ≠ t₁ := by omega
  simp only [sbCoeff, hne, false_and, ↓reduceIte, true_and, stepDiagNeg_def,
    diag_gram_factorial_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  have hsq : (-s_t) ^ (2 * r₁.1) = s_t ^ (2 * r₁.1) := by rw [pow_mul, neg_sq, ← pow_mul]
  by_cases hr1 : r₁ ≤ r <;> by_cases hr1' : r₁ ≤ r'
  · have h1 : r₁.1 ≤ r.1 := hr1
    have h2 : r₁.1 ≤ r'.1 := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, hsq, ↓reduceIte]; ring
  · have h1 : r₁.1 ≤ r.1 := hr1
    have h2 : ¬(r₁.1 ≤ r'.1) := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, ↓reduceIte, mul_zero]
  · have h1 : ¬(r₁.1 ≤ r.1) := hr1
    have h2 : r₁.1 ≤ r'.1 := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, ↓reduceIte, mul_zero, zero_mul]
  · have h1 : ¬(r₁.1 ≤ r.1) := hr1
    have h2 : ¬(r₁.1 ≤ r'.1) := hr1'
    simp only [tayCoeff, hr1, hr1', h1, h2, ↓reduceIte, mul_zero]

private lemma sb_step_sub (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 *
        sbCoeff s_t t₁ r₁ r (t₁ + 1) * sbCoeff s_t t₁ r₁ r' t₁) =
    w_smooth ^ 2 * -((-s_t) ^ (2 * r'.1) * tayCoeff (-s_t) r'.1 r.1) := by
  have hne : t₁ + 1 ≠ t₁ := by omega
  have hne0 : t₁ ≠ t₁ + 1 := by omega
  simp only [sbCoeff, hne, hne0, false_and, ↓reduceIte, true_and]
  rw [Finset.sum_eq_single r']
  · simp only [↓reduceIte]
    have hsq : (-s_t) ^ (2 * r'.1) = s_t ^ (2 * r'.1) := by rw [pow_mul, neg_sq, ← pow_mul]
    by_cases hr'r : r' ≤ r
    · have h1 : r'.1 ≤ r.1 := hr'r
      simp only [tayCoeff, hr'r, h1, hsq, ↓reduceIte]; ring
    · have h1 : ¬(r'.1 ≤ r.1) := hr'r
      simp only [tayCoeff, hr'r, h1, ↓reduceIte, mul_zero, zero_mul, neg_zero]
  · intro r₁ _ hr₁; simp [hr₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sb_step_sup (R : ℕ) (w_smooth s_t : ℝ) (t₁ : ℕ) (r r' : Fin (R + 1)) :
    (∑ r₁ : Fin (R + 1),
      (w_smooth * s_t ^ r₁.1) ^ 2 *
        sbCoeff s_t t₁ r₁ r t₁ * sbCoeff s_t t₁ r₁ r' (t₁ + 1)) =
    w_smooth ^ 2 * -((-s_t) ^ (2 * r.1) * tayCoeff (-s_t) r.1 r'.1) := by
  have hne : t₁ + 1 ≠ t₁ := by omega
  have hne0 : t₁ ≠ t₁ + 1 := by omega
  simp only [sbCoeff, hne, hne0, false_and, ↓reduceIte, true_and]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    have hsq : (-s_t) ^ (2 * r.1) = s_t ^ (2 * r.1) := by rw [pow_mul, neg_sq, ← pow_mul]
    by_cases hrr' : r ≤ r'
    · have h1 : r.1 ≤ r'.1 := hrr'
      simp only [tayCoeff, hrr', h1, hsq, ↓reduceIte]; ring
    · have h1 : ¬(r.1 ≤ r'.1) := hrr'
      simp only [tayCoeff, hrr', h1, ↓reduceIte, mul_zero, neg_zero]
  · intro r₁ _ hr₁; simp [hr₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_fin_sub_one_eq {T : ℕ} (t : Fin T) (f g : Fin (T - 1) → ℝ) :
    (∑ t₁ : Fin (T - 1),
      ((if t.1 = t₁.1 then f t₁ else 0) + (if t.1 = t₁.1 + 1 then g t₁ else 0))) =
      (if ht : t.1 + 1 < T then f ⟨t.1, by omega⟩ else 0) +
      (if ht0 : 0 < t.1 then g ⟨t.1 - 1, by omega⟩ else 0) := by
  rw [Finset.sum_add_distrib]
  congr 1
  · split_ifs with ht
    · rw [Finset.sum_eq_single (⟨t.1, by omega⟩ : Fin (T - 1))]
      · simp
      · intro (t₁ : Fin (T - 1)) _ ht₁
        have hne : t.1 ≠ t₁.1 := fun h ↦ ht₁ (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun (t₁ : Fin (T - 1)) _ ↦ by simp [show t.1 ≠ t₁.1 by omega]
  · split_ifs with ht0
    · rw [Finset.sum_eq_single (⟨t.1 - 1, by omega⟩ : Fin (T - 1))]
      · dsimp only; split_ifs <;> first | rfl | omega
      · intro (t₁ : Fin (T - 1)) _ ht₁
        have hne : t.1 ≠ t₁.1 + 1 := fun h ↦ ht₁ (Fin.ext (show t₁.1 = t.1 - 1 by omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun (t₁ : Fin (T - 1)) _ ↦ by simp [show t.1 ≠ t₁.1 + 1 by omega]

private lemma smnnNormalMatrix_entry_eq {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (t t' : Fin T) (v v' : Fin V) (r r' : Fin (R + 1)) :
    ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s) (t, (v, r)) (t', (v', r')) =
      blockTridiag
        (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
        (smnnNBlock V s w_smooth)
        (t, finProdFinEquiv (v, r)) (t', finProdFinEquiv (v', r')) := by
  have hL : ((smnnA T_init R_init c s)ᵀ *
      smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
      smnnA T_init R_init c s) (t, (v, r)) (t', (v', r')) =
      ∑ row : SmnnRow T V Q R T_init R_init,
        smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row *
          smnnA T_init R_init c s row (t, (v, r)) *
          smnnA T_init R_init c s row (t', (v', r')) := by
    classical
    simp only [Matrix.mul_apply, smnnW_def, Matrix.diagonal_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    rw [Finset.sum_eq_single row]
    · simp only [↓reduceIte]; ring
    · intro row' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hgov : ∑ t₁ : Fin T, ∑ q : Fin Q,
      smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth (Sum.inl (t₁, q)) *
      smnnA T_init R_init c s (Sum.inl (t₁, q)) (t, (v, r)) *
      smnnA T_init R_init c s (Sum.inl (t₁, q)) (t', (v', r')) =
      if t = t' then w_gov ^ 2 * ((blockC (c t))ᵀ * blockC (c t))
        (finProdFinEquiv (v, r)) (finProdFinEquiv (v', r')) else 0 := by
    simp only [smnnWeightVec_apply_gov, smnnA_apply_gov]
    by_cases htt' : t = t'
    · subst htt'
      simp only [↓reduceIte, Matrix.mul_apply, transpose_apply, blockC_apply_finProdFinEquiv]
      rw [Finset.sum_eq_single t]
      · simp [Finset.mul_sum, mul_assoc]
      · intro t₁ _ ht₁
        have hne : t₁ ≠ t := ht₁
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [htt', ↓reduceIte]
      refine Finset.sum_eq_zero fun t₁ _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases ht1 : t₁ = t
      · subst ht1; simp [htt']
      · simp [ht1]
  have hinit : ∑ t_i : Fin T_init, ∑ v_i : Fin V, ∑ r_i : Fin (R_init + 1),
      smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth
        (Sum.inr (Sum.inl (t_i, (v_i, r_i)))) *
      smnnA T_init R_init c s (Sum.inr (Sum.inl (t_i, (v_i, r_i)))) (t, (v, r)) *
      smnnA T_init R_init c s (Sum.inr (Sum.inl (t_i, (v_i, r_i)))) (t', (v', r')) =
      if t = t' then w_init ^ 2 * blockU V R T_init R_init t.1
        (finProdFinEquiv (v, r)) (finProdFinEquiv (v', r')) else 0 := by
    classical
    simp only [smnnWeightVec_apply_init, smnnA_apply_init, blockU_apply_finProdFinEquiv]
    by_cases htt' : t = t'
    · subst htt'
      simp only [↓reduceIte]
      by_cases ht : t.1 < T_init
      · rw [Finset.sum_eq_single (⟨t.1, ht⟩ : Fin T_init)]
        · rw [Finset.sum_eq_single v]
          · by_cases hr : r.1 ≤ R_init
            · rw [Finset.sum_eq_single (⟨r.1, Nat.lt_succ_of_le hr⟩ : Fin (R_init + 1))]
              · by_cases hvv' : v = v'
                · subst hvv'
                  by_cases hrr' : r = r'
                  · subst hrr'; simp [ht, hr]
                  · have hne : r'.1 ≠ r.1 := fun h ↦ hrr' (Fin.ext h.symm)
                    simp [ht, hr, hrr', hne]
                · simp [ht, hr, hvv', Ne.symm hvv']
              · intro r_i _ hr_i
                have hne : r.1 ≠ r_i.1 := fun h ↦ hr_i (Fin.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [ht, hr, false_and, and_false, ↓reduceIte, mul_zero]
              refine Finset.sum_eq_zero fun r_i _ ↦ ?_
              have hne : r.1 ≠ r_i.1 := by omega
              simp [hne]
          · intro v_i _ hv_i; simp [hv_i.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro t_i _ ht_i
          have hne : t.1 ≠ t_i.1 := fun h ↦ ht_i (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ht, false_and, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun t_i _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ ?_
        have hne : t.1 ≠ t_i.1 := by omega
        simp [hne]
    · simp only [htt', ↓reduceIte]
      refine Finset.sum_eq_zero fun t_i _ ↦ Finset.sum_eq_zero fun v_i _ ↦
        Finset.sum_eq_zero fun r_i _ ↦ ?_
      by_cases h1 : t.1 = t_i.1 ∧ v = v_i ∧ r.1 = r_i.1
      · have h2 : ¬(t'.1 = t_i.1 ∧ v' = v_i ∧ r'.1 = r_i.1) := fun c ↦
          htt' (Fin.ext (h1.1.trans c.1.symm))
        simp [h1, h2]
      · simp [h1]
  have hsmooth :
      (∑ t₁ : Fin (T - 1), ∑ v₁ : Fin V, ∑ r₁ : Fin (R + 1),
        smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth
          (Sum.inr (Sum.inr (Sum.inl (t₁, (v₁, r₁))))) *
        smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inl (t₁, (v₁, r₁))))) (t, (v, r)) *
        smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inl (t₁, (v₁, r₁))))) (t', (v', r'))) +
      (∑ t₁ : Fin (T - 1), ∑ v₁ : Fin V, ∑ r₁ : Fin (R + 1),
        smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth
          (Sum.inr (Sum.inr (Sum.inr (t₁, (v₁, r₁))))) *
        smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inr (t₁, (v₁, r₁))))) (t, (v, r)) *
        smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inr (t₁, (v₁, r₁))))) (t', (v', r'))) =
      if t = t' then w_smooth ^ 2 * smoothBlockDiag T V R s t
        (finProdFinEquiv (v, r)) (finProdFinEquiv (v', r'))
      else if h₁ : t.1 = t'.1 + 1 then
        w_smooth ^ 2 * blockRepeatDiag V R (smoothOffDiagBlock R (s ⟨t'.1, by omega⟩))
          (finProdFinEquiv (v, r)) (finProdFinEquiv (v', r'))
      else if h₂ : t'.1 = t.1 + 1 then
        w_smooth ^ 2 * blockRepeatDiag V R (smoothOffDiagBlock R (s ⟨t.1, by omega⟩))
          (finProdFinEquiv (v', r')) (finProdFinEquiv (v, r))
      else 0 := by
    by_cases hvv' : v = v'
    · subst hvv'
      simp only [smnnWeightVec_apply_sf, smnnWeightVec_apply_sb, smnnA_apply_sf, smnnA_apply_sb]
      have hsf_v : ∀ t₁ : Fin (T - 1), (∑ v₁ : Fin V, ∑ r₁ : Fin (R + 1),
          (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
          (if t.1 = t₁.1 ∧ v = v₁ ∧ r₁ ≤ r then
            (s t₁) ^ (r.1 - r₁.1) / ((r.1 - r₁.1).factorial : ℝ)
          else if t.1 = t₁.1 + 1 ∧ v = v₁ ∧ r = r₁ then -1 else 0) *
          (if t'.1 = t₁.1 ∧ v = v₁ ∧ r₁ ≤ r' then
            (s t₁) ^ (r'.1 - r₁.1) / ((r'.1 - r₁.1).factorial : ℝ)
          else if t'.1 = t₁.1 + 1 ∧ v = v₁ ∧ r' = r₁ then -1 else 0)) =
          ∑ r₁ : Fin (R + 1), (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
            sfCoeff (R := R) (s t₁) t₁.1 r₁ r t.1 *
            sfCoeff (R := R) (s t₁) t₁.1 r₁ r' t'.1 := by
        intro t₁; rw [Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          simp only [sfCoeff, tayCoeff, true_and]
          by_cases h1 : t.1 = t₁.1 <;> by_cases hr1 : r₁ ≤ r <;>
            by_cases h2 : t'.1 = t₁.1 <;> by_cases hr1' : r₁ ≤ r'
          all_goals
            first
            | (have h1' : r₁.1 ≤ r.1 := hr1; have h2' : r₁.1 ≤ r'.1 := hr1'
               simp [h1, hr1, h2, hr1', h1', h2'])
            | (have h1' : r₁.1 ≤ r.1 := hr1; simp [h1, hr1, h2, hr1', h1'])
            | (have h2' : r₁.1 ≤ r'.1 := hr1'; simp [h1, hr1, h2, hr1', h2'])
            | simp [h1, hr1, h2, hr1']
        · intro v₁ _ hv₁; simp [hv₁.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsb_v : ∀ t₁ : Fin (T - 1), (∑ v₁ : Fin V, ∑ r₁ : Fin (R + 1),
          (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
          (if t.1 = t₁.1 ∧ v = v₁ ∧ r = r₁ then -1
          else if t.1 = t₁.1 + 1 ∧ v = v₁ ∧ r₁ ≤ r then
            (-s t₁) ^ (r.1 - r₁.1) / ((r.1 - r₁.1).factorial : ℝ)
          else 0) *
          (if t'.1 = t₁.1 ∧ v = v₁ ∧ r' = r₁ then -1
          else if t'.1 = t₁.1 + 1 ∧ v = v₁ ∧ r₁ ≤ r' then
            (-s t₁) ^ (r'.1 - r₁.1) / ((r'.1 - r₁.1).factorial : ℝ)
          else 0)) =
          ∑ r₁ : Fin (R + 1), (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
            sbCoeff (R := R) (s t₁) t₁.1 r₁ r t.1 *
            sbCoeff (R := R) (s t₁) t₁.1 r₁ r' t'.1 := by
        intro t₁; rw [Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          simp only [sbCoeff, tayCoeff, true_and]
          by_cases h1 : t.1 = t₁.1 + 1 <;> by_cases hr1 : r₁ ≤ r <;>
            by_cases h2 : t'.1 = t₁.1 + 1 <;> by_cases hr1' : r₁ ≤ r'
          all_goals
            first
            | (have h1' : r₁.1 ≤ r.1 := hr1; have h2' : r₁.1 ≤ r'.1 := hr1'
               simp [h1, hr1, h2, hr1', h1', h2'])
            | (have h1' : r₁.1 ≤ r.1 := hr1; simp [h1, hr1, h2, hr1', h1'])
            | (have h2' : r₁.1 ≤ r'.1 := hr1'; simp [h1, hr1, h2, hr1', h2'])
            | simp [h1, hr1, h2, hr1']
        · intro v₁ _ hv₁; simp [hv₁.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsf_v, hsb_v]
      by_cases htt' : t = t'
      · subst htt'
        simp only [↓reduceIte, smoothBlockDiag_def, blockRepeatDiag_apply_finProdFinEquiv,
          smoothDiagBlock_def]
        have hsf_t : (∑ t₁ : Fin (T - 1), ∑ r₁ : Fin (R + 1),
            (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
              sfCoeff (s t₁) t₁.1 r₁ r t.1 * sfCoeff (s t₁) t₁.1 r₁ r' t.1) =
            (if ht : t.1 + 1 < T then
              w_smooth ^ 2 * ((stepDiagPos R (s ⟨t.1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
                factorialUpperMat R * stepDiagPos R (s ⟨t.1, by omega⟩)) r r'
            else 0) +
            (if ht0 : 0 < t.1 then
              w_smooth ^ 2 * stepDiagSq R (s ⟨t.1 - 1, by omega⟩) r r' else 0) := by
          have hterm : ∀ t₁ : Fin (T - 1),
              (∑ r₁ : Fin (R + 1), (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
                sfCoeff (s t₁) t₁.1 r₁ r t.1 * sfCoeff (s t₁) t₁.1 r₁ r' t.1) =
              (if t.1 = t₁.1 then
                w_smooth ^ 2 * ((stepDiagPos R (s t₁))ᵀ * (factorialUpperMat R)ᵀ *
                  factorialUpperMat R * stepDiagPos R (s t₁)) r r'
              else 0) +
              (if t.1 = t₁.1 + 1 then w_smooth ^ 2 * stepDiagSq R (s t₁) r r' else 0) := by
            intro t₁
            by_cases h1 : t.1 = t₁.1
            · rw [h1, sf_step_diag0]; simp
            · by_cases h2 : t.1 = t₁.1 + 1
              · rw [h2, sf_step_diag1]; simp
              · simp [h1, h2, sfCoeff]
          simp_rw [hterm]
          exact sum_fin_sub_one_eq t _ _
        have hsb_t : (∑ t₁ : Fin (T - 1), ∑ r₁ : Fin (R + 1),
            (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
              sbCoeff (s t₁) t₁.1 r₁ r t.1 * sbCoeff (s t₁) t₁.1 r₁ r' t.1) =
            (if ht : t.1 + 1 < T then
              w_smooth ^ 2 * stepDiagSq R (s ⟨t.1, by omega⟩) r r' else 0) +
            (if ht0 : 0 < t.1 then
              w_smooth ^ 2 * ((stepDiagNeg R (s ⟨t.1 - 1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
                factorialUpperMat R * stepDiagNeg R (s ⟨t.1 - 1, by omega⟩)) r r'
            else 0) := by
          have hterm : ∀ t₁ : Fin (T - 1),
              (∑ r₁ : Fin (R + 1), (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
                sbCoeff (s t₁) t₁.1 r₁ r t.1 * sbCoeff (s t₁) t₁.1 r₁ r' t.1) =
              (if t.1 = t₁.1 then w_smooth ^ 2 * stepDiagSq R (s t₁) r r' else 0) +
              (if t.1 = t₁.1 + 1 then
                w_smooth ^ 2 * ((stepDiagNeg R (s t₁))ᵀ * (factorialUpperMat R)ᵀ *
                  factorialUpperMat R * stepDiagNeg R (s t₁)) r r'
              else 0) := by
            intro t₁
            by_cases h1 : t.1 = t₁.1
            · rw [h1, sb_step_diag0]; simp
            · by_cases h2 : t.1 = t₁.1 + 1
              · rw [h2, sb_step_diag1]; simp
              · simp [h1, h2, sbCoeff]
          simp_rw [hterm]
          exact sum_fin_sub_one_eq t _ _
        rw [hsf_t, hsb_t]
        split_ifs <;> simp only [Matrix.add_apply, Matrix.zero_apply] <;> ring
      · simp only [htt', ↓reduceIte]
        by_cases hsub : t.1 = t'.1 + 1
        · simp only [hsub, ↓reduceDIte, blockRepeatDiag_apply_finProdFinEquiv, ↓reduceIte,
            smoothOffDiagBlock_apply]
          rw [Finset.sum_eq_single (⟨t'.1, by omega⟩ : Fin (T - 1)),
            Finset.sum_eq_single (⟨t'.1, by omega⟩ : Fin (T - 1))]
          · rw [sf_step_sub, sb_step_sub]; simp; ring
          · intro (t₁ : Fin (T - 1)) _ ht₁
            have hne : t'.1 ≠ t₁.1 := fun h ↦ ht₁ (Fin.ext h.symm)
            by_cases h2 : t'.1 = t₁.1 + 1
            · have c1 : t'.1 + 1 ≠ t₁.1 := by omega
              simp [hne, c1, sbCoeff]
            · simp [hne, h2, sbCoeff]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro (t₁ : Fin (T - 1)) _ ht₁
            have hne : t'.1 ≠ t₁.1 := fun h ↦ ht₁ (Fin.ext h.symm)
            by_cases h2 : t'.1 = t₁.1 + 1
            · have c1 : t'.1 + 1 ≠ t₁.1 := by omega
              simp [hne, c1, sfCoeff]
            · simp [hne, h2, sfCoeff]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hsub, ↓reduceDIte]
          by_cases hsup : t'.1 = t.1 + 1
          · simp only [hsup, ↓reduceDIte, blockRepeatDiag_apply_finProdFinEquiv, ↓reduceIte,
              smoothOffDiagBlock_apply]
            rw [Finset.sum_eq_single (⟨t.1, by omega⟩ : Fin (T - 1)),
              Finset.sum_eq_single (⟨t.1, by omega⟩ : Fin (T - 1))]
            · rw [sf_step_sup, sb_step_sup]; simp; ring
            · intro (t₁ : Fin (T - 1)) _ ht₁
              have hne : t.1 ≠ t₁.1 := fun h ↦ ht₁ (Fin.ext h.symm)
              by_cases h2 : t.1 = t₁.1 + 1
              · have c1 : t.1 + 1 ≠ t₁.1 := by omega
                simp [hne, c1, sbCoeff]
              · simp [hne, h2, sbCoeff]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro (t₁ : Fin (T - 1)) _ ht₁
              have hne : t.1 ≠ t₁.1 := fun h ↦ ht₁ (Fin.ext h.symm)
              by_cases h2 : t.1 = t₁.1 + 1
              · have c1 : t.1 + 1 ≠ t₁.1 := by omega
                simp [hne, c1, sfCoeff]
              · simp [hne, h2, sfCoeff]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hsup, ↓reduceDIte]
            have hz1 : ∀ t₁ : Fin (T - 1),
                (∑ r₁ : Fin (R + 1), (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
                  sfCoeff (s t₁) t₁.1 r₁ r t.1 * sfCoeff (s t₁) t₁.1 r₁ r' t'.1) = 0 := by
              intro t₁
              by_cases c1 : t.1 = t₁.1
              · have c2 : t'.1 ≠ t₁.1 := by omega
                have c3 : t'.1 ≠ t₁.1 + 1 := by omega
                simp [c1, c2, c3, sfCoeff]
              · by_cases c2 : t.1 = t₁.1 + 1
                · have c3 : t'.1 ≠ t₁.1 := by omega
                  have c4 : t'.1 ≠ t₁.1 + 1 := by omega
                  simp [c2, c3, c4, sfCoeff]
                · simp [c1, c2, sfCoeff]
            have hz2 : ∀ t₁ : Fin (T - 1),
                (∑ r₁ : Fin (R + 1), (w_smooth * (s t₁) ^ r₁.1) ^ 2 *
                  sbCoeff (s t₁) t₁.1 r₁ r t.1 * sbCoeff (s t₁) t₁.1 r₁ r' t'.1) = 0 := by
              intro t₁
              by_cases c1 : t.1 = t₁.1
              · have c2 : t'.1 ≠ t₁.1 := by omega
                have c3 : t'.1 ≠ t₁.1 + 1 := by omega
                simp [c1, c2, c3, sbCoeff]
              · by_cases c2 : t.1 = t₁.1 + 1
                · have c3 : t'.1 ≠ t₁.1 := by omega
                  have c4 : t'.1 ≠ t₁.1 + 1 := by omega
                  simp [c2, c3, c4, sbCoeff]
                · simp [c1, c2, sbCoeff]
            simp [hz1, hz2]
    · have hzero_sf : ∀ (t₁ : Fin (T - 1)) (v₁ : Fin V) (r₁ : Fin (R + 1)),
          smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inl (t₁, (v₁, r₁))))) (t, (v, r)) *
          smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inl (t₁, (v₁, r₁))))) (t', (v', r')) =
            0 := by
        intro t₁ v₁ r₁
        simp only [smnnA_apply_sf]
        by_cases hv1 : v = v₁
        · subst hv1; simp [Ne.symm hvv']
        · simp [hv1]
      have hzero_sb : ∀ (t₁ : Fin (T - 1)) (v₁ : Fin V) (r₁ : Fin (R + 1)),
          smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inr (t₁, (v₁, r₁))))) (t, (v, r)) *
          smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inr (t₁, (v₁, r₁))))) (t', (v', r')) =
            0 := by
        intro t₁ v₁ r₁
        simp only [smnnA_apply_sb]
        by_cases hv1 : v = v₁
        · subst hv1; simp [Ne.symm hvv']
        · simp [hv1]
      simp only [mul_assoc, hzero_sf, hzero_sb, mul_zero, Finset.sum_const_zero, add_zero,
        smoothBlockDiag_def, blockRepeatDiag_apply_finProdFinEquiv, hvv', Ne.symm hvv', ↓reduceIte]
      split_ifs <;> simp
  rw [hgov, hinit, hsmooth]
  by_cases htt' : t = t'
  · subst htt'; simp [smnnMBlock_def]; ring
  · have hne : t ≠ t' := htt'
    simp only [hne, ↓reduceIte, zero_add, blockTridiag_apply, smnnNBlock_def]
    split_ifs with h₁ h₂ <;> simp

end AssemblyProofs

private lemma smnnColEquiv_symm_apply (T V R : ℕ) (t : Fin T) (v : Fin V) (r : Fin (R + 1)) :
    (smnnColEquiv T V R).symm (t, finProdFinEquiv (v, r)) = (t, (v, r)) :=
  (smnnColEquiv T V R).symm_apply_apply (t, (v, r))

/-- **Normal-equation matrix assembly (`Aᵀ W A = M`, `eq:m_partition`, `Appendix A.2`)**:
under `smnnColEquiv T V R : SmnnCol T V R ≃ Fin T × Fin (V * (R + 1))`, `Aᵀ W A` equals
`blockTridiag smnnMBlock smnnNBlock`. -/
theorem smnnNormalMatrix_submatrix_eq_blockTridiag {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).submatrix
      (smnnColEquiv T V R).symm (smnnColEquiv T V R).symm =
      blockTridiag
        (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
        (smnnNBlock V s w_smooth) := by
  ext ⟨t, i⟩ ⟨t', i'⟩
  rcases finProdFinEquiv.surjective i with ⟨⟨v, r⟩, rfl⟩
  rcases finProdFinEquiv.surjective i' with ⟨⟨v', r'⟩, rfl⟩
  simp only [submatrix_apply, smnnColEquiv_symm_apply]
  exact smnnNormalMatrix_entry_eq c s w_gov w_init w_smooth t t' v v' r r'

/-- The weighted normal matrix `Aᵀ W A`, reindexed via `smnnColEquiv` and `Equiv.sigmaEquivProd`,
satisfies `Matrix.IsBlockTridiagonal Fin.val`. -/
theorem smnnNormalMatrix_isBlockTridiagonal {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    ((((smnnA T_init R_init c s)ᵀ *
          smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
          smnnA T_init R_init c s).submatrix
        (smnnColEquiv T V R).symm (smnnColEquiv T V R).symm).submatrix
      (Equiv.sigmaEquivProd (Fin T) (Fin (V * (R + 1))))
      (Equiv.sigmaEquivProd (Fin T) (Fin (V * (R + 1))))).IsBlockTridiagonal Fin.val := by
  rw [smnnNormalMatrix_submatrix_eq_blockTridiag]
  exact blockTridiag_isBlockTridiagonal _ _

/-- Every entry of the weighted normal matrix `Aᵀ W A` whose time blocks satisfy
`t.1 + 2 ≤ t'.1` or `t'.1 + 2 ≤ t.1` vanishes (`1 - O(1/T)` off-band sparsity). -/
theorem smnnNormalMatrix_eq_zero_on_offBand {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    {t t' : Fin T} {v v' : Fin V} {r r' : Fin (R + 1)}
    (ht : t.1 + 2 ≤ t'.1 ∨ t'.1 + 2 ≤ t.1) :
    ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s) (t, (v, r)) (t', (v', r')) = 0 := by
  let M_blk :=
    ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).submatrix
      (smnnColEquiv T V R).symm (smnnColEquiv T V R).symm
  have htri :
      (M_blk.submatrix (Equiv.sigmaEquivProd (Fin T) (Fin (V * (R + 1))))
        (Equiv.sigmaEquivProd (Fin T) (Fin (V * (R + 1))))).IsBlockTridiagonal Fin.val :=
    smnnNormalMatrix_isBlockTridiagonal c s w_gov w_init w_smooth
  have hoff := isBlockTridiagonal_eq_zero_on_offBand htri
    (p := ((t, finProdFinEquiv (v, r)), (t', finProdFinEquiv (v', r'))))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  simpa [M_blk, submatrix_apply, smnnColEquiv_symm_apply] using hoff

/-- **Normal-equation right-hand side assembly (`Aᵀ W b = β`, `Appendix A.2`)**:
under `smnnColEquiv T V R`, `(Aᵀ W) *ᵥ b` equals `smnnBetaVec`. -/
theorem smnnNormalRhs_comp_symm_eq_smnnBetaVec {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    (((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth) *ᵥ smnnB R d u) ∘
      (smnnColEquiv T V R).symm =
      smnnBetaVec c d u w_gov w_init := by
  rw [← Matrix.mulVec_mulVec, smnnW_def]
  ext ⟨t, i⟩
  rcases finProdFinEquiv.surjective i with ⟨⟨v, r⟩, rfl⟩
  simp only [Function.comp_apply, smnnColEquiv_symm_apply]
  rw [mulVec, dotProduct]
  simp only [Matrix.mulVec_diagonal, transpose_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, smnnB_apply_gov, smnnB_apply_init,
    smnnB_apply_sf, smnnB_apply_sb, mul_zero, Finset.sum_const_zero, add_zero, smnnBetaVec_apply,
    smnnBetaBlock_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    transpose_apply, blockC_apply_finProdFinEquiv, vecD_apply, vecU_apply_finProdFinEquiv]
  congr 1
  · simp only [smnnWeightVec_apply_gov, smnnA_apply_gov]
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    · intro t₁ _ ht₁; have hne : t₁ ≠ t := ht₁; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [smnnWeightVec_apply_init, smnnA_apply_init]
    split_ifs with ht hr
    · rw [Finset.sum_eq_single (⟨t.1, ht⟩ : Fin T_init)]
      · rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single (⟨r.1, hr⟩ : Fin (R_init + 1))]
          · simp
          · intro (r_i : Fin (R_init + 1)) _ hr_i
            have hne : r.1 ≠ r_i.1 := fun h ↦ hr_i (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v_i _ hv_i; simp [hv_i.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro (t_i : Fin T_init) _ ht_i
        have hne : t.1 ≠ t_i.1 := fun h ↦ ht_i (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [mul_zero]
      exact Finset.sum_eq_zero fun (t_i : Fin T_init) _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun (r_i : Fin (R_init + 1)) _ ↦ by
          have hne : r.1 ≠ r_i.1 := by omega
          simp [hne]
    · simp only [mul_zero]
      exact Finset.sum_eq_zero fun (t_i : Fin T_init) _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun (r_i : Fin (R_init + 1)) _ ↦ by
          have hne : t.1 ≠ t_i.1 := by omega
          simp [hne]

end BlockAssembly

/-! ### 2. `PosSemidef`, `PosDef`, Weighted Least Squares (`eq:least_squares`), and Solver -/

section WeightedLeastSquares

private theorem smnnNormalMatrix_eq_transpose_mul_self {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    (smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s =
      (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
          smnnA T_init R_init c s)ᵀ *
        (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
          smnnA T_init R_init c s) := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, smnnSqrtW_transpose_mul_self]

/-- `Aᵀ W A` is unconditionally positive semidefinite because `W = (W^{1/2})ᵀ W^{1/2}`. -/
theorem smnnNormalMatrix_posSemidef {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).PosSemidef := by
  rw [smnnNormalMatrix_eq_transpose_mul_self]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self
      (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth * smnnA T_init R_init c s)

/-- The assembled block-tridiagonal matrix `blockTridiag smnnMBlock smnnNBlock` is unconditionally
positive semidefinite. -/
theorem smnnBlockTridiag_posSemidef {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    (blockTridiag
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)).PosSemidef := by
  rw [← smnnNormalMatrix_submatrix_eq_blockTridiag]
  exact (smnnNormalMatrix_posSemidef c s w_gov w_init w_smooth).submatrix _

/-- When all weights and time steps are nonzero and `A.mulVec` is injective, `Aᵀ W A` is positive
definite. -/
theorem smnnNormalMatrix_posDef {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (hw_gov : w_gov ≠ 0) (hw_init : w_init ≠ 0) (hw_smooth : w_smooth ≠ 0)
    (hs : ∀ t : Fin (T - 1), s t ≠ 0)
    (hA : Function.Injective (smnnA T_init R_init c s).mulVec) :
    ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).PosDef := by
  have hpsd := smnnNormalMatrix_posSemidef (T_init := T_init) (R_init := R_init)
    c s w_gov w_init w_smooth
  rw [hpsd.posDef_iff_mulVec_injective]
  have hw_nz : ∀ row : SmnnRow T V Q R T_init R_init,
      smnnSqrtWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row ≠ 0 := by
    intro row; rcases row with _ | _ | ⟨t, _, r⟩ | ⟨t, _, r⟩
    · exact hw_gov
    · exact hw_init
    · exact mul_ne_zero hw_smooth (pow_ne_zero _ (hs t))
    · exact mul_ne_zero hw_smooth (pow_ne_zero _ (hs t))
  set B := smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth * smnnA T_init R_init c s
  have hB_inj : Function.Injective B.mulVec := by
    intro x y hxy; apply hA; ext row
    have hrow := congrFun hxy row
    simp only [B, ← mulVec_mulVec, smnnSqrtW_def, mulVec_diagonal] at hrow
    exact mul_left_cancel₀ (hw_nz row) hrow
  intro x y hxy
  have h0 : (Bᵀ * B) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, ← smnnNormalMatrix_eq_transpose_mul_self]
    exact sub_eq_zero.mpr hxy
  have hdot : dotProduct (x - y) ((Bᵀ * B) *ᵥ (x - y)) = 0 := by rw [h0, dotProduct_zero]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at hdot
  have hsum : ∑ row, (B *ᵥ (x - y)) row ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
  have hBxy : B *ᵥ (x - y) = 0 := by
    ext row
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ((B *ᵥ (x - y)) i))).mp hsum
      row (Finset.mem_univ row)
    exact sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (hB_inj (hBxy.trans (mulVec_zero B).symm))

/-- When all weights and time steps are nonzero and `A.mulVec` is injective, the assembled
block-tridiagonal matrix `blockTridiag smnnMBlock smnnNBlock` is positive definite. -/
theorem smnnBlockTridiag_posDef {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (hw_gov : w_gov ≠ 0) (hw_init : w_init ≠ 0) (hw_smooth : w_smooth ≠ 0)
    (hs : ∀ t : Fin (T - 1), s t ≠ 0)
    (hA : Function.Injective (smnnA T_init R_init c s).mulVec) :
    (blockTridiag
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)).PosDef := by
  rw [← smnnNormalMatrix_submatrix_eq_blockTridiag]
  exact (smnnNormalMatrix_posDef c s w_gov w_init w_smooth hw_gov hw_init hw_smooth hs hA).submatrix
    (smnnColEquiv T V R).symm.injective

/-- End-to-end S-MNN linear system solver combining block-tridiagonal assembly (`Appendix A.2`)
with `solverForwardPass` (`Algorithm 1`). -/
@[expose] noncomputable def smnnSolve {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) : SmnnCol T V R → ℝ :=
  fun col ↦
    solverForwardPass
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)
      (smnnBetaVec c d u w_gov w_init)
      (smnnColEquiv T V R col)

theorem smnnSolve_def {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    smnnSolve c d u s w_gov w_init w_smooth = fun col ↦
      solverForwardPass
        (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
        (smnnNBlock V s w_smooth)
        (smnnBetaVec c d u w_gov w_init)
        (smnnColEquiv T V R col) := rfl

/-- `smnnSolve` satisfies the weighted normal equations `(Aᵀ W A) *ᵥ y = (Aᵀ W) *ᵥ b`. -/
theorem smnnSolve_normal_mulVec {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (hM : (blockTridiag
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)).PosDef) :
    ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s) *ᵥ
        smnnSolve c d u s w_gov w_init w_smooth =
      ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth) *ᵥ smnnB R d u := by
  have hfwd := solverForwardPass_mulVec hM (smnnBetaVec c d u w_gov w_init)
  rw [← smnnNormalMatrix_submatrix_eq_blockTridiag] at hfwd
  conv_rhs at hfwd =>
    rw [← smnnNormalRhs_comp_symm_eq_smnnBetaVec (s := s) (w_smooth := w_smooth)]
  ext col
  have hcol := congrFun hfwd (smnnColEquiv T V R col)
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply,
    Equiv.symm_apply_apply] at hcol
  conv_lhs =>
    simp only [mulVec, dotProduct]
    rw [← (smnnColEquiv T V R).symm.sum_comp]
  simpa [smnnSolve_def, mulVec, dotProduct] using hcol

/-- **Weighted least-squares closed form (`eq:least_squares`)**:
`smnnSolve` equals `(Aᵀ W A)⁻¹ *ᵥ ((Aᵀ W) *ᵥ b)`. -/
theorem smnnSolve_eq_inv_mulVec {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (hN : ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).PosDef) :
    smnnSolve c d u s w_gov w_init w_smooth =
      ((smnnA T_init R_init c s)ᵀ *
          smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
          smnnA T_init R_init c s)⁻¹ *ᵥ
        (((smnnA T_init R_init c s)ᵀ *
          smnnW T V Q R T_init R_init s w_gov w_init w_smooth) *ᵥ smnnB R d u) := by
  have hM : (blockTridiag
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)).PosDef := by
    rw [← smnnNormalMatrix_submatrix_eq_blockTridiag]
    exact hN.submatrix (smnnColEquiv T V R).symm.injective
  have hdet : IsUnit ((smnnA T_init R_init c s)ᵀ *
      smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
      smnnA T_init R_init c s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hN.isUnit
  have hmul : ((smnnA T_init R_init c s)ᵀ *
      smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
      smnnA T_init R_init c s)⁻¹ *
      ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  rw [← smnnSolve_normal_mulVec c d u s w_gov w_init w_smooth hM,
    mulVec_mulVec, hmul, one_mulVec]

/-- `smnnSolve` is a least-squares solution (`Matrix.IsLeastSquaresSol`) for the weighted linear
system `(W^{1/2} A) y ≈ W^{1/2} b`. -/
theorem smnnSolve_isLeastSquaresSol {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (hM : (blockTridiag
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)).PosDef) :
    (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).IsLeastSquaresSol
      (WithLp.toLp 2 (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *ᵥ smnnB R d u))
      (WithLp.toLp 2 (smnnSolve c d u s w_gov w_init w_smooth)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [conjTranspose_eq_transpose_of_trivial]
  have h1 : (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s)ᵀ *
      (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s) =
      (smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s :=
    (smnnNormalMatrix_eq_transpose_mul_self c s w_gov w_init w_smooth).symm
  have h2 : (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s)ᵀ *ᵥ
      (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *ᵥ smnnB R d u) =
      ((smnnA T_init R_init c s)ᵀ *
        smnnW T V Q R T_init R_init s w_gov w_init w_smooth) *ᵥ smnnB R d u := by
    rw [← smnnSqrtW_transpose_mul_self, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec]
  rw [h1, h2]
  exact smnnSolve_normal_mulVec c d u s w_gov w_init w_smooth hM

/-- `smnnSolve` globally minimizes the weighted squared residual norm
`∑ row, w_row * ((A *ᵥ y) row - b row)^2` over all `y : SmnnCol T V R → ℝ`. -/
theorem smnnSolve_minimizes_weighted_residual {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (hM : (blockTridiag
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)).PosDef)
    (y : SmnnCol T V R → ℝ) :
    ∑ row : SmnnRow T V Q R T_init R_init,
      smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row *
        ((smnnA T_init R_init c s *ᵥ smnnSolve c d u s w_gov w_init w_smooth) row -
          smnnB R d u row) ^ 2 ≤
    ∑ row : SmnnRow T V Q R T_init R_init,
      smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row *
        ((smnnA T_init R_init c s *ᵥ y) row - smnnB R d u row) ^ 2 := by
  have hls := smnnSolve_isLeastSquaresSol c d u s w_gov w_init w_smooth hM
  rw [Matrix.isLeastSquaresSol_iff] at hls
  have hnorm := hls (WithLp.toLp 2 y)
  have hsq : ‖((smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).toEuclideanLin)
        (WithLp.toLp 2 (smnnSolve c d u s w_gov w_init w_smooth)) -
      WithLp.toLp 2 (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *ᵥ
        smnnB R d u)‖ ^ 2 ≤
    ‖((smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).toEuclideanLin)
        (WithLp.toLp 2 y) -
      WithLp.toLp 2 (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *ᵥ
        smnnB R d u)‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hvec_sq : ∀ z : SmnnCol T V R → ℝ,
      ‖((smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
          smnnA T_init R_init c s).toEuclideanLin)
          (WithLp.toLp 2 z) -
        WithLp.toLp 2 (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *ᵥ
          smnnB R d u)‖ ^ 2 =
      ∑ row : SmnnRow T V Q R T_init R_init,
        smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row *
          ((smnnA T_init R_init c s *ᵥ z) row - smnnB R d u row) ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    have hlin : ((smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s).toEuclideanLin (WithLp.toLp 2 z)).ofLp row =
        smnnSqrtWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row *
          (smnnA T_init R_init c s *ᵥ z) row := by
      classical
      change ((smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *
        smnnA T_init R_init c s) *ᵥ z) row = _
      rw [← mulVec_mulVec, smnnSqrtW_def, mulVec_diagonal]
    have hrhs : (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth *ᵥ smnnB R d u) row =
        smnnSqrtWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row *
          smnnB R d u row := by
      classical
      rw [smnnSqrtW_def, mulVec_diagonal]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hlin, hrhs]
    rw [← mul_sub, mul_pow, smnnSqrtWeightVec_sq]
  rwa [hvec_sq, hvec_sq] at hsq

end WeightedLeastSquares

/-! ### 3. Concrete Non-Degenerate ODE Witness (`y' - y = 0, y(0) = 1`) -/

section Witness

/-- Concrete non-degenerate `T = 2, V = 1, R = 1, Q = 1, T_init = 1, R_init = 0` S-MNN instance
for the linear ODE `y' - y = 0` with initial value `y(0) = 1` (`s_0 = 1`, unit weights), proving
injectivity of `A.mulVec`, positive definiteness of `Aᵀ W A` and `blockTridiag`, exact normal
equation solution via `smnnSolve`, inverse identification `(Aᵀ W A)⁻¹ *ᵥ (Aᵀ W b)`, and
weighted least-squares optimality (`Matrix.IsLeastSquaresSol`). -/
theorem smnnLinearOde_fin_two_witness :
    let c : Fin 2 → Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ _ r ↦ if r = 0 then -1 else 1
    let d : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let u : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let s : Fin 1 → ℝ := fun _ ↦ 1
    let w_gov : ℝ := 1
    let w_init : ℝ := 1
    let w_smooth : ℝ := 1
    Function.Injective (smnnA 1 0 c s).mulVec ∧
      ((smnnA 1 0 c s)ᵀ *
        smnnW 2 1 1 1 1 0 s w_gov w_init w_smooth * smnnA 1 0 c s).PosDef ∧
      (blockTridiag
        (smnnMBlock 1 0 c s w_gov w_init w_smooth)
        (smnnNBlock 1 s w_smooth)).PosDef ∧
      ((smnnA 1 0 c s)ᵀ *
          smnnW 2 1 1 1 1 0 s w_gov w_init w_smooth * smnnA 1 0 c s) *ᵥ
          smnnSolve c d u s w_gov w_init w_smooth =
        ((smnnA 1 0 c s)ᵀ *
          smnnW 2 1 1 1 1 0 s w_gov w_init w_smooth) *ᵥ smnnB 1 d u ∧
      smnnSolve c d u s w_gov w_init w_smooth =
        ((smnnA 1 0 c s)ᵀ *
            smnnW 2 1 1 1 1 0 s w_gov w_init w_smooth * smnnA 1 0 c s)⁻¹ *ᵥ
          (((smnnA 1 0 c s)ᵀ *
            smnnW 2 1 1 1 1 0 s w_gov w_init w_smooth) *ᵥ smnnB 1 d u) ∧
      (smnnSqrtW 2 1 1 1 1 0 s w_gov w_init w_smooth * smnnA 1 0 c s).IsLeastSquaresSol
        (WithLp.toLp 2 (smnnSqrtW 2 1 1 1 1 0 s w_gov w_init w_smooth *ᵥ smnnB 1 d u))
        (WithLp.toLp 2 (smnnSolve c d u s w_gov w_init w_smooth)) := by
  intro c d u s w_gov w_init w_smooth
  have hA_inj : Function.Injective (smnnA 1 0 c s).mulVec := by
    intro y₁ y₂ hy
    have h0_init := congrFun hy (Sum.inr (Sum.inl (0, (0, 0))))
    have h0_gov := congrFun hy (Sum.inl (0, 0))
    have h0_sf0 := congrFun hy (Sum.inr (Sum.inr (Sum.inl (0, (0, 0)))))
    have h0_sf1 := congrFun hy (Sum.inr (Sum.inr (Sum.inl (0, (0, 1)))))
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
      smnnA_apply_init, smnnA_apply_gov, smnnA_apply_sf, c, s] at h0_init h0_gov h0_sf0 h0_sf1
    norm_num at h0_init h0_gov h0_sf0 h0_sf1
    ext ⟨t, v, r⟩
    fin_cases t <;> fin_cases v <;> fin_cases r <;> dsimp <;> linarith
  have hN := smnnNormalMatrix_posDef c s w_gov w_init w_smooth
    one_ne_zero one_ne_zero one_ne_zero (fun _ ↦ one_ne_zero) hA_inj
  have hM := smnnBlockTridiag_posDef c s w_gov w_init w_smooth
    one_ne_zero one_ne_zero one_ne_zero (fun _ ↦ one_ne_zero) hA_inj
  exact ⟨hA_inj, hN, hM,
    smnnSolve_normal_mulVec c d u s w_gov w_init w_smooth hM,
    smnnSolve_eq_inv_mulVec c d u s w_gov w_init w_smooth hN,
    smnnSolve_isLeastSquaresSol c d u s w_gov w_init w_smooth hM⟩

end Witness

end Papers.arxiv_2410_06074

end
