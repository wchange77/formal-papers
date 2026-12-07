module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danyh Tolah, Malena I. Español, Misha E.
   Kilmer, "Wavelet-based multilevel framework for $\ell_1$-regularized image deblurring",
   arXiv:2608.17123, https://arxiv.org/abs/2608.17123. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GCV Parameter Selection, Augmented Least Squares, and LSQR Subspace Optimality

Formalization under standard Lean axioms of the Generalized Cross Validation (GCV) parameter
selection functional, unweighted augmented least-squares reformulation, and Golub–Kahan / LSQR
Krylov subspace optimality for shifted $\ell_2$-regularized subproblems.

## Main declarations

* **Shifted Tikhonov normal equations and optimality**: `regGramMatrix`, `regDataSharp`,
  `regShiftSharp`, `regSubproblemSol`, `regGramMatrix_isSymm`, `regGramMatrix_posSemidef`,
  `regGramMatrix_posDef`, `isUnit_regGramMatrix`, `regGramMatrix_mulVec_regSubproblemSol`,
  `subproblemObjective_excess_eq`, `regSubproblemSol_isMin`, `eq_regSubproblemSol_of_isMin`.
* **Generalized Cross Validation (GCV) functional and denominator positivity**:
  `gcvResolutionMatrix`, `gcvDenom`, `gcvFunctional`, `card_sub_trace_gcvResolutionMatrix_eq`,
  `trace_gcvResolutionMatrix_le_card`, `trace_gcvResolutionMatrix_lt_card`, `gcvDenom_pos`,
  `gcvFunctional_nonneg`.
* **Augmented least-squares system**: `augmentedMatrix`, `augmentedRhs`,
  `augmentedMatrix_mulVec`, `augmentedMatrix_transpose_mulVec`,
  `augmentedMatrix_transpose_mulVec_elim`, `augmentedLeastSquares_eq`, `augmentedGram_eq`.
* **Golub–Kahan lower bidiagonalization and LSQR Krylov optimality**: `lsqrLeftBasis`,
  `lsqrBidiag`, `isLowerBidiagonal_lsqrBidiag`, `lsqrLeftBasis_orthonormal`,
  `lsqr_bidiag_factorization`, `lsqr_residual_eq_bidiag_residual`, `lsqr_subspace_min_iff`,
  `exists_gcv_and_lsqr_witnesses`.

## Source correspondence

Corresponds to Section 3 of `main.tex`
(`arXiv:2608.17123`):
* Shifted Tikhonov normal equations and subproblem solution:
  `regGramMatrix`, `regDataSharp`, `regShiftSharp`, `regSubproblemSol`, and their symmetry,
  definiteness, invertibility, and global optimality theorems.
* Generalized Cross Validation functional: `gcvResolutionMatrix`, `gcvDenom`,
  `gcvFunctional`, trace identity `card_sub_trace_gcvResolutionMatrix_eq`, and strict denominator
  positivity `gcvDenom_pos`.
* Unweighted augmented least-squares reformulation: `augmentedMatrix`,
  `augmentedRhs`, matrix-free block actions, objective equivalence `augmentedLeastSquares_eq`, and
  Gram identity `augmentedGram_eq`.
* Golub–Kahan lower bidiagonalization and LSQR Krylov projection: `lsqrLeftBasis`, `lsqrBidiag`,
  `lsqrLeftBasis_orthonormal`, `lsqr_bidiag_factorization`, `lsqr_residual_eq_bidiag_residual`,
  and `lsqr_subspace_min_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2608_17123

/-! ### 1. Normal equations and shifted Tikhonov subproblem -/

section ShiftedTikhonov

/-- Regularized normal-equation Gram matrix `Aᵀ * A + γ • (Dᵀ * D)` for a shifted quadratic
subproblem with regularization parameter `γ`. -/
def regGramMatrix {M N K : Type*} [Fintype M] [Fintype K]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) : Matrix N N ℝ :=
  Aᵀ * A + γ • (Dᵀ * D)

/-- Definitional expansion of `regGramMatrix`. -/
theorem regGramMatrix_def {M N K : Type*} [Fintype M] [Fintype K]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) :
    regGramMatrix A γ D = Aᵀ * A + γ • (Dᵀ * D) := rfl

/-- Entrywise formula for `regGramMatrix`. -/
@[simp, grind =] theorem regGramMatrix_apply {M N K : Type*} [Fintype M] [Fintype K]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (i j : N) :
    regGramMatrix A γ D i j = (Aᵀ * A) i j + γ * (Dᵀ * D) i j := rfl

/-- Regularized data-term pseudoinverse operator `(regGramMatrix A γ D)⁻¹ * Aᵀ`. -/
noncomputable def regDataSharp {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) : Matrix N M ℝ :=
  (regGramMatrix A γ D)⁻¹ * Aᵀ

/-- Definitional expansion of `regDataSharp`. -/
theorem regDataSharp_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) :
    regDataSharp A γ D = (regGramMatrix A γ D)⁻¹ * Aᵀ := rfl

/-- Entrywise formula for `regDataSharp`. -/
@[simp, grind =] theorem regDataSharp_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (i : N) (j : M) :
    regDataSharp A γ D i j = ((regGramMatrix A γ D)⁻¹ * Aᵀ) i j := rfl

/-- Regularized shift-term operator `γ • ((regGramMatrix A γ D)⁻¹ * Dᵀ)`. -/
noncomputable def regShiftSharp {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) : Matrix N K ℝ :=
  γ • ((regGramMatrix A γ D)⁻¹ * Dᵀ)

/-- Definitional expansion of `regShiftSharp`. -/
theorem regShiftSharp_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) :
    regShiftSharp A γ D = γ • ((regGramMatrix A γ D)⁻¹ * Dᵀ) := rfl

/-- Entrywise formula for `regShiftSharp`. -/
@[simp, grind =] theorem regShiftSharp_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (i : N) (k : K) :
    regShiftSharp A γ D i k = γ * ((regGramMatrix A γ D)⁻¹ * Dᵀ) i k := rfl

/-- Closed-form normal-equation solution `regDataSharp A γ D *ᵥ b + regShiftSharp A γ D *ᵥ c`
for the shifted quadratic regularization subproblem. -/
noncomputable def regSubproblemSol {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix K N ℝ)
    (c : K → ℝ) : N → ℝ :=
  regDataSharp A γ D *ᵥ b + regShiftSharp A γ D *ᵥ c

/-- Definitional expansion of `regSubproblemSol`. -/
theorem regSubproblemSol_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix K N ℝ) (c : K → ℝ) :
    regSubproblemSol A b γ D c = regDataSharp A γ D *ᵥ b + regShiftSharp A γ D *ᵥ c := rfl

/-- Entrywise formula for `regSubproblemSol`. -/
@[simp, grind =] theorem regSubproblemSol_apply {M N K : Type*} [Fintype M] [Fintype N]
    [Fintype K] [DecidableEq N] (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix K N ℝ)
    (c : K → ℝ) (i : N) :
    regSubproblemSol A b γ D c i =
      (regDataSharp A γ D *ᵥ b) i + (regShiftSharp A γ D *ᵥ c) i := rfl

/-- `regGramMatrix A γ D` is symmetric for any `γ : ℝ`. -/
theorem regGramMatrix_isSymm {M N K : Type*} [Fintype M] [Fintype K]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) :
    (regGramMatrix A γ D).IsSymm := by
  rw [regGramMatrix_def, Matrix.IsSymm, transpose_add, transpose_smul,
    transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]

/-- Quadratic-form expansion for `regGramMatrix A γ D`. -/
theorem dotProduct_regGramMatrix_mulVec {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (x : N → ℝ) :
    dotProduct x (regGramMatrix A γ D *ᵥ x) =
      dotProduct (A *ᵥ x) (A *ᵥ x) + γ * dotProduct (D *ᵥ x) (D *ᵥ x) := by
  rw [regGramMatrix_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `regGramMatrix A γ D` is positive semidefinite whenever `0 ≤ γ`. -/
theorem regGramMatrix_posSemidef {M N K : Type*} [Fintype M] [Finite N] [Fintype K]
    (A : Matrix M N ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (D : Matrix K N ℝ) :
    (regGramMatrix A γ D).PosSemidef := by
  have := Fintype.ofFinite N
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (regGramMatrix_isSymm A γ D)) fun x ↦ ?_
  rw [star_trivial, dotProduct_regGramMatrix_mulVec]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- `regGramMatrix A γ D` is positive definite when `0 < γ` and `ker A ∩ ker D = {0}`. -/
theorem regGramMatrix_posDef {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    {A : Matrix M N ℝ} {γ : ℝ} {D : Matrix K N ℝ} (hγ : 0 < γ)
    (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → D *ᵥ x = 0 → x = 0) :
    (regGramMatrix A γ D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (regGramMatrix_isSymm A γ D)) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_regGramMatrix_mulVec]
  have ha : 0 ≤ dotProduct (A *ᵥ x) (A *ᵥ x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hd : 0 ≤ dotProduct (D *ᵥ x) (D *ᵥ x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hγd : 0 ≤ γ * dotProduct (D *ᵥ x) (D *ᵥ x) := mul_nonneg hγ.le hd
  by_contra hle
  push Not at hle
  have hA0 : dotProduct (A *ᵥ x) (A *ᵥ x) = 0 := le_antisymm (by linarith) ha
  have hγd0 : γ * dotProduct (D *ᵥ x) (D *ᵥ x) = 0 := le_antisymm (by linarith) hγd
  have hD0 : dotProduct (D *ᵥ x) (D *ᵥ x) = 0 := (mul_eq_zero.mp hγd0).resolve_left hγ.ne'
  exact hx (hker x (dotProduct_self_eq_zero.mp hA0) (dotProduct_self_eq_zero.mp hD0))

/-- `regGramMatrix A γ D` is invertible when `0 < γ` and `ker A ∩ ker D = {0}`. -/
theorem isUnit_regGramMatrix {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    {A : Matrix M N ℝ} {γ : ℝ} {D : Matrix K N ℝ} (hγ : 0 < γ)
    (hker : ∀ x : N → ℝ, A *ᵥ x = 0 → D *ᵥ x = 0 → x = 0) :
    IsUnit (regGramMatrix A γ D) :=
  (regGramMatrix_posDef hγ hker).isUnit

/-- Normal equations: when `regGramMatrix A γ D` is positive definite, `regSubproblemSol A b γ D c`
satisfies `(Aᵀ * A + γ • (Dᵀ * D)) *ᵥ xγ = Aᵀ *ᵥ b + γ • (Dᵀ *ᵥ c)`. -/
theorem regGramMatrix_mulVec_regSubproblemSol {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] {A : Matrix M N ℝ} (b : M → ℝ) {γ : ℝ} {D : Matrix K N ℝ} (c : K → ℝ)
    (hG : (regGramMatrix A γ D).PosDef) :
    regGramMatrix A γ D *ᵥ regSubproblemSol A b γ D c = Aᵀ *ᵥ b + γ • (Dᵀ *ᵥ c) := by
  have hdet : IsUnit (regGramMatrix A γ D).det :=
    (isUnit_iff_isUnit_det (regGramMatrix A γ D)).mp hG.isUnit
  have h1 : regGramMatrix A γ D *ᵥ (((regGramMatrix A γ D)⁻¹ * Aᵀ) *ᵥ b) = Aᵀ *ᵥ b := by
    have ha : ((regGramMatrix A γ D)⁻¹ * Aᵀ) *ᵥ b = (regGramMatrix A γ D)⁻¹ *ᵥ (Aᵀ *ᵥ b) :=
      (mulVec_mulVec _ _ _).symm
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h2 : regGramMatrix A γ D *ᵥ (((regGramMatrix A γ D)⁻¹ * Dᵀ) *ᵥ c) = Dᵀ *ᵥ c := by
    have hd : ((regGramMatrix A γ D)⁻¹ * Dᵀ) *ᵥ c = (regGramMatrix A γ D)⁻¹ *ᵥ (Dᵀ *ᵥ c) :=
      (mulVec_mulVec _ _ _).symm
    rw [hd, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [regSubproblemSol_def, regDataSharp_def, regShiftSharp_def, mulVec_add, h1,
    smul_mulVec, mulVec_smul, h2]

private theorem dotProduct_add_self_sub_self {M : Type*} [Fintype M] (r w : M → ℝ) :
    dotProduct (r + w) (r + w) - dotProduct r r =
      2 * dotProduct w r + dotProduct w w := by
  rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm r w]
  ring

/-- Exact quadratic excess identity around `regSubproblemSol A b γ D c`: when
`regGramMatrix A γ D` is positive definite, the subproblem objective excess at any `x` equals
`‖A *ᵥ (x - xγ)‖_2^2 + γ * ‖D *ᵥ (x - xγ)‖_2^2`. -/
theorem subproblemObjective_excess_eq {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] {A : Matrix M N ℝ} {b : M → ℝ} {γ : ℝ} {D : Matrix K N ℝ} {c : K → ℝ}
    (hG : (regGramMatrix A γ D).PosDef) (x : N → ℝ) :
    let xγ := regSubproblemSol A b γ D c
    (dotProduct (A *ᵥ x - b) (A *ᵥ x - b) + γ * dotProduct (D *ᵥ x - c) (D *ᵥ x - c)) -
      (dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b) + γ * dotProduct (D *ᵥ xγ - c) (D *ᵥ xγ - c)) =
      dotProduct (A *ᵥ (x - xγ)) (A *ᵥ (x - xγ)) +
        γ * dotProduct (D *ᵥ (x - xγ)) (D *ᵥ (x - xγ)) := by
  intro xγ
  set d := x - xγ
  have hx : x = xγ + d := (add_sub_cancel xγ x).symm
  have hAx : A *ᵥ x - b = (A *ᵥ xγ - b) + A *ᵥ d := by
    rw [hx, mulVec_add]; ring
  have hDx : D *ᵥ x - c = (D *ᵥ xγ - c) + D *ᵥ d := by
    rw [hx, mulVec_add]; ring
  have hAadj : dotProduct (A *ᵥ d) (A *ᵥ xγ - b) = dotProduct d (Aᵀ *ᵥ (A *ᵥ xγ - b)) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hDadj : dotProduct (D *ᵥ d) (D *ᵥ xγ - c) = dotProduct d (Dᵀ *ᵥ (D *ᵥ xγ - c)) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have h1 : dotProduct (A *ᵥ x - b) (A *ᵥ x - b) - dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b) =
      2 * dotProduct d (Aᵀ *ᵥ (A *ᵥ xγ - b)) + dotProduct (A *ᵥ d) (A *ᵥ d) := by
    rw [hAx, dotProduct_add_self_sub_self, hAadj]
  have h2 : dotProduct (D *ᵥ x - c) (D *ᵥ x - c) - dotProduct (D *ᵥ xγ - c) (D *ᵥ xγ - c) =
      2 * dotProduct d (Dᵀ *ᵥ (D *ᵥ xγ - c)) + dotProduct (D *ᵥ d) (D *ᵥ d) := by
    rw [hDx, dotProduct_add_self_sub_self, hDadj]
  have hgrad : Aᵀ *ᵥ (A *ᵥ xγ - b) + γ • (Dᵀ *ᵥ (D *ᵥ xγ - c)) = 0 := by
    have hnorm := regGramMatrix_mulVec_regSubproblemSol b c hG
    rw [regGramMatrix_def, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hnorm
    rw [mulVec_sub, mulVec_sub, smul_sub]
    ext i
    have hi := congrFun hnorm i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hlin : dotProduct d (Aᵀ *ᵥ (A *ᵥ xγ - b)) + γ * dotProduct d (Dᵀ *ᵥ (D *ᵥ xγ - c)) = 0 := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add, hgrad, dotProduct_zero]
  calc (dotProduct (A *ᵥ x - b) (A *ᵥ x - b) + γ * dotProduct (D *ᵥ x - c) (D *ᵥ x - c)) -
        (dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b) + γ * dotProduct (D *ᵥ xγ - c) (D *ᵥ xγ - c))
      = (dotProduct (A *ᵥ x - b) (A *ᵥ x - b) - dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b)) +
          γ * (dotProduct (D *ᵥ x - c) (D *ᵥ x - c) -
            dotProduct (D *ᵥ xγ - c) (D *ᵥ xγ - c)) := by ring
    _ = (2 * dotProduct d (Aᵀ *ᵥ (A *ᵥ xγ - b)) + dotProduct (A *ᵥ d) (A *ᵥ d)) +
          γ * (2 * dotProduct d (Dᵀ *ᵥ (D *ᵥ xγ - c)) + dotProduct (D *ᵥ d) (D *ᵥ d)) := by
          rw [h1, h2]
    _ = 2 * (dotProduct d (Aᵀ *ᵥ (A *ᵥ xγ - b)) + γ * dotProduct d (Dᵀ *ᵥ (D *ᵥ xγ - c))) +
          (dotProduct (A *ᵥ d) (A *ᵥ d) + γ * dotProduct (D *ᵥ d) (D *ᵥ d)) := by ring
    _ = dotProduct (A *ᵥ d) (A *ᵥ d) + γ * dotProduct (D *ᵥ d) (D *ᵥ d) := by
          rw [hlin, mul_zero, zero_add]

/-- Global optimality of `regSubproblemSol A b γ D c` when `regGramMatrix A γ D` is positive
definite and `0 ≤ γ`. -/
theorem regSubproblemSol_isMin {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] {A : Matrix M N ℝ} {b : M → ℝ} {γ : ℝ} {D : Matrix K N ℝ} {c : K → ℝ}
    (hG : (regGramMatrix A γ D).PosDef) (hγ : 0 ≤ γ) (x : N → ℝ) :
    let xγ := regSubproblemSol A b γ D c
    dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b) + γ * dotProduct (D *ᵥ xγ - c) (D *ᵥ xγ - c) ≤
      dotProduct (A *ᵥ x - b) (A *ᵥ x - b) + γ * dotProduct (D *ᵥ x - c) (D *ᵥ x - c) := by
  intro xγ
  have hex := subproblemObjective_excess_eq (b := b) (c := c) hG x
  have ha : 0 ≤ dotProduct (A *ᵥ (x - xγ)) (A *ᵥ (x - xγ)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hd : 0 ≤ dotProduct (D *ᵥ (x - xγ)) (D *ᵥ (x - xγ)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnonneg : 0 ≤ dotProduct (A *ᵥ (x - xγ)) (A *ᵥ (x - xγ)) +
      γ * dotProduct (D *ᵥ (x - xγ)) (D *ᵥ (x - xγ)) :=
    add_nonneg ha (mul_nonneg hγ hd)
  linarith

/-- Uniqueness of the global minimizer `regSubproblemSol A b γ D c` when `regGramMatrix A γ D` is
positive definite and `0 ≤ γ`. -/
theorem eq_regSubproblemSol_of_isMin {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] {A : Matrix M N ℝ} {b : M → ℝ} {γ : ℝ} {D : Matrix K N ℝ} {c : K → ℝ}
    (hG : (regGramMatrix A γ D).PosDef) (hγ : 0 ≤ γ) {x : N → ℝ}
    (hx : ∀ y : N → ℝ,
      dotProduct (A *ᵥ x - b) (A *ᵥ x - b) + γ * dotProduct (D *ᵥ x - c) (D *ᵥ x - c) ≤
      dotProduct (A *ᵥ y - b) (A *ᵥ y - b) + γ * dotProduct (D *ᵥ y - c) (D *ᵥ y - c)) :
    x = regSubproblemSol A b γ D c := by
  set xγ := regSubproblemSol A b γ D c
  have hle : dotProduct (A *ᵥ x - b) (A *ᵥ x - b) + γ * dotProduct (D *ᵥ x - c) (D *ᵥ x - c) ≤
      dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b) + γ * dotProduct (D *ᵥ xγ - c) (D *ᵥ xγ - c) :=
    hx xγ
  have hex := subproblemObjective_excess_eq (b := b) (c := c) hG x
  have ha : 0 ≤ dotProduct (A *ᵥ (x - xγ)) (A *ᵥ (x - xγ)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hd : 0 ≤ dotProduct (D *ᵥ (x - xγ)) (D *ᵥ (x - xγ)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hγd : 0 ≤ γ * dotProduct (D *ᵥ (x - xγ)) (D *ᵥ (x - xγ)) := mul_nonneg hγ hd
  have hA0 : dotProduct (A *ᵥ (x - xγ)) (A *ᵥ (x - xγ)) = 0 := le_antisymm (by linarith) ha
  have hγd0 : γ * dotProduct (D *ᵥ (x - xγ)) (D *ᵥ (x - xγ)) = 0 := le_antisymm (by linarith) hγd
  have hquad : dotProduct (x - xγ) (regGramMatrix A γ D *ᵥ (x - xγ)) = 0 := by
    rw [dotProduct_regGramMatrix_mulVec, hA0, hγd0, add_zero]
  have hzero : x - xγ = 0 := by
    by_contra hne
    have hpos : 0 < dotProduct (x - xγ) (regGramMatrix A γ D *ᵥ (x - xγ)) := by
      simpa using hG.dotProduct_mulVec_pos hne
    linarith
  exact sub_eq_zero.mp hzero

end ShiftedTikhonov

/-! ### 2. Generalized Cross Validation (GCV) functional and denominator positivity -/

section GCV

/-- GCV data-resolution matrix `A * regDataSharp A γ D`. -/
noncomputable def gcvResolutionMatrix {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) : Matrix M M ℝ :=
  A * regDataSharp A γ D

/-- Definitional expansion of `gcvResolutionMatrix`. -/
theorem gcvResolutionMatrix_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) :
    gcvResolutionMatrix A γ D = A * regDataSharp A γ D := rfl

/-- Entrywise formula for `gcvResolutionMatrix`. -/
@[simp, grind =] theorem gcvResolutionMatrix_apply {M N K : Type*} [Fintype M] [Fintype N]
    [Fintype K] [DecidableEq N] (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (i j : M) :
    gcvResolutionMatrix A γ D i j = (A * regDataSharp A γ D) i j := rfl

/-- Squared effective-degrees-of-freedom denominator
`((Fintype.card M : ℝ) - Matrix.trace (gcvResolutionMatrix A γ D)) ^ 2` of the GCV functional. -/
noncomputable def gcvDenom {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) : ℝ :=
  ((Fintype.card M : ℝ) - Matrix.trace (gcvResolutionMatrix A γ D)) ^ 2

/-- Definitional expansion of `gcvDenom`. -/
theorem gcvDenom_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) :
    gcvDenom A γ D = ((Fintype.card M : ℝ) - Matrix.trace (gcvResolutionMatrix A γ D)) ^ 2 := rfl

/-- Generalized Cross Validation (GCV) functional for the shifted subproblem:
`‖A *ᵥ xγ - b‖_2^2 / gcvDenom A γ D`. -/
noncomputable def gcvFunctional {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix K N ℝ)
    (c : K → ℝ) : ℝ :=
  let xγ := regSubproblemSol A b γ D c
  dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b) / gcvDenom A γ D

/-- Definitional expansion of `gcvFunctional`. -/
theorem gcvFunctional_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix K N ℝ) (c : K → ℝ) :
    gcvFunctional A b γ D c =
      let xγ := regSubproblemSol A b γ D c
      dotProduct (A *ᵥ xγ - b) (A *ᵥ xγ - b) / gcvDenom A γ D := rfl

/-- Exact trace identity for the GCV effective degrees of freedom when `Fintype.card M =
Fintype.card N` and `regGramMatrix A γ D` is positive definite:
`(Fintype.card M : ℝ) - trace (A * Aγ⁻¹ * Aᵀ) = γ * trace (D * Aγ⁻¹ * Dᵀ)`. -/
theorem card_sub_trace_gcvResolutionMatrix_eq {M N K : Type*} [Fintype M] [Fintype N]
    [Fintype K] [DecidableEq N] {A : Matrix M N ℝ} {γ : ℝ} {D : Matrix K N ℝ}
    (hG : (regGramMatrix A γ D).PosDef) (hcard : Fintype.card M = Fintype.card N) :
    (Fintype.card M : ℝ) - Matrix.trace (gcvResolutionMatrix A γ D) =
      γ * Matrix.trace (D * (regGramMatrix A γ D)⁻¹ * Dᵀ) := by
  set G := regGramMatrix A γ D
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have hAtA : Aᵀ * A = G - γ • (Dᵀ * D) := eq_sub_of_add_eq (regGramMatrix_def A γ D).symm
  have htr : Matrix.trace (gcvResolutionMatrix A γ D) =
      (Fintype.card N : ℝ) - γ * Matrix.trace (D * G⁻¹ * Dᵀ) := by
    calc Matrix.trace (gcvResolutionMatrix A γ D)
        = Matrix.trace (A * (G⁻¹ * Aᵀ)) := rfl
      _ = Matrix.trace ((G⁻¹ * Aᵀ) * A) := Matrix.trace_mul_comm A (G⁻¹ * Aᵀ)
      _ = Matrix.trace (G⁻¹ * (Aᵀ * A)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (G⁻¹ * (G - γ • (Dᵀ * D))) := by rw [hAtA]
      _ = Matrix.trace (G⁻¹ * G - γ • (G⁻¹ * (Dᵀ * D))) := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
      _ = Matrix.trace (G⁻¹ * G) - γ * Matrix.trace (G⁻¹ * (Dᵀ * D)) := by
          rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace (1 : Matrix N N ℝ) - γ * Matrix.trace ((G⁻¹ * Dᵀ) * D) := by
          rw [nonsing_inv_mul G hGdet, Matrix.mul_assoc]
      _ = (Fintype.card N : ℝ) - γ * Matrix.trace (D * G⁻¹ * Dᵀ) := by
          rw [Matrix.trace_one, Matrix.trace_mul_comm (G⁻¹ * Dᵀ) D, Matrix.mul_assoc]
  rw [htr, hcard, sub_sub_cancel]

/-- Upper bound `trace (gcvResolutionMatrix A γ D) ≤ Fintype.card M` for `0 ≤ γ`,
positive definite `regGramMatrix A γ D`, and `Fintype.card M = Fintype.card N`. -/
theorem trace_gcvResolutionMatrix_le_card {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] {A : Matrix M N ℝ} {γ : ℝ} {D : Matrix K N ℝ} (hγ : 0 ≤ γ)
    (hG : (regGramMatrix A γ D).PosDef) (hcard : Fintype.card M = Fintype.card N) :
    Matrix.trace (gcvResolutionMatrix A γ D) ≤ (Fintype.card M : ℝ) := by
  have hQ_psd : (D * (regGramMatrix A γ D)⁻¹ * Dᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hG.inv.posSemidef.mul_mul_conjTranspose_same D
  have hsub : 0 ≤ (Fintype.card M : ℝ) - Matrix.trace (gcvResolutionMatrix A γ D) := by
    rw [card_sub_trace_gcvResolutionMatrix_eq hG hcard]
    exact mul_nonneg hγ hQ_psd.trace_nonneg
  linarith

/-- Strict upper bound `trace (gcvResolutionMatrix A γ D) < Fintype.card M` when `0 < γ`,
`regGramMatrix A γ D` is positive definite, `Fintype.card M = Fintype.card N`, and `D ≠ 0`. -/
theorem trace_gcvResolutionMatrix_lt_card {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq N] {A : Matrix M N ℝ} {γ : ℝ} {D : Matrix K N ℝ} (hγ : 0 < γ)
    (hG : (regGramMatrix A γ D).PosDef) (hcard : Fintype.card M = Fintype.card N)
    (hD : D ≠ 0) :
    Matrix.trace (gcvResolutionMatrix A γ D) < (Fintype.card M : ℝ) := by
  set G := regGramMatrix A γ D
  set Q := D * G⁻¹ * Dᵀ
  have hQ_psd : Q.PosSemidef := by
    simpa [Q, conjTranspose_eq_transpose_of_trivial] using
      hG.inv.posSemidef.mul_mul_conjTranspose_same D
  obtain ⟨k, j, hkj⟩ : ∃ k j, D k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (Matrix.ext h)
  let v : N → ℝ := D k
  have hv : v ≠ 0 := fun h ↦ hkj (congrFun h j)
  have hv_pos : 0 < dotProduct v (G⁻¹ *ᵥ v) := by
    simpa using hG.inv.dotProduct_mulVec_pos hv
  have hQkk : Q k k = dotProduct v (G⁻¹ *ᵥ v) := by
    rw [show Q k k = ((D * G⁻¹) * Dᵀ) k k from rfl, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [v]
    ring
  have hQ_tr : 0 < Q.trace :=
    lt_of_lt_of_le (hQkk ▸ hv_pos)
      (Finset.single_le_sum (fun i _ ↦ hQ_psd.diag_nonneg) (Finset.mem_univ k))
  have hsub : 0 < (Fintype.card M : ℝ) - Matrix.trace (gcvResolutionMatrix A γ D) := by
    rw [card_sub_trace_gcvResolutionMatrix_eq hG hcard]
    exact mul_pos hγ hQ_tr
  linarith

/-- Strict positivity of `gcvDenom A γ D` when `0 < γ`, `regGramMatrix A γ D` is positive definite,
`Fintype.card M = Fintype.card N`, and `D ≠ 0`. -/
theorem gcvDenom_pos {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    {A : Matrix M N ℝ} {γ : ℝ} {D : Matrix K N ℝ} (hγ : 0 < γ)
    (hG : (regGramMatrix A γ D).PosDef) (hcard : Fintype.card M = Fintype.card N)
    (hD : D ≠ 0) :
    0 < gcvDenom A γ D := by
  rw [gcvDenom_def]
  exact sq_pos_of_pos (sub_pos.mpr (trace_gcvResolutionMatrix_lt_card hγ hG hcard hD))

/-- Nonnegativity of `gcvFunctional A b γ D c`. -/
theorem gcvFunctional_nonneg {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix K N ℝ) (c : K → ℝ) :
    0 ≤ gcvFunctional A b γ D c := by
  rw [gcvFunctional_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (sq_nonneg _)

end GCV

/-! ### 3. Augmented least-squares system -/

section AugmentedLeastSquares

/-- Augmented least-squares system matrix stacking `A` above `Real.sqrt γ • D`. -/
noncomputable def augmentedMatrix {M N K : Type*}
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) : Matrix (M ⊕ K) N ℝ :=
  Matrix.of (Sum.elim A (Real.sqrt γ • D))

/-- Definitional expansion of `augmentedMatrix`. -/
theorem augmentedMatrix_def {M N K : Type*}
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) :
    augmentedMatrix A γ D = Matrix.of (Sum.elim A (Real.sqrt γ • D)) := rfl

/-- Top-block entry of `augmentedMatrix A γ D`. -/
@[simp, grind =] theorem augmentedMatrix_apply_inl {M N K : Type*}
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (m : M) (n : N) :
    augmentedMatrix A γ D (Sum.inl m) n = A m n := rfl

/-- Bottom-block entry of `augmentedMatrix A γ D`. -/
@[simp, grind =] theorem augmentedMatrix_apply_inr {M N K : Type*}
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (k : K) (n : N) :
    augmentedMatrix A γ D (Sum.inr k) n = Real.sqrt γ * D k n := rfl

/-- Entrywise formula for `augmentedMatrix A γ D`. -/
theorem augmentedMatrix_apply {M N K : Type*}
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (r : M ⊕ K) (n : N) :
    augmentedMatrix A γ D r n =
      Sum.elim (fun m ↦ A m n) (fun k ↦ Real.sqrt γ * D k n) r := by
  cases r <;> rfl

/-- Augmented right-hand side vector stacking `b` above `Real.sqrt γ • c`. -/
noncomputable def augmentedRhs {M K : Type*}
    (b : M → ℝ) (γ : ℝ) (c : K → ℝ) : M ⊕ K → ℝ :=
  Sum.elim b (Real.sqrt γ • c)

/-- Definitional expansion of `augmentedRhs`. -/
theorem augmentedRhs_def {M K : Type*} (b : M → ℝ) (γ : ℝ) (c : K → ℝ) :
    augmentedRhs b γ c = Sum.elim b (Real.sqrt γ • c) := rfl

/-- Top-block entry of `augmentedRhs b γ c`. -/
@[simp, grind =] theorem augmentedRhs_apply_inl {M K : Type*}
    (b : M → ℝ) (γ : ℝ) (c : K → ℝ) (m : M) :
    augmentedRhs b γ c (Sum.inl m) = b m := rfl

/-- Bottom-block entry of `augmentedRhs b γ c`. -/
@[simp, grind =] theorem augmentedRhs_apply_inr {M K : Type*}
    (b : M → ℝ) (γ : ℝ) (c : K → ℝ) (k : K) :
    augmentedRhs b γ c (Sum.inr k) = Real.sqrt γ * c k := rfl

/-- Entrywise formula for `augmentedRhs b γ c`. -/
theorem augmentedRhs_apply {M K : Type*}
    (b : M → ℝ) (γ : ℝ) (c : K → ℝ) (r : M ⊕ K) :
    augmentedRhs b γ c r = Sum.elim b (Real.sqrt γ • c) r := rfl

/-- Matrix-free forward action of `augmentedMatrix A γ D`. -/
theorem augmentedMatrix_mulVec {M N K : Type*} [Fintype N]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (x : N → ℝ) :
    augmentedMatrix A γ D *ᵥ x = Sum.elim (A *ᵥ x) (Real.sqrt γ • (D *ᵥ x)) := by
  ext r
  cases r with
  | inl m => simp [mulVec, dotProduct]
  | inr k => simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Matrix-free adjoint action of `(augmentedMatrix A γ D)ᵀ` on a block vector `y : M ⊕ K → ℝ`. -/
theorem augmentedMatrix_transpose_mulVec {M N K : Type*} [Fintype M] [Fintype K]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (y : M ⊕ K → ℝ) :
    (augmentedMatrix A γ D)ᵀ *ᵥ y =
      Aᵀ *ᵥ (y ∘ Sum.inl) + Real.sqrt γ • (Dᵀ *ᵥ (y ∘ Sum.inr)) := by
  ext n
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, augmentedMatrix_apply_inl,
    augmentedMatrix_apply_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

/-- Matrix-free adjoint action of `(augmentedMatrix A γ D)ᵀ` on `Sum.elim y₁ y₂`. -/
theorem augmentedMatrix_transpose_mulVec_elim {M N K : Type*} [Fintype M] [Fintype K]
    (A : Matrix M N ℝ) (γ : ℝ) (D : Matrix K N ℝ) (y₁ : M → ℝ) (y₂ : K → ℝ) :
    (augmentedMatrix A γ D)ᵀ *ᵥ Sum.elim y₁ y₂ = Aᵀ *ᵥ y₁ + Real.sqrt γ • (Dᵀ *ᵥ y₂) := by
  simpa using augmentedMatrix_transpose_mulVec A γ D (Sum.elim y₁ y₂)

/-- Equivalence of least-squares objectives: for `0 ≤ γ`,
`‖augmentedMatrix A γ D *ᵥ x - augmentedRhs b γ c‖_2^2 =
‖A *ᵥ x - b‖_2^2 + γ * ‖D *ᵥ x - c‖_2^2`. -/
theorem augmentedLeastSquares_eq {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (D : Matrix K N ℝ)
    (c : K → ℝ) (x : N → ℝ) :
    dotProduct (augmentedMatrix A γ D *ᵥ x - augmentedRhs b γ c)
        (augmentedMatrix A γ D *ᵥ x - augmentedRhs b γ c) =
      dotProduct (A *ᵥ x - b) (A *ᵥ x - b) + γ * dotProduct (D *ᵥ x - c) (D *ᵥ x - c) := by
  rw [augmentedMatrix_mulVec, augmentedRhs_def]
  have hsub : Sum.elim (A *ᵥ x) (Real.sqrt γ • (D *ᵥ x)) - Sum.elim b (Real.sqrt γ • c) =
      Sum.elim (A *ᵥ x - b) (Real.sqrt γ • (D *ᵥ x - c)) := by
    ext r
    cases r with
    | inl m => simp
    | inr k => simp [mul_sub]
  rw [hsub, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hγ]

/-- Normal-equation Gram matrix equivalence: for `0 ≤ γ`,
`(augmentedMatrix A γ D)ᵀ * augmentedMatrix A γ D = regGramMatrix A γ D`. -/
theorem augmentedGram_eq {M N K : Type*} [Fintype M] [Fintype K]
    (A : Matrix M N ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (D : Matrix K N ℝ) :
    (augmentedMatrix A γ D)ᵀ * augmentedMatrix A γ D = regGramMatrix A γ D := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, augmentedMatrix_apply_inl,
    augmentedMatrix_apply_inr, regGramMatrix_apply]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc (Real.sqrt γ * D k i) * (Real.sqrt γ * D k j)
      = (Real.sqrt γ * Real.sqrt γ) * (D k i * D k j) := by ring
    _ = γ * (D k i * D k j) := by rw [Real.mul_self_sqrt hγ]

end AugmentedLeastSquares

/-! ### 4. Golub–Kahan lower bidiagonalization and LSQR subspace optimality -/

section GolubKahanLSQR

/-- Extended `(j + 1)`-column left Golub–Kahan basis matrix `[U | uNext]`. -/
def lsqrLeftBasis {P j : ℕ} (U : Matrix (Fin P) (Fin j) ℝ) (uNext : Fin P → ℝ) :
    Matrix (Fin P) (Fin (j + 1)) ℝ :=
  Matrix.of fun p ↦ Fin.snoc (α := fun _ ↦ ℝ) (U p) (uNext p)

/-- Definitional expansion of `lsqrLeftBasis`. -/
theorem lsqrLeftBasis_def {P j : ℕ} (U : Matrix (Fin P) (Fin j) ℝ) (uNext : Fin P → ℝ) :
    lsqrLeftBasis U uNext = Matrix.of fun p ↦ Fin.snoc (α := fun _ ↦ ℝ) (U p) (uNext p) := rfl

/-- Leading `j` columns of `lsqrLeftBasis U uNext` agree with `U`. -/
@[simp, grind =] theorem lsqrLeftBasis_apply_castSucc {P j : ℕ} (U : Matrix (Fin P) (Fin j) ℝ)
    (uNext : Fin P → ℝ) (p : Fin P) (c : Fin j) :
    lsqrLeftBasis U uNext p c.castSucc = U p c :=
  show (Fin.snoc (U p) (uNext p) : Fin (j + 1) → ℝ) c.castSucc = U p c from
    Fin.snoc_castSucc _ _ _

/-- Last column of `lsqrLeftBasis U uNext` equals `uNext`. -/
@[simp, grind =] theorem lsqrLeftBasis_apply_last {P j : ℕ} (U : Matrix (Fin P) (Fin j) ℝ)
    (uNext : Fin P → ℝ) (p : Fin P) :
    lsqrLeftBasis U uNext p (Fin.last j) = uNext p :=
  show (Fin.snoc (U p) (uNext p) : Fin (j + 1) → ℝ) (Fin.last j) = uNext p from
    Fin.snoc_last _ _

/-- Entrywise formula for `lsqrLeftBasis`. -/
theorem lsqrLeftBasis_apply {P j : ℕ} (U : Matrix (Fin P) (Fin j) ℝ) (uNext : Fin P → ℝ)
    (p : Fin P) (c : Fin (j + 1)) :
    lsqrLeftBasis U uNext p c = Fin.snoc (α := fun _ ↦ ℝ) (U p) (uNext p) c := rfl

/-- Rectangular `(j + 1) × j` lower bidiagonal matrix `B_j` with main diagonal `α` and
subdiagonal `(β, βNext)`. -/
def lsqrBidiag {j : ℕ} (α : Fin j → ℝ) (β : Fin (j - 1) → ℝ) (βNext : ℝ) :
    Matrix (Fin (j + 1)) (Fin j) ℝ :=
  Matrix.of fun (r : Fin (j + 1)) (c : Fin j) ↦
    if (r : ℕ) = (c : ℕ) then α c
    else if (r : ℕ) = (c : ℕ) + 1 then
      if h : (c : ℕ) + 1 < j then β ⟨(c : ℕ), by omega⟩ else βNext
    else 0

/-- Definitional expansion of `lsqrBidiag`. -/
theorem lsqrBidiag_def {j : ℕ} (α : Fin j → ℝ) (β : Fin (j - 1) → ℝ) (βNext : ℝ) :
    lsqrBidiag α β βNext = Matrix.of fun (r : Fin (j + 1)) (c : Fin j) ↦
      if (r : ℕ) = (c : ℕ) then α c
      else if (r : ℕ) = (c : ℕ) + 1 then
        if h : (c : ℕ) + 1 < j then β ⟨(c : ℕ), by omega⟩ else βNext
      else 0 := rfl

/-- Top `j × j` block of `lsqrBidiag α β βNext` equals `Matrix.lowerBidiag α β`. -/
@[simp, grind =] theorem lsqrBidiag_apply_castSucc {j : ℕ} (α : Fin j → ℝ)
    (β : Fin (j - 1) → ℝ) (βNext : ℝ) (r c : Fin j) :
    lsqrBidiag α β βNext r.castSucc c = Matrix.lowerBidiag α β r c := by
  by_cases h1 : (r : ℕ) = (c : ℕ)
  · rcases Fin.ext h1 with rfl
    simp [lsqrBidiag]
  · by_cases h2 : (r : ℕ) = (c : ℕ) + 1
    · have hlt : (c : ℕ) + 1 < j := h2 ▸ r.isLt
      rw [Matrix.lowerBidiag_apply_of_eq_add_one α β h2]
      simp [lsqrBidiag, h2, hlt]
    · rw [Matrix.lowerBidiag_apply_ne α β ⟨h1, h2⟩]
      simp [lsqrBidiag, h1, h2]

/-- Bottom row `Fin.last j` of `lsqrBidiag α β βNext`. -/
@[simp, grind =] theorem lsqrBidiag_apply_last {j : ℕ} (α : Fin j → ℝ)
    (β : Fin (j - 1) → ℝ) (βNext : ℝ) (c : Fin j) :
    lsqrBidiag α β βNext (Fin.last j) c = if (c : ℕ) + 1 = j then βNext else 0 := by
  have hc : (c : ℕ) < j := c.isLt
  have hne : (j : ℕ) ≠ (c : ℕ) := by omega
  by_cases h1 : (c : ℕ) + 1 = j
  · simp [lsqrBidiag, hne, h1]
  · have hne2 : (j : ℕ) ≠ (c : ℕ) + 1 := by omega
    simp [lsqrBidiag, hne, hne2, h1]

/-- Off-band entries of `lsqrBidiag α β βNext` vanish. -/
theorem lsqrBidiag_apply_of_ne {j : ℕ} (α : Fin j → ℝ) (β : Fin (j - 1) → ℝ) (βNext : ℝ)
    {r : Fin (j + 1)} {c : Fin j} (hrc : (r : ℕ) ≠ (c : ℕ) ∧ (r : ℕ) ≠ (c : ℕ) + 1) :
    lsqrBidiag α β βNext r c = 0 := by
  simp [lsqrBidiag, hrc.1, hrc.2]

/-- `lsqrBidiag α β βNext` is lower bidiagonal. -/
theorem isLowerBidiagonal_lsqrBidiag {j : ℕ} (α : Fin j → ℝ) (β : Fin (j - 1) → ℝ)
    (βNext : ℝ) : (lsqrBidiag α β βNext).IsLowerBidiagonal :=
  fun _ _ hrc ↦ lsqrBidiag_apply_of_ne α β βNext hrc

/-- Orthonormality of the extended left Golub–Kahan basis `lsqrLeftBasis U uNext`. -/
theorem lsqrLeftBasis_orthonormal {P j : ℕ} {U : Matrix (Fin P) (Fin j) ℝ}
    {uNext : Fin P → ℝ} (hU : Uᵀ * U = 1) (horth : Uᵀ *ᵥ uNext = 0)
    (hnorm : dotProduct uNext uNext = 1) :
    (lsqrLeftBasis U uNext)ᵀ * lsqrLeftBasis U uNext = 1 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  induction r using Fin.lastCases with
  | last =>
    induction s using Fin.lastCases with
    | last => simpa [dotProduct] using hnorm
    | cast c =>
      have hne : Fin.last j ≠ c.castSucc := (Fin.castSucc_ne_last c).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hc := congrFun horth c
      simpa [mulVec, dotProduct, mul_comm] using hc
  | cast r =>
    induction s using Fin.lastCases with
    | last =>
      have hne : r.castSucc ≠ Fin.last j := Fin.castSucc_ne_last r
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hr := congrFun horth r
      simpa [mulVec, dotProduct] using hr
    | cast c =>
      have hrc := Matrix.ext_iff.mpr hU r c
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hrc

/-- Golub–Kahan lower bidiagonal factorization
`Ahat * V = lsqrLeftBasis U uNext * lsqrBidiag α β βNext`. -/
theorem lsqr_bidiag_factorization {P N j : ℕ}
    {Ahat : Matrix (Fin P) (Fin N) ℝ} {bhat : Fin P → ℝ}
    {U : Matrix (Fin P) (Fin j) ℝ} {V : Matrix (Fin N) (Fin j) ℝ}
    {α : Fin j → ℝ} {β₁ : ℝ} {β : Fin (j - 1) → ℝ} {βNext : ℝ} {uNext : Fin P → ℝ}
    (hGK : Matrix.IsGolubKahanBidiag Ahat bhat U V α β₁ β βNext uNext) (hj : 0 < j) :
    Ahat * V = lsqrLeftBasis U uNext * lsqrBidiag α β βNext := by
  rw [hGK.mul_V_eq_of_pos hj]
  ext p c
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [lsqrLeftBasis_apply_castSucc, lsqrBidiag_apply_castSucc, lsqrLeftBasis_apply_last,
    lsqrBidiag_apply_last]
  refine congrArg₂ (· + ·) rfl ?_
  by_cases hc : (c : ℕ) + 1 = j
  · have hceq : c = ⟨j - 1, Nat.sub_one_lt_of_lt hj⟩ := Fin.ext (by dsimp; omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), hceq, Pi.single_eq_same, mul_one, mul_comm]
  · have hcne : c ≠ ⟨j - 1, Nat.sub_one_lt_of_lt hj⟩ := fun h ↦
      hc (by have := congrArg Fin.val h; dsimp at this; omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), Pi.single_eq_of_ne hcne, mul_zero, mul_zero]

private theorem dotProduct_mulVec_of_transpose_mul_self {P Q : ℕ}
    {M : Matrix (Fin P) (Fin Q) ℝ} (hM : Mᵀ * M = 1) (z : Fin Q → ℝ) :
    dotProduct (M *ᵥ z) (M *ᵥ z) = dotProduct z z := by
  calc dotProduct (M *ᵥ z) (M *ᵥ z)
      = dotProduct (z ᵥ* Mᵀ) (M *ᵥ z) := by rw [vecMul_transpose]
    _ = dotProduct z (Mᵀ *ᵥ (M *ᵥ z)) := (dotProduct_mulVec _ _ _).symm
    _ = dotProduct z ((Mᵀ * M) *ᵥ z) := by rw [mulVec_mulVec]
    _ = dotProduct z z := by rw [hM, one_mulVec]

/-- Residual norm equivalence between the full Krylov iterate `V *ᵥ y` and the `(j + 1) × j`
bidiagonal least-squares problem `lsqrBidiag α β βNext *ᵥ y - β₁ • e₀`. -/
theorem lsqr_residual_eq_bidiag_residual {P N j : ℕ}
    {Ahat : Matrix (Fin P) (Fin N) ℝ} {bhat : Fin P → ℝ}
    {U : Matrix (Fin P) (Fin j) ℝ} {V : Matrix (Fin N) (Fin j) ℝ}
    {α : Fin j → ℝ} {β₁ : ℝ} {β : Fin (j - 1) → ℝ} {βNext : ℝ} {uNext : Fin P → ℝ}
    (hGK : Matrix.IsGolubKahanBidiag Ahat bhat U V α β₁ β βNext uNext) (hj : 0 < j)
    (huNext : dotProduct uNext uNext = 1) (y : Fin j → ℝ) :
    dotProduct (Ahat *ᵥ (V *ᵥ y) - bhat) (Ahat *ᵥ (V *ᵥ y) - bhat) =
      dotProduct (lsqrBidiag α β βNext *ᵥ y - β₁ • Pi.single ⟨0, Nat.succ_pos j⟩ 1)
        (lsqrBidiag α β βNext *ᵥ y - β₁ • Pi.single ⟨0, Nat.succ_pos j⟩ 1) := by
  set e₀ : Fin (j + 1) → ℝ := Pi.single ⟨0, Nat.succ_pos j⟩ 1
  have hU₁ : (lsqrLeftBasis U uNext)ᵀ * lsqrLeftBasis U uNext = 1 :=
    lsqrLeftBasis_orthonormal hGK.transpose_U_mul_self hGK.transpose_U_mulVec_uNext huNext
  have hbhat : bhat = lsqrLeftBasis U uNext *ᵥ (β₁ • e₀) := by
    rw [← hGK.smul_col_zero hj, mulVec_smul]
    refine congrArg (β₁ • ·) ?_
    ext p
    rw [mulVec_single_one, col_apply, col_apply,
      show (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) = (⟨0, hj⟩ : Fin j).castSucc from rfl,
      lsqrLeftBasis_apply_castSucc]
  have hres : Ahat *ᵥ (V *ᵥ y) - bhat =
      lsqrLeftBasis U uNext *ᵥ (lsqrBidiag α β βNext *ᵥ y - β₁ • e₀) := by
    rw [mulVec_mulVec, lsqr_bidiag_factorization hGK hj, ← mulVec_mulVec, hbhat, mulVec_sub]
  rw [hres, dotProduct_mulVec_of_transpose_mul_self hU₁]

/-- LSQR Krylov subspace optimality: `y` minimizes `‖lsqrBidiag α β βNext *ᵥ y - β₁ • e₀‖_2^2`
over `Fin j → ℝ` if and only if `V *ᵥ y` minimizes `‖Ahat *ᵥ x - bhat‖_2^2` over the Krylov
subspace `{x | ∃ z, x = V *ᵥ z}`. -/
theorem lsqr_subspace_min_iff {P N j : ℕ}
    {Ahat : Matrix (Fin P) (Fin N) ℝ} {bhat : Fin P → ℝ}
    {U : Matrix (Fin P) (Fin j) ℝ} {V : Matrix (Fin N) (Fin j) ℝ}
    {α : Fin j → ℝ} {β₁ : ℝ} {β : Fin (j - 1) → ℝ} {βNext : ℝ} {uNext : Fin P → ℝ}
    (hGK : Matrix.IsGolubKahanBidiag Ahat bhat U V α β₁ β βNext uNext) (hj : 0 < j)
    (huNext : dotProduct uNext uNext = 1) (y : Fin j → ℝ) :
    (∀ z : Fin j → ℝ,
      dotProduct (lsqrBidiag α β βNext *ᵥ y - β₁ • Pi.single ⟨0, Nat.succ_pos j⟩ 1)
        (lsqrBidiag α β βNext *ᵥ y - β₁ • Pi.single ⟨0, Nat.succ_pos j⟩ 1) ≤
      dotProduct (lsqrBidiag α β βNext *ᵥ z - β₁ • Pi.single ⟨0, Nat.succ_pos j⟩ 1)
        (lsqrBidiag α β βNext *ᵥ z - β₁ • Pi.single ⟨0, Nat.succ_pos j⟩ 1)) ↔
    (∀ x : Fin N → ℝ, x ∈ {x | ∃ z : Fin j → ℝ, x = V *ᵥ z} →
      dotProduct (Ahat *ᵥ (V *ᵥ y) - bhat) (Ahat *ᵥ (V *ᵥ y) - bhat) ≤
      dotProduct (Ahat *ᵥ x - bhat) (Ahat *ᵥ x - bhat)) := by
  constructor
  · intro hy x hx
    obtain ⟨z, rfl⟩ := Set.mem_ofPred_eq.mp hx
    rw [lsqr_residual_eq_bidiag_residual hGK hj huNext y,
      lsqr_residual_eq_bidiag_residual hGK hj huNext z]
    exact hy z
  · intro hx z
    rw [← lsqr_residual_eq_bidiag_residual hGK hj huNext y,
      ← lsqr_residual_eq_bidiag_residual hGK hj huNext z]
    exact hx (V *ᵥ z) (Set.mem_ofPred_eq.mpr ⟨z, rfl⟩)

end GolubKahanLSQR

/-! ### 5. Intended-domain non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for the shifted Tikhonov normal equations, GCV denominator positivity,
and 2-step Golub–Kahan / LSQR factorization on non-diagonal operators. -/
theorem exists_gcv_and_lsqr_witnesses :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (γ : ℝ)
        (D : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ),
      0 < γ ∧ D ≠ 0 ∧ (regGramMatrix A γ D).PosDef ∧
      0 < gcvDenom A γ D ∧ 0 ≤ gcvFunctional A b γ D c) ∧
    (∃ (Ahat : Matrix (Fin 3) (Fin 2) ℝ) (bhat : Fin 3 → ℝ)
        (U : Matrix (Fin 3) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
        (α : Fin 2 → ℝ) (β₁ : ℝ) (β : Fin 1 → ℝ) (βNext : ℝ) (uNext : Fin 3 → ℝ),
      Matrix.IsGolubKahanBidiag Ahat bhat U V α β₁ β βNext uNext ∧
      dotProduct uNext uNext = 1 ∧ β 0 ≠ 0 ∧ βNext ≠ 0 ∧
      Ahat * V = lsqrLeftBasis U uNext * lsqrBidiag α β βNext) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    let b : Fin 2 → ℝ := ![3, 1]
    let c : Fin 2 → ℝ := ![1, 0]
    have hγ : (0 : ℝ) < 1 := zero_lt_one
    have hD : D ≠ 0 := by
      intro h
      have h00 := Matrix.ext_iff.mpr h 0 0
      simp [D] at h00
    have hker : ∀ x : Fin 2 → ℝ, A *ᵥ x = 0 → D *ᵥ x = 0 → x = 0 := by
      intro x _ hDx
      have h0 := congrFun hDx 0
      have h1 := congrFun hDx 1
      simp [D, mulVec, dotProduct] at h0 h1
      ext i
      match i with
      | ⟨0, _⟩ => simp; linarith
      | ⟨1, _⟩ => simp; linarith
    have hG : (regGramMatrix A 1 D).PosDef := regGramMatrix_posDef hγ hker
    exact ⟨A, b, 1, D, c, hγ, hD, hG, gcvDenom_pos hγ hG rfl hD,
      gcvFunctional_nonneg A b 1 D c⟩
  · let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let uNext : Fin 3 → ℝ := ![0, 0, 1]
    let α : Fin 2 → ℝ := ![2, 3]
    let β : Fin 1 → ℝ := ![1]
    let Ahat : Matrix (Fin 3) (Fin 2) ℝ := !![2, 0; 1, 3; 0, 4]
    let bhat : Fin 3 → ℝ := ![5, 0, 0]
    have hUU : Uᵀ * U = 1 := by
      ext i k
      match i, k with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [U, Matrix.mul_apply, Fin.sum_univ_three]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [U, Matrix.mul_apply, Fin.sum_univ_three]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [U, Matrix.mul_apply, Fin.sum_univ_three]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [U, Matrix.mul_apply, Fin.sum_univ_three]
    have hcol0 : ∀ h : 0 < 2, (5 : ℝ) • U.col ⟨0, h⟩ = bhat := by
      intro h
      ext i
      match i with
      | ⟨0, _⟩ => simp [U, bhat]
      | ⟨1, _⟩ => simp [U, bhat]
      | ⟨2, _⟩ => simp [U, bhat]
    have horth : Uᵀ *ᵥ uNext = 0 := by
      ext i
      match i with
      | ⟨0, _⟩ => simp [U, uNext, mulVec, dotProduct, Fin.sum_univ_three]
      | ⟨1, _⟩ => simp [U, uNext, mulVec, dotProduct, Fin.sum_univ_three]
    have hAV : Ahat * (1 : Matrix (Fin 2) (Fin 2) ℝ) = U * Matrix.lowerBidiag α β +
        (4 : ℝ) • Matrix.vecMulVec uNext
          (Pi.single (⟨2 - 1, Nat.sub_one_lt_of_lt (by decide : 0 < 2)⟩ : Fin 2) (1 : ℝ)) := by
      rw [Matrix.mul_one]
      ext p c
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two]
      match p, c with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [Ahat, U, uNext, α, Matrix.lowerBidiag_apply_self]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [Ahat, U, uNext, Matrix.lowerBidiag_apply_ne]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [Ahat, U, uNext, β, Matrix.lowerBidiag_apply_of_eq_add_one]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [Ahat, U, uNext, α, Matrix.lowerBidiag_apply_self]
      | ⟨2, _⟩, ⟨0, _⟩ => simp [Ahat, U, uNext]
      | ⟨2, _⟩, ⟨1, _⟩ => simp [Ahat, U, uNext]
    have hAtU : Ahatᵀ * U = (1 : Matrix (Fin 2) (Fin 2) ℝ) * (Matrix.lowerBidiag α β)ᵀ := by
      rw [Matrix.one_mul]
      ext c k
      match c, k with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp [Ahat, U, α, Matrix.mul_apply, Fin.sum_univ_three, Matrix.lowerBidiag_apply_self]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp [Ahat, U, β, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.lowerBidiag_apply_of_eq_add_one]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp [Ahat, U, Matrix.mul_apply, Fin.sum_univ_three, Matrix.lowerBidiag_apply_ne]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp [Ahat, U, α, Matrix.mul_apply, Fin.sum_univ_three, Matrix.lowerBidiag_apply_self]
    have hGK : Matrix.IsGolubKahanBidiag Ahat bhat U (1 : Matrix (Fin 2) (Fin 2) ℝ)
        α 5 β 4 uNext :=
      ⟨hUU, by simp, hcol0, horth, by simpa using hAV, hAtU⟩
    have huNext : dotProduct uNext uNext = 1 := by
      simp [uNext, dotProduct, Fin.sum_univ_three]
    exact ⟨Ahat, bhat, U, (1 : Matrix (Fin 2) (Fin 2) ℝ), α, 5, β, 4, uNext, hGK, huNext,
      by simp [β], by norm_num, lsqr_bidiag_factorization hGK (by decide)⟩

end Witnesses

end Papers.arxiv_2608_17123
