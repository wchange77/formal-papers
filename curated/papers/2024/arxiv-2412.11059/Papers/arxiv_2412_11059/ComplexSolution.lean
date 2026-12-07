module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk. Safique Ahmad, Neha Bhadala, "On the
   specific solutions of reduced biquaternion equality constrained least squares problem and
   their relative forward error bound", arXiv:2412.11059, https://arxiv.org/abs/2412.11059.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11059.Preliminaries
public import Papers.arxiv_2412_11059.ConstrainedLeastSquaresPerturbation

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complex Solutions and Perturbation Sensitivity for the RBLSE Problem

This module formalizes Sections 4 and 5 (complex RBLSE solution, perturbation sensitivity,
Algorithm 2, and exact recovery) of `arXiv:2412.11059` under standard Lean axioms, together
with a concrete counterexample illustrating the role of stacked full column rank in the
perturbation bound and a non-degenerate intended-domain witness.

## Main declarations

- `Papers.«arxiv-2412.11059».IsComplexRBLSESol`,
  `Papers.«arxiv-2412.11059».IsMinNormComplexRBLSESol`,
  `Papers.«arxiv-2412.11059».IsComplexRBLSEResidualPair`: variational complex RBLSE and
  minimum-Frobenius-norm predicates and the equivalent residual-pair formulation.
- `Papers.«arxiv-2412.11059».isComplexRBLSESol_iff_isLSESol`,
  `Papers.«arxiv-2412.11059».isMinNormComplexRBLSESol_iff_isMinNormLSESol`,
  `Papers.«arxiv-2412.11059».exists_qr_conjTranspose_complexColRep`,
  `Papers.«arxiv-2412.11059».complex_rblse_unique_minNorm_qr`: algebraic reduction to the
  associated complex LSE problem, QR factorization of `(complexColRep C)ᴴ`, and uniqueness of the
  minimum-Frobenius-norm QR solution.
- `Papers.«arxiv-2412.11059».complexNullProj`, `Papers.«arxiv-2412.11059».complexAuxL`,
  `Papers.«arxiv-2412.11059».complexCondB`, `Papers.«arxiv-2412.11059».complexCondA`,
  `Papers.«arxiv-2412.11059».complexRBLSESol`, `Papers.«arxiv-2412.11059».complexResidual`,
  `Papers.«arxiv-2412.11059».complexRelBoundCoeff`: null-space closed form and conditioning
  quantities for the complex RBLSE problem.
- `Papers.«arxiv-2412.11059».exists_complex_rblse_perturbation_abs_bound`,
  `Papers.«arxiv-2412.11059».exists_complex_rblse_perturbation_rel_bound`,
  `Papers.«arxiv-2412.11059».exists_isBigO_complex_rblse_perturbation_rel_bound`: normwise
  absolute, relative, and `O(ε²)` forward-error perturbation bounds for the complex RBLSE
  solution.
- `Papers.«arxiv-2412.11059».complex_rblse_perturbation_counterexample`: concrete `5 × 4`
  reduced-biquaternion counterexample showing that the perturbation bound fails without stacked
  full column rank `(Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n`.
- `Papers.«arxiv-2412.11059».complexRBLSEAlgorithm`,
  `Papers.«arxiv-2412.11059».complexRBLSEAlgorithm_exact_recovery`,
  `Papers.«arxiv-2412.11059».exists_nondegenerate_complex_rblse_witness`: QR-based complex RBLSE
  algorithm, exact recovery of planted complex solutions, and non-degenerate witness inhabiting
  every hypothesis simultaneously.

## Source correspondence

Source: `RBLSE_Revision_cleaned.tex` (`arXiv:2412.11059`).

- `\label{sec3}`, `\label{eq4.1}`, `\label{eq4.2}`, `\label{eq5.1}`, `\label{eq5.2}`:
  `IsComplexRBLSESol`, `IsMinNormComplexRBLSESol`, `isComplexRBLSESol_iff_isLSESol`,
  `isMinNormComplexRBLSESol_iff_isMinNormLSESol`.
- `\label{thm4.3}`, `\label{eq5.3}`, `\label{eq5.4}`, `\label{eq5.5}`:
  `exists_qr_conjTranspose_complexColRep`, `complex_rblse_unique_minNorm_qr`,
  `isMinNormComplexRBLSESol_iff_eq_qrLSESol`.
- `\label{rdeta2}`, `\label{deta1}`, `\label{per1}`, `\label{prper2}`:
  `complexColRep_norm_le_of_perturbation`, `exists_complex_rblse_perturbation_abs_bound`.
- `\label{thm4.7}`, `\label{ucl}`: `complexNullProj`, `complexAuxL`, `complexCondB`,
  `complexCondA`, `complexRBLSESol`, `complexResidual`, `complexRelBoundCoeff`,
  `exists_complex_rblse_perturbation_rel_bound`,
  `exists_isBigO_complex_rblse_perturbation_rel_bound`.
- `\label{alg1}`: `complexRBLSEAlgorithm`, `complexRBLSEAlgorithm_eq_complexRBLSESol`,
  `isMinNormComplexRBLSESol_complexRBLSEAlgorithm`.
- `\label{ex1}`(b): `IsComplexRBLSEResidualPair`, `isComplexRBLSEResidualPair_iff`,
  `norm_sub_add_eq_zero_of_isComplexRBLSEResidualPair`,
  `norm_constraint_sub_eq_zero_of_isComplexRBLSEResidualPair`.
- `\label{ex1.1}`: `exists_complex_rblse_perturbation_rel_bound`,
  `exists_isBigO_complex_rblse_perturbation_rel_bound`.
- `\label{ex4.1}`: `complexRBLSEAlgorithm_exact_recovery`,
  `complexRBLSEAlgorithm_recovery_error_zero`, `complexRBLSEAlgorithm_exact_recovery_ofReal`,
  `complexRBLSEAlgorithm_recovery_error_zero_ofReal`.

## Formalization notes

In `\label{thm4.7}` (`\label{ucl}`), the relative forward-error bound applies Cox and Higham
(1999, Equation 4.11) to the complex LSE reduction
`(complexColRep A, complexColRep B, complexColRep C, complexColRep D)`. When
`(complexColRep C).rank = 2 * p` holds without the stacked full column rank condition
`(Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n`, the bound `\eqref{ucl}`
need not hold even when `m ≥ n + d` and `A ≠ 0`, `C ≠ 0`, and `X_{CL} ≠ 0`, as shown by
`complex_rblse_perturbation_counterexample`. Adding
`(Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n` together with the routine
nonzero denominator guards `A ≠ 0`, `C ≠ 0`, and `complexRBLSESol A B C D ≠ 0` restores the
perturbation bound in `exists_complex_rblse_perturbation_rel_bound` and
`exists_isBigO_complex_rblse_perturbation_rel_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2412_11059

open scoped Matrix ComplexOrder Matrix.Norms.Frobenius Papers.arxiv_2412_11059

/-! ### 1. Variational Formulation and Residual Equivalence -/

section VariationalProblem

/-- A complex matrix `X : Matrix (Fin n) (Fin d) ℂ` is a complex solution to the reduced
biquaternion equality-constrained least-squares (RBLSE) problem for `(A, B, C, D)` if
`C * ofComplexMat X = D` and `‖A * ofComplexMat X - B‖_F ≤ ‖A * ofComplexMat Y - B‖_F` for all
feasible `Y : Matrix (Fin n) (Fin d) ℂ`. -/
def IsComplexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) : Prop :=
  C * ofComplexMat X = D ∧
    ∀ Y : Matrix (Fin n) (Fin d) ℂ, C * ofComplexMat Y = D →
      ‖A * ofComplexMat X - B‖ ≤ ‖A * ofComplexMat Y - B‖

/-- Definitional expansion of `IsComplexRBLSESol`. -/
theorem isComplexRBLSESol_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) :
    IsComplexRBLSESol A B C D X ↔
      C * ofComplexMat X = D ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℂ, C * ofComplexMat Y = D →
          ‖A * ofComplexMat X - B‖ ≤ ‖A * ofComplexMat Y - B‖ := Iff.rfl

/-- Simplification characterization of `IsComplexRBLSESol`. -/
@[simp, grind =] theorem isComplexRBLSESol_iff {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℂ} :
    IsComplexRBLSESol A B C D X ↔
      C * ofComplexMat X = D ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℂ, C * ofComplexMat Y = D →
          ‖A * ofComplexMat X - B‖ ≤ ‖A * ofComplexMat Y - B‖ := Iff.rfl

/-- A complex matrix `X : Matrix (Fin n) (Fin d) ℂ` is a minimum-Frobenius-norm complex RBLSE
solution for `(A, B, C, D)` if it solves the complex RBLSE problem and minimizes `‖X‖_F` among all
complex RBLSE solutions. -/
def IsMinNormComplexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) : Prop :=
  IsComplexRBLSESol A B C D X ∧
    ∀ Y : Matrix (Fin n) (Fin d) ℂ, IsComplexRBLSESol A B C D Y → ‖X‖ ≤ ‖Y‖

/-- Definitional expansion of `IsMinNormComplexRBLSESol`. -/
theorem isMinNormComplexRBLSESol_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) :
    IsMinNormComplexRBLSESol A B C D X ↔
      IsComplexRBLSESol A B C D X ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℂ, IsComplexRBLSESol A B C D Y → ‖X‖ ≤ ‖Y‖ := Iff.rfl

/-- Simplification characterization of `IsMinNormComplexRBLSESol`. -/
@[simp, grind =] theorem isMinNormComplexRBLSESol_iff {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℂ} :
    IsMinNormComplexRBLSESol A B C D X ↔
      IsComplexRBLSESol A B C D X ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℂ, IsComplexRBLSESol A B C D Y → ‖X‖ ≤ ‖Y‖ := Iff.rfl

/-- Residual-pair formulation of the complex RBLSE problem: `(X, Rc)` satisfies `A * X = B + Rc`,
`C * X = D`, and minimizes `‖Rc‖_F` over all pairs `(Y, S)` satisfying `A * Y = B + S` and
`C * Y = D`. -/
def IsComplexRBLSEResidualPair {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) (Rc : Matrix (Fin m) (Fin d) ReducedBiquat) : Prop :=
  A * ofComplexMat X = B + Rc ∧ C * ofComplexMat X = D ∧
    ∀ (Y : Matrix (Fin n) (Fin d) ℂ) (S : Matrix (Fin m) (Fin d) ReducedBiquat),
      A * ofComplexMat Y = B + S → C * ofComplexMat Y = D → ‖Rc‖ ≤ ‖S‖

/-- Definitional expansion of `IsComplexRBLSEResidualPair`. -/
theorem isComplexRBLSEResidualPair_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) (Rc : Matrix (Fin m) (Fin d) ReducedBiquat) :
    IsComplexRBLSEResidualPair A B C D X Rc ↔
      A * ofComplexMat X = B + Rc ∧ C * ofComplexMat X = D ∧
        ∀ (Y : Matrix (Fin n) (Fin d) ℂ) (S : Matrix (Fin m) (Fin d) ReducedBiquat),
          A * ofComplexMat Y = B + S → C * ofComplexMat Y = D → ‖Rc‖ ≤ ‖S‖ := Iff.rfl

/-- Equivalence between the residual-pair formulation `(X, Rc)` and the variational complex RBLSE
formulation `IsComplexRBLSESol`. -/
@[simp, grind =] theorem isComplexRBLSEResidualPair_iff {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℂ} {Rc : Matrix (Fin m) (Fin d) ReducedBiquat} :
    IsComplexRBLSEResidualPair A B C D X Rc ↔
      Rc = A * ofComplexMat X - B ∧ IsComplexRBLSESol A B C D X := by
  constructor
  · rintro ⟨hAX, hCX, hmin⟩
    have hRc : Rc = A * ofComplexMat X - B := by rw [hAX, add_sub_cancel_left]
    refine ⟨hRc, hCX, fun Y hCY ↦ ?_⟩
    simpa only [hRc] using hmin Y (A * ofComplexMat Y - B) (by abel) hCY
  · rintro ⟨hRc, hCX, hmin⟩
    refine ⟨by rw [hRc]; abel, hCX, fun Y S hAY hCY ↦ ?_⟩
    have hS : S = A * ofComplexMat Y - B := by rw [hAY, add_sub_cancel_left]
    rw [hRc, hS]
    exact hmin Y hCY

/-- Any residual pair `(X, Rc)` for the complex RBLSE problem satisfies `‖A * X - (B + Rc)‖_F = 0`.
-/
theorem norm_sub_add_eq_zero_of_isComplexRBLSEResidualPair {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℂ} {Rc : Matrix (Fin m) (Fin d) ReducedBiquat}
    (h : IsComplexRBLSEResidualPair A B C D X Rc) :
    ‖A * ofComplexMat X - (B + Rc)‖ = 0 := by
  rw [h.1, sub_self, norm_zero]

/-- Any residual pair `(X, Rc)` for the complex RBLSE problem satisfies `‖C * X - D‖_F = 0`. -/
theorem norm_constraint_sub_eq_zero_of_isComplexRBLSEResidualPair {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℂ} {Rc : Matrix (Fin m) (Fin d) ReducedBiquat}
    (h : IsComplexRBLSEResidualPair A B C D X Rc) :
    ‖C * ofComplexMat X - D‖ = 0 := by
  rw [h.2.1, sub_self, norm_zero]

end VariationalProblem

/-! ### 2. Complex LSE Reduction and QR Closed-Form Uniqueness -/

section QRReduction

/-- A complex matrix `X : Matrix (Fin n) (Fin d) ℂ` solves the complex RBLSE problem for
`(A, B, C, D)` if and only if it solves the associated complex LSE problem for
`(complexColRep A, complexColRep B, complexColRep C, complexColRep D)`. -/
theorem isComplexRBLSESol_iff_isLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) :
    IsComplexRBLSESol A B C D X ↔
      IsLSESol (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D) X := by
  rw [isComplexRBLSESol_iff, isLSESol_iff]
  simp only [mul_ofComplexMat_eq_iff, frobenius_mul_ofComplexMat_sub]

/-- A complex matrix `X : Matrix (Fin n) (Fin d) ℂ` is a minimum-Frobenius-norm complex RBLSE
solution for `(A, B, C, D)` if and only if it is a minimum-Frobenius-norm solution of the
associated complex LSE problem. -/
theorem isMinNormComplexRBLSESol_iff_isMinNormLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℂ) :
    IsMinNormComplexRBLSESol A B C D X ↔
      IsMinNormLSESol (complexColRep A) (complexColRep B) (complexColRep C)
        (complexColRep D) X := by
  simp only [isMinNormComplexRBLSESol_iff, isMinNormLSESol_iff, isComplexRBLSESol_iff_isLSESol]

/-- Under full row rank `(complexColRep C).rank = 2 * p`, `2 * p ≤ n` and `(complexColRep C)ᴴ`
admits a unitary QR factorization `(complexColRep C)ᴴ = Q * vStackNat (n := n) R 0` with `R`
upper triangular and invertible (`IsUnit R`). -/
theorem exists_qr_conjTranspose_complexColRep {p n : ℕ}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} (hC : (complexColRep C).rank = 2 * p) :
    2 * p ≤ n ∧
      ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ),
        Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ R.IsUpperTriangular ∧ IsUnit R ∧
        (complexColRep C)ᴴ = Q * vStackNat (n := n) R 0 :=
  exists_qr_conjTranspose_of_fullRowRank hC

/-- Unique minimum-Frobenius-norm QR solution characterization for the complex RBLSE problem:
assuming full row rank `(complexColRep C).rank = 2 * p`, unitary `Q`, nonsingular upper-triangular
`R` with `(complexColRep C)ᴴ = Q * vStackNat (n := n) R 0`, and column partition
`complexColRep A * Q = hStackNat (n := n) P₁ P₂`, `X` is a minimum-norm complex RBLSE solution if
and only if it equals the explicit QR closed form. -/
theorem complex_rblse_unique_minNorm_qr {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ)
    (P₁ : Matrix (Fin (2 * m)) (Fin (2 * p)) ℂ)
    (P₂ : Matrix (Fin (2 * m)) (Fin (n - 2 * p)) ℂ)
    (hC : (complexColRep C).rank = 2 * p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : (complexColRep C)ᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : complexColRep A * Q = hStackNat (n := n) P₁ P₂) :
    ∀ X : Matrix (Fin n) (Fin d) ℂ,
      IsMinNormComplexRBLSESol A B C D X ↔
        X = Q * vStackNat (n := n) ((Rᴴ)⁻¹ * complexColRep D)
          (P₂.pinv * (complexColRep B - P₁ * ((Rᴴ)⁻¹ * complexColRep D))) := by
  intro X
  rw [isMinNormComplexRBLSESol_iff_isMinNormLSESol,
    complex_lse_unique_minNorm_qr (complexColRep A) (complexColRep B) (complexColRep C)
      (complexColRep D) Q R P₁ P₂ hC hQ hR_tri hR hQR hAQ X,
    qrLSESol_def]

/-- Equivalent `qrLSESol` presentation of the unique minimum-Frobenius-norm complex RBLSE
characterization. -/
theorem isMinNormComplexRBLSESol_iff_eq_qrLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ)
    (P₁ : Matrix (Fin (2 * m)) (Fin (2 * p)) ℂ)
    (P₂ : Matrix (Fin (2 * m)) (Fin (n - 2 * p)) ℂ)
    (hC : (complexColRep C).rank = 2 * p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : (complexColRep C)ᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : complexColRep A * Q = hStackNat (n := n) P₁ P₂)
    (X : Matrix (Fin n) (Fin d) ℂ) :
    IsMinNormComplexRBLSESol A B C D X ↔
      X = qrLSESol Q R P₁ P₂ (complexColRep B) (complexColRep D) := by
  rw [complex_rblse_unique_minNorm_qr A B C D Q R P₁ P₂ hC hQ hR_tri hR hQR hAQ X, qrLSESol_def]

end QRReduction

/-! ### 3. Null-Space Closed Form, Condition Quantities, and Perturbation Bounds -/

section PerturbationTheory

/-- Orthogonal projector `P_c = I_n - (C_c^C)† * C_c^C` onto the null space of `complexColRep C`.
-/
noncomputable def complexNullProj {p n : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    Matrix (Fin n) (Fin n) ℂ :=
  lseNullProj (complexColRep C)

/-- Definitional expansion of `complexNullProj` matching `I_n - (complexColRep C).pinv *
complexColRep C`. -/
theorem complexNullProj_def {p n : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexNullProj C = 1 - (complexColRep C).pinv * complexColRep C := by
  rw [complexNullProj, lseNullProj_def]

/-- Bridge identifying `complexNullProj C` with `lseNullProj (complexColRep C)`. -/
theorem complexNullProj_eq_lseNullProj {p n : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexNullProj C = lseNullProj (complexColRep C) := rfl

/-- Auxiliary oblique constraint-solution operator
`L_c = (I_n - (A_c^C * P_c)† * A_c^C) * (C_c^C)†` for the complex RBLSE problem. -/
noncomputable def complexAuxL {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    Matrix (Fin n) (Fin (2 * p)) ℂ :=
  lseAuxL (complexColRep A) (complexColRep C)

/-- Definitional expansion of `complexAuxL`. -/
theorem complexAuxL_def {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexAuxL A C =
      (1 - (complexColRep A * complexNullProj C).pinv * complexColRep A) *
        (complexColRep C).pinv := by
  rw [complexAuxL, lseAuxL_def, complexNullProj_eq_lseNullProj]

/-- Bridge identifying `complexAuxL A C` with `lseAuxL (complexColRep A) (complexColRep C)`. -/
theorem complexAuxL_eq_lseAuxL {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexAuxL A C = lseAuxL (complexColRep A) (complexColRep C) := rfl

/-- Mixed Frobenius–spectral condition quantity `K_B^C = ‖A_c^C‖_F * ‖(A_c^C * P_c)†‖_2`. -/
noncomputable def complexCondB {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) : ℝ :=
  lseCondB (complexColRep A) (complexColRep C)

/-- Definitional expansion of `complexCondB`. -/
theorem complexCondB_def {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexCondB A C =
      ‖complexColRep A‖ * spectralNorm (complexColRep A * complexNullProj C).pinv := by
  rw [complexCondB, lseCondB_def, complexNullProj_eq_lseNullProj]

/-- Bridge identifying `complexCondB A C` with `lseCondB (complexColRep A) (complexColRep C)`. -/
theorem complexCondB_eq_lseCondB {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexCondB A C = lseCondB (complexColRep A) (complexColRep C) := rfl

/-- Mixed Frobenius–spectral condition quantity `K_A^C = ‖C_c^C‖_F * ‖L_c‖_2`. -/
noncomputable def complexCondA {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) : ℝ :=
  lseCondA (complexColRep A) (complexColRep C)

/-- Definitional expansion of `complexCondA`. -/
theorem complexCondA_def {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexCondA A C = ‖complexColRep C‖ * spectralNorm (complexAuxL A C) := by
  rw [complexCondA, lseCondA_def, complexAuxL_eq_lseAuxL]

/-- Bridge identifying `complexCondA A C` with `lseCondA (complexColRep A) (complexColRep C)`. -/
theorem complexCondA_eq_lseCondA {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    complexCondA A C = lseCondA (complexColRep A) (complexColRep C) := rfl

/-- Null-space closed-form minimum-norm complex RBLSE solution
`L_c * D_c^C + (A_c^C * P_c)† * B_c^C`. -/
noncomputable def complexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    Matrix (Fin n) (Fin d) ℂ :=
  lseSol (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D)

/-- Definitional expansion of `complexRBLSESol`. -/
theorem complexRBLSESol_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    complexRBLSESol A B C D =
      complexAuxL A C * complexColRep D +
        (complexColRep A * complexNullProj C).pinv * complexColRep B := by
  rw [complexRBLSESol, lseSol_def, complexAuxL_eq_lseAuxL, complexNullProj_eq_lseNullProj]

/-- Bridge identifying `complexRBLSESol A B C D` with `lseSol` on `complexColRep`. -/
theorem complexRBLSESol_eq_lseSol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    complexRBLSESol A B C D =
      lseSol (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D) := rfl

/-- Complex LSE residual `R_c = B_c^C - A_c^C * X_{CL}` evaluated at `complexRBLSESol`. -/
noncomputable def complexResidual {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    Matrix (Fin (2 * m)) (Fin d) ℂ :=
  lseResidual (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D)

/-- Definitional expansion of `complexResidual`. -/
theorem complexResidual_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    complexResidual A B C D =
      complexColRep B - complexColRep A * complexRBLSESol A B C D := by
  rw [complexResidual, lseResidual_def, complexRBLSESol_eq_lseSol]

/-- Bridge identifying `complexResidual A B C D` with `lseResidual` on `complexColRep`. -/
theorem complexResidual_eq_lseResidual {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    complexResidual A B C D =
      lseResidual (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D) := rfl

/-- First-order relative forward-error sensitivity coefficient for the complex RBLSE problem. -/
noncomputable def complexRelBoundCoeff {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) : ℝ :=
  lseRelBoundCoeff (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D)

/-- Bridge identifying `complexRelBoundCoeff A B C D` with `lseRelBoundCoeff` on `complexColRep`.
-/
theorem complexRelBoundCoeff_eq_lseRelBoundCoeff {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    complexRelBoundCoeff A B C D =
      lseRelBoundCoeff (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D) :=
  rfl

/-- Explicit term-for-term expansion of `complexRelBoundCoeff` matching the Cox–Higham first-order
coefficient for the complex RBLSE problem. -/
theorem complexRelBoundCoeff_eq {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    complexRelBoundCoeff A B C D =
      complexCondA A C *
          (‖complexColRep D‖ / (‖complexColRep C‖ * ‖complexRBLSESol A B C D‖) + 1) +
        complexCondB A C *
          (‖complexColRep B‖ / (‖complexColRep A‖ * ‖complexRBLSESol A B C D‖) + 1) +
        (complexCondB A C) ^ 2 *
          ((‖complexColRep C‖ / ‖complexColRep A‖) *
            spectralNorm (complexColRep A * complexAuxL A C) + 1) *
          (‖complexResidual A B C D‖ / (‖complexColRep A‖ * ‖complexRBLSESol A B C D‖)) := by
  rw [complexRelBoundCoeff, lseRelBoundCoeff_def, complexCondA_eq_lseCondA,
    complexCondB_eq_lseCondB, complexRBLSESol_eq_lseSol, complexAuxL_eq_lseAuxL,
    complexResidual_eq_lseResidual]

/-- Under full row rank `(complexColRep C).rank = 2 * p`, `complexRBLSESol A B C D` is a
minimum-Frobenius-norm complex RBLSE solution. -/
theorem isMinNormComplexRBLSESol_complexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p) :
    IsMinNormComplexRBLSESol A B C D (complexRBLSESol A B C D) := by
  rw [isMinNormComplexRBLSESol_iff_isMinNormLSESol, complexRBLSESol_eq_lseSol]
  exact isMinNormLSESol_lseSol (complexColRep A) (complexColRep B) (complexColRep D) hC

/-- Under full row rank `(complexColRep C).rank = 2 * p`, `X` is a minimum-norm complex RBLSE
solution if and only if `X = complexRBLSESol A B C D`. -/
theorem isMinNormComplexRBLSESol_iff_eq_complexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p) (X : Matrix (Fin n) (Fin d) ℂ) :
    IsMinNormComplexRBLSESol A B C D X ↔ X = complexRBLSESol A B C D := by
  rw [isMinNormComplexRBLSESol_iff_isMinNormLSESol, complexRBLSESol_eq_lseSol]
  exact isMinNormLSESol_iff_eq_lseSol (complexColRep A) (complexColRep B) (complexColRep D) hC X

/-- Equivalence of the `qrLSESol` representation and `complexRBLSESol` under full row rank
`(complexColRep C).rank = 2 * p`. -/
theorem qrLSESol_eq_complexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ)
    (P₁ : Matrix (Fin (2 * m)) (Fin (2 * p)) ℂ)
    (P₂ : Matrix (Fin (2 * m)) (Fin (n - 2 * p)) ℂ)
    (hC : (complexColRep C).rank = 2 * p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : (complexColRep C)ᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : complexColRep A * Q = hStackNat (n := n) P₁ P₂) :
    qrLSESol Q R P₁ P₂ (complexColRep B) (complexColRep D) = complexRBLSESol A B C D :=
  qrLSESol_eq_lseSol (complexColRep A) (complexColRep B) (complexColRep D) hC hQ hR_tri hR hQR hAQ

/-- Equivalence of the explicit QR closed form and `complexRBLSESol` under full row rank
`(complexColRep C).rank = 2 * p`. -/
theorem qr_eq_complexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ)
    (P₁ : Matrix (Fin (2 * m)) (Fin (2 * p)) ℂ)
    (P₂ : Matrix (Fin (2 * m)) (Fin (n - 2 * p)) ℂ)
    (hC : (complexColRep C).rank = 2 * p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : (complexColRep C)ᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : complexColRep A * Q = hStackNat (n := n) P₁ P₂) :
    Q * vStackNat (n := n) ((Rᴴ)⁻¹ * complexColRep D)
        (P₂.pinv * (complexColRep B - P₁ * ((Rᴴ)⁻¹ * complexColRep D))) =
      complexRBLSESol A B C D := by
  rw [← qrLSESol_def]
  exact qrLSESol_eq_complexRBLSESol A B C D Q R P₁ P₂ hC hQ hR_tri hR hQR hAQ

/-- Under `(complexColRep C).rank = 2 * p` and stacked full column rank
`(Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n`, `complexRBLSESol A B C D` is
the unique complex RBLSE solution. -/
theorem isComplexRBLSESol_iff_eq_complexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n)
    (X : Matrix (Fin n) (Fin d) ℂ) :
    IsComplexRBLSESol A B C D X ↔ X = complexRBLSESol A B C D := by
  rw [isComplexRBLSESol_iff_isLSESol, complexRBLSESol_eq_lseSol]
  exact isLSESol_iff_eq_lseSol (complexColRep A) (complexColRep B) (complexColRep D) hC hCA X

/-- Transfer of normwise Frobenius perturbation bounds to `complexColRep`:
`‖ΔM‖_F ≤ ε * ‖M‖_F → ‖(ΔM)_c^C‖_F ≤ ε * ‖M_c^C‖_F`. -/
theorem complexColRep_norm_le_of_perturbation {m n : ℕ} {ε : ℝ}
    {M ΔM : Matrix (Fin m) (Fin n) ReducedBiquat} (hΔM : ‖ΔM‖ ≤ ε * ‖M‖) :
    ‖complexColRep ΔM‖ ≤ ε * ‖complexColRep M‖ := by
  simpa only [frobenius_eq_complexColRep] using hΔM

private lemma complexColRep_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ReducedBiquat}
    (hM : M ≠ 0) : complexColRep M ≠ 0 := by
  intro h; exact hM (complexColRep_injective (h.trans complexColRep_zero.symm))

/-- **Denominator-free normwise forward-error perturbation bound for the complex RBLSE problem**:
if `(complexColRep C).rank = 2 * p` and
`(Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n`, then there exist `ε₀ > 0` and
`K ≥ 0` such that for all `ε ∈ [0, ε₀]` and all `ε`-bounded reduced-biquaternion perturbations
`(ΔA, ΔB, ΔC, ΔD)`, the perturbed system preserves `(complexColRep (C + ΔC)).rank = 2 * p` and
`(Matrix.fromRows (complexColRep (C + ΔC)) (complexColRep (A + ΔA))).rank = n`,
`complexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)` is a minimum-norm complex RBLSE solution,
and the absolute forward error satisfies the Cox–Higham first-order bound up to `K * ε ^ 2`. -/
theorem exists_complex_rblse_perturbation_abs_bound {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n) :
    ∃ ε₀ > 0, ∃ K ≥ 0, ∀ ε ∈ Set.Icc 0 ε₀,
      ∀ (ΔA : Matrix (Fin m) (Fin n) ReducedBiquat)
        (ΔB : Matrix (Fin m) (Fin d) ReducedBiquat)
        (ΔC : Matrix (Fin p) (Fin n) ReducedBiquat)
        (ΔD : Matrix (Fin p) (Fin d) ReducedBiquat),
        ‖ΔA‖ ≤ ε * ‖A‖ → ‖ΔB‖ ≤ ε * ‖B‖ → ‖ΔC‖ ≤ ε * ‖C‖ → ‖ΔD‖ ≤ ε * ‖D‖ →
        (complexColRep (C + ΔC)).rank = 2 * p ∧
        (Matrix.fromRows (complexColRep (C + ΔC)) (complexColRep (A + ΔA))).rank = n ∧
        IsMinNormComplexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)
          (complexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)) ∧
        ‖complexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) - complexRBLSESol A B C D‖ ≤
          ε * (spectralNorm (complexAuxL A C) *
              (‖complexColRep D‖ + ‖complexColRep C‖ * ‖complexRBLSESol A B C D‖) +
            spectralNorm (complexColRep A * complexNullProj C).pinv *
              (‖complexColRep B‖ + ‖complexColRep A‖ * ‖complexRBLSESol A B C D‖) +
            spectralNorm (complexColRep A * complexNullProj C).pinv ^ 2 *
              (‖complexColRep C‖ * spectralNorm (complexColRep A * complexAuxL A C) +
                ‖complexColRep A‖) *
              ‖complexResidual A B C D‖) +
          K * ε ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, K, hK_nn, hbound⟩ :=
    exists_lse_perturbation_abs_bound (complexColRep A) (complexColRep B) (complexColRep C)
      (complexColRep D) hC hCA
  refine ⟨ε₀, hε₀_pos, K, hK_nn, fun ε hε ΔA ΔB ΔC ΔD hΔA hΔB hΔC hΔD ↦ ?_⟩
  obtain ⟨hrankC, hrankCA, hnorm⟩ :=
    hbound ε hε (complexColRep ΔA) (complexColRep ΔB) (complexColRep ΔC) (complexColRep ΔD)
      (complexColRep_norm_le_of_perturbation hΔA) (complexColRep_norm_le_of_perturbation hΔB)
      (complexColRep_norm_le_of_perturbation hΔC) (complexColRep_norm_le_of_perturbation hΔD)
  rw [← complexColRep_add C ΔC] at hrankC hrankCA
  rw [← complexColRep_add A ΔA] at hrankCA
  refine ⟨hrankC, hrankCA,
    isMinNormComplexRBLSESol_complexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) hrankC, ?_⟩
  simpa only [complexRBLSESol_eq_lseSol, complexColRep_add, complexAuxL_eq_lseAuxL,
    complexNullProj_eq_lseNullProj, complexResidual_eq_lseResidual] using hnorm

/-- **Uniform relative forward-error perturbation bound for the complex RBLSE problem**: under
`(complexColRep C).rank = 2 * p`, `(Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n`,
and nonzero denominators `A ≠ 0`, `C ≠ 0`, `complexRBLSESol A B C D ≠ 0`, there exist `ε₀ > 0` and
`K ≥ 0` such that for all `ε ∈ [0, ε₀]` and `ε`-bounded perturbations `(ΔA, ΔB, ΔC, ΔD)`,
perturbed ranks are preserved and the relative forward error is bounded by
`ε * complexRelBoundCoeff A B C D + K * ε ^ 2`. -/
theorem exists_complex_rblse_perturbation_rel_bound {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n)
    (hA : A ≠ 0) (hC0 : C ≠ 0) (hX : complexRBLSESol A B C D ≠ 0) :
    ∃ ε₀ > 0, ∃ K ≥ 0, ∀ ε ∈ Set.Icc 0 ε₀,
      ∀ (ΔA : Matrix (Fin m) (Fin n) ReducedBiquat)
        (ΔB : Matrix (Fin m) (Fin d) ReducedBiquat)
        (ΔC : Matrix (Fin p) (Fin n) ReducedBiquat)
        (ΔD : Matrix (Fin p) (Fin d) ReducedBiquat),
        ‖ΔA‖ ≤ ε * ‖A‖ → ‖ΔB‖ ≤ ε * ‖B‖ → ‖ΔC‖ ≤ ε * ‖C‖ → ‖ΔD‖ ≤ ε * ‖D‖ →
        (complexColRep (C + ΔC)).rank = 2 * p ∧
        (Matrix.fromRows (complexColRep (C + ΔC)) (complexColRep (A + ΔA))).rank = n ∧
        IsMinNormComplexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)
          (complexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)) ∧
        ‖complexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) - complexRBLSESol A B C D‖ /
            ‖complexRBLSESol A B C D‖ ≤
          ε * complexRelBoundCoeff A B C D + K * ε ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, K, hK_nn, hbound⟩ :=
    exists_lse_perturbation_rel_bound (complexColRep A) (complexColRep B) (complexColRep C)
      (complexColRep D) hC hCA (complexColRep_ne_zero hA) (complexColRep_ne_zero hC0) hX
  refine ⟨ε₀, hε₀_pos, K, hK_nn, fun ε hε ΔA ΔB ΔC ΔD hΔA hΔB hΔC hΔD ↦ ?_⟩
  obtain ⟨hrankC, hrankCA, hnorm⟩ :=
    hbound ε hε (complexColRep ΔA) (complexColRep ΔB) (complexColRep ΔC) (complexColRep ΔD)
      (complexColRep_norm_le_of_perturbation hΔA) (complexColRep_norm_le_of_perturbation hΔB)
      (complexColRep_norm_le_of_perturbation hΔC) (complexColRep_norm_le_of_perturbation hΔD)
  rw [← complexColRep_add C ΔC] at hrankC hrankCA
  rw [← complexColRep_add A ΔA] at hrankCA
  refine ⟨hrankC, hrankCA,
    isMinNormComplexRBLSESol_complexRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) hrankC, ?_⟩
  simpa only [complexRBLSESol_eq_lseSol, complexColRep_add,
    complexRelBoundCoeff_eq_lseRelBoundCoeff] using hnorm

/-- **Asymptotic `O(ε²)` relative forward-error perturbation bound for the complex RBLSE problem**:
for any `ε`-indexed reduced-biquaternion perturbation family `(ΔA ε, ΔB ε, ΔC ε, ΔD ε)`
satisfying the normwise Frobenius bounds for `0 ≤ ε`, there exists `r : ℝ → ℝ` with
`r =O[nhdsWithin 0 (Set.Ici 0)] (fun ε ↦ ε ^ 2)` such that eventually as `ε → 0⁺`, the perturbed
ranks are preserved, `complexRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε)` is a
minimum-norm complex RBLSE solution, and
`‖X̂(ε) - X‖_F / ‖X‖_F ≤ ε * complexRelBoundCoeff A B C D + r ε`. -/
theorem exists_isBigO_complex_rblse_perturbation_rel_bound {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n)
    (hA : A ≠ 0) (hC0 : C ≠ 0) (hX : complexRBLSESol A B C D ≠ 0)
    (ΔA : ℝ → Matrix (Fin m) (Fin n) ReducedBiquat)
    (ΔB : ℝ → Matrix (Fin m) (Fin d) ReducedBiquat)
    (ΔC : ℝ → Matrix (Fin p) (Fin n) ReducedBiquat)
    (ΔD : ℝ → Matrix (Fin p) (Fin d) ReducedBiquat)
    (hΔA : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔA ε‖ ≤ ε * ‖A‖)
    (hΔB : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔB ε‖ ≤ ε * ‖B‖)
    (hΔC : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔC ε‖ ≤ ε * ‖C‖)
    (hΔD : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔD ε‖ ≤ ε * ‖D‖) :
    ∃ r : ℝ → ℝ,
      r =O[nhdsWithin 0 (Set.Ici 0)] (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ici 0),
        (complexColRep (C + ΔC ε)).rank = 2 * p ∧
        (Matrix.fromRows (complexColRep (C + ΔC ε)) (complexColRep (A + ΔA ε))).rank = n ∧
        IsMinNormComplexRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε)
          (complexRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε)) ∧
        ‖complexRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε) - complexRBLSESol A B C D‖ /
            ‖complexRBLSESol A B C D‖ ≤
          ε * complexRelBoundCoeff A B C D + r ε := by
  obtain ⟨r, hrO, hev⟩ := exists_isBigO_lse_perturbation_rel_bound
    (complexColRep A) (complexColRep B) (complexColRep C) (complexColRep D) hC hCA
    (complexColRep_ne_zero hA) (complexColRep_ne_zero hC0) hX
    (fun ε ↦ complexColRep (ΔA ε)) (fun ε ↦ complexColRep (ΔB ε))
    (fun ε ↦ complexColRep (ΔC ε)) (fun ε ↦ complexColRep (ΔD ε))
    (fun ε hε ↦ complexColRep_norm_le_of_perturbation (hΔA hε))
    (fun ε hε ↦ complexColRep_norm_le_of_perturbation (hΔB hε))
    (fun ε hε ↦ complexColRep_norm_le_of_perturbation (hΔC hε))
    (fun ε hε ↦ complexColRep_norm_le_of_perturbation (hΔD hε))
  refine ⟨r, hrO, ?_⟩
  filter_upwards [hev] with ε hε
  obtain ⟨hrankC, hrankCA, hnorm⟩ := hε
  rw [← complexColRep_add C (ΔC ε)] at hrankC hrankCA
  rw [← complexColRep_add A (ΔA ε)] at hrankCA
  refine ⟨hrankC, hrankCA,
    isMinNormComplexRBLSESol_complexRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε)
      hrankC, ?_⟩
  simpa only [complexRBLSESol_eq_lseSol, complexColRep_add,
    complexRelBoundCoeff_eq_lseRelBoundCoeff] using hnorm

end PerturbationTheory

/-! ### 4. Counterexample Showing Necessity of Stacked Full Column Rank -/

section Counterexample

private def ceA : Matrix (Fin 5) (Fin 4) ReducedBiquat :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0

private def ceB : Matrix (Fin 5) (Fin 1) ReducedBiquat :=
  Matrix.of fun i _ ↦ if i = 0 ∨ i = 1 then 1 else 0

private def ceC : Matrix (Fin 1) (Fin 4) ReducedBiquat :=
  Matrix.of ![![1, unitJ, 0, 0]]

private def ceD : Matrix (Fin 1) (Fin 1) ReducedBiquat :=
  Matrix.of ![![1]]

private noncomputable def ceDeltaA (ε : ℝ) : Matrix (Fin 5) (Fin 4) ReducedBiquat :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 3 then (ε : ℝ) • (1 : ReducedBiquat) else 0

private noncomputable def ceX0 : Matrix (Fin 4) (Fin 1) ℂ :=
  Matrix.of ![![1], ![0], ![1], ![0]]

private noncomputable def ceXHat (ε : ℝ) : Matrix (Fin 4) (Fin 1) ℂ :=
  Matrix.of ![![1], ![0], ![1], ![(ε : ℂ)⁻¹]]

private lemma ceC_mul_conjTranspose :
    complexColRep ceC * (complexColRep ceC)ᴴ = 1 := by
  ext r s
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.conjTranspose_apply, complexColRep_apply_finProdFinEquiv, ceC]
  fin_cases a <;> fin_cases b <;> simp

private lemma ceC_rank : (complexColRep ceC).rank = 2 * 1 := by
  refine le_antisymm (by simpa using (complexColRep ceC).rank_le_card_height) ?_
  have h1 : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ).rank ≤ (complexColRep ceC).rank := by
    rw [← ceC_mul_conjTranspose]
    exact Matrix.rank_mul_le_left _ _
  simpa using h1

private lemma ceC_feasible_iff (Y : Matrix (Fin 4) (Fin 1) ℂ) :
    ceC * ofComplexMat Y = ceD ↔ Y 0 0 = 1 ∧ Y 1 0 = 0 := by
  rw [mul_ofComplexMat_eq_iff]
  constructor
  · intro h
    have h0 := congrArg (fun M ↦ M (finProdFinEquiv (0, 0)) 0) h
    have h1 := congrArg (fun M ↦ M (finProdFinEquiv (1, 0)) 0) h
    simp only [Matrix.mul_apply, Fin.sum_univ_four, complexColRep_apply_finProdFinEquiv,
      ceC, ceD] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨hY0, hY1⟩
    ext r j
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [complexColRep_apply_finProdFinEquiv, ceC, ceD, hY0, hY1]
    fin_cases a <;> simp

private lemma ceA_mul_sub_apply (Y : Matrix (Fin 4) (Fin 1) ℂ) (a : Fin 2) (i : Fin 5) :
    (complexColRep ceA * Y - complexColRep ceB) (finProdFinEquiv (a, i)) 0 =
      if a = 0 then (if i = 0 then Y 2 0 - 1 else if i = 1 then -1 else 0) else 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [complexColRep_apply_finProdFinEquiv, ceA, ceB]
  fin_cases a <;> fin_cases i <;> simp

private lemma ceA_norm_sq (Y : Matrix (Fin 4) (Fin 1) ℂ) :
    ‖ceA * ofComplexMat Y - ceB‖ ^ 2 = ‖Y 2 0 - 1‖ ^ 2 + 1 := by
  rw [frobenius_mul_ofComplexMat_sub, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five]
  simp only [Fintype.sum_unique, Fin.default_eq_zero, ceA_mul_sub_apply]
  norm_num

private lemma ceX0_sol : complexRBLSESol ceA ceB ceC ceD = ceX0 := by
  refine ((isMinNormComplexRBLSESol_iff_eq_complexRBLSESol ceA ceB ceC ceD ceC_rank ceX0).mp
    ?_).symm
  have hfeas0 : ceC * ofComplexMat ceX0 = ceD := (ceC_feasible_iff ceX0).mpr ⟨rfl, rfl⟩
  have hsol0 : IsComplexRBLSESol ceA ceB ceC ceD ceX0 := by
    refine ⟨hfeas0, fun Y hY ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
    rw [ceA_norm_sq, ceA_norm_sq]
    simp [ceX0]
  refine ⟨hsol0, fun Y hY ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  have hYfeas := (ceC_feasible_iff Y).mp hY.1
  have hle : ‖ceA * ofComplexMat Y - ceB‖ ^ 2 ≤ ‖ceA * ofComplexMat ceX0 - ceB‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hY.2 ceX0 hfeas0) 2
  rw [ceA_norm_sq, ceA_norm_sq] at hle
  simp only [ceX0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hle
  have hY2_0 : ‖Y 2 0 - 1‖ = 0 := by nlinarith [norm_nonneg (Y 2 0 - 1)]
  have hY2 : Y 2 0 = 1 := sub_eq_zero.mp (norm_eq_zero.mp hY2_0)
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fintype.sum_unique, Fin.default_eq_zero, ceX0, hYfeas.1, hYfeas.2, hY2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  nlinarith [sq_nonneg ‖Y 3 0‖]

private lemma ceA_delta_mul_sub_apply (ε : ℝ) (Y : Matrix (Fin 4) (Fin 1) ℂ)
    (a : Fin 2) (i : Fin 5) :
    (complexColRep (ceA + ceDeltaA ε) * Y - complexColRep ceB) (finProdFinEquiv (a, i)) 0 =
      if a = 0 then
        (if i = 0 then Y 2 0 - 1 else if i = 1 then (ε : ℂ) * Y 3 0 - 1 else 0)
      else 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [complexColRep_apply_finProdFinEquiv, ceA, ceDeltaA, ceB]
  fin_cases a <;> fin_cases i <;> simp

private lemma ceXHat_sol {ε : ℝ} (hε : 0 < ε) :
    complexRBLSESol (ceA + ceDeltaA ε) ceB ceC ceD = ceXHat ε := by
  refine (isMinNormComplexRBLSESol_iff_eq_complexRBLSESol (ceA + ceDeltaA ε) ceB ceC ceD
    ceC_rank (ceXHat ε)).mp ?_ |>.symm
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hres0 : (ceA + ceDeltaA ε) * ofComplexMat (ceXHat ε) - ceB = 0 := by
    rw [← complexColRep_inj, complexColRep_zero, complexColRep_sub, complexColRep_mul_ofComplexMat]
    ext r j
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [ceA_delta_mul_sub_apply, Matrix.zero_apply]
    fin_cases a <;> fin_cases i <;> simp [ceXHat, hεC]
  have hfeas : ceC * ofComplexMat (ceXHat ε) = ceD := (ceC_feasible_iff (ceXHat ε)).mpr ⟨rfl, rfl⟩
  have hsol : IsComplexRBLSESol (ceA + ceDeltaA ε) ceB ceC ceD (ceXHat ε) := by
    refine ⟨hfeas, fun Y _ ↦ ?_⟩
    rw [hres0, norm_zero]
    exact norm_nonneg _
  refine ⟨hsol, fun Y hY ↦ ?_⟩
  have hY0 : ‖(ceA + ceDeltaA ε) * ofComplexMat Y - ceB‖ ≤ 0 := by
    simpa only [hres0, norm_zero] using hY.2 (ceXHat ε) hfeas
  have hYres : complexColRep (ceA + ceDeltaA ε) * Y - complexColRep ceB = 0 := by
    have h0 : (ceA + ceDeltaA ε) * ofComplexMat Y - ceB = 0 :=
      norm_eq_zero.mp (le_antisymm hY0 (norm_nonneg _))
    rw [← complexColRep_mul_ofComplexMat, ← complexColRep_sub, h0, complexColRep_zero]
  have hYfeas := (ceC_feasible_iff Y).mp hY.1
  have h2 := congrArg (fun M ↦ M (finProdFinEquiv (0, 0)) 0) hYres
  have h3 := congrArg (fun M ↦ M (finProdFinEquiv (0, 1)) 0) hYres
  rw [ceA_delta_mul_sub_apply, Matrix.zero_apply] at h2 h3
  simp only [↓reduceIte, sub_eq_zero, show (1 : Fin 5) ≠ 0 by decide] at h2 h3
  have hY3 : Y 3 0 = (ε : ℂ)⁻¹ := by
    calc Y 3 0 = (ε : ℂ)⁻¹ * ((ε : ℂ) * Y 3 0) := by rw [← mul_assoc, inv_mul_cancel₀ hεC, one_mul]
      _ = (ε : ℂ)⁻¹ := by rw [h3, mul_one]
  have hYeq : Y = ceXHat ε := by
    ext i j; fin_cases j; fin_cases i
    · exact hYfeas.1
    · exact hYfeas.2
    · exact h2
    · exact hY3
  rw [hYeq]

private lemma norm_one_reducedBiquat : ‖(1 : ReducedBiquat)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_reducedBiquat_complex, cFst_one, cSnd_one]
  norm_num

private lemma ceA_norm : ‖ceA‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [frobenius_norm_sq_reducedBiquat]
  simp [ceA, Fin.sum_univ_five, Fin.sum_univ_four, norm_one_reducedBiquat]

private lemma ceDeltaA_norm_le {ε : ℝ} (hε : 0 ≤ ε) : ‖ceDeltaA ε‖ ≤ ε * ‖ceA‖ := by
  rw [ceA_norm, mul_one]
  refine (sq_le_sq₀ (norm_nonneg _) hε).mp ?_
  rw [frobenius_norm_sq_reducedBiquat]
  have h1norm : ‖(ε : ℝ) • (1 : ReducedBiquat)‖ ^ 2 = ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, norm_one_reducedBiquat, mul_one]
  simp [ceDeltaA, Fin.sum_univ_five, Fin.sum_univ_four, h1norm]

private lemma ceX0_norm : ‖ceX0‖ = √2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Fin.sum_univ_four, Fintype.sum_unique, Fin.default_eq_zero, ceX0,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma ceXHat_sub_ceX0_norm {ε : ℝ} (hε : 0 < ε) : ‖ceXHat ε - ceX0‖ = 1 / ε := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Fin.sum_univ_four, Fintype.sum_unique, Fin.default_eq_zero,
    Matrix.sub_apply, ceXHat, ceX0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hsub : ‖(ε : ℂ)⁻¹ - 0‖ = 1 / ε := by
    rw [sub_zero, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, one_div]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_add, hsub]
  exact Real.sqrt_sq (one_div_nonneg.mpr hε.le)

/-- **Counterexample demonstrating the necessity of stacked full column rank**: with `p = 1,
d = 1, n = 4, m = 5` (satisfying `n + d ≤ m`), `(complexColRep C).rank = 2 * 1`, `A ≠ 0`, `B ≠ 0`,
`C ≠ 0`, `D ≠ 0`, `complexRBLSESol A B C D ≠ 0`, and `complexResidual A B C D ≠ 0`, a
normwise-bounded perturbation `ΔA ε` (with `ΔB = ΔC = ΔD = 0`) produces a relative forward error
`1 / (√2 * ε)`, violating any `ε * K + O(ε²)` bound as `ε → 0⁺` because
`(Matrix.fromRows (complexColRep C) (complexColRep A)).rank < 4`. -/
theorem complex_rblse_perturbation_counterexample :
    ∃ (A : Matrix (Fin 5) (Fin 4) ReducedBiquat)
      (B : Matrix (Fin 5) (Fin 1) ReducedBiquat)
      (C : Matrix (Fin 1) (Fin 4) ReducedBiquat)
      (D : Matrix (Fin 1) (Fin 1) ReducedBiquat)
      (ΔA : ℝ → Matrix (Fin 5) (Fin 4) ReducedBiquat),
      4 + 1 ≤ 5 ∧
      (complexColRep C).rank = 2 * 1 ∧
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
      complexRBLSESol A B C D ≠ 0 ∧
      complexResidual A B C D ≠ 0 ∧
      (∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔA ε‖ ≤ ε * ‖A‖) ∧
      (∀ ε > 0, (complexColRep (C + 0)).rank = 2 * 1 ∧
        ‖complexRBLSESol (A + ΔA ε) (B + 0) (C + 0) (D + 0) - complexRBLSESol A B C D‖ /
          ‖complexRBLSESol A B C D‖ = 1 / (√2 * ε)) ∧
      ¬ ∃ r : ℝ → ℝ,
        r =O[nhdsWithin 0 (Set.Ici 0)] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in nhdsWithin 0 (Set.Ici 0),
          ‖complexRBLSESol (A + ΔA ε) B C D - complexRBLSESol A B C D‖ /
            ‖complexRBLSESol A B C D‖ ≤
          ε * complexRelBoundCoeff A B C D + r ε := by
  refine ⟨ceA, ceB, ceC, ceD, ceDeltaA, by omega, ceC_rank, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simpa [ceA] using congrArg (fun M ↦ M 0 2) h
  · intro h; simpa [ceB] using congrArg (fun M ↦ M 0 0) h
  · intro h; simpa [ceC] using congrArg (fun M ↦ M 0 0) h
  · intro h; simpa [ceD] using congrArg (fun M ↦ M 0 0) h
  · rw [ceX0_sol]
    intro h; simpa [ceX0] using congrArg (fun M ↦ M 0 0) h
  · intro h
    have h01 := congrArg (fun M ↦ M (finProdFinEquiv (0, 1)) 0) h
    rw [complexResidual_def, ceX0_sol, Matrix.sub_apply, Matrix.zero_apply,
      Matrix.mul_apply, Fin.sum_univ_four] at h01
    simp only [complexColRep_apply_finProdFinEquiv, ceA, ceB] at h01
    simp at h01
  · exact fun _ hε ↦ ceDeltaA_norm_le hε
  · intro ε hε
    refine ⟨by simpa only [add_zero] using ceC_rank, ?_⟩
    simp only [add_zero, ceXHat_sol hε, ceX0_sol, ceXHat_sub_ceX0_norm hε, ceX0_norm]
    rw [div_div, mul_comm ε √2]
  · rintro ⟨r, hrO, hev⟩
    rw [Asymptotics.isBigO_iff] at hrO
    obtain ⟨c, hcr⟩ := hrO
    have hev_all : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ici 0),
        ‖r ε‖ ≤ c * ‖ε ^ 2‖ ∧
        ‖complexRBLSESol (ceA + ceDeltaA ε) ceB ceC ceD - complexRBLSESol ceA ceB ceC ceD‖ /
            ‖complexRBLSESol ceA ceB ceC ceD‖ ≤
          ε * complexRelBoundCoeff ceA ceB ceC ceD + r ε :=
      hcr.and hev
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
    let K := complexRelBoundCoeff ceA ceB ceC ceD
    let M : ℝ := |K| + |c| + 1
    have hM_ge : 1 ≤ M := by
      dsimp only [M]
      linarith [abs_nonneg K, abs_nonneg c]
    have hM_pos : 0 < M := by linarith
    let ε : ℝ := min (min (δ / 2) 1) (1 / (2 * √2 * M))
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      positivity
    have hε_mem : ε ∈ Metric.ball 0 δ ∩ Set.Ici 0 := by
      refine ⟨?_, hε_pos.le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      have h1 : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    obtain ⟨hr_bd, hrel⟩ := hδ hε_mem
    have hε_le_one : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_le_inv : ε ≤ 1 / (2 * √2 * M) := min_le_right _ _
    have hr_le : r ε ≤ |c| * ε ^ 2 := by
      have h1 : r ε ≤ ‖r ε‖ := le_abs_self (r ε)
      have h2 : c * ‖ε ^ 2‖ ≤ |c| * ε ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ε)
      linarith
    have hK_le : ε * K ≤ ε * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hε_pos.le
    have hc_lin : |c| * ε ^ 2 ≤ |c| * ε := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (abs_nonneg c)
    have hRHS : ε * K + r ε ≤ M * ε := by
      dsimp only [M]
      nlinarith
    have hLHS : 1 / (√2 * ε) =
        ‖complexRBLSESol (ceA + ceDeltaA ε) ceB ceC ceD - complexRBLSESol ceA ceB ceC ceD‖ /
          ‖complexRBLSESol ceA ceB ceC ceD‖ := by
      rw [ceXHat_sol hε_pos, ceX0_sol, ceXHat_sub_ceX0_norm hε_pos, ceX0_norm, div_div, mul_comm ε]
    have hineq : 1 / (√2 * ε) ≤ M * ε := hLHS.symm ▸ hrel.trans hRHS
    have h1_le : 1 ≤ √2 * M * ε ^ 2 := by
      have hdenom : 0 < √2 * ε := by positivity
      have hmul := mul_le_mul_of_nonneg_left hineq hdenom.le
      have hid : √2 * ε * (1 / (√2 * ε)) = 1 := by field_simp [hdenom.ne']
      linarith
    have hε_sq_le : ε ^ 2 ≤ 1 / (2 * √2 * M) :=
      (by nlinarith : ε ^ 2 ≤ ε).trans hε_le_inv
    have h_upper : √2 * M * ε ^ 2 ≤ 1 / 2 := by
      calc √2 * M * ε ^ 2 ≤ √2 * M * (1 / (2 * √2 * M)) :=
            mul_le_mul_of_nonneg_left hε_sq_le (by positivity)
        _ = 1 / 2 := by field_simp
    linarith

end Counterexample

/-! ### 5. Algorithm 2, Exact Recovery, and Intended-Domain Non-Vacuity Witness -/

section AlgorithmAndWitness

/-- QR-based algorithm computing the minimum-Frobenius-norm complex solution `X_{CL}` to the
RBLSE problem via the QR factorization of `(complexColRep C)ᴴ` and the column partition of
`complexColRep A * Q`. -/
noncomputable def complexRBLSEAlgorithm {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p) : Matrix (Fin n) (Fin d) ℂ :=
  let hp : 2 * p ≤ n := (exists_qr_conjTranspose_complexColRep hC).1
  let Q : Matrix (Fin n) (Fin n) ℂ :=
    (exists_qr_conjTranspose_complexColRep hC).2.choose
  let R : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ :=
    (exists_qr_conjTranspose_complexColRep hC).2.choose_spec.choose
  let P₁ : Matrix (Fin (2 * m)) (Fin (2 * p)) ℂ :=
    splitColLeft (2 * p) hp (complexColRep A * Q)
  let P₂ : Matrix (Fin (2 * m)) (Fin (n - 2 * p)) ℂ :=
    splitColRight (2 * p) (complexColRep A * Q)
  qrLSESol Q R P₁ P₂ (complexColRep B) (complexColRep D)

/-- Definitional expansion of `complexRBLSEAlgorithm` in terms of `qrLSESol`. -/
theorem complexRBLSEAlgorithm_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p) :
    let hp : 2 * p ≤ n := (exists_qr_conjTranspose_complexColRep hC).1
    let Q := (exists_qr_conjTranspose_complexColRep hC).2.choose
    let R := (exists_qr_conjTranspose_complexColRep hC).2.choose_spec.choose
    complexRBLSEAlgorithm A B C D hC =
      qrLSESol Q R (splitColLeft (2 * p) hp (complexColRep A * Q))
        (splitColRight (2 * p) (complexColRep A * Q)) (complexColRep B) (complexColRep D) :=
  rfl

/-- `complexRBLSEAlgorithm` computes `complexRBLSESol` for any full-row-rank constraint
`(complexColRep C).rank = 2 * p`. -/
theorem complexRBLSEAlgorithm_eq_complexRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p) :
    complexRBLSEAlgorithm A B C D hC = complexRBLSESol A B C D := by
  let hp : 2 * p ≤ n := (exists_qr_conjTranspose_complexColRep hC).1
  let hQex := (exists_qr_conjTranspose_complexColRep hC).2
  let Q := hQex.choose
  let hRex := hQex.choose_spec
  let R := hRex.choose
  obtain ⟨hQ, hR_tri, hR, hQR⟩ := hRex.choose_spec
  have hAQ : complexColRep A * Q =
      hStackNat (n := n) (splitColLeft (2 * p) hp (complexColRep A * Q))
        (splitColRight (2 * p) (complexColRep A * Q)) :=
    (hStackNat_splitCol (2 * p) hp (complexColRep A * Q)).symm
  exact qrLSESol_eq_complexRBLSESol A B C D Q R _ _ hC hQ hR_tri hR hQR hAQ

/-- The output of `complexRBLSEAlgorithm` is a minimum-Frobenius-norm complex RBLSE solution. -/
theorem isMinNormComplexRBLSESol_complexRBLSEAlgorithm {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (complexColRep C).rank = 2 * p) :
    IsMinNormComplexRBLSESol A B C D (complexRBLSEAlgorithm A B C D hC) := by
  rw [complexRBLSEAlgorithm_eq_complexRBLSESol]
  exact isMinNormComplexRBLSESol_complexRBLSESol A B C D hC

/-- Exact recovery of a planted complex matrix `X_C`: when `B = A * ofComplexMat X_C`,
`D = C * ofComplexMat X_C`, `(complexColRep C).rank = 2 * p`, and
`(Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n`, `complexRBLSEAlgorithm`
recovers `X_C` exactly. -/
theorem complexRBLSEAlgorithm_exact_recovery {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (X_C : Matrix (Fin n) (Fin d) ℂ)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n) :
    complexRBLSEAlgorithm A (A * ofComplexMat X_C) C (C * ofComplexMat X_C) hC = X_C := by
  have hsol : IsComplexRBLSESol A (A * ofComplexMat X_C) C (C * ofComplexMat X_C) X_C := by
    refine ⟨rfl, fun Y _ ↦ ?_⟩
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  rw [complexRBLSEAlgorithm_eq_complexRBLSESol]
  exact ((isComplexRBLSESol_iff_eq_complexRBLSESol A (A * ofComplexMat X_C) C
    (C * ofComplexMat X_C) hC hCA X_C).mp hsol).symm

/-- The recovery error `‖X_C - complexRBLSEAlgorithm A (A * X_C) C (C * X_C) hC‖_F` vanishes
identically under `(complexColRep C).rank = 2 * p` and stacked full column rank. -/
theorem complexRBLSEAlgorithm_recovery_error_zero {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (X_C : Matrix (Fin n) (Fin d) ℂ)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n) :
    ‖X_C - complexRBLSEAlgorithm A (A * ofComplexMat X_C) C (C * ofComplexMat X_C) hC‖ = 0 := by
  rw [complexRBLSEAlgorithm_exact_recovery A C X_C hC hCA, sub_self, norm_zero]

/-- Explicit real-part / imaginary-part exact recovery for `X_C = X₀ + i X₁`. -/
theorem complexRBLSEAlgorithm_exact_recovery_ofReal {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (X₀ X₁ : Matrix (Fin n) (Fin d) ℝ)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n) :
    let X_C : Matrix (Fin n) (Fin d) ℂ :=
      X₀.map Complex.ofReal + Complex.I • X₁.map Complex.ofReal
    complexRBLSEAlgorithm A (A * ofComplexMat X_C) C (C * ofComplexMat X_C) hC = X_C :=
  complexRBLSEAlgorithm_exact_recovery A C _ hC hCA

/-- Explicit real-part / imaginary-part zero-error recovery for `X_C = X₀ + i X₁`. -/
theorem complexRBLSEAlgorithm_recovery_error_zero_ofReal {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (X₀ X₁ : Matrix (Fin n) (Fin d) ℝ)
    (hC : (complexColRep C).rank = 2 * p)
    (hCA : (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = n) :
    let X_C : Matrix (Fin n) (Fin d) ℂ :=
      X₀.map Complex.ofReal + Complex.I • X₁.map Complex.ofReal
    ‖X_C - complexRBLSEAlgorithm A (A * ofComplexMat X_C) C (C * ofComplexMat X_C) hC‖ = 0 :=
  complexRBLSEAlgorithm_recovery_error_zero A C _ hC hCA

private def witA : Matrix (Fin 5) (Fin 3) ReducedBiquat :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 + unitJ else 0

private def witB : Matrix (Fin 5) (Fin 2) ReducedBiquat :=
  Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 0 then 1 else 0

private def witC : Matrix (Fin 1) (Fin 3) ReducedBiquat :=
  Matrix.of ![![1, unitJ, 0]]

private def witD : Matrix (Fin 1) (Fin 2) ReducedBiquat :=
  Matrix.of ![![unitI + unitJ, 0]]

private lemma witC_mul_conjTranspose :
    complexColRep witC * (complexColRep witC)ᴴ = 1 := by
  ext r s
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, complexColRep_apply_finProdFinEquiv, witC]
  fin_cases a <;> fin_cases b <;> simp

private lemma witC_rank : (complexColRep witC).rank = 2 * 1 := by
  refine le_antisymm (by simpa using (complexColRep witC).rank_le_card_height) ?_
  have h1 : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ).rank ≤ (complexColRep witC).rank := by
    rw [← witC_mul_conjTranspose]
    exact Matrix.rank_mul_le_left _ _
  simpa using h1

private lemma witCA_rank :
    (Matrix.fromRows (complexColRep witC) (complexColRep witA)).rank = 3 := by
  have hinj :
      Function.Injective (Matrix.fromRows (complexColRep witC) (complexColRep witA)).mulVec := by
    intro u v huv
    have h0 := congrFun huv (Sum.inl (finProdFinEquiv (0, 0)))
    have h1 := congrFun huv (Sum.inl (finProdFinEquiv (1, 0)))
    have h2 := congrFun huv (Sum.inr (finProdFinEquiv (0, 0)))
    simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, complexColRep_apply_finProdFinEquiv, witC, witA] at h0 h1 h2
    simp at h0 h1 h2
    ext i; fin_cases i <;> assumption
  exact ((Matrix.fromRows (complexColRep witC)
    (complexColRep witA)).rank_eq_card_iff_mulVec_injective.mpr hinj).trans (Fintype.card_fin 3)

/-- **Intended-domain non-degenerate joint satisfiability witness**: exhibits concrete
`5 × 3`, `5 × 2`, `1 × 3`, and `1 × 2` reduced-biquaternion matrices (`n + d ≤ m`) where `C` uses
`{1, unitJ}`, `A` has a nonzero zero-divisor entry `1 + unitJ`, and `D` has genuinely complex
entries with nonzero imaginary parts, simultaneously satisfying every hypothesis of the complex
RBLSE QR reduction and perturbation bounds with nonzero solution and nonzero residual. -/
theorem exists_nondegenerate_complex_rblse_witness :
    ∃ (A : Matrix (Fin 5) (Fin 3) ReducedBiquat)
      (B : Matrix (Fin 5) (Fin 2) ReducedBiquat)
      (C : Matrix (Fin 1) (Fin 3) ReducedBiquat)
      (D : Matrix (Fin 1) (Fin 2) ReducedBiquat),
      3 + 2 ≤ 5 ∧
      A 0 2 = 1 + unitJ ∧ A 0 2 ≠ 0 ∧ ¬ IsUnit (A 0 2) ∧
      (cFst (D 0 0)).im ≠ 0 ∧ cSnd (D 0 0) ≠ 0 ∧
      (complexColRep C).rank = 2 * 1 ∧
      (Matrix.fromRows (complexColRep C) (complexColRep A)).rank = 3 ∧
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
      complexRBLSESol A B C D ≠ 0 ∧
      complexResidual A B C D ≠ 0 := by
  refine ⟨witA, witB, witC, witD, by omega, rfl, ?_, ?_, ?_, ?_, witC_rank, witCA_rank,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg cFst h
    simp [witA] at h0
  · rintro ⟨u, hu⟩
    have h0 : (1 - unitJ : ReducedBiquat) = 0 := by
      calc (1 - unitJ : ReducedBiquat)
          = (↑u⁻¹ : ReducedBiquat) * (↑u * (1 - unitJ)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (↑u⁻¹ : ReducedBiquat) * ((1 + unitJ) * (1 - unitJ)) := by rw [hu]; rfl
        _ = (↑u⁻¹ : ReducedBiquat) * (1 - unitJ ^ 2) := by ring
        _ = 0 := by rw [unitJ_sq, sub_self, mul_zero]
    have h1 := congrArg cFst h0
    simp at h1
  · simp [witD]
  · simp [witD]
  · intro h
    have h0 := congrArg (fun M ↦ cFst (M 0 2)) h
    simp [witA] at h0
  · intro h; simpa [witB] using congrArg (fun M ↦ M 0 0) h
  · intro h; simpa [witC] using congrArg (fun M ↦ M 0 0) h
  · intro h
    have h0 := congrArg (fun M ↦ cFst (M 0 0)) h
    simp [witD] at h0
  · have hfeas : witC * ofComplexMat (complexRBLSESol witA witB witC witD) = witD :=
      (isMinNormComplexRBLSESol_complexRBLSESol witA witB witC witD witC_rank).1.1
    intro h0
    rw [h0, ofComplexMat_zero, Matrix.mul_zero] at hfeas
    have hc : cSnd (witD 0 0) = 0 := by
      simpa using congrArg (fun M ↦ cSnd (M 0 0)) hfeas.symm
    simp [witD] at hc
  · intro h
    have h01 := congrArg (fun M ↦ M (finProdFinEquiv (0, 1)) 0) h
    rw [complexResidual_def, Matrix.sub_apply, Matrix.zero_apply,
      Matrix.mul_apply, Fin.sum_univ_three] at h01
    simp only [complexColRep_apply_finProdFinEquiv, witA, witB] at h01
    simp at h01

end AlgorithmAndWitness

end Papers.arxiv_2412_11059
