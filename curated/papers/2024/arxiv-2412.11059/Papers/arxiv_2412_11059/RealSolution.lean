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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2412_11059.ConstrainedLeastSquaresPerturbation
public import Papers.arxiv_2412_11059.Preliminaries

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Real Solutions and Perturbation Bounds for the Reduced Biquaternion LSE Problem

This module formalizes the real-solution theory (Section 3), numerical algorithm (Algorithm 1),
exact recovery verification, and perturbation sensitivity analysis for the reduced biquaternion
equality-constrained least-squares (RBLSE) problem of `arXiv:2412.11059`, proved in Lean with
standard axioms:

$$\min_{X \in \mathbb{R}^{n \times d}} \|A X - B\|_F \quad \text{subject to} \quad C X = D.$$

Using the first block column `realColRep` of the real matrix representation, the real RBLSE
problem is equivalent to a real LSE problem. Under full row rank `(realColRep C).rank = 4 * p`,
its unique minimum-norm solution admits both a QR closed form and the Cox–Higham null-space
formula `realRBLSESol`. Under the additional stacked full-column-rank condition
`(Matrix.fromRows (realColRep C) (realColRep A)).rank = n`, the real RBLSE solution is unique and
satisfies the Cox–Higham (1999) Equation 4.11 relative forward-error perturbation bound.

## Main declarations

- `Papers.«arxiv-2412.11059».IsRealRBLSESol`,
  `Papers.«arxiv-2412.11059».IsMinNormRealRBLSESol`,
  `Papers.«arxiv-2412.11059».IsRealRBLSEResidualPair`: variational real RBLSE solution
  predicates and residual-pair formulation.
- `Papers.«arxiv-2412.11059».isRealRBLSESol_iff_isLSESol`,
  `Papers.«arxiv-2412.11059».isMinNormRealRBLSESol_iff_isMinNormLSESol`,
  `Papers.«arxiv-2412.11059».exists_qr_transpose_realColRep`,
  `Papers.«arxiv-2412.11059».real_rblse_unique_minNorm_qr`: equivalence between the real RBLSE
  problem and its associated real LSE problem, QR factorization of `(realColRep C)ᵀ`, and unique
  minimum-Frobenius-norm QR closed-form representation.
- `Papers.«arxiv-2412.11059».realNullProj`, `Papers.«arxiv-2412.11059».realAuxL`,
  `Papers.«arxiv-2412.11059».realCondB`, `Papers.«arxiv-2412.11059».realCondA`,
  `Papers.«arxiv-2412.11059».realRBLSESol`, `Papers.«arxiv-2412.11059».realResidual`,
  `Papers.«arxiv-2412.11059».realRelBoundCoeff`: null-space projection, conditioning factors,
  closed-form real RBLSE solution, residual, and relative forward-error sensitivity coefficient.
- `Papers.«arxiv-2412.11059».realColRep_norm_le_of_perturbation`,
  `Papers.«arxiv-2412.11059».exists_real_rblse_perturbation_abs_bound`,
  `Papers.«arxiv-2412.11059».exists_real_rblse_perturbation_rel_bound`,
  `Papers.«arxiv-2412.11059».exists_isBigO_real_rblse_perturbation_rel_bound`: normwise
  perturbation propagation and absolute, uniform relative, and asymptotic `O(ε²)` forward-error
  bounds.
- `Papers.«arxiv-2412.11059».real_rblse_perturbation_counterexample`: explicit counterexample
  showing that the `O(ε²)` relative forward-error bound can fail when stacked full column rank
  fails, even when `m ≥ n + d`, `(realColRep C).rank = 4 * p`, and `A, C, realRBLSESol` are
  nonzero.
- `Papers.«arxiv-2412.11059».realRBLSEAlgorithm`,
  `Papers.«arxiv-2412.11059».realRBLSEAlgorithm_exact_recovery`,
  `Papers.«arxiv-2412.11059».exists_nondegenerate_real_rblse_witness`: QR-based algorithm for the
  real RBLSE solution, exact recovery on noiseless real data, and a non-degenerate reduced
  biquaternion witness satisfying all hypotheses simultaneously.

## Source correspondence

Source: `RBLSE_Revision_cleaned.tex` (`arXiv:2412.11059`).

- `\label{sec4}`, `\label{eq3.1}`, `\label{eq3.2}`, `\label{eq6.1}`, `\label{eq6.2}`:
  `IsRealRBLSESol`, `IsMinNormRealRBLSESol`, `isRealRBLSESol_iff_isLSESol`,
  `isMinNormRealRBLSESol_iff_isMinNormLSESol`.
- `\label{thm3.3}`, `\label{eq6.3}`, `\label{eq6.4}`, `\label{eq6.5}`:
  `exists_qr_transpose_realColRep`, `real_rblse_unique_minNorm_qr`, `qr_eq_realRBLSESol`.
- `\label{rdeta1}`, `\label{deta2}`, `\label{perr1}`, `\label{prper4}`, `\label{thm4.8}`,
  `\label{url}`: `realNullProj`, `realAuxL`, `realCondB`, `realCondA`, `realRBLSESol`,
  `realResidual`, `realRelBoundCoeff`, `realColRep_norm_le_of_perturbation`,
  `exists_real_rblse_perturbation_abs_bound`, `exists_real_rblse_perturbation_rel_bound`,
  `exists_isBigO_real_rblse_perturbation_rel_bound`.
- `\label{alg2}`: `realRBLSEAlgorithm`, `realRBLSEAlgorithm_eq_realRBLSESol`,
  `isMinNormRealRBLSESol_realRBLSEAlgorithm`.
- `\label{ex1}` (part (a)): `IsRealRBLSEResidualPair`, `isRealRBLSEResidualPair_iff`,
  `residual_norm_eq_zero_of_isRealRBLSEResidualPair`,
  `constraint_norm_eq_zero_of_isRealRBLSEResidualPair`.
- `\label{ex1.1}`: `exists_real_rblse_perturbation_rel_bound`,
  `exists_isBigO_real_rblse_perturbation_rel_bound`, `exists_nondegenerate_real_rblse_witness`.
- `\label{ex4.1}`: `realRBLSEAlgorithm_exact_recovery`, `realRBLSEAlgorithm_recovery_error_zero`.

## Formalization notes

In `\label{thm4.8}` (`\label{url}`), the source preprint applies Equation 4.11 of Cox and
Higham (1999) to the real LSE problem `(realColRep A, realColRep B, realColRep C, realColRep D)`
under the standing assumptions `m ≥ n + d` and full row rank `(realColRep C).rank = 4 * p`,
without explicitly stating two additional hypotheses required by Equation 4.11:
1. Full stacked column rank `(Matrix.fromRows (realColRep C) (realColRep A)).rank = n`, which
   guarantees uniqueness and local rank stability of the LSE solution (whereas full row rank of
   `realColRep C` together with `m ≥ n + d` allows `(Matrix.fromRows (realColRep C)
   (realColRep A)).rank < n`).
2. Nonzero denominators `A ≠ 0`, `C ≠ 0`, and `realRBLSESol A B C D ≠ 0` in the relative
   forward-error ratio and condition coefficients.

Both hypotheses are stated explicitly in `exists_real_rblse_perturbation_rel_bound` and
`exists_isBigO_real_rblse_perturbation_rel_bound` (with a denominator-free version in
`exists_real_rblse_perturbation_abs_bound`), and sharpness of the stacked full-column-rank
hypothesis is demonstrated by `real_rblse_perturbation_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2412_11059

open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2412_11059

/-! ### 1. Real RBLSE Variational Problem and Residual Equivalence -/

section RealRBLSEProblem

/-- A real matrix `X : Matrix (Fin n) (Fin d) ℝ` solves the real reduced biquaternion
equality-constrained least-squares (RBLSE) problem for `(A, B, C, D)` if `C * ofRealMat X = D`
and `‖A * ofRealMat X - B‖_F ≤ ‖A * ofRealMat Y - B‖_F` whenever `C * ofRealMat Y = D`. -/
def IsRealRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  C * ofRealMat X = D ∧
    ∀ Y : Matrix (Fin n) (Fin d) ℝ,
      C * ofRealMat Y = D → ‖A * ofRealMat X - B‖ ≤ ‖A * ofRealMat Y - B‖

/-- Definitional expansion of `IsRealRBLSESol`. -/
theorem isRealRBLSESol_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    IsRealRBLSESol A B C D X ↔
      C * ofRealMat X = D ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℝ,
          C * ofRealMat Y = D → ‖A * ofRealMat X - B‖ ≤ ‖A * ofRealMat Y - B‖ := Iff.rfl

/-- Simplification characterization of `IsRealRBLSESol`. -/
@[simp, grind =] theorem isRealRBLSESol_iff {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℝ} :
    IsRealRBLSESol A B C D X ↔
      C * ofRealMat X = D ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℝ,
          C * ofRealMat Y = D → ‖A * ofRealMat X - B‖ ≤ ‖A * ofRealMat Y - B‖ := Iff.rfl

/-- A real matrix `X : Matrix (Fin n) (Fin d) ℝ` is a minimum-Frobenius-norm real RBLSE
solution for `(A, B, C, D)` if it solves the real RBLSE problem and has minimal Frobenius norm
among all real RBLSE solutions. -/
def IsMinNormRealRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  IsRealRBLSESol A B C D X ∧
    ∀ Y : Matrix (Fin n) (Fin d) ℝ, IsRealRBLSESol A B C D Y → ‖X‖ ≤ ‖Y‖

/-- Definitional expansion of `IsMinNormRealRBLSESol`. -/
theorem isMinNormRealRBLSESol_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    IsMinNormRealRBLSESol A B C D X ↔
      IsRealRBLSESol A B C D X ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℝ, IsRealRBLSESol A B C D Y → ‖X‖ ≤ ‖Y‖ := Iff.rfl

/-- Simplification characterization of `IsMinNormRealRBLSESol`. -/
@[simp, grind =] theorem isMinNormRealRBLSESol_iff {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℝ} :
    IsMinNormRealRBLSESol A B C D X ↔
      IsRealRBLSESol A B C D X ∧
        ∀ Y : Matrix (Fin n) (Fin d) ℝ, IsRealRBLSESol A B C D Y → ‖X‖ ≤ ‖Y‖ := Iff.rfl

/-- Residual-pair variational formulation of the real RBLSE problem: `(X, Rr)` minimizes `‖Rr‖_F`
subject to `A * ofRealMat X = B + Rr` and `C * ofRealMat X = D`. -/
def IsRealRBLSEResidualPair {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) (Rr : Matrix (Fin m) (Fin d) ReducedBiquat) : Prop :=
  A * ofRealMat X = B + Rr ∧ C * ofRealMat X = D ∧
    ∀ (Y : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin m) (Fin d) ReducedBiquat),
      A * ofRealMat Y = B + S → C * ofRealMat Y = D → ‖Rr‖ ≤ ‖S‖

/-- Definitional expansion of `IsRealRBLSEResidualPair`. -/
theorem isRealRBLSEResidualPair_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) (Rr : Matrix (Fin m) (Fin d) ReducedBiquat) :
    IsRealRBLSEResidualPair A B C D X Rr ↔
      A * ofRealMat X = B + Rr ∧ C * ofRealMat X = D ∧
        ∀ (Y : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin m) (Fin d) ReducedBiquat),
          A * ofRealMat Y = B + S → C * ofRealMat Y = D → ‖Rr‖ ≤ ‖S‖ := Iff.rfl

/-- Equivalence between the residual-pair formulation and the standard real RBLSE problem. -/
@[simp, grind =] theorem isRealRBLSEResidualPair_iff {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℝ} {Rr : Matrix (Fin m) (Fin d) ReducedBiquat} :
    IsRealRBLSEResidualPair A B C D X Rr ↔
      Rr = A * ofRealMat X - B ∧ IsRealRBLSESol A B C D X := by
  rw [isRealRBLSEResidualPair_def, isRealRBLSESol_iff]
  constructor
  · rintro ⟨hres, hcon, hmin⟩
    have hRr : Rr = A * ofRealMat X - B := by rw [hres, add_sub_cancel_left]
    refine ⟨hRr, hcon, fun Y hY ↦ ?_⟩
    have hYeq : A * ofRealMat Y = B + (A * ofRealMat Y - B) := (add_sub_cancel _ _).symm
    simpa only [← hRr] using hmin Y (A * ofRealMat Y - B) hYeq hY
  · rintro ⟨rfl, hcon, hmin⟩
    refine ⟨(add_sub_cancel _ _).symm, hcon, fun Y S hYS hY ↦ ?_⟩
    have hS : S = A * ofRealMat Y - B := by rw [hYS, add_sub_cancel_left]
    simpa only [hS] using hmin Y hY

/-- Exact residual norm identity `‖A * ofRealMat X - (B + Rr)‖_F = 0` for any residual pair. -/
theorem residual_norm_eq_zero_of_isRealRBLSEResidualPair {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℝ} {Rr : Matrix (Fin m) (Fin d) ReducedBiquat}
    (h : IsRealRBLSEResidualPair A B C D X Rr) :
    ‖A * ofRealMat X - (B + Rr)‖ = 0 := by
  rw [h.1, sub_self, norm_zero]

/-- Exact constraint norm identity `‖C * ofRealMat X - D‖_F = 0` for any residual pair. -/
theorem constraint_norm_eq_zero_of_isRealRBLSEResidualPair {m n p d : ℕ}
    {A : Matrix (Fin m) (Fin n) ReducedBiquat} {B : Matrix (Fin m) (Fin d) ReducedBiquat}
    {C : Matrix (Fin p) (Fin n) ReducedBiquat} {D : Matrix (Fin p) (Fin d) ReducedBiquat}
    {X : Matrix (Fin n) (Fin d) ℝ} {Rr : Matrix (Fin m) (Fin d) ReducedBiquat}
    (h : IsRealRBLSEResidualPair A B C D X Rr) :
    ‖C * ofRealMat X - D‖ = 0 := by
  rw [h.2.1, sub_self, norm_zero]

end RealRBLSEProblem

/-! ### 2. Reduction to Real LSE and Unique Minimum-Norm QR Closed Form -/

section RealLSEEquivalence

/-- A real matrix `X` solves the real RBLSE problem for `(A, B, C, D)` if and only if `X` solves
the associated real LSE problem for `(realColRep A, realColRep B, realColRep C, realColRep D)`. -/
theorem isRealRBLSESol_iff_isLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    IsRealRBLSESol A B C D X ↔
      IsLSESol (realColRep A) (realColRep B) (realColRep C) (realColRep D) X := by
  rw [isRealRBLSESol_iff, isLSESol_iff]
  simp_rw [mul_ofRealMat_eq_iff, frobenius_mul_ofRealMat_sub]

/-- A real matrix `X` is a minimum-Frobenius-norm real RBLSE solution for `(A, B, C, D)` if and
only if `X` is a minimum-Frobenius-norm LSE solution for `(realColRep A, realColRep B,
realColRep C, realColRep D)`. -/
theorem isMinNormRealRBLSESol_iff_isMinNormLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    IsMinNormRealRBLSESol A B C D X ↔
      IsMinNormLSESol (realColRep A) (realColRep B) (realColRep C) (realColRep D) X := by
  rw [isMinNormRealRBLSESol_iff, isMinNormLSESol_iff]
  simp_rw [isRealRBLSESol_iff_isLSESol]

/-- If `(realColRep C).rank = 4 * p`, then `4 * p ≤ n` and `(realColRep C)ᵀ` admits a QR
factorization `(realColRep C)ᵀ = Q * vStackNat R 0` with `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`
and upper-triangular invertible `R : Matrix (Fin (4 * p)) (Fin (4 * p)) ℝ`. -/
theorem exists_qr_transpose_realColRep {p n : ℕ} {C : Matrix (Fin p) (Fin n) ReducedBiquat}
    (hC : (realColRep C).rank = 4 * p) :
    4 * p ≤ n ∧ ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin (4 * p)) (Fin (4 * p)) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ R.IsUpperTriangular ∧ IsUnit R ∧
      (realColRep C)ᵀ = Q * vStackNat (n := n) R 0 := by
  obtain ⟨hp, Q, R, hQ, hR_tri, hR, hQR⟩ := exists_qr_conjTranspose_of_fullRowRank hC
  refine ⟨hp, Q, R, ?_, hR_tri, hR, ?_⟩
  · simpa only [Matrix.mem_orthogonalGroup_iff, Matrix.mem_unitaryGroup_iff,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQR

/-- Over `ℝ`, `qrLSESol Q R P₁ P₂ B D` agrees with the transpose-based QR closed form. -/
theorem qrLSESol_real_eq {m n p d : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P₁ : Matrix (Fin m) (Fin p) ℝ) (P₂ : Matrix (Fin m) (Fin (n - p)) ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin p) (Fin d) ℝ) :
    qrLSESol Q R P₁ P₂ B D =
      Q * vStackNat (n := n) ((Rᵀ)⁻¹ * D) (P₂.pinv * (B - P₁ * ((Rᵀ)⁻¹ * D))) := by
  rw [qrLSESol_def, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Unique minimum-norm QR closed form of the real RBLSE problem**: under full row rank
`(realColRep C).rank = 4 * p`, an orthogonal QR factorization `(realColRep C)ᵀ = Q * [R; 0]` with
upper-triangular invertible `R`, and partition `realColRep A * Q = [P₁, P₂]`, a real matrix `X`
is a minimum-Frobenius-norm real RBLSE solution if and only if
`X = Q * [(Rᵀ)⁻¹ * realColRep D; P₂⁺ * (realColRep B - P₁ * ((Rᵀ)⁻¹ * realColRep D))]`. -/
theorem real_rblse_unique_minNorm_qr {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin (4 * p)) (Fin (4 * p)) ℝ)
    (P₁ : Matrix (Fin (4 * m)) (Fin (4 * p)) ℝ)
    (P₂ : Matrix (Fin (4 * m)) (Fin (n - 4 * p)) ℝ)
    (hC : (realColRep C).rank = 4 * p) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : (realColRep C)ᵀ = Q * vStackNat (n := n) R 0)
    (hAQ : realColRep A * Q = hStackNat (n := n) P₁ P₂) :
    ∀ X : Matrix (Fin n) (Fin d) ℝ,
      IsMinNormRealRBLSESol A B C D X ↔
        X = Q * vStackNat (n := n) ((Rᵀ)⁻¹ * realColRep D)
          (P₂.pinv * (realColRep B - P₁ * ((Rᵀ)⁻¹ * realColRep D))) := by
  intro X
  have hQu : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    simpa only [Matrix.mem_unitaryGroup_iff, Matrix.mem_orthogonalGroup_iff,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hQRH : (realColRep C)ᴴ = Q * vStackNat (n := n) R 0 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQR
  rw [isMinNormRealRBLSESol_iff_isMinNormLSESol,
    isMinNormLSESol_iff_eq_qrLSESol (realColRep A) (realColRep B) (realColRep C) (realColRep D)
      hC hQu hR_tri hR hQRH hAQ X,
    qrLSESol_real_eq]

end RealLSEEquivalence

/-! ### 3. Real Condition Quantities and Perturbation Sensitivity Bounds -/

section RealPerturbation

/-- Orthogonal projector `1 - (realColRep C)⁺ * realColRep C` onto the null space of
`realColRep C`. -/
noncomputable def realNullProj {p n : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    Matrix (Fin n) (Fin n) ℝ :=
  lseNullProj (realColRep C)

/-- Auxiliary oblique constraint-solution matrix
`(1 - (realColRep A * realNullProj C)⁺ * realColRep A) * (realColRep C)⁺`. -/
noncomputable def realAuxL {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    Matrix (Fin n) (Fin (4 * p)) ℝ :=
  lseAuxL (realColRep A) (realColRep C)

/-- Mixed Frobenius–spectral conditioning factor
`‖realColRep A‖_F * spectralNorm (realColRep A * realNullProj C)⁺`. -/
noncomputable def realCondB {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) : ℝ :=
  lseCondB (realColRep A) (realColRep C)

/-- Mixed Frobenius–spectral conditioning factor
`‖realColRep C‖_F * spectralNorm (realAuxL A C)`. -/
noncomputable def realCondA {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) : ℝ :=
  lseCondA (realColRep A) (realColRep C)

/-- Closed-form null-space solution of the real RBLSE problem for `(A, B, C, D)`. -/
noncomputable def realRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    Matrix (Fin n) (Fin d) ℝ :=
  lseSol (realColRep A) (realColRep B) (realColRep C) (realColRep D)

/-- Real representation residual `realColRep B - realColRep A * realRBLSESol A B C D`. -/
noncomputable def realResidual {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    Matrix (Fin (4 * m)) (Fin d) ℝ :=
  lseResidual (realColRep A) (realColRep B) (realColRep C) (realColRep D)

/-- First-order relative forward-error sensitivity coefficient for the real RBLSE problem. -/
noncomputable def realRelBoundCoeff {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) : ℝ :=
  lseRelBoundCoeff (realColRep A) (realColRep B) (realColRep C) (realColRep D)

theorem realNullProj_eq_lseNullProj {p n : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realNullProj C = lseNullProj (realColRep C) := rfl

theorem realAuxL_eq_lseAuxL {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realAuxL A C = lseAuxL (realColRep A) (realColRep C) := rfl

theorem realCondB_eq_lseCondB {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realCondB A C = lseCondB (realColRep A) (realColRep C) := rfl

theorem realCondA_eq_lseCondA {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realCondA A C = lseCondA (realColRep A) (realColRep C) := rfl

theorem realRBLSESol_eq_lseSol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    realRBLSESol A B C D =
      lseSol (realColRep A) (realColRep B) (realColRep C) (realColRep D) := rfl

theorem realResidual_eq_lseResidual {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    realResidual A B C D =
      lseResidual (realColRep A) (realColRep B) (realColRep C) (realColRep D) := rfl

theorem realRelBoundCoeff_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    realRelBoundCoeff A B C D =
      lseRelBoundCoeff (realColRep A) (realColRep B) (realColRep C) (realColRep D) := rfl

/-- Explicit formula `realNullProj C = 1 - (realColRep C).pinv * realColRep C`. -/
theorem realNullProj_def {p n : ℕ} (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realNullProj C = 1 - (realColRep C).pinv * realColRep C :=
  lseNullProj_def (realColRep C)

/-- Explicit formula for `realAuxL A C`. -/
theorem realAuxL_def {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realAuxL A C =
      (1 - (realColRep A * realNullProj C).pinv * realColRep A) * (realColRep C).pinv :=
  lseAuxL_def (realColRep A) (realColRep C)

/-- Explicit formula `realCondB A C = ‖realColRep A‖_F * ‖(realColRep A * realNullProj C)⁺‖₂`. -/
theorem realCondB_def {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realCondB A C = ‖realColRep A‖ * spectralNorm (realColRep A * realNullProj C).pinv :=
  lseCondB_def (realColRep A) (realColRep C)

/-- Explicit formula `realCondA A C = ‖realColRep C‖_F * ‖realAuxL A C‖₂`. -/
theorem realCondA_def {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat) :
    realCondA A C = ‖realColRep C‖ * spectralNorm (realAuxL A C) :=
  lseCondA_def (realColRep A) (realColRep C)

/-- Explicit formula for `realRBLSESol A B C D`. -/
theorem realRBLSESol_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    realRBLSESol A B C D =
      realAuxL A C * realColRep D + (realColRep A * realNullProj C).pinv * realColRep B :=
  lseSol_def (realColRep A) (realColRep B) (realColRep C) (realColRep D)

/-- Explicit formula `realResidual A B C D = realColRep B - realColRep A * realRBLSESol A B C D`.
-/
theorem realResidual_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    realResidual A B C D = realColRep B - realColRep A * realRBLSESol A B C D :=
  lseResidual_def (realColRep A) (realColRep B) (realColRep C) (realColRep D)

/-- Term-by-term expansion of `realRelBoundCoeff A B C D` matching the relative forward-error
coefficient. -/
theorem realRelBoundCoeff_eq {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat) :
    realRelBoundCoeff A B C D =
      realCondA A C * (‖realColRep D‖ / (‖realColRep C‖ * ‖realRBLSESol A B C D‖) + 1) +
        realCondB A C * (‖realColRep B‖ / (‖realColRep A‖ * ‖realRBLSESol A B C D‖) + 1) +
        (realCondB A C) ^ 2 *
          ((‖realColRep C‖ / ‖realColRep A‖) * spectralNorm (realColRep A * realAuxL A C) + 1) *
          (‖realResidual A B C D‖ / (‖realColRep A‖ * ‖realRBLSESol A B C D‖)) :=
  lseRelBoundCoeff_def (realColRep A) (realColRep B) (realColRep C) (realColRep D)

/-- Under full row rank `(realColRep C).rank = 4 * p`, `realRBLSESol A B C D` is a
minimum-Frobenius-norm real RBLSE solution. -/
theorem isMinNormRealRBLSESol_realRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p) :
    IsMinNormRealRBLSESol A B C D (realRBLSESol A B C D) :=
  (isMinNormRealRBLSESol_iff_isMinNormLSESol A B C D _).mpr
    (isMinNormLSESol_lseSol (realColRep A) (realColRep B) (realColRep D) hC)

/-- Under full row rank `(realColRep C).rank = 4 * p`, `IsMinNormRealRBLSESol A B C D X` holds if
and only if `X = realRBLSESol A B C D`. -/
theorem isMinNormRealRBLSESol_iff_eq_realRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p) (X : Matrix (Fin n) (Fin d) ℝ) :
    IsMinNormRealRBLSESol A B C D X ↔ X = realRBLSESol A B C D :=
  (isMinNormRealRBLSESol_iff_isMinNormLSESol A B C D X).trans
    (isMinNormLSESol_iff_eq_lseSol (realColRep A) (realColRep B) (realColRep D) hC X)

/-- Equivalence between the QR closed form and `realRBLSESol` under full row rank
`(realColRep C).rank = 4 * p`. -/
theorem qr_eq_realRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin (4 * p)) (Fin (4 * p)) ℝ}
    {P₁ : Matrix (Fin (4 * m)) (Fin (4 * p)) ℝ}
    {P₂ : Matrix (Fin (4 * m)) (Fin (n - 4 * p)) ℝ}
    (hC : (realColRep C).rank = 4 * p) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : (realColRep C)ᵀ = Q * vStackNat (n := n) R 0)
    (hAQ : realColRep A * Q = hStackNat (n := n) P₁ P₂) :
    Q * vStackNat (n := n) ((Rᵀ)⁻¹ * realColRep D)
        (P₂.pinv * (realColRep B - P₁ * ((Rᵀ)⁻¹ * realColRep D))) =
      realRBLSESol A B C D :=
  ((real_rblse_unique_minNorm_qr A B C D Q R P₁ P₂ hC hQ hR_tri hR hQR hAQ
    (realRBLSESol A B C D)).mp (isMinNormRealRBLSESol_realRBLSESol A B C D hC)).symm

/-- Under full row rank `(realColRep C).rank = 4 * p` and full stacked column rank
`(Matrix.fromRows (realColRep C) (realColRep A)).rank = n`, `IsRealRBLSESol A B C D X` holds if
and only if `X = realRBLSESol A B C D`. -/
theorem isRealRBLSESol_iff_eq_realRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p)
    (hCA : (Matrix.fromRows (realColRep C) (realColRep A)).rank = n)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    IsRealRBLSESol A B C D X ↔ X = realRBLSESol A B C D :=
  (isRealRBLSESol_iff_isLSESol A B C D X).trans
    (isLSESol_iff_eq_lseSol (realColRep A) (realColRep B) (realColRep D) hC hCA X)

/-- Normwise perturbation transfer to the first real block column: if `‖ΔM‖_F ≤ ε * ‖M‖_F`, then
`‖realColRep ΔM‖_F ≤ ε * ‖realColRep M‖_F`. -/
theorem realColRep_norm_le_of_perturbation {m n : ℕ}
    {M ΔM : Matrix (Fin m) (Fin n) ReducedBiquat} {ε : ℝ}
    (h : ‖ΔM‖ ≤ ε * ‖M‖) : ‖realColRep ΔM‖ ≤ ε * ‖realColRep M‖ := by
  rwa [← frobenius_eq_realColRep ΔM, ← frobenius_eq_realColRep M]

/-- **Denominator-free absolute perturbation bound for the real RBLSE problem**: under full row
rank `(realColRep C).rank = 4 * p` and full stacked column rank
`(Matrix.fromRows (realColRep C) (realColRep A)).rank = n`, sufficiently small normwise
perturbations preserve both rank conditions, maintain minimum-norm real RBLSE solvability, and
satisfy the Cox–Higham linear-plus-quadratic absolute forward-error bound. -/
theorem exists_real_rblse_perturbation_abs_bound {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p)
    (hCA : (Matrix.fromRows (realColRep C) (realColRep A)).rank = n) :
    ∃ ε₀ > 0, ∃ K ≥ 0, ∀ ε ∈ Set.Icc 0 ε₀,
      ∀ (ΔA : Matrix (Fin m) (Fin n) ReducedBiquat)
        (ΔB : Matrix (Fin m) (Fin d) ReducedBiquat)
        (ΔC : Matrix (Fin p) (Fin n) ReducedBiquat)
        (ΔD : Matrix (Fin p) (Fin d) ReducedBiquat),
        ‖ΔA‖ ≤ ε * ‖A‖ → ‖ΔB‖ ≤ ε * ‖B‖ → ‖ΔC‖ ≤ ε * ‖C‖ → ‖ΔD‖ ≤ ε * ‖D‖ →
        (realColRep (C + ΔC)).rank = 4 * p ∧
        (Matrix.fromRows (realColRep (C + ΔC)) (realColRep (A + ΔA))).rank = n ∧
        IsMinNormRealRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)
          (realRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)) ∧
        ‖realRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) - realRBLSESol A B C D‖ ≤
          ε * (spectralNorm (realAuxL A C) *
              (‖realColRep D‖ + ‖realColRep C‖ * ‖realRBLSESol A B C D‖) +
            spectralNorm (realColRep A * realNullProj C).pinv *
              (‖realColRep B‖ + ‖realColRep A‖ * ‖realRBLSESol A B C D‖) +
            spectralNorm (realColRep A * realNullProj C).pinv ^ 2 *
              (‖realColRep C‖ * spectralNorm (realColRep A * realAuxL A C) + ‖realColRep A‖) *
              ‖realResidual A B C D‖) +
          K * ε ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, K, hK_nn, habs⟩ :=
    exists_lse_perturbation_abs_bound (realColRep A) (realColRep B) (realColRep C) (realColRep D)
      hC hCA
  refine ⟨ε₀, hε₀_pos, K, hK_nn, fun ε hε ΔA ΔB ΔC ΔD hΔA hΔB hΔC hΔD ↦ ?_⟩
  obtain ⟨hChat_rank, hCAhat_rank, hbound⟩ := habs ε hε (realColRep ΔA) (realColRep ΔB)
    (realColRep ΔC) (realColRep ΔD) (realColRep_norm_le_of_perturbation hΔA)
    (realColRep_norm_le_of_perturbation hΔB) (realColRep_norm_le_of_perturbation hΔC)
    (realColRep_norm_le_of_perturbation hΔD)
  rw [← realColRep_add C ΔC] at hChat_rank
  rw [← realColRep_add C ΔC, ← realColRep_add A ΔA] at hCAhat_rank
  refine ⟨hChat_rank, hCAhat_rank,
    isMinNormRealRBLSESol_realRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) hChat_rank, ?_⟩
  simpa only [realRBLSESol_eq_lseSol, realAuxL_eq_lseAuxL, realNullProj_eq_lseNullProj,
    realResidual_eq_lseResidual, realColRep_add] using hbound

/-- **Uniform relative forward-error bound for the real RBLSE problem**: for nonzero `A`, `C`, and
`realRBLSESol A B C D` with `(realColRep C).rank = 4 * p` and
`(Matrix.fromRows (realColRep C) (realColRep A)).rank = n`, sufficiently small normwise
perturbations preserve rank and minimum-norm solvability and satisfy the relative forward-error
bound with first-order coefficient `realRelBoundCoeff A B C D`. -/
theorem exists_real_rblse_perturbation_rel_bound {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p)
    (hCA : (Matrix.fromRows (realColRep C) (realColRep A)).rank = n)
    (hA : A ≠ 0) (hC0 : C ≠ 0) (hX : realRBLSESol A B C D ≠ 0) :
    ∃ ε₀ > 0, ∃ K ≥ 0, ∀ ε ∈ Set.Icc 0 ε₀,
      ∀ (ΔA : Matrix (Fin m) (Fin n) ReducedBiquat)
        (ΔB : Matrix (Fin m) (Fin d) ReducedBiquat)
        (ΔC : Matrix (Fin p) (Fin n) ReducedBiquat)
        (ΔD : Matrix (Fin p) (Fin d) ReducedBiquat),
        ‖ΔA‖ ≤ ε * ‖A‖ → ‖ΔB‖ ≤ ε * ‖B‖ → ‖ΔC‖ ≤ ε * ‖C‖ → ‖ΔD‖ ≤ ε * ‖D‖ →
        (realColRep (C + ΔC)).rank = 4 * p ∧
        (Matrix.fromRows (realColRep (C + ΔC)) (realColRep (A + ΔA))).rank = n ∧
        IsMinNormRealRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)
          (realRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD)) ∧
        ‖realRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) - realRBLSESol A B C D‖ /
            ‖realRBLSESol A B C D‖ ≤
          ε * realRelBoundCoeff A B C D + K * ε ^ 2 := by
  have hAr : realColRep A ≠ 0 := by simpa only [realColRep_zero] using realColRep_injective.ne hA
  have hCr : realColRep C ≠ 0 := by simpa only [realColRep_zero] using realColRep_injective.ne hC0
  obtain ⟨ε₀, hε₀_pos, K, hK_nn, hrel⟩ :=
    exists_lse_perturbation_rel_bound (realColRep A) (realColRep B) (realColRep C) (realColRep D)
      hC hCA hAr hCr hX
  refine ⟨ε₀, hε₀_pos, K, hK_nn, fun ε hε ΔA ΔB ΔC ΔD hΔA hΔB hΔC hΔD ↦ ?_⟩
  obtain ⟨hChat_rank, hCAhat_rank, hbound⟩ := hrel ε hε (realColRep ΔA) (realColRep ΔB)
    (realColRep ΔC) (realColRep ΔD) (realColRep_norm_le_of_perturbation hΔA)
    (realColRep_norm_le_of_perturbation hΔB) (realColRep_norm_le_of_perturbation hΔC)
    (realColRep_norm_le_of_perturbation hΔD)
  rw [← realColRep_add C ΔC] at hChat_rank
  rw [← realColRep_add C ΔC, ← realColRep_add A ΔA] at hCAhat_rank
  refine ⟨hChat_rank, hCAhat_rank,
    isMinNormRealRBLSESol_realRBLSESol (A + ΔA) (B + ΔB) (C + ΔC) (D + ΔD) hChat_rank, ?_⟩
  simpa only [realRBLSESol_eq_lseSol, realRelBoundCoeff_def, realColRep_add] using hbound

/-- **Asymptotic `O(ε²)` relative forward-error bound for the real RBLSE problem**: for any
`ε`-indexed perturbation family `(ΔA ε, ΔB ε, ΔC ε, ΔD ε)` bounded normwise for `0 ≤ ε`, there
exists `r =O[nhdsWithin 0 (Set.Ici 0)] (fun ε ↦ ε ^ 2)` such that eventually as `ε → 0⁺`,
the perturbed ranks and minimum-norm solvability are preserved and the relative forward error is
bounded by `ε * realRelBoundCoeff A B C D + r ε`. -/
theorem exists_isBigO_real_rblse_perturbation_rel_bound {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p)
    (hCA : (Matrix.fromRows (realColRep C) (realColRep A)).rank = n)
    (hA : A ≠ 0) (hC0 : C ≠ 0) (hX : realRBLSESol A B C D ≠ 0)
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
        (realColRep (C + ΔC ε)).rank = 4 * p ∧
        (Matrix.fromRows (realColRep (C + ΔC ε)) (realColRep (A + ΔA ε))).rank = n ∧
        IsMinNormRealRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε)
          (realRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε)) ∧
        ‖realRBLSESol (A + ΔA ε) (B + ΔB ε) (C + ΔC ε) (D + ΔD ε) - realRBLSESol A B C D‖ /
            ‖realRBLSESol A B C D‖ ≤
          ε * realRelBoundCoeff A B C D + r ε := by
  obtain ⟨ε₀, hε₀_pos, K, hK_nn, hrel⟩ :=
    exists_real_rblse_perturbation_rel_bound A B C D hC hCA hA hC0 hX
  refine ⟨fun ε ↦ K * ε ^ 2, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨K, Filter.Eventually.of_forall fun ε ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
  · filter_upwards [Icc_mem_nhdsGE hε₀_pos] with ε hε
    exact hrel ε hε (ΔA ε) (ΔB ε) (ΔC ε) (ΔD ε) (hΔA hε.1) (hΔB hε.1) (hΔC hε.1) (hΔD hε.1)

end RealPerturbation

/-! ### 4. Sharpness Counterexample When Stacked Full Column Rank Fails -/

section Counterexample

private def ceA : Matrix (Fin 7) (Fin 6) ReducedBiquat :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 4 then 1 else 0

private def ceB : Matrix (Fin 7) (Fin 1) ReducedBiquat :=
  Matrix.of fun i _ ↦ if i = 0 ∨ i = 1 then 1 else 0

private def ceC : Matrix (Fin 1) (Fin 6) ReducedBiquat :=
  Matrix.of fun _ j ↦ ![1, unitI, unitJ, unitK, 0, 0] j

private def ceD : Matrix (Fin 1) (Fin 1) ReducedBiquat :=
  Matrix.of fun _ _ ↦ 1

private noncomputable def ceΔA (ε : ℝ) : Matrix (Fin 7) (Fin 6) ReducedBiquat :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 5 then ε • (1 : ReducedBiquat) else 0

private def ceX₀ : Matrix (Fin 6) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 ∨ i = 4 then 1 else 0

private noncomputable def ceXhat (ε : ℝ) : Matrix (Fin 6) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 ∨ i = 4 then 1 else if i = 5 then ε⁻¹ else 0

private lemma ceC_realColRep_apply (a : Fin 4) (j : Fin 6) :
    realColRep ceC (finProdFinEquiv (a, (0 : Fin 1))) j = if (j : ℕ) = a then 1 else 0 := by
  rw [realColRep_apply_finProdFinEquiv]
  fin_cases a <;> fin_cases j <;> simp [ceC]

private lemma ceC_rank : (realColRep ceC).rank = 4 * 1 := by
  have hCC : realColRep ceC * (realColRep ceC)ᵀ = 1 := by
    ext r s
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, ceC_realColRep_apply]
    let j₀ : Fin 6 := ⟨a, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · by_cases hab : a = b
      · subst hab; simp [j₀]
      · have hne : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
        simp [j₀, hne, hab]
    · intro k _ hkj
      have hka : (k : ℕ) ≠ a := fun h ↦ hkj (Fin.ext h)
      simp [hka]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  refine le_antisymm (by simpa using (realColRep ceC).rank_le_card_height) ?_
  have h1 : (1 : Matrix (Fin (4 * 1)) (Fin (4 * 1)) ℝ).rank ≤ (realColRep ceC).rank := by
    rw [← hCC]; exact Matrix.rank_mul_le_left (realColRep ceC) (realColRep ceC)ᵀ
  simpa using h1

private lemma ceCA_rank_lt : (Matrix.fromRows (realColRep ceC) (realColRep ceA)).rank < 6 := by
  have hle : (Matrix.fromRows (realColRep ceC) (realColRep ceA)).rank ≤ 6 := by
    simpa using (Matrix.fromRows (realColRep ceC) (realColRep ceA)).rank_le_card_width
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hinj :=
    (Matrix.fromRows (realColRep ceC) (realColRep ceA)).rank_eq_card_iff_mulVec_injective.mp
      (heq.trans (Fintype.card_fin 6).symm)
  let v : Fin 6 → ℝ := fun j ↦ if j = 5 then 1 else 0
  have hv0 : (Matrix.fromRows (realColRep ceC) (realColRep ceA)) *ᵥ v = 0 := by
    ext (r | r)
    · obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Matrix.fromRows_apply_inl, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Finset.sum_eq_zero]
      intro j _
      by_cases hj : j = 5
      · subst hj; rw [ceC_realColRep_apply]; simp [v]; omega
      · simp [v, hj]
    · obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
      simp only [Matrix.fromRows_apply_inr, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Finset.sum_eq_zero]
      intro j _
      by_cases hj : j = 5
      · subst hj; rw [realColRep_apply_finProdFinEquiv]; fin_cases a <;> simp [ceA]
      · simp [v, hj]
  have hv_eq : v = 0 := hinj (hv0.trans (Matrix.mulVec_zero _).symm)
  have h1 := congrFun hv_eq 5
  simp [v] at h1

private lemma ceC_mul_iff (Y : Matrix (Fin 6) (Fin 1) ℝ) :
    ceC * ofRealMat Y = ceD ↔ Y 0 0 = 1 ∧ Y 1 0 = 0 ∧ Y 2 0 = 0 ∧ Y 3 0 = 0 := by
  have hmul : (ceC * ofRealMat Y) 0 0 =
      mkReal (Y 0 0) (Y 1 0) (Y 2 0) (Y 3 0) := by
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    ext <;> simp [ceC]
  constructor
  · intro h
    have h00 : (ceC * ofRealMat Y) 0 0 = ceD 0 0 := congrArg (fun M ↦ M 0 0) h
    rw [hmul] at h00
    have h0 : coord0 (mkReal (Y 0 0) (Y 1 0) (Y 2 0) (Y 3 0)) = coord0 (ceD 0 0) :=
      congrArg coord0 h00
    have h1 : coord1 (mkReal (Y 0 0) (Y 1 0) (Y 2 0) (Y 3 0)) = coord1 (ceD 0 0) :=
      congrArg coord1 h00
    have h2 : coord2 (mkReal (Y 0 0) (Y 1 0) (Y 2 0) (Y 3 0)) = coord2 (ceD 0 0) :=
      congrArg coord2 h00
    have h3 : coord3 (mkReal (Y 0 0) (Y 1 0) (Y 2 0) (Y 3 0)) = coord3 (ceD 0 0) :=
      congrArg coord3 h00
    simp only [coord0_mkReal, coord1_mkReal, coord2_mkReal, coord3_mkReal, ceD, Matrix.of_apply,
      coord0_one, coord1_one, coord2_one, coord3_one] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hmul, h0, h1, h2, h3]
    ext <;> simp [ceD]

private lemma ceA_mul_sub_ceB_apply (Y : Matrix (Fin 6) (Fin 1) ℝ) (i : Fin 7) :
    (ceA * ofRealMat Y - ceB) i 0 =
      if i = 0 then algebraMap ℂ ReducedBiquat ((Y 4 0 - 1 : ℝ) : ℂ)
      else if i = 1 then -1 else 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> simp [ceA, ceB, Complex.ofReal_sub]

private lemma ceX₀_isMinNorm : IsMinNormRealRBLSESol ceA ceB ceC ceD ceX₀ := by
  have hX₀_con : ceC * ofRealMat ceX₀ = ceD := (ceC_mul_iff ceX₀).mpr (by simp [ceX₀])
  have hX₀_res : ceA * ofRealMat ceX₀ - ceB =
      Matrix.of fun i _ ↦ if i = 1 then (-1 : ReducedBiquat) else 0 := by
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [ceA_mul_sub_ceB_apply, Matrix.of_apply]
    fin_cases i <;> simp [ceX₀]
  have hX₀_norm_sq : ‖ceA * ofRealMat ceX₀ - ceB‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_reducedBiquat, hX₀_res]
    simp only [Fintype.sum_unique, Matrix.of_apply]
    rw [Finset.sum_eq_single (1 : Fin 7)]
    · have h1n : ‖(-1 : ReducedBiquat)‖ = 1 := by
        rw [norm_neg, ← map_one (algebraMap ℂ ReducedBiquat), norm_algebraMap_complex, norm_one]
      simp [h1n]
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ (1 : Fin 7)) hmem
  have hX₀_lse : IsRealRBLSESol ceA ceB ceC ceD ceX₀ := by
    refine ⟨hX₀_con, fun Y _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
    rw [hX₀_norm_sq, frobenius_norm_sq_reducedBiquat]
    have hterm : ‖(ceA * ofRealMat Y - ceB) 1 0‖ ^ 2 ≤
        ∑ i : Fin 7, ∑ j : Fin 1, ‖(ceA * ofRealMat Y - ceB) i j‖ ^ 2 := by
      simpa only [Fintype.sum_unique, Fin.default_eq_zero] using
        Finset.single_le_sum (f := fun i : Fin 7 ↦ ‖(ceA * ofRealMat Y - ceB) i 0‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 7))
    have h1eq : ‖(ceA * ofRealMat Y - ceB) 1 0‖ ^ 2 = 1 := by
      rw [ceA_mul_sub_ceB_apply]
      have h1n : ‖(-1 : ReducedBiquat)‖ = 1 := by
        rw [norm_neg, ← map_one (algebraMap ℂ ReducedBiquat), norm_algebraMap_complex, norm_one]
      simp [h1n]
    linarith
  refine ⟨hX₀_lse, fun Y hY ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  obtain ⟨hY0, hY1, hY2, hY3⟩ := (ceC_mul_iff Y).mp hY.1
  have hY_norm_le : ‖ceA * ofRealMat Y - ceB‖ ^ 2 ≤ 1 := by
    simpa only [hX₀_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hY.2 ceX₀ hX₀_con) 2
  have h01_le :
      ‖(ceA * ofRealMat Y - ceB) 0 0‖ ^ 2 + ‖(ceA * ofRealMat Y - ceB) 1 0‖ ^ 2 ≤
        ‖ceA * ofRealMat Y - ceB‖ ^ 2 := by
    rw [frobenius_norm_sq_reducedBiquat]
    simpa only [Fintype.sum_unique, Fin.default_eq_zero] using
      Finset.add_le_sum (f := fun i : Fin 7 ↦ ‖(ceA * ofRealMat Y - ceB) i 0‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 7)) (Finset.mem_univ (1 : Fin 7))
        (by decide)
  have h1eq : ‖(ceA * ofRealMat Y - ceB) 1 0‖ ^ 2 = 1 := by
    rw [ceA_mul_sub_ceB_apply]
    have h1n : ‖(-1 : ReducedBiquat)‖ = 1 := by
      rw [norm_neg, ← map_one (algebraMap ℂ ReducedBiquat), norm_algebraMap_complex, norm_one]
    simp [h1n]
  have h0eq : ‖(ceA * ofRealMat Y - ceB) 0 0‖ = 0 := by
    have hsq0 : ‖(ceA * ofRealMat Y - ceB) 0 0‖ ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  rw [ceA_mul_sub_ceB_apply] at h0eq
  simp only [↓reduceIte, norm_algebraMap_complex, Complex.norm_real, Real.norm_eq_abs,
    abs_eq_zero] at h0eq
  have hY4 : Y 4 0 = 1 := sub_eq_zero.mp h0eq
  have hX₀_sq : ‖ceX₀‖ ^ 2 = 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fintype.sum_unique, Fin.default_eq_zero]
    rw [Fin.sum_univ_six]; simp [ceX₀]; norm_num
  have hY_sq : 2 ≤ ‖Y‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fintype.sum_unique, Fin.default_eq_zero]
    rw [Fin.sum_univ_six]; simp [hY0, hY1, hY2, hY3, hY4]
    linarith [sq_nonneg (Y 5 0)]
  linarith

private lemma ceA_pert_mul_sub_ceB_apply {ε : ℝ} (Y : Matrix (Fin 6) (Fin 1) ℝ) (i : Fin 7) :
    ((ceA + ceΔA ε) * ofRealMat Y - ceB) i 0 =
      if i = 0 then algebraMap ℂ ReducedBiquat ((Y 4 0 - 1 : ℝ) : ℂ)
      else if i = 1 then algebraMap ℂ ReducedBiquat ((ε * Y 5 0 - 1 : ℝ) : ℂ) else 0 := by
  rw [Matrix.sub_apply, Matrix.add_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> ext <;> simp [ceA, ceΔA, ceB]

private lemma ceXhat_isMinNorm {ε : ℝ} (hε : 0 < ε) :
    IsMinNormRealRBLSESol (ceA + ceΔA ε) ceB ceC ceD (ceXhat ε) := by
  have hcon : ceC * ofRealMat (ceXhat ε) = ceD := (ceC_mul_iff (ceXhat ε)).mpr (by simp [ceXhat])
  have hzero : (ceA + ceΔA ε) * ofRealMat (ceXhat ε) - ceB = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [ceA_pert_mul_sub_ceB_apply, Matrix.zero_apply]
    fin_cases i <;> simp [ceXhat, mul_inv_cancel₀ hε.ne']
  have hlse : IsRealRBLSESol (ceA + ceΔA ε) ceB ceC ceD (ceXhat ε) :=
    ⟨hcon, fun Y _ ↦ by rw [hzero, norm_zero]; exact norm_nonneg _⟩
  refine ⟨hlse, fun Y hY ↦ ?_⟩
  have hYnorm0 : ‖(ceA + ceΔA ε) * ofRealMat Y - ceB‖ = 0 :=
    le_antisymm (by simpa only [hzero, norm_zero] using hY.2 (ceXhat ε) hcon) (norm_nonneg _)
  have hYzero : (ceA + ceΔA ε) * ofRealMat Y - ceB = 0 := norm_eq_zero.mp hYnorm0
  have h00 : ((ceA + ceΔA ε) * ofRealMat Y - ceB) 0 0 = 0 := by rw [hYzero, Matrix.zero_apply]
  have h10 : ((ceA + ceΔA ε) * ofRealMat Y - ceB) 1 0 = 0 := by rw [hYzero, Matrix.zero_apply]
  rw [ceA_pert_mul_sub_ceB_apply] at h00 h10
  simp only [↓reduceIte, show (1 : Fin 7) ≠ 0 by decide] at h00 h10
  have h00' := congrArg coord0 h00
  rw [coord0_algebraMap_complex, Complex.ofReal_re, coord0_zero] at h00'
  have hY4 : Y 4 0 = 1 := sub_eq_zero.mp h00'
  have h10' := congrArg coord0 h10
  rw [coord0_algebraMap_complex, Complex.ofReal_re, coord0_zero] at h10'
  have hY5 : Y 5 0 = ε⁻¹ := eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h10')
  obtain ⟨hY0, hY1, hY2, hY3⟩ := (ceC_mul_iff Y).mp hY.1
  have hYeq : Y = ceXhat ε := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases i <;> simp [ceXhat, hY0, hY1, hY2, hY3, hY4, hY5]
  rw [hYeq]

/-- **Sharpness counterexample**: when `(Matrix.fromRows (realColRep C) (realColRep A)).rank < n`,
the asymptotic `O(ε²)` Cox–Higham relative forward-error bound can fail even though `m ≥ n + d`
(`7 ≥ 6 + 1`), `(realColRep C).rank = 4 * p`, and `A`, `C`, `realRBLSESol A B C D`,
`realResidual A B C D`, and `realColRep A * realNullProj C` are all nonzero. -/
theorem real_rblse_perturbation_counterexample :
    ∃ (A : Matrix (Fin 7) (Fin 6) ReducedBiquat)
      (B : Matrix (Fin 7) (Fin 1) ReducedBiquat)
      (C : Matrix (Fin 1) (Fin 6) ReducedBiquat)
      (D : Matrix (Fin 1) (Fin 1) ReducedBiquat)
      (ΔA : ℝ → Matrix (Fin 7) (Fin 6) ReducedBiquat),
      (realColRep C).rank = 4 * 1 ∧
      (Matrix.fromRows (realColRep C) (realColRep A)).rank < 6 ∧
      A ≠ 0 ∧ C ≠ 0 ∧ realRBLSESol A B C D ≠ 0 ∧
      realResidual A B C D ≠ 0 ∧
      realColRep A * realNullProj C ≠ 0 ∧
      (∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ΔA ε‖ ≤ ε * ‖A‖) ∧
      (∀ ⦃ε : ℝ⦄, 0 < ε →
        ‖realRBLSESol (A + ΔA ε) B C D - realRBLSESol A B C D‖ /
          ‖realRBLSESol A B C D‖ = 1 / (√2 * ε)) ∧
      ¬ ∃ r : ℝ → ℝ,
        r =O[nhdsWithin 0 (Set.Ici 0)] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in nhdsWithin 0 (Set.Ici 0),
          ‖realRBLSESol (A + ΔA ε) B C D - realRBLSESol A B C D‖ /
            ‖realRBLSESol A B C D‖ ≤
            ε * realRelBoundCoeff A B C D + r ε := by
  have hX₀_eq : realRBLSESol ceA ceB ceC ceD = ceX₀ :=
    ((isMinNormRealRBLSESol_iff_eq_realRBLSESol ceA ceB ceC ceD ceC_rank ceX₀).mp
      ceX₀_isMinNorm).symm
  have hA_ne : ceA ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M ↦ coord0 (M 0 4)) h0
    simp [ceA] at h
  have hC_ne : ceC ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M ↦ coord0 (M 0 0)) h0
    simp [ceC] at h
  have hX₀_ne : realRBLSESol ceA ceB ceC ceD ≠ 0 := fun h0 ↦ by
    rw [hX₀_eq] at h0
    have h := congrArg (fun M ↦ M 0 0) h0
    simp [ceX₀] at h
  have hR_ne : realResidual ceA ceB ceC ceD ≠ 0 := fun h0 ↦ by
    rw [realResidual_def, hX₀_eq] at h0
    have h := congrArg (fun M ↦ M (finProdFinEquiv (0, 1)) 0) h0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply] at h
    have hArow : ∀ j : Fin 6, realColRep ceA (finProdFinEquiv (0, 1)) j = 0 := fun j ↦ by
      rw [realColRep_apply_finProdFinEquiv]; fin_cases j <;> simp [ceA]
    have hB01 : realColRep ceB (finProdFinEquiv (0, 1)) 0 = 1 := by
      rw [realColRep_apply_finProdFinEquiv]; simp [ceB]
    simp [hB01, hArow] at h
  have hAP_ne : realColRep ceA * realNullProj ceC ≠ 0 := by
    let e₄ : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 4 then 1 else 0
    have hCe₄ : realColRep ceC * e₄ = 0 := by
      ext r j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_six]
      simp_rw [ceC_realColRep_apply]; fin_cases a <;> simp [e₄]
    have hPe₄ : realNullProj ceC * e₄ = e₄ := by
      rw [realNullProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hCe₄, Matrix.mul_zero,
        sub_zero]
    intro h0
    have h1 := congrArg (fun M ↦ (M * e₄) (finProdFinEquiv (0, 0)) 0) h0
    rw [Matrix.mul_assoc, hPe₄, Matrix.zero_mul, Matrix.zero_apply, Matrix.mul_apply,
      Fin.sum_univ_six] at h1
    have hA04 : realColRep ceA (finProdFinEquiv (0, 0)) 4 = 1 := by
      rw [realColRep_apply_finProdFinEquiv]; simp [ceA]
    simp [e₄, hA04] at h1
  have hA_norm : ‖ceA‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [frobenius_norm_sq_reducedBiquat, one_pow]
    rw [Finset.sum_eq_single (0 : Fin 7)]
    · rw [Finset.sum_eq_single (4 : Fin 6)]
      · have h1n : ‖(1 : ReducedBiquat)‖ = 1 := by
          rw [← map_one (algebraMap ℂ ReducedBiquat), norm_algebraMap_complex, norm_one]
        simp [ceA, h1n]
      · intro j _ hj; simp [ceA, hj]
      · intro hmem; exact absurd (Finset.mem_univ (4 : Fin 6)) hmem
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [ceA, hi]
    · intro hmem; exact absurd (Finset.mem_univ (0 : Fin 7)) hmem
  have hΔA_le : ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ‖ceΔA ε‖ ≤ ε * ‖ceA‖ := fun ε hε0 ↦ by
    rw [hA_norm, mul_one]
    refine (sq_le_sq₀ (norm_nonneg _) hε0).mp ?_
    rw [frobenius_norm_sq_reducedBiquat]
    rw [Finset.sum_eq_single (1 : Fin 7)]
    · rw [Finset.sum_eq_single (5 : Fin 6)]
      · have h1n : ‖(1 : ReducedBiquat)‖ = 1 := by
          rw [← map_one (algebraMap ℂ ReducedBiquat), norm_algebraMap_complex, norm_one]
        simp [ceΔA, norm_smul, h1n, sq_abs]
      · intro j _ hj; simp [ceΔA, hj]
      · intro hmem; exact absurd (Finset.mem_univ (5 : Fin 6)) hmem
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [ceΔA, hi]
    · intro hmem; exact absurd (Finset.mem_univ (1 : Fin 7)) hmem
  have hX₀_norm : ‖ceX₀‖ = √2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt zero_le_two, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fintype.sum_unique, Fin.default_eq_zero]
    rw [Fin.sum_univ_six]; simp [ceX₀]; norm_num
  have hratio : ∀ ⦃ε : ℝ⦄, 0 < ε →
      ‖realRBLSESol (ceA + ceΔA ε) ceB ceC ceD - realRBLSESol ceA ceB ceC ceD‖ /
        ‖realRBLSESol ceA ceB ceC ceD‖ = 1 / (√2 * ε) := fun ε hε ↦ by
    have hXhat_eq : realRBLSESol (ceA + ceΔA ε) ceB ceC ceD = ceXhat ε :=
      ((isMinNormRealRBLSESol_iff_eq_realRBLSESol (ceA + ceΔA ε) ceB ceC ceD ceC_rank
        (ceXhat ε)).mp (ceXhat_isMinNorm hε)).symm
    have hdiff_norm : ‖ceXhat ε - ceX₀‖ = ε⁻¹ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hε.le)).mp ?_
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp only [Real.rpow_two]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [Fintype.sum_unique, Fin.default_eq_zero]
      rw [Fin.sum_univ_six]; simp [ceXhat, ceX₀, sq_abs]
    rw [hXhat_eq, hX₀_eq, hdiff_norm, hX₀_norm, one_div, div_eq_mul_inv, mul_inv, mul_comm]
  refine ⟨ceA, ceB, ceC, ceD, ceΔA, ceC_rank, ceCA_rank_lt, hA_ne, hC_ne, hX₀_ne, hR_ne, hAP_ne,
    hΔA_le, hratio, ?_⟩
  rintro ⟨r, hrO, hbound⟩
  rw [Asymptotics.isBigO_iff] at hrO
  obtain ⟨c, hc⟩ := hrO
  have hboth : ∀ᶠ ε in nhdsWithin 0 (Set.Ici 0),
      ‖r ε‖ ≤ c * ‖ε ^ 2‖ ∧
      ‖realRBLSESol (ceA + ceΔA ε) ceB ceC ceD - realRBLSESol ceA ceB ceC ceD‖ /
        ‖realRBLSESol ceA ceB ceC ceD‖ ≤
        ε * realRelBoundCoeff ceA ceB ceC ceD + r ε := hc.and hbound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨δ, hδ_pos, hδ⟩ := hboth
  let K₀ : ℝ := realRelBoundCoeff ceA ceB ceC ceD
  let M : ℝ := |K₀| + |c| + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let ε : ℝ := min (δ / 2) (min (1 / 2) (1 / (2 * √2 * M)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos)
    (lt_min (by norm_num) (div_pos zero_lt_one (by positivity)))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_le_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_M : ε ≤ 1 / (2 * √2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hr_le, hrat_le⟩ :=
    hδ (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_δ) hε_pos.le
  rw [hratio hε_pos] at hrat_le
  have hr_abs : r ε ≤ |c| * ε ^ 2 := by
    have h1 : r ε ≤ ‖r ε‖ := le_abs_self _
    have h2 : ‖r ε‖ ≤ |c| * ε ^ 2 := by
      calc ‖r ε‖ ≤ c * ‖ε ^ 2‖ := hr_le
        _ ≤ |c| * ‖ε ^ 2‖ := mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
        _ = |c| * ε ^ 2 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    exact h1.trans h2
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
  have hr_lin : r ε ≤ |c| * ε := hr_abs.trans (mul_le_mul_of_nonneg_left hε_sq_le (abs_nonneg c))
  have hK₀_lin : ε * K₀ ≤ ε * |K₀| := mul_le_mul_of_nonneg_left (le_abs_self K₀) hε_pos.le
  have hrat_lin : 1 / (√2 * ε) ≤ ε * M := by
    have hsum : ε * |K₀| + |c| * ε ≤ ε * M := by dsimp only [M]; nlinarith
    exact hrat_le.trans ((add_le_add hK₀_lin hr_lin).trans hsum)
  have hmul_ε : 1 / √2 ≤ ε ^ 2 * M := by
    have h1 := mul_le_mul_of_nonneg_right hrat_lin hε_pos.le
    have hlhs : 1 / (√2 * ε) * ε = 1 / √2 := by
      have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      field_simp [hε_pos.ne', hs2]
    have hrhs : ε * M * ε = ε ^ 2 * M := by ring
    rwa [hlhs, hrhs] at h1
  have hupper : ε ^ 2 * M ≤ 1 / (2 * √2) := by
    have hε_sq_le_ε : ε ^ 2 * M ≤ ε * M := mul_le_mul_of_nonneg_right hε_sq_le hM_pos.le
    have hεM : ε * M ≤ 1 / (2 * √2) := by
      calc ε * M ≤ (1 / (2 * √2 * M)) * M := mul_le_mul_of_nonneg_right hε_le_M hM_pos.le
        _ = 1 / (2 * √2) := by
            have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
            field_simp [hM_pos.ne', hs2]
    exact hε_sq_le_ε.trans hεM
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  linarith [show 1 / (2 * √2) < 1 / √2 by
    rw [div_lt_div_iff₀ (by positivity) hs2_pos]; linarith]

end Counterexample

/-! ### 5. Algorithm, Exact Recovery, and Intended-Domain Joint Non-Vacuity Witness -/

section AlgorithmAndExamples

/-- QR-based algorithm computing the minimum-Frobenius-norm real RBLSE solution from the QR
factorization of `(realColRep C)ᵀ` and column partition of `realColRep A * Q`. -/
noncomputable def realRBLSEAlgorithm {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p) : Matrix (Fin n) (Fin d) ℝ :=
  let hp := (exists_qr_transpose_realColRep hC).1
  let Q := (exists_qr_transpose_realColRep hC).2.choose
  let R := (exists_qr_transpose_realColRep hC).2.choose_spec.choose
  let P₁ := splitColLeft (4 * p) hp (realColRep A * Q)
  let P₂ := splitColRight (4 * p) (realColRep A * Q)
  Q * vStackNat (n := n) ((Rᵀ)⁻¹ * realColRep D)
    (P₂.pinv * (realColRep B - P₁ * ((Rᵀ)⁻¹ * realColRep D)))

/-- Definitional expansion of `realRBLSEAlgorithm`. -/
theorem realRBLSEAlgorithm_def {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p) :
    realRBLSEAlgorithm A B C D hC =
      let hp := (exists_qr_transpose_realColRep hC).1
      let Q := (exists_qr_transpose_realColRep hC).2.choose
      let R := (exists_qr_transpose_realColRep hC).2.choose_spec.choose
      let P₁ := splitColLeft (4 * p) hp (realColRep A * Q)
      let P₂ := splitColRight (4 * p) (realColRep A * Q)
      Q * vStackNat (n := n) ((Rᵀ)⁻¹ * realColRep D)
        (P₂.pinv * (realColRep B - P₁ * ((Rᵀ)⁻¹ * realColRep D))) := rfl

/-- The QR-based algorithm output equals the closed-form solution `realRBLSESol A B C D`. -/
theorem realRBLSEAlgorithm_eq_realRBLSESol {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p) :
    realRBLSEAlgorithm A B C D hC = realRBLSESol A B C D := by
  rw [realRBLSEAlgorithm_def]
  dsimp only
  set hp := (exists_qr_transpose_realColRep hC).1
  set Q := (exists_qr_transpose_realColRep hC).2.choose
  set R := (exists_qr_transpose_realColRep hC).2.choose_spec.choose
  obtain ⟨hQ, hR_tri, hR, hQR⟩ := (exists_qr_transpose_realColRep hC).2.choose_spec.choose_spec
  exact qr_eq_realRBLSESol A B C D hC hQ hR_tri hR hQR
    (hStackNat_splitCol (4 * p) hp (realColRep A * Q)).symm

/-- The output of `realRBLSEAlgorithm` is a minimum-Frobenius-norm real RBLSE solution. -/
theorem isMinNormRealRBLSESol_realRBLSEAlgorithm {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (B : Matrix (Fin m) (Fin d) ReducedBiquat)
    (C : Matrix (Fin p) (Fin n) ReducedBiquat) (D : Matrix (Fin p) (Fin d) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p) :
    IsMinNormRealRBLSESol A B C D (realRBLSEAlgorithm A B C D hC) := by
  rw [realRBLSEAlgorithm_eq_realRBLSESol]
  exact isMinNormRealRBLSESol_realRBLSESol A B C D hC

/-- **Exact recovery on noiseless real solutions**: when `(realColRep C).rank = 4 * p` and
`(Matrix.fromRows (realColRep C) (realColRep A)).rank = n`, setting `B = A * ofRealMat X_R` and
`D = C * ofRealMat X_R` ensures `realRBLSEAlgorithm` recovers `X_R` exactly. -/
theorem realRBLSEAlgorithm_exact_recovery {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p)
    (hCA : (Matrix.fromRows (realColRep C) (realColRep A)).rank = n)
    (X_R : Matrix (Fin n) (Fin d) ℝ) :
    realRBLSEAlgorithm A (A * ofRealMat X_R) C (C * ofRealMat X_R) hC = X_R := by
  have hsol : IsRealRBLSESol A (A * ofRealMat X_R) C (C * ofRealMat X_R) X_R :=
    ⟨rfl, fun _ _ ↦ by rw [sub_self, norm_zero]; exact norm_nonneg _⟩
  rw [realRBLSEAlgorithm_eq_realRBLSESol]
  exact ((isRealRBLSESol_iff_eq_realRBLSESol A (A * ofRealMat X_R) C (C * ofRealMat X_R)
    hC hCA X_R).mp hsol).symm

/-- Exact zero recovery error `‖X_R - realRBLSEAlgorithm ...‖_F = 0` on noiseless real data. -/
theorem realRBLSEAlgorithm_recovery_error_zero {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ReducedBiquat) (C : Matrix (Fin p) (Fin n) ReducedBiquat)
    (hC : (realColRep C).rank = 4 * p)
    (hCA : (Matrix.fromRows (realColRep C) (realColRep A)).rank = n)
    (X_R : Matrix (Fin n) (Fin d) ℝ) :
    ‖X_R - realRBLSEAlgorithm A (A * ofRealMat X_R) C (C * ofRealMat X_R) hC‖ = 0 := by
  rw [realRBLSEAlgorithm_exact_recovery A C hC hCA X_R, sub_self, norm_zero]

/-- **Joint intended-domain non-vacuity witness**: explicit reduced biquaternion matrices with
dimensions `p = 1, n = 5, d = 2, m = 7` (`n + d ≤ m`), `C` spanning `{1, unitI, unitJ, unitK}`,
`A` containing the nonzero reduced-biquaternion zero-divisor entry `1 + unitJ`, satisfying all
hypotheses of the real RBLSE characterization and perturbation theorems simultaneously, with
nonzero `A`, `B`, `C`, `D`, `realRBLSESol A B C D`, and `realResidual A B C D`. -/
theorem exists_nondegenerate_real_rblse_witness :
    ∃ (A : Matrix (Fin 7) (Fin 5) ReducedBiquat)
      (B : Matrix (Fin 7) (Fin 2) ReducedBiquat)
      (C : Matrix (Fin 1) (Fin 5) ReducedBiquat)
      (D : Matrix (Fin 1) (Fin 2) ReducedBiquat),
      (A 0 4 = 1 + unitJ ∧ (1 + unitJ) ≠ 0 ∧ (1 + unitJ) * (1 - unitJ) = 0) ∧
      (C 0 0 = 1 ∧ C 0 1 = unitI ∧ C 0 2 = unitJ ∧ C 0 3 = unitK) ∧
      (realColRep C).rank = 4 * 1 ∧
      (Matrix.fromRows (realColRep C) (realColRep A)).rank = 5 ∧
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
      realRBLSESol A B C D ≠ 0 ∧ realResidual A B C D ≠ 0 := by
  let A : Matrix (Fin 7) (Fin 5) ReducedBiquat :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 4 then 1 + unitJ else 0
  let B : Matrix (Fin 7) (Fin 2) ReducedBiquat :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then unitK else 0
  let C : Matrix (Fin 1) (Fin 5) ReducedBiquat :=
    Matrix.of fun _ j ↦ ![1, unitI, unitJ, unitK, 0] j
  let D : Matrix (Fin 1) (Fin 2) ReducedBiquat :=
    Matrix.of fun _ j ↦ if j = 0 then 1 else unitJ
  have hzd_ne : (1 + unitJ : ReducedBiquat) ≠ 0 := fun h0 ↦ by
    have h := congrArg coord0 h0
    simp at h
  have hzd_mul : (1 + unitJ) * (1 - unitJ) = 0 := by
    calc (1 + unitJ) * (1 - unitJ) = 1 - unitJ ^ 2 := by ring
      _ = 0 := by rw [unitJ_sq, sub_self]
  have hC_entry : ∀ (a : Fin 4) (j : Fin 5),
      realColRep C (finProdFinEquiv (a, (0 : Fin 1))) j = if (j : ℕ) = a then 1 else 0 :=
    fun a j ↦ by
      rw [realColRep_apply_finProdFinEquiv]
      fin_cases a <;> fin_cases j <;> simp [C]
  have hCC : realColRep C * (realColRep C)ᵀ = 1 := by
    ext r s
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hC_entry]
    let j₀ : Fin 5 := ⟨a, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · by_cases hab : a = b
      · subst hab; simp [j₀]
      · have hne : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
        simp [j₀, hne, hab]
    · intro k _ hkj
      have hka : (k : ℕ) ≠ a := fun h ↦ hkj (Fin.ext h)
      simp [hka]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hC_rank : (realColRep C).rank = 4 * 1 := by
    refine le_antisymm (by simpa using (realColRep C).rank_le_card_height) ?_
    have h1 : (1 : Matrix (Fin (4 * 1)) (Fin (4 * 1)) ℝ).rank ≤ (realColRep C).rank := by
      rw [← hCC]; exact Matrix.rank_mul_le_left (realColRep C) (realColRep C)ᵀ
    simpa using h1
  have hCA_rank : (Matrix.fromRows (realColRep C) (realColRep A)).rank = 5 := by
    have hinj : Function.Injective (Matrix.fromRows (realColRep C) (realColRep A)).mulVec := by
      intro u v huv
      have hdiff : (Matrix.fromRows (realColRep C) (realColRep A)) *ᵥ (u - v) = 0 := by
        rw [Matrix.mulVec_sub, huv, sub_self]
      have hC0 : ∀ a : Fin 4, (u - v) ⟨a, by omega⟩ = 0 := fun a ↦ by
        have hr := congrFun hdiff (Sum.inl (finProdFinEquiv (a, (0 : Fin 1))))
        simp only [Matrix.fromRows_apply_inl, Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
        simp_rw [hC_entry] at hr
        let j₀ : Fin 5 := ⟨a, by omega⟩
        rw [Finset.sum_eq_single j₀] at hr
        · simpa [j₀] using hr
        · intro k _ hkj
          have hka : (k : ℕ) ≠ a := fun h ↦ hkj (Fin.ext h)
          simp [hka]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      have hA0 : (u - v) 4 = 0 := by
        have hr := congrFun hdiff (Sum.inr (finProdFinEquiv ((0 : Fin 4), (0 : Fin 7))))
        simp only [Matrix.fromRows_apply_inr, Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
        rw [Fin.sum_univ_five] at hr
        have hArow : ∀ j : Fin 5,
            realColRep A (finProdFinEquiv ((0 : Fin 4), (0 : Fin 7))) j =
              if j = 4 then 1 else 0 := fun j ↦ by
          rw [realColRep_apply_finProdFinEquiv]; fin_cases j <;> simp [A]
        simp_rw [hArow] at hr
        simpa using hr
      refine sub_eq_zero.mp (funext fun i ↦ ?_)
      fin_cases i
      · exact hC0 0
      · exact hC0 1
      · exact hC0 2
      · exact hC0 3
      · exact hA0
    exact ((Matrix.fromRows (realColRep C) (realColRep A)).rank_eq_card_iff_mulVec_injective.mpr
      hinj).trans (Fintype.card_fin 5)
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M ↦ M 0 4) h0
    exact hzd_ne (by simpa [A] using h)
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M ↦ coord0 (M 0 0)) h0
    simp [B] at h
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M ↦ coord0 (M 0 0)) h0
    simp [C] at h
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M ↦ coord0 (M 0 0)) h0
    simp [D] at h
  have hX_ne : realRBLSESol A B C D ≠ 0 := fun h0 ↦ by
    have hCX : realColRep C * realRBLSESol A B C D = realColRep D :=
      mul_lseSol_eq (realColRep A) (realColRep B) (realColRep D) hC_rank
    rw [h0, Matrix.mul_zero] at hCX
    exact hD_ne (realColRep_injective (by simpa only [realColRep_zero] using hCX.symm))
  have hR_ne : realResidual A B C D ≠ 0 := fun h0 ↦ by
    rw [realResidual_def] at h0
    have h := congrArg (fun M ↦ M (finProdFinEquiv (3, 1)) 1) h0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply] at h
    have hArow : ∀ j : Fin 5, realColRep A (finProdFinEquiv (3, 1)) j = 0 := fun j ↦ by
      rw [realColRep_apply_finProdFinEquiv]; fin_cases j <;> simp [A]
    have hB31 : realColRep B (finProdFinEquiv (3, 1)) 1 = 1 := by
      rw [realColRep_apply_finProdFinEquiv]; simp [B]
    simp [hB31, hArow] at h
  refine ⟨A, B, C, D, ⟨by simp [A], hzd_ne, hzd_mul⟩, ⟨by simp [C], by simp [C], by simp [C],
    by simp [C]⟩, hC_rank, hCA_rank, hA_ne, hB_ne, hC_ne, hD_ne, hX_ne, hR_ne⟩

end AlgorithmAndExamples

end Papers.arxiv_2412_11059
