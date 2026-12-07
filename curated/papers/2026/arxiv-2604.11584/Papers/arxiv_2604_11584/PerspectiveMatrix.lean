module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2604_11584.Formulations

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.EReal.BigOperators

/-!
# Perspective Matrix Decomposition, Spectral Weights, and Matrix Sign Analysis

This module formalizes the block-matrix quadratic decomposition, Big-$M$-free extended-real
perspective formulation, Schur-complement minimum-eigenvalue diagonal weights, strong convexity,
and the literal off-diagonal sign counterexample for penalized Least Trimmed Squares (LTS)
regression under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.sigmaMatrix`, `Papers.arxiv_2604_11584.tildeSigmaMatrix`,
  `Papers.arxiv_2604_11584.repaired_quad_expansion`, `Papers.arxiv_2604_11584.quad_decomp`,
  `Papers.arxiv_2604_11584.perspSq`, `Papers.arxiv_2604_11584.perspObj`,
  `Papers.arxiv_2604_11584.isPerspOptimal_iff_isLTSOptimal`: block-matrix quadratic decomposition
  and Big-$M$-free extended-real perspective formulation bridged to `TauCeti.erealPerspective`.
* `Papers.arxiv_2604_11584.literalSigmaMatrix`,
  `Papers.arxiv_2604_11584.literalTildeSigmaMatrix`,
  `Papers.arxiv_2604_11584.literal_quad_expansion_eq_add`,
  `Papers.arxiv_2604_11584.erratum_literalMatrixSign_counterexample`: analysis and full-rank
  $n > p$ counterexample for the off-diagonal sign discrepancy in the literal matrix expansion,
  plus diagonal-flip congruence preserving positive (semi)definiteness.
* `Papers.arxiv_2604_11584.schurArgMatrix`, `Papers.arxiv_2604_11584.minEigWeight`,
  `Papers.arxiv_2604_11584.posSemidef_tildeSigmaMatrix_minEigWeight`,
  `Papers.arxiv_2604_11584.strongConvexOn_quad_minEigWeight`,
  `Papers.arxiv_2604_11584.posDef_tildeSigmaMatrix_minEigWeight_of_ne_zero`: Schur-complement
  minimum-eigenvalue weights $d_j \in (0, 1/2]$, positive (semi)definiteness of
  $\widetilde{\Sigma}_d$, and $\tilde{\lambda}$-strong convexity in $\beta$.

## Source correspondence

Read against `Sections/Mathemetical_Formulation.tex` (lines
31–64):
* `Mathemetical_Formulation.tex`, Eq. `(4)` (`eq:quad_decomp`) and Eq. `(5)` (`eq:LTS_persp`,
  lines 31–53): `sigmaMatrix`, `tildeSigmaMatrix`, `repaired_quad_expansion`,
  `quad_decomp`, `perspSq`, `perspObj`, `IsPerspOptimal`, `isPerspOptimal_iff_isLTSOptimal`.
* `Mathemetical_Formulation.tex`, Eq. `(6)` (`eq:minEigenvalue`, lines 54–56):
  `schurArgMatrix`, `schurMinEig`, `minEigWeight`, `minEigWeight_pos`, `minEigWeight_le_half`,
  `posSemidef_tildeSigmaMatrix_minEigWeight`, `strongConvexOn_quad_minEigWeight`,
  `minEigWeight_lt_half_of_ne_zero`, `posDef_tildeSigmaMatrix_minEigWeight_of_ne_zero`.

## Formalization Notes

* In `Sections/Mathemetical_Formulation.tex` lines 37–39 (carried into `(5)`, `(9)`, `(10)`,
  and `Sections/Optimization.tex` lines 12, 21), the displayed expansion writes
  $-y^\top (X\beta - w)$ with off-diagonal blocks $-X^\top$ and $-X$, which expands to
  $\tfrac{1}{2}\|y - X\beta + w\|_2^2 + \tfrac{\lambda}{2}\|\beta\|_2^2$
  (`literal_quad_expansion_eq_add`) rather than $\tfrac{1}{2}\|y - X\beta - w\|_2^2 +
  \tfrac{\lambda}{2}\|\beta\|_2^2$. Under the outlier residual constraint $w_i = y_i - x_i^\top
  \beta$ in `(9b)`, the literal expression doubles outlier residuals instead of canceling them
  (`erratum_literalMatrixSign_counterexample` on $p = 1 < n = 2$). The repaired definitions
  `sigmaMatrix` and `tildeSigmaMatrix` use $+X^\top, +X$ and $-y^\top(X\beta + w)$
  (`repaired_quad_expansion`), while `posSemidef_literalTildeSigmaMatrix_iff` and
  `posDef_literalTildeSigmaMatrix_iff` show diagonal sign conjugation preserves definiteness.
-/

public section
noncomputable section

open Set
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2604_11584

/-! ### Quadratic matrix decomposition, perspective formulation, and matrix sign analysis -/

/-- Repaired `(p + n) × (p + n)` block matrix `Σ = [[Xᵀ * X + lam • 1, Xᵀ], [X, 1]]`. -/
def sigmaMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Xᵀ * X + lam • 1) Xᵀ X 1

theorem sigmaMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    sigmaMatrix X lam = Matrix.fromBlocks (Xᵀ * X + lam • 1) Xᵀ X 1 := by rfl

theorem isHermitian_sigmaMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    (sigmaMatrix X lam).IsHermitian := by
  rw [sigmaMatrix_def, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨?_, by simp, by simp, Matrix.isHermitian_one⟩
  have hXX : (Xᵀ * X).IsHermitian := by simpa using Matrix.isHermitian_conjTranspose_mul_self X
  exact hXX.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam))

/-- Repaired diagonal-extracted `(p + n) × (p + n)` block matrix
`Σ̃_d = [[Xᵀ * X + lam • 1, Xᵀ], [X, 1 - diagonal (2 * d)]]`. -/
def tildeSigmaMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (d : Fin n → ℝ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Xᵀ * X + lam • 1) Xᵀ X (1 - Matrix.diagonal (fun i ↦ 2 * d i))

theorem tildeSigmaMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (d : Fin n → ℝ) :
    tildeSigmaMatrix X lam d =
      Matrix.fromBlocks (Xᵀ * X + lam • 1) Xᵀ X (1 - Matrix.diagonal (fun i ↦ 2 * d i)) := by rfl

theorem isHermitian_tildeSigmaMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (d : Fin n → ℝ) : (tildeSigmaMatrix X lam d).IsHermitian := by
  rw [tildeSigmaMatrix_def, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨?_, by simp, by simp, Matrix.isHermitian_one.sub (Matrix.isHermitian_diagonal _)⟩
  have hXX : (Xᵀ * X).IsHermitian := by simpa using Matrix.isHermitian_conjTranspose_mul_self X
  exact hXX.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam))

/-- Literal block matrix `[[Xᵀ * X + lam • 1, -Xᵀ], [-X, 1]]` with negated off-diagonal blocks.
-/
def literalSigmaMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Xᵀ * X + lam • 1) (-Xᵀ) (-X) 1

theorem literalSigmaMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    literalSigmaMatrix X lam = Matrix.fromBlocks (Xᵀ * X + lam • 1) (-Xᵀ) (-X) 1 := by rfl

/-- Literal diagonal-extracted block matrix. -/
def literalTildeSigmaMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (d : Fin n → ℝ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Xᵀ * X + lam • 1) (-Xᵀ) (-X) (1 - Matrix.diagonal (fun i ↦ 2 * d i))

theorem literalTildeSigmaMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (d : Fin n → ℝ) :
    literalTildeSigmaMatrix X lam d =
      Matrix.fromBlocks (Xᵀ * X + lam • 1) (-Xᵀ) (-X)
        (1 - Matrix.diagonal (fun i ↦ 2 * d i)) := by rfl

theorem repaired_quad_expansion {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) :
    (1 / 2 : ℝ) * (∑ i, (residual X y β i - w i) ^ 2) + (lam / 2) * ‖β‖ ^ 2 =
      (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - (∑ i, y i * (⟪rowVec X i, β⟫_ℝ + w i)) +
        (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (sigmaMatrix X lam *ᵥ (β.ofLp ⊕ᵥ w)) := by
  have hquad : dotProduct (β.ofLp ⊕ᵥ w) (sigmaMatrix X lam *ᵥ (β.ofLp ⊕ᵥ w)) =
      (∑ i, ((X *ᵥ β.ofLp) i + w i) ^ 2) + lam * ‖β‖ ^ 2 := by
    rw [sigmaMatrix_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have h1 : Matrix.vecMul β.ofLp Xᵀ = X *ᵥ β.ofLp := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [h1, dotProduct_comm (X *ᵥ β.ofLp) w, dotProduct_ofLp_self]
    have hsq_sum : dotProduct (X *ᵥ β.ofLp) (X *ᵥ β.ofLp) + lam * ‖β‖ ^ 2 +
        2 * dotProduct w (X *ᵥ β.ofLp) + dotProduct w w =
        (∑ i, ((X *ᵥ β.ofLp) i + w i) ^ 2) + lam * ‖β‖ ^ 2 := by
      have hterm : dotProduct (X *ᵥ β.ofLp) (X *ᵥ β.ofLp) +
          2 * dotProduct w (X *ᵥ β.ofLp) + dotProduct w w =
          ∑ i, ((X *ᵥ β.ofLp) i + w i) ^ 2 := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hterm]
    have hmul_eq : dotProduct ((X *ᵥ β.ofLp) ᵥ* X) β.ofLp =
        dotProduct (X *ᵥ β.ofLp) (X *ᵥ β.ofLp) := by
      rw [← Matrix.dotProduct_mulVec]
    have hmul_w : dotProduct (w ᵥ* X) β.ofLp = dotProduct w (X *ᵥ β.ofLp) := by
      rw [← Matrix.dotProduct_mulVec]
    have hlhs_eq : (dotProduct ((X *ᵥ β.ofLp) ᵥ* X) (fun x ↦ β.ofLp x) + lam * ‖β‖ ^ 2 +
        dotProduct w (X *ᵥ β.ofLp)) +
        (dotProduct (w ᵥ* X) (fun x ↦ β.ofLp x) + dotProduct w (fun x ↦ w x)) =
        dotProduct (X *ᵥ β.ofLp) (X *ᵥ β.ofLp) + lam * ‖β‖ ^ 2 +
          2 * dotProduct w (X *ᵥ β.ofLp) + dotProduct w w := by
      rw [show (fun x ↦ β.ofLp x) = β.ofLp from rfl, show (fun x ↦ w x) = w from rfl,
        hmul_eq, hmul_w]
      ring
    linarith [hsq_sum, hlhs_eq]
  rw [hquad]
  simp_rw [residual_eq_sub_mulVec, inner_rowVec_eq_mulVec]
  have hsum : ∑ i, (y i - (X *ᵥ β.ofLp) i - w i) ^ 2 =
      (∑ i, (y i) ^ 2) - 2 * (∑ i, y i * ((X *ᵥ β.ofLp) i + w i)) +
        ∑ i, ((X *ᵥ β.ofLp) i + w i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

theorem quad_decomp {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (d : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) :
    (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (sigmaMatrix X lam *ᵥ (β.ofLp ⊕ᵥ w)) =
      (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (tildeSigmaMatrix X lam d *ᵥ (β.ofLp ⊕ᵥ w)) +
        ∑ i, d i * (w i) ^ 2 := by
  rw [sigmaMatrix_def, tildeSigmaMatrix_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hdiag : dotProduct w (X *ᵥ β.ofLp + (w - Matrix.diagonal (fun i ↦ 2 * d i) *ᵥ w)) =
      dotProduct w (X *ᵥ β.ofLp + w) - 2 * ∑ i, d i * (w i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hw_fun : (fun x ↦ w x) = w := rfl
  have hb_fun : (fun x ↦ β.ofLp x) = β.ofLp := rfl
  rw [hw_fun, hb_fun, hdiag]; ring

theorem literal_quad_decomp {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (d : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) :
    (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (literalSigmaMatrix X lam *ᵥ (β.ofLp ⊕ᵥ w)) =
      (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w)
        (literalTildeSigmaMatrix X lam d *ᵥ (β.ofLp ⊕ᵥ w)) + ∑ i, d i * (w i) ^ 2 := by
  rw [literalSigmaMatrix_def, literalTildeSigmaMatrix_def, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hdiag : dotProduct w (-X *ᵥ β.ofLp + (w - Matrix.diagonal (fun i ↦ 2 * d i) *ᵥ w)) =
      dotProduct w (-X *ᵥ β.ofLp + w) - 2 * ∑ i, d i * (w i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hw_fun : (fun x ↦ w x) = w := rfl
  have hb_fun : (fun x ↦ β.ofLp x) = β.ofLp := rfl
  rw [hw_fun, hb_fun, hdiag]; ring

/-- Base real quadratic part of the repaired perspective objective. -/
def tildeQuadPart {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - (∑ i, y i * (⟪rowVec X i, β⟫_ℝ + w i)) +
    (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (tildeSigmaMatrix X lam d *ᵥ (β.ofLp ⊕ᵥ w))

theorem tildeQuadPart_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) :
    tildeQuadPart X y lam d β w =
      (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - (∑ i, y i * (⟪rowVec X i, β⟫_ℝ + w i)) +
        (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (tildeSigmaMatrix X lam d *ᵥ (β.ofLp ⊕ᵥ w)) := by rfl

theorem tildeQuadPart_add_sum_sq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) :
    tildeQuadPart X y lam d β w + ∑ i, d i * (w i) ^ 2 =
      (1 / 2 : ℝ) * (∑ i, (residual X y β i - w i) ^ 2) + (lam / 2) * ‖β‖ ^ 2 := by
  rw [tildeQuadPart_def, add_assoc, ← quad_decomp, ← repaired_quad_expansion]

theorem literal_quad_expansion_eq_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) :
    (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - (∑ i, y i * (⟪rowVec X i, β⟫_ℝ - w i)) +
        (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (literalSigmaMatrix X lam *ᵥ (β.ofLp ⊕ᵥ w)) =
      (1 / 2 : ℝ) * (∑ i, (residual X y β i + w i) ^ 2) + (lam / 2) * ‖β‖ ^ 2 := by
  have hrep := (repaired_quad_expansion X y lam β (-w)).symm
  have hmat : dotProduct (β.ofLp ⊕ᵥ w) (literalSigmaMatrix X lam *ᵥ (β.ofLp ⊕ᵥ w)) =
      dotProduct (β.ofLp ⊕ᵥ (-w)) (sigmaMatrix X lam *ᵥ (β.ofLp ⊕ᵥ (-w))) := by
    rw [literalSigmaMatrix_def, sigmaMatrix_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
      sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
    simp [Matrix.neg_mulVec, Matrix.mulVec_neg]
  rw [hmat]; simpa [sub_eq_add_neg] using hrep

/-- Block sign-flip involution `diag(1, -1)` conjugating `tildeSigmaMatrix` to
`literalTildeSigmaMatrix`. -/
def signFlipBlock {n p : ℕ} : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

private theorem isUnit_signFlipBlock {n p : ℕ} : IsUnit (signFlipBlock (n := n) (p := p)) := by
  have hmul : (signFlipBlock (n := n) (p := p)) * signFlipBlock = 1 := by
    simp [signFlipBlock, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  exact ⟨⟨signFlipBlock, signFlipBlock, hmul, hmul⟩, rfl⟩

theorem literalTildeSigmaMatrix_eq_conj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (d : Fin n → ℝ) :
    literalTildeSigmaMatrix X lam d =
      star signFlipBlock * tildeSigmaMatrix X lam d * signFlipBlock := by
  have hstar : star (signFlipBlock (n := n) (p := p)) = signFlipBlock := by
    simp only [signFlipBlock, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg]
  rw [hstar, tildeSigmaMatrix_def, literalTildeSigmaMatrix_def, signFlipBlock]
  simp [Matrix.fromBlocks_multiply]

@[simp]
theorem posSemidef_literalTildeSigmaMatrix_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℝ) (d : Fin n → ℝ) :
    (literalTildeSigmaMatrix X lam d).PosSemidef ↔ (tildeSigmaMatrix X lam d).PosSemidef := by
  rw [literalTildeSigmaMatrix_eq_conj]
  exact Matrix.IsUnit.posSemidef_star_left_conjugate_iff isUnit_signFlipBlock

@[simp]
theorem posDef_literalTildeSigmaMatrix_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℝ) (d : Fin n → ℝ) :
    (literalTildeSigmaMatrix X lam d).PosDef ↔ (tildeSigmaMatrix X lam d).PosDef := by
  rw [literalTildeSigmaMatrix_eq_conj]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff isUnit_signFlipBlock

/-- Extended-real closed 1D quadratic perspective `perspSq w z`. -/
def perspSq (w z : ℝ) : EReal :=
  if 0 < z then ((w ^ 2 / z : ℝ) : EReal) else if z = 0 ∧ w = 0 then 0 else ⊤

theorem perspSq_def (w z : ℝ) :
    perspSq w z =
      if 0 < z then ((w ^ 2 / z : ℝ) : EReal) else if z = 0 ∧ w = 0 then 0 else ⊤ := by rfl

@[simp, grind =]
theorem perspSq_of_pos {w z : ℝ} (hz : 0 < z) :
    perspSq w z = ((w ^ 2 / z : ℝ) : EReal) := by rw [perspSq_def, ite_eq_left hz]

@[simp, grind =] theorem perspSq_zero_zero : perspSq 0 0 = 0 := by simp [perspSq]

@[simp] theorem perspSq_zero_right_of_ne {w : ℝ} (hw : w ≠ 0) : perspSq w 0 = ⊤ := by
  simp [perspSq, hw]

@[grind =] theorem perspSq_one (w : ℝ) : perspSq w 1 = ((w ^ 2 : ℝ) : EReal) := by
  simp [perspSq]

@[simp] theorem perspSq_of_neg {w z : ℝ} (hz : z < 0) : perspSq w z = ⊤ := by
  have h1 : ¬ 0 < z := not_lt.mpr hz.le
  have h2 : ¬ (z = 0 ∧ w = 0) := fun h ↦ hz.ne h.1
  rw [perspSq_def, ite_eq_right h1, ite_eq_right h2]

theorem perspSq_nonneg (w z : ℝ) : (0 : EReal) ≤ perspSq w z := by
  rw [perspSq_def]
  split_ifs with h1
  · exact EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg w) h1.le)
  · exact le_rfl
  · exact le_top

theorem perspSq_ne_bot (w z : ℝ) : perspSq w z ≠ ⊥ := by
  intro h; have := perspSq_nonneg w z; rw [h] at this; exact absurd this (by decide)

theorem perspSq_eq_erealPerspective_of_pos {w z : ℝ} (hz : 0 < z) :
    perspSq w z = TauCeti.erealPerspective (fun u : ℝ ↦ ((u ^ 2 : ℝ) : EReal)) (w, z) := by
  rw [perspSq_of_pos hz, TauCeti.erealPerspective_of_pos _ hz]
  simp only [smul_eq_mul, ← EReal.coe_mul]; congr 1; field_simp [hz.ne']

theorem perspSq_eq_erealPerspective_of_ne_origin {w z : ℝ} (h : ¬ (z = 0 ∧ w = 0)) :
    perspSq w z = TauCeti.erealPerspective (fun u : ℝ ↦ ((u ^ 2 : ℝ) : EReal)) (w, z) := by
  by_cases hz : 0 < z
  · exact perspSq_eq_erealPerspective_of_pos hz
  · rw [perspSq_def, ite_eq_right hz, ite_eq_right h,
      TauCeti.erealPerspective_of_nonpos _ (not_lt.mp hz)]

theorem perspSq_le_erealPerspective (w z : ℝ) :
    perspSq w z ≤ TauCeti.erealPerspective (fun u : ℝ ↦ ((u ^ 2 : ℝ) : EReal)) (w, z) := by
  by_cases h : z = 0 ∧ w = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · exact (perspSq_eq_erealPerspective_of_ne_origin h).le

theorem perspSq_le_coe_iff {w z t : ℝ} (hz : 0 ≤ z) :
    perspSq w z ≤ (t : EReal) ↔ 0 ≤ t ∧ w ^ 2 ≤ t * z := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · by_cases hw : w = 0
    · subst hw; simp
    · simp only [perspSq_zero_right_of_ne hw, top_le_iff, EReal.coe_ne_top, mul_zero, false_iff,
        not_and, not_le]
      intro _; positivity
  · rw [perspSq_of_pos hz_pos, EReal.coe_le_coe_iff, div_le_iff₀ hz_pos]
    exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg w], h⟩, fun h ↦ h.2⟩

/-- Extended-real perspective reformulation objective. -/
def perspObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) : EReal :=
  (tildeQuadPart X y lam d β w : EReal) +
    ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i))

theorem perspObj_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) :
    perspObj X y lam μ d β w z =
      (tildeQuadPart X y lam d β w : EReal) +
        ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i)) := by rfl

private theorem perspTerm_ne_bot {μ d w z : ℝ} (hd : 0 ≤ d) :
    ((μ * z : ℝ) : EReal) + (d : EReal) * perspSq w z ≠ ⊥ := by
  have h1 : (0 : EReal) ≤ (d : EReal) * perspSq w z :=
    mul_nonneg (EReal.coe_nonneg.mpr hd) (perspSq_nonneg w z)
  have h2 := le_add_of_nonneg_right h1 (a := ((μ * z : ℝ) : EReal))
  intro hbot; rw [hbot] at h2; exact EReal.coe_ne_bot _ (le_bot_iff.mp h2)

theorem perspObj_eq_coe_bigMObj_of_binary {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    {w z : Fin n → ℝ} (hz : IsBinaryVec z) (hw : ∀ i, z i = 0 → w i = 0) :
    perspObj X y lam μ d β w z = (bigMObj X y lam μ β w z : EReal) := by
  have hterm : ∀ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i)) =
      (((μ * z i + d i * (w i) ^ 2 : ℝ) : EReal)) := fun i ↦ by
    rcases hz i with hi | hi
    · simp [hi, hw i hi]
    · simp [hi]
  rw [perspObj_def]; simp_rw [hterm, ← EReal.coe_finsetSum, ← EReal.coe_add]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc,
    add_right_comm (tildeQuadPart X y lam d β w), tildeQuadPart_add_sum_sq, bigMObj_def]

theorem perspObj_eq_top_of_binary_inlier_ne_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) {w z : Fin n → ℝ} {i₀ : Fin n}
    (hzi₀ : z i₀ = 0) (hwi₀ : w i₀ ≠ 0) :
    perspObj X y lam μ d β w z = ⊤ := by
  classical
  have hi₀_top : (((μ * z i₀ : ℝ) : EReal) + (d i₀ : EReal) * perspSq (w i₀) (z i₀)) = ⊤ := by
    rw [hzi₀, perspSq_zero_right_of_ne hwi₀, EReal.coe_mul_top_of_pos (hd i₀), EReal.coe_add_top]
  have hsum_top : (∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i))) = ⊤ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_top]
    have hrest_ne_bot : (∑ i ∈ Finset.univ.erase i₀,
        (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i))) ≠ ⊥ := by
      have hlb : (∑ i ∈ Finset.univ.erase i₀, ((μ * z i : ℝ) : EReal)) ≤
          ∑ i ∈ Finset.univ.erase i₀,
            (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (w i) (z i)) :=
        Finset.sum_le_sum fun i _ ↦
          le_add_of_nonneg_right (mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg _ _))
      rw [← EReal.coe_finsetSum] at hlb
      intro hbot; rw [hbot] at hlb; exact EReal.coe_ne_bot _ (le_bot_iff.mp hlb)
    exact EReal.top_add_of_ne_bot hrest_ne_bot
  rw [perspObj_def, hsum_top, EReal.coe_add_top]

theorem perspObj_mul_residual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) {z : Fin n → ℝ}
    (hz : IsBinaryVec z) :
    perspObj X y lam μ d β (fun i ↦ z i * residual X y β i) z = (ltsObj X y lam μ β z : EReal) := by
  rw [perspObj_eq_coe_bigMObj_of_binary X y lam μ d β hz (fun i hi ↦ by simp [hi]),
    bigMObj_mul_residual X y lam μ β hz]

theorem coe_ltsObj_le_perspObj_of_binary {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsBinaryVec z) :
    (ltsObj X y lam μ β z : EReal) ≤ perspObj X y lam μ d β w z := by
  by_cases hw : ∀ i, z i = 0 → w i = 0
  · rw [perspObj_eq_coe_bigMObj_of_binary X y lam μ d β hz hw, EReal.coe_le_coe_iff]
    exact ltsObj_le_bigMObj_of_zero_on_inliers X y lam μ β hz hw
  · push Not at hw
    obtain ⟨i₀, hzi₀, hwi₀⟩ := hw
    rw [perspObj_eq_top_of_binary_inlier_ne_zero X y lam μ hd β hzi₀ hwi₀]
    exact le_top

/-- Global optimality predicate for the perspective reformulation `(5)` (`eq:LTS_persp`). -/
@[expose]
def IsPerspOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) : Prop :=
  IsBinaryVec z ∧ perspObj X y lam μ d β w z ≠ ⊤ ∧
    ∀ (β' : EuclideanSpace ℝ (Fin p)) (w' z' : Fin n → ℝ),
      IsBinaryVec z' → perspObj X y lam μ d β w z ≤ perspObj X y lam μ d β' w' z'

@[simp, grind =]
theorem isPerspOptimal_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam μ : ℝ} {d : Fin n → ℝ} {β : EuclideanSpace ℝ (Fin p)} {w z : Fin n → ℝ} :
    IsPerspOptimal X y lam μ d β w z ↔
      IsBinaryVec z ∧ perspObj X y lam μ d β w z ≠ ⊤ ∧
        ∀ (β' : EuclideanSpace ℝ (Fin p)) (w' z' : Fin n → ℝ),
          IsBinaryVec z' → perspObj X y lam μ d β w z ≤ perspObj X y lam μ d β' w' z' := Iff.rfl

theorem isPerspOptimal_iff_isLTSOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) :
    IsPerspOptimal X y lam μ d β w z ↔
      IsLTSOptimal X y lam μ β z ∧ w = fun i ↦ z i * residual X y β i := by
  constructor
  · rintro ⟨hz, hne_top, hopt⟩
    have hw_zero : ∀ i, z i = 0 → w i = 0 := fun i hzi ↦ by
      by_contra hwi; exact hne_top (perspObj_eq_top_of_binary_inlier_ne_zero X y lam μ hd β hzi hwi)
    have hp_eq := perspObj_eq_coe_bigMObj_of_binary X y lam μ d β hz hw_zero
    have hle_lts : bigMObj X y lam μ β w z ≤ ltsObj X y lam μ β z := by
      have := hopt β (fun i ↦ z i * residual X y β i) z hz
      rwa [hp_eq, perspObj_mul_residual X y lam μ d β hz, EReal.coe_le_coe_iff] at this
    have heq_lts : bigMObj X y lam μ β w z = ltsObj X y lam μ β z :=
      le_antisymm hle_lts (ltsObj_le_bigMObj_of_zero_on_inliers X y lam μ β hz hw_zero)
    refine ⟨⟨hz, fun β' z' hz' ↦ ?_⟩, ?_⟩
    · have := hopt β' (fun i ↦ z' i * residual X y β' i) z' hz'
      rwa [hp_eq, heq_lts, perspObj_mul_residual X y lam μ d β' hz', EReal.coe_le_coe_iff] at this
    · ext i
      rcases hz i with hi | hi
      · simp [hi, hw_zero i hi]
      · have hsum : ∑ j, ((residual X y β j - w j) ^ 2 -
            (residual X y β j) ^ 2 * (1 - z j)) = 0 := by
          rw [Finset.sum_sub_distrib, bigMObj_def, ltsObj_def] at *; linarith
        have hnonneg : ∀ j ∈ Finset.univ,
            0 ≤ (residual X y β j - w j) ^ 2 - (residual X y β j) ^ 2 * (1 - z j) := by
          intro j _; rcases hz j with hj | hj
          · simp [hj, hw_zero j hj]
          · rw [hj, sub_self, mul_zero, sub_zero]; positivity
        have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
        simp only [hi, sub_self, mul_zero, sub_zero, sq_eq_zero_iff, one_mul] at hi_zero ⊢
        linarith
  · rintro ⟨⟨hz, hopt⟩, rfl⟩
    rw [isPerspOptimal_iff, perspObj_mul_residual X y lam μ d β hz]
    refine ⟨hz, EReal.coe_ne_top _, fun β' w' z' hz' ↦ ?_⟩
    exact (EReal.coe_le_coe_iff.mpr (hopt β' z' hz')).trans
      (coe_ltsObj_le_perspObj_of_binary X y lam μ hd β' w' hz')

/-- Full-column-rank `2 × 1` design matrix (`p = 1 < n = 2`) for the literal off-diagonal matrix
sign counterexample. -/
def erratum1X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]

/-- Response vector `(10, 0)` for the literal off-diagonal matrix sign counterexample. -/
def erratum1Y : Fin 2 → ℝ := ![10, 0]

/-- Perspective diagonal weights `(1/6, 1/6)` for the off-diagonal sign counterexample. -/
def erratum1D : Fin 2 → ℝ := ![1 / 6, 1 / 6]

/-- Mixed-integer feasibility predicate for the hyperplane-arrangement perspective formulation
`(9)` (`eq:LTS_perspHA`). -/
@[expose]
def IsPerspHAIntFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w z wMinus wPlus zMinus zPlus : Fin n → ℝ) : Prop :=
  IsBinaryVec z ∧ IsBinaryVec zMinus ∧ IsBinaryVec zPlus ∧
    (∀ i, 0 ≤ wMinus i ∧ 0 ≤ wPlus i) ∧
    (∀ i, Real.sqrt (2 * μ) * zMinus i ≤ wMinus i ∧ Real.sqrt (2 * μ) * zPlus i ≤ wPlus i) ∧
    (∀ i, |residual X y β i - w i| ≤ Real.sqrt (2 * μ) * (1 - zMinus i - zPlus i)) ∧
    (∀ i, z i = zPlus i + zMinus i ∧ w i = wPlus i - wMinus i)

/-- Literal objective of `(9)` written with `-yᵀ(Xβ - w)` and `literalTildeSigmaMatrix`, used in
`erratum_literalMatrixSign_counterexample`. -/
def literalPerspHAObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wMinus wPlus zMinus zPlus : Fin n → ℝ) : EReal :=
  (((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - (∑ i, y i * (⟪rowVec X i, β⟫_ℝ - w i)) +
      (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w)
        (literalTildeSigmaMatrix X lam d *ᵥ (β.ofLp ⊕ᵥ w)) : ℝ) : EReal) +
    ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wPlus i) (zPlus i) +
      (d i : EReal) * perspSq (wMinus i) (zMinus i))

theorem erratum_literalMatrixSign_counterexample :
    Function.Injective erratum1X.mulVec ∧
      (tildeSigmaMatrix erratum1X 2 erratum1D).PosDef ∧
      (literalTildeSigmaMatrix erratum1X 2 erratum1D).PosDef ∧
      IsLTSOptimal erratum1X erratum1Y 2 1 0 ![1, 0] ∧
      ltsObj erratum1X erratum1Y 2 1 0 ![1, 0] = 1 ∧
      IsPerspHAIntFeasible erratum1X erratum1Y 1 0 ![10, 0] ![1, 0] ![0, 0] ![10, 0]
        ![0, 0] ![1, 0] ∧
      literalPerspHAObj erratum1X erratum1Y 2 1 erratum1D 0 ![10, 0] ![1, 0] ![0, 0] ![10, 0]
          ![0, 0] ![1, 0] = (201 : EReal) ∧
      ∀ β w z wMinus wPlus zMinus zPlus,
        IsPerspHAIntFeasible erratum1X erratum1Y 1 β w z wMinus wPlus zMinus zPlus →
          ((64 : ℝ) : EReal) ≤
            literalPerspHAObj erratum1X erratum1Y 2 1 erratum1D
              β w z wMinus wPlus zMinus zPlus := by
  have hinj : Function.Injective erratum1X.mulVec := by
    intro u v huv; ext j; fin_cases j
    simpa [erratum1X, Matrix.mulVec, dotProduct] using congr_fun huv 0
  have hpd : (tildeSigmaMatrix erratum1X 2 erratum1D).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_tildeSigmaMatrix _ _ _) fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (tildeSigmaMatrix erratum1X 2 erratum1D *ᵥ x) =
        4 * (x (Sum.inl 0)) ^ 2 + 2 * x (Sum.inl 0) * (x (Sum.inr 0) + x (Sum.inr 1)) +
          (2 / 3 : ℝ) * ((x (Sum.inr 0)) ^ 2 + (x (Sum.inr 1)) ^ 2) := by
      simp only [tildeSigmaMatrix_def, star_trivial]
      rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [erratum1X, erratum1D, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply]
      ring
    rw [hquad]
    have hsum_pos : 0 < (x (Sum.inl 0)) ^ 2 + (x (Sum.inr 0)) ^ 2 + (x (Sum.inr 1)) ^ 2 := by
      by_contra hle; apply hx; ext k
      rcases k with j | i
      · fin_cases j; simp only [Pi.zero_apply]
        have h0 : x (Sum.inl 0) ^ 2 ≤ 0 := by
          linarith [sq_nonneg (x (Sum.inr 0)), sq_nonneg (x (Sum.inr 1))]
        exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
      · fin_cases i <;> simp only [Pi.zero_apply]
        · have h0 : x (Sum.inr 0) ^ 2 ≤ 0 := by
            linarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 1))]
          exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
        · have h0 : x (Sum.inr 1) ^ 2 ≤ 0 := by
            linarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0))]
          exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    nlinarith [sq_nonneg (x (Sum.inl 0) + (1 / 2 : ℝ) * x (Sum.inr 0) +
      (1 / 2 : ℝ) * x (Sum.inr 1)), sq_nonneg (x (Sum.inr 0) - x (Sum.inr 1))]
  have hpd_lit : (literalTildeSigmaMatrix erratum1X 2 erratum1D).PosDef :=
    (posDef_literalTildeSigmaMatrix_iff _ _ _).mpr hpd
  have hlts_val : ltsObj erratum1X erratum1Y 2 1 0 ![1, 0] = 1 := by
    rw [ltsObj_def]; simp [erratum1Y, Fin.sum_univ_two]
  have hlts_opt : IsLTSOptimal erratum1X erratum1Y 2 1 0 ![1, 0] := by
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun β' z' hz' ↦ ?_⟩
    rw [hlts_val, ltsObj_def, ← dotProduct_ofLp_self]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, residual_eq_sub_sum, erratum1X, erratum1Y,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, dotProduct]
    rcases hz' 0 with hz0 | hz0 <;> rcases hz' 1 with hz1 | hz1 <;> simp [hz0, hz1]
    · nlinarith [sq_nonneg (β' 0 - 10 / 3)]
    · nlinarith [sq_nonneg (β' 0 - 5)]
    · nlinarith [sq_nonneg (β' 0)]
    · nlinarith [sq_nonneg (β' 0)]
  have hsqrt_le : Real.sqrt (2 * (1 : ℝ)) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hfeas0 : IsPerspHAIntFeasible erratum1X erratum1Y 1 0 ![10, 0] ![1, 0] ![0, 0] ![10, 0]
      ![0, 0] ![1, 0] := by
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ by fin_cases i <;> norm_num⟩
    · fin_cases i
      · exact ⟨by simp, by simpa using hsqrt_le.trans (by norm_num)⟩
      · simp
    · fin_cases i
      · simp [erratum1Y]
      · simp [erratum1Y]
  have hval201 : literalPerspHAObj erratum1X erratum1Y 2 1 erratum1D 0 ![10, 0] ![1, 0]
      ![0, 0] ![10, 0] ![0, 0] ![1, 0] = (201 : EReal) := by
    have hq := literal_quad_decomp erratum1X 2 erratum1D 0 ![10, 0]
    have hexp := literal_quad_expansion_eq_add erratum1X erratum1Y 2 0 ![10, 0]
    rw [literalPerspHAObj]
    have hsum : (∑ i : Fin 2, ((((1 : ℝ) * (![1, 0] : Fin 2 → ℝ) i : ℝ) : EReal) +
        (erratum1D i : EReal) * perspSq ((![10, 0] : Fin 2 → ℝ) i) ((![1, 0] : Fin 2 → ℝ) i) +
        (erratum1D i : EReal) * perspSq ((![0, 0] : Fin 2 → ℝ) i) ((![0, 0] : Fin 2 → ℝ) i))) =
        ((53 / 3 : ℝ) : EReal) := by
      simp [Fin.sum_univ_two, erratum1D]; norm_cast; norm_num
    rw [hsum, ← EReal.coe_add]; congr 1
    have hsum_d : ∑ i : Fin 2, erratum1D i * ((![10, 0] : Fin 2 → ℝ) i) ^ 2 = 50 / 3 := by
      simp [Fin.sum_univ_two, erratum1D]; norm_num
    have hres_val : (1 / 2 : ℝ) * (∑ i : Fin 2, (residual erratum1X erratum1Y 0 i +
        (![10, 0] : Fin 2 → ℝ) i) ^ 2) + 1 = 201 := by
      simp [Fin.sum_univ_two, erratum1Y]; norm_num
    have h0_norm : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 0 := by simp
    linarith [hq, hexp, hsum_d, h0_norm, hres_val]
  refine ⟨hinj, hpd, hpd_lit, hlts_opt, hlts_val, hfeas0, hval201, ?_⟩
  intro β w z wMinus wPlus zMinus zPlus hfeas
  rcases hfeas with ⟨hz, hzM, hzP, _, _, habs, heq⟩
  by_cases hfin : (∀ i, zPlus i = 0 → wPlus i = 0) ∧ (∀ i, zMinus i = 0 → wMinus i = 0)
  · have hterm_eq : ∀ i : Fin 2,
        ((((1 : ℝ) * z i : ℝ) : EReal) +
          (erratum1D i : EReal) * perspSq (wPlus i) (zPlus i) +
          (erratum1D i : EReal) * perspSq (wMinus i) (zMinus i)) =
        (((z i + erratum1D i * (w i) ^ 2 : ℝ) : EReal)) := fun i ↦ by
      have ⟨_, hwi_eq⟩ := heq i
      rcases hzP i with hp0 | hp1 <;> rcases hzM i with hm0 | hm1
      · simp [hp0, hm0, hfin.1 i hp0, hfin.2 i hm0, hwi_eq]
      · simp [hp0, hm1, hfin.1 i hp0, hwi_eq]
      · simp [hp1, hm0, hfin.2 i hm0, hwi_eq]
      · exfalso; rcases hz i with hz0 | hz1 <;> linarith [(heq i).1]
    rw [literalPerspHAObj]
    simp_rw [hterm_eq, ← EReal.coe_finsetSum, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hq := literal_quad_decomp erratum1X 2 erratum1D β w
    have hexp := literal_quad_expansion_eq_add erratum1X erratum1Y 2 β w
    have hsum_split : ∑ i : Fin 2, (z i + erratum1D i * (w i) ^ 2) =
        (∑ i : Fin 2, z i) + ∑ i : Fin 2, erratum1D i * (w i) ^ 2 := Finset.sum_add_distrib
    have htot : (1 / 2 : ℝ) * (∑ i, (erratum1Y i) ^ 2) -
        (∑ i, erratum1Y i * (⟪rowVec erratum1X i, β⟫_ℝ - w i)) +
        (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w)
          (literalTildeSigmaMatrix erratum1X 2 erratum1D *ᵥ (β.ofLp ⊕ᵥ w)) +
        ∑ i : Fin 2, (z i + erratum1D i * (w i) ^ 2) =
        (1 / 2 : ℝ) * (∑ i : Fin 2, (residual erratum1X erratum1Y β i + w i) ^ 2) +
          ‖β‖ ^ 2 + ∑ i : Fin 2, z i := by linarith [hq, hexp, hsum_split]
    rw [htot, ← dotProduct_ofLp_self]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, dotProduct]
    have hr0 : residual erratum1X erratum1Y β 0 = 10 - β 0 := by
      simp [residual_eq_sub_sum, erratum1X, erratum1Y]
    have hz1_nn : 0 ≤ z 1 := hz.nonneg 1
    have hsq1_nn : 0 ≤ (residual erratum1X erratum1Y β 1 + w 1) ^ 2 := sq_nonneg _
    rcases hz 0 with hz0 | hz0
    · have ⟨_, hw0_eq⟩ := heq 0
      have hp0 : zPlus 0 = 0 := by linarith [hzP.nonneg 0, hzM.nonneg 0, (heq 0).1]
      have hm0 : zMinus 0 = 0 := by linarith [hzP.nonneg 0, hzM.nonneg 0, (heq 0).1]
      have hw0 : w 0 = 0 := by rw [hw0_eq, hfin.1 0 hp0, hfin.2 0 hm0, sub_zero]
      have habs0 := habs 0
      rw [hp0, hm0, hw0, hr0] at habs0
      have hb_ge : 8 ≤ β 0 := by linarith [(abs_le.mp habs0).2, hsqrt_le]
      nlinarith
    · have habs0 := habs 0
      have h1_sub : 1 - zMinus 0 - zPlus 0 = 0 := by linarith [(heq 0).1]
      rw [h1_sub, mul_zero, abs_nonpos_iff, sub_eq_zero, hr0] at habs0
      rw [hr0, ← habs0, hz0]; nlinarith [sq_nonneg (3 * β 0 - 20)]
  · have hex_top : ∃ i₀ : Fin 2,
        ((((1 : ℝ) * z i₀ : ℝ) : EReal) +
          (erratum1D i₀ : EReal) * perspSq (wPlus i₀) (zPlus i₀) +
          (erratum1D i₀ : EReal) * perspSq (wMinus i₀) (zMinus i₀)) = ⊤ := by
      by_cases h1 : ∀ i, zPlus i = 0 → wPlus i = 0
      · have h2 : ¬ ∀ i, zMinus i = 0 → wMinus i = 0 := fun h2 ↦ hfin ⟨h1, h2⟩
        push Not at h2; obtain ⟨i₀, hzi₀, hwi₀⟩ := h2
        have hd_pos : 0 < erratum1D i₀ := by fin_cases i₀ <;> simp [erratum1D]
        refine ⟨i₀, ?_⟩
        rw [hzi₀, perspSq_zero_right_of_ne hwi₀, EReal.coe_mul_top_of_pos hd_pos]
        have hnb : (((1 : ℝ) * z i₀ : ℝ) : EReal) +
            (erratum1D i₀ : EReal) * perspSq (wPlus i₀) (zPlus i₀) ≠ ⊥ := by
          have h0 : (((1 : ℝ) * z i₀ : ℝ) : EReal) ≤
              (((1 : ℝ) * z i₀ : ℝ) : EReal) +
                (erratum1D i₀ : EReal) * perspSq (wPlus i₀) (zPlus i₀) :=
            le_add_of_nonneg_right
              (mul_nonneg (EReal.coe_nonneg.mpr hd_pos.le) (perspSq_nonneg _ _))
          intro hb; rw [hb] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
        exact EReal.add_top_of_ne_bot hnb
      · push Not at h1; obtain ⟨i₀, hzi₀, hwi₀⟩ := h1
        have hd_pos : 0 < erratum1D i₀ := by fin_cases i₀ <;> simp [erratum1D]
        refine ⟨i₀, ?_⟩
        rw [hzi₀, perspSq_zero_right_of_ne hwi₀, EReal.coe_mul_top_of_pos hd_pos,
          EReal.coe_add_top]
        have hright_nb : (erratum1D i₀ : EReal) * perspSq (wMinus i₀) (zMinus i₀) ≠ ⊥ := by
          have h0 : (0 : EReal) ≤ (erratum1D i₀ : EReal) * perspSq (wMinus i₀) (zMinus i₀) :=
            mul_nonneg (EReal.coe_nonneg.mpr hd_pos.le) (perspSq_nonneg _ _)
          intro hb; rw [hb] at h0; exact absurd h0 (by decide)
        exact EReal.top_add_of_ne_bot hright_nb
    obtain ⟨i₀, hi₀_top⟩ := hex_top
    have hterm_nb : ∀ j : Fin 2,
        ((((1 : ℝ) * z j : ℝ) : EReal) +
          (erratum1D j : EReal) * perspSq (wPlus j) (zPlus j) +
          (erratum1D j : EReal) * perspSq (wMinus j) (zMinus j)) ≠ ⊥ := fun j ↦ by
      have hd_nn : 0 ≤ erratum1D j := by fin_cases j <;> simp [erratum1D]
      have h0 : (((1 : ℝ) * z j : ℝ) : EReal) ≤
          ((((1 : ℝ) * z j : ℝ) : EReal) +
            (erratum1D j : EReal) * perspSq (wPlus j) (zPlus j) +
            (erratum1D j : EReal) * perspSq (wMinus j) (zMinus j)) := by
        have hp := mul_nonneg (EReal.coe_nonneg.mpr hd_nn) (perspSq_nonneg (wPlus j) (zPlus j))
        have hm := mul_nonneg (EReal.coe_nonneg.mpr hd_nn) (perspSq_nonneg (wMinus j) (zMinus j))
        simpa [add_assoc] using le_add_of_nonneg_right (add_nonneg hp hm)
      intro hb; rw [hb] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
    have hsum_top : (∑ i : Fin 2, ((((1 : ℝ) * z i : ℝ) : EReal) +
        (erratum1D i : EReal) * perspSq (wPlus i) (zPlus i) +
        (erratum1D i : EReal) * perspSq (wMinus i) (zMinus i))) = ⊤ := by
      rw [Fin.sum_univ_two]
      fin_cases i₀
      · change (((1 : ℝ) * z 0 : ℝ) : EReal) + (erratum1D 0 : EReal) * perspSq (wPlus 0) (zPlus 0) +
            (erratum1D 0 : EReal) * perspSq (wMinus 0) (zMinus 0) = ⊤ at hi₀_top
        rw [hi₀_top, EReal.top_add_of_ne_bot (hterm_nb 1)]
      · change (((1 : ℝ) * z 1 : ℝ) : EReal) + (erratum1D 1 : EReal) * perspSq (wPlus 1) (zPlus 1) +
            (erratum1D 1 : EReal) * perspSq (wMinus 1) (zMinus 1) = ⊤ at hi₀_top
        rw [hi₀_top, EReal.add_top_of_ne_bot (hterm_nb 0)]
    rw [literalPerspHAObj, hsum_top, EReal.coe_add_top]; exact le_top

/-! ### Schur complement and minimum-eigenvalue diagonal weights -/

/-- Regularized Gram matrix `Xᵀ X + μ₀ I_p`. -/
def ridgeGramMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (μ₀ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ := Xᵀ * X + μ₀ • 1

theorem ridgeGramMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (μ₀ : ℝ) :
    ridgeGramMatrix X μ₀ = Xᵀ * X + μ₀ • 1 := by rfl

theorem isHermitian_ridgeGramMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (μ₀ : ℝ) :
    (ridgeGramMatrix X μ₀).IsHermitian := by
  have hXX : (Xᵀ * X).IsHermitian := by simpa using Matrix.isHermitian_conjTranspose_mul_self X
  exact hXX.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ₀))

theorem posDef_ridgeGramMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) : (ridgeGramMatrix X μ₀).PosDef := by
  rw [ridgeGramMatrix_def]
  have h1 : (Xᵀ * X).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self X
  exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hμ₀)

theorem isUnit_ridgeGramMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) : IsUnit (ridgeGramMatrix X μ₀) := (posDef_ridgeGramMatrix X hμ₀).isUnit

/-- Schur-complement matrix `I_n - X (Xᵀ X + (λ - λ̃) I_p)⁻¹ Xᵀ` from Equation `(6)`. -/
def schurArgMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := 1 - X * (Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ

theorem schurArgMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) :
    schurArgMatrix X lam tildeLam = 1 - X * (Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ := by rfl

theorem isHermitian_schurArgMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) :
    (schurArgMatrix X lam tildeLam).IsHermitian := by
  rw [schurArgMatrix_def]
  have hA := isHermitian_ridgeGramMatrix X (lam - tildeLam)
  have hB : (X * (Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ).IsHermitian := by
    simpa [ridgeGramMatrix_def] using Matrix.isHermitian_conjTranspose_mul_mul Xᵀ hA.inv
  exact Matrix.isHermitian_one.sub hB

theorem posDef_schurArgMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam tildeLam : ℝ}
    (hlt : tildeLam < lam) : (schurArgMatrix X lam tildeLam).PosDef := by
  have hμ₀ : 0 < lam - tildeLam := sub_pos.mpr hlt
  have hA_pd := posDef_ridgeGramMatrix X hμ₀
  rw [ridgeGramMatrix_def] at hA_pd
  let _ : Invertible (Xᵀ * X + (lam - tildeLam) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    hA_pd.isUnit.invertible
  let _ : Invertible (1 : Matrix (Fin n) (Fin n) ℝ) := invertibleOne
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_schurArgMatrix X lam tildeLam) ?_
  intro u hu
  let x : Fin p → ℝ := -(((Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ) *ᵥ u)
  have h_id1 := Matrix.schur_complement_eq₁₁ Xᵀ (1 : Matrix (Fin n) (Fin n) ℝ) x u
    hA_pd.isHermitian
  have h_id2 := Matrix.schur_complement_eq₂₂
    (Xᵀ * X + (lam - tildeLam) • (1 : Matrix (Fin p) (Fin p) ℝ)) Xᵀ x u Matrix.isHermitian_one
  simp only [star_trivial, inv_one, ← Matrix.dotProduct_mulVec, Matrix.one_mulVec] at h_id1 h_id2
  have hx_cancel : x + ((Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ) *ᵥ u = 0 := neg_add_cancel _
  rw [hx_cancel, Matrix.mulVec_zero, dotProduct_zero, zero_add] at h_id1
  have hXeq : Xᵀᴴ = X := by simp
  rw [hXeq] at h_id1 h_id2
  rw [schurArgMatrix_def, star_trivial, ← h_id1, h_id2]
  by_cases hx0 : x = 0
  · simp only [hx0, Matrix.mulVec_zero, zero_add, dotProduct_zero, add_zero]
    simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hu
  · have h1' : 0 ≤ dotProduct (X *ᵥ x + u) (X *ᵥ x + u) := by
      simpa using Matrix.PosSemidef.one.dotProduct_mulVec_nonneg (X *ᵥ x + u)
    have h2 : 0 < dotProduct x (((lam - tildeLam) • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x) := by
      simpa using (Matrix.PosDef.one.smul hμ₀).dotProduct_mulVec_pos hx0
    have h1X : (1 : Matrix (Fin n) (Fin n) ℝ) * X = X := Matrix.one_mul X
    have hXX : Xᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * X = Xᵀ * X := by simp
    simp only [h1X, hXX, add_sub_cancel_left]
    linarith [h1', h2]

/-- Minimum eigenvalue `λ_min(I_n - X (Xᵀ X + (λ - λ̃) I_p)⁻¹ Xᵀ)` of `schurArgMatrix`. -/
def schurMinEig {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (isHermitian_schurArgMatrix X lam tildeLam).eigenvalues

theorem schurMinEig_def {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) :
    schurMinEig X lam tildeLam =
      Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_schurArgMatrix X lam tildeLam).eigenvalues := by rfl

theorem schurMinEig_le_eigenvalues {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ)
    (lam tildeLam : ℝ) (i : Fin n) :
    schurMinEig X lam tildeLam ≤ (isHermitian_schurArgMatrix X lam tildeLam).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem schurMinEig_eq_ciInf {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ)
    (lam tildeLam : ℝ) :
    schurMinEig X lam tildeLam =
      ⨅ i, (isHermitian_schurArgMatrix X lam tildeLam).eigenvalues i := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [schurMinEig_def, ← Finset.inf'_univ_eq_ciInf]

theorem posSemidef_schurArgMatrix_sub_schurMinEig {n p : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) :
    (schurArgMatrix X lam tildeLam -
      schurMinEig X lam tildeLam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let hS := isHermitian_schurArgMatrix X lam tildeLam
  let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hspec : schurArgMatrix X lam tildeLam = U * Matrix.diagonal hS.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hS.spectral_theorem
  have hdecomp : schurArgMatrix X lam tildeLam - schurMinEig X lam tildeLam • 1 =
      U * Matrix.diagonal (fun i ↦ hS.eigenvalues i - schurMinEig X lam tildeLam) * Uᴴ := by
    conv_lhs => arg 1; rw [hspec]
    conv_lhs => arg 2; arg 2; rw [← hU_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdecomp]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same U
  exact sub_nonneg.mpr (schurMinEig_le_eigenvalues X lam tildeLam i)

/-- Minimum-eigenvalue diagonal perspective weights `d_j = (1/2) λ_min(...)` from Equation `(6)`
(`eq:minEigenvalue`). -/
def minEigWeight {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) :
    Fin n → ℝ := fun _ ↦ (1 / 2 : ℝ) * schurMinEig X lam tildeLam

theorem minEigWeight_def {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ) :
    minEigWeight X lam tildeLam = fun _ ↦ (1 / 2 : ℝ) * schurMinEig X lam tildeLam := by rfl

@[simp, grind =]
theorem minEigWeight_apply {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ) (lam tildeLam : ℝ)
    (j : Fin n) :
    minEigWeight X lam tildeLam j = (1 / 2 : ℝ) * schurMinEig X lam tildeLam := by rfl

theorem minEigWeight_pos {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ) {lam tildeLam : ℝ}
    (hlt : tildeLam < lam) (j : Fin n) :
    0 < minEigWeight X lam tildeLam j := by
  rw [minEigWeight_apply]
  have hpd := posDef_schurArgMatrix X hlt
  have hmin_pos : 0 < schurMinEig X lam tildeLam := by
    rw [schurMinEig_def, Finset.lt_inf'_iff]; intro i _; exact hpd.eigenvalues_pos i
  positivity

theorem minEigWeight_le_half {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ)
    {lam tildeLam : ℝ} (hlt : tildeLam < lam) (j : Fin n) :
    minEigWeight X lam tildeLam j ≤ 1 / 2 := by
  rw [minEigWeight_apply]
  have hA_pd := posDef_ridgeGramMatrix X (sub_pos.mpr hlt)
  have hP_psd : (X * (Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ).PosSemidef := by
    simpa [ridgeGramMatrix_def] using hA_pd.inv.posSemidef.mul_mul_conjTranspose_same X
  let i₀ : Fin n := 0
  have hdiag := (posSemidef_schurArgMatrix_sub_schurMinEig X lam tildeLam).diag_nonneg (i := i₀)
  have hP_diag := hP_psd.diag_nonneg (i := i₀)
  simp only [schurArgMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hdiag
  linarith

private theorem posSemidef_shiftedTildeSigma {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ)
    {lam tildeLam : ℝ} (hlt : tildeLam < lam) :
    (Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
      (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i))).PosSemidef := by
  have hA_pd := posDef_ridgeGramMatrix X (sub_pos.mpr hlt)
  rw [ridgeGramMatrix_def] at hA_pd
  let _ : Invertible (Xᵀ * X + (lam - tildeLam) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    hA_pd.isUnit.invertible
  have hblk_eq : Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
      (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) =
      Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ (Xᵀ)ᴴ
        (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) := by
    simp
  rw [hblk_eq, Matrix.PosDef.fromBlocks₁₁ Xᵀ _ hA_pd]
  have hdiag_eq : (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i) -
      (Xᵀ)ᴴ * (Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ =
      schurArgMatrix X lam tildeLam - schurMinEig X lam tildeLam • 1 := by
    ext i j; by_cases hij : i = j
    · simp [schurArgMatrix_def, hij]; ring
    · simp [schurArgMatrix_def, hij]
  rw [hdiag_eq]; exact posSemidef_schurArgMatrix_sub_schurMinEig X lam tildeLam

theorem posSemidef_tildeSigmaMatrix_minEigWeight {n p : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin p) ℝ) {lam tildeLam : ℝ} (hpos : 0 < tildeLam)
    (hlt : tildeLam < lam) :
    (tildeSigmaMatrix X lam (minEigWeight X lam tildeLam)).PosSemidef := by
  have hsub := posSemidef_shiftedTildeSigma X hlt
  have hblk : (Matrix.fromBlocks (tildeLam • (1 : Matrix (Fin p) (Fin p) ℝ))
      (0 : Matrix (Fin p) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin p) ℝ)
      (0 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.isHermitian_fromBlocks_iff]
      exact ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all tildeLam),
        by simp, by simp, Matrix.isHermitian_zero⟩
    · rw [← Sum.elim_comp_inl_inr z, Matrix.fromBlocks_mulVec]
      simp only [star_trivial, sumElim_dotProduct_sumElim, Function.comp_def,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, dotProduct_zero]
      have h1 := (Matrix.PosSemidef.one.smul hpos.le).dotProduct_mulVec_nonneg (z ∘ Sum.inl)
      simpa [star_trivial, Function.comp_def] using h1
  have hsum_eq : tildeSigmaMatrix X lam (minEigWeight X lam tildeLam) =
      Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
        (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) +
      Matrix.fromBlocks (tildeLam • 1) 0 0 0 := by
    rw [tildeSigmaMatrix_def, Matrix.fromBlocks_add]
    congr 1 <;> simp [sub_eq_add_neg, add_assoc, ← add_smul]
  rw [hsum_eq]; exact hsub.add hblk

theorem convexOn_quad_of_posSemidef {n p : ℕ}
    {M : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ} (hM : M.PosSemidef) (w : Fin n → ℝ) :
    ConvexOn ℝ Set.univ
      (fun β : EuclideanSpace ℝ (Fin p) ↦
        (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w) (M *ᵥ (β.ofLp ⊕ᵥ w))) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  let u := β₁.ofLp ⊕ᵥ w
  let v := β₂.ofLp ⊕ᵥ w
  have hcomb : ((a • β₁ + b • β₂).ofLp ⊕ᵥ w) = a • u + b • v := by
    ext k; rcases k with j | i
    · simp [u, v]
    · simp [u, v, ← add_mul, hab]
  simp only [smul_eq_mul]; rw [hcomb]
  have hsymm : dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
    have hMT : Mᵀ = M := by simpa using hM.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have hdiff_nn : 0 ≤ dotProduct (u - v) (M *ᵥ (u - v)) := by
    simpa using hM.dotProduct_mulVec_nonneg (u - v)
  have hexp : dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) =
      a ^ 2 * dotProduct u (M *ᵥ u) + 2 * a * b * dotProduct u (M *ᵥ v) +
        b ^ 2 * dotProduct v (M *ᵥ v) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      add_dotProduct, smul_dotProduct, smul_eq_mul, hsymm]
    ring
  have hdiff_eq : dotProduct (u - v) (M *ᵥ (u - v)) =
      dotProduct u (M *ᵥ u) - 2 * dotProduct u (M *ᵥ v) + dotProduct v (M *ᵥ v) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]; ring
  have hlin_lhs : a * ((1 / 2 : ℝ) * dotProduct u (M *ᵥ u)) +
      b * ((1 / 2 : ℝ) * dotProduct v (M *ᵥ v)) -
      (1 / 2 : ℝ) * dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) =
      (1 / 2 : ℝ) * a * b * dotProduct (u - v) (M *ᵥ (u - v)) := by
    rw [hexp, hdiff_eq]
    calc a * ((1 / 2 : ℝ) * dotProduct u (M *ᵥ u)) + b * ((1 / 2 : ℝ) * dotProduct v (M *ᵥ v)) -
          (1 / 2 : ℝ) * (a ^ 2 * dotProduct u (M *ᵥ u) + 2 * a * b * dotProduct u (M *ᵥ v) +
            b ^ 2 * dotProduct v (M *ᵥ v))
        = (1 / 2 : ℝ) * a * (1 - a) * dotProduct u (M *ᵥ u) +
            (1 / 2 : ℝ) * b * (1 - b) * dotProduct v (M *ᵥ v) -
            a * b * dotProduct u (M *ᵥ v) := by ring
      _ = (1 / 2 : ℝ) * a * b * dotProduct u (M *ᵥ u) +
            (1 / 2 : ℝ) * b * a * dotProduct v (M *ᵥ v) -
            a * b * dotProduct u (M *ᵥ v) := by
          rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
      _ = (1 / 2 : ℝ) * a * b *
            (dotProduct u (M *ᵥ u) - 2 * dotProduct u (M *ᵥ v) + dotProduct v (M *ᵥ v)) := by
          ring
  have hprod_nn : 0 ≤ (1 / 2 : ℝ) * a * b * dotProduct (u - v) (M *ᵥ (u - v)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb) hdiff_nn
  linarith [hlin_lhs, hprod_nn]

theorem strongConvexOn_quad_minEigWeight {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ)
    {lam tildeLam : ℝ} (hlt : tildeLam < lam) (w : Fin n → ℝ) :
    StrongConvexOn Set.univ tildeLam
      (fun β : EuclideanSpace ℝ (Fin p) ↦
        (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w)
          (tildeSigmaMatrix X lam (minEigWeight X lam tildeLam) *ᵥ (β.ofLp ⊕ᵥ w))) := by
  rw [strongConvexOn_iff_convex]
  have hfun_eq : (fun β : EuclideanSpace ℝ (Fin p) ↦
      (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w)
        (tildeSigmaMatrix X lam (minEigWeight X lam tildeLam) *ᵥ (β.ofLp ⊕ᵥ w)) -
        tildeLam / 2 * ‖β‖ ^ 2) =
      (fun β : EuclideanSpace ℝ (Fin p) ↦
        (1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w)
          (Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
            (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) *ᵥ
            (β.ofLp ⊕ᵥ w))) := by
    ext β
    rw [tildeSigmaMatrix_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
      sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, ← dotProduct_ofLp_self]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [hfun_eq]; exact convexOn_quad_of_posSemidef (posSemidef_shiftedTildeSigma X hlt) w

theorem strongConvexOn_tildeQuadPart_minEigWeight {n p : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam tildeLam : ℝ}
    (hlt : tildeLam < lam) (w : Fin n → ℝ) :
    StrongConvexOn Set.univ tildeLam
      (fun β ↦ tildeQuadPart X y lam (minEigWeight X lam tildeLam) β w) := by
  rw [strongConvexOn_iff_convex]
  have hquad := strongConvexOn_quad_minEigWeight X hlt w
  rw [strongConvexOn_iff_convex] at hquad
  have haff : ConvexOn ℝ Set.univ
      (fun β : EuclideanSpace ℝ (Fin p) ↦
        (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, β⟫_ℝ + w i)) := by
    refine ⟨convex_univ, fun β₁ _ β₂ _ a b _ _ hab ↦ ?_⟩
    have hlin : a * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, β₁⟫_ℝ + w i)) +
        b * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, β₂⟫_ℝ + w i)) =
        (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) -
          ∑ i, y i * (⟪rowVec X i, a • β₁ + b • β₂⟫_ℝ + w i) := by
      have hsub : b = 1 - a := by linarith
      rw [hsub]
      simp only [inner_add_right, real_inner_smul_right]
      have hconst : a * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2)) +
          (1 - a) * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2)) = (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) := by ring
      have hsum_y : a * (∑ i, y i * (⟪rowVec X i, β₁⟫_ℝ + w i)) +
          (1 - a) * (∑ i, y i * (⟪rowVec X i, β₂⟫_ℝ + w i)) =
          ∑ i, y i * (a * ⟪rowVec X i, β₁⟫_ℝ + (1 - a) * ⟪rowVec X i, β₂⟫_ℝ + w i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hconst, hsum_y]
    simp only [smul_eq_mul]; exact hlin.symm.le
  have heq : (fun β : EuclideanSpace ℝ (Fin p) ↦
      tildeQuadPart X y lam (minEigWeight X lam tildeLam) β w - tildeLam / 2 * ‖β‖ ^ 2) =
      (fun β ↦ ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, β⟫_ℝ + w i)) +
        ((1 / 2 : ℝ) * dotProduct (β.ofLp ⊕ᵥ w)
          (tildeSigmaMatrix X lam (minEigWeight X lam tildeLam) *ᵥ (β.ofLp ⊕ᵥ w)) -
          tildeLam / 2 * ‖β‖ ^ 2)) := by
    ext β; rw [tildeQuadPart_def]; ring
  rw [heq]; exact haff.add hquad

theorem minEigWeight_lt_half_of_ne_zero {n p : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) {lam tildeLam : ℝ} (hlt : tildeLam < lam) (j : Fin n) :
    minEigWeight X lam tildeLam j < 1 / 2 := by
  rw [minEigWeight_apply]
  have ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, X i₀ j₀ ≠ 0 := by by_contra! hall; exact hX (Matrix.ext hall)
  have hA_pd := posDef_ridgeGramMatrix X (sub_pos.mpr hlt)
  rw [ridgeGramMatrix_def] at hA_pd
  let v : Fin p → ℝ := Xᵀ *ᵥ Pi.single i₀ 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hvj₀ : v j₀ = X i₀ j₀ := by simp [v]
    exact hij₀ (by rw [← hvj₀, hv0]; rfl)
  have hv_pos : 0 < dotProduct v ((Xᵀ * X + (lam - tildeLam) • 1)⁻¹ *ᵥ v) := by
    simpa using hA_pd.inv.dotProduct_mulVec_pos hv_ne
  let P : Matrix (Fin n) (Fin n) ℝ := X * (Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ
  have hP_entry : P i₀ i₀ = dotProduct v ((Xᵀ * X + (lam - tildeLam) • 1)⁻¹ *ᵥ v) := by
    have h1 : dotProduct (Pi.single i₀ (1 : ℝ)) (P *ᵥ Pi.single i₀ 1) = P i₀ i₀ := by simp
    rw [← h1]
    simp only [P, ← Matrix.mulVec_mulVec, v, Matrix.dotProduct_mulVec]
    have hvec : Matrix.vecMul (Pi.single i₀ (1 : ℝ)) X = Xᵀ *ᵥ Pi.single i₀ 1 := by
      ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec]
  have hdiag := (posSemidef_schurArgMatrix_sub_schurMinEig X lam tildeLam).diag_nonneg (i := i₀)
  simp only [schurArgMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hdiag
  change 0 ≤ 1 - P i₀ i₀ - schurMinEig X lam tildeLam at hdiag
  linarith

theorem posDef_tildeSigmaMatrix_minEigWeight_of_ne_zero {n p : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ≠ 0) {lam tildeLam : ℝ} (hpos : 0 < tildeLam)
    (hlt : tildeLam < lam) :
    (tildeSigmaMatrix X lam (minEigWeight X lam tildeLam)).PosDef := by
  have hsub := posSemidef_shiftedTildeSigma X hlt
  have hlt_half := minEigWeight_lt_half_of_ne_zero hX hlt 0
  have h1_sub_pos : 0 < 1 - schurMinEig X lam tildeLam := by
    rw [minEigWeight_apply] at hlt_half; linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_tildeSigmaMatrix X lam (minEigWeight X lam tildeLam)) fun z hz ↦ ?_
  rw [← Sum.elim_comp_inl_inr z] at hz ⊢
  let x : Fin p → ℝ := z ∘ Sum.inl
  let u : Fin n → ℝ := z ∘ Sum.inr
  change 0 < star (x ⊕ᵥ u) ⬝ᵥ (tildeSigmaMatrix X lam (minEigWeight X lam tildeLam) *ᵥ (x ⊕ᵥ u))
  by_cases hx0 : x = 0
  · have hu0 : u ≠ 0 := fun hu0 ↦ hz (by simp [x, u, hx0, hu0])
    rw [hx0, tildeSigmaMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [star_trivial, sumElim_dotProduct_sumElim, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_zero, zero_add]
    have hdiag_u : dotProduct u
        ((1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) *ᵥ u) =
        (1 - schurMinEig X lam tildeLam) * dotProduct u u := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [dotProduct_sub]
      simp only [Matrix.mulVec_diagonal, minEigWeight_apply, dotProduct, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hzero : dotProduct (0 : Fin p → ℝ) (Xᵀ *ᵥ fun x ↦ u x) = 0 := zero_dotProduct _
    have hu_fun : (fun x ↦ u x) = u := rfl
    rw [hzero, zero_add, hu_fun, hdiag_u]
    exact mul_pos h1_sub_pos (by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hu0)
  · have hsplit : star (x ⊕ᵥ u) ⬝ᵥ
        (tildeSigmaMatrix X lam (minEigWeight X lam tildeLam) *ᵥ (x ⊕ᵥ u)) =
        tildeLam * dotProduct x x +
          star (x ⊕ᵥ u) ⬝ᵥ
            (Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
              (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) *ᵥ (x ⊕ᵥ u)) := by
      rw [tildeSigmaMatrix_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
      simp only [star_trivial, sumElim_dotProduct_sumElim, Function.comp_def,
        Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [hsplit]
    have h1 : 0 < tildeLam * dotProduct x x :=
      mul_pos hpos (by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx0)
    have h2 : 0 ≤ star (x ⊕ᵥ u) ⬝ᵥ
        (Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
          (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) *ᵥ (x ⊕ᵥ u)) :=
      hsub.dotProduct_mulVec_nonneg (x ⊕ᵥ u)
    linarith

attribute [nolint defsWithUnderscore] IsPerspHAIntFeasible IsPerspOptimal erratum1D erratum1X
  erratum1Y literalPerspHAObj literalSigmaMatrix literalTildeSigmaMatrix minEigWeight perspObj
  perspSq ridgeGramMatrix schurArgMatrix schurMinEig sigmaMatrix signFlipBlock tildeQuadPart
  tildeSigmaMatrix

end Papers.arxiv_2604_11584
