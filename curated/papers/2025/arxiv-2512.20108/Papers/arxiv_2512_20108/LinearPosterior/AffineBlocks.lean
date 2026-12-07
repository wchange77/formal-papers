module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Affine-Gaussian Block Mean and Covariance Constructors

This module isolates finite-dimensional block mean and covariance matrix constructors used across
Section III and Appendix A of *Generative Spectrum Cartography: Unified Reconstruction and Active
Sensing via Diffusion Models* (`arXiv:2512.20108v2`, `IEEE_TAES_regular_template_latex.tex`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.affineBlockMean`,
  `Papers.arxiv_2512_20108.affineBlockMean_def`,
  `Papers.arxiv_2512_20108.affineBlockCov`,
  `Papers.arxiv_2512_20108.affineBlockCov_def`,
  `Papers.arxiv_2512_20108.posSemidef_affineBlockCov`,
  `Papers.arxiv_2512_20108.affineBlockCov_eq_fromBlocks`,
  `Papers.arxiv_2512_20108.sumEquivProd_affineBlockMean`: block mean and covariance constructors,
  definitional API lemmas, and product decompositions over `EuclideanSpace.sumEquivProd`.

## Source correspondence

* Supporting matrix/Euclidean block algebra for `IEEE_TAES_regular_template_latex.tex`, Section
  III and Appendix A (`\label{app:linear_posterior_mean}`, `lines 1433–1514`).
-/

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_20108

section AffineBlocks

/-- Action of `c • (1 : Matrix ι ι ℝ)` as a Euclidean linear map equals scalar multiplication. -/
lemma toEuclideanLin_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (x : EuclideanSpace ℝ ι) :
    (c • (1 : Matrix ι ι ℝ)).toEuclideanLin x = c • x := by
  ext i
  have h : ((c • (1 : Matrix ι ι ℝ)).toEuclideanLin x).ofLp =
      (c • (1 : Matrix ι ι ℝ)).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (c • (1 : Matrix ι ι ℝ)) x
  change ((c • (1 : Matrix ι ι ℝ)).toEuclideanLin x).ofLp i = _
  rw [h, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

/-- Block-diagonal matrix of two positive semidefinite matrices is positive semidefinite. -/
lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  let E₁ : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows 1 0
  let E₂ : Matrix (ι ⊕ κ) κ ℝ := Matrix.fromRows 0 1
  have hsum : E₁ * P * E₁ᴴ + E₂ * Q * E₂ᴴ =
      Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q := by
    simp only [E₁, E₂, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | k) (j | l) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← hsum]
  exact (hP.mul_mul_conjTranspose_same E₁).add (hQ.mul_mul_conjTranspose_same E₂)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Joint mean vector of `(X, F X + U)` in `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def affineBlockMean (m : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ)).toEuclideanLin
    (EuclideanSpace.sumEquivProd.symm (m, u))

/-- Definitional expansion of `affineBlockMean`. -/
lemma affineBlockMean_def (m : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) :
    affineBlockMean m F u =
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ)).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (m, u)) := by rfl

/-- Joint covariance matrix of `(X, F X + U)` when `X` and `U` are independent with covariances
`P` and `Q`. -/
def affineBlockCov (P : Matrix ι ι ℝ) (F : Matrix κ ι ℝ) (Q : Matrix κ κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 F 1
  L * Matrix.fromBlocks P 0 0 Q * Lᵀ

/-- Definitional expansion of `affineBlockCov`. -/
lemma affineBlockCov_def (P : Matrix ι ι ℝ) (F : Matrix κ ι ℝ) (Q : Matrix κ κ ℝ) :
    affineBlockCov P F Q =
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ)) *
        Matrix.fromBlocks P 0 0 Q *
        (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ))ᵀ := by
  rfl

/-- Positive semidefiniteness of `affineBlockCov P F Q` when `P` and `Q` are positive
semidefinite. -/
lemma posSemidef_affineBlockCov {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (F : Matrix κ ι ℝ) :
    (affineBlockCov P F Q).PosSemidef := by
  simpa only [affineBlockCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_fromBlocks_diag hP hQ).mul_mul_conjTranspose_same
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ))

/-- Explicit four-block expansion of `affineBlockCov P F Q`. -/
lemma affineBlockCov_eq_fromBlocks (P : Matrix ι ι ℝ) (F : Matrix κ ι ℝ)
    (Q : Matrix κ κ ℝ) :
    affineBlockCov P F Q = Matrix.fromBlocks P (P * Fᵀ) (F * P) (F * P * Fᵀ + Q) := by
  unfold affineBlockCov; dsimp only
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Product decomposition of `affineBlockMean m F u` under `EuclideanSpace.sumEquivProd`. -/
lemma sumEquivProd_affineBlockMean (m : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) :
    EuclideanSpace.sumEquivProd (affineBlockMean m F u) = (m, F.toEuclideanLin m + u) := by
  have happly : (affineBlockMean m F u).ofLp =
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ)).mulVec
        (EuclideanSpace.sumEquivProd.symm (m, u)).ofLp := by
    simpa only [affineBlockMean, Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2)
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ))
      (EuclideanSpace.sumEquivProd.symm (m, u))
  have hsymm : (EuclideanSpace.sumEquivProd.symm (m, u)).ofLp = Sum.elim m.ofLp u.ofLp := by
    ext (a | b) <;> rfl
  have hF : (F.toEuclideanLin m).ofLp = F.mulVec m.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) F m
  ext i
  · change (affineBlockMean m F u).ofLp (Sum.inl i) = m.ofLp i
    rw [happly, hsymm, Matrix.fromBlocks_mulVec]; simp
  · change (affineBlockMean m F u).ofLp (Sum.inr i) = (F.toEuclideanLin m + u).ofLp i
    rw [happly, hsymm, Matrix.fromBlocks_mulVec, WithLp.ofLp_add, hF]; simp

end AffineBlocks

end Papers.arxiv_2512_20108
