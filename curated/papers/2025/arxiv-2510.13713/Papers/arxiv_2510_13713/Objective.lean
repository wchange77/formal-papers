module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Roux, Max Zimmer, Alexandre
   d'Aspremont, Sebastian Pokutta, "Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe",
   arXiv:2510.13713 (v1), https://arxiv.org/abs/2510.13713v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Layerwise Pruning Objective, Quadratic Form, Gradient, and Greedy Baselines

Formalizes the layerwise neural network pruning reconstruction objective
`‖W * X - (M ⊙ W) * X‖_F^2`, its row-wise decomposition, the row-wise positive semidefinite
quadratic form `(1 - m)ᵀ Q (1 - m)` with `Q = Diag(w) (X Xᵀ) Diag(w)`, the matrix trace and
gradient formulas using precomputed buffers `G = X Xᵀ` and `H = W G`, exact quadratic Taylor
expansions, and the single-weight greedy optimality characterizations of SparseGPT, Wanda, and RIA.

## Main declarations

- `Papers.arxiv_2510_13713.pruningLoss`: layerwise squared Frobenius reconstruction error
  `‖W * X - (M ⊙ W) * X‖_F^2`.
- `Papers.arxiv_2510_13713.rowPruningLoss`: single-row squared $\ell_2$ reconstruction error.
- `Papers.arxiv_2510_13713.pruningLoss_eq_sum_rowPruningLoss`: row-wise decomposition of the
  layerwise pruning objective.
- `Papers.arxiv_2510_13713.rowHessian`: symmetric positive semidefinite Hessian matrix
  `Q = Diag(w) (X Xᵀ) Diag(w)` of the row-wise pruning objective.
- `Papers.arxiv_2510_13713.rowPruningLoss_eq_quadForm`: identity
  `rowPruningLoss w X m = (1 - m) ⬝ᵥ (rowHessian w X *ᵥ (1 - m))`.
- `Papers.arxiv_2510_13713.pruningLossGrad`: exact gradient
  `-2 • (W ⊙ (W * (X * Xᵀ) - (W ⊙ M) * (X * Xᵀ)))`.
- `Papers.arxiv_2510_13713.sparseGPT_single_weight_optimal`: optimality of the SparseGPT
  single-weight rank-one update `w - (w_q / (G⁻¹)_{qq}) G⁻¹ e_q` among vectors vanishing at `q`.
- `Papers.arxiv_2510_13713.wanda_single_weight_eq` and
  `Papers.arxiv_2510_13713.ria_eq_wanda_rescaled`: greedy single-weight objective equivalence
  for Wanda and row/column-rescaled RIA saliencies.

## Source correspondence

- `main.tex` (`eq:P-compression`, `eq:P-pruning-relaxed`,
  `eq:P-compression-reparam-rowwise`, `eq:P-full-pruning`, Section 2.1, Section 2.3,
  Appendix E `eq:quad-form`, `arXiv:2510.13713v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13713

open scoped BigOperators Matrix

section RowwiseLoss

variable {n p : Type*} [Fintype p]

/-- Row-wise Hessian matrix `Q = Diag(w) (X Xᵀ) Diag(w)` of `rowPruningLoss w · X`. -/
def rowHessian (w : n → ℝ) (X : Matrix n p ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ w i * (∑ b : p, X i b * X j b) * w j

/-- Entry formula for `rowHessian w X`. -/
@[simp, grind =]
theorem rowHessian_apply (w : n → ℝ) (X : Matrix n p ℝ) (i j : n) :
    rowHessian w X i j = w i * (∑ b : p, X i b * X j b) * w j := by
  unfold rowHessian
  rfl

/-- Matrix product factorization
`rowHessian w X = Matrix.diagonal w * (X * Xᵀ) * Matrix.diagonal w`. -/
theorem rowHessian_eq_diagonal_mul [Fintype n] [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ) :
    rowHessian w X = Matrix.diagonal w * (X * Xᵀ) * Matrix.diagonal w := by
  ext i j
  simp [rowHessian_apply, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]

/-- `rowHessian w X` is Hermitian (real symmetric). -/
theorem rowHessian_isHermitian (w : n → ℝ) (X : Matrix n p ℝ) :
    (rowHessian w X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, rowHessian_apply]
  rw [Finset.sum_congr rfl fun b _ ↦ mul_comm (X j b) (X i b)]
  ring

/-- Quadratic form evaluation for `rowHessian w X`. -/
theorem dotProduct_rowHessian_mulVec [Fintype n] (w v : n → ℝ) (X : Matrix n p ℝ) :
    v ⬝ᵥ (rowHessian w X *ᵥ v) = ∑ b : p, (∑ j : n, v j * w j * X j b) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rowHessian_apply]
  calc
    ∑ i : n, v i * ∑ j : n, w i * (∑ b : p, X i b * X j b) * w j * v j =
        ∑ i : n, ∑ j : n, ∑ b : p, (v i * w i * X i b) * (v j * w j * X j b) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    _ = ∑ b : p, ∑ i : n, ∑ j : n, (v i * w i * X i b) * (v j * w j * X j b) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset p))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
    _ = ∑ b : p, (∑ j : n, v j * w j * X j b) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]

/-- `rowHessian w X` is positive semidefinite. -/
theorem rowHessian_posSemidef [Finite n] (w : n → ℝ) (X : Matrix n p ℝ) :
    (rowHessian w X).PosSemidef := by
  have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rowHessian_isHermitian w X, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_rowHessian_mulVec]
  exact Finset.sum_nonneg fun b _ ↦ sq_nonneg _

/-- Single-row pruning reconstruction loss `∑ b, (∑ j, (1 - m j) * w j * X j b) ^ 2` for row
weight vector `w : n → ℝ`, mask vector `m : n → ℝ`, and calibration matrix `X : Matrix n p ℝ`. -/
def rowPruningLoss [Fintype n] (w m : n → ℝ) (X : Matrix n p ℝ) : ℝ :=
  ∑ b : p, (∑ j : n, (1 - m j) * w j * X j b) ^ 2

/-- Nonnegativity of `rowPruningLoss`. -/
theorem rowPruningLoss_nonneg [Fintype n] (w m : n → ℝ) (X : Matrix n p ℝ) :
    0 ≤ rowPruningLoss w m X := by
  unfold rowPruningLoss
  exact Finset.sum_nonneg fun b _ ↦ sq_nonneg _

/-- Quadratic form identity `rowPruningLoss w m X = (1 - m) ⬝ᵥ (rowHessian w X *ᵥ (1 - m))`. -/
theorem rowPruningLoss_eq_quadForm [Fintype n] (w m : n → ℝ) (X : Matrix n p ℝ) :
    rowPruningLoss w m X =
      (fun j ↦ 1 - m j) ⬝ᵥ (rowHessian w X *ᵥ fun j ↦ 1 - m j) := by
  rw [dotProduct_rowHessian_mulVec]
  rfl

/-- Gradient of `m ↦ rowPruningLoss w m X`: `∇_m f(m) = -2 • (rowHessian w X *ᵥ (1 - m))`. -/
def rowPruningLossGrad [Fintype n] (w m : n → ℝ) (X : Matrix n p ℝ) : n → ℝ :=
  (-2 : ℝ) • (rowHessian w X *ᵥ fun j ↦ 1 - m j)

/-- Exact quadratic Taylor expansion of `m ↦ rowPruningLoss w m X`. -/
theorem rowPruningLoss_add [Fintype n] (w m δ : n → ℝ) (X : Matrix n p ℝ) :
    rowPruningLoss w (m + δ) X =
      rowPruningLoss w m X +
        (rowPruningLossGrad w m X ⬝ᵥ δ) +
        (δ ⬝ᵥ (rowHessian w X *ᵥ δ)) := by
  rw [dotProduct_rowHessian_mulVec]
  unfold rowPruningLoss rowPruningLossGrad
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, rowHessian_apply]
  have hgrad :
      (∑ j : n, (-2 * ∑ l : n, w j * (∑ b : p, X j b * X l b) * w l * (1 - m l)) * δ j) =
        ∑ b : p, (-2 * (∑ l : n, (1 - m l) * w l * X l b) * (∑ j : n, δ j * w j * X j b)) := by
    calc
      ∑ j : n, (-2 * ∑ l : n, w j * (∑ b : p, X j b * X l b) * w l * (1 - m l)) * δ j =
          ∑ j : n, ∑ l : n, ∑ b : p,
            (-2 * ((1 - m l) * w l * X l b)) * (δ j * w j * X j b) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      _ = ∑ b : p, ∑ l : n, ∑ j : n,
            (-2 * ((1 - m l) * w l * X l b)) * (δ j * w j * X j b) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset p))]
      _ = ∑ b : p, (-2 * (∑ l : n, (1 - m l) * w l * X l b) * (∑ j : n, δ j * w j * X j b)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
  rw [hgrad, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsub :
      (∑ j : n, (1 - (m j + δ j)) * w j * X j b) =
        (∑ j : n, (1 - m j) * w j * X j b) - (∑ j : n, δ j * w j * X j b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsub]
  ring

/-- First-order supporting hyperplane inequality for `rowPruningLoss w · X` (convexity). -/
theorem rowPruningLoss_sub_ge_dotProduct_grad [Fintype n] (w m₁ m₂ : n → ℝ) (X : Matrix n p ℝ) :
    rowPruningLoss w m₁ X + (rowPruningLossGrad w m₁ X ⬝ᵥ (m₂ - m₁)) ≤
      rowPruningLoss w m₂ X := by
  have hexp := rowPruningLoss_add w m₁ (m₂ - m₁) X
  have hadd : m₁ + (m₂ - m₁) = m₂ := add_sub_cancel m₁ m₂
  rw [hadd] at hexp
  have hpsd : 0 ≤ (m₂ - m₁) ⬝ᵥ (rowHessian w X *ᵥ (m₂ - m₁)) := by
    rw [dotProduct_rowHessian_mulVec]
    exact Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  linarith

end RowwiseLoss

section LayerwiseLoss

variable {m n p : Type*} [Fintype n] [Fintype p]

/-- Layerwise pruning reconstruction loss `‖W * X - (M ⊙ W) * X‖_F^2` for weight matrix
`W : Matrix m n ℝ`, calibration input `X : Matrix n p ℝ`, and mask `M : Matrix m n ℝ`. -/
def pruningLoss [Fintype m] (W M : Matrix m n ℝ) (X : Matrix n p ℝ) : ℝ :=
  ∑ i : m, ∑ b : p, ((W * X - (M ⊙ W) * X) i b) ^ 2

/-- Nonnegativity of `pruningLoss`. -/
theorem pruningLoss_nonneg [Fintype m] (W M : Matrix m n ℝ) (X : Matrix n p ℝ) :
    0 ≤ pruningLoss W M X := by
  unfold pruningLoss
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _

/-- Entrywise expansion of `pruningLoss`. -/
theorem pruningLoss_eq_sum_sq [Fintype m] (W M : Matrix m n ℝ) (X : Matrix n p ℝ) :
    pruningLoss W M X =
      ∑ i : m, ∑ b : p, (∑ j : n, (1 - M i j) * W i j * X j b) ^ 2 := by
  unfold pruningLoss
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.hadamard_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Row-wise decomposition of the full-matrix pruning objective:
`‖W * X - (M ⊙ W) * X‖_F^2 = ∑ i, rowPruningLoss (W i) (M i) X`. -/
theorem pruningLoss_eq_sum_rowPruningLoss [Fintype m] (W M : Matrix m n ℝ) (X : Matrix n p ℝ) :
    pruningLoss W M X = ∑ i : m, rowPruningLoss (W i) (M i) X :=
  pruningLoss_eq_sum_sq W M X

/-- Matrix trace representation of `pruningLoss` via the entrywise complement mask `J - M`:
`pruningLoss W M X = Tr((W ⊙ (J - M)) (X Xᵀ) (W ⊙ (J - M))ᵀ)`. -/
theorem pruningLoss_eq_trace [Fintype m] (W M : Matrix m n ℝ) (X : Matrix n p ℝ) :
    pruningLoss W M X =
      Matrix.trace
        ((W ⊙ Matrix.of (fun i j ↦ (1 : ℝ) - M i j)) * (X * Xᵀ) *
          (W ⊙ Matrix.of (fun i j ↦ (1 : ℝ) - M i j))ᵀ) := by
  rw [pruningLoss_eq_sum_sq, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.of_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ b : p, (∑ j : n, (1 - M i j) * W i j * X j b) ^ 2 =
        ∑ b : p, ∑ j : n, ∑ l : n,
          ((1 - M i j) * W i j * X j b) * ((1 - M i l) * W i l * X l b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    _ = ∑ j : n, (∑ l : n, W i l * (1 - M i l) * ∑ b : p, X l b * X j b) *
          (W i j * (1 - M i j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring

/-- Gradient of `M ↦ pruningLoss W M X` expressed via precomputed buffers `G = X Xᵀ` and
`H = W G`: `∇_M L(M) = -2 • (W ⊙ (H - (W ⊙ M) G))`. -/
def pruningLossGrad (W M : Matrix m n ℝ) (X : Matrix n p ℝ) : Matrix m n ℝ :=
  let G := X * Xᵀ
  let H := W * G
  (-2 : ℝ) • (W ⊙ (H - (W ⊙ M) * G))

/-- Entry formula for `pruningLossGrad`. -/
theorem pruningLossGrad_apply (W M : Matrix m n ℝ) (X : Matrix n p ℝ) (i : m) (j : n) :
    pruningLossGrad W M X i j =
      -2 * W i j * ∑ b : p, (∑ l : n, (1 - M i l) * W i l * X l b) * X j b := by
  unfold pruningLossGrad
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.hadamard_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hsum :
      (∑ l : n, W i l * ∑ b : p, X l b * X j b) -
          ∑ l : n, W i l * M i l * ∑ b : p, X l b * X j b =
        ∑ b : p, (∑ l : n, (1 - M i l) * W i l * X l b) * X j b := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ l : n, (W i l * ∑ b : p, X l b * X j b - W i l * M i l * ∑ b : p, X l b * X j b) =
          ∑ l : n, ∑ b : p, (1 - M i l) * W i l * X l b * X j b := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      _ = ∑ b : p, (∑ l : n, (1 - M i l) * W i l * X l b) * X j b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
  rw [hsum]
  ring

/-- Exact quadratic Taylor expansion of `M ↦ pruningLoss W M X`. -/
theorem pruningLoss_add [Fintype m] (W M Δ : Matrix m n ℝ) (X : Matrix n p ℝ) :
    pruningLoss W (M + Δ) X =
      pruningLoss W M X +
        (∑ i : m, ∑ j : n, pruningLossGrad W M X i j * Δ i j) +
        ∑ i : m, ∑ b : p, ((Δ ⊙ W) * X) i b ^ 2 := by
  rw [pruningLoss_eq_sum_sq, pruningLoss_eq_sum_sq]
  simp only [pruningLossGrad_apply, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.add_apply]
  have h1 :
      (∑ i : m, ∑ j : n,
        (-2 * W i j * ∑ b : p, (∑ l : n, (1 - M i l) * W i l * X l b) * X j b) * Δ i j) =
      ∑ i : m, ∑ b : p,
        (-2 * (∑ l : n, (1 - M i l) * W i l * X l b) * (∑ j : n, Δ i j * W i j * X j b)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ j : n, (-2 * W i j * ∑ b : p, (∑ l : n, (1 - M i l) * W i l * X l b) * X j b) * Δ i j =
          ∑ j : n, ∑ b : p,
            (-2 * (∑ l : n, (1 - M i l) * W i l * X l b)) * (Δ i j * W i j * X j b) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      _ = ∑ b : p,
            (-2 * (∑ l : n, (1 - M i l) * W i l * X l b) * (∑ j : n, Δ i j * W i j * X j b)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_sum]
  rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsub :
      (∑ j : n, (1 - (M i j + Δ i j)) * W i j * X j b) =
        (∑ j : n, (1 - M i j) * W i j * X j b) - (∑ j : n, Δ i j * W i j * X j b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsub]
  ring

end LayerwiseLoss

section GreedyBaselines

variable {m n p : Type*} [Fintype n] [Fintype p]

/-- SparseGPT single-weight rank-one weight update when pruning coordinate `q`:
`w*(q) = w - (w q / (G⁻¹)_{qq}) • (G⁻¹ *ᵥ e_q)`. -/
noncomputable def sparseGPTGreedyVec [DecidableEq n] (w : n → ℝ) (Ginv : Matrix n n ℝ)
    (q : n) : n → ℝ :=
  w - (w q / Ginv q q) • (Ginv *ᵥ Pi.single q 1)

/-- Whenever `Ginv q q ≠ 0`, `sparseGPTGreedyVec w Ginv q` vanishes at coordinate `q`. -/
theorem sparseGPTGreedyVec_apply_self [DecidableEq n] (w : n → ℝ) {Ginv : Matrix n n ℝ}
    (q : n) (hq : Ginv q q ≠ 0) :
    sparseGPTGreedyVec w Ginv q q = 0 := by
  unfold sparseGPTGreedyVec
  have hcol : (Ginv *ᵥ Pi.single q 1) q = Ginv q q := by
    simp [Matrix.mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol]
  rw [div_mul_cancel₀ _ hq, sub_self]

/-- When `G` is symmetric and `G * Ginv = 1` with `Ginv q q ≠ 0`, `sparseGPTGreedyVec w Ginv q`
attains the exact reconstruction error `w q ^ 2 / Ginv q q`. -/
theorem sparseGPTGreedyVec_error [DecidableEq n] (w : n → ℝ) {G Ginv : Matrix n n ℝ}
    (hG_symm : G.IsSymm) (hinv : G * Ginv = 1) {q : n} (hq : Ginv q q ≠ 0) :
    (sparseGPTGreedyVec w Ginv q - w) ⬝ᵥ (G *ᵥ (sparseGPTGreedyVec w Ginv q - w)) =
      w q ^ 2 / Ginv q q := by
  have hdiff :
      sparseGPTGreedyVec w Ginv q - w = -((w q / Ginv q q) • (Ginv *ᵥ Pi.single q 1)) := by
    ext i
    simp [sparseGPTGreedyVec]
  have hGe : G *ᵥ (Ginv *ᵥ Pi.single q 1) = Pi.single q 1 := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hquad : (Ginv *ᵥ Pi.single q 1) ⬝ᵥ (G *ᵥ (Ginv *ᵥ Pi.single q 1)) = Ginv q q := by
    have hsym :
        (Ginv *ᵥ Pi.single q 1) ⬝ᵥ (G *ᵥ (Ginv *ᵥ Pi.single q 1)) =
          (G *ᵥ (Ginv *ᵥ Pi.single q 1)) ⬝ᵥ (Ginv *ᵥ Pi.single q 1) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← hG_symm.eq, Matrix.vecMul_transpose]
    rw [hsym, hGe]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hdiff, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_dotProduct, dotProduct_neg,
    smul_dotProduct, dotProduct_smul, neg_neg, hquad]
  simp only [smul_eq_mul]
  field_simp

/-- Any right inverse `Ginv` of a real positive semidefinite matrix `G` (`G * Ginv = 1`) has
strictly positive diagonal entries `0 < Ginv q q`. -/
theorem pos_inv_diag_of_posSemidef_mul_eq_one [DecidableEq n] {G Ginv : Matrix n n ℝ}
    (hG_psd : G.PosSemidef) (hinv : G * Ginv = 1) (q : n) :
    0 < Ginv q q := by
  have hG_symm : G.IsSymm := by
    ext i j
    simpa using congr_fun (congr_fun hG_psd.isHermitian i) j
  let e : n → ℝ := Pi.single q 1
  let v : n → ℝ := Ginv *ᵥ e
  have hGv : G *ᵥ v = e := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hve : v ⬝ᵥ e = Ginv q q := by
    simp [v, e, dotProduct, Pi.single_apply]
  have hvGv : v ⬝ᵥ (G *ᵥ v) = Ginv q q := by
    rw [hGv, hve]
  have hnonneg : 0 ≤ Ginv q q := by
    rw [← hvGv]
    simpa using hG_psd.re_dotProduct_nonneg v
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ ?_)
  have hv0 : v ⬝ᵥ (G *ᵥ v) = 0 := hvGv.trans hzero.symm
  have heGv : e ⬝ᵥ (G *ᵥ v) = 1 := by
    rw [hGv]
    simp [e, dotProduct, Pi.single_apply]
  have hvGe : v ⬝ᵥ (G *ᵥ e) = 1 := by
    have hsym : v ⬝ᵥ (G *ᵥ e) = e ⬝ᵥ (G *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm.eq, dotProduct_comm]
    rw [hsym, heGv]
  set c : ℝ := e ⬝ᵥ (G *ᵥ e)
  have hc : 0 ≤ c := by
    simpa using hG_psd.re_dotProduct_nonneg e
  set t : ℝ := -(1 : ℝ) / (c + 1)
  have hquad : 0 ≤ (v + t • e) ⬝ᵥ (G *ᵥ (v + t • e)) := by
    simpa using hG_psd.re_dotProduct_nonneg (v + t • e)
  have hexp :
      (v + t • e) ⬝ᵥ (G *ᵥ (v + t • e)) = 2 * t + t ^ 2 * c := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hv0, hvGe, heGv]
    change 0 + t * 1 + (t * 1 + t * (t * c)) = 2 * t + t ^ 2 * c
    ring
  have hneg : 2 * t + t ^ 2 * c < 0 := by
    have hc1 : c + 1 ≠ 0 := by linarith
    have hval : 2 * t + t ^ 2 * c = -(c + 2) / (c + 1) ^ 2 := by
      simp only [t]
      field_simp
      ring
    rw [hval]
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos (by linarith) 2)
  linarith

/-- **SparseGPT single-weight optimality.** When `G` is positive semidefinite with right inverse
`Ginv` (`G * Ginv = 1`), `sparseGPTGreedyVec w Ginv q` minimizes
`‖(ŵ - w)ᵀ X‖_2^2 = (ŵ - w) ⬝ᵥ (G *ᵥ (ŵ - w))` over all `ŵ` satisfying `ŵ q = 0`, attaining
minimal reconstruction error `w q ^ 2 / Ginv q q`. -/
theorem sparseGPT_single_weight_optimal [DecidableEq n] (w : n → ℝ) {G Ginv : Matrix n n ℝ}
    (hG_psd : G.PosSemidef) (hinv : G * Ginv = 1) {q : n} {wHat : n → ℝ} (hwHat_q : wHat q = 0) :
    w q ^ 2 / Ginv q q ≤ (wHat - w) ⬝ᵥ (G *ᵥ (wHat - w)) := by
  have hG_symm : G.IsSymm := by
    ext i j
    simpa using congr_fun (congr_fun hG_psd.isHermitian i) j
  have hq_pos : 0 < Ginv q q := pos_inv_diag_of_posSemidef_mul_eq_one hG_psd hinv q
  set wStar := sparseGPTGreedyVec w Ginv q
  set δ := wHat - wStar
  have hq_ne : Ginv q q ≠ 0 := hq_pos.ne'
  have hδq : δ q = 0 := by
    simp [δ, wStar, hwHat_q, sparseGPTGreedyVec_apply_self w q hq_ne]
  have hG_Ginv_e : G *ᵥ (Ginv *ᵥ Pi.single q 1) = Pi.single q 1 := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hdiff : wHat - w = δ - (w q / Ginv q q) • (Ginv *ᵥ Pi.single q 1) := by
    ext i
    simp [δ, wStar, sparseGPTGreedyVec]
    ring
  have hcross1 : δ ⬝ᵥ (G *ᵥ (Ginv *ᵥ Pi.single q 1)) = 0 := by
    rw [hG_Ginv_e]
    simp [dotProduct, Pi.single_apply, hδq]
  have hcross2 : (Ginv *ᵥ Pi.single q 1) ⬝ᵥ (G *ᵥ δ) = 0 := by
    have hsym : (Ginv *ᵥ Pi.single q 1) ⬝ᵥ (G *ᵥ δ) = δ ⬝ᵥ (G *ᵥ (Ginv *ᵥ Pi.single q 1)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm.eq, dotProduct_comm]
    rw [hsym, hcross1]
  have hquad_e : (Ginv *ᵥ Pi.single q 1) ⬝ᵥ (G *ᵥ (Ginv *ᵥ Pi.single q 1)) = Ginv q q := by
    rw [hG_Ginv_e]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdecomp :
      (wHat - w) ⬝ᵥ (G *ᵥ (wHat - w)) =
        δ ⬝ᵥ (G *ᵥ δ) + w q ^ 2 / Ginv q q := by
    rw [hdiff, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      sub_dotProduct, smul_dotProduct, dotProduct_smul, sub_dotProduct, smul_dotProduct,
      hcross1, hcross2, hquad_e]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hδ_psd : 0 ≤ δ ⬝ᵥ (G *ᵥ δ) := by
    have h := hG_psd.re_dotProduct_nonneg δ
    simpa using h
  linarith

/-- Squared $\ell_2$ norm of `vᵀ X` equals the Gram quadratic form `v ⬝ᵥ ((X * Xᵀ) *ᵥ v)`. -/
theorem dotProduct_mul_transpose_mulVec (v : n → ℝ) (X : Matrix n p ℝ) :
    ∑ b : p, (∑ j : n, v j * X j b) ^ 2 = v ⬝ᵥ ((X * Xᵀ) *ᵥ v) := by
  have hG : rowHessian (fun _ ↦ (1 : ℝ)) X = X * Xᵀ := by
    ext i j
    simp [rowHessian_apply, Matrix.mul_apply]
  simpa [hG] using (dotProduct_rowHessian_mulVec (fun _ ↦ (1 : ℝ)) v X).symm

/-- **SparseGPT single-weight optimality directly on the calibration matrix `X`.** Given a right
inverse `Ginv` of `X * Xᵀ`, `sparseGPTGreedyVec w Ginv q` attains
`‖(w* - w)ᵀ X‖_2^2 = w q ^ 2 / Ginv q q`, which is minimal over all `wHat` with `wHat q = 0`. -/
theorem sparseGPT_single_weight_optimal_X [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ)
    {Ginv : Matrix n n ℝ} (hinv : (X * Xᵀ) * Ginv = 1) {q : n} {wHat : n → ℝ}
    (hwHat_q : wHat q = 0) :
    (∑ b : p, (∑ j : n, (sparseGPTGreedyVec w Ginv q j - w j) * X j b) ^ 2 =
        w q ^ 2 / Ginv q q) ∧
      w q ^ 2 / Ginv q q ≤ ∑ b : p, (∑ j : n, (wHat j - w j) * X j b) ^ 2 := by
  have hG : rowHessian (fun _ ↦ (1 : ℝ)) X = X * Xᵀ := by
    ext i j
    simp [rowHessian_apply, Matrix.mul_apply]
  have hG_symm : (X * Xᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG_psd : (X * Xᵀ).PosSemidef := by
    rw [← hG]
    exact rowHessian_posSemidef (fun _ ↦ (1 : ℝ)) X
  have hq_pos : 0 < Ginv q q := pos_inv_diag_of_posSemidef_mul_eq_one hG_psd hinv q
  refine ⟨?_, ?_⟩
  · simpa [Pi.sub_apply] using
      (dotProduct_mul_transpose_mulVec (sparseGPTGreedyVec w Ginv q - w) X).trans
        (sparseGPTGreedyVec_error w hG_symm hinv hq_pos.ne')
  · simpa [Pi.sub_apply] using
      (dotProduct_mul_transpose_mulVec (wHat - w) X) ▸
        (sparseGPT_single_weight_optimal w hG_psd hinv hwHat_q)

/-- Wanda saliency score `S_{i,j} = |W_{i,j}| * √(∑ b, X_{j,b}^2)`. -/
noncomputable def wandaSaliency (W : Matrix m n ℝ) (X : Matrix n p ℝ) (i : m) (j : n) : ℝ :=
  |W i j| * Real.sqrt (∑ b : p, X j b ^ 2)

/-- Single-weight pruning loss when setting entry `(i, q)` to zero (without updating remaining
weights) equals `wandaSaliency W X i q ^ 2 = W i q ^ 2 * (X * Xᵀ) q q`. -/
theorem wanda_single_weight_eq [DecidableEq n] (W : Matrix m n ℝ) (X : Matrix n p ℝ)
    (i : m) (q : n) :
    rowPruningLoss (W i) (fun j ↦ if j = q then 0 else 1) X =
      wandaSaliency W X i q ^ 2 := by
  unfold rowPruningLoss wandaSaliency
  have hterm : ∀ b : p, (∑ j : n, (1 - (if j = q then (0 : ℝ) else 1)) * W i j * X j b) =
      W i q * X q b := by
    intro b
    rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))
  simp_rw [hterm]
  rw [mul_pow, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun b _ ↦ sq_nonneg _)]
  simp only [mul_pow, ← Finset.mul_sum]

/-- RIA rescaled weight matrix `W'_{i,j} = W_{i,j} * (1 / ∑ l |W_{i,l}| + 1 / ∑ k |W_{k,j}|)`. -/
noncomputable def riaRescaledWeight [Fintype m] (W : Matrix m n ℝ) (i : m) (j : n) : ℝ :=
  W i j * ((∑ l : n, |W i l|)⁻¹ + (∑ k : m, |W k j|)⁻¹)

/-- RIA saliency score
`S^{RIA}_{i,j} = |W_{i,j}| * (1 / ∑ l |W_{i,l}| + 1 / ∑ k |W_{k,j}|) * ‖X_{j,:}‖_2`. -/
noncomputable def riaSaliency [Fintype m] (W : Matrix m n ℝ) (X : Matrix n p ℝ)
    (i : m) (j : n) : ℝ :=
  |W i j| * ((∑ l : n, |W i l|)⁻¹ + (∑ k : m, |W k j|)⁻¹) * Real.sqrt (∑ b : p, X j b ^ 2)

/-- Applying Wanda saliency to the RIA-rescaled weight matrix `riaRescaledWeight W` recovers
`riaSaliency W X` identically. -/
theorem ria_eq_wanda_rescaled [Fintype m] (W : Matrix m n ℝ) (X : Matrix n p ℝ) (i : m) (j : n) :
    wandaSaliency (riaRescaledWeight W) X i j = riaSaliency W X i j := by
  unfold wandaSaliency riaRescaledWeight riaSaliency
  have hnonneg : 0 ≤ (∑ l : n, |W i l|)⁻¹ + (∑ k : m, |W k j|)⁻¹ := by
    positivity
  rw [abs_mul, abs_of_nonneg hnonneg]

end GreedyBaselines

end Papers.arxiv_2510_13713
