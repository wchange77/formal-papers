module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Rout, "Fast, Convex and
   Conditioned Network for Multi-Fidelity Vectors and Stiff Univariate Differential Equations",
   arXiv:2508.05921 (v1), https://arxiv.org/abs/2508.05921. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2508_05921.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Instances.Matrix

/-!
# ELM and PI-ELM Loss Convexity, Fréchet Derivatives, and Moore–Penrose Optimality

This module formalizes the convexity theory and least-squares training optimality of Extreme
Learning Machines (ELMs), Shifted Gaussian Encoded ELMs, and Physics-Informed Extreme Learning
Machines (PI-ELMs) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.05921».elmSquaredLoss`, `Papers.«arxiv-2508.05921».elmSquaredLossGrad`,
  `Papers.«arxiv-2508.05921».elmHessianMatrix`,
  `Papers.«arxiv-2508.05921».hasFDerivAt_elmSquaredLoss`,
  `Papers.«arxiv-2508.05921».hasFDerivAt_fderiv_elmSquaredLoss`,
  `Papers.«arxiv-2508.05921».posSemidef_elmHessianMatrix`,
  `Papers.«arxiv-2508.05921».convexOn_elmSquaredLoss`: exact quadratic expansion, first and second
  Fréchet derivatives, positive semidefiniteness of $\mathcal{H} = 2 A A^T$, and convexity of the
  squared Frobenius ELM loss.
- `Papers.«arxiv-2508.05921».elmUnsquaredLoss`,
  `Papers.«arxiv-2508.05921».convexOn_elmUnsquaredLoss`,
  `Papers.«arxiv-2508.05921».not_exists_affine_exp`,
  `Papers.«arxiv-2508.05921».not_differentiableAt_elmUnsquaredLoss_zero`,
  `Papers.«arxiv-2508.05921».fderiv_elmUnsquaredLoss_two_ne_grad`,
  `Papers.«arxiv-2508.05921».fderiv_elmUnsquaredLoss_two_ne_fderiv_grad`,
  `Papers.«arxiv-2508.05921».fderiv_fderiv_elmUnsquaredLoss_two_ne_hessian`,
  `Papers.«arxiv-2508.05921».not_forall_differentiableAt_elmUnsquaredLoss`,
  `Papers.«arxiv-2508.05921».not_forall_fderiv_elmUnsquaredLoss_eq_grad`,
  `Papers.«arxiv-2508.05921».not_forall_fderiv_fderiv_elmUnsquaredLoss_eq_hessian`,
  `Papers.«arxiv-2508.05921».exists_elmLossCalculus_nonvacuous_witness`: convexity of the
  unsquared Frobenius norm ELM loss together with genuine 2-node nonlinear exponential ELM
  counterexamples, universal disproofs, and standing-hypothesis witness for Eqs. (14)–(16).
- `Papers.«arxiv-2508.05921».encodedElmSquaredLoss`,
  `Papers.«arxiv-2508.05921».encodedElmUnsquaredLoss`,
  `Papers.«arxiv-2508.05921».convexOn_encodedElmSquaredLoss`,
  `Papers.«arxiv-2508.05921».convexOn_encodedElmUnsquaredLoss`,
  `Papers.«arxiv-2508.05921».convexOn_comp_elmBatchPredict`,
  `Papers.«arxiv-2508.05921».convexOn_comp_encodedElmBatchPredict`,
  `Papers.«arxiv-2508.05921».convexOn_comp_elmEval`,
  `Papers.«arxiv-2508.05921».convexOn_comp_encodedElmEval`,
  `Papers.«arxiv-2508.05921».convexOn_elmSpectralLoss`: loss convexity for Hadamard-encoded and
  Shifted Gaussian Encoded ELMs, convex loss composition, and spectral operator-norm ELM loss.
- `Papers.«arxiv-2508.05921».isMinOn_sq_euclideanNorm_pielmTrainWeights`,
  `Papers.«arxiv-2508.05921».isMinOn_sq_euclideanNorm_iff`,
  `Papers.«arxiv-2508.05921».isMinOn_sq_euclideanNorm_iff_normalEq`,
  `Papers.«arxiv-2508.05921».norm_pielmTrainWeights_le_of_isMinOn`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_eq_sq_euclideanNorm_of_map_sum`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_eq_sq_euclideanNorm_on_submodule`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_eq_sq_euclideanNorm`,
  `Papers.«arxiv-2508.05921».convexOn_pielmCompositeLoss`,
  `Papers.«arxiv-2508.05921».isMinOn_pielmCompositeLoss_pielmTrainWeights`,
  `Papers.«arxiv-2508.05921».pielmTrainWeights_eq_inv_mulVec_of_mulVec_injective`,
  `Papers.«arxiv-2508.05921».existsUnique_isMinOn_sq_euclideanNorm_of_mulVec_injective`,
  `Papers.«arxiv-2508.05921».mulVec_pielmTrainWeights_eq_of_isUnit`: Moore–Penrose least-squares
  optimality, normal equations, minimum-norm uniqueness, and PI-ELM collocation reductions.

## Source correspondence

- `arXiv:2508.05921v1`, Section 3 (`\label{th: elmconvexity}`), Section 4 (`\label{encoded_ELM}`),
  Appendix A (`\label{pf: elmconvexity}`, Eqs. (13)–(18)), and Appendix B (`\label{algo_pielm}`,
  `\label{eq:PIELM_Inversion}`, Eqs. (24)–(29)).

## Formalization Notes

- In `arXiv:2508.05921v1`, Appendix A (`arxiv.tex:412, 417, 422`), Eq. (14) writes the unsquared
  norm $\mathcal{L}(\beta) = \|Y - \beta \phi(W x + b)\|_2$, whereas Eqs. (15)–(16) state the
  gradient $2(Y - \beta A)(-A)^T$ and Hessian $2 A A^T$ of the squared Frobenius loss
  $\|Y - \beta \phi(W x + b)\|_F^2$. Both losses are proved convex here, alongside universal
  disproofs and a standing-hypothesis witness for Eqs. (14)–(16). See
  `Papers/arxiv-2508.05921/README.md`.
-/

public section

namespace Papers.arxiv_2508_05921

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

/-! ### Frobenius Norm, Trace, and Continuous Linear Coordinate Helpers -/

private lemma frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  have hsum_eq :
      (∑ i : m, ∑ j : n, ‖M i j‖ ^ (2 : ℝ)) = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Matrix.frobenius_norm_def, hsum_eq, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]

private lemma trace_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (M * Mᵀ).trace = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma sum_mul_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (∑ i : m, ∑ k : n, A i k * B i k) = (A * Bᵀ).trace := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private def entryCLM {m n : Type*} (i : m) (k : n) : Matrix m n ℝ →L[ℝ] ℝ where
  toFun M := M i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i k

@[simp]
private lemma entryCLM_apply {m n : Type*} (i : m) (k : n) (M : Matrix m n ℝ) :
    entryCLM i k M = M i k := rfl

private def ofMatrixCLM {m n : Type*} : Matrix m n ℝ →L[ℝ] (m → n → ℝ) where
  toFun M i j := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j

@[simp]
private lemma ofMatrixCLM_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    ofMatrixCLM M i j = M i j := rfl

private def frobeniusInnerCLM {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  ∑ i : m, ∑ k : n, G i k • entryCLM i k

@[simp]
private lemma frobeniusInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G Δ : Matrix m n ℝ) :
    frobeniusInnerCLM G Δ = ∑ i : m, ∑ k : n, G i k * Δ i k := by
  simp [frobeniusInnerCLM]

/-! ### ELM Squared and Unsquared Frobenius Batch Losses, Gradient, Hessian, and Convexity -/

/-- Squared Frobenius batch loss $\sum_{i, j} (Y_{i, j} - (\beta \phi(W X + b))_{i, j})^2$ of a
single-layer Extreme Learning Machine as a function of the output weight matrix $\beta$. -/
def elmSquaredLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) : ℝ :=
  ∑ i : Fin C₂, ∑ j : Fin n, (Y i j - elmBatchPredict φ W b X β i j) ^ 2

lemma elmSquaredLoss_def (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLoss φ W b X Y β =
      ∑ i : Fin C₂, ∑ j : Fin n, (Y i j - elmBatchPredict φ W b X β i j) ^ 2 := by rfl

/-- Nonnegativity of `elmSquaredLoss`. -/
theorem elmSquaredLoss_nonneg (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    0 ≤ elmSquaredLoss φ W b X Y β :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Representation of `elmSquaredLoss` as the squared Frobenius norm
$\|Y - \beta \phi(W X + b)\|_F^2$. -/
theorem elmSquaredLoss_eq_frobenius_norm_sq (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLoss φ W b X Y β = ‖Y - elmBatchPredict φ W b X β‖ ^ 2 := by
  rw [frobenius_norm_sq_eq]
  rfl

/-- Gradient matrix $2(Y - \beta \phi(W X + b))(-\phi(W X + b))^T$ of the squared Frobenius ELM
loss with respect to $\beta$. -/
def elmSquaredLossGrad (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) : Matrix (Fin C₂) (Fin L) ℝ :=
  (2 : ℝ) • ((Y - elmBatchPredict φ W b X β) * (-elmBatchActivation φ W b X)ᵀ)

lemma elmSquaredLossGrad_def (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLossGrad φ W b X Y β =
      (2 : ℝ) • ((Y - elmBatchPredict φ W b X β) * (-elmBatchActivation φ W b X)ᵀ) := by rfl

/-- Algebraic simplification of `elmSquaredLossGrad` to $-2 (Y - \beta A) A^T$. -/
theorem elmSquaredLossGrad_eq_neg_two_smul (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLossGrad φ W b X Y β =
      (-2 : ℝ) • ((Y - β * elmBatchActivation φ W b X) * (elmBatchActivation φ W b X)ᵀ) := by
  ext i k
  simp [elmSquaredLossGrad_def, elmBatchPredict_def, Matrix.mul_apply]

/-- Constant Hessian matrix $\mathcal{H} = 2 \phi(W X + b) \phi(W X + b)^T$ in
$\mathbb{R}^{L \times L}$ associated with the squared Frobenius ELM loss. -/
def elmHessianMatrix (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  (2 : ℝ) • (elmBatchActivation φ W b X * (elmBatchActivation φ W b X)ᵀ)

lemma elmHessianMatrix_def (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) :
    elmHessianMatrix φ W b X =
      (2 : ℝ) • (elmBatchActivation φ W b X * (elmBatchActivation φ W b X)ᵀ) := by rfl

/-- Positive semidefiniteness of `elmHessianMatrix` ($\mathcal{H} = 2 A A^T \ge 0$). -/
theorem posSemidef_elmHessianMatrix (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) :
    (elmHessianMatrix φ W b X).PosSemidef := by
  rw [elmHessianMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num : (0 : ℝ) ≤ 2)

/-- Nonnegativity of the quadratic Hessian trace $\mathrm{tr}(\Delta \mathcal{H} \Delta^T) \ge 0$
for every perturbation $\Delta \in \mathbb{R}^{C_2 \times L}$. -/
theorem trace_mul_elmHessianMatrix_mul_transpose_nonneg (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Δ : Matrix (Fin C₂) (Fin L) ℝ) :
    0 ≤ (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ((posSemidef_elmHessianMatrix φ W b X).mul_mul_conjTranspose_same Δ).trace_nonneg

/-- Exact second-order quadratic expansion of `elmSquaredLoss` around any output weight matrix
$\beta$ along perturbation $\Delta$. -/
theorem elmSquaredLoss_add (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β Δ : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLoss φ W b X Y (β + Δ) =
      elmSquaredLoss φ W b X Y β +
        (∑ i : Fin C₂, ∑ k : Fin L,
          ((-2 : ℝ) • ((Y - β * elmBatchActivation φ W b X) *
            (elmBatchActivation φ W b X)ᵀ)) i k * Δ i k) +
        (Δ * (elmBatchActivation φ W b X * (elmBatchActivation φ W b X)ᵀ) * Δᵀ).trace := by
  set A := elmBatchActivation φ W b X
  set R := Y - elmBatchPredict φ W b X β
  have hexp :
      elmSquaredLoss φ W b X Y (β + Δ) =
        (∑ i : Fin C₂, ∑ j : Fin n, (R i j) ^ 2) +
          (∑ i : Fin C₂, ∑ j : Fin n, (-2 * R i j) * (Δ * A) i j) +
          (∑ i : Fin C₂, ∑ j : Fin n, ((Δ * A) i j) ^ 2) := by
    simp_rw [elmSquaredLoss_def, elmBatchPredict_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [R, A, elmBatchPredict_def, Matrix.sub_apply, Matrix.add_apply]
    ring
  have hlin :
      (∑ i : Fin C₂, ∑ j : Fin n, (-2 * R i j) * (Δ * A) i j) =
        ∑ i : Fin C₂, ∑ k : Fin L, ((-2 : ℝ) • ((Y - β * A) * Aᵀ)) i k * Δ i k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ j : Fin n, (-2 * R i j) * (Δ * A) i j
        = ∑ j : Fin n, ∑ k : Fin L, (-2 * R i j * A k j) * Δ i k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin L, (∑ j : Fin n, -2 * R i j * A k j) * Δ i k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k : Fin L, ((-2 : ℝ) • ((Y - β * A) * Aᵀ)) i k * Δ i k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          simp only [R, A, elmBatchPredict_def, Matrix.smul_apply, Matrix.mul_apply,
            Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad :
      (∑ i : Fin C₂, ∑ j : Fin n, ((Δ * A) i j) ^ 2) = (Δ * (A * Aᵀ) * Δᵀ).trace := by
    rw [← trace_mul_transpose_self (Δ * A), Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Δ A Aᵀ]
  rw [hexp, hlin, hquad]
  rfl

/-- Exact quadratic expansion of `elmSquaredLoss` in terms of `elmSquaredLossGrad` and
`elmHessianMatrix`. -/
theorem elmSquaredLoss_add_hessian (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β Δ : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLoss φ W b X Y (β + Δ) =
      elmSquaredLoss φ W b X Y β +
        (∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * Δ i k) +
        (1 / 2 : ℝ) * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by
  rw [elmSquaredLoss_add, ← elmSquaredLossGrad_eq_neg_two_smul]
  congr 1
  simp [elmHessianMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- Continuous linear Fréchet derivative functional
$\Delta \mapsto \sum_{i, k} (\nabla \mathcal{L}(\beta))_{i, k} \Delta_{i, k}$ of `elmSquaredLoss`.
-/
def elmSquaredLossFDeriv (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) : Matrix (Fin C₂) (Fin L) ℝ →L[ℝ] ℝ :=
  frobeniusInnerCLM (elmSquaredLossGrad φ W b X Y β)

@[simp, grind =]
lemma elmSquaredLossFDeriv_apply (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β Δ : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLossFDeriv φ W b X Y β Δ =
      ∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * Δ i k :=
  frobeniusInnerCLM_apply _ _

/-- Fréchet derivative of `elmSquaredLoss` at $\beta$, matching the matrix gradient
$\nabla \mathcal{L}(\beta) = 2(Y - \beta \phi(W X + b))(-\phi(W X + b))^T$. -/
theorem hasFDerivAt_elmSquaredLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    HasFDerivAt (elmSquaredLoss φ W b X Y) (elmSquaredLossFDeriv φ W b X Y β) β := by
  set A := elmBatchActivation φ W b X
  let rawLoss : (Fin C₂ → Fin L → ℝ) → ℝ := fun B ↦ elmSquaredLoss φ W b X Y (Matrix.of B)
  let rawFDeriv : (Fin C₂ → Fin L → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin C₂ ↦ Fin L → ℝ) i))
  have hraw : HasFDerivAt rawLoss rawFDeriv (ofMatrixCLM β) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set K : ℝ := ∑ _i : Fin C₂, ∑ j : Fin n, (∑ k : Fin L, |A k j|) ^ 2
    have hKnonneg : 0 ≤ K :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdenom : 0 < K + 1 := by linarith
    filter_upwards [Metric.ball_mem_nhds (0 : Fin C₂ → Fin L → ℝ) (div_pos hc hdenom)] with Δ hΔ
    rw [Metric.mem_ball, dist_zero_right] at hΔ
    have hof : Matrix.of (ofMatrixCLM β + Δ) = β + Matrix.of Δ := by
      ext i k
      rfl
    have hraw_app : rawFDeriv Δ = elmSquaredLossFDeriv φ W b X Y β (Matrix.of Δ) := by
      simp [rawFDeriv]
    have htr :
        (∑ i : Fin C₂, ∑ j : Fin n, ((Matrix.of Δ * A) i j) ^ 2) =
          (Matrix.of Δ * (A * Aᵀ) * (Matrix.of Δ)ᵀ).trace := by
      rw [← trace_mul_transpose_self (Matrix.of Δ * A), Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Matrix.of Δ) A Aᵀ]
    have hrem :
        rawLoss (ofMatrixCLM β + Δ) - rawLoss (ofMatrixCLM β) - rawFDeriv Δ =
          ∑ i : Fin C₂, ∑ j : Fin n, ((Matrix.of Δ * A) i j) ^ 2 := by
      change elmSquaredLoss φ W b X Y (Matrix.of (ofMatrixCLM β + Δ)) -
          elmSquaredLoss φ W b X Y β - rawFDeriv Δ = _
      rw [hof, hraw_app, elmSquaredLoss_add, elmSquaredLossFDeriv_apply,
        elmSquaredLossGrad_eq_neg_two_smul, htr]
      ring
    have hsum_nonneg : 0 ≤ ∑ i : Fin C₂, ∑ j : Fin n, ((Matrix.of Δ * A) i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hrem, Real.norm_of_nonneg hsum_nonneg]
    have hbound :
        (∑ i : Fin C₂, ∑ j : Fin n, ((Matrix.of Δ * A) i j) ^ 2) ≤ K * ‖Δ‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hentry : |(Matrix.of Δ * A) i j| ≤ (∑ k : Fin L, |A k j|) * ‖Δ‖ := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        calc |∑ k : Fin L, Δ i k * A k j|
            ≤ ∑ k : Fin L, |Δ i k * A k j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin L, |A k j| * |Δ i k| := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, mul_comm]
          _ ≤ ∑ k : Fin L, |A k j| * ‖Δ‖ := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |Δ i k| = ‖Δ i k‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖Δ i‖ := norm_le_pi_norm (Δ i) k
                _ ≤ ‖Δ‖ := norm_le_pi_norm Δ i
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hentry 2
      rwa [sq_abs, mul_pow] at hsq
    have hle1 : K * ‖Δ‖ ≤ (K + 1) * ‖Δ‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hle2 : (K + 1) * ‖Δ‖ ≤ c := by
      have hlt := (lt_div_iff₀ hdenom).mp hΔ
      linarith
    calc ∑ i : Fin C₂, ∑ j : Fin n, ((Matrix.of Δ * A) i j) ^ 2
        ≤ K * ‖Δ‖ ^ 2 := hbound
      _ = (K * ‖Δ‖) * ‖Δ‖ := by ring
      _ ≤ c * ‖Δ‖ := mul_le_mul_of_nonneg_right (hle1.trans hle2) (norm_nonneg _)
  have htvs1 := hraw.isLittleOTVS.comp_tendsto (ofMatrixCLM.continuous.tendsto β)
  have htvs2 :
      (fun β' ↦ elmSquaredLoss φ W b X Y β' - elmSquaredLoss φ W b X Y β -
          elmSquaredLossFDeriv φ W b X Y β (β' - β)) =o[ℝ; 𝓝 β]
        (fun β' ↦ ofMatrixCLM (β' - β)) := by
    refine htvs1.congr' (Filter.Eventually.of_forall fun β' ↦ ?_)
      (Filter.Eventually.of_forall fun β' ↦ (map_sub ofMatrixCLM β' β).symm)
    have hdf :
        rawFDeriv (ofMatrixCLM β' - ofMatrixCLM β) =
          elmSquaredLossFDeriv φ W b X Y β (β' - β) := by
      simp [rawFDeriv]
    dsimp only [Function.comp_def]
    rw [hdf]
    rfl
  exact HasFDerivAt.of_isLittleOTVS (htvs2.trans_isBigOTVS ofMatrixCLM.isBigOTVS_fun_comp)

@[simp, grind =]
theorem fderiv_elmSquaredLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    fderiv ℝ (elmSquaredLoss φ W b X Y) β = elmSquaredLossFDeriv φ W b X Y β :=
  (hasFDerivAt_elmSquaredLoss φ W b X Y β).fderiv

/-- Continuous bilinear second-derivative operator
$(\Delta_1, \Delta_2) \mapsto \mathrm{tr}(\Delta_1 \mathcal{H} \Delta_2^T)$ of `elmSquaredLoss`. -/
noncomputable def elmSquaredLossHessianCLM (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) :
    Matrix (Fin C₂) (Fin L) ℝ →L[ℝ] (Matrix (Fin C₂) (Fin L) ℝ →L[ℝ] ℝ) :=
  ∑ i : Fin C₂, ∑ k : Fin L, ∑ l : Fin L,
    elmHessianMatrix φ W b X l k • ((entryCLM i l).smulRight (entryCLM i k))

@[simp, grind =]
lemma elmSquaredLossHessianCLM_apply (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLossHessianCLM φ W b X Δ₁ Δ₂ =
      (Δ₁ * elmHessianMatrix φ W b X * Δ₂ᵀ).trace := by
  rw [← sum_mul_eq_trace_mul_transpose]
  simp only [elmSquaredLossHessianCLM, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, entryCLM_apply,
    smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring

private lemma elmSquaredLossGrad_sub (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β₁ β₂ : Matrix (Fin C₂) (Fin L) ℝ) :
    elmSquaredLossGrad φ W b X Y β₁ - elmSquaredLossGrad φ W b X Y β₂ =
      (β₁ - β₂) * elmHessianMatrix φ W b X := by
  set A := elmBatchActivation φ W b X
  rw [elmSquaredLossGrad_eq_neg_two_smul, elmSquaredLossGrad_eq_neg_two_smul, elmHessianMatrix_def,
    ← smul_sub, ← Matrix.sub_mul]
  have hsub : (Y - β₁ * A) - (Y - β₂ * A) = -((β₁ - β₂) * A) := by
    rw [Matrix.sub_mul]
    abel
  rw [hsub, Matrix.neg_mul, smul_neg, neg_smul, neg_neg, Matrix.mul_assoc, Matrix.mul_smul]

/-- Second Fréchet derivative of `elmSquaredLoss` at $\beta$, evaluating along
$(\Delta_1, \Delta_2)$ to $\mathrm{tr}(\Delta_1 \mathcal{H} \Delta_2^T)$. -/
theorem hasFDerivAt_fderiv_elmSquaredLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    HasFDerivAt (fderiv ℝ (elmSquaredLoss φ W b X Y)) (elmSquaredLossHessianCLM φ W b X) β := by
  refine HasFDerivAtFilter.of_isLittleOTVS <|
    (Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ) (F := Matrix (Fin C₂) (Fin L) ℝ) _ _).congr_left
      fun p ↦ ?_
  ext Δ₂
  simp only [fderiv_elmSquaredLoss, sub_apply, zero_apply, elmSquaredLossFDeriv_apply,
    elmSquaredLossHessianCLM_apply, Pi.zero_apply]
  rw [← sum_mul_eq_trace_mul_transpose, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hgrad := congr_fun (congr_fun (elmSquaredLossGrad_sub φ W b X Y p.1 p.2) i) k
  simp only [Matrix.sub_apply] at hgrad
  rw [← sub_mul, hgrad, sub_self]

@[simp, grind =]
theorem fderiv_fderiv_elmSquaredLoss_apply (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β Δ₁ Δ₂ : Matrix (Fin C₂) (Fin L) ℝ) :
    fderiv ℝ (fderiv ℝ (elmSquaredLoss φ W b X Y)) β Δ₁ Δ₂ =
      (Δ₁ * elmHessianMatrix φ W b X * Δ₂ᵀ).trace := by
  rw [(hasFDerivAt_fderiv_elmSquaredLoss φ W b X Y β).fderiv, elmSquaredLossHessianCLM_apply]

private def replicateRowFinOneCLM {L : ℕ} :
    (Fin L → ℝ) →L[ℝ] Matrix (Fin 1) (Fin L) ℝ where
  toFun := Matrix.replicateRow (Fin 1)
  map_add' := Matrix.replicateRow_add
  map_smul' c v := by simp [Matrix.replicateRow_smul]
  cont := Continuous.matrix_replicateRow continuous_id

/-- Single-output ($C_2 = 1$) second Fréchet derivative quadratic form of `elmSquaredLoss`,
evaluating to $v^T \mathcal{H} v \ge 0$. -/
theorem fderiv_fderiv_elmSquaredLoss_replicateRow_self (φ : ℝ → ℝ) {C₁ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin 1) (Fin n) ℝ)
    (β v : Fin L → ℝ) :
    fderiv ℝ (fderiv ℝ (fun u : Fin L → ℝ ↦
        elmSquaredLoss φ W b X Y (Matrix.replicateRow (Fin 1) u))) β v v =
      v ⬝ᵥ (elmHessianMatrix φ W b X *ᵥ v) ∧
      0 ≤ v ⬝ᵥ (elmHessianMatrix φ W b X *ᵥ v) := by
  have h1 :
      ∀ u : Fin L → ℝ,
        HasFDerivAt
          (fun w : Fin L → ℝ ↦ elmSquaredLoss φ W b X Y (Matrix.replicateRow (Fin 1) w))
          ((elmSquaredLossFDeriv φ W b X Y (replicateRowFinOneCLM u)).comp replicateRowFinOneCLM)
          u := fun u ↦
    (hasFDerivAt_elmSquaredLoss φ W b X Y (replicateRowFinOneCLM u)).comp u
      replicateRowFinOneCLM.hasFDerivAt
  have hf1 :
      fderiv ℝ (fun w : Fin L → ℝ ↦ elmSquaredLoss φ W b X Y (Matrix.replicateRow (Fin 1) w)) =
        fun u ↦ (elmSquaredLossFDeriv φ W b X Y (replicateRowFinOneCLM u)).comp
          replicateRowFinOneCLM := by
    ext u w
    rw [(h1 u).fderiv]
  let rowHessianCLM : (Fin L → ℝ) →L[ℝ] ((Fin L → ℝ) →L[ℝ] ℝ) :=
    ∑ k : Fin L, ∑ l : Fin L, elmHessianMatrix φ W b X l k •
      ((ContinuousLinearMap.proj (R := ℝ) l).smulRight (ContinuousLinearMap.proj (R := ℝ) k))
  have h2 :
      HasFDerivAt
        (fun u ↦ (elmSquaredLossFDeriv φ W b X Y (replicateRowFinOneCLM u)).comp
          replicateRowFinOneCLM)
        rowHessianCLM β := by
    refine HasFDerivAtFilter.of_isLittleOTVS <|
      (Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ) (F := Fin L → ℝ) _ _).congr_left fun p ↦ ?_
    ext w
    simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply,
      elmSquaredLossFDeriv_apply, Fin.sum_univ_one, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.sub_apply, Pi.zero_apply, smul_eq_mul, rowHessianCLM]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    have hgrad :=
      congr_fun (congr_fun
        (elmSquaredLossGrad_sub φ W b X Y (replicateRowFinOneCLM p.1)
          (replicateRowFinOneCLM p.2)) 0) k
    simp only [replicateRowFinOneCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply, Matrix.replicateRow_apply] at hgrad ⊢
    rw [← sub_mul, hgrad, Finset.sum_mul]
    have hcomm :
        (∑ l : Fin L, (p.1 l - p.2 l) * elmHessianMatrix φ W b X l k * w k) =
          ∑ l : Fin L, elmHessianMatrix φ W b X l k * ((p.1 l - p.2 l) * w k) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm, sub_self]
  have hsymm : (elmHessianMatrix φ W b X)ᵀ = elmHessianMatrix φ W b X :=
    (posSemidef_elmHessianMatrix φ W b X).isHermitian.eq
  refine ⟨?_, ?_⟩
  · rw [hf1, h2.fderiv]
    simp only [rowHessianCLM, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hkl : elmHessianMatrix φ W b X l k = elmHessianMatrix φ W b X k l := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm k) l
    rw [hkl]
    ring
  · simpa using (posSemidef_elmHessianMatrix φ W b X).dotProduct_mulVec_nonneg v

/-- Convexity of the squared Frobenius ELM loss `elmSquaredLoss` with respect to the trainable
output weights $\beta$, proved via positive semidefiniteness of $\mathcal{H} = 2 A A^T$. -/
theorem convexOn_elmSquaredLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (elmSquaredLoss φ W b X Y) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a c ha hc hac ↦ ?_⟩
  set β := a • β₁ + c • β₂
  set Δ := β₁ - β₂
  have hβ₁ : β₁ = β + c • Δ := by
    calc β₁ = (a + c) • β₁ := by rw [hac, one_smul]
      _ = a • β₁ + c • β₂ + c • (β₁ - β₂) := by
          rw [add_smul, smul_sub]
          abel
  have hβ₂ : β₂ = β + (-a) • Δ := by
    calc β₂ = (a + c) • β₂ := by rw [hac, one_smul]
      _ = a • β₁ + c • β₂ + (-a) • (β₁ - β₂) := by
          rw [add_smul, neg_smul, smul_sub]
          abel
  have hpsd : 0 ≤ (Δ * elmHessianMatrix φ W b X * Δᵀ).trace :=
    trace_mul_elmHessianMatrix_mul_transpose_nonneg φ W b X Δ
  have hdiff :
      a * elmSquaredLoss φ W b X Y (β + c • Δ) +
        c * elmSquaredLoss φ W b X Y (β + (-a) • Δ) -
        elmSquaredLoss φ W b X Y β =
        (1 / 2 : ℝ) * (a * c * (a + c)) * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by
    rw [elmSquaredLoss_add_hessian φ W b X Y β (c • Δ),
      elmSquaredLoss_add_hessian φ W b X Y β ((-a) • Δ)]
    have hlin_c :
        (∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * (c • Δ) i k) =
          c * ∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * Δ i k := by
      simp_rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
    have hlin_a :
        (∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * ((-a) • Δ) i k) =
          (-a) * ∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * Δ i k := by
      simp_rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ (-a), ← Finset.mul_sum]
    have htr_c :
        ((c • Δ) * elmHessianMatrix φ W b X * (c • Δ)ᵀ).trace =
          c ^ 2 * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by
      simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, sq,
        mul_assoc]
    have htr_a :
        (((-a) • Δ) * elmHessianMatrix φ W b X * ((-a) • Δ)ᵀ).trace =
          a ^ 2 * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by
      simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, sq,
        mul_assoc]
    rw [hlin_c, hlin_a, htr_c, htr_a]
    calc a * (elmSquaredLoss φ W b X Y β +
            c * (∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * Δ i k) +
            (1 / 2 : ℝ) * (c ^ 2 * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace)) +
          c * (elmSquaredLoss φ W b X Y β +
            (-a) * (∑ i : Fin C₂, ∑ k : Fin L, elmSquaredLossGrad φ W b X Y β i k * Δ i k) +
            (1 / 2 : ℝ) * (a ^ 2 * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace)) -
          elmSquaredLoss φ W b X Y β
        = (a + c - 1) * elmSquaredLoss φ W b X Y β +
            (1 / 2 : ℝ) * (a * c * (a + c)) * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by ring
      _ = (1 / 2 : ℝ) * (a * c * (a + c)) * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by
          rw [hac, sub_self, zero_mul, zero_add]
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * (a * c * (a + c)) * (Δ * elmHessianMatrix φ W b X * Δᵀ).trace := by
    rw [hac, mul_one]
    positivity
  rw [hβ₁, hβ₂, smul_eq_mul, smul_eq_mul]
  linarith

/-- Unsquared Frobenius norm batch loss $\|Y - \beta \phi(W X + b)\|_F$ of a single-layer Extreme
Learning Machine. -/
noncomputable def elmUnsquaredLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) : ℝ :=
  ‖Y - elmBatchPredict φ W b X β‖

lemma elmUnsquaredLoss_def (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmUnsquaredLoss φ W b X Y β = ‖Y - elmBatchPredict φ W b X β‖ := by rfl

/-- Bridge between `elmUnsquaredLoss` and the square root of `elmSquaredLoss`. -/
theorem elmUnsquaredLoss_eq_sqrt (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin L) ℝ) :
    elmUnsquaredLoss φ W b X Y β = Real.sqrt (elmSquaredLoss φ W b X Y β) := by
  rw [elmSquaredLoss_eq_frobenius_norm_sq, Real.sqrt_sq (norm_nonneg _), elmUnsquaredLoss_def]

/-- Convexity of the unsquared Frobenius norm ELM loss `elmUnsquaredLoss` with respect to $\beta$.
-/
theorem convexOn_elmUnsquaredLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (elmUnsquaredLoss φ W b X Y) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a c ha hc hac ↦ ?_⟩
  rw [elmUnsquaredLoss_def, elmUnsquaredLoss_def, elmUnsquaredLoss_def]
  have haff :
      Y - elmBatchPredict φ W b X (a • β₁ + c • β₂) =
        a • (Y - elmBatchPredict φ W b X β₁) + c • (Y - elmBatchPredict φ W b X β₂) := by
    calc Y - elmBatchPredict φ W b X (a • β₁ + c • β₂)
        = (a + c) • Y - (a • elmBatchPredict φ W b X β₁ + c • elmBatchPredict φ W b X β₂) := by
          rw [hac, one_smul, elmBatchPredict_add, elmBatchPredict_smul, elmBatchPredict_smul]
      _ = a • (Y - elmBatchPredict φ W b X β₁) + c • (Y - elmBatchPredict φ W b X β₂) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [haff, smul_eq_mul, smul_eq_mul]
  calc ‖a • (Y - elmBatchPredict φ W b X β₁) + c • (Y - elmBatchPredict φ W b X β₂)‖
      ≤ ‖a • (Y - elmBatchPredict φ W b X β₁)‖ + ‖c • (Y - elmBatchPredict φ W b X β₂)‖ :=
        norm_add_le _ _
    _ = a * ‖Y - elmBatchPredict φ W b X β₁‖ + c * ‖Y - elmBatchPredict φ W b X β₂‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hc]

/-! ### Genuine Nonlinear 2-Node Counterexample for Unsquared vs. Squared Loss Calculus -/

/-- The exponential activation $\phi = \exp$ is genuinely nonlinear (not affine on $\mathbb{R}$). -/
theorem not_exists_affine_exp : ¬ ∃ a c : ℝ, ∀ x : ℝ, Real.exp x = a * x + c := by
  rintro ⟨a, c, h⟩
  have h0 : (1 : ℝ) = c := by simpa using h 0
  have h1 : Real.exp 1 = a + c := by simpa using h 1
  have hm1 : Real.exp (-1) = -a + c := by simpa using h (-1)
  have hsum : Real.exp 1 + Real.exp (-1) = 2 := by linarith
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    simp
  have hcalc : (Real.exp 1 - 1) ^ 2 =
      Real.exp 1 * (Real.exp 1 + Real.exp (-1) - 2) + (1 - Real.exp 1 * Real.exp (-1)) := by ring
  rw [hsum, hprod] at hcalc
  norm_num at hcalc
  have heq1 : Real.exp 1 = 1 := sub_eq_zero.mp hcalc
  exact one_ne_zero (Real.exp_injective (heq1.trans Real.exp_zero.symm))

private lemma elmBatchActivation_exp_twoNode :
    elmBatchActivation Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
      (Matrix.of ![![(1 : ℝ)]]) = Matrix.of ![![1], ![1]] := by
  ext k j
  fin_cases k <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma elmUnsquaredLoss_exp_twoNode_eq_abs (β : Matrix (Fin 1) (Fin 2) ℝ) :
    elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
      (Matrix.of ![![(1 : ℝ)]]) (0 : Matrix (Fin 1) (Fin 1) ℝ) β = |β 0 0 + β 0 1| := by
  rw [elmUnsquaredLoss_eq_sqrt, elmSquaredLoss_def, elmBatchPredict_def,
    elmBatchActivation_exp_twoNode]
  have hpred : (β * Matrix.of ![![(1 : ℝ)], ![1]]) 0 0 = β 0 0 + β 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hpred]
  simp only [Matrix.zero_apply, zero_sub, neg_sq]
  exact Real.sqrt_sq_eq_abs (β 0 0 + β 0 1)

/-- On the 2-node nonlinear exponential ELM instance ($C_1 = 1$, $L = 2$, $C_2 = 1$, $n = 1$) with
$W = [[1], [2]]$, $b = (-1, -2)$, $X = [[1]]$, $Y = 0$, and $\phi = \exp$, the activation matrix
$A = [[1], [1]]$ is nonzero while `elmUnsquaredLoss` fails to be differentiable at $\beta = 0$. -/
theorem not_differentiableAt_elmUnsquaredLoss_zero :
    elmBatchActivation Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
      (Matrix.of ![![(1 : ℝ)]]) ≠ 0 ∧
      ¬ DifferentiableAt ℝ
        (elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
          (Matrix.of ![![(1 : ℝ)]]) (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 := by
  refine ⟨?_, ?_⟩
  · rw [elmBatchActivation_exp_twoNode]
    intro hA
    have h00 := congr_fun (congr_fun hA 0) 0
    simp at h00
  · intro hdiff
    let f := elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
      (Matrix.of ![![(1 : ℝ)]]) (0 : Matrix (Fin 1) (Fin 1) ℝ)
    let emb : ℝ →L[ℝ] Matrix (Fin 1) (Fin 2) ℝ :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Matrix.of ![![(1 : ℝ), 0]])
    have hemb0 : emb 0 = 0 := map_zero emb
    have hcomp : HasFDerivAt (f ∘ emb) ((fderiv ℝ f (emb 0)).comp emb) 0 := by
      have hf : HasFDerivAt f (fderiv ℝ f (emb 0)) (emb 0) := by
        simpa [hemb0] using hdiff.hasFDerivAt
      exact hf.comp 0 emb.hasFDerivAt
    have habs : f ∘ emb = fun t : ℝ ↦ |t| := by
      ext t
      simp [f, emb, elmUnsquaredLoss_exp_twoNode_eq_abs]
    rw [habs, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hcomp
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hcomp (by norm_num : (0 : ℝ) < 1 / 2))
    set L := (fderiv ℝ f (emb 0)).comp emb
    have hL : ∀ t : ℝ, L t = t * L 1 := fun t ↦ by
      simpa [mul_comm] using L.map_smul t 1
    have hpos := hball (y := δ / 2) (by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      linarith)
    have hneg := hball (y := -(δ / 2)) (by
      rw [dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith)
    simp only [zero_add, abs_zero, sub_zero, Real.norm_eq_abs] at hpos hneg
    rw [hL (δ / 2), abs_of_pos (half_pos hδ)] at hpos
    rw [hL (-(δ / 2)), abs_of_neg (neg_neg_of_pos (half_pos hδ))] at hneg
    obtain ⟨hp1, hp2⟩ := abs_le.mp hpos
    obtain ⟨hn1, hn2⟩ := abs_le.mp hneg
    nlinarith

private lemma hasFDerivAt_elmUnsquaredLoss_exp_of_pos {β : Matrix (Fin 1) (Fin 2) ℝ}
    (hβ : 0 < β 0 0 + β 0 1) :
    HasFDerivAt
      (elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![(1 : ℝ)]]) (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (entryCLM 0 0 + entryCLM 0 1) β := by
  have hopen : IsOpen {γ : Matrix (Fin 1) (Fin 2) ℝ | 0 < γ 0 0 + γ 0 1} :=
    isOpen_lt continuous_const ((continuous_apply_apply 0 0).add (continuous_apply_apply 0 1))
  have heq :
      elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![(1 : ℝ)]]) (0 : Matrix (Fin 1) (Fin 1) ℝ) =ᶠ[𝓝 β]
        (entryCLM 0 0 + entryCLM 0 1 : Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ℝ) := by
    filter_upwards [hopen.mem_nhds hβ] with γ hγ
    rw [elmUnsquaredLoss_exp_twoNode_eq_abs, abs_of_pos hγ, add_apply,
      entryCLM_apply, entryCLM_apply]
  exact (entryCLM (m := Fin 1) (n := Fin 2) 0 0 + entryCLM 0 1).hasFDerivAt.congr_of_eventuallyEq
    heq

/-- At $\beta_0 = [1, 1]$ on the 2-node nonlinear exponential ELM instance, `elmUnsquaredLoss` is
differentiable, and its first Fréchet derivative along $[1, 0]$ equals $1 \neq 4$, differing from
`elmSquaredLossGrad`. -/
theorem fderiv_elmUnsquaredLoss_two_ne_grad :
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let b₀ : Fin 2 → ℝ := ![-1, -2]
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let β₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let E₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    DifferentiableAt ℝ (elmUnsquaredLoss Real.exp W₀ b₀ X₀ Y₀) β₀ ∧
      fderiv ℝ (elmUnsquaredLoss Real.exp W₀ b₀ X₀ Y₀) β₀ E₁ = 1 ∧
      elmSquaredLossGrad Real.exp W₀ b₀ X₀ Y₀ β₀ 0 0 = 4 ∧
      fderiv ℝ (elmUnsquaredLoss Real.exp W₀ b₀ X₀ Y₀) β₀ E₁ ≠
        elmSquaredLossGrad Real.exp W₀ b₀ X₀ Y₀ β₀ 0 0 := by
  dsimp only
  have hf := hasFDerivAt_elmUnsquaredLoss_exp_of_pos
    (β := Matrix.of ![![(1 : ℝ), 1]]) (by norm_num)
  have hval :
      fderiv ℝ (elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![1]]) 0)
        (Matrix.of ![![1, 1]]) (Matrix.of ![![1, 0]]) = 1 := by
    rw [hf.fderiv, add_apply, entryCLM_apply, entryCLM_apply]
    norm_num
  have hgrad :
      elmSquaredLossGrad Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![1]]) 0 (Matrix.of ![![1, 1]]) 0 0 = 4 := by
    rw [elmSquaredLossGrad_def, elmBatchPredict_def, elmBatchActivation_exp_twoNode,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.neg_apply]
    simp
    norm_num
  refine ⟨hf.differentiableAt, hval, hgrad, ?_⟩
  rw [hval, hgrad]
  norm_num

/-- Directional Fréchet derivative comparison at $\beta_0 = [1, 1]$ along $E_1 = [1, 0]$ on the
2-node nonlinear exponential ELM instance: the directional Fréchet derivative of
`elmUnsquaredLoss` equals $1$, whereas `elmSquaredLossFDeriv` evaluates to $4$. -/
theorem fderiv_elmUnsquaredLoss_two_ne_fderiv_grad :
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let b₀ : Fin 2 → ℝ := ![-1, -2]
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]; let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let β₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let E₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    fderiv ℝ (elmUnsquaredLoss Real.exp W₀ b₀ X₀ Y₀) β₀ E₁ = 1 ∧
      elmSquaredLossFDeriv Real.exp W₀ b₀ X₀ Y₀ β₀ E₁ = 4 ∧
      fderiv ℝ (elmUnsquaredLoss Real.exp W₀ b₀ X₀ Y₀) β₀ E₁ ≠
        elmSquaredLossFDeriv Real.exp W₀ b₀ X₀ Y₀ β₀ E₁ := by
  dsimp only
  obtain ⟨_, hval, hgrad, _⟩ := fderiv_elmUnsquaredLoss_two_ne_grad
  have hfderiv :
      elmSquaredLossFDeriv Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![1]]) 0 (Matrix.of ![![1, 1]]) (Matrix.of ![![1, 0]]) = 4 := by
    rw [elmSquaredLossFDeriv_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hgrad]
    norm_num
  refine ⟨hval, hfderiv, ?_⟩
  rw [hval, hfderiv]
  norm_num

/-- Second-derivative mismatch at $\beta_0 = [1, 1]$ on the 2-node nonlinear exponential ELM
instance: the second Fréchet derivative of `elmUnsquaredLoss` vanishes, whereas `elmHessianMatrix`
evaluates to $2$. -/
theorem fderiv_fderiv_elmUnsquaredLoss_two_ne_hessian :
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let b₀ : Fin 2 → ℝ := ![-1, -2]
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let β₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let E₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    fderiv ℝ (fderiv ℝ (elmUnsquaredLoss Real.exp W₀ b₀ X₀ Y₀)) β₀ E₁ E₁ = 0 ∧
      elmHessianMatrix Real.exp W₀ b₀ X₀ 0 0 = 2 ∧
      fderiv ℝ (fderiv ℝ (elmUnsquaredLoss Real.exp W₀ b₀ X₀ Y₀)) β₀ E₁ E₁ ≠
        elmHessianMatrix Real.exp W₀ b₀ X₀ 0 0 := by
  dsimp only
  have hopen : IsOpen {γ : Matrix (Fin 1) (Fin 2) ℝ | 0 < γ 0 0 + γ 0 1} :=
    isOpen_lt continuous_const ((continuous_apply_apply 0 0).add (continuous_apply_apply 0 1))
  have hconst :
      fderiv ℝ (elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![1]]) 0) =ᶠ[𝓝 (Matrix.of ![![(1 : ℝ), 1]])]
        fun _ ↦ (entryCLM 0 0 + entryCLM 0 1 : Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ℝ) := by
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 + 1)] with β hβ
    exact (hasFDerivAt_elmUnsquaredLoss_exp_of_pos hβ).fderiv
  have hf2 :
      HasFDerivAt
        (fderiv ℝ (elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
          (Matrix.of ![![1]]) 0))
        (0 : Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] (Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ℝ))
        (Matrix.of ![![(1 : ℝ), 1]]) :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq hconst
  have hval2 :
      fderiv ℝ (fderiv ℝ (elmUnsquaredLoss Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![1]]) 0)) (Matrix.of ![![1, 1]])
        (Matrix.of ![![1, 0]]) (Matrix.of ![![1, 0]]) = 0 := by
    rw [hf2.fderiv]
    rfl
  have hhess :
      elmHessianMatrix Real.exp (Matrix.of ![![(1 : ℝ)], ![2]]) ![-1, -2]
        (Matrix.of ![![1]]) 0 0 = 2 := by
    rw [elmHessianMatrix_def, elmBatchActivation_exp_twoNode, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
    norm_num
  refine ⟨hval2, hhess, ?_⟩
  rw [hval2, hhess]
  norm_num

private lemma single_zero_zero_eq :
    Matrix.single (0 : Fin 1) (0 : Fin 2) (1 : ℝ) = Matrix.of ![![1, 0]] := by
  ext i j
  fin_cases i
  fin_cases j <;> simp

/-- Universal disproof of differentiability for the unsquared Frobenius loss in Eq. (14)
(`arxiv.tex:412`), even under smooth nonlinear activation and nonzero hidden activation $A \neq 0$.
-/
theorem not_forall_differentiableAt_elmUnsquaredLoss :
    ¬ ∀ (C₁ C₂ L n : ℕ) (φ : ℝ → ℝ),
        ContDiff ℝ 2 φ → (¬ ∃ a c : ℝ, ∀ x, φ x = a * x + c) →
        ∀ (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
          (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ),
          elmBatchActivation φ W b X ≠ 0 →
          ∀ β : Matrix (Fin C₂) (Fin L) ℝ,
            DifferentiableAt ℝ (elmUnsquaredLoss φ W b X Y) β := fun h ↦
  not_differentiableAt_elmUnsquaredLoss_zero.2 <|
    h 1 1 2 1 Real.exp Real.contDiff_exp not_exists_affine_exp
      (Matrix.of ![![1], ![2]]) ![-1, -2] (Matrix.of ![![1]]) 0
      not_differentiableAt_elmUnsquaredLoss_zero.1 0

/-- Universal disproof of the gradient formula in Eq. (15) (`arxiv.tex:417`) for the
unsquared Frobenius loss `elmUnsquaredLoss`, even at points of differentiability. -/
theorem not_forall_fderiv_elmUnsquaredLoss_eq_grad :
    ¬ ∀ (C₁ C₂ L n : ℕ) (φ : ℝ → ℝ),
        ContDiff ℝ 2 φ →
        ∀ (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
          (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
          (β : Matrix (Fin C₂) (Fin L) ℝ),
          DifferentiableAt ℝ (elmUnsquaredLoss φ W b X Y) β →
          ∀ (i : Fin C₂) (k : Fin L),
            fderiv ℝ (elmUnsquaredLoss φ W b X Y) β (Matrix.single i k 1) =
              elmSquaredLossGrad φ W b X Y β i k := by
  intro h
  obtain ⟨hd, _, _, hne⟩ := fderiv_elmUnsquaredLoss_two_ne_grad
  have heq := h 1 1 2 1 Real.exp Real.contDiff_exp (Matrix.of ![![1], ![2]]) ![-1, -2]
    (Matrix.of ![![1]]) 0 (Matrix.of ![![1, 1]]) hd 0 0
  rw [single_zero_zero_eq] at heq
  exact hne heq

/-- Universal disproof of the Hessian formula in Eq. (16) (`arxiv.tex:422`) for the
unsquared Frobenius loss `elmUnsquaredLoss`. -/
theorem not_forall_fderiv_fderiv_elmUnsquaredLoss_eq_hessian :
    ¬ ∀ (C₁ C₂ L n : ℕ) (φ : ℝ → ℝ),
        ContDiff ℝ 2 φ →
        ∀ (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
          (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
          (β : Matrix (Fin C₂) (Fin L) ℝ) (i : Fin C₂) (k : Fin L),
          fderiv ℝ (fderiv ℝ (elmUnsquaredLoss φ W b X Y)) β
              (Matrix.single i k 1) (Matrix.single i k 1) =
            elmHessianMatrix φ W b X k k := by
  intro h
  obtain ⟨_, _, hne⟩ := fderiv_fderiv_elmUnsquaredLoss_two_ne_hessian
  have heq := h 1 1 2 1 Real.exp Real.contDiff_exp (Matrix.of ![![1], ![2]]) ![-1, -2]
    (Matrix.of ![![1]]) 0 (Matrix.of ![![1, 1]]) 0 0
  rw [single_zero_zero_eq] at heq
  exact hne heq

/-- Standing-hypothesis non-vacuity witness for Appendix A (`arxiv.tex:404-437`) on $C_1 = 1$,
$C_2 = 1$, $L = 2 > 0$, $n = 1 > 0$, smooth nonlinear $\phi = \exp$, and $A \neq 0$. -/
theorem exists_elmLossCalculus_nonvacuous_witness :
    ∃ (C₁ C₂ L n : ℕ) (φ : ℝ → ℝ) (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
      (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ)
      (β₀ : Matrix (Fin C₂) (Fin L) ℝ) (i : Fin C₂) (k : Fin L),
      C₁ = 1 ∧ C₂ = 1 ∧ L = 2 ∧ n = 1 ∧ 0 < L ∧ 0 < n ∧
        ContDiff ℝ ⊤ φ ∧ (¬ ∃ a c : ℝ, ∀ x, φ x = a * x + c) ∧
        elmBatchActivation φ W b X ≠ 0 ∧
        ConvexOn ℝ Set.univ (elmSquaredLoss φ W b X Y) ∧
        ConvexOn ℝ Set.univ (elmUnsquaredLoss φ W b X Y) ∧
        (∀ β, HasFDerivAt (elmSquaredLoss φ W b X Y) (elmSquaredLossFDeriv φ W b X Y β) β) ∧
        (∀ β, HasFDerivAt (fderiv ℝ (elmSquaredLoss φ W b X Y))
          (elmSquaredLossHessianCLM φ W b X) β) ∧
        (elmHessianMatrix φ W b X).PosSemidef ∧
        ¬ DifferentiableAt ℝ (elmUnsquaredLoss φ W b X Y) 0 ∧
        fderiv ℝ (elmUnsquaredLoss φ W b X Y) β₀ (Matrix.single i k 1) ≠
          elmSquaredLossGrad φ W b X Y β₀ i k ∧
        fderiv ℝ (fderiv ℝ (elmUnsquaredLoss φ W b X Y)) β₀
            (Matrix.single i k 1) (Matrix.single i k 1) ≠
          elmHessianMatrix φ W b X k k := by
  refine ⟨1, 1, 2, 1, Real.exp, Matrix.of ![![1], ![2]], ![-1, -2], Matrix.of ![![1]], 0,
    Matrix.of ![![1, 1]], 0, 0, rfl, rfl, rfl, rfl, by norm_num, by norm_num, Real.contDiff_exp,
    not_exists_affine_exp, not_differentiableAt_elmUnsquaredLoss_zero.1,
    convexOn_elmSquaredLoss _ _ _ _ _, convexOn_elmUnsquaredLoss _ _ _ _ _,
    hasFDerivAt_elmSquaredLoss _ _ _ _ _, hasFDerivAt_fderiv_elmSquaredLoss _ _ _ _ _,
    posSemidef_elmHessianMatrix _ _ _ _, not_differentiableAt_elmUnsquaredLoss_zero.2, ?_, ?_⟩
  · simpa [single_zero_zero_eq] using fderiv_elmUnsquaredLoss_two_ne_grad.2.2.2
  · simpa [single_zero_zero_eq] using fderiv_fderiv_elmUnsquaredLoss_two_ne_hessian.2.2

/-! ### Loss Convexity Preservation for Encoded and Shifted Gaussian Encoded ELMs -/

/-- Squared Frobenius batch loss $\sum_{i, j} (Y_{i, j} - (\beta \phi((W X) \odot E + b))_{i, j})^2$
for a Hadamard-encoded Extreme Learning Machine. -/
def encodedElmSquaredLoss (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin C₂, ∑ j : Fin n, (Y i j - encodedElmBatchPredict φ W b E X β i j) ^ 2

lemma encodedElmSquaredLoss_def (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin M) ℝ) :
    encodedElmSquaredLoss φ W b E X Y β =
      ∑ i : Fin C₂, ∑ j : Fin n, (Y i j - encodedElmBatchPredict φ W b E X β i j) ^ 2 := by rfl

/-- Frobenius-norm representation of `encodedElmSquaredLoss`. -/
theorem encodedElmSquaredLoss_eq_frobenius_norm_sq (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin M) ℝ) :
    encodedElmSquaredLoss φ W b E X Y β = ‖Y - encodedElmBatchPredict φ W b E X β‖ ^ 2 := by
  rw [frobenius_norm_sq_eq]
  rfl

/-- Unsquared Frobenius norm batch loss $\|Y - \beta \phi((W X) \odot E + b)\|_F$ for a
Hadamard-encoded Extreme Learning Machine. -/
noncomputable def encodedElmUnsquaredLoss (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin M) ℝ) : ℝ :=
  ‖Y - encodedElmBatchPredict φ W b E X β‖

lemma encodedElmUnsquaredLoss_def (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin M) ℝ) :
    encodedElmUnsquaredLoss φ W b E X Y β = ‖Y - encodedElmBatchPredict φ W b E X β‖ := by rfl

/-- Bridge between `encodedElmUnsquaredLoss` and the square root of `encodedElmSquaredLoss`. -/
theorem encodedElmUnsquaredLoss_eq_sqrt (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) (β : Matrix (Fin C₂) (Fin M) ℝ) :
    encodedElmUnsquaredLoss φ W b E X Y β = Real.sqrt (encodedElmSquaredLoss φ W b E X Y β) := by
  rw [encodedElmSquaredLoss_eq_frobenius_norm_sq, Real.sqrt_sq (norm_nonneg _),
    encodedElmUnsquaredLoss_def]

private lemma encodedElmBatchPredict_eq_elmBatchPredict (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (β : Matrix (Fin C₂) (Fin M) ℝ) :
    encodedElmBatchPredict φ W b E X β =
      elmBatchPredict id (encodedElmBatchActivation φ W b E X) 0
        (1 : Matrix (Fin n) (Fin n) ℝ) β := by
  rw [encodedElmBatchPredict_def, elmBatchPredict_def]
  congr 1
  ext i j
  simp

/-- Convexity of `encodedElmSquaredLoss` in the output weight matrix $\beta$, including the
Shifted Gaussian Encoded ELM architecture. -/
theorem convexOn_encodedElmSquaredLoss (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (encodedElmSquaredLoss φ W b E X Y) := by
  have heq :
      encodedElmSquaredLoss φ W b E X Y =
        elmSquaredLoss id (encodedElmBatchActivation φ W b E X) 0
          (1 : Matrix (Fin n) (Fin n) ℝ) Y := by
    ext β
    simp_rw [encodedElmSquaredLoss_def, elmSquaredLoss_def,
      encodedElmBatchPredict_eq_elmBatchPredict]
  rw [heq]
  exact convexOn_elmSquaredLoss _ _ _ _ _

/-- Convexity of `encodedElmUnsquaredLoss` in the output weight matrix $\beta$, including the
Shifted Gaussian Encoded ELM architecture. -/
theorem convexOn_encodedElmUnsquaredLoss (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (Y : Matrix (Fin C₂) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (encodedElmUnsquaredLoss φ W b E X Y) := by
  have heq :
      encodedElmUnsquaredLoss φ W b E X Y =
        elmUnsquaredLoss id (encodedElmBatchActivation φ W b E X) 0
          (1 : Matrix (Fin n) (Fin n) ℝ) Y := by
    ext β
    simp_rw [encodedElmUnsquaredLoss_def, elmUnsquaredLoss_def,
      encodedElmBatchPredict_eq_elmBatchPredict]
  rw [heq]
  exact convexOn_elmUnsquaredLoss _ _ _ _ _

/-- Convexity of any convex matrix loss `loss` composed with the linear ELM batch predictor
`elmBatchPredict φ W b X`. -/
theorem convexOn_comp_elmBatchPredict (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ)
    (loss : Matrix (Fin C₂) (Fin n) ℝ → ℝ) (hloss : ConvexOn ℝ Set.univ loss) :
    ConvexOn ℝ Set.univ
      (fun β : Matrix (Fin C₂) (Fin L) ℝ ↦ loss (elmBatchPredict φ W b X β)) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a c ha hc hac ↦ ?_⟩
  dsimp only
  rw [elmBatchPredict_add, elmBatchPredict_smul, elmBatchPredict_smul]
  exact hloss.2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac

/-- Convexity of any convex matrix loss `loss` composed with the Hadamard-encoded ELM batch
predictor `encodedElmBatchPredict φ W b E X`, including the Shifted Gaussian Encoded ELM
architecture. -/
theorem convexOn_comp_encodedElmBatchPredict (φ : ℝ → ℝ) {C₁ C₂ M n : ℕ}
    (W : Matrix (Fin M) (Fin C₁) ℝ) (b : Fin M → ℝ)
    (E : Matrix (Fin M) (Fin n) ℝ) (X : Matrix (Fin C₁) (Fin n) ℝ)
    (loss : Matrix (Fin C₂) (Fin n) ℝ → ℝ) (hloss : ConvexOn ℝ Set.univ loss) :
    ConvexOn ℝ Set.univ
      (fun β : Matrix (Fin C₂) (Fin M) ℝ ↦ loss (encodedElmBatchPredict φ W b E X β)) := by
  simp_rw [encodedElmBatchPredict_eq_elmBatchPredict]
  exact convexOn_comp_elmBatchPredict id (encodedElmBatchActivation φ W b E X) 0
    (1 : Matrix (Fin n) (Fin n) ℝ) loss hloss

/-- Convexity of any convex functional `loss` on `(Fin d → ℝ) → ℝ` composed with the
single-output ELM predictor `elmEval φ layer`. -/
theorem convexOn_comp_elmEval (φ : ℝ → ℝ) {d L : ℕ} (layer : NeuralNetwork.AffineLayer d L)
    (loss : ((Fin d → ℝ) → ℝ) → ℝ) (hloss : ConvexOn ℝ Set.univ loss) :
    ConvexOn ℝ Set.univ (fun β : Fin L → ℝ ↦ loss (elmEval φ layer β)) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a c ha hc hac ↦ ?_⟩
  have haff :
      elmEval φ layer (a • β₁ + c • β₂) =
        a • elmEval φ layer β₁ + c • elmEval φ layer β₂ := by
    ext x
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only
  rw [haff]
  exact hloss.2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac

/-- Convexity of any convex functional `loss` on `(Fin m → ℝ) → ℝ` composed with the
Hadamard-encoded single-output ELM predictor `encodedElmEval φ layer enc`. -/
theorem convexOn_comp_encodedElmEval (φ : ℝ → ℝ) {m M : ℕ}
    (layer : NeuralNetwork.AffineLayer m M) (enc : (Fin m → ℝ) → (Fin M → ℝ))
    (loss : ((Fin m → ℝ) → ℝ) → ℝ) (hloss : ConvexOn ℝ Set.univ loss) :
    ConvexOn ℝ Set.univ (fun β : Fin M → ℝ ↦ loss (encodedElmEval φ layer enc β)) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a c ha hc hac ↦ ?_⟩
  have haff :
      encodedElmEval φ layer enc (a • β₁ + c • β₂) =
        a • encodedElmEval φ layer enc β₁ + c • encodedElmEval φ layer enc β₂ := by
    ext x
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only
  rw [haff]
  exact hloss.2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac

/-- Convexity of the spectral (operator $2$-norm) ELM loss
$\beta \mapsto \|Y - \beta \phi(W X + b)\|_2$ with respect to the output weights $\beta$. -/
theorem convexOn_elmSpectralLoss (φ : ℝ → ℝ) {C₁ C₂ L n : ℕ}
    (W : Matrix (Fin L) (Fin C₁) ℝ) (b : Fin L → ℝ)
    (X : Matrix (Fin C₁) (Fin n) ℝ) (Y : Matrix (Fin C₂) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (fun β : Matrix (Fin C₂) (Fin L) ℝ ↦
      ‖(Y - elmBatchPredict φ W b X β).toEuclideanLin.toContinuousLinearMap‖) := by
  have hloss :
      ConvexOn ℝ Set.univ
        (fun Z : Matrix (Fin C₂) (Fin n) ℝ ↦
          ‖(Y - Z).toEuclideanLin.toContinuousLinearMap‖) := by
    refine ⟨convex_univ, fun Z₁ _ Z₂ _ a c ha hc hac ↦ ?_⟩
    have haff : Y - (a • Z₁ + c • Z₂) = a • (Y - Z₁) + c • (Y - Z₂) := by
      calc Y - (a • Z₁ + c • Z₂)
          = (a + c) • Y - (a • Z₁ + c • Z₂) := by rw [hac, one_smul]
        _ = a • (Y - Z₁) + c • (Y - Z₂) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    dsimp only
    rw [haff, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc ‖a • (Y - Z₁).toEuclideanLin.toContinuousLinearMap +
            c • (Y - Z₂).toEuclideanLin.toContinuousLinearMap‖
        ≤ ‖a • (Y - Z₁).toEuclideanLin.toContinuousLinearMap‖ +
            ‖c • (Y - Z₂).toEuclideanLin.toContinuousLinearMap‖ := norm_add_le _ _
      _ = a * ‖(Y - Z₁).toEuclideanLin.toContinuousLinearMap‖ +
            c * ‖(Y - Z₂).toEuclideanLin.toContinuousLinearMap‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  exact convexOn_comp_elmBatchPredict φ W b X _ hloss

/-! ### Moore–Penrose Pseudoinverse Least-Squares Optimality and PI-ELM Convexity -/

private lemma sq_euclideanNorm_toLp_eq_sum {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ r : ι, (u r) ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u)

private lemma sq_euclideanNorm_toLp_add {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ‖WithLp.toLp 2 (u + v)‖ ^ 2 =
      ‖WithLp.toLp 2 u‖ ^ 2 + 2 * (u ⬝ᵥ v) + ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [sq_euclideanNorm_toLp_eq_sum, sq_euclideanNorm_toLp_eq_sum, sq_euclideanNorm_toLp_eq_sum]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma sq_euclideanNorm_toLp_eq_zero_iff {ι : Type*} [Fintype ι] {u : ι → ℝ} :
    ‖WithLp.toLp 2 u‖ ^ 2 = 0 ↔ u = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ by simpa using congr_arg (WithLp.ofLp) h, fun h ↦ by subst h; rfl⟩

/-- Convexity of the Euclidean least-squares objective $\beta \mapsto \|H \beta - T\|_2^2$. -/
theorem convexOn_sq_euclideanNorm_mulVec_sub {Row : Type*} [Fintype Row] {M : ℕ}
    (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ) :
    ConvexOn ℝ Set.univ (fun β : Fin M → ℝ ↦ ‖WithLp.toLp 2 (H *ᵥ β - T)‖ ^ 2) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a c ha hc hac ↦ ?_⟩
  simp only [sq_euclideanNorm_toLp_eq_sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hlin :
      (H *ᵥ (a • β₁ + c • β₂) - T) r =
        a * (H *ᵥ β₁ - T) r + c * (H *ᵥ β₂ - T) r := by
    calc (H *ᵥ (a • β₁ + c • β₂) - T) r
        = (a • (H *ᵥ β₁) + c • (H *ᵥ β₂) - (a + c) • T) r := by
          rw [hac, one_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = a * (H *ᵥ β₁ - T) r + c * (H *ᵥ β₂ - T) r := by
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
  rw [hlin]
  have hdiff :
      a * ((H *ᵥ β₁ - T) r) ^ 2 + c * ((H *ᵥ β₂ - T) r) ^ 2 -
        (a * (H *ᵥ β₁ - T) r + c * (H *ᵥ β₂ - T) r) ^ 2 =
        a * c * ((H *ᵥ β₁ - T) r - (H *ᵥ β₂ - T) r) ^ 2 := by
    calc a * ((H *ᵥ β₁ - T) r) ^ 2 + c * ((H *ᵥ β₂ - T) r) ^ 2 -
          (a * (H *ᵥ β₁ - T) r + c * (H *ᵥ β₂ - T) r) ^ 2
        = a * (1 - a) * ((H *ᵥ β₁ - T) r) ^ 2 + c * (1 - c) * ((H *ᵥ β₂ - T) r) ^ 2 -
            2 * a * c * (H *ᵥ β₁ - T) r * (H *ᵥ β₂ - T) r := by ring
      _ = a * c * ((H *ᵥ β₁ - T) r - (H *ᵥ β₂ - T) r) ^ 2 := by
          have hc' : 1 - a = c := by linarith
          have ha' : 1 - c = a := by linarith
          rw [hc', ha']
          ring
  have hnonneg : 0 ≤ a * c * ((H *ᵥ β₁ - T) r - (H *ᵥ β₂ - T) r) ^ 2 := by positivity
  linarith

private lemma sq_euclideanNorm_mulVec_sub_decomp {Row : Type*} [Fintype Row] {M : ℕ}
    (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ) (β : Fin M → ℝ) :
    ‖WithLp.toLp 2 (H *ᵥ β - T)‖ ^ 2 =
      ‖WithLp.toLp 2 (H *ᵥ (β - pielmTrainWeights H T))‖ ^ 2 +
        ‖WithLp.toLp 2 (H *ᵥ pielmTrainWeights H T - T)‖ ^ 2 := by
  set β_star := pielmTrainWeights H T
  have hsplit : H *ᵥ β - T = H *ᵥ (β - β_star) + (H *ᵥ β_star - T) := by
    rw [Matrix.mulVec_sub]
    abel
  have hnorm_eq : (Hᵀ * H) *ᵥ β_star = Hᵀ *ᵥ T := by
    simpa [β_star, pielmTrainWeights_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mulVec_pinv H T
  have horth : (H *ᵥ (β - β_star)) ⬝ᵥ (H *ᵥ β_star - T) = 0 := by
    calc (H *ᵥ (β - β_star)) ⬝ᵥ (H *ᵥ β_star - T)
        = ((β - β_star) ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ β_star - T) := by rw [Matrix.vecMul_transpose]
      _ = (β - β_star) ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ β_star - T)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (β - β_star) ⬝ᵥ ((Hᵀ * H) *ᵥ β_star - Hᵀ *ᵥ T) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hnorm_eq, sub_self, dotProduct_zero]
  rw [hsplit, sq_euclideanNorm_toLp_add, horth, mul_zero, add_zero]

/-- Global least-squares optimality of the Moore–Penrose weights
`pielmTrainWeights H T = H.pinv *ᵥ T`. -/
theorem isMinOn_sq_euclideanNorm_pielmTrainWeights {Row : Type*} [Fintype Row] {M : ℕ}
    (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ) :
    IsMinOn (fun β : Fin M → ℝ ↦ ‖WithLp.toLp 2 (H *ᵥ β - T)‖ ^ 2) Set.univ
      (pielmTrainWeights H T) := by
  rw [isMinOn_iff]
  intro β _
  rw [sq_euclideanNorm_mulVec_sub_decomp H T β]
  linarith [sq_nonneg ‖WithLp.toLp 2 (H *ᵥ (β - pielmTrainWeights H T))‖]

/-- Image characterization of global least-squares minimizers: $\beta$ minimizes
$\|H \gamma - T\|_2^2$ on $\mathbb{R}^M$ if and only if $H \beta = H (H^+ T)$. -/
theorem isMinOn_sq_euclideanNorm_iff {Row : Type*} [Fintype Row] {M : ℕ}
    (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ) (β : Fin M → ℝ) :
    IsMinOn (fun γ : Fin M → ℝ ↦ ‖WithLp.toLp 2 (H *ᵥ γ - T)‖ ^ 2) Set.univ β ↔
      H *ᵥ β = H *ᵥ pielmTrainWeights H T := by
  rw [isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun heq γ _ ↦ ?_⟩
  · have hle := hmin (pielmTrainWeights H T) (Set.mem_univ _)
    rw [sq_euclideanNorm_mulVec_sub_decomp H T β] at hle
    have hsq0 : ‖WithLp.toLp 2 (H *ᵥ (β - pielmTrainWeights H T))‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hsub0 : H *ᵥ (β - pielmTrainWeights H T) = 0 :=
      sq_euclideanNorm_toLp_eq_zero_iff.mp hsq0
    rwa [Matrix.mulVec_sub, sub_eq_zero] at hsub0
  · rw [heq]
    exact (isMinOn_iff.mp (isMinOn_sq_euclideanNorm_pielmTrainWeights H T)) γ (Set.mem_univ γ)

/-- Normal-equation characterization of global least-squares minimizers: $\beta$ minimizes
$\|H \gamma - T\|_2^2$ if and only if $(H^T H) \beta = H^T T$. -/
theorem isMinOn_sq_euclideanNorm_iff_normalEq {Row : Type*} [Fintype Row] {M : ℕ}
    (H : Matrix Row (Fin M) ℝ) (T : Row → ℝ) (β : Fin M → ℝ) :
    IsMinOn (fun γ : Fin M → ℝ ↦ ‖WithLp.toLp 2 (H *ᵥ γ - T)‖ ^ 2) Set.univ β ↔
      (Hᵀ * H) *ᵥ β = Hᵀ *ᵥ T := by
  rw [isMinOn_sq_euclideanNorm_iff]
  have hpinv : (Hᵀ * H) *ᵥ pielmTrainWeights H T = Hᵀ *ᵥ T := by
    simpa [pielmTrainWeights_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mulVec_pinv H T
  refine ⟨fun heq ↦ ?_, fun hnorm ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, heq, Matrix.mulVec_mulVec, hpinv]
  · have hdiff : (Hᵀ * H) *ᵥ (β - pielmTrainWeights H T) = 0 := by
      rw [Matrix.mulVec_sub, hnorm, hpinv, sub_self]
    have hdot :
        (H *ᵥ (β - pielmTrainWeights H T)) ⬝ᵥ (H *ᵥ (β - pielmTrainWeights H T)) = 0 := by
      calc (H *ᵥ (β - pielmTrainWeights H T)) ⬝ᵥ (H *ᵥ (β - pielmTrainWeights H T))
          = ((β - pielmTrainWeights H T) ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ (β - pielmTrainWeights H T)) := by
            rw [Matrix.vecMul_transpose]
        _ = (β - pielmTrainWeights H T) ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ (β - pielmTrainWeights H T))) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (β - pielmTrainWeights H T) ⬝ᵥ ((Hᵀ * H) *ᵥ (β - pielmTrainWeights H T)) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hdiff, dotProduct_zero]
    have hsq0 : ‖WithLp.toLp 2 (H *ᵥ (β - pielmTrainWeights H T))‖ ^ 2 = 0 := by
      rw [sq_euclideanNorm_toLp_eq_sum]
      simpa [dotProduct, sq] using hdot
    have hsub0 := sq_euclideanNorm_toLp_eq_zero_iff.mp hsq0
    rwa [Matrix.mulVec_sub, sub_eq_zero] at hsub0

private lemma norm_sq_decomp_of_isMinOn {Row : Type*} [Fintype Row] {M : ℕ}
    {H : Matrix Row (Fin M) ℝ} {T : Row → ℝ} {β : Fin M → ℝ}
    (hmin : IsMinOn (fun γ : Fin M → ℝ ↦ ‖WithLp.toLp 2 (H *ᵥ γ - T)‖ ^ 2) Set.univ β) :
    ‖WithLp.toLp 2 β‖ ^ 2 =
      ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ^ 2 +
        ‖WithLp.toLp 2 (β - pielmTrainWeights H T)‖ ^ 2 := by
  have himg := (isMinOn_sq_euclideanNorm_iff H T β).mp hmin
  set Q := H.pinv * H
  have hQβ : Q *ᵥ β = pielmTrainWeights H T := by
    calc (H.pinv * H) *ᵥ β = H.pinv *ᵥ (H *ᵥ β) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = H.pinv *ᵥ (H *ᵥ (H.pinv *ᵥ T)) := by rw [himg, pielmTrainWeights_def]
      _ = (H.pinv * H * H.pinv) *ᵥ T := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = pielmTrainWeights H T := by rw [Matrix.pinv_mul_self_mul_pinv, pielmTrainWeights_def]
  have hQsymm : Qᵀ = Q := (Matrix.isHermitian_pinv_mul H).eq
  have hQidem : Q * Q = Q := by
    calc (H.pinv * H) * (H.pinv * H) = (H.pinv * H * H.pinv) * H := by
          simp [Matrix.mul_assoc]
      _ = H.pinv * H := by rw [Matrix.pinv_mul_self_mul_pinv]
  set β_star := pielmTrainWeights H T
  have horth : β_star ⬝ᵥ (β - β_star) = 0 := by
    calc β_star ⬝ᵥ (β - β_star)
        = (Q *ᵥ β) ⬝ᵥ (β - Q *ᵥ β) := by rw [hQβ]
      _ = (β ᵥ* Qᵀ) ⬝ᵥ (β - Q *ᵥ β) := by rw [Matrix.vecMul_transpose]
      _ = β ⬝ᵥ (Qᵀ *ᵥ (β - Q *ᵥ β)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = β ⬝ᵥ (Q *ᵥ β - (Q * Q) *ᵥ β) := by
          rw [hQsymm, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hQidem, sub_self, dotProduct_zero]
  have hsplit : β = β_star + (β - β_star) := by abel
  conv_lhs => rw [hsplit]
  rw [sq_euclideanNorm_toLp_add, horth, mul_zero, add_zero]

/-- Unique minimum-Euclidean-norm property of `pielmTrainWeights H T = H.pinv *ᵥ T` among all
global least-squares minimizers of $\|H \gamma - T\|_2^2$. -/
theorem norm_pielmTrainWeights_le_of_isMinOn {Row : Type*} [Fintype Row] {M : ℕ}
    {H : Matrix Row (Fin M) ℝ} {T : Row → ℝ} {β : Fin M → ℝ}
    (hmin : IsMinOn (fun γ : Fin M → ℝ ↦ ‖WithLp.toLp 2 (H *ᵥ γ - T)‖ ^ 2) Set.univ β) :
    ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ≤ ‖WithLp.toLp 2 β‖ ∧
      (‖WithLp.toLp 2 (pielmTrainWeights H T)‖ = ‖WithLp.toLp 2 β‖ ↔
        β = pielmTrainWeights H T) := by
  have hdecomp := norm_sq_decomp_of_isMinOn hmin
  refine ⟨?_, ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖WithLp.toLp 2 (β - pielmTrainWeights H T)‖])
  · refine ⟨fun hnorm ↦ ?_, fun heq ↦ by rw [heq]⟩
    have hsq_eq : ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ^ 2 = ‖WithLp.toLp 2 β‖ ^ 2 := by
      rw [hnorm]
    have hdiff0 : ‖WithLp.toLp 2 (β - pielmTrainWeights H T)‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_euclideanNorm_toLp_eq_zero_iff.mp hdiff0)

/-- Reduction of `pielmCompositeLoss` to the squared Euclidean residual $\|H \beta - T\|_2^2$
for any operator `A_op : (X → ℝ) → X → ℝ` acting linearly on finite linear combinations of `ψ`.
-/
theorem pielmCompositeLoss_eq_sq_euclideanNorm_of_map_sum
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) → (X → ℝ)) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X)
    (hA : ∀ (γ : Fin M → ℝ) (j : ι_f),
      A_op (fun x ↦ ∑ k : Fin M, ψ k x * γ k) (pts_f j) =
        ∑ k : Fin M, A_op (ψ k) (pts_f j) * γ k)
    (β : Fin M → ℝ) :
    pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix ψ A_op obs_x pts_f *ᵥ β -
          pielmTarget obs_u (fun j ↦ g (pts_f j)))‖ ^ 2 := by
  rw [sq_euclideanNorm_toLp_eq_sum, Fintype.sum_sum_type, pielmCompositeLoss_def,
    pielmDataLoss_def, pielmPhysicsLoss_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA β j]
    simp [Matrix.mulVec, dotProduct]

/-- Reduction of `pielmCompositeLoss` to the squared Euclidean residual $\|H \beta - T\|_2^2$
for a linear operator `A_op : V →ₗ[ℝ] (X → ℝ)` defined on a function submodule
`V : Submodule ℝ (X → ℝ)` containing all basis functions `ψ k`. -/
theorem pielmCompositeLoss_eq_sq_euclideanNorm_on_submodule
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (V : Submodule ℝ (X → ℝ)) (ψ : Fin M → X → ℝ) (hψ : ∀ k, ψ k ∈ V)
    (A_op : V →ₗ[ℝ] (X → ℝ)) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) :
    let A_ext : (X → ℝ) → X → ℝ := Function.extend Subtype.val A_op 0
    pielmCompositeLoss ψ (fun u x ↦ A_ext u x - g x) obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix ψ A_ext obs_x pts_f *ᵥ β -
          pielmTarget obs_u (fun j ↦ g (pts_f j)))‖ ^ 2 := by
  dsimp only
  set A_ext : (X → ℝ) → X → ℝ := Function.extend Subtype.val A_op 0
  refine pielmCompositeLoss_eq_sq_euclideanNorm_of_map_sum ψ A_ext g obs_x obs_u pts_f
    (fun γ j ↦ ?_) β
  let v : V := ∑ k : Fin M, γ k • ⟨ψ k, hψ k⟩
  have hv : (v : X → ℝ) = fun x ↦ ∑ k : Fin M, ψ k x * γ k := by
    ext x
    simp [v, Finset.sum_apply, mul_comm]
  have hExt_v : A_ext v = A_op v := Subtype.val_injective.extend_apply A_op 0 v
  have hExt_ψ : ∀ k : Fin M, A_ext (ψ k) = A_op ⟨ψ k, hψ k⟩ := fun k ↦
    Subtype.val_injective.extend_apply A_op 0 ⟨ψ k, hψ k⟩
  rw [← hv, hExt_v]
  simp only [v, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hExt_ψ,
    mul_comm]

/-- Exact reduction of `pielmCompositeLoss` for any linear differential/boundary operator
`A_op : (X → ℝ) →ₗ[ℝ] (X → ℝ)` and right-hand side `g : X → ℝ` to the squared Euclidean residual
$\|H \beta - T\|_2^2$. -/
theorem pielmCompositeLoss_eq_sq_euclideanNorm
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) :
    pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix ψ A_op obs_x pts_f *ᵥ β -
          pielmTarget obs_u (fun j ↦ g (pts_f j)))‖ ^ 2 := by
  refine pielmCompositeLoss_eq_sq_euclideanNorm_of_map_sum ψ A_op g obs_x obs_u pts_f
    (fun γ j ↦ ?_) β
  have hfun : (fun x ↦ ∑ k : Fin M, ψ k x * γ k) = ∑ k : Fin M, γ k • ψ k := by
    ext x
    simp [Finset.sum_apply, mul_comm]
  rw [hfun, map_sum]
  simp [Finset.sum_apply, mul_comm]

/-- Equivalence between zero composite PI-ELM loss and the linear collocation system
$H \beta = T$. -/
theorem pielmCompositeLoss_eq_zero_iff_mulVec_eq
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) (β : Fin M → ℝ) :
    pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f β = 0 ↔
      pielmMatrix ψ A_op obs_x pts_f *ᵥ β = pielmTarget obs_u (fun j ↦ g (pts_f j)) := by
  rw [pielmCompositeLoss_eq_sq_euclideanNorm, sq_euclideanNorm_toLp_eq_zero_iff, sub_eq_zero]

/-- Convexity of the composite PI-ELM loss `pielmCompositeLoss` in $\beta$ for any linear
operator `A_op`. -/
theorem convexOn_pielmCompositeLoss
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) :
    ConvexOn ℝ Set.univ (pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f) := by
  have heq :
      pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix ψ A_op obs_x pts_f *ᵥ β -
            pielmTarget obs_u (fun j ↦ g (pts_f j)))‖ ^ 2 :=
    funext (pielmCompositeLoss_eq_sq_euclideanNorm ψ A_op g obs_x obs_u pts_f)
  rw [heq]
  exact convexOn_sq_euclideanNorm_mulVec_sub _ _

/-- Global optimality and unique minimum-Euclidean-norm property of the Moore–Penrose PI-ELM
weights `pielmTrainWeights (pielmMatrix ψ A_op obs_x pts_f) (pielmTarget obs_u ...)` for
`pielmCompositeLoss`. -/
theorem isMinOn_pielmCompositeLoss_pielmTrainWeights
    {X ι_u ι_f : Type*} [Fintype ι_u] [Fintype ι_f] {M : ℕ}
    (ψ : Fin M → X → ℝ) (A_op : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (g : X → ℝ)
    (obs_x : ι_u → X) (obs_u : ι_u → ℝ) (pts_f : ι_f → X) :
    let H := pielmMatrix ψ A_op obs_x pts_f
    let T := pielmTarget obs_u (fun j ↦ g (pts_f j))
    IsMinOn (pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f) Set.univ
      (pielmTrainWeights H T) ∧
      ∀ β : Fin M → ℝ,
        IsMinOn (pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f) Set.univ β →
          ‖WithLp.toLp 2 (pielmTrainWeights H T)‖ ≤ ‖WithLp.toLp 2 β‖ ∧
            (‖WithLp.toLp 2 (pielmTrainWeights H T)‖ = ‖WithLp.toLp 2 β‖ ↔
              β = pielmTrainWeights H T) := by
  dsimp only
  have heq :
      pielmCompositeLoss ψ (fun u x ↦ A_op u x - g x) obs_x obs_u pts_f =
        fun β ↦ ‖WithLp.toLp 2
          (pielmMatrix ψ A_op obs_x pts_f *ᵥ β -
            pielmTarget obs_u (fun j ↦ g (pts_f j)))‖ ^ 2 :=
    funext (pielmCompositeLoss_eq_sq_euclideanNorm ψ A_op g obs_x obs_u pts_f)
  rw [heq]
  exact ⟨isMinOn_sq_euclideanNorm_pielmTrainWeights _ _, fun _ hmin ↦
    norm_pielmTrainWeights_le_of_isMinOn hmin⟩

/-- Closed-form normal-equations expression $\beta^* = (H^T H)^{-1} H^T T$ for
`pielmTrainWeights` when $H$ has full column rank (`Function.Injective H.mulVec`). -/
theorem pielmTrainWeights_eq_inv_mulVec_of_mulVec_injective {Row : Type*} [Fintype Row] {M : ℕ}
    {H : Matrix Row (Fin M) ℝ} (hH : Function.Injective H.mulVec) (T : Row → ℝ) :
    pielmTrainWeights H T = (Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ T) := by
  rw [pielmTrainWeights_def, Matrix.pinv_eq_of_mulVec_injective hH,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]

/-- Unique global least-squares minimizer existence for $\|H \gamma - T\|_2^2$ when $H$ has full
column rank (`Function.Injective H.mulVec`). -/
theorem existsUnique_isMinOn_sq_euclideanNorm_of_mulVec_injective {Row : Type*} [Fintype Row]
    {M : ℕ} {H : Matrix Row (Fin M) ℝ} (hH : Function.Injective H.mulVec) (T : Row → ℝ) :
    ∃! β : Fin M → ℝ,
      IsMinOn (fun γ : Fin M → ℝ ↦ ‖WithLp.toLp 2 (H *ᵥ γ - T)‖ ^ 2) Set.univ β := by
  refine ⟨pielmTrainWeights H T, isMinOn_sq_euclideanNorm_pielmTrainWeights H T, fun β hβ ↦ ?_⟩
  exact hH ((isMinOn_sq_euclideanNorm_iff H T β).mp hβ)

/-- Exact collocation system solution $H (H^+ T) = T$ when $H$ is square and invertible
(`IsUnit H`). -/
theorem mulVec_pielmTrainWeights_eq_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsUnit H) (T : n → ℝ) :
    H *ᵥ (H.pinv *ᵥ T) = T := by
  rw [hH.pinv_eq_inv, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH), Matrix.one_mulVec]

end Papers.arxiv_2508_05921

end
