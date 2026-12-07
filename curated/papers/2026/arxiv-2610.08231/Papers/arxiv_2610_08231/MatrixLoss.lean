module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neriah Ben David, Ori Meir, Or Ordentlich,
   "OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization",
   arXiv:2610.08231 (v1), https://arxiv.org/abs/2610.08231. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_08231.Defs

import Mathlib.Analysis.Matrix.LDL
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration

/-!
# Matrix-Product Error, RTN Expectations, and SIC Cholesky Analysis (`arXiv:2610.08231v1`)

Exact block-16 matrix-product quantization error identities, probabilistic RTN Frobenius-norm
expectations under the additive FP4 noise model, trace and Cholesky reformulations for successive
interference cancellation (SIC), damped positive-definite Cholesky existence, unconditional
diagonal domination `L^{SIC} ≤ L^{RTN}`, and sharp Gaussian prediction-variance conditioning
theorems from `arXiv:2610.08231v1`.

## Main declarations

- `Papers.arxiv_2610_08231.weightQuantError`, `actQuantError`, `weightBlockError`,
  `actBlockError`, `matmul_quant_error_eq`, `matmul_quant_error_eq_sum_blocks`,
  `matmul_quant_error_w4a16`, `frobenius_norm_matmul_quant_error_sub_le`: smoothed matrix-product
  quantization errors, bilinear decomposition, W4A16 exactness, and Frobenius remainder bound.
- `Papers.arxiv_2610_08231.modelQFP4`, `rtnRandWeightBlock`, `rtnRandActBlock`, `rtnRandWeight`,
  `rtnRandAct`, `integral_frobenius_sq_rtnRandWeightBlock`, `integral_frobenius_sq_rtnRandWeight`,
  `integral_frobenius_sq_rtnRandActBlock`, `integral_frobenius_sq_rtnRandAct`,
  `integral_frobenius_sq_firstOrder_rtn`: additive randomized FP4 noise model and exact Bochner
  expected squared Frobenius norms under zero-mean unit-variance mutually independent noise.
- `Papers.arxiv_2610_08231.frobenius_norm_sq_eq_cholesky_norm_sq`,
  `cholesky_error_norm_sq_eq_target_sub`, `posSemidef_sigmaX`, `dampedSigmaX`, `osfp4Damping`,
  `posDef_dampedSigmaX_osfp4`, `exists_upperTriangular_cholesky`, `choleskyBlockDiag_sq_le`,
  `lossWSIC_le_lossWRTN`, `lossWSIC_XRTN_le_lossWRTN_XRTN`: SIC Cholesky reformulation, damped
  Cholesky existence, and unconditional `L^{SIC} ≤ L^{RTN}` bounds.
- `Papers.arxiv_2610_08231.stdGaussianPiMeasure`, `choleskyGaussianVec`,
  `sq_diag_le_linear_pred_mse_from_lt`, `sq_diag_le_measurable_pred_mse_from_lt`,
  `exists_linear_pred_mse_from_lt_eq_sq_diag`,
  `choleskyCounterexample_refutes_future_conditioning`: sharp Cholesky MMSE conditioning on
  preceding coordinates `{s // s < t}` and genuine 16D Gaussian counterexample to `{s // t < s}`.

## Source correspondence

- `\label{eq:scaledMatsIntro}`–`\label{eq:error1storder}`, `\label{derivation:eq:error1storder}`
  (`OSFP4_Arxiv_main.tex:134-146`, `1104-1163`): `mul_eq_sum_blocks`, `smoothingMatrix_inv`,
  `weightQuantError`, `actQuantError`, `matmul_quant_error_eq`,
  `matmul_quant_error_eq_sum_blocks`, `frobenius_norm_matmul_quant_error_sub_le`.
- `\label{eq:qterrormodel}`,
  `\label{eq:PrdictedLossWRTNXRTN}` (`OSFP4_Arxiv_main.tex:150-203`, `237`, `1167-1220`, `1278`):
  `modelQFP4`, `rtnRandWeightBlock_sub_div`, `rtnRandActBlock_sub_mul`,
  `integral_frobenius_sq_rtnRandWeightBlock`, `integral_frobenius_sq_rtnRandWeight`,
  `integral_frobenius_sq_rtnRandActBlock`, `integral_frobenius_sq_rtnRandAct`,
  `integral_frobenius_sq_firstOrder_rtn`.
- `\label{eq:WMSEloss}`, `\label{eq:optimization-damping}`
  (`OSFP4_Arxiv_main.tex:206-240`, `420-426`, `1223-1281`):
  `frobenius_norm_sq_eq_cholesky_norm_sq`, `cholesky_error_norm_sq_eq_target_sub`,
  `posSemidef_sigmaX`, `osfp4Damping_pos`, `posDef_dampedSigmaX_osfp4`,
  `exists_upperTriangular_cholesky`, `choleskyBlockDiag_sq_le`, `lossWSIC_le_lossWRTN`,
  `lossWSIC_XRTN_le_lossWRTN_XRTN`.

## Formalization Notes

In `OSFP4_Arxiv_main.tex:231` and `:1272`, `U_ℓ(r)² ≤ σ²_{X_ℓ}(r)` holds unconditionally for any
factorization `Uᵀ U = Σ_X` (`choleskyBlockDiag_sq_le`), whereas for upper-triangular `U` the entry
`U(t, t)²` equals the minimum prediction-error variance of coordinate `t` of `X ∼ N(0, Σ_X)` from
preceding coordinates `1 : t - 1` (`sq_diag_le_linear_pred_mse_from_lt`,
`exists_linear_pred_mse_from_lt_eq_sq_diag`) rather than from `t + 1 : n`
(`choleskyCounterexample_refutes_future_conditioning`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_08231

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

attribute [local instance]
  Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace

/-! ### Frobenius norm, block-16 partitioning, smoothing inverse, and MatMul error -/

/-- Squared Frobenius norm of a real matrix as the sum of squared entries. -/
theorem frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

/-- Block-16 inner-dimension decomposition `W X = ∑_{ℓ=1}^L W_ℓ X_ℓ`. -/
theorem mul_eq_sum_blocks {m L k : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (X : Matrix (Fin (16 * L)) (Fin k) ℝ) :
    W * X = ∑ ℓ : Fin L, weightBlock W ℓ * actBlock X ℓ := by
  ext i j
  rw [Matrix.mul_apply, ← (blockEquiv L).sum_comp, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [Matrix.mul_apply]

private theorem smoothingVec_ne_zero {L : ℕ} {α : Fin L → Fin 16 → ℝ}
    (hα : ∀ ℓ r, α ℓ r ≠ 0) (t : Fin (16 * L)) : smoothingVec α t ≠ 0 := by
  obtain ⟨⟨ℓ, r⟩, rfl⟩ := (blockEquiv L).surjective t
  simpa using hα ℓ r

/-- Inverse of the `16 × 16` diagonal smoothing block `A_ℓ` when `∀ r, α_ℓ(r) ≠ 0`. -/
theorem smoothingBlock_inv {αℓ : Fin 16 → ℝ} (hαℓ : ∀ r, αℓ r ≠ 0) :
    (smoothingBlock αℓ)⁻¹ = Matrix.diagonal (fun r ↦ (αℓ r)⁻¹) := by
  rw [smoothingBlock_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin 16) (α := ℝ) with r
  exact mul_inv_cancel₀ (hαℓ r)

/-- Right-inverse identity `A_ℓ A_ℓ⁻¹ = I_{16}` when `∀ r, α_ℓ(r) ≠ 0`. -/
theorem smoothingBlock_mul_inv {αℓ : Fin 16 → ℝ} (hαℓ : ∀ r, αℓ r ≠ 0) :
    smoothingBlock αℓ * (smoothingBlock αℓ)⁻¹ = 1 := by
  rw [smoothingBlock_inv hαℓ, smoothingBlock_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin 16) (α := ℝ) with r
  exact mul_inv_cancel₀ (hαℓ r)

/-- Left-inverse identity `A_ℓ⁻¹ A_ℓ = I_{16}` when `∀ r, α_ℓ(r) ≠ 0`. -/
theorem inv_mul_smoothingBlock {αℓ : Fin 16 → ℝ} (hαℓ : ∀ r, αℓ r ≠ 0) :
    (smoothingBlock αℓ)⁻¹ * smoothingBlock αℓ = 1 := by
  rw [smoothingBlock_inv hαℓ, smoothingBlock_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin 16) (α := ℝ) with r
  exact inv_mul_cancel₀ (hαℓ r)

/-- Inverse of the `(16 * L) × (16 * L)` diagonal smoothing matrix `A` when `∀ ℓ r, α_ℓ(r) ≠ 0`. -/
theorem smoothingMatrix_inv {L : ℕ} {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    (smoothingMatrix α)⁻¹ = Matrix.diagonal (fun t ↦ (smoothingVec α t)⁻¹) := by
  rw [smoothingMatrix_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin (16 * L)) (α := ℝ) with t
  exact mul_inv_cancel₀ (smoothingVec_ne_zero hα t)

/-- Right-inverse identity `A A⁻¹ = I_{16L}` when `∀ ℓ r, α_ℓ(r) ≠ 0`. -/
theorem smoothingMatrix_mul_inv {L : ℕ} {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    smoothingMatrix α * (smoothingMatrix α)⁻¹ = 1 := by
  rw [smoothingMatrix_inv hα, smoothingMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin (16 * L)) (α := ℝ) with t
  exact mul_inv_cancel₀ (smoothingVec_ne_zero hα t)

/-- Left-inverse identity `A⁻¹ A = I_{16L}` when `∀ ℓ r, α_ℓ(r) ≠ 0`. -/
theorem inv_mul_smoothingMatrix {L : ℕ} {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    (smoothingMatrix α)⁻¹ * smoothingMatrix α = 1 := by
  rw [smoothingMatrix_inv hα, smoothingMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin (16 * L)) (α := ℝ) with t
  exact inv_mul_cancel₀ (smoothingVec_ne_zero hα t)

/-- Extracting the `ℓ`-th column block commutes with right-multiplying by `A⁻¹`. -/
theorem weightBlock_mul_smoothingMatrix_inv {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0) (ℓ : Fin L) :
    weightBlock (W * (smoothingMatrix α)⁻¹) ℓ = weightBlock W ℓ * (smoothingBlock (α ℓ))⁻¹ := by
  rw [smoothingMatrix_inv hα, smoothingBlock_inv (hα ℓ)]
  ext i r; simp [Matrix.mul_diagonal]

/-- Extracting the `ℓ`-th row block commutes with left-multiplying by `A`. -/
theorem actBlock_smoothingMatrix_mul {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ℓ : Fin L) :
    actBlock (smoothingMatrix α * X) ℓ = smoothingBlock (α ℓ) * actBlock X ℓ := by
  rw [smoothingMatrix_def, smoothingBlock_def]
  ext r j; simp [Matrix.diagonal_mul]

/-- Full weight quantization error `e_W = Ŵ - W A⁻¹`. -/
noncomputable def weightQuantError {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ) :
    Matrix (Fin m) (Fin (16 * L)) ℝ :=
  W_hat - W * (smoothingMatrix α)⁻¹

theorem weightQuantError_def {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ) :
    weightQuantError W α W_hat = W_hat - W * (smoothingMatrix α)⁻¹ := by rfl

/-- Full activation quantization error `e_X = X̂ - A X`. -/
def actQuantError {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (α : Fin L → Fin 16 → ℝ) (X_hat : Matrix (Fin (16 * L)) (Fin k) ℝ) :
    Matrix (Fin (16 * L)) (Fin k) ℝ :=
  X_hat - smoothingMatrix α * X

theorem actQuantError_def {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (α : Fin L → Fin 16 → ℝ) (X_hat : Matrix (Fin (16 * L)) (Fin k) ℝ) :
    actQuantError X α X_hat = X_hat - smoothingMatrix α * X := by rfl

/-- Per-block weight quantization error `e_{W_ℓ} = Ŵ_ℓ - W_ℓ A_ℓ⁻¹`. -/
noncomputable def weightBlockError {m : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (αℓ : Fin 16 → ℝ) (W_hatℓ : Matrix (Fin m) (Fin 16) ℝ) : Matrix (Fin m) (Fin 16) ℝ :=
  W_hatℓ - Wℓ * (smoothingBlock αℓ)⁻¹

theorem weightBlockError_def {m : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (αℓ : Fin 16 → ℝ) (W_hatℓ : Matrix (Fin m) (Fin 16) ℝ) :
    weightBlockError Wℓ αℓ W_hatℓ = W_hatℓ - Wℓ * (smoothingBlock αℓ)⁻¹ := by rfl

/-- Per-block activation quantization error `e_{X_ℓ} = X̂_ℓ - A_ℓ X_ℓ`. -/
def actBlockError {k : ℕ} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (αℓ : Fin 16 → ℝ) (X_hatℓ : Matrix (Fin 16) (Fin k) ℝ) : Matrix (Fin 16) (Fin k) ℝ :=
  X_hatℓ - smoothingBlock αℓ * Xℓ

theorem actBlockError_def {k : ℕ} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (αℓ : Fin 16 → ℝ) (X_hatℓ : Matrix (Fin 16) (Fin k) ℝ) :
    actBlockError Xℓ αℓ X_hatℓ = X_hatℓ - smoothingBlock αℓ * Xℓ := by rfl

/-- Block extraction on `weightQuantError` matches `weightBlockError`. -/
theorem weightBlock_weightQuantError {m L : ℕ} (W W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ)
    {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0) (ℓ : Fin L) :
    weightBlock (weightQuantError W α W_hat) ℓ =
      weightBlockError (weightBlock W ℓ) (α ℓ) (weightBlock W_hat ℓ) := by
  have hsub : weightBlock (W_hat - W * (smoothingMatrix α)⁻¹) ℓ =
      weightBlock W_hat ℓ - weightBlock (W * (smoothingMatrix α)⁻¹) ℓ := by ext i r; simp
  rw [weightQuantError_def, hsub, weightBlock_mul_smoothingMatrix_inv W hα ℓ, weightBlockError_def]

/-- Horizontal concatenation of `weightBlockError` slices equals `weightQuantError`. -/
theorem concatWeightBlocks_weightBlockError {m L : ℕ} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0)
    (W_hatB : Fin L → Matrix (Fin m) (Fin 16) ℝ) :
    concatWeightBlocks (fun ℓ ↦ weightBlockError (weightBlock W ℓ) (α ℓ) (W_hatB ℓ)) =
      weightQuantError W α (concatWeightBlocks W_hatB) := by
  rw [← concatWeightBlocks_weightBlock (weightQuantError W α (concatWeightBlocks W_hatB))]
  congr 1; ext ℓ i r
  rw [weightBlock_weightQuantError W (concatWeightBlocks W_hatB) hα ℓ,
    weightBlock_concatWeightBlocks]

/-- Block extraction on `actQuantError` matches `actBlockError`. -/
theorem actBlock_actQuantError {L k : ℕ} (X X_hat : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ℓ : Fin L) :
    actBlock (actQuantError X α X_hat) ℓ =
      actBlockError (actBlock X ℓ) (α ℓ) (actBlock X_hat ℓ) := by
  have hsub : actBlock (X_hat - smoothingMatrix α * X) ℓ =
      actBlock X_hat ℓ - actBlock (smoothingMatrix α * X) ℓ := by ext r j; simp
  rw [actQuantError_def, hsub, actBlock_smoothingMatrix_mul X α ℓ, actBlockError_def]

/-- Vertical concatenation of `actBlockError` slices equals `actQuantError`. -/
theorem concatActBlocks_actBlockError {L k : ℕ} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (α : Fin L → Fin 16 → ℝ) (X_hatB : Fin L → Matrix (Fin 16) (Fin k) ℝ) :
    concatActBlocks (fun ℓ ↦ actBlockError (actBlock X ℓ) (α ℓ) (X_hatB ℓ)) =
      actQuantError X α (concatActBlocks X_hatB) := by
  rw [← concatActBlocks_actBlock (actQuantError X α (concatActBlocks X_hatB))]
  congr 1; ext ℓ r j
  rw [actBlock_actQuantError X (concatActBlocks X_hatB) α ℓ, actBlock_concatActBlocks]

/-- Exact smoothed matrix-product quantization error decomposition
`Ŵ X̂ - W X = e_W A X + W A⁻¹ e_X + e_W e_X`. -/
theorem matmul_quant_error_eq {m L k : ℕ} (W W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (X X_hat : Matrix (Fin (16 * L)) (Fin k) ℝ) {α : Fin L → Fin 16 → ℝ}
    (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    W_hat * X_hat - W * X =
      weightQuantError W α W_hat * smoothingMatrix α * X +
        W * (smoothingMatrix α)⁻¹ * actQuantError X α X_hat +
        weightQuantError W α W_hat * actQuantError X α X_hat := by
  have hW : W_hat = W * (smoothingMatrix α)⁻¹ + weightQuantError W α W_hat := by
    simp [weightQuantError_def]
  have hX : X_hat = smoothingMatrix α * X + actQuantError X α X_hat := by simp [actQuantError_def]
  have hWAX : W * (smoothingMatrix α)⁻¹ * (smoothingMatrix α * X) = W * X := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc W, inv_mul_smoothingMatrix hα, Matrix.mul_one]
  conv_lhs => rw [hW, hX]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc]
  rw [show W * (smoothingMatrix α)⁻¹ * smoothingMatrix α * X =
      W * (smoothingMatrix α)⁻¹ * (smoothingMatrix α * X) by simp [Matrix.mul_assoc], hWAX]
  abel

/-- Blockwise matrix-product quantization error identity
`Ŵ X̂ - W X = ∑_{ℓ=1}^L (e_{W_ℓ} A_ℓ X_ℓ + W_ℓ A_ℓ⁻¹ e_{X_ℓ} + e_{W_ℓ} e_{X_ℓ})`. -/
theorem matmul_quant_error_eq_sum_blocks {m L k : ℕ} (W W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (X X_hat : Matrix (Fin (16 * L)) (Fin k) ℝ) {α : Fin L → Fin 16 → ℝ}
    (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    W_hat * X_hat - W * X =
      ∑ ℓ : Fin L,
        (weightBlockError (weightBlock W ℓ) (α ℓ) (weightBlock W_hat ℓ) *
            smoothingBlock (α ℓ) * actBlock X ℓ +
          weightBlock W ℓ * (smoothingBlock (α ℓ))⁻¹ *
            actBlockError (actBlock X ℓ) (α ℓ) (actBlock X_hat ℓ) +
          weightBlockError (weightBlock W ℓ) (α ℓ) (weightBlock W_hat ℓ) *
            actBlockError (actBlock X ℓ) (α ℓ) (actBlock X_hat ℓ)) := by
  rw [matmul_quant_error_eq W W_hat X X_hat hα,
    Matrix.mul_assoc (weightQuantError W α W_hat) (smoothingMatrix α) X,
    mul_eq_sum_blocks (weightQuantError W α W_hat) (smoothingMatrix α * X),
    mul_eq_sum_blocks (W * (smoothingMatrix α)⁻¹) (actQuantError X α X_hat),
    mul_eq_sum_blocks (weightQuantError W α W_hat) (actQuantError X α X_hat),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [weightBlock_weightQuantError W W_hat hα ℓ, actBlock_smoothingMatrix_mul X α ℓ,
    weightBlock_mul_smoothingMatrix_inv W hα ℓ, actBlock_actQuantError X X_hat α ℓ]
  simp only [Matrix.mul_assoc]

/-- Exactness of the linear error formula in the weight-only (`W4A16`) regime where `X̂ = A X`. -/
theorem matmul_quant_error_w4a16 {m L k : ℕ} (W W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (X X_hat : Matrix (Fin (16 * L)) (Fin k) ℝ) {α : Fin L → Fin 16 → ℝ}
    (hα : ∀ ℓ r, α ℓ r ≠ 0) (hX_hat : X_hat = smoothingMatrix α * X) :
    W_hat * X_hat - W * X = weightQuantError W α W_hat * smoothingMatrix α * X := by
  have heX : actQuantError X α X_hat = 0 := by simp [actQuantError_def, hX_hat]
  rw [matmul_quant_error_eq W W_hat X X_hat hα, heX]; simp

/-- Submultiplicative Frobenius-norm bound on the second-order remainder `e_W e_X`. -/
theorem frobenius_norm_matmul_quant_error_sub_le {m L k : ℕ}
    (W W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ) (X X_hat : Matrix (Fin (16 * L)) (Fin k) ℝ)
    {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    ‖(W_hat * X_hat - W * X) -
        (weightQuantError W α W_hat * smoothingMatrix α * X +
          W * (smoothingMatrix α)⁻¹ * actQuantError X α X_hat)‖ ≤
      ‖weightQuantError W α W_hat‖ * ‖actQuantError X α X_hat‖ := by
  rw [matmul_quant_error_eq W W_hat X X_hat hα, add_sub_cancel_left]
  exact Matrix.frobenius_norm_mul _ _

/-! ### Randomized FP4 additive noise model and RTN expected squared Frobenius norms -/

private theorem phi_nonneg_aux (x : ℝ) : 0 ≤ phi x := by
  rw [phi_def]; split_ifs
  · norm_num
  · exact div_nonneg (setIntegral_nonneg measurableSet_Ico (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

/-- Additive randomized FP4 channel model `Q̃_FP4(y) = y + √(y² φ(y)) z`. -/
noncomputable def modelQFP4 (y z : ℝ) : ℝ := y + Real.sqrt (y ^ 2 * phi y) * z

theorem modelQFP4_def (y z : ℝ) : modelQFP4 y z = y + Real.sqrt (y ^ 2 * phi y) * z := by rfl

/-- Random RTN dequantized weight block `Ŵ_ℓ(ω) = diag(Γ_{W_ℓ}) Q̃_FP4(diag(Γ_{W_ℓ})⁻¹ W_ℓ A_ℓ⁻¹)`.
-/
noncomputable def rtnRandWeightBlock {m : ℕ} {Ω : Type*} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) (Zℓ : Fin m → Fin 16 → Ω → ℝ) (ω : Ω) :
    Matrix (Fin m) (Fin 16) ℝ :=
  Matrix.diagonal γW * Matrix.of (fun i r ↦ modelQFP4 (scaledWeightBlock Wℓ γW αℓ i r) (Zℓ i r ω))

theorem rtnRandWeightBlock_def {m : ℕ} {Ω : Type*} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) (Zℓ : Fin m → Fin 16 → Ω → ℝ) (ω : Ω) :
    rtnRandWeightBlock Wℓ γW αℓ Zℓ ω =
      Matrix.diagonal γW *
        Matrix.of (fun i r ↦ modelQFP4 (scaledWeightBlock Wℓ γW αℓ i r) (Zℓ i r ω)) := by rfl

@[simp]
theorem rtnRandWeightBlock_apply {m : ℕ} {Ω : Type*} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) (Zℓ : Fin m → Fin 16 → Ω → ℝ) (ω : Ω)
    (i : Fin m) (r : Fin 16) :
    rtnRandWeightBlock Wℓ γW αℓ Zℓ ω i r =
      γW i * modelQFP4 (scaledWeightBlock Wℓ γW αℓ i r) (Zℓ i r ω) := by
  simp [rtnRandWeightBlock, Matrix.diagonal_mul]

/-- Random RTN dequantized activation block
`X̂_ℓ(ω) = Q̃_FP4(A_ℓ X_ℓ diag(Γ_{X_ℓ})⁻¹) diag(Γ_{X_ℓ})`. -/
noncomputable def rtnRandActBlock {k : ℕ} {Ω : Type*} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) (Ztildeℓ : Fin 16 → Fin k → Ω → ℝ) (ω : Ω) :
    Matrix (Fin 16) (Fin k) ℝ :=
  Matrix.of (fun r j ↦ modelQFP4 (scaledActBlock Xℓ γX αℓ r j) (Ztildeℓ r j ω)) *
    Matrix.diagonal γX

theorem rtnRandActBlock_def {k : ℕ} {Ω : Type*} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) (Ztildeℓ : Fin 16 → Fin k → Ω → ℝ) (ω : Ω) :
    rtnRandActBlock Xℓ γX αℓ Ztildeℓ ω =
      Matrix.of (fun r j ↦ modelQFP4 (scaledActBlock Xℓ γX αℓ r j) (Ztildeℓ r j ω)) *
        Matrix.diagonal γX := by rfl

@[simp]
theorem rtnRandActBlock_apply {k : ℕ} {Ω : Type*} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) (Ztildeℓ : Fin 16 → Fin k → Ω → ℝ) (ω : Ω)
    (r : Fin 16) (j : Fin k) :
    rtnRandActBlock Xℓ γX αℓ Ztildeℓ ω r j =
      modelQFP4 (scaledActBlock Xℓ γX αℓ r j) (Ztildeℓ r j ω) * γX j := by
  simp [rtnRandActBlock, Matrix.mul_diagonal]

/-- Full concatenated random RTN dequantized weight matrix `Ŵ(ω) = [Ŵ_1(ω) | ⋯ | Ŵ_L(ω)]`. -/
noncomputable def rtnRandWeight {m L : ℕ} {Ω : Type*} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) (Z : Fin L → Fin m → Fin 16 → Ω → ℝ)
    (ω : Ω) : Matrix (Fin m) (Fin (16 * L)) ℝ :=
  concatWeightBlocks (fun ℓ ↦ rtnRandWeightBlock (weightBlock W ℓ) (ΓW ℓ) (α ℓ) (Z ℓ) ω)

theorem rtnRandWeight_def {m L : ℕ} {Ω : Type*} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) (Z : Fin L → Fin m → Fin 16 → Ω → ℝ)
    (ω : Ω) :
    rtnRandWeight W ΓW α Z ω =
      concatWeightBlocks (fun ℓ ↦ rtnRandWeightBlock (weightBlock W ℓ) (ΓW ℓ) (α ℓ) (Z ℓ) ω) := by
  rfl

@[simp]
theorem weightBlock_rtnRandWeight {m L : ℕ} {Ω : Type*} (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) (Z : Fin L → Fin m → Fin 16 → Ω → ℝ)
    (ω : Ω) (ℓ : Fin L) :
    weightBlock (rtnRandWeight W ΓW α Z ω) ℓ =
      rtnRandWeightBlock (weightBlock W ℓ) (ΓW ℓ) (α ℓ) (Z ℓ) ω := by simp [rtnRandWeight]

/-- Full concatenated random RTN dequantized activation matrix `X̂(ω)`. -/
noncomputable def rtnRandAct {L k : ℕ} {Ω : Type*} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) (Ztilde : Fin L → Fin 16 → Fin k → Ω → ℝ)
    (ω : Ω) : Matrix (Fin (16 * L)) (Fin k) ℝ :=
  concatActBlocks (fun ℓ ↦ rtnRandActBlock (actBlock X ℓ) (ΓX ℓ) (α ℓ) (Ztilde ℓ) ω)

theorem rtnRandAct_def {L k : ℕ} {Ω : Type*} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) (Ztilde : Fin L → Fin 16 → Fin k → Ω → ℝ)
    (ω : Ω) :
    rtnRandAct X ΓX α Ztilde ω =
      concatActBlocks (fun ℓ ↦ rtnRandActBlock (actBlock X ℓ) (ΓX ℓ) (α ℓ) (Ztilde ℓ) ω) := by rfl

@[simp]
theorem actBlock_rtnRandAct {L k : ℕ} {Ω : Type*} (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) (Ztilde : Fin L → Fin 16 → Fin k → Ω → ℝ)
    (ω : Ω) (ℓ : Fin L) :
    actBlock (rtnRandAct X ΓX α Ztilde ω) ℓ =
      rtnRandActBlock (actBlock X ℓ) (ΓX ℓ) (α ℓ) (Ztilde ℓ) ω := by simp [rtnRandAct]

/-- Exact entrywise weight RTN error formula (`OSFP4_Arxiv_main.tex:164`). -/
theorem rtnRandWeightBlock_sub_div {m : ℕ} {Ω : Type*} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) (Zℓ : Fin m → Fin 16 → Ω → ℝ) (ω : Ω)
    {i : Fin m} {r : Fin 16} (hγ : 0 < γW i) (hα : αℓ r ≠ 0) :
    rtnRandWeightBlock Wℓ γW αℓ Zℓ ω i r - Wℓ i r / αℓ r =
      Real.sqrt ((Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) * Zℓ i r ω := by
  rw [rtnRandWeightBlock_apply, scaledWeightBlock_apply, modelQFP4_def, mul_add]
  have hcancel : γW i * (Wℓ i r / (γW i * αℓ r)) = Wℓ i r / αℓ r := by
    field_simp [hγ.ne', hα]
  have hsqrt : γW i * Real.sqrt ((Wℓ i r / (γW i * αℓ r)) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) =
      Real.sqrt ((Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hγ.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    calc (γW i) ^ 2 * ((Wℓ i r / (γW i * αℓ r)) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)))
        = (γW i * (Wℓ i r / (γW i * αℓ r))) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)) := by ring
      _ = (Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)) := by rw [hcancel]
  rw [hcancel, add_sub_cancel_left, ← mul_assoc, hsqrt]

/-- Exact entrywise activation RTN error formula (`OSFP4_Arxiv_main.tex:191`). -/
theorem rtnRandActBlock_sub_mul {k : ℕ} {Ω : Type*} (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ) (Ztildeℓ : Fin 16 → Fin k → Ω → ℝ) (ω : Ω)
    {r : Fin 16} {j : Fin k} (hγ : 0 < γX j) :
    rtnRandActBlock Xℓ γX αℓ Ztildeℓ ω r j - αℓ r * Xℓ r j =
      Real.sqrt ((αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) * Ztildeℓ r j ω := by
  rw [rtnRandActBlock_apply, scaledActBlock_apply, modelQFP4_def, add_mul]
  have hcancel : (αℓ r / γX j) * Xℓ r j * γX j = αℓ r * Xℓ r j := by field_simp [hγ.ne']
  have hsqrt :
      Real.sqrt (((αℓ r / γX j) * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) * γX j =
        Real.sqrt ((αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) := by
    conv_lhs => arg 2; rw [← Real.sqrt_sq hγ.le]
    rw [← Real.sqrt_mul (mul_nonneg (sq_nonneg _) (phi_nonneg_aux _))]
    congr 1
    calc (((αℓ r / γX j) * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) * (γX j) ^ 2
        = ((αℓ r / γX j) * Xℓ r j * γX j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j) := by ring
      _ = (αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j) := by rw [hcancel]
  rw [hcancel, add_sub_cancel_left, mul_right_comm, hsqrt]

private theorem memLp_linear_comb {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {G : ι → Ω → ℝ} (hL2 : ∀ a, MemLp (G a) 2 P) (c : ι → ℝ) :
    MemLp (fun ω ↦ ∑ a : ι, c a * G a ω) 2 P :=
  memLp_finsetSum Finset.univ fun a _ ↦ (hL2 a).const_mul (c a)

private theorem integrable_mul_of_indep {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ι → Ω → ℝ}
    (hL2 : ∀ a, MemLp (G a) 2 P) (hIndep : ProbabilityTheory.iIndepFun G P) (a b : ι) :
    Integrable (fun ω ↦ G a ω * G b ω) P := by
  by_cases hab : a = b
  · subst hab; simpa only [sq] using (hL2 a).integrable_sq
  · exact (hIndep.indepFun hab).integrable_mul
      ((hL2 a).integrable one_le_two) ((hL2 b).integrable one_le_two)

private theorem integral_mul_of_orthonormal_indep {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {G : ι → Ω → ℝ}
    (hL2 : ∀ a, MemLp (G a) 2 P) (hMean : ∀ a, ∫ ω, G a ω ∂P = 0)
    (hSq : ∀ a, ∫ ω, (G a ω) ^ 2 ∂P = 1) (hIndep : ProbabilityTheory.iIndepFun G P) (a b : ι) :
    ∫ ω, G a ω * G b ω ∂P = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simpa only [sq, ite_true] using hSq a
  · rw [ite_eq_right hab, (hIndep.indepFun hab).integral_fun_mul_eq_mul_integral
      (hL2 a).aestronglyMeasurable (hL2 b).aestronglyMeasurable, hMean a, zero_mul]

private theorem integral_mul_sum_of_orthonormal_indep {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {G : ι → Ω → ℝ}
    (hL2 : ∀ a, MemLp (G a) 2 P) (hMean : ∀ a, ∫ ω, G a ω ∂P = 0)
    (hSq : ∀ a, ∫ ω, (G a ω) ^ 2 ∂P = 1) (hIndep : ProbabilityTheory.iIndepFun G P)
    (c d : ι → ℝ) :
    ∫ ω, (∑ a : ι, c a * G a ω) * (∑ b : ι, d b * G b ω) ∂P = ∑ a : ι, c a * d a := by
  classical
  have hexp : (fun ω ↦ (∑ a : ι, c a * G a ω) * (∑ b : ι, d b * G b ω)) =
      fun ω ↦ ∑ a : ι, ∑ b : ι, (c a * d b) * (G a ω * G b ω) := by
    ext ω; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexp, integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_mul_of_orthonormal_indep hL2 hMean hSq hIndep]; simp
    · exact fun b _ ↦ (integrable_mul_of_indep hL2 hIndep a b).const_mul (c a * d b)
  · exact fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (integrable_mul_of_indep hL2 hIndep a b).const_mul (c a * d b)

private theorem integral_sq_sum_of_orthonormal_indep {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {G : ι → Ω → ℝ}
    (hL2 : ∀ a, MemLp (G a) 2 P) (hMean : ∀ a, ∫ ω, G a ω ∂P = 0)
    (hSq : ∀ a, ∫ ω, (G a ω) ^ 2 ∂P = 1) (hIndep : ProbabilityTheory.iIndepFun G P) (c : ι → ℝ) :
    ∫ ω, (∑ a : ι, c a * G a ω) ^ 2 ∂P = ∑ a : ι, (c a) ^ 2 := by
  simpa only [sq] using integral_mul_sum_of_orthonormal_indep hL2 hMean hSq hIndep c c

private theorem integral_frobenius_sq_linear_matrix {Ω ι m n : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype m] [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ι → Ω → ℝ} (hL2 : ∀ a, MemLp (G a) 2 P) (hMean : ∀ a, ∫ ω, G a ω ∂P = 0)
    (hSq : ∀ a, ∫ ω, (G a ω) ^ 2 ∂P = 1) (hIndep : ProbabilityTheory.iIndepFun G P)
    (c : m → n → ι → ℝ) (M : Ω → Matrix m n ℝ)
    (hM : ∀ ω i j, M ω i j = ∑ a : ι, c i j a * G a ω) :
    ∫ ω, ‖M ω‖ ^ 2 ∂P = ∑ i : m, ∑ j : n, ∑ a : ι, (c i j a) ^ 2 := by
  have hnorm : (fun ω ↦ ‖M ω‖ ^ 2) =
      fun ω ↦ ∑ i : m, ∑ j : n, (∑ a : ι, c i j a * G a ω) ^ 2 := by
    ext ω; rw [frobenius_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM ω i j]
  rw [hnorm, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦
        integral_sq_sum_of_orthonormal_indep hL2 hMean hSq hIndep (c i j)
    · exact fun j _ ↦ (memLp_linear_comb hL2 (c i j)).integrable_sq
  · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (memLp_linear_comb hL2 (c i j)).integrable_sq

private noncomputable def wBlockCoeff {m k : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ)
    (i : Fin m) (j : Fin k) (p : Fin m × Fin 16) : ℝ :=
  if p.1 = i then
    Real.sqrt ((Wℓ p.1 p.2 / αℓ p.2) ^ 2 * phi (Wℓ p.1 p.2 / (γW p.1 * αℓ p.2))) *
      αℓ p.2 * Xℓ p.2 j
  else 0

private noncomputable def xBlockCoeff {m k : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (γX : Fin k → ℝ) (αℓ : Fin 16 → ℝ)
    (i : Fin m) (j : Fin k) (p : Fin 16 × Fin k) : ℝ :=
  if p.2 = j then
    (Wℓ i p.1 / αℓ p.1) *
      Real.sqrt ((αℓ p.1 * Xℓ p.1 p.2) ^ 2 * phi ((αℓ p.1 / γX p.2) * Xℓ p.1 p.2))
  else 0

private theorem weight_rtn_block_entry {m k : ℕ} {Ω : Type*} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) {γW : Fin m → ℝ} {αℓ : Fin 16 → ℝ}
    (Zℓ : Fin m → Fin 16 → Ω → ℝ) (hγ : ∀ i, 0 < γW i) (hα : ∀ r, αℓ r ≠ 0)
    (ω : Ω) (i : Fin m) (j : Fin k) :
    ((weightBlockError Wℓ αℓ (rtnRandWeightBlock Wℓ γW αℓ Zℓ ω) * smoothingBlock αℓ * Xℓ) i j) =
      ∑ p : Fin m × Fin 16, wBlockCoeff Wℓ Xℓ γW αℓ i j p * Zℓ p.1 p.2 ω := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp_rw [wBlockCoeff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have herr : weightBlockError Wℓ αℓ (rtnRandWeightBlock Wℓ γW αℓ Zℓ ω) i r =
      Real.sqrt ((Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) * Zℓ i r ω := by
    rw [weightBlockError_def, smoothingBlock_inv hα]
    simpa [Matrix.mul_diagonal, div_eq_mul_inv] using
      rtnRandWeightBlock_sub_div Wℓ γW αℓ Zℓ ω (hγ i) (hα r)
  simp [smoothingBlock_def, Matrix.diagonal_mul, herr]; ring

private theorem act_rtn_block_entry {m k : ℕ} {Ω : Type*} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) {γX : Fin k → ℝ} {αℓ : Fin 16 → ℝ}
    (Ztildeℓ : Fin 16 → Fin k → Ω → ℝ) (hγ : ∀ j, 0 < γX j) (hα : ∀ r, αℓ r ≠ 0)
    (ω : Ω) (i : Fin m) (j : Fin k) :
    ((Wℓ * (smoothingBlock αℓ)⁻¹ *
        actBlockError Xℓ αℓ (rtnRandActBlock Xℓ γX αℓ Ztildeℓ ω)) i j) =
      ∑ p : Fin 16 × Fin k, xBlockCoeff Wℓ Xℓ γX αℓ i j p * Ztildeℓ p.1 p.2 ω := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [xBlockCoeff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have herr : actBlockError Xℓ αℓ (rtnRandActBlock Xℓ γX αℓ Ztildeℓ ω) r j =
      Real.sqrt ((αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) * Ztildeℓ r j ω := by
    rw [actBlockError_def, smoothingBlock_def]
    simpa [Matrix.diagonal_mul] using rtnRandActBlock_sub_mul Xℓ γX αℓ Ztildeℓ ω (hγ j)
  rw [smoothingBlock_inv hα]; simp [Matrix.mul_diagonal, herr, div_eq_mul_inv]; ring

private theorem weight_rtn_full_entry {m L k : ℕ} {Ω : Type*}
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    {ΓW : Fin L → Fin m → ℝ} {α : Fin L → Fin 16 → ℝ}
    (Z : Fin L → Fin m → Fin 16 → Ω → ℝ) (hγ : ∀ ℓ i, 0 < ΓW ℓ i) (hα : ∀ ℓ r, α ℓ r ≠ 0)
    (ω : Ω) (i : Fin m) (j : Fin k) :
    ((weightQuantError W α (rtnRandWeight W ΓW α Z ω) * smoothingMatrix α * X) i j) =
      ∑ p : Fin L × Fin m × Fin 16,
        wBlockCoeff (weightBlock W p.1) (actBlock X p.1) (ΓW p.1) (α p.1) i j p.2 *
          Z p.1 p.2.1 p.2.2 ω := by
  rw [Matrix.mul_assoc, mul_eq_sum_blocks, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [weightBlock_weightQuantError W _ hα ℓ, weightBlock_rtnRandWeight,
    actBlock_smoothingMatrix_mul X α ℓ, ← Matrix.mul_assoc]
  exact weight_rtn_block_entry (weightBlock W ℓ) (actBlock X ℓ) (Z ℓ) (hγ ℓ) (hα ℓ) ω i j

private theorem act_rtn_full_entry {m L k : ℕ} {Ω : Type*}
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    {ΓX : Fin L → Fin k → ℝ} {α : Fin L → Fin 16 → ℝ}
    (Ztilde : Fin L → Fin 16 → Fin k → Ω → ℝ) (hγ : ∀ ℓ j, 0 < ΓX ℓ j) (hα : ∀ ℓ r, α ℓ r ≠ 0)
    (ω : Ω) (i : Fin m) (j : Fin k) :
    ((W * (smoothingMatrix α)⁻¹ * actQuantError X α (rtnRandAct X ΓX α Ztilde ω)) i j) =
      ∑ q : Fin L × Fin 16 × Fin k,
        xBlockCoeff (weightBlock W q.1) (actBlock X q.1) (ΓX q.1) (α q.1) i j q.2 *
          Ztilde q.1 q.2.1 q.2.2 ω := by
  rw [mul_eq_sum_blocks, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [weightBlock_mul_smoothingMatrix_inv W hα ℓ, actBlock_actQuantError X _ α ℓ,
    actBlock_rtnRandAct]
  exact act_rtn_block_entry (weightBlock W ℓ) (actBlock X ℓ) (Ztilde ℓ) (hγ ℓ) (hα ℓ) ω i j

/-- Expected squared Frobenius norm of the per-block weight RTN error. -/
theorem integral_frobenius_sq_rtnRandWeightBlock {m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hk : 0 < k)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    {γW : Fin m → ℝ} {αℓ : Fin 16 → ℝ} (hγ : ∀ i, 0 < γW i) (hα : ∀ r, αℓ r ≠ 0)
    (Zℓ : Fin m → Fin 16 → Ω → ℝ) (hL2 : ∀ i r, MemLp (Zℓ i r) 2 P)
    (hMean : ∀ i r, ∫ ω, Zℓ i r ω ∂P = 0) (hSq : ∀ i r, ∫ ω, (Zℓ i r ω) ^ 2 ∂P = 1)
    (hIndep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin 16 ↦ Zℓ p.1 p.2) P) :
    ∫ ω, ‖(rtnRandWeightBlock Wℓ γW αℓ Zℓ ω - Wℓ * (smoothingBlock αℓ)⁻¹) *
        smoothingBlock αℓ * Xℓ‖ ^ 2 ∂P =
      lossWRTNBlock k Wℓ (sigmaXBlockSq Xℓ) γW αℓ := by
  rw [integral_frobenius_sq_linear_matrix (P := P) (G := fun p : Fin m × Fin 16 ↦ Zℓ p.1 p.2)
    (fun p ↦ hL2 p.1 p.2) (fun p ↦ hMean p.1 p.2) (fun p ↦ hSq p.1 p.2) hIndep
    (wBlockCoeff Wℓ Xℓ γW αℓ) _
    (fun ω i j ↦ by
      rw [← weightBlockError_def]
      exact weight_rtn_block_entry Wℓ Xℓ Zℓ hγ hα ω i j),
    lossWRTNBlock_def, Finset.mul_sum]
  have hterm {i : Fin m} {j : Fin k} {r : Fin 16} :
      (Real.sqrt ((Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) *
          αℓ r * Xℓ r j) ^ 2 =
        (Xℓ r j) ^ 2 * ((Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) := by
    have hnn : 0 ≤ (Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)) :=
      mul_nonneg (sq_nonneg _) (phi_nonneg_aux _)
    calc (Real.sqrt ((Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) *
            αℓ r * Xℓ r j) ^ 2
        = Real.sqrt ((Wℓ i r / αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) ^ 2 *
            (αℓ r) ^ 2 * (Xℓ r j) ^ 2 := by ring
      _ = (Wℓ i r / αℓ r * αℓ r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)) *
            (Xℓ r j) ^ 2 := by rw [Real.sq_sqrt hnn]; ring
      _ = (Xℓ r j) ^ 2 * ((Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) := by
        rw [div_mul_cancel₀ _ (hα r)]; ring
  simp_rw [Fintype.sum_prod_type_right, wBlockCoeff, ite_pow, zero_pow two_ne_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hterm]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, sigmaXBlockSq_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Expected squared Frobenius norm of the full weight RTN error `𝔼‖e_W(ω) A X‖_F² = L^{W-RTN}`. -/
theorem integral_frobenius_sq_rtnRandWeight {m L k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hk : 0 < k)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    {ΓW : Fin L → Fin m → ℝ} {α : Fin L → Fin 16 → ℝ}
    (hγ : ∀ ℓ i, 0 < ΓW ℓ i) (hα : ∀ ℓ r, α ℓ r ≠ 0)
    (Z : Fin L → Fin m → Fin 16 → Ω → ℝ) (hL2 : ∀ ℓ i r, MemLp (Z ℓ i r) 2 P)
    (hMean : ∀ ℓ i r, ∫ ω, Z ℓ i r ω ∂P = 0) (hSq : ∀ ℓ i r, ∫ ω, (Z ℓ i r ω) ^ 2 ∂P = 1)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun p : Fin L × Fin m × Fin 16 ↦ Z p.1 p.2.1 p.2.2) P) :
    ∫ ω, ‖weightQuantError W α (rtnRandWeight W ΓW α Z ω) * smoothingMatrix α * X‖ ^ 2 ∂P =
      lossWRTN k W (sigmaX X) ΓW α := by
  rw [integral_frobenius_sq_linear_matrix (P := P)
    (G := fun p : Fin L × Fin m × Fin 16 ↦ Z p.1 p.2.1 p.2.2)
    (fun p ↦ hL2 p.1 p.2.1 p.2.2) (fun p ↦ hMean p.1 p.2.1 p.2.2)
    (fun p ↦ hSq p.1 p.2.1 p.2.2) hIndep
    (fun i j p ↦ wBlockCoeff (weightBlock W p.1) (actBlock X p.1) (ΓW p.1) (α p.1) i j p.2) _
    (weight_rtn_full_entry W X Z hγ hα), lossWRTN_def]
  simp_rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp_rw [← sigmaXBlockSq_eq_sigmaX_diag X ℓ]
  have hIndepℓ : ProbabilityTheory.iIndepFun (fun q : Fin m × Fin 16 ↦ Z ℓ q.1 q.2) P :=
    hIndep.precomp (g := fun q : Fin m × Fin 16 ↦ (ℓ, q)) (fun _ _ h ↦ by simpa using h)
  rw [← integral_frobenius_sq_rtnRandWeightBlock P hk (weightBlock W ℓ) (actBlock X ℓ)
      (hγ ℓ) (hα ℓ) (Z ℓ) (hL2 ℓ) (hMean ℓ) (hSq ℓ) hIndepℓ,
    integral_frobenius_sq_linear_matrix (P := P) (G := fun q : Fin m × Fin 16 ↦ Z ℓ q.1 q.2)
      (fun q ↦ hL2 ℓ q.1 q.2) (fun q ↦ hMean ℓ q.1 q.2) (fun q ↦ hSq ℓ q.1 q.2) hIndepℓ
      (wBlockCoeff (weightBlock W ℓ) (actBlock X ℓ) (ΓW ℓ) (α ℓ)) _
      (fun ω i j ↦ by
        rw [← weightBlockError_def]
        exact weight_rtn_block_entry (weightBlock W ℓ) (actBlock X ℓ) (Z ℓ) (hγ ℓ) (hα ℓ) ω i j)]
  simp_rw [Fintype.sum_prod_type]

/-- Expected squared Frobenius norm of the per-block activation RTN error. -/
theorem integral_frobenius_sq_rtnRandActBlock {m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : 0 < m)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    {γX : Fin k → ℝ} {αℓ : Fin 16 → ℝ} (hγ : ∀ j, 0 < γX j) (hα : ∀ r, αℓ r ≠ 0)
    (Ztildeℓ : Fin 16 → Fin k → Ω → ℝ) (hL2 : ∀ r j, MemLp (Ztildeℓ r j) 2 P)
    (hMean : ∀ r j, ∫ ω, Ztildeℓ r j ω ∂P = 0) (hSq : ∀ r j, ∫ ω, (Ztildeℓ r j ω) ^ 2 ∂P = 1)
    (hIndep : ProbabilityTheory.iIndepFun (fun p : Fin 16 × Fin k ↦ Ztildeℓ p.1 p.2) P) :
    ∫ ω, ‖Wℓ * (smoothingBlock αℓ)⁻¹ *
        (rtnRandActBlock Xℓ γX αℓ Ztildeℓ ω - smoothingBlock αℓ * Xℓ)‖ ^ 2 ∂P =
      lossXRTNBlock Wℓ Xℓ γX αℓ := by
  rw [integral_frobenius_sq_linear_matrix (P := P) (G := fun p : Fin 16 × Fin k ↦ Ztildeℓ p.1 p.2)
    (fun p ↦ hL2 p.1 p.2) (fun p ↦ hMean p.1 p.2) (fun p ↦ hSq p.1 p.2) hIndep
    (xBlockCoeff Wℓ Xℓ γX αℓ) _
    (fun ω i j ↦ by
      rw [← actBlockError_def]
      exact act_rtn_block_entry Wℓ Xℓ Ztildeℓ hγ hα ω i j),
    lossXRTNBlock_def, Finset.mul_sum]
  have hterm {i : Fin m} {j : Fin k} {r : Fin 16} :
      ((Wℓ i r / αℓ r) *
          Real.sqrt ((αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j))) ^ 2 =
        (Wℓ i r) ^ 2 * ((Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) := by
    have hnn : 0 ≤ (αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j) :=
      mul_nonneg (sq_nonneg _) (phi_nonneg_aux _)
    calc ((Wℓ i r / αℓ r) *
            Real.sqrt ((αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j))) ^ 2
        = (Wℓ i r / αℓ r) ^ 2 *
            Real.sqrt ((αℓ r * Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) ^ 2 := by ring
      _ = (Wℓ i r / αℓ r * αℓ r) ^ 2 *
            ((Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) := by rw [Real.sq_sqrt hnn]; ring
      _ = (Wℓ i r) ^ 2 * ((Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) := by
        rw [div_mul_cancel₀ _ (hα r)]
  simp_rw [Fintype.sum_prod_type, xBlockCoeff, ite_pow, zero_pow two_ne_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hterm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, sigmaWBlockSq_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Expected squared Frobenius norm of the full activation RTN error
`𝔼‖W A⁻¹ e_X(ω)‖_F² = L^{RTN}_X`. -/
theorem integral_frobenius_sq_rtnRandAct {m L k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : 0 < m)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    {ΓX : Fin L → Fin k → ℝ} {α : Fin L → Fin 16 → ℝ}
    (hγ : ∀ ℓ j, 0 < ΓX ℓ j) (hα : ∀ ℓ r, α ℓ r ≠ 0)
    (Ztilde : Fin L → Fin 16 → Fin k → Ω → ℝ) (hL2 : ∀ ℓ r j, MemLp (Ztilde ℓ r j) 2 P)
    (hMean : ∀ ℓ r j, ∫ ω, Ztilde ℓ r j ω ∂P = 0) (hSq : ∀ ℓ r j, ∫ ω, (Ztilde ℓ r j ω) ^ 2 ∂P = 1)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun p : Fin L × Fin 16 × Fin k ↦ Ztilde p.1 p.2.1 p.2.2) P) :
    ∫ ω, ‖W * (smoothingMatrix α)⁻¹ *
        actQuantError X α (rtnRandAct X ΓX α Ztilde ω)‖ ^ 2 ∂P =
      lossXRTN W X ΓX α := by
  rw [integral_frobenius_sq_linear_matrix (P := P)
    (G := fun p : Fin L × Fin 16 × Fin k ↦ Ztilde p.1 p.2.1 p.2.2)
    (fun p ↦ hL2 p.1 p.2.1 p.2.2) (fun p ↦ hMean p.1 p.2.1 p.2.2)
    (fun p ↦ hSq p.1 p.2.1 p.2.2) hIndep
    (fun i j p ↦ xBlockCoeff (weightBlock W p.1) (actBlock X p.1) (ΓX p.1) (α p.1) i j p.2) _
    (act_rtn_full_entry W X Ztilde hγ hα), lossXRTN_def]
  simp_rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hIndepℓ : ProbabilityTheory.iIndepFun (fun q : Fin 16 × Fin k ↦ Ztilde ℓ q.1 q.2) P :=
    hIndep.precomp (g := fun q : Fin 16 × Fin k ↦ (ℓ, q)) (fun _ _ h ↦ by simpa using h)
  rw [← integral_frobenius_sq_rtnRandActBlock P hm (weightBlock W ℓ) (actBlock X ℓ)
      (hγ ℓ) (hα ℓ) (Ztilde ℓ) (hL2 ℓ) (hMean ℓ) (hSq ℓ) hIndepℓ,
    integral_frobenius_sq_linear_matrix (P := P) (G := fun q : Fin 16 × Fin k ↦ Ztilde ℓ q.1 q.2)
      (fun q ↦ hL2 ℓ q.1 q.2) (fun q ↦ hMean ℓ q.1 q.2) (fun q ↦ hSq ℓ q.1 q.2) hIndepℓ
      (xBlockCoeff (weightBlock W ℓ) (actBlock X ℓ) (ΓX ℓ) (α ℓ)) _
      (fun ω i j ↦ by
        rw [← actBlockError_def]
        exact act_rtn_block_entry (weightBlock W ℓ) (actBlock X ℓ) (Ztilde ℓ) (hγ ℓ) (hα ℓ) ω i j)]
  simp_rw [Fintype.sum_prod_type]

/-- Expected squared Frobenius norm of the joint first-order `W-RTN, X-RTN` error
(`𝔼‖e_W(ω) A X + W A⁻¹ e_X(ω)‖_F² = L^{W-RTN, X-RTN}`). -/
theorem integral_frobenius_sq_firstOrder_rtn {m L k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : 0 < m) (hk : 0 < k)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    {ΓW : Fin L → Fin m → ℝ} {ΓX : Fin L → Fin k → ℝ} {α : Fin L → Fin 16 → ℝ}
    (hγW : ∀ ℓ i, 0 < ΓW ℓ i) (hγX : ∀ ℓ j, 0 < ΓX ℓ j) (hα : ∀ ℓ r, α ℓ r ≠ 0)
    (Z : Fin L → Fin m → Fin 16 → Ω → ℝ) (Ztilde : Fin L → Fin 16 → Fin k → Ω → ℝ)
    (hZL2 : ∀ ℓ i r, MemLp (Z ℓ i r) 2 P) (hZMean : ∀ ℓ i r, ∫ ω, Z ℓ i r ω ∂P = 0)
    (hZSq : ∀ ℓ i r, ∫ ω, (Z ℓ i r ω) ^ 2 ∂P = 1)
    (hZtL2 : ∀ ℓ r j, MemLp (Ztilde ℓ r j) 2 P) (hZtMean : ∀ ℓ r j, ∫ ω, Ztilde ℓ r j ω ∂P = 0)
    (hZtSq : ∀ ℓ r j, ∫ ω, (Ztilde ℓ r j ω) ^ 2 ∂P = 1)
    (hIndep : ProbabilityTheory.iIndepFun
      (Sum.elim (fun p : Fin L × Fin m × Fin 16 ↦ Z p.1 p.2.1 p.2.2)
        (fun q : Fin L × Fin 16 × Fin k ↦ Ztilde q.1 q.2.1 q.2.2)) P) :
    ∫ ω, ‖weightQuantError W α (rtnRandWeight W ΓW α Z ω) * smoothingMatrix α * X +
        W * (smoothingMatrix α)⁻¹ * actQuantError X α (rtnRandAct X ΓX α Ztilde ω)‖ ^ 2 ∂P =
      lossWRTN_XRTN k W (sigmaX X) X ΓW ΓX α := by
  let cW (i : Fin m) (j : Fin k) (p : Fin L × Fin m × Fin 16) :=
    wBlockCoeff (weightBlock W p.1) (actBlock X p.1) (ΓW p.1) (α p.1) i j p.2
  let cX (i : Fin m) (j : Fin k) (q : Fin L × Fin 16 × Fin k) :=
    xBlockCoeff (weightBlock W q.1) (actBlock X q.1) (ΓX q.1) (α q.1) i j q.2
  have hIndepW := hIndep.precomp (g := Sum.inl) Sum.inl_injective
  have hIndepX := hIndep.precomp (g := Sum.inr) Sum.inr_injective
  rw [integral_frobenius_sq_linear_matrix (P := P)
    (fun s ↦ Sum.casesOn s (fun p ↦ hZL2 p.1 p.2.1 p.2.2) (fun q ↦ hZtL2 q.1 q.2.1 q.2.2))
    (fun s ↦ Sum.casesOn s (fun p ↦ hZMean p.1 p.2.1 p.2.2) (fun q ↦ hZtMean q.1 q.2.1 q.2.2))
    (fun s ↦ Sum.casesOn s (fun p ↦ hZSq p.1 p.2.1 p.2.2) (fun q ↦ hZtSq q.1 q.2.1 q.2.2))
    hIndep (fun i j ↦ Sum.elim (cW i j) (cX i j)) _
    (fun ω i j ↦ by
      rw [Matrix.add_apply, Fintype.sum_sum_type,
        weight_rtn_full_entry W X Z hγW hα ω i j, act_rtn_full_entry W X Ztilde hγX hα ω i j]; rfl)]
  simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [← integral_frobenius_sq_linear_matrix (P := P)
      (fun p : Fin L × Fin m × Fin 16 ↦ hZL2 p.1 p.2.1 p.2.2)
      (fun p ↦ hZMean p.1 p.2.1 p.2.2) (fun p ↦ hZSq p.1 p.2.1 p.2.2) hIndepW cW _
      (weight_rtn_full_entry W X Z hγW hα),
    ← integral_frobenius_sq_linear_matrix (P := P)
      (fun q : Fin L × Fin 16 × Fin k ↦ hZtL2 q.1 q.2.1 q.2.2)
      (fun q ↦ hZtMean q.1 q.2.1 q.2.2) (fun q ↦ hZtSq q.1 q.2.1 q.2.2) hIndepX cX _
      (act_rtn_full_entry W X Ztilde hγX hα),
    integral_frobenius_sq_rtnRandWeight P hk W X hγW hα Z hZL2 hZMean hZSq hIndepW,
    integral_frobenius_sq_rtnRandAct P hm W X hγX hα Ztilde hZtL2 hZtMean hZtSq hIndepX,
    lossWRTN_def, lossXRTN_def, lossWRTN_XRTN_def, Finset.sum_add_distrib]

/-! ### SIC trace/Cholesky reformulation, damped Cholesky existence, and `L^{SIC} ≤ L^{RTN}` -/

/-- Squared Frobenius norm of a real matrix as `tr(M Mᵀ)`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [frobenius_norm_sq_eq, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply, sq]

private theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← Matrix.frobenius_norm_transpose, frobenius_norm_sq_eq_trace_mul_transpose,
    Matrix.transpose_transpose]

/-- Trace reformulation `tr((e_W A X)(e_W A X)ᵀ) = k · tr(e_W A Σ_X Aᵀ e_Wᵀ)` for `k > 0`. -/
theorem trace_mul_act_transpose_eq {m L k : ℕ} (hk : 0 < k)
    (eW : Matrix (Fin m) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (α : Fin L → Fin 16 → ℝ) :
    ((eW * smoothingMatrix α * X) * (eW * smoothingMatrix α * X)ᵀ).trace =
      (k : ℝ) * (eW * smoothingMatrix α * sigmaX X * (smoothingMatrix α)ᵀ * eWᵀ).trace := by
  have hXX : X * Xᵀ = (k : ℝ) • sigmaX X := by
    rw [sigmaX_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_smul]
  calc ((eW * smoothingMatrix α * X) * (eW * smoothingMatrix α * X)ᵀ).trace
      = (eW * smoothingMatrix α * (X * Xᵀ) * (smoothingMatrix α)ᵀ * eWᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((k : ℝ) • (eW * smoothingMatrix α * sigmaX X * (smoothingMatrix α)ᵀ * eWᵀ)).trace := by
        rw [hXX]; simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = (k : ℝ) * (eW * smoothingMatrix α * sigmaX X * (smoothingMatrix α)ᵀ * eWᵀ).trace := by
        rw [Matrix.trace_smul, smul_eq_mul]

/-- Cancellation of smoothing factors in the SIC target matrix `Y = U Aᵀ (W A⁻¹)ᵀ = U Wᵀ`. -/
theorem cholesky_target_eq {m L : ℕ} (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) {α : Fin L → Fin 16 → ℝ}
    (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    U * (smoothingMatrix α)ᵀ * (W * (smoothingMatrix α)⁻¹)ᵀ = U * Wᵀ := by
  have hAt : (smoothingMatrix α)ᵀ = smoothingMatrix α := by
    rw [smoothingMatrix_def, Matrix.diagonal_transpose]
  have hAinvt : ((smoothingMatrix α)⁻¹)ᵀ = (smoothingMatrix α)⁻¹ := by
    rw [smoothingMatrix_inv hα, Matrix.diagonal_transpose]
  rw [Matrix.transpose_mul, hAt, hAinvt, Matrix.mul_assoc U (smoothingMatrix α),
    ← Matrix.mul_assoc (smoothingMatrix α) (smoothingMatrix α)⁻¹ Wᵀ,
    smoothingMatrix_mul_inv hα, Matrix.one_mul]

/-- Cholesky norm identity `‖e_W A X‖_F² = k ‖U Aᵀ e_Wᵀ‖_F²` when `Uᵀ U = Σ_X` and `k > 0`. -/
theorem frobenius_norm_sq_eq_cholesky_norm_sq {m L k : ℕ} (hk : 0 < k)
    (eW : Matrix (Fin m) (Fin (16 * L)) ℝ) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (α : Fin L → Fin 16 → ℝ) {U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ}
    (hU : Uᵀ * U = sigmaX X) :
    ‖eW * smoothingMatrix α * X‖ ^ 2 = (k : ℝ) * ‖U * (smoothingMatrix α)ᵀ * eWᵀ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose, trace_mul_act_transpose_eq hk,
    frobenius_norm_sq_eq_trace_transpose_mul (U * (smoothingMatrix α)ᵀ * eWᵀ)]
  congr 2
  rw [← hU]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- SIC least-squares target identity `k ‖U Aᵀ e_Wᵀ‖_F² = k ‖U Wᵀ - U A Ŵᵀ‖_F²`. -/
theorem cholesky_error_norm_sq_eq_target_sub {m L : ℕ} (k : ℕ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (W W_hat : Matrix (Fin m) (Fin (16 * L)) ℝ)
    {α : Fin L → Fin 16 → ℝ} (hα : ∀ ℓ r, α ℓ r ≠ 0) :
    (k : ℝ) * ‖U * (smoothingMatrix α)ᵀ * (weightQuantError W α W_hat)ᵀ‖ ^ 2 =
      (k : ℝ) * ‖U * Wᵀ - U * smoothingMatrix α * W_hatᵀ‖ ^ 2 := by
  have hAt : (smoothingMatrix α)ᵀ = smoothingMatrix α := by
    rw [smoothingMatrix_def, Matrix.diagonal_transpose]
  have hdiff : U * (smoothingMatrix α)ᵀ * (weightQuantError W α W_hat)ᵀ =
      -(U * Wᵀ - U * smoothingMatrix α * W_hatᵀ) := by
    rw [weightQuantError_def, Matrix.transpose_sub, Matrix.mul_sub, cholesky_target_eq U W hα,
      hAt, neg_sub]
  rw [hdiff, norm_neg]

/-- Positive semidefiniteness of the empirical activation second-moment matrix `Σ_X = X Xᵀ / k`. -/
theorem posSemidef_sigmaX {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : (sigmaX X).PosSemidef := by
  rw [sigmaX_def]
  have hXX : (X * Xᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose X
  exact hXX.smul (inv_nonneg.mpr (Nat.cast_nonneg k))

/-- Damped empirical second-moment matrix `Σ_X + λ I_n`. -/
def dampedSigmaX {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  SigmaX + lam • 1

theorem dampedSigmaX_def {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    dampedSigmaX SigmaX lam = SigmaX + lam • 1 := by rfl

/-- Default GPTQ/OSFP4 damping coefficient `λ = 0.01 · tr(Σ_X) / n`. -/
noncomputable def osfp4Damping {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 100 : ℝ) * SigmaX.trace / (n : ℝ)

theorem osfp4Damping_def {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    osfp4Damping SigmaX = (1 / 100 : ℝ) * SigmaX.trace / (n : ℝ) := by rfl

/-- Strict positivity of `osfp4Damping (sigmaX X)` for `X ≠ 0`, `n > 0`, and `k > 0`. -/
theorem osfp4Damping_pos {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hn : 0 < n) (hk : 0 < k) (hX : X ≠ 0) : 0 < osfp4Damping (sigmaX X) := by
  have hXX_psd : (X * Xᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose X
  have htr_ne : (X * Xᵀ).trace ≠ 0 := fun h0 ↦
    hX (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by simpa using h0))
  have htr_pos : 0 < (X * Xᵀ).trace := lt_of_le_of_ne' hXX_psd.trace_nonneg htr_ne
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [osfp4Damping_def, sigmaX_def, Matrix.trace_smul, smul_eq_mul]; positivity

/-- Positive definiteness of the OSFP4 damped second-moment matrix `Σ_X + λ I_n`. -/
theorem posDef_dampedSigmaX_osfp4 {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hn : 0 < n) (hk : 0 < k) (hX : X ≠ 0) :
    (dampedSigmaX (sigmaX X) (osfp4Damping (sigmaX X))).PosDef := by
  rw [dampedSigmaX_def]
  exact Matrix.PosDef.posSemidef_add (posSemidef_sigmaX X)
    (Matrix.PosDef.one.smul (osfp4Damping_pos hn hk hX))

/-- Existence of an upper-triangular Cholesky factor `U` with positive diagonal satisfying
`Uᵀ U = S` for any positive-definite real matrix `S : Matrix (Fin n) (Fin n) ℝ`. -/
theorem exists_upperTriangular_cholesky {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      U.IsUpperTriangular ∧ (∀ t : Fin n, 0 < U t t) ∧ Uᵀ * U = S := by
  rcases n with _ | n
  · exact ⟨0, Matrix.blockTriangular_zero, fun t ↦ Fin.elim0 t, Matrix.ext fun i ↦ Fin.elim0 i⟩
  · have hUnit : IsUnit (LDL.lowerInv hS) := isUnit_of_invertible (LDL.lowerInv hS)
    have hDiagPD : (LDL.diag hS).PosDef := by
      rw [LDL.diag_eq_lowerInv_conj hS, ← Matrix.star_eq_conjTranspose]
      exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hUnit).mpr hS
    have hd_pos : ∀ t : Fin (n + 1), 0 < LDL.diagEntries hS t :=
      Matrix.posDef_diagonal_iff.mp hDiagPD
    let s : Fin (n + 1) → ℝ := fun t ↦ Real.sqrt (LDL.diagEntries hS t)
    let U₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal s * (LDL.lower hS)ᵀ
    have hLt_upper : (LDL.lower hS)ᵀ.IsUpperTriangular :=
      fun i j hij ↦ LDL.isLowerTriangular_lower hS hij
    have hU₀_upper : U₀.IsUpperTriangular := (Matrix.blockTriangular_diagonal s).mul hLt_upper
    have hU₀_prod : U₀ᵀ * U₀ = S := by
      calc U₀ᵀ * U₀
          = LDL.lower hS * (Matrix.diagonal s * Matrix.diagonal s) * (LDL.lower hS)ᵀ := by
            simp only [U₀, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = LDL.lower hS * LDL.diag hS * (LDL.lower hS)ᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hss : (fun t ↦ s t * s t) = LDL.diagEntries hS :=
              funext fun t ↦ by simpa [s, sq] using Real.sq_sqrt (hd_pos t).le
            rw [hss, ← Matrix.conjTranspose_eq_transpose_of_trivial]; rfl
        _ = S := LDL.lower_conj_diag hS
    have hU₀_det_ne : U₀.det ≠ 0 := fun hdet0 ↦
      hS.det_pos.ne' (by rw [← hU₀_prod, Matrix.det_mul, Matrix.det_transpose, hdet0, zero_mul])
    have hU₀_diag_ne : ∀ t : Fin (n + 1), U₀ t t ≠ 0 := hU₀_upper.det_ne_zero_iff.mp hU₀_det_ne
    let ε : Fin (n + 1) → ℝ := fun t ↦ if 0 < U₀ t t then 1 else -1
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal ε * U₀
    refine ⟨U, (Matrix.blockTriangular_diagonal ε).mul hU₀_upper, fun t ↦ ?_, ?_⟩
    · simp only [U, Matrix.diagonal_mul, ε]
      rcases lt_trichotomy 0 (U₀ t t) with ht | ht | ht
      · simp [ht]
      · exact False.elim (hU₀_diag_ne t ht.symm)
      · simp [not_lt.mpr ht.le]; linarith
    · have hε_sq : Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := Fin (n + 1)) (α := ℝ) with t
        simp only [ε]; split_ifs <;> norm_num
      calc Uᵀ * U = U₀ᵀ * (Matrix.diagonal ε * Matrix.diagonal ε) * U₀ := by
            simp only [U, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = S := by rw [hε_sq, Matrix.mul_one, hU₀_prod]

private theorem sq_diag_le_of_transpose_mul_self {n : ℕ} {U SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = SigmaX) (t : Fin n) : (U t t) ^ 2 ≤ SigmaX t t := by
  have hdiag : SigmaX t t = ∑ s : Fin n, (U s t) ^ 2 := by
    rw [← hU, Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by simp [sq]
  rw [hdiag]; exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (U s t)) (Finset.mem_univ t)

/-- Unconditional Cholesky diagonal domination `U_ℓ(r)² ≤ Σ_X(blockIdx ℓ r, blockIdx ℓ r)`. -/
theorem choleskyBlockDiag_sq_le {L : ℕ} {U SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ}
    (hU : Uᵀ * U = SigmaX) (ℓ : Fin L) (r : Fin 16) :
    (choleskyBlockDiag U ℓ r) ^ 2 ≤ SigmaX (blockIdx ℓ r) (blockIdx ℓ r) := by
  rw [choleskyBlockDiag_apply]
  exact sq_diag_le_of_transpose_mul_self hU (blockIdx ℓ r)

/-- Per-block domination `L^{SIC}_{W_ℓ} ≤ L^{RTN}_{W_ℓ}` whenever `Uᵀ U = Σ_X`. -/
theorem lossWSICBlock_le_lossWRTNBlock {m L : ℕ} (k : ℕ)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) {U SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ}
    (hU : Uᵀ * U = SigmaX) (γW : Fin m → ℝ) (αℓ : Fin 16 → ℝ) (ℓ : Fin L) :
    lossWSICBlock k Wℓ (choleskyBlockDiag U ℓ) γW αℓ ≤
      lossWRTNBlock k Wℓ (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) γW αℓ := by
  rw [lossWSICBlock_def, lossWRTNBlock_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (Nat.cast_nonneg k)
  exact mul_le_mul_of_nonneg_right (choleskyBlockDiag_sq_le hU ℓ r)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (phi_nonneg_aux _))

/-- Total weight loss domination `L^{W-SIC} ≤ L^{W-RTN}` whenever `Uᵀ U = Σ_X`. -/
theorem lossWSIC_le_lossWRTN {m L : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    {U SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ} (hU : Uᵀ * U = SigmaX)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) :
    lossWSIC k W U ΓW α ≤ lossWRTN k W SigmaX ΓW α := by
  rw [lossWSIC_def, lossWRTN_def]
  exact Finset.sum_le_sum fun ℓ _ ↦
    lossWSICBlock_le_lossWRTNBlock k (weightBlock W ℓ) hU (ΓW ℓ) (α ℓ) ℓ

/-- Joint loss domination `L^{W-SIC, X-RTN} ≤ L^{W-RTN, X-RTN}` whenever `Uᵀ U = Σ_X`. -/
theorem lossWSIC_XRTN_le_lossWRTN_XRTN {m L k : ℕ} (kCal : ℕ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) {U SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ}
    (hU : Uᵀ * U = SigmaX) (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ) :
    lossWSIC_XRTN kCal W U X ΓW ΓX α ≤ lossWRTN_XRTN kCal W SigmaX X ΓW ΓX α := by
  rw [lossWSIC_XRTN_def, lossWRTN_XRTN_def]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  linarith [lossWSICBlock_le_lossWRTNBlock kCal (weightBlock W ℓ) hU (ΓW ℓ) (α ℓ) ℓ]

/-! ### Sharp Cholesky prediction-variance conditioning and 16D Gaussian counterexample -/

/-- Standard `n`-dimensional Gaussian product measure `⨂_{t=1}^n N(0, 1)` on `Fin n → ℝ`. -/
noncomputable def stdGaussianPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)

theorem stdGaussianPiMeasure_def (n : ℕ) :
    stdGaussianPiMeasure n =
      Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) := by rfl

private local instance instIsProbabilityMeasureStdGaussianPi (n : ℕ) :
    IsProbabilityMeasure (stdGaussianPiMeasure n) := by
  rw [stdGaussianPiMeasure_def]; infer_instance

private theorem stdGaussianPi_memLp_two (n : ℕ) (a : Fin n) :
    MemLp (fun ω : Fin n → ℝ ↦ ω a) 2 (stdGaussianPiMeasure n) := by
  rw [stdGaussianPiMeasure_def]
  exact (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (MeasureTheory.measurePreserving_eval _ a)

private theorem stdGaussianPi_mean_zero (n : ℕ) (a : Fin n) :
    ∫ ω, ω a ∂stdGaussianPiMeasure n = 0 := by
  rw [stdGaussianPiMeasure_def, MeasureTheory.integral_eval]; simp

private theorem stdGaussianPi_sq_one (n : ℕ) (a : Fin n) :
    ∫ ω, (ω a) ^ 2 ∂stdGaussianPiMeasure n = 1 := by
  rw [stdGaussianPiMeasure_def]
  have heval := MeasureTheory.integral_comp_eval
    (μ := fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) (i := a)
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
  exact heval.trans (by simpa using hvar)

private theorem stdGaussianPi_iIndepFun (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun a (ω : Fin n → ℝ) ↦ ω a) (stdGaussianPiMeasure n) := by
  rw [stdGaussianPiMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)

/-- Centered `ℝ^n`-valued Gaussian vector `X_G(ω) = Uᵀ ω` on `Fin n → ℝ`. -/
def choleskyGaussianVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ) : Fin n → ℝ :=
  Uᵀ *ᵥ ω

theorem choleskyGaussianVec_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ) :
    choleskyGaussianVec U ω = Uᵀ *ᵥ ω := by rfl

@[simp]
theorem choleskyGaussianVec_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ)
    (t : Fin n) : choleskyGaussianVec U ω t = ∑ a : Fin n, U a t * ω a := by
  simp [choleskyGaussianVec, Matrix.mulVec, dotProduct]

/-- `choleskyGaussianVec U` has a genuine multivariate Gaussian law under `stdGaussianPiMeasure n`.
-/
theorem hasGaussianLaw_choleskyGaussianVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    ProbabilityTheory.HasGaussianLaw (choleskyGaussianVec U) (stdGaussianPiMeasure n) := by
  have hLaw : ProbabilityTheory.HasLaw (WithLp.toLp 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussianPiMeasure n) :=
    ⟨by fun_prop, by rw [stdGaussianPiMeasure_def]; exact ProbabilityTheory.map_pi_eq_stdGaussian⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    ((Matrix.mulVecLin Uᵀ).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap).toContinuousLinearMap
  have hcomp : L ∘ WithLp.toLp 2 = choleskyGaussianVec U := by
    ext ω t; simp [L, choleskyGaussianVec, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [← hcomp]
  exact hLaw.hasGaussianLaw.map_of_measurable L L.continuous.measurable

/-- Every coordinate of `choleskyGaussianVec U` has mean zero under `stdGaussianPiMeasure n`. -/
theorem integral_choleskyGaussianVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    ∫ ω, choleskyGaussianVec U ω t ∂stdGaussianPiMeasure n = 0 := by
  simp_rw [choleskyGaussianVec_apply]
  rw [integral_finsetSum]
  · simp [integral_const_mul, stdGaussianPi_mean_zero]
  · exact fun a _ ↦ ((stdGaussianPi_memLp_two n a).integrable one_le_two).const_mul (U a t)

/-- Exact second-moment / covariance identity `𝔼[X_G(s) X_G(t)] = Σ_X(s, t)` when `Uᵀ U = Σ_X`.
-/
theorem covariance_choleskyGaussianVec {n : ℕ} {U SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = SigmaX) (s t : Fin n) :
    ∫ ω, choleskyGaussianVec U ω s * choleskyGaussianVec U ω t ∂stdGaussianPiMeasure n =
      SigmaX s t := by
  simp_rw [choleskyGaussianVec_apply]
  rw [integral_mul_sum_of_orthonormal_indep (stdGaussianPi_memLp_two n)
    (stdGaussianPi_mean_zero n) (stdGaussianPi_sq_one n) (stdGaussianPi_iIndepFun n), ← hU,
    Matrix.mul_apply]; simp

private theorem sum_fin_lt_eq_gt {n : ℕ} (t : Fin n) (f : Fin n → ℝ)
    (hgt : ∀ a : Fin n, t < a → f a = 0) :
    ∑ a : Fin n, f a = f t + ∑ a : {a : Fin n // a < t}, f a.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ a < t)]
  have hlt : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a < t), f a =
      ∑ a : {a : Fin n // a < t}, f a.1 :=
    Finset.sum_subtype (Finset.univ.filter (fun a : Fin n ↦ a < t))
      (p := fun a : Fin n ↦ a < t) (fun _ ↦ by simp) f
  have hge : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ a < t), f a = f t := by
    have hmem : t ∈ Finset.univ.filter (fun a : Fin n ↦ ¬ a < t) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : ∑ a ∈ (Finset.univ.filter (fun a : Fin n ↦ ¬ a < t)).erase t, f a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ hgt a ?_
      rcases Finset.mem_erase.mp ha with ⟨hne, hfilt⟩
      exact lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hfilt).2) hne.symm
    rw [herase, add_zero]
  rw [hlt, hge, add_comm]

private theorem cholesky_linear_pred_mse_from_lt_eq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_tri : U.IsUpperTriangular) (t : Fin n) (w : {s : Fin n // s < t} → ℝ) :
    ∫ ω, (choleskyGaussianVec U ω t -
        ∑ s : {s : Fin n // s < t}, w s * choleskyGaussianVec U ω s.1) ^ 2
      ∂stdGaussianPiMeasure n =
      (U t t) ^ 2 +
        ∑ a : {a : Fin n // a < t},
          (U a.1 t - ∑ s : {s : Fin n // s < t}, U a.1 s.1 * w s) ^ 2 := by
  let d : Fin n → ℝ := fun a ↦
    if a < t then U a t - ∑ s : {s : Fin n // s < t}, U a s.1 * w s
    else if a = t then U t t else 0
  have hres (ω : Fin n → ℝ) :
      choleskyGaussianVec U ω t - ∑ s : {s : Fin n // s < t}, w s * choleskyGaussianVec U ω s.1 =
        ∑ a : Fin n, d a * ω a := by
    rw [choleskyGaussianVec_apply]
    have hswap : ∑ s : {s : Fin n // s < t}, w s * choleskyGaussianVec U ω s.1 =
        ∑ a : Fin n, (∑ s : {s : Fin n // s < t}, U a s.1 * w s) * ω a := by
      simp_rw [choleskyGaussianVec_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases lt_trichotomy a t with hat | rfl | hta
    · simp [d, hat, sub_mul]
    · have h0 : ∑ s : {s : Fin n // s < a}, U a s.1 * w s = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hU_tri s.2, zero_mul]
      simp [d, h0]
    · have h0 : ∑ s : {s : Fin n // s < t}, U a s.1 * w s = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hU_tri (s.2.trans hta), zero_mul]
      simp [d, not_lt.mpr hta.le, hta.ne', hU_tri hta, h0]
  simp_rw [hres]
  rw [integral_sq_sum_of_orthonormal_indep (stdGaussianPi_memLp_two n)
    (stdGaussianPi_mean_zero n) (stdGaussianPi_sq_one n) (stdGaussianPi_iIndepFun n),
    sum_fin_lt_eq_gt t (fun a ↦ (d a) ^ 2) (fun a hta ↦ by simp [d, not_lt.mpr hta.le, hta.ne'])]
  congr 1
  · simp [d]
  · exact Finset.sum_congr rfl fun a _ ↦ by simp [d, a.2]

/-- `(U t t)²` lower-bounds the linear prediction MSE of coordinate `t` from `{s : Fin n // s < t}`
for any upper-triangular factor `U`. -/
theorem sq_diag_le_linear_pred_mse_from_lt {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_tri : U.IsUpperTriangular) (t : Fin n) (w : {s : Fin n // s < t} → ℝ) :
    (U t t) ^ 2 ≤
      ∫ ω, (choleskyGaussianVec U ω t -
          ∑ s : {s : Fin n // s < t}, w s * choleskyGaussianVec U ω s.1) ^ 2
        ∂stdGaussianPiMeasure n := by
  rw [cholesky_linear_pred_mse_from_lt_eq hU_tri t w]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `(U t t)²` lower-bounds the MSE of coordinate `t` from any `L²`-measurable predictor `g` of the
preceding coordinates `{s : Fin n // s < t}` for any upper-triangular factor `U`. -/
theorem sq_diag_le_measurable_pred_mse_from_lt {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_tri : U.IsUpperTriangular) (t : Fin n)
    {g : ({s : Fin n // s < t} → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_L2 : MemLp (fun ω ↦ g (fun s ↦ choleskyGaussianVec U ω s.1)) 2
      (stdGaussianPiMeasure n)) :
    (U t t) ^ 2 ≤
      ∫ ω, (choleskyGaussianVec U ω t -
          g (fun s ↦ choleskyGaussianVec U ω s.1)) ^ 2
        ∂stdGaussianPiMeasure n := by
  let S : Finset (Fin n) := Finset.univ.filter (· < t)
  let T : Finset (Fin n) := {t}
  have hST : Disjoint S T := by rw [Finset.disjoint_singleton_right]; simp [S]
  have hind_ST := ProbabilityTheory.iIndepFun.indepFun_finset S T hST
    (stdGaussianPi_iIndepFun n) (fun a ↦ measurable_pi_apply a)
  let eS : {a : Fin n // a < t} ≃ S :=
    { toFun a := ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
      invFun a := ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let φ : (S → ℝ) → ℝ := fun u ↦
    (∑ a : {a : Fin n // a < t}, U a.1 t * u (eS a)) -
      g (fun s : {s : Fin n // s < t} ↦ ∑ a : {a : Fin n // a < t}, U a.1 s.1 * u (eS a))
  have hφ_meas : Measurable φ := by
    refine Measurable.sub ?_ (hg_meas.comp ?_)
    · exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (measurable_pi_apply (eS a))
    · rw [measurable_pi_iff]
      exact fun s ↦ Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul (measurable_pi_apply (eS a))
  let Y : (Fin n → ℝ) → ℝ := fun ω ↦ φ (fun a : S ↦ ω a.1)
  have hind_Y : IndepFun Y (fun ω : Fin n → ℝ ↦ ω t) (stdGaussianPiMeasure n) := by
    simpa only [Function.comp_def] using
      hind_ST.comp hφ_meas (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩)
  have hXg_lt (ω : Fin n → ℝ) (s : {s : Fin n // s < t}) :
      choleskyGaussianVec U ω s.1 = ∑ a : {a : Fin n // a < t}, U a.1 s.1 * ω a.1 := by
    rw [choleskyGaussianVec_apply,
      sum_fin_lt_eq_gt t _ (fun a hta ↦ by rw [hU_tri (s.2.trans hta), zero_mul]),
      hU_tri s.2, zero_mul, zero_add]
  have hXg_t (ω : Fin n → ℝ) :
      choleskyGaussianVec U ω t = U t t * ω t + ∑ a : {a : Fin n // a < t}, U a.1 t * ω a.1 := by
    rw [choleskyGaussianVec_apply,
      sum_fin_lt_eq_gt t _ (fun a hta ↦ by rw [hU_tri hta, zero_mul])]
  have hY_L2 : MemLp Y 2 (stdGaussianPiMeasure n) := by
    have hsum_L2 : MemLp (fun ω : Fin n → ℝ ↦ ∑ a : {a : Fin n // a < t}, U a.1 t * ω a.1) 2
        (stdGaussianPiMeasure n) :=
      memLp_finsetSum Finset.univ fun a _ ↦ (stdGaussianPi_memLp_two n a.1).const_mul (U a.1 t)
    have hg_L2' : MemLp (fun ω : Fin n → ℝ ↦
        g (fun s : {s : Fin n // s < t} ↦ ∑ a : {a : Fin n // a < t}, U a.1 s.1 * ω a.1)) 2
        (stdGaussianPiMeasure n) := by
      convert hg_L2 using 1; ext ω; congr 1; ext s; exact (hXg_lt ω s).symm
    exact hsum_L2.sub hg_L2'
  have hWt_L2 := stdGaussianPi_memLp_two n t
  let f₁ : (Fin n → ℝ) → ℝ := fun ω ↦ (U t t) ^ 2 * (ω t) ^ 2
  let f₂ : (Fin n → ℝ) → ℝ := fun ω ↦ (2 * U t t) * (Y ω * ω t)
  let f₁₂ : (Fin n → ℝ) → ℝ := fun ω ↦ f₁ ω + f₂ ω
  let f₃ : (Fin n → ℝ) → ℝ := fun ω ↦ (Y ω) ^ 2
  have hexp : (fun ω : Fin n → ℝ ↦
      (choleskyGaussianVec U ω t - g (fun s ↦ choleskyGaussianVec U ω s.1)) ^ 2) =
      fun ω ↦ f₁₂ ω + f₃ ω := by
    ext ω
    have hg_eq : g (fun s ↦ choleskyGaussianVec U ω s.1) =
        g (fun s : {s : Fin n // s < t} ↦ ∑ a : {a : Fin n // a < t}, U a.1 s.1 * ω a.1) := by
      congr 1; ext s; exact hXg_lt ω s
    rw [hXg_t ω, hg_eq]; dsimp [f₁₂, f₁, f₂, f₃, Y, φ, eS]; ring
  have hf₁ : Integrable f₁ (stdGaussianPiMeasure n) := hWt_L2.integrable_sq.const_mul _
  have hf₂ : Integrable f₂ (stdGaussianPiMeasure n) :=
    (hind_Y.integrable_mul (hY_L2.integrable one_le_two)
      (hWt_L2.integrable one_le_two)).const_mul _
  have hf₁₂ : Integrable f₁₂ (stdGaussianPiMeasure n) := hf₁.add hf₂
  rw [hexp, integral_add hf₁₂ hY_L2.integrable_sq]
  dsimp only [f₁₂]
  rw [integral_add hf₁ hf₂]
  dsimp only [f₁, f₂, f₃]
  rw [integral_const_mul, integral_const_mul, stdGaussianPi_sq_one n t, mul_one,
    hind_Y.integral_fun_mul_eq_mul_integral hY_L2.aestronglyMeasurable
      hWt_L2.aestronglyMeasurable,
    stdGaussianPi_mean_zero n t, mul_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg (Y ω))

/-- Attainment of `(U t t)²` by a linear predictor of coordinate `t` from `{s : Fin n // s < t}`
whenever the preceding diagonal entries `{U s s : s < t}` are nonzero. -/
theorem exists_linear_pred_mse_from_lt_eq_sq_diag {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_tri : U.IsUpperTriangular) (t : Fin n) (hU_diag : ∀ s : Fin n, s < t → U s s ≠ 0) :
    ∃ w : {s : Fin n // s < t} → ℝ,
      ∫ ω, (choleskyGaussianVec U ω t -
          ∑ s : {s : Fin n // s < t}, w s * choleskyGaussianVec U ω s.1) ^ 2
        ∂stdGaussianPiMeasure n = (U t t) ^ 2 := by
  let M : Matrix {s : Fin n // s < t} {s : Fin n // s < t} ℝ := fun a s ↦ U a.1 s.1
  have hM_tri : M.IsUpperTriangular := fun a s hsa ↦ hU_tri hsa
  have hM_unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (hM_tri.det_ne_zero_iff.mpr fun s ↦ hU_diag s.1 s.2)
  let rhs : {s : Fin n // s < t} → ℝ := fun a ↦ U a.1 t
  refine ⟨M⁻¹ *ᵥ rhs, ?_⟩
  rw [cholesky_linear_pred_mse_from_lt_eq hU_tri t (M⁻¹ *ᵥ rhs)]
  have hzero : ∑ a : {a : Fin n // a < t},
      (U a.1 t - ∑ s : {s : Fin n // s < t}, U a.1 s.1 * (M⁻¹ *ᵥ rhs) s) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hsolve : ∑ s : {s : Fin n // s < t}, U a.1 s.1 * (M⁻¹ *ᵥ rhs) s = U a.1 t := by
      change (M *ᵥ (M⁻¹ *ᵥ rhs)) a = rhs a
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    rw [hsolve, sub_self, zero_pow two_ne_zero]
  rw [hzero, add_zero]

/-- Explicit `16 × 16` upper-triangular Cholesky factor `U` (`L = 1`, `n = 16`) with unit diagonal
and off-diagonal coupling `U(0, 1) = 1`. -/
def choleskyCounterexampleU : Matrix (Fin (16 * 1)) (Fin (16 * 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

theorem choleskyCounterexampleU_def :
    choleskyCounterexampleU =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Explicit `16 × 16` calibration activation matrix `X = 4 Uᵀ` (`k = 16`) with `Σ_X = Uᵀ U`. -/
def choleskyCounterexampleCalib : Matrix (Fin (16 * 1)) (Fin 16) ℝ :=
  (4 : ℝ) • choleskyCounterexampleUᵀ

theorem choleskyCounterexampleCalib_def :
    choleskyCounterexampleCalib = (4 : ℝ) • choleskyCounterexampleUᵀ := by rfl

private theorem sum_fin16_pair (f : Fin (16 * 1) → ℝ)
    (hf : ∀ a : Fin (16 * 1), a ≠ 0 → a ≠ 1 → f a = 0) :
    ∑ a : Fin (16 * 1), f a = f 0 + f 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (16 * 1)))]
  have h1 : (1 : Fin (16 * 1)) ∈ Finset.univ.erase (0 : Fin (16 * 1)) := by decide
  rw [← Finset.add_sum_erase _ _ h1]
  have herase : ∑ a ∈ (Finset.univ.erase (0 : Fin (16 * 1))).erase 1, f a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rcases Finset.mem_erase.mp ha with ⟨ha1, ha0⟩
    exact hf a (Finset.ne_of_mem_erase ha0) ha1
  rw [herase, add_zero]

/-- Genuine 16D (`L = 1`, `n = 16`, `k = 16`) Gaussian counterexample showing that for
upper-triangular `U` with `Uᵀ U = Σ_X`, predicting coordinate `t = 0` from `{s // 0 < s}` achieves
MSE `1 / 2 < 1 = U(0, 0)²`, while `(U_0(0))² ≤ σ²_{X_0}(0)` holds. -/
theorem choleskyCounterexample_refutes_future_conditioning :
    (sigmaX choleskyCounterexampleCalib).PosDef ∧
      choleskyCounterexampleU.IsUpperTriangular ∧
      (∀ t : Fin (16 * 1), 0 < choleskyCounterexampleU t t) ∧
      choleskyCounterexampleUᵀ * choleskyCounterexampleU =
        sigmaX choleskyCounterexampleCalib ∧
      ProbabilityTheory.HasGaussianLaw (choleskyGaussianVec choleskyCounterexampleU)
        (stdGaussianPiMeasure (16 * 1)) ∧
      (∀ s t : Fin (16 * 1),
        ∫ ω, choleskyGaussianVec choleskyCounterexampleU ω s *
            choleskyGaussianVec choleskyCounterexampleU ω t ∂stdGaussianPiMeasure (16 * 1) =
          sigmaX choleskyCounterexampleCalib s t) ∧
      (choleskyBlockDiag choleskyCounterexampleU 0 0) ^ 2 ≤
        sigmaXBlockSq (actBlock choleskyCounterexampleCalib 0) 0 ∧
      ∃ c : {s : Fin (16 * 1) // (0 : Fin (16 * 1)) < s} → ℝ,
        ∫ ω, (choleskyGaussianVec choleskyCounterexampleU ω 0 -
            ∑ s : {s : Fin (16 * 1) // (0 : Fin (16 * 1)) < s},
              c s * choleskyGaussianVec choleskyCounterexampleU ω s.1) ^ 2
          ∂stdGaussianPiMeasure (16 * 1) = 1 / 2 ∧
        (1 / 2 : ℝ) < (choleskyCounterexampleU 0 0) ^ 2 := by
  have hTri : choleskyCounterexampleU.IsUpperTriangular := fun i j hji ↦ by
    have hij : i ≠ j := ne_of_gt hji
    have hnot01 : ¬ (i = 0 ∧ j = 1) := by rintro ⟨rfl, rfl⟩; exact absurd hji (by decide)
    simp [choleskyCounterexampleU, hij, hnot01]
  have hDiag1 : ∀ t, choleskyCounterexampleU t t = 1 := fun t ↦ by simp [choleskyCounterexampleU]
  have hDiagPos : ∀ t, 0 < choleskyCounterexampleU t t := fun t ↦ by rw [hDiag1 t]; norm_num
  have hFactor : choleskyCounterexampleUᵀ * choleskyCounterexampleU =
      sigmaX choleskyCounterexampleCalib := by
    rw [sigmaX_def, choleskyCounterexampleCalib_def, Matrix.transpose_smul,
      Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]; norm_num
  have hInj : Function.Injective choleskyCounterexampleU.mulVec :=
    Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (isUnit_iff_ne_zero.mpr (hTri.det_ne_zero_iff.mpr fun t ↦ (hDiagPos t).ne')))
  have hPosDef : (sigmaX choleskyCounterexampleCalib).PosDef := by
    rw [← hFactor]; simpa using Matrix.PosDef.conjTranspose_mul_self choleskyCounterexampleU hInj
  have hDom : (choleskyBlockDiag choleskyCounterexampleU 0 0) ^ 2 ≤
      sigmaXBlockSq (actBlock choleskyCounterexampleCalib 0) 0 := by
    rw [sigmaXBlockSq_eq_sigmaX_diag]; exact choleskyBlockDiag_sq_le hFactor 0 0
  refine ⟨hPosDef, hTri, hDiagPos, hFactor,
    hasGaussianLaw_choleskyGaussianVec choleskyCounterexampleU,
    fun s t ↦ covariance_choleskyGaussianVec hFactor s t, hDom, ?_⟩
  let s1 : {s : Fin (16 * 1) // (0 : Fin (16 * 1)) < s} := ⟨1, by decide⟩
  let c : {s : Fin (16 * 1) // (0 : Fin (16 * 1)) < s} → ℝ :=
    fun s ↦ if s = s1 then (1 / 2 : ℝ) else 0
  refine ⟨c, ?_, by rw [hDiag1 0]; norm_num⟩
  let d : Fin (16 * 1) → ℝ := fun a ↦
    if a = 0 then (1 / 2 : ℝ) else if a = 1 then -(1 / 2 : ℝ) else 0
  have hres (ω : Fin (16 * 1) → ℝ) :
      choleskyGaussianVec choleskyCounterexampleU ω 0 -
        ∑ s, c s * choleskyGaussianVec choleskyCounterexampleU ω s.1 =
        ∑ a, d a * ω a := by
    have hX0 : choleskyGaussianVec choleskyCounterexampleU ω 0 = ω 0 := by
      rw [choleskyGaussianVec_apply, sum_fin16_pair _ fun a ha0 _ ↦ by
        rw [hTri (Fin.pos_of_ne_zero ha0), zero_mul]]
      rw [hDiag1 0, hTri (by decide : (0 : Fin (16 * 1)) < 1)]; ring
    have hX1 : choleskyGaussianVec choleskyCounterexampleU ω 1 = ω 0 + ω 1 := by
      rw [choleskyGaussianVec_apply, sum_fin16_pair _ fun a ha0 ha1 ↦ by
        have h1a : (1 : Fin (16 * 1)) < a := by revert a ha0 ha1; decide
        rw [hTri h1a, zero_mul]]
      have h01 : choleskyCounterexampleU 0 1 = 1 := by simp [choleskyCounterexampleU]
      rw [h01, hDiag1 1]; ring
    have hcsum : ∑ s, c s * choleskyGaussianVec choleskyCounterexampleU ω s.1 =
        (1 / 2 : ℝ) * choleskyGaussianVec choleskyCounterexampleU ω 1 := by simp [c, s1]
    have hdsum : ∑ a, d a * ω a = (1 / 2 : ℝ) * ω 0 + -(1 / 2 : ℝ) * ω 1 := by
      rw [sum_fin16_pair _ fun a ha0 ha1 ↦ by simp [d, ha0, ha1]]
      have hd0 : d 0 = 1 / 2 := by simp [d]
      have hd1 : d 1 = -(1 / 2) := by simp [d]
      rw [hd0, hd1]
    rw [hcsum, hX0, hX1, hdsum]; ring
  simp_rw [hres]
  rw [integral_sq_sum_of_orthonormal_indep (stdGaussianPi_memLp_two (16 * 1))
    (stdGaussianPi_mean_zero (16 * 1)) (stdGaussianPi_sq_one (16 * 1))
    (stdGaussianPi_iIndepFun (16 * 1)),
    sum_fin16_pair _ fun a ha0 ha1 ↦ by simp [d, ha0, ha1]]
  simp [d]; norm_num

end Papers.arxiv_2610_08231
