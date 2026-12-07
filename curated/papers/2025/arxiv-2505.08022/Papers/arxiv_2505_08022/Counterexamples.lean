module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, H. Lexie Yang, Stefan
   Schnake, "Dynamical Low-Rank Compression of Neural Networks with Robustness under Adversarial
   Attacks", arXiv:2505.08022 (v1), https://arxiv.org/abs/2505.08022. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08022.ConvolutionalTucker
public import Papers.arxiv_2505_08022.DynamicalLowRank
public import Papers.arxiv_2505_08022.Sensitivity
public import Papers.arxiv_2505_08022.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Benchmarks and Source Discrepancy Counterexamples

This module verifies that the main definitions, propositions, algorithmic constructions, and 2D
convolutional Tucker factorizations of Schotthöfer, Yang, and Schnake (`arXiv:2505.08022v1`) are
jointly inhabited on concrete non-degenerate matrices, smooth trajectories on the differentiable
locus $\mathcal{R}(S(\tau)) > 0$, and 4-way convolutional tensors, and compiles sharp
counterexamples on canonical `Matrix` / `EuclideanSpace` carriers for the five statement
discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- **Intended-domain non-vacuity benchmarks**:
  - `Papers.«arxiv-2505.08022».diagTwoOne_hasGradientAt_and_cond_bound`: `S = diag(2, 1)` on
    `Fin 2` simultaneously satisfies `IsUnit S`, `robustnessRegularizer S ≠ 0`, Proposition 1
    (`hasGradientAt_robustnessRegularizer`), and Proposition 2 (`l2CondNumber_le_exp_regularizer`).
  - `Papers.«arxiv-2505.08022».stability_gradient_flow_smooth_nontrivial`: smooth nonsingular
    trajectory `S(τ) = diag(2 + e^{-3τ/2}, 1)` on `[0, 1]` with `M = diag(3, 1/2)` and
    `β = 1 / (2 √2) > 0`, staying strictly inside the smooth locus `robustnessRegularizer (S τ) > 0`
    and solving the genuine Fréchet gradient flow `S' τ = -gradient (objectiveJ β M) (S τ)` while
    inhabiting `stability_estimate_gradient_flow` with strict inequality `<`.
  - `Papers.«arxiv-2505.08022».augmented_reconstruct_givens_rect`: `3 × 2` rectangular Givens
    orthonormal basis embedding reconstructed via `augmented_reconstruct_eq`.
  - `Papers.«arxiv-2505.08022».conv_tucker_givens_nontrivial`: `3 × 3 × 2 × 2` 2D convolutional
    layer compressed to latent ranks `rO = rI = 2` with non-identity Givens factor bases,
    verifying `isOrthogonal_convTuckerDecomp`, `convContract2D_tucker_eq_prolong_latent_retract`,
    and positive `convRobustnessRegularizer`.
- **Source discrepancy counterexamples**:
  - `Papers.«arxiv-2505.08022».erratum_grad_not_fderiv_at_zero_regularizer`: `R` is not Fréchet
    differentiable at `S = I_2` where `R(I_2) = 0` (`output.tex:261-263`).
  - `Papers.«arxiv-2505.08022».erratum_sensitivity_fails_off_orthogonal_ker`: low-rank factorized
    weight `W = U S Vᵀ = diag(1, 0)` with orthonormal-column `U, V : Matrix (Fin 2) (Fin 1) ℝ` and
    invertible `S = 1 : Matrix (Fin 1) (Fin 1) ℝ` violates `S(W, x, δ) ≤ κ(W)` when `x ∉ (ker W)ᗮ`
    (`output.tex:173,187`).
  - `Papers.«arxiv-2505.08022».erratum_regularizer_not_invariant_rect_orthonormal`: rectangular
    orthonormal-column `U : Matrix (Fin 3) (Fin 2) ℝ` satisfies `R(U I_2 Uᵀ)² = 2 / 3 ≠ R(I_2)²`
    (`output.tex:355,390`).
  - `Papers.«arxiv-2505.08022».erratum_trace_identity_transpose_order`: invertible `2 × 2`
    matrices `A, B, C, D` satisfy `⟪A * B, C * D⟫_ℝ ≠ ⟪B, C * D * Aᵀ⟫_ℝ` while
    `⟪A * B, C * D⟫_ℝ = ⟪B, Aᵀ * C * D⟫_ℝ = ⟪Cᵀ * A * B, D⟫_ℝ` (`output.tex:936`).
  - `Papers.«arxiv-2505.08022».erratum_stability_strict_lt`: strict inequality `<` holds on a
    smooth nonsingular Fréchet gradient-flow solution where `output.tex:1046` prints `=`.

## Source correspondence

- `output.tex` (`arXiv:2505.08022v1`):
  - Section 2 (`\label{sensitivity}`), Section 4 (`\label{prop:grad_regularizer}`,
    `\label{prop:regularizer_bnd}`, `\label{prop:stability_estimate}`), Section 5
    (`\label{sec:robustdlrt}`), Section 5.1 (`\label{sec_tensor_extension}`), and Appendix C
    (`output.tex:936,1046`).
-/

public section

namespace Papers.arxiv_2505_08022

/-! ### 1. Intended-Domain Non-Vacuity Benchmarks -/

section NonVacuityFrobenius

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open Set MeasureTheory

/-- Concrete non-degenerate `2 × 2` matrix `S = diag(2, 1)`. -/
def diagTwoOne : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 1]

private lemma frobenius_norm_sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  ring

private lemma robustnessRegularizerSq_diagTwoOne :
    robustnessRegularizer diagTwoOne ^ 2 = 9 / 2 := by
  have hnormS : ‖diagTwoOne‖ ^ 2 = 5 := by
    rw [frobenius_norm_sq_fin_two]
    simp [diagTwoOne]
    norm_num
  have hres : residualMatrix diagTwoOne = Matrix.diagonal ![3 / 2, -(3 / 2)] := by
    ext i j
    rw [residualMatrix_def, alphaSq_def, hnormS]
    fin_cases i <;> fin_cases j <;> simp [diagTwoOne] <;> norm_num
  rw [robustnessRegularizer_def, hres, frobenius_norm_sq_fin_two]
  simp
  norm_num

/-- **Non-vacuity benchmark for gradient and condition-number bounds**: on `S = diag(2, 1)`
(`Fin 2 × Fin 2`), both `IsUnit S` and `robustnessRegularizer S ≠ 0` hold (`R(S) = 3 / √2`), so
`hasGradientAt_robustnessRegularizer` and `l2CondNumber_le_exp_regularizer` apply jointly. -/
theorem diagTwoOne_hasGradientAt_and_cond_bound :
    IsUnit diagTwoOne ∧
      robustnessRegularizer diagTwoOne ≠ 0 ∧
      HasGradientAt (robustnessRegularizer (r := 2)) (gradRegularizer diagTwoOne) diagTwoOne ∧
      (open scoped Matrix.Norms.L2Operator in
        diagTwoOne.l2CondNumber ≤
          Real.exp (robustnessRegularizer diagTwoOne /
            (Real.sqrt 2 * (Matrix.toEuclideanLin diagTwoOne).singularValues 1 ^ 2))) := by
  have hdet : IsUnit diagTwoOne.det := by
    rw [diagTwoOne, Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hunit : IsUnit diagTwoOne := (Matrix.isUnit_iff_isUnit_det diagTwoOne).mpr hdet
  have hR_ne : robustnessRegularizer diagTwoOne ≠ 0 := by
    intro h0
    have hsq := robustnessRegularizerSq_diagTwoOne
    rw [h0] at hsq
    norm_num at hsq
  refine ⟨hunit, hR_ne, hasGradientAt_robustnessRegularizer (by decide) hR_ne, ?_⟩
  exact l2CondNumber_le_exp_regularizer (r := 2) hunit

/-- Rectangular `3 × 2` isometric embedding of a `(3/5, 4/5)` Givens rotation into `ℝ^{3 × 2}`. -/
noncomputable def givensEmbed3x2 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 3 / 5
    | ⟨0, _⟩, ⟨1, _⟩ => -(4 / 5)
    | ⟨1, _⟩, ⟨0, _⟩ => 4 / 5
    | ⟨1, _⟩, ⟨1, _⟩ => 3 / 5
    | ⟨2, _⟩, _ => 0

private lemma isOrthonormalCols_givensEmbed3x2 : givensEmbed3x2.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [givensEmbed3x2, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num

/-- **Non-vacuity benchmark for rectangular basis augmentation**: embedding `S = diag(2, 1)` via
non-identity orthonormal columns `givensEmbed3x2 : Matrix (Fin 3) (Fin 2) ℝ` into the ambient
basis `1 : Matrix (Fin 3) (Fin 3) ℝ` reconstructs `givensEmbed3x2 * S * givensEmbed3x2ᵀ ≠ 0`. -/
theorem augmented_reconstruct_givens_rect :
    let U := givensEmbed3x2
    let U_hat := (1 : Matrix (Fin 3) (Fin 3) ℝ)
    U.IsOrthonormalCols ∧
      HasOrthonormalBasisSpan U_hat U ∧
      U_hat * initAugmentedCoeff U_hat U_hat U U diagTwoOne * U_hatᵀ =
        U * diagTwoOne * Uᵀ ∧
      U * diagTwoOne * Uᵀ ≠ 0 := by
  refine ⟨isOrthonormalCols_givensEmbed3x2,
    hasOrthonormalBasisSpan_def _ _ |>.mpr ⟨Matrix.isOrthonormalCols_one, by simp⟩,
    augmented_reconstruct_eq diagTwoOne (by simp) (by simp), ?_⟩
  intro h0
  have h00 := congr_fun (congr_fun h0 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, givensEmbed3x2,
    diagTwoOne, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, Fin.isValue,
    one_ne_zero, zero_ne_one, mul_zero, zero_add, add_zero, Matrix.zero_apply] at h00
  norm_num at h00

/-- **Non-vacuity benchmark for 2D convolutional Tucker contraction and regularization**:
on a `3 × 3 × 2 × 2` convolutional layer compressed to latent ranks `rO = rI = 2` via
`givensEmbed3x2`, `convTuckerDecomp` is orthogonal, the 3-step low-rank convolution equals the
full contraction, and the core has strictly positive `convRobustnessRegularizer`. -/
theorem conv_tucker_givens_nontrivial :
    let U_O := givensEmbed3x2
    let U_I := givensEmbed3x2
    let S : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
      fun qO qI sw sh ↦ if qO = 0 ∧ qI = 0 ∧ sw = 0 ∧ sh = 0 then 2 else 0
    let X : Fin 3 → Fin 2 → Fin 2 → ℝ := fun c _ _ ↦ if c = 0 then 1 else 0
    (convTuckerDecomp U_O U_I S).IsOrthogonal ∧
      (∀ o w h,
        convContract2D (fun a b ↦ a + b) (fun a b ↦ a + b)
            (tuckerConvKernel U_O U_I S) X o w h =
          convProlongY U_O
            (convContract2D (fun a b ↦ a + b) (fun a b ↦ a + b) S (convRetractX U_I X)) o w h) ∧
      0 < convRobustnessRegularizer S := by
  intro U_O U_I S X
  refine ⟨isOrthogonal_convTuckerDecomp isOrthonormalCols_givensEmbed3x2
      isOrthonormalCols_givensEmbed3x2 S,
    fun o w h ↦ convContract2D_tucker_eq_prolong_latent_retract _ _ U_O U_I S X o w h, ?_⟩
  have hnorm_mat : ‖mode1Mat S‖ ^ 2 = 4 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_two]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, mode1Mat_apply, S]
    norm_num
  rw [convRobustnessRegularizer_def]
  refine norm_pos_iff.mpr fun hzero ↦ ?_
  have h00 := congr_fun (congr_fun hzero 0) 0
  rw [hnorm_mat] at h00
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, Matrix.zero_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fin.sum_univ_two, mode1Mat_apply, S] at h00
  norm_num at h00

/-- Diagonal `2 × 2` family `diag(u, 1)` used to construct an explicit smooth gradient-flow
trajectory strictly inside the differentiable locus `robustnessRegularizer > 0`. -/
private def diagUOne (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![u, 1]

private lemma isUnit_diagUOne {u : ℝ} (hu : 1 < u) : IsUnit (diagUOne u) := by
  have hdet : IsUnit (diagUOne u).det := by
    rw [diagUOne, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (by linarith)
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet

private lemma residualMatrix_diagUOne (u : ℝ) :
    residualMatrix (diagUOne u) =
      Matrix.diagonal ![(u ^ 2 - 1) / 2, -((u ^ 2 - 1) / 2)] := by
  have hnorm : ‖diagUOne u‖ ^ 2 = u ^ 2 + 1 := by
    rw [frobenius_norm_sq_fin_two]
    simp [diagUOne]
  ext i j
  rw [residualMatrix_def, alphaSq_def, hnorm]
  fin_cases i <;> fin_cases j <;> simp [diagUOne] <;> ring

private lemma robustnessRegularizer_diagUOne {u : ℝ} (hu : 1 < u) :
    robustnessRegularizer (diagUOne u) = (u ^ 2 - 1) / Real.sqrt 2 := by
  have hu2 : 0 < u ^ 2 - 1 := by nlinarith
  have hsq : robustnessRegularizer (diagUOne u) ^ 2 = ((u ^ 2 - 1) / Real.sqrt 2) ^ 2 := by
    rw [robustnessRegularizer_def, residualMatrix_diagUOne, frobenius_norm_sq_fin_two]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((u ^ 2 - 1) / Real.sqrt 2) ^ 2 = (u ^ 2 - 1) ^ 2 / 2 by rw [div_pow, h2]]
    ring
  exact (sq_eq_sq₀ (robustnessRegularizer_nonneg _) (by positivity)).mp hsq

private lemma gradRegularizer_diagUOne {u : ℝ} (hu : 1 < u) :
    gradRegularizer (diagUOne u) = Matrix.diagonal ![Real.sqrt 2 * u, -Real.sqrt 2] := by
  have hu2 : (u ^ 2 - 1 : ℝ) ≠ 0 := by nlinarith
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [gradRegularizer_def, robustnessRegularizer_diagUOne hu, residualMatrix_diagUOne]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [diagUOne, Matrix.smul_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      ↓reduceIte, Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul]
    field_simp [hu2, hsqrt_ne]
  · simp [diagUOne, Matrix.diagonal_mul_diagonal]
  · simp [diagUOne, Matrix.diagonal_mul_diagonal]
  · simp only [diagUOne, Matrix.smul_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      ↓reduceIte, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    field_simp [hu2, hsqrt_ne]

/-- Regularization parameter `β = 1 / (2 √2) > 0` for the smooth gradient-flow benchmark. -/
noncomputable def smoothFlowBeta : ℝ := (2 * Real.sqrt 2)⁻¹

/-- Target matrix `M = diag(3, 1/2)` for the smooth gradient-flow benchmark. -/
noncomputable def smoothFlowTarget : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![3, 1 / 2]

/-- Smooth nonsingular gradient-flow trajectory
`S(τ) = diag(2, 1) + e^{-(3/2) τ} • diag(1, 0) = diag(2 + e^{-(3/2) τ}, 1)`. -/
noncomputable def smoothFlowTraj (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 1] + Real.exp (-(3 / 2 : ℝ) * τ) • Matrix.diagonal ![1, 0]

/-- Exact time derivative `S'(τ) = (-(3/2) e^{-(3/2) τ}) • diag(1, 0)` of `smoothFlowTraj`. -/
noncomputable def smoothFlowDeriv (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * τ)) • Matrix.diagonal ![1, 0]

private lemma smoothFlowTraj_eq_diagUOne (τ : ℝ) :
    smoothFlowTraj τ = diagUOne (2 + Real.exp (-(3 / 2 : ℝ) * τ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smoothFlowTraj, diagUOne]

/-- **Intended-domain benchmark for smooth regularized gradient flow (`stability_estimate` and
`stability_estimate_gradient_flow`)**: along `smoothFlowTraj` on `[0, 1]`, every state `S(τ)` is
invertible (`IsUnit (S τ)`), satisfies `0 < robustnessRegularizer (S τ)` (so `objectiveJ` is
Fréchet differentiable everywhere along the path), solves the genuine gradient flow
`S'(τ) = -gradient (objectiveJ β M) (S τ)` with `S(0) ≠ M` and `0 < β`, and satisfies the Grönwall
stability inequality strictly (`LHS < RHS`). -/
theorem stability_gradient_flow_smooth_nontrivial :
    let β := smoothFlowBeta
    let M := smoothFlowTarget
    let S := smoothFlowTraj
    let S' := smoothFlowDeriv
    0 < β ∧ S 0 ≠ M ∧ 0 < ‖M‖ ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, IsUnit (S τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, 0 < robustnessRegularizer (S τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt S (S' τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, S' τ = -gradient (objectiveJ β M) (S τ)) ∧
      (1 / 2 : ℝ) * ‖S 1 - M‖ ^ 2 +
          2 * β * ∫ τ in (0 : ℝ)..1, Real.exp (τ - 1) * robustnessRegularizer (S τ) <
        (1 / 2 : ℝ) * Real.exp (-1) * ‖S 0 - M‖ ^ 2 +
          2 * (1 - Real.exp (-1)) * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
  intro β M S S'
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hβ_pos : 0 < β := by dsimp [β, smoothFlowBeta]; positivity
  have hS0_ne : S 0 ≠ M := by
    intro h0
    have h11 := congr_fun (congr_fun h0 1) 1
    simp [S, M, smoothFlowTraj, smoothFlowTarget] at h11
  have hM_sq : ‖M‖ ^ 2 = 37 / 4 := by
    rw [frobenius_norm_sq_fin_two]
    simp [M, smoothFlowTarget]
    norm_num
  have hM_pos : 0 < ‖M‖ := by
    by_contra hle
    have h0 : ‖M‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg M)
    rw [h0] at hM_sq
    norm_num at hM_sq
  have hu_gt : ∀ τ : ℝ, 1 < 2 + Real.exp (-(3 / 2 : ℝ) * τ) := fun τ ↦ by
    linarith [Real.exp_pos (-(3 / 2 : ℝ) * τ)]
  have hunit : ∀ τ ∈ Icc (0 : ℝ) 1, IsUnit (S τ) := fun τ _ ↦ by
    dsimp [S]
    rw [smoothFlowTraj_eq_diagUOne τ]
    exact isUnit_diagUOne (hu_gt τ)
  have hR_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < robustnessRegularizer (S τ) := fun τ _ ↦ by
    dsimp [S]
    rw [smoothFlowTraj_eq_diagUOne τ, robustnessRegularizer_diagUOne (hu_gt τ)]
    have hexp := Real.exp_pos (-(3 / 2 : ℝ) * τ)
    exact div_pos (by nlinarith) hsqrt_pos
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt S (S' τ) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(3 / 2 : ℝ) * s) (-(3 / 2 : ℝ)) τ := by
      simpa using (hasDerivAt_id' τ).const_mul (-(3 / 2 : ℝ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * s))
        (-(3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * τ)) τ :=
      (Real.hasDerivAt_exp (-(3 / 2 : ℝ) * τ) |>.comp τ hlin).congr_deriv (by ring)
    have hsmul := hexp.smul_const (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
    exact hsmul.const_add (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ)
  have hflow : ∀ τ ∈ Icc (0 : ℝ) 1, S' τ = -gradient (objectiveJ β M) (S τ) := fun τ hτ ↦ by
    rw [gradient_objectiveJ_eq (by decide : 0 < 2) β M (hR_pos τ hτ).ne']
    dsimp [S, S', β, M]
    rw [smoothFlowTraj_eq_diagUOne τ, gradRegularizer_diagUOne (hu_gt τ)]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [smoothFlowDeriv, smoothFlowBeta, smoothFlowTarget, diagUOne, Matrix.neg_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul]
      field_simp [hsqrt_ne]
      ring
    · simp [smoothFlowDeriv, smoothFlowTarget, diagUOne]
    · simp [smoothFlowDeriv, smoothFlowTarget, diagUOne]
    · simp only [smoothFlowDeriv, smoothFlowBeta, smoothFlowTarget, diagUOne, Matrix.neg_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      field_simp [hsqrt_ne]
      ring
  have hint_le :
      2 * β * (∫ τ in (0 : ℝ)..1, Real.exp (τ - 1) * robustnessRegularizer (S τ)) ≤ 4 := by
    have hcont_S : ContinuousOn S (Icc 0 1) :=
      fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt
    have hcont_int : ContinuousOn (fun τ ↦ Real.exp (τ - 1) * robustnessRegularizer (S τ))
        (Icc 0 1) :=
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn).mul
        (continuous_robustnessRegularizer.continuousOn.comp hcont_S (Set.mapsTo_image _ _))
    have hint_f : IntervalIntegrable
        (fun τ ↦ Real.exp (τ - 1) * robustnessRegularizer (S τ)) volume 0 1 :=
      hcont_int.intervalIntegrable_of_Icc zero_le_one
    have hpt_le : ∀ τ ∈ Icc (0 : ℝ) 1,
        Real.exp (τ - 1) * robustnessRegularizer (S τ) ≤ 8 / Real.sqrt 2 := fun τ hτ ↦ by
      have hexp1 : Real.exp (τ - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.2])
      have hexp2 : Real.exp (-(3 / 2 : ℝ) * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      have hexp2_pos : 0 < Real.exp (-(3 / 2 : ℝ) * τ) := Real.exp_pos _
      have hR_le : robustnessRegularizer (S τ) ≤ 8 / Real.sqrt 2 := by
        dsimp [S]
        rw [smoothFlowTraj_eq_diagUOne τ, robustnessRegularizer_diagUOne (hu_gt τ)]
        exact div_le_div_of_nonneg_right (by nlinarith) hsqrt_pos.le
      calc
        Real.exp (τ - 1) * robustnessRegularizer (S τ)
          ≤ 1 * (8 / Real.sqrt 2) := mul_le_mul hexp1 hR_le
              (robustnessRegularizer_nonneg _) zero_le_one
        _ = 8 / Real.sqrt 2 := one_mul _
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_f
      intervalIntegrable_const hpt_le
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * β by positivity)
    refine hmul.trans_eq ?_
    dsimp [β, smoothFlowBeta]
    field_simp [hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hS1_lt : (1 / 2 : ℝ) * ‖S 1 - M‖ ^ 2 < 5 / 8 := by
    have hnorm1 : ‖S 1 - M‖ ^ 2 = (Real.exp (-(3 / 2 : ℝ)) - 1) ^ 2 + 1 / 4 := by
      rw [frobenius_norm_sq_fin_two]
      simp only [S, M, smoothFlowTraj, smoothFlowTarget, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero]
      ring
    have hexp_pos : 0 < Real.exp (-(3 / 2 : ℝ)) := Real.exp_pos _
    have hexp_lt : Real.exp (-(3 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [hnorm1]
    nlinarith
  have hrhs_gt : (5 : ℝ) < (1 / 2 : ℝ) * Real.exp (-1) * ‖S 0 - M‖ ^ 2 +
      2 * (1 - Real.exp (-1)) * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
    have hexp1_ge : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp_m1_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h1 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp1_ge
      linarith
    have hone_sub : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1 : ℝ) := by linarith
    have hsqrt_lt : Real.sqrt 2 < 10 / 7 := by
      have hsq : Real.sqrt 2 ^ 2 < (10 / 7 : ℝ) ^ 2 := by rw [hsqrt_sq]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have h2β_gt : (7 / 10 : ℝ) < 2 * β := by
      dsimp [β, smoothFlowBeta]
      rw [show 2 * (2 * Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ by field_simp [hsqrt_ne]]
      rw [lt_inv_comm₀ (by norm_num) hsqrt_pos]
      linarith
    have h4β_sq : (2 * β) ^ 2 = 1 / 2 := by
      dsimp [β, smoothFlowBeta]
      field_simp [hsqrt_ne]
      nlinarith [hsqrt_sq]
    have hprod_β : (6 / 5 : ℝ) < 2 * β * (1 + 2 * β) := by
      have hexp_β : 2 * β * (1 + 2 * β) = 2 * β + (2 * β) ^ 2 := by ring
      linarith
    have hterm1_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-1) * ‖S 0 - M‖ ^ 2 := by
      positivity
    rw [hM_sq]
    have hterm2 : 2 * (1 - Real.exp (-1)) * β * (1 + 2 * β) * (37 / 4 : ℝ) =
        (1 - Real.exp (-1)) * (2 * β * (1 + 2 * β)) * (37 / 4 : ℝ) := by ring
    rw [hterm2]
    nlinarith
  refine ⟨hβ_pos, hS0_ne, hM_pos, hunit, hR_pos, hderiv, hflow, ?_⟩
  linarith

end NonVacuityFrobenius

/-! ### 2. Compiling Source Discrepancy Counterexamples -/

section ErrataFrobenius

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open Set MeasureTheory

private lemma robustnessRegularizer_smul_one_fin_two (c : ℝ) :
    robustnessRegularizer (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  have hres : residualMatrix (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    have hnorm : ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 * c ^ 2 := by
      rw [frobenius_norm_sq_fin_two]
      simp
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [residualMatrix_def, alphaSq_def, hnorm] <;> ring
  rw [robustnessRegularizer_def, hres, norm_zero]

/-- At the nonsingular orthogonal matrix $S = I_2 \in \mathbb{R}^{2 \times 2}$,
$\mathcal{R}(I_2) = 0$ and $\mathcal{R}$ is not Fréchet differentiable (no Frobenius gradient
exists). -/
theorem erratum_grad_not_fderiv_at_zero_regularizer :
    IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      robustnessRegularizer (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      ¬ ∃ G : Matrix (Fin 2) (Fin 2) ℝ,
          HasGradientAt (robustnessRegularizer (r := 2)) G (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hR0 : robustnessRegularizer (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simpa using robustnessRegularizer_smul_one_fin_two 1
  refine ⟨isUnit_one, hR0, ?_⟩
  rintro ⟨G, hG⟩
  rw [hasGradientAt_iff_isLittleO_nhds_zero] at hG
  have hbound := hG.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨ε, hε_pos, hε⟩ := hbound
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hZ_norm : ‖Z‖ = Real.sqrt 2 := by
    have hsq : ‖Z‖ ^ 2 = 2 := by
      rw [frobenius_norm_sq_fin_two]
      simp [Z]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg Z), hsq]
  let t : ℝ := min (1 / 4) (ε / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_eps : t ≤ ε / 4 := min_le_right _ _
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : (Real.sqrt 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hnorm_tZ : ‖t • Z‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hZ_norm]
    nlinarith
  have hnorm_ntZ : ‖(-t) • Z‖ < ε := by
    rw [neg_smul, norm_neg]
    exact hnorm_tZ
  have hR_eval : ∀ s : ℝ, |s| ≤ 1 / 2 →
      robustnessRegularizer ((1 : Matrix (Fin 2) (Fin 2) ℝ) + s • Z) =
        2 * Real.sqrt 2 * |s| := by
    intro s _
    have hnorm_s : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + s • Z‖ ^ 2 = 2 + 2 * s ^ 2 := by
      rw [frobenius_norm_sq_fin_two]
      simp [Z]
      ring
    have hres_s : residualMatrix ((1 : Matrix (Fin 2) (Fin 2) ℝ) + s • Z) = (2 * s) • Z := by
      ext i j
      rw [residualMatrix_def, alphaSq_def, hnorm_s]
      fin_cases i <;> fin_cases j <;>
        simp [Z, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hsq_s : robustnessRegularizer ((1 : Matrix (Fin 2) (Fin 2) ℝ) + s • Z) ^ 2 =
        (2 * Real.sqrt 2 * |s|) ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hs : |s| ^ 2 = s ^ 2 := sq_abs s
      have h2s : |2 * s| ^ 2 = (2 * s) ^ 2 := sq_abs (2 * s)
      rw [robustnessRegularizer_def, hres_s, norm_smul, mul_pow, hZ_norm, Real.norm_eq_abs,
        h2s, h2]
      calc
        (2 * s) ^ 2 * 2 = 4 * 2 * s ^ 2 := by ring
        _ = 4 * Real.sqrt 2 ^ 2 * |s| ^ 2 := by rw [h2, hs]
        _ = (2 * Real.sqrt 2 * |s|) ^ 2 := by ring
    exact (sq_eq_sq₀ (robustnessRegularizer_nonneg _) (by positivity)).mp hsq_s
  have hplus := hε (y := t • Z) (by simpa [dist_zero_right] using hnorm_tZ)
  have hminus := hε (y := (-t) • Z) (by simpa [dist_zero_right] using hnorm_ntZ)
  have habs_t : |t| ≤ 1 / 2 := by
    rw [abs_of_pos ht_pos]
    linarith
  have habs_nt : |-t| ≤ 1 / 2 := by
    rw [abs_neg]
    exact habs_t
  rw [hR0, sub_zero, hR_eval t habs_t, abs_of_pos ht_pos, frobenius_inner_smul_right,
    Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht_pos.le, hZ_norm] at hplus
  rw [hR0, sub_zero, hR_eval (-t) habs_nt, abs_neg, abs_of_pos ht_pos,
    frobenius_inner_smul_right, Real.norm_eq_abs, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg ht_pos.le, hZ_norm] at hminus
  have hp2 := (abs_le.mp hplus).2
  have hm2 := (abs_le.mp hminus).2
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsum : 4 * (t * Real.sqrt 2) ≤ t * Real.sqrt 2 := by linarith
  nlinarith

/-- When `U : Matrix (Fin 3) (Fin 2) ℝ` has orthonormal columns (`Uᵀ * U = 1`) with
`r = 2 < 3 = n`, `R(U S Uᵀ)` differs from `R(S)` for nonzero `S`: at `S = I_2`, `R(I_2) = 0`
whereas `R(U I_2 Uᵀ)² = 2 / 3 > 0`. -/
theorem erratum_regularizer_not_invariant_rect_orthonormal :
    givensEmbed3x2.IsOrthonormalCols ∧
      robustnessRegularizer (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      robustnessRegularizer
          (givensEmbed3x2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * givensEmbed3x2ᵀ) ^ 2 = 2 / 3 ∧
      robustnessRegularizer
          (givensEmbed3x2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * givensEmbed3x2ᵀ) ≠
        robustnessRegularizer (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have horth := isOrthonormalCols_givensEmbed3x2
  have hR0 : robustnessRegularizer (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simpa using robustnessRegularizer_smul_one_fin_two 1
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_fin_two]
    simp
    norm_num
  have hnorm4 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 4 = 4 := by
    calc
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 4 = (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hnorm1]; norm_num
  have hshift := robustnessRegularizerSq_orthonormal_embed (by decide : 0 < 3) (by decide : 0 < 2)
    (Matrix.isOrthonormalCols_iff.mp horth) (Matrix.isOrthonormalCols_iff.mp horth)
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rw [hR0, hnorm4] at hshift
  have hval :
      robustnessRegularizer
          (givensEmbed3x2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * givensEmbed3x2ᵀ) ^ 2 = 2 / 3 := by
    linarith
  refine ⟨horth, hR0, hval, ?_⟩
  intro heq
  rw [heq, hR0] at hval
  norm_num at hval

/-- There exist invertible `2 × 2` real matrices `A, B, C, D` (`IsUnit`) for which
`⟪A * B, C * D⟫_ℝ ≠ ⟪B, C * D * Aᵀ⟫_ℝ`, while the true cyclic identities
`⟪A * B, C * D⟫_ℝ = ⟪B, Aᵀ * C * D⟫_ℝ` and `⟪A * B, C * D⟫_ℝ = ⟪Cᵀ * A * B, D⟫_ℝ` hold. -/
theorem erratum_trace_identity_transpose_order :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit A ∧ IsUnit B ∧ IsUnit C ∧ IsUnit D ∧
      ⟪A * B, C * D⟫_ℝ ≠ ⟪B, C * D * Aᵀ⟫_ℝ ∧
      ⟪A * B, C * D⟫_ℝ = ⟪B, Aᵀ * C * D⟫_ℝ ∧
      ⟪A * B, C * D⟫_ℝ = ⟪Cᵀ * A * B, D⟫_ℝ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hA : IsUnit A := by
    refine (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ?_)
    rw [Matrix.det_fin_two]
    simp [A]
  have hB : IsUnit B := by
    refine (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr ?_)
    rw [Matrix.det_fin_two]
    simp [B]
  have hC : IsUnit C := by
    refine (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr ?_)
    dsimp only [C]
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hlhs : ⟪A * B, C * (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = 5 := by
    rw [Matrix.mul_one, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, A, B, C, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hrhs : ⟪B, C * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ⟫_ℝ = 4 := by
    rw [Matrix.mul_one, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, A, B, C,
      Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨A, B, C, 1, hA, hB, hC, isUnit_one, ?_, ?_, ?_⟩
  · intro heq
    rw [hlhs, hrhs] at heq
    norm_num at heq
  · rw [frobenius_inner_mul_left, Matrix.mul_assoc]
  · rw [real_inner_comm, frobenius_inner_mul_left, real_inner_comm, Matrix.mul_assoc]

/-- On a smooth nonsingular gradient-flow trajectory staying in the differentiable locus
`robustnessRegularizer (S τ) > 0` with `β > 0`, the Grönwall stability bound holds as a strict
inequality `<` rather than `=`. -/
theorem erratum_stability_strict_lt :
    ∃ (β : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (S S' : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < β ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, IsUnit (S τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, 0 < robustnessRegularizer (S τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt S (S' τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, S' τ = -gradient (objectiveJ β M) (S τ)) ∧
      (1 / 2 : ℝ) * ‖S 1 - M‖ ^ 2 +
          2 * β * ∫ τ in (0 : ℝ)..1, Real.exp (τ - 1) * robustnessRegularizer (S τ) ≠
        (1 / 2 : ℝ) * Real.exp (-1) * ‖S 0 - M‖ ^ 2 +
          2 * (1 - Real.exp (-1)) * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
  have hw := stability_gradient_flow_smooth_nontrivial
  exact ⟨smoothFlowBeta, smoothFlowTarget, smoothFlowTraj, smoothFlowDeriv,
    hw.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.ne⟩

end ErrataFrobenius

section L2ErrataSection

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-- For the rank-1 compressed weight matrix `W = U S Uᵀ = diag(1, 0) : Matrix (Fin 2) (Fin 2) ℝ`
built from orthonormal-column `U : Matrix (Fin 2) (Fin 1) ℝ` and invertible core
`S = 1 : Matrix (Fin 1) (Fin 1) ℝ` (so `W.pinvL2CondNumber = S.l2CondNumber = 1`), choosing
`x = (1, 2) ∉ (ker W)ᗮ` with `W x = (1, 0) ≠ 0` and `δ = (1, 0) ≠ 0` yields
`relativeSensitivity W.toEuclideanLin x δ = √5 > 1 = W.pinvL2CondNumber`. -/
theorem erratum_sensitivity_fails_off_orthogonal_ker :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := U * S * Uᵀ
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let δ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    U.IsOrthonormalCols ∧ IsUnit S ∧
      W.toEuclideanLin x ≠ 0 ∧ δ ≠ 0 ∧
      W.pinvL2CondNumber = 1 ∧
      relativeSensitivity W.toEuclideanLin x δ = Real.sqrt 5 ∧
      ¬ (relativeSensitivity W.toEuclideanLin x δ ≤ W.pinvL2CondNumber) := by
  intro U S W x δ
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hS : IsUnit S := isUnit_one
  have hW_diag : W = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, U, S, Matrix.mul_apply]
  have hcond : W.pinvL2CondNumber = 1 := by
    rw [pinvL2CondNumber_isometric_embed_of_isUnit (Matrix.isOrthonormalCols_iff.mp hU)
      (Matrix.isOrthonormalCols_iff.mp hU) hS]
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      have hsv : (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)).singularValues 0 = 1 := by
        have h := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
          (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]
          (fun k ↦ by fin_cases k; norm_num)
          (fun a b _ ↦ by fin_cases a; fin_cases b; norm_num) 1 1
          (by ext i j; fin_cases i; fin_cases j; simp) 0
        simpa using h
      rw [Matrix.l2_opNorm_eq_singularValues_zero, hsv]
    rw [Matrix.l2CondNumber_def, inv_one, hnorm1, mul_one]
  have hWx_eq : W.toEuclideanLin x = δ := by
    ext i
    rw [hW_diag]
    fin_cases i <;> simp [x, δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hWδ_eq : W.toEuclideanLin δ = δ := by
    ext i
    rw [hW_diag]
    fin_cases i <;> simp [δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hδ_norm : ‖δ‖ = 1 := by
    have hsq : ‖δ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [δ]
    nlinarith [norm_nonneg δ]
  have hx_norm : ‖x‖ = Real.sqrt 5 := by
    have hsq : ‖x‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg x), hsq]
  have hδ_ne : δ ≠ 0 := norm_ne_zero_iff.mp (by rw [hδ_norm]; norm_num)
  have hWx_ne : W.toEuclideanLin x ≠ 0 := by rwa [hWx_eq]
  have hsens : relativeSensitivity W.toEuclideanLin x δ = Real.sqrt 5 := by
    rw [relativeSensitivity_def, map_add, add_sub_cancel_left, hWx_eq, hWδ_eq, hδ_norm, hx_norm]
    ring
  refine ⟨hU, hS, hWx_ne, hδ_ne, hcond, hsens, ?_⟩
  rw [hsens, hcond]
  have hgt : (1 : ℝ) < Real.sqrt 5 := by
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

end L2ErrataSection

end Papers.arxiv_2505_08022
