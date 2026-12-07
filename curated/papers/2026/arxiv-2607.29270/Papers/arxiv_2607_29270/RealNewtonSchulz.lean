module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael
public import Papers.arxiv_2607_29270.RealMatrixNorms

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real Newton--Schulz Iteration, Tikhonov Regularization Limit, and Scaling Criteria

This module formalizes the real rectangular Newton--Schulz analysis of Section 4 of Ahmadi-Asl,
Leplat, and Alkousa (`arXiv:2607.29270`) on top of `Matrix.benIsraelStep`, `Matrix.benIsraelIter`,
`Matrix.matrixFrobNorm`, `Matrix.l2OpNorm`, and `IsThinSVD` from
`Papers.arxiv_2607_29270.RealMatrixNorms`.

## Main declarations

- `Papers.arxiv_2607_29270.benIsraelStep_eq_two_smul_sub`,
  `Papers.arxiv_2607_29270.benIsraelIter_zero_matrix_real`,
  `Papers.arxiv_2607_29270.benIsraelIter_eq_thinSVD`,
  `Papers.arxiv_2607_29270.left_projector_residual_eq`,
  `Papers.arxiv_2607_29270.right_projector_residual_eq`,
  `Papers.arxiv_2607_29270.projector_residual_opNorm_eq`,
  `Papers.arxiv_2607_29270.tendsto_matrixFrobNorm_benIsraelIter_sub_pinv`: exact thin-SVD
  Newton--Schulz formulas, projector residual contraction rates, and Frobenius convergence.
- `Papers.arxiv_2607_29270.tendsto_tikhonov_pinv`,
  `Papers.arxiv_2607_29270.tikhonov_transpose_mul_eq_mul_transpose`: Tikhonov
  regularization identity `(Mᵀ * M + lam • 1)⁻¹ * Mᵀ = Mᵀ * (M * Mᵀ + lam • 1)⁻¹` and
  Frobenius-norm convergence to `M.pinv` as `lam → 0⁺`.
- `Papers.arxiv_2607_29270.benIsraelIter_sub_pinv_eq_thinSVD`,
  `Papers.arxiv_2607_29270.benIsraelIter_error_recurrence`,
  `Papers.arxiv_2607_29270.benIsraelIter_error_quadratic_frob_bound`,
  `Papers.arxiv_2607_29270.isSymm_mul_benIsraelIter`,
  `Papers.arxiv_2607_29270.isSymm_benIsraelIter_mul`: exact quadratic error recurrence,
  Frobenius quadratic bound, and symmetry of `M * X_k` and `X_k * M`.
- `Papers.arxiv_2607_29270.benIsraelIter_error_eq_pinv_residual_pinv`,
  `Papers.arxiv_2607_29270.benIsraelIter_error_frob_le_residual`,
  `Papers.arxiv_2607_29270.benIsraelIter_rel_error_frob_le`: exact error-to-residual identity
  and absolute/relative Frobenius bounds.
- `Papers.arxiv_2607_29270.scaling_admissible_of_ge_opNorm_sq`,
  `Papers.arxiv_2607_29270.frobenius_optimal_scaling_minimizer`,
  `Papers.arxiv_2607_29270.frobenius_optimal_scaling_not_always_admissible_witness`,
  `Papers.arxiv_2607_29270.minimax_scaling_minimizer`: admissible, Frobenius-optimal, and
  minimax initial scaling criteria.
- `Papers.arxiv_2607_29270.extrapolation_error_exact`,
  `Papers.arxiv_2607_29270.extrapolation_error_worsens`: exact error identity and non-preservation
  bound for two-point extrapolation.

## Source correspondence

- `\label{eq:NS_real}` (`main_split_Q_for_proofreading.tex`): `benIsraelStep_eq_two_smul_sub`.
- `\label{theorem1}`, `\label{eq:projector_residual_rate}`:
  `benIsraelIter_eq_thinSVD`, `left_projector_residual_eq`, `right_projector_residual_eq`,
  `projector_residual_opNorm_eq`, `tendsto_matrixFrobNorm_benIsraelIter_sub_pinv`,
  `benIsraelIter_zero_matrix_real`.
- Remark (Optional regularization, `main_split_Q_for_proofreading.tex`): `tendsto_tikhonov_pinv`,
  `tikhonov_transpose_mul_eq_mul_transpose`.
- `\label{cor:NS_error_recurrence}`,
  `\label{eq:quadratic_F_bound}`: `benIsraelIter_error_recurrence`,
  `benIsraelIter_error_quadratic_frob_bound`, `isSymm_mul_benIsraelIter`,
  `isSymm_benIsraelIter_mul`.
- `\label{thm:residual_error}`, `\label{eq:relative_residual_error_bound}`:
  `benIsraelIter_error_eq_pinv_residual_pinv`, `benIsraelIter_error_frob_le_residual`,
  `benIsraelIter_rel_error_frob_le`.
- `\label{prop:alpha_choices}`, `\label{eq:alpha_minimax}`:
  `scaling_admissible_of_ge_opNorm_sq`, `frobenius_optimal_scaling_minimizer`,
  `frobenius_optimal_scaling_not_always_admissible_witness`, `minimax_scaling_minimizer`.
- `\label{eq:extrapolation_error_exact}`: `extrapolation_error_exact`,
  `extrapolation_error_worsens`.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2607_29270

/-! ### 1. Exact Newton--Schulz convergence via Thin SVD -/

section ThinSVDProducts

variable {p q : Type*} [Fintype p] [Fintype q]

private lemma v_diag_v_transpose_mul_v_diag {r : Type*} [Fintype r] [DecidableEq r]
    {V : Matrix q r ℝ} (hV : Vᵀ * V = 1) (a b : r → ℝ) {s : Type*} (W : Matrix s r ℝ) :
    (V * Matrix.diagonal a * Vᵀ) * (V * Matrix.diagonal b * Wᵀ) =
      V * Matrix.diagonal (fun i ↦ a i * b i) * Wᵀ := by
  calc (V * Matrix.diagonal a * Vᵀ) * (V * Matrix.diagonal b * Wᵀ)
      = V * Matrix.diagonal a * (Vᵀ * V) * Matrix.diagonal b * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ a i * b i) * Wᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc,
            ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
          simp only [Matrix.mul_assoc]

private lemma v_diag_u_transpose_mul_self {M : Matrix p q ℝ}
    {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ}
    (hS : IsThinSVD M U V σ) (d : Fin M.rank → ℝ) :
    (V * Matrix.diagonal d * Uᵀ) * M * (V * Matrix.diagonal d * Uᵀ) =
      V * Matrix.diagonal (fun i ↦ d i * σ i * d i) * Uᵀ := by
  rw [hS.V_diag_U_transpose_mul, v_diag_v_transpose_mul_v_diag hS.V_orth]

end ThinSVDProducts

section RealNewtonSchulz

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]

/-- Algebraic expansion of the Newton--Schulz step over `ℝ`:
`Matrix.benIsraelStep M X = (2 : ℝ) • X - X * M * X`. -/
theorem benIsraelStep_eq_two_smul_sub (M : Matrix p q ℝ) (X : Matrix q p ℝ) :
    Matrix.benIsraelStep M X = (2 : ℝ) • X - X * M * X := by
  rw [Matrix.benIsraelStep_def, Matrix.mul_sub, two_smul, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc, two_smul]

/-- For the zero matrix, `0.pinv = 0` and `Matrix.benIsraelIter 0 α k = 0`. -/
theorem benIsraelIter_zero_matrix_real (α : ℝ) (k : ℕ) :
    (0 : Matrix p q ℝ).pinv = 0 ∧ Matrix.benIsraelIter (0 : Matrix p q ℝ) α k = 0 :=
  ⟨Matrix.pinv_zero, Matrix.benIsraelIter_zero_matrix α k⟩

/-- Exact thin-SVD formula for the `k`-th Newton--Schulz iterate (`eq:Xk_exact_formula`):
with `θ i := 1 - α * σ i ^ 2`,
`Matrix.benIsraelIter M α k = V * diagonal (fun i ↦ (1 - θ i ^ (2 ^ k)) / σ i) * Uᵀ`. -/
theorem benIsraelIter_eq_thinSVD {M : Matrix p q ℝ}
    {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ}
    (hS : IsThinSVD M U V σ) (α : ℝ) (k : ℕ) :
    Matrix.benIsraelIter M α k =
      V * Matrix.diagonal (fun i ↦ (1 - (1 - α * σ i ^ 2) ^ (2 ^ k)) / σ i) * Uᵀ := by
  induction k with
  | zero =>
    rw [Matrix.benIsraelIter_zero, Matrix.conjTranspose_eq_transpose_of_trivial, hS.transpose_eq,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2; apply congrArg Matrix.diagonal; funext i
    have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'
    simp only [Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, RCLike.ofReal_real_eq_id, id_eq]
    field_simp [hσ]; ring
  | succ k ih =>
    rw [Matrix.benIsraelIter_succ, benIsraelStep_eq_two_smul_sub, ih,
      v_diag_u_transpose_mul_self hS, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2; apply congrArg Matrix.diagonal; funext i
    have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ, pow_mul]
    field_simp [hσ]; ring

/-- Exact thin-SVD formula for the left projector residual (`eq:left_projector_residual`):
`M * M.pinv - M * Matrix.benIsraelIter M α k` equals
`U * diagonal (fun i ↦ (1 - α * σ i ^ 2) ^ (2 ^ k)) * Uᵀ`. -/
theorem left_projector_residual_eq {M : Matrix p q ℝ}
    {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ}
    (hS : IsThinSVD M U V σ) (α : ℝ) (k : ℕ) :
    M * M.pinv - M * Matrix.benIsraelIter M α k =
      U * Matrix.diagonal (fun i ↦ (1 - α * σ i ^ 2) ^ (2 ^ k)) * Uᵀ := by
  have h1 : U * Uᵀ = U * Matrix.diagonal (fun _ : Fin M.rank ↦ (1 : ℝ)) * Uᵀ := by simp
  rw [hS.mul_pinv_eq, benIsraelIter_eq_thinSVD hS α k, hS.mul_V_diag_U_transpose, h1,
    ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 2; apply congrArg Matrix.diagonal; funext i
  have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'
  field_simp [hσ]; ring

/-- Exact thin-SVD formula for the right projector residual (`eq:right_projector_residual`):
`M.pinv * M - Matrix.benIsraelIter M α k * M` equals
`V * diagonal (fun i ↦ (1 - α * σ i ^ 2) ^ (2 ^ k)) * Vᵀ`. -/
theorem right_projector_residual_eq {M : Matrix p q ℝ}
    {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ}
    (hS : IsThinSVD M U V σ) (α : ℝ) (k : ℕ) :
    M.pinv * M - Matrix.benIsraelIter M α k * M =
      V * Matrix.diagonal (fun i ↦ (1 - α * σ i ^ 2) ^ (2 ^ k)) * Vᵀ := by
  have h1 : V * Vᵀ = V * Matrix.diagonal (fun _ : Fin M.rank ↦ (1 : ℝ)) * Vᵀ := by simp
  rw [hS.pinv_mul_eq, benIsraelIter_eq_thinSVD hS α k, hS.V_diag_U_transpose_mul, h1,
    ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 2; apply congrArg Matrix.diagonal; funext i
  have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'
  field_simp [hσ]; ring

/-- Exact spectral contraction rate of both projector residuals (`eq:projector_residual_rate`):
when `0 < M.rank` and `0 < α < 2 / (σ ⟨0, hr⟩) ^ 2`, letting
`ρ₀ = Finset.univ.sup' _ (fun i ↦ |1 - α * σ i ^ 2|)`, one has `ρ₀ < 1` and
`‖P_L - M * X_k‖_2 = ‖P_R - X_k * M‖_2 = ρ₀ ^ (2 ^ k)`. -/
theorem projector_residual_opNorm_eq [DecidableEq q] {M : Matrix p q ℝ}
    {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ}
    (hS : IsThinSVD M U V σ) (hr : 0 < M.rank) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < 2 / σ ⟨0, hr⟩ ^ 2) :
    let hne : (Finset.univ : Finset (Fin M.rank)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    let ρ₀ : ℝ := Finset.univ.sup' hne (fun i ↦ |1 - α * σ i ^ 2|)
    ρ₀ < 1 ∧
      (∀ k : ℕ, Matrix.l2OpNorm (M * M.pinv - M * Matrix.benIsraelIter M α k) = ρ₀ ^ (2 ^ k)) ∧
      (∀ k : ℕ, Matrix.l2OpNorm (M.pinv * M - Matrix.benIsraelIter M α k * M) = ρ₀ ^ (2 ^ k)) := by
  dsimp only
  have hne : (Finset.univ : Finset (Fin M.rank)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set ρ₀ : ℝ := Finset.univ.sup' hne (fun i ↦ |1 - α * σ i ^ 2|)
  have hρ₀_lt : ρ₀ < 1 := by
    refine (Finset.sup'_lt_iff hne).mpr fun i _ ↦ ?_
    have hσ_pos : 0 < σ i := hS.sigma_pos i
    have hσ_le : σ i ≤ σ ⟨0, hr⟩ := hS.sigma_antitone (Nat.zero_le _)
    have hsq_le : σ i ^ 2 ≤ σ ⟨0, hr⟩ ^ 2 := by nlinarith
    have hα_max : α * σ ⟨0, hr⟩ ^ 2 < 2 :=
      (lt_div_iff₀ (sq_pos_of_pos (hS.sigma_pos ⟨0, hr⟩))).mp hα_lt
    have hα_i : α * σ i ^ 2 < 2 := (mul_le_mul_of_nonneg_left hsq_le hα.le).trans_lt hα_max
    have hα_i_pos : 0 < α * σ i ^ 2 := mul_pos hα (sq_pos_of_pos hσ_pos)
    rw [abs_lt]; constructor <;> linarith
  have hpow_sup : ∀ k : ℕ,
      ‖fun i : Fin M.rank ↦ (1 - α * σ i ^ 2) ^ (2 ^ k)‖ = ρ₀ ^ (2 ^ k) := fun k ↦ by
    rw [pi_norm_eq_sup'_abs hr]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Finset.le_sup' (fun j ↦ |1 - α * σ j ^ 2|) (Finset.mem_univ i)) _
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ |1 - α * σ i ^ 2|)
      rw [show ρ₀ = |1 - α * σ i₀ ^ 2| from hi₀, ← abs_pow]
      exact Finset.le_sup' (fun i ↦ |(1 - α * σ i ^ 2) ^ (2 ^ k)|) (Finset.mem_univ i₀)
  refine ⟨hρ₀_lt, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [left_projector_residual_eq hS α k, hS.l2OpNorm_U_mul_diag_mul_U_transpose, hpow_sup k]
  · rw [right_projector_residual_eq hS α k, hS.l2OpNorm_V_mul_diag_mul_V_transpose, hpow_sup k]

/-- Convergence of the real Newton--Schulz iterates to `M.pinv` in Frobenius norm under the
exact step-size condition `0 < α < 2 / ‖M‖_2 ^ 2` (for `M ≠ 0`). -/
theorem tendsto_matrixFrobNorm_benIsraelIter_sub_pinv [DecidableEq q] {M : Matrix p q ℝ}
    (hM : M ≠ 0) {α : ℝ} (hα : 0 < α) (hα_lt : α < 2 / Matrix.l2OpNorm M ^ 2) :
    Tendsto (fun k ↦ Matrix.matrixFrobNorm (Matrix.benIsraelIter M α k - M.pinv)) atTop (𝓝 0) := by
  have hαM : α * (open scoped Matrix.Norms.L2Operator in ‖M‖) ^ 2 < 2 := by
    have hpos : 0 < Matrix.l2OpNorm M ^ 2 := sq_pos_of_pos (l2OpNorm_pos_iff.mpr hM)
    have h := (lt_div_iff₀ hpos).mp hα_lt
    rwa [l2OpNorm_eq_l2_opNorm] at h
  have htend : Tendsto (Matrix.benIsraelIter M α) atTop (𝓝 M.pinv) :=
    Matrix.tendsto_benIsraelIter_pinv M hα hαM
  open scoped Matrix.Norms.Frobenius in
  simpa only [Matrix.matrixFrobNorm_eq_frobenius_norm] using
    tendsto_iff_norm_sub_tendsto_zero.mp htend

end RealNewtonSchulz

/-! ### 2. Optional Tikhonov regularization limit -/

section TikhonovRegularization

private lemma right_inv_tikhonov_gram {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ}
    {σ : Fin M.rank → ℝ} (hS : IsThinSVD M U V σ) {lam : ℝ} (hlam : 0 < lam) :
    (Mᵀ * M + lam • (1 : Matrix q q ℝ)) *
      (lam⁻¹ • ((1 : Matrix q q ℝ) -
        V * Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam)) * Vᵀ)) = 1 := by
  set d : Fin M.rank → ℝ := fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam)
  rw [hS.transpose_mul_self_eq, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one,
    v_diag_v_transpose_mul_v_diag hS.V_orth, Matrix.smul_mul, Matrix.one_mul, smul_sub,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  have hdiag0 : (fun i : Fin M.rank ↦ σ i ^ 2 - σ i ^ 2 * d i - lam * d i) = 0 := by
    funext i
    have hden : σ i ^ 2 + lam ≠ 0 := by positivity [hS.sigma_pos i]
    simp only [Pi.zero_apply, d]; field_simp [hden]; ring
  have hsub0 : (V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ -
      V * Matrix.diagonal (fun i ↦ σ i ^ 2 * d i) * Vᵀ) +
      (lam • (1 : Matrix q q ℝ) - V * Matrix.diagonal (lam • d) * Vᵀ) =
      lam • (1 : Matrix q q ℝ) := by
    have hfactor : (V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ -
        V * Matrix.diagonal (fun i ↦ σ i ^ 2 * d i) * Vᵀ) +
        (lam • (1 : Matrix q q ℝ) - V * Matrix.diagonal (lam • d) * Vᵀ) =
        V * Matrix.diagonal (fun i ↦ σ i ^ 2 - σ i ^ 2 * d i - lam * d i) * Vᵀ +
          lam • (1 : Matrix q q ℝ) := by
      rw [← Matrix.diagonal_sub, ← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.sub_mul]
      abel
    have hdz : Matrix.diagonal (0 : Fin M.rank → ℝ) = 0 := by ext; simp
    rw [hfactor, hdiag0, hdz, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  calc lam⁻¹ • ((V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ -
          V * Matrix.diagonal (fun i ↦ σ i ^ 2 * d i) * Vᵀ) +
          (lam • (1 : Matrix q q ℝ) - V * Matrix.diagonal (lam • d) * Vᵀ))
      = lam⁻¹ • (lam • (1 : Matrix q q ℝ)) := congrArg (lam⁻¹ • ·) hsub0
    _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- **Tikhonov matrix identity** (Remark, Section 4.1): for every real matrix `M : Matrix p q ℝ`
and `lam > 0`, `(Mᵀ * M + lam • 1)⁻¹ * Mᵀ = Mᵀ * (M * Mᵀ + lam • 1)⁻¹`. -/
theorem tikhonov_transpose_mul_eq_mul_transpose {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ * Mᵀ =
      Mᵀ * (M * Mᵀ + lam • (1 : Matrix p p ℝ))⁻¹ := by
  obtain ⟨U₁, V₁, σ₁, hS₁⟩ := exists_isThinSVD M
  have hR₁ := right_inv_tikhonov_gram M hS₁ hlam
  have hinv₁ :
      (Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ * (Mᵀ * M + lam • (1 : Matrix q q ℝ)) = 1 := by
    rw [Matrix.inv_eq_right_inv hR₁]
    exact mul_eq_one_comm.mp hR₁
  obtain ⟨U₂, V₂, σ₂, hS₂⟩ := exists_isThinSVD Mᵀ
  have hR₂ := right_inv_tikhonov_gram Mᵀ hS₂ hlam
  rw [Matrix.transpose_transpose] at hR₂
  have hinv₂ :
      (M * Mᵀ + lam • (1 : Matrix p p ℝ)) * (M * Mᵀ + lam • (1 : Matrix p p ℝ))⁻¹ = 1 := by
    rw [Matrix.inv_eq_right_inv hR₂]
    exact hR₂
  have hintertwine :
      Mᵀ * (M * Mᵀ + lam • (1 : Matrix p p ℝ)) =
        (Mᵀ * M + lam • (1 : Matrix q q ℝ)) * Mᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  calc (Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ * Mᵀ
      = (Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ *
          (Mᵀ * ((M * Mᵀ + lam • (1 : Matrix p p ℝ)) *
            (M * Mᵀ + lam • (1 : Matrix p p ℝ))⁻¹)) := by rw [hinv₂, Matrix.mul_one]
    _ = (Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ *
          ((Mᵀ * (M * Mᵀ + lam • (1 : Matrix p p ℝ))) *
            (M * Mᵀ + lam • (1 : Matrix p p ℝ))⁻¹) := by simp only [Matrix.mul_assoc]
    _ = ((Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ * (Mᵀ * M + lam • (1 : Matrix q q ℝ))) *
          Mᵀ * (M * Mᵀ + lam • (1 : Matrix p p ℝ))⁻¹ := by
          rw [hintertwine]; simp only [Matrix.mul_assoc]
    _ = Mᵀ * (M * Mᵀ + lam • (1 : Matrix p p ℝ))⁻¹ := by rw [hinv₁, Matrix.one_mul]

/-- **Tikhonov regularization limit** (Remark, Section 4.1): for every real matrix
`M : Matrix p q ℝ`, `(Mᵀ * M + lam • 1)⁻¹ * Mᵀ` converges to `M.pinv` in Frobenius norm as
`lam → 0` through positive parameters `lam > 0`. -/
theorem tendsto_tikhonov_pinv {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) :
    Tendsto
      (fun lam : ℝ ↦
        Matrix.matrixFrobNorm ((Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ * Mᵀ - M.pinv))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨U, V, σ, hS⟩ := exists_isThinSVD M
  have hsq_eq : ∀ lam : ℝ, 0 < lam →
      Matrix.matrixFrobNorm ((Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ * Mᵀ - M.pinv) ^ 2 =
        ∑ i : Fin M.rank, (σ i / (σ i ^ 2 + lam) - (σ i)⁻¹) ^ 2 := by
    intro lam hlam
    set d : Fin M.rank → ℝ := fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam)
    set B : Matrix q q ℝ := lam⁻¹ • ((1 : Matrix q q ℝ) - V * Matrix.diagonal d * Vᵀ)
    have hAB : (Mᵀ * M + lam • (1 : Matrix q q ℝ)) * B = 1 :=
      right_inv_tikhonov_gram M hS hlam
    have hinv : (Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ = B := Matrix.inv_eq_right_inv hAB
    have hBMt : B * Mᵀ = V * Matrix.diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ := by
      dsimp only [B]
      rw [hS.transpose_eq, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
        v_diag_v_transpose_mul_v_diag hS.V_orth, ← Matrix.sub_mul, ← Matrix.mul_sub,
        Matrix.diagonal_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 2; apply congrArg Matrix.diagonal; funext i
      have hden : σ i ^ 2 + lam ≠ 0 := by positivity [hS.sigma_pos i]
      simp only [Pi.smul_apply, smul_eq_mul, d]; field_simp [hlam.ne', hden]; ring
    rw [hinv, hBMt, hS.pinv_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub,
      hS.matrixFrobNorm_sq_V_mul_diag_mul_U_transpose]
  have hterm : ∀ i : Fin M.rank,
      Tendsto (fun lam : ℝ ↦ (σ i / (σ i ^ 2 + lam) - (σ i)⁻¹) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro i
    have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'
    have hden0 : σ i ^ 2 + (0 : ℝ) ≠ 0 := by simp [hσ]
    have hcont : ContinuousAt (fun lam : ℝ ↦ (σ i / (σ i ^ 2 + lam) - (σ i)⁻¹) ^ 2) 0 := by
      fun_prop (disch := exact hden0)
    have hval : (σ i / (σ i ^ 2 + (0 : ℝ)) - (σ i)⁻¹) ^ 2 = 0 := by field_simp [hσ]; ring
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hval)
  have hsum_tendsto : ∀ s : Finset (Fin M.rank),
      Tendsto (fun lam : ℝ ↦ ∑ i ∈ s, (σ i / (σ i ^ 2 + lam) - (σ i)⁻¹) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]; simpa only [add_zero] using (hterm a).add ih
  have hsq_tendsto :
      Tendsto
        (fun lam : ℝ ↦
          Matrix.matrixFrobNorm ((Mᵀ * M + lam • (1 : Matrix q q ℝ))⁻¹ * Mᵀ - M.pinv) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (hsum_tendsto Finset.univ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hsq_eq lam hlam).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun lam ↦ Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg _)

end TikhonovRegularization

/-! ### 3. Error recurrence, quadratic Frobenius bound, and symmetry -/

section ErrorRecurrence

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]

/-- Thin-SVD formula for the iteration error `X_k - M.pinv`. -/
theorem benIsraelIter_sub_pinv_eq_thinSVD {M : Matrix p q ℝ}
    {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ}
    (hS : IsThinSVD M U V σ) (α : ℝ) (k : ℕ) :
    Matrix.benIsraelIter M α k - M.pinv =
      V * Matrix.diagonal (fun i ↦ -((1 - α * σ i ^ 2) ^ (2 ^ k)) / σ i) * Uᵀ := by
  rw [benIsraelIter_eq_thinSVD hS α k, hS.pinv_eq, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.diagonal_sub]
  congr 2
  apply congrArg Matrix.diagonal
  funext i
  have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'
  field_simp [hσ]
  ring

/-- **Exact quadratic error recurrence** (`eq:error_recurrence`): letting
`E k = Matrix.benIsraelIter M α k - M.pinv`, one has `E (k + 1) = -(E k * M * E k)`. -/
theorem benIsraelIter_error_recurrence (M : Matrix p q ℝ) (α : ℝ) (k : ℕ) :
    let E : ℕ → Matrix q p ℝ := fun j ↦ Matrix.benIsraelIter M α j - M.pinv
    E (k + 1) = -(E k * M * E k) := by
  dsimp only
  obtain ⟨U, V, σ, hS⟩ := exists_isThinSVD M
  rw [benIsraelIter_sub_pinv_eq_thinSVD hS α (k + 1), benIsraelIter_sub_pinv_eq_thinSVD hS α k,
    v_diag_u_transpose_mul_self hS, ← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
  congr 2
  apply congrArg Matrix.diagonal
  funext i
  have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'
  simp only [pow_succ, pow_mul]
  field_simp [hσ]

/-- **Quadratic Frobenius error bound** (`eq:quadratic_F_bound`):
`‖E (k + 1)‖_F ≤ ‖M‖_2 * ‖E k‖_F ^ 2`. -/
theorem benIsraelIter_error_quadratic_frob_bound [DecidableEq q]
    (M : Matrix p q ℝ) (α : ℝ) (k : ℕ) :
    let E : ℕ → Matrix q p ℝ := fun j ↦ Matrix.benIsraelIter M α j - M.pinv
    Matrix.matrixFrobNorm (E (k + 1)) ≤ Matrix.l2OpNorm M * Matrix.matrixFrobNorm (E k) ^ 2 := by
  dsimp only
  set E : ℕ → Matrix q p ℝ := fun j ↦ Matrix.benIsraelIter M α j - M.pinv
  calc Matrix.matrixFrobNorm (E (k + 1))
      = Matrix.matrixFrobNorm ((fun j ↦ Matrix.benIsraelIter M α j - M.pinv) (k + 1)) := rfl
    _ = Matrix.matrixFrobNorm (E k * M * E k) := by
          rw [benIsraelIter_error_recurrence M α k, Matrix.matrixFrobNorm_neg]
    _ ≤ Matrix.matrixFrobNorm (E k * M) * Matrix.l2OpNorm (E k) :=
          matrixFrobNorm_mul_le_mul_l2OpNorm _ _
    _ ≤ (Matrix.matrixFrobNorm (E k) * Matrix.l2OpNorm M) * Matrix.matrixFrobNorm (E k) :=
          mul_le_mul (matrixFrobNorm_mul_le_mul_l2OpNorm _ _) (l2OpNorm_le_matrixFrobNorm _)
            (Matrix.l2OpNorm_nonneg _)
            (mul_nonneg (Matrix.matrixFrobNorm_nonneg _) (Matrix.l2OpNorm_nonneg _))
    _ = Matrix.l2OpNorm M * Matrix.matrixFrobNorm (E k) ^ 2 := by ring

/-- Symmetry of `M * X_k` for every Newton--Schulz iterate `k`. -/
theorem isSymm_mul_benIsraelIter (M : Matrix p q ℝ) (α : ℝ) (k : ℕ) :
    (M * Matrix.benIsraelIter M α k).IsSymm := by
  obtain ⟨U, V, σ, hS⟩ := exists_isThinSVD M
  rw [benIsraelIter_eq_thinSVD hS α k, hS.mul_V_diag_U_transpose, Matrix.IsSymm,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Symmetry of `X_k * M` for every Newton--Schulz iterate `k`. -/
theorem isSymm_benIsraelIter_mul (M : Matrix p q ℝ) (α : ℝ) (k : ℕ) :
    (Matrix.benIsraelIter M α k * M).IsSymm := by
  obtain ⟨U, V, σ, hS⟩ := exists_isThinSVD M
  rw [benIsraelIter_eq_thinSVD hS α k, hS.V_diag_U_transpose_mul, Matrix.IsSymm,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

end ErrorRecurrence

/-! ### 4. Exact relation between residual and error -/

section ResidualError

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]

/-- **Exact error-to-residual identity** (`eq:residual_error_exact`):
`X_k - M.pinv = M.pinv * (M * X_k * M - M) * M.pinv`. -/
theorem benIsraelIter_error_eq_pinv_residual_pinv (M : Matrix p q ℝ) (α : ℝ) (k : ℕ) :
    Matrix.benIsraelIter M α k - M.pinv =
      M.pinv * (M * Matrix.benIsraelIter M α k * M - M) * M.pinv := by
  have hR : M * Matrix.benIsraelIter M α k * M - M =
      M * (Matrix.benIsraelIter M α k - M.pinv) * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_pinv_mul_self]
  have hL : M.pinv * M * (Matrix.benIsraelIter M α k - M.pinv) =
      Matrix.benIsraelIter M α k - M.pinv := by
    rw [Matrix.mul_sub, Matrix.pinv_mul_self_mul_benIsraelIter, Matrix.pinv_mul_self_mul_pinv]
  have hR' : (Matrix.benIsraelIter M α k - M.pinv) * (M * M.pinv) =
      Matrix.benIsraelIter M α k - M.pinv := by
    rw [Matrix.sub_mul, Matrix.benIsraelIter_mul_self_mul_pinv, ← Matrix.mul_assoc,
      Matrix.pinv_mul_self_mul_pinv]
  calc Matrix.benIsraelIter M α k - M.pinv
      = (M.pinv * M * (Matrix.benIsraelIter M α k - M.pinv)) * (M * M.pinv) := by rw [hL, hR']
    _ = M.pinv * (M * (Matrix.benIsraelIter M α k - M.pinv) * M) * M.pinv := by
          simp only [Matrix.mul_assoc]
    _ = M.pinv * (M * Matrix.benIsraelIter M α k * M - M) * M.pinv := by rw [← hR]

/-- **Absolute Frobenius residual-to-error bound** (`eq:residual_error_bound`):
`‖X_k - M.pinv‖_F ≤ ‖M.pinv‖_2 ^ 2 * ‖M * X_k * M - M‖_F`. -/
theorem benIsraelIter_error_frob_le_residual (M : Matrix p q ℝ) (α : ℝ) (k : ℕ) :
    Matrix.matrixFrobNorm (Matrix.benIsraelIter M α k - M.pinv) ≤
      Matrix.l2OpNorm M.pinv ^ 2 *
        Matrix.matrixFrobNorm (M * Matrix.benIsraelIter M α k * M - M) := by
  rw [benIsraelIter_error_eq_pinv_residual_pinv]
  calc Matrix.matrixFrobNorm (M.pinv * (M * Matrix.benIsraelIter M α k * M - M) * M.pinv)
      ≤ Matrix.matrixFrobNorm (M.pinv * (M * Matrix.benIsraelIter M α k * M - M)) *
          Matrix.l2OpNorm M.pinv := matrixFrobNorm_mul_le_mul_l2OpNorm _ _
    _ ≤ (Matrix.l2OpNorm M.pinv *
          Matrix.matrixFrobNorm (M * Matrix.benIsraelIter M α k * M - M)) *
          Matrix.l2OpNorm M.pinv :=
        mul_le_mul_of_nonneg_right (matrixFrobNorm_mul_le_l2OpNorm_mul _ _)
          (Matrix.l2OpNorm_nonneg _)
    _ = Matrix.l2OpNorm M.pinv ^ 2 *
          Matrix.matrixFrobNorm (M * Matrix.benIsraelIter M α k * M - M) := by ring

/-- **Relative Frobenius residual-to-error bound** (`eq:relative_residual_error_bound`):
for `M ≠ 0`, `‖X_k - M.pinv‖_F / ‖M.pinv‖_F` is bounded by
`(‖M.pinv‖_2 ^ 2 * ‖M‖_F / ‖M.pinv‖_F) * (‖M * X_k * M - M‖_F / ‖M‖_F)`. -/
theorem benIsraelIter_rel_error_frob_le {M : Matrix p q ℝ} (hM : M ≠ 0) (α : ℝ) (k : ℕ) :
    Matrix.matrixFrobNorm (Matrix.benIsraelIter M α k - M.pinv) /
        Matrix.matrixFrobNorm M.pinv ≤
      (Matrix.l2OpNorm M.pinv ^ 2 * Matrix.matrixFrobNorm M /
          Matrix.matrixFrobNorm M.pinv) *
        (Matrix.matrixFrobNorm (M * Matrix.benIsraelIter M α k * M - M) /
          Matrix.matrixFrobNorm M) := by
  have hM_pos : 0 < Matrix.matrixFrobNorm M := matrixFrobNorm_pos_iff.mpr hM
  have hP_pos : 0 < Matrix.matrixFrobNorm M.pinv := matrixFrobNorm_pos_iff.mpr fun h0 ↦
    hM (by simpa [h0] using (Matrix.mul_pinv_mul_self M).symm)
  calc Matrix.matrixFrobNorm (Matrix.benIsraelIter M α k - M.pinv) /
          Matrix.matrixFrobNorm M.pinv
      ≤ (Matrix.l2OpNorm M.pinv ^ 2 *
          Matrix.matrixFrobNorm (M * Matrix.benIsraelIter M α k * M - M)) /
          Matrix.matrixFrobNorm M.pinv :=
        div_le_div_of_nonneg_right (benIsraelIter_error_frob_le_residual M α k) hP_pos.le
    _ = (Matrix.l2OpNorm M.pinv ^ 2 * Matrix.matrixFrobNorm M /
          Matrix.matrixFrobNorm M.pinv) *
          (Matrix.matrixFrobNorm (M * Matrix.benIsraelIter M α k * M - M) /
            Matrix.matrixFrobNorm M) := by field_simp [hM_pos.ne', hP_pos.ne']

end ResidualError

/-! ### 5. Choice of initial scaling -/

section InitialScaling

variable {p q : Type*} [Fintype p] [Fintype q]

/-- **Admissible scaling criterion:** Any upper bound `ρ ≥ ‖M‖_2 ^ 2` and factor `0 < β < 2` yield
an admissible Newton--Schulz step size `0 < β / ρ < 2 / ‖M‖_2 ^ 2`. -/
theorem scaling_admissible_of_ge_opNorm_sq [DecidableEq q] {M : Matrix p q ℝ} (hM : M ≠ 0)
    {ρ β : ℝ} (hρ : Matrix.l2OpNorm M ^ 2 ≤ ρ) (hβ0 : 0 < β) (hβ2 : β < 2) :
    0 < β / ρ ∧ β / ρ < 2 / Matrix.l2OpNorm M ^ 2 := by
  have hM2 : 0 < Matrix.l2OpNorm M ^ 2 := sq_pos_of_pos (l2OpNorm_pos_iff.mpr hM)
  refine ⟨div_pos hβ0 (lt_of_lt_of_le hM2 hρ), ?_⟩
  calc β / ρ ≤ β / Matrix.l2OpNorm M ^ 2 := div_le_div_of_nonneg_left hβ0.le hM2 hρ
    _ < 2 / Matrix.l2OpNorm M ^ 2 := div_lt_div_of_pos_right hβ2 hM2

/-- **Frobenius-optimal initial scaling (`eq:alpha_F`):** For `M ≠ 0`, `α_F = M.rank / ‖M‖_F ^ 2`
is the unique global minimizer of `α ↦ ‖α • Mᵀ - M.pinv‖_F` over `α : ℝ`. -/
theorem frobenius_optimal_scaling_minimizer {M : Matrix p q ℝ} (hM : M ≠ 0) :
    let αF : ℝ := (M.rank : ℝ) / Matrix.matrixFrobNorm M ^ 2
    (∀ α : ℝ,
      Matrix.matrixFrobNorm (αF • Mᵀ - M.pinv) ≤ Matrix.matrixFrobNorm (α • Mᵀ - M.pinv)) ∧
      (∀ α : ℝ,
        Matrix.matrixFrobNorm (α • Mᵀ - M.pinv) =
          Matrix.matrixFrobNorm (αF • Mᵀ - M.pinv) ↔ α = αF) := by
  dsimp only
  set αF : ℝ := (M.rank : ℝ) / Matrix.matrixFrobNorm M ^ 2
  obtain ⟨U, V, σ, hS⟩ := exists_isThinSVD M
  have hF2_pos : 0 < Matrix.matrixFrobNorm M ^ 2 := sq_pos_of_pos (matrixFrobNorm_pos_iff.mpr hM)
  have hexpand : ∀ β : ℝ,
      Matrix.matrixFrobNorm (β • Mᵀ - M.pinv) ^ 2 =
        β ^ 2 * Matrix.matrixFrobNorm M ^ 2 - 2 * β * (M.rank : ℝ) +
          Matrix.matrixFrobNorm M.pinv ^ 2 := fun β ↦ by
    have hmat : β • Mᵀ - M.pinv = V * Matrix.diagonal (fun i ↦ β * σ i - (σ i)⁻¹) * Uᵀ := by
      rw [hS.transpose_eq, hS.pinv_eq, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.diagonal_smul, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]; rfl
    rw [hmat, hS.matrixFrobNorm_sq_V_mul_diag_mul_U_transpose, hS.matrixFrobNorm_pinv_sq_eq,
      hS.matrixFrobNorm_sq_eq]
    have hterm : ∀ i : Fin M.rank,
        (β * σ i - (σ i)⁻¹) ^ 2 = β ^ 2 * σ i ^ 2 - 2 * β + (σ i)⁻¹ ^ 2 := fun i ↦ by
      have hσ : σ i ≠ 0 := (hS.sigma_pos i).ne'; field_simp [hσ]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hquad : ∀ α : ℝ,
      Matrix.matrixFrobNorm (α • Mᵀ - M.pinv) ^ 2 =
        Matrix.matrixFrobNorm (αF • Mᵀ - M.pinv) ^ 2 +
          Matrix.matrixFrobNorm M ^ 2 * (α - αF) ^ 2 := fun α ↦ by
    rw [hexpand α, hexpand αF]
    linear_combination (2 * α - 2 * αF) * (div_mul_cancel₀ (M.rank : ℝ) hF2_pos.ne')
  refine ⟨fun α ↦ ?_, fun α ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  · refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
    rw [hquad α]; nlinarith [sq_nonneg (α - αF)]
  · have hsq := congrArg (· ^ 2) heq; rw [hquad α] at hsq
    have h0 : Matrix.matrixFrobNorm M ^ 2 * (α - αF) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hF2_pos.ne'))

/-- Concrete `Fin 3` witness (`M = diagonal ![10, 1, 1]`) confirming that the Frobenius-optimal
scaling `α_F = M.rank / ‖M‖_F ^ 2` need not satisfy the Newton--Schulz convergence bound
`α < 2 / ‖M‖_2 ^ 2`: here `α_F = 3 / 102 > 2 / 100 = 2 / ‖M‖_2 ^ 2`. -/
theorem frobenius_optimal_scaling_not_always_admissible_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 1, 1]
    M ≠ 0 ∧ 2 / Matrix.l2OpNorm M ^ 2 < (M.rank : ℝ) / Matrix.matrixFrobNorm M ^ 2 := by
  dsimp only
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 1, 1]
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; simp [M] at this
  have hrank : M.rank = 3 := by
    have hdet : IsUnit M.det := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
    rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr hdet), Fintype.card_fin]
  have hOp : Matrix.l2OpNorm M = 10 := by
    rw [l2OpNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![(10 : ℝ), 1, 1]) 0
  have hF2 : Matrix.matrixFrobNorm M ^ 2 = 102 := by
    rw [matrixFrobNorm_sq_diagonal, Fin.sum_univ_three]; norm_num
  refine ⟨hM_ne, ?_⟩
  rw [hrank, hOp, hF2]; norm_num

/-- **Minimax initial scaling (`eq:alpha_minimax`):** For a thin SVD of a nonzero matrix
(`hr : 0 < M.rank`), let `σ_max = σ ⟨0, hr⟩`, `σ_min = σ ⟨M.rank - 1, _⟩`, and
`α_mm = 2 / (σ_max ^ 2 + σ_min ^ 2)`. Then `α_mm` lies in the admissible interval
`(0, 2 / σ_max ^ 2)`, achieves worst projector residual
`(σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)`, and is the unique minimizer over `α > 0`. -/
theorem minimax_scaling_minimizer {M : Matrix p q ℝ}
    {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ} {σ : Fin M.rank → ℝ}
    (hS : IsThinSVD M U V σ) (hr : 0 < M.rank) :
    let σ_max : ℝ := σ ⟨0, hr⟩
    let σ_min : ℝ := σ ⟨M.rank - 1, Nat.sub_lt hr Nat.one_pos⟩
    let α_mm : ℝ := 2 / (σ_max ^ 2 + σ_min ^ 2)
    let obj : ℝ → ℝ := fun α ↦
      Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ |1 - α * σ i ^ 2|)
    0 < α_mm ∧ α_mm < 2 / σ_max ^ 2 ∧
      obj α_mm = (σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2) ∧
      (∀ α : ℝ, 0 < α → obj α_mm ≤ obj α) ∧
      (∀ α : ℝ, 0 < α → obj α = obj α_mm → α = α_mm) := by
  dsimp only
  let i0 : Fin M.rank := ⟨0, hr⟩
  let il : Fin M.rank := ⟨M.rank - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hne : (Finset.univ : Finset (Fin M.rank)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  set a : ℝ := σ il ^ 2
  set b : ℝ := σ i0 ^ 2
  set α_mm : ℝ := 2 / (b + a)
  set obj : ℝ → ℝ := fun α ↦ Finset.univ.sup' hne (fun i ↦ |1 - α * σ i ^ 2|)
  have ha_pos : 0 < a := sq_pos_of_pos (hS.sigma_pos il)
  have hb_pos : 0 < b := sq_pos_of_pos (hS.sigma_pos i0)
  have hab_pos : 0 < b + a := by linarith
  have hab : a ≤ b := by
    have := hS.sigma_antitone (show i0 ≤ il from Nat.zero_le _)
    nlinarith [hS.sigma_pos il, hS.sigma_pos i0]
  have hobj_eq : ∀ α : ℝ, 0 < α → obj α = max |1 - α * a| |1 - α * b| := fun α hα ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (max_le (Finset.le_sup' (fun i ↦ |1 - α * σ i ^ 2|) (Finset.mem_univ il))
        (Finset.le_sup' (fun i ↦ |1 - α * σ i ^ 2|) (Finset.mem_univ i0)))
    have hsi_lo : a ≤ σ i ^ 2 := by
      have := hS.sigma_antitone (show i ≤ il from Nat.le_sub_one_of_lt i.isLt)
      nlinarith [hS.sigma_pos il, hS.sigma_pos i]
    have hsi_hi : σ i ^ 2 ≤ b := by
      have := hS.sigma_antitone (show i0 ≤ i from Nat.zero_le _)
      nlinarith [hS.sigma_pos i, hS.sigma_pos i0]
    rw [abs_le]
    have := neg_abs_le (1 - α * b)
    have := le_abs_self (1 - α * a)
    have := le_max_left |1 - α * a| |1 - α * b|
    have := le_max_right |1 - α * a| |1 - α * b|
    exact ⟨by nlinarith, by nlinarith⟩
  have hval_a : 1 - α_mm * a = (b - a) / (b + a) := by
    dsimp only [α_mm]; field_simp [hab_pos.ne']; ring
  have hval_b : 1 - α_mm * b = -((b - a) / (b + a)) := by
    dsimp only [α_mm]; field_simp [hab_pos.ne']; ring
  have hobj_mm : obj α_mm = (b - a) / (b + a) := by
    rw [hobj_eq α_mm (div_pos two_pos hab_pos), hval_a, hval_b, abs_neg, max_self,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hab_pos.le)]
  have hend : ∀ α : ℝ,
      1 - α * a ≤ max |1 - α * a| |1 - α * b| ∧
        -(1 - α * b) ≤ max |1 - α * a| |1 - α * b| := fun α ↦
    ⟨(le_abs_self _).trans (le_max_left _ _), (neg_le_abs _).trans (le_max_right _ _)⟩
  refine ⟨div_pos two_pos hab_pos, div_lt_div_of_pos_left two_pos hb_pos (by linarith), hobj_mm,
    fun α hα ↦ ?_, fun α hα heq ↦ ?_⟩
  · change obj α_mm ≤ obj α
    rw [hobj_mm, hobj_eq α hα]
    obtain ⟨h1, h2⟩ := hend α
    have hcomb : b - a ≤ (b + a) * max |1 - α * a| |1 - α * b| := by
      have : b * (1 - α * a) + a * (-(1 - α * b)) = b - a := by ring
      nlinarith
    exact (div_le_iff₀ hab_pos).mpr (by linarith)
  · change obj α = obj α_mm at heq
    rw [hobj_mm, hobj_eq α hα] at heq
    obtain ⟨h1, h2⟩ := hend α
    rw [heq, ← hval_a] at h1
    rw [heq, ← neg_neg ((b - a) / (b + a)), ← hval_b] at h2
    exact le_antisymm (by nlinarith) (by nlinarith)

end InitialScaling

/-! ### 6. Extrapolation error identity and non-preservation bound -/

section Extrapolation

variable {p q : Type*} [Fintype p] [Fintype q]

/-- **Exact extrapolation error identity** (`eq:extrapolation_error_exact`):
for any two iterates `X₀, X₁ : Matrix q p ℝ` and scalar `ω : ℝ`,
`((1 + ω) • X₁ - ω • X₀) - M.pinv = (1 + ω) • (X₁ - M.pinv) - ω • (X₀ - M.pinv)`. -/
theorem extrapolation_error_exact (M : Matrix p q ℝ) (X₀ X₁ : Matrix q p ℝ) (ω : ℝ) :
    ((1 + ω) • X₁ - ω • X₀) - M.pinv =
      (1 + ω) • (X₁ - M.pinv) - ω • (X₀ - M.pinv) := by
  simp only [smul_sub, add_smul, one_smul]; abel

/-- **Extrapolation error degradation bound** (Section 4.4): when `ω ≠ 0` and
`(2 + |ω|) * ‖X₁ - M.pinv‖_F < |ω| * ‖X₀ - M.pinv‖_F` (the regime `‖E₁‖ = O(‖E₀‖²) ≪ ‖E₀‖` close to
the limit), extrapolation strictly increases the Frobenius error:
`‖X₁ - M.pinv‖_F < ‖((1 + ω) • X₁ - ω • X₀) - M.pinv‖_F`. -/
theorem extrapolation_error_worsens (M : Matrix p q ℝ) (X₀ X₁ : Matrix q p ℝ) {ω : ℝ}
    (hω : ω ≠ 0)
    (hdom : (2 + |ω|) * Matrix.matrixFrobNorm (X₁ - M.pinv) <
      |ω| * Matrix.matrixFrobNorm (X₀ - M.pinv)) :
    Matrix.matrixFrobNorm (X₁ - M.pinv) <
      Matrix.matrixFrobNorm (((1 + ω) • X₁ - ω • X₀) - M.pinv) := by
  set E₀ : Matrix q p ℝ := X₀ - M.pinv
  set E₁ : Matrix q p ℝ := X₁ - M.pinv
  rw [extrapolation_error_exact]
  have hsplit : ω • E₀ = (1 + ω) • E₁ + (-((1 + ω) • E₁ - ω • E₀)) := by abel
  have htri : |ω| * Matrix.matrixFrobNorm E₀ ≤
      |1 + ω| * Matrix.matrixFrobNorm E₁ + Matrix.matrixFrobNorm ((1 + ω) • E₁ - ω • E₀) := by
    have h1 := Matrix.matrixFrobNorm_add_le ((1 + ω) • E₁) (-((1 + ω) • E₁ - ω • E₀))
    rwa [← hsplit, Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_smul,
      Matrix.matrixFrobNorm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have habs1 : |1 + ω| ≤ 1 + |ω| := by simpa only [abs_one] using abs_add_le (1 : ℝ) ω
  have hmul1 : |1 + ω| * Matrix.matrixFrobNorm E₁ ≤ (1 + |ω|) * Matrix.matrixFrobNorm E₁ :=
    mul_le_mul_of_nonneg_right habs1 (Matrix.matrixFrobNorm_nonneg E₁)
  have hnn : 0 ≤ |ω| * Matrix.matrixFrobNorm E₁ :=
    mul_nonneg (abs_pos.mpr hω).le (Matrix.matrixFrobNorm_nonneg E₁)
  linarith

end Extrapolation

end Papers.arxiv_2607_29270
