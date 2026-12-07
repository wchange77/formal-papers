module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2606_12876.AQLMPreliminaries
public import Papers.arxiv_2606_12876.MatrixPreliminaries
public import Papers.arxiv_2606_12876.StoragePreliminaries

/-!
# Preliminaries, Weighted MSE, Additive Codebooks, Drop-by-Drop Loss, and Storage Bitwidth

Aggregates the matrix/WMSE and AQLM/storage preliminaries and formalizes the Euclidean
vectorization norm identities and Appendix I cross-run root mean square standard deviation from
*Multi-Bitwidth Quantization for LLMs Using Additive Codebooks* (`arXiv:2606.12876v2`) under
standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators Kronecker Matrix
open Matrix

namespace Papers.arxiv_2606_12876

section EuclideanVecNorms

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ]

/-- The squared Frobenius norm equals the squared Euclidean $L^2$ norm of `A.vec`. -/
theorem frobeniusSq_eq_norm_toLp_vec_sq (A : Matrix ι κ ℝ) :
    frobeniusSq A = ‖WithLp.toLp 2 A.vec‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, frobeniusSq_eq_sum_vec_sq]
  simp [Real.norm_eq_abs]

/-- Vectorized Kronecker form of `rawWMSE`:
$\|(W - \widehat{W}) X\|_F^2 = \|(X^\top \otimes I_{d_{\mathrm{out}}})
(\mathrm{vec}(W) - \mathrm{vec}(\widehat{W}))\|_2^2$. -/
theorem rawWMSE_eq_norm_kronecker_mulVec_sq [Fintype ν] [DecidableEq ι]
    (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    rawWMSE W W_hat X =
      ‖WithLp.toLp 2 ((Xᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ (W.vec - W_hat.vec))‖ ^ 2 := by
  rw [rawWMSE_def, frobeniusSq_eq_norm_toLp_vec_sq, vec_mul_eq_kronecker_mulVec, vec_sub]

end EuclideanVecNorms

/-! ### 6. Root Mean Square Cross-Run Standard Deviation -/

section RMSDeviation

/-- Root mean square (RMS) of per-run normalized standard deviations across `N` runs:
$\sigma_{\mathrm{RMS}} = \sqrt{N^{-1} \sum_{i=1}^N \hat{\sigma}_i^2}$. -/
@[expose]
noncomputable def rmsDeviation {N : ℕ} (sigma_hat : Fin N → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, (sigma_hat i) ^ 2)
/-- Definitional unfolding of `rmsDeviation`. -/
lemma rmsDeviation_def {N : ℕ} (sigma_hat : Fin N → ℝ) :
    rmsDeviation sigma_hat = Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, (sigma_hat i) ^ 2) := rfl
/-- The RMS cross-run deviation is always nonnegative. -/
theorem rmsDeviation_nonneg {N : ℕ} (sigma_hat : Fin N → ℝ) : 0 ≤ rmsDeviation sigma_hat :=
  Real.sqrt_nonneg _
/-- Squared RMS cross-run deviation equals the mean of the squared per-run deviations. -/
theorem rmsDeviation_sq {N : ℕ} (sigma_hat : Fin N → ℝ) :
    (rmsDeviation sigma_hat) ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, (sigma_hat i) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (sigma_hat i)))

/-- For $N > 0$ runs, `rmsDeviation sigma_hat = 0` if and only if every run has zero deviation. -/
theorem rmsDeviation_eq_zero_iff {N : ℕ} (hN : 0 < N) (sigma_hat : Fin N → ℝ) :
    rmsDeviation sigma_hat = 0 ↔ sigma_hat = 0 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, (sigma_hat i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (sigma_hat i)
  have hN_nonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hN_ne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [rmsDeviation_def, Real.sqrt_eq_zero (mul_nonneg hN_nonneg hsum_nonneg), mul_eq_zero,
    or_iff_right hN_ne, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (sigma_hat i)]
  simp [funext_iff]

/-- If every run has constant nonnegative standard deviation $c \ge 0$ across $N > 0$ runs, then
$\sigma_{\mathrm{RMS}} = c$. -/
theorem rmsDeviation_const {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    rmsDeviation (fun _ : Fin N ↦ c) = c := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [rmsDeviation_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN_ne, Real.sqrt_sq hc]

end RMSDeviation

end Papers.arxiv_2606_12876
