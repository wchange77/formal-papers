module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Varun Srivastava, Mert
   Pilanci, "Matrix Compression via Randomized Low Rank and Low Precision Factorization",
   arXiv:2310.11028 (v1), https://arxiv.org/abs/2310.11028. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_11028.Defs
public import Papers.arxiv_2310_11028.GaussianEqualization
public import Papers.arxiv_2310_11028.Preliminaries

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import PaperLib.Probability.RandomMatrix.SubgaussianOperatorNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Direct-SVD Quantization and Deterministic LPLR-SVD Analysis (`arXiv:2310.11028v1`)

Least-squares projection superiority onto quantized singular bases (`Eq. (2)`), truncated SVD
factor bounds and tightness, large-`B'` projection convergence, a counterexample showing that the
literal mixed comparison between unscaled `Q(U_k)` and scaled `Q(U_k Σ_k)` in Section 2.2 fails
for all large `B'`, expected squared Frobenius error bounds for Direct-SVD Quantization and
`LPLR-SVD`, and concrete full-rank `2 × 2` witnesses under standard Lean axioms.

## Source correspondence (`arXiv:2310.11028v1`)

- `\label{eq:optimization-problem-projecting-onto-quantized-basis}`, Section 2.2 Eq. (2)
  (`main.tex:359-370`), `\label{eq:lplr-svd-approx-error-decomposition-step-1}`:
  `frobenius_mul_pinv_mul_sub_sq_le`, `topLeftSingularCols`, `transpose_mul_topLeftSingularCols`,
  `opNorm_topLeftSingularCols_eq_one`, `entryMaxNorm_topLeftSingularCols_le_one`,
  `frobenius_unscaledQuantizedBasis_pinv_mul_sub_sq_le`,
  `frobenius_quantizedBasis_pinv_mul_sub_sq_le`, `frobenius_ditheredMatrixQuant_sub_sq_le`,
  `tendsto_quantStep_zero`, `exists_bitBudget_frobenius_pinv_mul_le`,
  `exists_bitBudget_unscaledQuantizedBasis_pinv_mul_le`,
  `exists_bitBudget_lplrSvd_le_directSvdQuant_of_lt`, `counterexample_eq2_unscaled_vs_scaled`.
- `\label{app:direct-svd-quant-approximation-error-analysis}`,
  `\label{eq:direct-svd-quant-fronorm-error-step5}`:
  `frobenius_topRightSingularRows_sq`, `opNorm_topRightSingularRows_eq_one`,
  `entryMaxNorm_topRightSingularRows_le_one`, `singularValues_scaledLeftSingularCols_apply`,
  `opNorm_scaledLeftSingularCols_eq`, `minSingularValue_scaledLeftSingularCols_eq`,
  `frobenius_scaledLeftSingularCols_sq_le`, `entryMaxNorm_scaledLeftSingularCols_le`,
  `integral_frobenius_quantizedLeftSingularCols_mul_sub_sq_le`,
  `integral_frobenius_quantizedLeftSingularCols_sq_le`, `directSvdQuant_error_le_four_term`,
  `directSvdQuant_approx_error_le`, `exists_directSvdQuant_fin_two_witness`.
- `\label{app:lplr-svd-approximation-error-analysis}`,
  `\label{eq:lplr-svd-dynamic-range-second-quantizer}`:
  `exists_isFullSVD_entryMaxNorm_scaledLeftSingularCols_eq`, `lplrSvdBitBudgetB1`,
  `lplrSvdBitBudgetB2`, `lplrSvdBitBudgetB'`, `measureReal_entryMaxNorm_pinv_mul_gt_le`,
  `lplrSvd_unsaturated_error_le`, `lplrSvd_approx_error_le`,
  `exists_const_lplrSvd_approx_error_le`, `exists_lplrSvd_fin_two_witness`.

## Formalization Notes

- In Section 2.2 (`main.tex` lines 359–370), equation
  `\label{eq:optimization-problem-projecting-onto-quantized-basis}` projects `A` onto the
  unscaled quantized basis `Q(U_k)` (`arg min_X ‖Q(U_k) X - A‖_F² = Q(U_k)† A`), which beats any
  other right factor `W` paired with the **same** left factor `L = Q(U_k)` (and similarly for
  `L = Q(U_k Σ_k)` when `‖L (L† A) - A‖_F² < ‖L V_kᵀ - A‖_F²` as `B' → ∞`). However, the
  concluding comparison `‖Q(U_k) Q'(Q(U_k)† A) - A‖_F² ≤ ‖Q(U_k Σ_k) Q'(V_kᵀ) - A‖_F²` mixes
  unscaled `Q(U_k)` against scaled `Q(U_k Σ_k)`; under a shared quantizer `Q_{σ₁, B₁}` with
  dynamic range `σ₁`, quantizing unscaled `U_k` suffers larger relative quantization distortion
  than quantizing `U_k Σ_k`, so the literal mixed inequality can reverse for all `B' ≥ 6`
  (`counterexample_eq2_unscaled_vs_scaled`). Appendix I
  consistently fixes this by taking `L = Q(U_k Σ_k)` on both sides.
-/
public section
namespace Papers.arxiv_2310_11028
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma frobenius_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### 1. Least-squares projection superiority and truncated SVD factor bounds -/
/-- Projecting `A` onto `L` via `L.pinv * A` minimizes squared Frobenius residual over all `W`. -/
theorem frobenius_mul_pinv_mul_sub_sq_le {n k d : Type*} [Fintype n] [Fintype k] [Fintype d]
    (L : Matrix n k ℝ) (A : Matrix n d ℝ) (W : Matrix k d ℝ) :
    ‖L * (L.pinv * A) - A‖ ^ 2 ≤ ‖L * W - A‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (L.isMatrixLeastSquaresSol_pinv_mul A W) 2

/-- First `k` left singular columns `U_k ∈ ℝ^{n × k}` of a full SVD `D`. -/
noncomputable def topLeftSingularCols {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ)
    (hk : k ≤ min n d) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ D.U i (Fin.castLE (hk.trans (min_le_left n d)) j)
theorem topLeftSingularCols_def {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ) (hk : k ≤ min n d) :
    topLeftSingularCols D k hk =
      Matrix.of fun i j ↦ D.U i (Fin.castLE (hk.trans (min_le_left n d)) j) := by rfl
@[simp] theorem topLeftSingularCols_apply {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ)
    (hk : k ≤ min n d) (i : Fin n) (j : Fin k) : topLeftSingularCols D k hk i j =
      D.U i (Fin.castLE (hk.trans (min_le_left n d)) j) := by rfl

/-- Orthonormality `(U_k)ᵀ * U_k = 1` of the top `k` left singular columns. -/
theorem transpose_mul_topLeftSingularCols {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    (topLeftSingularCols D k hk)ᵀ * topLeftSingularCols D k hk = 1 := by
  ext i j; simpa only [Matrix.mul_apply, Matrix.transpose_apply, topLeftSingularCols,
    Matrix.of_apply, Matrix.one_apply, dotProduct, Matrix.FullSVD.toThin_U, Matrix.submatrix_apply,
    id_eq, Fin.castLE_castLE, Fin.castLE_inj] using
    hD.toOrderedThinSVD.1.dotProduct_col_U (Fin.castLE hk i) (Fin.castLE hk j)

/-- For `1 ≤ k ≤ min n d`, the Euclidean spectral norm of `topLeftSingularCols D k hk` is `1`. -/
theorem opNorm_topLeftSingularCols_eq_one {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d) :
    ‖(topLeftSingularCols D k hk).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  have hU : (topLeftSingularCols D k hk).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_mul_topLeftSingularCols hD hk
  have hsing := hU.singularValues_mul (1 : Matrix (Fin k) (Fin k) ℝ)
  rw [Matrix.mul_one] at hsing
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, hsing,
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  have hid : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  let _ : Nontrivial (EuclideanSpace ℝ (Fin k)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ),
    fun h ↦ by have := congrArg (fun v ↦ v.ofLp ⟨0, by omega⟩) h; norm_num at this⟩
  rw [hid, ContinuousLinearMap.norm_id]

/-- Every entry of `topLeftSingularCols D k hk` has magnitude at most `1`. -/
theorem entryMaxNorm_topLeftSingularCols_le_one {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    (topLeftSingularCols D k hk).entryMaxNorm ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact (Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ j ↦ Fin.elim0 j⟩
  · exact (entryMaxNorm_le_opNorm _).trans_eq (opNorm_topLeftSingularCols_eq_one hD hk_pos hk)

/-- Least-squares projection optimality onto quantized unscaled left singular vectors `Q(U_k)`
(Section 2.2 Eq. (2)): `‖Q(U_k) (Q(U_k)† A) - A‖_F² ≤ ‖Q(U_k) W - A‖_F²`. -/
theorem frobenius_unscaledQuantizedBasis_pinv_mul_sub_sq_le {n d k : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (D : Matrix.FullSVD n d) (hk : k ≤ min n d) (R₁ : ℝ)
    (B₁ : ℕ) (U₁ : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin k) (Fin d) ℝ) :
    ‖ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁ *
        ((ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁).pinv * A) - A‖ ^ 2 ≤
      ‖ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁ * W - A‖ ^ 2 :=
  frobenius_mul_pinv_mul_sub_sq_le _ A W

/-- Projecting `A` onto `Q(Ũ_k)` via `Q(Ũ_k)† * A` beats `topRightSingularRows`. -/
theorem frobenius_quantizedBasis_pinv_mul_sub_sq_le {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix.FullSVD n d) (hk : k ≤ min n d) (R₁ : ℝ) (B₁ : ℕ) (U₁ : Matrix (Fin n) (Fin k) ℝ) :
    ‖ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁ *
        ((ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁).pinv * A) - A‖ ^ 2 ≤
      ‖ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁ *
        topRightSingularRows D k hk - A‖ ^ 2 := frobenius_mul_pinv_mul_sub_sq_le _ A _

private lemma scaledLeftSingularCols_eq_mul_diagonal {n d k : ℕ} (D : Matrix.FullSVD n d)
    (hk : k ≤ min n d) : scaledLeftSingularCols D k hk =
      topLeftSingularCols D k hk * Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j)) := by
  ext i j; simp [topLeftSingularCols, Matrix.mul_diagonal, mul_comm]

/-- Squared Frobenius norm of the top `k` right singular rows `V_kᵀ` equals `k`. -/
theorem frobenius_topRightSingularRows_sq {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    ‖topRightSingularRows D k hk‖ ^ 2 = (k : ℝ) := by
  rw [← Matrix.frobenius_norm_transpose, frobenius_sq_eq_trace, Matrix.transpose_transpose,
    topRightSingularRows_mul_transpose hD hk]; simp [Matrix.trace]

/-- For `1 ≤ k ≤ min n d`, the Euclidean spectral norm of `topRightSingularRows D k hk` is `1`. -/
theorem opNorm_topRightSingularRows_eq_one {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d) :
    ‖(topRightSingularRows D k hk).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  have hU : (topRightSingularRows D k hk)ᵀ.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
    exact topRightSingularRows_mul_transpose hD hk
  have hsing := hU.singularValues_mul (1 : Matrix (Fin k) (Fin k) ℝ)
  rw [Matrix.mul_one, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint] at hsing
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, hsing,
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  have hid : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  let _ : Nontrivial (EuclideanSpace ℝ (Fin k)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ),
    fun h ↦ by have := congrArg (fun v ↦ v.ofLp ⟨0, by omega⟩) h; norm_num at this⟩
  rw [hid, ContinuousLinearMap.norm_id]

/-- Every entry of `topRightSingularRows D k hk` has magnitude at most `1`. -/
theorem entryMaxNorm_topRightSingularRows_le_one {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    (topRightSingularRows D k hk).entryMaxNorm ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact (Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun i _ ↦ Fin.elim0 i⟩
  · exact (entryMaxNorm_le_opNorm _).trans_eq (opNorm_topRightSingularRows_eq_one hD hk_pos hk)

/-- The top `k` singular values of `scaledLeftSingularCols D k hk` match those of `A`. -/
theorem singularValues_scaledLeftSingularCols_apply {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) (j : Fin k) :
    (scaledLeftSingularCols D k hk).toEuclideanLin.singularValues j =
      A.toEuclideanLin.singularValues j := by
  let sk : Fin k → ℝ := fun r ↦ D.s (Fin.castLE hk r)
  let C0 : Matrix.CompactSVD k k k := ⟨1, sk, 1⟩
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by rw [Matrix.transpose_one, Matrix.one_mul])
  have hC0 : C0.IsCompactSVD (Matrix.diagonal sk) :=
    ⟨h1, h1, fun r ↦ hD.2.2.1 (Fin.castLE hk r), by simp [C0, Matrix.CompactSVD.eval_def]⟩
  let C : Matrix.CompactSVD k k (min k k) := C0.castRank (min_self k).symm
  have hC : C.IsOrderedThinSVD (Matrix.diagonal sk) := ⟨hC0.castRank (min_self k).symm,
    fun a b hab ↦ by
      simp only [C, Matrix.CompactSVD.castRank_s, Function.comp_apply, C0, sk]
      exact hD.2.2.2.1 (show Fin.castLE hk (Fin.cast (min_self k) a) ≤
        Fin.castLE hk (Fin.cast (min_self k) b) from hab)⟩
  have hdiag_sv := hC.singularValues_eq ⟨j.1, by simp [j.2]⟩
  simp only [C, Matrix.CompactSVD.castRank_s, Function.comp_apply, C0, sk] at hdiag_sv
  rw [show Fin.castLE hk (Fin.cast (min_self k) ⟨j.1, by simp [j.2]⟩) = Fin.castLE hk j from
    Fin.ext rfl, hD.singularValues_eq (Fin.castLE hk j)] at hdiag_sv
  have hU : (topLeftSingularCols D k hk).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_mul_topLeftSingularCols hD hk
  rw [scaledLeftSingularCols_eq_mul_diagonal D hk, hU.singularValues_mul]
  exact hdiag_sv.symm

/-- For `1 ≤ k ≤ min n d`, the spectral norm of `scaledLeftSingularCols D k hk` equals `σ_1(A)`. -/
theorem opNorm_scaledLeftSingularCols_eq {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d) :
    ‖(scaledLeftSingularCols D k hk).toEuclideanLin.toContinuousLinearMap‖ =
      A.toEuclideanLin.singularValues 0 :=
  (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero _).trans
    (singularValues_scaledLeftSingularCols_apply hD hk ⟨0, hk₁⟩)

/-- Domain-minimum singular value of `scaledLeftSingularCols D k hk` equals `σ_k(A)`. -/
theorem minSingularValue_scaledLeftSingularCols_eq {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d) :
    (scaledLeftSingularCols D k hk).minSingularValue = A.toEuclideanLin.singularValues (k - 1) := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  exact singularValues_scaledLeftSingularCols_apply hD hk ⟨k - 1, Nat.sub_lt hk₁ one_pos⟩

/-- Squared Frobenius norm of `scaledLeftSingularCols D k hk` is at most `k * σ_1(A)^2`. -/
theorem frobenius_scaledLeftSingularCols_sq_le {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    ‖scaledLeftSingularCols D k hk‖ ^ 2 ≤ (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 := by
  rw [frobenius_sq_eq_trace, transpose_mul_scaledLeftSingularCols hD hk, Matrix.trace_diagonal]
  refine (Finset.sum_le_sum (g := fun _ : Fin k ↦ A.toEuclideanLin.singularValues 0 ^ 2)
    fun j _ ↦ ?_).trans_eq (by simp)
  have hmin : 0 < min n d := lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) hk
  refine pow_le_pow_left₀ (hD.2.2.1 _) ?_ 2
  rw [← hD.singularValues_eq ⟨0, hmin⟩]
  exact hD.2.2.2.1 (show (⟨0, hmin⟩ : Fin (min n d)) ≤ Fin.castLE hk j from Nat.zero_le _)

/-- Entrywise max-norm of `scaledLeftSingularCols D k hk` is bounded above by `σ_1(A)`. -/
theorem entryMaxNorm_scaledLeftSingularCols_le {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    (scaledLeftSingularCols D k hk).entryMaxNorm ≤ A.toEuclideanLin.singularValues 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact (Matrix.entryMaxNorm_le_iff _).mpr ⟨A.toEuclideanLin.singularValues_nonneg 0,
      fun _ j ↦ Fin.elim0 j⟩
  · exact (entryMaxNorm_le_opNorm _).trans_eq (opNorm_scaledLeftSingularCols_eq hD hk_pos hk)

/-- Worst-case tightness of `(scaledLeftSingularCols D k hk).entryMaxNorm ≤ σ_1(A)` at norm `r`. -/
theorem exists_isFullSVD_entryMaxNorm_scaledLeftSingularCols_eq {n d k : ℕ} (hk₁ : 1 ≤ k)
    (hk : k ≤ min n d) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (A : Matrix (Fin n) (Fin d) ℝ) (D : Matrix.FullSVD n d), D.IsFullSVD A ∧
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ r ∧
      (scaledLeftSingularCols D k hk).entryMaxNorm = r := by
  have hmin : 0 < min n d := lt_of_lt_of_le hk₁ hk
  let s : Fin (min n d) → ℝ := fun i ↦ if (i : ℕ) = 0 then r else 0
  let D : Matrix.FullSVD n d := ⟨1, s, 1⟩
  have hanti : Antitone s := fun a b hab ↦ by
    dsimp only [s]; by_cases hb : (b : ℕ) = 0
    · simp [Nat.eq_zero_of_le_zero (hb ▸ (show (a : ℕ) ≤ b from hab)), hb]
    · simp [hb]; split_ifs <;> linarith
  have hD : D.IsFullSVD D.eval :=
    ⟨by simp [D], by simp [D], fun _ ↦ by dsimp [D, s]; split_ifs <;> linarith, hanti, rfl⟩
  have hop : ‖D.eval.toEuclideanLin.toContinuousLinearMap‖ = r := by
    rw [← hD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm hmin]; simp [D, s]
  refine ⟨D.eval, D, hD, hop.le, le_antisymm
    ((entryMaxNorm_scaledLeftSingularCols_le hD hk).trans_eq
      (by rw [← hD.singularValues_eq ⟨0, hmin⟩]; simp [D, s])) ?_⟩
  have hentry := Matrix.abs_entry_le_entryMaxNorm (scaledLeftSingularCols D k hk)
    ⟨0, hmin.trans_le (min_le_left n d)⟩ ⟨0, hk₁⟩
  rwa [show scaledLeftSingularCols D k hk ⟨0, hmin.trans_le (min_le_left n d)⟩ ⟨0, hk₁⟩ = r by
    simp [scaledLeftSingularCols_apply, D, s, Matrix.one_apply], abs_of_nonneg hr] at hentry
/-! ### 2. Shared quantized-basis bounds and Direct-SVD Quantization error -/
private lemma abs_ditheredScalarQuant_le {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B) (x u : ℝ) :
    |ditheredScalarQuant R B x u| ≤ R := by
  have hΔ : 0 ≤ quantStep R B := by
    rw [quantStep_def]; exact div_nonneg (by linarith) (two_pow_sub_one_pos hB).le
  have hpow : 2 ≤ 2 ^ B := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hB
  set j := min ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2)
  have hlt : j + 1 < 2 ^ B := by have := min_le_right ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2); omega
  have hc : (j : ℝ) + 1 ≤ (2 : ℝ) ^ B - 1 := by
    simpa [Nat.cast_sub (by omega : 1 ≤ 2 ^ B)] using
      (show ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ B - 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_sub_one_of_lt hlt)
  have hj1 : ((j : ℝ) + 1) * quantStep R B ≤ 2 * R := (mul_le_mul_of_nonneg_right hc hΔ).trans_eq
    (by rw [quantStep_def]; exact mul_div_cancel₀ _ (two_pow_sub_one_pos hB).ne')
  have hlo : -R ≤ quantGridPoint R B j := by
    rw [quantGridPoint_def]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hhi : quantGridPoint R B j + quantStep R B ≤ R := by rw [quantGridPoint_def]; linarith
  rw [ditheredScalarQuant_def]; dsimp only
  change |if u < (x - quantGridPoint R B j) / quantStep R B then
    quantGridPoint R B j + quantStep R B else quantGridPoint R B j| ≤ R
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma frobenius_ditheredMatrixQuant_le {R : ℝ} {B n m : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (X U : Matrix (Fin n) (Fin m) ℝ) :
    ‖ditheredMatrixQuant R B X U‖ ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) * R := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (m : ℝ) * R ^ 2) fun _ _ ↦ (Finset.sum_le_sum
    (g := fun _ : Fin m ↦ R ^ 2) fun _ _ ↦ ?_).trans_eq (by simp)).trans_eq (by simp; ring)
  rw [← sq_abs, ditheredMatrixQuant_apply]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_ditheredScalarQuant_le hR hB _ _) 2
private lemma measurable_mul_sub_const_sq {α : Type*} [MeasurableSpace α] {n k d : ℕ}
    {f₁ : α → Matrix (Fin n) (Fin k) ℝ} {f₂ : α → Matrix (Fin k) (Fin d) ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (A : Matrix (Fin n) (Fin d) ℝ) :
    Measurable fun x ↦ ‖f₁ x * f₂ x - A‖ ^ 2 := by
  simp_rw [frobenius_sq_eq_sum_sq, Matrix.sub_apply, Matrix.mul_apply]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦
    ((Finset.measurable_sum _ fun j _ ↦ ?_).sub measurable_const).pow_const 2
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hf₁).mul
    ((Matrix.measurable_apply (i := j) (j := l)).comp hf₂)
private lemma norm_mul_sub_sq_le {n k d : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    {Y : Matrix (Fin k) (Fin d) ℝ} (A : Matrix (Fin n) (Fin d) ℝ) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hX : ‖X‖ ≤ C₁) (hY : ‖Y‖ ≤ C₂) :
    ‖X * Y - A‖ ^ 2 ≤ (C₁ * C₂ + ‖A‖) ^ 2 := by
  have hmul := (Matrix.frobenius_norm_mul X Y).trans (mul_le_mul hX hY (norm_nonneg Y) hC₁)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hmul le_rfl)) 2
private lemma sq_mul_div_two_pow_sub_one_sq_le (a m ε : ℝ) {B : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hε : 0 < ε) (hB_log : Real.logb 2 (a * Real.sqrt (m / ε) + 1) ≤ (B : ℝ)) :
    1 ≤ B ∧ a ^ 2 * m / ((2 : ℝ) ^ B - 1) ^ 2 ≤ ε := by
  have hs : 0 < a * Real.sqrt (m / ε) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hm hε))
  have hB : 1 ≤ B := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((Real.logb_pos (by norm_num) (by linarith)).trans_le hB_log))
  have hpow : a * Real.sqrt (m / ε) + 1 ≤ (2 : ℝ) ^ B := by
    simpa only [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hB_log
  have hsq : a ^ 2 * m / ε ≤ ((2 : ℝ) ^ B - 1) ^ 2 :=
    (show a ^ 2 * m / ε = (a * Real.sqrt (m / ε)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hm.le hε.le)]; ring).trans_le
      (pow_le_pow_left₀ hs.le (by linarith) 2)
  exact ⟨hB, (div_le_iff₀ (pow_pos (two_pow_sub_one_pos hB) 2)).mpr
    (by linarith [(div_le_iff₀ hε).mp hsq])⟩
private lemma three_term_quant_sum_le {n d k : ℕ} {σ₁ q₁ q₂ c ε : ℝ}
    (hk : (0 : ℝ) < k) (hσ₁ : 0 < σ₁) (hq₂ : 0 ≤ q₂) (hc : 0 < c) (hε : 0 < ε)
    (hε_up : ε ≤ c * (k : ℝ) * σ₁ ^ 2) (ht1 : (n : ℝ) * (k : ℝ) * q₁ ≤ ε / c)
    (ht2 : (d : ℝ) * (k : ℝ) * σ₁ ^ 2 * q₂ ≤ ε / c) :
    (n : ℝ) * (k : ℝ) * q₁ + (d : ℝ) * (k : ℝ) * σ₁ ^ 2 * q₂ +
      (n : ℝ) * (d : ℝ) * (k : ℝ) * q₁ * q₂ ≤ 3 * (ε / c) := by
  have hd_step : (d : ℝ) * q₂ ≤ ε / (c * (k : ℝ) * σ₁ ^ 2) := (le_div_iff₀ (by positivity)).mpr
    (by linarith [mul_le_mul_of_nonneg_left ht2 hc.le, show (d : ℝ) * q₂ * (c * (k : ℝ) * σ₁ ^ 2) =
      c * ((d : ℝ) * (k : ℝ) * σ₁ ^ 2 * q₂) by ring, mul_div_cancel₀ ε hc.ne'])
  have hprod := (mul_le_mul ht1 hd_step (by positivity) (by positivity)).trans
    (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hε_up) (by positivity))
  linarith [show (n : ℝ) * (d : ℝ) * (k : ℝ) * q₁ * q₂ =
    ((n : ℝ) * (k : ℝ) * q₁) * ((d : ℝ) * q₂) by ring]
private lemma pos_singularValue_zero_and_cond {n d k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d)
    (hσk : 0 < A.toEuclideanLin.singularValues (k - 1)) :
    0 < A.toEuclideanLin.singularValues 0 ∧ truncCondNumber A k =
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (k - 1) ∧
      0 < truncCondNumber A k := by
  have hmin : 0 < min n d := lt_of_lt_of_le hk₁ hk
  have hk_lt : k - 1 < min n d := lt_of_lt_of_le (Nat.sub_lt hk₁ one_pos) hk
  have h1 := hD.singularValues_eq ⟨k - 1, hk_lt⟩; have h0 := hD.singularValues_eq ⟨0, hmin⟩
  simp only at h1 h0
  have hσ₁ : 0 < A.toEuclideanLin.singularValues 0 := hσk.trans_le (by
    rw [← h1, ← h0]; exact hD.2.2.2.1 (show (⟨0, hmin⟩ : Fin (min n d)) ≤ _ from Nat.zero_le _))
  have hκ : truncCondNumber A k =
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (k - 1) := by
    rw [truncCondNumber_def, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  exact ⟨hσ₁, hκ, hκ ▸ div_pos hσ₁ hσk⟩
/-- Expected squared Frobenius error of `Q(Ũ_k) * V_kᵀ - A` under uniform dither. -/
theorem integral_frobenius_quantizedLeftSingularCols_mul_sub_sq_le {n d k B : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A)
    (hk : k ≤ min n d) (hσ₁ : 0 < A.toEuclideanLin.singularValues 0) (hB : 1 ≤ B) :
    ∫ U₁, ‖ditheredMatrixQuant (A.toEuclideanLin.singularValues 0) B
        (scaledLeftSingularCols D k hk) U₁ * topRightSingularRows D k hk - A‖ ^ 2
      ∂matrixDitherMeasure n k ≤ ‖A.truncatedSVD k - A‖ ^ 2 +
        (n : ℝ) * (k : ℝ) * (quantStep (A.toEuclideanLin.singularValues 0) B ^ 2 / 4) := by
  set σ₁ := A.toEuclideanLin.singularValues 0
  set Utilde := scaledLeftSingularCols D k hk; set VkT := topRightSingularRows D k hk
  have hmaxU : Utilde.entryMaxNorm ≤ σ₁ := entryMaxNorm_scaledLeftSingularCols_le hD hk
  simp_rw [show ∀ U₁, ditheredMatrixQuant σ₁ B Utilde U₁ * VkT - A =
    (Utilde * VkT - A) + (ditheredMatrixQuant σ₁ B Utilde U₁ - Utilde) * VkT from
      fun _ ↦ by rw [Matrix.sub_mul]; abel]
  rw [integral_frobenius_add_ditheredMatrixQuant_sub_mul_sq hσ₁ hB hmaxU (Utilde * VkT - A) VkT,
    frobenius_scaledLeftSingularCols_mul_sub_sq hD hk]
  have h2 := integral_frobenius_ditheredMatrixQuant_sub_mul_sq_le hσ₁ hB hmaxU VkT
  rw [frobenius_topRightSingularRows_sq hD hk] at h2; linarith
/-- Expected squared Frobenius norm of the quantized left singular factor `Q(Ũ_k)`. -/
theorem integral_frobenius_quantizedLeftSingularCols_sq_le {n d k B : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A)
    (hk : k ≤ min n d) (hσ₁ : 0 < A.toEuclideanLin.singularValues 0) (hB : 1 ≤ B) :
    ∫ U₁, ‖ditheredMatrixQuant (A.toEuclideanLin.singularValues 0) B
        (scaledLeftSingularCols D k hk) U₁‖ ^ 2 ∂matrixDitherMeasure n k ≤
      (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 +
        (n : ℝ) * (k : ℝ) * (quantStep (A.toEuclideanLin.singularValues 0) B ^ 2 / 4) := by
  set σ₁ := A.toEuclideanLin.singularValues 0; set Utilde := scaledLeftSingularCols D k hk
  have hmaxU : Utilde.entryMaxNorm ≤ σ₁ := entryMaxNorm_scaledLeftSingularCols_le hD hk
  conv_lhs => arg 2; ext U₁; rw [show ditheredMatrixQuant σ₁ B Utilde U₁ =
    Utilde + (1 : Matrix (Fin n) (Fin n) ℝ) * (ditheredMatrixQuant σ₁ B Utilde U₁ - Utilde) by
      rw [Matrix.one_mul, add_sub_cancel]]
  rw [integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq hσ₁ hB hmaxU Utilde 1]
  simp_rw [Matrix.one_mul]
  linarith [frobenius_scaledLeftSingularCols_sq_le hD hk,
    integral_frobenius_ditheredMatrixQuant_sub_sq_le hσ₁ hB hmaxU,
    show σ₁ ^ 2 * (n : ℝ) * (k : ℝ) / ((2 : ℝ) ^ B - 1) ^ 2 =
      (n : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4) by rw [quantStep_sq_div_four]; ring]
private lemma indicator_twoStageQuant_integrable_and_le {n d k B B' : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A)
    (hk : k ≤ min n d) (hσ₁ : 0 < A.toEuclideanLin.singularValues 0) {R₂ : ℝ} (hR₂ : 0 < R₂)
    (hB : 1 ≤ B) (hB' : 1 ≤ B') {S : Set (Matrix (Fin n) (Fin k) ℝ)} (hS : MeasurableSet S)
    {W : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin d) ℝ} (hmW : Measurable W)
    (hW_max : ∀ U₁ ∈ S, (W U₁).entryMaxNorm ≤ R₂) (hW_ls : ∀ U₁ ∈ S,
      ‖ditheredMatrixQuant (A.toEuclideanLin.singularValues 0) B
          (scaledLeftSingularCols D k hk) U₁ * W U₁ - A‖ ^ 2 ≤
        ‖ditheredMatrixQuant (A.toEuclideanLin.singularValues 0) B
          (scaledLeftSingularCols D k hk) U₁ * topRightSingularRows D k hk - A‖ ^ 2) :
    let σ₁ := A.toEuclideanLin.singularValues 0
    let L := ditheredMatrixQuant σ₁ B (scaledLeftSingularCols D k hk)
    let f : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ → ℝ := fun p ↦
      S.indicator (fun U₁ ↦ ‖L U₁ * ditheredMatrixQuant R₂ B' (W U₁) p.2 - A‖ ^ 2) p.1
    Integrable f ((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ∧
      ∫ p, f p ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤
        ‖A.truncatedSVD k - A‖ ^ 2 + (n : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4) +
          (d : ℝ) * (k : ℝ) * σ₁ ^ 2 * (quantStep R₂ B' ^ 2 / 4) +
          (n : ℝ) * (d : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4) * (quantStep R₂ B' ^ 2 / 4) := by
  intro σ₁ L f; set VkT := topRightSingularRows D k hk
  have hmL : Measurable L :=
    (measurable_ditheredMatrixQuant σ₁ B).comp (measurable_const.prodMk measurable_id)
  have hmQ2 : Measurable fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ ↦
      ditheredMatrixQuant R₂ B' (W p.1) p.2 :=
    (measurable_ditheredMatrixQuant R₂ B').comp ((hmW.comp measurable_fst).prodMk measurable_snd)
  have hf_m : Measurable f := (show f = (S ×ˢ Set.univ).indicator
      (fun p ↦ ‖L p.1 * ditheredMatrixQuant R₂ B' (W p.1) p.2 - A‖ ^ 2) by
        ext ⟨U₁, U₂⟩; by_cases h : U₁ ∈ S <;> simp [f, h]) ▸
    (measurable_mul_sub_const_sq (hmL.comp measurable_fst) hmQ2 A).indicator
      (hS.prod MeasurableSet.univ)
  have hC₁ : 0 ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) * σ₁ := by positivity
  have hf_int : Integrable f ((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) := by
    refine Integrable.of_bound hf_m.aestronglyMeasurable
      ((Real.sqrt ((n : ℝ) * (k : ℝ)) * σ₁ * (Real.sqrt ((k : ℝ) * (d : ℝ)) * R₂) + ‖A‖) ^ 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [f]; by_cases hp : p.1 ∈ S
    · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_mul_sub_sq_le A hC₁ (frobenius_ditheredMatrixQuant_le hσ₁.le hB _ _)
        (frobenius_ditheredMatrixQuant_le hR₂.le hB' _ _)
    · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
  refine ⟨hf_int, ?_⟩; rw [MeasureTheory.integral_prod _ hf_int]
  have hinner (U₁ : Matrix (Fin n) (Fin k) ℝ) : ∫ U₂, f (U₁, U₂) ∂matrixDitherMeasure k d ≤
      ‖L U₁ * VkT - A‖ ^ 2 + (d : ℝ) * (quantStep R₂ B' ^ 2 / 4) * ‖L U₁‖ ^ 2 := by
    dsimp only [f]; by_cases hU₁ : U₁ ∈ S
    · simp_rw [Set.indicator_of_mem hU₁, show ∀ U₂, L U₁ * ditheredMatrixQuant R₂ B' (W U₁) U₂ -
        A = (L U₁ * W U₁ - A) + L U₁ * (ditheredMatrixQuant R₂ B' (W U₁) U₂ - W U₁) from
          fun _ ↦ by rw [Matrix.mul_sub]; abel]
      rw [integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq hR₂ hB' (hW_max U₁ hU₁)
        (L U₁ * W U₁ - A) (L U₁)]
      linarith [hW_ls U₁ hU₁,
        integral_frobenius_mul_ditheredMatrixQuant_sub_sq_le hR₂ hB' (hW_max U₁ hU₁) (L U₁)]
    · simp_rw [Set.indicator_of_notMem hU₁, integral_zero]; positivity
  have hint1 : Integrable (fun U₁ ↦ ‖L U₁ * VkT - A‖ ^ 2) (matrixDitherMeasure n k) :=
    Integrable.of_bound (measurable_mul_sub_const_sq hmL measurable_const A).aestronglyMeasurable
      ((Real.sqrt ((n : ℝ) * (k : ℝ)) * σ₁ * ‖VkT‖ + ‖A‖) ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (norm_mul_sub_sq_le A hC₁ (frobenius_ditheredMatrixQuant_le hσ₁.le hB _ _) le_rfl))
  have hm2 : Measurable fun U₁ ↦ ‖L U₁‖ ^ 2 := by
    simpa only [Matrix.one_mul, sub_zero] using
      measurable_mul_sub_const_sq (measurable_const (a := (1 : Matrix (Fin n) (Fin n) ℝ))) hmL 0
  have hint2 : Integrable (fun U₁ ↦ ‖L U₁‖ ^ 2) (matrixDitherMeasure n k) :=
    Integrable.of_bound hm2.aestronglyMeasurable ((Real.sqrt ((n : ℝ) * (k : ℝ)) * σ₁) ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (frobenius_ditheredMatrixQuant_le hσ₁.le hB _ _) 2))
  refine (integral_mono hf_int.integral_prod_left (hint1.add (hint2.const_mul _)) hinner).trans ?_
  rw [integral_add' hint1 (hint2.const_mul _), integral_const_mul]
  have hI1 : ∫ U₁, ‖L U₁ * VkT - A‖ ^ 2 ∂matrixDitherMeasure n k ≤
      ‖A.truncatedSVD k - A‖ ^ 2 + (n : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4) :=
    integral_frobenius_quantizedLeftSingularCols_mul_sub_sq_le hD hk hσ₁ hB
  have hI2 : (d : ℝ) * (quantStep R₂ B' ^ 2 / 4) * ∫ U₁, ‖L U₁‖ ^ 2 ∂matrixDitherMeasure n k ≤
      (d : ℝ) * (quantStep R₂ B' ^ 2 / 4) *
        ((k : ℝ) * σ₁ ^ 2 + (n : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4)) :=
    mul_le_mul_of_nonneg_left (integral_frobenius_quantizedLeftSingularCols_sq_le hD hk hσ₁ hB)
      (by positivity)
  linarith [show (d : ℝ) * (quantStep R₂ B' ^ 2 / 4) *
      ((k : ℝ) * σ₁ ^ 2 + (n : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4)) =
    (d : ℝ) * (k : ℝ) * σ₁ ^ 2 * (quantStep R₂ B' ^ 2 / 4) +
      (n : ℝ) * (d : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4) * (quantStep R₂ B' ^ 2 / 4) by ring]
/-- Four-term expected squared Frobenius error bound for Direct-SVD Quantization. -/
theorem directSvdQuant_error_le_four_term {n d k B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A) (hk : k ≤ min n d)
    (hσ₁ : 0 < A.toEuclideanLin.singularValues 0) (hB : 1 ≤ B) (hB' : 1 ≤ B') :
    ∫ p, ‖(directSvdQuantFactorization D hk (A.toEuclideanLin.singularValues 0) B 1 B' p.1 p.2).1 *
        (directSvdQuantFactorization D hk (A.toEuclideanLin.singularValues 0) B 1 B' p.1 p.2).2 -
        A‖ ^ 2 ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤
      ‖A.truncatedSVD k - A‖ ^ 2 +
        (n : ℝ) * (k : ℝ) * (quantStep (A.toEuclideanLin.singularValues 0) B ^ 2 / 4) +
        (d : ℝ) * (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 * (quantStep 1 B' ^ 2 / 4) +
        (n : ℝ) * (d : ℝ) * (k : ℝ) *
          (quantStep (A.toEuclideanLin.singularValues 0) B ^ 2 / 4) * (quantStep 1 B' ^ 2 / 4) := by
  simpa only [Set.indicator_univ, directSvdQuantFactorization_def] using
    (indicator_twoStageQuant_integrable_and_le hD hk hσ₁ zero_lt_one hB hB' MeasurableSet.univ
      (measurable_const (a := topRightSingularRows D k hk))
      (fun _ _ ↦ entryMaxNorm_topRightSingularRows_le_one hD hk) (fun _ _ ↦ le_rfl)).2
/-- Expected squared Frobenius approximation error of Direct-SVD Quantization under logarithmic
bit-budget bounds when `0 < ε ≤ 3 k σ_1(A)^2`. -/
theorem directSvdQuant_approx_error_le {n d k B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d)
    {ε : ℝ} (hε : 0 < ε) (hε_upper : ε ≤ 3 * (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2)
    (hB_log : Real.logb 2 (A.toEuclideanLin.singularValues 0 *
      Real.sqrt (3 * (n : ℝ) * (k : ℝ) / ε) + 1) ≤ (B : ℝ))
    (hB'_log : Real.logb 2 (A.toEuclideanLin.singularValues 0 *
      Real.sqrt (3 * (d : ℝ) * (k : ℝ) / ε) + 1) ≤ (B' : ℝ)) :
    ∫ p, ‖(directSvdQuantFactorization D hk (A.toEuclideanLin.singularValues 0) B 1 B' p.1 p.2).1 *
        (directSvdQuantFactorization D hk (A.toEuclideanLin.singularValues 0) B 1 B' p.1 p.2).2 -
        A‖ ^ 2 ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤
      ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  set σ₁ := A.toEuclideanLin.singularValues 0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ (hk.trans (min_le_left n d)))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ (hk.trans (min_le_right n d)))
  have hσ₁ : 0 < σ₁ := lt_of_le_of_ne (A.toEuclideanLin.singularValues_nonneg 0)
    (Ne.symm fun h0 ↦ by rw [h0] at hε_upper; norm_num at hε_upper; linarith)
  obtain ⟨hB, hB_sq⟩ :=
    sq_mul_div_two_pow_sub_one_sq_le σ₁ (3 * (n : ℝ) * (k : ℝ)) ε hσ₁ (by positivity) hε hB_log
  obtain ⟨hB', hB'_sq⟩ :=
    sq_mul_div_two_pow_sub_one_sq_le σ₁ (3 * (d : ℝ) * (k : ℝ)) ε hσ₁ (by positivity) hε hB'_log
  have ht1 : (n : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4) ≤ ε / 3 := by
    rw [quantStep_sq_div_four]; linarith [show σ₁ ^ 2 * (3 * (n : ℝ) * (k : ℝ)) /
      ((2 : ℝ) ^ B - 1) ^ 2 = 3 * ((n : ℝ) * (k : ℝ) * (σ₁ ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2)) by ring]
  have ht2 : (d : ℝ) * (k : ℝ) * σ₁ ^ 2 * (quantStep 1 B' ^ 2 / 4) ≤ ε / 3 := by
    rw [quantStep_sq_div_four, one_pow]; linarith [show σ₁ ^ 2 * (3 * (d : ℝ) * (k : ℝ)) /
      ((2 : ℝ) ^ B' - 1) ^ 2 = 3 * ((d : ℝ) * (k : ℝ) * σ₁ ^ 2 * (1 / ((2 : ℝ) ^ B' - 1) ^ 2)) by
      ring]
  linarith [directSvdQuant_error_le_four_term hD hk hσ₁ hB hB',
    three_term_quant_sum_le hk_pos hσ₁ (by positivity) (by norm_num) hε hε_upper ht1 ht2]
private lemma finTwoDiag_isFullSVD :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let D : Matrix.FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
    A ≠ 0 ∧ D.IsFullSVD A ∧ A.toEuclideanLin.singularValues 0 = 2 ∧
      A.toEuclideanLin.singularValues 1 = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let D : Matrix.FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
  have hD : D.IsFullSVD A := ⟨by simp [D], by simp [D], fun i ↦ by fin_cases i <;> norm_num [D],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [D] at hab ⊢, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, Matrix.FullSVD.eval_def,
        Matrix.FullSVD.sigmaMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]⟩
  exact ⟨fun h ↦ by have := congrFun (congrFun h 0) 0; simp at this, hD,
    by simpa [D] using (hD.singularValues_eq ⟨0, by decide⟩).symm,
    by simpa [D] using (hD.singularValues_eq ⟨1, by decide⟩).symm⟩
/-- Concrete full-rank `2 × 2` witness satisfying `directSvdQuant_approx_error_le`. -/
theorem exists_directSvdQuant_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix.FullSVD 2 2) (hk : 2 ≤ min 2 2),
      A ≠ 0 ∧ D.IsFullSVD A ∧ 0 < A.toEuclideanLin.singularValues 1 ∧
      Real.logb 2 (A.toEuclideanLin.singularValues 0 * Real.sqrt (3 * (2 : ℝ) * 2 / 1) + 1) ≤
        (4 : ℕ) ∧
      ∫ p, ‖(directSvdQuantFactorization D hk (A.toEuclideanLin.singularValues 0) 4 1 4 p.1 p.2).1 *
          (directSvdQuantFactorization D hk (A.toEuclideanLin.singularValues 0) 4 1 4 p.1 p.2).2 -
          A‖ ^ 2 ∂((matrixDitherMeasure 2 2).prod (matrixDitherMeasure 2 2)) ≤
        ‖A.truncatedSVD 2 - A‖ ^ 2 + 1 := by
  obtain ⟨hne, hD, hσ₀, hσ₁_idx⟩ := finTwoDiag_isFullSVD
  have hlog : Real.logb 2 ((Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ
      ).toEuclideanLin.singularValues 0 * Real.sqrt (3 * (2 : ℝ) * 2 / 1) + 1) ≤ ((4 : ℕ) : ℝ) := by
    rw [hσ₀, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have hs : Real.sqrt (3 * (2 : ℝ) * 2 / 1) ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
    norm_num at hs ⊢; linarith
  exact ⟨_, _, by decide, hne, hD, by linarith, hlog, directSvdQuant_approx_error_le hD (by decide)
    (by decide) one_pos (by rw [hσ₀]; norm_num) hlog hlog⟩

/-! ### 2b. Section 2.2 Eq. (2): large-`B'` projection convergence and mixed counterexample -/

/-- Worst-case deterministic squared Frobenius error `‖Q_{R, B}(X; U) - X‖_F² ≤ k * d * Δ²`
whenever `X.entryMaxNorm ≤ R`. -/
theorem frobenius_ditheredMatrixQuant_sub_sq_le {R : ℝ} {B k d : ℕ}
    {X : Matrix (Fin k) (Fin d) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (U : Matrix (Fin k) (Fin d) ℝ) :
    ‖ditheredMatrixQuant R B X U - X‖ ^ 2 ≤ (k : ℝ) * (d : ℝ) * quantStep R B ^ 2 := by
  rw [frobenius_sq_eq_sum_sq]
  refine (Finset.sum_le_sum (g := fun _ : Fin k ↦ (d : ℝ) * quantStep R B ^ 2) fun i _ ↦
    (Finset.sum_le_sum (g := fun _ : Fin d ↦ quantStep R B ^ 2) fun j _ ↦ ?_).trans_eq
      (by simp)).trans_eq (by simp [mul_assoc])
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Matrix.sub_apply] using abs_ditheredMatrixQuant_sub_apply_le hR hB hX U i j) 2

/-- Uniform quantizer step size `Δ = 2 R / (2 ^ B - 1)` converges to `0` as `B → ∞`. -/
theorem tendsto_quantStep_zero (R : ℝ) :
    Filter.Tendsto (quantStep R) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun B : ℕ ↦ (2 : ℝ) ^ B - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun B : ℕ ↦ by
      have hlt : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
      have hc : (B : ℝ) + 1 ≤ (2 : ℝ) ^ B := by exact_mod_cast hlt
      linarith) tendsto_natCast_atTop_atTop
  exact (tendsto_const_nhds.div_atTop hpow).congr (fun B ↦ (quantStep_def R B).symm)

private lemma integrable_frobenius_mul_ditheredQuant_sub_sq {n k d B : ℕ}
    (L : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin k) (Fin d) ℝ) {R : ℝ} (hR : 0 < R) (hB : 1 ≤ B) :
    Integrable (fun U₂ ↦ ‖L * ditheredMatrixQuant R B X U₂ - A‖ ^ 2)
      (matrixDitherMeasure k d) := by
  have hmQ : Measurable fun U₂ : Matrix (Fin k) (Fin d) ℝ ↦ ditheredMatrixQuant R B X U₂ :=
    (measurable_ditheredMatrixQuant R B).comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound
    (measurable_mul_sub_const_sq measurable_const hmQ A).aestronglyMeasurable
    ((‖L‖ * (Real.sqrt ((k : ℝ) * (d : ℝ)) * R) + ‖A‖) ^ 2)
    (Filter.Eventually.of_forall fun U₂ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_mul_sub_sq_le A (norm_nonneg L) le_rfl (frobenius_ditheredMatrixQuant_le hR.le hB X U₂)

/-- Large-`B'` projection comparison: for any fixed left factor `L` and right factor `W`, if
`‖L * (L† * A) - A‖_F² < ‖L * W - A‖_F²`, then for all sufficiently large `B'`, quantizing
`L† * A` yields strictly/non-strictly smaller squared Frobenius error than quantizing `W`, both
pointwise across all dither matrices and in expectation over `matrixDitherMeasure k d`. -/
theorem exists_bitBudget_frobenius_pinv_mul_le {n k d : ℕ} (L : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin k) (Fin d) ℝ) {R₂ R₂' : ℝ}
    (hR₂ : 0 < R₂) (hR₂' : 0 < R₂') (hLA : (L.pinv * A).entryMaxNorm ≤ R₂)
    (hW : W.entryMaxNorm ≤ R₂') (hlt : ‖L * (L.pinv * A) - A‖ ^ 2 < ‖L * W - A‖ ^ 2) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ {B' : ℕ}, B₀ ≤ B' →
      (∀ U₂ U₂' : Matrix (Fin k) (Fin d) ℝ,
        ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2 ≤
          ‖L * ditheredMatrixQuant R₂' B' W U₂' - A‖ ^ 2) ∧
      ∫ U₂, ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2 ∂matrixDitherMeasure k d ≤
        ∫ U₂', ‖L * ditheredMatrixQuant R₂' B' W U₂' - A‖ ^ 2 ∂matrixDitherMeasure k d := by
  have hlt_norm : ‖L * (L.pinv * A) - A‖ < ‖L * W - A‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  set η : ℝ := (‖L * W - A‖ - ‖L * (L.pinv * A) - A‖) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  set Rmax : ℝ := max R₂ R₂'
  set M : ℝ := ‖L‖ * Real.sqrt ((k : ℝ) * (d : ℝ)) * (2 * Rmax)
  let B₀ : ℕ := max 1 ⌈M / η⌉₊
  refine ⟨B₀, le_max_left _ _, fun {B'} hB' ↦ ?_⟩
  have hB'1 : 1 ≤ B' := (le_max_left _ _).trans hB'
  have h2pow_gt : (B' : ℝ) ≤ (2 : ℝ) ^ B' - 1 := by
    have hlt_pow : B' + 1 ≤ 2 ^ B' := Nat.lt_two_pow_self
    have hc : ((B' : ℝ) + 1) ≤ (2 : ℝ) ^ B' := by exact_mod_cast hlt_pow
    linarith
  have h2B'_pos : 0 < (2 : ℝ) ^ B' - 1 := two_pow_sub_one_pos hB'1
  have hstep_le : M / ((2 : ℝ) ^ B' - 1) ≤ η := by
    have hceil : M / η ≤ (B' : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hB'))
    rw [div_le_iff₀ h2B'_pos, mul_comm]
    exact (div_le_iff₀ hη).mp (hceil.trans h2pow_gt)
  have herr_norm : ∀ {R : ℝ} {X : Matrix (Fin k) (Fin d) ℝ},
      0 < R → R ≤ Rmax → X.entryMaxNorm ≤ R → ∀ U : Matrix (Fin k) (Fin d) ℝ,
        ‖L * (ditheredMatrixQuant R B' X U - X)‖ ≤ η := fun {R X} hR hRle hX U ↦ by
    have hq := Real.sqrt_le_sqrt (frobenius_ditheredMatrixQuant_sub_sq_le hR hB'1 hX U)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (quantStep_pos hR hB'1).le] at hq
    have hq_step : quantStep R B' ≤ 2 * Rmax / ((2 : ℝ) ^ B' - 1) := by
      rw [quantStep_def]; exact div_le_div_of_nonneg_right (by linarith) h2B'_pos.le
    calc ‖L * (ditheredMatrixQuant R B' X U - X)‖
        ≤ ‖L‖ * ‖ditheredMatrixQuant R B' X U - X‖ := Matrix.frobenius_norm_mul L _
      _ ≤ ‖L‖ * (Real.sqrt ((k : ℝ) * (d : ℝ)) * quantStep R B') :=
          mul_le_mul_of_nonneg_left hq (norm_nonneg L)
      _ ≤ ‖L‖ * (Real.sqrt ((k : ℝ) * (d : ℝ)) * (2 * Rmax / ((2 : ℝ) ^ B' - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_step (Real.sqrt_nonneg _))
            (norm_nonneg L)
      _ = M / ((2 : ℝ) ^ B' - 1) := by dsimp only [M]; ring
      _ ≤ η := hstep_le
  set mid : ℝ := (‖L * (L.pinv * A) - A‖ + η) ^ 2
  have h1_sq : ∀ U₂ : Matrix (Fin k) (Fin d) ℝ,
      ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2 ≤ mid := fun U₂ ↦ by
    have hsplit : L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A =
        (L * (L.pinv * A) - A) +
          L * (ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - L.pinv * A) := by
      rw [Matrix.mul_sub]; abel
    have htri : ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ≤
        ‖L * (L.pinv * A) - A‖ +
          ‖L * (ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - L.pinv * A)‖ :=
      hsplit ▸ norm_add_le _ _
    have herr := herr_norm hR₂ (le_max_left _ _) hLA U₂
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have h2_sq : ∀ U₂' : Matrix (Fin k) (Fin d) ℝ,
      mid ≤ ‖L * ditheredMatrixQuant R₂' B' W U₂' - A‖ ^ 2 := fun U₂' ↦ by
    have hsplit : L * W - A = (L * ditheredMatrixQuant R₂' B' W U₂' - A) -
        L * (ditheredMatrixQuant R₂' B' W U₂' - W) := by rw [Matrix.mul_sub]; abel
    have htri : ‖L * W - A‖ ≤ ‖L * ditheredMatrixQuant R₂' B' W U₂' - A‖ +
        ‖L * (ditheredMatrixQuant R₂' B' W U₂' - W)‖ := hsplit ▸ norm_sub_le _ _
    have hb := herr_norm hR₂' (le_max_right _ _) hW U₂'
    have hle : ‖L * (L.pinv * A) - A‖ + η ≤ ‖L * ditheredMatrixQuant R₂' B' W U₂' - A‖ := by
      dsimp only [η] at htri hb ⊢; linarith
    exact pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hη.le) hle 2
  have hi1 := integrable_frobenius_mul_ditheredQuant_sub_sq L A (L.pinv * A) hR₂ hB'1
  have hi2 := integrable_frobenius_mul_ditheredQuant_sub_sq L A W hR₂' hB'1
  have hint_l : ∫ U₂, ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2
      ∂matrixDitherMeasure k d ≤ mid := by
    simpa [integral_const, probReal_univ] using integral_mono hi1 (integrable_const mid) h1_sq
  have hint_r : mid ≤ ∫ U₂', ‖L * ditheredMatrixQuant R₂' B' W U₂' - A‖ ^ 2
      ∂matrixDitherMeasure k d := by
    simpa [integral_const, probReal_univ] using integral_mono (integrable_const mid) hi2 h2_sq
  exact ⟨fun U₂ U₂' ↦ (h1_sq U₂).trans (h2_sq U₂'), hint_l.trans hint_r⟩

/-- Unscaled quantized-basis comparison (Section 2.2 Eq. (2)): fixing `L = Q_{R₁, B₁}(U_k; U₁)`,
whenever `‖L * (L† * A) - A‖_F² < ‖L * V_kᵀ - A‖_F²`, projecting onto `L` outperforms
quantizing `V_kᵀ` against the same left factor `L` for all sufficiently large `B'`. -/
theorem exists_bitBudget_unscaledQuantizedBasis_pinv_mul_le {n d k B₁ : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A)
    (hk : k ≤ min n d) (R₁ : ℝ) (U₁ : Matrix (Fin n) (Fin k) ℝ) {R₂ : ℝ} (hR₂ : 0 < R₂)
    (hLA : ((ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁).pinv * A).entryMaxNorm ≤ R₂)
    (hlt : ‖ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁ *
        ((ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁).pinv * A) - A‖ ^ 2 <
      ‖ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁ *
        topRightSingularRows D k hk - A‖ ^ 2) :
    let L := ditheredMatrixQuant R₁ B₁ (topLeftSingularCols D k hk) U₁
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ {B' : ℕ}, B₀ ≤ B' →
      (∀ U₂ U₂' : Matrix (Fin k) (Fin d) ℝ,
        ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2 ≤
          ‖L * ditheredMatrixQuant 1 B' (topRightSingularRows D k hk) U₂' - A‖ ^ 2) ∧
      ∫ U₂, ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2 ∂matrixDitherMeasure k d ≤
        ∫ U₂', ‖L * ditheredMatrixQuant 1 B' (topRightSingularRows D k hk) U₂' - A‖ ^ 2
          ∂matrixDitherMeasure k d :=
  exists_bitBudget_frobenius_pinv_mul_le _ A (topRightSingularRows D k hk) hR₂ zero_lt_one hLA
    (entryMaxNorm_topRightSingularRows_le_one hD hk) hlt

/-- Scaled quantized-basis comparison (`LPLR-SVD` vs `Direct-SVD` with shared left factor
`L = Q(U_k Σ_k)`): whenever `‖L * (L† * A) - A‖_F² < ‖L * V_kᵀ - A‖_F²`, projecting onto `L`
outperforms quantizing `V_kᵀ` for all sufficiently large `B'`. -/
theorem exists_bitBudget_lplrSvd_le_directSvdQuant_of_lt {n d k B₁ : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A)
    (hk : k ≤ min n d) (R₁ : ℝ) (U₁ : Matrix (Fin n) (Fin k) ℝ) {R₂ : ℝ} (hR₂ : 0 < R₂)
    (hLA : ((ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁).pinv * A).entryMaxNorm ≤
      R₂)
    (hlt : ‖ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁ *
        ((ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁).pinv * A) - A‖ ^ 2 <
      ‖ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁ *
        topRightSingularRows D k hk - A‖ ^ 2) :
    let L := ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ {B' : ℕ}, B₀ ≤ B' →
      (∀ U₂ U₂' : Matrix (Fin k) (Fin d) ℝ,
        ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2 ≤
          ‖L * ditheredMatrixQuant 1 B' (topRightSingularRows D k hk) U₂' - A‖ ^ 2) ∧
      ∫ U₂, ‖L * ditheredMatrixQuant R₂ B' (L.pinv * A) U₂ - A‖ ^ 2 ∂matrixDitherMeasure k d ≤
        ∫ U₂', ‖L * ditheredMatrixQuant 1 B' (topRightSingularRows D k hk) U₂' - A‖ ^ 2
          ∂matrixDitherMeasure k d :=
  exists_bitBudget_frobenius_pinv_mul_le _ A (topRightSingularRows D k hk) hR₂ zero_lt_one hLA
    (entryMaxNorm_topRightSingularRows_le_one hD hk) hlt

private lemma ditheredScalarQuant_ten_two_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) (u : ℝ) :
    ditheredScalarQuant 10 2 x u = 10 / 3 ∨ ditheredScalarQuant 10 2 x u = -10 / 3 := by
  have hstep : quantStep 10 2 = 20 / 3 := by rw [quantStep_def]; norm_num
  have hfl : ⌊(x + 10) / quantStep 10 2⌋₊ = 1 := by
    rw [hstep, Nat.floor_eq_iff (by rcases hx with rfl | rfl <;> norm_num)]
    rcases hx with rfl | rfl <;> norm_num
  have hq : quantGridPoint 10 2 (min ⌊(x + 10) / quantStep 10 2⌋₊ (2 ^ 2 - 2)) = -10 / 3 := by
    rw [hfl, show min 1 (2 ^ 2 - 2) = 1 by decide, quantGridPoint_def, hstep]; norm_num
  rw [ditheredScalarQuant_def]; dsimp only; rw [hq, hstep]; split_ifs <;> norm_num

private lemma ditheredScalarQuant_ten_two_ten {u : ℝ} (hu : u < 1) :
    ditheredScalarQuant 10 2 10 u = 10 := by
  have hstep : quantStep 10 2 = 20 / 3 := by rw [quantStep_def]; norm_num
  have hfl : ⌊((10 : ℝ) + 10) / quantStep 10 2⌋₊ = 3 := by
    rw [hstep, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hq : quantGridPoint 10 2 (min ⌊((10 : ℝ) + 10) / quantStep 10 2⌋₊ (2 ^ 2 - 2)) = 10 / 3 :=
    by rw [hfl, show min 3 (2 ^ 2 - 2) = 2 by decide, quantGridPoint_def, hstep]; norm_num
  rw [ditheredScalarQuant_def]; dsimp only; rw [hq, hstep]
  have hcond : u < (10 - 10 / 3) / (20 / 3) := by norm_num; exact hu
  simp only [hcond, ↓reduceIte]; norm_num

private lemma unscaled_eq2_cex_props (U₁ : Matrix (Fin 2) (Fin 1) ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
    let D : Matrix.FullSVD 2 2 := ⟨1, ![10, 1], 1⟩
    let hk : 1 ≤ min 2 2 := by decide
    let L := ditheredMatrixQuant 10 2 (topLeftSingularCols D 1 hk) U₁
    (L.pinv * A).entryMaxNorm ≤ 2 ∧ ‖L‖ ≤ 5 ∧ ‖L * (L.pinv * A) - A‖ ^ 2 = 101 / 2 := by
  intro A D hk L
  have h0 : topLeftSingularCols D 1 hk 0 0 = 1 := by simp [D, Matrix.one_apply]
  have h1 : topLeftSingularCols D 1 hk 1 0 = 0 := by simp [D]
  have ha_sq : L 0 0 ^ 2 = 100 / 9 := by
    have hq : L 0 0 = 10 / 3 ∨ L 0 0 = -10 / 3 := by
      simpa only [L, ditheredMatrixQuant_apply, h0] using
        ditheredScalarQuant_ten_two_zero_or_one (Or.inr rfl) (U₁ 0 0)
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hb_sq : L 1 0 ^ 2 = 100 / 9 := by
    have hq : L 1 0 = 10 / 3 ∨ L 1 0 = -10 / 3 := by
      simpa only [L, ditheredMatrixQuant_apply, h1] using
        ditheredScalarQuant_ten_two_zero_or_one (Or.inl rfl) (U₁ 1 0)
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hLL : Lᴴ * L = ((200 : ℝ) / 9) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Fin.sum_univ_two]
    linarith [ha_sq, hb_sq]
  have hdet : IsUnit (Lᴴ * L).det := by rw [hLL, Matrix.det_fin_one]; norm_num
  have hinj : Function.Injective L.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  have hinv : (Lᴴ * L)⁻¹ = ((9 : ℝ) / 200) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_left_inv (by rw [hLL, smul_mul_smul_comm, Matrix.one_mul]; norm_num)
  have hpinv : L.pinv = ((9 : ℝ) / 200) • Lᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, hinv, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.smul_mul, Matrix.one_mul]
  have hA00 : A 0 0 = 10 := by simp [A]
  have hA01 : A 0 1 = 0 := by simp [A]
  have hA10 : A 1 0 = 0 := by simp [A]
  have hA11 : A 1 1 = 1 := by simp [A]
  have ha_abs : |L 0 0| ≤ 10 / 3 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    (by rw [sq_abs, ha_sq]; norm_num)
  have hb_abs : |L 1 0| ≤ 10 / 3 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    (by rw [sq_abs, hb_sq]; norm_num)
  refine ⟨(Matrix.entryMaxNorm_le_iff _).mpr ⟨by norm_num, fun i j ↦ ?_⟩, ?_, ?_⟩
  · rw [Subsingleton.elim i 0]; fin_cases j
    · rw [hpinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.transpose_apply, smul_eq_mul, smul_eq_mul]
      change |9 / 200 * L 0 0 * A 0 0 + 9 / 200 * L 1 0 * A 1 0| ≤ 2
      rw [hA00, hA10, show 9 / 200 * L 0 0 * 10 + 9 / 200 * L 1 0 * 0 = (9 / 20) * L 0 0 by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)]
      linarith
    · rw [hpinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.transpose_apply, smul_eq_mul, smul_eq_mul]
      change |9 / 200 * L 0 0 * A 0 1 + 9 / 200 * L 1 0 * A 1 1| ≤ 2
      rw [hA01, hA11, show 9 / 200 * L 0 0 * 0 + 9 / 200 * L 1 0 * 1 = (9 / 200) * L 1 0 by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 200)]
      linarith
  · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [frobenius_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    linarith [ha_sq, hb_sq]
  · rw [frobenius_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, hpinv]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two, hA00, hA01, hA10, hA11]
    have e00 : (L 0 0 * (9 / 200 * L 0 0 * 10 + 9 / 200 * L 1 0 * 0) - 10) ^ 2 = 25 := by
      rw [show L 0 0 * (9 / 200 * L 0 0 * 10 + 9 / 200 * L 1 0 * 0) - 10 =
        (9 / 20) * (L 0 0 ^ 2) - 10 by ring, ha_sq]; norm_num
    have e01 : (L 0 0 * (9 / 200 * L 0 0 * 0 + 9 / 200 * L 1 0 * 1) - 0) ^ 2 = 1 / 4 := by
      rw [show (L 0 0 * (9 / 200 * L 0 0 * 0 + 9 / 200 * L 1 0 * 1) - 0) ^ 2 =
        (81 / 40000) * (L 0 0 ^ 2) * (L 1 0 ^ 2) by ring, ha_sq, hb_sq]; norm_num
    have e10 : (L 1 0 * (9 / 200 * L 0 0 * 10 + 9 / 200 * L 1 0 * 0) - 0) ^ 2 = 25 := by
      rw [show (L 1 0 * (9 / 200 * L 0 0 * 10 + 9 / 200 * L 1 0 * 0) - 0) ^ 2 =
        (81 / 400) * (L 1 0 ^ 2) * (L 0 0 ^ 2) by ring, ha_sq, hb_sq]; norm_num
    have e11 : (L 1 0 * (9 / 200 * L 0 0 * 0 + 9 / 200 * L 1 0 * 1) - 1) ^ 2 = 1 / 4 := by
      rw [show L 1 0 * (9 / 200 * L 0 0 * 0 + 9 / 200 * L 1 0 * 1) - 1 =
        (9 / 200) * (L 1 0 ^ 2) - 1 by ring, hb_sq]; norm_num
    rw [e00, e01, e10, e11]; norm_num

private lemma scaled_eq2_cex_props {U₁ : Matrix (Fin 2) (Fin 1) ℝ} (hu : U₁ 0 0 < 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
    let D : Matrix.FullSVD 2 2 := ⟨1, ![10, 1], 1⟩
    let hk : 1 ≤ min 2 2 := by decide
    let L := ditheredMatrixQuant 10 2 (scaledLeftSingularCols D 1 hk) U₁
    ‖L‖ ≤ 11 ∧ ‖L * topRightSingularRows D 1 hk - A‖ ≤ 7 / 2 := by
  intro A D hk L
  have h0 : scaledLeftSingularCols D 1 hk 0 0 = 10 := by simp [D, Matrix.one_apply]
  have h1 : scaledLeftSingularCols D 1 hk 1 0 = 0 := by simp [D]
  have hV0 : topRightSingularRows D 1 hk 0 0 = 1 := by simp [D, Matrix.one_apply]
  have hV1 : topRightSingularRows D 1 hk 0 1 = 0 := by simp [D]
  have hA00 : A 0 0 = 10 := by simp [A]
  have hA01 : A 0 1 = 0 := by simp [A]
  have hA10 : A 1 0 = 0 := by simp [A]
  have hA11 : A 1 1 = 1 := by simp [A]
  have hL0 : L 0 0 = 10 := by
    simpa only [L, ditheredMatrixQuant_apply, h0] using ditheredScalarQuant_ten_two_ten hu
  have hL1_sq : L 1 0 ^ 2 = 100 / 9 := by
    have hq : L 1 0 = 10 / 3 ∨ L 1 0 = -10 / 3 := by
      simpa only [L, ditheredMatrixQuant_apply, h1] using
        ditheredScalarQuant_ten_two_zero_or_one (Or.inl rfl) (U₁ 1 0)
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hnormL : ‖L‖ ≤ 11 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    rw [frobenius_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hL0]
    linarith [hL1_sq])
  have hres : ‖L * topRightSingularRows D 1 hk - A‖ ≤ 7 / 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [frobenius_sq_eq_sum_sq]; simp_rw [Fin.sum_univ_two]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, hV0, hV1, hL0, hA00, hA01,
        hA10, hA11]
      linarith [hL1_sq])
  exact ⟨hnormL, hres⟩

/-- Counterexample to the literal mixed comparison in Section 2.2 Eq. (2) (`main.tex` line 370):
on the full-rank `2 × 2` matrix `A = diag(10, 1)` (`D = ⟨1, ![10, 1], 1⟩`, `k = 1`, `σ₁ = 10`),
with shared first quantizer `Q_{10, 2}` (which leaves both `U_1` and `Ũ_1 = U_1 Σ_1` unsaturated)
and second-quantizer dynamic ranges `R₂ = 2` (so `Q(U_1)† A` is unsaturated) and `R₂' = 1`
(so `V_1ᵀ` is unsaturated), for **every** `B' ≥ 6`:
1. At `U₁ = 0` (and every `U₁` with `U₁ 0 0 < 1`) and all `U₂, U₂'`,
   `42 < ‖Q(U_1) Q'_{2, B'}(Q(U_1)† A; U₂) - A‖_F²` while
   `‖Q(U_1 Σ_1) Q'_{1, B'}(V_1ᵀ; U₂') - A‖_F² < 17`;
2. Taking expectations over `matrixDitherMeasure`,
   `42 < 𝔼[‖Q(U_1) Q'(Q(U_1)† A) - A‖_F²]` whereas `𝔼[‖Q(U_1 Σ_1) Q'(V_1ᵀ) - A‖_F²] < 17`. -/
theorem counterexample_eq2_unscaled_vs_scaled :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
    let D : Matrix.FullSVD 2 2 := ⟨1, ![10, 1], 1⟩
    let hk : 1 ≤ min 2 2 := by decide
    let Uk := topLeftSingularCols D 1 hk
    let Utilde := scaledLeftSingularCols D 1 hk
    let VkT := topRightSingularRows D 1 hk
    A ≠ 0 ∧ A.rank = 2 ∧ D.IsFullSVD A ∧ Uk.entryMaxNorm ≤ 10 ∧ Utilde.entryMaxNorm ≤ 10 ∧
      VkT.entryMaxNorm ≤ 1 ∧
      (∀ U₁ : Matrix (Fin 2) (Fin 1) ℝ,
        ((ditheredMatrixQuant 10 2 Uk U₁).pinv * A).entryMaxNorm ≤ 2) ∧
      ∀ {B' : ℕ}, 6 ≤ B' →
        (∀ (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (U₂ U₂' : Matrix (Fin 1) (Fin 2) ℝ),
          U₁ 0 0 < 1 →
          ‖ditheredMatrixQuant 10 2 Utilde U₁ * ditheredMatrixQuant 1 B' VkT U₂' - A‖ ^ 2 <
            ‖ditheredMatrixQuant 10 2 Uk U₁ * ditheredMatrixQuant 2 B'
              ((ditheredMatrixQuant 10 2 Uk U₁).pinv * A) U₂ - A‖ ^ 2) ∧
        ∫ p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ,
            ‖ditheredMatrixQuant 10 2 Utilde p.1 * ditheredMatrixQuant 1 B' VkT p.2 - A‖ ^ 2
              ∂((matrixDitherMeasure 2 1).prod (matrixDitherMeasure 1 2)) <
          ∫ p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ,
            ‖ditheredMatrixQuant 10 2 Uk p.1 * ditheredMatrixQuant 2 B'
              ((ditheredMatrixQuant 10 2 Uk p.1).pinv * A) p.2 - A‖ ^ 2
              ∂((matrixDitherMeasure 2 1).prod (matrixDitherMeasure 1 2)) := by
  intro A D hk Uk Utilde VkT
  have hD : D.IsFullSVD A := ⟨by simp [D], by simp [D], fun i ↦ by fin_cases i <;> norm_num [D],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [D] at hab ⊢, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, Matrix.FullSVD.eval_def,
        Matrix.FullSVD.sigmaMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  have hrank : A.rank = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D.s i) = Finset.univ := by
      rw [Finset.filter_eq_self]; intro i _; fin_cases i <;> norm_num [D]
    rw [← hD.toOrderedThinSVD.card_pos_eq_rank]
    change (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D.s i).card = 2
    rw [hfilt]; simp
  have hUk : Uk.entryMaxNorm ≤ 10 :=
    (entryMaxNorm_topLeftSingularCols_le_one hD hk).trans (by norm_num)
  have hUtilde : Utilde.entryMaxNorm ≤ 10 :=
    (entryMaxNorm_scaledLeftSingularCols_le hD hk).trans_eq (by
      simpa [D] using (hD.singularValues_eq ⟨0, by decide⟩).symm)
  have hVkT : VkT.entryMaxNorm ≤ 1 := entryMaxNorm_topRightSingularRows_le_one hD hk
  have hpinv_max : ∀ U₁, ((ditheredMatrixQuant 10 2 Uk U₁).pinv * A).entryMaxNorm ≤ 2 :=
    fun U₁ ↦ (unscaled_eq2_cex_props U₁).1
  refine ⟨hne, hrank, hD, hUk, hUtilde, hVkT, hpinv_max, fun {B'} hB' ↦ ?_⟩
  have hB'1 : 1 ≤ B' := by omega
  have h2B'_ge : (63 : ℝ) ≤ (2 : ℝ) ^ B' - 1 := by
    have hpow : 2 ^ 6 ≤ 2 ^ B' := Nat.pow_le_pow_right (by decide : 0 < 2) hB'
    have hc : (64 : ℝ) ≤ (2 : ℝ) ^ B' := by exact_mod_cast hpow
    linarith
  have hstep2 : quantStep 2 B' ≤ 4 / 63 := by
    rw [quantStep_def, show (2 : ℝ) * 2 = 4 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2B'_ge
  have hstep1 : quantStep 1 B' ≤ 2 / 63 := by
    rw [quantStep_def, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2B'_ge
  have hL_lb : ∀ (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (U₂ : Matrix (Fin 1) (Fin 2) ℝ),
      (169 / 4 : ℝ) ≤ ‖ditheredMatrixQuant 10 2 Uk U₁ * ditheredMatrixQuant 2 B'
        ((ditheredMatrixQuant 10 2 Uk U₁).pinv * A) U₂ - A‖ ^ 2 := fun U₁ U₂ ↦ by
    obtain ⟨hmax, hLnorm, hLres⟩ := unscaled_eq2_cex_props U₁
    set L := ditheredMatrixQuant 10 2 Uk U₁
    have hq := frobenius_ditheredMatrixQuant_sub_sq_le two_pos hB'1 hmax U₂
    have hq_norm : ‖ditheredMatrixQuant 2 B' (L.pinv * A) U₂ - L.pinv * A‖ ≤ 1 / 10 := by
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hq.trans ?_)
      push_cast
      have hsq : quantStep 2 B' ^ 2 ≤ (4 / 63 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (quantStep_pos two_pos hB'1).le hstep2 2
      linarith
    have hpert : ‖L * (ditheredMatrixQuant 2 B' (L.pinv * A) U₂ - L.pinv * A)‖ ≤ 1 / 2 :=
      (Matrix.frobenius_norm_mul L _).trans (by nlinarith [norm_nonneg L])
    have hres_gt : 7 < ‖L * (L.pinv * A) - A‖ :=
      (Real.lt_sqrt_of_sq_lt (by rw [hLres]; norm_num)).trans_eq
        (Real.sqrt_sq (norm_nonneg _))
    have hsplit : L * (L.pinv * A) - A =
        (L * ditheredMatrixQuant 2 B' (L.pinv * A) U₂ - A) -
          L * (ditheredMatrixQuant 2 B' (L.pinv * A) U₂ - L.pinv * A) := by
      rw [Matrix.mul_sub]; abel
    have htri : ‖L * (L.pinv * A) - A‖ ≤ ‖L * ditheredMatrixQuant 2 B' (L.pinv * A) U₂ - A‖ +
        ‖L * (ditheredMatrixQuant 2 B' (L.pinv * A) U₂ - L.pinv * A)‖ := hsplit ▸ norm_sub_le _ _
    have hgt : (13 : ℝ) / 2 < ‖L * ditheredMatrixQuant 2 B' (L.pinv * A) U₂ - A‖ := by linarith
    exact (by norm_num : (169 / 4 : ℝ) = (13 / 2) ^ 2).trans_le
      (pow_le_pow_left₀ (by norm_num) hgt.le 2)
  have hR_ub : ∀ (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (U₂' : Matrix (Fin 1) (Fin 2) ℝ), U₁ 0 0 < 1 →
      ‖ditheredMatrixQuant 10 2 Utilde U₁ * ditheredMatrixQuant 1 B' VkT U₂' - A‖ ^ 2 < 17 :=
    fun U₁ U₂' hu ↦ by
      obtain ⟨hLnorm, hLres⟩ := scaled_eq2_cex_props hu
      set Ls := ditheredMatrixQuant 10 2 Utilde U₁
      have hq := frobenius_ditheredMatrixQuant_sub_sq_le one_pos hB'1 hVkT U₂'
      have hq_norm : ‖ditheredMatrixQuant 1 B' VkT U₂' - VkT‖ ≤ 1 / 20 := by
        refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hq.trans ?_)
        push_cast
        have hsq : quantStep 1 B' ^ 2 ≤ (2 / 63 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (quantStep_pos one_pos hB'1).le hstep1 2
        linarith
      have hpert : ‖Ls * (ditheredMatrixQuant 1 B' VkT U₂' - VkT)‖ ≤ 11 / 20 :=
        (Matrix.frobenius_norm_mul Ls _).trans (by nlinarith [norm_nonneg Ls])
      have hsplit : Ls * ditheredMatrixQuant 1 B' VkT U₂' - A =
          (Ls * VkT - A) + Ls * (ditheredMatrixQuant 1 B' VkT U₂' - VkT) := by
        rw [Matrix.mul_sub]; abel
      have hlt : ‖Ls * ditheredMatrixQuant 1 B' VkT U₂' - A‖ ≤ 41 / 10 := by
        rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
      exact (pow_le_pow_left₀ (norm_nonneg _) hlt 2).trans_lt (by norm_num)
  refine ⟨fun U₁ U₂ U₂' hu ↦ (hR_ub U₁ U₂' hu).trans (by linarith [hL_lb U₁ U₂]), ?_⟩
  let μ := (matrixDitherMeasure 2 1).prod (matrixDitherMeasure 1 2)
  have hprob_lt : ∀ᵐ U₁ ∂matrixDitherMeasure 2 1, U₁ 0 0 < 1 := by
    rw [ae_iff, show {U₁ : Matrix (Fin 2) (Fin 1) ℝ | ¬U₁ 0 0 < 1} =
        (fun U₁ : Matrix (Fin 2) (Fin 1) ℝ ↦ U₁ 0 0) ⁻¹' Set.Ici (1 : ℝ) by
      ext U₁; simp [not_lt]]
    rw [← Measure.map_apply Matrix.measurable_apply measurableSet_Ici,
      map_apply_matrixDitherMeasure, unitUniformMeasure_def,
      Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (1 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = {(1 : ℝ)} by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by subst h; norm_num⟩]
    exact Real.volume_singleton
  have hm_L : Measurable fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
      ditheredMatrixQuant 10 2 Uk p.1 :=
    (measurable_ditheredMatrixQuant 10 2).comp (measurable_const.prodMk measurable_fst)
  have hm_W : Measurable fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
      (ditheredMatrixQuant 10 2 Uk p.1).pinv * A :=
    TauCeti.measurable_matrix_mul.comp ((Matrix.measurable_pinv.comp hm_L).prodMk measurable_const)
  have hm_Q2 := (measurable_ditheredMatrixQuant 2 B').comp (hm_W.prodMk measurable_snd)
  have hiL : Integrable (fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
      ‖ditheredMatrixQuant 10 2 Uk p.1 *
        ditheredMatrixQuant 2 B' ((ditheredMatrixQuant 10 2 Uk p.1).pinv * A) p.2 - A‖ ^ 2) μ :=
    Integrable.of_bound (measurable_mul_sub_const_sq hm_L hm_Q2 A).aestronglyMeasurable
      ((Real.sqrt 2 * 10 * (Real.sqrt 2 * 2) + ‖A‖) ^ 2) (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_mul_sub_sq_le A (by positivity)
          ((frobenius_ditheredMatrixQuant_le (R := 10) (B := 2) (by norm_num) (by decide) _ _
            ).trans_eq (by norm_num))
          ((frobenius_ditheredMatrixQuant_le (R := 2) (B := B') two_pos.le hB'1 _ _
            ).trans_eq (by norm_num)))
  have hm_Ls : Measurable fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
      ditheredMatrixQuant 10 2 Utilde p.1 :=
    (measurable_ditheredMatrixQuant 10 2).comp (measurable_const.prodMk measurable_fst)
  have hm_Q1 : Measurable fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
      ditheredMatrixQuant 1 B' VkT p.2 :=
    (measurable_ditheredMatrixQuant 1 B' (n := 1) (m := 2)).comp
      (measurable_const.prodMk measurable_snd)
  have hiR : Integrable (fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
      ‖ditheredMatrixQuant 10 2 Utilde p.1 * ditheredMatrixQuant 1 B' VkT p.2 - A‖ ^ 2) μ :=
    Integrable.of_bound (measurable_mul_sub_const_sq hm_Ls hm_Q1 A).aestronglyMeasurable
      ((Real.sqrt 2 * 10 * (Real.sqrt 2 * 1) + ‖A‖) ^ 2) (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_mul_sub_sq_le A (by positivity)
          ((frobenius_ditheredMatrixQuant_le (R := 10) (B := 2) (by norm_num) (by decide) _ _
            ).trans_eq (by norm_num))
          ((frobenius_ditheredMatrixQuant_le (R := 1) (B := B') one_pos.le hB'1 _ _
            ).trans_eq (by norm_num)))
  have hae_lt : ∀ᵐ p ∂μ, p.1 0 0 < 1 := by
    rw [ae_iff, show {p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ | ¬p.1 0 0 < 1} =
        {U₁ : Matrix (Fin 2) (Fin 1) ℝ | ¬U₁ 0 0 < 1} ×ˢ Set.univ by ext p; simp,
      Measure.prod_prod, ae_iff.mp hprob_lt, zero_mul]
  have hae_R : ∀ᵐ p ∂μ,
      ‖ditheredMatrixQuant 10 2 Utilde p.1 * ditheredMatrixQuant 1 B' VkT p.2 - A‖ ^ 2 ≤ 17 :=
    hae_lt.mono fun p hp ↦ (hR_ub p.1 p.2 hp).le
  have hIntR : ∫ p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ,
      ‖ditheredMatrixQuant 10 2 Utilde p.1 * ditheredMatrixQuant 1 B' VkT p.2 - A‖ ^ 2 ∂μ ≤ 17 := by
    simpa [integral_const, probReal_univ] using integral_mono_ae hiR (integrable_const 17) hae_R
  have hIntL : (42 : ℝ) < ∫ p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ,
      ‖ditheredMatrixQuant 10 2 Uk p.1 *
        ditheredMatrixQuant 2 B' ((ditheredMatrixQuant 10 2 Uk p.1).pinv * A) p.2 - A‖ ^ 2 ∂μ := by
    have h169 : (169 / 4 : ℝ) ≤ ∫ p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ,
        ‖ditheredMatrixQuant 10 2 Uk p.1 *
          ditheredMatrixQuant 2 B' ((ditheredMatrixQuant 10 2 Uk p.1).pinv * A) p.2 -
            A‖ ^ 2 ∂μ := by
      simpa [integral_const, probReal_univ] using integral_mono (integrable_const (169 / 4)) hiL
        fun p ↦ hL_lb p.1 p.2
    linarith
  linarith
/-! ### 3. Deterministic LPLR-SVD dynamic range and approximation error -/
/-- First-quantizer variance bit-budget threshold `B_1` for `LPLR-SVD`. -/
noncomputable def lplrSvdBitBudgetB1 (σ₁ : ℝ) (n k : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (2 * σ₁ * Real.sqrt ((n : ℝ) * (k : ℝ) / ε) + 1)
theorem lplrSvdBitBudgetB1_def (σ₁ : ℝ) (n k : ℕ) (ε : ℝ) : lplrSvdBitBudgetB1 σ₁ n k ε =
    Real.logb 2 (2 * σ₁ * Real.sqrt ((n : ℝ) * (k : ℝ) / ε) + 1) := by rfl
/-- First-quantizer spectral-perturbation bit-budget threshold `B_2` for `LPLR-SVD`. -/
noncomputable def lplrSvdBitBudgetB2 (C κ : ℝ) (n k : ℕ) (R ε : ℝ) : ℝ :=
  Real.logb 2 (4 * C * κ / Real.log 2 *
    (Real.sqrt n + Real.sqrt k + Real.sqrt (Real.log (8 * (n : ℝ) * R ^ 2 / ε))) + 1)
theorem lplrSvdBitBudgetB2_def (C κ : ℝ) (n k : ℕ) (R ε : ℝ) :
    lplrSvdBitBudgetB2 C κ n k R ε = Real.logb 2 (4 * C * κ / Real.log 2 *
      (Real.sqrt n + Real.sqrt k + Real.sqrt (Real.log (8 * (n : ℝ) * R ^ 2 / ε))) + 1) := by rfl
/-- Second-quantizer bit-budget threshold `B'` for `LPLR-SVD`. -/
noncomputable def lplrSvdBitBudgetB' (σ₁ κ : ℝ) (d k : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (4 * σ₁ * κ * Real.sqrt ((d : ℝ) * (k : ℝ) / ε) + 1)
theorem lplrSvdBitBudgetB'_def (σ₁ κ : ℝ) (d k : ℕ) (ε : ℝ) : lplrSvdBitBudgetB' σ₁ κ d k ε =
    Real.logb 2 (4 * σ₁ * κ * Real.sqrt ((d : ℝ) * (k : ℝ) / ε) + 1) := by rfl
/-- High-probability second-quantizer dynamic-range bound for `LPLR-SVD` when `0 < ε < 8 n R^2`. -/
theorem measureReal_entryMaxNorm_pinv_mul_gt_le {n d k B : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d)
    (hσk : 0 < A.toEuclideanLin.singularValues (k - 1)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hε_lt : ε < 8 * (n : ℝ) * R ^ 2)
    (hB₂ : lplrSvdBitBudgetB2 (8 * Real.sqrt 8) (truncCondNumber A k) n k R ε ≤ (B : ℝ)) :
    (matrixDitherMeasure n k).real {U₁ | 2 * truncCondNumber A k <
        ((ditheredMatrixQuant (A.toEuclideanLin.singularValues 0) B
          (scaledLeftSingularCols D k hk) U₁).pinv * A).entryMaxNorm} ≤
      ε / (4 * (n : ℝ) * R ^ 2) := by
  set σ₁ := A.toEuclideanLin.singularValues 0; set σk := A.toEuclideanLin.singularValues (k - 1)
  set κ := truncCondNumber A k; set Utilde := scaledLeftSingularCols D k hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ (hk.trans (min_le_left n d)))
  have hopA : ‖A.toEuclideanLin.toContinuousLinearMap‖ = σ₁ :=
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero _
  obtain ⟨hσ₁, hκ_eq, hκ_pos⟩ := pos_singularValue_zero_and_cond hD hk₁ hk hσk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pos : 0 < Real.log (8 * (n : ℝ) * R ^ 2 / ε) := Real.log_pos ((one_lt_div hε).mpr hε_lt)
  set t := Real.sqrt (Real.log (8 * (n : ℝ) * R ^ 2 / ε))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hlog_pos
  have harg_pos : 0 < 4 * (8 * Real.sqrt 8) * κ / Real.log 2 *
      (Real.sqrt n + Real.sqrt k + t) := by positivity
  rw [lplrSvdBitBudgetB2_def] at hB₂
  have hB : 1 ≤ B := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((Real.logb_pos (by norm_num) (by linarith)).trans_le hB₂))
  have hpow : 4 * (8 * Real.sqrt 8) * κ / Real.log 2 *
      (Real.sqrt n + Real.sqrt k + t) + 1 ≤ (2 : ℝ) ^ B := by
    simpa only [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hB₂
  set K := quantStep σ₁ B / Real.log 2
  have hK_nonneg : 0 ≤ K := div_nonneg (quantStep_pos hσ₁ hB).le hlog2_pos.le
  have hCKt_le : 8 * Real.sqrt 8 * K * (Real.sqrt n + Real.sqrt k + t) ≤ σk / 2 := by
    have h2B_pos : 0 < (2 : ℝ) ^ B - 1 := two_pow_sub_one_pos hB
    have h1 : 4 * (8 * Real.sqrt 8) * (σ₁ / σk) / Real.log 2 *
        (Real.sqrt n + Real.sqrt k + t) ≤ (2 : ℝ) ^ B - 1 := by
      dsimp only [κ, σ₁, σk] at hpow; rw [hκ_eq] at hpow; linarith
    have h2 : 8 * Real.sqrt 8 * K * (Real.sqrt n + Real.sqrt k + t) =
        (σk / (2 * ((2 : ℝ) ^ B - 1))) * (4 * (8 * Real.sqrt 8) * (σ₁ / σk) / Real.log 2 *
          (Real.sqrt n + Real.sqrt k + t)) := by
      dsimp only [K]; rw [quantStep_def]; field_simp [hσk.ne', h2B_pos.ne', hlog2_pos.ne']; ring
    exact h2 ▸ (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [h2B_pos.ne'])
  let E : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ :=
    fun U₁ ↦ ditheredMatrixQuant σ₁ B Utilde U₁ - Utilde
  have hsub_set : {U₁ | 2 * κ <
      ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm} ⊆
      {U₁ | 8 * Real.sqrt 8 * K * (Real.sqrt n + Real.sqrt k + t) <
        ‖(E U₁).toEuclideanLin.toContinuousLinearMap‖} := by
    intro U₁ hU₁; simp only [Set.mem_ofPred_eq] at hU₁ ⊢; by_contra! hle
    have hE_le : ‖(E U₁).toEuclideanLin.toContinuousLinearMap‖ ≤ σk / 2 := hle.trans hCKt_le
    have hw := minSingularValue_add_ge_sub_opNorm Utilde (E U₁)
    rw [minSingularValue_scaledLeftSingularCols_eq hD hk₁ hk,
      show Utilde + E U₁ = ditheredMatrixQuant σ₁ B Utilde U₁ by simp [E]] at hw
    have hpinv : ‖(ditheredMatrixQuant σ₁ B Utilde U₁).pinv.toEuclideanLin.toContinuousLinearMap‖ ≤
        2 / σk := (opNorm_pinv_eq_inv_minSingularValue (by linarith)).le.trans
      (inv_div σk (2 : ℝ) ▸ inv_anti₀ (by positivity) (by linarith))
    have hmax_le : ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm ≤ 2 * κ := by
      refine ((entryMaxNorm_le_opNorm _).trans (opNorm_mul_le _ _)).trans ?_
      rw [hopA]; dsimp only [κ, σ₁, σk]; rw [hκ_eq]
      exact (mul_le_mul_of_nonneg_right hpinv hσ₁.le).trans_eq (by ring)
    linarith
  have hmE (i : Fin n) (j : Fin k) : Measurable (fun U₁ ↦ E U₁ i j) := by
    simp only [E, Matrix.sub_apply, ditheredMatrixQuant_apply]; fun_prop
  have hindep_E : iIndepFun (fun p : Fin n × Fin k ↦ fun U₁ ↦ E U₁ p.1 p.2)
      (matrixDitherMeasure n k) := by
    simpa only [Function.comp_def, E, Matrix.sub_apply, ditheredMatrixQuant_apply] using
      (iIndepFun_apply_matrixDitherMeasure n k).comp (fun p u ↦
        ditheredScalarQuant σ₁ B (Utilde p.1 p.2) u - Utilde p.1 p.2) (fun _ ↦ by fun_prop)
  have hmaxU : Utilde.entryMaxNorm ≤ σ₁ := entryMaxNorm_scaledLeftSingularCols_le hD hk
  have hpsi_mem (i : Fin n) (j : Fin k) :
      MemOrliczPsi 2 (fun U₁ ↦ E U₁ i j) (matrixDitherMeasure n k) :=
    ProbabilityTheory.memOrliczPsi_two_of_ae_abs_le (hmE i j).aestronglyMeasurable
      (quantStep_pos hσ₁ hB).le
      (Filter.Eventually.of_forall fun U₁ ↦
        abs_ditheredMatrixQuant_sub_apply_le hσ₁ hB hmaxU U₁ i j)
  have hpsi_norm (i : Fin n) (j : Fin k) :
      psiOrliczNorm 2 (fun U₁ ↦ E U₁ i j) (matrixDitherMeasure n k) ≤ K :=
    ProbabilityTheory.psiOrliczNorm_two_le_div_log_two_of_ae_abs_le
      (hmE i j).aestronglyMeasurable (quantStep_pos hσ₁ hB).le
      (Filter.Eventually.of_forall fun U₁ ↦
        abs_ditheredMatrixQuant_sub_apply_le hσ₁ hB hmaxU U₁ i j)
  have htail := hindep_E.measureReal_opNorm_toEuclideanCLM_gt_le_of_memOrliczPsi_two
    (fun i j ↦ (hmE i j).aestronglyMeasurable) hpsi_mem
    (fun i j ↦ integral_ditheredMatrixQuant_sub_apply hσ₁ hB hmaxU i j)
    hK_nonneg hpsi_norm ht_pos.le
  simp only [Fintype.card_fin] at htail
  have hexp_eq : 2 * Real.exp (-(t ^ 2)) = ε / (4 * (n : ℝ) * R ^ 2) := by
    rw [Real.sq_sqrt hlog_pos.le, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hn_pos.ne', hR.ne', hε.ne']; ring
  exact (measureReal_mono hsub_set).trans (htail.trans_eq hexp_eq)
private lemma measurableSet_entryMaxNorm_pinv_mul_le {n d k : ℕ} (B : ℕ)
    (A : Matrix (Fin n) (Fin d) ℝ) (Utilde : Matrix (Fin n) (Fin k) ℝ) (σ₁ R₂ : ℝ) (hR₂ : 0 ≤ R₂) :
    Measurable (fun U₁ ↦ (ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A) ∧
      MeasurableSet {U₁ | ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm ≤ R₂} := by
  have hmW : Measurable (fun U₁ ↦ (ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A) :=
    TauCeti.measurable_matrix_mul.comp ((Matrix.measurable_pinv.comp
      ((measurable_ditheredMatrixQuant σ₁ B).comp (measurable_const.prodMk measurable_id))).prodMk
      measurable_const)
  refine ⟨hmW, (show {U₁ | ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm ≤ R₂} =
    ⋂ (i : Fin k) (j : Fin d), {U₁ | |((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A) i j| ≤ R₂}
    by ext U₁; simp [Matrix.entryMaxNorm_le_iff, hR₂]) ▸ MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun j ↦ measurableSet_le (continuous_abs.measurable.comp
        ((Matrix.measurable_apply (i := i) (j := j)).comp hmW)) measurable_const⟩
private lemma lplrSvd_unsat_integrable_and_le {n d k B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d)
    (hσk : 0 < A.toEuclideanLin.singularValues (k - 1)) {ε : ℝ} (hε : 0 < ε)
    (hε_upper : ε ≤ 4 * (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2)
    (hB₁ : lplrSvdBitBudgetB1 (A.toEuclideanLin.singularValues 0) n k ε ≤ (B : ℝ))
    (hB' : lplrSvdBitBudgetB' (A.toEuclideanLin.singularValues 0) (truncCondNumber A k) d k ε ≤
      (B' : ℝ)) :
    let σ₁ := A.toEuclideanLin.singularValues 0; let κ := truncCondNumber A k
    let Utilde := scaledLeftSingularCols D k hk
    let Ecal := {U₁ | ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm ≤ 2 * κ}
    let g := fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ ↦ Ecal.indicator
      (fun U₁ ↦ ‖ditheredMatrixQuant σ₁ B Utilde U₁ *
        ditheredMatrixQuant (2 * κ) B' ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A) p.2 - A‖ ^ 2)
      p.1
    MeasurableSet Ecal ∧ Integrable g ((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ∧
      ∫ p, g p ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤
        ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4 := by
  intro σ₁ κ Utilde Ecal g
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ (hk.trans (min_le_left n d)))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ (hk.trans (min_le_right n d)))
  obtain ⟨hσ₁, -, hκ_pos⟩ := pos_singularValue_zero_and_cond hD hk₁ hk hσk
  rw [lplrSvdBitBudgetB1_def] at hB₁; rw [lplrSvdBitBudgetB'_def] at hB'
  obtain ⟨hB_ge, hB₁_sq⟩ := sq_mul_div_two_pow_sub_one_sq_le (2 * σ₁) ((n : ℝ) * (k : ℝ)) ε
    (by positivity) (by positivity) hε hB₁
  obtain ⟨hB'_ge, hB'_sq⟩ := sq_mul_div_two_pow_sub_one_sq_le (4 * σ₁ * κ) ((d : ℝ) * (k : ℝ)) ε
    (by positivity) (by positivity) hε hB'
  obtain ⟨hmW, hEcal_meas⟩ :=
    measurableSet_entryMaxNorm_pinv_mul_le B A Utilde σ₁ (2 * κ) (by positivity)
  obtain ⟨hg_int, hstep⟩ := indicator_twoStageQuant_integrable_and_le hD hk hσ₁
    (by positivity : 0 < 2 * κ) hB_ge hB'_ge hEcal_meas hmW (fun _ h ↦ h)
    (fun U₁ _ ↦ frobenius_quantizedBasis_pinv_mul_sub_sq_le A D hk σ₁ B U₁)
  have hstep' : ∫ p, g p ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤ _ := hstep
  have hT3 : (n : ℝ) * (k : ℝ) * (quantStep σ₁ B ^ 2 / 4) ≤ ε / 4 := by
    rw [quantStep_sq_div_four]; linarith [show (2 * σ₁) ^ 2 * ((n : ℝ) * (k : ℝ)) /
      ((2 : ℝ) ^ B - 1) ^ 2 = 4 * ((n : ℝ) * (k : ℝ) * (σ₁ ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2)) by ring]
  have hT4 : (d : ℝ) * (k : ℝ) * σ₁ ^ 2 * (quantStep (2 * κ) B' ^ 2 / 4) ≤ ε / 4 := by
    rw [quantStep_sq_div_four]; linarith [show (4 * σ₁ * κ) ^ 2 * ((d : ℝ) * (k : ℝ)) /
      ((2 : ℝ) ^ B' - 1) ^ 2 =
        4 * ((d : ℝ) * (k : ℝ) * σ₁ ^ 2 * ((2 * κ) ^ 2 / ((2 : ℝ) ^ B' - 1) ^ 2)) by ring]
  have hsum := three_term_quant_sum_le hk_pos hσ₁ (by positivity) (by norm_num : (0 : ℝ) < 4)
    hε hε_upper hT3 hT4
  exact ⟨hEcal_meas, hg_int, by linarith⟩
/-- Expected squared Frobenius error of `LPLR-SVD` restricted to the unsaturation event `Ecal`. -/
theorem lplrSvd_unsaturated_error_le {n d k B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A) (hk₁ : 1 ≤ k) (hk : k ≤ min n d)
    (hσk : 0 < A.toEuclideanLin.singularValues (k - 1)) {ε : ℝ} (hε : 0 < ε)
    (hε_upper : ε ≤ 4 * (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2)
    (hB₁ : lplrSvdBitBudgetB1 (A.toEuclideanLin.singularValues 0) n k ε ≤ (B : ℝ))
    (hB' : lplrSvdBitBudgetB' (A.toEuclideanLin.singularValues 0) (truncCondNumber A k) d k ε ≤
      (B' : ℝ)) :
    let σ₁ := A.toEuclideanLin.singularValues 0; let κ := truncCondNumber A k
    let Utilde := scaledLeftSingularCols D k hk
    let Ecal := {U₁ | ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm ≤ 2 * κ}
    ∫ p, Ecal.indicator (fun U₁ ↦ ‖ditheredMatrixQuant σ₁ B Utilde U₁ *
        ditheredMatrixQuant (2 * κ) B' ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A) p.2 -
        A‖ ^ 2) p.1 ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤
      ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4 :=
  (lplrSvd_unsat_integrable_and_le hD hk₁ hk hσk hε hε_upper hB₁ hB').2.2
/-- Expected squared Frobenius approximation error of `LPLR-SVD`. -/
theorem lplrSvd_approx_error_le {n d k B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R : ℝ}
    (hA_rows : HasBoundedRowNorms A R) {D : Matrix.FullSVD n d} (hD : D.IsFullSVD A)
    (hk₁ : 1 ≤ k) (hk : k ≤ min n d) (hσk : 0 < A.toEuclideanLin.singularValues (k - 1))
    {ε : ℝ} (hε : 0 < ε) (hε_upper : ε ≤ 4 * (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2)
    (hB : max (lplrSvdBitBudgetB1 (A.toEuclideanLin.singularValues 0) n k ε)
      (lplrSvdBitBudgetB2 (8 * Real.sqrt 8) (truncCondNumber A k) n k R ε) ≤ (B : ℝ))
    (hB' : lplrSvdBitBudgetB' (A.toEuclideanLin.singularValues 0) (truncCondNumber A k) d k ε ≤
      (B' : ℝ)) :
    ∫ p, ‖(lplrSvdFactorization A D hk (A.toEuclideanLin.singularValues 0) B
          (2 * truncCondNumber A k) B' p.1 p.2).1 *
        (lplrSvdFactorization A D hk (A.toEuclideanLin.singularValues 0) B
          (2 * truncCondNumber A k) B' p.1 p.2).2 - A‖ ^ 2
      ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤
      ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  set σ₁ := A.toEuclideanLin.singularValues 0; set κ := truncCondNumber A k
  set Utilde := scaledLeftSingularCols D k hk
  set Ecal := {U₁ | ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm ≤ 2 * κ}
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁ (hk.trans (min_le_left n d)))
  have hR : 0 < R := hA_rows.pos
  have hmaxU : Utilde.entryMaxNorm ≤ σ₁ := entryMaxNorm_scaledLeftSingularCols_le hD hk
  obtain ⟨hEcal_meas, hg_unsat_int, h1⟩ := lplrSvd_unsat_integrable_and_le hD hk₁ hk hσk hε
    hε_upper ((le_max_left _ _).trans hB) hB'
  let g_unsat : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ → ℝ := fun p ↦ Ecal.indicator
    (fun U₁ ↦ ‖ditheredMatrixQuant σ₁ B Utilde U₁ *
      ditheredMatrixQuant (2 * κ) B' ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A) p.2 - A‖ ^ 2)
    p.1
  let g_sat : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ → ℝ := fun p ↦
    Ecalᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) p.1
  have hsplit (p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ) :
      ‖(lplrSvdFactorization A D hk σ₁ B (2 * κ) B' p.1 p.2).1 *
        (lplrSvdFactorization A D hk σ₁ B (2 * κ) B' p.1 p.2).2 - A‖ ^ 2 =
        g_unsat p + g_sat p := by
    by_cases hp : p.1 ∈ Ecal
    · rw [lplrSvdFactorization_of_unsaturated A D hk σ₁ B (2 * κ) B' p.1 p.2 hmaxU hp]
      simp [g_unsat, g_sat, hp, Utilde]
    · rw [lplrSvdFactorization_of_saturated A D hk σ₁ B (2 * κ) B' p.1 p.2 fun h ↦ hp h.2]
      simp [g_unsat, g_sat, hp]
  have hg_sat_int : Integrable g_sat ((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) :=
    ((integrable_const (‖A‖ ^ 2)).indicator hEcal_meas.compl).comp_fst (matrixDitherMeasure k d)
  simp_rw [hsplit]; rw [integral_add hg_unsat_int hg_sat_int]
  have h1' : ∫ p, g_unsat p ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤ _ := h1
  have hsat_eq : ∫ p, g_sat p ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) =
      (matrixDitherMeasure n k).real Ecalᶜ * ‖A‖ ^ 2 := by
    rw [MeasureTheory.integral_prod _ hg_sat_int]
    simp_rw [g_sat, integral_const, probReal_univ, one_smul]
    rw [integral_indicator_const _ hEcal_meas.compl, smul_eq_mul]
  have hsat_le : (matrixDitherMeasure n k).real Ecalᶜ * ‖A‖ ^ 2 ≤ ε / 4 := by
    have hA_frob : ‖A‖ ^ 2 ≤ (n : ℝ) * R ^ 2 := hA_rows.frobenius_sq_le
    rcases lt_or_ge ε (8 * (n : ℝ) * R ^ 2) with hlt | hge
    · have hp_le : (matrixDitherMeasure n k).real Ecalᶜ ≤ ε / (4 * (n : ℝ) * R ^ 2) := by
        rw [show Ecalᶜ = {U₁ | 2 * κ <
            ((ditheredMatrixQuant σ₁ B Utilde U₁).pinv * A).entryMaxNorm}
          by ext U₁; simp [Ecal]]
        exact measureReal_entryMaxNorm_pinv_mul_gt_le hD hk₁ hk hσk hR hε hlt
          ((le_max_right _ _).trans hB)
      exact (mul_le_mul hp_le hA_frob (sq_nonneg _) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hR.ne'])
    · have hp1 : (matrixDitherMeasure n k).real Ecalᶜ ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith [mul_le_mul hp1 hA_frob (sq_nonneg _) zero_le_one]
  linarith
/-- Existential-constant corollary of `lplrSvd_approx_error_le`. -/
theorem exists_const_lplrSvd_approx_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R : ℝ},
      HasBoundedRowNorms A R → ∀ {D : Matrix.FullSVD n d}, D.IsFullSVD A →
      1 ≤ k → ∀ (hk : k ≤ min n d), 0 < A.toEuclideanLin.singularValues (k - 1) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 4 * (k : ℝ) * A.toEuclideanLin.singularValues 0 ^ 2 →
      max (lplrSvdBitBudgetB1 (A.toEuclideanLin.singularValues 0) n k ε)
        (lplrSvdBitBudgetB2 C (truncCondNumber A k) n k R ε) ≤ (B : ℝ) →
      lplrSvdBitBudgetB' (A.toEuclideanLin.singularValues 0) (truncCondNumber A k) d k ε ≤
        (B' : ℝ) →
      ∫ p, ‖(lplrSvdFactorization A D hk (A.toEuclideanLin.singularValues 0) B
            (2 * truncCondNumber A k) B' p.1 p.2).1 *
          (lplrSvdFactorization A D hk (A.toEuclideanLin.singularValues 0) B
            (2 * truncCondNumber A k) B' p.1 p.2).2 - A‖ ^ 2
        ∂((matrixDitherMeasure n k).prod (matrixDitherMeasure k d)) ≤
        ‖A.truncatedSVD k - A‖ ^ 2 + ε :=
  ⟨8 * Real.sqrt 8, by positivity,
    fun {_ _ _ _ _ _ _} hA_rows {_} hD hk₁ hk hσk {_} hε hε_upper hB hB' ↦
      lplrSvd_approx_error_le hA_rows hD hk₁ hk hσk hε hε_upper hB hB'⟩
/-- Concrete full-rank `2 × 2` witness satisfying `lplrSvd_approx_error_le`. -/
theorem exists_lplrSvd_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix.FullSVD 2 2) (hk : 2 ≤ min 2 2) (B : ℕ),
      A ≠ 0 ∧ HasBoundedRowNorms A 2 ∧ D.IsFullSVD A ∧ 0 < A.toEuclideanLin.singularValues 1 ∧
      max (lplrSvdBitBudgetB1 (A.toEuclideanLin.singularValues 0) 2 2 1)
        (lplrSvdBitBudgetB2 (8 * Real.sqrt 8) (truncCondNumber A 2) 2 2 2 1) ≤ (B : ℝ) ∧
      lplrSvdBitBudgetB' (A.toEuclideanLin.singularValues 0) (truncCondNumber A 2) 2 2 1 ≤
        (6 : ℕ) ∧
      ∫ p, ‖(lplrSvdFactorization A D hk (A.toEuclideanLin.singularValues 0) B
            (2 * truncCondNumber A 2) 6 p.1 p.2).1 *
          (lplrSvdFactorization A D hk (A.toEuclideanLin.singularValues 0) B
            (2 * truncCondNumber A 2) 6 p.1 p.2).2 - A‖ ^ 2
        ∂((matrixDitherMeasure 2 2).prod (matrixDitherMeasure 2 2)) ≤
        ‖A.truncatedSVD 2 - A‖ ^ 2 + 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  obtain ⟨hne, hD, hσ₀, hσ₁_idx⟩ := finTwoDiag_isFullSVD
  have hrows : HasBoundedRowNorms A 2 := by
    rw [hasBoundedRowNorms_iff]; refine ⟨two_pos, fun i ↦ ?_⟩; fin_cases i <;> simp [A]
  have hκ : truncCondNumber A 2 = 2 := by
    rw [truncCondNumber_def, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
      hσ₀, show (2 : ℕ) - 1 = 1 from rfl, hσ₁_idx]; norm_num
  have hB' : lplrSvdBitBudgetB' (A.toEuclideanLin.singularValues 0) (truncCondNumber A 2)
      2 2 1 ≤ ((6 : ℕ) : ℝ) := by
    rw [lplrSvdBitBudgetB'_def, hσ₀, hκ, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have hs : Real.sqrt ((2 : ℝ) * (2 : ℝ) / 1) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    norm_num at hs ⊢; linarith
  have hB := Nat.le_ceil (max (lplrSvdBitBudgetB1 (A.toEuclideanLin.singularValues 0) 2 2 1)
    (lplrSvdBitBudgetB2 (8 * Real.sqrt 8) (truncCondNumber A 2) 2 2 2 1))
  exact ⟨A, _, by decide, _, hne, hrows, hD, by linarith, hB, hB',
    lplrSvd_approx_error_le hrows hD (by decide) (by decide) (by simpa using by linarith)
      one_pos (by rw [hσ₀]; norm_num) hB hB'⟩
end Papers.arxiv_2310_11028
