module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Naomi Sagan, Varun
   Srivastava, Andrea J. Goldsmith, Mert Pilanci, "Compressing Large Language Models using Low
   Rank and Low Precision Decomposition", arXiv:2405.18886 (v1),
   https://arxiv.org/abs/2405.18886. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Rank-Constrained Regression, Truncated SVD, and Alternating Least-Squares Updates

Formalizes the calibration-aware compression objectives, Eckart–Young–Mirsky two-factor SVD
approximation on `Matrix.FullSVD`, closed-form rank-constrained regression, alternating
least-squares factor updates, and positive-definite Hessian square-root reduction from
`arXiv:2405.18886v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2405_18886.calderaObjective`, `Papers.arxiv_2405_18886.lplrObjective`,
  `Papers.arxiv_2405_18886.scaledHessian`, `Papers.arxiv_2405_18886.firstCols`,
  `Papers.arxiv_2405_18886.lastCols`.
- `Papers.arxiv_2405_18886.svdTruncate`, `Papers.arxiv_2405_18886.svdTruncate_eq_asymmetric`,
  `Papers.arxiv_2405_18886.eckart_young_mirsky_svd`.
- `Papers.arxiv_2405_18886.rank_constrained_regression_le`,
  `Papers.arxiv_2405_18886.rank_constrained_regression_right_le`,
  `Papers.arxiv_2405_18886.rank_constrained_regression_gt`,
  `Papers.arxiv_2405_18886.exists_counterexample_lemma_b1_literal_transpose`,
  `Papers.arxiv_2405_18886.rank_constrained_regression_arbitrary_rank`.
- `Papers.arxiv_2405_18886.leftFactorUpdate`,
  `Papers.arxiv_2405_18886.leftFactorUpdate_isLeast`,
  `Papers.arxiv_2405_18886.leftFactorUpdate_eq_hessian_inv`,
  `Papers.arxiv_2405_18886.lplrObjective_leftFactorUpdate_eq_irreducible`,
  `Papers.arxiv_2405_18886.rightFactorUpdate`,
  `Papers.arxiv_2405_18886.rightFactorUpdate_isLeast`.
- `Papers.arxiv_2405_18886.frobeniusNorm_sub_mul_transpose_sq_eq_cfcSqrt`,
  `Papers.arxiv_2405_18886.isUnit_cfcSqrt_of_posDef`,
  `Papers.arxiv_2405_18886.cfcSqrt_eq_eigenvectorUnitary_mul_diagonal`,
  `Papers.arxiv_2405_18886.rank_constrained_regression_posDef_cfcSqrt`,
  `Papers.arxiv_2405_18886.rank_constrained_regression_posDef_spectral`.

## Source correspondence

- `arXiv:2405.18886v1`, `\label{eq:caldera_minimization_problem}` (`main.tex:366-373`),
  `\label{eq:data-aware-lplr-LeastSquaresObjective}` (`main.tex:410, 418-421`), and
  `\label{app:notations}` (`main.tex:1064, 1132`): `calderaObjective`, `lplrObjective`,
  `scaledHessian`, `firstCols`, `lastCols`.
- `arXiv:2405.18886v1`, `\label{lem:eckart-young-mirsky}` (`main.tex:2147-2152`): `svdTruncate`,
  `svdTruncate_eq_asymmetric`, `eckart_young_mirsky_svd` (on `Matrix.FullSVD`).
- `arXiv:2405.18886v1`, `\label{lem:rank-constrained-regression-problem-main}` (`main.tex:648-668`)
  and `\label{lem:rank-constrained-regression}` (`main.tex:1147-1263`):
  `rank_constrained_regression_le`, `rank_constrained_regression_right_le`,
  `rank_constrained_regression_gt`, `exists_counterexample_lemma_b1_literal_transpose`,
  `rank_constrained_regression_arbitrary_rank`.
- `arXiv:2405.18886v1`, `\label{subapp:update-equations-low-rank-factors}` (`main.tex:1274-1353`),
  `\label{eq:left-factor-update-svd}`: `leftFactorUpdate`, `leftFactorUpdate_isLeast`,
  `leftFactorUpdate_eq_hessian_inv`, `lplrObjective_leftFactorUpdate_eq_irreducible`,
  `rightFactorUpdate`, `rightFactorUpdate_isLeast`.
- `arXiv:2405.18886v1`, `\label{subapp:positive_definite_hessian_simplification}`
  (`main.tex:1815-1853`): `frobeniusNorm_sub_mul_transpose_sq_eq_cfcSqrt`,
  `cfcSqrt_eq_eigenvectorUnitary_mul_diagonal`, `rank_constrained_regression_posDef_cfcSqrt`,
  `rank_constrained_regression_posDef_spectral`.

## Formalization Notes

- In `arXiv:2405.18886v1`, `\label{lem:rank-constrained-regression}` (`main.tex:1162, 1256, 1257`),
  the `m > d` branch writes `Vᵀ` instead of `V̀ᵀ` on the right of `Σ̀`; replacing `Vᵀ` with `V̀ᵀ`
  restores global optimality (`rank_constrained_regression_gt`), whereas the literal `Vᵀ` formula
  is strictly suboptimal on a full-rank `3 × 2` example
  (`exists_counterexample_lemma_b1_literal_transpose`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2405_18886

open Matrix PaperLib PaperLib.Matrix
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Compression objectives, scaled Hessian, and identity column slices -/

/-- Calibration-aware matrix compression objective `‖(Q + L * R - W) * Xᵀ‖_F²`. -/
def calderaObjective {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin d) ℝ)
    (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  frobNorm ((Q + L * R - W) * Xᵀ) ^ 2

theorem calderaObjective_def {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin d) ℝ)
    (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) :
    calderaObjective W X Q L R = frobNorm ((Q + L * R - W) * Xᵀ) ^ 2 := rfl

/-- Calibration-aware low-rank factorization objective `‖(L * R - A) * Xᵀ‖_F²`. -/
def lplrObjective {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (L : Matrix (Fin n) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  frobNorm ((L * R - A) * Xᵀ) ^ 2

theorem lplrObjective_def {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (L : Matrix (Fin n) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) :
    lplrObjective A X L R = frobNorm ((L * R - A) * Xᵀ) ^ 2 := rfl

/-- With fixed backbone `Q`, `calderaObjective` equals `lplrObjective` on the residual `W - Q`. -/
theorem calderaObjective_eq_lplrObjective {n d m k : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin d) ℝ)
    (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) :
    calderaObjective W X Q L R = lplrObjective (W - Q) X L R := by
  rw [calderaObjective_def, lplrObjective_def]; congr 3; abel

/-- Scaled empirical Hessian `H = (1 / m) • (Xᵀ * X)` of the calibration matrix `X`. -/
def scaledHessian {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 : ℝ) / (m : ℝ)) • (Xᵀ * X)

theorem scaledHessian_def {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) :
    scaledHessian X = ((1 : ℝ) / (m : ℝ)) • (Xᵀ * X) := rfl

/-- For every calibration matrix `X`, `scaledHessian X` is positive semidefinite. -/
theorem posSemidef_scaledHessian {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) :
    (scaledHessian X).PosSemidef := by
  rw [scaledHessian_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_conjTranspose_mul_self X).smul (by positivity)

/-- For every calibration matrix `X`, `scaledHessian X` is symmetric (Hermitian). -/
theorem isHermitian_scaledHessian {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) :
    (scaledHessian X).IsHermitian :=
  (posSemidef_scaledHessian X).isHermitian

/-- Real-scalar rescaling `(m : ℝ) • scaledHessian X = Xᵀ * X` for `0 < m`. -/
theorem smul_scaledHessian {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) (hm : 0 < m) :
    (m : ℝ) • scaledHessian X = Xᵀ * X := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [scaledHessian_def, smul_smul, mul_one_div_cancel hm0, one_smul]

/-- Natural-scalar rescaling `m • scaledHessian X = Xᵀ * X` for `0 < m`. -/
theorem nsmul_scaledHessian {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) (hm : 0 < m) :
    m • scaledHessian X = Xᵀ * X := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_scaledHessian X hm]

private def rectDiag (m n : ℕ) (σ : ℕ → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then σ i else 0

@[simp]
private lemma rectDiag_apply (m n : ℕ) (σ : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag m n σ i j = if (i : ℕ) = (j : ℕ) then σ i else 0 := rfl

private lemma rectDiag_self (n : ℕ) (σ : ℕ → ℝ) :
    rectDiag n n σ = diagonal fun i : Fin n ↦ σ i := by
  ext i j; simp [diagonal_apply, Fin.ext_iff]

/-- Submatrix `I_k ∈ ℝ^{m × k}` formed by the first `k` columns of the `m × m` identity matrix. -/
def firstCols (m k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

theorem firstCols_def (m k : ℕ) :
    firstCols m k = Matrix.of fun (i : Fin m) (j : Fin k) ↦
      if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem firstCols_apply (m k : ℕ) (i : Fin m) (j : Fin k) :
    firstCols m k i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

/-- Submatrix `Ī_r ∈ ℝ^{m × r}` formed by the last `r` columns of the `m × m` identity matrix. -/
def lastCols (m r : ℕ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = m - r + (j : ℕ) then 1 else 0

theorem lastCols_def (m r : ℕ) :
    lastCols m r = Matrix.of fun (i : Fin m) (j : Fin r) ↦
      if (i : ℕ) = m - r + (j : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem lastCols_apply (m r : ℕ) (i : Fin m) (j : Fin r) :
    lastCols m r i j = if (i : ℕ) = m - r + (j : ℕ) then 1 else 0 := rfl

private lemma firstCols_eq_rectDiag (m k : ℕ) : firstCols m k = rectDiag m k fun _ ↦ 1 := rfl

private lemma rank_mul_fin_le {m k n : ℕ} (L : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin n) ℝ) : (L * R).rank ≤ k :=
  (rank_mul_le_left L R).trans (L.rank_le_card_width.trans_eq (Fintype.card_fin k))

private lemma sum_fin_ite_nat {m : ℕ} (t : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin m, if (i : ℕ) = t then f i else 0) = if t < m then f t else 0 := by
  by_cases h : t < m
  · rw [ite_eq_left h, Finset.sum_eq_single ⟨t, h⟩]
    · simp
    · exact fun i _ hi ↦ ite_eq_right fun heq ↦ hi (Fin.ext heq)
    · exact fun hc ↦ absurd (Finset.mem_univ _) hc
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun (heq : (i : ℕ) = t) ↦ h (heq ▸ i.2)

private lemma transpose_rectDiag (m n : ℕ) (σ : ℕ → ℝ) :
    (rectDiag m n σ)ᵀ = rectDiag n m σ := by
  ext i j; rw [transpose_apply, rectDiag_apply, rectDiag_apply]
  by_cases h : (j : ℕ) = (i : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma rectDiag_mul_rectDiag (m p n : ℕ) (f g : ℕ → ℝ) :
    rectDiag m p f * rectDiag p n g =
      rectDiag m n fun i ↦ if i < p then f i * g i else 0 := by
  ext i j; rw [Matrix.mul_apply, rectDiag_apply]
  have hterm (k : Fin p) :
      rectDiag m p f i k * rectDiag p n g k j =
        if (k : ℕ) = (i : ℕ) then (if (i : ℕ) = (j : ℕ) then f k * g k else 0) else 0 := by
    rw [rectDiag_apply, rectDiag_apply]
    by_cases hki : (k : ℕ) = (i : ℕ)
    · by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left hki.symm, ite_eq_left (hki.trans hij), ite_eq_left hki,
          ite_eq_left hij, hki]
      · rw [ite_eq_left hki.symm, ite_eq_right fun hkj ↦ hij (hki.symm.trans hkj), mul_zero,
          ite_eq_left hki, ite_eq_right hij]
    · rw [ite_eq_right (Ne.symm hki), zero_mul, ite_eq_right hki]
  simp_rw [hterm]
  rw [sum_fin_ite_nat (m := p) (i : ℕ) (fun t ↦ if (i : ℕ) = (j : ℕ) then f t * g t else 0)]
  by_cases hip : (i : ℕ) < p <;> by_cases hij : (i : ℕ) = (j : ℕ) <;> simp [hip, hij]

/-- The matrix rank of `firstCols m k` is at most `k`. -/
theorem rank_firstCols_le (m k : ℕ) : (firstCols m k).rank ≤ k :=
  (firstCols m k).rank_le_card_width.trans_eq (Fintype.card_fin k)

/-- The matrix rank of `lastCols m r` is at most `r`. -/
theorem rank_lastCols_le (m r : ℕ) : (lastCols m r).rank ≤ r :=
  (lastCols m r).rank_le_card_width.trans_eq (Fintype.card_fin r)

/-- When `k ≤ m`, the columns of `firstCols m k` are orthonormal: `I_kᵀ * I_k = 1`. -/
theorem transpose_firstCols_mul_firstCols {m k : ℕ} (hk : k ≤ m) :
    (firstCols m k)ᵀ * firstCols m k = 1 := by
  rw [firstCols_eq_rectDiag, transpose_rectDiag, rectDiag_mul_rectDiag, rectDiag_self]
  ext i j; rw [diagonal_apply, Matrix.one_apply, ite_eq_left (i.2.trans_le hk), one_mul]

/-- When `r ≤ m`, the columns of `lastCols m r` are orthonormal: `Ī_rᵀ * Ī_r = 1`. -/
theorem transpose_lastCols_mul_lastCols {m r : ℕ} (hr : r ≤ m) :
    (lastCols m r)ᵀ * lastCols m r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (x : Fin m) : (lastCols m r)ᵀ i x * lastCols m r x j =
      if (x : ℕ) = m - r + (i : ℕ) then (if i = j then 1 else 0) else 0 := by
    rw [transpose_apply, lastCols_apply, lastCols_apply]
    by_cases hx : (x : ℕ) = m - r + (i : ℕ)
    · by_cases hij : i = j
      · subst hij; rw [ite_eq_left hx, ite_eq_left hx, mul_one, ite_eq_left rfl]
      · have h2 : (x : ℕ) ≠ m - r + (j : ℕ) := fun h ↦ hij (Fin.ext (by omega))
        rw [ite_eq_left hx, ite_eq_right h2, mul_zero, ite_eq_left hx, ite_eq_right hij]
    · rw [ite_eq_right hx, zero_mul, ite_eq_right hx]
  simp_rw [hterm]
  rw [sum_fin_ite_nat (m := m) (m - r + (i : ℕ)) (fun _ ↦ if i = j then 1 else 0),
    ite_eq_left (by omega)]

/-- When `d ≤ m`, `firstCols m d` and `lastCols m (m - d)` have mutually orthogonal columns. -/
theorem transpose_firstCols_mul_lastCols {m d : ℕ} (hd : d ≤ m) :
    (firstCols m d)ᵀ * lastCols m (m - d) = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [transpose_apply, firstCols_apply, lastCols_apply]
  by_cases h1 : (x : ℕ) = (i : ℕ)
  · rw [ite_eq_left h1, ite_eq_right (by have := i.2; omega), mul_zero]
  · rw [ite_eq_right h1, zero_mul]

private lemma transpose_lastCols_mul_firstCols {m d : ℕ} (hd : d ≤ m) :
    (lastCols m (m - d))ᵀ * firstCols m d = 0 := by
  simpa using congrArg transpose (transpose_firstCols_mul_lastCols hd)

private lemma firstCols_mul_transpose_firstCols (m k : ℕ) :
    firstCols m k * (firstCols m k)ᵀ =
      diagonal fun i : Fin m ↦ if (i : ℕ) < k then (1 : ℝ) else 0 := by
  rw [firstCols_eq_rectDiag, transpose_rectDiag, rectDiag_mul_rectDiag, rectDiag_self]
  simp only [one_mul]

/-- Orthogonal completeness `I_d * I_dᵀ + Ī_{m - d} * Ī_{m - d}ᵀ = 1` for `d ≤ m`. -/
theorem firstCols_mul_transpose_firstCols_add_lastCols {m d : ℕ} (hd : d ≤ m) :
    firstCols m d * (firstCols m d)ᵀ + lastCols m (m - d) * (lastCols m (m - d))ᵀ = 1 := by
  rw [firstCols_mul_transpose_firstCols]; ext i j
  rw [Matrix.add_apply, diagonal_apply, Matrix.mul_apply, Matrix.one_apply]
  have hlast : (∑ t : Fin (m - d), lastCols m (m - d) i t * (lastCols m (m - d))ᵀ t j) =
      if i = j then (if d ≤ (i : ℕ) then 1 else 0) else 0 := by
    by_cases hid : d ≤ (i : ℕ)
    · have hlt : (i : ℕ) - d < m - d := by omega
      rw [Finset.sum_eq_single ⟨(i : ℕ) - d, hlt⟩]
      · have heq : m - (m - d) + ((i : ℕ) - d) = (i : ℕ) := by omega
        simp [hid, heq, Fin.ext_iff, eq_comm]
      · intro t _ ht
        have hne : (i : ℕ) ≠ m - (m - d) + (t : ℕ) :=
          fun h ↦ ht (Fin.ext (show (t : ℕ) = (i : ℕ) - d by omega))
        simp [hne]
      · exact fun hc ↦ absurd (Finset.mem_univ _) hc
    · rw [Finset.sum_eq_zero fun t _ ↦ by simp [show (i : ℕ) ≠ m - (m - d) + (t : ℕ) by omega]]
      simp [hid]
  rw [hlast]
  by_cases hij : i = j
  · subst hij; by_cases h : (i : ℕ) < d <;> simp [h, not_le.mpr, not_lt.mp]
  · simp [hij]

/-! ### 2. Truncated SVD on `Matrix.FullSVD`, unitary Frobenius invariance, and Eckart–Young -/

private lemma isFullSVD_mul_transpose_U {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.U * S.Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hS.1

private lemma isFullSVD_transpose_mul_U {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.Uᵀ * S.U = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hS.1

private lemma isFullSVD_transpose_mul_V {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.Vᵀ * S.V = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hS.2.1

private lemma isFullSVD_eq_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : A = S.U * S.sigmaMatrix * S.Vᵀ :=
  hS.2.2.2.2

private lemma isFullSVD_sigmaMatrix_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) :
    S.sigmaMatrix = rectDiag m n (toEuclideanLin A).singularValues := by
  ext i j
  rw [FullSVD.sigmaMatrix_apply, rectDiag_apply]
  by_cases h : (i : ℕ) = (j : ℕ)
  · rw [dite_eq_left h, ite_eq_left h]
    exact hS.singularValues_eq ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩
  · rw [dite_eq_right h, ite_eq_right h]

private lemma isFullSVD_transpose_U_mul_self {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) : S.Uᵀ * A = S.sigmaMatrix * S.Vᵀ := by
  calc S.Uᵀ * A = S.Uᵀ * (S.U * S.sigmaMatrix * S.Vᵀ) :=
        congrArg (S.Uᵀ * ·) (isFullSVD_eq_mul hS)
    _ = (S.Uᵀ * S.U) * S.sigmaMatrix * S.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = S.sigmaMatrix * S.Vᵀ := by rw [isFullSVD_transpose_mul_U hS, Matrix.one_mul]

private lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by
  simpa using frobNorm_smul (-1 : ℝ) A

private lemma frobeniusNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : frobNorm (A - B) = frobNorm (B - A) := by
  rw [← frobNorm_neg, neg_sub]

private lemma frobeniusNorm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNorm A ^ 2 = (Aᵀ * A).trace := by
  rw [frobNorm_sq_eq_sum_sq, trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_apply, sq]

private lemma frobeniusNorm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNorm A ^ 2 = (A * Aᵀ).trace := by
  rw [frobeniusNorm_sq_eq_trace_transpose_mul, trace_mul_comm]

/-- Left multiplication by any matrix with orthonormal columns (`Uᵀ * U = 1`) preserves the
Frobenius norm. -/
theorem frobeniusNorm_orthogonal_mul {m p n : ℕ} {U : Matrix (Fin m) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (B : Matrix (Fin p) (Fin n) ℝ) :
    frobNorm (U * B) = frobNorm B := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobeniusNorm_sq_eq_trace_transpose_mul, frobeniusNorm_sq_eq_trace_transpose_mul]
  have htr : (U * B)ᵀ * (U * B) = Bᵀ * B := by
    calc (U * B)ᵀ * (U * B) = Bᵀ * (Uᵀ * U) * B := by simp [Matrix.mul_assoc]
      _ = Bᵀ * B := by rw [hU, Matrix.mul_one]
  rw [htr]

/-- Right multiplication by any matrix with orthonormal rows (`V * Vᵀ = 1`) preserves the
Frobenius norm. -/
theorem frobeniusNorm_mul_orthogonal {m p n : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin n) ℝ} (hV : V * Vᵀ = 1) :
    frobNorm (B * V) = frobNorm B := by
  calc frobNorm (B * V) = frobNorm (B * V)ᵀ := (frobNorm_transpose _).symm
    _ = frobNorm (Vᵀ * Bᵀ) := by rw [transpose_mul]
    _ = frobNorm Bᵀ := frobeniusNorm_orthogonal_mul (U := Vᵀ) (by simpa using hV) Bᵀ
    _ = frobNorm B := frobNorm_transpose B

private lemma frobeniusNorm_sq_split_cols {m d n : ℕ} (hd : d ≤ m)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm W ^ 2 =
      frobNorm ((firstCols m d)ᵀ * W) ^ 2 +
        frobNorm ((lastCols m (m - d))ᵀ * W) ^ 2 := by
  rw [frobeniusNorm_sq_eq_trace_transpose_mul, frobeniusNorm_sq_eq_trace_transpose_mul,
    frobeniusNorm_sq_eq_trace_transpose_mul, ← trace_add]
  have hsum : ((firstCols m d)ᵀ * W)ᵀ * ((firstCols m d)ᵀ * W) +
      ((lastCols m (m - d))ᵀ * W)ᵀ * ((lastCols m (m - d))ᵀ * W) = Wᵀ * W := by
    calc _ = Wᵀ * (firstCols m d * (firstCols m d)ᵀ +
            lastCols m (m - d) * (lastCols m (m - d))ᵀ) * W := by
          simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Wᵀ * W := by rw [firstCols_mul_transpose_firstCols_add_lastCols hd, Matrix.mul_one]
  rw [hsum]

/-- Two-factor truncated SVD approximant `(U Σ^{1/2} I_k)(I_kᵀ Σ^{1/2} Vᵀ)` built from a full SVD
`S : Matrix.FullSVD m n`. -/
def svdTruncate {m n : ℕ} (S : Matrix.FullSVD m n) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  (S.U * S.sigmaMatrix.map Real.sqrt * firstCols n k) *
    ((firstCols m k)ᵀ * S.sigmaMatrix.map Real.sqrt * S.Vᵀ)

theorem svdTruncate_def {m n : ℕ} (S : Matrix.FullSVD m n) (k : ℕ) :
    svdTruncate S k =
      (S.U * S.sigmaMatrix.map Real.sqrt * firstCols n k) *
        ((firstCols m k)ᵀ * S.sigmaMatrix.map Real.sqrt * S.Vᵀ) := rfl

private lemma svdTruncate_eq_mul_rectDiag {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix.FullSVD m n} (hS : S.IsFullSVD A) (k : ℕ) :
    svdTruncate S k =
      S.U * rectDiag m n (fun i ↦ if i < k then (toEuclideanLin A).singularValues i else 0) *
        S.Vᵀ := by
  let s : ℕ → ℝ := fun i ↦ Real.sqrt ((toEuclideanLin A).singularValues i)
  have hmap : S.sigmaMatrix.map Real.sqrt = rectDiag m n s := by
    rw [isFullSVD_sigmaMatrix_eq hS]
    ext i j; rw [Matrix.map_apply, rectDiag_apply, rectDiag_apply]; split_ifs <;> simp [s]
  have hL : rectDiag m n s * firstCols n k =
      rectDiag m k (fun i ↦ if i < n then s i else 0) := by
    rw [firstCols_eq_rectDiag, rectDiag_mul_rectDiag]; simp only [mul_one]
  have hR : (firstCols m k)ᵀ * rectDiag m n s =
      rectDiag k n (fun i ↦ if i < m then s i else 0) := by
    rw [firstCols_eq_rectDiag, transpose_rectDiag, rectDiag_mul_rectDiag]; simp only [one_mul]
  have hLR : rectDiag m k (fun i ↦ if i < n then s i else 0) *
        rectDiag k n (fun i ↦ if i < m then s i else 0) =
      rectDiag m n (fun i ↦ if i < k then (toEuclideanLin A).singularValues i else 0) := by
    rw [rectDiag_mul_rectDiag]; ext i j; rw [rectDiag_apply, rectDiag_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hjm : (j : ℕ) < m := hij ▸ i.2
      simp [hij, hjm, j.2, s, Real.mul_self_sqrt ((toEuclideanLin A).singularValues_nonneg _)]
    · simp [hij]
  rw [svdTruncate_def, hmap]
  calc (S.U * rectDiag m n s * firstCols n k) * ((firstCols m k)ᵀ * rectDiag m n s * S.Vᵀ)
      = S.U * ((rectDiag m n s * firstCols n k) * ((firstCols m k)ᵀ * rectDiag m n s)) *
          S.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL, hR, hLR]

/-- Asymmetric two-factor identity `(U I_k)(I_kᵀ Σ̃ Vᵀ) = svdTruncate S k` for any full SVD `S`
of `A`. -/
theorem svdTruncate_eq_asymmetric {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (S : Matrix.FullSVD m n) (hS : S.IsFullSVD A) (k : ℕ) :
    (S.U * firstCols m k) * ((firstCols m k)ᵀ * S.sigmaMatrix * S.Vᵀ) = svdTruncate S k := by
  rw [svdTruncate_eq_mul_rectDiag hS]
  have hmid : firstCols m k * (firstCols m k)ᵀ * S.sigmaMatrix =
      rectDiag m n (fun i ↦ if i < k then (toEuclideanLin A).singularValues i else 0) := by
    rw [firstCols_mul_transpose_firstCols, isFullSVD_sigmaMatrix_eq hS]
    ext i j; rw [diagonal_mul, rectDiag_apply, rectDiag_apply]; split_ifs <;> simp
  calc (S.U * firstCols m k) * ((firstCols m k)ᵀ * S.sigmaMatrix * S.Vᵀ)
      = S.U * (firstCols m k * (firstCols m k)ᵀ * S.sigmaMatrix) * S.Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmid]

private lemma sum_singularValues_sq_Ico_eq_filter_fin {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ico k (min m n), (toEuclideanLin A).singularValues i ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
        (toEuclideanLin A).singularValues i ^ 2 := by
  symm
  refine Finset.sum_bij_ne_zero (fun (i : Fin m) _ _ ↦ (i : ℕ)) ?_
    (fun _ _ _ _ _ _ h ↦ Fin.ext h) ?_ fun _ _ _ ↦ rfl
  · intro i hi hne
    have hin : (i : ℕ) < n := lt_of_not_ge fun hge ↦ hne <| by
      have hge' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ (i : ℕ) := by
        simpa [finrank_euclideanSpace] using hge
      rw [(toEuclideanLin A).singularValues_of_finrank_le hge', zero_pow two_ne_zero]
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, lt_min i.2 hin⟩
  · intro j hj hne
    rcases Finset.mem_Ico.mp hj with ⟨hkj, hjmin⟩
    exact ⟨⟨j, hjmin.trans_le (min_le_left _ _)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩,
      hne, rfl⟩

private lemma sum_singularValues_sq_filter_fin_min_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ k ≤ (j : ℕ)),
        (toEuclideanLin A).singularValues j ^ 2 =
      ∑ i ∈ Finset.Ico k (min m n), (toEuclideanLin A).singularValues i ^ 2 := by
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ fun _ _ ↦ rfl
  · intro j hj
    have hjlt : (j : ℕ) < min m n := by have h2 := j.2; simp only [Fintype.card_fin] at h2; omega
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, hjlt⟩
  · intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hki, hilt⟩
    have hilt' : i < min (Fintype.card (Fin n)) (Fintype.card (Fin m)) := by
      simp only [Fintype.card_fin]; omega
    exact ⟨⟨i, hilt'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, rfl⟩

/-- **Eckart–Young–Mirsky theorem in two-factor SVD form.** For every
`A : Matrix (Fin m) (Fin n) ℝ`, `S : Matrix.FullSVD m n` with `hS : S.IsFullSVD A`, and target
rank `k : ℕ`, `A_k = svdTruncate S k` has rank at most `k`, achieves squared Frobenius residual
`∑_{i ∈ [k, min m n)} σ_i(A)² = ∑_{i : Fin m, k ≤ i} σ_i(A)²`, and minimizes
`frobNorm (A - B) ^ 2` over all matrices `B` of rank at most `k`. -/
theorem eckart_young_mirsky_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix.FullSVD m n) (hS : S.IsFullSVD A) (k : ℕ) :
    (svdTruncate S k).rank ≤ k ∧
      frobNorm (A - svdTruncate S k) ^ 2 =
        ∑ i ∈ Finset.Ico k (min m n), (toEuclideanLin A).singularValues i ^ 2 ∧
      frobNorm (A - svdTruncate S k) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
          (toEuclideanLin A).singularValues i ^ 2 ∧
      ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
        frobNorm (A - svdTruncate S k) ^ 2 ≤ frobNorm (A - B) ^ 2 := by
  have hrank : (svdTruncate S k).rank ≤ k := by rw [svdTruncate_def]; exact rank_mul_fin_le _ _
  let f : ℕ → ℝ := fun i ↦ if k ≤ i then (toEuclideanLin A).singularValues i else 0
  have hdiff : A - svdTruncate S k = S.U * rectDiag m n f * S.Vᵀ := by
    calc A - svdTruncate S k
        = S.U * S.sigmaMatrix * S.Vᵀ -
            S.U * rectDiag m n (fun i ↦ if i < k then (toEuclideanLin A).singularValues i else 0) *
              S.Vᵀ := by
          rw [svdTruncate_eq_mul_rectDiag hS]; exact congrArg (· - _) (isFullSVD_eq_mul hS)
      _ = _ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, isFullSVD_sigmaMatrix_eq hS]; congr 2; ext i j
          rw [Matrix.sub_apply, rectDiag_apply, rectDiag_apply, rectDiag_apply]
          by_cases hij : (i : ℕ) = (j : ℕ)
          · by_cases hjk : (j : ℕ) < k
            · have hnjk : ¬ k ≤ (j : ℕ) := not_le.mpr hjk
              simp [f, hij, hjk, hnjk]
            · have hk_le : k ≤ (j : ℕ) := not_lt.mp hjk
              simp [f, hij, hjk, hk_le]
          · simp [hij]
  have hsq : frobNorm (A - svdTruncate S k) ^ 2 =
      ∑ i ∈ Finset.Ico k (min m n), (toEuclideanLin A).singularValues i ^ 2 := by
    rw [hdiff,
      frobeniusNorm_mul_orthogonal _ (V := S.Vᵀ) (by simpa using isFullSVD_transpose_mul_V hS),
      frobeniusNorm_orthogonal_mul (isFullSVD_transpose_mul_U hS),
      frobeniusNorm_sq_eq_trace_mul_transpose, transpose_rectDiag, rectDiag_mul_rectDiag,
      rectDiag_self, trace_diagonal]
    have hterm (i : Fin m) :
        (if (i : ℕ) < n then f i * f i else 0) =
          if (i : ℕ) < n ∧ k ≤ (i : ℕ) then (toEuclideanLin A).singularValues i ^ 2 else 0 := by
      by_cases hin : (i : ℕ) < n <;> by_cases hik : k ≤ (i : ℕ) <;> simp [f, hin, hik, sq]
    simp_rw [hterm, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (i : Fin m) _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      fun _ _ ↦ rfl
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hin, hik⟩
      exact Finset.mem_Ico.mpr ⟨hik, lt_min i.2 hin⟩
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hkj, hjmin⟩
      exact ⟨⟨j, hjmin.trans_le (min_le_left _ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjmin.trans_le (min_le_right _ _), hkj⟩, rfl⟩
  refine ⟨hrank, hsq, hsq.trans (sum_singularValues_sq_Ico_eq_filter_fin A k), fun B hB ↦ ?_⟩
  open scoped Matrix.Norms.Frobenius in
  calc frobNorm (A - svdTruncate S k) ^ 2
      = ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ k ≤ (j : ℕ)),
          (toEuclideanLin A).singularValues j ^ 2 := by
        rw [hsq, sum_singularValues_sq_filter_fin_min_eq]
    _ ≤ ‖A - B‖ ^ 2 := sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hB
    _ = frobNorm (A - B) ^ 2 := by rw [frobNorm_eq_frobenius_norm]

/-! ### 3. Rank-constrained regression: full-rank cases, typo counterexample, and arbitrary rank -/

private lemma singularValues_ne_zero_of_lt_rank {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ)
    {i : ℕ} (hi : i < X.rank) : (toEuclideanLin X).singularValues i ≠ 0 := by
  rw [Ne, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← rank_eq_finrank_range_toEuclideanLin]
  exact not_le.mpr hi

private lemma sigma_mul_firstCols_eq_diagonal {m d : ℕ} {X : Matrix (Fin m) (Fin d) ℝ}
    {SX : Matrix.FullSVD m d} (hSX : SX.IsFullSVD X) (hm : m ≤ d) :
    SX.sigmaMatrix * firstCols d m =
      diagonal fun i : Fin m ↦ (toEuclideanLin X).singularValues i := by
  rw [isFullSVD_sigmaMatrix_eq hSX, firstCols_eq_rectDiag, rectDiag_mul_rectDiag, rectDiag_self]
  ext i j; rw [diagonal_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (i.2.trans_le hm), mul_one]
  · rw [ite_eq_right hij, ite_eq_right hij]

private lemma sigma_eq_mul_transpose_firstCols {m d : ℕ} {X : Matrix (Fin m) (Fin d) ℝ}
    {SX : Matrix.FullSVD m d} (hSX : SX.IsFullSVD X) (hm : m ≤ d) :
    SX.sigmaMatrix = (SX.sigmaMatrix * firstCols d m) * (firstCols d m)ᵀ := by
  rw [sigma_mul_firstCols_eq_diagonal hSX hm, isFullSVD_sigmaMatrix_eq hSX]; ext i c
  rw [diagonal_mul, rectDiag_apply, transpose_apply, firstCols_apply]
  by_cases h : (c : ℕ) = (i : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

private lemma transpose_firstCols_mul_sigma_eq_diagonal {m d : ℕ} {X : Matrix (Fin m) (Fin d) ℝ}
    {SX : Matrix.FullSVD m d} (hSX : SX.IsFullSVD X) (hd : d ≤ m) :
    (firstCols m d)ᵀ * SX.sigmaMatrix =
      diagonal fun i : Fin d ↦ (toEuclideanLin X).singularValues i := by
  rw [isFullSVD_sigmaMatrix_eq hSX, firstCols_eq_rectDiag, transpose_rectDiag,
    rectDiag_mul_rectDiag, rectDiag_self]
  ext i j; rw [diagonal_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (i.2.trans_le hd), one_mul]
  · rw [ite_eq_right hij, ite_eq_right hij]

private lemma sigma_eq_firstCols_mul {m d : ℕ} {X : Matrix (Fin m) (Fin d) ℝ}
    {SX : Matrix.FullSVD m d} (hSX : SX.IsFullSVD X) (hd : d ≤ m) :
    SX.sigmaMatrix = firstCols m d * ((firstCols m d)ᵀ * SX.sigmaMatrix) := by
  rw [transpose_firstCols_mul_sigma_eq_diagonal hSX hd, isFullSVD_sigmaMatrix_eq hSX]; ext r j
  rw [mul_diagonal, rectDiag_apply, firstCols_apply]
  by_cases h : (r : ℕ) = (j : ℕ)
  · rw [ite_eq_left h, ite_eq_left h, one_mul, h]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

private lemma isUnit_diagonal_of_ne_zero {r : ℕ} {f : Fin r → ℝ} (hf : ∀ i, f i ≠ 0) :
    IsUnit (diagonal f) :=
  (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_diagonal]; exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf i)

/-- **Global optimality of rank-constrained regression (`m ≤ d` case).** Given
`Y : Matrix (Fin m) (Fin n) ℝ`, full-row-rank `X : Matrix (Fin m) (Fin d) ℝ` (`m ≤ d`,
`X.rank = m`), `SX : Matrix.FullSVD m d` with `hSX : SX.IsFullSVD X`, and
`SY : Matrix.FullSVD m n` with `hSY : SY.IsFullSVD (SX.Uᵀ * Y)`, the closed-form matrix
`Z_star = (SX.V * firstCols d m * (SX.sigmaMatrix * firstCols d m)⁻¹ * SY.U * firstCols m k) *
((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ)` has rank at most `k`, attains residual
`∑_{i : Fin m, k ≤ i} σ_i(Y)²`, and globally minimizes `frobNorm (X * Z - Y) ^ 2` over all
`Z` with `Z.rank ≤ k`. -/
theorem rank_constrained_regression_le {m d n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) (hrank : X.rank = m)
    (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X)
    (SY : Matrix.FullSVD m n) (hSY : SY.IsFullSVD (SX.Uᵀ * Y)) (k : ℕ) :
    let SigmaM := SX.sigmaMatrix * firstCols d m
    let Z_star := (SX.V * firstCols d m * SigmaM⁻¹ * SY.U * firstCols m k) *
      ((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ)
    Z_star.rank ≤ k ∧
      frobNorm (X * Z_star - Y) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
          (toEuclideanLin Y).singularValues i ^ 2 ∧
      ∀ Z : Matrix (Fin d) (Fin n) ℝ, Z.rank ≤ k →
        frobNorm (X * Z_star - Y) ^ 2 ≤ frobNorm (X * Z - Y) ^ 2 := by
  intro SigmaM Z_star
  have hSunit : IsUnit SigmaM := by
    dsimp [SigmaM]; rw [sigma_mul_firstCols_eq_diagonal hSX hm]
    exact isUnit_diagonal_of_ne_zero fun i ↦ singularValues_ne_zero_of_lt_rank X (by omega)
  have hSSinv : SigmaM * SigmaM⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hSunit)
  have hUt_unit : SX.Uᵀ ∈ unitaryGroup (Fin m) ℝ :=
    mem_unitaryGroup_iff.mpr <| by
      simpa [Matrix.star_eq_conjTranspose] using isFullSVD_transpose_mul_U hSX
  have hσY : (toEuclideanLin (SX.Uᵀ * Y)).singularValues = (toEuclideanLin Y).singularValues :=
    singularValues_toEuclideanLin_unitary_mul Y ⟨SX.Uᵀ, hUt_unit⟩
  have hUX : SX.Uᵀ * X = SigmaM * (firstCols d m)ᵀ * SX.Vᵀ := by
    rw [isFullSVD_transpose_U_mul_self hSX, sigma_eq_mul_transpose_firstCols hSX hm]
  have hred (Z : Matrix (Fin d) (Fin n) ℝ) :
      frobNorm (X * Z - Y) ^ 2 =
        frobNorm (SX.Uᵀ * Y - SigmaM * (firstCols d m)ᵀ * SX.Vᵀ * Z) ^ 2 := by
    rw [← frobeniusNorm_orthogonal_mul (U := SX.Uᵀ)
        (by rw [transpose_transpose]; exact isFullSVD_mul_transpose_U hSX) (X * Z - Y),
      Matrix.mul_sub, ← Matrix.mul_assoc SX.Uᵀ X Z, hUX,
      frobeniusNorm_sub_comm (SigmaM * (firstCols d m)ᵀ * SX.Vᵀ * Z) (SX.Uᵀ * Y)]
  have hZstar_eval : SigmaM * (firstCols d m)ᵀ * SX.Vᵀ * Z_star = svdTruncate SY k := by
    have hV : (firstCols d m)ᵀ * (SX.Vᵀ * SX.V) * firstCols d m = 1 := by
      rw [isFullSVD_transpose_mul_V hSX, Matrix.mul_one, transpose_firstCols_mul_firstCols hm]
    calc SigmaM * (firstCols d m)ᵀ * SX.Vᵀ * Z_star
        = SigmaM * ((firstCols d m)ᵀ * (SX.Vᵀ * SX.V) * firstCols d m) * SigmaM⁻¹ *
            ((SY.U * firstCols m k) * ((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ)) := by
          dsimp [Z_star]; simp only [Matrix.mul_assoc]
      _ = svdTruncate SY k := by
          rw [hV, Matrix.mul_one, hSSinv, Matrix.one_mul, svdTruncate_eq_asymmetric SY hSY]
  obtain ⟨_, _, hEY_val, hEY_opt⟩ := eckart_young_mirsky_svd (SX.Uᵀ * Y) SY hSY k
  refine ⟨rank_mul_fin_le _ _, by rw [hred Z_star, hZstar_eval, hEY_val, hσY], fun Z hZ ↦ ?_⟩
  rw [hred Z_star, hZstar_eval, hred Z]
  exact hEY_opt _ ((rank_mul_le_right _ Z).trans hZ)

/-- **Right-multiplied rank-constrained regression (`m ≤ d` case).** Given
`A : Matrix (Fin n) (Fin d) ℝ`, full-row-rank `X : Matrix (Fin m) (Fin d) ℝ` (`m ≤ d`,
`X.rank = m`), `SX : Matrix.FullSVD m d` with `hSX : SX.IsFullSVD X`, and
`SY : Matrix.FullSVD m n` with `hSY : SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ))`, the transposed two-factor
solution `A_star = (SY.V * SY.sigmaMatrixᵀ * firstCols m k) * ((firstCols m k)ᵀ * SY.Uᵀ *
(SX.sigmaMatrix * firstCols d m)⁻¹ * (firstCols d m)ᵀ * SX.Vᵀ)` has rank at most `k`, achieves
`frobNorm ((A_star - A) * Xᵀ) ^ 2 = ∑_{i : Fin m, k ≤ i} σ_i(X * Aᵀ)²`, and minimizes
`frobNorm ((B - A) * Xᵀ) ^ 2` over all `B` of rank at most `k`. -/
theorem rank_constrained_regression_right_le {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) (hrank : X.rank = m)
    (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X)
    (SY : Matrix.FullSVD m n) (hSY : SY.IsFullSVD (SX.Uᵀ * (X * Aᵀ))) (k : ℕ) :
    let SigmaM := SX.sigmaMatrix * firstCols d m
    let A_star := (SY.V * SY.sigmaMatrixᵀ * firstCols m k) *
      ((firstCols m k)ᵀ * SY.Uᵀ * SigmaM⁻¹ * (firstCols d m)ᵀ * SX.Vᵀ)
    A_star.rank ≤ k ∧
      frobNorm ((A_star - A) * Xᵀ) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
          (toEuclideanLin (X * Aᵀ)).singularValues i ^ 2 ∧
      ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
        frobNorm ((A_star - A) * Xᵀ) ^ 2 ≤ frobNorm ((B - A) * Xᵀ) ^ 2 := by
  intro SigmaM A_star
  obtain ⟨_, hZval, hZopt⟩ :=
    rank_constrained_regression_le (X * Aᵀ) X hm hrank SX hSX SY hSY k
  have hSt : SigmaMᵀ = SigmaM := by
    dsimp [SigmaM]; rw [sigma_mul_firstCols_eq_diagonal hSX hm, diagonal_transpose]
  have hSdet : IsUnit SigmaM.det := by
    dsimp [SigmaM]; rw [sigma_mul_firstCols_eq_diagonal hSX hm]
    exact (isUnit_iff_isUnit_det _).mp
      (isUnit_diagonal_of_ne_zero fun i ↦ singularValues_ne_zero_of_lt_rank X (by omega))
  have hSsymm : (SigmaM⁻¹)ᵀ = SigmaM⁻¹ := by
    calc (SigmaM⁻¹)ᵀ = (SigmaM⁻¹ * SigmaM) * (SigmaM⁻¹)ᵀ := by
          rw [nonsing_inv_mul _ hSdet, Matrix.one_mul]
      _ = SigmaM⁻¹ * (SigmaM⁻¹ * SigmaM)ᵀ := by rw [Matrix.mul_assoc, transpose_mul, hSt]
      _ = SigmaM⁻¹ := by rw [nonsing_inv_mul _ hSdet, transpose_one, Matrix.mul_one]
  have hA_tr : A_starᵀ =
      (SX.V * firstCols d m * SigmaM⁻¹ * SY.U * firstCols m k) *
        ((firstCols m k)ᵀ * SY.sigmaMatrix * SY.Vᵀ) := by
    dsimp [A_star]; simp only [transpose_mul, transpose_transpose, hSsymm, Matrix.mul_assoc]
  have hnorm (B : Matrix (Fin n) (Fin d) ℝ) :
      frobNorm ((B - A) * Xᵀ) ^ 2 = frobNorm (X * Bᵀ - X * Aᵀ) ^ 2 := by
    rw [← frobNorm_transpose ((B - A) * Xᵀ), transpose_mul, transpose_transpose,
      transpose_sub, Matrix.mul_sub]
  refine ⟨rank_mul_fin_le _ _, by rw [hnorm A_star, hA_tr, hZval], fun B hB ↦ ?_⟩
  rw [hnorm A_star, hA_tr, hnorm B]
  exact hZopt Bᵀ (B.rank_transpose.trans_le hB)

/-- **Global optimality of rank-constrained regression (`d ≤ m` case).** Given
`Y : Matrix (Fin m) (Fin n) ℝ`, full-column-rank `X : Matrix (Fin m) (Fin d) ℝ` (`d ≤ m`,
`X.rank = d`), `SX : Matrix.FullSVD m d` with `hSX : SX.IsFullSVD X`, and
`SY : Matrix.FullSVD d n` with `hSY : SY.IsFullSVD ((SX.U * firstCols m d)ᵀ * Y)`, the repaired
closed-form matrix `Z_star = (SX.V * ((firstCols m d)ᵀ * SX.sigmaMatrix)⁻¹ * SY.U * firstCols d k) *
((firstCols d k)ᵀ * SY.sigmaMatrix * SY.Vᵀ)` has rank at most `k`, achieves optimal value
`∑_{i : Fin m, k ≤ i} σ_i((SX.U * firstCols m d)ᵀ * Y)² + ‖(SX.U * lastCols m (m - d))ᵀ * Y‖_F²`,
and globally minimizes `frobNorm (X * Z - Y) ^ 2` over all `Z` with `Z.rank ≤ k`. -/
theorem rank_constrained_regression_gt {m d n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (hd : d ≤ m) (hrank : X.rank = d)
    (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X)
    (SY : Matrix.FullSVD d n) (hSY : SY.IsFullSVD ((SX.U * firstCols m d)ᵀ * Y)) (k : ℕ) :
    let SigmaD := (firstCols m d)ᵀ * SX.sigmaMatrix
    let Z_star := (SX.V * SigmaD⁻¹ * SY.U * firstCols d k) *
      ((firstCols d k)ᵀ * SY.sigmaMatrix * SY.Vᵀ)
    Z_star.rank ≤ k ∧
      frobNorm (X * Z_star - Y) ^ 2 =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
          (toEuclideanLin ((SX.U * firstCols m d)ᵀ * Y)).singularValues i ^ 2) +
          frobNorm ((SX.U * lastCols m (m - d))ᵀ * Y) ^ 2 ∧
      ∀ Z : Matrix (Fin d) (Fin n) ℝ, Z.rank ≤ k →
        frobNorm (X * Z_star - Y) ^ 2 ≤ frobNorm (X * Z - Y) ^ 2 := by
  intro SigmaD Z_star
  let W₁ := (SX.U * firstCols m d)ᵀ * Y
  let W₂ := (SX.U * lastCols m (m - d))ᵀ * Y
  have hSunit : IsUnit SigmaD := by
    dsimp [SigmaD]; rw [transpose_firstCols_mul_sigma_eq_diagonal hSX hd]
    exact isUnit_diagonal_of_ne_zero fun i ↦ singularValues_ne_zero_of_lt_rank X (by omega)
  have hSSinv : SigmaD * SigmaD⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hSunit)
  have hUX : SX.Uᵀ * X = firstCols m d * SigmaD * SX.Vᵀ := by
    rw [isFullSVD_transpose_U_mul_self hSX, sigma_eq_firstCols_mul hSX hd]
  have hsplit (Z : Matrix (Fin d) (Fin n) ℝ) :
      frobNorm (X * Z - Y) ^ 2 =
        frobNorm (W₁ - SigmaD * SX.Vᵀ * Z) ^ 2 + frobNorm W₂ ^ 2 := by
    have hU : SX.Uᵀ * (X * Z - Y) = firstCols m d * (SigmaD * SX.Vᵀ * Z) - SX.Uᵀ * Y := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc SX.Uᵀ X Z, hUX]; simp only [Matrix.mul_assoc]
    have htop : (firstCols m d)ᵀ * (firstCols m d * (SigmaD * SX.Vᵀ * Z) - SX.Uᵀ * Y) =
        SigmaD * SX.Vᵀ * Z - W₁ := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (firstCols m d)ᵀ,
        transpose_firstCols_mul_firstCols hd, Matrix.one_mul]
      simp only [W₁, transpose_mul, Matrix.mul_assoc]
    have hbot : (lastCols m (m - d))ᵀ * (firstCols m d * (SigmaD * SX.Vᵀ * Z) - SX.Uᵀ * Y) =
        -W₂ := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (lastCols m (m - d))ᵀ,
        transpose_lastCols_mul_firstCols hd, Matrix.zero_mul, zero_sub]
      simp only [W₂, transpose_mul, Matrix.mul_assoc]
    rw [← frobeniusNorm_orthogonal_mul (U := SX.Uᵀ)
        (by rw [transpose_transpose]; exact isFullSVD_mul_transpose_U hSX) (X * Z - Y),
      hU, frobeniusNorm_sq_split_cols hd, htop, hbot, frobNorm_neg,
      frobeniusNorm_sub_comm (SigmaD * SX.Vᵀ * Z) W₁]
  have hZstar_eval : SigmaD * SX.Vᵀ * Z_star = svdTruncate SY k := by
    calc SigmaD * SX.Vᵀ * Z_star
        = SigmaD * (SX.Vᵀ * SX.V) * SigmaD⁻¹ *
            ((SY.U * firstCols d k) * ((firstCols d k)ᵀ * SY.sigmaMatrix * SY.Vᵀ)) := by
          dsimp [Z_star]; simp only [Matrix.mul_assoc]
      _ = svdTruncate SY k := by
          rw [isFullSVD_transpose_mul_V hSX, Matrix.mul_one, hSSinv, Matrix.one_mul,
            svdTruncate_eq_asymmetric SY hSY]
  have hsum_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ (i : ℕ)),
        (toEuclideanLin W₁).singularValues i ^ 2) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
        (toEuclideanLin W₁).singularValues i ^ 2 := by
    refine Finset.sum_bij_ne_zero (fun (i : Fin d) _ _ ↦ Fin.castLE hd i) ?_
      (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hd h) ?_ fun _ _ _ ↦ rfl
    · intro i hi _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro j hj hne
      have hjd : (j : ℕ) < d := lt_of_not_ge fun hge ↦ hne <| by
        have hge' : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ (j : ℕ) := by
          simpa [finrank_euclideanSpace] using hge
        rw [(toEuclideanLin W₁).singularValues_of_finrank_le_right hge', zero_pow two_ne_zero]
      exact ⟨⟨j, hjd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
        hne, by ext; rfl⟩
  obtain ⟨_, _, hEY_val, hEY_opt⟩ := eckart_young_mirsky_svd W₁ SY hSY k
  refine ⟨rank_mul_fin_le _ _, by rw [hsplit Z_star, hZstar_eval, hEY_val, hsum_eq], fun Z hZ ↦ ?_⟩
  rw [hsplit Z_star, hZstar_eval, hsplit Z]
  have hle := hEY_opt (SigmaD * SX.Vᵀ * Z) ((rank_mul_le_right _ Z).trans hZ)
  linarith

/-- **Counterexample to the literal `SX.Vᵀ` right-factor typo (`m = 3, d = 2, n = 2, k = 1`).**
There exist `X : Matrix (Fin 3) (Fin 2) ℝ` of full rank `2 = min 3 2`,
`Y : Matrix (Fin 3) (Fin 2) ℝ`, `SX : Matrix.FullSVD 3 2` with `SX.IsFullSVD X`, and
`SY : Matrix.FullSVD 2 2` with `SY.IsFullSVD ((SX.U * firstCols 3 2)ᵀ * Y)` for which the literal
expression `(SX.V * Σ⁻¹ * SY.U * I_1) * (I_1ᵀ * SY.sigmaMatrix * SX.Vᵀ)` fails to attain
`min_{rank(Z) ≤ 1} frobNorm (X * Z - Y) ^ 2`. -/
theorem exists_counterexample_lemma_b1_literal_transpose :
    ∃ (X Y : Matrix (Fin 3) (Fin 2) ℝ) (SX : Matrix.FullSVD 3 2) (SY : Matrix.FullSVD 2 2),
      SX.IsFullSVD X ∧
      SY.IsFullSVD ((SX.U * firstCols 3 2)ᵀ * Y) ∧
      X.rank = min 3 2 ∧
      let SigmaD := (firstCols 3 2)ᵀ * SX.sigmaMatrix
      let Z_typo := (SX.V * SigmaD⁻¹ * SY.U * firstCols 2 1) *
        ((firstCols 2 1)ᵀ * SY.sigmaMatrix * SX.Vᵀ)
      ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, Z₀.rank ≤ 1 ∧
        frobNorm (X * Z₀ - Y) ^ 2 < frobNorm (X * Z_typo - Y) ^ 2 := by
  let X : Matrix (Fin 3) (Fin 2) ℝ := firstCols 3 2
  let Y : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0], ![0, 0]]
  have hXtX : Xᵀ * X = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    transpose_firstCols_mul_firstCols (by decide)
  have hXrank : X.rank = 2 := le_antisymm (rank_firstCols_le 3 2) <| by
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (Xᵀ * X).rank := by rw [hXtX]
      _ ≤ X.rank := rank_mul_le_right Xᵀ X
  let SX : Matrix.FullSVD 3 2 := ⟨1, fun _ ↦ 1, 1⟩
  have hSX_sig : SX.sigmaMatrix = X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SX, X, FullSVD.sigmaMatrix_apply, firstCols]
  have hSX : SX.IsFullSVD X :=
    ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun _ ↦ zero_le_one, antitone_const, by
      simp [FullSVD.eval_def, SX, hSX_sig]⟩
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := (SX.U * firstCols 3 2)ᵀ * Y
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hPPt : P * Pᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  let SY : Matrix.FullSVD 2 2 := ⟨1, fun i ↦ if i.1 = 0 then 1 else 0, P⟩
  have hSY_sig : SY.sigmaMatrix = diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SY, FullSVD.sigmaMatrix_apply]
  have hSY : SY.IsFullSVD W₁ := by
    refine ⟨OneMemClass.one_mem _, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr hPPt,
      fun i ↦ by dsimp [SY]; split_ifs <;> norm_num,
      fun a b hab ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        change a ≤ b at hab; dsimp [SY]; split_ifs <;> first | omega | norm_num,
      ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W₁, SX, Y, SY, P, hSY_sig, firstCols, FullSVD.eval_def, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
  obtain ⟨hZstar_rank, _, _⟩ :=
    rank_constrained_regression_gt Y X (by decide) hXrank SX hSX SY hSY 1
  let SigmaD := (firstCols 3 2)ᵀ * SX.sigmaMatrix
  let Z_star := (SX.V * SigmaD⁻¹ * SY.U * firstCols 2 1) *
    ((firstCols 2 1)ᵀ * SY.sigmaMatrix * SY.Vᵀ)
  let Z_typo := (SX.V * SigmaD⁻¹ * SY.U * firstCols 2 1) *
    ((firstCols 2 1)ᵀ * SY.sigmaMatrix * SX.Vᵀ)
  have hSigmaD : SigmaD = 1 := by dsimp [SigmaD]; rw [hSX_sig]; exact hXtX
  have hZ0 : X * Z_star - Y = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z_star, hSigmaD, hSY_sig, SX, SY, P, X, Y, firstCols, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hZtypo_val : frobNorm (X * Z_typo - Y) ^ 2 = 2 := by
    have hmat : X * Z_typo - Y = Matrix.of ![![1, -1], ![0, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z_typo, hSigmaD, hSY_sig, SX, SY, X, Y, firstCols, Matrix.mul_apply]
    rw [hmat, frobNorm_sq_eq_sum_sq, Fin.sum_univ_three]; simp [Fin.sum_univ_two]; norm_num
  refine ⟨X, Y, SX, SY, hSX, hSY, by simpa using hXrank, Z_star, hZstar_rank, ?_⟩
  rw [hZ0, frobNorm_zero, zero_pow two_ne_zero, hZtypo_val]; norm_num

private lemma rectDiag_pinv {m d : ℕ} {X : Matrix (Fin m) (Fin d) ℝ}
    {SX : Matrix.FullSVD m d} (hSX : SX.IsFullSVD X) :
    SX.sigmaMatrix.pinv = rectDiag d m fun i ↦ ((toEuclideanLin X).singularValues i)⁻¹ := by
  let σ := (toEuclideanLin X).singularValues
  let G : Matrix (Fin d) (Fin m) ℝ := rectDiag d m fun i ↦ (σ i)⁻¹
  have hSG : SX.sigmaMatrix * G = diagonal fun i : Fin m ↦ if σ i ≠ 0 then 1 else 0 := by
    rw [isFullSVD_sigmaMatrix_eq hSX, rectDiag_mul_rectDiag, rectDiag_self]
    ext i j; rw [diagonal_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hid : (i : ℕ) < d
      · by_cases hσ : σ i = 0
        · rw [ite_eq_left hid, hσ, zero_mul, ite_eq_right (not_not.mpr rfl)]
        · rw [ite_eq_left hid, mul_inv_cancel₀ hσ, ite_eq_left hσ]
      · have hd_le : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ (i : ℕ) := by
          simpa [finrank_euclideanSpace] using not_lt.mp hid
        have hσ0 : σ i = 0 := (toEuclideanLin X).singularValues_of_finrank_le hd_le
        rw [ite_eq_right hid, ite_eq_right (not_not.mpr hσ0)]
    · rw [ite_eq_right hij, ite_eq_right hij]
  have hGS : G * SX.sigmaMatrix = diagonal fun c : Fin d ↦ if σ c ≠ 0 then 1 else 0 := by
    rw [isFullSVD_sigmaMatrix_eq hSX, rectDiag_mul_rectDiag, rectDiag_self]
    ext c₁ c₂; rw [diagonal_apply, diagonal_apply]
    by_cases hcc : c₁ = c₂
    · subst hcc; rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hcm : (c₁ : ℕ) < m
      · by_cases hσ : σ c₁ = 0
        · rw [ite_eq_left hcm, hσ, _root_.inv_zero, zero_mul, ite_eq_right (not_not.mpr rfl)]
        · rw [ite_eq_left hcm, inv_mul_cancel₀ hσ, ite_eq_left hσ]
      · have hm_le : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) ≤ (c₁ : ℕ) := by
          simpa [finrank_euclideanSpace] using not_lt.mp hcm
        have hσ0 : σ c₁ = 0 := (toEuclideanLin X).singularValues_of_finrank_le_right hm_le
        rw [ite_eq_right hcm, ite_eq_right (not_not.mpr hσ0)]
    · rw [ite_eq_right hcc, ite_eq_right hcc]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hSG, isFullSVD_sigmaMatrix_eq hSX]; ext i c; rw [diagonal_mul, rectDiag_apply]
    by_cases hσ : σ i = 0
    · rw [ite_eq_right (not_not.mpr hσ), zero_mul]; split_ifs <;> simp [σ, hσ] at *
    · rw [ite_eq_left hσ, one_mul]
  · rw [hGS]; ext c i; rw [diagonal_mul, rectDiag_apply]
    by_cases hσ : σ c = 0
    · rw [ite_eq_right (not_not.mpr hσ), zero_mul]; split_ifs <;> simp [σ, hσ] at *
    · rw [ite_eq_left hσ, one_mul]
  · rw [hSG, isHermitian_iff_isSymm]; exact isSymm_diagonal _
  · rw [hGS, isHermitian_iff_isSymm]; exact isSymm_diagonal _

private lemma fullSVD_mul_pinv {m d : ℕ} {X : Matrix (Fin m) (Fin d) ℝ}
    {SX : Matrix.FullSVD m d} (hSX : SX.IsFullSVD X) :
    X * X.pinv = SX.U * (SX.sigmaMatrix * SX.sigmaMatrix.pinv) * SX.Uᵀ := by
  let G := SX.V * SX.sigmaMatrix.pinv * SX.Uᵀ
  have hXG : X * G = SX.U * (SX.sigmaMatrix * SX.sigmaMatrix.pinv) * SX.Uᵀ := by
    calc X * G = (SX.U * SX.sigmaMatrix * SX.Vᵀ) * G :=
          congrArg (· * G) (isFullSVD_eq_mul hSX)
      _ = SX.U * SX.sigmaMatrix * (SX.Vᵀ * SX.V) * SX.sigmaMatrix.pinv * SX.Uᵀ := by
          dsimp [G]; simp only [Matrix.mul_assoc]
      _ = SX.U * (SX.sigmaMatrix * SX.sigmaMatrix.pinv) * SX.Uᵀ := by
          rw [isFullSVD_transpose_mul_V hSX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGX : G * X = SX.V * (SX.sigmaMatrix.pinv * SX.sigmaMatrix) * SX.Vᵀ := by
    calc G * X = G * (SX.U * SX.sigmaMatrix * SX.Vᵀ) :=
          congrArg (G * ·) (isFullSVD_eq_mul hSX)
      _ = SX.V * SX.sigmaMatrix.pinv * (SX.Uᵀ * SX.U) * SX.sigmaMatrix * SX.Vᵀ := by
          dsimp [G]; simp only [Matrix.mul_assoc]
      _ = SX.V * (SX.sigmaMatrix.pinv * SX.sigmaMatrix) * SX.Vᵀ := by
          rw [isFullSVD_transpose_mul_U hSX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGpinv : X.pinv = G := pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by calc X * G * X = (X * G) * (SX.U * SX.sigmaMatrix * SX.Vᵀ) :=
              congrArg ((X * G) * ·) (isFullSVD_eq_mul hSX)
          _ = SX.U * (SX.sigmaMatrix * SX.sigmaMatrix.pinv) * (SX.Uᵀ * SX.U) *
                SX.sigmaMatrix * SX.Vᵀ := by
              rw [hXG]; simp only [Matrix.mul_assoc]
          _ = SX.U * (SX.sigmaMatrix * SX.sigmaMatrix.pinv * SX.sigmaMatrix) * SX.Vᵀ := by
              rw [isFullSVD_transpose_mul_U hSX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = X := by rw [mul_pinv_mul_self]; exact (isFullSVD_eq_mul hSX).symm,
     by calc G * X * G = SX.V * (SX.sigmaMatrix.pinv * SX.sigmaMatrix) * (SX.Vᵀ * SX.V) *
              SX.sigmaMatrix.pinv * SX.Uᵀ := by rw [hGX]; dsimp [G]; simp only [Matrix.mul_assoc]
          _ = SX.V * (SX.sigmaMatrix.pinv * SX.sigmaMatrix * SX.sigmaMatrix.pinv) * SX.Uᵀ := by
              rw [isFullSVD_transpose_mul_V hSX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = G := by rw [pinv_mul_self_mul_pinv],
     by rw [hXG, ← conjTranspose_eq_transpose_of_trivial]
        exact isHermitian_mul_mul_conjTranspose _ (isHermitian_mul_pinv _),
     by rw [hGX, ← conjTranspose_eq_transpose_of_trivial]
        exact isHermitian_mul_mul_conjTranspose _ (isHermitian_pinv_mul _)⟩
  rw [hGpinv, hXG]

private lemma frobeniusNorm_mul_sub_sq_eq_pinv {m d n : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) :
    frobNorm (M * Z - B) ^ 2 =
      frobNorm (M * Z - M * M.pinv * B) ^ 2 +
        frobNorm ((1 - M * M.pinv) * B) ^ 2 := by
  let P := M * M.pinv
  have hPsymm : Pᵀ = P := by
    simpa [P, conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv M).eq
  have hPidem : P * P = P := by dsimp [P]; rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  let U₁ := M * Z - P * B
  let U₂ := (1 - P) * B
  have hdecomp : M * Z - B = U₁ - U₂ := by
    dsimp [U₁, U₂]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
  have horth : U₁ᵀ * U₂ = 0 := by
    have hU₁ : U₁ = P * (M * Z - B) := by
      dsimp [U₁]; rw [Matrix.mul_sub, ← Matrix.mul_assoc P M Z, mul_pinv_mul_self]
    have hP1 : Pᵀ * (1 - P) = 0 := by
      rw [hPsymm, Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self]
    calc U₁ᵀ * U₂ = (M * Z - B)ᵀ * (Pᵀ * (1 - P)) * B := by
          rw [hU₁, transpose_mul]; simp only [U₂, Matrix.mul_assoc]
      _ = 0 := by rw [hP1, Matrix.mul_zero, Matrix.zero_mul]
  have horth2 : U₂ᵀ * U₁ = 0 := by simpa using congrArg transpose horth
  have hexp : (U₁ - U₂)ᵀ * (U₁ - U₂) = U₁ᵀ * U₁ + U₂ᵀ * U₂ := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub U₁ᵀ, Matrix.mul_sub U₂ᵀ, horth, horth2,
      sub_zero, zero_sub, sub_neg_eq_add]
  rw [hdecomp, frobeniusNorm_sq_eq_trace_transpose_mul,
    frobeniusNorm_sq_eq_trace_transpose_mul, frobeniusNorm_sq_eq_trace_transpose_mul,
    hexp, trace_add]

private lemma mul_truncatedSVD_of_mul_eq {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hPB : P * B = B) (k : ℕ) :
    P * B.truncatedSVD k = B.truncatedSVD k := by
  refine toEuclideanLin.injective ?_
  have htr : toEuclideanLin (B.truncatedSVD k) =
      B.toEuclideanLin ∘ₗ ((B.toEuclideanLin.rightSingularBasis.spanIndices
        {i | (i : ℕ) < k}).starProjection : _ →ₗ[ℝ] _) := by
    rw [truncatedSVD_def]; exact toEuclideanLin.apply_symm_apply _
  have hmul1 : toEuclideanLin (P * B.truncatedSVD k) =
      P.toEuclideanLin ∘ₗ toEuclideanLin (B.truncatedSVD k) := by
    simp only [toEuclideanLin, toLpLin_mul_same]
  have hmul2 : P.toEuclideanLin ∘ₗ B.toEuclideanLin = (P * B).toEuclideanLin := by
    simp only [toEuclideanLin, toLpLin_mul_same]
  rw [hmul1, htr, ← LinearMap.comp_assoc, hmul2, hPB]

/-- **Rank-constrained regression for arbitrary (possibly rank-deficient) `X`.** For every
`X : Matrix (Fin m) (Fin d) ℝ`, `Y : Matrix (Fin m) (Fin n) ℝ`, `SX : Matrix.FullSVD m d` with
`hSX : SX.IsFullSVD X`, and `k : ℕ`, setting `P_X = SX.sigmaMatrix * SX.sigmaMatrix.pinv` and
replacing `Σ⁻¹` by `SX.sigmaMatrix.pinv` gives
`Z_star = SX.V * SX.sigmaMatrix.pinv * (P_X * SX.Uᵀ * Y).truncatedSVD k` of rank at most `k`,
globally minimizing `frobNorm (X * Z - Y) ^ 2` over `{Z | Z.rank ≤ k}`. -/
theorem rank_constrained_regression_arbitrary_rank {m d n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (SX : Matrix.FullSVD m d) (hSX : SX.IsFullSVD X) (k : ℕ) :
    let P_X := SX.sigmaMatrix * SX.sigmaMatrix.pinv
    let Z_star := SX.V * SX.sigmaMatrix.pinv * (P_X * SX.Uᵀ * Y).truncatedSVD k
    Z_star.rank ≤ k ∧
      frobNorm (X * Z_star - Y) ^ 2 =
        (∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ k ≤ (j : ℕ)),
          (toEuclideanLin (P_X * SX.Uᵀ * Y)).singularValues j ^ 2) +
          frobNorm ((1 - X * X.pinv) * Y) ^ 2 ∧
      ∀ Z : Matrix (Fin d) (Fin n) ℝ, Z.rank ≤ k →
        frobNorm (X * Z_star - Y) ^ 2 ≤ frobNorm (X * Z - Y) ^ 2 := by
  intro P_X Z_star
  let B := P_X * SX.Uᵀ * Y
  have hPX_idem : P_X * P_X = P_X := by dsimp [P_X]; rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  have hPB : P_X * B = B := by
    calc P_X * B = (P_X * P_X) * SX.Uᵀ * Y := by dsimp [B]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hPX_idem]
  have hUX : SX.Uᵀ * X = SX.sigmaMatrix * SX.Vᵀ := isFullSVD_transpose_U_mul_self hSX
  have hsplit (Z : Matrix (Fin d) (Fin n) ℝ) :
      frobNorm (X * Z - Y) ^ 2 =
        frobNorm (B - SX.sigmaMatrix * SX.Vᵀ * Z) ^ 2 +
          frobNorm ((1 - X * X.pinv) * Y) ^ 2 := by
    rw [frobeniusNorm_mul_sub_sq_eq_pinv X Y Z, fullSVD_mul_pinv hSX]
    have h1 : SX.Uᵀ * (X * Z - SX.U * P_X * SX.Uᵀ * Y) = SX.sigmaMatrix * SX.Vᵀ * Z - B := by
      calc SX.Uᵀ * (X * Z - SX.U * P_X * SX.Uᵀ * Y)
          = (SX.Uᵀ * X) * Z - (SX.Uᵀ * SX.U) * P_X * SX.Uᵀ * Y := by
            rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
        _ = SX.sigmaMatrix * SX.Vᵀ * Z - B := by
            rw [hUX, isFullSVD_transpose_mul_U hSX, Matrix.one_mul]
    rw [← frobeniusNorm_orthogonal_mul (U := SX.Uᵀ)
        (by rw [transpose_transpose]; exact isFullSVD_mul_transpose_U hSX) (X * Z - _),
      h1, frobeniusNorm_sub_comm (SX.sigmaMatrix * SX.Vᵀ * Z) B]
  have hZstar_eval : SX.sigmaMatrix * SX.Vᵀ * Z_star = B.truncatedSVD k := by
    calc SX.sigmaMatrix * SX.Vᵀ * Z_star
        = SX.sigmaMatrix * (SX.Vᵀ * SX.V) * SX.sigmaMatrix.pinv * B.truncatedSVD k := by
          dsimp [Z_star, B]; simp only [Matrix.mul_assoc]
      _ = B.truncatedSVD k := by
          rw [isFullSVD_transpose_mul_V hSX, Matrix.mul_one]; exact mul_truncatedSVD_of_mul_eq hPB k
  open scoped Matrix.Norms.Frobenius in
  refine ⟨(rank_mul_le_right _ _).trans (B.rank_truncatedSVD_le k), ?_, fun Z hZ ↦ ?_⟩
  · rw [hsplit Z_star, hZstar_eval, frobNorm_eq_frobenius_norm (B - B.truncatedSVD k),
      B.frobenius_norm_sub_truncatedSVD_sq k]
  · rw [hsplit Z_star, hZstar_eval, hsplit Z, frobNorm_eq_frobenius_norm (B - B.truncatedSVD k),
      frobNorm_eq_frobenius_norm (B - SX.sigmaMatrix * SX.Vᵀ * Z),
      B.frobenius_norm_sub_truncatedSVD_sq k]
    have hle := sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le B
      ((rank_mul_le_right (SX.sigmaMatrix * SX.Vᵀ) Z).trans hZ)
    linarith

/-! ### 4. Alternating least-squares low-rank factor updates -/

/-- Closed-form left low-rank factor update `L̀ = (A * Xᵀ) * (R * Xᵀ)⁺` for fixed right factor
`R`. -/
def leftFactorUpdate {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  (A * Xᵀ) * (R * Xᵀ).pinv

theorem leftFactorUpdate_def {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) :
    leftFactorUpdate A X R = (A * Xᵀ) * (R * Xᵀ).pinv := rfl

/-- Global optimality of `leftFactorUpdate A X R` over all candidate left factors
`Z : Matrix (Fin n) (Fin k) ℝ`, with exact residual
`frobNorm (A * Xᵀ * (1 - (R * Xᵀ).pinv * (R * Xᵀ))) ^ 2`. -/
theorem leftFactorUpdate_isLeast {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) :
    lplrObjective A X (leftFactorUpdate A X R) R =
      frobNorm (A * Xᵀ * (1 - (R * Xᵀ).pinv * (R * Xᵀ))) ^ 2 ∧
      ∀ Z : Matrix (Fin n) (Fin k) ℝ,
        lplrObjective A X (leftFactorUpdate A X R) R ≤ lplrObjective A X Z R := by
  have htr_pinv : (X * Rᵀ).pinv = ((R * Xᵀ).pinv)ᵀ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose (R * Xᵀ)
  have hsplit (Z : Matrix (Fin n) (Fin k) ℝ) :
      lplrObjective A X Z R =
        frobNorm ((X * Rᵀ) * Zᵀ - (X * Rᵀ) * (X * Rᵀ).pinv * (X * Aᵀ)) ^ 2 +
          frobNorm (A * Xᵀ * (1 - (R * Xᵀ).pinv * (R * Xᵀ))) ^ 2 := by
    rw [lplrObjective_def, ← frobNorm_transpose ((Z * R - A) * Xᵀ)]
    have h1 : ((Z * R - A) * Xᵀ)ᵀ = (X * Rᵀ) * Zᵀ - (X * Aᵀ) := by
      rw [Matrix.sub_mul, transpose_sub, transpose_mul, transpose_mul, transpose_mul,
        transpose_transpose]; simp only [Matrix.mul_assoc]
    have h2 : frobNorm ((1 - (X * Rᵀ) * (X * Rᵀ).pinv) * (X * Aᵀ)) =
        frobNorm (A * Xᵀ * (1 - (R * Xᵀ).pinv * (R * Xᵀ))) := by
      rw [← frobNorm_transpose ((1 - (X * Rᵀ) * (X * Rᵀ).pinv) * (X * Aᵀ))]
      congr 1
      rw [transpose_mul, transpose_mul, transpose_transpose, transpose_sub, transpose_one,
        transpose_mul, htr_pinv, transpose_transpose]; simp [Matrix.mul_assoc]
    rw [h1, frobeniusNorm_mul_sub_sq_eq_pinv (X * Rᵀ) (X * Aᵀ) Zᵀ, h2]
  have hzero : (X * Rᵀ) * (leftFactorUpdate A X R)ᵀ - (X * Rᵀ) * (X * Rᵀ).pinv * (X * Aᵀ) = 0 := by
    rw [leftFactorUpdate_def, transpose_mul, transpose_mul, transpose_transpose, ← htr_pinv]
    simp [Matrix.mul_assoc]
  have heval : lplrObjective A X (leftFactorUpdate A X R) R =
      frobNorm (A * Xᵀ * (1 - (R * Xᵀ).pinv * (R * Xᵀ))) ^ 2 := by
    rw [hsplit (leftFactorUpdate A X R), hzero, frobNorm_zero, zero_pow two_ne_zero, zero_add]
  refine ⟨heval, fun Z ↦ ?_⟩
  rw [heval, hsplit Z]; exact le_add_of_nonneg_left (sq_nonneg _)

/-- Normal-equation form `L̀ = A * H * Rᵀ * (R * H * Rᵀ)⁻¹` when `0 < m` and `R * H * Rᵀ` is
invertible (`H = scaledHessian X`). -/
theorem leftFactorUpdate_eq_hessian_inv {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (R : Matrix (Fin k) (Fin d) ℝ) (hm : 0 < m)
    (hunit : IsUnit (R * scaledHessian X * Rᵀ)) :
    leftFactorUpdate A X R =
      A * scaledHessian X * Rᵀ * (R * scaledHessian X * Rᵀ)⁻¹ := by
  let G := R * scaledHessian X * Rᵀ
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hRXt : (R * Xᵀ) * (R * Xᵀ)ᵀ = (m : ℝ) • G := by
    calc (R * Xᵀ) * (R * Xᵀ)ᵀ = R * (Xᵀ * X) * Rᵀ := by simp [Matrix.mul_assoc]
      _ = R * ((m : ℝ) • scaledHessian X) * Rᵀ := by rw [smul_scaledHessian X hm]
      _ = (m : ℝ) • G := by simp [G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hdetG : IsUnit G.det := (isUnit_iff_isUnit_det _).mp hunit
  have hdetmG : IsUnit ((m : ℝ) • G).det := by
    rw [det_smul, Fintype.card_fin]
    exact IsUnit.mul (IsUnit.pow k (IsUnit.mk0 (m : ℝ) hm0)) hdetG
  have hunit_m : IsUnit ((R * Xᵀ) * (R * Xᵀ)ᴴ) := by
    rw [conjTranspose_eq_transpose_of_trivial, hRXt, isUnit_iff_isUnit_det]; exact hdetmG
  have hinj : Function.Injective (R * Xᵀ).vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective (R * Xᵀ)).mp hunit_m
  have hpinv : (R * Xᵀ).pinv = X * Rᵀ * ((m : ℝ) • G)⁻¹ := by
    rw [pinv_eq_of_vecMul_injective hinj, conjTranspose_eq_transpose_of_trivial, hRXt,
      transpose_mul, transpose_transpose]
  have hsmul_inv : ((m : ℝ) • G)⁻¹ = ((1 : ℝ) / (m : ℝ)) • G⁻¹ := by
    have h1 : ((m : ℝ) • G) * ((m : ℝ)⁻¹ • G⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hm0, one_smul,
        mul_nonsing_inv _ hdetG]
    rw [one_div]
    calc ((m : ℝ) • G)⁻¹
        = ((m : ℝ) • G)⁻¹ * (((m : ℝ) • G) * ((m : ℝ)⁻¹ • G⁻¹)) := by rw [h1, Matrix.mul_one]
      _ = (((m : ℝ) • G)⁻¹ * ((m : ℝ) • G)) * ((m : ℝ)⁻¹ • G⁻¹) := by rw [← Matrix.mul_assoc]
      _ = (m : ℝ)⁻¹ • G⁻¹ := by rw [nonsing_inv_mul _ hdetmG, Matrix.one_mul]
  rw [leftFactorUpdate_def, hpinv, hsmul_inv]
  simp [scaledHessian_def, G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Irreducible SVD residual identity: when `k ≤ m` and `X * Rᵀ` has full column rank `k` with
`S : Matrix.FullSVD m k` and `hS : S.IsFullSVD (X * Rᵀ)`,
`lplrObjective A X (leftFactorUpdate A X R) R` equals
`frobNorm ((S.U * lastCols m (m - k))ᵀ * (X * Aᵀ)) ^ 2`. -/
theorem lplrObjective_leftFactorUpdate_eq_irreducible {n d m k : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    (R : Matrix (Fin k) (Fin d) ℝ) (hk : k ≤ m) (hrank : (X * Rᵀ).rank = k)
    (S : Matrix.FullSVD m k) (hS : S.IsFullSVD (X * Rᵀ)) :
    lplrObjective A X (leftFactorUpdate A X R) R =
      frobNorm ((S.U * lastCols m (m - k))ᵀ * (X * Aᵀ)) ^ 2 := by
  let W := X * Rᵀ
  have htr_pinv : W.pinv = ((R * Xᵀ).pinv)ᵀ := by
    simpa [W, conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose (R * Xᵀ)
  have hres : lplrObjective A X (leftFactorUpdate A X R) R =
      frobNorm ((1 - W * W.pinv) * (X * Aᵀ)) ^ 2 := by
    rw [(leftFactorUpdate_isLeast A X R).1,
      ← frobNorm_transpose (A * Xᵀ * (1 - (R * Xᵀ).pinv * (R * Xᵀ)))]
    congr 2
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_sub, transpose_one,
      transpose_mul, ← htr_pinv]; simp [W, Matrix.mul_assoc]
  have hSSpinv : S.sigmaMatrix * S.sigmaMatrix.pinv = firstCols m k * (firstCols m k)ᵀ := by
    rw [rectDiag_pinv hS, isFullSVD_sigmaMatrix_eq hS, rectDiag_mul_rectDiag,
      firstCols_mul_transpose_firstCols, rectDiag_self]
    ext i j; rw [diagonal_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hik : (i : ℕ) < k
      · have hiW : (i : ℕ) < W.rank := by have : W.rank = k := hrank; omega
        rw [ite_eq_left hik, ite_eq_left hik,
          mul_inv_cancel₀ (singularValues_ne_zero_of_lt_rank W hiW)]
      · rw [ite_eq_right hik, ite_eq_right hik]
    · rw [ite_eq_right hij, ite_eq_right hij]
  have h1sub : 1 - W * W.pinv = (S.U * lastCols m (m - k)) * (S.U * lastCols m (m - k))ᵀ := by
    have hcomp : 1 - firstCols m k * (firstCols m k)ᵀ =
        lastCols m (m - k) * (lastCols m (m - k))ᵀ :=
      sub_eq_of_eq_add' (firstCols_mul_transpose_firstCols_add_lastCols hk).symm
    calc 1 - W * W.pinv
        = S.U * 1 * S.Uᵀ - S.U * (firstCols m k * (firstCols m k)ᵀ) * S.Uᵀ := by
          rw [Matrix.mul_one, isFullSVD_mul_transpose_U hS, fullSVD_mul_pinv hS, hSSpinv]
      _ = (S.U * 1 - S.U * (firstCols m k * (firstCols m k)ᵀ)) * S.Uᵀ :=
          (Matrix.sub_mul _ _ _).symm
      _ = (S.U * lastCols m (m - k)) * (S.U * lastCols m (m - k))ᵀ := by
          rw [← Matrix.mul_sub, hcomp, transpose_mul]; simp only [Matrix.mul_assoc]
  have hiso : (S.U * lastCols m (m - k))ᵀ * (S.U * lastCols m (m - k)) = 1 := by
    calc (S.U * lastCols m (m - k))ᵀ * (S.U * lastCols m (m - k))
        = (lastCols m (m - k))ᵀ * (S.Uᵀ * S.U) * lastCols m (m - k) := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [isFullSVD_transpose_mul_U hS, Matrix.mul_one,
            transpose_lastCols_mul_lastCols (by omega)]
  rw [hres, h1sub, Matrix.mul_assoc, frobeniusNorm_orthogonal_mul hiso]

/-- Closed-form right low-rank factor update `R̀ = L⁺ * A * H * H⁺` for fixed left factor `L` and
scaled Hessian `H`. -/
def rightFactorUpdate {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (L : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  L.pinv * A * H * H.pinv

theorem rightFactorUpdate_def {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (L : Matrix (Fin n) (Fin k) ℝ) :
    rightFactorUpdate A H L = L.pinv * A * H * H.pinv := rfl

private lemma pinv_smul_real {m d : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin m) (Fin d) ℝ) :
    (c • M).pinv = c⁻¹ • M.pinv := by
  have h1 : (c • M) * (c⁻¹ • M.pinv) = M * M.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h2 : (c⁻¹ • M.pinv) * (c • M) = M.pinv * M := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by rw [h1, Matrix.mul_smul, mul_pinv_mul_self],
     by rw [h2, Matrix.mul_smul, pinv_mul_self_mul_pinv],
     h1 ▸ isHermitian_mul_pinv M,
     h2 ▸ isHermitian_pinv_mul M⟩

private lemma scaledHessian_mul_pinv_mul_transpose {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ)
    (hm : 0 < m) : scaledHessian X * (scaledHessian X).pinv * Xᵀ = Xᵀ := by
  let G := Xᵀ * X
  have hc : (1 : ℝ) / (m : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hHH : scaledHessian X * (scaledHessian X).pinv = G * G.pinv := by
    rw [scaledHessian_def, pinv_smul_real hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  let D := (1 - G * G.pinv) * Xᵀ
  have hDG : (1 - G * G.pinv) * G = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]
  have hDD : Dᵀᴴ * Dᵀ = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    calc D * Dᵀ = ((1 - G * G.pinv) * G) * (1 - G * G.pinv)ᵀ := by simp [D, G, Matrix.mul_assoc]
      _ = 0 := by rw [hDG, Matrix.zero_mul]
  have hGX : G * G.pinv * Xᵀ = Xᵀ := by
    have hDt := conjTranspose_mul_self_eq_zero.mp hDD
    have hsub : Xᵀ - G * G.pinv * Xᵀ = 0 := by
      simpa [D, Matrix.sub_mul] using congrArg transpose hDt
    exact (sub_eq_zero.mp hsub).symm
  rw [hHH, hGX]

/-- Global optimality of `rightFactorUpdate A (scaledHessian X) L` for `0 < m` over all candidate
right factors `Z : Matrix (Fin k) (Fin d) ℝ`, with exact residual
`frobNorm ((1 - L * L.pinv) * A * Xᵀ) ^ 2`. -/
theorem rightFactorUpdate_isLeast {n d m k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) (L : Matrix (Fin n) (Fin k) ℝ) (hm : 0 < m) :
    let H := scaledHessian X
    lplrObjective A X L (rightFactorUpdate A H L) =
      frobNorm ((1 - L * L.pinv) * A * Xᵀ) ^ 2 ∧
      ∀ Z : Matrix (Fin k) (Fin d) ℝ,
        lplrObjective A X L (rightFactorUpdate A H L) ≤ lplrObjective A X L Z := by
  intro H
  have hsplit (Z : Matrix (Fin k) (Fin d) ℝ) :
      lplrObjective A X L Z =
        frobNorm (L * (Z * Xᵀ) - L * L.pinv * (A * Xᵀ)) ^ 2 +
          frobNorm ((1 - L * L.pinv) * A * Xᵀ) ^ 2 := by
    rw [lplrObjective_def, Matrix.sub_mul, Matrix.mul_assoc L Z Xᵀ,
      frobeniusNorm_mul_sub_sq_eq_pinv L (A * Xᵀ) (Z * Xᵀ), Matrix.mul_assoc (1 - L * L.pinv) A Xᵀ]
  have hzero : L * (rightFactorUpdate A H L * Xᵀ) - L * L.pinv * (A * Xᵀ) = 0 := by
    dsimp [H]; rw [rightFactorUpdate_def]
    calc L * (L.pinv * A * scaledHessian X * (scaledHessian X).pinv * Xᵀ) - L * L.pinv * (A * Xᵀ)
        = L * L.pinv * A * (scaledHessian X * (scaledHessian X).pinv * Xᵀ) -
            L * L.pinv * A * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [scaledHessian_mul_pinv_mul_transpose X hm, sub_self]
  have heval : lplrObjective A X L (rightFactorUpdate A H L) =
      frobNorm ((1 - L * L.pinv) * A * Xᵀ) ^ 2 := by
    rw [hsplit (rightFactorUpdate A H L), hzero, frobNorm_zero, zero_pow two_ne_zero, zero_add]
  refine ⟨heval, fun Z ↦ ?_⟩
  rw [heval, hsplit Z]; exact le_add_of_nonneg_left (sq_nonneg _)

/-! ### 5. Positive-definite Hessian square-root reduction -/

/-- For `0 < m` and `H = scaledHessian X`, `frobNorm ((A - Z) * Xᵀ) ^ 2` equals both
`(m : ℝ) * ((A - Z) * H * (A - Z)ᵀ).trace` and `(m : ℝ) * frobNorm ((A - Z) * CFC.sqrt H) ^ 2`.
-/
theorem frobeniusNorm_sub_mul_transpose_sq_eq_cfcSqrt {n d m : ℕ}
    (A Z : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ) (hm : 0 < m) :
    let H := scaledHessian X
    frobNorm ((A - Z) * Xᵀ) ^ 2 = (m : ℝ) * ((A - Z) * H * (A - Z)ᵀ).trace ∧
      frobNorm ((A - Z) * Xᵀ) ^ 2 = (m : ℝ) * frobNorm ((A - Z) * CFC.sqrt H) ^ 2 := by
  intro H
  have h1 : frobNorm ((A - Z) * Xᵀ) ^ 2 = (m : ℝ) * ((A - Z) * H * (A - Z)ᵀ).trace := by
    rw [frobeniusNorm_sq_eq_trace_mul_transpose]
    have hmat : ((A - Z) * Xᵀ) * ((A - Z) * Xᵀ)ᵀ = (m : ℝ) • ((A - Z) * H * (A - Z)ᵀ) := by
      calc ((A - Z) * Xᵀ) * ((A - Z) * Xᵀ)ᵀ
          = (A - Z) * (Xᵀ * X) * (A - Z)ᵀ := by simp [Matrix.mul_assoc]
        _ = (A - Z) * ((m : ℝ) • H) * (A - Z)ᵀ := by rw [smul_scaledHessian X hm]
        _ = (m : ℝ) • ((A - Z) * H * (A - Z)ᵀ) := by
            simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hmat, trace_smul, smul_eq_mul]
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  rw [frobeniusNorm_sq_eq_trace_mul_transpose]
  calc ((A - Z) * H * (A - Z)ᵀ).trace
      = ((A - Z) * (CFC.sqrt H * (CFC.sqrt H)ᵀ) * (A - Z)ᵀ).trace := by
        rw [(posSemidef_scaledHessian X).sqrt_mul_transpose_sqrt]
    _ = (((A - Z) * CFC.sqrt H) * ((A - Z) * CFC.sqrt H)ᵀ).trace := by simp [Matrix.mul_assoc]

/-- The symmetric square root `CFC.sqrt H` of a positive-definite real matrix `H` is invertible. -/
theorem isUnit_cfcSqrt_of_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    IsUnit (CFC.sqrt H) := by
  have hdet_mul : (CFC.sqrt H).det * (CFC.sqrt H).det = H.det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have hdet : (CFC.sqrt H).det ≠ 0 := fun h0 ↦ by
    have hp := hH.det_pos
    rw [← hdet_mul, h0, zero_mul] at hp
    exact lt_irrefl 0 hp
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet)

/-- For a positive-semidefinite real matrix `H`, `CFC.sqrt H` agrees with the spectral square root
`U_H * diagonal (fun i ↦ √(λ_i(H))) * U_Hᵀ` built from `hH.isHermitian.eigenvectorUnitary`. -/
theorem cfcSqrt_eq_eigenvectorUnitary_mul_diagonal {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) :
    let U_H : Matrix (Fin d) (Fin d) ℝ := (hH.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
    CFC.sqrt H =
      U_H * diagonal (fun i : Fin d ↦ Real.sqrt (hH.isHermitian.eigenvalues i)) * U_Hᵀ := by
  intro U_H
  let D_sqrt := diagonal fun i : Fin d ↦ Real.sqrt (hH.isHermitian.eigenvalues i)
  let M : Matrix (Fin d) (Fin d) ℝ := U_H * D_sqrt * U_Hᵀ
  have hUtU : U_Hᵀ * U_H = 1 := by
    dsimp [U_H]
    simpa [Matrix.star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hH.isHermitian.eigenvectorUnitary.property
  have hM_psd : M.PosSemidef := by
    dsimp [M]; rw [← conjTranspose_eq_transpose_of_trivial]
    exact (PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _).mul_mul_conjTranspose_same U_H
  have hMM : M * M = H := by
    have hDD : D_sqrt * D_sqrt = diagonal (fun i ↦ hH.isHermitian.eigenvalues i) := by
      rw [diagonal_mul_diagonal]; congr 1; ext i
      exact Real.mul_self_sqrt (hH.eigenvalues_nonneg i)
    have hspec : H = U_H * diagonal (fun i ↦ hH.isHermitian.eigenvalues i) * U_Hᵀ := by
      dsimp [U_H]
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        using hH.isHermitian.spectral_theorem
    calc M * M = U_H * D_sqrt * (U_Hᵀ * U_H) * D_sqrt * U_Hᵀ := by
          dsimp [M]; simp only [Matrix.mul_assoc]
      _ = U_H * (D_sqrt * D_sqrt) * U_Hᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = H := by rw [hDD, ← hspec]
  exact (CFC.sqrt_eq_iff H M hH.nonneg hM_psd.nonneg).mpr hMM

/-- **Closed-form rank-constrained regression for positive-definite Hessians (`CFC.sqrt` form).**
When `0 < m` and `H = scaledHessian X` is positive definite,
`Z_star = (A * CFC.sqrt H).truncatedSVD k * (CFC.sqrt H)⁻¹` has rank at most `k`, achieves
`(m : ℝ) * ∑_{j ≥ k} σ_j(A * CFC.sqrt H)²`, and globally minimizes
`frobNorm ((A - Z) * Xᵀ) ^ 2` over all `Z` of rank at most `k`. -/
theorem rank_constrained_regression_posDef_cfcSqrt {n d m : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ) (hm : 0 < m)
    (hH : (scaledHessian X).PosDef) (k : ℕ) :
    let H := scaledHessian X
    let Z_star := (A * CFC.sqrt H).truncatedSVD k * (CFC.sqrt H)⁻¹
    Z_star.rank ≤ k ∧
      frobNorm ((A - Z_star) * Xᵀ) ^ 2 =
        (m : ℝ) *
          ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin n))) ↦ k ≤ (j : ℕ)),
            (toEuclideanLin (A * CFC.sqrt H)).singularValues j ^ 2 ∧
      ∀ Z : Matrix (Fin n) (Fin d) ℝ, Z.rank ≤ k →
        frobNorm ((A - Z_star) * Xᵀ) ^ 2 ≤ frobNorm ((A - Z) * Xᵀ) ^ 2 := by
  intro H Z_star
  have hinv_mul : (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hH))
  have hZstar : (A - Z_star) * CFC.sqrt H = A * CFC.sqrt H - (A * CFC.sqrt H).truncatedSVD k := by
    dsimp [Z_star]; rw [Matrix.sub_mul, Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
  open scoped Matrix.Norms.Frobenius in
  refine ⟨(rank_mul_le_left _ _).trans ((A * CFC.sqrt H).rank_truncatedSVD_le k), ?_, fun Z hZ ↦ ?_⟩
  · rw [(frobeniusNorm_sub_mul_transpose_sq_eq_cfcSqrt A Z_star X hm).2, hZstar,
      frobNorm_eq_frobenius_norm, (A * CFC.sqrt H).frobenius_norm_sub_truncatedSVD_sq k]
  · rw [(frobeniusNorm_sub_mul_transpose_sq_eq_cfcSqrt A Z_star X hm).2,
      (frobeniusNorm_sub_mul_transpose_sq_eq_cfcSqrt A Z X hm).2, hZstar,
      Matrix.sub_mul, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm,
      (A * CFC.sqrt H).frobenius_norm_sub_truncatedSVD_sq k]
    exact mul_le_mul_of_nonneg_left
      (sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (A * CFC.sqrt H)
        ((rank_mul_le_left Z _).trans hZ))
      (Nat.cast_nonneg m)

/-- **Spectral two-factor closed-form solution for positive-definite Hessians.** With
`U_H = hH.isHermitian.eigenvectorUnitary`, `Λ_sqrt = diagonal (fun i ↦ √(λ_i(H)))`, and
`SY : Matrix.FullSVD n d` satisfying `hSY : SY.IsFullSVD (A * U_H * Λ_sqrt)`, the two-factor matrix
`Z_star = (SY.U * firstCols n k) * ((firstCols n k)ᵀ * SY.sigmaMatrix * SY.Vᵀ * Λ_sqrt⁻¹ * U_Hᵀ)`
has rank at most `k` and globally minimizes `frobNorm ((A - Z) * Xᵀ) ^ 2` over
`{Z | Z.rank ≤ k}`. -/
theorem rank_constrained_regression_posDef_spectral {n d m : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ) (hm : 0 < m)
    (hH : (scaledHessian X).PosDef)
    (SY : Matrix.FullSVD n d)
    (hSY : SY.IsFullSVD (A * (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      diagonal (fun i : Fin d ↦ Real.sqrt (hH.isHermitian.eigenvalues i))))
    (k : ℕ) :
    let U_H : Matrix (Fin d) (Fin d) ℝ := (hH.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
    let Λ_sqrt : Matrix (Fin d) (Fin d) ℝ :=
      diagonal fun i : Fin d ↦ Real.sqrt (hH.isHermitian.eigenvalues i)
    let Λ_inv_sqrt : Matrix (Fin d) (Fin d) ℝ :=
      diagonal fun i : Fin d ↦ (Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹
    let Z_star := (SY.U * firstCols n k) *
      ((firstCols n k)ᵀ * SY.sigmaMatrix * SY.Vᵀ * Λ_inv_sqrt * U_Hᵀ)
    Z_star.rank ≤ k ∧
      frobNorm ((A - Z_star) * Xᵀ) ^ 2 =
        (m : ℝ) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
            (toEuclideanLin (A * U_H * Λ_sqrt)).singularValues i ^ 2 ∧
      ∀ Z : Matrix (Fin n) (Fin d) ℝ, Z.rank ≤ k →
        frobNorm ((A - Z_star) * Xᵀ) ^ 2 ≤ frobNorm ((A - Z) * Xᵀ) ^ 2 := by
  intro U_H Λ_sqrt Λ_inv_sqrt Z_star
  let Y := A * U_H * Λ_sqrt
  have hUtU : U_Hᵀ * U_H = 1 := by
    dsimp [U_H]
    simpa [Matrix.star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hH.isHermitian.eigenvectorUnitary.property
  have hΛinv : Λ_inv_sqrt * Λ_sqrt = 1 := by
    dsimp [Λ_inv_sqrt, Λ_sqrt]; rw [diagonal_mul_diagonal]
    ext i j; rw [diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hH.eigenvalues_pos i)).ne']
    · simp [hij]
  have hred (Z : Matrix (Fin n) (Fin d) ℝ) :
      frobNorm ((A - Z) * Xᵀ) ^ 2 =
        (m : ℝ) * frobNorm (Y - Z * U_H * Λ_sqrt) ^ 2 := by
    rw [(frobeniusNorm_sub_mul_transpose_sq_eq_cfcSqrt A Z X hm).2,
      cfcSqrt_eq_eigenvectorUnitary_mul_diagonal hH.posSemidef]
    congr 1
    have hmul : (A - Z) * (U_H * Λ_sqrt * U_Hᵀ) = (Y - Z * U_H * Λ_sqrt) * U_Hᵀ := by
      dsimp [Y, U_H, Λ_sqrt]; simp [Matrix.sub_mul, Matrix.mul_assoc]
    rw [hmul, frobeniusNorm_mul_orthogonal _ (V := U_Hᵀ) (by simpa using hUtU)]
  have hZstar_eval : Z_star * U_H * Λ_sqrt = svdTruncate SY k := by
    calc Z_star * U_H * Λ_sqrt
        = (SY.U * firstCols n k) *
            ((firstCols n k)ᵀ * SY.sigmaMatrix * SY.Vᵀ * Λ_inv_sqrt * (U_Hᵀ * U_H) * Λ_sqrt) := by
          dsimp [Z_star]; simp only [Matrix.mul_assoc]
      _ = (SY.U * firstCols n k) *
            ((firstCols n k)ᵀ * SY.sigmaMatrix * SY.Vᵀ * (Λ_inv_sqrt * Λ_sqrt)) := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = svdTruncate SY k := by rw [hΛinv, Matrix.mul_one, svdTruncate_eq_asymmetric SY hSY]
  obtain ⟨_, _, hEY_val, hEY_opt⟩ := eckart_young_mirsky_svd Y SY hSY k
  refine ⟨rank_mul_fin_le _ _, by rw [hred Z_star, hZstar_eval, hEY_val], fun Z hZ ↦ ?_⟩
  rw [hred Z_star, hZstar_eval, hred Z]
  exact mul_le_mul_of_nonneg_left
    (hEY_opt _ ((rank_mul_le_left _ _).trans ((rank_mul_le_left Z _).trans hZ)))
    (Nat.cast_nonneg m)

end Papers.arxiv_2405_18886

end
