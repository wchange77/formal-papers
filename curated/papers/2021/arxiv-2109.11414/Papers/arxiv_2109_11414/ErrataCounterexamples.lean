module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengying Zhu, Jinchi Chen, Weiguo Gao,
   "Blind super-resolution of point sources via fast iterative hard thresholding",
   arXiv:2109.11414 (v3), https://arxiv.org/abs/2109.11414. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2109_11414.DeterministicConvergence
public import Papers.arxiv_2109_11414.MatrixBernstein
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for `arXiv:2109.11414v3`

This module formalizes self-contained, compiling Lean counterexamples on the paper's canonical
point-source, Hankel-lift, sensing, tangent-projection, and truncated-SVD (`vhlFihtInitZ`,
`vhlFihtInitX`, `vhlFihtStepZ`, `vhlFihtStepX`) carriers for three compiled-source discrepancies
in `main.tex` (`arXiv:2109.11414v3`):

1. **Initialization error metric (`erratum_thm31_rhs_counterexample`,
   `erratum_thm31_spectral_init_rhs_counterexample`)**:
   Theorem 3.1 bounds `‖X^t - X^♮‖_F ≤ (1 / 2)^t ‖X^0 - X^♮‖_F`, whereas Section 5 proves
   `‖Z^t - Z^♮‖_F ≤ (1 / 2)^t ‖Z^0 - Z^♮‖_F` in the lifted domain and transfers via
   `‖X^t - X^♮‖_F ≤ ‖Z^t - Z^♮‖_F`. On `s = 1`, `n = 6`, `n₁ = 3`, `n₂ = 4`, `r = 2`, a two-spike
   unit-PSF ground truth `X^♮` (`rank(Z^♮) = 2`, `σ₂(Z^♮) = √2`, `IsHankelIncoherent` with
   `μ₁ = 3`), unit sensing `B` (`μ₀ = 1`, exact tangent-space RIP with deviation `0`), and a
   rational rank-`2` matrix `Z^0` inside Section 5's local convergence basin Eq. (5.2) for every
   `ε ∈ [4 / 37, 1]` (including `ε = 4 / 37` and `ε = 1 / 6`) satisfy `X^0 = H†(Z^0) = X^♮`
   (`‖X^0 - X^♮‖_F = 0`), yet one VHL-FIHT iteration produces `X^1 ≠ X^♮` with
   `(1 / 2)^1 ‖X^0 - X^♮‖_F = 0 < ‖X^1 - X^♮‖_F` (`erratum_thm31_rhs_counterexample`).
   Moreover, on `s = 1`, `n = 4`, `n₁ = 2`, `n₂ = 3`, `r = 1` with empirical-isotropic sensing
   `B`, the actual VHL-FIHT spectral initialization `Z^0 = vhlFihtInitZ ...`,
   `X^0 = vhlFihtInitX ...` already violates `(1 / 2)^1 ‖X^0 - X^♮‖_F ≥ ‖X^1 - X^♮‖_F` at
   `t = 1` (`erratum_thm31_spectral_init_rhs_counterexample`).
2. **Initialization Hankel rank and norm gap (`erratum_lemma52_hankel_proj_rank_gt`,
   `erratum_lemma52_frob_exceeds_op`)**:
   Lemma 5.2 writes `Z_0 = H(X^0)` for `X^0 = H†(T_r(H(A^*(y))))` and states a spectral-norm
   bound while Section 5 invokes it as the Frobenius-norm base case. On `s = 1`, `n = 4`,
   `n₁ = 2`, `n₂ = 3`, `r = 1` with unit ground truth `X^♮ = [1, 1, 1, 1]` and Gaussian-rational
   sensing `B`, the actual spectral initialization `Z^0 = vhlFihtInitZ ...` has `rank(Z^0) = 1`,
   whereas `H(X^0) = H(vhlFihtInitX ...) ≠ Z^0` has `rank(H(X^0)) = 2 > 1`. Moreover, rank-`1`
   matrices `A = diag(1, 0)` and `B_mat = diag(0, 1)` satisfy
   `‖A - B_mat‖ = 1 < √2 = ‖A - B_mat‖_F`.
3. **Contraction threshold and projector (`erratum_sec5_contraction_threshold_at_one_sixth`,
   `erratum_sec5_hankelNormLift_proj_ne_self`)**:
   Accounting for the factor `2` in Lemma 5.3's tangent-space local RIP bound and the `√(μ₀ s)`
   factor in the normal-component sensing bound yields a contraction factor exceeding
   `2 / 3 > 1 / 2` at `ε = 1 / 6` and `μ₀ s = 1`, while staying `≤ (37 / 8) ε ≤ 1 / 2` for
   `0 < ε ≤ 4 / 37` and `μ₀ s ≥ 1`. In addition, `G(G^*(Z^0)) ≠ Z^0` on the rank-`1` spectral
   initialization `Z^0 = vhlFihtInitZ ...` above.

## Main declarations

- `Papers.arxiv_2109_11414.erratum_thm31_rhs_counterexample`
- `Papers.arxiv_2109_11414.erratum_thm31_spectral_init_rhs_counterexample`
- `Papers.arxiv_2109_11414.erratum_lemma52_hankel_proj_rank_gt`
- `Papers.arxiv_2109_11414.erratum_lemma52_frob_exceeds_op`
- `Papers.arxiv_2109_11414.erratum_sec5_contraction_threshold_at_one_sixth`
- `Papers.arxiv_2109_11414.erratum_sec5_hankelNormLift_proj_ne_self`

## Source correspondence

- `main.tex` (`arXiv:2109.11414v3`):
  - Section 3, Theorem 3.1 (Eq. (3.1)) and Section 5, Eq. (5.2):
    `erratum_thm31_rhs_counterexample`, `erratum_thm31_spectral_init_rhs_counterexample`.
  - Section 5, Lemma 5.2 and the `t = 0` contraction base case:
    `erratum_lemma52_hankel_proj_rank_gt`, `erratum_lemma52_frob_exceeds_op`.
  - Section 5, Eqs. (5.5), (5.7)–(5.8), and bounds on `I_2`, `I_4`:
    `erratum_sec5_contraction_threshold_at_one_sixth`, `erratum_sec5_hankelNormLift_proj_ne_self`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations and sharp repairs.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2109_11414

/-! ### 1. General Orthogonal-Projector and Best-Rank-`r` Helpers -/

section Helpers

private lemma sum_fin_one_two {α : Type*} [AddCommMonoid α] (f : Fin (1 * 2) → α) :
    (∑ i, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma sum_fin_one_three {α : Type*} [AddCommMonoid α] (f : Fin (1 * 3) → α) :
    (∑ i, f i) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma matrix_ext_two_two {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma matrix_ext_one_two_two {A B : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma matrix_ext_two_three {A B : Matrix (Fin (1 * 2)) (Fin 3) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) : A = B := by
  ext i q; fin_cases i <;> fin_cases q <;> assumption

private lemma matrix_ext_three_four {A B : Matrix (Fin (1 * 3)) (Fin 4) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3) :
    A = B := by
  ext i q; fin_cases i <;> fin_cases q <;> assumption

private lemma rank_eq_one_of_outer_prod {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin m) (Fin 1) ℂ) (R : Matrix (Fin 1) (Fin n) ℂ)
    (hLR : A = L * R) (hne : A ≠ 0) : A.rank = 1 := by
  have hle : A.rank ≤ 1 := by
    rw [hLR]
    calc (L * R).rank ≤ R.rank := Matrix.rank_mul_le_right L R
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height R
      _ = 1 := Fintype.card_fin 1
  have hpos : 0 < A.rank :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mp (Matrix.minPosSingularValue_pos_iff.mpr hne)
  omega

private lemma colProj_eq_of_isHermitian_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {L : Matrix m n ℂ} {P : Matrix m m ℂ} {M : Matrix n m ℂ}
    (hPH : Pᴴ = P) (hPL : P * L = L) (hPM : P = L * M) :
    Matrix.colProj L = P := by
  have h1 : Matrix.colProj L * P = P := by
    rw [hPM, ← Matrix.mul_assoc, Matrix.colProj_mul_self_matrix]
  have h2 : P * Matrix.colProj L = P := by
    have hc := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_colProj, hPH] at hc
  have h3 : P * Matrix.colProj L = Matrix.colProj L := by
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, hy⟩ :
        (Matrix.colProj L).toEuclideanLin x ∈ LinearMap.range L.toEuclideanLin := by
      rw [Matrix.toEuclideanLin_colProj]
      exact Submodule.starProjection_apply_mem _ x
    have hmul1 :
        (P * Matrix.colProj L).toEuclideanLin =
          P.toEuclideanLin ∘ₗ (Matrix.colProj L).toEuclideanLin := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hmul2 : (P * L).toEuclideanLin = P.toEuclideanLin ∘ₗ L.toEuclideanLin := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul1, LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply, ← hmul2, hPL]
  exact h3.symm.trans h2

private lemma matrixFrobNorm_sq_eq_add_mul_of_proj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {P : Matrix m m ℂ} (hPH : Pᴴ = P) (hP2 : P * P = P) (A : Matrix m n ℂ) :
    Matrix.matrixFrobNorm A ^ 2 =
      Matrix.matrixFrobNorm (P * A) ^ 2 + Matrix.matrixFrobNorm ((1 - P) * A) ^ 2 := by
  have horth : (P * A)ᴴ * ((1 - P) * A) = 0 := by
    calc (P * A)ᴴ * ((1 - P) * A)
        = Aᴴ * (Pᴴ * (1 - P)) * A := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [hPH, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have horth' : ((1 - P) * A)ᴴ * (P * A) = 0 := by
    have hc := congrArg Matrix.conjTranspose horth
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at hc
  have hsum : P * A + (1 - P) * A = A := by rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  conv_lhs => rw [← hsum]
  simp only [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add, horth, horth', add_zero, zero_add, Matrix.trace_add, map_add]

private lemma matrixFrobNorm_sq_eq_add_mul_right_of_proj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix n n ℂ} (hQH : Qᴴ = Q) (hQ2 : Q * Q = Q) (A : Matrix m n ℂ) :
    Matrix.matrixFrobNorm A ^ 2 =
      Matrix.matrixFrobNorm (A * Q) ^ 2 + Matrix.matrixFrobNorm (A * (1 - Q)) ^ 2 := by
  rw [← Matrix.matrixFrobNorm_conjTranspose A,
    matrixFrobNorm_sq_eq_add_mul_of_proj hQH hQ2 Aᴴ,
    ← Matrix.matrixFrobNorm_conjTranspose (A * Q),
    ← Matrix.matrixFrobNorm_conjTranspose (A * (1 - Q))]
  simp [Matrix.conjTranspose_mul, hQH]

private lemma colProj_bestRankApprox_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (r : ℕ) (W : Matrix m n ℂ) :
    Matrix.colProj (Matrix.bestRankApprox r W) * W = Matrix.bestRankApprox r W := by
  set Z := Matrix.bestRankApprox r W
  set P := Matrix.colProj Z
  have hPW_rk : (P * W).rank ≤ r :=
    (Matrix.rank_mul_le_left P W).trans ((Matrix.rank_colProj Z).trans_le
      (Matrix.rank_bestRankApprox_le r W))
  have hle : Matrix.matrixFrobNorm (Z - W) ^ 2 ≤ Matrix.matrixFrobNorm (P * W - W) ^ 2 :=
    pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (Matrix.matrixFrobNorm_bestRankApprox_sub_le W hPW_rk) 2
  have hpyth := matrixFrobNorm_sq_eq_add_mul_of_proj (Matrix.conjTranspose_colProj Z)
    (Matrix.colProj_mul_self Z) (Z - W)
  have h1 : P * (Z - W) = Z - P * W := by rw [Matrix.mul_sub, Matrix.colProj_mul_self_matrix]
  have h2 : (1 - P) * (Z - W) = P * W - W := by
    rw [Matrix.mul_sub, Matrix.one_sub_colProj_mul_self, zero_sub, Matrix.sub_mul, Matrix.one_mul,
      neg_sub]
  rw [h1, h2] at hpyth
  have hnn : 0 ≤ Matrix.matrixFrobNorm (Z - P * W) ^ 2 := sq_nonneg _
  have hsq0 : Matrix.matrixFrobNorm (Z - P * W) ^ 2 = 0 := by linarith
  have hzero : Matrix.matrixFrobNorm (Z - P * W) = 0 := sq_eq_zero_iff.mp hsq0
  exact (sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp hzero)).symm

private lemma mul_rowProj_bestRankApprox {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (r : ℕ) (W : Matrix m n ℂ) :
    W * Matrix.rowProj (Matrix.bestRankApprox r W) = Matrix.bestRankApprox r W := by
  set Z := Matrix.bestRankApprox r W
  set Q := Matrix.rowProj Z
  have hWQ_rk : (W * Q).rank ≤ r :=
    (Matrix.rank_mul_le_right W Q).trans ((Matrix.rank_rowProj Z).trans_le
      (Matrix.rank_bestRankApprox_le r W))
  have hle : Matrix.matrixFrobNorm (Z - W) ^ 2 ≤ Matrix.matrixFrobNorm (W * Q - W) ^ 2 :=
    pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (Matrix.matrixFrobNorm_bestRankApprox_sub_le W hWQ_rk) 2
  have hpyth := matrixFrobNorm_sq_eq_add_mul_right_of_proj (Matrix.conjTranspose_rowProj Z)
    (Matrix.rowProj_mul_self Z) (Z - W)
  have h1 : (Z - W) * Q = Z - W * Q := by rw [Matrix.sub_mul, Matrix.mul_rowProj_self_matrix]
  have h2 : (Z - W) * (1 - Q) = W * Q - W := by
    rw [Matrix.sub_mul, Matrix.mul_one_sub_rowProj_self, zero_sub, Matrix.mul_sub, Matrix.mul_one,
      neg_sub]
  rw [h1, h2] at hpyth
  have hnn : 0 ≤ Matrix.matrixFrobNorm (Z - W * Q) ^ 2 := sq_nonneg _
  have hsq0 : Matrix.matrixFrobNorm (Z - W * Q) ^ 2 = 0 := by linarith
  have hzero : Matrix.matrixFrobNorm (Z - W * Q) = 0 := sq_eq_zero_iff.mp hsq0
  exact (sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp hzero)).symm

private lemma lowRankTangentProj_bestRankApprox_sub_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (r : ℕ) (W : Matrix m n ℂ) :
    Matrix.lowRankTangentProj (Matrix.bestRankApprox r W) (Matrix.bestRankApprox r W - W) = 0 := by
  have hself : Matrix.lowRankTangentProj (Matrix.bestRankApprox r W) W =
      Matrix.bestRankApprox r W := by
    rw [Matrix.lowRankTangentProj_def, colProj_bestRankApprox_mul, mul_rowProj_bestRankApprox,
      Matrix.mul_rowProj_self_matrix, add_sub_cancel_right]
  rw [Matrix.lowRankTangentProj_sub, Matrix.lowRankTangentProj_self, hself, sub_self]

private lemma mul_vecMulVec_mul {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (u : m → ℂ) (v : n → ℂ) (B : Matrix n p ℂ) :
    A * Matrix.vecMulVec u v * B = Matrix.vecMulVec (A *ᵥ u) (v ᵥ* B) := by
  ext i q
  have hleft (k : n) : (A * Matrix.vecMulVec u v) i k = (A *ᵥ u) i * v k := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, ← mul_assoc]
  simp only [Matrix.mul_apply, hleft, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
    ← Finset.mul_sum, mul_assoc]

private lemma matrix_ext_one_six {A B : Matrix (Fin 1) (Fin 6) ℂ}
    (h0 : A 0 0 = B 0 0) (h1 : A 0 1 = B 0 1) (h2 : A 0 2 = B 0 2)
    (h3 : A 0 3 = B 0 3) (h4 : A 0 4 = B 0 4) (h5 : A 0 5 = B 0 5) : A = B := by
  ext ℓ i; fin_cases ℓ; fin_cases i <;> assumption

private lemma matrixFrobNorm_vecMulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (v : n → ℂ) :
    Matrix.matrixFrobNorm (Matrix.vecMulVec u v) ^ 2 =
      (∑ i : m, ‖u i‖ ^ 2) * (∑ q : n, ‖v q‖ ^ 2) := by
  simp only [Matrix.matrixFrobNorm_sq, Matrix.vecMulVec_apply, norm_mul, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]

end Helpers

/-! ### 2. Discrepancy A: Basin-Compliant Rank-`2` Counterexample to the Theorem 3.1 RHS -/

section DiscrepancyA

private theorem hnSix : 3 + 4 = 6 + 1 := rfl

private def dAmpSix : Fin 2 → ℂ := fun _ ↦ 1 / 2

private def hPsfSix : Fin 2 → EuclideanSpace ℂ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

private def tauSix : Fin 2 → ℝ := ![0, 1 / 2]

private def xTrueSix : Matrix (Fin 1) (Fin 6) ℂ :=
  groundTruthSignal 1 6 2 dAmpSix hPsfSix tauSix

private def bSix : Fin 6 → EuclideanSpace ℂ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

private def zTrueSix : Matrix (Fin (1 * 3)) (Fin 4) ℂ :=
  hankelLift 1 6 3 4 hnSix xTrueSix

private def uTrueSix : Matrix (Fin (1 * 3)) (Fin 2) ℂ :=
  Matrix.of ![![(Real.sqrt 2 : ℂ)⁻¹, 0], ![0, 1], ![(Real.sqrt 2 : ℂ)⁻¹, 0]]

private def vTrueSix : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of
    ![![(Real.sqrt 2 : ℂ)⁻¹, 0],
      ![0, (Real.sqrt 2 : ℂ)⁻¹],
      ![(Real.sqrt 2 : ℂ)⁻¹, 0],
      ![0, (Real.sqrt 2 : ℂ)⁻¹]]

private def sigmaTrueSix : Fin 2 → ℝ := ![2, Real.sqrt 2]

private def u0Six : Matrix (Fin (1 * 3)) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 1], ![501 / 500, 0]]

private def v0Six : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of
    ![![1, -1 / 500],
      ![1 / 500, 499 / 500],
      ![1, -501 / 250000],
      ![0, 499 / 500]]

private def z0Six : Matrix (Fin (1 * 3)) (Fin 4) ℂ :=
  Matrix.of
    ![![1, 1 / 500, 1, 0],
      ![-1 / 500, 499 / 500, -501 / 250000, 499 / 500],
      ![501 / 500, 501 / 250000, 501 / 500, 0]]

private lemma steeringVec_half_apply (j : Fin 6) :
    steeringVec 6 (1 / 2 : ℝ) j = (-1 : ℂ) ^ (j : ℕ) := by
  rw [steeringVec_apply]
  have hexp :
      (-2 : ℂ) * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) * ↑(j : ℕ) =
        ↑(j : ℕ) * (-(↑Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [hexp, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private lemma xTrueSix_values :
    xTrueSix 0 0 = 1 ∧ xTrueSix 0 1 = 0 ∧ xTrueSix 0 2 = 1 ∧
    xTrueSix 0 3 = 0 ∧ xTrueSix 0 4 = 1 ∧ xTrueSix 0 5 = 0 := by
  have hval (j : Fin 6) : xTrueSix 0 j = (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ (j : ℕ)) := by
    rw [xTrueSix, groundTruthSignal_apply, Fin.sum_univ_two]
    simp only [dAmpSix, hPsfSix, tauSix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [steeringVec_apply, steeringVec_half_apply]
    have h0 : (-2 : ℂ) * ↑Real.pi * Complex.I * ↑(0 : ℝ) * ↑(j : ℕ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hval]; norm_num)

private lemma zTrueSix_eq :
    zTrueSix =
      Matrix.of
        ![![1, 0, 1, 0],
          ![0, 1, 0, 1],
          ![1, 0, 1, 0]] := by
  rcases xTrueSix_values with ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
  exact matrix_ext_three_four hx0 hx1 hx2 hx3 hx1 hx2 hx3 hx4 hx2 hx3 hx4 hx5

private lemma zTrueSix_eq_sum_vecMulVec :
    zTrueSix =
      Matrix.vecMulVec ![(1 : ℂ), 0, 1] ![(1 : ℂ), 0, 1, 0] +
        Matrix.vecMulVec ![(0 : ℂ), 1, 0] ![(0 : ℂ), 1, 0, 1] := by
  rw [zTrueSix_eq]
  apply matrix_ext_three_four <;> simp

private lemma sqrt2_inv_mul_self : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2ne]; linear_combination h2sq.symm

private lemma isCompactSVD_zTrueSix :
    IsCompactSVD zTrueSix 2 uTrueSix vTrueSix sigmaTrueSix := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [uTrueSix, sqrt2_inv_mul_self]
    norm_num
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [vTrueSix, sqrt2_inv_mul_self] <;> norm_num
  · intro k; fin_cases k
    · norm_num [sigmaTrueSix]
    · simp only [sigmaTrueSix, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Real.sqrt_pos.mpr (by norm_num)
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp only [sigmaTrueSix, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    · simp at hij
    · exact le_rfl
  · have hmul (i : Fin (1 * 3)) (q : Fin 4) :
        (uTrueSix * Matrix.diagonal (fun k ↦ (sigmaTrueSix k : ℂ)) * vTrueSixᴴ) i q =
          uTrueSix i 0 * 2 * star (vTrueSix q 0) +
            uTrueSix i 1 * (Real.sqrt 2 : ℂ) * star (vTrueSix q 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [sigmaTrueSix, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [zTrueSix_eq]; ext i q; rw [hmul]
    fin_cases i <;> fin_cases q <;> simp [uTrueSix, vTrueSix]
    all_goals linear_combination -2 * sqrt2_inv_mul_self

private lemma isHankelIncoherent_xTrueSix :
    IsHankelIncoherent 1 6 3 4 2 hnSix xTrueSix 3 := by
  have hnorm_inv : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨by norm_num, uTrueSix, vTrueSix, sigmaTrueSix, isCompactSVD_zTrueSix, ?_, ?_⟩
  · intro i
    rw [Matrix.matrixFrobNorm_sq, Fin.sum_univ_one, Fin.sum_univ_two, blockRow_apply,
      blockRow_apply]
    fin_cases i
    · change ‖uTrueSix 0 0‖ ^ 2 + ‖uTrueSix 0 1‖ ^ 2 ≤ _
      have h00 : uTrueSix 0 0 = (Real.sqrt 2 : ℂ)⁻¹ := rfl
      have h01 : uTrueSix 0 1 = 0 := rfl
      rw [h00, h01, hnorm_inv, norm_zero]; norm_num
    · change ‖uTrueSix 1 0‖ ^ 2 + ‖uTrueSix 1 1‖ ^ 2 ≤ _
      have h10 : uTrueSix 1 0 = 0 := rfl
      have h11 : uTrueSix 1 1 = 1 := rfl
      rw [h10, h11, norm_zero, norm_one]; norm_num
    · change ‖uTrueSix 2 0‖ ^ 2 + ‖uTrueSix 2 1‖ ^ 2 ≤ _
      have h20 : uTrueSix 2 0 = (Real.sqrt 2 : ℂ)⁻¹ := rfl
      have h21 : uTrueSix 2 1 = 0 := rfl
      rw [h20, h21, hnorm_inv, norm_zero]; norm_num
  · intro j
    rw [Fin.sum_univ_two]
    fin_cases j <;>
      (simp only [vTrueSix, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, hnorm_inv, norm_zero];
       norm_num)

private lemma colProj_zTrueSix :
    Matrix.colProj zTrueSix =
      Matrix.of ![![(1 / 2 : ℂ), 0, 1 / 2], ![0, 1, 0], ![1 / 2, 0, 1 / 2]] := by
  rw [colProj_eq_mul_conjTranspose_of_isCompactSVD isCompactSVD_zTrueSix]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [uTrueSix, sqrt2_inv_mul_self]

private lemma rowProj_zTrueSix :
    Matrix.rowProj zTrueSix =
      Matrix.of
        ![![(1 / 2 : ℂ), 0, 1 / 2, 0],
          ![0, 1 / 2, 0, 1 / 2],
          ![1 / 2, 0, 1 / 2, 0],
          ![0, 1 / 2, 0, 1 / 2]] := by
  rw [rowProj_eq_mul_conjTranspose_of_isCompactSVD isCompactSVD_zTrueSix]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [vTrueSix, sqrt2_inv_mul_self]

private lemma sensingAdjoint_sensingOp_bSix (Y : Matrix (Fin 1) (Fin 6) ℂ) :
    sensingAdjoint bSix (sensingOp bSix Y) = Y := by
  ext ℓ j
  fin_cases ℓ
  simp [bSix, sensingAdjoint_apply, sensingOp_apply]

private lemma tangentSensingDeviation_bSix (H : Matrix (Fin (1 * 3)) (Fin 4) ℂ) :
    tangentSensingDeviation 1 6 3 4 hnSix bSix zTrueSix H = 0 := by
  rw [tangentSensingDeviation_def, sensingAdjoint_sensingOp_bSix, sub_self,
    Matrix.lowRankTangentProj_zero_right]

private lemma z0Six_eq_mul : z0Six = u0Six * v0Sixᴴ := by
  apply matrix_ext_three_four <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two];
     simp only [z0Six, u0Six, v0Six, Matrix.conjTranspose_apply, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
       star_div₀, star_neg, star_one, star_ofNat];
     norm_num)

private def lUSix : Matrix (Fin 2) (Fin (1 * 3)) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0]]

private def rVSix : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of
    ![![249500 / 249501, -500 / 249501],
      ![500 / 249501, 250000 / 249501],
      ![0, 0],
      ![0, 0]]

private lemma lUSix_mul_u0Six : lUSix * u0Six = 1 := by
  apply matrix_ext_two_two <;>
    (rw [Matrix.mul_apply, sum_fin_one_three];
     simp [lUSix, u0Six])

private lemma v0Six_conjTranspose_mul_rVSix : v0Sixᴴ * rVSix = 1 := by
  apply matrix_ext_two_two <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_four];
     simp only [v0Six, rVSix, Matrix.conjTranspose_apply, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
       star_div₀, star_neg, star_one, star_ofNat, Matrix.one_apply];
     norm_num)

private lemma rank_z0Six : z0Six.rank = 2 := by
  have hle : z0Six.rank ≤ 2 := by
    rw [z0Six_eq_mul]
    exact (Matrix.rank_mul_le_left u0Six v0Sixᴴ).trans
      ((Matrix.rank_le_card_width u0Six).trans_eq (Fintype.card_fin 2))
  have hprod : lUSix * z0Six * rVSix = 1 := by
    rw [z0Six_eq_mul, ← Matrix.mul_assoc, lUSix_mul_u0Six, Matrix.one_mul,
      v0Six_conjTranspose_mul_rVSix]
  have hge : 2 ≤ z0Six.rank := by
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp
      _ = (lUSix * z0Six * rVSix).rank := by rw [hprod]
      _ ≤ (lUSix * z0Six).rank := Matrix.rank_mul_le_left _ _
      _ ≤ z0Six.rank := Matrix.rank_mul_le_right _ _
  omega

private lemma matrixFrobNorm_z0Six_sub_zTrueSix_sq :
    Matrix.matrixFrobNorm (z0Six - zTrueSix) ^ 2 = 1001001 / 31250000000 := by
  rw [zTrueSix_eq, Matrix.matrixFrobNorm_sq, sum_fin_one_three]
  simp only [Fin.sum_univ_four, z0Six, Matrix.sub_apply, Matrix.of_apply]
  norm_num

private lemma z0Six_in_basin (ε : ℝ) (hε_ge : 4 / 37 ≤ ε) (hε_le : ε ≤ 1) :
    Matrix.matrixFrobNorm (z0Six - zTrueSix) ≤
      zTrueSix.minPosSingularValue * ε / (16 * Real.sqrt ((1 + ε) * ((1 : ℝ) * (1 : ℕ)))) := by
  have hσ : zTrueSix.minPosSingularValue = Real.sqrt 2 := by
    simpa [sigmaTrueSix] using
      minPosSingularValue_eq_sigma_last_of_isCompactSVD isCompactSVD_zTrueSix (by norm_num)
  have hsqrt_le : Real.sqrt ((1 + ε) * ((1 : ℝ) * (1 : ℕ))) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    norm_num
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((1 + ε) * ((1 : ℝ) * (1 : ℕ))) := by
    apply Real.sqrt_pos.mpr
    norm_num
    linarith
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs_ge :
      (1 / 148 : ℝ) ≤
        zTrueSix.minPosSingularValue * ε /
          (16 * Real.sqrt ((1 + ε) * ((1 : ℝ) * (1 : ℕ)))) := by
    rw [hσ]
    calc (1 / 148 : ℝ)
        = Real.sqrt 2 * (4 / 37) / (16 * Real.sqrt 2) := by
          field_simp [h2pos.ne']
          ring
      _ ≤ Real.sqrt 2 * ε / (16 * Real.sqrt ((1 + ε) * ((1 : ℝ) * (1 : ℕ)))) := by
          gcongr
  have hlt : Matrix.matrixFrobNorm (z0Six - zTrueSix) ≤ 1 / 148 := by
    refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (by norm_num)).mp ?_
    rw [matrixFrobNorm_z0Six_sub_zTrueSix_sq]
    norm_num
  exact hlt.trans hrhs_ge

private lemma hankelPseudoinv_z0Six :
    hankelPseudoinv 1 6 3 4 hnSix z0Six = xTrueSix := by
  rcases xTrueSix_values with ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
  have hS0 : (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun p ↦ p.1.1 + p.2.1 = 0) =
      {(0, 0)} := by decide
  have hS1 : (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun p ↦ p.1.1 + p.2.1 = 1) =
      {(0, 1), (1, 0)} := by decide
  have hS2 : (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun p ↦ p.1.1 + p.2.1 = 2) =
      {(0, 2), (1, 1), (2, 0)} := by decide
  have hS3 : (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun p ↦ p.1.1 + p.2.1 = 3) =
      {(0, 3), (1, 2), (2, 1)} := by decide
  have hS4 : (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun p ↦ p.1.1 + p.2.1 = 4) =
      {(1, 3), (2, 2)} := by decide
  have hS5 : (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun p ↦ p.1.1 + p.2.1 = 5) =
      {(2, 3)} := by decide
  apply matrix_ext_one_six
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply, Fin.val_zero, hS0,
      Finset.card_singleton, Finset.sum_singleton, hx0]
    change ((1 : ℕ) : ℂ)⁻¹ * z0Six 0 0 = 1
    norm_num [z0Six]
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply, Fin.val_one, hS1,
      Finset.card_pair (by decide), Finset.sum_pair (by decide), hx1]
    change ((2 : ℕ) : ℂ)⁻¹ * (z0Six 0 1 + z0Six 1 0) = 0
    norm_num [z0Six]
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply, Fin.val_two, hS2, hx2]
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    change ((3 : ℕ) : ℂ)⁻¹ * (z0Six 0 2 + (z0Six 1 1 + z0Six 2 0)) = 1
    norm_num [z0Six]
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply,
      show (3 : Fin 6).1 = 3 from rfl, hS3, hx3]
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    change ((3 : ℕ) : ℂ)⁻¹ * (z0Six 0 3 + (z0Six 1 2 + z0Six 2 1)) = 0
    norm_num [z0Six]
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply,
      show (4 : Fin 6).1 = 4 from rfl, hS4, Finset.card_pair (by decide),
      Finset.sum_pair (by decide), hx4]
    change ((2 : ℕ) : ℂ)⁻¹ * (z0Six 1 3 + z0Six 2 2) = 1
    norm_num [z0Six]
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply,
      show (5 : Fin 6).1 = 5 from rfl, hS5, Finset.card_singleton,
      Finset.sum_singleton, hx5]
    change ((1 : ℕ) : ℂ)⁻¹ * z0Six 2 3 = 0
    norm_num [z0Six]

private def uPerpSix : Fin (1 * 3) → ℂ := ![-501 / 500, 0, 1]

private def qColSix : Matrix (Fin (1 * 3)) (Fin (1 * 3)) ℂ :=
  (250000 / 501001 : ℂ) • Matrix.vecMulVec uPerpSix uPerpSix

private def gInvSix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![31125250250250000 / 62250562000501001, 31375000000000 / 62250562000501001],
      ![31375000000000 / 62250562000501001, 31250062500000000 / 62250562000501001]]

private def pRowSix : Matrix (Fin 4) (Fin 4) ℂ :=
  v0Six * gInvSix * v0Sixᴴ

private lemma one_sub_colProj_z0Six : 1 - Matrix.colProj z0Six = qColSix := by
  have hp : Matrix.colProj z0Six = 1 - qColSix := by
    refine colProj_eq_of_isHermitian_mul
      (M := rVSix * Matrix.diagonal ![(250000 / 501001 : ℂ), 1] * u0Sixᴴ) ?_ ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply, qColSix,
           uPerpSix, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_sub, star_mul',
           star_div₀, star_neg, star_zero, star_ofNat, Matrix.cons_val_zero,
           Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one];
         norm_num)
    · have hq0 : qColSix * u0Six = 0 := by
        ext i k
        rw [Matrix.mul_apply, sum_fin_one_three]
        fin_cases i <;> fin_cases k <;>
          simp [qColSix, uPerpSix, u0Six] <;> norm_num
      rw [Matrix.sub_mul, Matrix.one_mul, z0Six_eq_mul, ← Matrix.mul_assoc, hq0, Matrix.zero_mul,
        sub_zero]
    · have hzR : z0Six * rVSix = u0Six := by
        rw [z0Six_eq_mul, Matrix.mul_assoc, v0Six_conjTranspose_mul_rVSix, Matrix.mul_one]
      have hfactor : z0Six * (rVSix * Matrix.diagonal ![(250000 / 501001 : ℂ), 1] * u0Sixᴴ) =
          u0Six * Matrix.diagonal ![(250000 / 501001 : ℂ), 1] * u0Sixᴴ := by
        simp only [← Matrix.mul_assoc, hzR]
      rw [hfactor]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        (simp only [qColSix, uPerpSix, u0Six, Matrix.sub_apply, Matrix.one_apply,
           Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply,
           Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
           star_one, star_zero, Fin.zero_eta, Fin.mk_one];
         norm_num)
  rw [hp, sub_sub_cancel]

private lemma rowProj_z0Six : Matrix.rowProj z0Six = pRowSix := by
  rw [Matrix.rowProj_def]
  refine colProj_eq_of_isHermitian_mul (M := lUSixᴴ * gInvSix * v0Sixᴴ) ?_ ?_ ?_
  · have hgH : gInvSixᴴ = gInvSix := by
      apply matrix_ext_two_two <;>
        simp only [gInvSix, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_ofNat]
    simp [pRowSix, Matrix.conjTranspose_mul, Matrix.mul_assoc, hgH]
  · have hg_mul : gInvSix * (v0Sixᴴ * v0Six) = 1 := by
      apply matrix_ext_two_two <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_four,
           Matrix.mul_apply, Fin.sum_univ_four];
         simp only [gInvSix, v0Six, Matrix.conjTranspose_apply, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
           star_div₀, star_neg, star_one, star_ofNat, Matrix.one_apply];
         norm_num)
    have hzH : z0Sixᴴ = v0Six * u0Sixᴴ := by rw [z0Six_eq_mul, Matrix.conjTranspose_mul]; simp
    calc pRowSix * z0Sixᴴ
        = v0Six * (gInvSix * (v0Sixᴴ * v0Six)) * u0Sixᴴ := by
          rw [pRowSix, hzH]; simp only [Matrix.mul_assoc]
      _ = z0Sixᴴ := by rw [hg_mul, Matrix.mul_one, hzH]
  · have hzL : z0Sixᴴ * lUSixᴴ = v0Six := by
      rw [z0Six_eq_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.conjTranspose_mul, lUSix_mul_u0Six, Matrix.conjTranspose_one,
        Matrix.mul_one]
    simp only [pRowSix, ← Matrix.mul_assoc, hzL]

private def alphaSix : Fin (1 * 3) → ℂ :=
  ![501 / 501001, 0, -500 / 501001]

private def betaSix : Fin 4 → ℂ :=
  ![62375000501 / 62250562000501001,
    -62250250000500 / 62250562000501001,
    62125499500 / 62250562000501001,
    62250499749500 / 62250562000501001]

private lemma zTrueSix_sub_w0Six_eq :
    zTrueSix - Matrix.lowRankTangentProj z0Six zTrueSix =
      Matrix.vecMulVec alphaSix betaSix := by
  rw [Matrix.sub_lowRankTangentProj_eq, one_sub_colProj_z0Six, rowProj_z0Six,
    zTrueSix_eq_sum_vecMulVec, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec_mul,
    mul_vecMulVec_mul]
  have hq2 : qColSix *ᵥ ![(0 : ℂ), 1, 0] = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, sum_fin_one_three]
    fin_cases i <;> simp [qColSix, uPerpSix]
  have hzero2 : Matrix.vecMulVec (qColSix *ᵥ ![(0 : ℂ), 1, 0])
      (![(0 : ℂ), 1, 0, 1] ᵥ* (1 - pRowSix)) = 0 := by
    rw [hq2]; ext i q; simp
  have halpha : qColSix *ᵥ ![(1 : ℂ), 0, 1] = alphaSix := by
    ext i
    rw [Matrix.mulVec, dotProduct, sum_fin_one_three]
    fin_cases i <;> simp [qColSix, uPerpSix, alphaSix] <;> norm_num
  have hbeta : ![(1 : ℂ), 0, 1, 0] ᵥ* (1 - pRowSix) = betaSix := by
    have hv1 : ![(1 : ℂ), 0, 1, 0] ᵥ* v0Six = ![(2 : ℂ), -1001 / 250000] := by
      ext k
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      fin_cases k <;> simp [v0Six] <;> norm_num
    have hv2 : ![(2 : ℂ), -1001 / 250000] ᵥ* gInvSix =
        ![62250374875000000 / 62250562000501001, -62375250250000 / 62250562000501001] := by
      ext k
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases k <;> simp [gInvSix] <;> norm_num
    have hmul : ![(1 : ℂ), 0, 1, 0] ᵥ* pRowSix =
        ((![(1 : ℂ), 0, 1, 0] ᵥ* v0Six) ᵥ* gInvSix) ᵥ* v0Sixᴴ := by
      rw [pRowSix, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    ext q
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, hmul, hv1, hv2, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]
    fin_cases q <;>
      (simp only [v0Six, betaSix, Matrix.conjTranspose_apply, Matrix.of_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
         star_div₀, star_neg, star_one, star_ofNat, Fin.zero_eta, Fin.mk_one];
       norm_num)
  rw [hzero2, add_zero, halpha, hbeta]

private lemma matrixFrobNorm_w0Six_sub_zTrueSix_sq_le :
    Matrix.matrixFrobNorm (Matrix.lowRankTangentProj z0Six zTrueSix - zTrueSix) ^ 2 ≤
      4 / 10 ^ 12 := by
  rw [← Matrix.matrixFrobNorm_neg, neg_sub, zTrueSix_sub_w0Six_eq, matrixFrobNorm_vecMulVec_sq]
  have ha : (∑ i : Fin (1 * 3), ‖alphaSix i‖ ^ 2) = 1 / 501001 := by
    rw [sum_fin_one_three]
    simp only [alphaSix, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hb : (∑ q : Fin 4, ‖betaSix q‖ ^ 2) = 124500500001 / 62250562000501001 := by
    rw [Fin.sum_univ_four]
    simp only [betaSix, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [ha, hb]
  norm_num

private lemma norm_tangentTerm_zero_zero_ge :
    (9 / 10 ^ 10 : ℝ) ≤
      ‖Matrix.lowRankTangentProj zTrueSix
          (Matrix.lowRankTangentProj z0Six zTrueSix - zTrueSix) 0 0‖ := by
  have heq :
      Matrix.lowRankTangentProj zTrueSix
          (Matrix.lowRankTangentProj z0Six zTrueSix - zTrueSix) 0 0 =
        (-124749750502003 / 124750375251252008008004 : ℂ) := by
    have hsub :
        Matrix.lowRankTangentProj z0Six zTrueSix - zTrueSix =
          -Matrix.vecMulVec alphaSix betaSix := by
      rw [← zTrueSix_sub_w0Six_eq, neg_sub]
    rw [hsub, Matrix.lowRankTangentProj_neg, Matrix.neg_apply, Matrix.lowRankTangentProj_def,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, sum_fin_one_three, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, colProj_zTrueSix, rowProj_zTrueSix,
      Matrix.vecMulVec_apply, Matrix.of_apply, alphaSix, betaSix]
    repeat rw [sum_fin_one_three]
    norm_num
  rw [heq]
  norm_num

private lemma vhlFihtStepX_z0Six_ne_xTrueSix :
    vhlFihtStepX 1 6 3 4 hnSix bSix (sensingOp bSix xTrueSix) 2 z0Six ≠ xTrueSix := by
  set W0 := Matrix.lowRankTangentProj z0Six zTrueSix
  set Z1 := Matrix.bestRankApprox 2 W0
  set E_T := Matrix.lowRankTangentProj zTrueSix (W0 - zTrueSix)
  have hZ1_step :
      vhlFihtStepZ 1 6 3 4 hnSix bSix (sensingOp bSix xTrueSix) 2 z0Six = Z1 := by
    rw [vhlFihtStepZ_def, hankelPseudoinv_z0Six, sub_self, sensingAdjoint_zero, sub_zero]
    rfl
  have hσ : zTrueSix.minPosSingularValue = Real.sqrt 2 := by
    simpa [sigmaTrueSix] using
      minPosSingularValue_eq_sigma_last_of_isCompactSVD isCompactSVD_zTrueSix (by norm_num)
  have hZ_rk : zTrueSix.rank = 2 := rank_eq_of_isCompactSVD isCompactSVD_zTrueSix
  have hW0_frob : Matrix.matrixFrobNorm (W0 - zTrueSix) ≤ 2 / 10 ^ 6 := by
    refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (by norm_num)).mp ?_
    exact matrixFrobNorm_w0Six_sub_zTrueSix_sq_le.trans (by norm_num)
  have hZ1_frob_le :
      Matrix.matrixFrobNorm (Z1 - zTrueSix) ≤ 2 * Matrix.matrixFrobNorm (W0 - zTrueSix) :=
    Matrix.matrixFrobNorm_bestRankApprox_sub_le_two_mul_of_rank_le W0 hZ_rk.le
  have hZ1_rk : Z1.rank = 2 := by
    refine Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue hZ_rk (by norm_num)
      (Matrix.rank_bestRankApprox_le 2 W0) ?_
    have hlt1 : ‖Z1 - zTrueSix‖ ≤ 4 / 10 ^ 6 := by
      calc ‖Z1 - zTrueSix‖ ≤ Matrix.matrixFrobNorm (Z1 - zTrueSix) :=
            Matrix.l2_opNorm_le_matrixFrobNorm _
        _ ≤ 2 * Matrix.matrixFrobNorm (W0 - zTrueSix) := hZ1_frob_le
        _ ≤ 4 / 10 ^ 6 := by linarith
    have h1lt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    rw [hσ]
    linarith
  have hdecomp :
      Z1 - zTrueSix - E_T =
        -(zTrueSix - Matrix.lowRankTangentProj Z1 zTrueSix) +
          (Matrix.lowRankTangentProj Z1 (W0 - zTrueSix) -
            Matrix.lowRankTangentProj zTrueSix (W0 - zTrueSix)) := by
    have h0 := lowRankTangentProj_bestRankApprox_sub_eq_zero 2 W0
    change Matrix.lowRankTangentProj Z1 (Z1 - W0) = 0 at h0
    have hZ1_self : Matrix.lowRankTangentProj Z1 Z1 = Z1 := Matrix.lowRankTangentProj_self Z1
    rw [Matrix.lowRankTangentProj_sub, hZ1_self] at h0
    have hZ1W0 : Matrix.lowRankTangentProj Z1 W0 = Z1 := (sub_eq_zero.mp h0).symm
    simp only [E_T, Matrix.lowRankTangentProj_sub, hZ1W0]
    abel
  have hpos_rk : 0 < zTrueSix.rank := by omega
  have hterm1 :
      Matrix.matrixFrobNorm (-(zTrueSix - Matrix.lowRankTangentProj Z1 zTrueSix)) ≤
        Matrix.matrixFrobNorm (Z1 - zTrueSix) ^ 2 / Real.sqrt 2 := by
    rw [Matrix.matrixFrobNorm_neg, ← hσ]
    exact Matrix.matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue Z1 hpos_rk
  have hterm2 :
      Matrix.matrixFrobNorm
          (Matrix.lowRankTangentProj Z1 (W0 - zTrueSix) -
            Matrix.lowRankTangentProj zTrueSix (W0 - zTrueSix)) ≤
        (2 * Matrix.matrixFrobNorm (Z1 - zTrueSix) / Real.sqrt 2) *
          Matrix.matrixFrobNorm (W0 - zTrueSix) := by
    rw [← hσ]
    exact matrixFrobNorm_lowRankTangentProj_sub_le (hZ1_rk.trans hZ_rk.symm) (W0 - zTrueSix)
  have hrem_le : Matrix.matrixFrobNorm (Z1 - zTrueSix - E_T) ≤ 32 / 10 ^ 12 := by
    have hsqrt2_gt : (1 : ℝ) ≤ Real.sqrt 2 := by
      have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
      rwa [Real.sqrt_one] at h
    have hZ1_nn : 0 ≤ Matrix.matrixFrobNorm (Z1 - zTrueSix) := Matrix.matrixFrobNorm_nonneg _
    have hW0_nn : 0 ≤ Matrix.matrixFrobNorm (W0 - zTrueSix) := Matrix.matrixFrobNorm_nonneg _
    have hZ1_num : Matrix.matrixFrobNorm (Z1 - zTrueSix) ≤ 4 / 10 ^ 6 := by linarith
    have ht1_num : Matrix.matrixFrobNorm (Z1 - zTrueSix) ^ 2 / Real.sqrt 2 ≤ 16 / 10 ^ 12 := by
      calc Matrix.matrixFrobNorm (Z1 - zTrueSix) ^ 2 / Real.sqrt 2
          ≤ Matrix.matrixFrobNorm (Z1 - zTrueSix) ^ 2 / 1 := by gcongr
        _ ≤ (4 / 10 ^ 6) ^ 2 / 1 := by gcongr
        _ = 16 / 10 ^ 12 := by norm_num
    have hprod_nn :
        0 ≤ 2 * Matrix.matrixFrobNorm (Z1 - zTrueSix) * Matrix.matrixFrobNorm (W0 - zTrueSix) :=
      mul_nonneg (mul_nonneg zero_le_two hZ1_nn) hW0_nn
    have ht2_num :
        (2 * Matrix.matrixFrobNorm (Z1 - zTrueSix) / Real.sqrt 2) *
            Matrix.matrixFrobNorm (W0 - zTrueSix) ≤
          16 / 10 ^ 12 := by
      calc (2 * Matrix.matrixFrobNorm (Z1 - zTrueSix) / Real.sqrt 2) *
              Matrix.matrixFrobNorm (W0 - zTrueSix)
          = (2 * Matrix.matrixFrobNorm (Z1 - zTrueSix) *
              Matrix.matrixFrobNorm (W0 - zTrueSix)) / Real.sqrt 2 := div_mul_eq_mul_div _ _ _
        _ ≤ (2 * Matrix.matrixFrobNorm (Z1 - zTrueSix) *
              Matrix.matrixFrobNorm (W0 - zTrueSix)) / 1 :=
            div_le_div_of_nonneg_left hprod_nn zero_lt_one hsqrt2_gt
        _ ≤ (2 * (4 / 10 ^ 6) * (2 / 10 ^ 6)) / 1 := by gcongr
        _ = 16 / 10 ^ 12 := by norm_num
    calc Matrix.matrixFrobNorm (Z1 - zTrueSix - E_T)
        ≤ Matrix.matrixFrobNorm (-(zTrueSix - Matrix.lowRankTangentProj Z1 zTrueSix)) +
            Matrix.matrixFrobNorm
              (Matrix.lowRankTangentProj Z1 (W0 - zTrueSix) -
                Matrix.lowRankTangentProj zTrueSix (W0 - zTrueSix)) := by
          rw [hdecomp]; exact Matrix.matrixFrobNorm_add_le _ _
      _ ≤ 16 / 10 ^ 12 + 16 / 10 ^ 12 := add_le_add (hterm1.trans ht1_num) (hterm2.trans ht2_num)
      _ = 32 / 10 ^ 12 := by norm_num
  have hentry_rem : ‖(Z1 - zTrueSix - E_T) 0 0‖ ≤ Matrix.matrixFrobNorm (Z1 - zTrueSix - E_T) := by
    refine (sq_le_sq₀ (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
    rw [Matrix.matrixFrobNorm_sq]
    have hrow : ‖(Z1 - zTrueSix - E_T) 0 0‖ ^ 2 ≤
        ∑ q : Fin 4, ‖(Z1 - zTrueSix - E_T) 0 q‖ ^ 2 :=
      Finset.single_le_sum (f := fun q : Fin 4 ↦ ‖(Z1 - zTrueSix - E_T) 0 q‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    exact hrow.trans
      (Finset.single_le_sum
        (f := fun i : Fin (1 * 3) ↦ ∑ q : Fin 4, ‖(Z1 - zTrueSix - E_T) i q‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ 0))
  have hZ1_00_ne : (Z1 - zTrueSix) 0 0 ≠ 0 := by
    intro h00
    have hET00 : E_T 0 0 = -((Z1 - zTrueSix - E_T) 0 0) := by
      have : (Z1 - zTrueSix - E_T) 0 0 = -E_T 0 0 := by
        rw [Matrix.sub_apply, h00, zero_sub]
      rw [this, neg_neg]
    have hge := norm_tangentTerm_zero_zero_ge
    change (9 / 10 ^ 10 : ℝ) ≤ ‖E_T 0 0‖ at hge
    rw [hET00, norm_neg] at hge
    linarith [hentry_rem.trans hrem_le]
  intro hX1
  rw [vhlFihtStepX_def, hZ1_step] at hX1
  have hS0 : (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun p ↦ p.1.1 + p.2.1 = 0) =
      {(0, 0)} := by decide
  have hZ1_00 : Z1 0 0 = 1 := by
    have h00 := congrFun (congrFun hX1 0) 0
    rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply, Fin.val_zero, hS0,
      Finset.card_singleton, Finset.sum_singleton, xTrueSix_values.1] at h00
    change ((1 : ℕ) : ℂ)⁻¹ * Z1 0 0 = 1 at h00
    norm_num at h00
    exact h00
  have hZt_00 : zTrueSix 0 0 = 1 := by rw [zTrueSix_eq]; rfl
  exact hZ1_00_ne (by rw [Matrix.sub_apply, hZ1_00, hZt_00, sub_self])

/-- **Basin-compliant rank-`2` counterexample to the right-hand side `‖X^0 - X^♮‖_F` in
Theorem 3.1**:
on `s = 1`, `n = 6`, `n₁ = 3`, `n₂ = 4`, `r = 2`, the two-spike point-source signal `X_true`,
isotropic unit sensing `B` (`μ₀ = 1`), and rank-`2` iterate `Z0` satisfy all deterministic standing
and local hypotheses of Section 5 — non-zero amplitudes, unit-norm PSFs, distinct frequencies,
`Z_true.rank = 2`, `IsHankelIncoherent` (`μ₁ = 3`), entrywise sensing bound `≤ 1`, exact Local RIP
for every `ε > 0`, `Z0.rank = 2`, and Section 5's local basin bound Eq. (5.2) for every
`ε ∈ [4 / 37, 1]` (including both `ε = 4 / 37` and `ε = 1 / 6`) — together with
`X0 = hankelPseudoinv 1 6 3 4 hn Z0 = X_true` (`‖X0 - X_true‖_F = 0`), while one VHL-FIHT step
produces `X1 ≠ X_true` with `(1 / 2) ^ 1 * ‖X0 - X_true‖_F < ‖X1 - X_true‖_F`. -/
theorem erratum_thm31_rhs_counterexample :
    let hn : 3 + 4 = 6 + 1 := rfl
    let d_amp : Fin 2 → ℂ := fun _ ↦ 1 / 2
    let h_psf : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let τ_freq : Fin 2 → ℝ := ![0, 1 / 2]
    let X_true : Matrix (Fin 1) (Fin 6) ℂ := groundTruthSignal 1 6 2 d_amp h_psf τ_freq
    let B : Fin 6 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let Z_true : Matrix (Fin (1 * 3)) (Fin 4) ℂ := hankelLift 1 6 3 4 hn X_true
    let Z0 : Matrix (Fin (1 * 3)) (Fin 4) ℂ :=
      Matrix.of
        ![![1, 1 / 500, 1, 0],
          ![-1 / 500, 499 / 500, -501 / 250000, 499 / 500],
          ![501 / 500, 501 / 250000, 501 / 500, 0]]
    let X0 : Matrix (Fin 1) (Fin 6) ℂ := hankelPseudoinv 1 6 3 4 hn Z0
    let X1 : Matrix (Fin 1) (Fin 6) ℂ := vhlFihtStepX 1 6 3 4 hn B (sensingOp B X_true) 2 Z0
    ((∀ k, d_amp k ≠ 0) ∧ (∀ k, ‖h_psf k‖ = 1) ∧ Function.Injective τ_freq) ∧
      Z_true.rank = 2 ∧
      IsHankelIncoherent 1 6 3 4 2 hn X_true 3 ∧
      (∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ (1 : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ H,
        Matrix.matrixFrobNorm (tangentSensingDeviation 1 6 3 4 hn B Z_true H) ≤
          ε * Matrix.matrixFrobNorm H) ∧
      Z0.rank = 2 ∧
      (∀ ε : ℝ, 4 / 37 ≤ ε → ε ≤ 1 →
        Matrix.matrixFrobNorm (Z0 - Z_true) ≤
          Z_true.minPosSingularValue * ε /
            (16 * Real.sqrt ((1 + ε) * ((1 : ℝ) * (1 : ℕ))))) ∧
      X0 = X_true ∧
      Matrix.matrixFrobNorm (X0 - X_true) = 0 ∧
      X1 ≠ X_true ∧
      (1 / 2 : ℝ) ^ 1 * Matrix.matrixFrobNorm (X0 - X_true) <
        Matrix.matrixFrobNorm (X1 - X_true) := by
  dsimp only
  change ((∀ k, dAmpSix k ≠ 0) ∧ (∀ k, ‖hPsfSix k‖ = 1) ∧ Function.Injective tauSix) ∧
    zTrueSix.rank = 2 ∧
    IsHankelIncoherent 1 6 3 4 2 hnSix xTrueSix 3 ∧
    (∀ j ℓ, ‖(bSix j).ofLp ℓ‖ ^ 2 ≤ (1 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ H,
      Matrix.matrixFrobNorm (tangentSensingDeviation 1 6 3 4 hnSix bSix zTrueSix H) ≤
        ε * Matrix.matrixFrobNorm H) ∧
    z0Six.rank = 2 ∧
    (∀ ε : ℝ, 4 / 37 ≤ ε → ε ≤ 1 →
      Matrix.matrixFrobNorm (z0Six - zTrueSix) ≤
        zTrueSix.minPosSingularValue * ε /
          (16 * Real.sqrt ((1 + ε) * ((1 : ℝ) * (1 : ℕ))))) ∧
    hankelPseudoinv 1 6 3 4 hnSix z0Six = xTrueSix ∧
    Matrix.matrixFrobNorm (hankelPseudoinv 1 6 3 4 hnSix z0Six - xTrueSix) = 0 ∧
    vhlFihtStepX 1 6 3 4 hnSix bSix (sensingOp bSix xTrueSix) 2 z0Six ≠ xTrueSix ∧
    (1 / 2 : ℝ) ^ 1 * Matrix.matrixFrobNorm (hankelPseudoinv 1 6 3 4 hnSix z0Six - xTrueSix) <
      Matrix.matrixFrobNorm
        (vhlFihtStepX 1 6 3 4 hnSix bSix (sensingOp bSix xTrueSix) 2 z0Six - xTrueSix)
  have hd : ∀ k : Fin 2, dAmpSix k ≠ 0 := fun _ ↦ by norm_num [dAmpSix]
  have hh : ∀ k : Fin 2, ‖hPsfSix k‖ = 1 := fun _ ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [hPsfSix]
  have hτ : Function.Injective tauSix := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [tauSix] at hij
    · norm_num [tauSix] at hij
    · rfl
  have hB : ∀ (j : Fin 6) (ℓ : Fin 1), ‖(bSix j).ofLp ℓ‖ ^ 2 ≤ (1 : ℝ) := fun _ _ ↦ by
    simp [bSix]
  have hrip : ∀ ε : ℝ, 0 < ε → ∀ H,
      Matrix.matrixFrobNorm (tangentSensingDeviation 1 6 3 4 hnSix bSix zTrueSix H) ≤
        ε * Matrix.matrixFrobNorm H := by
    intro ε hε H
    rw [tangentSensingDeviation_bSix, Matrix.matrixFrobNorm_zero]
    exact mul_nonneg hε.le (Matrix.matrixFrobNorm_nonneg H)
  have hX0 : hankelPseudoinv 1 6 3 4 hnSix z0Six = xTrueSix := hankelPseudoinv_z0Six
  have hX0_frob : Matrix.matrixFrobNorm (hankelPseudoinv 1 6 3 4 hnSix z0Six - xTrueSix) = 0 := by
    rw [hX0, sub_self, Matrix.matrixFrobNorm_zero]
  have hX1_ne : vhlFihtStepX 1 6 3 4 hnSix bSix (sensingOp bSix xTrueSix) 2 z0Six ≠ xTrueSix :=
    vhlFihtStepX_z0Six_ne_xTrueSix
  have hX1_pos :
      0 < Matrix.matrixFrobNorm
        (vhlFihtStepX 1 6 3 4 hnSix bSix (sensingOp bSix xTrueSix) 2 z0Six - xTrueSix) :=
    lt_of_le_of_ne (Matrix.matrixFrobNorm_nonneg _)
      (Ne.symm (mt Matrix.matrixFrobNorm_eq_zero_iff.mp (sub_ne_zero.mpr hX1_ne)))
  exact ⟨⟨hd, hh, hτ⟩, rank_eq_of_isCompactSVD isCompactSVD_zTrueSix, isHankelIncoherent_xTrueSix,
    hB, hrip, rank_z0Six, z0Six_in_basin, hX0, hX0_frob, hX1_ne, by rw [hX0_frob]; linarith⟩

end DiscrepancyA

/-! ### 3. Discrepancy B: Spectral Initialization Hankel-Lift Rank Increase and Norm Gap -/

section DiscrepancyB

private theorem hnFour : 2 + 3 = 4 + 1 := rfl

private def xTrueFour : Matrix (Fin 1) (Fin 4) ℂ :=
  groundTruthSignal 1 4 1 (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))) (fun _ ↦ 0)

private def bFour : Fin 4 → EuclideanSpace ℂ (Fin 1) :=
  ![WithLp.toLp 2 (fun _ ↦ (⟨1 / 5, 3 / 5⟩ : ℂ)),
    WithLp.toLp 2 (fun _ ↦ (⟨2 / 5, 6 / 5⟩ : ℂ)),
    WithLp.toLp 2 (fun _ ↦ (⟨2 / 5, 6 / 5⟩ : ℂ)),
    WithLp.toLp 2 (fun _ ↦ (⟨1 / 5, 3 / 5⟩ : ℂ))]

private def mInitFour : Matrix (Fin (1 * 2)) (Fin 3) ℂ :=
  Matrix.of ![![(2 / 5 : ℂ), 8 / 5, 8 / 5], ![8 / 5, 8 / 5, 2 / 5]]

private def z0InitFour : Matrix (Fin (1 * 2)) (Fin 3) ℂ :=
  Matrix.of ![![(1 : ℂ), 8 / 5, 1], ![1, 8 / 5, 1]]

private lemma hankelLift_sensingAdjoint_bFour :
    hankelLift 1 4 2 3 hnFour (sensingAdjoint bFour (sensingOp bFour xTrueFour)) = mInitFour := by
  have hx (j : Fin 4) : xTrueFour 0 j = 1 := by
    simp [xTrueFour, groundTruthSignal_apply, steeringVec_apply]
  have hs :
      sensingAdjoint bFour (sensingOp bFour xTrueFour) =
        Matrix.of ![![(2 / 5 : ℂ), 8 / 5, 8 / 5, 2 / 5]] := by
    ext ℓ j
    fin_cases ℓ
    fin_cases j <;>
      · simp only [sensingAdjoint_apply, sensingOp_apply, Fin.sum_univ_one, hx, mul_one, bFour,
          Matrix.of_apply]
        apply Complex.ext <;> norm_num
  rw [hs]
  apply matrix_ext_two_three <;> rfl

private lemma rank_z0InitFour : z0InitFour.rank = 1 := by
  refine rank_eq_one_of_outer_prod z0InitFour (Matrix.of ![![1], ![1]])
    (Matrix.of ![![(1 : ℂ), 8 / 5, 1]]) ?_ ?_
  · apply matrix_ext_two_three <;> simp [z0InitFour, Matrix.mul_apply]
  · intro h0
    have h00 := congrArg (fun M : Matrix (Fin (1 * 2)) (Fin 3) ℂ ↦ M 0 0) h0
    norm_num [z0InitFour] at h00

private lemma vhlFihtInitZ_bFour_eq :
    vhlFihtInitZ 1 4 2 3 hnFour bFour (sensingOp bFour xTrueFour) 1 = z0InitFour := by
  rw [vhlFihtInitZ_def, hankelLift_sensingAdjoint_bFour]
  set Y := Matrix.bestRankApprox 1 mInitFour
  set P := Matrix.colProj Y
  set Q := Matrix.rowProj Y
  have hY_rk : Y.rank ≤ 1 := Matrix.rank_bestRankApprox_le 1 mInitFour
  have hPM : P * mInitFour = Y := colProj_bestRankApprox_mul 1 mInitFour
  have hMQ : mInitFour * Q = Y := mul_rowProj_bestRankApprox 1 mInitFour
  have hopt_sq : Matrix.matrixFrobNorm (z0InitFour - mInitFour) ^ 2 = 36 / 25 := by
    rw [Matrix.matrixFrobNorm_sq, sum_fin_one_two, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [z0InitFour, mInitFour]
  have hY_le : Matrix.matrixFrobNorm (Y - mInitFour) ^ 2 ≤ 36 / 25 := by
    calc Matrix.matrixFrobNorm (Y - mInitFour) ^ 2
        ≤ Matrix.matrixFrobNorm (z0InitFour - mInitFour) ^ 2 :=
          pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
            (Matrix.matrixFrobNorm_bestRankApprox_sub_le mInitFour rank_z0InitFour.le) 2
      _ = 36 / 25 := hopt_sq
  let G : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℂ := mInitFour * mInitFourᴴ
  have hG_eq : G = Matrix.of ![![(132 / 25 : ℂ), 96 / 25], ![96 / 25, 132 / 25]] := by
    dsimp only [G]
    apply matrix_ext_one_two_two <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three];
       simp only [mInitFour, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_ofNat];
       norm_num)
  have hPG_herm : (P * G)ᴴ = P * G := by
    have hPG : P * G = Y * Yᴴ := by
      calc P * G = (P * mInitFour) * mInitFourᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = Y * mInitFourᴴ := by rw [hPM]
        _ = (Y * Q) * mInitFourᴴ := by rw [Matrix.mul_rowProj_self_matrix Y]
        _ = Y * (mInitFour * Q)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_rowProj, Matrix.mul_assoc]
        _ = Y * Yᴴ := by rw [hMQ]
    rw [hPG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcomm : P * G = G * P := by
    have hGH : Gᴴ = G := by simp [G, Matrix.conjTranspose_mul]
    calc P * G = (P * G)ᴴ := hPG_herm.symm
      _ = Gᴴ * Pᴴ := Matrix.conjTranspose_mul P G
      _ = G * P := by rw [hGH, Matrix.conjTranspose_colProj]
  have hP01 : P 0 1 = P 1 0 := by
    have h00 := congrFun (congrFun hcomm 0) 0
    rw [Matrix.mul_apply, sum_fin_one_two, Matrix.mul_apply, sum_fin_one_two, hG_eq] at h00
    change P 0 0 * (132 / 25 : ℂ) + P 0 1 * (96 / 25 : ℂ) =
      (132 / 25 : ℂ) * P 0 0 + (96 / 25 : ℂ) * P 1 0 at h00
    linear_combination (25 / 96 : ℂ) * h00
  have hP11 : P 1 1 = P 0 0 := by
    have h01 := congrFun (congrFun hcomm 0) 1
    rw [Matrix.mul_apply, sum_fin_one_two, Matrix.mul_apply, sum_fin_one_two, hG_eq] at h01
    change P 0 0 * (96 / 25 : ℂ) + P 0 1 * (132 / 25 : ℂ) =
      (132 / 25 : ℂ) * P 0 1 + (96 / 25 : ℂ) * P 1 1 at h01
    linear_combination -(25 / 96 : ℂ) * h01
  have hP2 : P * P = P := Matrix.colProj_mul_self Y
  have hPP00 : P 0 0 * P 0 0 + P 0 1 * P 0 1 = P 0 0 := by
    have h := congrFun (congrFun hP2 0) 0
    rw [Matrix.mul_apply, sum_fin_one_two, ← hP01] at h
    exact h
  have hPP01 : 2 * P 0 0 * P 0 1 = P 0 1 := by
    have h := congrFun (congrFun hP2 0) 1
    rw [Matrix.mul_apply, sum_fin_one_two, hP11] at h
    linear_combination h
  have hplus : (P 0 0 + P 0 1) * (P 0 0 + P 0 1 - 1) = 0 := by
    linear_combination hPP00 + hPP01
  have hminus : (P 0 0 - P 0 1) * (P 0 0 - P 0 1 - 1) = 0 := by
    linear_combination hPP00 - hPP01
  rcases mul_eq_zero.mp hplus with hp0 | hp1 <;> rcases mul_eq_zero.mp hminus with hm0 | hm1
  · have hc0 : P 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * hp0 + (1 / 2 : ℂ) * hm0
    have hd0 : P 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * hp0 - (1 / 2 : ℂ) * hm0
    have hP0 : P = 0 :=
      matrix_ext_one_two_two hc0 hd0 (by rw [← hP01, hd0]; rfl) (by rw [hP11, hc0]; rfl)
    have hY0 : Y = 0 := by rw [← hPM, hP0, Matrix.zero_mul]
    rw [hY0, zero_sub, Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_sq, sum_fin_one_two,
      Fin.sum_univ_three, Fin.sum_univ_three] at hY_le
    norm_num [mInitFour] at hY_le
  · have hc : P 0 0 = 1 / 2 := by
      linear_combination (1 / 2 : ℂ) * hp0 + (1 / 2 : ℂ) * sub_eq_zero.mp hm1
    have hd : P 0 1 = -1 / 2 := by
      linear_combination (1 / 2 : ℂ) * hp0 - (1 / 2 : ℂ) * sub_eq_zero.mp hm1
    have hP_neg : P = Matrix.of ![![(1 / 2 : ℂ), -1 / 2], ![-1 / 2, 1 / 2]] :=
      matrix_ext_one_two_two hc hd (by rw [← hP01, hd]; rfl) (by rw [hP11, hc]; rfl)
    have hY_neg : Y = Matrix.of ![![(-3 / 5 : ℂ), 0, 3 / 5], ![3 / 5, 0, -3 / 5]] := by
      rw [← hPM, hP_neg]
      apply matrix_ext_two_three <;>
        (rw [Matrix.mul_apply, sum_fin_one_two]; simp [mInitFour]; norm_num)
    rw [hY_neg, Matrix.matrixFrobNorm_sq, sum_fin_one_two, Fin.sum_univ_three,
      Fin.sum_univ_three] at hY_le
    norm_num [mInitFour] at hY_le
  · have hc : P 0 0 = 1 / 2 := by
      linear_combination (1 / 2 : ℂ) * sub_eq_zero.mp hp1 + (1 / 2 : ℂ) * hm0
    have hd : P 0 1 = 1 / 2 := by
      linear_combination (1 / 2 : ℂ) * sub_eq_zero.mp hp1 - (1 / 2 : ℂ) * hm0
    have hP_pos : P = Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]] :=
      matrix_ext_one_two_two hc hd (by rw [← hP01, hd]; rfl) (by rw [hP11, hc]; rfl)
    rw [← hPM, hP_pos]
    apply matrix_ext_two_three <;>
      (rw [Matrix.mul_apply, sum_fin_one_two]; simp [mInitFour, z0InitFour]; norm_num)
  · have hc1 : P 0 0 = 1 := by
      linear_combination (1 / 2 : ℂ) * sub_eq_zero.mp hp1 + (1 / 2 : ℂ) * sub_eq_zero.mp hm1
    have hd0 : P 0 1 = 0 := by
      linear_combination (1 / 2 : ℂ) * sub_eq_zero.mp hp1 - (1 / 2 : ℂ) * sub_eq_zero.mp hm1
    have hP1 : P = 1 :=
      matrix_ext_one_two_two hc1 hd0 (by rw [← hP01, hd0]; rfl) (by rw [hP11, hc1]; rfl)
    have hYM : Y = mInitFour := by rw [← hPM, hP1, Matrix.one_mul]
    rw [hYM] at hY_rk
    let S : Matrix (Fin 2) (Fin 2) ℂ := mInitFour.submatrix ![0, 1] ![0, 1]
    have hS_rk : S.rank ≤ 1 := (Matrix.rank_submatrix_le mInitFour ![0, 1] ![0, 1]).trans hY_rk
    have hS_det : S.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp only [S, Matrix.submatrix_apply, mInitFour]; norm_num
    have hS2 : S.rank = 2 := by
      simpa using Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).mpr hS_det.isUnit)
    omega

private lemma bFour_sq_le : ∀ (j : Fin 4) (ℓ : Fin 1), ‖(bFour j).ofLp ℓ‖ ^ 2 ≤ (8 / 5 : ℝ) := by
  intro j ℓ; fin_cases ℓ; fin_cases j <;>
    · rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [bFour]

private lemma bFour_avg_sq : (1 / 4 : ℝ) * ∑ j : Fin 4, ‖bFour j‖ ^ 2 = 1 := by
  have hnorm (j : Fin 4) : ‖bFour j‖ ^ 2 = ‖(bFour j).ofLp 0‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  rw [Fin.sum_univ_four, hnorm 0, hnorm 1, hnorm 2, hnorm 3]
  simp only [Complex.sq_norm, Complex.normSq_apply, bFour, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

private lemma matrix_ext_one_four {A B : Matrix (Fin 1) (Fin 4) ℂ}
    (h0 : A 0 0 = B 0 0) (h1 : A 0 1 = B 0 1) (h2 : A 0 2 = B 0 2) (h3 : A 0 3 = B 0 3) :
    A = B := by
  ext ℓ j; fin_cases ℓ; fin_cases j <;> assumption

private lemma hankelPseudoinv_four_eq (Z : Matrix (Fin (1 * 2)) (Fin 3) ℂ) :
    hankelPseudoinv 1 4 2 3 hnFour Z =
      Matrix.of
        ![![Z 0 0, ((2 : ℂ)⁻¹) * (Z 0 1 + Z 1 0), ((2 : ℂ)⁻¹) * (Z 0 2 + Z 1 1), Z 1 2]] := by
  have hS0 : (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun p ↦ p.1.1 + p.2.1 = 0) =
      {(0, 0)} := by decide
  have hS1 : (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun p ↦ p.1.1 + p.2.1 = 1) =
      {(0, 1), (1, 0)} := by decide
  have hS2 : (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun p ↦ p.1.1 + p.2.1 = 2) =
      {(0, 2), (1, 1)} := by decide
  have hS3 : (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun p ↦ p.1.1 + p.2.1 = 3) =
      {(1, 2)} := by decide
  apply matrix_ext_one_four
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply, Fin.val_zero, hS0,
      Finset.card_singleton, Finset.sum_singleton]; simp; rfl
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply, Fin.val_one, hS1,
      Finset.card_pair (by decide), Finset.sum_pair (by decide)]; simp [blockRow_apply]; rfl
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply, Fin.val_two, hS2,
      Finset.card_pair (by decide), Finset.sum_pair (by decide)]; simp [blockRow_apply]; rfl
  · rw [hankelPseudoinv_apply, hankelWeight_def, hankelAdjoint_apply,
      show (3 : Fin 4).1 = 3 from rfl, hS3, Finset.card_singleton, Finset.sum_singleton]; simp; rfl

/-- **Counterexample showing `H(X^0)` for `X^0 = vhlFihtInitX` need not equal `Z^0 = vhlFihtInitZ`
or have rank `≤ r`**:
for `s = 1`, `n = 4`, `n₁ = 2`, `n₂ = 3`, `r = 1` with unit ground-truth signal `X_true` and
Gaussian-rational sensing `B` (`(1 / 4) * ∑ j, ‖B j‖ ^ 2 = 1`), the spectral initialization
`Z0 = vhlFihtInitZ 1 4 2 3 hn B (sensingOp B X_true) 1` has `Z0.rank = 1`, whereas
`X0 = vhlFihtInitX 1 4 2 3 hn B (sensingOp B X_true) 1` satisfies `hankelLift 1 4 2 3 hn X0 ≠ Z0`
and `1 < (hankelLift 1 4 2 3 hn X0).rank`. -/
theorem erratum_lemma52_hankel_proj_rank_gt :
    let hn : 2 + 3 = 4 + 1 := rfl
    let X_true : Matrix (Fin 1) (Fin 4) ℂ :=
      groundTruthSignal 1 4 1 (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))) (fun _ ↦ 0)
    let B : Fin 4 → EuclideanSpace ℂ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (⟨1 / 5, 3 / 5⟩ : ℂ)),
        WithLp.toLp 2 (fun _ ↦ (⟨2 / 5, 6 / 5⟩ : ℂ)),
        WithLp.toLp 2 (fun _ ↦ (⟨2 / 5, 6 / 5⟩ : ℂ)),
        WithLp.toLp 2 (fun _ ↦ (⟨1 / 5, 3 / 5⟩ : ℂ))]
    let Z0 : Matrix (Fin (1 * 2)) (Fin 3) ℂ :=
      vhlFihtInitZ 1 4 2 3 hn B (sensingOp B X_true) 1
    let X0 : Matrix (Fin 1) (Fin 4) ℂ :=
      vhlFihtInitX 1 4 2 3 hn B (sensingOp B X_true) 1
    (∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ (8 / 5 : ℝ)) ∧
      ((1 / 4 : ℝ) * ∑ j : Fin 4, ‖B j‖ ^ 2 = 1) ∧
      Z0 = Matrix.of ![![(1 : ℂ), 8 / 5, 1], ![1, 8 / 5, 1]] ∧ Z0.rank = 1 ∧
      hankelLift 1 4 2 3 hn X0 ≠ Z0 ∧ 1 < (hankelLift 1 4 2 3 hn X0).rank := by
  dsimp only
  change (∀ j ℓ, ‖(bFour j).ofLp ℓ‖ ^ 2 ≤ (8 / 5 : ℝ)) ∧
    ((1 / 4 : ℝ) * ∑ j : Fin 4, ‖bFour j‖ ^ 2 = 1) ∧
    vhlFihtInitZ 1 4 2 3 hnFour bFour (sensingOp bFour xTrueFour) 1 = z0InitFour ∧
    (vhlFihtInitZ 1 4 2 3 hnFour bFour (sensingOp bFour xTrueFour) 1).rank = 1 ∧
    hankelLift 1 4 2 3 hnFour (vhlFihtInitX 1 4 2 3 hnFour bFour (sensingOp bFour xTrueFour) 1) ≠
      vhlFihtInitZ 1 4 2 3 hnFour bFour (sensingOp bFour xTrueFour) 1 ∧
    1 < (hankelLift 1 4 2 3 hnFour
          (vhlFihtInitX 1 4 2 3 hnFour bFour (sensingOp bFour xTrueFour) 1)).rank
  rw [vhlFihtInitX_def, vhlFihtInitZ_bFour_eq]
  have hX0_eq :
      hankelPseudoinv 1 4 2 3 hnFour z0InitFour = Matrix.of ![![(1 : ℂ), 13 / 10, 13 / 10, 1]] := by
    rw [hankelPseudoinv_four_eq]; ext ℓ j; fin_cases ℓ; fin_cases j <;> norm_num [z0InitFour]
  have hHX0 :
      hankelLift 1 4 2 3 hnFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour) =
        Matrix.of ![![(1 : ℂ), 13 / 10, 13 / 10], ![13 / 10, 13 / 10, 1]] := by
    rw [hX0_eq]; apply matrix_ext_two_three <;> rfl
  have hne :
      hankelLift 1 4 2 3 hnFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour) ≠ z0InitFour := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin (1 * 2)) (Fin 3) ℂ ↦ M 0 1) heq
    rw [hHX0] at h01; norm_num [z0InitFour] at h01
  have hrk : 1 < (hankelLift 1 4 2 3 hnFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour)).rank := by
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      (hankelLift 1 4 2 3 hnFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour)).submatrix
        ![0, 1] ![0, 1]
    have hS_det : S.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp only [S, Matrix.submatrix_apply, hHX0]; norm_num
    have hS2 : S.rank = 2 := by
      simpa using Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).mpr hS_det.isUnit)
    have hle : S.rank ≤
        (hankelLift 1 4 2 3 hnFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour)).rank :=
      Matrix.rank_submatrix_le _ ![0, 1] ![0, 1]
    omega
  exact ⟨bFour_sq_le, bFour_avg_sq, rfl, rank_z0InitFour, hne, hrk⟩

/-- **Spectral-initialization counterexample to the right-hand side `‖X^0 - X^♮‖_F` in
Theorem 3.1**:
on `s = 1`, `n = 4`, `n₁ = 2`, `n₂ = 3`, `r = 1` with unit ground truth `X_true` and
empirical-isotropic sensing `B` (`(1 / 4) * ∑ j, ‖B j‖ ^ 2 = 1`, entrywise `≤ 8 / 5`), the
VHL-FIHT sequence initialized via `vhlFihtInitZ` / `vhlFihtInitX` (`Z0.rank = 1`,
`X0 = vhlFihtIterX ... 0`) already violates Theorem 3.1 Eq. (3.1)'s signal-domain bound at
`t = 1`: `‖X0 - X_true‖_F^2 = 9 / 50` and `‖X1 - X_true‖_F^2 = 1053 / 20000`, so
`(1 / 2) ^ 1 * ‖X0 - X_true‖_F < ‖X1 - X_true‖_F` (showing failure on actual spectral
initialization without Local RIP; contrast `erratum_thm31_rhs_counterexample`, which holds under
full deterministic Local RIP and Section 5's local basin Eq. (5.2)). -/
theorem erratum_thm31_spectral_init_rhs_counterexample :
    let hn : 2 + 3 = 4 + 1 := rfl
    let X_true : Matrix (Fin 1) (Fin 4) ℂ :=
      groundTruthSignal 1 4 1 (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))) (fun _ ↦ 0)
    let b0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (⟨1 / 5, 3 / 5⟩ : ℂ))
    let b1 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (⟨2 / 5, 6 / 5⟩ : ℂ))
    let B : Fin 4 → EuclideanSpace ℂ (Fin 1) := ![b0, b1, b1, b0]
    let y : EuclideanSpace ℂ (Fin 4) := sensingOp B X_true
    let X0 : Matrix (Fin 1) (Fin 4) ℂ := vhlFihtIterX 1 4 2 3 hn B y 1 0
    let X1 : Matrix (Fin 1) (Fin 4) ℂ := vhlFihtIterX 1 4 2 3 hn B y 1 1
    (∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ (8 / 5 : ℝ)) ∧ ((1 / 4 : ℝ) * ∑ j : Fin 4, ‖B j‖ ^ 2 = 1) ∧
      (vhlFihtIterZ 1 4 2 3 hn B y 1 0).rank = 1 ∧
      Matrix.matrixFrobNorm (X0 - X_true) ^ 2 = 9 / 50 ∧
      Matrix.matrixFrobNorm (X1 - X_true) ^ 2 = 1053 / 20000 ∧
      (1 / 2 : ℝ) ^ 1 * Matrix.matrixFrobNorm (X0 - X_true) <
        Matrix.matrixFrobNorm (X1 - X_true) := by
  dsimp only
  set y := sensingOp bFour xTrueFour
  change (∀ j ℓ, ‖(bFour j).ofLp ℓ‖ ^ 2 ≤ (8 / 5 : ℝ)) ∧
    ((1 / 4 : ℝ) * ∑ j : Fin 4, ‖bFour j‖ ^ 2 = 1) ∧
    (vhlFihtIterZ 1 4 2 3 hnFour bFour y 1 0).rank = 1 ∧
    Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 0 - xTrueFour) ^ 2 = 9 / 50 ∧
    Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 1 - xTrueFour) ^ 2 = 1053 / 20000 ∧
    (1 / 2 : ℝ) ^ 1 * Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 0 - xTrueFour) <
      Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 1 - xTrueFour)
  have hx (j : Fin 4) : xTrueFour 0 j = 1 := by
    simp [xTrueFour, groundTruthSignal_apply, steeringVec_apply]
  have hZ0 : vhlFihtIterZ 1 4 2 3 hnFour bFour y 1 0 = z0InitFour := by
    rw [vhlFihtIterZ_zero, vhlFihtInitZ_bFour_eq]
  have hX0p :
      hankelPseudoinv 1 4 2 3 hnFour z0InitFour = Matrix.of ![![(1 : ℂ), 13 / 10, 13 / 10, 1]] := by
    rw [hankelPseudoinv_four_eq]; ext ℓ j; fin_cases ℓ; fin_cases j <;> norm_num [z0InitFour]
  have hX0 :
      vhlFihtIterX 1 4 2 3 hnFour bFour y 1 0 = Matrix.of ![![(1 : ℂ), 13 / 10, 13 / 10, 1]] := by
    rw [vhlFihtIterX_zero, vhlFihtInitX_def, vhlFihtInitZ_bFour_eq, hX0p]
  have hX0_frob :
      Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 0 - xTrueFour) ^ 2 = 9 / 50 := by
    rw [hX0, Matrix.matrixFrobNorm_sq, Fin.sum_univ_one, Fin.sum_univ_four]
    simp only [Matrix.sub_apply, Matrix.of_apply, hx]
    norm_num [Complex.norm_def]
  have hGrad :
      hankelLift 1 4 2 3 hnFour
        (hankelPseudoinv 1 4 2 3 hnFour z0InitFour -
          sensingAdjoint bFour (sensingOp bFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour) - y)) =
        Matrix.of ![![(1 : ℂ), 41 / 50, 41 / 50], ![41 / 50, 41 / 50, 1]] := by
    have hdiff :
        hankelPseudoinv 1 4 2 3 hnFour z0InitFour -
          sensingAdjoint bFour (sensingOp bFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour) - y) =
          Matrix.of ![![(1 : ℂ), 41 / 50, 41 / 50, 1]] := by
      ext ℓ j; fin_cases ℓ; fin_cases j <;>
        · simp only [y, Matrix.sub_apply, sensingAdjoint_apply, PiLp.sub_apply, sensingOp_apply,
            Fin.sum_univ_one, hX0p, hx, bFour, Matrix.of_apply]
          apply Complex.ext <;> norm_num
    rw [hdiff]; apply matrix_ext_two_three <;> rfl
  have hP_col :
      Matrix.colProj z0InitFour = Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]] := by
    refine colProj_eq_of_isHermitian_mul
      (M := Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![0, 0], ![0, 0]]) ?_ ?_ ?_
    · apply matrix_ext_one_two_two <;> norm_num
    · apply matrix_ext_two_three <;>
        (rw [Matrix.mul_apply, sum_fin_one_two]; simp [z0InitFour]; norm_num)
    · apply matrix_ext_one_two_two <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [z0InitFour])
  have hQ_row :
      Matrix.rowProj z0InitFour =
        (114⁻¹ : ℂ) • Matrix.of ![![25, 40, 25], ![40, 64, 40], ![25, 40, 25]] := by
    change Matrix.colProj z0InitFourᴴ = _
    refine colProj_eq_of_isHermitian_mul
      (M := (114⁻¹ : ℂ) • Matrix.of ![![25, 40, 25], ![0, 0, 0]]) ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i q; fin_cases i <;> fin_cases q <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [z0InitFour]; norm_num)
    · (ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, sum_fin_one_two]; simp [z0InitFour])) <;> norm_num
  set W : Matrix (Fin (1 * 2)) (Fin 3) ℂ :=
    Matrix.lowRankTangentProj z0InitFour
      (hankelLift 1 4 2 3 hnFour
        (hankelPseudoinv 1 4 2 3 hnFour z0InitFour -
          sensingAdjoint bFour (sensingOp bFour (hankelPseudoinv 1 4 2 3 hnFour z0InitFour) - y)))
  have hW_eq :
      W = Matrix.of ![![(91 / 100 : ℂ), 41 / 50, 91 / 100], ![91 / 100, 41 / 50, 91 / 100]] := by
    dsimp only [W]; rw [Matrix.lowRankTangentProj_def, hGrad, hP_col, hQ_row]
    apply matrix_ext_two_three <;>
      (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply]; norm_num)
  have hW_rk : W.rank ≤ 1 := by
    have hfac :
        W = Matrix.of ![![(1 : ℂ)], ![1]] * Matrix.of ![![(91 / 100 : ℂ), 41 / 50, 91 / 100]] := by
      rw [hW_eq]; apply matrix_ext_two_three <;> simp [Matrix.mul_apply]
    rw [hfac]
    calc (Matrix.of ![![(1 : ℂ)], ![1]] * Matrix.of ![![(91 / 100 : ℂ), 41 / 50, 91 / 100]]).rank
        ≤ (Matrix.of ![![(91 / 100 : ℂ), 41 / 50, 91 / 100]]).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
      _ = 1 := Fintype.card_fin 1
  have hX1 :
      vhlFihtIterX 1 4 2 3 hnFour bFour y 1 1 =
        Matrix.of ![![(91 / 100 : ℂ), 173 / 200, 173 / 200, 91 / 100]] := by
    rw [vhlFihtIterX_succ, vhlFihtStepX_def, vhlFihtStepZ_def, hZ0]
    change hankelPseudoinv 1 4 2 3 hnFour (Matrix.bestRankApprox 1 W) = _
    rw [Matrix.bestRankApprox_eq_self_of_rank_le hW_rk, hW_eq, hankelPseudoinv_four_eq]
    ext ℓ j; fin_cases ℓ; fin_cases j <;> norm_num
  have hX1_frob :
      Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 1 - xTrueFour) ^ 2 =
        1053 / 20000 := by
    rw [hX1, Matrix.matrixFrobNorm_sq, Fin.sum_univ_one, Fin.sum_univ_four]
    simp only [Matrix.sub_apply, Matrix.of_apply, hx]; norm_num [Complex.norm_def]
  have hlt :
      (1 / 2 : ℝ) ^ 1 *
          Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 0 - xTrueFour) <
        Matrix.matrixFrobNorm (vhlFihtIterX 1 4 2 3 hnFour bFour y 1 1 - xTrueFour) := by
    refine (sq_lt_sq₀ (mul_nonneg (by positivity) (Matrix.matrixFrobNorm_nonneg _))
      (Matrix.matrixFrobNorm_nonneg _)).mp ?_
    rw [mul_pow, hX0_frob, hX1_frob]; norm_num
  exact ⟨bFour_sq_le, bFour_avg_sq, by rw [hZ0]; exact rank_z0InitFour, hX0_frob, hX1_frob, hlt⟩

/-- **Separation between spectral norm and Frobenius norm on rank-`1` matrices**:
for `A = diag(1, 0)` and `B_mat = diag(0, 1)`, both have rank `1`, while
`‖A - B_mat‖ = 1 < √2 = ‖A - B_mat‖_F`. -/
theorem erratum_lemma52_frob_exceeds_op :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, 0]]
    let B_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 0], ![0, 1]]
    A.rank = 1 ∧
      B_mat.rank = 1 ∧
      ‖A - B_mat‖ < Matrix.matrixFrobNorm (A - B_mat) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, 0]]
  let B_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 0], ![0, 1]]
  change A.rank = 1 ∧ B_mat.rank = 1 ∧ ‖A - B_mat‖ < Matrix.matrixFrobNorm (A - B_mat)
  have hA_rk : A.rank = 1 := by
    refine rank_eq_one_of_outer_prod A (Matrix.of ![![1], ![0]]) (Matrix.of ![![1, 0]]) ?_ ?_
    · apply matrix_ext_two_two <;> simp [A, Matrix.mul_apply]
    · intro h0
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
      norm_num [A] at h00
  have hB_rk : B_mat.rank = 1 := by
    refine rank_eq_one_of_outer_prod B_mat (Matrix.of ![![0], ![1]]) (Matrix.of ![![0, 1]]) ?_ ?_
    · apply matrix_ext_two_two <;> simp [B_mat, Matrix.mul_apply]
    · intro h0
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h0
      norm_num [B_mat] at h11
  have hdiag : A - B_mat = Matrix.diagonal ![(1 : ℂ), -1] := by
    apply matrix_ext_two_two <;> simp [A, B_mat]
  have hop : ‖A - B_mat‖ = 1 := by
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![(1 : ℂ), -1]) 0
  have hfrob : Matrix.matrixFrobNorm (A - B_mat) = Real.sqrt 2 := by
    rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [A, B_mat]
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨hA_rk, hB_rk, by rw [hop, hfrob]; exact hlt⟩

end DiscrepancyB

/-! ### 4. Discrepancy C: Contraction-Factor Threshold and Normalized Projector Identity -/

section DiscrepancyC

/-- **Contraction-factor threshold failure at `ε = 1 / 6` and repaired regime `ε ≤ 4 / 37`**:
at `ε = 1 / 6` and `μ₀ * s = 1`, the corrected contraction factor
`4 * ε + ((4 + 6 * √((1 + ε) * (μ₀ * s))) / (16 * √((1 + ε) * (μ₀ * s)))) * ε` exceeds
`2 / 3 > 1 / 2`, whereas for `0 < ε ≤ 4 / 37` and `1 ≤ μ₀ * s` it is at most
`(37 / 8) * ε ≤ 1 / 2`. -/
theorem erratum_sec5_contraction_threshold_at_one_sixth :
    (∀ μ₀ s : ℝ, μ₀ * s = 1 →
      let ε : ℝ := 1 / 6
      let c : ℝ :=
        4 * ε +
          ((4 + 6 * Real.sqrt ((1 + ε) * (μ₀ * s))) /
            (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))) * ε
      2 / 3 < c ∧ 1 / 2 < c) ∧
    (∀ ε μ₀ s : ℝ, 0 < ε → ε ≤ 4 / 37 → 1 ≤ μ₀ * s →
      let c : ℝ :=
        4 * ε +
          ((4 + 6 * Real.sqrt ((1 + ε) * (μ₀ * s))) /
            (16 * Real.sqrt ((1 + ε) * (μ₀ * s)))) * ε
      c ≤ (37 / 8) * ε ∧ (37 / 8) * ε ≤ 1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro μ₀ s hμs
    dsimp only
    set x : ℝ := Real.sqrt ((1 + (1 / 6 : ℝ)) * (μ₀ * s))
    have hx : 0 < x := by
      dsimp only [x]
      rw [hμs]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hterm : 0 < ((4 + 6 * x) / (16 * x)) * (1 / 6) := by positivity
    constructor <;> linarith
  · intro ε μ₀ s hε0 hε hμs
    dsimp only
    set x : ℝ := Real.sqrt ((1 + ε) * (μ₀ * s))
    have hprod : 1 ≤ (1 + ε) * (μ₀ * s) :=
      one_le_mul_of_one_le_of_one_le (by linarith) hμs
    have hx1 : 1 ≤ x := by
      simpa only [x, Real.sqrt_one] using Real.sqrt_le_sqrt hprod
    have hfrac : (4 + 6 * x) / (16 * x) ≤ 5 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hmul : ((4 + 6 * x) / (16 * x)) * ε ≤ (5 / 8) * ε :=
      mul_le_mul_of_nonneg_right hfrac hε0.le
    exact ⟨by linarith, by linarith⟩

/-- **Failure of `G G^*(Z^0) = Z^0` on the rank-`1` spectral initialization `vhlFihtInitZ`**:
on `Z0 = vhlFihtInitZ 1 4 2 3 hn B (sensingOp B X_true) 1` from
`erratum_lemma52_hankel_proj_rank_gt`, `Z0.rank = 1`, yet
`hankelNormLift 1 4 2 3 hn (hankelNormAdjoint 1 4 2 3 hn Z0) ≠ Z0`. -/
theorem erratum_sec5_hankelNormLift_proj_ne_self :
    let hn : 2 + 3 = 4 + 1 := rfl
    let X_true : Matrix (Fin 1) (Fin 4) ℂ :=
      groundTruthSignal 1 4 1 (fun _ ↦ 1) (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))) (fun _ ↦ 0)
    let B : Fin 4 → EuclideanSpace ℂ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (⟨1 / 5, 3 / 5⟩ : ℂ)),
        WithLp.toLp 2 (fun _ ↦ (⟨2 / 5, 6 / 5⟩ : ℂ)),
        WithLp.toLp 2 (fun _ ↦ (⟨2 / 5, 6 / 5⟩ : ℂ)),
        WithLp.toLp 2 (fun _ ↦ (⟨1 / 5, 3 / 5⟩ : ℂ))]
    let Z0 : Matrix (Fin (1 * 2)) (Fin 3) ℂ :=
      vhlFihtInitZ 1 4 2 3 hn B (sensingOp B X_true) 1
    Z0.rank = 1 ∧
      hankelNormLift 1 4 2 3 hn (hankelNormAdjoint 1 4 2 3 hn Z0) ≠ Z0 := by
  dsimp only
  rcases erratum_lemma52_hankel_proj_rank_gt with ⟨-, -, -, hrk, hne, -⟩
  refine ⟨hrk, ?_⟩
  rw [hankelNormLift_hankelNormAdjoint_eq]
  exact hne

end DiscrepancyC

end Papers.arxiv_2109_11414

end
