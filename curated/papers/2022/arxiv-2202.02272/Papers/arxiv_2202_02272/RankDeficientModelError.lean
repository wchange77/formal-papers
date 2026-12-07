module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Michael Ghil, "A multi-model
   ensemble Kalman filter for data assimilation and forecasting", arXiv:2202.02272 (v1),
   https://arxiv.org/abs/2202.02272, DOI: https://doi.org/10.1029/2022MS003123. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2202_02272.Defs
public import Papers.arxiv_2202_02272.ModelErrorEstimation

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists

/-!
# Rank-Deficient Model Error Least Squares and Two-Model Joint Witness

Section B.2 and joint intended-domain satisfiability for
`arXiv:2202.02272v1`:
1. **Rank-deficient observation Frobenius least-squares estimation**: basis expansion
   `basisModelError`, observation residual `innovationResidualMat`, vectorized design matrix
   `rankDeficientDesignMat`, Moore–Penrose least-squares estimator
   `rankDeficientLsqEst H Qbasis C = A.pinv *ᵥ Matrix.vec C`, unconditional normal equations,
   Pythagorean decomposition, global Frobenius optimality and minimum-norm uniqueness via
   `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, full-column-rank specialization
   `(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ Matrix.vec C)`, and a concrete rank-deficient exact-recovery witness.
2. **Intended-domain joint satisfiability**: a non-degenerate two-model system on `Fin 2` with
   distinct non-scalar positive-definite covariances, non-identity inter-model and observation
   operators, and a genuine multivariate Gaussian realization verifying multi-model assimilation,
   repaired model observation consistency, Desroziers' identity, and model error recovery
   simultaneously.

## Main declarations

* `Papers.arxiv_2202_02272.basisModelError`,
  `Papers.arxiv_2202_02272.innovationResidualMat`,
  `Papers.arxiv_2202_02272.rankDeficientDesignMat`,
  `Papers.arxiv_2202_02272.rankDeficientLsqEst`,
  `Papers.arxiv_2202_02272.rankDeficientDesignMat_normal_eq`,
  `Papers.arxiv_2202_02272.frobenius_norm_sq_sub_eq_dotProduct_rankDeficientDesignMat`,
  `Papers.arxiv_2202_02272.rankDeficientDesignMat_transpose_mul_apply`,
  `Papers.arxiv_2202_02272.frobenius_norm_sub_rankDeficientLsqEst_le`,
  `Papers.arxiv_2202_02272.existsUnique_rankDeficientLsqEst_min_norm`,
  `Papers.arxiv_2202_02272.frobenius_norm_sub_rankDeficientLsqEst_eq_iff`,
  `Papers.arxiv_2202_02272.exists_rankDeficientLsqEst_rankDeficient_min`,
  `Papers.arxiv_2202_02272.exists_joint_multimodel_desroziers_witness`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`, Section B.2,
  , , , lines 1067–1085).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02272

open Matrix MeasureTheory ProbabilityTheory WithLp

/-! ### 4. Rank-deficient observation Frobenius least-squares estimation -/

section RankDeficientLeastSquares

/-- Parametrized model error covariance $\hat{\mathbf{Q}}(\mathbf{q}) = \sum_p q_p \mathbf{Q}_p$
expanded in a fixed matrix basis. -/
def basisModelError {κ nx : Type*} [Fintype κ]
    (Qbasis : κ → Matrix nx nx ℝ) (q : κ → ℝ) : Matrix nx nx ℝ :=
  ∑ p : κ, q p • Qbasis p

/-- Unapplied definitional unfolding of `basisModelError`. -/
lemma basisModelError_def {κ nx : Type*} [Fintype κ] (Qbasis : κ → Matrix nx nx ℝ) :
    basisModelError Qbasis = fun q : κ → ℝ ↦ ∑ p : κ, q p • Qbasis p := by rfl

@[simp, grind =]
lemma basisModelError_apply {κ nx : Type*} [Fintype κ]
    (Qbasis : κ → Matrix nx nx ℝ) (q : κ → ℝ) (i j : nx) :
    basisModelError Qbasis q i j = (∑ p : κ, q p • Qbasis p) i j := by rfl

/-- Observation-space innovation covariance residual matrix
$\mathbf{C} = \mathbf{S} - \mathbf{R} - \mathbf{H}\mathbf{P}^{\mathrm{p}}\mathbf{H}^\top$. -/
def innovationResidualMat {nx ny : Type*} [Fintype nx]
    (innovCov R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (Pp : Matrix nx nx ℝ) : Matrix ny ny ℝ :=
  innovCov - R - H * Pp * Hᵀ

/-- Unapplied definitional unfolding of `innovationResidualMat`. -/
lemma innovationResidualMat_def {nx ny : Type*} [Fintype nx]
    (innovCov R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (Pp : Matrix nx nx ℝ) :
    innovationResidualMat innovCov R H Pp = innovCov - R - H * Pp * Hᵀ := by rfl

@[simp, grind =]
lemma innovationResidualMat_apply {nx ny : Type*} [Fintype nx]
    (innovCov R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (Pp : Matrix nx nx ℝ) (i j : ny) :
    innovationResidualMat innovCov R H Pp i j = (innovCov - R - H * Pp * Hᵀ) i j := by rfl

/-- Under `innovCov = H * (Pp + Q) * Hᵀ + R`, the residual `innovationResidualMat` isolates the
projected model error covariance `H * Q * Hᵀ`. -/
theorem innovationResidualMat_eq_conj {nx ny : Type*} [Fintype nx]
    {innovCov R : Matrix ny ny ℝ} {H : Matrix ny nx ℝ} {Pp Q : Matrix nx nx ℝ}
    (hInnov : innovCov = H * (Pp + Q) * Hᵀ + R) :
    innovationResidualMat innovCov R H Pp = H * Q * Hᵀ := by
  rw [innovationResidualMat_def, hInnov, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Vectorized least-squares design matrix $\mathbf{A}$ whose $p$-th column is
$\mathrm{vec}(\mathbf{H}\mathbf{Q}_p \mathbf{H}^\top)$. -/
def rankDeficientDesignMat {κ nx ny : Type*} [Fintype nx]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) : Matrix (ny × ny) κ ℝ :=
  Matrix.of fun ij p ↦ Matrix.vec (H * Qbasis p * Hᵀ) ij

/-- Unapplied definitional unfolding of `rankDeficientDesignMat`. -/
lemma rankDeficientDesignMat_def {κ nx ny : Type*} [Fintype nx]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) :
    rankDeficientDesignMat H Qbasis =
      Matrix.of fun ij p ↦ Matrix.vec (H * Qbasis p * Hᵀ) ij := by rfl

@[simp, grind =]
lemma rankDeficientDesignMat_apply {κ nx ny : Type*} [Fintype nx]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (ij : ny × ny) (p : κ) :
    rankDeficientDesignMat H Qbasis ij p = Matrix.vec (H * Qbasis p * Hᵀ) ij := by rfl

/-- Column `p` of `rankDeficientDesignMat H Qbasis` is `Matrix.vec (H * Qbasis p * Hᵀ)`. -/
@[simp]
theorem rankDeficientDesignMat_col {κ nx ny : Type*} [Fintype nx]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (p : κ) :
    (rankDeficientDesignMat H Qbasis).col p = Matrix.vec (H * Qbasis p * Hᵀ) := by
  ext ij
  rfl

/-- Linearity of observation-space conjugation across `basisModelError`. -/
theorem mul_basisModelError_mul_transpose {κ nx ny : Type*} [Fintype κ] [Fintype nx]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (q : κ → ℝ) :
    H * basisModelError Qbasis q * Hᵀ = ∑ p : κ, q p • (H * Qbasis p * Hᵀ) := by
  rw [basisModelError_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact vectorization identity converting the matrix residual
`C - ∑ p, q p • (H * Qbasis p * Hᵀ)` into the linear residual `vec C - A *ᵥ q`. -/
theorem vec_sub_sum_eq_sub_rankDeficientDesignMat_mulVec {κ nx ny : Type*}
    [Fintype κ] [Fintype nx] (C : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (Qbasis : κ → Matrix nx nx ℝ) (q : κ → ℝ) :
    Matrix.vec (C - ∑ p : κ, q p • (H * Qbasis p * Hᵀ)) =
      Matrix.vec C - rankDeficientDesignMat H Qbasis *ᵥ q := by
  rw [Matrix.vec_sub, Matrix.vec_sum]
  ext ij
  simp only [Pi.sub_apply, Finset.sum_apply, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, rankDeficientDesignMat_apply, mul_comm]

/-- Vectorization identity written directly in terms of `basisModelError`. -/
theorem vec_sub_basisModelError_eq {κ nx ny : Type*}
    [Fintype κ] [Fintype nx] (C : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (Qbasis : κ → Matrix nx nx ℝ) (q : κ → ℝ) :
    Matrix.vec (C - H * basisModelError Qbasis q * Hᵀ) =
      Matrix.vec C - rankDeficientDesignMat H Qbasis *ᵥ q := by
  rw [mul_basisModelError_mul_transpose, vec_sub_sum_eq_sub_rankDeficientDesignMat_mulVec]

/-- Gram matrix entry `(Aᵀ * A) p p'` expressed as the Frobenius trace inner product of
`H * Qbasis p * Hᵀ` and `H * Qbasis p' * Hᵀ`. -/
theorem rankDeficientDesignMat_transpose_mul_apply {κ nx ny : Type*}
    [Fintype nx] [Fintype ny] (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (p p' : κ) :
    ((rankDeficientDesignMat H Qbasis)ᵀ * rankDeficientDesignMat H Qbasis) p p' =
      ((H * Qbasis p * Hᵀ)ᵀ * (H * Qbasis p' * Hᵀ)).trace := by
  rw [← Matrix.vec_dotProduct_vec]
  simp [Matrix.mul_apply, dotProduct]

/-- Minimum-norm Moore–Penrose least-squares coefficient estimator
$\mathbf{q}^* = \mathbf{A}^\dagger \mathrm{vec}(\mathbf{C})$ for rank-deficient observation
model error estimation $\mathbf{A}\mathbf{q} \simeq \mathrm{vec}(\mathbf{C})$. -/
noncomputable def rankDeficientLsqEst {κ nx ny : Type*} [Fintype κ] [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (C : Matrix ny ny ℝ) : κ → ℝ :=
  (rankDeficientDesignMat H Qbasis).pinv *ᵥ Matrix.vec C

/-- Definitional unfolding of `rankDeficientLsqEst`. -/
lemma rankDeficientLsqEst_def {κ nx ny : Type*} [Fintype κ] [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (C : Matrix ny ny ℝ) :
    rankDeficientLsqEst H Qbasis C =
      (rankDeficientDesignMat H Qbasis).pinv *ᵥ Matrix.vec C := by rfl

@[simp, grind =]
lemma rankDeficientLsqEst_apply {κ nx ny : Type*} [Fintype κ] [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (C : Matrix ny ny ℝ) (p : κ) :
    rankDeficientLsqEst H Qbasis C p =
      ((rankDeficientDesignMat H Qbasis).pinv *ᵥ Matrix.vec C) p := by rfl

/-- Normal equations `(Aᵀ * A) *ᵥ rankDeficientLsqEst H Qbasis C = Aᵀ *ᵥ Matrix.vec C`, valid
unconditionally for any (including rank-deficient) `H` and `Qbasis`. -/
theorem rankDeficientDesignMat_normal_eq {κ nx ny : Type*} [Fintype κ] [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (C : Matrix ny ny ℝ) :
    ((rankDeficientDesignMat H Qbasis)ᵀ * rankDeficientDesignMat H Qbasis) *ᵥ
      rankDeficientLsqEst H Qbasis C =
        (rankDeficientDesignMat H Qbasis)ᵀ *ᵥ Matrix.vec C := by
  simpa only [rankDeficientLsqEst_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_self_mulVec_pinv (rankDeficientDesignMat H Qbasis) (Matrix.vec C)

/-- When the design matrix `A = rankDeficientDesignMat H Qbasis` has full column rank
(`Function.Injective A.mulVec`), `rankDeficientLsqEst` agrees with the normal-equation formula
`(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ Matrix.vec C)`. -/
theorem rankDeficientLsqEst_eq_inv_transpose_mul {κ nx ny : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype nx] [Fintype ny] {H : Matrix ny nx ℝ} {Qbasis : κ → Matrix nx nx ℝ}
    (hA : Function.Injective (rankDeficientDesignMat H Qbasis).mulVec) (C : Matrix ny ny ℝ) :
    rankDeficientLsqEst H Qbasis C =
      ((rankDeficientDesignMat H Qbasis)ᵀ * rankDeficientDesignMat H Qbasis)⁻¹ *ᵥ
        ((rankDeficientDesignMat H Qbasis)ᵀ *ᵥ Matrix.vec C) := by
  rw [rankDeficientLsqEst_def, Matrix.pinv_eq_of_mulVec_injective hA,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]

section RankDeficientFrobeniusNorm

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_vec_dotProduct_self {ny : Type*} [Fintype ny]
    (M : Matrix ny ny ℝ) :
    ‖M‖ ^ 2 = dotProduct (Matrix.vec M) (Matrix.vec M) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vec_dotProduct_vec]

private lemma norm_sq_toLp_two {d : Type*} [Fintype d] (v : d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

private lemma norm_sq_euclideanSpace {d : Type*} [Fintype d] (v : EuclideanSpace ℝ d) :
    ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

private lemma toEuclideanLin_toLp_sub {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) (b : m → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b = WithLp.toLp 2 (A *ᵥ x - b) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma pinv_toEuclideanLin_toLp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    A.pinv.toEuclideanLin (WithLp.toLp 2 b) = WithLp.toLp 2 (A.pinv *ᵥ b) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Exact Frobenius-to-Euclidean least-squares identity: the squared Frobenius residual
`‖C - ∑ p, q p • (H * Qbasis p * Hᵀ)‖_F^2` equals the squared Euclidean residual
`‖A *ᵥ q - vec C‖_2^2`. -/
theorem frobenius_norm_sq_sub_eq_dotProduct_rankDeficientDesignMat {κ nx ny : Type*}
    [Fintype κ] [Fintype nx] [Fintype ny] (C : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (Qbasis : κ → Matrix nx nx ℝ) (q : κ → ℝ) :
    ‖C - ∑ p : κ, q p • (H * Qbasis p * Hᵀ)‖ ^ 2 =
      dotProduct (rankDeficientDesignMat H Qbasis *ᵥ q - Matrix.vec C)
        (rankDeficientDesignMat H Qbasis *ᵥ q - Matrix.vec C) := by
  rw [frobenius_norm_sq_eq_vec_dotProduct_self, vec_sub_sum_eq_sub_rankDeficientDesignMat_mulVec]
  have hneg : Matrix.vec C - rankDeficientDesignMat H Qbasis *ᵥ q =
      -(rankDeficientDesignMat H Qbasis *ᵥ q - Matrix.vec C) := by abel
  rw [hneg, neg_dotProduct_neg]

/-- Exact norm identity linking the Frobenius objective `‖C - H * basisModelError Qbasis q * Hᵀ‖`
to the Euclidean least-squares residual of `rankDeficientDesignMat H Qbasis`. -/
theorem frobenius_norm_sub_basisModelError_eq_euclidean {κ nx ny : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype nx] [Fintype ny]
    (C : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (q : κ → ℝ) :
    ‖C - H * basisModelError Qbasis q * Hᵀ‖ =
      ‖(rankDeficientDesignMat H Qbasis).toEuclideanLin (WithLp.toLp 2 q) -
        WithLp.toLp 2 (Matrix.vec C)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [mul_basisModelError_mul_transpose,
    frobenius_norm_sq_sub_eq_dotProduct_rankDeficientDesignMat,
    toEuclideanLin_toLp_sub, norm_sq_toLp_two]

/-- `WithLp.toLp 2 (rankDeficientLsqEst H Qbasis C)` satisfies `Matrix.IsLeastSquaresSol` for
`rankDeficientDesignMat H Qbasis` and `WithLp.toLp 2 (Matrix.vec C)` unconditionally without full
column rank. -/
theorem isLeastSquaresSol_rankDeficientLsqEst {κ nx ny : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype nx] [Fintype ny]
    (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (C : Matrix ny ny ℝ) :
    (rankDeficientDesignMat H Qbasis).IsLeastSquaresSol
      (WithLp.toLp 2 (Matrix.vec C)) (WithLp.toLp 2 (rankDeficientLsqEst H Qbasis C)) := by
  classical
  rw [rankDeficientLsqEst_def, ← pinv_toEuclideanLin_toLp]
  exact Matrix.isLeastSquaresSol_pinv _ _

/-- Exact Pythagorean decomposition of the squared Frobenius residual around the Moore–Penrose
least-squares minimizer `rankDeficientLsqEst H Qbasis C`, without requiring full column rank. -/
theorem frobenius_norm_sq_sub_basisModelError_decomp {κ nx ny : Type*} [Fintype κ] [Fintype nx]
    [Fintype ny] (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ)
    (C : Matrix ny ny ℝ) (q : κ → ℝ) :
    ‖C - H * basisModelError Qbasis q * Hᵀ‖ ^ 2 =
      ‖C - H * basisModelError Qbasis (rankDeficientLsqEst H Qbasis C) * Hᵀ‖ ^ 2 +
        dotProduct (rankDeficientDesignMat H Qbasis *ᵥ (q - rankDeficientLsqEst H Qbasis C))
          (rankDeficientDesignMat H Qbasis *ᵥ (q - rankDeficientLsqEst H Qbasis C)) := by
  classical
  let A := rankDeficientDesignMat H Qbasis
  let b : EuclideanSpace ℝ (ny × ny) := WithLp.toLp 2 (Matrix.vec C)
  let qStar := rankDeficientLsqEst H Qbasis C
  have hx0 : A.pinv.toEuclideanLin b = WithLp.toLp 2 qStar := by
    dsimp only [b, qStar, rankDeficientLsqEst_def]
    exact pinv_toEuclideanLin_toLp A (Matrix.vec C)
  have hpyth := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv A b (WithLp.toLp 2 q)
  have hmin := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv A b (A.pinv.toEuclideanLin b)
  rw [sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hmin
  have hdiff : A.toEuclideanLin (WithLp.toLp 2 q - A.pinv.toEuclideanLin b) =
      WithLp.toLp 2 (A *ᵥ (q - qStar)) := by
    rw [hx0]
    ext ij
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [frobenius_norm_sub_basisModelError_eq_euclidean C H Qbasis q,
    frobenius_norm_sub_basisModelError_eq_euclidean C H Qbasis qStar,
    ← hx0, hpyth, ← hmin, hdiff, norm_sq_toLp_two, add_comm]

/-- Global Frobenius optimality of `rankDeficientLsqEst`: for every (possibly rank-deficient)
`H` and `Qbasis` and every coefficient vector `q`, `rankDeficientLsqEst H Qbasis C` minimizes
`‖C - H * basisModelError Qbasis q * Hᵀ‖_F`. -/
theorem frobenius_norm_sub_rankDeficientLsqEst_le {κ nx ny : Type*} [Fintype κ] [Fintype nx]
    [Fintype ny] (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ)
    (C : Matrix ny ny ℝ) (q : κ → ℝ) :
    ‖C - H * basisModelError Qbasis (rankDeficientLsqEst H Qbasis C) * Hᵀ‖ ≤
      ‖C - H * basisModelError Qbasis q * Hᵀ‖ := by
  classical
  rw [frobenius_norm_sub_basisModelError_eq_euclidean C H Qbasis,
    frobenius_norm_sub_basisModelError_eq_euclidean C H Qbasis]
  exact isLeastSquaresSol_rankDeficientLsqEst H Qbasis C (WithLp.toLp 2 q)

/-- Pythagorean minimum-norm decomposition among all Frobenius least-squares minimizers, valid
without assuming full column rank. -/
theorem dotProduct_rankDeficientLsqEst_sq_add_sub_sq {κ nx ny : Type*} [Fintype κ] [Fintype nx]
    [Fintype ny] {H : Matrix ny nx ℝ} {Qbasis : κ → Matrix nx nx ℝ} {C : Matrix ny ny ℝ}
    {q : κ → ℝ}
    (hq : ∀ q' : κ → ℝ, ‖C - H * basisModelError Qbasis q * Hᵀ‖ ≤
      ‖C - H * basisModelError Qbasis q' * Hᵀ‖) :
    dotProduct q q =
      dotProduct (rankDeficientLsqEst H Qbasis C) (rankDeficientLsqEst H Qbasis C) +
        dotProduct (q - rankDeficientLsqEst H Qbasis C)
          (q - rankDeficientLsqEst H Qbasis C) := by
  classical
  let A := rankDeficientDesignMat H Qbasis
  let b : EuclideanSpace ℝ (ny × ny) := WithLp.toLp 2 (Matrix.vec C)
  have hsol : A.IsLeastSquaresSol b (WithLp.toLp 2 q) := fun y ↦ by
    have hy := hq y.ofLp
    rwa [frobenius_norm_sub_basisModelError_eq_euclidean,
      frobenius_norm_sub_basisModelError_eq_euclidean] at hy
  have hnorm := Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hsol
  have hx0 : A.pinv.toEuclideanLin b = WithLp.toLp 2 (rankDeficientLsqEst H Qbasis C) :=
    pinv_toEuclideanLin_toLp A (Matrix.vec C)
  rw [norm_sq_euclideanSpace, norm_sq_euclideanSpace, norm_sq_euclideanSpace, hx0] at hnorm
  exact hnorm

/-- `rankDeficientLsqEst H Qbasis C` is the unique Frobenius least-squares minimizer of minimal
Euclidean norm, unconditionally without full column rank. -/
theorem existsUnique_rankDeficientLsqEst_min_norm {κ nx ny : Type*} [Fintype κ] [Fintype nx]
    [Fintype ny] (H : Matrix ny nx ℝ) (Qbasis : κ → Matrix nx nx ℝ) (C : Matrix ny ny ℝ) :
    ∃! q : κ → ℝ,
      (∀ q' : κ → ℝ, ‖C - H * basisModelError Qbasis q * Hᵀ‖ ≤
        ‖C - H * basisModelError Qbasis q' * Hᵀ‖) ∧
      ∀ q' : κ → ℝ,
        (∀ q'' : κ → ℝ, ‖C - H * basisModelError Qbasis q' * Hᵀ‖ ≤
          ‖C - H * basisModelError Qbasis q'' * Hᵀ‖) →
        dotProduct q q ≤ dotProduct q' q' := by
  classical
  let A := rankDeficientDesignMat H Qbasis
  let b : EuclideanSpace ℝ (ny × ny) := WithLp.toLp 2 (Matrix.vec C)
  obtain ⟨x, ⟨hx_sol, hx_min⟩, hx_uniq⟩ := Matrix.existsUnique_isLeastSquaresSol_norm_eq A b
  refine ⟨x.ofLp, ⟨fun q' ↦ ?_, fun q' hq' ↦ ?_⟩, fun q ⟨hq_sol, hq_min⟩ ↦ ?_⟩
  · have h := hx_sol (WithLp.toLp 2 q')
    rwa [← frobenius_norm_sub_basisModelError_eq_euclidean,
      ← frobenius_norm_sub_basisModelError_eq_euclidean] at h
  · have hsol' : A.IsLeastSquaresSol b (WithLp.toLp 2 q') := fun y ↦ by
      have hy := hq' y.ofLp
      rwa [frobenius_norm_sub_basisModelError_eq_euclidean,
        frobenius_norm_sub_basisModelError_eq_euclidean] at hy
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hx_min _ hsol')
    rwa [norm_sq_euclideanSpace, norm_sq_toLp_two] at hle
  · have hsolq : A.IsLeastSquaresSol b (WithLp.toLp 2 q) := fun y ↦ by
      have hy := hq_sol y.ofLp
      rwa [frobenius_norm_sub_basisModelError_eq_euclidean,
        frobenius_norm_sub_basisModelError_eq_euclidean] at hy
    have hminq : ∀ y : EuclideanSpace ℝ κ, A.IsLeastSquaresSol b y → ‖WithLp.toLp 2 q‖ ≤ ‖y‖ :=
      fun y hy ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hy' : ∀ q'' : κ → ℝ, ‖C - H * basisModelError Qbasis y.ofLp * Hᵀ‖ ≤
            ‖C - H * basisModelError Qbasis q'' * Hᵀ‖ := fun q'' ↦ by
          have h := hy (WithLp.toLp 2 q'')
          rwa [← frobenius_norm_sub_basisModelError_eq_euclidean,
            ← frobenius_norm_sub_basisModelError_eq_euclidean] at h
        rw [norm_sq_toLp_two, norm_sq_euclideanSpace]
        exact hq_min y.ofLp hy'
    exact congrArg WithLp.ofLp (hx_uniq (WithLp.toLp 2 q) ⟨hsolq, hminq⟩)

/-- Strict uniqueness of the Frobenius least-squares minimizer `rankDeficientLsqEst` when the
design matrix `rankDeficientDesignMat H Qbasis` has injective `mulVec`. -/
theorem frobenius_norm_sub_rankDeficientLsqEst_eq_iff {κ nx ny : Type*}
    [Fintype κ] [Fintype nx] [Fintype ny]
    {H : Matrix ny nx ℝ} {Qbasis : κ → Matrix nx nx ℝ}
    (hA : Function.Injective (rankDeficientDesignMat H Qbasis).mulVec)
    (C : Matrix ny ny ℝ) (q : κ → ℝ) :
    ‖C - H * basisModelError Qbasis q * Hᵀ‖ =
      ‖C - H * basisModelError Qbasis (rankDeficientLsqEst H Qbasis C) * Hᵀ‖ ↔
        q = rankDeficientLsqEst H Qbasis C := by
  refine ⟨fun heq ↦ ?_, fun hq ↦ by rw [hq]⟩
  have hpyth := frobenius_norm_sq_sub_basisModelError_decomp H Qbasis C q
  rw [heq] at hpyth
  let u := rankDeficientDesignMat H Qbasis *ᵥ (q - rankDeficientLsqEst H Qbasis C)
  have hdot0 : dotProduct u u = 0 := by linarith
  have hu0 : u = 0 := by
    ext ij
    have hij : u ij * u ij = 0 :=
      le_antisymm
        ((Finset.single_le_sum (f := fun k ↦ u k * u k)
          (fun k _ ↦ mul_self_nonneg (u k)) (Finset.mem_univ ij)).trans hdot0.le)
        (mul_self_nonneg (u ij))
    exact mul_self_eq_zero.mp hij
  have hsub0 : q - rankDeficientLsqEst H Qbasis C = 0 :=
    hA (by simpa [u] using hu0)
  exact sub_eq_zero.mp hsub0

/-- Exact recovery of basis coefficients `q_true` by `rankDeficientLsqEst` when
`innovCov = H * (Pp + basisModelError Qbasis q_true) * Hᵀ + R` and the design matrix has full
column rank. -/
theorem rankDeficientLsqEst_exact_recovery {κ nx ny : Type*}
    [Fintype κ] [Fintype nx] [Fintype ny]
    {H : Matrix ny nx ℝ} {Qbasis : κ → Matrix nx nx ℝ}
    {innovCov R : Matrix ny ny ℝ} {Pp : Matrix nx nx ℝ} {q_true : κ → ℝ}
    (hA : Function.Injective (rankDeficientDesignMat H Qbasis).mulVec)
    (hInnov : innovCov = H * (Pp + basisModelError Qbasis q_true) * Hᵀ + R) :
    rankDeficientLsqEst H Qbasis (innovationResidualMat innovCov R H Pp) = q_true := by
  let C := innovationResidualMat innovCov R H Pp
  have hC : C - H * basisModelError Qbasis q_true * Hᵀ = 0 := by
    dsimp only [C]
    rw [innovationResidualMat_eq_conj hInnov, sub_self]
  have hle := frobenius_norm_sub_rankDeficientLsqEst_le H Qbasis C q_true
  rw [hC, norm_zero] at hle
  have heq : ‖C - H * basisModelError Qbasis q_true * Hᵀ‖ =
      ‖C - H * basisModelError Qbasis (rankDeficientLsqEst H Qbasis C) * Hᵀ‖ := by
    rw [hC, norm_zero]
    exact (le_antisymm hle (norm_nonneg _)).symm
  exact ((frobenius_norm_sub_rankDeficientLsqEst_eq_iff hA C q_true).mp heq).symm

/-- Non-vacuous rank-deficient separation witness: even when both `H` and `rankDeficientDesignMat`
are rank-deficient (`¬ IsUnit H` and `¬ Function.Injective A.mulVec`), `rankDeficientLsqEst`
recovers the exact minimum-norm least-squares solution `![1, 1]` with zero Frobenius residual. -/
theorem exists_rankDeficientLsqEst_rankDeficient_min :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (Qbasis : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsUnit H ∧
      ¬ Function.Injective (rankDeficientDesignMat H Qbasis).mulVec ∧
      rankDeficientLsqEst H Qbasis C = ![1, 1] ∧
      ‖C - H * basisModelError Qbasis (rankDeficientLsqEst H Qbasis C) * Hᵀ‖ = 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Qbasis : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => Matrix.diagonal ![1, 0]
    | 1 => Matrix.diagonal ![1, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  refine ⟨H, Qbasis, C, ?_, ?_, ?_, ?_⟩
  · intro hU
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hU
    have hd : H.det = 0 := by simp [H]
    rw [hd] at hdet
    exact one_ne_zero (isUnit_zero_iff.mp hdet).symm
  · intro hinj
    have hEq : rankDeficientDesignMat H Qbasis *ᵥ ![1, -1] =
        rankDeficientDesignMat H Qbasis *ᵥ ![0, 0] := by
      ext ij
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [rankDeficientDesignMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, H, Qbasis,
          Matrix.vec, Matrix.mul_apply]
    have hvec := congr_fun (hinj hEq) 0
    norm_num at hvec
  · have hZero : ‖C - H * basisModelError Qbasis ![1, 1] * Hᵀ‖ = 0 := by
      have hM : C - H * basisModelError Qbasis ![1, 1] * Hᵀ = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [C, H, basisModelError, Qbasis, Fin.sum_univ_two]
        norm_num
      rw [hM, norm_zero]
    have hle := frobenius_norm_sub_rankDeficientLsqEst_le H Qbasis C ![1, 1]
    rw [hZero] at hle
    have hres0 : C - H * basisModelError Qbasis (rankDeficientLsqEst H Qbasis C) * Hᵀ = 0 :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hsum2 : rankDeficientLsqEst H Qbasis C 0 + rankDeficientLsqEst H Qbasis C 1 = 2 := by
      have h00 := congr_fun (congr_fun hres0 0) 0
      dsimp only [basisModelError, H, Qbasis, C, rankDeficientLsqEst] at h00 ⊢
      simp [Fin.sum_univ_two] at h00
      linarith
    have hmin_le : dotProduct (rankDeficientLsqEst H Qbasis C) (rankDeficientLsqEst H Qbasis C) ≤
        dotProduct (![1, 1] : Fin 2 → ℝ) ![1, 1] := by
      have hsol11 : ∀ q' : Fin 2 → ℝ, ‖C - H * basisModelError Qbasis ![1, 1] * Hᵀ‖ ≤
          ‖C - H * basisModelError Qbasis q' * Hᵀ‖ := fun q' ↦ by
        rw [hZero]; exact norm_nonneg _
      have hdot := dotProduct_rankDeficientLsqEst_sq_add_sub_sq hsol11
      have hnn : 0 ≤ dotProduct (![1, 1] - rankDeficientLsqEst H Qbasis C)
          (![1, 1] - rankDeficientLsqEst H Qbasis C) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      linarith
    have hdiff0 : (rankDeficientLsqEst H Qbasis C 0 - 1) ^ 2 +
        (rankDeficientLsqEst H Qbasis C 1 - 1) ^ 2 ≤ 0 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hmin_le
      nlinarith
    have h0 : rankDeficientLsqEst H Qbasis C 0 = 1 := by nlinarith
    have h1 : rankDeficientLsqEst H Qbasis C 1 = 1 := by nlinarith
    ext i
    fin_cases i <;> [exact h0; exact h1]
  · have hZero : ‖C - H * basisModelError Qbasis ![1, 1] * Hᵀ‖ = 0 := by
      have hM : C - H * basisModelError Qbasis ![1, 1] * Hᵀ = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [C, H, basisModelError, Qbasis, Fin.sum_univ_two]
        norm_num
      rw [hM, norm_zero]
    exact le_antisymm
      ((frobenius_norm_sub_rankDeficientLsqEst_le H Qbasis C ![1, 1]).trans_eq hZero)
      (norm_nonneg _)

end RankDeficientFrobeniusNorm

end RankDeficientLeastSquares

/-! ### 5. Intended-domain joint satisfiability witness -/

section JointSatisfiabilityWitness

private def symmTwoByTwo (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then d else b

private lemma posDef_symmTwoByTwo {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    (symmTwoByTwo a b d).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [symmTwoByTwo], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ symmTwoByTwo a b d *ᵥ x =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, symmTwoByTwo,
      Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  rw [hquad]
  have hident : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by ring
  rcases hne with h0 | h1
  · by_cases hx1 : x 1 = 0
    · rw [hx1]
      nlinarith [sq_pos_of_ne_zero h0]
    · have hpos : 0 < a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) := by
        rw [hident]
        nlinarith [sq_nonneg (a * x 0 + b * x 1), sq_pos_of_ne_zero hx1]
      nlinarith
  · have hpos : 0 < a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) := by
      rw [hident]
      nlinarith [sq_nonneg (a * x 0 + b * x 1), sq_pos_of_ne_zero h1]
    nlinarith

private lemma gaussian_zero_mean_moments {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {S : Matrix d d ℝ}
    (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian 0 S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ vecMean P X = 0 ∧ vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hLaw0 : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian (toLp 2 (0 : d → ℝ)) S) P := by
    simpa using hLaw
  have hXi : ∀ i : d, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 (S i i).toNNReal) P := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := toLp 2 (0 : d → ℝ)) hS (i := i)).hasLaw.comp
      hLaw0
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by
      simp [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j
  rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ d ↦ z i) (Y := fun z : EuclideanSpace ℝ d ↦ z j)
    (Z := fun ω ↦ toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw0.aemeasurable
  simpa [Function.comp_def, hLaw0.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Non-degenerate two-model joint satisfiability witness on `Fin 2`: there exist distinct
non-scalar positive-definite forecast covariances `Pf 0 = Pp 0 + Q 0` and `Pf 1 = Pp 1 + Q 1`, a
non-scalar positive-definite observation covariance `R`, injective operators `G 0 = 1` and
`G 1 ≠ 1`, a non-identity invertible observation operator `H`, and a nontrivial probability space
`(Ω, μ_prob)` carrying jointly independent Gaussian state and error vectors on which multi-model
precision positive definiteness, repaired model observation consistency, Desroziers' identity, and
unbiased invertible model error recovery hold simultaneously for both models. -/
theorem exists_joint_multimodel_desroziers_witness :
    ∃ (G Pp Q Pf : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (R H : Matrix (Fin 2) (Fin 2) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ_prob : Measure Ω) (_ : IsProbabilityMeasure μ_prob)
      (xt y ε : Ω → Fin 2 → ℝ) (xf ef : Fin 2 → Ω → Fin 2 → ℝ),
      (∀ ω, y ω = H *ᵥ xt ω + ε ω) ∧
      (∀ m ω, xf m ω = G m *ᵥ xt ω - ef m ω) ∧
      vecMean μ_prob ε = 0 ∧ vecCov μ_prob ε = R ∧
      (∀ m, vecMean μ_prob (ef m) = 0 ∧ vecCov μ_prob (ef m) = Pf m ∧
        IsVecUncorrelated μ_prob (ef m) ε) ∧
      G 0 = 1 ∧ G 1 ≠ 1 ∧ H ≠ 1 ∧ Pf 0 ≠ Pf 1 ∧
      (∀ m, (Pp m).PosDef ∧ (Q m).PosDef ∧ (Pf m).PosDef ∧ Pf m = Pp m + Q m ∧ Pf m 0 1 ≠ 0) ∧
      R.PosDef ∧ R 0 1 ≠ 0 ∧ IsUnit H ∧ H 0 1 ≠ 0 ∧
      (∀ m, Function.Injective (G m).mulVec ∧ IsUnit (modelObsOperator (G m) H)) ∧
      (mmForecastPrecision G Pf).PosDef ∧
      (mmAnalysisPrecision G Pf R H).PosDef ∧
      (∀ m, modelObsOperator (G m) H * G m = H) ∧
      (∀ m, vecMean μ_prob
          (fun ω ↦ innovationVec (modelObsOperator (G m) H) (y ω) (xf m ω)) = 0) ∧
      (∀ m, vecCov μ_prob
          (fun ω ↦ innovationVec (modelObsOperator (G m) H) (y ω) (xf m ω)) =
            modelObsOperator (G m) H * Pf m * (modelObsOperator (G m) H)ᵀ + R) ∧
      (∀ m i j,
        (∫ ω, modelErrorEstInvertible (modelObsOperator (G m) H)
          (empInnovCov (innovationVec (modelObsOperator (G m) H) (y ω) (xf m ω)))
          R (Pp m) i j ∂μ_prob) = Q m i j) := by
  let Pp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => symmTwoByTwo 2 1 2
    | 1 => symmTwoByTwo 3 1 2
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => symmTwoByTwo 2 1 3
    | 1 => symmTwoByTwo 4 2 3
  let Pf : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦ Pp m + Q m
  let R : Matrix (Fin 2) (Fin 2) ℝ := symmTwoByTwo 3 (-1) 2
  let Pxt : Matrix (Fin 2) (Fin 2) ℝ := symmTwoByTwo 2 0 2
  let G1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then 2 else 0
  let G1inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then (-1 / 2 : ℝ)
      else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0
  let G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ | 0 => 1 | 1 => G1
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 2
      else if i = 1 ∧ j = 1 then 1 else 0
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then (-2 : ℝ)
      else if i = 1 ∧ j = 1 then 1 else 0
  have hPp : ∀ m, (Pp m).PosDef := fun m ↦ by
    fin_cases m <;> exact posDef_symmTwoByTwo (by norm_num) (by norm_num)
  have hQ : ∀ m, (Q m).PosDef := fun m ↦ by
    fin_cases m <;> exact posDef_symmTwoByTwo (by norm_num) (by norm_num)
  have hPf : ∀ m, (Pf m).PosDef := fun m ↦ (hPp m).add (hQ m)
  have hR : R.PosDef := posDef_symmTwoByTwo (by norm_num) (by norm_num)
  have hPxt : Pxt.PosDef := posDef_symmTwoByTwo (by norm_num) (by norm_num)
  have hG1_unit : IsUnit G1 := ⟨⟨G1, G1inv,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [G1, G1inv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [G1, G1inv, Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩
  have hG_unit : ∀ m, IsUnit (G m) := fun m ↦ by
    fin_cases m
    · exact isUnit_one
    · exact hG1_unit
  have hH_unit : IsUnit H := ⟨⟨H, Hinv,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [H, Hinv, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [H, Hinv, Matrix.mul_apply, Fin.sum_univ_two]⟩,
    rfl⟩
  have hG_inj : ∀ m, Function.Injective (G m).mulVec := fun m u v huv ↦ by
    have hdet : IsUnit (G m).det := (Matrix.isUnit_iff_isUnit_det _).mp (hG_unit m)
    calc
      u = ((G m)⁻¹ * G m) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (G m)⁻¹ *ᵥ (G m *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = (G m)⁻¹ *ᵥ (G m *ᵥ v) := by rw [huv]
      _ = ((G m)⁻¹ * G m) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
      _ = v := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hHm_unit : ∀ m, IsUnit (modelObsOperator (G m) H) := fun m ↦ by
    rw [modelObsOperator_def, (hG_unit m).pinv_eq_inv]
    have hdet : IsUnit (G m).det := (Matrix.isUnit_iff_isUnit_det _).mp (hG_unit m)
    have hGinv_unit : IsUnit (G m)⁻¹ :=
      ⟨⟨(G m)⁻¹, G m, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩, rfl⟩
    exact hH_unit.mul hGinv_unit
  have hFcst_pd : (mmForecastPrecision G Pf).PosDef := by
    rw [mmForecastPrecision_def, Fin.sum_univ_two]
    have h0 : ((G 0)ᵀ * (Pf 0)⁻¹ * G 0).PosDef := by
      simpa [G] using (hPf 0).inv
    have h1 : ((G 1)ᵀ * (Pf 1)⁻¹ * G 1).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hPf 1).inv.posSemidef.conjTranspose_mul_mul_same (G 1)
    exact h0.add_posSemidef h1
  have hAna_pd : (mmAnalysisPrecision G Pf R H).PosDef := by
    rw [mmAnalysisPrecision_def]
    exact hFcst_pd.add_posSemidef <| by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hR.inv.posSemidef.conjTranspose_mul_mul_same H
  let μFam : Fin 4 → Measure (EuclideanSpace ℝ (Fin 2))
    | 0 => multivariateGaussian 0 Pxt
    | 1 => multivariateGaussian 0 (Pf 0)
    | 2 => multivariateGaussian 0 (Pf 1)
    | 3 => multivariateGaussian 0 R
  have hμProb : ∀ idx : Fin 4, IsProbabilityMeasure (μFam idx) := fun idx ↦ by
    fin_cases idx <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, μ_prob, X, _, hX_law, hX_ind, hProb⟩ :=
    exists_hasLaw_indepFun (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let xt : Ω → Fin 2 → ℝ := fun ω ↦ (X 0 ω).ofLp
  let ef : Fin 2 → Ω → Fin 2 → ℝ
    | 0 => fun ω ↦ (X 1 ω).ofLp
    | 1 => fun ω ↦ (X 2 ω).ofLp
  let ε : Ω → Fin 2 → ℝ := fun ω ↦ (X 3 ω).ofLp
  let xf : Fin 2 → Ω → Fin 2 → ℝ := fun m ω ↦ G m *ᵥ xt ω - ef m ω
  let y : Ω → Fin 2 → ℝ := fun ω ↦ H *ᵥ xt ω + ε ω
  have hε_mom := gaussian_zero_mean_moments hR.posSemidef (by simpa [ε, μFam] using hX_law 3)
  have hef0_mom :=
    gaussian_zero_mean_moments (hPf 0).posSemidef (by simpa [ef, μFam] using hX_law 1)
  have hef1_mom :=
    gaussian_zero_mean_moments (hPf 1).posSemidef (by simpa [ef, μFam] using hX_law 2)
  have hef_lp : ∀ m i, MemLp (fun ω ↦ ef m ω i) 2 μ_prob := fun m ↦ by
    fin_cases m
    · exact hef0_mom.1
    · exact hef1_mom.1
  have hef_mean : ∀ m, vecMean μ_prob (ef m) = 0 := fun m ↦ by
    fin_cases m
    · exact hef0_mom.2.1
    · exact hef1_mom.2.1
  have hef_cov : ∀ m, vecCov μ_prob (ef m) = Pf m := fun m ↦ by
    fin_cases m
    · exact hef0_mom.2.2
    · exact hef1_mom.2.2
  have huncorr : ∀ m, IsVecUncorrelated μ_prob (ef m) ε := fun m ↦ by
    have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
      (PiLp.continuous_ofLp 2 _).measurable
    fin_cases m
    · exact ((hX_ind.indepFun (i := 1) (j := 3) (by decide)).comp hmeas hmeas).isVecUncorrelated
        hef0_mom.1 hε_mom.1
    · exact ((hX_ind.indepFun (i := 2) (j := 3) (by decide)).comp hmeas hmeas).isVecUncorrelated
        hef1_mom.1 hε_mom.1
  have hNontriv : Nontrivial Ω := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := μ_prob.nonempty_of_neZero
    have hconst : ε = fun _ ↦ ε ω₀ := funext fun ω ↦ congr_arg ε (Subsingleton.elim ω ω₀)
    have h00 : vecCov μ_prob ε 0 0 = R 0 0 := congr_fun (congr_fun hε_mom.2.2 0) 0
    rw [hconst, vecCov_const] at h00
    simp [R, symmTwoByTwo] at h00
  have hy_m : ∀ m ω, y ω = modelObsOperator (G m) H *ᵥ (G m *ᵥ xt ω) + ε ω := fun m ω ↦ by
    rw [modelObsOperator_mulVec_of_injective H (hG_inj m)]
  refine ⟨G, Pp, Q, Pf, R, H, Ω, mΩ, hNontriv, μ_prob, hProb, xt, y, ε, xf, ef,
    fun _ ↦ rfl, fun _ _ ↦ rfl, hε_mom.2.1, hε_mom.2.2,
    fun m ↦ ⟨hef_mean m, hef_cov m, huncorr m⟩,
    rfl, ?_, ?_, ?_, ?_, hR, ?_, hH_unit, ?_,
    fun m ↦ ⟨hG_inj m, hHm_unit m⟩, hFcst_pd, hAna_pd,
    fun m ↦ modelObsOperator_mul_of_injective H (hG_inj m),
    fun m ↦ desroziers_vecMean_eq_zero (modelObsOperator (G m) H) (hy_m m) (fun _ ↦ rfl)
      (hef_lp m) hε_mom.1 (hef_mean m) hε_mom.2.1,
    fun m ↦ desroziers_vecCov_eq (modelObsOperator (G m) H) (hy_m m) (fun _ ↦ rfl)
      (hef_lp m) hε_mom.1 (huncorr m) (hef_cov m) hε_mom.2.2,
    fun m i j ↦ modelErrorEstInvertible_single_realization_unbiased (hHm_unit m) (hy_m m)
      (fun _ ↦ rfl) (hef_lp m) hε_mom.1 (hef_mean m) hε_mom.2.1 (huncorr m) (hef_cov m)
      hε_mom.2.2 i j⟩
  · intro h1
    have h01 := congr_fun (congr_fun h1 0) 1
    simp [G, G1] at h01
  · intro h1
    have h01 := congr_fun (congr_fun h1 0) 1
    simp [H] at h01
  · intro hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp [Pf, Pp, Q, symmTwoByTwo] at h00
    norm_num at h00
  · intro m
    refine ⟨hPp m, hQ m, hPf m, rfl, ?_⟩
    fin_cases m <;> simp [Pf, Pp, Q, symmTwoByTwo]; norm_num
  · simp [R, symmTwoByTwo]
  · simp [H]

end JointSatisfiabilityWitness

end Papers.arxiv_2202_02272
