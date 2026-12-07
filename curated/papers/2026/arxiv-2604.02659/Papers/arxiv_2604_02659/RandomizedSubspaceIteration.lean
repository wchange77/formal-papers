module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Pourkamali-Anaraki, "Low-Rank
   Compression of Pretrained Models via Randomized Subspace Iteration", arXiv:2604.02659 (v1),
   https://arxiv.org/abs/2604.02659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# SVD Optimality, Power Iteration Spectral Amplification, and Randomized Subspace Iteration

This module formalizes the matrix approximation preliminaries and the Randomized Subspace
Iteration (RSI) algorithm of `arXiv:2604.02659v1`:

1. **Truncated SVD and Eckart–Young spectral optimality**:
   For $W \in \mathbb{R}^{m \times n}$, the rank-$k$ truncated SVD `W.truncatedSVD k` satisfies
   $\mathrm{rank}(W_k) \le k$, $\|W - W_k\|_2 = s_{k+1}$ (`W.singularValue k`), and
   $s_{k+1} \le \|W - X\|_2$ for every matrix $X$ of rank at most $k$. We also record the
   factorized parameter count $(C + D) k$ and target rank $k = \lceil \alpha \min(C, D) \rceil$.
2. **Power iteration spectral amplification and Gaussian projections**:
   Given an SVD $W = U \mathrm{diag}(s) V^T$ with orthonormal columns $u_i, v_i$,
   $$W \omega = \sum_i (v_i^T \omega) s_i u_i, \qquad
     (W W^T)^{q-1} W \omega = \sum_i (v_i^T \omega) s_i^{2q-1} u_i \quad (q \ge 1),$$
   and when $\omega \sim \mathcal{N}(0, I_n)$ and $\|v_i\|_2 = 1$, the projection
   $Z_i = v_i^T \omega$ has distribution $\mathcal{N}(0, 1)$.
3. **Randomized Subspace Iteration (Algorithm 1) and RSVD**:
   Formalizes Gram–Schmidt column orthonormalization `qrOrth`, the $q$-step subspace iteration
   recurrence `rsiLoop`, the final SVD step $[\hat{U}, \widetilde{S}, \widetilde{V}] =
   \mathrm{svd}(Y_q^T)$ and $\widetilde{U} = X_q \hat{U}$ (`rsiFactors`, `LowRankSVDFactors`),
   the rank-$k$ approximant `rsiApprox W k q Ω = \widetilde{U} \widetilde{S} \widetilde{V}^T`,
   its balanced $S^{1/2}$ factorization $A B$ with $A = \widetilde{U}\widetilde{S}^{1/2}$ and
   $B = \widetilde{S}^{1/2}\widetilde{V}^T$, the independent Section 2 RSVD definition
   (`rsvdFactors`, `rsvdApprox`) and proof that RSI at $q = 1$ equals RSVD, the rank bound
   $\mathrm{rank}(\widetilde{W}) \le k$, and measurability / uniform spectral-norm bounds.

## Main declarations

* `Papers.arxiv_2604_02659.eckartYoung_spectralNorm_le`,
  `eckartYoung_isMinOn_truncatedSVD`: Eckart–Young spectral optimality of `W.truncatedSVD k`.
* `Papers.arxiv_2604_02659.compressedParamCount`, `targetRank`, `targetRank_pos`,
  `targetRank_le`: low-rank parameter count $(C + D)k$ and target rank
  $\lceil \alpha \min(C, D) \rceil$.
* `Papers.arxiv_2604_02659.mulVec_svd_eq_sum`, `gram_pow_mul_svd`,
  `gram_pow_mulVec_svd_eq_sum`: exact singular-value power amplification identities for
  $W \omega$ and $(W W^T)^{q-1} W \omega$.
* `Papers.arxiv_2604_02659.hasLaw_dotProduct_stdGaussian`: standard normal law
  $\mathcal{N}(0, 1)$ of unit-vector projections of a standard Gaussian random vector.
* `Papers.arxiv_2604_02659.qrOrth`, `qrOrth_isOrthonormalCols`, `measurable_qrOrth`,
  `rsiStep`, `rsiLoop`, `LowRankSVDFactors`, `rsiFactors`, `rsiApprox`, `rsvdFactors`,
  `rsvdApprox`, `rsiApprox_one_eq_rsvdApprox`, `rsiApprox_eq_mul_transpose`,
  `rsiApprox_eq_proj_mul`, `rank_rsiApprox_le`, `exists_factorization_rsiApprox`,
  `rsiApprox_eq_leftHalfFactor_mul_rightHalfFactor`, `measurable_rsiApprox`,
  `spectralNorm_rsiApprox_le`: Algorithm 1 (RSI), Section 2 RSVD, and structural/analytic
  properties.

## Source correspondence

Formalizes Sections 2, 3, and 3.1 of `arXiv:2604.02659v1`
(`example_doublecolumn.tex`):

* Section 2 (SVD, truncated SVD optimality, parameter counts, lines 181–203) ->
  `eckartYoung_spectralNorm_le`, `eckartYoung_isMinOn_truncatedSVD`, `compressedParamCount`.
* Section 2 (Randomized SVD, lines 207–218) ->
  `rsvdFactors`, `rsvdApprox`.
* Section 3 (Balanced $S^{1/2}$ low-rank factorization $A B$, line 227) ->
  `LowRankSVDFactors.leftHalfFactor`, `LowRankSVDFactors.rightHalfFactor`,
  `rsiApprox_eq_leftHalfFactor_mul_rightHalfFactor`, `exists_factorization_rsiApprox`.
* Section 3.1 (Power iteration amplification and reduction at $q = 1$, lines 237–246) ->
  `mulVec_svd_eq_sum`, `gram_pow_mul_svd`, `gram_pow_mulVec_svd_eq_sum`,
  `hasLaw_dotProduct_stdGaussian`, `rsiApprox_one_eq_rsvdApprox`.
* Algorithm 1 (lines 249–263) ->
  `qrOrth`, `qrOrth_isOrthonormalCols`, `rsiStep`, `rsiLoop`, `rsiFactors`, `rsiApprox`,
  `rsiApprox_eq_mul_transpose`, `rsiApprox_eq_proj_mul`, `rank_rsiApprox_le`.
* Section 4.2 (Target rank $k = \lceil \alpha \min(C, D) \rceil$, line 576) ->
  `targetRank`, `targetRank_pos`, `targetRank_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_02659

open scoped Matrix NNReal InnerProductSpace

public section

section EckartYoungAndCompression

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Eckart–Young lower bound (spectral norm).** For every matrix $X \in \mathbb{R}^{m \times n}$
of rank at most $k$, the spectral approximation error $\|W - X\|_2$ is at least $s_{k+1}$
(0-indexed `W.singularValue k`). -/
theorem eckartYoung_spectralNorm_le [DecidableEq n] (W X : Matrix m n ℝ) {k : ℕ}
    (hX : X.rank ≤ k) :
    W.singularValue k ≤ Matrix.spectralNorm (W - X) := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap W.toEuclideanLin
  let R : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap X.toEuclideanLin
  have hR : R.rank ≤ k := by
    have hX' := hX
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hX'
    change Module.rank ℝ (LinearMap.range (R : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m)) ≤ k
    rw [← Module.finrank_eq_rank]
    exact Nat.cast_le.mpr hX'
  have hle := ContinuousLinearMap.singularValue_le_nnnorm_sub T hR
  have hcoe : (T.singularValue k : ℝ) ≤ ‖T - R‖ := NNReal.coe_le_coe.mpr hle
  rw [T.singularValue_eq_linearMap_singularValues k] at hcoe
  rw [Matrix.singularValue_def, Matrix.spectralNorm_def, map_sub]
  exact hcoe

/-- **Eckart–Young optimality of truncated SVD.** `W.truncatedSVD k` minimizes the spectral
error $X \mapsto \|W - X\|_2$ over all matrices $X$ with $\mathrm{rank}(X) \le k$. -/
theorem eckartYoung_isMinOn_truncatedSVD [DecidableEq n] (W : Matrix m n ℝ) (k : ℕ) :
    (W.truncatedSVD k).rank ≤ k ∧
      IsMinOn (fun X : Matrix m n ℝ ↦ Matrix.spectralNorm (W - X))
        {X : Matrix m n ℝ | X.rank ≤ k} (W.truncatedSVD k) := by
  refine ⟨W.rank_truncatedSVD_le k, fun X hX ↦ ?_⟩
  change Matrix.spectralNorm (W - W.truncatedSVD k) ≤ Matrix.spectralNorm (W - X)
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_sub_truncatedSVD,
    ← Matrix.singularValue_def]
  exact eckartYoung_spectralNorm_le W X hX

/-- Parameter count $(C + D) k$ of a rank-$k$ factorization $A B$ with
$A \in \mathbb{R}^{C \times k}$ and $B \in \mathbb{R}^{k \times D}$. -/
@[expose] def compressedParamCount (C D k : ℕ) : ℕ :=
  (C + D) * k

/-- Definitional expansion of `compressedParamCount`. -/
theorem compressedParamCount_def (C D k : ℕ) :
    compressedParamCount C D k = (C + D) * k :=
  rfl

/-- Target rank $k = \lceil \alpha \cdot \min(C, D) \rceil$ for compression factor
$\alpha \in (0, 1)$ and matrix dimensions $C \times D$. -/
@[expose] noncomputable def targetRank (α : ℝ) (C D : ℕ) : ℕ :=
  ⌈α * (min C D : ℝ)⌉₊

/-- Definitional expansion of `targetRank`. -/
theorem targetRank_def (α : ℝ) (C D : ℕ) :
    targetRank α C D = ⌈α * (min C D : ℝ)⌉₊ :=
  rfl

/-- For $\alpha > 0$ and $\min(C, D) > 0$, `targetRank α C D` is strictly positive. -/
theorem targetRank_pos {α : ℝ} {C D : ℕ} (hα : 0 < α) (hdim : 0 < min C D) :
    0 < targetRank α C D := by
  rw [targetRank_def, Nat.ceil_pos, ← Nat.cast_min]
  exact mul_pos hα (Nat.cast_pos.mpr hdim)

/-- For $\alpha \le 1$, `targetRank α C D` does not exceed $\min(C, D)$. -/
theorem targetRank_le {α : ℝ} {C D : ℕ} (hα : α ≤ 1) :
    targetRank α C D ≤ min C D := by
  rw [targetRank_def, Nat.ceil_le, ← Nat.cast_min]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hα

end EckartYoungAndCompression

section PowerIterationAmplification

variable {m n r : Type*} [Fintype n] [Fintype r]

/-- **Singular-value expansion of $W \omega$.** If $W = U \mathrm{diag}(s) V^T$, then
$$W \omega = \sum_{i} (v_i^T \omega) s_i u_i.$$ -/
theorem mulVec_svd_eq_sum [DecidableEq r] {W : Matrix m n ℝ} {U : Matrix m r ℝ}
    {V : Matrix n r ℝ} {s : r → ℝ} (hW : W = U * Matrix.diagonal s * Vᵀ) (ω : n → ℝ) :
    W *ᵥ ω = ∑ i : r, ((V.col i ⬝ᵥ ω) * s i) • U.col i := by
  ext a
  rw [hW]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : (∑ x : r, U a x * (if x = i then s x else 0)) = U a i * s i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [hxi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hdiag]
  ring

/-- **Power-iteration Gram matrix identity.** If $W = U \mathrm{diag}(s) V^T$ with
orthonormal columns $U^T U = I$ and $V^T V = I$, then for every $t \in \mathbb{N}$,
$$(W W^T)^t W = U \mathrm{diag}(s^{2t + 1}) V^T.$$ -/
theorem gram_pow_mul_svd [Fintype m] [DecidableEq m] [DecidableEq r]
    {W : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {s : r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hW : W = U * Matrix.diagonal s * Vᵀ) (t : ℕ) :
    (W * Wᵀ) ^ t * W = U * Matrix.diagonal (fun i ↦ s i ^ (2 * t + 1)) * Vᵀ := by
  have hgram : W * Wᵀ = U * Matrix.diagonal (fun i ↦ s i ^ 2) * Uᵀ := by
    calc W * Wᵀ
        = (U * Matrix.diagonal s * Vᵀ) * (U * Matrix.diagonal s * Vᵀ)ᵀ := by rw [hW]
      _ = U * (Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal s) * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * 1 * Matrix.diagonal s) * Uᵀ := by
          rw [Matrix.isOrthonormalCols_iff.mp hV]
      _ = U * Matrix.diagonal (fun i ↦ s i ^ 2) * Uᵀ := by
          rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 3
          ext i
          ring
  induction t with
  | zero =>
      simp only [pow_zero, Matrix.one_mul, mul_zero, zero_add, pow_one]
      exact hW
  | succ t ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, hgram]
      calc (U * Matrix.diagonal (fun i ↦ s i ^ 2) * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ s i ^ (2 * t + 1)) * Vᵀ)
          = U * (Matrix.diagonal (fun i ↦ s i ^ 2) * (Uᵀ * U) *
              Matrix.diagonal (fun i ↦ s i ^ (2 * t + 1))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ s i ^ (2 * (t + 1) + 1)) * Vᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one,
              Matrix.diagonal_mul_diagonal]
            congr 3
            ext i
            ring

/-- **Power-iteration singular-value amplification.** For every $q \ge 1$ and
$\omega \in \mathbb{R}^n$,
$$(W W^T)^{q-1} W \omega = \sum_{i} (v_i^T \omega) s_i^{2q-1} u_i.$$ -/
theorem gram_pow_mulVec_svd_eq_sum [Fintype m] [DecidableEq m] [DecidableEq r]
    {W : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {s : r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hW : W = U * Matrix.diagonal s * Vᵀ) {q : ℕ} (hq : 1 ≤ q) (ω : n → ℝ) :
    ((W * Wᵀ) ^ (q - 1) * W) *ᵥ ω =
      ∑ i : r, ((V.col i ⬝ᵥ ω) * s i ^ (2 * q - 1)) • U.col i := by
  have hexp : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  have hmat := gram_pow_mul_svd hU hV hW (q - 1)
  rw [hexp] at hmat
  exact mulVec_svd_eq_sum hmat ω

/-- **Standard normal projection property.** If $\omega \sim \mathcal{N}(0, I_n)$
(`MeasureTheory.Measure.pi (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1)`) and
$v \in \mathbb{R}^n$ is a unit vector ($\sum_{j \in n} v_j^2 = 1$), then the inner product
$Z(\omega) = v \cdot \omega$ has standard normal law $\mathcal{N}(0, 1)$. -/
theorem hasLaw_dotProduct_stdGaussian {v : n → ℝ} (hv : ∑ j : n, v j ^ 2 = 1) :
    ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ v ⬝ᵥ ω)
      (ProbabilityTheory.gaussianReal 0 1)
      (MeasureTheory.Measure.pi (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1)) := by
  let P : MeasureTheory.Measure (n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1)
  let varOf : n → ℝ≥0 := fun j ↦ NNReal.mk (v j ^ 2) (sq_nonneg _)
  have hindep : ProbabilityTheory.iIndepFun (fun (j : n) (ω : n → ℝ) ↦ ω j) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have heval : ∀ j : n, ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ ω j)
      (ProbabilityTheory.gaussianReal 0 1) P := fun j ↦
    { aemeasurable := (measurable_pi_apply j).aemeasurable
      map_eq := (MeasureTheory.measurePreserving_eval
        (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1) j).map_eq }
  have hterm : ∀ j : n, ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ v j * ω j)
      (ProbabilityTheory.gaussianReal 0 (varOf j)) P := by
    intro j
    have hmul := ProbabilityTheory.gaussianReal_const_mul (heval j) (v j)
    simpa only [mul_zero, mul_one, varOf] using hmul
  have hindep_scaled :
      ProbabilityTheory.iIndepFun (fun (j : n) (ω : n → ℝ) ↦ v j * ω j) P :=
    hindep.comp (fun j x ↦ v j * x) fun j ↦ measurable_const_mul (v j)
  have hsum_law :
      ∀ s : Finset n,
        ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ ∑ j ∈ s, v j * ω j)
          (ProbabilityTheory.gaussianReal 0 (∑ j ∈ s, varOf j)) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        refine { aemeasurable := aemeasurable_const, map_eq := ?_ }
        rw [MeasureTheory.Measure.map_const]
        simp [ProbabilityTheory.gaussianReal_zero_var]
    | @insert a s ha ih =>
        have hmeas : ∀ j : n, AEMeasurable (fun ω : n → ℝ ↦ v j * ω j) P := fun j ↦
          (measurable_const_mul (v j) |>.comp (measurable_pi_apply j)).aemeasurable
        have ha_indep_fn :
            ProbabilityTheory.IndepFun (fun ω : n → ℝ ↦ v a * ω a)
              (fun ω : n → ℝ ↦ ∑ j ∈ s, v j * ω j) P := by
          have h0 := (hindep_scaled.indepFun_finsetSum_of_notMem₀ hmeas ha).symm
          convert h0 using 1
          ext ω
          simp
        have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
          ha_indep_fn (hterm a) ih
        have heq_fn :
            ((fun ω : n → ℝ ↦ v a * ω a) + fun ω : n → ℝ ↦ ∑ j ∈ s, v j * ω j) =
              fun ω : n → ℝ ↦ ∑ j ∈ insert a s, v j * ω j := by
          ext ω
          simp [Finset.sum_insert ha]
        rw [heq_fn, zero_add] at hadd
        refine { aemeasurable := ?_, map_eq := ?_ }
        · have ha_sum : AEMeasurable (∑ j ∈ insert a s, fun ω : n → ℝ ↦ v j * ω j) P :=
            Finset.aemeasurable_sum _ fun j _ ↦ hmeas j
          convert ha_sum using 1
          ext ω
          simp
        · simpa only [Finset.sum_insert ha, add_comm] using hadd
  have huniv := hsum_law Finset.univ
  have hvar : (∑ j : n, varOf j) = 1 :=
    NNReal.eq (by simp [varOf, hv])
  rw [hvar] at huniv
  simpa only [dotProduct] using huniv

end PowerIterationAmplification

section AlgorithmRSI

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Gram–Schmidt column orthonormalization `qrOrth X` of a matrix `X : Matrix m (Fin k) ℝ`,
corresponding to the QR step $[X, \textunderscore] = \mathrm{qr}(X)$ in Algorithm 1. -/
@[expose] noncomputable def qrOrth {k : ℕ} (X : Matrix m (Fin k) ℝ) : Matrix m (Fin k) ℝ :=
  Matrix.of fun i j ↦
    (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j).ofLp i

/-- Definitional expansion of `qrOrth`. -/
theorem qrOrth_def {k : ℕ} (X : Matrix m (Fin k) ℝ) :
    qrOrth X = Matrix.of fun i j ↦
      (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j).ofLp i :=
  rfl

/-- Coordinate evaluation formula for `qrOrth`. -/
@[simp, grind =]
theorem qrOrth_apply {k : ℕ} (X : Matrix m (Fin k) ℝ) (i : m) (j : Fin k) :
    qrOrth X i j =
      (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j).ofLp i :=
  rfl

/-- Every column of `qrOrth X` has Euclidean norm at most `1`. -/
theorem norm_col_qrOrth_le_one {k : ℕ} (X : Matrix m (Fin k) ℝ) (j : Fin k) :
    ‖WithLp.toLp 2 ((qrOrth X).col j)‖ ≤ 1 := by
  have hcol : WithLp.toLp 2 ((qrOrth X).col j) =
      InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j := by
    ext i
    rfl
  rw [hcol]
  by_cases h0 : InnerProductSpace.gramSchmidtNormed ℝ
      (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j = 0
  · simp [h0]
  · exact (InnerProductSpace.gramSchmidtNormed_unit_length' h0).le

/-- The spectral norm of `qrOrth X` is bounded above by `√k` unconditionally. -/
theorem spectralNorm_qrOrth_le {k : ℕ} (X : Matrix m (Fin k) ℝ) :
    Matrix.spectralNorm (qrOrth X) ≤ Real.sqrt k := by
  rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]
  intro v
  have hlin : (qrOrth X).toEuclideanLin v =
      ∑ j : Fin k, v.ofLp j • WithLp.toLp 2 ((qrOrth X).col j) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  calc ‖(qrOrth X).toEuclideanLin v‖
      = ‖∑ j : Fin k, v.ofLp j • WithLp.toLp 2 ((qrOrth X).col j)‖ := by rw [hlin]
    _ ≤ ∑ j : Fin k, ‖v.ofLp j • WithLp.toLp 2 ((qrOrth X).col j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin k, |v.ofLp j| * 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_col_qrOrth_le_one X j) (abs_nonneg _)
    _ = ∑ j : Fin k, |v.ofLp j| := by simp
    _ ≤ Real.sqrt k * ‖v‖ := by
        have hcs : (∑ j : Fin k, (1 : ℝ) * |v.ofLp j|) ^ 2 ≤
            (∑ _j : Fin k, (1 : ℝ) ^ 2) * ∑ j : Fin k, |v.ofLp j| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ |v.ofLp j|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          sq_abs] at hcs
        have hv2 : ∑ j : Fin k, v.ofLp j ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hv2] at hcs
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg (v.ofLp j)),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg k)]
        exact Real.sqrt_le_sqrt hcs

/-- Measurability of `qrOrth : Matrix m (Fin k) ℝ → Matrix m (Fin k) ℝ`. -/
theorem measurable_qrOrth {k : ℕ} :
    Measurable (qrOrth : Matrix m (Fin k) ℝ → Matrix m (Fin k) ℝ) := by
  let colMap : Matrix m (Fin k) ℝ → Fin k → EuclideanSpace ℝ m :=
    fun X l ↦ WithLp.toLp 2 (X.col l)
  have hcol : ∀ l : Fin k, Measurable (fun X : Matrix m (Fin k) ℝ ↦ colMap X l) := by
    intro l
    have hcont : Continuous (fun X : Matrix m (Fin k) ℝ ↦ colMap X l) := by
      refine (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp ?_
      exact continuous_pi fun i ↦ (continuous_apply l).comp (continuous_apply i)
    exact hcont.measurable
  have hgs : ∀ idx : ℕ, ∀ hidx : idx < k,
      Measurable (fun X : Matrix m (Fin k) ℝ ↦
        InnerProductSpace.gramSchmidt ℝ (colMap X) ⟨idx, hidx⟩) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      have heq : (fun X : Matrix m (Fin k) ℝ ↦
          InnerProductSpace.gramSchmidt ℝ (colMap X) ⟨idx, hidx⟩) =
          fun X ↦ colMap X ⟨idx, hidx⟩ -
            ∑ i ∈ Finset.Iio (⟨idx, hidx⟩ : Fin k),
              (inner ℝ (InnerProductSpace.gramSchmidt ℝ (colMap X) i) (colMap X ⟨idx, hidx⟩) /
                ‖InnerProductSpace.gramSchmidt ℝ (colMap X) i‖ ^ 2) •
                InnerProductSpace.gramSchmidt ℝ (colMap X) i := by
        ext X
        rw [InnerProductSpace.gramSchmidt_def]
        simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
      rw [heq]
      refine (hcol ⟨idx, hidx⟩).sub (Finset.measurable_sum _ fun i hi ↦ ?_)
      have hi_lt : (i : ℕ) < idx := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
      have hmi : Measurable (fun X : Matrix m (Fin k) ℝ ↦
          InnerProductSpace.gramSchmidt ℝ (colMap X) i) := by
        simpa using ih i.1 hi_lt i.2
      have hnum : Measurable (fun X : Matrix m (Fin k) ℝ ↦
          inner ℝ (InnerProductSpace.gramSchmidt ℝ (colMap X) i) (colMap X ⟨idx, hidx⟩)) :=
        continuous_inner.measurable.comp (hmi.prodMk (hcol ⟨idx, hidx⟩))
      have hden : Measurable (fun X : Matrix m (Fin k) ℝ ↦
          ‖InnerProductSpace.gramSchmidt ℝ (colMap X) i‖ ^ 2) :=
        (hmi.norm).pow_const 2
      exact (hnum.div hden).smul hmi
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have hgs_j : Measurable (fun X : Matrix m (Fin k) ℝ ↦
      InnerProductSpace.gramSchmidt ℝ (colMap X) j) := by
    simpa using hgs j.1 j.2
  have hnormed : Measurable (fun X : Matrix m (Fin k) ℝ ↦
      InnerProductSpace.gramSchmidtNormed ℝ (colMap X) j) := by
    simp only [InnerProductSpace.gramSchmidtNormed]
    exact (hgs_j.norm.inv).smul hgs_j
  have hproj : Continuous (fun v : EuclideanSpace ℝ m ↦ v.ofLp i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ))
  exact hproj.measurable.comp hnormed

/-- When the columns of `X : Matrix m (Fin k) ℝ` are linearly independent, `qrOrth X` has
orthonormal columns (`(qrOrth X).IsOrthonormalCols`). -/
theorem qrOrth_isOrthonormalCols {k : ℕ} {X : Matrix m (Fin k) ℝ}
    (hli : LinearIndependent ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l))) :
    (qrOrth X).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have horth : Orthonormal ℝ
      (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l))) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have hinner :
      inner ℝ
        (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) a)
        (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) b) =
        ((qrOrth X)ᵀ * qrOrth X) a b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.mul_apply, dotProduct, qrOrth_apply, mul_comm]
  rw [← hinner]
  by_cases hab : a = b
  · subst hab
    simp [horth.1 a]
  · simp [horth.2 hab, hab]

/-- One subspace iteration step of Algorithm 1: given `Y : Matrix n (Fin k) ℝ`, forms
$X = \mathrm{qrOrth}(W Y)$ and $Y' = W^T X$. -/
@[expose] noncomputable def rsiStep {k : ℕ} (W : Matrix m n ℝ) (Y : Matrix n (Fin k) ℝ) :
    Matrix m (Fin k) ℝ × Matrix n (Fin k) ℝ :=
  let X := qrOrth (W * Y)
  (X, Wᵀ * X)

/-- Definitional expansion of `rsiStep`. -/
theorem rsiStep_def {k : ℕ} (W : Matrix m n ℝ) (Y : Matrix n (Fin k) ℝ) :
    rsiStep W Y = (qrOrth (W * Y), Wᵀ * qrOrth (W * Y)) :=
  rfl

/-- The $q$-step Randomized Subspace Iteration loop (`Algorithm 1`, lines 253–258):
starts from $Y_0 = \Omega$ and applies `rsiStep W` repeatedly $q$ times. -/
@[expose] noncomputable def rsiLoop {k : ℕ} (W : Matrix m n ℝ) (Ω : Matrix n (Fin k) ℝ) :
    ℕ → Matrix m (Fin k) ℝ × Matrix n (Fin k) ℝ
  | 0 => (0, Ω)
  | t + 1 => rsiStep W (rsiLoop W Ω t).2

/-- Base case `rsiLoop W Ω 0 = (0, Ω)`. -/
@[simp, grind =]
theorem rsiLoop_zero {k : ℕ} (W : Matrix m n ℝ) (Ω : Matrix n (Fin k) ℝ) :
    rsiLoop W Ω 0 = (0, Ω) :=
  rfl

/-- Recursive step `rsiLoop W Ω (t + 1) = rsiStep W (rsiLoop W Ω t).2`. -/
@[simp, grind =]
theorem rsiLoop_succ {k : ℕ} (W : Matrix m n ℝ) (Ω : Matrix n (Fin k) ℝ) (t : ℕ) :
    rsiLoop W Ω (t + 1) = rsiStep W (rsiLoop W Ω t).2 :=
  rfl

private theorem measurable_matrix_mul_const {a b c : Type*} [Fintype b]
    (A : Matrix a b ℝ) : Measurable (fun B : Matrix b c ℝ ↦ A * B) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun x _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply x))

private theorem measurable_matrix_mul {a b c : Type*} [Fintype b] :
    Measurable (fun p : Matrix a b ℝ × Matrix b c ℝ ↦ p.1 * p.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun x _ ↦ ?_
  have h1 : Measurable (fun p : Matrix a b ℝ × Matrix b c ℝ ↦ p.1 i x) :=
    (measurable_pi_apply x).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun p : Matrix a b ℝ × Matrix b c ℝ ↦ p.2 x j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)
  exact h1.mul h2

private theorem measurable_matrix_transpose {a b : Type*} :
    Measurable (Matrix.transpose : Matrix a b ℝ → Matrix b a ℝ) :=
  Matrix.measurable_iff.mpr fun i j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)

/-- Measurability of the $q$-step RSI loop `(X_q, Y_q)` as a function of `Ω`. -/
theorem measurable_rsiLoop (W : Matrix m n ℝ) (k q : ℕ) :
    Measurable (fun Ω : Matrix n (Fin k) ℝ ↦ (rsiLoop W Ω q).1) ∧
      Measurable (fun Ω : Matrix n (Fin k) ℝ ↦ (rsiLoop W Ω q).2) := by
  induction q with
  | zero =>
      exact ⟨measurable_const, measurable_id⟩
  | succ t ih =>
      have hmul : Measurable (fun Ω : Matrix n (Fin k) ℝ ↦ W * (rsiLoop W Ω t).2) :=
        (measurable_matrix_mul_const W).comp ih.2
      have hX : Measurable (fun Ω : Matrix n (Fin k) ℝ ↦ qrOrth (W * (rsiLoop W Ω t).2)) :=
        measurable_qrOrth.comp hmul
      have hY : Measurable (fun Ω : Matrix n (Fin k) ℝ ↦
          Wᵀ * qrOrth (W * (rsiLoop W Ω t).2)) :=
        (measurable_matrix_mul_const Wᵀ).comp hX
      simpa [rsiLoop_succ, rsiStep_def] using ⟨hX, hY⟩

private theorem exists_matrix_rect_svd {k : ℕ} (A : Matrix (Fin k) n ℝ) :
    ∃ (U : Matrix (Fin k) (Fin k) ℝ) (V : Matrix n n ℝ) (σ : Fin k → ℝ),
      U.IsOrthonormalCols ∧
      (∀ a, (Vᵀ * V) a a = 1) ∧
      (∀ a b, a ≠ b → (Vᵀ * V) a b = 0) ∧
      (∀ j, 0 ≤ σ j) ∧
      A = U * (Matrix.of fun (j : Fin k) (c : n) ↦
        if (j : ℕ) = (Fintype.equivFin n c : ℕ) then σ j else 0) * Vᵀ := by
  classical
  let bn : OrthonormalBasis n ℝ (EuclideanSpace ℝ n) := EuclideanSpace.basisFun n ℝ
  let e : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) :=
    bn.reindex (Fintype.equivFin n)
  let f : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    EuclideanSpace.basisFun (Fin k) ℝ
  obtain ⟨Uop, Vop, hfac⟩ :=
    LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp A.toEuclideanLin e f
  let U : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix f.toBasis f.toBasis (Uop : _ →ₗ[ℝ] _)
  let Vt : Matrix n n ℝ := LinearMap.toMatrix bn.toBasis bn.toBasis (Vop : _ →ₗ[ℝ] _)
  let V : Matrix n n ℝ := Vtᵀ
  let σ : Fin k → ℝ := fun j ↦ A.toEuclideanLin.singularValues j
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hmat : ∀ x y, U x y = ⟪f x, Uop (f y)⟫_ℝ := by
      intro x y
      dsimp only [U]
      rw [LinearMap.toMatrix_apply, f.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        f.coe_toBasis]
      rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hmat]
    have hparseval := f.sum_inner_mul_inner (Uop (f a)) (Uop (f b))
    have hite : ⟪f a, f b⟫_ℝ = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab
        simp [f.orthonormal.1 a]
      · simp [f.orthonormal.2 hab, hab]
    rw [Uop.inner_map_map, hite] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [real_inner_comm (f x) (Uop (f a))]
  have hV_mat : ∀ p q, V p q = ⟪bn p, Vop.symm (bn q)⟫_ℝ := by
    intro p q
    change Vt q p = _
    dsimp only [Vt]
    rw [LinearMap.toMatrix_apply, bn.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      bn.coe_toBasis]
    calc ⟪bn q, (Vop : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) (bn p)⟫_ℝ
        = ⟪Vop (Vop.symm (bn q)), Vop (bn p)⟫_ℝ := by simp
      _ = ⟪Vop.symm (bn q), bn p⟫_ℝ := Vop.inner_map_map _ _
      _ = ⟪bn p, Vop.symm (bn q)⟫_ℝ := real_inner_comm _ _
  have hV_orth_entry : ∀ a b, (Vᵀ * V) a b = if a = b then 1 else 0 := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hV_mat]
    have hparseval := bn.sum_inner_mul_inner (Vop.symm (bn a)) (Vop.symm (bn b))
    have hite : ⟪bn a, bn b⟫_ℝ = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab
        simp [bn.orthonormal.1 a]
      · simp [bn.orthonormal.2 hab, hab]
    rw [Vop.symm.inner_map_map, hite] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [real_inner_comm (bn x) (Vop.symm (bn a))]
  have hV_diag : ∀ a, (Vᵀ * V) a a = 1 := fun a ↦ by simp [hV_orth_entry a a]
  have hV_off : ∀ a b, a ≠ b → (Vᵀ * V) a b = 0 := fun a b hab ↦ by
    simp [hV_orth_entry a b, hab]
  have hσ_nonneg : ∀ j, 0 ≤ σ j := fun j ↦ A.toEuclideanLin.singularValues_nonneg j
  let S : Matrix (Fin k) n ℝ := Matrix.of fun j c ↦
    if (j : ℕ) = (Fintype.equivFin n c : ℕ) then σ j else 0
  have hlin_eq : A.toEuclideanLin = (U * S * Vᵀ).toEuclideanLin := by
    apply bn.toBasis.ext
    intro c
    have hc_eq : bn.toBasis c = bn c := rfl
    rw [hc_eq]
    have hmul : (U * S * Vᵀ).toEuclideanLin =
        U.toEuclideanLin ∘ₗ S.toEuclideanLin ∘ₗ (Vᵀ).toEuclideanLin := by
      ext x i
      simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    have hU_lin : U.toEuclideanLin =
        (Uop : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    have hV_lin : (Vᵀ).toEuclideanLin = (Vop : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) := by
      have hVt : Vᵀ = Vt := Matrix.transpose_transpose Vt
      rw [hVt, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    have hS_bn : ∀ c' : n, S.toEuclideanLin (bn c') =
        Matrix.toLin e.toBasis f.toBasis
          (Matrix.of fun (j : Fin k) (i : Fin (Fintype.card n)) ↦
            if (j : ℕ) = i then A.toEuclideanLin.singularValues i else 0) (bn c') := by
      intro c'
      have he_eq : bn c' = e.toBasis (Fintype.equivFin n c') := by
        simp [e]
      have hbn_eq : bn c' = bn.toBasis c' := rfl
      conv_lhs => rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, hbn_eq]
      conv_rhs => rw [he_eq]
      rw [Matrix.toLin_self, Matrix.toLin_self]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [Matrix.of_apply, S]
      split_ifs with h
      · simp [σ, h]
      · rfl
    rw [hmul, LinearMap.comp_apply, LinearMap.comp_apply, hV_lin, hU_lin, hfac,
      LinearMap.comp_apply, LinearMap.comp_apply]
    congr 1
    have hVop_bn : (Vop : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) (bn c) =
        ∑ c' : n, ⟪bn c', Vop (bn c)⟫_ℝ • bn c' :=
      (bn.sum_repr' (Vop (bn c))).symm
    conv_lhs => rw [hVop_bn, map_sum]
    conv_rhs => rw [hVop_bn, map_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    simp only [map_smul]
    rw [hS_bn c']
    congr!
  exact ⟨U, V, σ, hU_orth, hV_diag, hV_off, hσ_nonneg, Matrix.toEuclideanLin.injective hlin_eq⟩

/-- Factors produced by a rank-`k` randomized SVD / RSI decomposition (`Algorithm 1` and
Section 2/3):
$\widetilde{U} \in \mathbb{R}^{m \times k}$, $\widetilde{S} \in \mathbb{R}^{k \times n}$
(with diagonal singular values `singularValues : Fin k → ℝ`), and $\widetilde{V}$, together
with the intermediate $\hat{U} \in \mathbb{R}^{k \times k}$ from $\mathrm{svd}(Y^T)$. -/
structure LowRankSVDFactors (m n : Type*) (k : ℕ) where
  /-- Orthogonal `k × k` left singular matrix $\hat{U}$ of $Y^T$. -/
  uHat : Matrix (Fin k) (Fin k) ℝ
  /-- Left singular factor $\widetilde{U} = X \hat{U} \in \mathbb{R}^{m \times k}$. -/
  uTilde : Matrix m (Fin k) ℝ
  /-- Nonnegative singular values $\widetilde{s}_1, \dots, \widetilde{s}_k \ge 0$ of $Y^T$
  (zero-padded beyond $\dim n$). -/
  singularValues : Fin k → ℝ
  /-- Rectangular singular value matrix $\widetilde{S} \in \mathbb{R}^{k \times n}$ of $Y^T$. -/
  sTilde : Matrix (Fin k) n ℝ
  /-- Full orthogonal `n × n` right singular matrix of $Y^T$. -/
  vFull : Matrix n n ℝ
  /-- Economy `n × k` right singular matrix $\widetilde{V} \in \mathbb{R}^{n \times k}$
  (first `k` columns of `vFull`, zero-padded beyond $\dim n$). -/
  vTilde : Matrix n (Fin k) ℝ

/-- Reconstructed rank-`k` matrix $\widetilde{U} \widetilde{S} \widetilde{V}_{\mathrm{full}}^T$
from `LowRankSVDFactors`. -/
@[expose] noncomputable def LowRankSVDFactors.reconstruct {k : ℕ}
    (F : LowRankSVDFactors m n k) : Matrix m n ℝ :=
  F.uTilde * F.sTilde * F.vFullᵀ

omit [Fintype m] in
/-- Definitional expansion of `LowRankSVDFactors.reconstruct`. -/
theorem LowRankSVDFactors.reconstruct_def {k : ℕ} (F : LowRankSVDFactors m n k) :
    F.reconstruct = F.uTilde * F.sTilde * F.vFullᵀ :=
  rfl

/-- Balanced left factor $A = \widetilde{U} \widetilde{S}^{1/2} \in \mathbb{R}^{m \times k}$
from Section 3 (`example_doublecolumn.tex`, line 227). -/
@[expose] noncomputable def LowRankSVDFactors.leftHalfFactor {k : ℕ}
    (F : LowRankSVDFactors m n k) : Matrix m (Fin k) ℝ :=
  F.uTilde * Matrix.diagonal (fun j ↦ Real.sqrt (F.singularValues j))

omit [Fintype m] [Fintype n] in
/-- Definitional expansion of `LowRankSVDFactors.leftHalfFactor`. -/
theorem LowRankSVDFactors.leftHalfFactor_def {k : ℕ} (F : LowRankSVDFactors m n k) :
    F.leftHalfFactor = F.uTilde * Matrix.diagonal (fun j ↦ Real.sqrt (F.singularValues j)) :=
  rfl

/-- Balanced right factor $B = \widetilde{S}^{1/2} \widetilde{V}^T \in \mathbb{R}^{k \times n}$
from Section 3 (`example_doublecolumn.tex`, line 227). -/
@[expose] noncomputable def LowRankSVDFactors.rightHalfFactor {k : ℕ}
    (F : LowRankSVDFactors m n k) : Matrix (Fin k) n ℝ :=
  Matrix.diagonal (fun j ↦ Real.sqrt (F.singularValues j)) * F.vTildeᵀ

omit [Fintype m] [Fintype n] in
/-- Definitional expansion of `LowRankSVDFactors.rightHalfFactor`. -/
theorem LowRankSVDFactors.rightHalfFactor_def {k : ℕ} (F : LowRankSVDFactors m n k) :
    F.rightHalfFactor = Matrix.diagonal (fun j ↦ Real.sqrt (F.singularValues j)) * F.vTildeᵀ :=
  rfl

private noncomputable def svdFactorsOfPair {k : ℕ} (X : Matrix m (Fin k) ℝ)
    (Y : Matrix n (Fin k) ℝ) : LowRankSVDFactors m n k := by
  classical
  let h := exists_matrix_rect_svd Yᵀ
  let uHat := h.choose
  let vFull := h.choose_spec.choose
  let σRaw := h.choose_spec.choose_spec.choose
  let σ : Fin k → ℝ := fun j ↦ if (j : ℕ) < Fintype.card n then σRaw j else 0
  let sTilde : Matrix (Fin k) n ℝ := Matrix.of fun j c ↦
    if (j : ℕ) = (Fintype.equivFin n c : ℕ) then σRaw j else 0
  let vTilde : Matrix n (Fin k) ℝ := Matrix.of fun c j ↦
    if hjn : (j : ℕ) < Fintype.card n then vFull c ((Fintype.equivFin n).symm ⟨j, hjn⟩) else 0
  exact ⟨uHat, X * uHat, σ, sTilde, vFull, vTilde⟩

omit [Fintype m] in
private theorem svdFactorsOfPair_spec {k : ℕ} (X : Matrix m (Fin k) ℝ)
    (Y : Matrix n (Fin k) ℝ) :
    let F := svdFactorsOfPair X Y
    F.uHat.IsOrthonormalCols ∧
    (∀ a, (F.vFullᵀ * F.vFull) a a = 1) ∧
    (∀ a b, a ≠ b → (F.vFullᵀ * F.vFull) a b = 0) ∧
    (∀ j, 0 ≤ F.singularValues j) ∧
    (k ≤ Fintype.card n → F.vTilde.IsOrthonormalCols) ∧
    F.uTilde = X * F.uHat ∧
    F.reconstruct = X * Yᵀ ∧
    F.reconstruct = F.uTilde * Matrix.diagonal F.singularValues * F.vTildeᵀ ∧
    F.reconstruct = F.leftHalfFactor * F.rightHalfFactor := by
  classical
  dsimp only [svdFactorsOfPair]
  set h := exists_matrix_rect_svd Yᵀ
  set uHat := h.choose
  set vFull := h.choose_spec.choose
  set σRaw := h.choose_spec.choose_spec.choose
  obtain ⟨huHat, hvFull_diag, hvFull_off, hσRaw, hsvd⟩ := h.choose_spec.choose_spec.choose_spec
  have hvFull_diag' : ∀ a, (vFullᵀ * vFull) a a = 1 := hvFull_diag
  have hvFull_off' : ∀ a b, a ≠ b → (vFullᵀ * vFull) a b = 0 := hvFull_off
  let σ : Fin k → ℝ := fun j ↦ if (j : ℕ) < Fintype.card n then σRaw j else 0
  let sTilde : Matrix (Fin k) n ℝ := Matrix.of fun j c ↦
    if (j : ℕ) = (Fintype.equivFin n c : ℕ) then σRaw j else 0
  let vTilde : Matrix n (Fin k) ℝ := Matrix.of fun c j ↦
    if hjn : (j : ℕ) < Fintype.card n then vFull c ((Fintype.equivFin n).symm ⟨j, hjn⟩) else 0
  have hσ_nn : ∀ j, 0 ≤ σ j := fun j ↦ by
    dsimp [σ]
    split_ifs
    · exact hσRaw j
    · exact le_rfl
  have hvTilde_orth : k ≤ Fintype.card n → vTilde.IsOrthonormalCols := by
    intro hk
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have ha : (a : ℕ) < Fintype.card n := lt_of_lt_of_le a.isLt hk
    have hb : (b : ℕ) < Fintype.card n := lt_of_lt_of_le b.isLt hk
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hsum : (∑ x : n, vTilde x a * vTilde x b) =
        (vFullᵀ * vFull) ((Fintype.equivFin n).symm ⟨a, ha⟩)
          ((Fintype.equivFin n).symm ⟨b, hb⟩) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [vTilde, ha, hb]
    rw [hsum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      exact hvFull_diag' ((Fintype.equivFin n).symm ⟨a, ha⟩)
    · have hne : (Fintype.equivFin n).symm ⟨a, ha⟩ ≠ (Fintype.equivFin n).symm ⟨b, hb⟩ := by
        intro heq
        apply hab
        have hfin : (⟨a, ha⟩ : Fin (Fintype.card n)) = ⟨b, hb⟩ :=
          (Fintype.equivFin n).symm.injective heq
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      simp only [hab, ↓reduceIte]
      exact hvFull_off' _ _ hne
  have hsV_eq : sTilde * vFullᵀ = Matrix.diagonal σ * vTildeᵀ := by
    ext j c
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, sTilde, σ, vTilde]
    by_cases hjn : (j : ℕ) < Fintype.card n
    · rw [Finset.sum_eq_single ((Fintype.equivFin n).symm ⟨j, hjn⟩)]
      · simp [hjn]
      · intro b _ hb
        have hne : (j : ℕ) ≠ (Fintype.equivFin n b : ℕ) := by
          intro heq
          apply hb
          apply (Fintype.equivFin n).injective
          ext
          simpa using heq.symm
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hzero : ∀ b : n, (if (j : ℕ) = (Fintype.equivFin n b : ℕ) then σRaw j else 0) *
          vFull c b = 0 := by
        intro b
        have hne : (j : ℕ) ≠ (Fintype.equivFin n b : ℕ) := by
          have hlt := (Fintype.equivFin n b).isLt
          omega
        simp [hne]
      simp [hjn, hzero]
  have hrec_XY : (⟨uHat, X * uHat, σ, sTilde, vFull, vTilde⟩ :
      LowRankSVDFactors m n k).reconstruct = X * Yᵀ := by
    rw [LowRankSVDFactors.reconstruct_def]
    calc (X * uHat) * sTilde * vFullᵀ
        = X * (uHat * sTilde * vFullᵀ) := by simp only [Matrix.mul_assoc]
      _ = X * Yᵀ := by rw [← hsvd]
  have hrec_diag : (⟨uHat, X * uHat, σ, sTilde, vFull, vTilde⟩ :
      LowRankSVDFactors m n k).reconstruct =
      (X * uHat) * Matrix.diagonal σ * vTildeᵀ := by
    rw [LowRankSVDFactors.reconstruct_def, Matrix.mul_assoc, hsV_eq, ← Matrix.mul_assoc]
  have hrec_half : (⟨uHat, X * uHat, σ, sTilde, vFull, vTilde⟩ :
      LowRankSVDFactors m n k).reconstruct =
      (⟨uHat, X * uHat, σ, sTilde, vFull, vTilde⟩ :
        LowRankSVDFactors m n k).leftHalfFactor *
      (⟨uHat, X * uHat, σ, sTilde, vFull, vTilde⟩ :
        LowRankSVDFactors m n k).rightHalfFactor := by
    rw [hrec_diag, LowRankSVDFactors.leftHalfFactor_def, LowRankSVDFactors.rightHalfFactor_def]
    simp only [Matrix.mul_assoc]
    conv_rhs => rw [← Matrix.mul_assoc (Matrix.diagonal _)]
    refine congrArg (fun M ↦ X * (uHat * (M * vTildeᵀ))) ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hσ_nn i)]
    · simp [hij]
  exact ⟨huHat, hvFull_diag, hvFull_off, hσ_nn, hvTilde_orth, rfl, hrec_XY, hrec_diag, hrec_half⟩

/-- Full output factors $(\widetilde{U}, \widetilde{S}, \widetilde{V})$ of Algorithm 1 (RSI),
explicitly performing the final SVD step
$[\hat{U}, \widetilde{S}, \widetilde{V}] = \mathrm{svd}(Y_q^T)$
and $\widetilde{U} = X_q \hat{U}$ (`example_doublecolumn.tex`, lines 259–261). -/
noncomputable def rsiFactors (W : Matrix m n ℝ) (k q : ℕ)
    (Ω : Matrix n (Fin k) ℝ) : LowRankSVDFactors m n k :=
  let pair := rsiLoop W Ω q
  svdFactorsOfPair pair.1 pair.2

/-- Left singular factor identity $\widetilde{U} = X_q \hat{U}$ for Algorithm 1. -/
theorem rsiFactors_uTilde_eq (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    (rsiFactors W k q Ω).uTilde = (rsiLoop W Ω q).1 * (rsiFactors W k q Ω).uHat := by
  rw [rsiFactors]
  exact (svdFactorsOfPair_spec (rsiLoop W Ω q).1 (rsiLoop W Ω q).2).2.2.2.2.2.1

/-- Nonnegativity of the singular values returned by Algorithm 1. -/
theorem rsiFactors_singularValues_nonneg (W : Matrix m n ℝ) (k q : ℕ)
    (Ω : Matrix n (Fin k) ℝ) (j : Fin k) :
    0 ≤ (rsiFactors W k q Ω).singularValues j :=
  (svdFactorsOfPair_spec (rsiLoop W Ω q).1 (rsiLoop W Ω q).2).2.2.2.1 j

/-- When $q \ge 1$ and $W Y_{q-1}$ has linearly independent columns, the left singular factor
$\widetilde{U} = X_q \hat{U}$ returned by Algorithm 1 has orthonormal columns. -/
theorem rsiFactors_uTilde_isOrthonormalCols (W : Matrix m n ℝ) (k : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (Ω : Matrix n (Fin k) ℝ)
    (hli : LinearIndependent ℝ
      (fun l : Fin k ↦ WithLp.toLp 2 ((W * (rsiLoop W Ω (q - 1)).2).col l))) :
    (rsiFactors W k q Ω).uTilde.IsOrthonormalCols := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
  have hX : (rsiLoop W Ω (t + 1)).1.IsOrthonormalCols := by
    simpa [rsiLoop_succ, rsiStep_def] using qrOrth_isOrthonormalCols hli
  have huHat : (rsiFactors W k (t + 1) Ω).uHat.IsOrthonormalCols := by
    rw [rsiFactors]
    exact (svdFactorsOfPair_spec (rsiLoop W Ω (t + 1)).1 (rsiLoop W Ω (t + 1)).2).1
  rw [rsiFactors_uTilde_eq]
  rw [Matrix.isOrthonormalCols_iff] at hX huHat ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rsiLoop W Ω (t + 1)).1ᵀ,
    hX, Matrix.one_mul, huHat]

/-- When $k \le |n|$, the economy right singular matrix $\widetilde{V} \in \mathbb{R}^{n \times k}$
returned by Algorithm 1 has orthonormal columns. -/
theorem rsiFactors_vTilde_isOrthonormalCols (W : Matrix m n ℝ) (k q : ℕ)
    (Ω : Matrix n (Fin k) ℝ) (hk : k ≤ Fintype.card n) :
    (rsiFactors W k q Ω).vTilde.IsOrthonormalCols :=
  (svdFactorsOfPair_spec (rsiLoop W Ω q).1 (rsiLoop W Ω q).2).2.2.2.2.1 hk

/-- Rank-$k$ low-rank approximation $\widetilde{W} = \widetilde{U} \widetilde{S} \widetilde{V}^T$
produced by Algorithm 1 (Randomized Subspace Iteration) with target rank `k`, iteration count `q`,
and random test matrix `Ω`, via the final SVD step $[\hat{U}, \widetilde{S}, \widetilde{V}] =
\mathrm{svd}(Y_q^T)$ and $\widetilde{U} = X_q \hat{U}$. -/
@[expose] noncomputable def rsiApprox (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    Matrix m n ℝ :=
  (rsiFactors W k q Ω).reconstruct

/-- Definitional expansion of `rsiApprox` in terms of `rsiFactors`. -/
theorem rsiApprox_def (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k q Ω = (rsiFactors W k q Ω).reconstruct :=
  rfl

/-- Algebraic reduction of Algorithm 1's output $\widetilde{U} \widetilde{S} \widetilde{V}^T$
to $X_q Y_q^T$. -/
theorem rsiApprox_eq_mul_transpose (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k q Ω = (rsiLoop W Ω q).1 * (rsiLoop W Ω q).2ᵀ :=
  (svdFactorsOfPair_spec (rsiLoop W Ω q).1 (rsiLoop W Ω q).2).2.2.2.2.2.2.1

/-- Balanced $S^{1/2}$ factorization of `rsiApprox` from Section 3 (`example_doublecolumn.tex`,
line 227):
$$\widetilde{W} = (\widetilde{U}\widetilde{S}^{1/2})(\widetilde{S}^{1/2}\widetilde{V}^T).$$ -/
theorem rsiApprox_eq_leftHalfFactor_mul_rightHalfFactor (W : Matrix m n ℝ) (k q : ℕ)
    (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k q Ω =
      (rsiFactors W k q Ω).leftHalfFactor * (rsiFactors W k q Ω).rightHalfFactor :=
  (svdFactorsOfPair_spec (rsiLoop W Ω q).1 (rsiLoop W Ω q).2).2.2.2.2.2.2.2.2

/-- Independent Randomized SVD (RSVD) factors from Section 2 (`example_doublecolumn.tex`,
lines 207–218): $X_0 = W \Omega$, $X = \mathrm{qrOrth}(X_0)$, $Y = W^T X$,
$[\hat{U}, \widetilde{S}, \widetilde{V}] = \mathrm{svd}(Y^T)$, $\widetilde{U} = X \hat{U}$. -/
noncomputable def rsvdFactors (W : Matrix m n ℝ) (k : ℕ)
    (Ω : Matrix n (Fin k) ℝ) : LowRankSVDFactors m n k :=
  let X₀ := W * Ω
  let X := qrOrth X₀
  let Y := Wᵀ * X
  svdFactorsOfPair X Y

/-- Standard Randomized SVD (RSVD) rank-$k$ approximation $\widetilde{W}_k =
\widetilde{U}\widetilde{S}\widetilde{V}^T$ from Section 2 (`example_doublecolumn.tex`,
lines 207–218). -/
@[expose] noncomputable def rsvdApprox (W : Matrix m n ℝ) (k : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    Matrix m n ℝ :=
  (rsvdFactors W k Ω).reconstruct

/-- Definitional expansion of `rsvdApprox`. -/
theorem rsvdApprox_def (W : Matrix m n ℝ) (k : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    rsvdApprox W k Ω = (rsvdFactors W k Ω).reconstruct :=
  rfl

/-- At iteration count $q = 1$, Algorithm 1's factors match those of Section 2's RSVD. -/
theorem rsiFactors_one_eq_rsvdFactors (W : Matrix m n ℝ) (k : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    rsiFactors W k 1 Ω = rsvdFactors W k Ω := by
  simp only [rsiFactors, rsiLoop_succ, rsiLoop_zero, rsiStep_def, rsvdFactors]

/-- Randomized Subspace Iteration (Algorithm 1) with $q = 1$ equals standard RSVD
(`example_doublecolumn.tex`, line 246). -/
theorem rsiApprox_one_eq_rsvdApprox (W : Matrix m n ℝ) (k : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k 1 Ω = rsvdApprox W k Ω := by
  rw [rsiApprox_def, rsvdApprox_def, rsiFactors_one_eq_rsvdFactors]

/-- For every $q \ge 1$, the RSI approximant equals the orthogonal subspace projection
$X_q X_q^T W$ onto the column space of $X_q$. -/
theorem rsiApprox_eq_proj_mul (W : Matrix m n ℝ) (k : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k q Ω = (rsiLoop W Ω q).1 * (rsiLoop W Ω q).1ᵀ * W := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
  rw [rsiApprox_eq_mul_transpose]
  simp [rsiLoop_succ, rsiStep_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The matrix returned by Algorithm 1 has rank at most `k`:
$\mathrm{rank}(\widetilde{W}) \le k$. -/
theorem rank_rsiApprox_le (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    (rsiApprox W k q Ω).rank ≤ k := by
  rw [rsiApprox_eq_mul_transpose]
  calc ((rsiLoop W Ω q).1 * (rsiLoop W Ω q).2ᵀ).rank
      ≤ (rsiLoop W Ω q).1.rank := Matrix.rank_mul_le_left _ _
    _ = Module.finrank ℝ (LinearMap.range (rsiLoop W Ω q).1.toEuclideanLin) :=
        Matrix.rank_eq_finrank_range_toEuclideanLin _
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
        LinearMap.finrank_range_le _
    _ = k := by simp

/-- Algorithm 1 produces an explicit balanced rank-$k$ factorization $\widetilde{W} = A B$
with $A = \widetilde{U}\widetilde{S}^{1/2} \in \mathbb{R}^{m \times k}$ and
$B = \widetilde{S}^{1/2}\widetilde{V}^T \in \mathbb{R}^{k \times n}$. -/
theorem exists_factorization_rsiApprox (W : Matrix m n ℝ) (k q : ℕ)
    (Ω : Matrix n (Fin k) ℝ) :
    ∃ (A : Matrix m (Fin k) ℝ) (B : Matrix (Fin k) n ℝ), rsiApprox W k q Ω = A * B :=
  ⟨(rsiFactors W k q Ω).leftHalfFactor, (rsiFactors W k q Ω).rightHalfFactor,
    rsiApprox_eq_leftHalfFactor_mul_rightHalfFactor W k q Ω⟩

/-- Measurability of `Ω ↦ rsiApprox W k q Ω` on `Matrix n (Fin k) ℝ`. -/
theorem measurable_rsiApprox (W : Matrix m n ℝ) (k q : ℕ) :
    Measurable (fun Ω : Matrix n (Fin k) ℝ ↦ rsiApprox W k q Ω) := by
  have heq : (fun Ω : Matrix n (Fin k) ℝ ↦ rsiApprox W k q Ω) =
      fun Ω ↦ (rsiLoop W Ω q).1 * (rsiLoop W Ω q).2ᵀ := by
    funext Ω
    exact rsiApprox_eq_mul_transpose W k q Ω
  rw [heq]
  have hloop := measurable_rsiLoop W k q
  have hT : Measurable (fun Ω : Matrix n (Fin k) ℝ ↦ (rsiLoop W Ω q).2ᵀ) :=
    measurable_matrix_transpose.comp hloop.2
  exact measurable_matrix_mul.comp (hloop.1.prodMk hT)

/-- Uniform spectral norm bound on `rsiApprox W k q Ω`: for every `W`, `k`, `q`, `Ω`,
$\|\mathrm{rsiApprox}\,W\,k\,q\,\Omega\|_2 \le k \, \|W\|_2$. -/
theorem spectralNorm_rsiApprox_le [DecidableEq n] (W : Matrix m n ℝ) (k q : ℕ)
    (Ω : Matrix n (Fin k) ℝ) :
    Matrix.spectralNorm (rsiApprox W k q Ω) ≤ (k : ℝ) * Matrix.spectralNorm W := by
  classical
  by_cases hq : q = 0
  · subst hq
    rw [rsiApprox_eq_mul_transpose, rsiLoop_zero]
    simp only [Matrix.zero_mul, Matrix.spectralNorm_zero]
    exact mul_nonneg (Nat.cast_nonneg k) (Matrix.spectralNorm_nonneg W)
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    rw [rsiApprox_eq_proj_mul W k hq1]
    have hX : (rsiLoop W Ω (t + 1)).1 = qrOrth (W * (rsiLoop W Ω t).2) := by
      simp [rsiLoop_succ, rsiStep_def]
    calc Matrix.spectralNorm ((rsiLoop W Ω (t + 1)).1 * (rsiLoop W Ω (t + 1)).1ᵀ * W)
        ≤ Matrix.spectralNorm ((rsiLoop W Ω (t + 1)).1 * (rsiLoop W Ω (t + 1)).1ᵀ) *
            Matrix.spectralNorm W :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm (rsiLoop W Ω (t + 1)).1 *
            Matrix.spectralNorm (rsiLoop W Ω (t + 1)).1ᵀ) * Matrix.spectralNorm W :=
          mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg W)
      _ = (Matrix.spectralNorm (rsiLoop W Ω (t + 1)).1) ^ 2 * Matrix.spectralNorm W := by
          rw [Matrix.spectralNorm_transpose, sq]
      _ ≤ (Real.sqrt k) ^ 2 * Matrix.spectralNorm W := by
          rw [hX]
          have hqr := spectralNorm_qrOrth_le (W * (rsiLoop W Ω t).2)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hqr 2)
            (Matrix.spectralNorm_nonneg W)
      _ = (k : ℝ) * Matrix.spectralNorm W := by
          rw [Real.sq_sqrt (Nat.cast_nonneg k)]

end AlgorithmRSI

end

end Papers.arxiv_2604_02659
