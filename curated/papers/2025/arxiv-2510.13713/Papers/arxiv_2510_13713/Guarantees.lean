module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Roux, Max Zimmer, Alexandre
   d'Aspremont, Sebastian Pokutta, "Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe",
   arXiv:2510.13713 (v1), https://arxiv.org/abs/2510.13713v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2510_13713.TopK
public import Papers.arxiv_2510_13713.Objective
public import Papers.arxiv_2510_13713.Algorithm
public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Spectral Bounds, Rounding Suboptimality, and Frank–Wolfe Convergence Guarantees

Formalizes the theoretical guarantees for SparseFW layerwise neural network pruning:
- top eigenvalue $\lambda_{\max}(Q)$ and spectral quadratic/bilinear bounds for real Hermitian
  positive semidefinite matrices `Q`;
- top-$k$ binary rounding `roundTopK` and rounding residual $\tau$, culminating in the formal
  rounding suboptimality bounds (`lem:sparsefw-optimality-formal`, `eq:general-bound`,
  `eq:loose-bound`);
- Jaggi curvature `4 * k * λ_max(Q)` of `rowPruningLoss w · X` on `cappedSimplex n k`,
  $O(1/T)$ Frank–Wolfe convergence, and the end-to-end SparseFW suboptimality bound
  (`lem:sparsefw-optimality-informal`).

## Main declarations

- `Papers.arxiv_2510_13713.maxEigenvalue`: largest eigenvalue $\lambda_{\max}(Q)$ of a real
  Hermitian matrix.
- `Papers.arxiv_2510_13713.dotProduct_mulVec_le_maxEigenvalue`,
  `Papers.arxiv_2510_13713.sum_mulVec_sq_le_maxEigenvalue_sq`,
  `Papers.arxiv_2510_13713.abs_dotProduct_mulVec_le_maxEigenvalue`: spectral quadratic and
  bilinear bounds for positive semidefinite matrices.
- `Papers.arxiv_2510_13713.roundTopK` and `Papers.arxiv_2510_13713.roundingResidual`: top-$k$
  thresholding mask $\widehat{m}$ and residual mass $\tau = \sum_{j \notin \mathrm{topk}(m)} m_j$.
- `Papers.arxiv_2510_13713.rounding_suboptimality_le`,
  `Papers.arxiv_2510_13713.rounding_suboptimality_high_sparsity_le`, and
  `Papers.arxiv_2510_13713.rounding_diff_loose_le`: formal rounding suboptimality bounds in the
  general, $\ge 50\%$ sparsity, and hypothesis-minimal capped-simplex regimes.
- `Papers.arxiv_2510_13713.rowPruningLoss_hasJaggiCurvatureOn`: Jaggi curvature
  $4 k \lambda_{\max}(Q)$ on `cappedSimplex n k`.
- `Papers.arxiv_2510_13713.rowPruningLoss_frankWolfe_sub_le` and
  `Papers.arxiv_2510_13713.sparseFW_end_to_end_suboptimality_le`: Frank–Wolfe optimization
  rate and end-to-end rounded suboptimality guarantee.

## Source correspondence

- `main.tex` (`lem:sparsefw-optimality-informal`, Section 4,
  `lem:sparsefw-optimality-formal`, `eq:general-bound`, `eq:loose-bound`, Appendix E,
  `arXiv:2510.13713v1`).

## Formalization notes

- See `Papers/arxiv_2510_13713/README.md` (`## Formalization Notes`) for the Frank–Wolfe
  convergence constant `8 * k / (T + 2) ≤ 8 * k / T` versus the informal `k / T` written in
  `main.tex:718`.
-/

public section

namespace Papers.arxiv_2510_13713

open scoped BigOperators Matrix

section SpectralBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Largest eigenvalue $\lambda_{\max}(Q)$ of a real Hermitian matrix `Q : Matrix n n ℝ`, defined as
`0` when `n` is empty. -/
noncomputable def maxEigenvalue {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) : ℝ :=
  by
    classical
    exact if h : Nonempty n then
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr h) hQ.eigenvalues
    else 0

/-- Every eigenvalue of a real Hermitian matrix `Q` is bounded above by `maxEigenvalue hQ`. -/
theorem eigenvalues_le_maxEigenvalue {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (i : n) :
    hQ.eigenvalues i ≤ maxEigenvalue hQ := by
  classical
  unfold maxEigenvalue
  split_ifs with h
  · exact Finset.le_sup' hQ.eigenvalues (Finset.mem_univ i)
  · exact False.elim (h ⟨i⟩)

/-- For a real positive semidefinite matrix `Q`, `0 ≤ maxEigenvalue`. -/
theorem maxEigenvalue_nonneg {Q : Matrix n n ℝ} (hQ_psd : Q.PosSemidef) :
    0 ≤ maxEigenvalue hQ_psd.isHermitian := by
  classical
  unfold maxEigenvalue
  split_ifs with h
  · obtain ⟨i⟩ := h
    exact (hQ_psd.eigenvalues_nonneg i).trans (Finset.le_sup' _ (Finset.mem_univ i))
  · exact le_rfl

/-- Compatibility with `PaperLib`'s `Matrix.IsHermitian.maxEigenvalue` on nonempty index
types. -/
theorem maxEigenvalue_eq_isHermitian_maxEigenvalue [Nonempty n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) :
    maxEigenvalue hQ = hQ.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · unfold maxEigenvalue
    split_ifs
    exact Finset.sup'_le _ _ fun i _ ↦ hQ.eigenvalues_le_maxEigenvalue i
  · obtain ⟨i, hi⟩ := hQ.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi]
    exact eigenvalues_le_maxEigenvalue hQ i

/-- Quadratic upper bound `vᵀ Q v ≤ λ_max(Q) ‖v‖_2^2` for a real positive semidefinite
matrix `Q`. -/
theorem dotProduct_mulVec_le_maxEigenvalue {Q : Matrix n n ℝ} (hQ_psd : Q.PosSemidef)
    (v : n → ℝ) :
    v ⬝ᵥ (Q *ᵥ v) ≤ maxEigenvalue hQ_psd.isHermitian * ∑ j : n, v j ^ 2 := by
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · simp [dotProduct]
  · have hv : v ⬝ᵥ v = ∑ j : n, v j ^ 2 := by simp [dotProduct, sq]
    rw [maxEigenvalue_eq_isHermitian_maxEigenvalue hQ_psd.isHermitian, ← hv]
    exact hQ_psd.isHermitian.dotProduct_le_maxEigenvalue_mul v

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm quadratic bound `‖Q v‖_2^2 ≤ λ_max(Q)^2 ‖v‖_2^2` for a real positive
semidefinite matrix `Q`. -/
theorem sum_mulVec_sq_le_maxEigenvalue_sq {Q : Matrix n n ℝ} (hQ_psd : Q.PosSemidef)
    (v : n → ℝ) :
    ∑ j : n, (Q *ᵥ v) j ^ 2 ≤ (maxEigenvalue hQ_psd.isHermitian) ^ 2 * ∑ j : n, v j ^ 2 := by
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · simp
  · have hnorm_v : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = ∑ j : n, v j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hnorm_Qv : ‖(WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ n)‖ ^ 2 =
        ∑ j : n, (Q *ᵥ v) j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hle : ‖(WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ n)‖ ≤
        maxEigenvalue hQ_psd.isHermitian * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
      have hclm := (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm (WithLp.toLp 2 v)
      rwa [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM,
        hQ_psd.l2_opNorm_eq_maxEigenvalue,
        ← maxEigenvalue_eq_isHermitian_maxEigenvalue hQ_psd.isHermitian] at hclm
    rw [← hnorm_Qv, ← hnorm_v]
    calc
      ‖(WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ n)‖ ^ 2 ≤
          (maxEigenvalue hQ_psd.isHermitian * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (maxEigenvalue hQ_psd.isHermitian) ^ 2 *
            ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 := mul_pow _ _ 2

/-- Bilinear spectral bound `|zᵀ Q v| ≤ λ_max(Q) ‖z‖_2 ‖v‖_2` for a real positive semidefinite
matrix `Q`. -/
theorem abs_dotProduct_mulVec_le_maxEigenvalue {Q : Matrix n n ℝ} (hQ_psd : Q.PosSemidef)
    (z v : n → ℝ) :
    |z ⬝ᵥ (Q *ᵥ v)| ≤
      maxEigenvalue hQ_psd.isHermitian *
        Real.sqrt (∑ j : n, z j ^ 2) * Real.sqrt (∑ j : n, v j ^ 2) := by
  set lamMax := maxEigenvalue hQ_psd.isHermitian
  have hlam_nn : 0 ≤ lamMax := maxEigenvalue_nonneg hQ_psd
  have hcs :
      ∑ j : n, |z j| * |(Q *ᵥ v) j| ≤
        Real.sqrt (∑ j : n, z j ^ 2) * Real.sqrt (∑ j : n, (Q *ᵥ v) j ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ |z j|) (fun j ↦ |(Q *ᵥ v) j|)
    simpa only [sq_abs] using h
  have hQv_sqrt :
      Real.sqrt (∑ j : n, (Q *ᵥ v) j ^ 2) ≤ lamMax * Real.sqrt (∑ j : n, v j ^ 2) := by
    calc
      Real.sqrt (∑ j : n, (Q *ᵥ v) j ^ 2) ≤
          Real.sqrt (lamMax ^ 2 * ∑ j : n, v j ^ 2) :=
        Real.sqrt_le_sqrt (sum_mulVec_sq_le_maxEigenvalue_sq hQ_psd v)
      _ = Real.sqrt (lamMax ^ 2) * Real.sqrt (∑ j : n, v j ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
      _ = lamMax * Real.sqrt (∑ j : n, v j ^ 2) := by
        rw [Real.sqrt_sq hlam_nn]
  calc
    |z ⬝ᵥ (Q *ᵥ v)| ≤ ∑ j : n, |z j * (Q *ᵥ v) j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |z j| * |(Q *ᵥ v) j| := by
      refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ Real.sqrt (∑ j : n, z j ^ 2) * Real.sqrt (∑ j : n, (Q *ᵥ v) j ^ 2) := hcs
    _ ≤ Real.sqrt (∑ j : n, z j ^ 2) * (lamMax * Real.sqrt (∑ j : n, v j ^ 2)) :=
      mul_le_mul_of_nonneg_left hQv_sqrt (Real.sqrt_nonneg _)
    _ = lamMax * Real.sqrt (∑ j : n, z j ^ 2) * Real.sqrt (∑ j : n, v j ^ 2) := by ring

end SpectralBounds

section RoundingGuarantees

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Top-$k$ binary rounding $\widehat{m} = \mathbf{1}\{j \in \mathrm{topk}(m)\}$ of a relaxed
mask `m : n → ℝ`. -/
noncomputable def roundTopK (k : ℕ) (m : n → ℝ) : n → ℝ :=
  topKIndicator k m

/-- Defining formula for `roundTopK`. -/
theorem roundTopK_def (k : ℕ) (m : n → ℝ) : roundTopK k m = topKIndicator k m := by
  unfold roundTopK
  rfl

/-- Evaluation of `roundTopK`. -/
@[simp, grind =]
theorem roundTopK_apply (k : ℕ) (m : n → ℝ) (j : n) :
    roundTopK k m j = topKIndicator k m j := by
  unfold roundTopK
  rfl

/-- Rounding residual $\tau = \sum_{j \notin \mathrm{topk}(m)} m_j$ measuring the fractional mass
of `m` outside its top-$k$ coordinates. -/
noncomputable def roundingResidual (k : ℕ) (m : n → ℝ) : ℝ :=
  by
    classical
    exact ∑ j ∈ Finset.univ \ topKSet k m, m j

/-- Defining formula for `roundingResidual`. -/
theorem roundingResidual_def (k : ℕ) (m : n → ℝ) [DecidableEq n] :
    roundingResidual k m = ∑ j ∈ Finset.univ \ topKSet k m, m j := by
  unfold roundingResidual
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-- `roundTopK k m` belongs to `cappedSimplex n k`. -/
theorem roundTopK_mem_cappedSimplex (k : ℕ) (m : n → ℝ) :
    roundTopK k m ∈ cappedSimplex n k :=
  topKIndicator_mem_cappedSimplex n k m

/-- When `k ≤ Fintype.card n`, the sum of coordinates of `roundTopK k m` equals `k`. -/
theorem sum_roundTopK_of_le {k : ℕ} (hk : k ≤ Fintype.card n) (m : n → ℝ) :
    ∑ j : n, roundTopK k m j = (k : ℝ) :=
  sum_topKIndicator_of_le hk m

/-- When `∑ j, m j = k`, the rounding residual equals `k - ∑ j ∈ topKSet k m, m j`. -/
theorem roundingResidual_eq_k_sub {k : ℕ} {m : n → ℝ} (hsum : ∑ j : n, m j = (k : ℝ)) :
    roundingResidual k m = (k : ℝ) - ∑ j ∈ topKSet k m, m j := by
  classical
  have hsplit := Finset.sum_sdiff (f := m) (Finset.subset_univ (topKSet k m))
  rw [roundingResidual_def]
  linarith

/-- For `m ∈ cappedSimplex n k` with `∑ j, m j = k` and `k ≤ Fintype.card n`, the $\ell_1$
rounding distance `∑ j, |roundTopK k m j - m j|` equals `2 * roundingResidual k m`. -/
theorem sum_abs_roundTopK_sub_eq_two_tau {k : ℕ} (hk : k ≤ Fintype.card n) {m : n → ℝ}
    (hm : m ∈ cappedSimplex n k) (hsum : ∑ j : n, m j = (k : ℝ)) :
    ∑ j : n, |roundTopK k m j - m j| = 2 * roundingResidual k m := by
  classical
  set S := topKSet k m
  have hsplit := Finset.sum_sdiff (f := fun j : n ↦ |roundTopK k m j - m j|) (Finset.subset_univ S)
  have hS : ∑ j ∈ S, |roundTopK k m j - m j| = roundingResidual k m := by
    have hterm : ∀ j ∈ S, |roundTopK k m j - m j| = 1 - m j := by
      intro j hj
      have hj1 : roundTopK k m j = 1 := by simp [roundTopK_apply, topKIndicator_apply, S, hj]
      rw [hj1, abs_of_nonneg (sub_nonneg.mpr (hm.1 j).2)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, card_topKSet_of_le hk m, roundingResidual_eq_k_sub hsum]
  have hSc : ∑ j ∈ Finset.univ \ S, |roundTopK k m j - m j| = roundingResidual k m := by
    have hterm : ∀ j ∈ Finset.univ \ S, |roundTopK k m j - m j| = m j := by
      intro j hj
      have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hj0 : roundTopK k m j = 0 := by simp [roundTopK_apply, topKIndicator_apply, S, hj_not]
      rw [hj0, zero_sub, abs_neg, abs_of_nonneg (hm.1 j).1]
    rw [Finset.sum_congr rfl hterm, roundingResidual_def]
  linarith

/-- For `m ∈ cappedSimplex n k` with `∑ j, m j = k` and `k ≤ Fintype.card n`, the squared $\ell_2$
rounding distance `∑ j, (roundTopK k m j - m j) ^ 2` is at most `2 * roundingResidual k m`. -/
theorem sum_sq_roundTopK_sub_le_two_tau {k : ℕ} (hk : k ≤ Fintype.card n) {m : n → ℝ}
    (hm : m ∈ cappedSimplex n k) (hsum : ∑ j : n, m j = (k : ℝ)) :
    ∑ j : n, (roundTopK k m j - m j) ^ 2 ≤ 2 * roundingResidual k m := by
  calc
    ∑ j : n, (roundTopK k m j - m j) ^ 2 ≤ ∑ j : n, |roundTopK k m j - m j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h0 : 0 ≤ roundTopK k m j := (roundTopK_mem_cappedSimplex k m).1 j |>.1
      have h1 : roundTopK k m j ≤ 1 := (roundTopK_mem_cappedSimplex k m).1 j |>.2
      have habs : |roundTopK k m j - m j| ≤ 1 := abs_le.mpr ⟨by linarith [(hm.1 j).2],
        by linarith [(hm.1 j).1]⟩
      nlinarith [abs_nonneg (roundTopK k m j - m j), sq_abs (roundTopK k m j - m j)]
    _ = 2 * roundingResidual k m := sum_abs_roundTopK_sub_eq_two_tau hk hm hsum

/-- For `m ∈ cappedSimplex n k` with `∑ j, m j = k` and `k ≤ Fintype.card n`, the squared $\ell_2$
norm `∑ j, (1 - m j) ^ 2` is at most `r = Fintype.card n - k`. -/
theorem sum_sq_one_sub_le_r {k : ℕ} (hk : k ≤ Fintype.card n) {m : n → ℝ}
    (hm : m ∈ cappedSimplex n k) (hsum : ∑ j : n, m j = (k : ℝ)) :
    ∑ j : n, (1 - m j) ^ 2 ≤ ((Fintype.card n - k : ℕ) : ℝ) := by
  calc
    ∑ j : n, (1 - m j) ^ 2 ≤ ∑ j : n, (1 - m j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h0 : 0 ≤ 1 - m j := sub_nonneg.mpr (hm.1 j).2
      have h1 : 1 - m j ≤ 1 := by linarith [(hm.1 j).1]
      nlinarith
    _ = (Fintype.card n : ℝ) - ∑ j : n, m j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ = ((Fintype.card n - k : ℕ) : ℝ) := by
      rw [hsum, ← Nat.cast_sub hk]

/-- For `m ∈ cappedSimplex n k` with `∑ j, m j = k` and `k ≤ Fintype.card n`, the rounding
residual satisfies `0 ≤ roundingResidual k m ≤ min k (Fintype.card n - k)`. -/
theorem roundingResidual_le_min {k : ℕ} (hk : k ≤ Fintype.card n) {m : n → ℝ}
    (hm : m ∈ cappedSimplex n k) (hsum : ∑ j : n, m j = (k : ℝ)) :
    0 ≤ roundingResidual k m ∧ roundingResidual k m ≤ (min k (Fintype.card n - k) : ℝ) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [roundingResidual_def]
    exact Finset.sum_nonneg fun j _ ↦ (hm.1 j).1
  · refine le_min ?_ ?_
    · rw [roundingResidual_eq_k_sub hsum]
      have hpos : 0 ≤ ∑ j ∈ topKSet k m, m j := Finset.sum_nonneg fun j _ ↦ (hm.1 j).1
      linarith
    · calc
        roundingResidual k m = ∑ j ∈ Finset.univ \ topKSet k m, m j := roundingResidual_def k m
        _ ≤ ∑ j ∈ Finset.univ \ topKSet k m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (hm.1 j).2
        _ = ((Finset.univ \ topKSet k m).card : ℝ) := by simp
        _ = ((Fintype.card n - k : ℕ) : ℝ) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_topKSet_of_le hk m]
        _ = (Fintype.card n : ℝ) - (k : ℝ) := Nat.cast_sub hk

private lemma rowPruningLoss_roundTopK_sub_le [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ)
    {k : ℕ} {m : n → ℝ} {A B : ℝ} (hB : 0 ≤ B)
    (hv : ∑ j : n, (roundTopK k m j - m j) ^ 2 ≤ 2 * A)
    (hz : ∑ j : n, (1 - m j) ^ 2 ≤ B) :
    rowPruningLoss w (roundTopK k m) X - rowPruningLoss w m X ≤
      2 * maxEigenvalue (rowHessian_isHermitian w X) * (A + Real.sqrt (2 * B * A)) := by
  have hQ_psd : (rowHessian w X).PosSemidef := rowHessian_posSemidef w X
  have hQ : (rowHessian w X).IsHermitian := rowHessian_isHermitian w X
  set lamMax := maxEigenvalue (rowHessian_isHermitian w X)
  have hlam_nn : 0 ≤ lamMax := maxEigenvalue_nonneg hQ_psd
  set v : n → ℝ := fun j ↦ roundTopK k m j - m j
  set z : n → ℝ := fun j ↦ 1 - m j
  have hsym : v ⬝ᵥ (rowHessian w X *ᵥ z) = z ⬝ᵥ (rowHessian w X *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hQji : rowHessian w X j i = rowHessian w X i j := by
      have h := congr_fun (congr_fun hQ i) j
      simpa using h
    rw [hQji]
    ring
  have hquad_diff :
      rowPruningLoss w (roundTopK k m) X - rowPruningLoss w m X =
        v ⬝ᵥ (rowHessian w X *ᵥ v) - 2 * (z ⬝ᵥ (rowHessian w X *ᵥ v)) := by
    rw [rowPruningLoss_eq_quadForm w (roundTopK k m) X, rowPruningLoss_eq_quadForm w m X]
    have h1 : (fun j ↦ 1 - roundTopK k m j) = z - v := by ext j; simp [z, v]
    rw [h1, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]
    ring
  have hvQv : v ⬝ᵥ (rowHessian w X *ᵥ v) ≤ lamMax * (2 * A) :=
    (dotProduct_mulVec_le_maxEigenvalue hQ_psd v).trans (mul_le_mul_of_nonneg_left hv hlam_nn)
  have hzQv : -(z ⬝ᵥ (rowHessian w X *ᵥ v)) ≤ lamMax * Real.sqrt (2 * B * A) := by
    have habs := abs_dotProduct_mulVec_le_maxEigenvalue hQ_psd z v
    have hmul :
        lamMax * Real.sqrt (∑ j : n, z j ^ 2) * Real.sqrt (∑ j : n, v j ^ 2) ≤
          lamMax * Real.sqrt B * Real.sqrt (2 * A) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) hlam_nn)
        (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (mul_nonneg hlam_nn (Real.sqrt_nonneg _))
    have hsqrt_prod : Real.sqrt B * Real.sqrt (2 * A) = Real.sqrt (2 * B * A) := by
      rw [← Real.sqrt_mul hB]
      ring_nf
    rw [mul_assoc, mul_assoc, hsqrt_prod] at hmul
    linarith [neg_le_abs (z ⬝ᵥ (rowHessian w X *ᵥ v))]
  calc
    rowPruningLoss w (roundTopK k m) X - rowPruningLoss w m X =
        v ⬝ᵥ (rowHessian w X *ᵥ v) - 2 * (z ⬝ᵥ (rowHessian w X *ᵥ v)) := hquad_diff
    _ ≤ lamMax * (2 * A) + 2 * (lamMax * Real.sqrt (2 * B * A)) := by linarith
    _ = 2 * lamMax * (A + Real.sqrt (2 * B * A)) := by ring

/-- **Formal rounding suboptimality guarantee** (`lem:sparsefw-optimality-formal`,
`eq:general-bound`): if `mEps ∈ cappedSimplex n k` satisfies `∑ j, mEps j = k` and
`rowPruningLoss w mEps X ≤ rowPruningLoss w mInt X + ε`, then with `r = Fintype.card n - k`,
`rowPruningLoss w (roundTopK k mEps) X - rowPruningLoss w mInt X ≤`
`ε + 2 * λ_max(Q) * (min k r + √(2 * r * min k r))`. -/
theorem rounding_suboptimality_le [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card n) {mEps mInt : n → ℝ} (hmEps : mEps ∈ cappedSimplex n k)
    (hsum : ∑ j : n, mEps j = (k : ℝ)) {ε : ℝ}
    (hsubopt : rowPruningLoss w mEps X ≤ rowPruningLoss w mInt X + ε) :
    rowPruningLoss w (roundTopK k mEps) X - rowPruningLoss w mInt X ≤
      ε + 2 * maxEigenvalue (rowHessian_isHermitian w X) *
        ((min k (Fintype.card n - k) : ℝ) +
          Real.sqrt (2 * ((Fintype.card n - k : ℕ) : ℝ) * (min k (Fintype.card n - k) : ℝ))) := by
  set lamMax := maxEigenvalue (rowHessian_isHermitian w X)
  have hlam_nn : 0 ≤ lamMax := maxEigenvalue_nonneg (rowHessian_posSemidef w X)
  set tau := roundingResidual k mEps
  set r : ℕ := Fintype.card n - k
  have htau_bounds : 0 ≤ tau ∧ tau ≤ (min k r : ℝ) := by
    have h := roundingResidual_le_min hk hmEps hsum
    rwa [← Nat.cast_sub hk] at h
  have hdiff := rowPruningLoss_roundTopK_sub_le w X (Nat.cast_nonneg r)
    (sum_sq_roundTopK_sub_le_two_tau hk hmEps hsum) (sum_sq_one_sub_le_r hk hmEps hsum)
  have hmono_min :
      tau + Real.sqrt (2 * (r : ℝ) * tau) ≤
        (min k r : ℝ) + Real.sqrt (2 * (r : ℝ) * (min k r : ℝ)) :=
    add_le_add htau_bounds.2 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htau_bounds.2
      (by positivity)))
  have hround_diff :
      rowPruningLoss w (roundTopK k mEps) X - rowPruningLoss w mEps X ≤
        2 * lamMax * ((min k r : ℝ) + Real.sqrt (2 * (r : ℝ) * (min k r : ℝ))) :=
    hdiff.trans (mul_le_mul_of_nonneg_left hmono_min (by positivity))
  dsimp only [r] at hround_diff
  rw [← Nat.cast_sub hk]
  linarith

/-- High-sparsity ($\ge 50\%$, i.e. `2 * k ≤ Fintype.card n`) specialization of the rounding
suboptimality guarantee (`eq:loose-bound`):
`rowPruningLoss w (roundTopK k mEps) X - rowPruningLoss w mInt X ≤`
`ε + 2 * λ_max(Q) * (k + √(2 * Fintype.card n * k))`. -/
theorem rounding_suboptimality_high_sparsity_le [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ)
    {k : ℕ} (hsparsity : 2 * k ≤ Fintype.card n) {mEps mInt : n → ℝ}
    (hmEps : mEps ∈ cappedSimplex n k) (hsum : ∑ j : n, mEps j = (k : ℝ)) {ε : ℝ}
    (hsubopt : rowPruningLoss w mEps X ≤ rowPruningLoss w mInt X + ε) :
    rowPruningLoss w (roundTopK k mEps) X - rowPruningLoss w mInt X ≤
      ε + 2 * maxEigenvalue (rowHessian_isHermitian w X) *
        ((k : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ))) := by
  have hk : k ≤ Fintype.card n := by omega
  have hmin_real : min (k : ℝ) ((Fintype.card n : ℝ) - (k : ℝ)) = (k : ℝ) := by
    refine min_eq_left ?_
    have h2k : (2 : ℝ) * (k : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hsparsity
    linarith
  have hr_le : ((Fintype.card n - k : ℕ) : ℝ) ≤ (Fintype.card n : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le _ _)
  have hlam_nn : 0 ≤ maxEigenvalue (rowHessian_isHermitian w X) :=
    maxEigenvalue_nonneg (rowHessian_posSemidef w X)
  have hgen := rounding_suboptimality_le w X hk hmEps hsum hsubopt
  rw [hmin_real] at hgen
  have hsqrt_le :
      Real.sqrt (2 * ((Fintype.card n - k : ℕ) : ℝ) * (k : ℝ)) ≤
        Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by norm_num))
      (Nat.cast_nonneg k)
  have hmul_le :
      2 * maxEigenvalue (rowHessian_isHermitian w X) *
          ((k : ℝ) + Real.sqrt (2 * ((Fintype.card n - k : ℕ) : ℝ) * (k : ℝ))) ≤
        2 * maxEigenvalue (rowHessian_isHermitian w X) *
          ((k : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hsqrt_le (k : ℝ)) (by positivity)
  linarith

/-- Exact statement of `lem:sparsefw-optimality-formal` (`eq:general-bound`) relative to a
minimizer `mStar` of the relaxed problem over `cappedSimplex n k` and any feasible mask
`mInt ∈ cappedSimplex n k`. -/
theorem rounding_suboptimality_of_relaxed_opt [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ)
    {k : ℕ} (hk : k ≤ Fintype.card n) {mEps mStar mInt : n → ℝ}
    (hmEps : mEps ∈ cappedSimplex n k) (hsum : ∑ j : n, mEps j = (k : ℝ))
    (hmStar : ∀ m ∈ cappedSimplex n k, rowPruningLoss w mStar X ≤ rowPruningLoss w m X)
    (hmInt : mInt ∈ cappedSimplex n k) {ε : ℝ}
    (hsubopt : rowPruningLoss w mEps X ≤ rowPruningLoss w mStar X + ε) :
    rowPruningLoss w (roundTopK k mEps) X - rowPruningLoss w mInt X ≤
      ε + 2 * maxEigenvalue (rowHessian_isHermitian w X) *
        ((min k (Fintype.card n - k) : ℝ) +
          Real.sqrt (2 * ((Fintype.card n - k : ℕ) : ℝ) * (min k (Fintype.card n - k) : ℝ))) := by
  have hsuboptInt : rowPruningLoss w mEps X ≤ rowPruningLoss w mInt X + ε := by
    linarith [hmStar mInt hmInt]
  exact rounding_suboptimality_le w X hk hmEps hsum hsuboptInt

/-- High-sparsity (`2 * k ≤ Fintype.card n`) form of `rounding_suboptimality_of_relaxed_opt`
(`eq:loose-bound`). -/
theorem rounding_suboptimality_high_sparsity_of_relaxed_opt [DecidableEq n] (w : n → ℝ)
    (X : Matrix n p ℝ) {k : ℕ} (hsparsity : 2 * k ≤ Fintype.card n)
    {mEps mStar mInt : n → ℝ} (hmEps : mEps ∈ cappedSimplex n k)
    (hsum : ∑ j : n, mEps j = (k : ℝ))
    (hmStar : ∀ m ∈ cappedSimplex n k, rowPruningLoss w mStar X ≤ rowPruningLoss w m X)
    (hmInt : mInt ∈ cappedSimplex n k) {ε : ℝ}
    (hsubopt : rowPruningLoss w mEps X ≤ rowPruningLoss w mStar X + ε) :
    rowPruningLoss w (roundTopK k mEps) X - rowPruningLoss w mInt X ≤
      ε + 2 * maxEigenvalue (rowHessian_isHermitian w X) *
        ((k : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ))) := by
  have hsuboptInt : rowPruningLoss w mEps X ≤ rowPruningLoss w mInt X + ε := by
    linarith [hmStar mInt hmInt]
  exact rounding_suboptimality_high_sparsity_le w X hsparsity hmEps hsum hsuboptInt

/-- Hypothesis-minimal loose rounding difference bound for any `m ∈ cappedSimplex n k`, requiring
neither `∑ j, m j = k` nor a cardinality or sparsity condition on `k`:
`rowPruningLoss w (roundTopK k m) X - rowPruningLoss w m X ≤`
`2 * λ_max(Q) * (k + √(2 * Fintype.card n * k))`. -/
theorem rounding_diff_loose_le [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ) {k : ℕ}
    {m : n → ℝ} (hm : m ∈ cappedSimplex n k) :
    rowPruningLoss w (roundTopK k m) X - rowPruningLoss w m X ≤
      2 * maxEigenvalue (rowHessian_isHermitian w X) *
        ((k : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ))) := by
  set S := topKSet k m
  have hv_abs : ∑ j : n, |roundTopK k m j - m j| ≤ 2 * (k : ℝ) := by
    have hsplit := Finset.sum_sdiff (f := fun j : n ↦ |roundTopK k m j - m j|)
      (Finset.subset_univ S)
    have hS : ∑ j ∈ S, |roundTopK k m j - m j| ≤ (k : ℝ) := by
      calc
        ∑ j ∈ S, |roundTopK k m j - m j| ≤ ∑ _j ∈ S, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : roundTopK k m j = 1 := by
            simp [roundTopK_apply, topKIndicator_apply, S, hj]
          have h0 : 0 ≤ m j := (hm.1 j).1
          have h1 : m j ≤ 1 := (hm.1 j).2
          rw [hj1, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith
        _ = (S.card : ℝ) := by simp
        _ ≤ (k : ℝ) := by
          rw [card_topKSet]
          exact_mod_cast Nat.min_le_left k (Fintype.card n)
    have hSc : ∑ j ∈ Finset.univ \ S, |roundTopK k m j - m j| ≤ (k : ℝ) := by
      calc
        ∑ j ∈ Finset.univ \ S, |roundTopK k m j - m j| = ∑ j ∈ Finset.univ \ S, m j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
          have hj0 : roundTopK k m j = 0 := by
            simp [roundTopK_apply, topKIndicator_apply, S, hj_not]
          rw [hj0, zero_sub, abs_neg, abs_of_nonneg (hm.1 j).1]
        _ ≤ ∑ j : n, m j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hm.1 j).1
        _ ≤ (k : ℝ) := hm.2
    linarith
  have hv_sq : ∑ j : n, (roundTopK k m j - m j) ^ 2 ≤ 2 * (k : ℝ) := by
    calc
      ∑ j : n, (roundTopK k m j - m j) ^ 2 ≤ ∑ j : n, |roundTopK k m j - m j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h0 : 0 ≤ roundTopK k m j := (roundTopK_mem_cappedSimplex k m).1 j |>.1
        have h1 : roundTopK k m j ≤ 1 := (roundTopK_mem_cappedSimplex k m).1 j |>.2
        have habs : |roundTopK k m j - m j| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hm.1 j).2], by linarith [(hm.1 j).1]⟩
        nlinarith [abs_nonneg (roundTopK k m j - m j), sq_abs (roundTopK k m j - m j)]
      _ ≤ 2 * (k : ℝ) := hv_abs
  have hz_sq : ∑ j : n, (1 - m j) ^ 2 ≤ (Fintype.card n : ℝ) := by
    calc
      ∑ j : n, (1 - m j) ^ 2 ≤ ∑ _j : n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h0 : 0 ≤ 1 - m j := sub_nonneg.mpr (hm.1 j).2
        have h1 : 1 - m j ≤ 1 := by linarith [(hm.1 j).1]
        nlinarith
      _ = (Fintype.card n : ℝ) := by simp
  exact rowPruningLoss_roundTopK_sub_le w X (Nat.cast_nonneg _) hv_sq hz_sq

end RoundingGuarantees

section FrankWolfeConvergence

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Directional derivative linear map `δ ↦ rowPruningLossGrad w m X ⬝ᵥ δ` of
`m ↦ rowPruningLoss w m X`. -/
def rowPruningLossFDeriv (w m : n → ℝ) (X : Matrix n p ℝ) : (n → ℝ) →ₗ[ℝ] ℝ where
  toFun δ := rowPruningLossGrad w m X ⬝ᵥ δ
  map_add' δ₁ δ₂ := dotProduct_add _ δ₁ δ₂
  map_smul' c δ := by simp [dotProduct_smul]

/-- Defining formula for `rowPruningLossFDeriv`. -/
theorem rowPruningLossFDeriv_def (w m : n → ℝ) (X : Matrix n p ℝ) :
    rowPruningLossFDeriv w m X =
      { toFun := fun δ ↦ rowPruningLossGrad w m X ⬝ᵥ δ
        map_add' := fun δ₁ δ₂ ↦ dotProduct_add _ δ₁ δ₂
        map_smul' := fun c δ ↦ by simp [dotProduct_smul] } := by
  unfold rowPruningLossFDeriv
  rfl

/-- Evaluation of `rowPruningLossFDeriv`. -/
@[simp, grind =]
theorem rowPruningLossFDeriv_apply (w m δ : n → ℝ) (X : Matrix n p ℝ) :
    rowPruningLossFDeriv w m X δ = rowPruningLossGrad w m X ⬝ᵥ δ := by
  unfold rowPruningLossFDeriv
  rfl

/-- Exact Frank–Wolfe updates driven by `lmoVec k (rowPruningLossGrad w · X)` form a valid
`TauCeti.IsFrankWolfeSeqOn` trajectory on `cappedSimplex n k` with accuracy `δ = 0`. -/
theorem isFrankWolfeSeqOn_of_lmoVec (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ) (Ccurv : ℝ)
    {mSeq : ℕ → (n → ℝ)} (hm0 : mSeq 0 ∈ cappedSimplex n k)
    (hstep : ∀ t : ℕ,
      mSeq (t + 1) =
        (1 - TauCeti.frankWolfeStepSize t) • mSeq t +
          TauCeti.frankWolfeStepSize t • lmoVec k (rowPruningLossGrad w (mSeq t) X)) :
    TauCeti.IsFrankWolfeSeqOn (cappedSimplex n k) Ccurv 0
      (fun m ↦ rowPruningLossFDeriv w m X) mSeq := by
  rw [TauCeti.isFrankWolfeSeqOn_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · induction t with
    | zero => exact hm0
    | succ t iht =>
      rw [hstep t]
      exact convex_cappedSimplex n k iht (lmoVec_mem_cappedSimplex k _)
        (sub_nonneg.mpr (TauCeti.frankWolfeStepSize_le_one t))
        (TauCeti.frankWolfeStepSize_nonneg t) (sub_add_cancel 1 _)
  · refine ⟨lmoVec k (rowPruningLossGrad w (mSeq t) X), lmoVec_mem_cappedSimplex k _, hstep t,
      fun z hz ↦ ?_⟩
    simp only [rowPruningLossFDeriv_apply, mul_zero, zero_mul, add_zero, dotProduct_sub]
    simp only [dotProduct]
    have h1 :
        ∑ i : n, rowPruningLossGrad w (mSeq t) X i *
            lmoVec k (rowPruningLossGrad w (mSeq t) X) i =
          ∑ i : n, lmoVec k (rowPruningLossGrad w (mSeq t) X) i *
            rowPruningLossGrad w (mSeq t) X i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 :
        ∑ i : n, rowPruningLossGrad w (mSeq t) X i * z i =
          ∑ i : n, z i * rowPruningLossGrad w (mSeq t) X i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith [lmoVec_inner_le k (rowPruningLossGrad w (mSeq t) X) hz]

/-- `m ↦ rowPruningLoss w m X` has Jaggi curvature `4 * k * λ_max(Q)` on `cappedSimplex n k`,
derived from Lipschitz gradient constant `L = 2 * λ_max(Q)` and $\ell_2$-diameter bound
`D = √(2 * k)`. -/
theorem rowPruningLoss_hasJaggiCurvatureOn [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ) :
    TauCeti.HasJaggiCurvatureOn (cappedSimplex n k)
      (4 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X))
      (fun m ↦ rowPruningLoss w m X) (fun m ↦ rowPruningLossFDeriv w m X) := by
  have hQ_psd : (rowHessian w X).PosSemidef := rowHessian_posSemidef w X
  set lamMax := maxEigenvalue (rowHessian_isHermitian w X)
  have hlam_nn : 0 ≤ lamMax := maxEigenvalue_nonneg hQ_psd
  set L : ℝ := 2 * lamMax
  set D : ℝ := Real.sqrt (2 * (k : ℝ))
  let C₂ : Set (EuclideanSpace ℝ n) := (WithLp.toLp 2) '' cappedSimplex n k
  let f₂ : EuclideanSpace ℝ n → ℝ := fun x ↦ rowPruningLoss w x.ofLp X
  let df₂ : EuclideanSpace ℝ n → EuclideanSpace ℝ n →ₗ[ℝ] ℝ :=
    fun x ↦ (rowPruningLossFDeriv w x.ofLp X).comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  have hC₂_conv : Convex ℝ C₂ :=
    (convex_cappedSimplex n k).linear_image (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap
  have hdiam₂ : ∀ x ∈ C₂, ∀ s ∈ C₂, ‖s - x‖ ≤ D := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hsq : ‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ ^ 2 ≤ 2 * (k : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      calc
        ∑ j : n, (v j - u j) ^ 2 ≤ ∑ j : n, (v j + u j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hu0 := (hu.1 j).1
          have hu1 := (hu.1 j).2
          have hv0 := (hv.1 j).1
          have hv1 := (hv.1 j).2
          nlinarith
        _ = (∑ j : n, v j) + ∑ j : n, u j := Finset.sum_add_distrib
        _ ≤ (k : ℝ) + (k : ℝ) := add_le_add hv.2 hu.2
        _ = 2 * (k : ℝ) := by ring
    calc
      ‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ =
          Real.sqrt (‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt hsq
  have hquad₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, f₂ y ≤ f₂ x + df₂ x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
    rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩
    have hexp := rowPruningLoss_add w u (v - u) X
    have hadd : u + (v - u) = v := add_sub_cancel u v
    rw [hadd] at hexp
    have hspec := dotProduct_mulVec_le_maxEigenvalue hQ_psd (v - u)
    simp only [Pi.sub_apply] at hspec
    have hnorm_sq : ∑ j : n, (v j - u j) ^ 2 = ‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hL2 : L / 2 = lamMax := by simp [L]
    have hof : (WithLp.linearEquiv 2 ℝ (n → ℝ)) (WithLp.toLp 2 v - WithLp.toLp 2 u) = v - u := rfl
    simp only [f₂, df₂, LinearMap.comp_apply, LinearEquiv.coe_coe, rowPruningLossFDeriv_apply,
      hof, hL2, ← hnorm_sq]
    linarith
  have hcurv₂ :=
    TauCeti.hasJaggiCurvatureOn_of_quad_upper_bound hC₂_conv (by positivity) hdiam₂ hquad₂
  have hC_eq : L * D ^ 2 = 4 * (k : ℝ) * lamMax := by
    have hD2 : D ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
    simp only [L, hD2]
    ring
  rw [hC_eq, TauCeti.hasJaggiCurvatureOn_iff] at hcurv₂
  rw [TauCeti.hasJaggiCurvatureOn_iff]
  refine ⟨hcurv₂.1, fun u hu v hv η hη ↦ ?_⟩
  have hstep := hcurv₂.2 (WithLp.toLp 2 u) ⟨u, hu, rfl⟩ (WithLp.toLp 2 v) ⟨v, hv, rfl⟩ η hη
  simpa [f₂, df₂] using hstep

/-- **Frank–Wolfe optimization suboptimality bound** (`O(1 / (T + 2))` rate): after `T ≥ 1`
exact Frank–Wolfe iterations on `cappedSimplex n k`,
`rowPruningLoss w (mSeq T) X - rowPruningLoss w mStar X ≤ 8 * k * λ_max(Q) / (T + 2)`. -/
theorem rowPruningLoss_frankWolfe_sub_le [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ)
    {mSeq : ℕ → (n → ℝ)}
    (hseq : TauCeti.IsFrankWolfeSeqOn (cappedSimplex n k)
      (4 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X)) 0
      (fun m ↦ rowPruningLossFDeriv w m X) mSeq)
    {mStar : n → ℝ} (hmStar : mStar ∈ cappedSimplex n k) {T : ℕ} (hT : 1 ≤ T) :
    rowPruningLoss w (mSeq T) X - rowPruningLoss w mStar X ≤
      8 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X) / ((T : ℝ) + 2) := by
  have hcurv := rowPruningLoss_hasJaggiCurvatureOn w X k
  have hsupp : ∀ y ∈ cappedSimplex n k, ∀ z ∈ cappedSimplex n k,
      rowPruningLoss w y X + rowPruningLossFDeriv w y X (z - y) ≤ rowPruningLoss w z X :=
    fun y _ z _ ↦ rowPruningLoss_sub_ge_dotProduct_grad w y z X
  have hrate := TauCeti.sub_le_of_isFrankWolfeSeqOn le_rfl hcurv hsupp hseq hmStar hT
  have hconst :
      2 * (4 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X)) * (1 + (0 : ℝ)) =
        8 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X) := by ring
  rwa [hconst] at hrate

/-- Corollary of `rowPruningLoss_frankWolfe_sub_le` with denominator `T`:
`rowPruningLoss w (mSeq T) X - rowPruningLoss w mStar X ≤ 8 * k * λ_max(Q) / T`. -/
theorem rowPruningLoss_frankWolfe_sub_le_div_T [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ)
    (k : ℕ) {mSeq : ℕ → (n → ℝ)}
    (hseq : TauCeti.IsFrankWolfeSeqOn (cappedSimplex n k)
      (4 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X)) 0
      (fun m ↦ rowPruningLossFDeriv w m X) mSeq)
    {mStar : n → ℝ} (hmStar : mStar ∈ cappedSimplex n k) {T : ℕ} (hT : 1 ≤ T) :
    rowPruningLoss w (mSeq T) X - rowPruningLoss w mStar X ≤
      8 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X) / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_nn : 0 ≤ maxEigenvalue (rowHessian_isHermitian w X) :=
    maxEigenvalue_nonneg (rowHessian_posSemidef w X)
  refine (rowPruningLoss_frankWolfe_sub_le w X k hseq hmStar hT).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hT_pos (by linarith)

/-- **End-to-end SparseFW suboptimality guarantee** (`lem:sparsefw-optimality-informal`):
combining `T ≥ 1` exact Frank–Wolfe steps on `cappedSimplex n k` with top-$k$ binary rounding
yields
`rowPruningLoss w (roundTopK k (mSeq T)) X - rowPruningLoss w mInt X ≤`
`λ_max(Q) * (8 * k / T + 2 * (k + √(2 * Fintype.card n * k)))`
for every feasible mask `mInt ∈ cappedSimplex n k`. -/
theorem sparseFW_end_to_end_suboptimality_le [DecidableEq n] (w : n → ℝ) (X : Matrix n p ℝ)
    {k : ℕ} {mSeq : ℕ → (n → ℝ)}
    (hseq : TauCeti.IsFrankWolfeSeqOn (cappedSimplex n k)
      (4 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X)) 0
      (fun m ↦ rowPruningLossFDeriv w m X) mSeq)
    {T : ℕ} (hT : 1 ≤ T)
    {mInt : n → ℝ} (hmInt : mInt ∈ cappedSimplex n k) :
    rowPruningLoss w (roundTopK k (mSeq T)) X - rowPruningLoss w mInt X ≤
      maxEigenvalue (rowHessian_isHermitian w X) *
        (8 * (k : ℝ) / (T : ℝ) +
          2 * ((k : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ)))) := by
  have hfw := rowPruningLoss_frankWolfe_sub_le_div_T w X k hseq hmInt hT
  have hround := rounding_diff_loose_le w X (hseq.mem T)
  have hsum :
      rowPruningLoss w (roundTopK k (mSeq T)) X - rowPruningLoss w mInt X ≤
        8 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X) / (T : ℝ) +
          2 * maxEigenvalue (rowHessian_isHermitian w X) *
            ((k : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ))) := by
    linarith
  refine hsum.trans_eq ?_
  ring

/-- **End-to-end suboptimality guarantee for `rowSparseFWIterates`**: instantiates
`sparseFW_end_to_end_suboptimality_le` directly on the constructed Frank–Wolfe trajectory
`rowSparseFWIterates w X k m₀` initialized at `m₀ ∈ cappedSimplex n k`. -/
theorem rowSparseFWIterates_end_to_end_suboptimality_le [DecidableEq n] (w : n → ℝ)
    (X : Matrix n p ℝ) {k : ℕ} {m₀ : n → ℝ}
    (hm₀ : m₀ ∈ cappedSimplex n k) {T : ℕ} (hT : 1 ≤ T)
    {mInt : n → ℝ} (hmInt : mInt ∈ cappedSimplex n k) :
    rowPruningLoss w (roundTopK k (rowSparseFWIterates w X k m₀ T)) X -
        rowPruningLoss w mInt X ≤
      maxEigenvalue (rowHessian_isHermitian w X) *
        (8 * (k : ℝ) / (T : ℝ) +
          2 * ((k : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ) * (k : ℝ)))) := by
  have hseq := isFrankWolfeSeqOn_of_lmoVec w X k
    (4 * (k : ℝ) * maxEigenvalue (rowHessian_isHermitian w X))
    (by simpa using hm₀) (rowSparseFWIterates_succ w X k m₀)
  exact sparseFW_end_to_end_suboptimality_le w X hseq hT hmInt

end FrankWolfeConvergence

end Papers.arxiv_2510_13713
