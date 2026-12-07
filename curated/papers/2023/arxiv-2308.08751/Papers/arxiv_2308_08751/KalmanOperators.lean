module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kalman Operators, Effective Dimension, and Deterministic Continuity Bounds

Formalizes the deterministic linear-Gaussian Kalman filtering operators, effective dimension,
spectral trace inequalities, operator continuity/boundedness estimates, and recursive Kalman
filter covariance norm bounds for *Ensemble Kalman Filters with Resampling* (`arXiv:2308.08751v1`).

## Main declarations

- `Papers.«arxiv-2308.08751».effectiveDim`: effective dimension
  $r_2(Q) = \mathrm{Tr}(Q) / \|Q\|_{\mathrm{op}}$ (`\eqref{eq:effectiveDim}`), bridged to
  `Matrix.intrinsicDim`, along with `effectiveDim_le_rank`.
- `Papers.«arxiv-2308.08751».kalmanGain`, `Papers.«arxiv-2308.08751».kalmanMeanUpdate`,
  `Papers.«arxiv-2308.08751».kalmanCovUpdate`: Kalman gain, mean-update, and covariance-update
  operators (`\eqref{eq:KalmanGainOperator}`, `\eqref{eq:MeanOperator}`,
  `\eqref{eq:CovarianceOperator}`) on canonical `ProbabilityTheory.kalmanFilterGain` and
  `ProbabilityTheory.kalmanMeasUpdateCov`.
- `Papers.«arxiv-2308.08751».trace_mul_le_l2_opNorm_mul_trace_of_posSemidef`,
  `Papers.«arxiv-2308.08751».abs_trace_mul_le_l2_opNorm_mul_trace`: spectral trace bounds
  (`\label{lem:TraceProperties}`).
- `Papers.«arxiv-2308.08751».kalmanGain_l2_opNorm_le`,
  `Papers.«arxiv-2308.08751».one_sub_kalmanGain_mul_l2_opNorm_le`,
  `Papers.«arxiv-2308.08751».kalmanGain_sub_l2_opNorm_le`: continuity and boundedness of the
  Kalman gain operator (`\label{lem:KalmanOpCtyBdd}`).
- `Papers.«arxiv-2308.08751».kalmanMeanUpdate_sub_vecL2Norm_le`: pointwise continuity of the
  mean-update operator (`\label{lem:MeanOpCtyBddLp}`).
- `Papers.«arxiv-2308.08751».kalmanCovUpdate_posSemidef`,
  `Papers.«arxiv-2308.08751».kalmanCovUpdate_le_self`,
  `Papers.«arxiv-2308.08751».kalmanCovUpdate_l2_opNorm_le`,
  `Papers.«arxiv-2308.08751».kalmanCovUpdate_trace_le`,
  `Papers.«arxiv-2308.08751».kalmanCovUpdate_sub_l2_opNorm_le`: Loewner order, trace, norm, and
  pointwise continuity estimates for the covariance-update operator (`\label{lem:CovarOpCtyBddLp}`).
- `Papers.«arxiv-2308.08751».kalmanFilterForecastCov`,
  `Papers.«arxiv-2308.08751».kalmanFilterAnalysisCov`,
  `Papers.«arxiv-2308.08751».kalmanFilterForecastMean`,
  `Papers.«arxiv-2308.08751».kalmanFilterAnalysisMean`,
  `Papers.«arxiv-2308.08751».kalmanFilterAnalysisCov_l2_opNorm_le`: Kalman filter recursions
  (Table `\ref{tab:sec4}`) and operator-norm bound (`\label{lem:OpNormCovariance}`).

## Source correspondence

- `main.tex`: Section 3.2.1 (`\label{ssec:settingtheory}`),
  equations `\eqref{eq:KalmanGainOperator}`–`\eqref{eq:CovarianceOperator}`, Table `\ref{tab:sec4}`,
  equation `\eqref{eq:effectiveDim}`, Section 5.1 Lemma `\label{lem:OpNormCovariance}`, and
  Appendix B.2 Lemmas `\label{lem:KalmanOpCtyBdd}`, `\label{lem:MeanOpCtyBddLp}`,
  `\label{lem:CovarOpCtyBddLp}`, and `\label{lem:TraceProperties}`.
-/

public section

namespace Papers.arxiv_2308_08751

open Matrix ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

/-! ### 1. Effective Dimension and Spectral Trace Inequalities -/

section EffectiveDimAndTrace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Effective dimension (intrinsic dimension) $r_2(Q) = \mathrm{Tr}(Q) / \|Q\|_{\mathrm{op}}$ of a
square real matrix (`\eqref{eq:effectiveDim}`), equal to `Matrix.intrinsicDim Q`. -/
noncomputable def effectiveDim (Q : Matrix n n ℝ) : ℝ := Q.intrinsicDim

/-- Definitional unfolding of `effectiveDim`. -/
lemma effectiveDim_def (Q : Matrix n n ℝ) : effectiveDim Q = Q.trace / ‖Q‖ := by
  rw [effectiveDim, Matrix.intrinsicDim_def]

@[simp, grind =]
lemma effectiveDim_zero : effectiveDim (0 : Matrix n n ℝ) = 0 := by
  rw [effectiveDim, Matrix.intrinsicDim_zero]

/-- Nonnegativity of `effectiveDim Q` for positive semidefinite `Q`. -/
lemma effectiveDim_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : 0 ≤ effectiveDim Q := by
  rw [effectiveDim]; exact hQ.intrinsicDim_nonneg

/-- Lower bound `1 ≤ r_2(Q)` for any nonzero positive semidefinite matrix `Q`. -/
theorem one_le_effectiveDim {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (hQ0 : Q ≠ 0) :
    1 ≤ effectiveDim Q := by
  rw [effectiveDim]; exact hQ.one_le_intrinsicDim_of_ne_zero hQ0

/-- Upper bound `r_2(Q) ≤ Fintype.card n` for any positive semidefinite matrix `Q`. -/
theorem effectiveDim_le_card {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    effectiveDim Q ≤ (Fintype.card n : ℝ) := by
  rw [effectiveDim]; exact hQ.intrinsicDim_le_card

/-- Positive scalar invariance of `effectiveDim`. -/
lemma effectiveDim_smul_of_pos (Q : Matrix n n ℝ) {c : ℝ} (hc : 0 < c) :
    effectiveDim (c • Q) = effectiveDim Q := by
  rw [effectiveDim]; exact Matrix.intrinsicDim_smul_of_pos Q hc

/-- Exact identity $\mathrm{Tr}(Q) = \|Q\|_{\mathrm{op}} r_2(Q)$ for every positive semidefinite
matrix $Q$ (including $Q = 0$). -/
theorem trace_eq_l2_opNorm_mul_effectiveDim {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    Q.trace = ‖Q‖ * effectiveDim Q := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    have htr : (0 : Matrix n n ℝ).trace = 0 := Matrix.trace_zero n ℝ
    simp [htr]
  · have hnorm : ‖Q‖ ≠ 0 := (norm_pos_iff.mpr hQ0).ne'
    rw [effectiveDim_def, mul_div_cancel₀ _ hnorm]

/-- Trace-rank inequality $\mathrm{Tr}(Q) \le \mathrm{rank}(Q) \|Q\|_{\mathrm{op}}$ for any
positive semidefinite matrix `Q`. -/
theorem trace_le_rank_mul_l2_opNorm {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    Q.trace ≤ (Q.rank : ℝ) * ‖Q‖ := by
  let S := Finset.univ.filter (fun i : n ↦ 0 < hQ.isHermitian.eigenvalues i)
  have htr : Q.trace = ∑ i ∈ S, hQ.isHermitian.eigenvalues i := by
    rw [hQ.isHermitian.trace_eq_sum_eigenvalues]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    have hle : hQ.isHermitian.eigenvalues i ≤ 0 := by simpa [S] using hi
    exact le_antisymm hle (hQ.eigenvalues_nonneg i)
  have heig (i : n) : hQ.isHermitian.eigenvalues i ≤ ‖Q‖ :=
    (hQ.isHermitian.le_lambdaMax_eigenvalues i).trans_eq hQ.lambdaMax_eq_norm
  rw [htr, hQ.rank_eq_card_pos_eigenvalues]
  calc ∑ i ∈ S, hQ.isHermitian.eigenvalues i
      ≤ ∑ _i ∈ S, ‖Q‖ := Finset.sum_le_sum fun i _ ↦ heig i
    _ = (S.card : ℝ) * ‖Q‖ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Effective-dimension rank bound $r_2(Q) \le \mathrm{rank}(Q)$ for any positive semidefinite
matrix $Q$ (Section `\ref{ssec:mainresult}`). -/
theorem effectiveDim_le_rank {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    effectiveDim Q ≤ (Q.rank : ℝ) := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp
  · have hnorm : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
    rw [effectiveDim_def, div_le_iff₀ hnorm]
    exact trace_le_rank_mul_l2_opNorm hQ

/-- **Trace inequality for PSD matrices (`\label{lem:TraceProperties}`)**: for
$A, B \in \mathcal{S}_+^d$, $\mathrm{Tr}(AB) \le \|A\|_{\mathrm{op}} \mathrm{Tr}(B)$. -/
theorem trace_mul_le_l2_opNorm_mul_trace_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace ≤ ‖A‖ * B.trace :=
  hA.trace_mul_le_l2_opNorm_mul_trace hB

/-- Submultiplicativity of the `ℓ²` operator norm for rectangular real matrices. -/
theorem l2_opNorm_mul_le {l m p : Type*} [Fintype l] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (A : Matrix l m ℝ) (B : Matrix m p ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun x ↦ ?_
  have hmul : (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  change ‖(A * B).toEuclideanLin x‖ ≤ _
  rw [hmul]
  calc ‖A.toEuclideanLin.toContinuousLinearMap (B.toEuclideanLin.toContinuousLinearMap x)‖
      ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖B.toEuclideanLin.toContinuousLinearMap x‖ :=
        A.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (B.toEuclideanLin.toContinuousLinearMap.le_opNorm x)
          (norm_nonneg _)
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ := by ring

/-- **General matrix-PSD trace bound**: for any square matrix $M$ and positive semidefinite $B$,
$|\mathrm{Tr}(MB)| \le \|M\|_{\mathrm{op}} \mathrm{Tr}(B)$. -/
theorem abs_trace_mul_le_l2_opNorm_mul_trace (M : Matrix n n ℝ)
    {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    |(M * B).trace| ≤ ‖M‖ * B.trace := by
  let S : Matrix n n ℝ := CFC.sqrt B
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hS_symm : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
  have hB0 : (0 : Matrix n n ℝ) ≤ B := Matrix.le_iff.mpr (by simpa using hB)
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB0
  have hcyc : (M * B).trace = (S * M * S).trace := by
    rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [hcyc]
  change |∑ i : n, (S * M * S) i i| ≤ ‖M‖ * B.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (i : n) : |(S * M * S) i i| ≤ ‖M‖ * ∑ j : n, S i j ^ 2 := by
    let vi : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ S i j)
    have hdiag_eq : (S * M * S) i i = inner ℝ vi (M.toEuclideanLin vi) := by
      have h1 : (S * M * S) i i = ∑ j : n, (∑ k : n, S i k * M k j) * S j i := by
        simp [Matrix.mul_apply]
      have h2 : inner ℝ vi (M.toEuclideanLin vi) =
          ∑ k : n, (∑ j : n, M k j * S i j) * S i k := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, vi]
      rw [h1, h2]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hSij : S j i = S i j := congr_fun (congr_fun hS_symm i) j
      rw [hSij]; ring
    rw [hdiag_eq]
    have hcs : |inner ℝ vi (M.toEuclideanLin vi)| ≤ ‖vi‖ * ‖M.toEuclideanLin vi‖ :=
      abs_real_inner_le_norm vi (M.toEuclideanLin vi)
    have hop : ‖M.toEuclideanLin vi‖ ≤ ‖M‖ * ‖vi‖ := by
      simpa [Matrix.l2_opNorm_def] using
        M.toEuclideanLin.toContinuousLinearMap.le_opNorm vi
    have hvi_sq : ‖vi‖ ^ 2 = ∑ j : n, S i j ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    calc |inner ℝ vi (M.toEuclideanLin vi)|
        ≤ ‖vi‖ * (‖M‖ * ‖vi‖) := hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg vi))
      _ = ‖M‖ * ‖vi‖ ^ 2 := by ring
      _ = ‖M‖ * ∑ j : n, S i j ^ 2 := by rw [hvi_sq]
  calc ∑ i : n, |(S * M * S) i i|
      ≤ ∑ i : n, ‖M‖ * ∑ j : n, S i j ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ‖M‖ * ∑ i : n, ∑ j : n, S i j ^ 2 := by rw [← Finset.mul_sum]
    _ = ‖M‖ * (S * S).trace := by rw [hS_psd.isHermitian.trace_mul_self_eq_sum_sq]
    _ = ‖M‖ * B.trace := by rw [hSS]

/-- Upper bound `(M * B).trace ≤ ‖M‖ * B.trace` for any square matrix `M` and PSD matrix `B`. -/
theorem trace_mul_le_l2_opNorm_mul_trace (M : Matrix n n ℝ) {B : Matrix n n ℝ}
    (hB : B.PosSemidef) :
    (M * B).trace ≤ ‖M‖ * B.trace :=
  (le_abs_self _).trans (abs_trace_mul_le_l2_opNorm_mul_trace M hB)

omit [DecidableEq n] in
/-- Loewner order monotonicity of trace: if `A ≤ B` (`(B - A).PosSemidef`), then
`A.trace ≤ B.trace`. -/
theorem trace_le_of_le {A B : Matrix n n ℝ} (hab : A ≤ B) : A.trace ≤ B.trace := by
  have hpsd : (B - A).PosSemidef := Matrix.le_iff.mp hab
  have htr : 0 ≤ (B - A).trace := hpsd.trace_nonneg
  rw [Matrix.trace_sub] at htr
  linarith

/-- Loewner order monotonicity of `ℓ²` operator norm for PSD matrices: if `A.PosSemidef` and
`A ≤ B`, then `‖A‖ ≤ ‖B‖`. -/
theorem l2_opNorm_le_of_posSemidef_le {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hab : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  have hA0 : (0 : Matrix n n ℝ) ≤ A := Matrix.le_iff.mpr (by simpa using hA)
  have hB : B.PosSemidef := by simpa using Matrix.le_iff.mp (hA0.trans hab)
  by_cases hn : Nonempty n
  · have _ : Nonempty n := hn
    rw [← hA.lambdaMax_eq_norm, ← hB.lambdaMax_eq_norm,
      hA.isHermitian.lambdaMax_le_iff_le_smul_one]
    exact hab.trans ((hB.isHermitian.lambdaMax_le_iff_le_smul_one B.lambdaMax).mp le_rfl)
  · have _ : IsEmpty n := not_nonempty_iff.mp hn
    have hA_zero : A = 0 := Subsingleton.elim _ _
    have hB_zero : B = 0 := Subsingleton.elim _ _
    simp [hA_zero, hB_zero]

end EffectiveDimAndTrace

/-! ### 2. Kalman Gain, Mean-Update, and Covariance-Update Operators -/

section KalmanOperators

variable {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]

/-- Kalman gain operator $\mathscr{K}(C) = C H^\top (H C H^\top + \Gamma)^{-1}$
(`\eqref{eq:KalmanGainOperator}`), delegating to `ProbabilityTheory.kalmanFilterGain`. -/
noncomputable def kalmanGain (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) (C : Matrix d d ℝ) :
    Matrix d k ℝ :=
  kalmanFilterGain H Γ C

/-- Definitional unfolding of `kalmanGain`. -/
lemma kalmanGain_def (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) (C : Matrix d d ℝ) :
    kalmanGain H Γ C = C * Hᵀ * (H * C * Hᵀ + Γ)⁻¹ := by
  rw [kalmanGain, kalmanFilterGain_def]

/-- Mean-update operator $\mathscr{M}(m, C; y) = m + \mathscr{K}(C)(y - H m)$
(`\eqref{eq:MeanOperator}`). -/
noncomputable def kalmanMeanUpdate (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) (m : d → ℝ)
    (C : Matrix d d ℝ) (y : k → ℝ) : d → ℝ :=
  m + (kalmanGain H Γ C).mulVec (y - H.mulVec m)

/-- Definitional unfolding of `kalmanMeanUpdate`. -/
lemma kalmanMeanUpdate_def (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) (m : d → ℝ)
    (C : Matrix d d ℝ) (y : k → ℝ) :
    kalmanMeanUpdate H Γ m C y = m + (kalmanGain H Γ C).mulVec (y - H.mulVec m) := by rfl

/-- Innovation covariance inverse norm bound: for $C \succeq 0$ and $\Gamma \succ 0$,
$\|(H C H^\top + \Gamma)^{-1}\|_{\mathrm{op}} \le \|\Gamma^{-1}\|_{\mathrm{op}}$. -/
theorem l2_opNorm_kalmanInnovCov_inv_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    {C : Matrix d d ℝ} (hC : C.PosSemidef) (hΓ : Γ.PosDef) :
    ‖(kalmanInnovCov H Γ C)⁻¹‖ ≤ ‖Γ⁻¹‖ := by
  have hS_posDef : (kalmanInnovCov H Γ C).PosDef := posDef_kalmanInnovCov H hC hΓ
  have hΓ_le_S : Γ ≤ kalmanInnovCov H Γ C := by
    rw [Matrix.le_iff, kalmanInnovCov_def, add_sub_cancel_right]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same H
  exact l2_opNorm_le_of_posSemidef_le hS_posDef.inv.posSemidef (hΓ.inv_le_inv hΓ_le_S)

section WithDecidableD

variable [DecidableEq d]

/-- Covariance-update operator $\mathscr{C}(C) = (I - \mathscr{K}(C) H) C$
(`\eqref{eq:CovarianceOperator}`), delegating to `ProbabilityTheory.kalmanMeasUpdateCov`. -/
noncomputable def kalmanCovUpdate (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) (C : Matrix d d ℝ) :
    Matrix d d ℝ :=
  kalmanMeasUpdateCov H Γ C

/-- Definitional unfolding of `kalmanCovUpdate`. -/
lemma kalmanCovUpdate_def (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) (C : Matrix d d ℝ) :
    kalmanCovUpdate H Γ C = (1 - kalmanGain H Γ C * H) * C := by
  rw [kalmanCovUpdate, kalmanMeasUpdateCov_def, kalmanGain]

/-- **Kalman gain operator norm bound (`\label{lem:KalmanOpCtyBdd}`, part 2)**:
$\|\mathscr{K}(Q)\|_{\mathrm{op}} \le \|Q\|_{\mathrm{op}} \|H\|_{\mathrm{op}}
\|\Gamma^{-1}\|_{\mathrm{op}}$. -/
theorem kalmanGain_l2_opNorm_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    ‖kalmanGain H Γ Q‖ ≤ ‖Q‖ * ‖H‖ * ‖Γ⁻¹‖ := by
  rw [kalmanGain_def]
  have hSinv := l2_opNorm_kalmanInnovCov_inv_le H hQ hΓ
  have hHT : ‖Hᵀ‖ = ‖H‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose H
  calc ‖Q * Hᵀ * (H * Q * Hᵀ + Γ)⁻¹‖
      ≤ ‖Q * Hᵀ‖ * ‖(H * Q * Hᵀ + Γ)⁻¹‖ := l2_opNorm_mul_le _ _
    _ ≤ (‖Q‖ * ‖Hᵀ‖) * ‖(H * Q * Hᵀ + Γ)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul_le Q Hᵀ) (norm_nonneg _)
    _ = ‖Q‖ * ‖H‖ * ‖(kalmanInnovCov H Γ Q)⁻¹‖ := by rw [hHT, kalmanInnovCov_def]
    _ ≤ ‖Q‖ * ‖H‖ * ‖Γ⁻¹‖ :=
        mul_le_mul_of_nonneg_left hSinv (mul_nonneg (norm_nonneg Q) (norm_nonneg H))

/-- **A-posteriori projection factor bound (`\label{lem:KalmanOpCtyBdd}`, part 3)**:
$\|I - \mathscr{K}(Q) H\|_{\mathrm{op}} \le 1 + \|Q\|_{\mathrm{op}} \|H\|_{\mathrm{op}}^2
\|\Gamma^{-1}\|_{\mathrm{op}}$. -/
theorem one_sub_kalmanGain_mul_l2_opNorm_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    {Q : Matrix d d ℝ} (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    ‖(1 : Matrix d d ℝ) - kalmanGain H Γ Q * H‖ ≤ 1 + ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ := by
  have hK := kalmanGain_l2_opNorm_le H hQ hΓ
  have hmul : ‖kalmanGain H Γ Q‖ * ‖H‖ ≤ ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ := by
    calc ‖kalmanGain H Γ Q‖ * ‖H‖
        ≤ (‖Q‖ * ‖H‖ * ‖Γ⁻¹‖) * ‖H‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg H)
      _ = ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ := by ring
  calc ‖(1 : Matrix d d ℝ) - kalmanGain H Γ Q * H‖
      ≤ ‖(1 : Matrix d d ℝ)‖ + ‖kalmanGain H Γ Q * H‖ := norm_sub_le _ _
    _ ≤ 1 + ‖kalmanGain H Γ Q‖ * ‖H‖ :=
        add_le_add Matrix.l2_opNorm_one_le (l2_opNorm_mul_le _ _)
    _ ≤ 1 + ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ := by linarith

/-- Algebraic difference identity for the Kalman gain operator:
$\mathscr{K}(Q) - \mathscr{K}(P) = (I - \mathscr{K}(P) H)(Q - P) H^\top
(H Q H^\top + \Gamma)^{-1}$. -/
theorem kalmanGain_sub_eq (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {P Q : Matrix d d ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    kalmanGain H Γ Q - kalmanGain H Γ P =
      ((1 : Matrix d d ℝ) - kalmanGain H Γ P * H) * (Q - P) * Hᵀ *
        (kalmanInnovCov H Γ Q)⁻¹ := by
  set SP := kalmanInnovCov H Γ P
  set SQ := kalmanInnovCov H Γ Q
  have hSP_unit : IsUnit SP := isUnit_kalmanInnovCov H hP hΓ
  have hSQ_unit : IsUnit SQ := isUnit_kalmanInnovCov H hQ hΓ
  have hSP_mul : SP⁻¹ * SP = 1 :=
    Matrix.nonsing_inv_mul SP (SP.isUnit_iff_isUnit_det.mp hSP_unit)
  have hSQ_mul : SQ * SQ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv SQ (SQ.isUnit_iff_isUnit_det.mp hSQ_unit)
  have hres : SQ⁻¹ - SP⁻¹ = SP⁻¹ * H * (P - Q) * Hᵀ * SQ⁻¹ := by
    have hdiff : SP - SQ = H * (P - Q) * Hᵀ := by
      simp only [SP, SQ, kalmanInnovCov_def, Matrix.mul_sub, Matrix.sub_mul]
      abel
    calc SQ⁻¹ - SP⁻¹
        = 1 * SQ⁻¹ - SP⁻¹ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (SP⁻¹ * SP) * SQ⁻¹ - SP⁻¹ * (SQ * SQ⁻¹) := by rw [hSP_mul, hSQ_mul]
      _ = SP⁻¹ * (SP - SQ) * SQ⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = SP⁻¹ * H * (P - Q) * Hᵀ * SQ⁻¹ := by
          rw [hdiff]; simp only [Matrix.mul_assoc]
  calc kalmanGain H Γ Q - kalmanGain H Γ P
      = Q * Hᵀ * SQ⁻¹ - P * Hᵀ * SP⁻¹ := by rfl
    _ = (Q - P) * Hᵀ * SQ⁻¹ + P * Hᵀ * (SQ⁻¹ - SP⁻¹) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    _ = (Q - P) * Hᵀ * SQ⁻¹ + P * Hᵀ * (SP⁻¹ * H * (P - Q) * Hᵀ * SQ⁻¹) := by rw [hres]
    _ = (Q - P) * Hᵀ * SQ⁻¹ - (P * Hᵀ * SP⁻¹ * H) * (Q - P) * Hᵀ * SQ⁻¹ := by
        have hPQ : P - Q = -(Q - P) := (neg_sub Q P).symm
        rw [hPQ]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        abel
    _ = ((1 : Matrix d d ℝ) - kalmanGain H Γ P * H) * (Q - P) * Hᵀ * SQ⁻¹ := by
        simp only [kalmanGain_def, SP, kalmanInnovCov_def, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]

/-- **Kalman gain Lipschitz continuity (`\label{lem:KalmanOpCtyBdd}`, part 1)**:
$\|\mathscr{K}(Q) - \mathscr{K}(P)\|_{\mathrm{op}} \le \|Q - P\|_{\mathrm{op}} \|H\|_{\mathrm{op}}
\|\Gamma^{-1}\|_{\mathrm{op}} (1 + \min(\|P\|_{\mathrm{op}}, \|Q\|_{\mathrm{op}})
\|H\|_{\mathrm{op}}^2 \|\Gamma^{-1}\|_{\mathrm{op}})$. -/
theorem kalmanGain_sub_l2_opNorm_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    {P Q : Matrix d d ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    ‖kalmanGain H Γ Q - kalmanGain H Γ P‖ ≤
      ‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + min ‖P‖ ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) := by
  have hHT : ‖Hᵀ‖ = ‖H‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose H
  have hone_side {A B : Matrix d d ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
      ‖kalmanGain H Γ B - kalmanGain H Γ A‖ ≤
        ‖B - A‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖A‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) := by
    rw [kalmanGain_sub_eq H hA hB hΓ]
    have h1 := one_sub_kalmanGain_mul_l2_opNorm_le H hA hΓ
    have h2 := l2_opNorm_kalmanInnovCov_inv_le H hB hΓ
    calc ‖((1 : Matrix d d ℝ) - kalmanGain H Γ A * H) * (B - A) * Hᵀ *
            (kalmanInnovCov H Γ B)⁻¹‖
        ≤ ‖((1 : Matrix d d ℝ) - kalmanGain H Γ A * H) * (B - A) * Hᵀ‖ *
            ‖(kalmanInnovCov H Γ B)⁻¹‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖((1 : Matrix d d ℝ) - kalmanGain H Γ A * H) * (B - A)‖ * ‖Hᵀ‖) *
            ‖(kalmanInnovCov H Γ B)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖(1 : Matrix d d ℝ) - kalmanGain H Γ A * H‖ * ‖B - A‖ * ‖Hᵀ‖) *
            ‖(kalmanInnovCov H Γ B)⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((1 + ‖A‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖B - A‖ * ‖H‖) * ‖Γ⁻¹‖ := by
          rw [hHT]
          refine mul_le_mul ?_ h2 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg H)
      _ = ‖B - A‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖A‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) := by ring
  rcases le_total ‖P‖ ‖Q‖ with hPQ | hQP
  · rw [min_eq_left hPQ]
    exact hone_side hP hQ
  · rw [min_eq_right hQP]
    have hsym : ‖kalmanGain H Γ Q - kalmanGain H Γ P‖ =
        ‖kalmanGain H Γ P - kalmanGain H Γ Q‖ := norm_sub_rev _ _
    have hsym_mat : ‖Q - P‖ = ‖P - Q‖ := norm_sub_rev Q P
    rw [hsym, hsym_mat]
    exact hone_side hQ hP

/-- Euclidean norm of a vector `v : n → ℝ` viewed in `EuclideanSpace ℝ n`. -/
noncomputable def vecL2Norm {n : Type*} [Fintype n] (v : n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖

/-- Definitional unfolding of `vecL2Norm`. -/
lemma vecL2Norm_def {n : Type*} [Fintype n] (v : n → ℝ) :
    vecL2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by rfl

lemma vecL2Norm_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ vecL2Norm v := by
  exact norm_nonneg _

lemma vecL2Norm_add_le {n : Type*} [Fintype n] (u v : n → ℝ) :
    vecL2Norm (u + v) ≤ vecL2Norm u + vecL2Norm v := by
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

lemma vecL2Norm_sub_le {n : Type*} [Fintype n] (u v : n → ℝ) :
    vecL2Norm (u - v) ≤ vecL2Norm u + vecL2Norm v := by
  exact norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

lemma vecL2Norm_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    vecL2Norm (M.mulVec v) ≤ ‖M‖ * vecL2Norm v := by
  simpa [vecL2Norm, Matrix.l2_opNorm_def] using
    M.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 v)

/-- **Pointwise continuity of the mean-update operator (`\label{lem:MeanOpCtyBddLp}`)**:
$|\mathscr{M}(m, Q; y) - \mathscr{M}(m', P; y)|_2 \le |m - m'|_2 + \|H\|_{\mathrm{op}}^2
\|\Gamma^{-1}\|_{\mathrm{op}} \|Q\|_{\mathrm{op}} |m - m'|_2 + \|Q - P\|_{\mathrm{op}}
\|H\|_{\mathrm{op}} \|\Gamma^{-1}\|_{\mathrm{op}} (1 + \|H\|_{\mathrm{op}}^2
\|\Gamma^{-1}\|_{\mathrm{op}} \|P\|_{\mathrm{op}}) |y - H m'|_2$. -/
theorem kalmanMeanUpdate_sub_vecL2Norm_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    {P Q : Matrix d d ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hΓ : Γ.PosDef)
    (m m' : d → ℝ) (y : k → ℝ) :
    vecL2Norm (kalmanMeanUpdate H Γ m Q y - kalmanMeanUpdate H Γ m' P y) ≤
      vecL2Norm (m - m') + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖Q‖ * vecL2Norm (m - m') +
        ‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) * vecL2Norm (y - H.mulVec m') := by
  have hsplit : kalmanMeanUpdate H Γ m Q y - kalmanMeanUpdate H Γ m' P y =
      ((1 : Matrix d d ℝ) - kalmanGain H Γ Q * H).mulVec (m - m') +
        (kalmanGain H Γ Q - kalmanGain H Γ P).mulVec (y - H.mulVec m') := by
    ext i
    simp only [kalmanMeanUpdate_def, Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    ring
  rw [hsplit]
  have h1 : vecL2Norm (((1 : Matrix d d ℝ) - kalmanGain H Γ Q * H).mulVec (m - m')) ≤
      (1 + ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * vecL2Norm (m - m') :=
    (vecL2Norm_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right (one_sub_kalmanGain_mul_l2_opNorm_le H hQ hΓ)
        (vecL2Norm_nonneg _))
  have hKdiff : ‖kalmanGain H Γ Q - kalmanGain H Γ P‖ ≤
      ‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) := by
    refine (kalmanGain_sub_l2_opNorm_le H hP hQ hΓ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmin : min ‖P‖ ‖Q‖ ≤ ‖P‖ := min_le_left _ _
    have hmul : min ‖P‖ ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ ≤ ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖ := by
      have h1' : min ‖P‖ ‖Q‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) ≤ ‖P‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) :=
        mul_le_mul_of_nonneg_right hmin (by positivity)
      linarith [show min ‖P‖ ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ = min ‖P‖ ‖Q‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) by ring,
        show ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖ = ‖P‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) by ring]
    linarith
  have h2 : vecL2Norm ((kalmanGain H Γ Q - kalmanGain H Γ P).mulVec (y - H.mulVec m')) ≤
      ‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) * vecL2Norm (y - H.mulVec m') :=
    (vecL2Norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hKdiff (vecL2Norm_nonneg _))
  calc vecL2Norm (((1 : Matrix d d ℝ) - kalmanGain H Γ Q * H).mulVec (m - m') +
          (kalmanGain H Γ Q - kalmanGain H Γ P).mulVec (y - H.mulVec m'))
      ≤ vecL2Norm (((1 : Matrix d d ℝ) - kalmanGain H Γ Q * H).mulVec (m - m')) +
          vecL2Norm ((kalmanGain H Γ Q - kalmanGain H Γ P).mulVec (y - H.mulVec m')) :=
        vecL2Norm_add_le _ _
    _ ≤ (1 + ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * vecL2Norm (m - m') +
          ‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) * vecL2Norm (y - H.mulVec m') :=
        add_le_add h1 h2
    _ = vecL2Norm (m - m') + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖Q‖ * vecL2Norm (m - m') +
          ‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) * vecL2Norm (y - H.mulVec m') := by
        ring

/-- Positive semidefiniteness of `kalmanCovUpdate H Γ Q` (`\label{lem:CovarOpCtyBddLp}`). -/
theorem kalmanCovUpdate_posSemidef (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    (kalmanCovUpdate H Γ Q).PosSemidef := by
  exact posSemidef_kalmanMeasUpdateCov H hQ hΓ

/-- Joseph stabilized form of `kalmanCovUpdate`:
$\mathscr{C}(Q) = (I - \mathscr{K}(Q) H) Q (I - \mathscr{K}(Q) H)^\top +
\mathscr{K}(Q) \Gamma \mathscr{K}(Q)^\top$. -/
theorem kalmanCovUpdate_eq_joseph (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    kalmanCovUpdate H Γ Q =
      ((1 : Matrix d d ℝ) - kalmanGain H Γ Q * H) * Q *
          ((1 : Matrix d d ℝ) - kalmanGain H Γ Q * H)ᵀ +
        kalmanGain H Γ Q * Γ * (kalmanGain H Γ Q)ᵀ :=
  kalmanMeasUpdateCov_eq_joseph H hQ hΓ

/-- Loewner upper bound $\mathscr{C}(Q) \preceq Q$ (`\label{lem:CovarOpCtyBddLp}`). -/
theorem kalmanCovUpdate_le_self (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    kalmanCovUpdate H Γ Q ≤ Q := by
  rw [Matrix.le_iff]
  have hsub : Q - kalmanCovUpdate H Γ Q =
      kalmanFilterGain H Γ Q * kalmanInnovCov H Γ Q * (kalmanFilterGain H Γ Q)ᵀ := by
    rw [kalmanCovUpdate, kalmanMeasUpdateCov_eq_sub_quad H hQ hΓ, sub_sub_cancel]
  rw [hsub]
  have hS_psd : (kalmanInnovCov H Γ Q).PosSemidef := (posDef_kalmanInnovCov H hQ hΓ).posSemidef
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS_psd.mul_mul_conjTranspose_same (kalmanFilterGain H Γ Q)

/-- Operator norm contraction $\|\mathscr{C}(Q)\|_{\mathrm{op}} \le \|Q\|_{\mathrm{op}}$
(`\label{lem:CovarOpCtyBddLp}`). -/
theorem kalmanCovUpdate_l2_opNorm_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    ‖kalmanCovUpdate H Γ Q‖ ≤ ‖Q‖ :=
  l2_opNorm_le_of_posSemidef_le (kalmanCovUpdate_posSemidef H hQ hΓ)
    (kalmanCovUpdate_le_self H hQ hΓ)

/-- Trace contraction $\mathrm{Tr}(\mathscr{C}(Q)) \le \mathrm{Tr}(Q)$
(Section 5.3.1 `\label{sssec:covtracebound}`). -/
theorem kalmanCovUpdate_trace_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ} {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    (kalmanCovUpdate H Γ Q).trace ≤ Q.trace :=
  trace_le_of_le (kalmanCovUpdate_le_self H hQ hΓ)

/-- **Pointwise continuity of the covariance-update operator (`\label{lem:CovarOpCtyBddLp}`)**:
$\|\mathscr{C}(Q) - \mathscr{C}(P)\|_{\mathrm{op}} \le \|Q - P\|_{\mathrm{op}}
(1 + \|H\|_{\mathrm{op}}^2 \|\Gamma^{-1}\|_{\mathrm{op}} \|P\|_{\mathrm{op}}) +
(\|H\|_{\mathrm{op}}^2 \|\Gamma^{-1}\|_{\mathrm{op}} + \|H\|_{\mathrm{op}}^4
\|\Gamma^{-1}\|_{\mathrm{op}}^2 \|P\|_{\mathrm{op}}) \|Q\|_{\mathrm{op}}
\|Q - P\|_{\mathrm{op}}$. -/
theorem kalmanCovUpdate_sub_l2_opNorm_le (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    {P Q : Matrix d d ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hΓ : Γ.PosDef) :
    ‖kalmanCovUpdate H Γ Q - kalmanCovUpdate H Γ P‖ ≤
      ‖Q - P‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) +
        (‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * ‖P‖) * ‖Q‖ * ‖Q - P‖ := by
  have hsplit : kalmanCovUpdate H Γ Q - kalmanCovUpdate H Γ P =
      ((1 : Matrix d d ℝ) - kalmanGain H Γ P * H) * (Q - P) -
        (kalmanGain H Γ Q - kalmanGain H Γ P) * H * Q := by
    simp only [kalmanCovUpdate_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  rw [hsplit]
  have h1 : ‖((1 : Matrix d d ℝ) - kalmanGain H Γ P * H) * (Q - P)‖ ≤
      ‖Q - P‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) := by
    calc ‖((1 : Matrix d d ℝ) - kalmanGain H Γ P * H) * (Q - P)‖
        ≤ ‖(1 : Matrix d d ℝ) - kalmanGain H Γ P * H‖ * ‖Q - P‖ := l2_opNorm_mul_le _ _
      _ ≤ (1 + ‖P‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖) * ‖Q - P‖ :=
          mul_le_mul_of_nonneg_right (one_sub_kalmanGain_mul_l2_opNorm_le H hP hΓ)
            (norm_nonneg _)
      _ = ‖Q - P‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) := by ring
  have hKdiff : ‖kalmanGain H Γ Q - kalmanGain H Γ P‖ ≤
      ‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) := by
    refine (kalmanGain_sub_l2_opNorm_le H hP hQ hΓ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmin : min ‖P‖ ‖Q‖ ≤ ‖P‖ := min_le_left _ _
    have hmul : min ‖P‖ ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ ≤ ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖ := by
      have h1' : min ‖P‖ ‖Q‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) ≤ ‖P‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) :=
        mul_le_mul_of_nonneg_right hmin (by positivity)
      linarith [show min ‖P‖ ‖Q‖ * ‖H‖ ^ 2 * ‖Γ⁻¹‖ = min ‖P‖ ‖Q‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) by ring,
        show ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖ = ‖P‖ * (‖H‖ ^ 2 * ‖Γ⁻¹‖) by ring]
    linarith
  have h2 : ‖(kalmanGain H Γ Q - kalmanGain H Γ P) * H * Q‖ ≤
      (‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * ‖P‖) * ‖Q‖ * ‖Q - P‖ := by
    calc ‖(kalmanGain H Γ Q - kalmanGain H Γ P) * H * Q‖
        ≤ ‖(kalmanGain H Γ Q - kalmanGain H Γ P) * H‖ * ‖Q‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖kalmanGain H Γ Q - kalmanGain H Γ P‖ * ‖H‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖Q - P‖ * ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖)) * ‖H‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKdiff (norm_nonneg _))
            (norm_nonneg _)
      _ = (‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * ‖P‖) * ‖Q‖ * ‖Q - P‖ := by ring
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-! ### 3. Kalman Filter Recursions and Covariance Operator-Norm Bound -/

/-- Kalman filter forecast and analysis covariances `(C^{(j)}, S^{(j)})` indexed by
$j \in \mathbb{N}$, with $S_0 = \Sigma^{(0)}$ given. -/
noncomputable def kalmanFilterCovPair (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (S₀ : Matrix d d ℝ) :
    ℕ → Matrix d d ℝ × Matrix d d ℝ
  | 0 => (S₀, S₀)
  | j + 1 =>
    let Sprev := (kalmanFilterCovPair A H Ξ Γ S₀ j).2
    let Ccurr := A * Sprev * Aᵀ + Ξ
    (Ccurr, kalmanCovUpdate H Γ Ccurr)

/-- Kalman filter forecast covariance $C^{(j)} = A \Sigma^{(j-1)} A^\top + \Xi$ for $j \ge 1$. -/
noncomputable def kalmanFilterForecastCov (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (S₀ : Matrix d d ℝ) (j : ℕ) : Matrix d d ℝ :=
  (kalmanFilterCovPair A H Ξ Γ S₀ j).1

/-- Kalman filter analysis covariance $\Sigma^{(j)}$ (Table `\ref{tab:sec4}`). -/
noncomputable def kalmanFilterAnalysisCov (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (S₀ : Matrix d d ℝ) (j : ℕ) : Matrix d d ℝ :=
  (kalmanFilterCovPair A H Ξ Γ S₀ j).2

@[simp]
lemma kalmanFilterAnalysisCov_zero (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (S₀ : Matrix d d ℝ) :
    kalmanFilterAnalysisCov A H Ξ Γ S₀ 0 = S₀ := by rfl

lemma kalmanFilterForecastCov_succ (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (S₀ : Matrix d d ℝ) (j : ℕ) :
    kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1) =
      A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j * Aᵀ + Ξ := by rfl

lemma kalmanFilterAnalysisCov_succ (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (S₀ : Matrix d d ℝ) (j : ℕ) :
    kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1) =
      kalmanCovUpdate H Γ (kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)) := by rfl

/-- Positive semidefiniteness of the Kalman filter forecast and analysis covariances at every
step. -/
theorem kalmanFilterCov_posSemidef (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {S₀ : Matrix d d ℝ}
    (hS₀ : S₀.PosSemidef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef) (j : ℕ) :
    (kalmanFilterForecastCov A H Ξ Γ S₀ j).PosSemidef ∧
      (kalmanFilterAnalysisCov A H Ξ Γ S₀ j).PosSemidef := by
  induction j with
  | zero => exact ⟨hS₀, hS₀⟩
  | succ j ih =>
    have hC : (kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)).PosSemidef := by
      rw [kalmanFilterForecastCov_succ]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (ih.2.mul_mul_conjTranspose_same A).add hΞ
    exact ⟨hC, kalmanCovUpdate_posSemidef H hC hΓ⟩

/-- **Operator norm of Kalman filter covariance (`\label{lem:OpNormCovariance}`)**:
$\|\Sigma^{(j)}\|_{\mathrm{op}} \le \|A\|_{\mathrm{op}}^{2j} \|\Sigma^{(0)}\|_{\mathrm{op}} +
\|\Xi\|_{\mathrm{op}} \sum_{\ell=0}^{j-1} \|A\|_{\mathrm{op}}^{2\ell}$. -/
theorem kalmanFilterAnalysisCov_l2_opNorm_le (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    {Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {S₀ : Matrix d d ℝ}
    (hS₀ : S₀.PosSemidef) (hΞ : Ξ.PosSemidef) (hΓ : Γ.PosDef) (j : ℕ) :
    ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ ≤
      ‖A‖ ^ (2 * j) * ‖S₀‖ + ‖Ξ‖ * ∑ l ∈ Finset.range j, ‖A‖ ^ (2 * l) := by
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  induction j with
  | zero => simp
  | succ j ih =>
    have hC_psd := (kalmanFilterCov_posSemidef A H hS₀ hΞ hΓ (j + 1)).1
    have hstep : ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖ ≤
        ‖A‖ ^ 2 * ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ + ‖Ξ‖ := by
      calc ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖
          ≤ ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖ :=
            kalmanCovUpdate_l2_opNorm_le H hC_psd hΓ
        _ = ‖A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j * Aᵀ + Ξ‖ := by rfl
        _ ≤ ‖A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j * Aᵀ‖ + ‖Ξ‖ := norm_add_le _ _
        _ ≤ ‖A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ * ‖Aᵀ‖ + ‖Ξ‖ :=
            add_le_add_left (l2_opNorm_mul_le _ _) _
        _ ≤ (‖A‖ * ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖) * ‖Aᵀ‖ + ‖Ξ‖ :=
            add_le_add_left
              (mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)) _
        _ = ‖A‖ ^ 2 * ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ + ‖Ξ‖ := by rw [hAT]; ring
    have hpow : ‖A‖ ^ 2 * ‖A‖ ^ (2 * j) = ‖A‖ ^ (2 * (j + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hsum : ∑ i ∈ Finset.range j, ‖A‖ ^ 2 * ‖A‖ ^ (2 * i) =
        ∑ l ∈ Finset.range j, ‖A‖ ^ (2 * (l + 1)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← pow_add]; congr 1; omega
    calc ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ (j + 1)‖
        ≤ ‖A‖ ^ 2 * (‖A‖ ^ (2 * j) * ‖S₀‖ + ‖Ξ‖ * ∑ l ∈ Finset.range j, ‖A‖ ^ (2 * l)) + ‖Ξ‖ :=
          hstep.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) _)
      _ = (‖A‖ ^ 2 * ‖A‖ ^ (2 * j)) * ‖S₀‖ +
            ‖Ξ‖ * (1 + ‖A‖ ^ 2 * ∑ l ∈ Finset.range j, ‖A‖ ^ (2 * l)) := by ring
      _ = ‖A‖ ^ (2 * (j + 1)) * ‖S₀‖ +
            ‖Ξ‖ * (1 + ∑ l ∈ Finset.range j, ‖A‖ ^ (2 * (l + 1))) := by
          rw [hpow, Finset.mul_sum, hsum]
      _ = ‖A‖ ^ (2 * (j + 1)) * ‖S₀‖ + ‖Ξ‖ * ∑ l ∈ Finset.range (j + 1), ‖A‖ ^ (2 * l) := by
          rw [Finset.sum_range_succ']
          simp [add_comm]

/-- Kalman filter forecast and analysis means `(m^{(j)}, \mu^{(j)})` given observations
$y : \mathbb{N} \to (k \to \mathbb{R})$ (where $y(j)$ is $y^{(j)}$ for $j \ge 1$). -/
noncomputable def kalmanFilterMeanPair (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (y : ℕ → k → ℝ) : ℕ → (d → ℝ) × (d → ℝ)
  | 0 => (μ₀, μ₀)
  | j + 1 =>
    let μprev := (kalmanFilterMeanPair A H Ξ Γ μ₀ S₀ y j).2
    let mcurr := A.mulVec μprev
    let Ccurr := kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)
    (mcurr, kalmanMeanUpdate H Γ mcurr Ccurr (y (j + 1)))

/-- Kalman filter forecast mean $m^{(j)} = A \mu^{(j-1)}$ for $j \ge 1$. -/
noncomputable def kalmanFilterForecastMean (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (y : ℕ → k → ℝ) (j : ℕ) : d → ℝ :=
  (kalmanFilterMeanPair A H Ξ Γ μ₀ S₀ y j).1

/-- Kalman filter analysis mean $\mu^{(j)}$ (Table `\ref{tab:sec4}`). -/
noncomputable def kalmanFilterAnalysisMean (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (y : ℕ → k → ℝ) (j : ℕ) : d → ℝ :=
  (kalmanFilterMeanPair A H Ξ Γ μ₀ S₀ y j).2

@[simp]
lemma kalmanFilterAnalysisMean_zero (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (y : ℕ → k → ℝ) :
    kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y 0 = μ₀ := by rfl

lemma kalmanFilterForecastMean_succ (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (y : ℕ → k → ℝ) (j : ℕ) :
    kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y (j + 1) =
      A.mulVec (kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y j) := by rfl

lemma kalmanFilterAnalysisMean_succ (A : Matrix d d ℝ) (H : Matrix k d ℝ)
    (Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (μ₀ : d → ℝ) (S₀ : Matrix d d ℝ)
    (y : ℕ → k → ℝ) (j : ℕ) :
    kalmanFilterAnalysisMean A H Ξ Γ μ₀ S₀ y (j + 1) =
      kalmanMeanUpdate H Γ (kalmanFilterForecastMean A H Ξ Γ μ₀ S₀ y (j + 1))
        (kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)) (y (j + 1)) := by rfl

end WithDecidableD

end KalmanOperators

end Papers.arxiv_2308_08751
