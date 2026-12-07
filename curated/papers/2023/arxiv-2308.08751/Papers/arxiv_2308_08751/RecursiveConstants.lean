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

public import Papers.arxiv_2308_08751.OneStepFiberBounds

/-!
# Deterministic Norm Bounds and Recursive Multi-Step Constants for $\mathsf{REnKF}$

Defines the deterministic operator-norm bounds `kalmanCovNormBound` and
`kalmanForecastCovNormBound` (`\label{lem:OpNormCovariance}`), the unified recursive multi-step
constants `renkfStepConsts` for $\phi \in \{0, 1\}$, their specialized projections for
perturbed-observation $\mathsf{REnKF}$ (`renkfPoMeanConst`, `renkfPoCovConst`) and deterministic
square-root $\mathsf{REnKF}$ (`renkfSqRtMeanConst`, `renkfSqRtCovConst`), and the unified
effective-dimension convergence rate `renkfEffectiveRate` for *Ensemble Kalman Filters with
Resampling* (`arXiv:2308.08751v1`), using standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2308.08751».kalmanCovNormBound`,
  `Papers.«arxiv-2308.08751».kalmanForecastCovNormBound`: deterministic operator-norm bounds for
  the Kalman filter analysis and forecast covariances (`\label{lem:OpNormCovariance}`).
- `Papers.«arxiv-2308.08751».renkfStepConsts`,
  `Papers.«arxiv-2308.08751».renkfTraceConst`,
  `Papers.«arxiv-2308.08751».renkfForecastCovConst`,
  `Papers.«arxiv-2308.08751».renkfMeanConst`, `Papers.«arxiv-2308.08751».renkfCovConst`,
  `Papers.«arxiv-2308.08751».renkfPoMeanConst`, `Papers.«arxiv-2308.08751».renkfPoCovConst`,
  `Papers.«arxiv-2308.08751».renkfSqRtMeanConst`,
  `Papers.«arxiv-2308.08751».renkfSqRtCovConst`: recursive constants depending solely on matrix
  norms, `q`, `j`, and innovation residuals.
- `Papers.«arxiv-2308.08751».renkfEffectiveRate`: unified effective-dimension convergence rate for
  $\phi \in \{0, 1\}$.

## Source correspondence

- `main.tex`: Section 3.2.2 Theorem `\ref{thm:MultiStepPOEnKFBounds}`
  (`main.tex:263-291`) and Remark `\ref{as}` (`main.tex:297-351`), and Section 5.1 Lemma
  `\label{lem:OpNormCovariance}` (`main.tex:588-609`).
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Deterministic Norm Bounds and Recursive Constants -/

section RecursiveConstants

/-- Deterministic upper bound on `‖Σ^{(j)}‖` from `\label{lem:OpNormCovariance}`. -/
noncomputable def kalmanCovNormBound (normS₀ normA normΞ : ℝ) (j : ℕ) : ℝ :=
  normA ^ (2 * j) * normS₀ + normΞ * ∑ l ∈ Finset.range j, normA ^ (2 * l)

lemma kalmanCovNormBound_def (normS₀ normA normΞ : ℝ) (j : ℕ) :
    kalmanCovNormBound normS₀ normA normΞ j =
      normA ^ (2 * j) * normS₀ + normΞ * ∑ l ∈ Finset.range j, normA ^ (2 * l) := by rfl

lemma kalmanCovNormBound_nonneg {normS₀ normA normΞ : ℝ} (hS₀ : 0 ≤ normS₀) (hA : 0 ≤ normA)
    (hΞ : 0 ≤ normΞ) (j : ℕ) : 0 ≤ kalmanCovNormBound normS₀ normA normΞ j := by
  rw [kalmanCovNormBound_def]
  exact add_nonneg (mul_nonneg (pow_nonneg hA _) hS₀)
    (mul_nonneg hΞ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hA _))

/-- Deterministic upper bound on `‖C^{(j + 1)}‖ = ‖A Σ^{(j)} Aᵀ + Ξ‖`. -/
noncomputable def kalmanForecastCovNormBound (normS₀ normA normΞ : ℝ) (j : ℕ) : ℝ :=
  normA ^ 2 * kalmanCovNormBound normS₀ normA normΞ j + normΞ

lemma kalmanForecastCovNormBound_def (normS₀ normA normΞ : ℝ) (j : ℕ) :
    kalmanForecastCovNormBound normS₀ normA normΞ j =
      normA ^ 2 * kalmanCovNormBound normS₀ normA normΞ j + normΞ := by rfl

lemma kalmanForecastCovNormBound_nonneg {normS₀ normA normΞ : ℝ} (hS₀ : 0 ≤ normS₀)
    (hA : 0 ≤ normA) (hΞ : 0 ≤ normΞ) (j : ℕ) :
    0 ≤ kalmanForecastCovNormBound normS₀ normA normΞ j := by
  rw [kalmanForecastCovNormBound_def]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (kalmanCovNormBound_nonneg hS₀ hA hΞ j)) hΞ

theorem l2_opNorm_kalmanFilterAnalysisCov_le_bound {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (A : Matrix d d ℝ) (H : Matrix k d ℝ) {Ξ : Matrix d d ℝ}
    {Γ : Matrix k k ℝ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosSemidef) (hΞ : Ξ.PosSemidef)
    (hΓ : Γ.PosDef) (j : ℕ) :
    ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ ≤ kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j :=
  kalmanFilterAnalysisCov_l2_opNorm_le A H hS₀ hΞ hΓ j

theorem l2_opNorm_kalmanFilterForecastCov_succ_le_bound {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (A : Matrix d d ℝ) (H : Matrix k d ℝ) {Ξ : Matrix d d ℝ}
    {Γ : Matrix k k ℝ} {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosSemidef) (hΞ : Ξ.PosSemidef)
    (hΓ : Γ.PosDef) (j : ℕ) :
    ‖kalmanFilterForecastCov A H Ξ Γ S₀ (j + 1)‖ ≤
      kalmanForecastCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j := by
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  rw [kalmanFilterForecastCov_succ, kalmanForecastCovNormBound_def]
  have hS := l2_opNorm_kalmanFilterAnalysisCov_le_bound A H hS₀ hΞ hΓ j
  calc ‖A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j * Aᵀ + Ξ‖
      ≤ ‖A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j * Aᵀ‖ + ‖Ξ‖ := norm_add_le _ _
    _ ≤ ‖A * kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ * ‖Aᵀ‖ + ‖Ξ‖ :=
        add_le_add (l2_opNorm_mul_le _ _) le_rfl
    _ ≤ (‖A‖ * ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖) * ‖Aᵀ‖ + ‖Ξ‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)) le_rfl
    _ = ‖A‖ ^ 2 * ‖kalmanFilterAnalysisCov A H Ξ Γ S₀ j‖ + ‖Ξ‖ := by rw [hAT]; ring
    _ ≤ ‖A‖ ^ 2 * kalmanCovNormBound ‖S₀‖ ‖A‖ ‖Ξ‖ j + ‖Ξ‖ := by gcongr

/-- Tuple `(traceConst, forecastCovConst, meanConst, covConst)` of recursive multi-step constants
parameterized by matrix norms, innovation residuals `res`, step `j`, and exponent `q`. -/
noncomputable def renkfStepConsts (φ normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res : ℕ → ℝ) : ℕ → (ℝ → ℝ × ℝ × ℝ × ℝ)
  | 0 => fun _ ↦ (normS₀, 0, 0, 0)
  | j + 1 =>
    let prev := renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j
    let trPrev (r : ℝ) : ℝ := (prev r).1
    let mnPrev (r : ℝ) : ℝ := (prev r).2.2.1
    let cvPrev (r : ℝ) : ℝ := (prev r).2.2.2
    let S_j_bd : ℝ := kalmanCovNormBound normS₀ normA normΞ j
    let C_next_bd : ℝ := kalmanForecastCovNormBound normS₀ normA normΞ j
    let fcNext (r : ℝ) : ℝ :=
      normA ^ 2 * (centeredSampleCovLqConst r * Real.sqrt (S_j_bd + cvPrev r) *
          Real.sqrt (trPrev r) + cvPrev r) +
        centeredSampleCovLqConst r * normΞ +
        2 * normA * gaussianCrossCovLqConst r * Real.sqrt normΞ *
          (Real.sqrt (trPrev r) + Real.sqrt (S_j_bd + cvPrev r))
    let mErr (r : ℝ) : ℝ :=
      normA * (gaussianMeanLqConst r * Real.sqrt (trPrev r) + mnPrev r) +
        gaussianMeanLqConst r * Real.sqrt normΞ
    let cuηErr (r : ℝ) : ℝ :=
      gaussianCrossCovLqConst r *
        (normA * Real.sqrt normΓ * (Real.sqrt (trPrev r) + Real.sqrt (S_j_bd + cvPrev r)) +
          Real.sqrt (normΓ * normΞ))
    let chatTrErr (r : ℝ) : ℝ :=
      (2 * gaussianTraceLqConst r + 2) * (normA ^ 2 * trPrev r + normΞ)
    fun q ↦
      let mnNext : ℝ :=
        mErr q + normH ^ 2 * normΓinv * (C_next_bd + fcNext (2 * q)) * mErr (2 * q) +
          normH * normΓinv * (1 + normH ^ 2 * normΓinv * C_next_bd) *
            max (res (j + 1)) 0 * fcNext q +
          if φ = 0 then 0 else
            normH * normΓinv * (C_next_bd + fcNext (2 * q)) *
              gaussianMeanLqConst (2 * q) * Real.sqrt normΓ
      let cvNext : ℝ :=
        (1 + normH ^ 2 * normΓinv * C_next_bd) * fcNext q +
          (normH ^ 2 * normΓinv + normH ^ 4 * normΓinv ^ 2 * C_next_bd) *
            (C_next_bd + fcNext (2 * q)) * fcNext (2 * q) +
          if φ = 0 then 0 else
            normH ^ 2 * normΓinv ^ 2 * (C_next_bd + fcNext (4 * q)) ^ 2 *
                centeredSampleCovLqConst (2 * q) * normΓ +
              2 * normH * normΓinv * (C_next_bd + fcNext (2 * q)) * cuηErr (2 * q) +
              2 * normH ^ 3 * normΓinv ^ 2 * (C_next_bd + fcNext (4 * q)) ^ 2 * cuηErr (2 * q)
      let trNext : ℝ :=
        chatTrErr q +
          if φ = 0 then 0 else
            normH ^ 2 * normΓinv ^ 2 * centeredSampleCovLqConst (4 * q) * normΓ *
                (C_next_bd + fcNext (4 * q)) * chatTrErr (2 * q) +
              2 * normΓinv * normH * cuηErr (2 * q) * chatTrErr (2 * q) +
              2 * normH ^ 3 * normΓinv ^ 2 * (C_next_bd + fcNext (4 * q)) *
                cuηErr (4 * q) * chatTrErr (2 * q)
      (trNext, fcNext q, mnNext, cvNext)

/-- Recursive covariance-trace constant at step `j` and exponent `q`. -/
noncomputable def renkfTraceConst (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ)
    (j : ℕ) : ℝ :=
  (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ (fun _ ↦ 0) j q).1

lemma renkfTraceConst_def (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) (j : ℕ) :
    renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q j =
      (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ (fun _ ↦ 0) j q).1 := by rfl

/-- Recursive forecast-covariance constant at step `j` and exponent `q`. -/
noncomputable def renkfForecastCovConst (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ)
    (j : ℕ) : ℝ :=
  (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ (fun _ ↦ 0) j q).2.1

lemma renkfForecastCovConst_def (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ)
    (j : ℕ) :
    renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ q j =
      (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ (fun _ ↦ 0) j q).2.1 := by
  rfl

/-- Recursive analysis-mean constant at step `j` and exponent `q`. -/
noncomputable def renkfMeanConst (φ normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res : ℕ → ℝ) (j : ℕ) (q : ℝ) : ℝ :=
  (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j q).2.2.1

lemma renkfMeanConst_def (φ normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res : ℕ → ℝ) (j : ℕ) (q : ℝ) :
    renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res j q =
      (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j q).2.2.1 := by rfl

/-- Recursive analysis-covariance constant at step `j` and exponent `q`. -/
noncomputable def renkfCovConst (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ)
    (j : ℕ) : ℝ :=
  (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ (fun _ ↦ 0) j q).2.2.2

lemma renkfCovConst_def (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) (j : ℕ) :
    renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ q j =
      (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ (fun _ ↦ 0) j q).2.2.2 := by
  rfl

/-- Perturbed-observation (`φ = 1`) analysis-mean constant for Theorem 3.1. -/
@[expose] noncomputable def renkfPoMeanConst (normS₀ normA normH normΓinv normΓ normΞ q : ℝ)
    (res : ℕ → ℝ) (j : ℕ) : ℝ :=
  renkfMeanConst 1 normS₀ normA normH normΓinv normΓ normΞ res j q

/-- Perturbed-observation (`φ = 1`) analysis-covariance constant for Theorem 3.1. -/
@[expose] noncomputable def renkfPoCovConst (normS₀ normA normH normΓinv normΓ normΞ q : ℝ)
    (j : ℕ) : ℝ :=
  renkfCovConst 1 normS₀ normA normH normΓinv normΓ normΞ q j

/-- Deterministic square-root (`φ = 0`) analysis-mean constant for Remark 2 (independent of
`‖Γ‖`). -/
@[expose] noncomputable def renkfSqRtMeanConst (normS₀ normA normH normΓinv normΞ q : ℝ)
    (res : ℕ → ℝ) (j : ℕ) : ℝ :=
  renkfMeanConst 0 normS₀ normA normH normΓinv 0 normΞ res j q

/-- Deterministic square-root (`φ = 0`) analysis-covariance constant for Remark 2 (independent of
`‖Γ‖`). -/
@[expose] noncomputable def renkfSqRtCovConst (normS₀ normA normH normΓinv normΞ q : ℝ)
    (j : ℕ) : ℝ :=
  renkfCovConst 0 normS₀ normA normH normΓinv 0 normΞ q j

lemma renkfTraceConst_zero (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) :
    renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q 0 = normS₀ := by rfl

lemma renkfForecastCovConst_zero (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) :
    renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ q 0 = 0 := by rfl

lemma renkfMeanConst_zero (φ normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res : ℕ → ℝ) (q : ℝ) :
    renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res 0 q = 0 := by rfl

lemma renkfCovConst_zero (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) :
    renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ q 0 = 0 := by rfl

lemma renkfForecastCovConst_succ (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) (j : ℕ) :
    renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ q (j + 1) =
      normA ^ 2 * (centeredSampleCovLqConst q *
          Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
            renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ q j) *
          Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q j) +
          renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ q j) +
        centeredSampleCovLqConst q * normΞ +
        2 * normA * gaussianCrossCovLqConst q * Real.sqrt normΞ *
          (Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q j) +
            Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
              renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ q j)) := by
  rfl

lemma renkfTraceConst_succ (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) (j : ℕ) :
    renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q (j + 1) =
      (2 * gaussianTraceLqConst q + 2) *
          (normA ^ 2 * renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q j + normΞ) +
        if φ = 0 then 0 else
          normH ^ 2 * normΓinv ^ 2 * centeredSampleCovLqConst (4 * q) * normΓ *
              (kalmanForecastCovNormBound normS₀ normA normΞ j +
                renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (4 * q) (j + 1)) *
              ((2 * gaussianTraceLqConst (2 * q) + 2) *
                (normA ^ 2 * renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j +
                  normΞ)) +
            2 * normΓinv * normH *
              (gaussianCrossCovLqConst (2 * q) *
                (normA * Real.sqrt normΓ *
                  (Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j) +
                    Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
                      renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j)) +
                  Real.sqrt (normΓ * normΞ))) *
              ((2 * gaussianTraceLqConst (2 * q) + 2) *
                (normA ^ 2 * renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j +
                  normΞ)) +
            2 * normH ^ 3 * normΓinv ^ 2 *
              (kalmanForecastCovNormBound normS₀ normA normΞ j +
                renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (4 * q) (j + 1)) *
              (gaussianCrossCovLqConst (4 * q) *
                (normA * Real.sqrt normΓ *
                  (Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (4 * q) j) +
                    Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
                      renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ (4 * q) j)) +
                  Real.sqrt (normΓ * normΞ))) *
              ((2 * gaussianTraceLqConst (2 * q) + 2) *
                (normA ^ 2 * renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j +
                  normΞ)) := by
  rfl

lemma renkfStepConsts_fst_congr (φ normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res₁ res₂ : ℕ → ℝ) (j : ℕ) (q : ℝ) :
    (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res₁ j q).1 =
      (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res₂ j q).1 ∧
    (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res₁ j q).2.1 =
      (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res₂ j q).2.1 ∧
    (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res₁ j q).2.2.2 =
      (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res₂ j q).2.2.2 := by
  induction j generalizing q with
  | zero => simp [renkfStepConsts]
  | succ j ih =>
    have ihq := ih q
    have ih2 := ih (2 * q)
    have ih4 := ih (4 * q)
    dsimp only [renkfStepConsts]
    refine ⟨?_, ?_, ?_⟩
    · simp only [ihq.1, ih2.1, ih2.2.2, ih4.1, ih4.2.2]
    · simp only [ihq.1, ihq.2.2]
    · simp only [ihq.1, ihq.2.2, ih2.1, ih2.2.2, ih4.1, ih4.2.2]

lemma renkfMeanConst_succ (φ normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res : ℕ → ℝ) (j : ℕ) (q : ℝ) :
    renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res (j + 1) q =
      (normA * (gaussianMeanLqConst q *
          Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q j) +
          renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res j q) +
          gaussianMeanLqConst q * Real.sqrt normΞ) +
        normH ^ 2 * normΓinv *
          (kalmanForecastCovNormBound normS₀ normA normΞ j +
            renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) (j + 1)) *
          (normA * (gaussianMeanLqConst (2 * q) *
            Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j) +
            renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res j (2 * q)) +
            gaussianMeanLqConst (2 * q) * Real.sqrt normΞ) +
        normH * normΓinv * (1 + normH ^ 2 * normΓinv *
          kalmanForecastCovNormBound normS₀ normA normΞ j) *
          max (res (j + 1)) 0 *
          renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ q (j + 1) +
        if φ = 0 then 0 else
          normH * normΓinv *
            (kalmanForecastCovNormBound normS₀ normA normΞ j +
              renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) (j + 1)) *
            gaussianMeanLqConst (2 * q) * Real.sqrt normΓ := by
  have hcq :=
    renkfStepConsts_fst_congr φ normS₀ normA normH normΓinv normΓ normΞ res (fun _ ↦ 0) j q
  have hc2 :=
    renkfStepConsts_fst_congr φ normS₀ normA normH normΓinv normΓ normΞ res (fun _ ↦ 0) j (2 * q)
  dsimp only [renkfMeanConst, renkfForecastCovConst, renkfTraceConst, renkfStepConsts]
  simp only [hcq.1, hcq.2.2, hc2.1, hc2.2.2]

lemma renkfCovConst_succ (φ normS₀ normA normH normΓinv normΓ normΞ q : ℝ) (j : ℕ) :
    renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ q (j + 1) =
      (1 + normH ^ 2 * normΓinv * kalmanForecastCovNormBound normS₀ normA normΞ j) *
          renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ q (j + 1) +
        (normH ^ 2 * normΓinv + normH ^ 4 * normΓinv ^ 2 *
          kalmanForecastCovNormBound normS₀ normA normΞ j) *
          (kalmanForecastCovNormBound normS₀ normA normΞ j +
            renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) (j + 1)) *
          renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) (j + 1) +
        if φ = 0 then 0 else
          normH ^ 2 * normΓinv ^ 2 *
              (kalmanForecastCovNormBound normS₀ normA normΞ j +
                renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (4 * q) (j +
                  1)) ^ 2 *
              centeredSampleCovLqConst (2 * q) * normΓ +
            2 * normH * normΓinv *
              (kalmanForecastCovNormBound normS₀ normA normΞ j +
                renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) (j + 1)) *
              (gaussianCrossCovLqConst (2 * q) *
                (normA * Real.sqrt normΓ *
                  (Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j) +
                    Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
                      renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j)) +
                  Real.sqrt (normΓ * normΞ))) +
            2 * normH ^ 3 * normΓinv ^ 2 *
              (kalmanForecastCovNormBound normS₀ normA normΞ j +
                renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ (4 * q) (j +
                  1)) ^ 2 *
              (gaussianCrossCovLqConst (2 * q) *
                (normA * Real.sqrt normΓ *
                  (Real.sqrt (renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j) +
                    Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
                      renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ (2 * q) j)) +
                  Real.sqrt (normΓ * normΞ))) := by
  rfl

/-- `renkfMeanConst` depends on `res` only through `{res l | 1 ≤ l ≤ j}`. -/
theorem renkfMeanConst_congr (φ normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    {res₁ res₂ : ℕ → ℝ} (j : ℕ) (hres : ∀ l ∈ Finset.Icc 1 j, res₁ l = res₂ l) (q : ℝ) :
    renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res₁ j q =
      renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res₂ j q := by
  induction j generalizing q with
  | zero => simp [renkfMeanConst, renkfStepConsts]
  | succ j ih =>
    have hsub : ∀ l ∈ Finset.Icc 1 j, res₁ l = res₂ l := fun l hl ↦
      hres l (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2.trans
        (Nat.le_succ j)⟩)
    have hj1 : res₁ (j + 1) = res₂ (j + 1) :=
      hres (j + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have ihq := ih hsub q
    have ih2 := ih hsub (2 * q)
    have hcq := renkfStepConsts_fst_congr φ normS₀ normA normH normΓinv normΓ normΞ res₁ res₂ j q
    have hc2 :=
      renkfStepConsts_fst_congr φ normS₀ normA normH normΓinv normΓ normΞ res₁ res₂ j (2 * q)
    dsimp only [renkfMeanConst] at ihq ih2 ⊢
    dsimp only [renkfStepConsts]
    simp only [ihq, ih2, hcq.1, hcq.2.2, hc2.1, hc2.2.2, hj1]

private lemma gaussianTraceLqConst_nonneg {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ gaussianTraceLqConst q := by
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · simp [gaussianTraceLqConst_def, subexpLqConst_def]
  · exact (gaussianTraceLqConst_pos hqpos).le

lemma renkfStepConsts_nonneg (φ : ℝ) {normS₀ normA normH normΓinv normΓ normΞ : ℝ}
    (hS₀ : 0 ≤ normS₀) (hA : 0 ≤ normA) (hH : 0 ≤ normH) (hΓinv : 0 ≤ normΓinv)
    (hΓ : 0 ≤ normΓ) (hΞ : 0 ≤ normΞ) (res : ℕ → ℝ) :
    ∀ j : ℕ, ∀ {q : ℝ}, 0 ≤ q →
      0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j q).1 ∧
      0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j q).2.1 ∧
      0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j q).2.2.1 ∧
      0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j q).2.2.2
  | 0, _, _ => ⟨hS₀, le_rfl, le_rfl, le_rfl⟩
  | j + 1, q, hq => by
    have ihq := renkfStepConsts_nonneg φ hS₀ hA hH hΓinv hΓ hΞ res j hq
    have ih2 := renkfStepConsts_nonneg φ hS₀ hA hH hΓinv hΓ hΞ res j (by linarith : 0 ≤ 2 * q)
    have ih4 := renkfStepConsts_nonneg φ hS₀ hA hH hΓinv hΓ hΞ res j (by linarith : 0 ≤ 4 * q)
    have hSbd : 0 ≤ kalmanCovNormBound normS₀ normA normΞ j :=
      kalmanCovNormBound_nonneg hS₀ hA hΞ j
    have hCbd : 0 ≤ kalmanForecastCovNormBound normS₀ normA normΞ j :=
      kalmanForecastCovNormBound_nonneg hS₀ hA hΞ j
    have hfc_nn (r : ℝ) (hr : 0 ≤ r)
        (htr : 0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1)
        (hcv : 0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).2.2.2) :
        0 ≤ normA ^ 2 * (centeredSampleCovLqConst r *
              Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
                (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).2.2.2) *
              Real.sqrt (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1 +
              (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).2.2.2) +
            centeredSampleCovLqConst r * normΞ +
            2 * normA * gaussianCrossCovLqConst r * Real.sqrt normΞ *
              (Real.sqrt (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1 +
                Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
                  (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ
                    res j r).2.2.2)) := by
      have _ := (centeredSampleCovLqConst_pos hr).le
      have _ := (gaussianCrossCovLqConst_pos hr).le
      positivity
    have hmErr_nn (r : ℝ)
        (htr : 0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1)
        (hmn : 0 ≤
          (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).2.2.1) :
        0 ≤ normA * (gaussianMeanLqConst r *
              Real.sqrt (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1 +
              (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).2.2.1) +
            gaussianMeanLqConst r * Real.sqrt normΞ := by
      have _ := (gaussianMeanLqConst_pos r).le
      positivity
    have hcuη_nn (r : ℝ) (hr : 0 ≤ r) :
        0 ≤ gaussianCrossCovLqConst r * (normA * Real.sqrt normΓ *
            (Real.sqrt (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1 +
              Real.sqrt (kalmanCovNormBound normS₀ normA normΞ j +
                (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).2.2.2)) +
            Real.sqrt (normΓ * normΞ)) := by
      have _ := (gaussianCrossCovLqConst_pos hr).le
      positivity
    have htrErr_nn (r : ℝ) (hr : 0 ≤ r)
        (htr : 0 ≤ (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1) :
        0 ≤ (2 * gaussianTraceLqConst r + 2) *
            (normA ^ 2 * (renkfStepConsts φ normS₀ normA normH normΓinv normΓ normΞ res j r).1 +
              normΞ) := by
      have _ := gaussianTraceLqConst_nonneg hr
      positivity
    have hfcq := hfc_nn q hq ihq.1 ihq.2.2.2
    have hfc2 := hfc_nn (2 * q) (by linarith) ih2.1 ih2.2.2.2
    have hfc4 := hfc_nn (4 * q) (by linarith) ih4.1 ih4.2.2.2
    have hmq := hmErr_nn q ihq.1 ihq.2.2.1
    have hm2 := hmErr_nn (2 * q) ih2.1 ih2.2.2.1
    have hcu2 := hcuη_nn (2 * q) (by linarith)
    have hcu4 := hcuη_nn (4 * q) (by linarith)
    have htrq := htrErr_nn q hq ihq.1
    have htr2 := htrErr_nn (2 * q) (by linarith) ih2.1
    have hcc2 := (centeredSampleCovLqConst_pos (by linarith : 0 ≤ 2 * q)).le
    have hcc4 := (centeredSampleCovLqConst_pos (by linarith : 0 ≤ 4 * q)).le
    have hgm2 := (gaussianMeanLqConst_pos (2 * q)).le
    have hres_nn : 0 ≤ max (res (j + 1)) 0 := le_max_right _ _
    dsimp only [renkfStepConsts]
    refine ⟨?_, hfcq, ?_, ?_⟩
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · split_ifs <;> positivity

lemma renkfTraceConst_nonneg (φ : ℝ) {normS₀ normA normH normΓinv normΓ normΞ q : ℝ}
    (hS₀ : 0 ≤ normS₀) (hA : 0 ≤ normA) (hH : 0 ≤ normH) (hΓinv : 0 ≤ normΓinv)
    (hΓ : 0 ≤ normΓ) (hΞ : 0 ≤ normΞ) (hq : 0 ≤ q) (j : ℕ) :
    0 ≤ renkfTraceConst φ normS₀ normA normH normΓinv normΓ normΞ q j :=
  (renkfStepConsts_nonneg φ hS₀ hA hH hΓinv hΓ hΞ (fun _ ↦ 0) j hq).1

lemma renkfForecastCovConst_nonneg (φ : ℝ) {normS₀ normA normH normΓinv normΓ normΞ q : ℝ}
    (hS₀ : 0 ≤ normS₀) (hA : 0 ≤ normA) (hH : 0 ≤ normH) (hΓinv : 0 ≤ normΓinv)
    (hΓ : 0 ≤ normΓ) (hΞ : 0 ≤ normΞ) (hq : 0 ≤ q) (j : ℕ) :
    0 ≤ renkfForecastCovConst φ normS₀ normA normH normΓinv normΓ normΞ q j :=
  (renkfStepConsts_nonneg φ hS₀ hA hH hΓinv hΓ hΞ (fun _ ↦ 0) j hq).2.1

lemma renkfMeanConst_nonneg (φ : ℝ) {normS₀ normA normH normΓinv normΓ normΞ : ℝ}
    (hS₀ : 0 ≤ normS₀) (hA : 0 ≤ normA) (hH : 0 ≤ normH) (hΓinv : 0 ≤ normΓinv)
    (hΓ : 0 ≤ normΓ) (hΞ : 0 ≤ normΞ) (res : ℕ → ℝ) (j : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ renkfMeanConst φ normS₀ normA normH normΓinv normΓ normΞ res j q :=
  (renkfStepConsts_nonneg φ hS₀ hA hH hΓinv hΓ hΞ res j hq).2.2.1

lemma renkfCovConst_nonneg (φ : ℝ) {normS₀ normA normH normΓinv normΓ normΞ q : ℝ}
    (hS₀ : 0 ≤ normS₀) (hA : 0 ≤ normA) (hH : 0 ≤ normH) (hΓinv : 0 ≤ normΓinv)
    (hΓ : 0 ≤ normΓ) (hΞ : 0 ≤ normΞ) (hq : 0 ≤ q) (j : ℕ) :
    0 ≤ renkfCovConst φ normS₀ normA normH normΓinv normΓ normΞ q j :=
  (renkfStepConsts_nonneg φ hS₀ hA hH hΓinv hΓ hΞ (fun _ ↦ 0) j hq).2.2.2

private lemma renkfStepConsts_zero_normΓ (normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res : ℕ → ℝ) (j : ℕ) (q : ℝ) :
    renkfStepConsts 0 normS₀ normA normH normΓinv normΓ normΞ res j q =
      renkfStepConsts 0 normS₀ normA normH normΓinv 0 normΞ res j q := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have ihq := ih q
    have ih2 := ih (2 * q)
    dsimp only [renkfStepConsts]
    simp only [↓reduceIte, add_zero, ihq, ih2]

lemma renkfMeanConst_zero_eq_sqRt (normS₀ normA normH normΓinv normΓ normΞ : ℝ)
    (res : ℕ → ℝ) (j : ℕ) (q : ℝ) :
    renkfMeanConst 0 normS₀ normA normH normΓinv normΓ normΞ res j q =
      renkfSqRtMeanConst normS₀ normA normH normΓinv normΞ q res j := by
  simp only [renkfSqRtMeanConst, renkfMeanConst, renkfStepConsts_zero_normΓ]

lemma renkfCovConst_zero_eq_sqRt (normS₀ normA normH normΓinv normΓ normΞ q : ℝ) (j : ℕ) :
    renkfCovConst 0 normS₀ normA normH normΓinv normΓ normΞ q j =
      renkfSqRtCovConst normS₀ normA normH normΓinv normΞ q j := by
  simp only [renkfSqRtCovConst, renkfCovConst, renkfStepConsts_zero_normΓ]

/-- Unified effective-dimension convergence rate for `φ ∈ {0, 1}`: equals
`max (√(r₂(S₀)/N)) (√(r₂(Ξ)/N))` when `φ = 0` and
`max (√(r₂(S₀)/N)) (max (√(r₂(Ξ)/N)) (√(r₂(Γ)/N)))` when `φ = 1`. -/
noncomputable def renkfEffectiveRate {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) (S₀ Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ)
    (N : ℕ) : ℝ :=
  max (Real.sqrt (effectiveDim S₀ / N))
    (max (Real.sqrt (effectiveDim Ξ / N))
      (if φ = 0 then 0 else Real.sqrt (effectiveDim Γ / N)))

lemma renkfEffectiveRate_def {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) (S₀ Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) :
    renkfEffectiveRate φ S₀ Ξ Γ N =
      max (Real.sqrt (effectiveDim S₀ / N))
        (max (Real.sqrt (effectiveDim Ξ / N))
          (if φ = 0 then 0 else Real.sqrt (effectiveDim Γ / N))) := by rfl

@[simp]
lemma renkfEffectiveRate_zero {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (S₀ Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) :
    renkfEffectiveRate 0 S₀ Ξ Γ N =
      max (Real.sqrt (effectiveDim S₀ / N)) (Real.sqrt (effectiveDim Ξ / N)) := by
  rw [renkfEffectiveRate_def]
  simp only [↓reduceIte, max_eq_left (Real.sqrt_nonneg _)]

@[simp]
lemma renkfEffectiveRate_one {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (S₀ Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) :
    renkfEffectiveRate 1 S₀ Ξ Γ N =
      max (Real.sqrt (effectiveDim S₀ / N))
        (max (Real.sqrt (effectiveDim Ξ / N)) (Real.sqrt (effectiveDim Γ / N))) := by
  simp [renkfEffectiveRate_def]

lemma renkfEffectiveRate_nonneg {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) (S₀ Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) :
    0 ≤ renkfEffectiveRate φ S₀ Ξ Γ N :=
  (Real.sqrt_nonneg _).trans (le_max_left _ _)

lemma sqrt_div_le_one_of_le {x : ℝ} {N : ℕ} (hx : x ≤ (N : ℝ)) :
    Real.sqrt (x / N) ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    exact Real.sqrt_le_one.mpr (div_le_one_of_le₀ hx hNpos.le)

lemma renkfEffectiveRate_le_one {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) {S₀ Ξ : Matrix d d ℝ} {Γ : Matrix k k ℝ} {N : ℕ}
    (hN : max (effectiveDim S₀)
      (max (effectiveDim Ξ) (if φ = 0 then 0 else effectiveDim Γ)) ≤ (N : ℝ)) :
    renkfEffectiveRate φ S₀ Ξ Γ N ≤ 1 := by
  rw [renkfEffectiveRate_def]
  have hS₀ : effectiveDim S₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hΞ : effectiveDim Ξ ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  refine max_le (sqrt_div_le_one_of_le hS₀) (max_le (sqrt_div_le_one_of_le hΞ) ?_)
  split_ifs with hφ
  · norm_num
  · have hΓ : effectiveDim Γ ≤ (N : ℝ) := by
      have h' := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
      simpa [hφ] using h'
    exact sqrt_div_le_one_of_le hΓ

lemma sqrt_max_effectiveDim_div_le_rate {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) (S₀ Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ) :
    Real.sqrt (max (effectiveDim S₀) (effectiveDim Ξ) / N) ≤ renkfEffectiveRate φ S₀ Ξ Γ N := by
  rw [renkfEffectiveRate_def]
  rcases le_total (effectiveDim S₀) (effectiveDim Ξ) with h | h
  · rw [max_eq_right h]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact le_max_left _ _

lemma sqrt_trace_div_le_rate {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) (S₀ : Matrix d d ℝ) {Ξ : Matrix d d ℝ}
    (hΞ : Ξ.PosSemidef) (Γ : Matrix k k ℝ) (N : ℕ) :
    Real.sqrt (Ξ.trace / N) ≤ Real.sqrt ‖Ξ‖ * renkfEffectiveRate φ S₀ Ξ Γ N := by
  rw [trace_eq_l2_opNorm_mul_effectiveDim hΞ, mul_div_assoc,
    Real.sqrt_mul (norm_nonneg Ξ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [renkfEffectiveRate_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

lemma sqrt_trace_gamma_div_le_rate {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] {φ : ℝ} (hφ : φ ≠ 0) (S₀ Ξ : Matrix d d ℝ)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef) (N : ℕ) :
    Real.sqrt (Γ.trace / N) ≤ Real.sqrt ‖Γ‖ * renkfEffectiveRate φ S₀ Ξ Γ N := by
  rw [trace_eq_l2_opNorm_mul_effectiveDim hΓ, mul_div_assoc,
    Real.sqrt_mul (norm_nonneg Γ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [renkfEffectiveRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hφ]
  exact (le_max_right _ _).trans (le_max_right _ _)

lemma sqrt_mul_max_eff_div_le {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (φ : ℝ) (S₀ Ξ : Matrix d d ℝ) (Γ : Matrix k k ℝ) (N : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c * max (effectiveDim S₀) (effectiveDim Ξ) / N) ≤
      Real.sqrt c * renkfEffectiveRate φ S₀ Ξ Γ N := by
  rw [mul_div_assoc, Real.sqrt_mul hc]
  exact mul_le_mul_of_nonneg_left (sqrt_max_effectiveDim_div_le_rate φ S₀ Ξ Γ N)
    (Real.sqrt_nonneg _)

end RecursiveConstants

end Papers.arxiv_2308_08751
