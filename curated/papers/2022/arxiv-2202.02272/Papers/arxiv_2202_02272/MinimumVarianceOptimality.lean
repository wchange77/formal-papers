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

public import Papers.arxiv_2202_02272.Defs
public import Papers.arxiv_2202_02272.LinearMinimumVariance
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Minimum-Variance Optimality, Multi-Model Kalman Recovery, and Weight-Matrix Analysis

Second half of Appendix A and Section 2.3 (
diagonal weights) for `arXiv:2202.02272v1`:
1. Completion of squares in covariance space, Loewner and trace MVLUE optimality, strict
   uniqueness `mvlueTraceObjective_eq_optimal_iff`, and stochastic minimum-variance optimality.
2. Identity-operator multi-sensor fusion (`G = 1`) and diagonal vector-weight equivalence.
3. Specialization $L = M + 1$ over `Option μ` (`mmAugmentedSpace`) recovering `mmAnalysisCov` and
   `mmAnalysisState` together with direct Loewner / $L^2$ MVLUE optimality for `mmAnalysisState`.
4. Multivariate non-positivity counterexample `exists_mvlue_weight_mul_not_posSemidef` refuting
   the post-proof remark at line 1027, plus similarity symmetrization, precision-weighted
   positivity, commutativity iff, and scalar (`[Unique ι]`) positivity repairs.

## Main declarations

* `Papers.arxiv_2202_02272.posSemidef_mvlueErrorCovFormula_sub_optimal`,
  `Papers.arxiv_2202_02272.mvlueTraceObjective_optimal_le`,
  `Papers.arxiv_2202_02272.mvlueTraceObjective_eq_optimal_iff`,
  `Papers.arxiv_2202_02272.posSemidef_vecCov_mvlueError_sub_optimal`,
  `Papers.arxiv_2202_02272.integral_sq_norm_mvlueError_optimal_le`,
  `Papers.arxiv_2202_02272.mvlueTraceObjective_id_optimal_le`,
  `Papers.arxiv_2202_02272.mvlueTraceObjective_diagonal_vectorWeights_le`,
  `Papers.arxiv_2202_02272.mvlueOptimalCov_mmAugmented`,
  `Papers.arxiv_2202_02272.linearFusionEstimator_mvlueOptimalWeights_mmAugmented`,
  `Papers.arxiv_2202_02272.posSemidef_vecCov_mmAnalysisError_sub_optimal`,
  `Papers.arxiv_2202_02272.integral_sq_norm_mmAnalysisState_optimal_le`.
* `Papers.arxiv_2202_02272.exists_mvlue_weight_mul_not_posSemidef`,
  `Papers.arxiv_2202_02272.sqrt_inv_mul_mvlueOptimalWeights_mul_sqrt_eq`,
  `Papers.arxiv_2202_02272.posSemidef_symmetrized_mvlueWeight`,
  `Papers.arxiv_2202_02272.posSemidef_one_sub_symmetrized_mvlueWeight`,
  `Papers.arxiv_2202_02272.posSemidef_mvluePrecision_mul_mvlueOptimalWeights_mul`,
  `Papers.arxiv_2202_02272.posSemidef_mvlueOptimalWeights_mul_iff_commute`,
  `Papers.arxiv_2202_02272.posSemidef_mvlueOptimalWeights_mul_of_unique`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`):
  * Section 2.3 diagonal vector-weight remark (line 410).
  * Appendix A, Theorem 1, $L = M + 1$ specialization to –,
    and post-proof remark (lines 897–1030).

## Formalization Notes

* Appendix A post-proof remark (`mmda_arxiv_final.tex:1027`): claims
  $\mathbf{A}_\ell \mathbf{G}_\ell$ are positive semidefinite matrices in the multivariate setting;
  refuted for $n \ge 2$ by `exists_mvlue_weight_mul_not_posSemidef` and repaired via similarity,
  precision weighting, commutativity, and scalar (`[Unique ι]`) theorems.
-/

public section

namespace Papers.arxiv_2202_02272

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal

/-! ### Minimum-variance optimality and specialization to the multi-model Kalman filter -/

section OptimalityAndSpecialization
section CoreOptimality
variable {Ω ι κ : Type*} {n : κ → Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]

/-- Under positive definite precision, `mvlueOptimalWeights G P` is unbiased. -/
theorem isLinearUnbiasedWeights_mvlueOptimalWeights (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (hPrec : (mvluePrecision G P).PosDef) :
    IsLinearUnbiasedWeights G (mvlueOptimalWeights G P) :=
  isLinearUnbiasedWeights_mvlueOptimalWeights_of_isUnit G P hPrec.isUnit

/-- Error covariance of `mvlueOptimalWeights G P` equals `mvlueOptimalCov G P`. -/
theorem mvlueErrorCovFormula_mvlueOptimalWeights (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) :
    mvlueErrorCovFormula P (mvlueOptimalWeights G P) = mvlueOptimalCov G P := by
  have hCsymm : (mvlueOptimalCov G P).IsSymm := by
    rw [mvlueOptimalCov_def]; exact hPrec.inv.isHermitian.isSymm
  have hterm : ∀ ℓ, mvlueOptimalWeights G P ℓ * P ℓ * (mvlueOptimalWeights G P ℓ)ᵀ =
      mvlueOptimalCov G P * ((G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ) * mvlueOptimalCov G P := fun ℓ ↦ by
    have hPinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hP ℓ).isUnit)
    rw [mvlueOptimalWeights_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hP ℓ).inv.isHermitian.isSymm.eq, hCsymm.eq]
    calc _ = mvlueOptimalCov G P * (G ℓ)ᵀ * ((P ℓ)⁻¹ * P ℓ) *
            ((P ℓ)⁻¹ * (G ℓ * mvlueOptimalCov G P)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [mvlueErrorCovFormula_def]; simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← mvluePrecision_def, mvlueOptimalCov_def,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPrec.isUnit), Matrix.one_mul]

/-- Completion-of-squares decomposition for any unbiased weight family `A`. -/
theorem mvlueErrorCovFormula_eq_add_excess {G : ∀ ℓ, Matrix (n ℓ) ι ℝ}
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) {A : ∀ ℓ, Matrix ι (n ℓ) ℝ}
    (hA : IsLinearUnbiasedWeights G A) : mvlueErrorCovFormula P A = mvlueOptimalCov G P +
      ∑ ℓ, (A ℓ - mvlueOptimalWeights G P ℓ) * P ℓ * (A ℓ - mvlueOptimalWeights G P ℓ)ᵀ := by
  set A₀ := mvlueOptimalWeights G P
  set Δ : ∀ ℓ, Matrix ι (n ℓ) ℝ := fun ℓ ↦ A ℓ - A₀ ℓ
  have hCsymm : (mvlueOptimalCov G P).IsSymm := by
    rw [mvlueOptimalCov_def]; exact hPrec.inv.isHermitian.isSymm
  have hA₀ := isLinearUnbiasedWeights_mvlueOptimalWeights G P hPrec
  have hcross₁ : (∑ ℓ, Δ ℓ * P ℓ * (A₀ ℓ)ᵀ) = 0 := by
    have hterm : ∀ ℓ, Δ ℓ * P ℓ * (A₀ ℓ)ᵀ = (Δ ℓ * G ℓ) * mvlueOptimalCov G P := fun ℓ ↦ by
      have hPPinv := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hP ℓ).isUnit)
      rw [show A₀ ℓ = mvlueOptimalCov G P * (G ℓ)ᵀ * (P ℓ)⁻¹ from mvlueOptimalWeights_def G P ℓ,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (hP ℓ).inv.isHermitian.isSymm.eq, hCsymm.eq]
      calc _ = Δ ℓ * (P ℓ * (P ℓ)⁻¹) * (G ℓ * mvlueOptimalCov G P) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hPPinv, Matrix.mul_one, Matrix.mul_assoc]
    simp_rw [hterm]; rw [← Finset.sum_mul, show (∑ ℓ, Δ ℓ * G ℓ) = 0 by
      simp [Δ, Matrix.sub_mul, Finset.sum_sub_distrib,
        (isLinearUnbiasedWeights_iff G A).mp hA, (isLinearUnbiasedWeights_iff G A₀).mp hA₀],
      Matrix.zero_mul]
  have hcross₂ : (∑ ℓ, A₀ ℓ * P ℓ * (Δ ℓ)ᵀ) = 0 := by
    rw [show (∑ ℓ, A₀ ℓ * P ℓ * (Δ ℓ)ᵀ) = (∑ ℓ, Δ ℓ * P ℓ * (A₀ ℓ)ᵀ)ᵀ by
      rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (hP ℓ).isHermitian.isSymm.eq, Matrix.mul_assoc], hcross₁, Matrix.transpose_zero]
  have hsplit : ∀ ℓ, A ℓ * P ℓ * (A ℓ)ᵀ = A₀ ℓ * P ℓ * (A₀ ℓ)ᵀ + Δ ℓ * P ℓ * (A₀ ℓ)ᵀ +
      A₀ ℓ * P ℓ * (Δ ℓ)ᵀ + Δ ℓ * P ℓ * (Δ ℓ)ᵀ := fun ℓ ↦ by
    rw [(add_sub_cancel (A₀ ℓ) (A ℓ)).symm, Matrix.transpose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  rw [mvlueErrorCovFormula_def, ← mvlueErrorCovFormula_mvlueOptimalWeights G hP hPrec,
    mvlueErrorCovFormula_def]
  simp_rw [hsplit]; simp only [Finset.sum_add_distrib, hcross₁, hcross₂, add_zero]; rfl

/-- Loewner matrix covariance optimality of `mvlueOptimalWeights G P` over all unbiased `A`. -/
theorem posSemidef_mvlueErrorCovFormula_sub_optimal {G : ∀ ℓ, Matrix (n ℓ) ι ℝ}
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) {A : ∀ ℓ, Matrix ι (n ℓ) ℝ}
    (hA : IsLinearUnbiasedWeights G A) :
    (mvlueErrorCovFormula P A - mvlueOptimalCov G P).PosSemidef := by
  rw [mvlueErrorCovFormula_eq_add_excess hP hPrec hA, add_sub_cancel_left]
  exact Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦
    (hP ℓ).posSemidef.mul_mul_conjTranspose_same (A ℓ - mvlueOptimalWeights G P ℓ)

/-- Scalar minimum-variance inequality: `mvlueOptimalWeights G P` minimizes `mvlueTraceObjective`.
-/
theorem mvlueTraceObjective_optimal_le {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) (hPrec : (mvluePrecision G P).PosDef)
    {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A) :
    mvlueTraceObjective P (mvlueOptimalWeights G P) ≤ mvlueTraceObjective P A := by
  have htr := (posSemidef_mvlueErrorCovFormula_sub_optimal hP hPrec hA).trace_nonneg
  rw [Matrix.trace_sub, ← mvlueErrorCovFormula_mvlueOptimalWeights G hP hPrec,
    ← mvlueTraceObjective_def, ← mvlueTraceObjective_def] at htr; linarith

/-- Strict uniqueness of minimum-variance optimal weights among unbiased linear estimators. -/
theorem mvlueTraceObjective_eq_optimal_iff {G : ∀ ℓ, Matrix (n ℓ) ι ℝ}
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) {A : ∀ ℓ, Matrix ι (n ℓ) ℝ}
    (hA : IsLinearUnbiasedWeights G A) :
    mvlueTraceObjective P A = mvlueTraceObjective P (mvlueOptimalWeights G P) ↔
      A = mvlueOptimalWeights G P := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  set Δ : ∀ ℓ, Matrix ι (n ℓ) ℝ := fun ℓ ↦ A ℓ - mvlueOptimalWeights G P ℓ
  have hsum_tr : (∑ ℓ, (Δ ℓ * P ℓ * (Δ ℓ)ᵀ).trace) = 0 := by
    have hcov := congr_arg Matrix.trace (mvlueErrorCovFormula_eq_add_excess hP hPrec hA)
    rw [Matrix.trace_add, Matrix.trace_sum, ← mvlueErrorCovFormula_mvlueOptimalWeights G hP hPrec,
      ← mvlueTraceObjective_def, ← mvlueTraceObjective_def, heq] at hcov; linarith
  have hzero_tr := (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦
    ((hP ℓ).posSemidef.mul_mul_conjTranspose_same (Δ ℓ)).trace_nonneg).mp hsum_tr
  ext ℓ i k
  have hM0 : Δ ℓ * P ℓ * (Δ ℓ)ᵀ = 0 :=
    ((hP ℓ).posSemidef.mul_mul_conjTranspose_same (Δ ℓ)).trace_eq_zero_iff.mp
      (hzero_tr ℓ (Finset.mem_univ ℓ))
  have hdiag : star (Δ ℓ i) ⬝ᵥ (P ℓ *ᵥ Δ ℓ i) = 0 := by
    rw [← Matrix.zero_apply (i := i) (j := i), ← hM0]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow0 : Δ ℓ i = 0 := (hP ℓ).mulVec_injective <| by
    rw [((hP ℓ).posSemidef.dotProduct_mulVec_zero_iff).mp hdiag, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (congr_fun hrow0 k)

/-- Stochastic Loewner covariance optimality of `mvlueOptimalWeights G P` over all unbiased `A`. -/
theorem posSemidef_vecCov_mvlueError_sub_optimal [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) (hPrec : (mvluePrecision G P).PosDef)
    {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A) (x : Ω → ι → ℝ)
    {e : ∀ ℓ, Ω → n ℓ → ℝ} (he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ)
    (he_cov : ∀ ℓ, vecCov μ (e ℓ) = P ℓ)
    (he_uncorr : Pairwise fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) :
    (vecCov μ (fun ω ↦ x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) -
      vecCov μ (fun ω ↦ x ω - linearFusionEstimator (mvlueOptimalWeights G P)
        (fun ℓ ↦ mvlueObservation G x e ℓ ω))).PosSemidef := by
  rw [vecCov_mvlueError_eq hA x he_lp he_cov he_uncorr,
    vecCov_mvlueError_eq (isLinearUnbiasedWeights_mvlueOptimalWeights G P hPrec)
      x he_lp he_cov he_uncorr, mvlueErrorCovFormula_mvlueOptimalWeights G hP hPrec]
  exact posSemidef_mvlueErrorCovFormula_sub_optimal hP hPrec hA

/-- Stochastic minimum-variance optimality of `mvlueOptimalWeights G P` in expected squared
Euclidean norm. -/
theorem integral_sq_norm_mvlueError_optimal_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) (hPrec : (mvluePrecision G P).PosDef)
    {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A) (x : Ω → ι → ℝ)
    {e : ∀ ℓ, Ω → n ℓ → ℝ} (he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ)
    (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0) (he_cov : ∀ ℓ, vecCov μ (e ℓ) = P ℓ)
    (he_uncorr : Pairwise fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) :
    ∫ ω, (∑ i, ((x ω - linearFusionEstimator (mvlueOptimalWeights G P)
      (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i) ^ 2) ∂μ ≤
    ∫ ω, (∑ i, ((x ω - linearFusionEstimator A
      (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i) ^ 2) ∂μ := by
  rw [integral_sq_norm_mvlueError_eq (isLinearUnbiasedWeights_mvlueOptimalWeights G P hPrec)
      x he_lp he_mean he_cov he_uncorr,
    integral_sq_norm_mvlueError_eq hA x he_lp he_mean he_cov he_uncorr]
  exact mvlueTraceObjective_optimal_le hP hPrec hA

/-- Stochastic uniqueness of `mvlueOptimalWeights G P` in expected squared Euclidean norm. -/
theorem integral_sq_norm_mvlueError_eq_optimal_iff [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) (hPrec : (mvluePrecision G P).PosDef)
    {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A) (x : Ω → ι → ℝ)
    {e : ∀ ℓ, Ω → n ℓ → ℝ} (he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ)
    (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0) (he_cov : ∀ ℓ, vecCov μ (e ℓ) = P ℓ)
    (he_uncorr : Pairwise fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) :
    (∫ ω, (∑ i, ((x ω - linearFusionEstimator A
      (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i) ^ 2) ∂μ =
    ∫ ω, (∑ i, ((x ω - linearFusionEstimator (mvlueOptimalWeights G P)
      (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i) ^ 2) ∂μ) ↔ A = mvlueOptimalWeights G P := by
  rw [integral_sq_norm_mvlueError_eq hA x he_lp he_mean he_cov he_uncorr,
    integral_sq_norm_mvlueError_eq (isLinearUnbiasedWeights_mvlueOptimalWeights G P hPrec)
      x he_lp he_mean he_cov he_uncorr]
  exact mvlueTraceObjective_eq_optimal_iff hP hPrec hA
end CoreOptimality

/-- Identity-operator multi-sensor fusion weights $(\sum_{\ell'} \mathbf{P}_{\ell'}^{-1})^{-1}
\mathbf{P}_\ell^{-1}$ when $\mathbf{G}_\ell = \mathbf{I}$. -/
theorem mvlueOptimalWeights_id {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : ∀ _ : κ, Matrix ι ι ℝ) (ℓ : κ) :
    mvlueOptimalWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P ℓ =
      (∑ ℓ' : κ, (P ℓ')⁻¹)⁻¹ * (P ℓ)⁻¹ := by
  simp [mvlueOptimalWeights_def, mvlueOptimalCov_def, mvluePrecision_def]

/-- Multi-sensor information fusion corollary ($\mathbf{G}_\ell = \mathbf{I}$): unique trace-risk
optimality of $(\sum_{\ell'} \mathbf{P}_{\ell'}^{-1})^{-1} \mathbf{P}_\ell^{-1}$. -/
theorem mvlueTraceObjective_id_optimal_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty κ] {P : ∀ _ : κ, Matrix ι ι ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    {A : ∀ _ : κ, Matrix ι ι ℝ} (hA : (∑ ℓ, A ℓ) = 1) :
    mvlueTraceObjective P (mvlueOptimalWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P) ≤
      mvlueTraceObjective P A ∧
    (mvlueTraceObjective P A =
      mvlueTraceObjective P (mvlueOptimalWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P) ↔
      A = mvlueOptimalWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P) := by
  have hPrec : (mvluePrecision (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P).PosDef := by
    simp only [mvluePrecision_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.posDef_sum Finset.univ_nonempty fun ℓ _ ↦ (hP ℓ).inv
  have hUnb : IsLinearUnbiasedWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) A := by
    simpa [isLinearUnbiasedWeights_iff] using hA
  exact ⟨mvlueTraceObjective_optimal_le hP hPrec hUnb,
    mvlueTraceObjective_eq_optimal_iff hP hPrec hUnb⟩

private lemma inv_diagonal_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  rw [Matrix.inv_diagonal, Ring.inverse_unit
    (Units.mk d (fun i ↦ (d i)⁻¹) (funext fun i ↦ mul_inv_cancel₀ (hd i).ne')
      (funext fun i ↦ inv_mul_cancel₀ (hd i).ne'))]
  rfl

/-- Coordinatewise vector-weight MVLUE specialization (`mmda_arxiv_final.tex:410`): when all
covariances `P ℓ = Matrix.diagonal (pDiag ℓ)` are diagonal with positive entries, any unbiased
vector weight family `w : κ → ι → ℝ` (`∀ i, ∑ ℓ, w ℓ i = 1`, encoded as diagonal matrices
`Matrix.diagonal (w ℓ)`) has trace risk bounded below by the inverse-variance optimal weights,
which are themselves diagonal. -/
theorem mvlueTraceObjective_diagonal_vectorWeights_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (pDiag : κ → ι → ℝ) (hp : ∀ ℓ i, 0 < pDiag ℓ i)
    (w : κ → ι → ℝ) (hw : ∀ i, (∑ ℓ : κ, w ℓ i) = 1) :
    let P : κ → Matrix ι ι ℝ := fun ℓ ↦ Matrix.diagonal (pDiag ℓ)
    mvlueTraceObjective P (mvlueOptimalWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P) ≤
      mvlueTraceObjective P (fun ℓ ↦ Matrix.diagonal (w ℓ)) ∧
    (mvlueTraceObjective P (fun ℓ ↦ Matrix.diagonal (w ℓ)) =
      mvlueTraceObjective P (mvlueOptimalWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P) ↔
      ∀ ℓ i, w ℓ i = (∑ ℓ' : κ, (pDiag ℓ' i)⁻¹)⁻¹ * (pDiag ℓ i)⁻¹) := by
  intro P
  have hP : ∀ ℓ, (P ℓ).PosDef := fun ℓ ↦ Matrix.PosDef.diagonal (hp ℓ)
  have hSum : (∑ ℓ : κ, Matrix.diagonal (w ℓ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.sum_apply, hw i]
    · simp [Matrix.sum_apply, hij]
  have hPinv : ∀ ℓ', (P ℓ')⁻¹ = Matrix.diagonal (fun k ↦ (pDiag ℓ' k)⁻¹) :=
    fun ℓ' ↦ inv_diagonal_of_pos (hp ℓ')
  have hsum_pos : ∀ k, 0 < ∑ ℓ' : κ, (pDiag ℓ' k)⁻¹ := fun k ↦
    Finset.sum_pos (fun ℓ' _ ↦ inv_pos.mpr (hp ℓ' k)) Finset.univ_nonempty
  have hprec : (∑ ℓ' : κ, (P ℓ')⁻¹) = Matrix.diagonal (fun k ↦ ∑ ℓ' : κ, (pDiag ℓ' k)⁻¹) := by
    simp_rw [hPinv]
    ext a b; by_cases hab : a = b
    · subst hab; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, hab]
  obtain ⟨hle, heq⟩ := mvlueTraceObjective_id_optimal_le hP hSum
  refine ⟨hle, heq.trans ⟨fun hA ℓ i ↦ ?_, fun hwOpt ↦ funext fun ℓ ↦ Matrix.ext fun i j ↦ ?_⟩⟩
  · have hii := congr_fun (congr_fun (congr_fun hA ℓ) i) i
    have hdiag : mvlueOptimalWeights (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) P ℓ i i =
        (∑ ℓ' : κ, (pDiag ℓ' i)⁻¹)⁻¹ * (pDiag ℓ i)⁻¹ := by
      rw [mvlueOptimalWeights_id, hprec, inv_diagonal_of_pos hsum_pos, hPinv ℓ,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    simpa [Matrix.diagonal_apply_eq] using hii.trans hdiag
  · rw [mvlueOptimalWeights_id, hprec, inv_diagonal_of_pos hsum_pos, hPinv ℓ,
      Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [hwOpt ℓ i]
    · simp [hij]

universe u

section AugmentedSpecialization
variable {μ nx : Type*} {ny : Type u} {nm : μ → Type u}

/-- Augmented dimension family on `Option μ` mapping `some m` to `nm m` and `none` to `ny`. -/
abbrev mmAugmentedSpace (nm : μ → Type u) (ny : Type u) : Option μ → Type u
  | some m => nm m
  | none => ny

/-- Finite-type instance on `mmAugmentedSpace nm ny o`. -/
local instance instFintypeMmAugmentedSpace [∀ m, Fintype (nm m)] [Fintype ny] :
    ∀ o : Option μ, Fintype (mmAugmentedSpace nm ny o)
  | some m => inferInstanceAs (Fintype (nm m))
  | none => inferInstanceAs (Fintype ny)

/-- Decidable-equality instance on `mmAugmentedSpace nm ny o`. -/
local instance instDecidableEqMmAugmentedSpace [∀ m, DecidableEq (nm m)] [DecidableEq ny] :
    ∀ o : Option μ, DecidableEq (mmAugmentedSpace nm ny o)
  | some m => inferInstanceAs (DecidableEq (nm m))
  | none => inferInstanceAs (DecidableEq ny)

/-- Augmented forward operators combining model projections `G m` (`some m`) and `H` (`none`). -/
def mmAugmentedG (G : ∀ m, Matrix (nm m) nx ℝ) (H : Matrix ny nx ℝ) :
    ∀ o : Option μ, Matrix (mmAugmentedSpace nm ny o) nx ℝ
  | some m => G m
  | none => H

/-- Evaluation of `mmAugmentedG` on `some m`. -/
@[simp, grind =] lemma mmAugmentedG_some (G : ∀ m, Matrix (nm m) nx ℝ) (H : Matrix ny nx ℝ)
    (m : μ) : mmAugmentedG G H (some m) = G m := by rfl

/-- Evaluation of `mmAugmentedG` on `none`. -/
@[simp, grind =] lemma mmAugmentedG_none (G : ∀ m, Matrix (nm m) nx ℝ) (H : Matrix ny nx ℝ) :
    mmAugmentedG G H none = H := by rfl

/-- Augmented error covariances combining forecast covariances `Pf m` (`some m`) and `R` (`none`).
-/
def mmAugmentedCov (Pf : ∀ m, Matrix (nm m) (nm m) ℝ) (R : Matrix ny ny ℝ) :
    ∀ o : Option μ, Matrix (mmAugmentedSpace nm ny o) (mmAugmentedSpace nm ny o) ℝ
  | some m => Pf m
  | none => R

/-- Evaluation of `mmAugmentedCov` on `some m`. -/
@[simp, grind =] lemma mmAugmentedCov_some (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (m : μ) : mmAugmentedCov Pf R (some m) = Pf m := by rfl

/-- Evaluation of `mmAugmentedCov` on `none`. -/
@[simp, grind =] lemma mmAugmentedCov_none (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) : mmAugmentedCov Pf R none = R := by rfl

/-- Augmented estimates combining model forecasts `xf m` (`some m`) and observation `y` (`none`).
-/
def mmAugmentedEst (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) :
    ∀ o : Option μ, mmAugmentedSpace nm ny o → ℝ
  | some m => xf m
  | none => y

/-- Evaluation of `mmAugmentedEst` on `some m`. -/
@[simp, grind =] lemma mmAugmentedEst_some (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) (m : μ) :
    mmAugmentedEst xf y (some m) = xf m := by rfl

/-- Evaluation of `mmAugmentedEst` on `none`. -/
@[simp, grind =] lemma mmAugmentedEst_none (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) :
    mmAugmentedEst xf y none = y := by rfl

/-- Specialization $L = M + 1$: `mvlueOptimalCov` over `Option μ` equals `mmAnalysisCov G Pf R H`.
-/
theorem mvlueOptimalCov_mmAugmented [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) :
    mvlueOptimalCov (mmAugmentedG G H) (mmAugmentedCov Pf R) = mmAnalysisCov G Pf R H := by
  have hprec : mvluePrecision (mmAugmentedG G H) (mmAugmentedCov Pf R) =
      mmAnalysisPrecision G Pf R H := by
    rw [mvluePrecision_def, Fintype.sum_option, mmAugmentedG_none, mmAugmentedCov_none,
      mmAnalysisPrecision_def, mmForecastPrecision_def, add_comm]; rfl
  rw [mvlueOptimalCov_def, mmAnalysisCov_def, hprec]

/-- Specialization $L = M + 1$: `linearFusionEstimator` with `mvlueOptimalWeights` over `Option μ`
recovers `mmAnalysisState G Pf R H xf y`. -/
theorem linearFusionEstimator_mvlueOptimalWeights_mmAugmented [Fintype μ] [Fintype nx]
    [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) :
    linearFusionEstimator (mvlueOptimalWeights (mmAugmentedG G H) (mmAugmentedCov Pf R))
      (mmAugmentedEst xf y) = mmAnalysisState G Pf R H xf y := by
  rw [linearFusionEstimator_def, Fintype.sum_option]
  simp only [mvlueOptimalWeights_def, mvlueOptimalCov_mmAugmented, mmAugmentedG_none,
    mmAugmentedCov_none, mmAugmentedEst_none, mmAugmentedG_some, mmAugmentedCov_some,
    mmAugmentedEst_some, Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec,
    ← Finset.sum_congr rfl fun m _ ↦ Matrix.mulVec_mulVec _ (mmAnalysisCov G Pf R H) _,
    ← Matrix.mulVec_sum, ← Matrix.mulVec_add, add_comm ((Hᵀ * R⁻¹) *ᵥ y),
    ← mmForecastInfoVec_def, ← mmAnalysisInfoVec_def, ← mmAnalysisState_def]

private def mmPairWeights (Am : ∀ m, Matrix nx (nm m) ℝ) (Ay : Matrix nx ny ℝ) :
    ∀ o : Option μ, Matrix nx (mmAugmentedSpace nm ny o) ℝ
  | some m => Am m
  | none => Ay

private lemma isLinearUnbiasedWeights_mmPairWeights [Fintype μ] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [Fintype ny]
    {G : ∀ m, Matrix (nm m) nx ℝ} {H : Matrix ny nx ℝ}
    {Am : ∀ m, Matrix nx (nm m) ℝ} {Ay : Matrix nx ny ℝ}
    (hUnb : (∑ m, Am m * G m) + Ay * H = 1) :
    IsLinearUnbiasedWeights (mmAugmentedG G H) (mmPairWeights Am Ay) := by
  rw [isLinearUnbiasedWeights_iff, Fintype.sum_option, add_comm]
  exact hUnb

private lemma linearFusionEstimator_mmPairWeights [Fintype μ] [∀ m, Fintype (nm m)] [Fintype ny]
    (Am : ∀ m, Matrix nx (nm m) ℝ) (Ay : Matrix nx ny ℝ) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) :
    linearFusionEstimator (mmPairWeights Am Ay) (mmAugmentedEst xf y) =
      (∑ m, Am m *ᵥ xf m) + Ay *ᵥ y := by
  rw [linearFusionEstimator_def, Fintype.sum_option, add_comm]; rfl

/-- Direct MM-KF Loewner covariance optimality (`mmda_arxiv_final.tex:221, 1029`): among all linear
unbiased combinations `(∑ m, Am m *ᵥ xf m) + Ay *ᵥ y` with `(∑ m, Am m * G m) + Ay * H = 1`,
`mmAnalysisState G Pf R H xf y` achieves minimum error covariance `mmAnalysisCov G Pf R H` in the
Loewner order. -/
theorem posSemidef_vecCov_mmAnalysisError_sub_optimal {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsFiniteMeasure prob] [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    {G : ∀ m, Matrix (nm m) nx ℝ} {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    {R : Matrix ny ny ℝ} {H : Matrix ny nx ℝ}
    (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef) (hPrec : (mmAnalysisPrecision G Pf R H).PosDef)
    {Am : ∀ m, Matrix nx (nm m) ℝ} {Ay : Matrix nx ny ℝ}
    (hUnb : (∑ m, Am m * G m) + Ay * H = 1)
    (x : Ω → nx → ℝ) {ef : ∀ m, Ω → nm m → ℝ} {ε : Ω → ny → ℝ}
    (hef_lp : ∀ m j, MemLp (fun ω ↦ ef m ω j) 2 prob) (hε_lp : ∀ j, MemLp (fun ω ↦ ε ω j) 2 prob)
    (hef_cov : ∀ m, vecCov prob (ef m) = Pf m) (hε_cov : vecCov prob ε = R)
    (hef_uncorr : Pairwise fun m m' ↦ IsVecUncorrelated prob (ef m) (ef m'))
    (hefε_uncorr : ∀ m, IsVecUncorrelated prob (ef m) ε) :
    (vecCov prob (fun ω ↦ x ω -
        ((∑ m, Am m *ᵥ (G m *ᵥ x ω + ef m ω)) + Ay *ᵥ (H *ᵥ x ω + ε ω))) -
      vecCov prob (fun ω ↦ x ω -
        mmAnalysisState G Pf R H (fun m ↦ G m *ᵥ x ω + ef m ω) (H *ᵥ x ω + ε ω))).PosSemidef := by
  let eAug : ∀ o : Option μ, Ω → mmAugmentedSpace nm ny o → ℝ
    | some m => ef m
    | none => ε
  have hP : ∀ o : Option μ, (mmAugmentedCov Pf R o).PosDef
    | some m => hPf m
    | none => hR
  have hPrecAug : (mvluePrecision (mmAugmentedG G H) (mmAugmentedCov Pf R)).PosDef := by
    rw [mvluePrecision_def, Fintype.sum_option, add_comm]
    simpa [mmAnalysisPrecision_def, mmForecastPrecision_def] using hPrec
  have he_lp : ∀ o j, MemLp (fun ω ↦ eAug o ω j) 2 prob
    | some m => hef_lp m
    | none => hε_lp
  have he_cov : ∀ o, vecCov prob (eAug o) = mmAugmentedCov Pf R o
    | some m => hef_cov m
    | none => hε_cov
  have he_uncorr : Pairwise fun o o' ↦ IsVecUncorrelated prob (eAug o) (eAug o') := by
    intro o o' hne
    cases o with
    | none =>
      cases o' with
      | none => exact False.elim (hne rfl)
      | some m' => exact fun i j ↦ (covariance_comm _ _).trans ((hefε_uncorr m' j i).symm ▸ rfl)
    | some m =>
      cases o' with
      | none => exact hefε_uncorr m
      | some m' => exact hef_uncorr fun hm ↦ hne (congrArg some hm)
  have hobs : ∀ ω, (fun o ↦ mvlueObservation (mmAugmentedG G H) x eAug o ω) =
      mmAugmentedEst (fun m ↦ G m *ᵥ x ω + ef m ω) (H *ᵥ x ω + ε ω) := fun ω ↦ by
    funext o
    cases o <;> simp [mvlueObservation_def, eAug]
  have hopt := posSemidef_vecCov_mvlueError_sub_optimal hP hPrecAug
    (isLinearUnbiasedWeights_mmPairWeights hUnb) x he_lp he_cov he_uncorr
  simp_rw [hobs, linearFusionEstimator_mmPairWeights,
    linearFusionEstimator_mvlueOptimalWeights_mmAugmented] at hopt
  exact hopt

/-- Direct MM-KF minimum-variance optimality (`mmda_arxiv_final.tex:221, 1029`): among all linear
unbiased combinations `(∑ m, Am m *ᵥ xf m) + Ay *ᵥ y` with `(∑ m, Am m * G m) + Ay * H = 1`,
`mmAnalysisState G Pf R H xf y` uniquely minimizes the expected squared Euclidean estimation error.
-/
theorem integral_sq_norm_mmAnalysisState_optimal_le {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsProbabilityMeasure prob] [Fintype μ] [Fintype nx] [DecidableEq nx]
    [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)] [Fintype ny] [DecidableEq ny]
    {G : ∀ m, Matrix (nm m) nx ℝ} {Pf : ∀ m, Matrix (nm m) (nm m) ℝ}
    {R : Matrix ny ny ℝ} {H : Matrix ny nx ℝ}
    (hPf : ∀ m, (Pf m).PosDef) (hR : R.PosDef) (hPrec : (mmAnalysisPrecision G Pf R H).PosDef)
    {Am : ∀ m, Matrix nx (nm m) ℝ} {Ay : Matrix nx ny ℝ}
    (hUnb : (∑ m, Am m * G m) + Ay * H = 1)
    (x : Ω → nx → ℝ) {ef : ∀ m, Ω → nm m → ℝ} {ε : Ω → ny → ℝ}
    (hef_lp : ∀ m j, MemLp (fun ω ↦ ef m ω j) 2 prob) (hε_lp : ∀ j, MemLp (fun ω ↦ ε ω j) 2 prob)
    (hef_mean : ∀ m, vecMean prob (ef m) = 0) (hε_mean : vecMean prob ε = 0)
    (hef_cov : ∀ m, vecCov prob (ef m) = Pf m) (hε_cov : vecCov prob ε = R)
    (hef_uncorr : Pairwise fun m m' ↦ IsVecUncorrelated prob (ef m) (ef m'))
    (hefε_uncorr : ∀ m, IsVecUncorrelated prob (ef m) ε) :
    (∫ ω, (∑ i, ((x ω -
        mmAnalysisState G Pf R H (fun m ↦ G m *ᵥ x ω + ef m ω) (H *ᵥ x ω + ε ω)) i) ^ 2) ∂prob ≤
      ∫ ω, (∑ i, ((x ω -
        ((∑ m, Am m *ᵥ (G m *ᵥ x ω + ef m ω)) + Ay *ᵥ (H *ᵥ x ω + ε ω))) i) ^ 2) ∂prob) ∧
    ((∫ ω, (∑ i, ((x ω -
        ((∑ m, Am m *ᵥ (G m *ᵥ x ω + ef m ω)) + Ay *ᵥ (H *ᵥ x ω + ε ω))) i) ^ 2) ∂prob =
      ∫ ω, (∑ i, ((x ω -
        mmAnalysisState G Pf R H (fun m ↦ G m *ᵥ x ω + ef m ω) (H *ᵥ x ω + ε ω)) i) ^ 2) ∂prob) ↔
      (∀ m, Am m = mmAnalysisCov G Pf R H * (G m)ᵀ * (Pf m)⁻¹) ∧
        Ay = mmAnalysisCov G Pf R H * Hᵀ * R⁻¹) := by
  let eAug : ∀ o : Option μ, Ω → mmAugmentedSpace nm ny o → ℝ
    | some m => ef m
    | none => ε
  have hP : ∀ o : Option μ, (mmAugmentedCov Pf R o).PosDef
    | some m => hPf m
    | none => hR
  have hPrecAug : (mvluePrecision (mmAugmentedG G H) (mmAugmentedCov Pf R)).PosDef := by
    rw [mvluePrecision_def, Fintype.sum_option, add_comm]
    simpa [mmAnalysisPrecision_def, mmForecastPrecision_def] using hPrec
  have he_lp : ∀ o j, MemLp (fun ω ↦ eAug o ω j) 2 prob
    | some m => hef_lp m
    | none => hε_lp
  have he_mean : ∀ o, vecMean prob (eAug o) = 0
    | some m => hef_mean m
    | none => hε_mean
  have he_cov : ∀ o, vecCov prob (eAug o) = mmAugmentedCov Pf R o
    | some m => hef_cov m
    | none => hε_cov
  have he_uncorr : Pairwise fun o o' ↦ IsVecUncorrelated prob (eAug o) (eAug o') := by
    intro o o' hne
    cases o with
    | none =>
      cases o' with
      | none => exact False.elim (hne rfl)
      | some m' => exact fun i j ↦ (covariance_comm _ _).trans ((hefε_uncorr m' j i).symm ▸ rfl)
    | some m =>
      cases o' with
      | none => exact hefε_uncorr m
      | some m' => exact hef_uncorr fun hm ↦ hne (congrArg some hm)
  have hobs : ∀ ω, (fun o ↦ mvlueObservation (mmAugmentedG G H) x eAug o ω) =
      mmAugmentedEst (fun m ↦ G m *ᵥ x ω + ef m ω) (H *ᵥ x ω + ε ω) := fun ω ↦ by
    funext o
    cases o <;> simp [mvlueObservation_def, eAug]
  have hle := integral_sq_norm_mvlueError_optimal_le hP hPrecAug
    (isLinearUnbiasedWeights_mmPairWeights hUnb) x he_lp he_mean he_cov he_uncorr
  have heq := integral_sq_norm_mvlueError_eq_optimal_iff hP hPrecAug
    (isLinearUnbiasedWeights_mmPairWeights hUnb) x he_lp he_mean he_cov he_uncorr
  simp_rw [hobs, linearFusionEstimator_mmPairWeights,
    linearFusionEstimator_mvlueOptimalWeights_mmAugmented] at hle heq
  refine ⟨hle, heq.trans ⟨fun hA ↦ ⟨fun m ↦ ?_, ?_⟩, fun ⟨hAm, hAy⟩ ↦ funext fun o ↦ ?_⟩⟩
  · simpa [mmPairWeights, mvlueOptimalWeights_def, mvlueOptimalCov_mmAugmented] using
      congr_fun hA (some m)
  · simpa [mmPairWeights, mvlueOptimalWeights_def, mvlueOptimalCov_mmAugmented] using
      congr_fun hA none
  · cases o with
    | some m =>
      simpa [mmPairWeights, mvlueOptimalWeights_def, mvlueOptimalCov_mmAugmented] using hAm m
    | none =>
      simpa [mmPairWeights, mvlueOptimalWeights_def, mvlueOptimalCov_mmAugmented] using hAy

end AugmentedSpecialization
end OptimalityAndSpecialization

/-! ### Multivariate weight-matrix counterexample and repaired similarity theorems -/

section WeightMatrixAnalysis

/-- Counterexample on a genuine probability space with `ι = Fin 2`, `κ = Fin 2`, `G = fun _ ↦ 1`,
and positive definite error covariances `P 0, P 1` realized as covariances of zero-mean pairwise
uncorrelated random vectors: `mvlueOptimalWeights G P 0 * G 0` is neither symmetric nor positive
semidefinite and has strictly negative quadratic form at `![3, 2]`. -/
theorem exists_mvlue_weight_mul_not_posSemidef :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : Ω → Fin 2 → ℝ) (e : Fin 2 → Ω → Fin 2 → ℝ),
      G = (fun _ ↦ 1) ∧ (∀ ℓ, (P ℓ).PosDef) ∧ (mvluePrecision G P).PosDef ∧
      x ≠ 0 ∧ (∀ i, Integrable (fun ω ↦ x ω i) μ) ∧ (∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ) ∧
      (∀ ℓ, vecMean μ (e ℓ) = 0) ∧ (∀ ℓ, vecCov μ (e ℓ) = P ℓ) ∧
      Pairwise (fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) ∧
      ¬ (mvlueOptimalWeights G P 0 * G 0).IsSymm ∧
      ¬ (mvlueOptimalWeights G P 0 * G 0).PosSemidef ∧
      dotProduct ![3, 2] ((mvlueOptimalWeights G P 0 * G 0) *ᵥ ![3, 2]) < 0 := by
  let μ : Measure (Fin 8) := (1 / 8 : ENNReal) • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, smul_eq_mul]; exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩
  have heval : ∀ f : Fin 8 → ℝ, ∫ ω, f ω ∂μ = (1 / 8 : ℝ) * ∑ ω : Fin 8, f ω := fun f ↦ by
    rw [integral_smul_measure, integral_fintype Integrable.of_finite]
    simp [Measure.real]
  let z0 : Fin 8 → ℝ := ![2, -2, 0, 0, 0, 0, 0, 0]
  let z1 : Fin 8 → ℝ := ![0, 0, 2, -2, 0, 0, 0, 0]
  let z2 : Fin 8 → ℝ := ![0, 0, 0, 0, 2, -2, 0, 0]
  let z3 : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 0, 2, -2]
  let e : Fin 2 → Fin 8 → Fin 2 → ℝ := fun ℓ ω i ↦
    if ℓ = 0 then (if i = 0 then z0 ω else (1 / 10 : ℝ) * z1 ω)
    else (if i = 0 then z2 ω - 3 * z3 ω else z3 ω)
  let P0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 100]
  let P1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 10 else -3) else (if j = 0 then -3 else 1)
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![P0, P1]
  let Q0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 100]
  let Q1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 3) else (if j = 0 then 3 else 10)
  let G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hP0Q0 : P0 * Q0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P0, Q0, Matrix.mul_apply, Fin.sum_univ_two]
  have hP1Q1 : P1 * Q1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P1, Q1, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ := fun _ _ ↦ MemLp.of_discrete
  have he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0 := fun ℓ ↦ by
    ext i; rw [vecMean_apply, heval]
    fin_cases ℓ <;> fin_cases i <;> simp [e, z0, z1, z2, z3, Fin.sum_univ_eight]
  have he_cov : ∀ ℓ, vecCov μ (e ℓ) = P ℓ := fun ℓ ↦ by
    ext i j; rw [vecCov_apply, covariance, heval, heval, heval]
    fin_cases ℓ <;> fin_cases i <;> fin_cases j <;>
      simp [e, P, P0, P1, z0, z1, z2, z3, Fin.sum_univ_eight] <;> norm_num
  have he_uncorr : Pairwise (fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) := by
    intro ℓ ℓ' hne i j; rw [covariance, heval, heval, heval]
    fin_cases ℓ <;> fin_cases ℓ' <;> first | exact False.elim (hne rfl) |
      (fin_cases i <;> fin_cases j <;> simp [e, z0, z1, z2, z3, Fin.sum_univ_eight])
  have hP : ∀ ℓ, (P ℓ).PosDef := fun ℓ ↦
    (he_cov ℓ ▸ posSemidef_vecCov (he_lp ℓ)).posDef_iff_isUnit.mpr <| by
      fin_cases ℓ
      · exact IsUnit.of_mul_eq_one Q0 hP0Q0
      · exact IsUnit.of_mul_eq_one Q1 hP1Q1
  have hPrec : (mvluePrecision G P).PosDef := by
    simp only [G, mvluePrecision_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.posDef_sum Finset.univ_nonempty fun ℓ _ ↦ (hP ℓ).inv
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 110 / 211 else -3 / 211)
    else (if j = 0 then -3 / 211 else 2 / 211)
  have hC_eq : mvlueOptimalCov G P = C := by
    rw [mvlueOptimalCov_def]; refine Matrix.inv_eq_right_inv ?_
    rw [mvluePrecision_def, Fin.sum_univ_two]
    simp only [G, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.inv_eq_right_inv hP0Q0, Matrix.inv_eq_right_inv hP1Q1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q0, Q1, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hW0 : mvlueOptimalWeights G P 0 * G 0 = C * Q0 := by
    simp [G, P, mvlueOptimalWeights_def, hC_eq, Matrix.inv_eq_right_inv hP0Q0]
  have hnot_symm : ¬ (mvlueOptimalWeights G P 0 * G 0).IsSymm := by
    rw [hW0]; intro hsymm; have h01 := congr_fun (congr_fun hsymm.eq 0) 1
    simp [C, Q0, Matrix.mul_apply, Fin.sum_univ_two] at h01
  let x : Fin 8 → Fin 2 → ℝ := fun ω i ↦ if i = 0 then z0 ω else z1 ω
  have hx_ne : x ≠ 0 := fun hx ↦ by
    have h0 := congr_fun (congr_fun hx 0) 0
    simp [x, z0] at h0
  exact ⟨Fin 8, inferInstance, μ, hprob, G, P, x, e, rfl, hP, hPrec, hx_ne,
    fun _ ↦ Integrable.of_finite, he_lp, he_mean, he_cov, he_uncorr, hnot_symm,
    fun hpsd ↦ hnot_symm hpsd.isHermitian.isSymm, by
      rw [hW0]; simp [C, Q0, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num⟩

section RepairedWeights
variable {ι κ : Type*} {n : κ → Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]

/-- Repaired similarity identity: conjugating $\mathbf{A}_\ell \mathbf{G}_\ell$ by
$\mathbf{P}_{\mathrm{opt}}^{1/2}$ yields the symmetric sandwich
$\mathbf{P}_{\mathrm{opt}}^{1/2} (\mathbf{G}_\ell^\top \mathbf{P}_\ell^{-1} \mathbf{G}_\ell)
\mathbf{P}_{\mathrm{opt}}^{1/2}$. -/
theorem sqrt_inv_mul_mvlueOptimalWeights_mul_sqrt_eq (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hPrec : (mvluePrecision G P).PosDef) (ℓ : κ) :
    (CFC.sqrt (mvlueOptimalCov G P))⁻¹ * (mvlueOptimalWeights G P ℓ * G ℓ) *
        CFC.sqrt (mvlueOptimalCov G P) =
      CFC.sqrt (mvlueOptimalCov G P) * ((G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ) *
        CFC.sqrt (mvlueOptimalCov G P) := by
  have hC : (mvlueOptimalCov G P).PosDef := by rw [mvlueOptimalCov_def]; exact hPrec.inv
  set C := mvlueOptimalCov G P
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hinv_mul : (CFC.sqrt C)⁻¹ * CFC.sqrt C = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (hC.isStrictlyPositive.isUnit_cfcSqrt C))
  have hrhs : CFC.sqrt C * ((G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ) * CFC.sqrt C =
      (CFC.sqrt C)⁻¹ * ((CFC.sqrt C * CFC.sqrt C) * ((G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ)) * CFC.sqrt C := by
    calc _ = ((CFC.sqrt C)⁻¹ * CFC.sqrt C) * CFC.sqrt C * ((G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ) *
            CFC.sqrt C := by rw [hinv_mul, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hrhs, hsq, mvlueOptimalWeights_def]; simp only [C, Matrix.mul_assoc]

/-- Every symmetrized optimal weight matrix $\mathbf{P}_{\mathrm{opt}}^{-1/2}
(\mathbf{A}_\ell \mathbf{G}_\ell) \mathbf{P}_{\mathrm{opt}}^{1/2}$ is positive semidefinite. -/
theorem posSemidef_symmetrized_mvlueWeight (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) (ℓ : κ) :
    ((CFC.sqrt (mvlueOptimalCov G P))⁻¹ * (mvlueOptimalWeights G P ℓ * G ℓ) *
      CFC.sqrt (mvlueOptimalCov G P)).PosSemidef := by
  rw [sqrt_inv_mul_mvlueOptimalWeights_mul_sqrt_eq G hPrec ℓ]
  set S := CFC.sqrt (mvlueOptimalCov G P)
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  rw [← hS_herm]; nth_rewrite 2 [hS_herm]
  exact ((hP ℓ).inv.posSemidef.conjTranspose_mul_mul_same (G ℓ)).conjTranspose_mul_mul_same S

/-- The symmetrized optimal weight matrices sum to `1` and satisfy `1 - S_ℓ ⪰ 0`. -/
theorem posSemidef_one_sub_symmetrized_mvlueWeight (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) (ℓ : κ) :
    (∑ ℓ' : κ, (CFC.sqrt (mvlueOptimalCov G P))⁻¹ * (mvlueOptimalWeights G P ℓ' * G ℓ') *
        CFC.sqrt (mvlueOptimalCov G P)) = 1 ∧
    ((1 : Matrix ι ι ℝ) - (CFC.sqrt (mvlueOptimalCov G P))⁻¹ *
        (mvlueOptimalWeights G P ℓ * G ℓ) * CFC.sqrt (mvlueOptimalCov G P)).PosSemidef := by
  classical
  have hC : (mvlueOptimalCov G P).PosDef := by rw [mvlueOptimalCov_def]; exact hPrec.inv
  set S := CFC.sqrt (mvlueOptimalCov G P)
  have hunit : IsUnit S := hC.isStrictlyPositive.isUnit_cfcSqrt _
  have hsum : (∑ ℓ' : κ, S⁻¹ * (mvlueOptimalWeights G P ℓ' * G ℓ') * S) = 1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      (isLinearUnbiasedWeights_iff G _).mp (isLinearUnbiasedWeights_mvlueOptimalWeights G P hPrec),
      Matrix.mul_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  refine ⟨hsum, ?_⟩
  rw [← hsum, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ ℓ), add_sub_cancel_right]
  exact Matrix.posSemidef_sum (Finset.univ.erase ℓ)
    fun ℓ' _ ↦ posSemidef_symmetrized_mvlueWeight G hP hPrec ℓ'

/-- Repaired precision-weighted positivity: `mvluePrecision G P * (mvlueOptimalWeights G P ℓ * G ℓ)`
equals `(G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ` and is positive semidefinite. -/
theorem posSemidef_mvluePrecision_mul_mvlueOptimalWeights_mul (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) (ℓ : κ) :
    mvluePrecision G P * (mvlueOptimalWeights G P ℓ * G ℓ) = (G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ ∧
      (mvluePrecision G P * (mvlueOptimalWeights G P ℓ * G ℓ)).PosSemidef := by
  have hid : mvluePrecision G P * (mvlueOptimalWeights G P ℓ * G ℓ) =
      (G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ := by
    rw [mvlueOptimalWeights_def, mvlueOptimalCov_def]
    calc _ = (mvluePrecision G P * (mvluePrecision G P)⁻¹) *
            ((G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPrec.isUnit),
          Matrix.one_mul]
  exact ⟨hid, hid.symm ▸ (hP ℓ).inv.posSemidef.conjTranspose_mul_mul_same (G ℓ)⟩

/-- Exact commutativity characterization: `mvlueOptimalWeights G P ℓ * G ℓ` is positive
semidefinite iff `mvlueOptimalCov G P` commutes with `(G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ`. -/
theorem posSemidef_mvlueOptimalWeights_mul_iff_commute (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) (ℓ : κ) :
    (mvlueOptimalWeights G P ℓ * G ℓ).PosSemidef ↔
      Commute (mvlueOptimalCov G P) ((G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ) := by
  have hC : (mvlueOptimalCov G P).PosDef := by rw [mvlueOptimalCov_def]; exact hPrec.inv
  set C := mvlueOptimalCov G P
  set Q := (G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ
  have hQ : Q.PosSemidef := (hP ℓ).inv.posSemidef.conjTranspose_mul_mul_same (G ℓ)
  rw [show mvlueOptimalWeights G P ℓ * G ℓ = C * Q by
    rw [mvlueOptimalWeights_def]; simp [C, Q, Matrix.mul_assoc]]
  refine ⟨fun hpsd ↦ ?_, fun hcomm ↦ ?_⟩
  · rw [commute_iff_eq, ← hpsd.isHermitian.isSymm.eq, Matrix.transpose_mul,
      hQ.isHermitian.isSymm.eq, hC.isHermitian.isSymm.eq]
  · have hsqrt_comm : Commute (CFC.sqrt C) Q := by
      rw [CFC.sqrt_eq_cfc]; exact hcomm.cfc_nnreal NNReal.sqrt
    have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
    have hS_herm : (CFC.sqrt C)ᴴ = CFC.sqrt C :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
    have hCQ : C * Q = (CFC.sqrt C)ᴴ * Q * CFC.sqrt C := by
      calc C * Q = (CFC.sqrt C * CFC.sqrt C) * Q := by rw [hsq]
        _ = CFC.sqrt C * (CFC.sqrt C * Q) := by rw [Matrix.mul_assoc]
        _ = CFC.sqrt C * (Q * CFC.sqrt C) := by rw [hsqrt_comm.eq]
        _ = (CFC.sqrt C)ᴴ * Q * CFC.sqrt C := by
          rw [hS_herm]
          exact (Matrix.mul_assoc _ Q _).symm
    rw [hCQ]
    exact hQ.conjTranspose_mul_mul_same (CFC.sqrt C)
end RepairedWeights

/-- In the scalar state case `[Unique ι]`, `mvlueOptimalWeights G P ℓ * G ℓ` is unconditionally
positive semidefinite (nonnegative) for every source `ℓ`. -/
theorem posSemidef_mvlueOptimalWeights_mul_of_unique {ι κ : Type*} {n : κ → Type*}
    [Unique ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) (hPrec : (mvluePrecision G P).PosDef) (ℓ : κ) :
    (mvlueOptimalWeights G P ℓ * G ℓ).PosSemidef := by
  refine (posSemidef_mvlueOptimalWeights_mul_iff_commute G hP hPrec ℓ).mpr ?_
  rw [commute_iff_eq]; ext i j
  simp [Matrix.mul_apply, Unique.eq_default i, Unique.eq_default j, mul_comm]
end WeightMatrixAnalysis

end Papers.arxiv_2202_02272
