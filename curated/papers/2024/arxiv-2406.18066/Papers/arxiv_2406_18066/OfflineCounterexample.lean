module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Ricardo Baptista, Enoch Luk,
   Andrew Stuart, "Learning Optimal Filters Using Variational Inference", arXiv:2406.18066 (v1),
   https://arxiv.org/abs/2406.18066. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Papers.arxiv_2406_18066.GaussianFilteringAndTransport

/-!
# Linked Two-Step ($J = 2$) Linear-Gaussian Offline Counterexample and Witnesses

Formalizes under standard Lean axioms the 1D translation family `shiftedAnalysisOp`, exact
excess-objective formulas (`offlineTotalObj_unnorm_shiftedAnalysisOp_two_sub_exact`,
`offlineTotalObj_shiftedAnalysisOp_two_sub_exact`), the concrete $J = 2$ counterexample
(`exists_offlineTotalObj_two_lt_at_exact`), the universal refutation
`not_forall_offlineTotalObj_min_at_exact` of the multi-step offline minimizer claim in
`ex_article.tex` (Section 2.1, lines 246–250), and unconditional
non-degenerate 1D Gaussian joint-hypothesis witness theorems for the headline results in Sections
2–2.2.
-/

public section

open Matrix MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_18066

local notation "Euc" => EuclideanSpace ℝ

section LinkedOfflineCounterexample

/-- Smooth translation family of analysis operators
$(\mathsf{A}_\theta(p; y))(u) = (\mathsf{A}(p; y))(u - \theta)$ realizing the exact Bayesian
analysis operator at $\theta^* = 0$. -/
noncomputable def shiftedAnalysisOp (θ : ℝ) (y : Euc (Fin 1)) (p : Euc (Fin 1) → ℝ)
    (u : Euc (Fin 1)) : ℝ :=
  analysisOpDensity id (mat1 1) p y (u - vec1 θ)
/-- Definitional unfolding of `shiftedAnalysisOp`. -/
theorem shiftedAnalysisOp_def (θ : ℝ) (y : Euc (Fin 1)) (p : Euc (Fin 1) → ℝ) :
    shiftedAnalysisOp θ y p = fun u ↦ analysisOpDensity id (mat1 1) p y (u - vec1 θ) := by rfl
/-- Pointwise evaluation of `shiftedAnalysisOp θ y p u`. -/
@[simp, grind =] theorem shiftedAnalysisOp_apply (θ : ℝ) (y : Euc (Fin 1)) (p : Euc (Fin 1) → ℝ)
    (u : Euc (Fin 1)) :
    shiftedAnalysisOp θ y p u = analysisOpDensity id (mat1 1) p y (u - vec1 θ) := by rfl

/-- At $\theta^* = 0$, `shiftedAnalysisOp` realizes the exact Bayesian analysis operator on all
densities and all observations. -/
theorem shiftedAnalysisOp_zero (y : Euc (Fin 1)) (p : Euc (Fin 1) → ℝ) :
    shiftedAnalysisOp 0 y p = analysisOpDensity id (mat1 1) p y := by
  ext u; simp [shiftedAnalysisOp_apply]

/-- Non-negativity of `shiftedAnalysisOp θ y p u` whenever $p \ge 0$. -/
theorem shiftedAnalysisOp_nonneg (θ : ℝ) (y : Euc (Fin 1)) {p : Euc (Fin 1) → ℝ}
    (hp : ∀ u, 0 ≤ p u) (u : Euc (Fin 1)) : 0 ≤ shiftedAnalysisOp θ y p u := by
  rw [shiftedAnalysisOp_apply]
  exact analysisOpDensity_nonneg id (mat1 1) hp y (u - vec1 θ)

/-- Normalization of `shiftedAnalysisOp θ y p`: $\int \mathsf{A}_\theta(p; y)(u)\,du = 1$
whenever the marginal evidence `analysisEvidence id (mat1 1) p y` is nonzero. -/
theorem integral_shiftedAnalysisOp_eq_one (θ : ℝ) (y : Euc (Fin 1)) (p : Euc (Fin 1) → ℝ)
    (hZ : analysisEvidence id (mat1 1) p y ≠ 0) :
    ∫ u, shiftedAnalysisOp θ y p u = 1 := by
  simp_rw [shiftedAnalysisOp_apply]
  rw [integral_sub_right_eq_self (fun u ↦ analysisOpDensity id (mat1 1) p y u) (vec1 θ)]
  exact integral_analysisOpDensity_eq_one id (mat1 1) p y hZ

/-- Action of `shiftedAnalysisOp` on $\mathcal{N}(\widehat{m}, c)$ ($c > 0$), derived directly
from `analysisOpDensity_multivariateGaussianPDFReal`. -/
theorem shiftedAnalysisOp_multivariateGaussianPDFReal (θ y mHat : ℝ) {c : ℝ} (hc : 0 < c) :
    shiftedAnalysisOp θ (vec1 y) (multivariateGaussianPDFReal (vec1 mHat) (mat1 c)) =
      multivariateGaussianPDFReal (vec1 (mHat + c / (c + 1) * (y - mHat) + θ))
        (mat1 (c / (c + 1))) := by
  have hc1 : c + 1 ≠ 0 := by linarith
  have hK : kalmanFilterGain (1 : Matrix (Fin 1) (Fin 1) ℝ) (mat1 1) (mat1 c) =
      mat1 (c / (c + 1)) := by
    rw [kalmanFilterGain_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, mat1_add,
      inv_mat1, mat1_mul, div_eq_mul_inv]
  have hP : kalmanMeasUpdateCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (mat1 1) (mat1 c) =
      mat1 (c / (c + 1)) := by
    have hsub : mat1 1 - mat1 (c / (c + 1)) = mat1 (1 - c / (c + 1)) := by ext i j; rfl
    rw [kalmanMeasUpdateCov_def, hK, Matrix.mul_one, ← mat1_one, hsub, mat1_mul]
    congr 1; field_simp [hc1]; ring
  ext u
  rw [shiftedAnalysisOp_apply, id_eq_toEuclideanLin_one,
    analysisOpDensity_multivariateGaussianPDFReal (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (posDef_mat1 zero_lt_one) (vec1 mHat) (posDef_mat1 hc) (vec1 y),
    hK, hP, ← mat1_one, mat1_toEuclideanLin_vec1, one_mul, vec1_sub,
    mat1_toEuclideanLin_vec1, vec1_add, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]; dsimp only
  rw [show u - vec1 θ - vec1 (mHat + c / (c + 1) * (y - mHat)) =
      u - vec1 (mHat + c / (c + 1) * (y - mHat) + θ) by rw [sub_sub, vec1_add, add_comm θ]]

private lemma predictionOpDensity_oneDim_gaussian (m : ℝ) {c : ℝ} (hc : 0 < c) :
    predictionOpDensity id (mat1 1) (multivariateGaussianPDFReal (vec1 m) (mat1 c)) =
      multivariateGaussianPDFReal (vec1 m) (mat1 (c + 1)) := by
  rw [id_eq_toEuclideanLin_one,
    predictionOpDensity_multivariateGaussianPDFReal (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (posDef_mat1 zero_lt_one) (vec1 m) (posDef_mat1 hc),
    ← mat1_one, mat1_toEuclideanLin_vec1, one_mul, mat1_transpose, mat1_mul, mat1_mul, one_mul,
    mul_one, mat1_add]

/-- Step-1 density of the offline parameterized filter driven by `shiftedAnalysisOp`. -/
theorem offlineFilterDensity_shiftedAnalysisOp_one (y : ℕ → Euc (Fin 1)) (θ : ℝ) :
    offlineFilterDensity (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (multivariateGaussianPDFReal (vec1 0) (mat1 1)) y θ 1 =
      multivariateGaussianPDFReal (vec1 (2 / 3 * (y 1).ofLp 0 + θ)) (mat1 (2 / 3)) := by
  rw [offlineFilterDensity_succ, offlineFilterDensity_zero,
    predictionOpDensity_oneDim_gaussian 0 zero_lt_one, (vec1_ofLp_zero (y 1)).symm,
    shiftedAnalysisOp_multivariateGaussianPDFReal θ ((y 1).ofLp 0) 0 (by norm_num)]
  congr 2 <;> norm_num

/-- Step-2 density of the offline parameterized filter driven by `shiftedAnalysisOp`. -/
theorem offlineFilterDensity_shiftedAnalysisOp_two (y : ℕ → Euc (Fin 1)) (θ : ℝ) :
    offlineFilterDensity (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (multivariateGaussianPDFReal (vec1 0) (mat1 1)) y θ 2 =
      multivariateGaussianPDFReal
        (vec1 (3 / 8 * (2 / 3 * (y 1).ofLp 0 + θ) + 5 / 8 * (y 2).ofLp 0 + θ))
        (mat1 (5 / 8)) := by
  rw [offlineFilterDensity_succ, offlineFilterDensity_shiftedAnalysisOp_one,
    predictionOpDensity_oneDim_gaussian _ (by norm_num : (0 : ℝ) < 2 / 3)]
  conv_lhs => arg 2; rw [(vec1_ofLp_zero (y 2)).symm]
  rw [shiftedAnalysisOp_multivariateGaussianPDFReal θ ((y 2).ofLp 0) _ (by norm_num)]
  congr 2 <;> ring

private lemma integral_log_unnormObsLikelihood_mat1 (m y : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ v, Real.log (unnormObsLikelihood id (mat1 1) (vec1 y) v)
        ∂(multivariateGaussian (vec1 m) (mat1 c)) = -(2⁻¹ * (c + (m - y) ^ 2)) := by
  have hpd := posDef_mat1 hc
  rw [show (fun v : Euc (Fin 1) ↦ Real.log (unnormObsLikelihood id (mat1 1) (vec1 y) v)) =
      fun v ↦ -(2⁻¹ * ⟪v - vec1 y, (mat1 1)⁻¹.toEuclideanLin (v - vec1 y)⟫) from funext fun v ↦ by
    rw [unnormObsLikelihood_apply, Real.log_exp, id_eq, covNormSq_sub_comm, covNormSq_apply],
    integral_neg, integral_const_mul,
    InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id (posDef_mat1 zero_lt_one).inv.isHermitian (vec1 y),
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian (vec1 m) hpd.posSemidef,
    ← covNormSq_apply (mat1 1) (vec1 m - vec1 y), vec1_sub, covNormSq_mat1, inv_mat1, inv_one,
    mat1_mul, one_mul, trace_mat1, one_mul]

private lemma varBayesDensityObj_gaussian_unnorm (m₁ m₂ y : ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    varBayesDensityObj (multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂))
        (unnormObsLikelihood id (mat1 1) (vec1 y))
        (multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁)) volume =
      gaussianKLDiv (vec1 m₁) (mat1 c₁) (vec1 m₂) (mat1 c₂) + 2⁻¹ * (c₁ + (m₁ - y) ^ 2) := by
  rw [varBayesDensityObj_def,
    klDivDensity_multivariateGaussianPDFReal (vec1 m₁) (posDef_mat1 hc₁)
      (vec1 m₂) (posDef_mat1 hc₂),
    integral_mul_multivariateGaussianPDFReal (vec1 m₁) (posDef_mat1 hc₁),
    integral_log_unnormObsLikelihood_mat1 m₁ y hc₁]; ring

private lemma varBayesDensityObj_gaussian_pdf (m₁ m₂ y : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    varBayesDensityObj (multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂))
        (obsLikelihoodPDF id (mat1 1) (vec1 y))
        (multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁)) volume =
      varBayesDensityObj (multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂))
        (unnormObsLikelihood id (mat1 1) (vec1 y))
        (multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁)) volume +
        2⁻¹ * Real.log (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_unnorm : Integrable (fun v ↦ Real.log (unnormObsLikelihood id (mat1 1) (vec1 y) v))
      (multivariateGaussian (vec1 m₁) (mat1 c₁)) := by
    rw [show (fun v : Euc (Fin 1) ↦ Real.log (unnormObsLikelihood id (mat1 1) (vec1 y) v)) =
        fun v ↦ -(2⁻¹ * ⟪v - vec1 y, (mat1 1)⁻¹.toEuclideanLin (v - vec1 y)⟫) from funext fun v ↦ by
      rw [unnormObsLikelihood_apply, Real.log_exp, id_eq, covNormSq_sub_comm, covNormSq_apply]]
    exact ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := multivariateGaussian (vec1 m₁) (mat1 c₁)) IsGaussian.memLp_two_id
      (mat1 1)⁻¹ (vec1 y)).const_mul _).neg
  rw [varBayesDensityObj_def, varBayesDensityObj_def,
    integral_mul_multivariateGaussianPDFReal (vec1 m₁) (posDef_mat1 hc₁),
    integral_mul_multivariateGaussianPDFReal (vec1 m₁) (posDef_mat1 hc₁),
    show (fun v : Euc (Fin 1) ↦ Real.log (obsLikelihoodPDF id (mat1 1) (vec1 y) v)) =
      fun v ↦ -(2⁻¹ * Real.log (2 * Real.pi)) +
        Real.log (unnormObsLikelihood id (mat1 1) (vec1 y) v) from funext fun v ↦ by
      rw [obsLikelihoodPDF_eq_mul_unnormObsLikelihood, Fintype.card_fin, Nat.cast_one, det_mat1,
        Real.one_rpow, mul_one,
        Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (unnormObsLikelihood_pos _ _ _ _).ne',
        Real.log_rpow h2pi]; ring,
    integral_add (integrable_const _) hint_unnorm, integral_const, probReal_univ, one_smul]; ring

/-- Exact two-step ($J = 2$) offline objective excess formula for `unnormObsLikelihood`. -/
theorem offlineTotalObj_unnorm_shiftedAnalysisOp_two_sub_exact (y : ℕ → Euc (Fin 1)) (θ : ℝ) :
    offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (unnormObsLikelihood id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 θ -
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (unnormObsLikelihood id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 0 =
      31 / 20 * θ ^ 2 + 3 / 16 * ((y 2).ofLp 0 - 2 / 3 * (y 1).ofLp 0 - θ) ^ 2 -
        3 / 16 * ((y 2).ofLp 0 - 2 / 3 * (y 1).ofLp 0) ^ 2 := by
  have heval : ∀ t : ℝ,
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
          (unnormObsLikelihood id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
          y volume 2 t =
        (gaussianKLDiv (vec1 (2 / 3 * (y 1).ofLp 0 + t)) (mat1 (2 / 3)) (vec1 0) (mat1 2) +
            2⁻¹ * (2 / 3 + (2 / 3 * (y 1).ofLp 0 + t - (y 1).ofLp 0) ^ 2)) +
        (gaussianKLDiv
            (vec1 (3 / 8 * (2 / 3 * (y 1).ofLp 0 + t) + 5 / 8 * (y 2).ofLp 0 + t)) (mat1 (5 / 8))
            (vec1 (2 / 3 * (y 1).ofLp 0 + t)) (mat1 (5 / 3)) +
            2⁻¹ * (5 / 8 + (3 / 8 * (2 / 3 * (y 1).ofLp 0 + t) +
              5 / 8 * (y 2).ofLp 0 + t - (y 2).ofLp 0) ^ 2)) := fun t ↦ by
    rw [offlineTotalObj_def, Finset.sum_range_succ, Finset.sum_range_one,
      offlineStepObj_def, offlineStepObj_def,
      offlineFilterDensity_zero, offlineFilterDensity_shiftedAnalysisOp_one,
      offlineFilterDensity_shiftedAnalysisOp_two,
      predictionOpDensity_oneDim_gaussian 0 zero_lt_one,
      predictionOpDensity_oneDim_gaussian _ (by norm_num : (0 : ℝ) < 2 / 3),
      show (1 : ℝ) + 1 = 2 by norm_num, show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num]
    conv_lhs => arg 1; arg 2; rw [← vec1_ofLp_zero (y 1)]
    conv_lhs => arg 2; arg 2; rw [← vec1_ofLp_zero (y 2)]
    rw [varBayesDensityObj_gaussian_unnorm _ _ _ (by norm_num) (by norm_num),
      varBayesDensityObj_gaussian_unnorm _ _ _ (by norm_num) (by norm_num)]
  rw [heval θ, heval 0, gaussianKLDiv_mat1, gaussianKLDiv_mat1, gaussianKLDiv_mat1,
    gaussianKLDiv_mat1]; ring

/-- **Exact Two-Step ($J = 2$) Offline Objective Excess Formula**: directly on `offlineTotalObj`
with `obsLikelihoodPDF`, `predictionOpDensity`, and `shiftedAnalysisOp`,
$\mathsf{J}(\theta) - \mathsf{J}(0) = \frac{31}{20}\theta^2 +
\frac{3}{16}(y_2 - \frac{2}{3}y_1 - \theta)^2 - \frac{3}{16}(y_2 - \frac{2}{3}y_1)^2$. -/
theorem offlineTotalObj_shiftedAnalysisOp_two_sub_exact (y : ℕ → Euc (Fin 1)) (θ : ℝ) :
    offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (obsLikelihoodPDF id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 θ -
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (obsLikelihoodPDF id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 0 =
      31 / 20 * θ ^ 2 + 3 / 16 * ((y 2).ofLp 0 - 2 / 3 * (y 1).ofLp 0 - θ) ^ 2 -
        3 / 16 * ((y 2).ofLp 0 - 2 / 3 * (y 1).ofLp 0) ^ 2 := by
  have hshift : ∀ t : ℝ,
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
          (obsLikelihoodPDF id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
          y volume 2 t =
        offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
          (unnormObsLikelihood id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
          y volume 2 t + Real.log (2 * Real.pi) := fun t ↦ by
    rw [offlineTotalObj_def, offlineTotalObj_def, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one,
      offlineStepObj_def, offlineStepObj_def, offlineStepObj_def, offlineStepObj_def,
      offlineFilterDensity_zero, offlineFilterDensity_shiftedAnalysisOp_one,
      offlineFilterDensity_shiftedAnalysisOp_two,
      predictionOpDensity_oneDim_gaussian 0 zero_lt_one,
      predictionOpDensity_oneDim_gaussian _ (by norm_num : (0 : ℝ) < 2 / 3),
      show (1 : ℝ) + 1 = 2 by norm_num, show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num]
    conv_lhs => arg 1; arg 2; rw [← vec1_ofLp_zero (y 1)]
    conv_lhs => arg 2; arg 2; rw [← vec1_ofLp_zero (y 2)]
    conv_rhs => arg 1; arg 1; arg 2; rw [← vec1_ofLp_zero (y 1)]
    conv_rhs => arg 1; arg 2; arg 2; rw [← vec1_ofLp_zero (y 2)]
    rw [varBayesDensityObj_gaussian_pdf _ _ _ (by norm_num),
      varBayesDensityObj_gaussian_pdf _ _ _ (by norm_num)]; ring
  rw [hshift θ, hshift 0, add_sub_add_right_eq_sub,
    offlineTotalObj_unnorm_shiftedAnalysisOp_two_sub_exact]

/-- **Counterexample to Multi-Step Offline Minimality at $\theta^*$ ($J = 2$)**: for
$y_1 = 0, y_2 = 1$, $\theta = 1 / 10$ achieves a strictly smaller `offlineTotalObj` than
$\theta^* = 0$ for both `obsLikelihoodPDF` and `unnormObsLikelihood`. -/
theorem exists_offlineTotalObj_two_lt_at_exact :
    ∃ (y : ℕ → Euc (Fin 1)) (θ : ℝ), θ ≠ 0 ∧
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (obsLikelihoodPDF id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 θ <
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (obsLikelihoodPDF id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 0 ∧
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (unnormObsLikelihood id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 θ <
      offlineTotalObj (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (unnormObsLikelihood id (mat1 1)) (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        y volume 2 0 := by
  let y : ℕ → Euc (Fin 1) := fun k ↦ if k = 2 then vec1 1 else vec1 0
  have hy1 : (y 1).ofLp 0 = 0 := by simp [y]
  have hy2 : (y 2).ofLp 0 = 1 := by simp [y]
  refine ⟨y, 1 / 10, by norm_num, ?_, ?_⟩
  · have h := offlineTotalObj_shiftedAnalysisOp_two_sub_exact y (1 / 10); rw [hy1, hy2] at h
    linarith
  · have h := offlineTotalObj_unnorm_shiftedAnalysisOp_two_sub_exact y (1 / 10); rw [hy1, hy2] at h
    linarith

private lemma obsLikelihoodPDF_id_mat1 (y_obs : Euc (Fin 1)) :
    obsLikelihoodPDF id (mat1 1) y_obs = multivariateGaussianPDFReal y_obs (mat1 1) := by
  ext u
  rw [obsLikelihoodPDF_apply, multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only [id_eq]
  rw [← covNormSq_apply, ← covNormSq_apply, covNormSq_sub_comm]

private lemma integral_pos_of_pos_integrable {f : Euc (Fin 1) → ℝ}
    (hf_pos : ∀ u, 0 < f u) (hf_int : Integrable f volume) : 0 < ∫ u, f u := by
  refine (integral_pos_iff_support_of_nonneg (fun u ↦ (hf_pos u).le) hf_int).mpr ?_
  have hsupp : Function.support f = Set.univ := by
    ext u; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hf_pos u).ne'
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma predictionOpDensity_id_mat1_preserves {p : Euc (Fin 1) → ℝ}
    (hp_pos : ∀ u, 0 < p u) (hp_int : Integrable p volume) (hp_one : ∫ u, p u = 1) :
    (∀ v, 0 < predictionOpDensity id (mat1 1) p v) ∧
      Integrable (predictionOpDensity id (mat1 1) p) volume ∧
      ∫ v, predictionOpDensity id (mat1 1) p v = 1 := by
  have hpd1 := posDef_mat1 zero_lt_one
  let g : Euc (Fin 1) → ℝ := fun u ↦ max (hp_int.aemeasurable.mk p u) 0
  have hg_meas : Measurable g := hp_int.aemeasurable.measurable_mk.max measurable_const
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦ le_max_right _ _
  have hpg_ae : p =ᵐ[volume] g := by
    filter_upwards [hp_int.aemeasurable.ae_eq_mk] with u hu
    dsimp only [g]
    rw [← hu, max_eq_left (hp_pos u).le]
  have hg_int : Integrable g volume := hp_int.congr hpg_ae
  have hg_one : ∫ u, g u = 1 := by rw [← integral_congr_ae hpg_ae, hp_one]
  have hP_eq : predictionOpDensity id (mat1 1) p = predictionOpDensity id (mat1 1) g := by
    ext v
    rw [predictionOpDensity_apply, predictionOpDensity_apply]
    exact integral_congr_ae (hpg_ae.mono fun u hu ↦ by dsimp only; rw [hu])
  have hK_meas : Measurable (fun x : Euc (Fin 1) × Euc (Fin 1) ↦
      gaussianTransitionKernelDensity id (mat1 1) x.1 x.2) :=
    measurable_gaussianTransitionKernelDensity_prod measurable_id (mat1 1)
  have hF_meas : Measurable (fun z : Euc (Fin 1) × Euc (Fin 1) ↦
      gaussianTransitionKernelDensity id (mat1 1) z.1 z.2 * g z.1) :=
    hK_meas.mul (hg_meas.comp measurable_fst)
  have hF_nonneg : ∀ z : Euc (Fin 1) × Euc (Fin 1),
      0 ≤ gaussianTransitionKernelDensity id (mat1 1) z.1 z.2 * g z.1 :=
    fun z ↦ mul_nonneg (gaussianTransitionKernelDensity_nonneg id (mat1 1) z.1 z.2) (hg_nonneg z.1)
  have hF_int : Integrable (fun z : Euc (Fin 1) × Euc (Fin 1) ↦
      gaussianTransitionKernelDensity id (mat1 1) z.1 z.2 * g z.1) (volume.prod volume) := by
    refine ⟨hF_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hF_nonneg)).mpr ?_⟩
    rw [lintegral_prod _ hF_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ u : Euc (Fin 1),
        (∫⁻ v, ENNReal.ofReal (gaussianTransitionKernelDensity id (mat1 1) u v * g u)) =
          ENNReal.ofReal (g u) := fun u ↦ by
      have hmv : Measurable (fun v : Euc (Fin 1) ↦
          ENNReal.ofReal (gaussianTransitionKernelDensity id (mat1 1) u v)) :=
        (hK_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      have hmul : (fun v : Euc (Fin 1) ↦
          ENNReal.ofReal (gaussianTransitionKernelDensity id (mat1 1) u v * g u)) =
          fun v ↦ ENNReal.ofReal (g u) *
            ENNReal.ofReal (gaussianTransitionKernelDensity id (mat1 1) u v) :=
        funext fun v ↦ by rw [mul_comm, ENNReal.ofReal_mul (hg_nonneg u)]
      rw [hmul, lintegral_const_mul _ hmv]
      simp_rw [gaussianTransitionKernelDensity_apply, id_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_multivariateGaussianPDFReal u hpd1)
        (.of_forall (multivariateGaussianPDFReal_nonneg u (mat1 1))),
        integral_multivariateGaussianPDFReal_eq_one u hpd1, ENNReal.ofReal_one, mul_one]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg), hg_one]
    exact ENNReal.ofReal_lt_top
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [predictionOpDensity_apply]
    exact integral_pos_of_pos_integrable
      (fun u ↦ mul_pos (gaussianTransitionKernelDensity_pos id hpd1.det_pos u v) (hp_pos u))
      (integrable_gaussianTransitionKernelDensity_mul measurable_id hpd1
        (fun u ↦ (hp_pos u).le) hp_int v)
  · rw [hP_eq, predictionOpDensity_def]
    exact hF_int.integral_prod_right
  · rw [hP_eq]
    exact integral_predictionOpDensity_eq_one measurable_id hpd1 hg_meas hg_nonneg hg_int hg_one

private lemma integrable_unnormAnalysisDensity_id_mat1 (y_obs : Euc (Fin 1))
    {p : Euc (Fin 1) → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p volume) :
    Integrable (unnormAnalysisDensity id (mat1 1) p y_obs) volume := by
  rw [unnormAnalysisDensity_def]
  have hpd1 := posDef_mat1 zero_lt_one
  have hL_meas : Measurable (unnormObsLikelihood id (mat1 1) y_obs) := by
    have heq : unnormObsLikelihood id (mat1 1) y_obs =
        fun u ↦ Real.exp (-(2⁻¹ * ⟪y_obs - u, (mat1 1)⁻¹.toEuclideanLin (y_obs - u)⟫)) :=
      funext fun u ↦ by rw [unnormObsLikelihood_apply, id_eq, covNormSq_apply]
    rw [heq]
    have hdiff : Measurable (fun u : Euc (Fin 1) ↦ y_obs - u) := measurable_const.sub measurable_id
    have hlin : Continuous ((mat1 1)⁻¹.toEuclideanLin : Euc (Fin 1) → Euc (Fin 1)) :=
      LinearMap.continuous_of_finiteDimensional _
    exact Real.measurable_exp.comp
      ((continuous_inner.measurable.comp
        (hdiff.prodMk (hlin.measurable.comp hdiff))).const_mul _).neg
  refine hp_int.mono' (hL_meas.aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
    (.of_forall fun u ↦ ?_)
  have hL_pos := unnormObsLikelihood_pos id (mat1 1) y_obs u
  have hL_le : unnormObsLikelihood id (mat1 1) y_obs u ≤ 1 := by
    rw [unnormObsLikelihood_apply]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (by positivity) (covNormSq_nonneg hpd1 _)))
  rw [Real.norm_of_nonneg (mul_nonneg hL_pos.le (hp_nonneg u))]
  exact mul_le_of_le_one_left (hp_nonneg u) hL_le

private lemma shiftedAnalysisOp_preserves (θ : ℝ) (y_obs : Euc (Fin 1)) {p : Euc (Fin 1) → ℝ}
    (hp_pos : ∀ u, 0 < p u) (hp_int : Integrable p volume) :
    (∀ u, 0 < shiftedAnalysisOp θ y_obs p u) ∧
      Integrable (shiftedAnalysisOp θ y_obs p) volume ∧
      ∫ u, shiftedAnalysisOp θ y_obs p u = 1 := by
  have hnum_int := integrable_unnormAnalysisDensity_id_mat1 y_obs (fun u ↦ (hp_pos u).le) hp_int
  have hZ_pos : 0 < analysisEvidence id (mat1 1) p y_obs := by
    rw [analysisEvidence_def]
    exact integral_pos_of_pos_integrable
      (fun u ↦ by
        rw [unnormAnalysisDensity_apply]
        exact mul_pos (unnormObsLikelihood_pos id (mat1 1) y_obs u) (hp_pos u)) hnum_int
  refine ⟨fun u ↦ ?_, ?_, integral_shiftedAnalysisOp_eq_one θ y_obs p hZ_pos.ne'⟩
  · rw [shiftedAnalysisOp_apply]
    exact analysisOpDensity_pos id (mat1 1) (hp_pos (u - vec1 θ)) hZ_pos
  · rw [shiftedAnalysisOp_def]
    have hA_int : Integrable (analysisOpDensity id (mat1 1) p y_obs) volume := by
      rw [analysisOpDensity_def]
      exact hnum_int.div_const _
    exact hA_int.comp_sub_right (vec1 θ)

private lemma shiftedAnalysisOp_zero_eq_bayesPosteriorDensity (y_obs : Euc (Fin 1))
    (p : Euc (Fin 1) → ℝ) :
    shiftedAnalysisOp 0 y_obs p =
      bayesPosteriorDensity p (obsLikelihoodPDF id (mat1 1) y_obs) volume := by
  ext u
  rw [shiftedAnalysisOp_zero, bayesPosteriorDensity_apply, bayesEvidence_def,
    analysisOpDensity_eq_of_obsLikelihoodPDF id (posDef_mat1 zero_lt_one).det_pos p y_obs u]

private lemma integrable_log_gaussian_mul_gaussian (m₁ m₂ : ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Integrable (fun u ↦ Real.log (multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂) u) *
      multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u) volume := by
  have hC₁ := posDef_mat1 hc₁
  have hC₂ := posDef_mat1 hc₂
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_log : Integrable (fun u ↦ Real.log (multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂) u))
      (multivariateGaussian (vec1 m₁) (mat1 c₁)) := by
    rw [show (fun u : Euc (Fin 1) ↦ Real.log (multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂) u)) =
        fun u ↦ -((Fintype.card (Fin 1) : ℝ) / 2 * Real.log (2 * Real.pi) +
          2⁻¹ * Real.log (mat1 c₂).det) -
          2⁻¹ * ⟪u - vec1 m₂, (mat1 c₂)⁻¹.toEuclideanLin (u - vec1 m₂)⟫ from funext fun u ↦ by
      rw [multivariateGaussianPDFReal_def]; dsimp only
      rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2pi _)
            (Real.rpow_pos_of_pos hC₂.det_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hC₂.det_pos _).ne',
        Real.log_rpow h2pi, Real.log_rpow hC₂.det_pos, Real.log_exp]; ring]
    exact (integrable_const _).sub
      ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
        (P := multivariateGaussian (vec1 m₁) (mat1 c₁)) IsGaussian.memLp_two_id
        (mat1 c₂)⁻¹ (vec1 m₂)).const_mul _)
  rw [multivariateGaussian_eq_withDensity hC₁ (vec1 m₁),
    integrable_withDensity_iff (measurable_multivariateGaussianPDF (vec1 m₁) (mat1 c₁))
      (.of_forall fun u ↦ by simp [multivariateGaussianPDF_def])] at hint_log
  exact hint_log.congr (.of_forall fun u ↦ by
    dsimp only; rw [multivariateGaussianPDF_def,
      ENNReal.toReal_ofReal (multivariateGaussianPDFReal_nonneg (vec1 m₁) (mat1 c₁) u)])

private lemma integrable_log_div_mul_gaussian (m₁ m₂ : ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Integrable (fun u ↦ Real.log (multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u /
      multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂) u) *
      multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u) volume := by
  have heq : (fun u ↦ Real.log (multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u /
      multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂) u) *
      multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u) =
      fun u ↦ Real.log (multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u) *
        multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u -
        Real.log (multivariateGaussianPDFReal (vec1 m₂) (mat1 c₂) u) *
        multivariateGaussianPDFReal (vec1 m₁) (mat1 c₁) u := funext fun u ↦ by
    rw [Real.log_div (multivariateGaussianPDFReal_pos (posDef_mat1 hc₁).det_pos (vec1 m₁) u).ne'
      (multivariateGaussianPDFReal_pos (posDef_mat1 hc₂).det_pos (vec1 m₂) u).ne', sub_mul]
  rw [heq]
  exact (integrable_log_gaussian_mul_gaussian m₁ m₁ hc₁ hc₁).sub
    (integrable_log_gaussian_mul_gaussian m₁ m₂ hc₁ hc₂)

private lemma integrable_obsLikelihoodPDF_mul_id_mat1 (y_obs : Euc (Fin 1))
    {p : Euc (Fin 1) → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p volume) :
    Integrable (fun u ↦ obsLikelihoodPDF id (mat1 1) y_obs u * p u) volume := by
  have hfun : (fun u ↦ obsLikelihoodPDF id (mat1 1) y_obs u * p u) =
      fun u ↦ ((2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
        (mat1 1).det ^ (-(1 : ℝ) / 2)) * unnormAnalysisDensity id (mat1 1) p y_obs u :=
    funext fun u ↦ by
      rw [obsLikelihoodPDF_eq_mul_unnormObsLikelihood, unnormAnalysisDensity_apply, mul_assoc]
  rw [hfun]
  exact (integrable_unnormAnalysisDensity_id_mat1 y_obs hp_nonneg hp_int).const_mul _

private lemma bayesEvidence_obsLikelihoodPDF_pos (y_obs : Euc (Fin 1))
    {p : Euc (Fin 1) → ℝ} (hp_pos : ∀ u, 0 < p u) (hp_int : Integrable p volume) :
    0 < bayesEvidence p (obsLikelihoodPDF id (mat1 1) y_obs) volume := by
  rw [bayesEvidence_def]
  exact integral_pos_of_pos_integrable
    (fun u ↦ mul_pos (by
      rw [obsLikelihoodPDF_apply]
      exact multivariateGaussianPDFReal_pos (posDef_mat1 zero_lt_one).det_pos u y_obs) (hp_pos u))
    (integrable_obsLikelihoodPDF_mul_id_mat1 y_obs (fun u ↦ (hp_pos u).le) hp_int)

private lemma bayesPosteriorDensity_gaussian_id_mat1 (m : ℝ) {c : ℝ} (hc : 0 < c)
    (y_obs : Euc (Fin 1)) :
    bayesPosteriorDensity (multivariateGaussianPDFReal (vec1 m) (mat1 c))
      (obsLikelihoodPDF id (mat1 1) y_obs) volume =
      multivariateGaussianPDFReal (vec1 (m + c / (c + 1) * (y_obs.ofLp 0 - m)))
        (mat1 (c / (c + 1))) := by
  rw [← shiftedAnalysisOp_zero_eq_bayesPosteriorDensity, ← vec1_ofLp_zero y_obs,
    shiftedAnalysisOp_multivariateGaussianPDFReal 0 (y_obs.ofLp 0) m hc, add_zero]
  simp only [vec1_apply]

private lemma offlineFilterDensity_shiftedAnalysisOp_isGaussian (y : ℕ → Euc (Fin 1))
    (θ : ℝ) (j : ℕ) :
    ∃ (m c : ℝ), 0 < c ∧
      offlineFilterDensity (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (multivariateGaussianPDFReal (vec1 0) (mat1 1)) y θ j =
        multivariateGaussianPDFReal (vec1 m) (mat1 c) := by
  induction j with
  | zero => exact ⟨0, 1, zero_lt_one, offlineFilterDensity_zero _ _ _ _ _⟩
  | succ j ih =>
    obtain ⟨m, c, hc, hj⟩ := ih
    refine ⟨m + (c + 1) / (c + 1 + 1) * ((y (j + 1)).ofLp 0 - m) + θ,
      (c + 1) / (c + 1 + 1), by positivity, ?_⟩
    rw [offlineFilterDensity_succ, hj, predictionOpDensity_oneDim_gaussian m hc,
      ← vec1_ofLp_zero (y (j + 1)),
      shiftedAnalysisOp_multivariateGaussianPDFReal θ ((y (j + 1)).ofLp 0) m (by linarith)]
    simp only [vec1_apply]

/-- **Non-Vacuity Witness for the Refuted Multi-Step Offline Claim**: all standing hypotheses of
`not_forall_offlineTotalObj_min_at_exact` (including positivity, integrability, unit mass, positive
Bayesian evidence, and KL/log-likelihood integrability at every step $j < J$ for both $\theta^*$
and $\theta$) are jointly inhabited by a non-degenerate 1D linear-Gaussian system with $J = 2$ and
$\theta \ne \theta^*$, where $\theta$ strictly beats $\theta^*$ on `offlineTotalObj`. -/
theorem exists_witness_offlineCounterexample_hypotheses :
    ∃ (P_op : (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (A_param : ℝ → Euc (Fin 1) → (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (L_obs : Euc (Fin 1) → Euc (Fin 1) → ℝ) (p₀ : Euc (Fin 1) → ℝ)
      (y : ℕ → Euc (Fin 1)) (J : ℕ) (θ_star θ : ℝ),
      0 < J ∧ θ ≠ θ_star ∧
      (∀ u, 0 < p₀ u) ∧ Integrable p₀ volume ∧ (∫ u, p₀ u = 1) ∧
      (∀ y_obs u, 0 < L_obs y_obs u) ∧
      (∀ y_obs, Integrable (L_obs y_obs) volume) ∧
      (∀ y_obs, ∫ u, L_obs y_obs u = 1) ∧
      (∀ p, (∀ u, 0 < p u) → Integrable p volume → (∫ u, p u = 1) →
        (∀ v, 0 < P_op p v) ∧ Integrable (P_op p) volume ∧ ∫ v, P_op p v = 1) ∧
      (∀ θ' y_obs p, (∀ u, 0 < p u) → Integrable p volume → (∫ u, p u = 1) →
        (∀ u, 0 < A_param θ' y_obs p u) ∧ Integrable (A_param θ' y_obs p) volume ∧
          ∫ u, A_param θ' y_obs p u = 1) ∧
      (∀ y_obs p, (∀ u, 0 < p u) → Integrable p volume → (∫ u, p u = 1) →
        A_param θ_star y_obs p = bayesPosteriorDensity p (L_obs y_obs) volume) ∧
      (∀ t ∈ ({θ_star, θ} : Set ℝ), ∀ j < J,
        0 < bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y t j))
          (L_obs (y (j + 1))) volume ∧
        Integrable (fun u ↦ L_obs (y (j + 1)) u *
          P_op (offlineFilterDensity P_op A_param p₀ y t j) u) volume ∧
        Integrable (fun u ↦ Real.log
          (offlineFilterDensity P_op A_param p₀ y t (j + 1) u /
            P_op (offlineFilterDensity P_op A_param p₀ y t j) u) *
          offlineFilterDensity P_op A_param p₀ y t (j + 1) u) volume ∧
        Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
          offlineFilterDensity P_op A_param p₀ y t (j + 1) u) volume ∧
        Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
          bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y t j))
            (L_obs (y (j + 1))) volume u) volume) ∧
      offlineTotalObj P_op A_param L_obs p₀ y volume J θ <
        offlineTotalObj P_op A_param L_obs p₀ y volume J θ_star := by
  obtain ⟨y, θ, hθ_ne, hlt, _⟩ := exists_offlineTotalObj_two_lt_at_exact
  have hpd1 := posDef_mat1 zero_lt_one
  let P_op := predictionOpDensity id (mat1 1)
  let A_param := shiftedAnalysisOp
  let L_obs := obsLikelihoodPDF id (mat1 1)
  let p₀ := multivariateGaussianPDFReal (vec1 0) (mat1 1)
  have hpred_gauss : ∀ (t : ℝ) (j : ℕ), ∃ m c, 0 < c ∧
      P_op (offlineFilterDensity P_op A_param p₀ y t j) =
        multivariateGaussianPDFReal (vec1 m) (mat1 c) := fun t j ↦ by
    obtain ⟨m, c, hc, hj⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y t j
    exact ⟨m, c + 1, by linarith, by rw [hj]; exact predictionOpDensity_oneDim_gaussian m hc⟩
  refine ⟨P_op, A_param, L_obs, p₀, y, 2, 0, θ, by norm_num, hθ_ne,
    multivariateGaussianPDFReal_pos hpd1.det_pos (vec1 0),
    integrable_multivariateGaussianPDFReal (vec1 0) hpd1,
    integral_multivariateGaussianPDFReal_eq_one (vec1 0) hpd1,
    fun y_obs u ↦ by
      dsimp only [L_obs]; rw [obsLikelihoodPDF_apply]
      exact multivariateGaussianPDFReal_pos hpd1.det_pos u y_obs,
    fun y_obs ↦ by
      dsimp only [L_obs]; rw [obsLikelihoodPDF_id_mat1]
      exact integrable_multivariateGaussianPDFReal y_obs hpd1,
    fun y_obs ↦ by
      dsimp only [L_obs]; rw [obsLikelihoodPDF_id_mat1]
      exact integral_multivariateGaussianPDFReal_eq_one y_obs hpd1,
    fun _ hp_pos hp_int hp_one ↦ predictionOpDensity_id_mat1_preserves hp_pos hp_int hp_one,
    fun θ' y_obs _ hp_pos hp_int _ ↦ shiftedAnalysisOp_preserves θ' y_obs hp_pos hp_int,
    fun y_obs p _ _ _ ↦ shiftedAnalysisOp_zero_eq_bayesPosteriorDensity y_obs p,
    fun t _ j _ ↦ ?_, hlt⟩
  obtain ⟨m_p, c_p, hc_p, hp⟩ := hpred_gauss t j
  obtain ⟨m_q, c_q, hc_q, hq⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y t (j + 1)
  have hp_pos : ∀ u, 0 < P_op (offlineFilterDensity P_op A_param p₀ y t j) u := fun u ↦ by
    rw [hp]; exact multivariateGaussianPDFReal_pos (posDef_mat1 hc_p).det_pos (vec1 m_p) u
  have hp_int : Integrable (P_op (offlineFilterDensity P_op A_param p₀ y t j)) volume := by
    rw [hp]; exact integrable_multivariateGaussianPDFReal (vec1 m_p) (posDef_mat1 hc_p)
  refine ⟨bayesEvidence_obsLikelihoodPDF_pos (y (j + 1)) hp_pos hp_int,
    integrable_obsLikelihoodPDF_mul_id_mat1 (y (j + 1)) (fun u ↦ (hp_pos u).le) hp_int, ?_, ?_, ?_⟩
  · rw [hq, hp]; exact integrable_log_div_mul_gaussian m_q m_p hc_q hc_p
  · rw [hq]; dsimp only [L_obs]; rw [obsLikelihoodPDF_id_mat1, ← vec1_ofLp_zero (y (j + 1))]
    exact integrable_log_gaussian_mul_gaussian m_q ((y (j + 1)).ofLp 0) hc_q zero_lt_one
  · rw [hp, bayesPosteriorDensity_gaussian_id_mat1 m_p hc_p (y (j + 1))]
    dsimp only [L_obs]; rw [obsLikelihoodPDF_id_mat1, ← vec1_ofLp_zero (y (j + 1))]
    exact integrable_log_gaussian_mul_gaussian _ ((y (j + 1)).ofLp 0) (by positivity) zero_lt_one

/-- **Universal Refutation of the Multi-Step Offline Minimizer Claim** (`ex_article.tex:246-250`):
even when $0 < J$, $p_0$ and $L_{\mathrm{obs}}$ are strictly positive normalized densities,
$\mathsf{P}$ and $\mathsf{A}_{\theta'}$ preserve strict positivity, integrability, and unit
integral, $\mathsf{A}_{\theta^*}(\cdot; y) = \mathrm{bayesPosteriorDensity}\;\cdot\;
(L_{\mathrm{obs}}\;y)\;\mu$, AND all standing positive-evidence, KL-integrability, and
log-likelihood-integrability hypotheses hold at every step $j < J$ for both $\theta^*$ and
$\theta$, $\theta^*$ need not minimize `offlineTotalObj`. -/
theorem not_forall_offlineTotalObj_min_at_exact :
    ¬ ∀ (α Θ obs : Type) [MeasurableSpace α] (μ : Measure α)
      (P_op : (α → ℝ) → (α → ℝ)) (A_param : Θ → obs → (α → ℝ) → (α → ℝ))
      (L_obs : obs → α → ℝ) (p₀ : α → ℝ) (y : ℕ → obs) (J : ℕ) (θ_star θ : Θ),
      0 < J →
      (∀ u, 0 < p₀ u) → Integrable p₀ μ → (∫ u, p₀ u ∂μ = 1) →
      (∀ y_obs u, 0 < L_obs y_obs u) →
      (∀ y_obs, Integrable (L_obs y_obs) μ) →
      (∀ y_obs, ∫ u, L_obs y_obs u ∂μ = 1) →
      (∀ p, (∀ u, 0 < p u) → Integrable p μ → (∫ u, p u ∂μ = 1) →
        (∀ v, 0 < P_op p v) ∧ Integrable (P_op p) μ ∧ ∫ v, P_op p v ∂μ = 1) →
      (∀ θ' y_obs p, (∀ u, 0 < p u) → Integrable p μ → (∫ u, p u ∂μ = 1) →
        (∀ u, 0 < A_param θ' y_obs p u) ∧ Integrable (A_param θ' y_obs p) μ ∧
          ∫ u, A_param θ' y_obs p u ∂μ = 1) →
      (∀ y_obs p, (∀ u, 0 < p u) → Integrable p μ → (∫ u, p u ∂μ = 1) →
        A_param θ_star y_obs p = bayesPosteriorDensity p (L_obs y_obs) μ) →
      (∀ t ∈ ({θ_star, θ} : Set Θ), ∀ j < J,
        0 < bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y t j))
          (L_obs (y (j + 1))) μ ∧
        Integrable (fun u ↦ L_obs (y (j + 1)) u *
          P_op (offlineFilterDensity P_op A_param p₀ y t j) u) μ ∧
        Integrable (fun u ↦ Real.log
          (offlineFilterDensity P_op A_param p₀ y t (j + 1) u /
            P_op (offlineFilterDensity P_op A_param p₀ y t j) u) *
          offlineFilterDensity P_op A_param p₀ y t (j + 1) u) μ ∧
        Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
          offlineFilterDensity P_op A_param p₀ y t (j + 1) u) μ ∧
        Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
          bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y t j))
            (L_obs (y (j + 1))) μ u) μ) →
      offlineTotalObj P_op A_param L_obs p₀ y μ J θ_star ≤
        offlineTotalObj P_op A_param L_obs p₀ y μ J θ := by
  intro hAll
  obtain ⟨P_op, A_param, L_obs, p₀, y, J, θ_star, θ, hJ, _, hp₀_pos, hp₀_int, hp₀_one,
    hL_pos, hL_int, hL_one, hP_pres, hA_pres, hexact, hreg, hlt⟩ :=
    exists_witness_offlineCounterexample_hypotheses
  exact not_le_of_gt hlt
    (hAll (Euc (Fin 1)) ℝ (Euc (Fin 1)) volume P_op A_param L_obs p₀ y J θ_star θ
      hJ hp₀_pos hp₀_int hp₀_one hL_pos hL_int hL_one hP_pres hA_pres hexact hreg)

/-- **Section 1.2 Linear-Gaussian Refutation of the Multi-Step Offline Minimizer Claim**
(`ex_article.tex:112-157, 233-250`): even restricted strictly to Section 1.2's exact Gaussian
prediction operator `predictionOpDensity Ψ S`, Gaussian observation likelihood
`obsLikelihoodPDF h Γ`, Gaussian prior `multivariateGaussianPDFReal m₀ C₀` with
$S, \Gamma, C_0 \succ 0$, density-preserving parameterized analysis operators realizing the exact
Bayesian analysis operator `analysisOpDensity h Γ` at $\theta^*$, and full step-wise evidence and
KL/log-likelihood integrability, $\theta^*$ need not minimize `offlineTotalObj`. -/
theorem not_forall_offlineTotalObj_min_at_exact_linearGaussian :
    ¬ ∀ (ι κ Θ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
      (m₀ : Euc ι) (C₀ : Matrix ι ι ℝ)
      (A_param : Θ → Euc κ → (Euc ι → ℝ) → (Euc ι → ℝ))
      (y : ℕ → Euc κ) (J : ℕ) (θ_star θ : Θ),
      0 < J → S.PosDef → Γ.PosDef → C₀.PosDef →
      (∀ θ' y_obs p, (∀ u, 0 < p u) → Integrable p volume → (∫ u, p u = 1) →
        (∀ u, 0 < A_param θ' y_obs p u) ∧ Integrable (A_param θ' y_obs p) volume ∧
          ∫ u, A_param θ' y_obs p u = 1) →
      (∀ y_obs p, (∀ u, 0 < p u) → Integrable p volume → (∫ u, p u = 1) →
        A_param θ_star y_obs p = analysisOpDensity h Γ p y_obs) →
      (∀ t ∈ ({θ_star, θ} : Set Θ), ∀ j < J,
        0 < bayesEvidence
          (predictionOpDensity Ψ S (offlineFilterDensity (predictionOpDensity Ψ S) A_param
            (multivariateGaussianPDFReal m₀ C₀) y t j))
          (obsLikelihoodPDF h Γ (y (j + 1))) volume ∧
        Integrable (fun u ↦ obsLikelihoodPDF h Γ (y (j + 1)) u *
          predictionOpDensity Ψ S (offlineFilterDensity (predictionOpDensity Ψ S) A_param
            (multivariateGaussianPDFReal m₀ C₀) y t j) u) volume ∧
        Integrable (fun u ↦ Real.log
          (offlineFilterDensity (predictionOpDensity Ψ S) A_param
              (multivariateGaussianPDFReal m₀ C₀) y t (j + 1) u /
            predictionOpDensity Ψ S (offlineFilterDensity (predictionOpDensity Ψ S) A_param
              (multivariateGaussianPDFReal m₀ C₀) y t j) u) *
          offlineFilterDensity (predictionOpDensity Ψ S) A_param
            (multivariateGaussianPDFReal m₀ C₀) y t (j + 1) u) volume ∧
        Integrable (fun u ↦ Real.log (obsLikelihoodPDF h Γ (y (j + 1)) u) *
          offlineFilterDensity (predictionOpDensity Ψ S) A_param
            (multivariateGaussianPDFReal m₀ C₀) y t (j + 1) u) volume ∧
        Integrable (fun u ↦ Real.log (obsLikelihoodPDF h Γ (y (j + 1)) u) *
          analysisOpDensity h Γ
            (predictionOpDensity Ψ S (offlineFilterDensity (predictionOpDensity Ψ S) A_param
              (multivariateGaussianPDFReal m₀ C₀) y t j))
            (y (j + 1)) u) volume) →
      offlineTotalObj (predictionOpDensity Ψ S) A_param (obsLikelihoodPDF h Γ)
          (multivariateGaussianPDFReal m₀ C₀) y volume J θ_star ≤
        offlineTotalObj (predictionOpDensity Ψ S) A_param (obsLikelihoodPDF h Γ)
          (multivariateGaussianPDFReal m₀ C₀) y volume J θ := by
  intro hAll
  obtain ⟨y, θ, _, hlt, _⟩ := exists_offlineTotalObj_two_lt_at_exact
  have hpd1 := posDef_mat1 zero_lt_one
  have hpred_gauss : ∀ (t : ℝ) (j : ℕ), ∃ m c, 0 < c ∧
      predictionOpDensity id (mat1 1)
          (offlineFilterDensity (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
            (multivariateGaussianPDFReal (vec1 0) (mat1 1)) y t j) =
        multivariateGaussianPDFReal (vec1 m) (mat1 c) := fun t j ↦ by
    obtain ⟨m, c, hc, hj⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y t j
    exact ⟨m, c + 1, by linarith, by rw [hj]; exact predictionOpDensity_oneDim_gaussian m hc⟩
  refine not_le_of_gt hlt (hAll (Fin 1) (Fin 1) ℝ id (mat1 1) id (mat1 1) (vec1 0) (mat1 1)
    shiftedAnalysisOp y 2 0 θ (by norm_num) hpd1 hpd1 hpd1
    (fun θ' y_obs _ hp_pos hp_int _ ↦ shiftedAnalysisOp_preserves θ' y_obs hp_pos hp_int)
    (fun y_obs p _ _ _ ↦ shiftedAnalysisOp_zero y_obs p) fun t _ j _ ↦ ?_)
  obtain ⟨m_p, c_p, hc_p, hp⟩ := hpred_gauss t j
  obtain ⟨m_q, c_q, hc_q, hq⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y t (j + 1)
  have hp_pos : ∀ u, 0 < predictionOpDensity id (mat1 1)
      (offlineFilterDensity (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (multivariateGaussianPDFReal (vec1 0) (mat1 1)) y t j) u := fun u ↦ by
    rw [hp]; exact multivariateGaussianPDFReal_pos (posDef_mat1 hc_p).det_pos (vec1 m_p) u
  have hp_int : Integrable (predictionOpDensity id (mat1 1)
      (offlineFilterDensity (predictionOpDensity id (mat1 1)) shiftedAnalysisOp
        (multivariateGaussianPDFReal (vec1 0) (mat1 1)) y t j)) volume := by
    rw [hp]; exact integrable_multivariateGaussianPDFReal (vec1 m_p) (posDef_mat1 hc_p)
  refine ⟨bayesEvidence_obsLikelihoodPDF_pos (y (j + 1)) hp_pos hp_int,
    integrable_obsLikelihoodPDF_mul_id_mat1 (y (j + 1)) (fun u ↦ (hp_pos u).le) hp_int, ?_, ?_, ?_⟩
  · rw [hq, hp]; exact integrable_log_div_mul_gaussian m_q m_p hc_q hc_p
  · rw [hq, obsLikelihoodPDF_id_mat1, ← vec1_ofLp_zero (y (j + 1))]
    exact integrable_log_gaussian_mul_gaussian m_q ((y (j + 1)).ofLp 0) hc_q zero_lt_one
  · rw [hp, ← shiftedAnalysisOp_zero, shiftedAnalysisOp_zero_eq_bayesPosteriorDensity,
      bayesPosteriorDensity_gaussian_id_mat1 m_p hc_p (y (j + 1)),
      obsLikelihoodPDF_id_mat1, ← vec1_ofLp_zero (y (j + 1))]
    exact integrable_log_gaussian_mul_gaussian _ ((y (j + 1)).ofLp 0) (by positivity) zero_lt_one

end LinkedOfflineCounterexample

/-! ### Non-Degenerate 1D Gaussian Joint-Hypothesis Witnesses for Sections 2–2.2 -/

section VariationalHeadlineWitnesses

/-- **Non-Degenerate Witness for `varBayesDensityObj_bayesPosteriorDensity_le`**: all hypotheses
of the variational Bayes optimality theorem are jointly inhabited by non-degenerate 1D Gaussian
prior, likelihood, and distinct variational proposal densities on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_witness_varBayesDensityObj_bayesPosteriorDensity_le :
    ∃ (p L q : Euc (Fin 1) → ℝ),
      q ≠ bayesPosteriorDensity p L volume ∧
      (∀ u, 0 < q u) ∧ (∀ u, 0 < p u) ∧ (∀ u, 0 < L u) ∧
      0 < bayesEvidence p L volume ∧ Integrable q volume ∧ (∫ u, q u = 1) ∧
      Integrable (fun u ↦ Real.log (q u / p u) * q u) volume ∧
      Integrable (fun u ↦ Real.log (L u) * q u) volume ∧
      Integrable (fun u ↦ L u * p u) volume ∧
      Integrable (fun u ↦ Real.log (L u) * bayesPosteriorDensity p L volume u) volume ∧
      varBayesDensityObj p L (bayesPosteriorDensity p L volume) volume ≤
        varBayesDensityObj p L q volume := by
  let p := multivariateGaussianPDFReal (vec1 0) (mat1 2)
  let L := obsLikelihoodPDF id (mat1 1) (vec1 1)
  let q := multivariateGaussianPDFReal (vec1 0) (mat1 1)
  have hc1 : (0 : ℝ) < 1 := zero_lt_one
  have hc2 : (0 : ℝ) < 2 := by norm_num
  have hpost : bayesPosteriorDensity p L volume =
      multivariateGaussianPDFReal (vec1 (2 / 3)) (mat1 (2 / 3)) := by
    dsimp only [p, L]
    rw [bayesPosteriorDensity_gaussian_id_mat1 0 hc2 (vec1 1)]
    congr 2 <;> norm_num
  have hq_ne : q ≠ bayesPosteriorDensity p L volume := by
    rw [hpost]
    intro heq
    dsimp only [q] at heq
    have hm : ∫ u, u ∂(multivariateGaussian (vec1 0) (mat1 1)) =
        ∫ u, u ∂(multivariateGaussian (vec1 (2 / 3)) (mat1 (2 / 3))) := by
      rw [multivariateGaussian_eq_withDensity (posDef_mat1 hc1),
        multivariateGaussian_eq_withDensity (posDef_mat1 (by norm_num))]
      simp only [multivariateGaussianPDF_def]
      rw [heq]
    rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian] at hm
    have h0 := congr_arg (fun v : Euc (Fin 1) ↦ v.ofLp 0) hm
    simp only [vec1_apply] at h0
    norm_num at h0
  have hq_pos : ∀ u, 0 < q u := multivariateGaussianPDFReal_pos (posDef_mat1 hc1).det_pos (vec1 0)
  have hp_pos : ∀ u, 0 < p u := multivariateGaussianPDFReal_pos (posDef_mat1 hc2).det_pos (vec1 0)
  have hL_pos : ∀ u, 0 < L u := fun u ↦ by
    dsimp only [L]; rw [obsLikelihoodPDF_apply]
    exact multivariateGaussianPDFReal_pos (posDef_mat1 hc1).det_pos u (vec1 1)
  have hZ : 0 < bayesEvidence p L volume :=
    bayesEvidence_obsLikelihoodPDF_pos (vec1 1) hp_pos
      (integrable_multivariateGaussianPDFReal (vec1 0) (posDef_mat1 hc2))
  have hq_int : Integrable q volume :=
    integrable_multivariateGaussianPDFReal (vec1 0) (posDef_mat1 hc1)
  have hq_one : ∫ u, q u = 1 :=
    integral_multivariateGaussianPDFReal_eq_one (vec1 0) (posDef_mat1 hc1)
  have hkl_int : Integrable (fun u ↦ Real.log (q u / p u) * q u) volume :=
    integrable_log_div_mul_gaussian 0 0 hc1 hc2
  have hL_int : Integrable (fun u ↦ Real.log (L u) * q u) volume := by
    dsimp only [L, q]; rw [obsLikelihoodPDF_id_mat1]
    exact integrable_log_gaussian_mul_gaussian 0 1 hc1 hc1
  have hLP_int : Integrable (fun u ↦ L u * p u) volume :=
    integrable_obsLikelihoodPDF_mul_id_mat1 (vec1 1) (fun u ↦ (hp_pos u).le)
      (integrable_multivariateGaussianPDFReal (vec1 0) (posDef_mat1 hc2))
  have hL_post_int : Integrable (fun u ↦ Real.log (L u) * bayesPosteriorDensity p L volume u)
      volume := by
    rw [hpost]; dsimp only [L]; rw [obsLikelihoodPDF_id_mat1]
    exact integrable_log_gaussian_mul_gaussian (2 / 3) 1 (by norm_num) hc1
  exact ⟨p, L, q, hq_ne, hq_pos, hp_pos, hL_pos, hZ, hq_int, hq_one, hkl_int, hL_int, hLP_int,
    hL_post_int, varBayesDensityObj_bayesPosteriorDensity_le hq_pos hp_pos hL_pos hZ hq_int hq_one
      hkl_int hL_int hLP_int hL_post_int⟩

/-- **Non-Degenerate Witness for `offlineTotalObj_one_min_at_exact`**: all hypotheses of the
single-step ($J = 1$) offline optimality theorem are jointly inhabited by a 1D linear-Gaussian
filter with $\theta^* = 0$ and $\theta = 1 \ne \theta^*$. -/
theorem exists_witness_offlineTotalObj_one_min_at_exact :
    ∃ (P_op : (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (A_param : ℝ → Euc (Fin 1) → (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (L_obs : Euc (Fin 1) → Euc (Fin 1) → ℝ) (p₀ : Euc (Fin 1) → ℝ)
      (y : ℕ → Euc (Fin 1)) (θ_star θ : ℝ),
      θ ≠ θ_star ∧
      A_param θ_star (y 1) (P_op p₀) = bayesPosteriorDensity (P_op p₀) (L_obs (y 1)) volume ∧
      (∀ u, 0 < A_param θ (y 1) (P_op p₀) u) ∧ (∀ u, 0 < P_op p₀ u) ∧
      (∀ u, 0 < L_obs (y 1) u) ∧ 0 < bayesEvidence (P_op p₀) (L_obs (y 1)) volume ∧
      Integrable (A_param θ (y 1) (P_op p₀)) volume ∧
      (∫ u, A_param θ (y 1) (P_op p₀) u = 1) ∧
      Integrable (fun u ↦ Real.log (A_param θ (y 1) (P_op p₀) u / P_op p₀ u) *
        A_param θ (y 1) (P_op p₀) u) volume ∧
      Integrable (fun u ↦ Real.log (L_obs (y 1) u) * A_param θ (y 1) (P_op p₀) u) volume ∧
      Integrable (fun u ↦ L_obs (y 1) u * P_op p₀ u) volume ∧
      Integrable (fun u ↦ Real.log (L_obs (y 1) u) *
        bayesPosteriorDensity (P_op p₀) (L_obs (y 1)) volume u) volume ∧
      offlineTotalObj P_op A_param L_obs p₀ y volume 1 θ_star ≤
        offlineTotalObj P_op A_param L_obs p₀ y volume 1 θ := by
  let P_op := predictionOpDensity id (mat1 1)
  let A_param := shiftedAnalysisOp
  let L_obs := obsLikelihoodPDF id (mat1 1)
  let p₀ := multivariateGaussianPDFReal (vec1 0) (mat1 1)
  let y : ℕ → Euc (Fin 1) := fun _ ↦ vec1 1
  have hP : P_op p₀ = multivariateGaussianPDFReal (vec1 0) (mat1 2) := by
    dsimp only [P_op, p₀]
    rw [predictionOpDensity_oneDim_gaussian 0 zero_lt_one, show (1 : ℝ) + 1 = 2 by norm_num]
  have hA : A_param 1 (y 1) (P_op p₀) =
      multivariateGaussianPDFReal (vec1 (5 / 3)) (mat1 (2 / 3)) := by
    rw [hP]; dsimp only [A_param, y]
    rw [shiftedAnalysisOp_multivariateGaussianPDFReal 1 1 0 (by norm_num)]
    congr 2 <;> norm_num
  have hpost : bayesPosteriorDensity (P_op p₀) (L_obs (y 1)) volume =
      multivariateGaussianPDFReal (vec1 (2 / 3)) (mat1 (2 / 3)) := by
    rw [hP]; dsimp only [L_obs, y]
    rw [bayesPosteriorDensity_gaussian_id_mat1 0 (by norm_num) (vec1 1)]
    congr 2 <;> norm_num
  have hexact : A_param 0 (y 1) (P_op p₀) =
      bayesPosteriorDensity (P_op p₀) (L_obs (y 1)) volume :=
    shiftedAnalysisOp_zero_eq_bayesPosteriorDensity (y 1) (P_op p₀)
  have hq_pos : ∀ u, 0 < A_param 1 (y 1) (P_op p₀) u := by
    rw [hA]; exact multivariateGaussianPDFReal_pos (posDef_mat1 (by norm_num)).det_pos _
  have hp_pos : ∀ u, 0 < P_op p₀ u := by
    rw [hP]; exact multivariateGaussianPDFReal_pos (posDef_mat1 (by norm_num)).det_pos _
  have hL_pos : ∀ u, 0 < L_obs (y 1) u := fun u ↦ by
    dsimp only [L_obs, y]; rw [obsLikelihoodPDF_apply]
    exact multivariateGaussianPDFReal_pos (posDef_mat1 zero_lt_one).det_pos u (vec1 1)
  have hp_int : Integrable (P_op p₀) volume := by
    rw [hP]; exact integrable_multivariateGaussianPDFReal _ (posDef_mat1 (by norm_num))
  have hZ : 0 < bayesEvidence (P_op p₀) (L_obs (y 1)) volume :=
    bayesEvidence_obsLikelihoodPDF_pos (y 1) hp_pos hp_int
  have hq_int : Integrable (A_param 1 (y 1) (P_op p₀)) volume := by
    rw [hA]; exact integrable_multivariateGaussianPDFReal _ (posDef_mat1 (by norm_num))
  have hq_one : ∫ u, A_param 1 (y 1) (P_op p₀) u = 1 := by
    rw [hA]; exact integral_multivariateGaussianPDFReal_eq_one _ (posDef_mat1 (by norm_num))
  have hkl_int : Integrable (fun u ↦ Real.log (A_param 1 (y 1) (P_op p₀) u / P_op p₀ u) *
      A_param 1 (y 1) (P_op p₀) u) volume := by
    rw [hA, hP]; exact integrable_log_div_mul_gaussian (5 / 3) 0 (by norm_num) (by norm_num)
  have hL_int : Integrable (fun u ↦ Real.log (L_obs (y 1) u) *
      A_param 1 (y 1) (P_op p₀) u) volume := by
    rw [hA]; dsimp only [L_obs, y]; rw [obsLikelihoodPDF_id_mat1]
    exact integrable_log_gaussian_mul_gaussian (5 / 3) 1 (by norm_num) zero_lt_one
  have hLP_int : Integrable (fun u ↦ L_obs (y 1) u * P_op p₀ u) volume :=
    integrable_obsLikelihoodPDF_mul_id_mat1 (y 1) (fun u ↦ (hp_pos u).le) hp_int
  have hL_post_int : Integrable (fun u ↦ Real.log (L_obs (y 1) u) *
      bayesPosteriorDensity (P_op p₀) (L_obs (y 1)) volume u) volume := by
    rw [hpost]; dsimp only [L_obs, y]; rw [obsLikelihoodPDF_id_mat1]
    exact integrable_log_gaussian_mul_gaussian (2 / 3) 1 (by norm_num) zero_lt_one
  exact ⟨P_op, A_param, L_obs, p₀, y, 0, 1, by norm_num, hexact, hq_pos, hp_pos, hL_pos, hZ,
    hq_int, hq_one, hkl_int, hL_int, hLP_int, hL_post_int,
    offlineTotalObj_one_min_at_exact P_op A_param L_obs p₀ y volume hexact hq_pos hp_pos hL_pos
      hZ hq_int hq_one hkl_int hL_int hLP_int hL_post_int⟩

/-- **Non-Degenerate Witness for `onlineStepObj_min_at_exact`**: all hypotheses of the online
single-step optimality theorem are jointly inhabited by a 1D linear-Gaussian filter with
$\theta^* = 0$ and $\theta = 1 \ne \theta^*$. -/
theorem exists_witness_onlineStepObj_min_at_exact :
    ∃ (P_op : (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (A_param : ℝ → Euc (Fin 1) → (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (L_obs : Euc (Fin 1) → Euc (Fin 1) → ℝ) (q_prev : Euc (Fin 1) → ℝ)
      (y_curr : Euc (Fin 1)) (θ_star θ : ℝ),
      θ ≠ θ_star ∧
      A_param θ_star y_curr (P_op q_prev) =
        bayesPosteriorDensity (P_op q_prev) (L_obs y_curr) volume ∧
      (∀ u, 0 < A_param θ y_curr (P_op q_prev) u) ∧ (∀ u, 0 < P_op q_prev u) ∧
      (∀ u, 0 < L_obs y_curr u) ∧ 0 < bayesEvidence (P_op q_prev) (L_obs y_curr) volume ∧
      Integrable (A_param θ y_curr (P_op q_prev)) volume ∧
      (∫ u, A_param θ y_curr (P_op q_prev) u = 1) ∧
      Integrable (fun u ↦ Real.log (A_param θ y_curr (P_op q_prev) u / P_op q_prev u) *
        A_param θ y_curr (P_op q_prev) u) volume ∧
      Integrable (fun u ↦ Real.log (L_obs y_curr u) * A_param θ y_curr (P_op q_prev) u) volume ∧
      Integrable (fun u ↦ L_obs y_curr u * P_op q_prev u) volume ∧
      Integrable (fun u ↦ Real.log (L_obs y_curr u) *
        bayesPosteriorDensity (P_op q_prev) (L_obs y_curr) volume u) volume ∧
      onlineStepObj P_op A_param L_obs q_prev y_curr volume θ_star ≤
        onlineStepObj P_op A_param L_obs q_prev y_curr volume θ := by
  obtain ⟨P_op, A_param, L_obs, p₀, y, θ_star, θ, hne, hexact, hq_pos, hp_pos, hL_pos, hZ,
    hq_int, hq_one, hkl_int, hL_int, hLP_int, hL_post_int, _⟩ :=
    exists_witness_offlineTotalObj_one_min_at_exact
  exact ⟨P_op, A_param, L_obs, p₀, y 1, θ_star, θ, hne, hexact, hq_pos, hp_pos, hL_pos, hZ,
    hq_int, hq_one, hkl_int, hL_int, hLP_int, hL_post_int,
    onlineStepObj_min_at_exact P_op A_param L_obs p₀ (y 1) volume hexact hq_pos hp_pos hL_pos
      hZ hq_int hq_one hkl_int hL_int hLP_int hL_post_int⟩

/-- **Non-Degenerate Witness for `evidenceCorrectedOfflineTotalObj_min_at_exact`**: all hypotheses
of the evidence-corrected multi-step offline optimality theorem are jointly inhabited on the
two-step ($J = 2$) 1D linear-Gaussian system with $\theta^* = 0$ and $\theta = 1 \ne \theta^*$. -/
theorem exists_witness_evidenceCorrectedOfflineTotalObj_min_at_exact :
    ∃ (P_op : (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (A_param : ℝ → Euc (Fin 1) → (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (L_obs : Euc (Fin 1) → Euc (Fin 1) → ℝ) (p₀ : Euc (Fin 1) → ℝ)
      (y : ℕ → Euc (Fin 1)) (J : ℕ) (θ_star θ : ℝ),
      0 < J ∧ θ ≠ θ_star ∧
      (∀ j < J,
        A_param θ_star (y (j + 1)) (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j)) =
          bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
            (L_obs (y (j + 1))) volume) ∧
      (∀ j < J, ∀ u, 0 < P_op (offlineFilterDensity P_op A_param p₀ y θ_star j) u) ∧
      (∀ j < J, 0 < bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
        (L_obs (y (j + 1))) volume) ∧
      (∀ j < J, Integrable (fun u ↦ L_obs (y (j + 1)) u *
        P_op (offlineFilterDensity P_op A_param p₀ y θ_star j) u) volume) ∧
      (∀ j < J, Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
        bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
          (L_obs (y (j + 1))) volume u) volume) ∧
      (∀ j < J, ∀ u, 0 < L_obs (y (j + 1)) u) ∧
      (∀ j < J, ∀ u, 0 < offlineFilterDensity P_op A_param p₀ y θ (j + 1) u) ∧
      (∀ j < J, ∀ u, 0 < P_op (offlineFilterDensity P_op A_param p₀ y θ j) u) ∧
      (∀ j < J, 0 < bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
        (L_obs (y (j + 1))) volume) ∧
      (∀ j < J, Integrable (offlineFilterDensity P_op A_param p₀ y θ (j + 1)) volume) ∧
      (∀ j < J, ∫ u, offlineFilterDensity P_op A_param p₀ y θ (j + 1) u = 1) ∧
      (∀ j < J, Integrable (fun u ↦ Real.log
        (offlineFilterDensity P_op A_param p₀ y θ (j + 1) u /
          P_op (offlineFilterDensity P_op A_param p₀ y θ j) u) *
        offlineFilterDensity P_op A_param p₀ y θ (j + 1) u) volume) ∧
      (∀ j < J, Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
        offlineFilterDensity P_op A_param p₀ y θ (j + 1) u) volume) ∧
      (∀ j < J, Integrable (fun u ↦ L_obs (y (j + 1)) u *
        P_op (offlineFilterDensity P_op A_param p₀ y θ j) u) volume) ∧
      (∀ j < J, Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
        bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
          (L_obs (y (j + 1))) volume u) volume) ∧
      evidenceCorrectedOfflineTotalObj P_op A_param L_obs p₀ y volume J θ_star ≤
        evidenceCorrectedOfflineTotalObj P_op A_param L_obs p₀ y volume J θ := by
  let P_op := predictionOpDensity id (mat1 1)
  let A_param := shiftedAnalysisOp
  let L_obs := obsLikelihoodPDF id (mat1 1)
  let p₀ := multivariateGaussianPDFReal (vec1 0) (mat1 1)
  let y : ℕ → Euc (Fin 1) := fun k ↦ if k = 2 then vec1 1 else vec1 0
  have hpred_gauss : ∀ (t : ℝ) (j : ℕ), ∃ m c, 0 < c ∧
      P_op (offlineFilterDensity P_op A_param p₀ y t j) =
        multivariateGaussianPDFReal (vec1 m) (mat1 c) := fun t j ↦ by
    obtain ⟨m, c, hc, hj⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y t j
    exact ⟨m, c + 1, by linarith, by rw [hj]; exact predictionOpDensity_oneDim_gaussian m hc⟩
  have hexact : ∀ j < 2,
      A_param 0 (y (j + 1)) (P_op (offlineFilterDensity P_op A_param p₀ y 0 j)) =
        bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y 0 j))
          (L_obs (y (j + 1))) volume :=
    fun j _ ↦ shiftedAnalysisOp_zero_eq_bayesPosteriorDensity (y (j + 1)) _
  have hpred_pos : ∀ (t : ℝ) (j : ℕ) (u : Euc (Fin 1)),
      0 < P_op (offlineFilterDensity P_op A_param p₀ y t j) u := fun t j u ↦ by
    obtain ⟨m, c, hc, hp⟩ := hpred_gauss t j
    rw [hp]; exact multivariateGaussianPDFReal_pos (posDef_mat1 hc).det_pos (vec1 m) u
  have hpred_int : ∀ (t : ℝ) (j : ℕ),
      Integrable (P_op (offlineFilterDensity P_op A_param p₀ y t j)) volume := fun t j ↦ by
    obtain ⟨m, c, hc, hp⟩ := hpred_gauss t j
    rw [hp]; exact integrable_multivariateGaussianPDFReal (vec1 m) (posDef_mat1 hc)
  have hZ_pos : ∀ (t : ℝ) (j : ℕ),
      0 < bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y t j))
        (L_obs (y (j + 1))) volume := fun t j ↦
    bayesEvidence_obsLikelihoodPDF_pos (y (j + 1)) (hpred_pos t j) (hpred_int t j)
  have hLP_int_all : ∀ (t : ℝ) (j : ℕ),
      Integrable (fun u ↦ L_obs (y (j + 1)) u *
        P_op (offlineFilterDensity P_op A_param p₀ y t j) u) volume := fun t j ↦
    integrable_obsLikelihoodPDF_mul_id_mat1 (y (j + 1)) (fun u ↦ (hpred_pos t j u).le)
      (hpred_int t j)
  have hL_post_int_all : ∀ (t : ℝ) (j : ℕ),
      Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
        bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y t j))
          (L_obs (y (j + 1))) volume u) volume := fun t j ↦ by
    obtain ⟨m, c, hc, hp⟩ := hpred_gauss t j
    rw [hp, bayesPosteriorDensity_gaussian_id_mat1 m hc (y (j + 1))]
    dsimp only [L_obs]
    rw [obsLikelihoodPDF_id_mat1, ← vec1_ofLp_zero (y (j + 1))]
    exact integrable_log_gaussian_mul_gaussian _ ((y (j + 1)).ofLp 0) (by positivity) zero_lt_one
  have hL_pos : ∀ j < 2, ∀ u, 0 < L_obs (y (j + 1)) u := fun j _ u ↦ by
    dsimp only [L_obs]; rw [obsLikelihoodPDF_apply]
    exact multivariateGaussianPDFReal_pos (posDef_mat1 zero_lt_one).det_pos u (y (j + 1))
  have hq_pos : ∀ j < 2, ∀ u, 0 < offlineFilterDensity P_op A_param p₀ y 1 (j + 1) u :=
    fun j _ u ↦ by
      obtain ⟨m, c, hc, hq⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y 1 (j + 1)
      rw [hq]; exact multivariateGaussianPDFReal_pos (posDef_mat1 hc).det_pos (vec1 m) u
  have hq_int : ∀ j < 2, Integrable (offlineFilterDensity P_op A_param p₀ y 1 (j + 1)) volume :=
    fun j _ ↦ by
      obtain ⟨m, c, hc, hq⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y 1 (j + 1)
      rw [hq]; exact integrable_multivariateGaussianPDFReal (vec1 m) (posDef_mat1 hc)
  have hq_one : ∀ j < 2, ∫ u, offlineFilterDensity P_op A_param p₀ y 1 (j + 1) u = 1 :=
    fun j _ ↦ by
      obtain ⟨m, c, hc, hq⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y 1 (j + 1)
      rw [hq]; exact integral_multivariateGaussianPDFReal_eq_one (vec1 m) (posDef_mat1 hc)
  have hkl_int : ∀ j < 2, Integrable (fun u ↦ Real.log
      (offlineFilterDensity P_op A_param p₀ y 1 (j + 1) u /
        P_op (offlineFilterDensity P_op A_param p₀ y 1 j) u) *
      offlineFilterDensity P_op A_param p₀ y 1 (j + 1) u) volume := fun j _ ↦ by
    obtain ⟨m₁, c₁, hc₁, hq⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y 1 (j + 1)
    obtain ⟨m₂, c₂, hc₂, hp⟩ := hpred_gauss 1 j
    rw [hq, hp]; exact integrable_log_div_mul_gaussian m₁ m₂ hc₁ hc₂
  have hL_int : ∀ j < 2, Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
      offlineFilterDensity P_op A_param p₀ y 1 (j + 1) u) volume := fun j _ ↦ by
    obtain ⟨m, c, hc, hq⟩ := offlineFilterDensity_shiftedAnalysisOp_isGaussian y 1 (j + 1)
    rw [hq]; dsimp only [L_obs]; rw [obsLikelihoodPDF_id_mat1, ← vec1_ofLp_zero (y (j + 1))]
    exact integrable_log_gaussian_mul_gaussian m ((y (j + 1)).ofLp 0) hc zero_lt_one
  exact ⟨P_op, A_param, L_obs, p₀, y, 2, 0, 1, by norm_num, by norm_num,
    hexact, fun j _ ↦ hpred_pos 0 j, fun j _ ↦ hZ_pos 0 j, fun j _ ↦ hLP_int_all 0 j,
    fun j _ ↦ hL_post_int_all 0 j, hL_pos, hq_pos, fun j _ ↦ hpred_pos 1 j,
    fun j _ ↦ hZ_pos 1 j, hq_int, hq_one, hkl_int, hL_int, fun j _ ↦ hLP_int_all 1 j,
    fun j _ ↦ hL_post_int_all 1 j,
    evidenceCorrectedOfflineTotalObj_min_at_exact P_op A_param L_obs p₀ y volume 2 hexact
      (fun j _ ↦ hpred_pos 0 j) (fun j _ ↦ hZ_pos 0 j) (fun j _ ↦ hLP_int_all 0 j)
      (fun j _ ↦ hL_post_int_all 0 j) hL_pos hq_pos (fun j _ ↦ hpred_pos 1 j)
      (fun j _ ↦ hZ_pos 1 j) hq_int hq_one hkl_int hL_int (fun j _ ↦ hLP_int_all 1 j)
      (fun j _ ↦ hL_post_int_all 1 j)⟩

/-- **Non-Degenerate Witness for `varBayesDensityObj_eq_bayesPosteriorDensity_iff`**: all
hypotheses of the variational Bayes uniqueness characterization are jointly inhabited by
non-degenerate 1D Gaussian densities with $q \ne p_{\mathrm{post}}$. -/
theorem exists_witness_varBayesDensityObj_eq_bayesPosteriorDensity_iff :
    ∃ (p L q : Euc (Fin 1) → ℝ),
      q ≠ bayesPosteriorDensity p L volume ∧
      (∀ u, 0 < q u) ∧ (∀ u, 0 < p u) ∧ (∀ u, 0 < L u) ∧
      0 < bayesEvidence p L volume ∧ Integrable q volume ∧ (∫ u, q u = 1) ∧
      Integrable (fun u ↦ Real.log (q u / p u) * q u) volume ∧
      Integrable (fun u ↦ Real.log (L u) * q u) volume ∧
      Integrable (fun u ↦ L u * p u) volume ∧
      Integrable (fun u ↦ Real.log (L u) * bayesPosteriorDensity p L volume u) volume ∧
      (varBayesDensityObj p L q volume =
        varBayesDensityObj p L (bayesPosteriorDensity p L volume) volume ↔
          q =ᵐ[volume] bayesPosteriorDensity p L volume) := by
  obtain ⟨p, L, q, hq_ne, hq_pos, hp_pos, hL_pos, hZ, hq_int, hq_one, hkl_int, hL_int, hLP_int,
    hL_post_int, _⟩ := exists_witness_varBayesDensityObj_bayesPosteriorDensity_le
  exact ⟨p, L, q, hq_ne, hq_pos, hp_pos, hL_pos, hZ, hq_int, hq_one, hkl_int, hL_int, hLP_int,
    hL_post_int, varBayesDensityObj_eq_bayesPosteriorDensity_iff hq_pos hp_pos hL_pos hZ hq_int
      hq_one hkl_int hL_int hLP_int hL_post_int⟩

/-- **Non-Degenerate Witness for `offlineFilterDensity_eq_exact`**: the exact-recovery hypothesis
and conclusion of `offlineFilterDensity_eq_exact` are inhabited on the 1D linear-Gaussian filter
with `shiftedAnalysisOp` at $\theta^* = 0$. -/
theorem exists_witness_offlineFilterDensity_eq_exact :
    ∃ (A_param : ℝ → Euc (Fin 1) → (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (p₀ : Euc (Fin 1) → ℝ) (y : ℕ → Euc (Fin 1)) (θ_star : ℝ),
      (∀ obs_y p, A_param θ_star obs_y p = analysisOpDensity id (mat1 1) p obs_y) ∧
      ∀ j,
        offlineFilterDensity (predictionOpDensity id (mat1 1)) A_param p₀ y θ_star j =
          exactFilterPosterior id (mat1 1) id (mat1 1) p₀ y j := by
  refine ⟨shiftedAnalysisOp, multivariateGaussianPDFReal (vec1 0) (mat1 1),
    fun k ↦ if k = 2 then vec1 1 else vec1 0, 0,
    fun obs_y p ↦ shiftedAnalysisOp_zero obs_y p, fun j ↦ ?_⟩
  exact offlineFilterDensity_eq_exact id (mat1 1) id (mat1 1) shiftedAnalysisOp
    (multivariateGaussianPDFReal (vec1 0) (mat1 1)) (fun k ↦ if k = 2 then vec1 1 else vec1 0)
    (fun obs_y p ↦ shiftedAnalysisOp_zero obs_y p) j

/-- **Non-Degenerate Witness for `onlineFilterDensity_eq_exact`**: the exact-recovery hypothesis
and conclusion of `onlineFilterDensity_eq_exact` are inhabited on the 1D linear-Gaussian filter
with `shiftedAnalysisOp` at $\theta^*_j = 0$. -/
theorem exists_witness_onlineFilterDensity_eq_exact :
    ∃ (A_param : ℝ → Euc (Fin 1) → (Euc (Fin 1) → ℝ) → (Euc (Fin 1) → ℝ))
      (p₀ : Euc (Fin 1) → ℝ) (y : ℕ → Euc (Fin 1)) (θ_seq : ℕ → ℝ),
      (∀ j obs_y p, A_param (θ_seq (j + 1)) obs_y p = analysisOpDensity id (mat1 1) p obs_y) ∧
      ∀ j,
        onlineFilterDensity (predictionOpDensity id (mat1 1)) A_param p₀ y θ_seq j =
          exactFilterPosterior id (mat1 1) id (mat1 1) p₀ y j := by
  refine ⟨shiftedAnalysisOp, multivariateGaussianPDFReal (vec1 0) (mat1 1),
    fun k ↦ if k = 2 then vec1 1 else vec1 0, fun _ ↦ 0,
    fun _ obs_y p ↦ shiftedAnalysisOp_zero obs_y p, fun j ↦ ?_⟩
  exact onlineFilterDensity_eq_exact id (mat1 1) id (mat1 1) shiftedAnalysisOp
    (multivariateGaussianPDFReal (vec1 0) (mat1 1)) (fun k ↦ if k = 2 then vec1 1 else vec1 0)
    (fun _ obs_y p ↦ shiftedAnalysisOp_zero obs_y p) j

end VariationalHeadlineWitnesses

end Papers.arxiv_2406_18066
