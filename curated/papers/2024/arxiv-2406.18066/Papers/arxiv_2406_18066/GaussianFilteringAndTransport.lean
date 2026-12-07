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
public import Papers.arxiv_2406_18066.KalmanGainLearning
public import Papers.arxiv_2406_18066.VariationalFiltering

/-!
# Multivariable Linear-Gaussian Exact Filtering and 1D Helpers

Formalizes under standard Lean axioms the multivariable linear-Gaussian analytical bridge for
E. Bach, R. Baptista, E. Luk, and A. Stuart, *"Learning Optimal Filters Using Variational
Inference"* (`arXiv:2406.18066v1`):

1. **Multivariable Linear-Gaussian Exact Filtering and Stochastic Step Pushforwards**:
   completing-the-square identity, exact Gaussian Bayesian analysis and linear prediction, full
   Kalman filter induction matching `exactFilterForecast`/`exactFilterPosterior` to
   `ProbabilityTheory.predictedState`/`predictedCov` and
   `ProbabilityTheory.filteredState`/`filteredCov`, and product-measure pushforward realizations
   `map_stateStep_withDensity_prod_multivariateGaussian` and
   `map_obsStep_withDensity_prod_multivariateGaussian` connecting `stateStep` and `obsStep` to
   `predictionOpDensity`, `obsLikelihoodPDF`, and `analysisOpDensity`.
2. **One-Dimensional Specialization Helpers**: `vec1`, `mat1`, `gaussianKLDiv_mat1`,
   `id_eq_toEuclideanLin_one`, `integral_mul_multivariateGaussianPDFReal`, and
   `klDivDensity_multivariateGaussianPDFReal`.

## Source correspondence

* Section 1.2 (`\label{ssec:SU}`, Eqs. (1.1)–(1.5)) and Appendix A.2 in
  `ex_article.tex`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_18066

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Multivariable Linear-Gaussian Prediction, Analysis, and Exact Kalman Induction -/

section LinearGaussianExactFiltering

private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : Euc ι) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M x

private lemma quad_sub_expand {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (a b : ι → ℝ) :
    (a - b) ⬝ᵥ (M *ᵥ (a - b)) =
      a ⬝ᵥ (M *ᵥ a) - 2 * (b ⬝ᵥ (M *ᵥ a)) + b ⬝ᵥ (M *ᵥ b) := by
  have hsym : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    calc a ⬝ᵥ (M *ᵥ b) = (a ᵥ* M) ⬝ᵥ b := dotProduct_mulVec a M b
      _ = (Mᵀ *ᵥ a) ⬝ᵥ b := by rw [← mulVec_transpose]
      _ = b ⬝ᵥ (M *ᵥ a) := by rw [hM.eq, dotProduct_comm]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]; ring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Gaussian Completing-the-Square Identity**: for linear $A : \mathbb{R}^\iota \to
\mathbb{R}^\kappa$ and positive-definite $C, S \succ 0$,
$\|v - A u\|_S^2 + \|u - m\|_C^2 = \|u - m_{\mathrm{post}}(v)\|_{P_{\mathrm{post}}}^2 +
\|v - A m\|_{A C A^\top + S}^2$. -/
theorem covNormSq_completing_the_square (A : Matrix κ ι ℝ) (m : Euc ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (u : Euc ι) (v : Euc κ) :
    covNormSq S (v - A.toEuclideanLin u) + covNormSq C (u - m) =
      covNormSq (kalmanMeasUpdateCov A S C)
        (u - (m + (kalmanFilterGain A S C).toEuclideanLin (v - A.toEuclideanLin m))) +
      covNormSq (A * C * Aᵀ + S) (v - A.toEuclideanLin m) := by
  set K := kalmanFilterGain A S C; set P := kalmanMeasUpdateCov A S C; set S_inn := A * C * Aᵀ + S
  have hP : P.PosDef := posDef_kalmanMeasUpdateCov_of_posDef A hC hS
  have hS_inn : S_inn.PosDef := by
    simpa only [S_inn, kalmanInnovCov_def] using posDef_kalmanInnovCov A hC.posSemidef hS
  have hPinv : P⁻¹ = C⁻¹ + Aᵀ * S⁻¹ * A := inv_kalmanMeasUpdateCov_eq_precision A hC hS
  have hPinvK : P⁻¹ * K = Aᵀ * S⁻¹ := by
    rw [show K = P * Aᵀ * S⁻¹ from kalmanFilterGain_eq_mul_inv A hC.posSemidef hS,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), Matrix.one_mul]
  have hKSK : Kᵀ * (P⁻¹ * K) + S_inn⁻¹ = S⁻¹ := by
    have hKT : Kᵀ = S_inn⁻¹ * A * C := by
      rw [show K = C * Aᵀ * S_inn⁻¹ by simp only [K, S_inn, kalmanFilterGain_def],
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hS_inn.inv.isHermitian.isSymm.eq, hC.isHermitian.isSymm.eq, Matrix.mul_assoc]
    calc Kᵀ * (P⁻¹ * K) + S_inn⁻¹
        = (S_inn⁻¹ * A * C) * (Aᵀ * S⁻¹) + S_inn⁻¹ * (S * S⁻¹) := by
            rw [hKT, hPinvK, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
              Matrix.mul_one]
      _ = S_inn⁻¹ * S_inn * S⁻¹ := by
            simp only [S_inn, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = S⁻¹ := by
            rw [Matrix.nonsing_inv_mul S_inn (isUnit_iff_ne_zero.mpr hS_inn.det_pos.ne'),
              Matrix.one_mul]
  set x : ι → ℝ := (u - m).ofLp; set r : κ → ℝ := (v - A.toEuclideanLin m).ofLp
  have hvu : (v - A.toEuclideanLin u).ofLp = r - A *ᵥ x := by
    rw [show v - A.toEuclideanLin u = (v - A.toEuclideanLin m) - A.toEuclideanLin (u - m) by
      rw [map_sub]; abel, WithLp.ofLp_sub, ofLp_toEuclideanLin]
  have hup : (u - (m + K.toEuclideanLin (v - A.toEuclideanLin m))).ofLp = x - K *ᵥ r := by
    rw [show u - (m + K.toEuclideanLin (v - A.toEuclideanLin m)) =
      (u - m) - K.toEuclideanLin (v - A.toEuclideanLin m) by abel,
      WithLp.ofLp_sub, ofLp_toEuclideanLin]
  rw [covNormSq_apply, covNormSq_apply, covNormSq_apply, covNormSq_apply,
    inner_toEuclideanLin_eq_dotProduct_mulVec, inner_toEuclideanLin_eq_dotProduct_mulVec,
    inner_toEuclideanLin_eq_dotProduct_mulVec, inner_toEuclideanLin_eq_dotProduct_mulVec,
    hvu, hup, quad_sub_expand S⁻¹ hS.inv.isHermitian.isSymm r (A *ᵥ x),
    quad_sub_expand P⁻¹ hP.inv.isHermitian.isSymm x (K *ᵥ r)]
  have h1 : x ⬝ᵥ (P⁻¹ *ᵥ x) = x ⬝ᵥ (C⁻¹ *ᵥ x) + (A *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (A *ᵥ x)) := by
    rw [hPinv, Matrix.add_mulVec, dotProduct_add]; congr 1
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : (K *ᵥ r) ⬝ᵥ (P⁻¹ *ᵥ x) = (A *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ r) := by
    calc (K *ᵥ r) ⬝ᵥ (P⁻¹ *ᵥ x) = (P⁻¹ᵀ *ᵥ (K *ᵥ r)) ⬝ᵥ x := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = x ⬝ᵥ ((P⁻¹ * K) *ᵥ r) := by
            rw [hP.inv.isHermitian.isSymm.eq, mulVec_mulVec, dotProduct_comm]
      _ = (A *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ r) := by
            rw [hPinvK, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h3 : (K *ᵥ r) ⬝ᵥ (P⁻¹ *ᵥ (K *ᵥ r)) + r ⬝ᵥ (S_inn⁻¹ *ᵥ r) = r ⬝ᵥ (S⁻¹ *ᵥ r) := by
    have hq : (K *ᵥ r) ⬝ᵥ (P⁻¹ *ᵥ (K *ᵥ r)) = r ⬝ᵥ ((Kᵀ * (P⁻¹ * K)) *ᵥ r) := by
      calc (K *ᵥ r) ⬝ᵥ (P⁻¹ *ᵥ (K *ᵥ r))
          = (r ᵥ* Kᵀ) ⬝ᵥ ((P⁻¹ * K) *ᵥ r) := by rw [vecMul_transpose, mulVec_mulVec]
        _ = r ⬝ᵥ ((Kᵀ * (P⁻¹ * K)) *ᵥ r) := by rw [← dotProduct_mulVec, mulVec_mulVec]
    rw [hq, ← dotProduct_add, ← Matrix.add_mulVec, hKSK]
  linarith

private lemma unnormAnalysisDensity_gaussian_eq (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosDef) (mHat : Euc ι) {CHat : Matrix ι ι ℝ} (hC : CHat.PosDef)
    (y : Euc κ) (u : Euc ι) :
    unnormAnalysisDensity H.toEuclideanLin Γ (multivariateGaussianPDFReal mHat CHat) y u =
      (CHat.det ^ (-(1 : ℝ) / 2) / (kalmanMeasUpdateCov H Γ CHat).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(2⁻¹ * covNormSq (H * CHat * Hᵀ + Γ) (y - H.toEuclideanLin mHat)))) *
        multivariateGaussianPDFReal
          (mHat + (kalmanFilterGain H Γ CHat).toEuclideanLin (y - H.toEuclideanLin mHat))
          (kalmanMeasUpdateCov H Γ CHat) u := by
  have hP := posDef_kalmanMeasUpdateCov_of_posDef H hC hΓ
  have hPdet : (kalmanMeasUpdateCov H Γ CHat).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hP.det_pos _).ne'
  have hsq := covNormSq_completing_the_square H mHat hC hΓ u y
  rw [unnormAnalysisDensity_apply, unnormObsLikelihood_apply,
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
  have hexp :
      Real.exp (-(2⁻¹ * covNormSq Γ (y - H.toEuclideanLin u))) *
        Real.exp (-⟪u - mHat, CHat⁻¹.toEuclideanLin (u - mHat)⟫ / 2) =
      Real.exp (-(2⁻¹ * covNormSq (H * CHat * Hᵀ + Γ) (y - H.toEuclideanLin mHat))) *
        Real.exp (-⟪u - (mHat + (kalmanFilterGain H Γ CHat).toEuclideanLin
          (y - H.toEuclideanLin mHat)),
          (kalmanMeasUpdateCov H Γ CHat)⁻¹.toEuclideanLin
            (u - (mHat + (kalmanFilterGain H Γ CHat).toEuclideanLin
              (y - H.toEuclideanLin mHat)))⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    simp only [← covNormSq_apply] at hsq ⊢; linarith
  calc Real.exp (-(2⁻¹ * covNormSq Γ (y - H.toEuclideanLin u))) *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * CHat.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪u - mHat, CHat⁻¹.toEuclideanLin (u - mHat)⟫ / 2))
      = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (CHat.det ^ (-(1 : ℝ) / 2) / (kalmanMeasUpdateCov H Γ CHat).det ^ (-(1 : ℝ) / 2) *
            (kalmanMeasUpdateCov H Γ CHat).det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(2⁻¹ * covNormSq Γ (y - H.toEuclideanLin u))) *
            Real.exp (-⟪u - mHat, CHat⁻¹.toEuclideanLin (u - mHat)⟫ / 2)) := by
          rw [div_mul_cancel₀ _ hPdet]; ring
    _ = _ := by rw [hexp]; ring

/-- Strict positivity of `analysisEvidence` for linear-Gaussian observations and Gaussian prior. -/
theorem analysisEvidence_multivariateGaussianPDFReal_pos (H : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (mHat : Euc ι) {CHat : Matrix ι ι ℝ} (hC : CHat.PosDef)
    (y : Euc κ) :
    0 < analysisEvidence H.toEuclideanLin Γ (multivariateGaussianPDFReal mHat CHat) y := by
  have hP := posDef_kalmanMeasUpdateCov_of_posDef H hC hΓ
  rw [analysisEvidence_def, funext (unnormAnalysisDensity_gaussian_eq H hΓ mHat hC y),
    integral_const_mul, integral_multivariateGaussianPDFReal_eq_one _ hP, mul_one]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hC.det_pos _) (Real.rpow_pos_of_pos hP.det_pos _))
    (Real.exp_pos _)

/-- **Multivariable Gaussian Bayesian Analysis**: applying `analysisOpDensity` with linear
observation $H$ and $\Gamma \succ 0$ to $\mathcal{N}(\widehat{m}, \widehat{C})$ ($\widehat{C} \succ
0$) yields the exact Kalman measurement-update Gaussian density. -/
theorem analysisOpDensity_multivariateGaussianPDFReal (H : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (mHat : Euc ι) {CHat : Matrix ι ι ℝ} (hC : CHat.PosDef)
    (y : Euc κ) :
    analysisOpDensity H.toEuclideanLin Γ (multivariateGaussianPDFReal mHat CHat) y =
      multivariateGaussianPDFReal
        (mHat + (kalmanFilterGain H Γ CHat).toEuclideanLin (y - H.toEuclideanLin mHat))
        (kalmanMeasUpdateCov H Γ CHat) := by
  have hP := posDef_kalmanMeasUpdateCov_of_posDef H hC hΓ
  set c : ℝ :=
    CHat.det ^ (-(1 : ℝ) / 2) / (kalmanMeasUpdateCov H Γ CHat).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(2⁻¹ * covNormSq (H * CHat * Hᵀ + Γ) (y - H.toEuclideanLin mHat)))
  have hc_pos : 0 < c :=
    mul_pos (div_pos (Real.rpow_pos_of_pos hC.det_pos _) (Real.rpow_pos_of_pos hP.det_pos _))
      (Real.exp_pos _)
  have hevid :
      analysisEvidence H.toEuclideanLin Γ (multivariateGaussianPDFReal mHat CHat) y = c := by
    rw [analysisEvidence_def, funext (unnormAnalysisDensity_gaussian_eq H hΓ mHat hC y),
      integral_const_mul, integral_multivariateGaussianPDFReal_eq_one _ hP, mul_one]
  ext u
  rw [analysisOpDensity_apply, unnormAnalysisDensity_gaussian_eq H hΓ mHat hC y u, hevid,
    mul_div_cancel_left₀ _ hc_pos.ne']

/-- **Multivariable Gaussian Prediction**: applying `predictionOpDensity` with dynamics matrix $A$
and $S \succ 0$ to $\mathcal{N}(m, C)$ ($C \succ 0$) yields $\mathcal{N}(A m, A C A^\top + S)$. -/
theorem predictionOpDensity_multivariateGaussianPDFReal (A : Matrix ι ι ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : Euc ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    predictionOpDensity A.toEuclideanLin S (multivariateGaussianPDFReal m C) =
      multivariateGaussianPDFReal (A.toEuclideanLin m) (A * C * Aᵀ + S) := by
  set P := kalmanMeasUpdateCov A S C; set S_pred := A * C * Aᵀ + S
  have hP : P.PosDef := posDef_kalmanMeasUpdateCov_of_posDef A hC hS
  have hS_pred : S_pred.PosDef := by
    simpa only [S_pred, kalmanInnovCov_def] using posDef_kalmanInnovCov A hC.posSemidef hS
  set c : ℝ :=
    (S.det ^ (-(1 : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)) /
      (S_pred.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2))
  have hden : S_pred.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hS_pred.det_pos _) (Real.rpow_pos_of_pos hP.det_pos _)).ne'
  have hfactor : ∀ v u : Euc ι,
      gaussianTransitionKernelDensity A.toEuclideanLin S u v * multivariateGaussianPDFReal m C u =
        (c * multivariateGaussianPDFReal (A.toEuclideanLin m) S_pred v) *
          multivariateGaussianPDFReal
            (m + (kalmanFilterGain A S C).toEuclideanLin (v - A.toEuclideanLin m)) P u := by
    intro v u
    have hsq := covNormSq_completing_the_square A m hC hS u v
    rw [gaussianTransitionKernelDensity_apply, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def]; dsimp only
    have hexp :
        Real.exp (-⟪v - A.toEuclideanLin u, S⁻¹.toEuclideanLin (v - A.toEuclideanLin u)⟫ / 2) *
          Real.exp (-⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ / 2) =
        Real.exp (-⟪v - A.toEuclideanLin m,
            S_pred⁻¹.toEuclideanLin (v - A.toEuclideanLin m)⟫ / 2) *
          Real.exp (-⟪u - (m + (kalmanFilterGain A S C).toEuclideanLin (v - A.toEuclideanLin m)),
            P⁻¹.toEuclideanLin
              (u - (m + (kalmanFilterGain A S C).toEuclideanLin (v -
                A.toEuclideanLin m)))⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      simp only [← covNormSq_apply] at hsq ⊢; linarith
    calc ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪v - A.toEuclideanLin u,
              S⁻¹.toEuclideanLin (v - A.toEuclideanLin u)⟫ / 2)) *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ / 2))
        = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            (c * (S_pred.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2))) *
            (Real.exp (-⟪v - A.toEuclideanLin u,
                S⁻¹.toEuclideanLin (v - A.toEuclideanLin u)⟫ / 2) *
              Real.exp (-⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ / 2)) := by
            dsimp only [c]; rw [div_mul_cancel₀ _ hden]; ring
      _ = _ := by rw [hexp]; ring
  have hprop : ∀ v : Euc ι,
      predictionOpDensity A.toEuclideanLin S (multivariateGaussianPDFReal m C) v =
        c * multivariateGaussianPDFReal (A.toEuclideanLin m) S_pred v := fun v ↦ by
    rw [predictionOpDensity_apply, funext (hfactor v), integral_const_mul,
      integral_multivariateGaussianPDFReal_eq_one _ hP, mul_one]
  have hc_one : c = 1 := by
    have h1 := integral_predictionOpDensity_eq_one
      (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).measurable hS
      (measurable_multivariateGaussianPDFReal m C) (multivariateGaussianPDFReal_nonneg m C)
      (integrable_multivariateGaussianPDFReal m hC)
      (integral_multivariateGaussianPDFReal_eq_one m hC)
    rwa [funext hprop, integral_const_mul,
      integral_multivariateGaussianPDFReal_eq_one _ hS_pred, mul_one] at h1
  ext v; rw [hprop v, hc_one, one_mul]

/-- Positive definiteness of the time-invariant Kalman filtered covariance when
$C_0, S, \Gamma \succ 0$. -/
theorem posDef_filteredCov_timeInvariant (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (j : ℕ) :
    (filteredCov C₀ (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S)
      (fun _ ↦ H) (fun _ ↦ Γ) j).PosDef := by
  induction j with
  | zero => simpa using hC₀
  | succ k ih =>
    rw [filteredCov_succ, predictedCov_apply, kalmanTimeUpdateCov_def, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one]
    exact posDef_kalmanMeasUpdateCov_of_posDef H
      (by simpa only [kalmanInnovCov_def] using posDef_kalmanInnovCov A ih.posSemidef hS) hΓ

/-- **Exact Linear-Gaussian Filtering Induction (Posterior)**: for time-invariant linear-Gaussian
dynamics $(A, S, H, \Gamma)$ with $C_0, S, \Gamma \succ 0$, `exactFilterPosterior` at step $j$
equals the Gaussian density parameterized by `ProbabilityTheory.filteredState` and
`ProbabilityTheory.filteredCov` (aligned via $z_k = y_{k+1}$). -/
theorem exactFilterPosterior_linearGaussian_eq (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (m₀ : Euc ι) {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (y : ℕ → Euc κ) (j : ℕ) :
    exactFilterPosterior A.toEuclideanLin S H.toEuclideanLin Γ
        (multivariateGaussianPDFReal m₀ C₀) y j =
      multivariateGaussianPDFReal
        (WithLp.toLp 2 (filteredState m₀.ofLp C₀ (fun _ ↦ A) (fun _ ↦ (0 : Matrix ι ι ℝ))
          (fun _ ↦ (0 : ι → ℝ)) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S) (fun _ ↦ H) (fun _ ↦ Γ)
          (fun k ↦ (y (k + 1)).ofLp) j))
        (filteredCov C₀ (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S)
          (fun _ ↦ H) (fun _ ↦ Γ) j) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hCk := posDef_filteredCov_timeInvariant A hS H hΓ hC₀ k
    have hpred_cov :
        A * filteredCov C₀ (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S)
          (fun _ ↦ H) (fun _ ↦ Γ) k * Aᵀ + S =
        predictedCov C₀ (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S)
          (fun _ ↦ H) (fun _ ↦ Γ) k := by
      rw [predictedCov_apply, kalmanTimeUpdateCov_def, Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one]
    have hpred_pd : (predictedCov C₀ (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S)
        (fun _ ↦ H) (fun _ ↦ Γ) k).PosDef := by
      rw [← hpred_cov]
      simpa only [kalmanInnovCov_def] using posDef_kalmanInnovCov A hCk.posSemidef hS
    rw [exactFilterPosterior_succ, ih,
      predictionOpDensity_multivariateGaussianPDFReal A hS _ hCk, hpred_cov,
      analysisOpDensity_multivariateGaussianPDFReal H hΓ _ hpred_pd (y (k + 1))]
    congr 1; apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_add, ofLp_toEuclideanLin, ofLp_toEuclideanLin, WithLp.ofLp_sub,
      ofLp_toEuclideanLin, ofLp_toEuclideanLin, WithLp.ofLp_toLp, filteredState_succ,
      predictedState_apply, seqInnovation_apply, predictedState_apply, seqKalmanGain_def,
      Matrix.zero_mulVec, add_zero]

/-- **Exact Linear-Gaussian Filtering Induction (Forecast)**: at every step $j \in \mathbb{N}$,
`exactFilterForecast` equals the Gaussian density parameterized by
`ProbabilityTheory.predictedState` and `ProbabilityTheory.predictedCov`. -/
theorem exactFilterForecast_linearGaussian_eq (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (m₀ : Euc ι) {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (y : ℕ → Euc κ) (j : ℕ) :
    exactFilterForecast A.toEuclideanLin S H.toEuclideanLin Γ
        (multivariateGaussianPDFReal m₀ C₀) y j =
      multivariateGaussianPDFReal
        (WithLp.toLp 2 (predictedState m₀.ofLp C₀ (fun _ ↦ A) (fun _ ↦ (0 : Matrix ι ι ℝ))
          (fun _ ↦ (0 : ι → ℝ)) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S) (fun _ ↦ H) (fun _ ↦ Γ)
          (fun k ↦ (y (k + 1)).ofLp) j))
        (predictedCov C₀ (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ S)
          (fun _ ↦ H) (fun _ ↦ Γ) j) := by
  have hCj := posDef_filteredCov_timeInvariant A hS H hΓ hC₀ j
  rw [exactFilterForecast_def, exactFilterPosterior_linearGaussian_eq A hS H hΓ m₀ hC₀ y j,
    predictionOpDensity_multivariateGaussianPDFReal A hS _ hCj]
  congr 1
  · apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin, WithLp.ofLp_toLp, predictedState_apply, Matrix.zero_mulVec, add_zero]
  · rw [predictedCov_apply, kalmanTimeUpdateCov_def, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one]

end LinearGaussianExactFiltering

section StateAndObservationPushforward

private lemma map_add_left_multivariateGaussian_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Euc ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multivariateGaussian 0 S).map (fun ξ ↦ m + ξ) = multivariateGaussian m S := by
  rw [multivariateGaussian_eq_withDensity hS 0, multivariateGaussian_eq_withDensity hS m]
  ext A hA
  rw [Measure.map_apply (measurable_const_add m) hA,
    withDensity_apply _ ((measurable_const_add m) hA), withDensity_apply _ hA,
    ← lintegral_indicator ((measurable_const_add m) hA), ← lintegral_indicator hA]
  have hfn :
      (fun ξ : Euc ι ↦ ((fun x ↦ m + x) ⁻¹' A).indicator (multivariateGaussianPDF 0 S) ξ) =
        fun ξ ↦ A.indicator (multivariateGaussianPDF m S) (m + ξ) := by
    ext ξ
    by_cases hmem : m + ξ ∈ A <;>
      simp [hmem, multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  rw [hfn, lintegral_add_left_eq_self (fun v ↦ A.indicator (multivariateGaussianPDF m S) v) m]

theorem measurable_gaussianTransitionKernelDensity_prod
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : Euc ι → Euc ι} (hΨ : Measurable Ψ) (S : Matrix ι ι ℝ) :
    Measurable (fun x : Euc ι × Euc ι ↦ gaussianTransitionKernelDensity Ψ S x.1 x.2) := by
  have hdiff : Measurable (fun x : Euc ι × Euc ι ↦ x.2 - Ψ x.1) :=
    measurable_snd.sub (hΨ.comp measurable_fst)
  have hlin : Continuous (S⁻¹.toEuclideanLin : Euc ι → Euc ι) :=
    LinearMap.continuous_of_finiteDimensional S⁻¹.toEuclideanLin
  have hquad : Measurable (fun x : Euc ι × Euc ι ↦
      ⟪x.2 - Ψ x.1, S⁻¹.toEuclideanLin (x.2 - Ψ x.1)⟫) :=
    continuous_inner.measurable.comp (hdiff.prodMk (hlin.measurable.comp hdiff))
  have hfun : (fun x : Euc ι × Euc ι ↦ gaussianTransitionKernelDensity Ψ S x.1 x.2) =
      fun x ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x.2 - Ψ x.1, S⁻¹.toEuclideanLin (x.2 - Ψ x.1)⟫ / 2) :=
    funext fun x ↦ by rw [gaussianTransitionKernelDensity_apply, multivariateGaussianPDFReal_def]
  rw [hfun]
  exact measurable_const.mul (Real.measurable_exp.comp (hquad.neg.div_const 2))

private lemma measurable_obsLikelihoodPDF_prod
    {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : Euc ι → Euc κ} (h_meas : Measurable h) (Γ : Matrix κ κ ℝ) :
    Measurable (fun z : Euc ι × Euc κ ↦ obsLikelihoodPDF h Γ z.2 z.1) := by
  have hdiff : Measurable (fun z : Euc ι × Euc κ ↦ z.2 - h z.1) :=
    measurable_snd.sub (h_meas.comp measurable_fst)
  have hlin : Continuous (Γ⁻¹.toEuclideanLin : Euc κ → Euc κ) :=
    LinearMap.continuous_of_finiteDimensional Γ⁻¹.toEuclideanLin
  have hquad : Measurable (fun z : Euc ι × Euc κ ↦
      ⟪z.2 - h z.1, Γ⁻¹.toEuclideanLin (z.2 - h z.1)⟫) :=
    continuous_inner.measurable.comp (hdiff.prodMk (hlin.measurable.comp hdiff))
  have hfun : (fun z : Euc ι × Euc κ ↦ obsLikelihoodPDF h Γ z.2 z.1) =
      fun z ↦ (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪z.2 - h z.1, Γ⁻¹.toEuclideanLin (z.2 - h z.1)⟫ / 2) :=
    funext fun z ↦ by rw [obsLikelihoodPDF_apply, multivariateGaussianPDFReal_def]
  rw [hfun]
  exact measurable_const.mul (Real.measurable_exp.comp (hquad.neg.div_const 2))

theorem integrable_gaussianTransitionKernelDensity_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : Euc ι → Euc ι} (hΨ : Measurable Ψ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {p : Euc ι → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) (v : Euc ι) :
    Integrable (fun u ↦ gaussianTransitionKernelDensity Ψ S u v * p u) volume := by
  have hK_meas : Measurable (fun u ↦ gaussianTransitionKernelDensity Ψ S u v) :=
    (measurable_gaussianTransitionKernelDensity_prod hΨ S).comp
      (measurable_id.prodMk measurable_const)
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  refine (hp_int.const_mul C).mono' (hK_meas.aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
    (.of_forall fun u ↦ ?_)
  have hK_nonneg : 0 ≤ gaussianTransitionKernelDensity Ψ S u v :=
    gaussianTransitionKernelDensity_nonneg Ψ S u v
  have hK_le : gaussianTransitionKernelDensity Ψ S u v ≤ C := by
    rw [gaussianTransitionKernelDensity_eq_mul_unnormTransitionKernel, unnormTransitionKernel_apply]
    have hexp : Real.exp (-(2⁻¹ * covNormSq S (v - Ψ u))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (by positivity) (covNormSq_nonneg hS _)))
    exact mul_le_of_le_one_right hC_nonneg hexp
  rw [Real.norm_of_nonneg (mul_nonneg hK_nonneg (hp_nonneg u))]
  exact mul_le_mul_of_nonneg_right hK_le (hp_nonneg u)

/-- **State-Step Pushforward Realization of the Linear Prediction Operator** (Section 1.2,
Eqs. (1.1), (1.4)): pushing the product of a prior density measure $p(u)\,du$ and centered
Gaussian process noise $\mathcal{N}(0, S)$ forward through `Function.uncurry (stateStep Ψ)` yields
the Lebesgue measure with density `predictionOpDensity Ψ S p`. -/
theorem map_stateStep_withDensity_prod_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : Euc ι → Euc ι} (hΨ : Measurable Ψ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {p : Euc ι → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p volume) :
    ((volume.withDensity fun u ↦ ENNReal.ofReal (p u)).prod (multivariateGaussian 0 S)).map
        (Function.uncurry (stateStep Ψ)) =
      volume.withDensity fun v ↦ ENNReal.ofReal (predictionOpDensity Ψ S p v) := by
  have hf_eq : Function.uncurry (stateStep Ψ) = fun x : Euc ι × Euc ι ↦ Ψ x.1 + x.2 :=
    funext fun x ↦ stateStep_apply Ψ x.1 x.2
  have hf_meas : Measurable (Function.uncurry (stateStep Ψ)) := by
    rw [hf_eq]; exact (hΨ.comp measurable_fst).add measurable_snd
  have hK_prod : Measurable (fun x : Euc ι × Euc ι ↦ gaussianTransitionKernelDensity Ψ S x.1 x.2) :=
    measurable_gaussianTransitionKernelDensity_prod hΨ S
  ext A hA
  rw [Measure.map_apply hf_meas hA, Measure.prod_apply (hf_meas hA)]
  have hslice : ∀ u : Euc ι,
      (multivariateGaussian 0 S) (Prod.mk u ⁻¹' (Function.uncurry (stateStep Ψ) ⁻¹' A)) =
        ∫⁻ v, A.indicator (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v)) v :=
    fun u ↦ by
      have hpre : Prod.mk u ⁻¹' (Function.uncurry (stateStep Ψ) ⁻¹' A) =
          (fun ξ ↦ Ψ u + ξ) ⁻¹' A := by
        ext ξ; simp only [Set.mem_preimage, Function.uncurry_apply_pair, stateStep_apply]
      rw [hpre, ← Measure.map_apply (measurable_const_add (Ψ u)) hA,
        map_add_left_multivariateGaussian_zero (Ψ u) hS,
        multivariateGaussian_eq_withDensity hS (Ψ u),
        withDensity_apply _ hA, ← lintegral_indicator hA, multivariateGaussianPDF_def]
      simp_rw [gaussianTransitionKernelDensity_apply]
  simp_rw [hslice]
  have h_inner_meas : Measurable (fun u : Euc ι ↦
      ∫⁻ v, A.indicator (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v)) v) := by
    have hjoint : Measurable (fun x : Euc ι × Euc ι ↦
        (Prod.snd ⁻¹' A).indicator
          (fun z : Euc ι × Euc ι ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S z.1 z.2))
          x) :=
      hK_prod.ennreal_ofReal.indicator (measurable_snd hA)
    simpa only [Set.indicator, Set.mem_preimage] using hjoint.lintegral_prod_right
  rw [lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal h_inner_meas]
  have hmul_u : ∀ u : Euc ι,
      ENNReal.ofReal (p u) *
          (∫⁻ v, A.indicator
            (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v)) v) =
        ∫⁻ v, A.indicator
          (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v * p u)) v :=
    fun u ↦ by
      have hmv : Measurable (fun v : Euc ι ↦
          A.indicator (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v)) v) :=
        ((hK_prod.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).indicator hA
      rw [← lintegral_const_mul _ hmv]
      refine lintegral_congr_ae (.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ A
      · simp only [Set.indicator_of_mem hv]
        rw [← ENNReal.ofReal_mul (hp_nonneg u), mul_comm]
      · dsimp only
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae (.of_forall hmul_u)]
  let F : Euc ι → Euc ι → ℝ≥0∞ := fun u v ↦
    A.indicator (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v * p u)) v
  have hF_meas : Measurable (Function.uncurry F) := by
    have hEq : Function.uncurry F =
        (Prod.snd ⁻¹' A).indicator
          (fun z : Euc ι × Euc ι ↦
            ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S z.1 z.2 * p z.1)) := by
      ext ⟨u, v⟩
      by_cases hv : v ∈ A <;> simp [F, hv]
    rw [hEq]
    exact (hK_prod.mul (hp_meas.comp measurable_fst)).ennreal_ofReal.indicator (measurable_snd hA)
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  have hv_pull : ∀ v : Euc ι,
      (∫⁻ u, A.indicator
          (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v * p u)) v) =
        A.indicator (fun v ↦ ENNReal.ofReal (predictionOpDensity Ψ S p v)) v := fun v ↦ by
    by_cases hv : v ∈ A
    · simp only [Set.indicator_of_mem hv, predictionOpDensity_apply]
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrable_gaussianTransitionKernelDensity_mul hΨ hS hp_nonneg hp_int v)
        (.of_forall fun u ↦
          mul_nonneg (gaussianTransitionKernelDensity_nonneg Ψ S u v) (hp_nonneg u))).symm
    · simp [hv]
  rw [lintegral_congr_ae (.of_forall hv_pull)]
  rw [lintegral_indicator hA, ← withDensity_apply _ hA]

/-- **Observation-Step Joint Pushforward Realization of the Observation Likelihood** (Section 1.2,
Eqs. (1.2), (1.5)): pushing the product of a forecast density measure $p(u)\,du$ and centered
Gaussian observation noise $\mathcal{N}(0, \Gamma)$ forward through $(u, \eta) \mapsto
(u, \mathrm{obsStep}\;h\;u\;\eta)$ yields the joint measure on $\mathbb{R}^\iota \times
\mathbb{R}^\kappa$ with Lebesgue product density `obsLikelihoodPDF h Γ y u * p u` (whose
normalization over $u$ is `analysisOpDensity h Γ p y u` via
`analysisOpDensity_eq_of_obsLikelihoodPDF`). -/
theorem map_obsStep_withDensity_prod_multivariateGaussian
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {h : Euc ι → Euc κ} (h_meas : Measurable h) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {p : Euc ι → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ u, 0 ≤ p u) :
    ((volume.withDensity fun u ↦ ENNReal.ofReal (p u)).prod (multivariateGaussian 0 Γ)).map
        (fun x : Euc ι × Euc κ ↦ (x.1, obsStep h x.1 x.2)) =
      (volume.prod volume).withDensity
        fun z : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ z.2 z.1 * p z.1) := by
  have hg_eq : (fun x : Euc ι × Euc κ ↦ (x.1, obsStep h x.1 x.2)) =
      fun x : Euc ι × Euc κ ↦ (x.1, h x.1 + x.2) :=
    funext fun x ↦ Prod.ext rfl (obsStep_apply h x.1 x.2)
  have hg_meas : Measurable (fun x : Euc ι × Euc κ ↦ (x.1, obsStep h x.1 x.2)) := by
    rw [hg_eq]; exact measurable_fst.prodMk ((h_meas.comp measurable_fst).add measurable_snd)
  have hL_prod : Measurable (fun z : Euc ι × Euc κ ↦ obsLikelihoodPDF h Γ z.2 z.1) :=
    measurable_obsLikelihoodPDF_prod h_meas Γ
  ext A hA
  rw [Measure.map_apply hg_meas hA, Measure.prod_apply (hg_meas hA)]
  have hslice : ∀ u : Euc ι,
      (multivariateGaussian 0 Γ)
          (Prod.mk u ⁻¹' ((fun x : Euc ι × Euc κ ↦ (x.1, obsStep h x.1 x.2)) ⁻¹' A)) =
        ∫⁻ y, A.indicator
          (fun z : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ z.2 z.1)) (u, y) :=
    fun u ↦ by
      have hAu : MeasurableSet (Prod.mk u ⁻¹' A) := (measurable_const.prodMk measurable_id) hA
      have hpre : Prod.mk u ⁻¹' ((fun x : Euc ι × Euc κ ↦ (x.1, obsStep h x.1 x.2)) ⁻¹' A) =
          (fun η ↦ h u + η) ⁻¹' (Prod.mk u ⁻¹' A) := by
        ext η; simp only [Set.mem_preimage, obsStep_apply]
      rw [hpre, ← Measure.map_apply (measurable_const_add (h u)) hAu,
        map_add_left_multivariateGaussian_zero (h u) hΓ,
        multivariateGaussian_eq_withDensity hΓ (h u),
        withDensity_apply _ hAu, ← lintegral_indicator hAu]
      refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : (u, y) ∈ A
      · have hy' : y ∈ Prod.mk u ⁻¹' A := hy
        simp [hy, hy', multivariateGaussianPDF_def, obsLikelihoodPDF_apply]
      · have hy' : y ∉ Prod.mk u ⁻¹' A := hy
        simp [hy, hy']
  simp_rw [hslice]
  have h_inner_meas : Measurable (fun u : Euc ι ↦
      ∫⁻ y, A.indicator
        (fun z : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ z.2 z.1)) (u, y)) := by
    have hjoint : Measurable (fun z : Euc ι × Euc κ ↦
        A.indicator
          (fun w : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ w.2 w.1)) z) :=
      hL_prod.ennreal_ofReal.indicator hA
    simpa only [Set.indicator] using hjoint.lintegral_prod_right
  rw [lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal h_inner_meas]
  have hmul_u : ∀ u : Euc ι,
      ENNReal.ofReal (p u) *
          (∫⁻ y, A.indicator
            (fun z : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ z.2 z.1)) (u, y)) =
        ∫⁻ y, A.indicator
          (fun z : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ z.2 z.1 * p z.1))
          (u, y) :=
    fun u ↦ by
      have hmy : Measurable (fun y : Euc κ ↦
          A.indicator
            (fun z : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ z.2 z.1)) (u, y)) :=
        (hL_prod.ennreal_ofReal.indicator hA).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hmy]
      refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : (u, y) ∈ A
      · simp only [Set.indicator_of_mem hy]
        rw [← ENNReal.ofReal_mul (hp_nonneg u), mul_comm]
      · dsimp only
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae (.of_forall hmul_u)]
  have hG_meas : Measurable (fun z : Euc ι × Euc κ ↦
      A.indicator
        (fun z : Euc ι × Euc κ ↦ ENNReal.ofReal (obsLikelihoodPDF h Γ z.2 z.1 * p z.1)) z) :=
    (hL_prod.mul (hp_meas.comp measurable_fst)).ennreal_ofReal.indicator hA
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_prod _ hG_meas.aemeasurable]

end StateAndObservationPushforward

/-! ### 2. One-Dimensional Specialization Helpers -/

section OneDimHelpers

/-- One-dimensional vector `x` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def vec1 (x : ℝ) : Euc (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
/-- Definitional unfolding of `vec1`. -/
theorem vec1_def (x : ℝ) : vec1 x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by rfl
/-- Coordinate evaluation of `vec1 x`. -/
@[simp, grind =] theorem vec1_apply (x : ℝ) (i : Fin 1) : (vec1 x).ofLp i = x := by rfl
/-- Addition `vec1 x + vec1 y = vec1 (x + y)`. -/
@[simp, grind =] theorem vec1_add (x y : ℝ) : vec1 x + vec1 y = vec1 (x + y) := by rfl
/-- Difference `vec1 x - vec1 y = vec1 (x - y)`. -/
@[simp, grind =] theorem vec1_sub (x y : ℝ) : vec1 x - vec1 y = vec1 (x - y) := by rfl
/-- Scalar multiple `a • vec1 x = vec1 (a * x)`. -/
@[simp, grind =] theorem vec1_smul (a x : ℝ) : a • vec1 x = vec1 (a * x) := by rfl
/-- Zero vector in `EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =] theorem vec1_zero : vec1 0 = 0 := by rfl
/-- Reconstructing a 1D Euclidean vector from its unique coordinate. -/
@[simp, grind =] theorem vec1_ofLp_zero (x : Euc (Fin 1)) : vec1 (x.ofLp 0) = x := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i; rfl

/-- One-by-one matrix with entry `c` on `Fin 1`. -/
@[expose] def mat1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ c)
/-- Definitional unfolding of `mat1`. -/
theorem mat1_def (c : ℝ) : mat1 c = Matrix.of (fun _ _ : Fin 1 ↦ c) := by rfl
/-- Entry evaluation of `mat1 c`. -/
@[simp, grind =] theorem mat1_apply (c : ℝ) (i j : Fin 1) : mat1 c i j = c := by rfl
/-- Identity $1 \times 1$ matrix `mat1 1 = 1`. -/
@[simp, grind =] theorem mat1_one : mat1 1 = 1 := by ext i j; fin_cases i; fin_cases j; rfl
/-- Sum `mat1 a + mat1 b = mat1 (a + b)`. -/
@[simp, grind =] theorem mat1_add (a b : ℝ) : mat1 a + mat1 b = mat1 (a + b) := by ext i j; rfl
/-- Difference `mat1 a - mat1 b = mat1 (a - b)`. -/
@[simp, grind =] theorem mat1_sub (a b : ℝ) : mat1 a - mat1 b = mat1 (a - b) := by ext i j; rfl
/-- Product `mat1 a * mat1 b = mat1 (a * b)`. -/
@[simp, grind =] theorem mat1_mul (a b : ℝ) : mat1 a * mat1 b = mat1 (a * b) := by
  ext i j; simp [Matrix.mul_apply, mat1]
/-- Transpose `(mat1 c)ᵀ = mat1 c`. -/
@[simp, grind =] theorem mat1_transpose (c : ℝ) : (mat1 c)ᵀ = mat1 c := by ext i j; rfl
/-- Determinant `(mat1 c).det = c`. -/
@[grind =] theorem det_mat1 (c : ℝ) : (mat1 c).det = c := by rw [Matrix.det_unique]; rfl
/-- Trace `(mat1 c).trace = c`. -/
@[simp, grind =] theorem trace_mat1 (c : ℝ) : (mat1 c).trace = c := by simp [Matrix.trace, mat1]
/-- Inverse `(mat1 c)⁻¹ = mat1 c⁻¹`. -/
@[grind =] theorem inv_mat1 (c : ℝ) : (mat1 c)⁻¹ = mat1 c⁻¹ := by
  by_cases hc : c = 0
  · subst hc; have h0 : mat1 0 = 0 := by ext; rfl
    simp [h0]
  · refine Matrix.inv_eq_right_inv ?_; rw [mat1_mul, mul_inv_cancel₀ hc, mat1_one]
/-- Positive definiteness of `mat1 c` for $c > 0$. -/
theorem posDef_mat1 {c : ℝ} (hc : 0 < c) : (mat1 c).PosDef := by
  rw [show mat1 c = Matrix.diagonal (fun _ : Fin 1 ↦ c) by ext i j; fin_cases i; fin_cases j; rfl]
  exact Matrix.PosDef.diagonal fun _ ↦ hc
/-- Action of `(mat1 c).toEuclideanLin` on `vec1 x`. -/
@[simp, grind =] theorem mat1_toEuclideanLin_vec1 (c x : ℝ) :
    (mat1 c).toEuclideanLin (vec1 x) = vec1 (c * x) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  rw [ofLp_toEuclideanLin]; simp [Matrix.mulVec, dotProduct]
/-- Covariance-weighted quadratic norm squared on `EuclideanSpace ℝ (Fin 1)`. -/
@[grind =] theorem covNormSq_mat1 (c x : ℝ) : covNormSq (mat1 c) (vec1 x) = c⁻¹ * x ^ 2 := by
  rw [covNormSq_apply, inner_toEuclideanLin_eq_dotProduct_mulVec, inv_mat1]
  simp [Matrix.mulVec, dotProduct, mat1]; ring
/-- Closed-form 1D Gaussian KL divergence. -/
theorem gaussianKLDiv_mat1 (m₁ c₁ m₂ c₂ : ℝ) :
    gaussianKLDiv (vec1 m₁) (mat1 c₁) (vec1 m₂) (mat1 c₂) =
      2⁻¹ * (Real.log (c₂ / c₁) - 1 + c₂⁻¹ * c₁ + c₂⁻¹ * (m₂ - m₁) ^ 2) := by
  rw [gaussianKLDiv_def, det_mat1, det_mat1, Fintype.card_fin, Nat.cast_one, inv_mat1,
    mat1_mul, trace_mat1, vec1_sub, covNormSq_mat1]

lemma id_eq_toEuclideanLin_one :
    (id : Euc (Fin 1) → Euc (Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin := by
  ext x i; rw [id_eq, ofLp_toEuclideanLin, Matrix.one_mulVec]

lemma integral_mul_multivariateGaussianPDFReal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Euc ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (f : Euc ι → ℝ) :
    ∫ u, f u * multivariateGaussianPDFReal m C u = ∫ u, f u ∂(multivariateGaussian m C) := by
  rw [multivariateGaussian_eq_withDensity hC m,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF m C)
      (.of_forall fun u ↦ by simp [multivariateGaussianPDF_def])]
  exact integral_congr_ae (.of_forall fun u ↦ by
    dsimp only; rw [multivariateGaussianPDF_def,
      ENNReal.toReal_ofReal (multivariateGaussianPDFReal_nonneg m C u), smul_eq_mul, mul_comm])

lemma klDivDensity_multivariateGaussianPDFReal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m₁ : Euc ι) {C₁ : Matrix ι ι ℝ} (hC₁ : C₁.PosDef)
    (m₂ : Euc ι) {C₂ : Matrix ι ι ℝ} (hC₂ : C₂.PosDef) :
    klDivDensity (multivariateGaussianPDFReal m₁ C₁) (multivariateGaussianPDFReal m₂ C₂) volume =
      gaussianKLDiv m₁ C₁ m₂ C₂ := by
  have hw1 : (volume.withDensity fun u ↦ ENNReal.ofReal (multivariateGaussianPDFReal m₁ C₁ u)) =
      multivariateGaussian m₁ C₁ := by
    rw [multivariateGaussian_eq_withDensity hC₁ m₁, multivariateGaussianPDF_def]
  have hw2 : (volume.withDensity fun u ↦ ENNReal.ofReal (multivariateGaussianPDFReal m₂ C₂ u)) =
      multivariateGaussian m₂ C₂ := by
    rw [multivariateGaussian_eq_withDensity hC₂ m₂, multivariateGaussianPDF_def]
  have _ : IsProbabilityMeasure
      (volume.withDensity fun u ↦ ENNReal.ofReal (multivariateGaussianPDFReal m₁ C₁ u)) := by
    rw [hw1]; infer_instance
  have _ : IsProbabilityMeasure
      (volume.withDensity fun u ↦ ENNReal.ofReal (multivariateGaussianPDFReal m₂ C₂ u)) := by
    rw [hw2]; infer_instance
  have hint_log : ∀ (m : Euc ι) {C : Matrix ι ι ℝ} (hC : C.PosDef),
      Integrable (fun u ↦ Real.log (multivariateGaussianPDFReal m C u))
        (multivariateGaussian m₁ C₁) := fun m C hC ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (fun u : Euc ι ↦ Real.log (multivariateGaussianPDFReal m C u)) =
        fun u ↦ -((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log C.det) -
          2⁻¹ * ⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ from funext fun u ↦ by
      rw [multivariateGaussianPDFReal_def]; dsimp only
      rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2pi _)
            (Real.rpow_pos_of_pos hC.det_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hC.det_pos _).ne',
        Real.log_rpow h2pi, Real.log_rpow hC.det_pos, Real.log_exp]; ring]
    exact (integrable_const _).sub
      ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
        (P := multivariateGaussian m₁ C₁) IsGaussian.memLp_two_id C⁻¹ m).const_mul _)
  have hint_ratio : Integrable (fun u ↦ Real.log (multivariateGaussianPDFReal m₁ C₁ u /
      multivariateGaussianPDFReal m₂ C₂ u)) (multivariateGaussian m₁ C₁) := by
    rw [show (fun u ↦ Real.log (multivariateGaussianPDFReal m₁ C₁ u /
        multivariateGaussianPDFReal m₂ C₂ u)) =
        fun u ↦ Real.log (multivariateGaussianPDFReal m₁ C₁ u) -
          Real.log (multivariateGaussianPDFReal m₂ C₂ u) from funext fun u ↦
      Real.log_div (multivariateGaussianPDFReal_pos hC₁.det_pos m₁ u).ne'
        (multivariateGaussianPDFReal_pos hC₂.det_pos m₂ u).ne']
    exact (hint_log m₁ hC₁).sub (hint_log m₂ hC₂)
  have hint_kl : Integrable (fun u ↦ Real.log (multivariateGaussianPDFReal m₁ C₁ u /
      multivariateGaussianPDFReal m₂ C₂ u) * multivariateGaussianPDFReal m₁ C₁ u) volume := by
    rw [multivariateGaussian_eq_withDensity hC₁ m₁,
      integrable_withDensity_iff (measurable_multivariateGaussianPDF m₁ C₁)
        (.of_forall fun u ↦ by simp [multivariateGaussianPDF_def])] at hint_ratio
    exact hint_ratio.congr (.of_forall fun u ↦ by
      dsimp only; rw [multivariateGaussianPDF_def,
        ENNReal.toReal_ofReal (multivariateGaussianPDFReal_nonneg m₁ C₁ u)])
  rw [← toReal_klDiv_withDensity_eq_klDivDensity (measurable_multivariateGaussianPDFReal m₁ C₁)
    (measurable_multivariateGaussianPDFReal m₂ C₂) (multivariateGaussianPDFReal_nonneg m₁ C₁)
    (multivariateGaussianPDFReal_pos hC₂.det_pos m₂) hint_kl,
    hw1, hw2, toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv m₁ hC₁ m₂ hC₂]

end OneDimHelpers

end Papers.arxiv_2406_18066
