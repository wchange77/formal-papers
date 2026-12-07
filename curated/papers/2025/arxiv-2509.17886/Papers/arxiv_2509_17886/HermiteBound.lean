module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2509_17886.HermiteModel

/-!
# Hermite--Gaussian Tilted Family: Strict Curvature Gains at Orders $m = 1$ and $m = 2$

Analytical evaluation of the cubic Hermite observable $T(x) = H_3(x)$, score images
$\widetilde{Y}_1(0), \widetilde{Y}_2(0)$, jets $\eta_1(0), \eta_2(0)$, order-$1$ second
fundamental vector $\mathrm{II}_1(0)$, order-$2$ normal Bell remainder $W_2^\perp(0)$, leakage
ratio, and strict curvature gains
$\mathcal{B}_{\mathrm{score}}^{(1)} < \mathcal{C}^{(1)} < \mathrm{Var}_0[H_3(X)]$ and
$\mathcal{B}_{\mathrm{score}}^{(2)} < \mathcal{B}_{\mathrm{jet}}^{(2)} <
\mathcal{C}_{\mathrm{aug}}^{(2)}$ for every $c \in \mathbb{R}$ in Section 5, Example 2
(`\label{ex:scalar-C1C2-gain}`, `CRB.tex:1073–1302`) of Sunder Ram Krishnan, *Improving
Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.coeFn_ambientErrorLp_hermiteCubicObs_zero`,
  `Papers.arxiv_2509_17886.norm_ambientErrorLp_hermiteCubicObs_zero_sq`,
  `Papers.arxiv_2509_17886.integral_hermiteCubicObs_zero`,
  `Papers.arxiv_2509_17886.variance_hermiteCubicObs_zero`.
- `Papers.arxiv_2509_17886.coeFn_scoreImageLp_hermiteTilt_one_zero`,
  `Papers.arxiv_2509_17886.coeFn_scoreImageLp_hermiteTilt_two_zero`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_hermiteTilt_one_zero`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_hermiteTilt_two_zero`,
  `Papers.arxiv_2509_17886.coeFn_bellRemLp_hermiteTilt_two_zero`,
  `Papers.arxiv_2509_17886.norm_jetLp_hermiteTilt_one_sq`,
  `Papers.arxiv_2509_17886.norm_jetLp_hermiteTilt_two_sq`,
  `Papers.arxiv_2509_17886.inner_jetLp_hermiteTilt_one_two`,
  `Papers.arxiv_2509_17886.linearIndependent_jetTuple_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.det_jetGram_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.linearIndependent_jetTuple_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.inducedConnCoeff_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.coeFn_secondFundVec_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.inner_ambientError_secondFundVec_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.norm_secondFundVec_hermiteTilt_one_sq`.
- `Papers.arxiv_2509_17886.scoreImageBound_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.scoreImageBound_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.jetBound_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_hermiteTilt_one_pos`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_gt_scoreImageBound_hermiteTilt_one`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_hermiteTilt_one_lt_six`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_hermiteTilt_one_lt_variance`,
  `Papers.arxiv_2509_17886.jetBound_hermiteTilt_two_eq_curvCorrectedBound_one`,
  `Papers.arxiv_2509_17886.jetBound_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.jetBound_hermiteTilt_two_pos`.
- `Papers.arxiv_2509_17886.norm_bellRemLp_hermiteTilt_two_sq`,
  `Papers.arxiv_2509_17886.inner_bellRemLp_jetLp_one_hermiteTilt`,
  `Papers.arxiv_2509_17886.inner_bellRemLp_jetLp_two_hermiteTilt`,
  `Papers.arxiv_2509_17886.gramProjCoeff_bellRemLp_hermiteTilt`,
  `Papers.arxiv_2509_17886.bellRemNormal_hermiteTilt_two_eq`,
  `Papers.arxiv_2509_17886.norm_bellRemNormal_hermiteTilt_two_sq`,
  `Papers.arxiv_2509_17886.inner_ambientError_bellRemNormal_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.augNormalSubspace_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.norm_starProjection_augNormalSubspace_hermiteTilt_two_sq`,
  `Papers.arxiv_2509_17886.norm_starProjection_augNormalSubspace_hermiteTilt_two_sq_pos`,
  `Papers.arxiv_2509_17886.starProjection_augNormalSubspace_hermiteTilt_two_ne_zero`,
  `Papers.arxiv_2509_17886.not_augNormalSubspace_le_scoreImageSubspace_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.augCurvBound_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.augCurvBound_gt_jetBound_hermiteTilt_two`,
  `Papers.arxiv_2509_17886.augCurvBound_gt_scoreImageBound_hermiteTilt_two`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 5, Example 2 (`\label{ex:scalar-C1C2-gain}`,
  `CRB.tex:1073–1302`): all declarations in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

/-! ### 1. Cubic Hermite observable: ambient error, zero mean, and variance at $\theta = 0$ -/

/-- Almost-everywhere representative of the ambient error vector $\widetilde{Z}_0$ for
$T(x) = H_3(x)$ at $\theta = 0$: $\widetilde{Z}_0 = H_3 s_0$. -/
theorem coeFn_ambientErrorLp_hermiteCubicObs_zero (c : ℝ) :
    (ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0 : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ hermiteProbPoly 3 x * stdGaussianSqrt x := by
  have heq : ambientErrorFun (hermiteTiltDensity c) hermiteCubicObs 0 =
      fun x ↦ hermiteProbPoly 3 x * stdGaussianSqrt x := by
    ext x
    rw [ambientErrorFun_apply, sub_zero, hermiteCubicObs_apply, sqrtDensity_hermiteTilt_zero]
  have hmem : MemLp (ambientErrorFun (hermiteTiltDensity c) hermiteCubicObs 0) 2 volume := by
    rw [heq]
    exact memLp_hermiteProbPoly_mul_stdGaussianSqrt 3
  filter_upwards [coeFn_ambientErrorLp hmem] with x hx
  rw [hx, heq]

private theorem coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 (c : ℝ) :
    (ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0 : ℝ → ℝ) =ᵐ[volume]
      hermiteComb5 ![0, 0, 0, 1, 0] := by
  filter_upwards [coeFn_ambientErrorLp_hermiteCubicObs_zero c] with x hx
  rw [hx, hermiteComb5_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- Squared $L^2(\mathrm{volume})$-norm of the ambient error vector for $T(x) = H_3(x)$ at
$\theta = 0$: $\|H_3 s_0\|^2 = 3! = 6$. -/
theorem norm_ambientErrorLp_hermiteCubicObs_zero_sq (c : ℝ) :
    ‖ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0‖ ^ 2 = 6 := by
  rw [norm_sq_of_ae_eq_hermiteComb5 (coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 c)]
  norm_num

/-- Zero expectation of $T(x) = H_3(x)$ under $P_0 = \mathcal{N}(0, 1)$. -/
theorem integral_hermiteCubicObs_zero (c : ℝ) :
    ∫ x, hermiteCubicObs x ∂(densityMeasure volume (hermiteTiltDensity c) 0) = 0 := by
  rw [integral_densityMeasure (isRegularStatisticalModel_hermiteTilt_zero c)]
  have heq : (fun x ↦ hermiteTiltDensity c 0 x * hermiteCubicObs x) =
      fun x ↦ hermiteProbPoly 0 x * hermiteProbPoly 3 x * gaussianPDFReal 0 1 x := by
    ext x
    rw [hermiteTiltDensity_zero, hermiteCubicObs_apply, hermiteProbPoly_zero]
    ring
  rw [heq, integral_hermiteProbPoly_mul_gaussianPDFReal]
  norm_num

/-- Variance of the cubic Hermite observable $T(x) = H_3(x)$ at $\theta = 0$:
$\mathrm{Var}_0[H_3(X)] = 6$. -/
theorem variance_hermiteCubicObs_zero (c : ℝ) :
    Var[hermiteCubicObs; densityMeasure volume (hermiteTiltDensity c) 0] = 6 := by
  have hM := isRegularStatisticalModel_hermiteTilt_zero c
  have hmeas : AEMeasurable hermiteCubicObs (densityMeasure volume (hermiteTiltDensity c) 0) := by
    rw [hermiteCubicObs_def]; exact (continuous_hermiteProbPoly 3).measurable.aemeasurable
  rw [variance_eq_integral hmeas, integral_hermiteCubicObs_zero, integral_densityMeasure hM]
  have heq : (fun x ↦ hermiteTiltDensity c 0 x * (hermiteCubicObs x - 0) ^ 2) =
      fun x ↦ hermiteProbPoly 3 x * hermiteProbPoly 3 x * gaussianPDFReal 0 1 x := by
    ext x
    rw [hermiteTiltDensity_zero, hermiteCubicObs_apply]
    ring
  rw [heq, integral_hermiteProbPoly_mul_gaussianPDFReal]
  norm_num [Nat.factorial]

/-! ### 2. Score images, jets, Bell remainder, and second fundamental vector at $\theta = 0$ -/

/-- Almost-everywhere representative of the first score image $\widetilde{Y}_1(0) =
2(H_1 + H_2) s_0$. -/
theorem coeFn_scoreImageLp_hermiteTilt_one_zero (c : ℝ) :
    (scoreImageLp volume (hermiteTiltDensity c) 1 0 : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ 2 * (hermiteProbPoly 1 x + hermiteProbPoly 2 x) * stdGaussianSqrt x := by
  have hM := isRegularStatisticalModel_hermiteTilt_zero c
  filter_upwards [coeFn_scoreImageLp (hM.memLp_scoreImageFun le_rfl (by decide))] with x hx
  rw [hx, scoreImageFun_apply, rawScore_hermiteTilt_one_zero, sqrtDensity_hermiteTilt_zero]

/-- Almost-everywhere representative of the second score image $\widetilde{Y}_2(0) =
(2 c H_2 - 12 H_0) s_0$. -/
theorem coeFn_scoreImageLp_hermiteTilt_two_zero (c : ℝ) :
    (scoreImageLp volume (hermiteTiltDensity c) 2 0 : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (2 * c * hermiteProbPoly 2 x - 12 * hermiteProbPoly 0 x) * stdGaussianSqrt x := by
  have hM := isRegularStatisticalModel_hermiteTilt_zero c
  filter_upwards [coeFn_scoreImageLp (hM.memLp_scoreImageFun (by decide) le_rfl)] with x hx
  rw [hx, scoreImageFun_apply, rawScore_hermiteTilt_two_zero, sqrtDensity_hermiteTilt_zero,
    hermiteProbPoly_zero]
  ring

/-- Almost-everywhere representative of the first jet $\eta_1(0) = (H_1 + H_2) s_0$. -/
theorem coeFn_jetLp_hermiteTilt_one_zero (c : ℝ) :
    (jetLp volume (hermiteTiltDensity c) 1 0 : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (hermiteProbPoly 1 x + hermiteProbPoly 2 x) * stdGaussianSqrt x := by
  have hM := isRegularStatisticalModel_hermiteTilt_zero c
  filter_upwards [coeFn_jetLp_one hM (by decide)] with x hx
  rw [hx, rawScore_hermiteTilt_one_zero, sqrtDensity_hermiteTilt_zero]
  ring

/-- Almost-everywhere representative of the second jet
$\eta_2(0) = (H_4 + 2 H_3 + (5 + c) H_2 + 4 H_1 - 3 H_0) s_0$. -/
theorem coeFn_jetLp_hermiteTilt_two_zero (c : ℝ) :
    (jetLp volume (hermiteTiltDensity c) 2 0 : ℝ → ℝ) =ᵐ[volume] fun x ↦
      (hermiteProbPoly 4 x + 2 * hermiteProbPoly 3 x + (5 + c) * hermiteProbPoly 2 x +
        4 * hermiteProbPoly 1 x - 3 * hermiteProbPoly 0 x) * stdGaussianSqrt x := by
  have hM := isRegularStatisticalModel_hermiteTilt_zero c
  filter_upwards [coeFn_jetLp_two hM le_rfl] with x hx
  rw [hx, rawScore_hermiteTilt_one_zero_sq, rawScore_hermiteTilt_two_zero,
    sqrtDensity_hermiteTilt_zero]
  have h12 : (12 : ℝ) = 12 * hermiteProbPoly 0 x := by simp
  rw [h12]
  ring

/-- Almost-everywhere representative of the order-2 Bell remainder
$W_2(0) = (H_4 + 2 H_3 + 5 H_2 + 4 H_1 + 3 H_0) s_0$. -/
theorem coeFn_bellRemLp_hermiteTilt_two_zero (c : ℝ) :
    (bellRemLp volume (hermiteTiltDensity c) 2 0 : ℝ → ℝ) =ᵐ[volume] fun x ↦
      (hermiteProbPoly 4 x + 2 * hermiteProbPoly 3 x + 5 * hermiteProbPoly 2 x +
        4 * hermiteProbPoly 1 x + 3 * hermiteProbPoly 0 x) * stdGaussianSqrt x := by
  have hM := isRegularStatisticalModel_hermiteTilt_zero c
  filter_upwards [coeFn_bellRemLp hM (by decide) le_rfl] with x hx
  rw [hx, bellRemFun_apply, Combinatorics.completeExpBellRem_two, mul_pow,
    rawScore_hermiteTilt_one_zero_sq, sqrtDensity_hermiteTilt_zero]
  ring

private theorem coeFn_jetLp_one_eq_comb5 (c : ℝ) :
    (jetLp volume (hermiteTiltDensity c) 1 0 : ℝ → ℝ) =ᵐ[volume] hermiteComb5 ![0, 1, 1, 0, 0] := by
  filter_upwards [coeFn_jetLp_hermiteTilt_one_zero c] with x hx
  rw [hx, hermiteComb5_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

private theorem coeFn_jetLp_two_eq_comb5 (c : ℝ) :
    (jetLp volume (hermiteTiltDensity c) 2 0 : ℝ → ℝ) =ᵐ[volume]
      hermiteComb5 ![-3, 4, 5 + c, 2, 1] := by
  filter_upwards [coeFn_jetLp_hermiteTilt_two_zero c] with x hx
  rw [hx, hermiteComb5_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

private theorem coeFn_bellRemLp_two_eq_comb5 (c : ℝ) :
    (bellRemLp volume (hermiteTiltDensity c) 2 0 : ℝ → ℝ) =ᵐ[volume]
      hermiteComb5 ![3, 4, 5, 2, 1] := by
  filter_upwards [coeFn_bellRemLp_hermiteTilt_two_zero c] with x hx
  rw [hx, hermiteComb5_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- Squared norm of the first jet: $\|\eta_1(0)\|^2 = 3$. -/
theorem norm_jetLp_hermiteTilt_one_sq (c : ℝ) :
    ‖jetLp volume (hermiteTiltDensity c) 1 0‖ ^ 2 = 3 := by
  rw [norm_sq_of_ae_eq_hermiteComb5 (coeFn_jetLp_one_eq_comb5 c)]; norm_num

/-- Squared norm of the second jet: $\|\eta_2(0)\|^2 = 2c^2 + 20c + 123$. -/
theorem norm_jetLp_hermiteTilt_two_sq (c : ℝ) :
    ‖jetLp volume (hermiteTiltDensity c) 2 0‖ ^ 2 = 2 * c ^ 2 + 20 * c + 123 := by
  rw [norm_sq_of_ae_eq_hermiteComb5 (coeFn_jetLp_two_eq_comb5 c)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- Inner product of the first two jets: $\langle \eta_1(0), \eta_2(0) \rangle = 14 + 2c$. -/
theorem inner_jetLp_hermiteTilt_one_two (c : ℝ) :
    ⟪jetLp volume (hermiteTiltDensity c) 1 0, jetLp volume (hermiteTiltDensity c) 2 0⟫_ℝ =
      14 + 2 * c := by
  rw [inner_of_ae_eq_hermiteComb5 (coeFn_jetLp_one_eq_comb5 c) (coeFn_jetLp_two_eq_comb5 c)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- Linear independence of the order-1 jet tuple $(\eta_1(0))$ for every $c \in \mathbb{R}$. -/
theorem linearIndependent_jetTuple_hermiteTilt_one (c : ℝ) :
    LinearIndependent ℝ (jetTuple volume (hermiteTiltDensity c) 1 0) := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  rw [Fin.sum_univ_one, jetTuple_apply, Fin.val_zero, zero_add, smul_eq_zero] at ha
  fin_cases i; refine ha.resolve_right fun h0 ↦ ?_
  have hsq := norm_jetLp_hermiteTilt_one_sq c; rw [h0] at hsq; norm_num at hsq

/-- Determinant of the order-2 jet Gram matrix:
$\det G_2(0) = 2c^2 + 4c + 173 > 0$. -/
theorem det_jetGram_hermiteTilt_two (c : ℝ) :
    (jetGram volume (hermiteTiltDensity c) 2 0).det = 2 * c ^ 2 + 4 * c + 173 := by
  rw [Matrix.det_fin_two]
  simp only [jetGram_apply, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (jetLp volume (hermiteTiltDensity c) 1 0)
      (jetLp volume (hermiteTiltDensity c) 2 0),
    norm_jetLp_hermiteTilt_one_sq, norm_jetLp_hermiteTilt_two_sq,
    inner_jetLp_hermiteTilt_one_two]
  ring

/-- Linear independence of the order-2 jet tuple $(\eta_1(0), \eta_2(0))$ for every
$c \in \mathbb{R}$. -/
theorem linearIndependent_jetTuple_hermiteTilt_two (c : ℝ) :
    LinearIndependent ℝ (jetTuple volume (hermiteTiltDensity c) 2 0) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_two] at ha
  simp only [jetTuple_apply, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd] at ha
  have h1 : ⟪a 0 • jetLp volume (hermiteTiltDensity c) 1 0 +
      a 1 • jetLp volume (hermiteTiltDensity c) 2 0,
      jetLp volume (hermiteTiltDensity c) 1 0⟫_ℝ = 0 := by rw [ha, inner_zero_left]
  have h2 : ⟪a 0 • jetLp volume (hermiteTiltDensity c) 1 0 +
      a 1 • jetLp volume (hermiteTiltDensity c) 2 0,
      jetLp volume (hermiteTiltDensity c) 2 0⟫_ℝ = 0 := by rw [ha, inner_zero_left]
  rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm (jetLp volume (hermiteTiltDensity c) 1 0)
      (jetLp volume (hermiteTiltDensity c) 2 0),
    norm_jetLp_hermiteTilt_one_sq, inner_jetLp_hermiteTilt_one_two] at h1
  rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
    inner_jetLp_hermiteTilt_one_two, norm_jetLp_hermiteTilt_two_sq] at h2
  simp only [RCLike.conj_to_real] at h1 h2
  have hdet : 0 < 2 * c ^ 2 + 4 * c + 173 := by nlinarith [sq_nonneg (c + 1)]
  have ha0 : a 0 * (2 * c ^ 2 + 4 * c + 173) = 0 := by
    linear_combination (2 * c ^ 2 + 20 * c + 123) * h1 - (14 + 2 * c) * h2
  have ha1 : a 1 * (2 * c ^ 2 + 4 * c + 173) = 0 := by
    linear_combination 3 * h2 - (14 + 2 * c) * h1
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp ha0).resolve_right hdet.ne'
  · exact (mul_eq_zero.mp ha1).resolve_right hdet.ne'

/-- Order-1 induced connection coefficient $\Gamma_{11}(0) = \frac{14 + 2c}{3}$. -/
theorem inducedConnCoeff_hermiteTilt_one (c : ℝ) :
    inducedConnCoeff volume (hermiteTiltDensity c) 1 0 0 = (14 + 2 * c) / 3 := by
  rw [inducedConnCoeff_one (linearIndependent_jetTuple_hermiteTilt_one c),
    real_inner_comm, inner_jetLp_hermiteTilt_one_two, real_inner_self_eq_norm_sq,
    norm_jetLp_hermiteTilt_one_sq]

/-- Almost-everywhere representative of the order-1 second fundamental vector $\mathrm{II}_1(0)$:
$\mathrm{II}_1(0) = \bigl(H_4 + 2 H_3 + \frac{1+c}{3} H_2 - \frac{2(1+c)}{3} H_1 - 3 H_0\bigr) s_0$.
-/
theorem coeFn_secondFundVec_hermiteTilt_one (c : ℝ) :
    (secondFundVec volume (hermiteTiltDensity c) 1 0 : ℝ → ℝ) =ᵐ[volume] fun x ↦
      (hermiteProbPoly 4 x + 2 * hermiteProbPoly 3 x + ((1 + c) / 3) * hermiteProbPoly 2 x -
        (2 * (1 + c) / 3) * hermiteProbPoly 1 x - 3 * hermiteProbPoly 0 x) *
        stdGaussianSqrt x := by
  rw [secondFundVec_one (linearIndependent_jetTuple_hermiteTilt_one c),
    real_inner_comm (jetLp volume (hermiteTiltDensity c) 1 0)
      (jetLp volume (hermiteTiltDensity c) 2 0),
    inner_jetLp_hermiteTilt_one_two, real_inner_self_eq_norm_sq,
    norm_jetLp_hermiteTilt_one_sq]
  let γ : ℝ := (14 + 2 * c) / 3
  filter_upwards [Lp.coeFn_sub (jetLp volume (hermiteTiltDensity c) 2 0)
      (γ • jetLp volume (hermiteTiltDensity c) 1 0),
    Lp.coeFn_smul γ (jetLp volume (hermiteTiltDensity c) 1 0),
    coeFn_jetLp_hermiteTilt_two_zero c, coeFn_jetLp_hermiteTilt_one_zero c]
    with x hsub hsmul hx2 hx1
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hx2, hx1]
  simp only [γ, smul_eq_mul]
  ring

private theorem coeFn_secondFundVec_one_eq_comb5 (c : ℝ) :
    (secondFundVec volume (hermiteTiltDensity c) 1 0 : ℝ → ℝ) =ᵐ[volume]
      hermiteComb5 ![-3, -(2 * (1 + c) / 3), (1 + c) / 3, 2, 1] := by
  filter_upwards [coeFn_secondFundVec_hermiteTilt_one c] with x hx
  rw [hx, hermiteComb5_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

/-- Inner product $\langle H_3 s_0, \mathrm{II}_1(0) \rangle = 12$. -/
theorem inner_ambientError_secondFundVec_hermiteTilt_one (c : ℝ) :
    ⟪ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0,
      secondFundVec volume (hermiteTiltDensity c) 1 0⟫_ℝ = 12 := by
  rw [inner_of_ae_eq_hermiteComb5 (coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 c)
    (coeFn_secondFundVec_one_eq_comb5 c)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

/-- Squared norm of the order-1 second fundamental vector:
$\|\mathrm{II}_1(0)\|^2 = 57 + \frac{2}{3}(1 + c)^2$. -/
theorem norm_secondFundVec_hermiteTilt_one_sq (c : ℝ) :
    ‖secondFundVec volume (hermiteTiltDensity c) 1 0‖ ^ 2 =
      57 + (2 / 3 : ℝ) * (1 + c) ^ 2 := by
  rw [norm_sq_of_ae_eq_hermiteComb5 (coeFn_secondFundVec_one_eq_comb5 c)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

/-! ### 3. Order $m = 1$ and $m = 2$ bounds and strict gains -/

private theorem starProjection_congr_herm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V W : Submodule ℝ H} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (h : V = W) (z : H) : V.starProjection z = W.starProjection z := by
  subst h; rfl

private theorem inner_ambientError_scoreImageLp_one_zero (c : ℝ) :
    ⟪ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0,
      scoreImageLp volume (hermiteTiltDensity c) 1 0⟫_ℝ = 0 := by
  have hcomb : (scoreImageLp volume (hermiteTiltDensity c) 1 0 : ℝ → ℝ) =ᵐ[volume]
      hermiteComb5 ![0, 2, 2, 0, 0] := by
    filter_upwards [coeFn_scoreImageLp_hermiteTilt_one_zero c] with x hx
    rw [hx, hermiteComb5_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
  rw [inner_of_ae_eq_hermiteComb5 (coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 c) hcomb]
  norm_num

private theorem inner_ambientError_scoreImageLp_two_zero (c : ℝ) :
    ⟪ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0,
      scoreImageLp volume (hermiteTiltDensity c) 2 0⟫_ℝ = 0 := by
  have hcomb : (scoreImageLp volume (hermiteTiltDensity c) 2 0 : ℝ → ℝ) =ᵐ[volume]
      hermiteComb5 ![-12, 0, 2 * c, 0, 0] := by
    filter_upwards [coeFn_scoreImageLp_hermiteTilt_two_zero c] with x hx
    rw [hx, hermiteComb5_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
  rw [inner_of_ae_eq_hermiteComb5 (coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 c) hcomb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- At order $m = 2$, the score-image lower bound vanishes:
$\mathcal{B}^{(2)}_{\mathrm{score}} = 0$. -/
theorem scoreImageBound_hermiteTilt_two (c : ℝ) :
    scoreImageBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 = 0 := by
  have horth : ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0 ∈
      (scoreImageSubspace volume (hermiteTiltDensity c) 2 0)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [scoreImageSubspace_def] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun a _ _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hw
    rintro _ ⟨i, rfl⟩
    rw [real_inner_comm]
    fin_cases i
    · simp only [scoreImageTuple_apply, zero_add]
      exact inner_ambientError_scoreImageLp_one_zero c
    · simp only [scoreImageTuple_apply, Nat.reduceAdd]
      exact inner_ambientError_scoreImageLp_two_zero c
  rw [scoreImageBound_def,
    ((scoreImageSubspace volume (hermiteTiltDensity c) 2 0).starProjection_apply_eq_zero_iff).2
      horth]
  simp

/-- At order $m = 1$, the score-image lower bound vanishes:
$\mathcal{B}^{(1)}_{\mathrm{score}} = 0$. -/
theorem scoreImageBound_hermiteTilt_one (c : ℝ) :
    scoreImageBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 = 0 := by
  have hle : scoreImageSubspace volume (hermiteTiltDensity c) 1 0 ≤
      scoreImageSubspace volume (hermiteTiltDensity c) 2 0 := by
    rw [scoreImageSubspace_def, scoreImageSubspace_def]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, by omega⟩, by simp [scoreImageTuple_apply]⟩
  have hmono := Submodule.norm_starProjection_sq_mono hle
    (ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0)
  rw [← scoreImageBound_def, ← scoreImageBound_def, scoreImageBound_hermiteTilt_two] at hmono
  exact le_antisymm hmono (by rw [scoreImageBound_def]; positivity)

/-- At order $m = 1$, the jet lower bound vanishes: $\mathcal{B}^{(1)}_{\mathrm{jet}} = 0$. -/
theorem jetBound_hermiteTilt_one (c : ℝ) :
    jetBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 = 0 := by
  rw [jetBound_def,
    starProjection_congr_herm
      (jetSubspace_one_eq_scoreImageSubspace_one (isRegularStatisticalModel_hermiteTilt_zero c)
        (by decide)),
    ← scoreImageBound_def, scoreImageBound_hermiteTilt_one]

/-- Closed form of the order-1 curvature-corrected lower bound:
$\mathcal{C}^{(1)} = \frac{144}{57 + \frac{2}{3}(1 + c)^2}$. -/
theorem curvCorrectedBound_hermiteTilt_one (c : ℝ) :
    curvCorrectedBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 =
      144 / (57 + (2 / 3 : ℝ) * (1 + c) ^ 2) := by
  rw [curvCorrectedBound_def, jetBound_hermiteTilt_one, zero_add,
    starProjection_congr_herm (curvatureSpan_def _ _ _ _),
    Submodule.norm_starProjection_span_singleton_sq,
    inner_ambientError_secondFundVec_hermiteTilt_one, norm_secondFundVec_hermiteTilt_one_sq]
  norm_num

/-- Strict positivity of the order-1 curvature-corrected bound $\mathcal{C}^{(1)} > 0$ for every
$c \in \mathbb{R}$. -/
theorem curvCorrectedBound_hermiteTilt_one_pos (c : ℝ) :
    0 < curvCorrectedBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 := by
  rw [curvCorrectedBound_hermiteTilt_one]
  positivity

/-- Strict improvement $\mathcal{B}^{(1)}_{\mathrm{score}} < \mathcal{C}^{(1)}$ at order $m = 1$
for every $c \in \mathbb{R}$. -/
theorem curvCorrectedBound_gt_scoreImageBound_hermiteTilt_one (c : ℝ) :
    scoreImageBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 <
      curvCorrectedBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 := by
  rw [scoreImageBound_hermiteTilt_one]
  exact curvCorrectedBound_hermiteTilt_one_pos c

/-- The order-1 curvature-corrected bound is strictly less than $6$ for every $c \in \mathbb{R}$. -/
theorem curvCorrectedBound_hermiteTilt_one_lt_six (c : ℝ) :
    curvCorrectedBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 < 6 := by
  rw [curvCorrectedBound_hermiteTilt_one, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 + c)]

/-- The order-1 curvature-corrected bound is strictly less than the true variance
$\mathrm{Var}_0[H_3(X)] = 6$ for every $c \in \mathbb{R}$. -/
theorem curvCorrectedBound_hermiteTilt_one_lt_variance (c : ℝ) :
    curvCorrectedBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 <
      Var[hermiteCubicObs; densityMeasure volume (hermiteTiltDensity c) 0] := by
  rw [variance_hermiteCubicObs_zero]
  exact curvCorrectedBound_hermiteTilt_one_lt_six c

/-- Equality $\mathcal{B}^{(2)}_{\mathrm{jet}} = \mathcal{C}^{(1)}$ between the order-2 jet bound
and the order-1 curvature-corrected bound. -/
theorem jetBound_hermiteTilt_two_eq_curvCorrectedBound_one (c : ℝ) :
    jetBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 =
      curvCorrectedBound volume (hermiteTiltDensity c) hermiteCubicObs 1 0 := by
  have hsup : jetSubspace volume (hermiteTiltDensity c) 2 0 =
      jetSubspace volume (hermiteTiltDensity c) 1 0 ⊔
        (ℝ ∙ jetLp volume (hermiteTiltDensity c) 2 0) := by
    rw [jetSubspace_def, jetSubspace_def, ← Submodule.span_union]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, jetTuple_apply]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨i, rfl⟩ | rfl)
      · fin_cases i
        exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [jetBound_def, starProjection_congr_herm hsup,
    Submodule.norm_starProjection_sup_span_singleton_sq, curvCorrectedBound_def, jetBound_def,
    starProjection_congr_herm (curvatureSpan_def _ _ _ _),
    secondFundVec_eq_sub_starProjection (linearIndependent_jetTuple_hermiteTilt_one c)]

/-- Explicit formula for the order-2 jet lower bound:
$\mathcal{B}^{(2)}_{\mathrm{jet}} = \frac{144}{57 + \frac{2}{3}(1 + c)^2}$. -/
theorem jetBound_hermiteTilt_two (c : ℝ) :
    jetBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 =
      144 / (57 + (2 / 3 : ℝ) * (1 + c) ^ 2) := by
  rw [jetBound_hermiteTilt_two_eq_curvCorrectedBound_one, curvCorrectedBound_hermiteTilt_one]

/-- Strict positivity $\mathcal{B}^{(2)}_{\mathrm{jet}} > 0$ for every $c \in \mathbb{R}$. -/
theorem jetBound_hermiteTilt_two_pos (c : ℝ) :
    0 < jetBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 := by
  rw [jetBound_hermiteTilt_two_eq_curvCorrectedBound_one]
  exact curvCorrectedBound_hermiteTilt_one_pos c

/-! ### 4. Augmented normal residual $W_2^\perp$, leakage ratio, and strict gain at $m = 2$ -/

/-- Squared norm of the order-2 Bell remainder: $\|W_2(0)\|^2 = 123$. -/
theorem norm_bellRemLp_hermiteTilt_two_sq (c : ℝ) :
    ‖bellRemLp volume (hermiteTiltDensity c) 2 0‖ ^ 2 = 123 := by
  rw [norm_sq_of_ae_eq_hermiteComb5 (coeFn_bellRemLp_two_eq_comb5 c)]; norm_num

/-- Inner product $\langle W_2(0), \eta_1(0) \rangle = 14$. -/
theorem inner_bellRemLp_jetLp_one_hermiteTilt (c : ℝ) :
    ⟪bellRemLp volume (hermiteTiltDensity c) 2 0,
      jetLp volume (hermiteTiltDensity c) 1 0⟫_ℝ = 14 := by
  rw [inner_of_ae_eq_hermiteComb5 (coeFn_bellRemLp_two_eq_comb5 c) (coeFn_jetLp_one_eq_comb5 c)]
  norm_num

/-- Inner product $\langle W_2(0), \eta_2(0) \rangle = 105 + 10c$. -/
theorem inner_bellRemLp_jetLp_two_hermiteTilt (c : ℝ) :
    ⟪bellRemLp volume (hermiteTiltDensity c) 2 0,
      jetLp volume (hermiteTiltDensity c) 2 0⟫_ℝ = 105 + 10 * c := by
  rw [inner_of_ae_eq_hermiteComb5 (coeFn_bellRemLp_two_eq_comb5 c) (coeFn_jetLp_two_eq_comb5 c)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- Gram projection coordinates $(a, b)$ of $W_2(0)$ onto $\mathcal{T}_2(0) =
\mathrm{span}\{\eta_1(0), \eta_2(0)\}$:
$a = \frac{8c^2 - 70c + 252}{2c^2 + 4c + 173}$ and $b = \frac{2c + 119}{2c^2 + 4c + 173}$. -/
theorem gramProjCoeff_bellRemLp_hermiteTilt (c : ℝ) :
    Matrix.gramProjCoeff (jetTuple volume (hermiteTiltDensity c) 2 0)
      (bellRemLp volume (hermiteTiltDensity c) 2 0) =
      ![(8 * c ^ 2 - 70 * c + 252) / (2 * c ^ 2 + 4 * c + 173),
        (2 * c + 119) / (2 * c ^ 2 + 4 * c + 173)] := by
  have hli := linearIndependent_jetTuple_hermiteTilt_two c
  have hdet : 2 * c ^ 2 + 4 * c + 173 ≠ 0 := by
    have hp : 0 < 2 * c ^ 2 + 4 * c + 173 := by nlinarith [sq_nonneg (c + 1)]
    exact hp.ne'
  set u : Fin 2 → ℝ := ![(8 * c ^ 2 - 70 * c + 252) / (2 * c ^ 2 + 4 * c + 173),
    (2 * c + 119) / (2 * c ^ 2 + 4 * c + 173)]
  have hmul : Matrix.gram ℝ (jetTuple volume (hermiteTiltDensity c) 2 0) *ᵥ u =
      Matrix.gramCrossVec (jetTuple volume (hermiteTiltDensity c) 2 0)
        (bellRemLp volume (hermiteTiltDensity c) 2 0) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.gram_apply,
      Matrix.gramCrossVec_apply, jetTuple_apply, Fin.val_zero, Fin.val_one, zero_add,
      Nat.reduceAdd, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i
    · dsimp only
      rw [real_inner_self_eq_norm_sq, norm_jetLp_hermiteTilt_one_sq,
        inner_jetLp_hermiteTilt_one_two, inner_bellRemLp_jetLp_one_hermiteTilt,
        ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
    · dsimp only
      rw [real_inner_comm (jetLp volume (hermiteTiltDensity c) 1 0)
          (jetLp volume (hermiteTiltDensity c) 2 0),
        inner_jetLp_hermiteTilt_one_two, real_inner_self_eq_norm_sq,
        norm_jetLp_hermiteTilt_two_sq, inner_bellRemLp_jetLp_two_hermiteTilt,
        ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
  rw [Matrix.gramProjCoeff_def, ← hmul, Matrix.mulVec_mulVec,
    Matrix.inv_mul_gram_of_linearIndependent hli, Matrix.one_mulVec]

/-- Explicit decomposition of the normal residual $W_2^\perp(0) = W_2(0) - a \eta_1(0) -
b \eta_2(0)$. -/
theorem bellRemNormal_hermiteTilt_two_eq (c : ℝ) :
    bellRemNormal volume (hermiteTiltDensity c) 2 2 0 =
      bellRemLp volume (hermiteTiltDensity c) 2 0 -
        ((8 * c ^ 2 - 70 * c + 252) / (2 * c ^ 2 + 4 * c + 173)) •
          jetLp volume (hermiteTiltDensity c) 1 0 -
        ((2 * c + 119) / (2 * c ^ 2 + 4 * c + 173)) •
          jetLp volume (hermiteTiltDensity c) 2 0 := by
  rw [bellRemNormal_def,
    (jetSubspace volume (hermiteTiltDensity c) 2 0).starProjection_orthogonal_val,
    starProjection_congr_herm (jetSubspace_def _ _ _ _),
    Submodule.starProjection_span_range_eq_sum (linearIndependent_jetTuple_hermiteTilt_two c),
    gramProjCoeff_bellRemLp_hermiteTilt, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, jetTuple_apply,
    Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, sub_sub]

/-- Squared norm of the normal Bell residual $W_2^\perp(0)$:
$\|W_2^\perp(0)\|^2 = \frac{114 c^2 + 72 c + 5256}{2 c^2 + 4 c + 173}$. -/
theorem norm_bellRemNormal_hermiteTilt_two_sq (c : ℝ) :
    ‖bellRemNormal volume (hermiteTiltDensity c) 2 2 0‖ ^ 2 =
      (114 * c ^ 2 + 72 * c + 5256) / (2 * c ^ 2 + 4 * c + 173) := by
  have hli := linearIndependent_jetTuple_hermiteTilt_two c
  have hdet : 2 * c ^ 2 + 4 * c + 173 ≠ 0 := by
    have hp : 0 < 2 * c ^ 2 + 4 * c + 173 := by nlinarith [sq_nonneg (c + 1)]
    exact hp.ne'
  rw [bellRemNormal_def,
    (jetSubspace volume (hermiteTiltDensity c) 2 0).starProjection_orthogonal_val,
    starProjection_congr_herm (jetSubspace_def _ _ _ _),
    Submodule.norm_sub_starProjection_span_range_sq hli,
    ← Matrix.gramProjCoeff_def, gramProjCoeff_bellRemLp_hermiteTilt,
    norm_bellRemLp_hermiteTilt_two_sq]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.gramCrossVec_apply, jetTuple_apply,
    Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_bellRemLp_jetLp_one_hermiteTilt, inner_bellRemLp_jetLp_two_hermiteTilt]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff hdet, sub_mul,
    div_mul_cancel₀ _ hdet]; ring

/-- Inner product of the ambient error $H_3 s_0$ with the normal Bell residual $W_2^\perp(0)$:
$\langle H_3 s_0, W_2^\perp(0) \rangle = 12\bigl(1 - \frac{2c + 119}{2c^2 + 4c + 173}\bigr)$. -/
theorem inner_ambientError_bellRemNormal_hermiteTilt_two (c : ℝ) :
    ⟪ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0,
      bellRemNormal volume (hermiteTiltDensity c) 2 2 0⟫_ℝ =
      12 * (1 - (2 * c + 119) / (2 * c ^ 2 + 4 * c + 173)) := by
  have hz_w2 : ⟪ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0,
      bellRemLp volume (hermiteTiltDensity c) 2 0⟫_ℝ = 12 := by
    rw [inner_of_ae_eq_hermiteComb5 (coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 c)
      (coeFn_bellRemLp_two_eq_comb5 c)]; norm_num
  have hz_j1 : ⟪ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0,
      jetLp volume (hermiteTiltDensity c) 1 0⟫_ℝ = 0 := by
    rw [inner_of_ae_eq_hermiteComb5 (coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 c)
      (coeFn_jetLp_one_eq_comb5 c)]; norm_num
  have hz_j2 : ⟪ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0,
      jetLp volume (hermiteTiltDensity c) 2 0⟫_ℝ = 12 := by
    rw [inner_of_ae_eq_hermiteComb5 (coeFn_ambientErrorLp_hermiteCubicObs_eq_comb5 c)
      (coeFn_jetLp_two_eq_comb5 c)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
  rw [bellRemNormal_hermiteTilt_two_eq, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, hz_w2, hz_j1, hz_j2]; ring

/-- At order $m = 2$, the augmented normal subspace is spanned by $W_2^\perp(0)$:
$\mathcal{N}_2^{\mathrm{aug}}(0) = \mathrm{span}\{W_2^\perp(0)\}$. -/
theorem augNormalSubspace_hermiteTilt_two (c : ℝ) :
    augNormalSubspace volume (hermiteTiltDensity c) 2 0 =
      ℝ ∙ bellRemNormal volume (hermiteTiltDensity c) 2 2 0 :=
  augNormalSubspace_two_eq_span_singleton volume (hermiteTiltDensity c) 0

/-- Explicit leakage ratio onto the order-2 augmented normal subspace
$\mathcal{N}_2^{\mathrm{aug}}$:
$\|\mathrm{Proj}_{\mathcal{N}_2^{\mathrm{aug}}}(H_3 s_0)\|^2 =
\frac{96(c^2 + c + 27)^2}{(2c^2 + 4c + 173)(19c^2 + 12c + 876)}$. -/
theorem norm_starProjection_augNormalSubspace_hermiteTilt_two_sq (c : ℝ) :
    ‖(augNormalSubspace volume (hermiteTiltDensity c) 2 0).starProjection
        (ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0)‖ ^ 2 =
      96 * (c ^ 2 + c + 27) ^ 2 / ((2 * c ^ 2 + 4 * c + 173) * (19 * c ^ 2 + 12 * c + 876)) := by
  have hd1 : 0 < 2 * c ^ 2 + 4 * c + 173 := by nlinarith [sq_nonneg (c + 1)]
  have hd2 : 0 < 19 * c ^ 2 + 12 * c + 876 := by nlinarith [sq_nonneg (19 * c + 6)]
  have hd1_ne : 2 * c ^ 2 + 4 * c + 173 ≠ 0 := hd1.ne'
  have hd2_ne : 19 * c ^ 2 + 12 * c + 876 ≠ 0 := hd2.ne'
  have hnum_ne : 114 * c ^ 2 + 72 * c + 5256 ≠ 0 := by linarith
  have h1 : 12 * (1 - (2 * c + 119) / (2 * c ^ 2 + 4 * c + 173)) =
      24 * (c ^ 2 + c + 27) / (2 * c ^ 2 + 4 * c + 173) := by
    rw [eq_div_iff hd1_ne, mul_sub, mul_one, ← mul_div_assoc, sub_mul,
      div_mul_cancel₀ _ hd1_ne]; ring
  rw [starProjection_congr_herm (augNormalSubspace_hermiteTilt_two c),
    Submodule.norm_starProjection_span_singleton_sq,
    inner_ambientError_bellRemNormal_hermiteTilt_two, norm_bellRemNormal_hermiteTilt_two_sq,
    h1, div_pow, div_eq_iff (div_ne_zero hnum_ne hd1_ne), div_mul_div_comm,
    div_eq_div_iff (pow_ne_zero 2 hd1_ne) (mul_ne_zero (mul_ne_zero hd1_ne hd2_ne) hd1_ne)]
  ring

/-- Strict positivity of the augmented normal projection norm for every $c \in \mathbb{R}$:
$\|\mathrm{Proj}_{\mathcal{N}_2^{\mathrm{aug}}}(H_3 s_0)\|^2 > 0$. -/
theorem norm_starProjection_augNormalSubspace_hermiteTilt_two_sq_pos (c : ℝ) :
    0 < ‖(augNormalSubspace volume (hermiteTiltDensity c) 2 0).starProjection
      (ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0)‖ ^ 2 := by
  have hc_num : 0 < c ^ 2 + c + 27 := by nlinarith [sq_nonneg (2 * c + 1)]
  have hd1 : 0 < 2 * c ^ 2 + 4 * c + 173 := by nlinarith [sq_nonneg (c + 1)]
  have hd2 : 0 < 19 * c ^ 2 + 12 * c + 876 := by nlinarith [sq_nonneg (19 * c + 6)]
  rw [norm_starProjection_augNormalSubspace_hermiteTilt_two_sq]
  positivity

/-- Nonvanishing projection $\mathrm{Proj}_{\mathcal{N}_2^{\mathrm{aug}}}(H_3 s_0) \ne 0$ for every
$c \in \mathbb{R}$. -/
theorem starProjection_augNormalSubspace_hermiteTilt_two_ne_zero (c : ℝ) :
    (augNormalSubspace volume (hermiteTiltDensity c) 2 0).starProjection
      (ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0) ≠ 0 := by
  intro h0
  have hp := norm_starProjection_augNormalSubspace_hermiteTilt_two_sq_pos c
  rw [h0] at hp
  simp at hp

/-- Non-inclusion $\mathcal{N}_2^{\mathrm{aug}}(0) \not\subseteq \widetilde{\mathcal{T}}_2(0)$ for
every $c \in \mathbb{R}$. -/
theorem not_augNormalSubspace_le_scoreImageSubspace_hermiteTilt_two (c : ℝ) :
    ¬ augNormalSubspace volume (hermiteTiltDensity c) 2 0 ≤
      scoreImageSubspace volume (hermiteTiltDensity c) 2 0 := by
  intro hle
  have hmono := Submodule.norm_starProjection_sq_mono hle
    (ambientErrorLp volume (hermiteTiltDensity c) hermiteCubicObs 0)
  rw [← scoreImageBound_def, scoreImageBound_hermiteTilt_two] at hmono
  linarith [norm_starProjection_augNormalSubspace_hermiteTilt_two_sq_pos c]

/-- Explicit closed form of the order-2 augmented curvature lower bound
$\mathcal{C}^{(2)}_{\mathrm{aug}}$ for every $c \in \mathbb{R}$. -/
theorem augCurvBound_hermiteTilt_two (c : ℝ) :
    augCurvBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 =
      144 / (57 + (2 / 3 : ℝ) * (1 + c) ^ 2) +
        96 * (c ^ 2 + c + 27) ^ 2 /
          ((2 * c ^ 2 + 4 * c + 173) * (19 * c ^ 2 + 12 * c + 876)) := by
  rw [augCurvBound_def, jetBound_hermiteTilt_two,
    norm_starProjection_augNormalSubspace_hermiteTilt_two_sq]

/-- Strict gain $\mathcal{B}^{(2)}_{\mathrm{jet}} < \mathcal{C}^{(2)}_{\mathrm{aug}}$ at order
$m = 2$ for every $c \in \mathbb{R}$. -/
theorem augCurvBound_gt_jetBound_hermiteTilt_two (c : ℝ) :
    jetBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 <
      augCurvBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 := by
  rw [augCurvBound_def]
  linarith [norm_starProjection_augNormalSubspace_hermiteTilt_two_sq_pos c]

/-- Strict gain $\mathcal{B}^{(2)}_{\mathrm{score}} < \mathcal{C}^{(2)}_{\mathrm{aug}}$ at order
$m = 2$ for every $c \in \mathbb{R}$. -/
theorem augCurvBound_gt_scoreImageBound_hermiteTilt_two (c : ℝ) :
    scoreImageBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 <
      augCurvBound volume (hermiteTiltDensity c) hermiteCubicObs 2 0 := by
  rw [scoreImageBound_hermiteTilt_two]
  exact lt_trans (jetBound_hermiteTilt_two_pos c) (augCurvBound_gt_jetBound_hermiteTilt_two c)

end Papers.arxiv_2509_17886
