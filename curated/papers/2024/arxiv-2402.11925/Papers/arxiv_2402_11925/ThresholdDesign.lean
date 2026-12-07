module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujin Kook, Won-Yong Shin, Seong-Lyun Kim,
   Seung-Woo Ko, "Energy-Efficient Edge Learning via Joint Data Deepening-and-Prefetching",
   arXiv:2402.11925 (v1), https://arxiv.org/abs/2402.11925. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Papers.arxiv_2402_11925.ClarityMetrics
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Quantile

/-!
# Clarity Threshold Design for Binary SVM and Multi-Class DNN Classifiers

This module formalizes the statistical and empirical threshold calibration procedures for data
deepening in `arXiv:2402.11925v1` (`subsection:threshold_design`):

1. **Chi-square CDF and Gaussian squared-Mahalanobis calibration**: regularized lower incomplete
   gamma CDF `chiSqCdf`, exact `χ²(k)` law `gaussian_mahalanobisDist_sq_le_eq_chiSqCdf` for the
   squared Mahalanobis distance under `𝒩(μ, S)` (`S` positive definite), and a concrete `k = 2,
   r = 2` counterexample `errata_eq11_unsquared_mahalanobis_ne_chiSqCdf` showing that the
   unsquared event `{δ_c^{(k)} ≤ r}` has probability `chiSqCdf k (r²)` (`1 - e^{-2}`) rather than
   `chiSqCdf k r` (`1 - e^{-1}`).
2. **Scale-free Mahalanobis quantile threshold**: square-root chi-square quantile
   `mahalanobisThreshold k pth`, positivity, strict monotonicity on `(0, 1)`, and exact
   class-independent Gaussian coverage `gaussian_mahalanobisDist_le_threshold_eq`.
3. **Compact convex Mahalanobis ellipsoids and SVM overlap distance threshold**: truncated class
   ellipsoids `mahalanobisRegion`, proof of compactness and convexity under `S.PosDef`, maximum
   hyperplane-margin overlap threshold `svmOverlapThreshold`, attainment on nonempty ellipsoid
   intersections, and monotonicity in `pth`.
4. **Multi-class DNN empirical error-clarity threshold**: joint empirical error-clarity tail
   `empiricalErrorClarity`, antitonicity in clarity, threshold `dnnEmpiricalThreshold`, exact
   attainment at a misclassified sample's clarity value, and antitonicity in `zth`.

## Main declarations

- `Papers.«arxiv-2402.11925».chiSqCdf`,
  `Papers.«arxiv-2402.11925».gaussian_mahalanobisDist_sq_le_eq_chiSqCdf`,
  `Papers.«arxiv-2402.11925».errata_eq11_unsquared_mahalanobis_ne_chiSqCdf`
- `Papers.«arxiv-2402.11925».mahalanobisThreshold`,
  `Papers.«arxiv-2402.11925».gaussian_mahalanobisDist_le_threshold_eq`,
  `Papers.«arxiv-2402.11925».strictMonoOn_mahalanobisThreshold`
- `Papers.«arxiv-2402.11925».mahalanobisRegion`,
  `Papers.«arxiv-2402.11925».isCompact_mahalanobisRegion`,
  `Papers.«arxiv-2402.11925».convex_mahalanobisRegion`,
  `Papers.«arxiv-2402.11925».svmOverlapThreshold`,
  `Papers.«arxiv-2402.11925».exists_isMaxOn_svmOverlapThreshold`,
  `Papers.«arxiv-2402.11925».svmOverlapThreshold_mono_pth`
- `Papers.«arxiv-2402.11925».empiricalErrorClarity`,
  `Papers.«arxiv-2402.11925».empiricalErrorRate`,
  `Papers.«arxiv-2402.11925».dnnEmpiricalThreshold`,
  `Papers.«arxiv-2402.11925».le_empiricalErrorClarity_dnnEmpiricalThreshold`,
  `Papers.«arxiv-2402.11925».dnnEmpiricalThreshold_anti_zth`

## Source correspondence

- `arXiv:2402.11925v1`, `subsection:threshold_design` (`eq:p_th(svm)`, `eq:delta_k`, `eq:R_c`,
  `eq:d_k`, `algorithm:threshold`, symmetric ACS region remark, `eq:joint_distribution`,
  `eq:p_th(dnn)`, `remark:parameter`)

## Formalization notes

In `arXiv:2402.11925v1` (`subsection:threshold_design`, display preceding `eq:delta_k`), the text
notes that `(δ_c^{(k)})²` follows a `χ²(k)` distribution, then writes
`𝒢(r; k) = Pr[δ_c^{(k)} ≤ r] = γ(k/2, r/2) / Γ(k/2)` before setting
`δ̄_c^{(k)} = √(𝒢⁻¹(p_th; k))` in `eq:delta_k`. Because `(δ_c^{(k)})² ~ χ²(k)`, the regularized
incomplete gamma formula `γ(k/2, r/2) / Γ(k/2)` is the CDF of the squared distance `(δ_c^{(k)})²`
(`gaussian_mahalanobisDist_sq_le_eq_chiSqCdf`), whereas `Pr[δ_c^{(k)} ≤ r] = 𝒢(r²; k)` for `r ≥ 0`
(`errata_eq11_unsquared_mahalanobis_ne_chiSqCdf`). Consequently, the square-root quantile formula
`δ̄_c^{(k)} = √(𝒢⁻¹(p_th; k))` in `eq:delta_k` achieves exact coverage `Pr[δ_c^{(k)} ≤ δ̄^{(k)}] =
p_th` (`gaussian_mahalanobisDist_le_threshold_eq`).
-/

public section

namespace Papers.arxiv_2402_11925

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Chi-Square CDF, Gaussian Mahalanobis Calibration, and Squared-Scale Discrepancy -/

/-- Cumulative distribution function `𝒢(r; k) = γ(k/2, r/2) / Γ(k/2)` of the chi-square
distribution with `k` degrees of freedom, expressed via `TauCeti.regularizedGamma`. -/
noncomputable def chiSqCdf (k : ℕ) (r : ℝ) : ℝ :=
  TauCeti.regularizedGamma ((k : ℝ) / 2) (r / 2)

theorem chiSqCdf_def (k : ℕ) (r : ℝ) :
    chiSqCdf k r = TauCeti.regularizedGamma ((k : ℝ) / 2) (r / 2) := by rfl

/-- Ratio representation `𝒢(r; k) = γ(k/2, r/2) / Γ(k/2)` in terms of the lower incomplete gamma
and Euler gamma functions. -/
theorem chiSqCdf_eq_div_Gamma (k : ℕ) (r : ℝ) :
    chiSqCdf k r = TauCeti.lowerIncompleteGamma ((k : ℝ) / 2) (r / 2) / Real.Gamma ((k : ℝ) / 2) :=
  by rw [chiSqCdf_def, TauCeti.regularizedGamma_eq_div]

/-- For `k ≥ 1`, `chiSqCdf k` coincides with the measure-theoretic CDF of
`TauCeti.Probability.chiSquaredMeasure k`. -/
theorem chiSqCdf_eq_cdf_chiSquaredMeasure {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    chiSqCdf k r = cdf (TauCeti.Probability.chiSquaredMeasure k) r := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [chiSqCdf_def, TauCeti.Probability.cdf_chiSquaredMeasure_eq hkpos]

/-- `chiSqCdf k` is continuous on `ℝ` for every `k : ℕ`. -/
theorem continuous_chiSqCdf (k : ℕ) : Continuous (chiSqCdf k) := by
  have hfun : chiSqCdf k = fun r ↦ TauCeti.regularizedGamma ((k : ℝ) / 2) (r / 2) :=
    funext (chiSqCdf_def k)
  rw [hfun]
  exact (TauCeti.continuous_regularizedGamma ((k : ℝ) / 2)).comp (continuous_id.div_const 2)

/-- For `k ≥ 1`, `chiSqCdf k` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_chiSqCdf {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (chiSqCdf k) (Set.Ici 0) := by
  have hk2 : 0 < (k : ℝ) / 2 := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    linarith
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [chiSqCdf_def, chiSqCdf_def]
  exact TauCeti.strictMonoOn_regularizedGamma hk2 (div_nonneg hr₁ zero_le_two)
    (div_nonneg hr₂ zero_le_two) (by linarith)

/-- `ProbabilityTheory.mahalanobisDist S μ` is continuous on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_mahalanobisDist {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (μ : EuclideanSpace ℝ (Fin k)) : Continuous (mahalanobisDist S μ) := by
  have hfun : mahalanobisDist S μ =
      fun x ↦ √⟪x - μ, Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (x - μ)⟫ := by
    ext x; rw [mahalanobisDist_def, mahalanobisForm_def, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  have hsub : Continuous fun x : EuclideanSpace ℝ (Fin k) ↦ x - μ :=
    continuous_id.sub continuous_const
  exact (hsub.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.comp hsub)).sqrt

/-- Under a `k`-variate Gaussian law `𝒩(μ, S)` with `k ≥ 1` and `S` positive definite, the event
that the squared Mahalanobis distance is at most `r` has exact probability `chiSqCdf k r`. -/
theorem gaussian_mahalanobisDist_sq_le_eq_chiSqCdf {k : ℕ} (hk : 1 ≤ k)
    (μ : EuclideanSpace ℝ (Fin k)) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (r : ℝ) :
    (multivariateGaussian μ S).real {x | mahalanobisDist S μ x ^ 2 ≤ r} = chiSqCdf k r := by
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ mahalanobisDist S μ x ^ 2
  have hf : Continuous f := (continuous_mahalanobisDist S μ).pow 2
  have hmap := map_mahalanobisDist_sq_multivariateGaussian hS μ
  rw [Fintype.card_fin] at hmap
  have hcdf := Measure.cdf_map (multivariateGaussian μ S) f hf.aemeasurable r
  change (multivariateGaussian μ S).real (f ⁻¹' Set.Iic r) = chiSqCdf k r
  rw [← hcdf, hmap, ← chiSqCdf_eq_cdf_chiSquaredMeasure hk r]

/-- For `r ≥ 0`, the unsquared Mahalanobis ball `{x | δ_c^{(k)}(x) ≤ r}` under `𝒩(μ, S)` has
Gaussian probability `chiSqCdf k (r²)`. -/
theorem gaussian_mahalanobisDist_le_eq_chiSqCdf_sq {k : ℕ} (hk : 1 ≤ k)
    (μ : EuclideanSpace ℝ (Fin k)) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {r : ℝ} (hr : 0 ≤ r) :
    (multivariateGaussian μ S).real {x | mahalanobisDist S μ x ≤ r} = chiSqCdf k (r ^ 2) := by
  have hset : {x : EuclideanSpace ℝ (Fin k) | mahalanobisDist S μ x ≤ r} =
      {x | mahalanobisDist S μ x ^ 2 ≤ r ^ 2} := by
    ext x; exact (sq_le_sq₀ (mahalanobisDist_nonneg S μ x) hr).symm
  rw [hset, gaussian_mahalanobisDist_sq_le_eq_chiSqCdf hk μ hS (r ^ 2)]

/-- Concrete `k = 2, r = 2` counterexample on `𝒩(0, I₂)` witnessing that `chiSqCdf 2 2 = 1 - e^{-1}`
differs from the unsquared Mahalanobis probability `Pr[δ ≤ 2] = 1 - e^{-2}`. -/
theorem errata_eq11_unsquared_mahalanobis_ne_chiSqCdf :
    chiSqCdf 2 2 = 1 - Real.exp (-1) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {x | mahalanobisDist (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ≤ 2} = 1 - Real.exp (-2) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {x | mahalanobisDist (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ≤ 2} ≠ chiSqCdf 2 2 := by
  have hc1 : chiSqCdf 2 2 = 1 - Real.exp (-1) := by
    have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have h2' : (2 : ℝ) / 2 = 1 := by norm_num
    rw [chiSqCdf_def, h2, h2', TauCeti.regularizedGamma_one zero_le_one]
  have hc2 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {x | mahalanobisDist (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ≤ 2} = 1 - Real.exp (-2) := by
    rw [gaussian_mahalanobisDist_le_eq_chiSqCdf_sq (by decide) 0 Matrix.PosDef.one zero_le_two,
      chiSqCdf_def]
    have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have h4 : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
    rw [h2, h4, TauCeti.regularizedGamma_one zero_le_two]
  refine ⟨hc1, hc2, ?_⟩
  rw [hc1, hc2]
  have hexp : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### 2. Chi-Square Quantile Threshold and Class-Independent Gaussian Coverage -/

/-- Scale-free Mahalanobis distance threshold `δ̄^{(k)} = √(𝒢⁻¹(p_th; k))` defined via the
square root of the `p_th`-quantile of `TauCeti.Probability.chiSquaredMeasure k`. -/
noncomputable def mahalanobisThreshold (k : ℕ) (pth : ℝ) : ℝ :=
  √((TauCeti.Probability.chiSquaredMeasure k).quantile pth)

theorem mahalanobisThreshold_def (k : ℕ) (pth : ℝ) :
    mahalanobisThreshold k pth = √((TauCeti.Probability.chiSquaredMeasure k).quantile pth) := by
  rfl

/-- `mahalanobisThreshold k pth` is nonnegative for all `k` and `pth`. -/
theorem mahalanobisThreshold_nonneg (k : ℕ) (pth : ℝ) : 0 ≤ mahalanobisThreshold k pth := by
  rw [mahalanobisThreshold_def]; exact Real.sqrt_nonneg _

private lemma continuous_cdf_chiSquaredMeasure {k : ℕ} (hk : 1 ≤ k) :
    Continuous (cdf (TauCeti.Probability.chiSquaredMeasure k)) := by
  have hfun : cdf (TauCeti.Probability.chiSquaredMeasure k) = chiSqCdf k :=
    funext fun r ↦ (chiSqCdf_eq_cdf_chiSquaredMeasure hk r).symm
  rw [hfun]; exact continuous_chiSqCdf k

private lemma quantile_chiSquaredMeasure_pos {k : ℕ} (hk : 1 ≤ k) {pth : ℝ}
    (hpth : pth ∈ Set.Ioo 0 1) :
    0 < (TauCeti.Probability.chiSquaredMeasure k).quantile pth := by
  rw [Measure.lt_quantile_iff _ hpth.1 hpth.2, ← chiSqCdf_eq_cdf_chiSquaredMeasure hk 0,
    chiSqCdf_def, zero_div, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
  exact hpth.1

/-- For `k ≥ 1` and `pth ∈ (0, 1)`, the Mahalanobis quantile threshold is strictly positive. -/
theorem mahalanobisThreshold_pos {k : ℕ} (hk : 1 ≤ k) {pth : ℝ} (hpth : pth ∈ Set.Ioo 0 1) :
    0 < mahalanobisThreshold k pth := by
  rw [mahalanobisThreshold_def]
  exact Real.sqrt_pos.mpr (quantile_chiSquaredMeasure_pos hk hpth)

/-- Squaring `mahalanobisThreshold k pth` recovers the `p_th`-quantile of `χ²(k)` for `k ≥ 1` and
`pth ∈ (0, 1)`. -/
theorem sq_mahalanobisThreshold {k : ℕ} (hk : 1 ≤ k) {pth : ℝ} (hpth : pth ∈ Set.Ioo 0 1) :
    mahalanobisThreshold k pth ^ 2 = (TauCeti.Probability.chiSquaredMeasure k).quantile pth := by
  rw [mahalanobisThreshold_def]
  exact Real.sq_sqrt (quantile_chiSquaredMeasure_pos hk hpth).le

/-- Evaluating `chiSqCdf k` at `mahalanobisThreshold k pth ^ 2` recovers `pth` for `k ≥ 1` and
`pth ∈ (0, 1)`. -/
theorem chiSqCdf_mahalanobisThreshold_sq {k : ℕ} (hk : 1 ≤ k) {pth : ℝ}
    (hpth : pth ∈ Set.Ioo 0 1) :
    chiSqCdf k (mahalanobisThreshold k pth ^ 2) = pth := by
  rw [sq_mahalanobisThreshold hk hpth, chiSqCdf_eq_cdf_chiSquaredMeasure hk]
  exact Measure.cdf_quantile _ (continuous_cdf_chiSquaredMeasure hk) hpth.1 hpth.2

/-- Exact class-independent Gaussian coverage: for any mean `μ ∈ ℝ^k` and positive definite
covariance `S` (`k ≥ 1`, `pth ∈ (0, 1)`), the `𝒩(μ, S)`-probability that the Mahalanobis distance
does not exceed `mahalanobisThreshold k pth` equals `pth`. -/
theorem gaussian_mahalanobisDist_le_threshold_eq {k : ℕ} (hk : 1 ≤ k)
    (μ : EuclideanSpace ℝ (Fin k)) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {pth : ℝ} (hpth : pth ∈ Set.Ioo 0 1) :
    (multivariateGaussian μ S).real
      {x | mahalanobisDist S μ x ≤ mahalanobisThreshold k pth} = pth := by
  rw [gaussian_mahalanobisDist_le_eq_chiSqCdf_sq hk μ hS (mahalanobisThreshold_nonneg k pth),
    chiSqCdf_mahalanobisThreshold_sq hk hpth]

/-- For `k ≥ 1`, `mahalanobisThreshold k` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_mahalanobisThreshold {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (mahalanobisThreshold k) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rw [mahalanobisThreshold_def, mahalanobisThreshold_def]
  exact Real.sqrt_lt_sqrt (quantile_chiSquaredMeasure_pos hk hp₁).le
    (Measure.strictMonoOn_quantile _ (continuous_cdf_chiSquaredMeasure hk) hp₁ hp₂ hp₁₂)

/-! ### 3. Truncated Mahalanobis Ellipsoids and SVM Overlap Distance Threshold -/

/-- Truncated Mahalanobis ellipsoid `ℛ_c = {x ∈ ℝ^k | δ_c(x) ≤ δ̄}` centered at `μ` with matrix
`S` and radius `δBar`. -/
def mahalanobisRegion {k : ℕ} (μ : EuclideanSpace ℝ (Fin k)) (S : Matrix (Fin k) (Fin k) ℝ)
    (δBar : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | mahalanobisDist S μ x ≤ δBar}

theorem mahalanobisRegion_def {k : ℕ} (μ : EuclideanSpace ℝ (Fin k))
    (S : Matrix (Fin k) (Fin k) ℝ) (δBar : ℝ) :
    mahalanobisRegion μ S δBar = {x | mahalanobisDist S μ x ≤ δBar} := by rfl

@[simp, grind =] theorem mem_mahalanobisRegion {k : ℕ} {μ : EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ} {δBar : ℝ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ mahalanobisRegion μ S δBar ↔ mahalanobisDist S μ x ≤ δBar := by rfl

/-- The ellipsoid center `μ` belongs to `mahalanobisRegion μ S δBar` whenever `0 ≤ δBar`. -/
theorem center_mem_mahalanobisRegion {k : ℕ} (μ : EuclideanSpace ℝ (Fin k))
    (S : Matrix (Fin k) (Fin k) ℝ) {δBar : ℝ} (hδ : 0 ≤ δBar) :
    μ ∈ mahalanobisRegion μ S δBar := by
  rw [mem_mahalanobisRegion, mahalanobisDist_self]; exact hδ

/-- `mahalanobisRegion μ S δBar` is nonempty whenever `0 ≤ δBar`. -/
theorem mahalanobisRegion_nonempty {k : ℕ} (μ : EuclideanSpace ℝ (Fin k))
    (S : Matrix (Fin k) (Fin k) ℝ) {δBar : ℝ} (hδ : 0 ≤ δBar) :
    (mahalanobisRegion μ S δBar).Nonempty :=
  ⟨μ, center_mem_mahalanobisRegion μ S hδ⟩

/-- `mahalanobisRegion μ S` is monotone in the radius cutoff `δBar`. -/
theorem mahalanobisRegion_mono {k : ℕ} (μ : EuclideanSpace ℝ (Fin k))
    (S : Matrix (Fin k) (Fin k) ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    mahalanobisRegion μ S δ₁ ⊆ mahalanobisRegion μ S δ₂ :=
  fun _ hx ↦ (mem_mahalanobisRegion.mp hx).trans hδ

private lemma mahalanobisDist_eq_norm_inv_cfcSqrt {k : ℕ} (μ : EuclideanSpace ℝ (Fin k))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin k)) :
    mahalanobisDist S μ x = ‖((CFC.sqrt S)⁻¹).toEuclideanLin (x - μ)‖ := by
  rw [mahalanobisDist_def, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS (x - μ),
    Real.sqrt_sq (norm_nonneg _)]

/-- For positive definite `S`, the truncated Mahalanobis ellipsoid `mahalanobisRegion μ S δBar` is
compact in `EuclideanSpace ℝ (Fin k)`. -/
theorem isCompact_mahalanobisRegion {k : ℕ} (μ : EuclideanSpace ℝ (Fin k))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (δBar : ℝ) :
    IsCompact (mahalanobisRegion μ S δBar) := by
  have hR : ((CFC.sqrt S)⁻¹).PosDef := posDef_inv_cfcSqrt hS
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((CFC.sqrt S)⁻¹).toEuclideanCLE hR.det_pos.ne'
  have himg : mahalanobisRegion μ S δBar =
      (fun z ↦ e.symm z + μ) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) δBar := by
    ext x
    rw [mem_mahalanobisRegion, mahalanobisDist_eq_norm_inv_cfcSqrt μ hS x]
    have he : ∀ v, ((CFC.sqrt S)⁻¹).toEuclideanLin v = e v :=
      fun v ↦ (Matrix.toEuclideanCLE_apply ((CFC.sqrt S)⁻¹) hR.det_pos.ne' v).symm
    rw [he (x - μ)]
    refine ⟨fun hx ↦ ⟨e (x - μ), by rwa [Metric.mem_closedBall, dist_zero_right], by simp⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rw [add_sub_cancel_right, e.apply_symm_apply]
    rwa [Metric.mem_closedBall, dist_zero_right] at hz
  rw [himg]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) δBar).image
    (e.symm.continuous.add continuous_const)

/-- For positive definite `S`, the truncated Mahalanobis ellipsoid `mahalanobisRegion μ S δBar` is
convex. -/
theorem convex_mahalanobisRegion {k : ℕ} (μ : EuclideanSpace ℝ (Fin k))
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (δBar : ℝ) :
    Convex ℝ (mahalanobisRegion μ S δBar) := by
  intro x hx y hy a b ha hb hab
  rw [mem_mahalanobisRegion, mahalanobisDist_eq_norm_inv_cfcSqrt μ hS] at hx hy ⊢
  let L := ((CFC.sqrt S)⁻¹).toEuclideanLin
  have haff : a • x + b • y - μ = a • (x - μ) + b • (y - μ) := by
    calc a • x + b • y - μ = a • x + b • y - (a + b) • μ := by rw [hab, one_smul]
      _ = a • (x - μ) + b • (y - μ) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc ‖L (a • x + b • y - μ)‖
      = ‖a • L (x - μ) + b • L (y - μ)‖ := by rw [haff, map_add, map_smul, map_smul]
    _ ≤ ‖a • L (x - μ)‖ + ‖b • L (y - μ)‖ := norm_add_le _ _
    _ = a * ‖L (x - μ)‖ + b * ‖L (y - μ)‖ := by
          rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
    _ ≤ a * δBar + b * δBar := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
    _ = δBar := by rw [← add_mul, hab, one_mul]

/-- Binary SVM clarity threshold `β̄^{(k)} = sup_{x ∈ ℛ₀ ∩ ℛ₁} |⟨w, x⟩ + b| / ‖w‖` over the
overlapping Mahalanobis confidence region `ℛ₀ ∩ ℛ₁` at quantile level `pth`. -/
noncomputable def svmOverlapThreshold {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin k)) (S₀ : Matrix (Fin k) (Fin k) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin k)) (S₁ : Matrix (Fin k) (Fin k) ℝ) (pth : ℝ) : ℝ :=
  sSup (svmClarity w b ''
    (mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k pth) ∩
      mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k pth)))

theorem svmOverlapThreshold_def {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin k)) (S₀ : Matrix (Fin k) (Fin k) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin k)) (S₁ : Matrix (Fin k) (Fin k) ℝ) (pth : ℝ) :
    svmOverlapThreshold w b μ₀ S₀ μ₁ S₁ pth =
      sSup (svmClarity w b ''
        (mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k pth) ∩
          mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k pth))) := by rfl

/-- When `S₀, S₁` are positive definite and the truncated ellipsoid overlap `ℛ₀ ∩ ℛ₁` is
nonempty, `svmOverlapThreshold` is attained as a maximum of `svmClarity w b` on `ℛ₀ ∩ ℛ₁`. -/
theorem exists_isMaxOn_svmOverlapThreshold {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    {μ₀ : EuclideanSpace ℝ (Fin k)} {S₀ : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosDef)
    {μ₁ : EuclideanSpace ℝ (Fin k)} {S₁ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosDef)
    {pth : ℝ}
    (hne : (mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k pth) ∩
      mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k pth)).Nonempty) :
    ∃ xStar ∈ mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k pth) ∩
        mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k pth),
      IsMaxOn (svmClarity w b)
        (mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k pth) ∩
          mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k pth)) xStar ∧
      svmClarity w b xStar = svmOverlapThreshold w b μ₀ S₀ μ₁ S₁ pth := by
  let R := mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k pth) ∩
    mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k pth)
  have hcomp : IsCompact R := (isCompact_mahalanobisRegion μ₀ hS₀ _).inter_right
    (isCompact_mahalanobisRegion μ₁ hS₁ _).isClosed
  obtain ⟨xStar, hxStar, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_svmClarity w b).continuousOn
  have hgreat : IsGreatest (svmClarity w b '' R) (svmClarity w b xStar) :=
    ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  exact ⟨xStar, hxStar, hmax, by rw [svmOverlapThreshold_def]; exact hgreat.csSup_eq.symm⟩

/-- `svmOverlapThreshold` is nonnegative whenever `S₀, S₁` are positive definite. -/
theorem svmOverlapThreshold_nonneg {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    {μ₀ : EuclideanSpace ℝ (Fin k)} {S₀ : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosDef)
    {μ₁ : EuclideanSpace ℝ (Fin k)} {S₁ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosDef)
    (pth : ℝ) :
    0 ≤ svmOverlapThreshold w b μ₀ S₀ μ₁ S₁ pth := by
  by_cases hne : (mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k pth) ∩
      mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k pth)).Nonempty
  · obtain ⟨xStar, -, -, heq⟩ := exists_isMaxOn_svmOverlapThreshold w b hS₀ hS₁ hne
    rw [← heq]; exact svmClarity_nonneg w b xStar
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [svmOverlapThreshold_def, hne]

/-- Increasing the confidence level `p₁ ≤ p₂` in `(0, 1)` monotonically increases
`svmOverlapThreshold` whenever the `p₁`-overlap region is nonempty. -/
theorem svmOverlapThreshold_mono_pth {k : ℕ} (hk : 1 ≤ k) (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    {μ₀ : EuclideanSpace ℝ (Fin k)} {S₀ : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosDef)
    {μ₁ : EuclideanSpace ℝ (Fin k)} {S₁ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosDef)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioo 0 1) (hp₂ : p₂ ∈ Set.Ioo 0 1) (hp : p₁ ≤ p₂)
    (hne₁ : (mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k p₁) ∩
      mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k p₁)).Nonempty) :
    svmOverlapThreshold w b μ₀ S₀ μ₁ S₁ p₁ ≤ svmOverlapThreshold w b μ₀ S₀ μ₁ S₁ p₂ := by
  have hδ : mahalanobisThreshold k p₁ ≤ mahalanobisThreshold k p₂ :=
    (strictMonoOn_mahalanobisThreshold hk).monotoneOn hp₁ hp₂ hp
  have hsub : mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k p₁) ∩
      mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k p₁) ⊆
      mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k p₂) ∩
      mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k p₂) :=
    Set.inter_subset_inter (mahalanobisRegion_mono μ₀ S₀ hδ) (mahalanobisRegion_mono μ₁ S₁ hδ)
  obtain ⟨x₂, -, hmax₂, -⟩ := exists_isMaxOn_svmOverlapThreshold w b hS₀ hS₁ (hne₁.mono hsub)
  rw [svmOverlapThreshold_def, svmOverlapThreshold_def]
  exact csSup_le_csSup
    ⟨svmClarity w b x₂, by rintro _ ⟨y, hy, rfl⟩; exact hmax₂ hy⟩
    (hne₁.image (svmClarity w b)) (Set.image_mono hsub)

/-- Monotonicity of the ambiguous classified sample set `acsNext` with respect to the SVM
confidence parameter `p₁ ≤ p₂` in `(0, 1)`. -/
theorem acsNext_svmOverlapThreshold_mono_pth {M k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin M))
    (β : Fin M → ℝ) (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    {μ₀ : EuclideanSpace ℝ (Fin k)} {S₀ : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosDef)
    {μ₁ : EuclideanSpace ℝ (Fin k)} {S₁ : Matrix (Fin k) (Fin k) ℝ} (hS₁ : S₁.PosDef)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioo 0 1) (hp₂ : p₂ ∈ Set.Ioo 0 1) (hp : p₁ ≤ p₂)
    (hne₁ : (mahalanobisRegion μ₀ S₀ (mahalanobisThreshold k p₁) ∩
      mahalanobisRegion μ₁ S₁ (mahalanobisThreshold k p₁)).Nonempty) :
    acsNext S β (svmOverlapThreshold w b μ₀ S₀ μ₁ S₁ p₁) ⊆
      acsNext S β (svmOverlapThreshold w b μ₀ S₀ μ₁ S₁ p₂) :=
  acsNext_mono_threshold S β (svmOverlapThreshold_mono_pth hk w b hS₀ hS₁ hp₁ hp₂ hp hne₁)

/-! ### 4. Multi-Class DNN Empirical Error-Clarity Threshold -/

/-- Joint empirical fraction `z^{(k)}(t) = |{m ∈ S : ĉ_m ≠ c_m ∧ β_m ≥ t}| / |S|` of samples in
`S` that are misclassified while having clarity at least `t`. -/
noncomputable def empiricalErrorClarity {M C : ℕ} (S : Finset (Fin M)) (cHat c : Fin M → Fin C)
    (β : Fin M → ℝ) (t : ℝ) : ℝ :=
  (#(S.filter (fun m ↦ cHat m ≠ c m ∧ t ≤ β m)) : ℝ) / (#S : ℝ)

/-- Overall empirical misclassification rate `|{m ∈ S : ĉ_m ≠ c_m}| / |S|` on `S`. -/
noncomputable def empiricalErrorRate {M C : ℕ} (S : Finset (Fin M))
    (cHat c : Fin M → Fin C) : ℝ :=
  (#(S.filter (fun m ↦ cHat m ≠ c m)) : ℝ) / (#S : ℝ)

/-- Multi-class DNN clarity threshold `β̄^{(k)} = sup {t ∈ ℝ | z^{(k)}(t) ≥ z_th}`. -/
noncomputable def dnnEmpiricalThreshold {M C : ℕ} (S : Finset (Fin M)) (cHat c : Fin M → Fin C)
    (β : Fin M → ℝ) (zth : ℝ) : ℝ :=
  sSup {t : ℝ | zth ≤ empiricalErrorClarity S cHat c β t}

theorem empiricalErrorClarity_def {M C : ℕ} (S : Finset (Fin M)) (cHat c : Fin M → Fin C)
    (β : Fin M → ℝ) (t : ℝ) :
    empiricalErrorClarity S cHat c β t =
      (#(S.filter (fun m ↦ cHat m ≠ c m ∧ t ≤ β m)) : ℝ) / (#S : ℝ) := by rfl

theorem empiricalErrorRate_def {M C : ℕ} (S : Finset (Fin M)) (cHat c : Fin M → Fin C) :
    empiricalErrorRate S cHat c = (#(S.filter (fun m ↦ cHat m ≠ c m)) : ℝ) / (#S : ℝ) := by rfl

theorem dnnEmpiricalThreshold_def {M C : ℕ} (S : Finset (Fin M)) (cHat c : Fin M → Fin C)
    (β : Fin M → ℝ) (zth : ℝ) :
    dnnEmpiricalThreshold S cHat c β zth =
      sSup {t : ℝ | zth ≤ empiricalErrorClarity S cHat c β t} := by rfl

/-- `empiricalErrorClarity S cHat c β t` lies in `[0, 1]` on every nonempty sample set `S`. -/
theorem empiricalErrorClarity_mem_Icc {M C : ℕ} {S : Finset (Fin M)} (hS : S.Nonempty)
    (cHat c : Fin M → Fin C) (β : Fin M → ℝ) (t : ℝ) :
    empiricalErrorClarity S cHat c β t ∈ Set.Icc 0 1 := by
  rw [empiricalErrorClarity_def]
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hSpos.le, (div_le_one hSpos).mpr ?_⟩
  exact_mod_cast Finset.card_filter_le S _

/-- `empiricalErrorClarity S cHat c β` is antitone (monotone non-increasing) in the clarity
cutoff `t`. -/
theorem empiricalErrorClarity_antitone {M C : ℕ} (S : Finset (Fin M)) (cHat c : Fin M → Fin C)
    (β : Fin M → ℝ) : Antitone (empiricalErrorClarity S cHat c β) := by
  intro t₁ t₂ ht
  rw [empiricalErrorClarity_def, empiricalErrorClarity_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : S.filter (fun m ↦ cHat m ≠ c m ∧ t₂ ≤ β m) ⊆
      S.filter (fun m ↦ cHat m ≠ c m ∧ t₁ ≤ β m) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1, ht.trans hm.2.2⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma exists_mem_setOf_le_empiricalErrorClarity_eq_Iic {M C : ℕ} {S : Finset (Fin M)}
    (hS : S.Nonempty) (cHat c : Fin M → Fin C) (β : Fin M → ℝ) {zth : ℝ}
    (hz0 : 0 < zth) (hz1 : zth ≤ empiricalErrorRate S cHat c) :
    ∃ mStar ∈ S, cHat mStar ≠ c mStar ∧
      {t : ℝ | zth ≤ empiricalErrorClarity S cHat c β t} = Set.Iic (β mStar) := by
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  let E := S.filter (fun m ↦ cHat m ≠ c m)
  have hEne : E.Nonempty := by
    by_contra hEempty
    rw [Finset.not_nonempty_iff_eq_empty] at hEempty
    have hrate0 : empiricalErrorRate S cHat c = 0 := by simp [empiricalErrorRate_def, E, hEempty]
    linarith
  let t₀ := E.inf' hEne β
  obtain ⟨m₀, hm₀E, hm₀eq⟩ := Finset.exists_mem_eq_inf' hEne β
  have ht₀Clarity : empiricalErrorClarity S cHat c β t₀ = empiricalErrorRate S cHat c := by
    rw [empiricalErrorClarity_def, empiricalErrorRate_def]
    congr 3
    ext m
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hmS
    exact and_iff_left_iff_imp.mpr fun hne ↦ Finset.inf'_le β (Finset.mem_filter.mpr ⟨hmS, hne⟩)
  let V := E.filter (fun m ↦ zth ≤ empiricalErrorClarity S cHat c β (β m))
  have hVne : V.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀E, by
    rw [← hm₀eq, ht₀Clarity]; exact hz1⟩⟩
  obtain ⟨mStar, hmStarV, hmStarMax⟩ := Finset.exists_max_image V β hVne
  have hmStarE : mStar ∈ E := (Finset.mem_filter.mp hmStarV).1
  have hmStarGe : zth ≤ empiricalErrorClarity S cHat c β (β mStar) :=
    (Finset.mem_filter.mp hmStarV).2
  refine ⟨mStar, (Finset.mem_filter.mp hmStarE).1, (Finset.mem_filter.mp hmStarE).2, ?_⟩
  ext t
  change zth ≤ empiricalErrorClarity S cHat c β t ↔ t ∈ Set.Iic (β mStar)
  rw [Set.mem_Iic]
  constructor
  · intro ht
    let Ft := S.filter (fun m ↦ cHat m ≠ c m ∧ t ≤ β m)
    have hFtne : Ft.Nonempty := by
      by_contra hFempty
      rw [Finset.not_nonempty_iff_eq_empty] at hFempty
      have h0 : empiricalErrorClarity S cHat c β t = 0 := by
        simp [empiricalErrorClarity_def, Ft, hFempty]
      linarith
    obtain ⟨m₁, hm₁Ft, hm₁eq⟩ := Finset.exists_mem_eq_inf' hFtne β
    have htle : t ≤ β m₁ := (Finset.mem_filter.mp hm₁Ft).2.2
    have hsub : Ft ⊆ S.filter (fun m ↦ cHat m ≠ c m ∧ β m₁ ≤ β m) := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hm'.1, hm'.2.1, hm₁eq ▸ Finset.inf'_le β hm⟩
    have hm₁Clarity : zth ≤ empiricalErrorClarity S cHat c β (β m₁) :=
      ht.trans <| by
        rw [empiricalErrorClarity_def, empiricalErrorClarity_def]
        refine div_le_div_of_nonneg_right ?_ hSpos.le
        exact_mod_cast Finset.card_le_card hsub
    have hm₁V : m₁ ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm₁Ft).1, (Finset.mem_filter.mp hm₁Ft).2.1⟩,
        hm₁Clarity⟩
    exact htle.trans (hmStarMax m₁ hm₁V)
  · intro ht
    exact hmStarGe.trans (empiricalErrorClarity_antitone S cHat c β ht)

/-- Nonemptiness of the feasible cutoff set `{t | zth ≤ empiricalErrorClarity S cHat c β t}` for
`zth ∈ (0, empiricalErrorRate S cHat c]`. -/
theorem nonempty_dnnThresholdSet {M C : ℕ} {S : Finset (Fin M)} (hS : S.Nonempty)
    (cHat c : Fin M → Fin C) (β : Fin M → ℝ) {zth : ℝ}
    (hzth : zth ∈ Set.Ioc 0 (empiricalErrorRate S cHat c)) :
    {t : ℝ | zth ≤ empiricalErrorClarity S cHat c β t}.Nonempty := by
  obtain ⟨mStar, -, -, hset⟩ :=
    exists_mem_setOf_le_empiricalErrorClarity_eq_Iic hS cHat c β hzth.1 hzth.2
  rw [hset]; exact ⟨β mStar, le_rfl⟩

/-- Upper-boundedness of `{t | zth ≤ empiricalErrorClarity S cHat c β t}` whenever `0 < zth`. -/
theorem bddAbove_dnnThresholdSet {M C : ℕ} (S : Finset (Fin M)) (cHat c : Fin M → Fin C)
    (β : Fin M → ℝ) {zth : ℝ} (hz0 : 0 < zth) :
    BddAbove {t : ℝ | zth ≤ empiricalErrorClarity S cHat c β t} := by
  by_cases hS : S.Nonempty
  · refine ⟨S.sup' hS β, fun t ht ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hempty : S.filter (fun m ↦ cHat m ≠ c m ∧ t ≤ β m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hmS hcond
      exact not_le_of_gt ((Finset.le_sup' β hmS).trans_lt hgt) hcond.2
    have h0 : empiricalErrorClarity S cHat c β t = 0 := by
      simp [empiricalErrorClarity_def, hempty]
    linarith [show zth ≤ empiricalErrorClarity S cHat c β t from ht]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hempty : {t : ℝ | zth ≤ empiricalErrorClarity S cHat c β t} = ∅ := by
      ext t; simp [empiricalErrorClarity_def, hS, not_le_of_gt hz0]
    rw [hempty]; exact bddAbove_empty

/-- Exact attainment and optimality of `dnnEmpiricalThreshold`: for `S` nonempty and
`zth ∈ (0, empiricalErrorRate S cHat c]`, the supremum threshold achieves `zth ≤ z^{(k)}(β̄)`,
every strictly larger cutoff falls strictly below `zth`, and `β̄ = β m` for some misclassified
sample `m ∈ S`. -/
theorem le_empiricalErrorClarity_dnnEmpiricalThreshold {M C : ℕ} {S : Finset (Fin M)}
    (hS : S.Nonempty) (cHat c : Fin M → Fin C) (β : Fin M → ℝ) {zth : ℝ}
    (hzth : zth ∈ Set.Ioc 0 (empiricalErrorRate S cHat c)) :
    zth ≤ empiricalErrorClarity S cHat c β (dnnEmpiricalThreshold S cHat c β zth) ∧
      (∀ t : ℝ, dnnEmpiricalThreshold S cHat c β zth < t →
        empiricalErrorClarity S cHat c β t < zth) ∧
      ∃ m ∈ S, cHat m ≠ c m ∧ dnnEmpiricalThreshold S cHat c β zth = β m := by
  obtain ⟨mStar, hmS, hmNe, hset⟩ :=
    exists_mem_setOf_le_empiricalErrorClarity_eq_Iic hS cHat c β hzth.1 hzth.2
  have hval : dnnEmpiricalThreshold S cHat c β zth = β mStar := by
    rw [dnnEmpiricalThreshold_def, hset, csSup_Iic]
  refine ⟨?_, ?_, mStar, hmS, hmNe, hval⟩
  · have hmem : β mStar ∈ {t : ℝ | zth ≤ empiricalErrorClarity S cHat c β t} := by
      rw [hset]; exact le_rfl
    simpa [hval] using hmem
  · intro t ht
    by_contra hge; push Not at hge
    have htmem : t ∈ Set.Iic (β mStar) := hset ▸ hge
    linarith [hval ▸ ht, Set.mem_Iic.mp htmem]

/-- Increasing the allowable error threshold `0 < z₁ ≤ z₂ ≤ empiricalErrorRate S cHat c`
monotonically decreases `dnnEmpiricalThreshold`. -/
theorem dnnEmpiricalThreshold_anti_zth {M C : ℕ} {S : Finset (Fin M)} (hS : S.Nonempty)
    (cHat c : Fin M → Fin C) (β : Fin M → ℝ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ ≤ z₂)
    (hz₂ : z₂ ≤ empiricalErrorRate S cHat c) :
    dnnEmpiricalThreshold S cHat c β z₂ ≤ dnnEmpiricalThreshold S cHat c β z₁ := by
  rw [dnnEmpiricalThreshold_def, dnnEmpiricalThreshold_def]
  exact csSup_le_csSup (bddAbove_dnnThresholdSet S cHat c β hz₁)
    (nonempty_dnnThresholdSet hS cHat c β ⟨lt_of_lt_of_le hz₁ hz₁₂, hz₂⟩)
    fun _ ht ↦ hz₁₂.trans ht

/-- Increasing `zth` (`0 < z₁ ≤ z₂ ≤ empiricalErrorRate S cHat c`) shrinks the ambiguous
classified sample set `acsNext` selected for subsequent feature offloading. -/
theorem acsNext_dnnEmpiricalThreshold_anti_zth {M C : ℕ} {S : Finset (Fin M)} (hS : S.Nonempty)
    (cHat c : Fin M → Fin C) (β : Fin M → ℝ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ ≤ z₂)
    (hz₂ : z₂ ≤ empiricalErrorRate S cHat c) :
    acsNext S β (dnnEmpiricalThreshold S cHat c β z₂) ⊆
      acsNext S β (dnnEmpiricalThreshold S cHat c β z₁) :=
  acsNext_mono_threshold S β (dnnEmpiricalThreshold_anti_zth hS cHat c β hz₁ hz₁₂ hz₂)

end Papers.arxiv_2402_11925
