module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Cuonzo and Nina Deliu, "Conformal Prediction Intervals with Tail-Specific Guarantees",
arXiv:2606.18199v1 (2026-06-16), https://arxiv.org/abs/2606.18199v1. Original paper copyright
(c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_18199.Adaptive
public import Papers.arxiv_2606_18199.Exchangeable

import TauCeti.Probability.Quantile.Map

/-!
# Financial Forecasting and Tail-Calibrated Conformal Value-at-Risk

Formalization of Section 6 ("An Application to Financial Forecasting", lines 1590–1678 of
`main.tex`, `\label{sec: app}`) from `arXiv:2606.18199`
(2026-06-16): conditional and marginal Value-at-Risk, location-scale quantile scaling, conformal
VaR estimators across all four one-sided score families, finite-sample exchangeable tail-risk
bounds, online non-exchangeable ACI/DtACI VaR exceedance control, and a separation witness against
classical two-sided conformal prediction.

## Main declarations

- **Conditional & marginal VaR**: `Papers.«arxiv-2606.18199».condVaR`,
  `Papers.«arxiv-2606.18199».condVaR_eq_sInf_cdf`,
  `Papers.«arxiv-2606.18199».cdf_condDistrib_ae_eq_condExp`,
  `Papers.«arxiv-2606.18199».measureReal_Iio_condVaR_le`,
  `Papers.«arxiv-2606.18199».measureReal_lt_marginalVaR_le`,
  `Papers.«arxiv-2606.18199».locationScale_quantile_eq`.
- **Conformal VaR estimators**:
  `Papers.«arxiv-2606.18199».lt_iff_not_mem_splitConformalSet_of_eq_Ici`,
  `Papers.«arxiv-2606.18199».conformalVaRResidual`,
  `Papers.«arxiv-2606.18199».conformalVaRStdResidual`,
  `Papers.«arxiv-2606.18199».conformalVaRTruncQuantile`,
  `Papers.«arxiv-2606.18199».conformalVaRSignedQuantile`,
  and ray/interval/exceedance characterizations for all four score families.
- **Finite-sample exchangeable VaR bounds**:
  `Papers.«arxiv-2606.18199».measureReal_lt_var_le_of_eq_Ici`,
  `Papers.«arxiv-2606.18199».measureReal_lt_var_ge_of_eq_Ici_of_ae_injective`,
  `Papers.«arxiv-2606.18199».measureReal_prod_lt_var_le_of_eq_Ici`,
  `Papers.«arxiv-2606.18199».measureReal_prod_lt_var_ge_of_eq_Ici_of_ae_injective`,
  `Papers.«arxiv-2606.18199».simultaneous_tail_and_intersection_bounds_of_Ici_Iic`, and both
  fixed- and random-predictor instantiations `measureReal_lt_conformalVaR*` and
  `measureReal_prod_lt_conformalVaR*`.
- **Online adaptive ACI & DtACI VaR exceedance control**:
  `Papers.«arxiv-2606.18199».indicator_Iio_eq_aciErr_of_splitConformalSet_eq_Ici`,
  `Papers.«arxiv-2606.18199».indicator_lt_conformalQuantile_eq_aciErr`,
  `Papers.«arxiv-2606.18199».abs_mean_aci_conformalVaR_exceedance_sub_le`,
  `Papers.«arxiv-2606.18199».abs_mean_aci_score_exceedance_sub_le`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_aci_conformalVaR_exceedance`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_aci_score_exceedance`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_dtaci_conformalVaR_exceedance`,
  `Papers.«arxiv-2606.18199».ae_tendsto_mean_dtaci_score_exceedance`.
- **Comparative separation witness**:
  `Papers.«arxiv-2606.18199».exists_twoSided_conformal_var_undercoverage_vs_tailCalibrated`.

## Source correspondence

From `main.tex` Section 6 (`\label{sec: app}`):

- Conditional/marginal VaR (`condVaR`, `condVaR_eq_sInf_cdf`, `cdf_condDistrib_ae_eq_condExp`,
  `measureReal_Iio_condVaR_le`, `measureReal_lt_marginalVaR_le`) and GARCH(1,1)-t location-scale
  quantile scaling (`locationScale_quantile_eq`).
- Conformal VaR estimators (`conformalVaRResidual`, `conformalVaRStdResidual`,
  `conformalVaRTruncQuantile`, `conformalVaRSignedQuantile`), finite-sample exchangeable tail
  bounds (`measureReal_lt_conformalVaR*`, `measureReal_prod_lt_conformalVaR*`), and simultaneous
  tail/intersection coverage (`simultaneous_tail_and_intersection_bounds_of_Ici_Iic`).
- Online ACI/DtACI VaR control (`abs_mean_aci_conformalVaR_exceedance_sub_le`,
  `ae_tendsto_mean_aci_conformalVaR_exceedance`, `ae_tendsto_mean_dtaci_conformalVaR_exceedance`)
  and comparative separation (`exists_twoSided_conformal_var_undercoverage_vs_tailCalibrated`).

-/

@[expose] public section

namespace Papers.arxiv_2606_18199

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

/-! ### 1. Conditional & Marginal Value-at-Risk (`Measure.quantile`) -/

section ConditionalVaR

variable {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]

/-- Conditional Value-at-Risk at level `αLo` for a real-valued return `Y : Ω → ℝ` given a
sub-`σ`-algebra `m` on `(Ω, m₀, P)`: the `αLo`-quantile of the regular conditional distribution
`condDistrib Y id P ω`. -/
noncomputable def condVaR (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (αLo : ℝ) (ω : Ω) : ℝ :=
  (@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id P _ ω).quantile αLo

theorem condVaR_def (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (αLo : ℝ) (ω : Ω) :
    condVaR m P Y αLo ω = (@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id P _ ω).quantile αLo :=
  rfl

@[simp, grind =]
theorem condVaR_apply (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (αLo : ℝ) (ω : Ω) :
    condVaR m P Y αLo ω = (@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id P _ ω).quantile αLo :=
  rfl

/-- Explicit CDF-infimum characterization of conditional Value-at-Risk:
`sInf {x : ℝ | αLo ≤ (@condDistrib ... ω).real (Iic x)}`. -/
theorem condVaR_eq_sInf_cdf (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (αLo : ℝ) (ω : Ω) :
    condVaR m P Y αLo ω =
      sInf {x : ℝ | αLo ≤ (@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id P _ ω).real (Iic x)} := by
  rw [condVaR_def, Measure.quantile_def]
  simp_rw [cdf_eq_real]

/-- For each cutoff `x : ℝ`, the conditional CDF of `Y` via `condDistrib` agrees `P`-almost surely
with the conditional probability `P⟦Y ⁻¹' Iic x | m⟧` whenever `m ≤ m₀` and `Y` is measurable. -/
theorem cdf_condDistrib_ae_eq_condExp (hm : m ≤ m₀) (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    (fun ω ↦ (@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id P _ ω).real (Iic x)) =ᵐ[P]
      P⟦Y ⁻¹' Iic x | m⟧ := by
  have h := @condDistrib_ae_eq_condExp Ω Ω ℝ _ _ _ m₀ P _ id Y m (Iic x)
    (measurable_id'' hm) hY measurableSet_Iic
  simpa only [MeasurableSpace.comap_id, id_eq] using h

/-- For `0 < αLo`, the conditional probability under `condDistrib` of falling strictly below
`condVaR m P Y αLo ω` never exceeds `αLo`. -/
theorem measureReal_Iio_condVaR_le (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) {αLo : ℝ} (hα : 0 < αLo) (ω : Ω) :
    (@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id P _ ω).real (Iio (condVaR m P Y αLo ω)) ≤ αLo := by
  rw [condVaR_apply]
  exact Measure.measureReal_Iio_quantile_le _ hα

end ConditionalVaR

section MarginalAndLocationScaleVaR

/-- For `0 < αLo` and an `AEMeasurable` return `Y`, the marginal probability of falling strictly
below the marginal Value-at-Risk `(P.map Y).quantile αLo` is at most `αLo`. -/
theorem measureReal_lt_marginalVaR_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {αLo : ℝ} (hα : 0 < αLo) :
    P.real {ω | Y ω < (P.map Y).quantile αLo} ≤ αLo := by
  have hprob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hpre : {ω | Y ω < (P.map Y).quantile αLo} = Y ⁻¹' Iio ((P.map Y).quantile αLo) := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hY measurableSet_Iio]
  exact Measure.measureReal_Iio_quantile_le (P.map Y) hα

/-- Location-scale / GARCH-t VaR quantile scaling: for any probability measure `ν` on `ℝ`,
location `μ : ℝ`, positive scale `0 < σ`, and level `αLo ∈ (0, 1)`, the `αLo`-quantile of
`z ↦ μ + σ * z` equals `μ + σ * ν.quantile αLo`. -/
theorem locationScale_quantile_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (μ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {αLo : ℝ} (hα : αLo ∈ Ioo (0 : ℝ) 1) :
    (ν.map (fun z ↦ μ + σ * z)).quantile αLo = μ + σ * ν.quantile αLo :=
  Measure.quantile_map_of_monotone
    (fun _ _ h ↦ add_le_add_right (mul_le_mul_of_nonneg_left h hσ.le) μ)
    (continuous_const.add (continuous_const.mul continuous_id)) hα.1 hα.2

end MarginalAndLocationScaleVaR

/-! ### 2. Conformal Value-at-Risk estimators `L_{n+1}` -/

section ConformalVaREstimators

private lemma conformalQuantile_eq_coe_toReal {α : ℝ} {n : ℕ} (s : Fin n → ℝ)
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    conformalQuantile α s = ((conformalQuantile α s).toReal : EReal) := by
  rw [conformalQuantile_eq_coe_of_mem_Ico s hα.1 hα.2, EReal.toReal_coe]

/-- When a lower split conformal prediction set equals the closed ray `[L, ∞)`, falling strictly
below `L` is equivalent to falling outside the split conformal prediction set. -/
theorem lt_iff_not_mem_splitConformalSet_of_eq_Ici {𝒳 : Type*} {sL : 𝒳 → ℝ → ℝ} {n : ℕ}
    {cal : Fin n → 𝒳 × ℝ} {x : 𝒳} {αLo L : ℝ}
    (hIci : splitConformalSet sL cal x αLo = Set.Ici L) (y : ℝ) :
    y < L ↔ y ∉ splitConformalSet sL cal x αLo := by
  rw [hIci, Set.mem_Ici, not_le]

variable {𝒳 : Type*}

/-- Conformal Value-at-Risk estimator `fhat x - q_L` for `lowerResidualScore fhat`. -/
noncomputable def conformalVaRResidual (fhat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳)
    (αLo : ℝ) : ℝ :=
  fhat x - (conformalQuantile αLo (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2)).toReal

theorem conformalVaRResidual_def (fhat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳)
    (αLo : ℝ) :
    conformalVaRResidual fhat cal x αLo = fhat x -
      (conformalQuantile αLo (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2)).toReal := rfl

@[simp, grind =]
theorem conformalVaRResidual_apply (fhat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳)
    (αLo : ℝ) :
    conformalVaRResidual fhat cal x αLo = fhat x -
      (conformalQuantile αLo (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2)).toReal := rfl

/-- On `[1 / (n + 1), 1)`, the lower residual conformal set is `[conformalVaRResidual ..., ∞)`. -/
theorem splitConformalSet_lowerResidualScore_eq_Ici_conformalVaR (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitConformalSet (lowerResidualScore fhat) cal x αLo =
      Set.Ici (conformalVaRResidual fhat cal x αLo) :=
  splitConformalSet_lowerResidualScore_eq_Ici fhat cal x (conformalQuantile_eq_coe_toReal _ hαLo)

/-- On `[1 / (n + 1), 1)`, `y < conformalVaRResidual ...` iff `y` falls outside the lower
residual split conformal set. -/
theorem lt_conformalVaRResidual_iff_not_mem_splitConformalSet (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (y : ℝ) :
    y < conformalVaRResidual fhat cal x αLo ↔
      y ∉ splitConformalSet (lowerResidualScore fhat) cal x αLo :=
  lt_iff_not_mem_splitConformalSet_of_eq_Ici
    (splitConformalSet_lowerResidualScore_eq_Ici_conformalVaR fhat cal x hαLo) y

/-- Residual intersection interval expressed with `conformalVaRResidual` as lower endpoint. -/
theorem splitIntersectionSet_residual_eq_Icc_conformalVaR (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitIntersectionSet (lowerResidualScore fhat) (upperResidualScore fhat) cal x αLo αHi =
      Set.Icc (conformalVaRResidual fhat cal x αLo) (fhat x + (conformalQuantile αHi
        (fun i ↦ upperResidualScore fhat (cal i).1 (cal i).2)).toReal) :=
  splitIntersectionSet_residual_eq_Icc_of_mem_Ico fhat cal x hαLo hαHi

/-- Conformal Value-at-Risk estimator `fhat x - sigmahat x * q_L` for
`lowerStdResidualScore fhat sigmahat`. -/
noncomputable def conformalVaRStdResidual (fhat sigmahat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo : ℝ) : ℝ :=
  fhat x - sigmahat x *
    (conformalQuantile αLo (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2)).toReal

theorem conformalVaRStdResidual_def (fhat sigmahat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo : ℝ) :
    conformalVaRStdResidual fhat sigmahat cal x αLo = fhat x - sigmahat x * (conformalQuantile αLo
      (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2)).toReal := rfl

@[simp, grind =]
theorem conformalVaRStdResidual_apply (fhat sigmahat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo : ℝ) :
    conformalVaRStdResidual fhat sigmahat cal x αLo = fhat x - sigmahat x * (conformalQuantile αLo
      (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2)).toReal := rfl

/-- On `[1 / (n + 1), 1)` with `0 < sigmahat x`, the lower standardized residual conformal set is
`[conformalVaRStdResidual ..., ∞)`. -/
theorem splitConformalSet_lowerStdResidualScore_eq_Ici_conformalVaR (fhat sigmahat : 𝒳 → ℝ)
    {n : ℕ} (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 < sigmahat x) {αLo : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitConformalSet (lowerStdResidualScore fhat sigmahat) cal x αLo =
      Set.Ici (conformalVaRStdResidual fhat sigmahat cal x αLo) :=
  splitConformalSet_lowerStdResidualScore_eq_Ici fhat sigmahat cal hσ
    (conformalQuantile_eq_coe_toReal _ hαLo)

/-- On `[1 / (n + 1), 1)` with `0 < sigmahat x`, `y < conformalVaRStdResidual ...` iff `y` falls
outside the lower standardized residual split conformal set. -/
theorem lt_conformalVaRStdResidual_iff_not_mem_splitConformalSet (fhat sigmahat : 𝒳 → ℝ)
    {n : ℕ} (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 < sigmahat x) {αLo : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) (y : ℝ) :
    y < conformalVaRStdResidual fhat sigmahat cal x αLo ↔
      y ∉ splitConformalSet (lowerStdResidualScore fhat sigmahat) cal x αLo :=
  lt_iff_not_mem_splitConformalSet_of_eq_Ici
    (splitConformalSet_lowerStdResidualScore_eq_Ici_conformalVaR fhat sigmahat cal hσ hαLo) y

/-- Standardized residual intersection interval with `conformalVaRStdResidual` as lower endpoint.
-/
theorem splitIntersectionSet_stdResidual_eq_Icc_conformalVaR (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 < sigmahat x) {αLo αHi : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitIntersectionSet (lowerStdResidualScore fhat sigmahat)
      (upperStdResidualScore fhat sigmahat) cal x αLo αHi =
      Set.Icc (conformalVaRStdResidual fhat sigmahat cal x αLo)
        (fhat x + sigmahat x * (conformalQuantile αHi
          (fun i ↦ upperStdResidualScore fhat sigmahat (cal i).1 (cal i).2)).toReal) :=
  splitIntersectionSet_stdResidual_eq_Icc_of_mem_Ico fhat sigmahat cal hσ hαLo hαHi

/-- Conformal Value-at-Risk estimator `qhatLo x - q_L` for `lowerTruncQuantileScore qhatLo`. -/
noncomputable def conformalVaRTruncQuantile (qhatLo : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo : ℝ) : ℝ :=
  qhatLo x -
    (conformalQuantile αLo (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2)).toReal

theorem conformalVaRTruncQuantile_def (qhatLo : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳)
    (αLo : ℝ) :
    conformalVaRTruncQuantile qhatLo cal x αLo = qhatLo x -
      (conformalQuantile αLo (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2)).toReal :=
  rfl

@[simp, grind =]
theorem conformalVaRTruncQuantile_apply (qhatLo : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳)
    (αLo : ℝ) :
    conformalVaRTruncQuantile qhatLo cal x αLo = qhatLo x -
      (conformalQuantile αLo (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2)).toReal :=
  rfl

/-- Because truncated quantile scores are nonnegative, `conformalVaRTruncQuantile ≤ qhatLo x`
for `αLo < 1`. -/
theorem conformalVaRTruncQuantile_le_qhatLo (qhatLo : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) {αLo : ℝ} (hαLo : αLo < 1) :
    conformalVaRTruncQuantile qhatLo cal x αLo ≤ qhatLo x := by
  have h0 : 0 ≤ (conformalQuantile αLo
      (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2)).toReal :=
    EReal.toReal_nonneg (conformalQuantile_lowerTruncQuantileScore_nonneg qhatLo cal hαLo)
  rw [conformalVaRTruncQuantile_apply]; linarith

/-- On `[1 / (n + 1), 1)`, the lower truncated-quantile conformal set is
`[conformalVaRTruncQuantile ..., ∞)`. -/
theorem splitConformalSet_lowerTruncQuantileScore_eq_Ici_conformalVaR (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitConformalSet (lowerTruncQuantileScore qhatLo) cal x αLo =
      Set.Ici (conformalVaRTruncQuantile qhatLo cal x αLo) :=
  (splitConformalSet_lowerTruncQuantileScore_eq_Ici qhatLo cal x
    (conformalQuantile_eq_coe_toReal _ hαLo)).2

/-- On `[1 / (n + 1), 1)`, `y < conformalVaRTruncQuantile ...` iff `y` falls outside the lower
truncated-quantile split conformal set. -/
theorem lt_conformalVaRTruncQuantile_iff_not_mem_splitConformalSet (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (y : ℝ) :
    y < conformalVaRTruncQuantile qhatLo cal x αLo ↔
      y ∉ splitConformalSet (lowerTruncQuantileScore qhatLo) cal x αLo :=
  lt_iff_not_mem_splitConformalSet_of_eq_Ici
    (splitConformalSet_lowerTruncQuantileScore_eq_Ici_conformalVaR qhatLo cal x hαLo) y

/-- Truncated-quantile intersection interval with `conformalVaRTruncQuantile` as lower endpoint.
-/
theorem splitIntersectionSet_truncQuantile_eq_Icc_conformalVaR (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitIntersectionSet (lowerTruncQuantileScore qhatLo) (upperTruncQuantileScore qhatHi)
      cal x αLo αHi =
      Set.Icc (conformalVaRTruncQuantile qhatLo cal x αLo) (qhatHi x + (conformalQuantile αHi
        (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2)).toReal) :=
  (splitIntersectionSet_truncQuantile_eq_Icc_of_mem_Ico qhatLo qhatHi cal x hαLo hαHi).2.2

/-- Conformal Value-at-Risk estimator `qhatLo x - q_L` for `lowerSignedQuantileScore qhatLo`. -/
noncomputable def conformalVaRSignedQuantile (qhatLo : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo : ℝ) : ℝ :=
  qhatLo x -
    (conformalQuantile αLo (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2)).toReal

theorem conformalVaRSignedQuantile_def (qhatLo : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳)
    (αLo : ℝ) :
    conformalVaRSignedQuantile qhatLo cal x αLo = qhatLo x - (conformalQuantile αLo
      (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2)).toReal := rfl

@[simp, grind =]
theorem conformalVaRSignedQuantile_apply (qhatLo : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳)
    (αLo : ℝ) :
    conformalVaRSignedQuantile qhatLo cal x αLo = qhatLo x - (conformalQuantile αLo
      (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2)).toReal := rfl

/-- On `[1 / (n + 1), 1)`, the lower signed-quantile conformal set is
`[conformalVaRSignedQuantile ..., ∞)`. -/
theorem splitConformalSet_lowerSignedQuantileScore_eq_Ici_conformalVaR (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitConformalSet (lowerSignedQuantileScore qhatLo) cal x αLo =
      Set.Ici (conformalVaRSignedQuantile qhatLo cal x αLo) :=
  splitConformalSet_lowerSignedQuantileScore_eq_Ici qhatLo cal x
    (conformalQuantile_eq_coe_toReal _ hαLo)

/-- On `[1 / (n + 1), 1)`, `y < conformalVaRSignedQuantile ...` iff `y` falls outside the lower
signed-quantile split conformal set. -/
theorem lt_conformalVaRSignedQuantile_iff_not_mem_splitConformalSet (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (y : ℝ) :
    y < conformalVaRSignedQuantile qhatLo cal x αLo ↔
      y ∉ splitConformalSet (lowerSignedQuantileScore qhatLo) cal x αLo :=
  lt_iff_not_mem_splitConformalSet_of_eq_Ici
    (splitConformalSet_lowerSignedQuantileScore_eq_Ici_conformalVaR qhatLo cal x hαLo) y

/-- Signed-quantile intersection interval with `conformalVaRSignedQuantile` as lower endpoint. -/
theorem splitIntersectionSet_signedQuantile_eq_Icc_conformalVaR (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1)
    (hαHi : αHi ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    splitIntersectionSet (lowerSignedQuantileScore qhatLo) (upperSignedQuantileScore qhatHi)
      cal x αLo αHi =
      Set.Icc (conformalVaRSignedQuantile qhatLo cal x αLo) (qhatHi x + (conformalQuantile αHi
        (fun i ↦ upperSignedQuantileScore qhatHi (cal i).1 (cal i).2)).toReal) :=
  splitIntersectionSet_signedQuantile_eq_Icc_of_mem_Ico qhatLo qhatHi cal x hαLo hαHi

end ConformalVaREstimators

/-! ### 3. Distribution-free finite-sample VaR tail-risk guarantees under exchangeability -/

section ExchangeableVaRGuarantees

private lemma nonneg_of_mem_Ico_inv_succ {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) : 0 ≤ α :=
  le_trans (by positivity) hα.1

private lemma le_one_add_inv_succ_of_mem_Ico {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) : α ≤ 1 + 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith [hα.2]

private lemma probReal_compl_eq_one_sub₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) :
    P.real sᶜ = 1 - P.real s := by
  rw [measureReal_def, measure_compl₀ hs (measure_ne_top P s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ← measureReal_def]

private lemma measurable_prod_pred {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {f : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ f p.1 p.2.1) :=
  hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

private lemma measurable_prod_lowerResidual {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {fhat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ lowerResidualScore (fhat p.1) p.2.1 p.2.2) := by
  simpa only [lowerResidualScore_apply] using show
      Measurable (fun p : Θ × 𝒳 × ℝ ↦ fhat p.1 p.2.1 - p.2.2) from
    (measurable_prod_pred hf).sub (measurable_snd.comp measurable_snd)

private lemma measurable_prod_lowerStdResidual {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {fhat sigmahat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hσ : Measurable (Function.uncurry sigmahat)) :
    Measurable
      (fun p : Θ × 𝒳 × ℝ ↦ lowerStdResidualScore (fhat p.1) (sigmahat p.1) p.2.1 p.2.2) := by
  simpa only [lowerStdResidualScore_apply] using show
      Measurable (fun p : Θ × 𝒳 × ℝ ↦ (fhat p.1 p.2.1 - p.2.2) / sigmahat p.1 p.2.1) from
    ((measurable_prod_pred hf).sub (measurable_snd.comp measurable_snd)).div
      (measurable_prod_pred hσ)

private lemma measurable_prod_lowerTruncQuantile {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {qhatLo : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ lowerTruncQuantileScore (qhatLo p.1) p.2.1 p.2.2) := by
  simpa only [lowerTruncQuantileScore_apply] using show
      Measurable (fun p : Θ × 𝒳 × ℝ ↦ max (qhatLo p.1 p.2.1 - p.2.2) 0) from
    ((measurable_prod_pred hlo).sub (measurable_snd.comp measurable_snd)).max measurable_const

private lemma measurable_prod_lowerSignedQuantile {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {qhatLo : Θ → 𝒳 → ℝ} (hlo : Measurable (Function.uncurry qhatLo)) :
    Measurable (fun p : Θ × 𝒳 × ℝ ↦ lowerSignedQuantileScore (qhatLo p.1) p.2.1 p.2.2) := by
  simpa only [lowerSignedQuantileScore_apply] using show
      Measurable (fun p : Θ × 𝒳 × ℝ ↦ qhatLo p.1 p.2.1 - p.2.2) from
    (measurable_prod_pred hlo).sub (measurable_snd.comp measurable_snd)

section FixedPredictorVaR

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
  (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)

include hZ hZ_meas

/-- General finite-sample VaR exceedance upper bound: whenever a lower split conformal prediction
set equals `[L, ∞)` almost surely, exceedance probability is at most `αLo`. -/
theorem measureReal_lt_var_le_of_eq_Ici {sL : 𝒳 → ℝ → ℝ} (hsL : Measurable (Function.uncurry sL))
    (L : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) {αLo : ℝ} (hαLo : 0 ≤ αLo)
    (hIci : ∀ᵐ ω ∂P, splitConformalSet sL (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo =
      Set.Ici (L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1)) :
    P.real {ω | (Z ω (Fin.last n)).2 < L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1} ≤
      αLo := by
  have hae : {ω | (Z ω (Fin.last n)).2 < L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1} =ᵐ[P]
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalSet sL (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo}ᶜ :=
    hIci.mono fun ω hω ↦ lt_iff_not_mem_splitConformalSet_of_eq_Ici hω _
  have hge := measureReal_mem_splitConformalSet_ge hZ hZ_meas hsL hαLo
  rw [measureReal_congr hae,
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_mem_splitConformalSet hZ_meas hsL αLo)]
  linarith

/-- General finite-sample VaR exceedance lower bound under almost-sure score distinctness. -/
theorem measureReal_lt_var_ge_of_eq_Ici_of_ae_injective {sL : 𝒳 → ℝ → ℝ}
    (hsL : Measurable (Function.uncurry sL)) (L : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ)
    (hL_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ sL (Z ω i).1 (Z ω i).2))
    {αLo : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1))
    (hIci : ∀ᵐ ω ∂P, splitConformalSet sL (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo =
      Set.Ici (L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1)) :
    αLo - 1 / ((n : ℝ) + 1) ≤
      P.real {ω | (Z ω (Fin.last n)).2 < L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1} := by
  have hae : {ω | (Z ω (Fin.last n)).2 < L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1} =ᵐ[P]
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalSet sL (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo}ᶜ :=
    hIci.mono fun ω hω ↦ lt_iff_not_mem_splitConformalSet_of_eq_Ici hω _
  have hle := measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas hsL hL_inj hαLo
  rw [measureReal_congr hae,
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_mem_splitConformalSet hZ_meas hsL αLo)]
  linarith

/-- Finite-sample VaR exceedance upper bound for `conformalVaRResidual`. -/
theorem measureReal_lt_conformalVaRResidual_le {fhat : 𝒳 → ℝ} (hf : Measurable fhat) {αLo : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 <
      conformalVaRResidual fhat (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_lt_var_le_of_eq_Ici hZ hZ_meas (measurable_lowerResidualScore hf)
    (fun cal x ↦ conformalVaRResidual fhat cal x αLo) (nonneg_of_mem_Ico_inv_succ hαLo)
    (ae_of_all _ fun _ ↦ splitConformalSet_lowerResidualScore_eq_Ici_conformalVaR fhat _ _ hαLo)

/-- Finite-sample VaR exceedance lower bound for `conformalVaRResidual` (a.s. distinct). -/
theorem measureReal_lt_conformalVaRResidual_ge_of_ae_injective {fhat : 𝒳 → ℝ}
    (hf : Measurable fhat)
    (hL_inj : ∀ᵐ ω ∂P, Function.Injective (fun i ↦ lowerResidualScore fhat (Z ω i).1 (Z ω i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ P.real {ω | (Z ω (Fin.last n)).2 <
      conformalVaRResidual fhat (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} :=
  measureReal_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas (measurable_lowerResidualScore hf)
    (fun cal x ↦ conformalVaRResidual fhat cal x αLo) hL_inj (le_one_add_inv_succ_of_mem_Ico hαLo)
    (ae_of_all _ fun _ ↦ splitConformalSet_lowerResidualScore_eq_Ici_conformalVaR fhat _ _ hαLo)

/-- Finite-sample VaR exceedance upper bound for `conformalVaRStdResidual` (`0 < sigmahat`). -/
theorem measureReal_lt_conformalVaRStdResidual_le {fhat sigmahat : 𝒳 → ℝ} (hf : Measurable fhat)
    (hσ : Measurable sigmahat) (hσ_pos : ∀ x, 0 < sigmahat x) {αLo : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 < conformalVaRStdResidual fhat sigmahat
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_lt_var_le_of_eq_Ici hZ hZ_meas (measurable_lowerStdResidualScore hf hσ)
    (fun cal x ↦ conformalVaRStdResidual fhat sigmahat cal x αLo) (nonneg_of_mem_Ico_inv_succ hαLo)
    (ae_of_all _ fun _ ↦
      splitConformalSet_lowerStdResidualScore_eq_Ici_conformalVaR fhat sigmahat _ (hσ_pos _) hαLo)

/-- Finite-sample VaR exceedance lower bound for `conformalVaRStdResidual` (a.s. distinct). -/
theorem measureReal_lt_conformalVaRStdResidual_ge_of_ae_injective {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) (hσ_pos : ∀ x, 0 < sigmahat x)
    (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerStdResidualScore fhat sigmahat (Z ω i).1 (Z ω i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ P.real {ω | (Z ω (Fin.last n)).2 < conformalVaRStdResidual fhat
      sigmahat (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} :=
  measureReal_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas
    (measurable_lowerStdResidualScore hf hσ)
    (fun cal x ↦ conformalVaRStdResidual fhat sigmahat cal x αLo) hL_inj
    (le_one_add_inv_succ_of_mem_Ico hαLo) (ae_of_all _ fun _ ↦
      splitConformalSet_lowerStdResidualScore_eq_Ici_conformalVaR fhat sigmahat _ (hσ_pos _) hαLo)

/-- Finite-sample VaR exceedance upper bound for `conformalVaRTruncQuantile`. -/
theorem measureReal_lt_conformalVaRTruncQuantile_le {qhatLo : 𝒳 → ℝ} (hlo : Measurable qhatLo)
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 <
      conformalVaRTruncQuantile qhatLo (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_lt_var_le_of_eq_Ici hZ hZ_meas (measurable_lowerTruncQuantileScore hlo)
    (fun cal x ↦ conformalVaRTruncQuantile qhatLo cal x αLo) (nonneg_of_mem_Ico_inv_succ hαLo)
    (ae_of_all _ fun _ ↦
      splitConformalSet_lowerTruncQuantileScore_eq_Ici_conformalVaR qhatLo _ _ hαLo)

/-- Finite-sample VaR exceedance lower bound for `conformalVaRTruncQuantile` (a.s. distinct). -/
theorem measureReal_lt_conformalVaRTruncQuantile_ge_of_ae_injective {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerTruncQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ P.real {ω | (Z ω (Fin.last n)).2 <
      conformalVaRTruncQuantile qhatLo (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} :=
  measureReal_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas
    (measurable_lowerTruncQuantileScore hlo)
    (fun cal x ↦ conformalVaRTruncQuantile qhatLo cal x αLo) hL_inj
    (le_one_add_inv_succ_of_mem_Ico hαLo) (ae_of_all _ fun _ ↦
      splitConformalSet_lowerTruncQuantileScore_eq_Ici_conformalVaR qhatLo _ _ hαLo)

/-- Finite-sample VaR exceedance upper bound for `conformalVaRSignedQuantile`. -/
theorem measureReal_lt_conformalVaRSignedQuantile_le {qhatLo : 𝒳 → ℝ} (hlo : Measurable qhatLo)
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    P.real {ω | (Z ω (Fin.last n)).2 < conformalVaRSignedQuantile qhatLo
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_lt_var_le_of_eq_Ici hZ hZ_meas (measurable_lowerSignedQuantileScore hlo)
    (fun cal x ↦ conformalVaRSignedQuantile qhatLo cal x αLo) (nonneg_of_mem_Ico_inv_succ hαLo)
    (ae_of_all _ fun _ ↦
      splitConformalSet_lowerSignedQuantileScore_eq_Ici_conformalVaR qhatLo _ _ hαLo)

/-- Finite-sample VaR exceedance lower bound for `conformalVaRSignedQuantile` (a.s. distinct). -/
theorem measureReal_lt_conformalVaRSignedQuantile_ge_of_ae_injective {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hL_inj : ∀ᵐ ω ∂P,
      Function.Injective (fun i ↦ lowerSignedQuantileScore qhatLo (Z ω i).1 (Z ω i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ P.real {ω | (Z ω (Fin.last n)).2 < conformalVaRSignedQuantile qhatLo
      (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo} :=
  measureReal_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas
    (measurable_lowerSignedQuantileScore hlo)
    (fun cal x ↦ conformalVaRSignedQuantile qhatLo cal x αLo) hL_inj
    (le_one_add_inv_succ_of_mem_Ico hαLo) (ae_of_all _ fun _ ↦
      splitConformalSet_lowerSignedQuantileScore_eq_Ici_conformalVaR qhatLo _ _ hαLo)

/-- Simultaneous finite-sample lower-tail VaR control, upper-tail exceedance control, and global
intersection interval `[L, U]` coverage under exchangeability whenever `splitConformalSet` yields
rays `[L, ∞)` and `(-∞, U]` almost surely. -/
theorem simultaneous_tail_and_intersection_bounds_of_Ici_Iic {sL sU : 𝒳 → ℝ → ℝ}
    (hsL : Measurable (Function.uncurry sL)) (hsU : Measurable (Function.uncurry sU))
    (L U : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) {αLo αHi : ℝ} (hαLo : 0 ≤ αLo) (hαHi : 0 ≤ αHi)
    (hIci : ∀ᵐ ω ∂P, splitConformalSet sL (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo =
      Set.Ici (L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1))
    (hIic : ∀ᵐ ω ∂P, splitConformalSet sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αHi =
      Set.Iic (U (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1)) :
    P.real {ω | (Z ω (Fin.last n)).2 < L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1} ≤ αLo ∧
    P.real {ω | U (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 < (Z ω (Fin.last n)).2} ≤ αHi ∧
    1 - (αLo + αHi) ≤ P.real {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
      (L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1)
      (U (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1)} := by
  have hlo := measureReal_lt_var_le_of_eq_Ici hZ hZ_meas hsL L hαLo hIci
  have hae_hi : {ω | U (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 < (Z ω (Fin.last n)).2} =ᵐ[P]
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalSet sU (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αHi}ᶜ :=
    hIic.mono fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hω, Set.mem_Iic, not_le]
  have hhi : P.real {ω | U (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 <
      (Z ω (Fin.last n)).2} ≤ αHi := by
    have hU := measureReal_mem_splitConformalSet_ge hZ hZ_meas hsU hαHi
    rw [measureReal_congr hae_hi,
      probReal_compl_eq_one_sub₀ (nullMeasurableSet_mem_splitConformalSet hZ_meas hsU αHi)]
    linarith
  have hae_inter : {ω | (Z ω (Fin.last n)).2 ∈ Set.Icc
        (L (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1)
        (U (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1)} =ᵐ[P]
      {ω | (Z ω (Fin.last n)).2 ∈ splitIntersectionSet sL sU
        (fun i ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 αLo αHi} :=
    (hIci.and hIic).mono fun ω ⟨hLω, hUω⟩ ↦ by
      simp only [Set.mem_ofPred_eq, splitIntersectionSet_eq_Icc hLω hUω]
  have hinter := measureReal_mem_splitIntersectionSet_ge hZ hZ_meas hsL hsU hαLo hαHi
  rw [measureReal_congr hae_inter]
  exact ⟨hlo, hhi, hinter⟩

end FixedPredictorVaR

section RandomPredictorVaR

variable {Θ Ω 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × ℝ}
  (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)

include hZ hZ_meas

/-- General random-training-fold VaR exceedance upper bound on `(Θ × Ω, μ.prod P)`. -/
theorem measureReal_prod_lt_var_le_of_eq_Ici {sL : Θ → 𝒳 → ℝ → ℝ}
    (hsL : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sL p.1 p.2.1 p.2.2))
    (L : Θ → (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ) {αLo : ℝ} (hαLo : 0 ≤ αLo)
    (hIci : ∀ᵐ p ∂(μ.prod P), splitConformalSet (sL p.1)
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo =
      Set.Ici (L p.1 (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1)) :
    (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
      L p.1 (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1} ≤ αLo := by
  have hae : {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
        L p.1 (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1} =ᵐ[μ.prod P]
      {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈
        splitConformalSet (sL p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo}ᶜ :=
    hIci.mono fun p hp ↦ lt_iff_not_mem_splitConformalSet_of_eq_Ici hp _
  have hge := measureReal_prod_mem_splitConformalSet_ge (μ := μ) hZ hZ_meas hsL hαLo
  rw [measureReal_congr hae,
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_prod_mem_splitConformalSet μ P hZ_meas hsL αLo)]
  linarith

/-- General random-training-fold VaR exceedance lower bound on `(Θ × Ω, μ.prod P)` under
almost-sure score distinctness. -/
theorem measureReal_prod_lt_var_ge_of_eq_Ici_of_ae_injective {sL : Θ → 𝒳 → ℝ → ℝ}
    (hsL : Measurable (fun p : Θ × 𝒳 × ℝ ↦ sL p.1 p.2.1 p.2.2))
    (L : Θ → (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ)
    (hL_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective (fun i ↦ sL p.1 (Z p.2 i).1 (Z p.2 i).2))
    {αLo : ℝ} (hαLo : αLo ≤ 1 + 1 / ((n : ℝ) + 1))
    (hIci : ∀ᵐ p ∂(μ.prod P), splitConformalSet (sL p.1)
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo =
      Set.Ici (L p.1 (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1)) :
    αLo - 1 / ((n : ℝ) + 1) ≤ (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
      L p.1 (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1} := by
  have hae : {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
        L p.1 (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1} =ᵐ[μ.prod P]
      {p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈
        splitConformalSet (sL p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo}ᶜ :=
    hIci.mono fun p hp ↦ lt_iff_not_mem_splitConformalSet_of_eq_Ici hp _
  have hle := measureReal_prod_mem_splitConformalSet_le_of_ae_injective (μ := μ)
    hZ hZ_meas hsL hL_inj hαLo
  rw [measureReal_congr hae,
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_prod_mem_splitConformalSet μ P hZ_meas hsL αLo)]
  linarith

/-- Random-training-fold VaR exceedance upper bound for `conformalVaRResidual`. -/
theorem measureReal_prod_lt_conformalVaRResidual_le {fhat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) {αLo : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 < conformalVaRResidual (fhat p.1)
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_prod_lt_var_le_of_eq_Ici hZ hZ_meas (sL := fun θ ↦ lowerResidualScore (fhat θ))
    (measurable_prod_lowerResidual hf) (fun θ cal x ↦ conformalVaRResidual (fhat θ) cal x αLo)
    (nonneg_of_mem_Ico_inv_succ hαLo) (ae_of_all _ fun p ↦
      splitConformalSet_lowerResidualScore_eq_Ici_conformalVaR (fhat p.1) _ _ hαLo)

/-- Random-training-fold VaR exceedance lower bound for `conformalVaRResidual` (a.s. distinct). -/
theorem measureReal_prod_lt_conformalVaRResidual_ge_of_ae_injective {fhat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hL_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ lowerResidualScore (fhat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
      conformalVaRResidual (fhat p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo} :=
  measureReal_prod_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas
    (sL := fun θ ↦ lowerResidualScore (fhat θ)) (measurable_prod_lowerResidual hf)
    (fun θ cal x ↦ conformalVaRResidual (fhat θ) cal x αLo) hL_inj
    (le_one_add_inv_succ_of_mem_Ico hαLo) (ae_of_all _ fun p ↦
      splitConformalSet_lowerResidualScore_eq_Ici_conformalVaR (fhat p.1) _ _ hαLo)

/-- Random-training-fold VaR exceedance upper bound for `conformalVaRStdResidual`. -/
theorem measureReal_prod_lt_conformalVaRStdResidual_le {fhat sigmahat : Θ → 𝒳 → ℝ}
    (hf : Measurable (Function.uncurry fhat)) (hσ : Measurable (Function.uncurry sigmahat))
    (hσ_pos : ∀ θ x, 0 < sigmahat θ x) {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 < conformalVaRStdResidual (fhat p.1)
      (sigmahat p.1) (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_prod_lt_var_le_of_eq_Ici hZ hZ_meas
    (sL := fun θ ↦ lowerStdResidualScore (fhat θ) (sigmahat θ))
    (measurable_prod_lowerStdResidual hf hσ)
    (fun θ cal x ↦ conformalVaRStdResidual (fhat θ) (sigmahat θ) cal x αLo)
    (nonneg_of_mem_Ico_inv_succ hαLo) (ae_of_all _ fun p ↦
      splitConformalSet_lowerStdResidualScore_eq_Ici_conformalVaR (fhat p.1) (sigmahat p.1) _
        (hσ_pos p.1 _) hαLo)

/-- Random-training-fold VaR exceedance lower bound for `conformalVaRStdResidual`
(a.s. distinct). -/
theorem measureReal_prod_lt_conformalVaRStdResidual_ge_of_ae_injective
    {fhat sigmahat : Θ → 𝒳 → ℝ} (hf : Measurable (Function.uncurry fhat))
    (hσ : Measurable (Function.uncurry sigmahat)) (hσ_pos : ∀ θ x, 0 < sigmahat θ x)
    (hL_inj : ∀ᵐ p ∂(μ.prod P), Function.Injective
      (fun i ↦ lowerStdResidualScore (fhat p.1) (sigmahat p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
      conformalVaRStdResidual (fhat p.1) (sigmahat p.1)
        (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo} :=
  measureReal_prod_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas
    (sL := fun θ ↦ lowerStdResidualScore (fhat θ) (sigmahat θ))
    (measurable_prod_lowerStdResidual hf hσ)
    (fun θ cal x ↦ conformalVaRStdResidual (fhat θ) (sigmahat θ) cal x αLo) hL_inj
    (le_one_add_inv_succ_of_mem_Ico hαLo) (ae_of_all _ fun p ↦
      splitConformalSet_lowerStdResidualScore_eq_Ici_conformalVaR (fhat p.1) (sigmahat p.1) _
        (hσ_pos p.1 _) hαLo)

/-- Random-training-fold VaR exceedance upper bound for `conformalVaRTruncQuantile`. -/
theorem measureReal_prod_lt_conformalVaRTruncQuantile_le {qhatLo : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) {αLo : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 < conformalVaRTruncQuantile (qhatLo p.1)
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_prod_lt_var_le_of_eq_Ici hZ hZ_meas
    (sL := fun θ ↦ lowerTruncQuantileScore (qhatLo θ)) (measurable_prod_lowerTruncQuantile hlo)
    (fun θ cal x ↦ conformalVaRTruncQuantile (qhatLo θ) cal x αLo) (nonneg_of_mem_Ico_inv_succ hαLo)
    (ae_of_all _ fun p ↦
      splitConformalSet_lowerTruncQuantileScore_eq_Ici_conformalVaR (qhatLo p.1) _ _ hαLo)

/-- Random-training-fold VaR exceedance lower bound for `conformalVaRTruncQuantile`
(a.s. distinct). -/
theorem measureReal_prod_lt_conformalVaRTruncQuantile_ge_of_ae_injective {qhatLo : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) (hL_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ lowerTruncQuantileScore (qhatLo p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
      conformalVaRTruncQuantile (qhatLo p.1) (fun i ↦ Z p.2 i.castSucc)
        (Z p.2 (Fin.last n)).1 αLo} :=
  measureReal_prod_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas
    (sL := fun θ ↦ lowerTruncQuantileScore (qhatLo θ)) (measurable_prod_lowerTruncQuantile hlo)
    (fun θ cal x ↦ conformalVaRTruncQuantile (qhatLo θ) cal x αLo) hL_inj
    (le_one_add_inv_succ_of_mem_Ico hαLo) (ae_of_all _ fun p ↦
      splitConformalSet_lowerTruncQuantileScore_eq_Ici_conformalVaR (qhatLo p.1) _ _ hαLo)

/-- Random-training-fold VaR exceedance upper bound for `conformalVaRSignedQuantile`. -/
theorem measureReal_prod_lt_conformalVaRSignedQuantile_le {qhatLo : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) {αLo : ℝ}
    (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 < conformalVaRSignedQuantile (qhatLo p.1)
      (fun i ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 αLo} ≤ αLo :=
  measureReal_prod_lt_var_le_of_eq_Ici hZ hZ_meas
    (sL := fun θ ↦ lowerSignedQuantileScore (qhatLo θ)) (measurable_prod_lowerSignedQuantile hlo)
    (fun θ cal x ↦ conformalVaRSignedQuantile (qhatLo θ) cal x αLo)
    (nonneg_of_mem_Ico_inv_succ hαLo) (ae_of_all _ fun p ↦
      splitConformalSet_lowerSignedQuantileScore_eq_Ici_conformalVaR (qhatLo p.1) _ _ hαLo)

/-- Random-training-fold VaR exceedance lower bound for `conformalVaRSignedQuantile`
(a.s. distinct). -/
theorem measureReal_prod_lt_conformalVaRSignedQuantile_ge_of_ae_injective {qhatLo : Θ → 𝒳 → ℝ}
    (hlo : Measurable (Function.uncurry qhatLo)) (hL_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i ↦ lowerSignedQuantileScore (qhatLo p.1) (Z p.2 i).1 (Z p.2 i).2))
    {αLo : ℝ} (hαLo : αLo ∈ Set.Ico (1 / ((n : ℝ) + 1)) 1) :
    αLo - 1 / ((n : ℝ) + 1) ≤ (μ.prod P).real {p : Θ × Ω | (Z p.2 (Fin.last n)).2 <
      conformalVaRSignedQuantile (qhatLo p.1) (fun i ↦ Z p.2 i.castSucc)
        (Z p.2 (Fin.last n)).1 αLo} :=
  measureReal_prod_lt_var_ge_of_eq_Ici_of_ae_injective hZ hZ_meas
    (sL := fun θ ↦ lowerSignedQuantileScore (qhatLo θ)) (measurable_prod_lowerSignedQuantile hlo)
    (fun θ cal x ↦ conformalVaRSignedQuantile (qhatLo θ) cal x αLo) hL_inj
    (le_one_add_inv_succ_of_mem_Ico hαLo) (ae_of_all _ fun p ↦
      splitConformalSet_lowerSignedQuantileScore_eq_Ici_conformalVaR (qhatLo p.1) _ _ hαLo)

end RandomPredictorVaR

end ExchangeableVaRGuarantees

/-! ### 4. Non-exchangeable online ACI & DtACI VaR exceedance guarantees -/

section OnlineAdaptiveVaR

/-- When `splitConformalSet sL cal x α = Set.Ici L`, the VaR exceedance indicator `1{y < L}`
coincides with `aciErr` evaluated at `conformalQuantileFun`. -/
theorem indicator_Iio_eq_aciErr_of_splitConformalSet_eq_Ici {𝒳 : Type*} (sL : 𝒳 → ℝ → ℝ)
    {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (y α L : ℝ)
    (hIci : splitConformalSet sL cal x α = Set.Ici L) :
    (Set.Iio L).indicator (1 : ℝ → ℝ) y =
      aciErr (conformalQuantileFun fun i ↦ sL (cal i).1 (cal i).2) (sL x y) α := by
  rw [aciErr_apply, conformalQuantileFun_apply, sub_sub_cancel]
  by_cases hy : y < L
  · have hnot : ¬ (sL x y : EReal) ≤ conformalQuantile α fun i ↦ sL (cal i).1 (cal i).2 := by
      intro hle
      have hmem : y ∈ splitConformalSet sL cal x α :=
        (mem_splitConformalSet_iff sL cal x α y).mpr hle
      rw [hIci, Set.mem_Ici] at hmem
      exact not_lt_of_ge hmem hy
    simp [Set.indicator_of_mem (s := Set.Iio L) hy, hnot]
  · have hle : (sL x y : EReal) ≤ conformalQuantile α fun i ↦ sL (cal i).1 (cal i).2 := by
      refine (mem_splitConformalSet_iff sL cal x α y).mp ?_
      rw [hIci, Set.mem_Ici]
      exact not_lt.mp hy
    simp [Set.indicator_of_notMem (s := Set.Iio L) (Set.mem_Iio.not.mpr hy), hle]

/-- At any adaptive level `α`, the strict score-exceedance indicator
`1{conformalQuantile α (...) < (sL x y : EReal)}` coincides with `aciErr`. -/
theorem indicator_lt_conformalQuantile_eq_aciErr {𝒳 𝒴 : Type*} (sL : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) (α : ℝ) :
    {z : 𝒴 | conformalQuantile α (fun i ↦ sL (cal i).1 (cal i).2) <
        (sL x z : EReal)}.indicator (1 : 𝒴 → ℝ) y =
      aciErr (conformalQuantileFun fun i ↦ sL (cal i).1 (cal i).2) (sL x y) α := by
  rw [aciErr_apply, conformalQuantileFun_apply, sub_sub_cancel]
  by_cases h : (sL x y : EReal) ≤ conformalQuantile α fun i ↦ sL (cal i).1 (cal i).2
  · have hnot : ¬ conformalQuantile α (fun i ↦ sL (cal i).1 (cal i).2) < (sL x y : EReal) :=
      not_lt_of_ge h
    simp [Set.mem_ofPred_eq, h, hnot]
  · have hlt : conformalQuantile α (fun i ↦ sL (cal i).1 (cal i).2) < (sL x y : EReal) :=
      lt_of_not_ge h
    simp [Set.mem_ofPred_eq, h, hlt]

/-- Unconditional finite-horizon online ACI empirical score-exceedance bound (valid even on steps
where the adaptive level leaves `[1 / (n_L + 1), 1)`). -/
theorem abs_mean_aci_score_exceedance_sub_le {𝒳 𝒴 : Type*} (s_L : ℕ → 𝒳 → 𝒴 → ℝ)
    {n_L : ℕ} (cal_L : ℕ → Fin n_L → 𝒳 × 𝒴) (X : ℕ → 𝒳) (Y : ℕ → 𝒴)
    {αLo γ α₀ : ℝ} (hαLo : αLo ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    {N : ℕ} (hN : 1 ≤ N) :
    let Q_L : ℕ → ℝ → EReal := fun k ↦
      conformalQuantileFun fun i ↦ s_L k (cal_L k i).1 (cal_L k i).2
    let lv := aciLevel αLo γ α₀ Q_L (fun k ↦ s_L k (X k) (Y k))
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        {z : 𝒴 | Q_L t (1 - lv t) < (s_L t (X t) z : EReal)}.indicator (1 : 𝒴 → ℝ) (Y t) - αLo| ≤
      (max α₀ (1 - α₀) + γ) / ((N : ℝ) * γ) := by
  intro Q_L lv
  have hsum : ∑ t ∈ Finset.range N,
        {z : 𝒴 | Q_L t (1 - lv t) < (s_L t (X t) z : EReal)}.indicator (1 : 𝒴 → ℝ) (Y t) =
      ∑ t ∈ Finset.range N, aciErr (Q_L t) (s_L t (X t) (Y t)) (lv t) :=
    Finset.sum_congr rfl fun t _ ↦ by
      simpa [Q_L, conformalQuantileFun_apply, sub_sub_cancel] using
        indicator_lt_conformalQuantile_eq_aciErr (s_L t) (cal_L t) (X t) (Y t) (lv t)
  rw [hsum]
  exact abs_mean_aciErr_sub_le hαLo hγ hα₀
    (fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx) hN

/-- Finite-horizon online ACI empirical VaR exceedance deviation bound when the conformal set
produces closed rays `[L t, ∞)`. -/
theorem abs_mean_aci_conformalVaR_exceedance_sub_le {𝒳 : Type*} (s_L : ℕ → 𝒳 → ℝ → ℝ)
    {n_L : ℕ} (cal_L : ℕ → Fin n_L → 𝒳 × ℝ) (X : ℕ → 𝒳) (Y L : ℕ → ℝ)
    {αLo γ α₀ : ℝ} (hαLo : αLo ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    {N : ℕ} (hN : 1 ≤ N)
    (hIci : ∀ t < N,
      let Q_L : ℕ → ℝ → EReal := fun k ↦
        conformalQuantileFun fun i ↦ s_L k (cal_L k i).1 (cal_L k i).2
      let lv := aciLevel αLo γ α₀ Q_L (fun k ↦ s_L k (X k) (Y k))
      splitConformalSet (s_L t) (cal_L t) (X t) (lv t) = Set.Ici (L t)) :
    |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (Set.Iio (L t)).indicator (1 : ℝ → ℝ) (Y t) - αLo| ≤
      (max α₀ (1 - α₀) + γ) / ((N : ℝ) * γ) := by
  let Q_L : ℕ → ℝ → EReal := fun k ↦
    conformalQuantileFun fun i ↦ s_L k (cal_L k i).1 (cal_L k i).2
  let lv := aciLevel αLo γ α₀ Q_L (fun k ↦ s_L k (X k) (Y k))
  have hsum : ∑ t ∈ Finset.range N, (Set.Iio (L t)).indicator (1 : ℝ → ℝ) (Y t) =
      ∑ t ∈ Finset.range N,
        {z : ℝ | Q_L t (1 - lv t) < (s_L t (X t) z : EReal)}.indicator (1 : ℝ → ℝ) (Y t) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [indicator_Iio_eq_aciErr_of_splitConformalSet_eq_Ici _ _ _ _ _ _
        (hIci t (Finset.mem_range.mp ht))]
      simpa [Q_L, conformalQuantileFun_apply, sub_sub_cancel] using
        (indicator_lt_conformalQuantile_eq_aciErr (s_L t) (cal_L t) (X t) (Y t) (lv t)).symm
  rw [hsum]
  exact abs_mean_aci_score_exceedance_sub_le s_L cal_L X Y hαLo hγ hα₀ hN

/-- Unconditional almost-sure asymptotic online ACI tracking of the target VaR exceedance rate
`αLo` in score-exceedance form `Q_L t ω (1 - lv t ω) < (s_L t (X t ω) (Y t ω) : EReal)`. -/
theorem ae_tendsto_mean_aci_score_exceedance {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s_L : ℕ → 𝒳 → 𝒴 → ℝ) {n_L : ℕ} (cal_L : ℕ → Ω → Fin n_L → 𝒳 × 𝒴)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) {αLo γ α₀ : ℝ}
    (hαLo : αLo ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ)) :
    ∀ᵐ ω ∂P,
      let Q_L : ℕ → ℝ → EReal := fun k ↦
        conformalQuantileFun fun i ↦ s_L k (cal_L k ω i).1 (cal_L k ω i).2
      let lv := aciLevel αLo γ α₀ Q_L (fun k ↦ s_L k (X k ω) (Y k ω))
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        {z : 𝒴 | Q_L t (1 - lv t) < (s_L t (X t ω) z : EReal)}.indicator (1 : 𝒴 → ℝ) (Y t ω))
        atTop (𝓝 αLo) := by
  have h_aci := ae_tendsto_mean_aciErr (P := P) hαLo hγ hα₀
    (Q := fun t ω ↦ conformalQuantileFun fun i ↦ s_L t (cal_L t ω i).1 (cal_L t ω i).2)
    (s := fun t ω ↦ s_L t (X t ω) (Y t ω))
    (fun _ ↦ ae_of_all _ fun _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ ↦ ae_of_all _ fun _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx)
  filter_upwards [h_aci] with ω hω_lim
  refine hω_lim.congr fun N ↦ congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  simpa [conformalQuantileFun_apply, sub_sub_cancel] using
    (indicator_lt_conformalQuantile_eq_aciErr (s_L t) (cal_L t ω) (X t ω) (Y t ω) _).symm

/-- Almost-sure asymptotic online ACI tracking of the target VaR violation rate `αLo` when the
realized conformal prediction sets are closed rays `[L t ω, ∞)`. -/
theorem ae_tendsto_mean_aci_conformalVaR_exceedance {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s_L : ℕ → 𝒳 → ℝ → ℝ) {n_L : ℕ} (cal_L : ℕ → Ω → Fin n_L → 𝒳 × ℝ)
    (X : ℕ → Ω → 𝒳) (Y L : ℕ → Ω → ℝ) {αLo γ α₀ : ℝ}
    (hαLo : αLo ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hα₀ : α₀ ∈ Icc (-γ) (1 + γ))
    (hIci : ∀ᵐ ω ∂P, ∀ t,
      let Q_L : ℕ → ℝ → EReal := fun k ↦
        conformalQuantileFun fun i ↦ s_L k (cal_L k ω i).1 (cal_L k ω i).2
      let lv := aciLevel αLo γ α₀ Q_L (fun k ↦ s_L k (X k ω) (Y k ω))
      splitConformalSet (s_L t) (cal_L t ω) (X t ω) (lv t) = Set.Ici (L t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      (Set.Iio (L t ω)).indicator (1 : ℝ → ℝ) (Y t ω)) atTop (𝓝 αLo) := by
  filter_upwards [ae_tendsto_mean_aci_score_exceedance (P := P) s_L cal_L X Y hαLo hγ hα₀, hIci]
    with ω hω_lim hω_Ici
  refine hω_lim.congr fun N ↦ congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [indicator_Iio_eq_aciErr_of_splitConformalSet_eq_Ici _ _ _ _ _ _ (hω_Ici t)]
  simpa [conformalQuantileFun_apply, sub_sub_cancel] using
    indicator_lt_conformalQuantile_eq_aciErr (s_L t) (cal_L t ω) (X t ω) (Y t ω) _

/-- Unconditional almost-sure asymptotic online DtACI tracking of the target VaR violation rate
`αLo` in score-exceedance form. -/
theorem ae_tendsto_mean_dtaci_score_exceedance {k : ℕ} [NeZero k] {Ω 𝒳 𝒴 : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (s_L : ℕ → 𝒳 → 𝒴 → ℝ) {n_L : ℕ} (cal_L : ℕ → Ω → Fin n_L → 𝒳 × 𝒴)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) (J_L : ℕ → Ω → Fin k)
    {αLo : ℝ} {γ α₀L w₀L : Fin k → ℝ} {ηL σL : ℕ → ℝ}
    (hαLo : αLo ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γ j) (1 + γ j)) (hw₀L : ∀ j, 0 < w₀L j)
    (hηL : ∀ t, 0 ≤ ηL t) (hσL : ∀ t, σL t ∈ Icc (0 : ℝ) 1)
    (hηL_lim : Tendsto ηL atTop (𝓝 0)) (hσL_lim : Tendsto σL atTop (𝓝 0))
    (h_meas_L : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      dtaciSampleErr αLo γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t))
    (h_cond_L : ∀ t, P[fun ω ↦ dtaciSampleErr αLo γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αLo γ α₀L w₀L ηL σL
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) t) :
    ∀ᵐ ω ∂P,
      let Q_L : ℕ → ℝ → EReal := fun k ↦
        conformalQuantileFun fun i ↦ s_L k (cal_L k ω i).1 (cal_L k ω i).2
      let lv := fun t ↦ dtaciExpertLevel αLo γ α₀L Q_L (fun k ↦ s_L k (X k ω) (Y k ω)) t
        (J_L t ω)
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        {z : 𝒴 | Q_L t (1 - lv t) < (s_L t (X t ω) z : EReal)}.indicator (1 : 𝒴 → ℝ) (Y t ω))
        atTop (𝓝 αLo) := by
  let Q_L : ℕ → Ω → ℝ → EReal := fun t ω ↦
    conformalQuantileFun fun i ↦ s_L t (cal_L t ω i).1 (cal_L t ω i).2
  have hdt := ae_tendsto_mean_dtaciSampleErr ℱ (Q := Q_L) (s := fun t ω ↦ s_L t (X t ω) (Y t ω))
    (J := J_L) hαLo hγ hα₀L hw₀L hηL hσL hηL_lim hσL_lim
    (fun _ _ _ hx ↦ conformalQuantileFun_of_nonpos _ hx.le)
    (fun _ _ _ hx ↦ conformalQuantileFun_of_one_lt _ hx) h_meas_L h_cond_L
  filter_upwards [hdt] with ω hω_lim
  refine hω_lim.congr fun N ↦ congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [dtaciSampleErr_apply]
  simpa [conformalQuantileFun_apply, sub_sub_cancel] using
    (indicator_lt_conformalQuantile_eq_aciErr (s_L t) (cal_L t ω) (X t ω) (Y t ω) _).symm

/-- Almost-sure asymptotic online DtACI tracking of the target VaR violation rate `αLo` when the
selected expert conformal prediction sets are closed rays `[L t ω, ∞)`. -/
theorem ae_tendsto_mean_dtaci_conformalVaR_exceedance {k : ℕ} [NeZero k] {Ω 𝒳 : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (s_L : ℕ → 𝒳 → ℝ → ℝ) {n_L : ℕ} (cal_L : ℕ → Ω → Fin n_L → 𝒳 × ℝ)
    (X : ℕ → Ω → 𝒳) (Y L : ℕ → Ω → ℝ) (J_L : ℕ → Ω → Fin k)
    {αLo : ℝ} {γ α₀L w₀L : Fin k → ℝ} {ηL σL : ℕ → ℝ}
    (hαLo : αLo ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 < γ j)
    (hα₀L : ∀ j, α₀L j ∈ Icc (-γ j) (1 + γ j)) (hw₀L : ∀ j, 0 < w₀L j)
    (hηL : ∀ t, 0 ≤ ηL t) (hσL : ∀ t, σL t ∈ Icc (0 : ℝ) 1)
    (hηL_lim : Tendsto ηL atTop (𝓝 0)) (hσL_lim : Tendsto σL atTop (𝓝 0))
    (h_meas_L : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      dtaciSampleErr αLo γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t))
    (h_cond_L : ∀ t, P[fun ω ↦ dtaciSampleErr αLo γ α₀L
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) (fun n ↦ J_L n ω) t | ℱ t] =ᵐ[P]
      fun ω ↦ dtaciExpectedErr αLo γ α₀L w₀L ηL σL
        (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
        (fun n ↦ s_L n (X n ω) (Y n ω)) t)
    (hIci : ∀ᵐ ω ∂P, ∀ t,
      splitConformalSet (s_L t) (cal_L t ω) (X t ω)
        (dtaciExpertLevel αLo γ α₀L
          (fun n ↦ conformalQuantileFun fun i ↦ s_L n (cal_L n ω i).1 (cal_L n ω i).2)
          (fun n ↦ s_L n (X n ω) (Y n ω)) t (J_L t ω)) = Set.Ici (L t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      (Set.Iio (L t ω)).indicator (1 : ℝ → ℝ) (Y t ω)) atTop (𝓝 αLo) := by
  have hdt := ae_tendsto_mean_dtaci_score_exceedance ℱ s_L cal_L X Y J_L hαLo hγ hα₀L hw₀L
    hηL hσL hηL_lim hσL_lim h_meas_L h_cond_L
  filter_upwards [hdt, hIci] with ω hω_lim hω_Ici
  refine hω_lim.congr fun N ↦ congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [indicator_Iio_eq_aciErr_of_splitConformalSet_eq_Ici _ _ _ _ _ _ (hω_Ici t)]
  simpa [conformalQuantileFun_apply, sub_sub_cancel] using
    indicator_lt_conformalQuantile_eq_aciErr (s_L t) (cal_L t ω) (X t ω) (Y t ω) _

end OnlineAdaptiveVaR

/-! ### 5. Comparative separation witness: two-sided CP vs. tail-calibrated conformal VaR -/

section ComparativeSeparation

private lemma ae_mem_unitCube (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂unitCubeMeasure ι, ∀ i : ι, ω i ∈ Set.Icc (0 : ℝ) 1 := by
  have hcube : (unitCubeMeasure ι) (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitCubeMeasure_univ_pi]
    simp [Real.volume_Icc]
  have hcompl : (unitCubeMeasure ι) (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
      hcube, measure_univ, tsub_self]
  filter_upwards [mem_ae_iff.mpr hcompl] with ω hω i
  exact hω i (Set.mem_univ i)

private lemma ae_injective_unitCube (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂unitCubeMeasure ι, Function.Injective ω := by
  have h_ac : Measure.map (id : (ι → ℝ) → ι → ℝ) (unitCubeMeasure ι) ≪ volume := by
    rw [Measure.map_id]
    exact unitCubeMeasure_absolutelyContinuous_volume ι
  exact ae_injective_of_map_absolutelyContinuous measurable_id.aemeasurable h_ac

/-- Comparative separation witness on `unitCubeMeasure (Fin 21)` (`n = 20`, `αLo = 1 / 10`,
two-sided global `α = 1 / 5`) with constant predictor `fhat _ = 0` and skewed negative returns
`Z ω i = (0, -(ω i) - 1)`:
1. Classical two-sided residual CP achieves global coverage in `[4 / 5, 89 / 105]`, yet its upper
   endpoint `U_twoSided ω ≥ 0 > (Z ω 20).2` a.e. forces all miscoverage into the lower tail,
   giving `16 / 105 ≤ P.real {ω | (Z ω 20).2 < L_twoSided ω}` (`> 1 / 10 = αLo`).
2. Tail-calibrated `conformalVaRResidual` at `αLo = 1 / 10` on the exact same `Z` controls left-tail
   exceedance probability within `[11 / 210, 1 / 10]`. -/
theorem exists_twoSided_conformal_var_undercoverage_vs_tailCalibrated :
    ∃ (Z : (Fin 21 → ℝ) → Fin 21 → ℝ × ℝ) (fhat : ℝ → ℝ),
      IsExchangeable Z (unitCubeMeasure (Fin 21)) ∧ Measurable Z ∧ Measurable fhat ∧
      let P := unitCubeMeasure (Fin 21)
      let α : ℝ := 1 / 5
      let αLo : ℝ := 1 / 10
      let q_twoSided : (Fin 21 → ℝ) → ℝ := fun ω ↦ (conformalQuantile α
        (fun i : Fin 20 ↦ twoSidedResidualScore fhat (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal
      let L_twoSided : (Fin 21 → ℝ) → ℝ := fun ω ↦ fhat (Z ω (Fin.last 20)).1 - q_twoSided ω
      let U_twoSided : (Fin 21 → ℝ) → ℝ := fun ω ↦ fhat (Z ω (Fin.last 20)).1 + q_twoSided ω
      let L_tail : (Fin 21 → ℝ) → ℝ := fun ω ↦
        conformalVaRResidual fhat (fun i : Fin 20 ↦ Z ω i.castSucc) (Z ω (Fin.last 20)).1 αLo
      (∀ ω, splitConformalSet (twoSidedResidualScore fhat)
          (fun i : Fin 20 ↦ Z ω i.castSucc) (Z ω (Fin.last 20)).1 α =
        Set.Icc (L_twoSided ω) (U_twoSided ω)) ∧
      (4 / 5 : ℝ) ≤ P.real {ω | (Z ω (Fin.last 20)).2 ∈ Set.Icc (L_twoSided ω) (U_twoSided ω)} ∧
      P.real {ω | (Z ω (Fin.last 20)).2 ∈ Set.Icc (L_twoSided ω) (U_twoSided ω)} ≤ (89 / 105 : ℝ) ∧
      (∀ᵐ ω ∂P, (Z ω (Fin.last 20)).2 < U_twoSided ω) ∧
      (16 / 105 : ℝ) ≤ P.real {ω | (Z ω (Fin.last 20)).2 < L_twoSided ω} ∧
      (1 / 10 : ℝ) < P.real {ω | (Z ω (Fin.last 20)).2 < L_twoSided ω} ∧
      P.real {ω | (Z ω (Fin.last 20)).2 < L_tail ω} ≤ (1 / 10 : ℝ) ∧
      (11 / 210 : ℝ) ≤ P.real {ω | (Z ω (Fin.last 20)).2 < L_tail ω} := by
  let f : ℝ → ℝ × ℝ := fun t ↦ (0, -t - 1)
  let Z : (Fin 21 → ℝ) → Fin 21 → ℝ × ℝ := fun ω i ↦ f (ω i)
  let fhat : ℝ → ℝ := fun _ ↦ 0
  have hf : Measurable f := by fun_prop
  have hZ : IsExchangeable Z (unitCubeMeasure (Fin 21)) :=
    (isExchangeable_id_unitCubeMeasure (Fin 21)).comp_post measurable_id.aemeasurable hf
  have hZ_meas : Measurable Z := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hfhat : Measurable fhat := measurable_const
  have hα_mem : (1 / 5 : ℝ) ∈ Set.Ico (1 / ((20 : ℝ) + 1)) 1 := ⟨by norm_num, by norm_num⟩
  have hαLo_mem : (1 / 10 : ℝ) ∈ Set.Ico (1 / ((20 : ℝ) + 1)) 1 := ⟨by norm_num, by norm_num⟩
  let q2 : (Fin 21 → ℝ) → ℝ := fun ω ↦ (conformalQuantile (1 / 5)
    (fun i : Fin 20 ↦ twoSidedResidualScore fhat (Z ω i.castSucc).1 (Z ω i.castSucc).2)).toReal
  have h_Icc : ∀ ω, splitConformalSet (twoSidedResidualScore fhat)
      (fun i : Fin 20 ↦ Z ω i.castSucc) (Z ω (Fin.last 20)).1 (1 / 5) =
      Set.Icc (fhat (Z ω (Fin.last 20)).1 - q2 ω) (fhat (Z ω (Fin.last 20)).1 + q2 ω) :=
    fun ω ↦ (splitConformalSet_twoSidedResidualScore_eq_Icc fhat _ _
      (conformalQuantile_eq_coe_toReal _ hα_mem)).2
  have hq_nonneg : ∀ ω, 0 ≤ q2 ω := fun ω ↦
    (splitConformalSet_twoSidedResidualScore_eq_Icc fhat _ (Z ω (Fin.last 20)).1
      (conformalQuantile_eq_coe_toReal _ hα_mem)).1
  have h_two_inj : ∀ᵐ ω ∂unitCubeMeasure (Fin 21), Function.Injective
      (fun i : Fin 21 ↦ twoSidedResidualScore fhat (Z ω i).1 (Z ω i).2) := by
    filter_upwards [ae_mem_unitCube (Fin 21), ae_injective_unitCube (Fin 21)]
      with ω hmem hinj i j hij
    simp only [twoSidedResidualScore_apply, Z, f, fhat, zero_sub] at hij
    rw [show -(-ω i - 1) = ω i + 1 by ring, show -(-ω j - 1) = ω j + 1 by ring] at hij
    rw [abs_of_nonneg (by linarith [(hmem i).1]), abs_of_nonneg (by linarith [(hmem j).1])] at hij
    exact hinj (by linarith)
  have h_low_inj : ∀ᵐ ω ∂unitCubeMeasure (Fin 21), Function.Injective
      (fun i : Fin 21 ↦ lowerResidualScore fhat (Z ω i).1 (Z ω i).2) := by
    filter_upwards [ae_injective_unitCube (Fin 21)] with ω hinj i j hij
    simp only [lowerResidualScore_apply, Z, f, fhat, zero_sub, neg_sub] at hij
    exact hinj (by linarith)
  have h_cov_ge := measureReal_mem_splitConformalSet_ge hZ hZ_meas.aemeasurable
    (measurable_twoSidedResidualScore hfhat) (α := 1 / 5) (by norm_num)
  have h_cov_le := measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas.aemeasurable
    (measurable_twoSidedResidualScore hfhat) h_two_inj (α := 1 / 5) (by norm_num)
  have h_set_eq : {ω | (Z ω (Fin.last 20)).2 ∈ Set.Icc
        (fhat (Z ω (Fin.last 20)).1 - q2 ω) (fhat (Z ω (Fin.last 20)).1 + q2 ω)} =
      {ω | (Z ω (Fin.last 20)).2 ∈ splitConformalSet (twoSidedResidualScore fhat)
        (fun i : Fin 20 ↦ Z ω i.castSucc) (Z ω (Fin.last 20)).1 (1 / 5)} := by
    ext ω; simp only [Set.mem_ofPred_eq, h_Icc ω]
  have h_lt_U : ∀ᵐ ω ∂unitCubeMeasure (Fin 21),
      (Z ω (Fin.last 20)).2 < fhat (Z ω (Fin.last 20)).1 + q2 ω := by
    filter_upwards [ae_mem_unitCube (Fin 21)] with ω hmem
    have hlast : (Z ω (Fin.last 20)).2 ≤ -1 := by
      simp only [Z, f]; linarith [(hmem (Fin.last 20)).1]
    have hU0 : 0 ≤ fhat (Z ω (Fin.last 20)).1 + q2 ω := by
      simp only [fhat, zero_add]; exact hq_nonneg ω
    linarith
  have hae_compl : {ω | (Z ω (Fin.last 20)).2 < fhat (Z ω (Fin.last 20)).1 - q2 ω} =ᵐ[
        unitCubeMeasure (Fin 21)]
      {ω | (Z ω (Fin.last 20)).2 ∈ splitConformalSet (twoSidedResidualScore fhat)
        (fun i : Fin 20 ↦ Z ω i.castSucc) (Z ω (Fin.last 20)).1 (1 / 5)}ᶜ := by
    filter_upwards [h_lt_U] with ω hU
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, h_Icc ω, Set.mem_Icc, hU.le, and_true,
      not_le]
  have h_two_lower_ge : (16 / 105 : ℝ) ≤ (unitCubeMeasure (Fin 21)).real
      {ω | (Z ω (Fin.last 20)).2 < fhat (Z ω (Fin.last 20)).1 - q2 ω} := by
    rw [measureReal_congr hae_compl, probReal_compl_eq_one_sub₀
      (nullMeasurableSet_mem_splitConformalSet hZ_meas.aemeasurable
        (measurable_twoSidedResidualScore hfhat) (1 / 5))]
    linarith
  have h_tail_le := measureReal_lt_conformalVaRResidual_le hZ hZ_meas.aemeasurable hfhat hαLo_mem
  have h_tail_ge := measureReal_lt_conformalVaRResidual_ge_of_ae_injective hZ hZ_meas.aemeasurable
    hfhat h_low_inj hαLo_mem
  refine ⟨Z, fhat, hZ, hZ_meas, hfhat, h_Icc, ?_, ?_, h_lt_U, h_two_lower_ge, ?_, ?_, ?_⟩
  · rw [h_set_eq]; linarith
  · rw [h_set_eq]; linarith
  · linarith
  · exact h_tail_le
  · linarith

end ComparativeSeparation

end Papers.arxiv_2606_18199
