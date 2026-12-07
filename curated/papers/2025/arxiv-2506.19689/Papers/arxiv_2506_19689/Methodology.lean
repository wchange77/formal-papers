module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Balinsky, A. D. Balinsky, "When Can
   We Reuse a Calibration Set for Multiple Conformal Predictions?", arXiv:2506.19689 (v1),
   https://arxiv.org/abs/2506.19689v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Hoeffding
public import PaperLib.Statistics.Nonparametric.EConformal

/-!
# Conformal E-Prediction with Reusable Calibration Sets: Methodology

Formalization under standard Lean axioms of Section 2 ("Background and Methodology") of
A. A. Balinsky and A. D. Balinsky, *"When Can We Reuse a Calibration Set for Multiple Conformal
Predictions?"* (`arXiv:2506.19689v1`), stated on canonical carriers from
`PaperLib.Probability.Concentration.Hoeffding` and
`PaperLib.Statistics.Nonparametric.EConformal` (`Statistics.HasMarginalCoverage`,
`Statistics.probScoreNonconformity`, `Statistics.eVariableOfNonneg`, and
`Statistics.scorePredictionSet`):

1. **Non-conformity measures and oracle e-conformal coverage**:
   - `IsNonconformityMeasure`: measurable nonnegative non-conformity measure `L : 𝒳 → 𝒴 → ℝ` with
     definitional unfolding (`isNonconformityMeasure_def`), characterization
     (`isNonconformityMeasure_iff`), projection lemmas (`IsNonconformityMeasure.nonneg`,
     `IsNonconformityMeasure.measurable`, `IsNonconformityMeasure.ae_nonneg`,
     `IsNonconformityMeasure.measurable_comp`), classification non-conformity verification
     (`isNonconformityMeasure_probScoreNonconformity`), and oracle e-conformal coverage corollaries
     (`IsNonconformityMeasure.oracleEConformal_coverage`,
     `IsNonconformityMeasure.hasMarginalCoverage_oracle`).
2. **Centered empirical-mean Hoeffding lower confidence bound**:
   - `hoeffding_empiricalMean_centered_lower_bound`: high-probability lower bound `-t` on the
     centered empirical mean `(n : ℝ)⁻¹ * ∑ i, (Z i ω - μ)`, complementing
     `ProbabilityTheory.hoeffding_mean_lt_empiricalMean_add` and
     `ProbabilityTheory.hoeffding_mean_le_empiricalMean_add`.
3. **Modified Markov inequality and reusable calibration guarantees**:
   - `modifiedMarkov_ineq` and `modifiedMarkov_strict_ineq`: Hoeffding-corrected modified Markov
     tail bounds across independent calibration and test probability spaces.
   - `reusableThreshold` and `reusableEConformalSet`: empirical Hoeffding-corrected conformal
     threshold and prediction set (`reusableThreshold_def`, `reusableEConformalSet_def`,
     `@[simp, grind =] mem_reusableEConformalSet_iff`, `measurable_reusableThreshold`).
   - `reusableCalibration_multiple_predictions` and
     `reusableCalibration_simultaneous_strict_coverage`: simultaneous conditional coverage at
     level `1 - αtilde` across arbitrary families `J` of future prediction tasks with calibration
     probability at least `1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)`.
   - `reusableCalibration_product_coverage`, `reusableCalibration_product_coverage_add`, and
     `reusableCalibration_product_strict_coverage`: joint product-measure
     `Statistics.HasMarginalCoverage` on `P_cal.prod P_test` with multiplicative error
     `1 - (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2))` and additive error
     `αtilde + Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)`.
   - `IsNonconformityMeasure.reusableCalibration_multiple_predictions` and
     `IsNonconformityMeasure.reusableCalibration_product_coverage`: direct reusable calibration
     theorems consuming `IsNonconformityMeasure`.

## Main declarations

- `Papers.arxiv_2506_19689.IsNonconformityMeasure`,
  `Papers.arxiv_2506_19689.isNonconformityMeasure_def`,
  `Papers.arxiv_2506_19689.isNonconformityMeasure_iff`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.nonneg`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.measurable`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.ae_nonneg`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.measurable_comp`,
  `Papers.arxiv_2506_19689.isNonconformityMeasure_probScoreNonconformity`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.oracleEConformal_coverage`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.hasMarginalCoverage_oracle`.
- `Papers.arxiv_2506_19689.hoeffding_empiricalMean_centered_lower_bound`.
- `Papers.arxiv_2506_19689.reusableThreshold`,
  `Papers.arxiv_2506_19689.reusableThreshold_def`,
  `Papers.arxiv_2506_19689.measurable_reusableThreshold`,
  `Papers.arxiv_2506_19689.reusableEConformalSet`,
  `Papers.arxiv_2506_19689.reusableEConformalSet_def`,
  `Papers.arxiv_2506_19689.mem_reusableEConformalSet_iff`.
- `Papers.arxiv_2506_19689.modifiedMarkov_ineq`,
  `Papers.arxiv_2506_19689.modifiedMarkov_strict_ineq`,
  `Papers.arxiv_2506_19689.reusableCalibration_multiple_predictions`,
  `Papers.arxiv_2506_19689.reusableCalibration_simultaneous_strict_coverage`,
  `Papers.arxiv_2506_19689.reusableCalibration_product_coverage`,
  `Papers.arxiv_2506_19689.reusableCalibration_product_coverage_add`,
  `Papers.arxiv_2506_19689.reusableCalibration_product_strict_coverage`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.reusableCalibration_multiple_predictions`,
  `Papers.arxiv_2506_19689.IsNonconformityMeasure.reusableCalibration_product_coverage`.

## Source correspondence

From `main.tex` (`arXiv:2506.19689v1`, Section 2: Background and
Methodology):
- Equation `\label{CS}`: `Statistics.HasMarginalCoverage`.
- Definition of Non-conformity Measure and classification score `L(x, y) = 1 - \hat{p}(y|x)`:
  `IsNonconformityMeasure`, `isNonconformityMeasure_def`, `isNonconformityMeasure_iff`,
  `IsNonconformityMeasure.nonneg`, `IsNonconformityMeasure.measurable`,
  `IsNonconformityMeasure.ae_nonneg`, `IsNonconformityMeasure.measurable_comp`,
  `isNonconformityMeasure_probScoreNonconformity`.
- E-test statistics and Equation `\label{Markov}`: `Statistics.eVariableOfNonneg`,
  `Statistics.isEVariable_eVariableOfNonneg`, `Statistics.measureReal_ge_one_div_mul_le`,
  `Statistics.measureReal_ge_integral_div_le`, `Statistics.measureReal_gt_integral_div_le`,
  `IsNonconformityMeasure.oracleEConformal_coverage`,
  `IsNonconformityMeasure.hasMarginalCoverage_oracle`.
- Theorem on Hoeffding's inequality and empirical-mean upper confidence bound:
  `ProbabilityTheory.hoeffding_empiricalMean_ge_le`,
  `ProbabilityTheory.hoeffding_empiricalMean_le_neg_le`,
  `hoeffding_empiricalMean_centered_lower_bound`,
  `ProbabilityTheory.hoeffding_mean_le_empiricalMean_add`,
  `ProbabilityTheory.hoeffding_mean_lt_empiricalMean_add`.
- Equation `\label{main-ineq}` (modified Markov inequality) and reusable calibration set guarantees:
  `reusableThreshold`, `reusableThreshold_def`, `measurable_reusableThreshold`,
  `reusableEConformalSet`, `reusableEConformalSet_def`, `mem_reusableEConformalSet_iff`,
  `modifiedMarkov_ineq`, `modifiedMarkov_strict_ineq`,
  `reusableCalibration_multiple_predictions`, `reusableCalibration_simultaneous_strict_coverage`,
  `reusableCalibration_product_coverage`, `reusableCalibration_product_coverage_add`,
  `reusableCalibration_product_strict_coverage`,
  `IsNonconformityMeasure.reusableCalibration_multiple_predictions`,
  `IsNonconformityMeasure.reusableCalibration_product_coverage`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2506_19689

/-! ### Non-conformity measures and oracle e-conformal coverage -/

section NonconformityMeasures

/-- A jointly measurable nonnegative non-conformity measure `L : 𝒳 → 𝒴 → ℝ` quantifying the
strangeness of a labeled data point `(x, y)`. -/
@[expose] def IsNonconformityMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (L : 𝒳 → 𝒴 → ℝ) : Prop :=
  (∀ x y, 0 ≤ L x y) ∧ Measurable (Function.uncurry L)

/-- Definitional unfolding of `IsNonconformityMeasure`. -/
lemma isNonconformityMeasure_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (L : 𝒳 → 𝒴 → ℝ) :
    IsNonconformityMeasure L = ((∀ x y, 0 ≤ L x y) ∧ Measurable (Function.uncurry L)) :=
  rfl

/-- Characterization of `IsNonconformityMeasure` by pointwise nonnegativity and joint
measurability. -/
lemma isNonconformityMeasure_iff {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {L : 𝒳 → 𝒴 → ℝ} :
    IsNonconformityMeasure L ↔ (∀ x y, 0 ≤ L x y) ∧ Measurable (Function.uncurry L) :=
  Iff.rfl

/-- Every non-conformity measure takes nonnegative values everywhere. -/
protected lemma IsNonconformityMeasure.nonneg {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {L : 𝒳 → 𝒴 → ℝ}
    (hL : IsNonconformityMeasure L) (x : 𝒳) (y : 𝒴) :
    0 ≤ L x y :=
  hL.1 x y

/-- Every non-conformity measure is jointly measurable on `𝒳 × 𝒴`. -/
protected lemma IsNonconformityMeasure.measurable {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {L : 𝒳 → 𝒴 → ℝ}
    (hL : IsNonconformityMeasure L) :
    Measurable (Function.uncurry L) :=
  hL.2

/-- Along any random feature-label pair `(X, Y)`, a non-conformity measure `L` is everywhere
(and hence almost everywhere) nonnegative. -/
protected lemma IsNonconformityMeasure.ae_nonneg {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P : Measure Ω} {L : 𝒳 → 𝒴 → ℝ} (hL : IsNonconformityMeasure L)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) :
    0 ≤ᵐ[P] fun ω ↦ L (X ω) (Y ω) :=
  ae_of_all P fun ω ↦ hL.nonneg (X ω) (Y ω)

/-- Composition of a non-conformity measure `L` with measurable `(X, Y)` is measurable. -/
protected lemma IsNonconformityMeasure.measurable_comp {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {L : 𝒳 → 𝒴 → ℝ} (hL : IsNonconformityMeasure L) {X : Ω → 𝒳} {Y : Ω → 𝒴}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω ↦ L (X ω) (Y ω) :=
  hL.measurable.comp (hX.prodMk hY)

/-- Any jointly measurable conditional class-probability model `pHat` bounded above by `1` induces
a non-conformity measure `Statistics.probScoreNonconformity pHat` (`1 - pHat x y`). -/
theorem isNonconformityMeasure_probScoreNonconformity {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {pHat : 𝒳 → 𝒴 → ℝ}
    (hp_le : ∀ x y, pHat x y ≤ 1) (hp_meas : Measurable (Function.uncurry pHat)) :
    IsNonconformityMeasure (Statistics.probScoreNonconformity pHat) := by
  refine ⟨fun x y ↦ Statistics.probScoreNonconformity_nonneg (hp_le x y), ?_⟩
  have h_eq : Function.uncurry (Statistics.probScoreNonconformity pHat) =
      fun p : 𝒳 × 𝒴 ↦ 1 - Function.uncurry pHat p := by
    funext p
    exact Statistics.probScoreNonconformity_def pHat p.1 p.2
  rw [h_eq]
  exact measurable_const.sub hp_meas

/-- Oracle e-conformal coverage theorem for a non-conformity measure `L` with `P`-integrable
score `ω ↦ L (X ω) (Y ω)`. -/
theorem IsNonconformityMeasure.oracleEConformal_coverage {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : 𝒳 → 𝒴 → ℝ}
    (hL : IsNonconformityMeasure L) {X : Ω → 𝒳} {Y : Ω → 𝒴}
    (hint : Integrable (fun ω ↦ L (X ω) (Y ω)) P) {αtilde : ℝ} (hα : 0 < αtilde) :
    1 - αtilde ≤
      P.real
        {ω | Y ω ∈ Statistics.scorePredictionSet L
          ((∫ ω', L (X ω') (Y ω') ∂P) / αtilde) (X ω)} :=
  Statistics.oracleEConformal_coverage (hL.ae_nonneg X Y) hint hα

/-- Bridge from `IsNonconformityMeasure` to `Statistics.HasMarginalCoverage` at the oracle
e-conformal threshold `(∫ ω, L (X ω) (Y ω) ∂P) / αtilde`. -/
theorem IsNonconformityMeasure.hasMarginalCoverage_oracle {n : ℕ} {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : 𝒳 → 𝒴 → ℝ}
    (hL : IsNonconformityMeasure L) (X_cal : Fin n → Ω → 𝒳) (Y_cal : Fin n → Ω → 𝒴)
    {X : Ω → 𝒳} {Y : Ω → 𝒴} (hint : Integrable (fun ω ↦ L (X ω) (Y ω)) P)
    {αtilde : ℝ} (hα : 0 < αtilde) :
    Statistics.HasMarginalCoverage P X_cal Y_cal X Y
      (fun _ ↦ Statistics.scorePredictionSet L ((∫ ω', L (X ω') (Y ω') ∂P) / αtilde))
      αtilde :=
  Statistics.hasMarginalCoverage_scorePredictionSet_of_oracle
    X_cal Y_cal (hL.ae_nonneg X Y) hint hα

end NonconformityMeasures

/-! ### Centered empirical-mean Hoeffding lower bound -/

section HoeffdingCentered

/-- High-probability lower bound `-t ≤ (n : ℝ)⁻¹ * ∑ i, (Z i ω - μ)` for the centered empirical
mean of `n` independent `[a, b]`-bounded observations with common expectation `μ`. -/
theorem hoeffding_empiricalMean_centered_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {a b μ t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i, AEMeasurable (Z i) P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, Z i ω ∂P = μ) (ht : 0 ≤ t) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P.real {ω | -t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - μ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, sub_self]
    exact measureReal_nonneg
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h_set :
        {ω | -t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - μ)} =
          {ω | μ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω + t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hn_pos.ne']
      constructor <;> intro h <;> linarith
    rw [h_set]
    exact hoeffding_mean_le_empiricalMean_add h_indep h_meas h_mem hab h_mean ht

end HoeffdingCentered

/-! ### Hoeffding-modified Markov inequality and reusable calibration -/

section ModifiedMarkovAndReusableCalibration

/-- Empirical Hoeffding-corrected conformal threshold
`((n : ℝ)⁻¹ * ∑ i : Fin n, L (z_cal i).1 (z_cal i).2 + t) / αtilde` computed from `n`
calibration pairs `z_cal : Fin n → 𝒳 × 𝒴`. -/
@[expose] noncomputable def reusableThreshold {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (n : ℕ)
    (t αtilde : ℝ) (z_cal : Fin n → 𝒳 × 𝒴) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, L (z_cal i).1 (z_cal i).2 + t) / αtilde

/-- Definitional unfolding of `reusableThreshold`. -/
lemma reusableThreshold_def {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (n : ℕ) (t αtilde : ℝ)
    (z_cal : Fin n → 𝒳 × 𝒴) :
    reusableThreshold L n t αtilde z_cal =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, L (z_cal i).1 (z_cal i).2 + t) / αtilde :=
  rfl

/-- Measurability of `reusableThreshold` with respect to calibration outcomes `ω`. -/
lemma measurable_reusableThreshold {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    {L : 𝒳 → 𝒴 → ℝ} {n : ℕ} {t αtilde : ℝ}
    {X_cal : Fin n → Ω → 𝒳} {Y_cal : Fin n → Ω → 𝒴}
    (h_meas : ∀ i, Measurable fun ω ↦ L (X_cal i ω) (Y_cal i ω)) :
    Measurable fun ω ↦
      reusableThreshold L n t αtilde (fun i ↦ (X_cal i ω, Y_cal i ω)) := by
  have h_eq :
      (fun ω ↦ reusableThreshold L n t αtilde (fun i ↦ (X_cal i ω, Y_cal i ω))) =
        fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) + t) / αtilde := by
    funext ω
    exact reusableThreshold_def L n t αtilde (fun i ↦ (X_cal i ω, Y_cal i ω))
  rw [h_eq]
  exact (((Finset.measurable_fun_sum Finset.univ fun i _ ↦ h_meas i).const_mul _).add_const
    _).div_const _

/-- Reusable Hoeffding-corrected e-conformal prediction set at covariate `x` calibrated on `n`
pairs `z_cal : Fin n → 𝒳 × 𝒴` with Hoeffding correction `t` and target level `αtilde`. -/
@[expose] noncomputable def reusableEConformalSet {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (n : ℕ)
    (t αtilde : ℝ) (z_cal : Fin n → 𝒳 × 𝒴) : 𝒳 → Set 𝒴 :=
  Statistics.scorePredictionSet L (reusableThreshold L n t αtilde z_cal)

/-- Definitional unfolding of `reusableEConformalSet`. -/
lemma reusableEConformalSet_def {𝒳 𝒴 : Type*} (L : 𝒳 → 𝒴 → ℝ) (n : ℕ)
    (t αtilde : ℝ) (z_cal : Fin n → 𝒳 × 𝒴) :
    reusableEConformalSet L n t αtilde z_cal =
      Statistics.scorePredictionSet L (reusableThreshold L n t αtilde z_cal) :=
  rfl

/-- Membership characterization for `reusableEConformalSet`. -/
@[simp, grind =]
lemma mem_reusableEConformalSet_iff {𝒳 𝒴 : Type*} {L : 𝒳 → 𝒴 → ℝ} {n : ℕ}
    {t αtilde : ℝ} {z_cal : Fin n → 𝒳 × 𝒴} {x : 𝒳} {y : 𝒴} :
    y ∈ reusableEConformalSet L n t αtilde z_cal x ↔
      L x y ≤ reusableThreshold L n t αtilde z_cal :=
  Statistics.mem_scorePredictionSet_iff

private lemma markov_le_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (h_nonneg : 0 ≤ᵐ[P] Z) (h_int : Integrable Z P)
    {μ m αtilde : ℝ} (h_test_mean : ∫ ω, Z ω ∂P ≤ μ) (hm : μ < m) (hα : 0 < αtilde) :
    P.real {ω | m / αtilde ≤ Z ω} ≤ αtilde := by
  have h_nonneg_int : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg_of_ae h_nonneg
  have hm_pos : 0 < m := lt_of_le_of_lt (h_nonneg_int.trans h_test_mean) hm
  have hc_pos : 0 < m / αtilde := div_pos hm_pos hα
  calc P.real {ω | m / αtilde ≤ Z ω}
    _ = ((m / αtilde) * P.real {ω | m / αtilde ≤ Z ω}) / (m / αtilde) := by
        rw [mul_div_cancel_left₀ _ hc_pos.ne']
    _ ≤ (∫ ω, Z ω ∂P) / (m / αtilde) :=
        div_le_div_of_nonneg_right
          (mul_meas_ge_le_integral_of_nonneg h_nonneg h_int (m / αtilde)) hc_pos.le
    _ = ((∫ ω, Z ω ∂P) / m) * αtilde := by
        field_simp
    _ ≤ 1 * αtilde := by
        gcongr
        exact (div_le_one hm_pos).2 (h_test_mean.trans hm.le)
    _ = αtilde := one_mul αtilde

private lemma markov_strict_le_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (h_nonneg : 0 ≤ᵐ[P] Z) (h_int : Integrable Z P)
    {μ m αtilde : ℝ} (h_test_mean : ∫ ω, Z ω ∂P ≤ μ) (hm : μ < m) (hα : 0 < αtilde) :
    P.real {ω | m / αtilde < Z ω} ≤ αtilde := by
  have hm_pos : 0 < m := lt_of_le_of_lt ((integral_nonneg_of_ae h_nonneg).trans h_test_mean) hm
  have hc_pos : 0 < m / αtilde := div_pos hm_pos hα
  have h_mul := mul_meas_ge_le_lintegral₀ h_int.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal (m / αtilde))
  have h_lt_top : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nonneg]
    exact ENNReal.ofReal_lt_top
  have h_ne_top : P {ω | m / αtilde ≤ Z ω} ≠ ⊤ := by
    have hsub : P {ω | m / αtilde ≤ Z ω} ≤
        P {ω | ENNReal.ofReal (m / αtilde) ≤ ENNReal.ofReal (Z ω)} :=
      measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω
    have h1 : ENNReal.ofReal (m / αtilde) * P {ω | m / αtilde ≤ Z ω} < ⊤ :=
      lt_of_le_of_lt (le_trans (by gcongr) h_mul) h_lt_top
    rcases ENNReal.mul_lt_top_iff.mp h1 with ⟨_, hb⟩ | ha0 | hb0
    · exact hb.ne
    · exact absurd ha0 (ENNReal.ofReal_pos.mpr hc_pos).ne'
    · simp [hb0]
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt) h_ne_top).trans
    (markov_le_of_lt h_nonneg h_int h_test_mean hm hα)

private lemma probReal_le_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (h_nonneg : 0 ≤ᵐ[P] Z) (h_int : Integrable Z P)
    {μ m αtilde : ℝ} (h_test_mean : ∫ ω, Z ω ∂P ≤ μ) (hm : μ < m) (hα : 0 < αtilde) :
    1 - αtilde ≤ P.real {ω | Z ω ≤ m / αtilde} := by
  have h_strict := markov_strict_le_of_lt h_nonneg h_int h_test_mean hm hα
  have h_null : NullMeasurableSet {ω | Z ω ≤ m / αtilde} P :=
    nullMeasurableSet_le h_int.aemeasurable aemeasurable_const
  have h_compl : {ω | Z ω ≤ m / αtilde}ᶜ = {ω | m / αtilde < Z ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [← h_compl, probReal_compl_eq_one_sub₀ h_null] at h_strict
  linarith

private lemma probReal_lt_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (h_nonneg : 0 ≤ᵐ[P] Z) (h_int : Integrable Z P)
    {μ m αtilde : ℝ} (h_test_mean : ∫ ω, Z ω ∂P ≤ μ) (hm : μ < m) (hα : 0 < αtilde) :
    1 - αtilde ≤ P.real {ω | Z ω < m / αtilde} := by
  have h_markov := markov_le_of_lt h_nonneg h_int h_test_mean hm hα
  have h_null : NullMeasurableSet {ω | Z ω < m / αtilde} P :=
    nullMeasurableSet_lt h_int.aemeasurable aemeasurable_const
  have h_compl : {ω | Z ω < m / αtilde}ᶜ = {ω | m / αtilde ≤ Z ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [← h_compl, probReal_compl_eq_one_sub₀ h_null] at h_markov
  linarith

private lemma prod_marginal_coverage_aux
    {Ω_cal Ω_test : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {A : Set (Ω_cal × Ω_test)} (hA : MeasurableSet A)
    {E_cal : Set Ω_cal} (hE_cal : MeasurableSet E_cal)
    {n : ℕ} {a b t αtilde : ℝ}
    (h_cal_cov : 1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤ P_cal.real E_cal)
    (h_slice : ∀ ω ∈ E_cal, 1 - αtilde ≤ P_test.real (Prod.mk ω ⁻¹' A)) :
    (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)) ≤
      (P_cal.prod P_test).real A := by
  rcases le_or_gt αtilde 1 with hα1 | hα1
  · have h_ennreal :
        ENNReal.ofReal ((1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2))) ≤
          (P_cal.prod P_test) A := by
      calc ENNReal.ofReal ((1 - αtilde) *
            (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)))
        _ ≤ ENNReal.ofReal ((1 - αtilde) * P_cal.real E_cal) := by
            gcongr
        _ = ENNReal.ofReal (1 - αtilde) * P_cal E_cal := by
            rw [ENNReal.ofReal_mul (sub_nonneg.mpr hα1), ofReal_measureReal]
        _ = ∫⁻ _ in E_cal, ENNReal.ofReal (1 - αtilde) ∂P_cal := by
            rw [setLIntegral_const E_cal (ENNReal.ofReal (1 - αtilde)), mul_comm]
        _ ≤ ∫⁻ ω in E_cal, P_test (Prod.mk ω ⁻¹' A) ∂P_cal := by
            refine setLIntegral_mono' hE_cal fun ω hω ↦ ?_
            rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (h_slice ω hω)
        _ ≤ ∫⁻ ω, P_test (Prod.mk ω ⁻¹' A) ∂P_cal :=
            lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)
        _ = (P_cal.prod P_test) A := (Measure.prod_apply hA).symm
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h_ennreal
  · have hexp : Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h_pos : (0 : ℝ) ≤ 2 * (n : ℝ) * t ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have h_nonpos :
        (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα1.le) (sub_nonneg.mpr hexp)
    exact h_nonpos.trans measureReal_nonneg

/-- **Hoeffding-modified Markov inequality**: with `P_cal`-probability at least
`1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)`, the empirical threshold
`((n : ℝ)⁻¹ * ∑ i, Z_cal i ω + t) / αtilde` bounds the `P_test`-tail probability of `Z_test`
by `αtilde`. -/
theorem modifiedMarkov_ineq
    {Ω_cal Ω_test : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal]
    {n : ℕ} {Z_cal : Fin n → Ω_cal → ℝ} {Z_test : Ω_test → ℝ}
    {a b μ t αtilde : ℝ}
    (h_indep : iIndepFun Z_cal P_cal)
    (h_meas : ∀ i, AEMeasurable (Z_cal i) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, Z_cal i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, Z_cal i ω ∂P_cal = μ)
    (h_nonneg : 0 ≤ᵐ[P_test] Z_test) (h_int : Integrable Z_test P_test)
    (h_test_mean : ∫ ω', Z_test ω' ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P_cal.real {ω | P_test.real {ω' |
        ((n : ℝ)⁻¹ * ∑ i : Fin n, Z_cal i ω + t) / αtilde ≤ Z_test ω'} ≤ αtilde} := by
  refine (hoeffding_mean_lt_empiricalMean_add h_indep h_meas h_mem hab h_mean ht).trans ?_
  refine measureReal_mono fun ω hω ↦ ?_
  exact markov_le_of_lt h_nonneg h_int h_test_mean hω hα

/-- Strict-tail variant of the Hoeffding-modified Markov inequality `modifiedMarkov_ineq`. -/
theorem modifiedMarkov_strict_ineq
    {Ω_cal Ω_test : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal]
    {n : ℕ} {Z_cal : Fin n → Ω_cal → ℝ} {Z_test : Ω_test → ℝ}
    {a b μ t αtilde : ℝ}
    (h_indep : iIndepFun Z_cal P_cal)
    (h_meas : ∀ i, AEMeasurable (Z_cal i) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, Z_cal i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, Z_cal i ω ∂P_cal = μ)
    (h_nonneg : 0 ≤ᵐ[P_test] Z_test) (h_int : Integrable Z_test P_test)
    (h_test_mean : ∫ ω', Z_test ω' ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P_cal.real {ω | P_test.real {ω' |
        ((n : ℝ)⁻¹ * ∑ i : Fin n, Z_cal i ω + t) / αtilde < Z_test ω'} ≤ αtilde} := by
  refine (hoeffding_mean_lt_empiricalMean_add h_indep h_meas h_mem hab h_mean ht).trans ?_
  refine measureReal_mono fun ω hω ↦ ?_
  exact markov_strict_le_of_lt h_nonneg h_int h_test_mean hω hα

/-- **Simultaneous reusable calibration guarantee**: with `P_cal`-probability at least
`1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)`, a single calibration sample yields conditional
`P_test`-coverage at least `1 - αtilde` simultaneously for every future prediction task `j : J`.
-/
theorem reusableCalibration_multiple_predictions
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {n : ℕ} {a b μ t αtilde : ℝ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴}
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_meas_cal : ∀ i, AEMeasurable (fun ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (h_nonneg : ∀ j, 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test j ω') (Y_test j ω'))
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P_cal.real {ω | ∀ j : J, 1 - αtilde ≤ P_test.real {ω' |
        Y_test j ω' ∈ reusableEConformalSet L n t αtilde
          (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test j ω')}} := by
  simp only [mem_reusableEConformalSet_iff, reusableThreshold_def]
  refine (hoeffding_mean_lt_empiricalMean_add
    h_indep h_meas_cal h_mem hab h_mean ht).trans ?_
  refine measureReal_mono fun ω hω j ↦ ?_
  exact probReal_le_of_lt (h_nonneg j) (h_int j) (h_test_mean j) hω hα

/-- Strict-threshold simultaneous reusable calibration guarantee across an arbitrary family `J`
of future prediction tasks. -/
theorem reusableCalibration_simultaneous_strict_coverage
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {n : ℕ} {a b μ t αtilde : ℝ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴}
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_meas_cal : ∀ i, AEMeasurable (fun ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (h_nonneg : ∀ j, 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test j ω') (Y_test j ω'))
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P_cal.real {ω | ∀ j : J, 1 - αtilde ≤ P_test.real {ω' |
        Y_test j ω' ∈ Statistics.strictScorePredictionSet L
          (reusableThreshold L n t αtilde (fun i ↦ (X_cal i ω, Y_cal i ω))) (X_test j ω')}} := by
  simp only [Statistics.mem_strictScorePredictionSet_iff, reusableThreshold_def]
  refine (hoeffding_mean_lt_empiricalMean_add
    h_indep h_meas_cal h_mem hab h_mean ht).trans ?_
  refine measureReal_mono fun ω hω j ↦ ?_
  exact probReal_lt_of_lt (h_nonneg j) (h_int j) (h_test_mean j) hω hα

/-- Product-measure marginal coverage guarantee (`Statistics.HasMarginalCoverage`) for
`reusableEConformalSet` on `(Ω_cal × Ω_test, P_cal.prod P_test)` at multiplicative error level
`1 - (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2))`. -/
theorem reusableCalibration_product_coverage
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {n : ℕ} {a b μ t αtilde : ℝ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴}
    (hL : Measurable (Function.uncurry L))
    (hX_cal : ∀ i, Measurable (X_cal i)) (hY_cal : ∀ i, Measurable (Y_cal i))
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (hX_test : ∀ j, Measurable (X_test j)) (hY_test : ∀ j, Measurable (Y_test j))
    (h_nonneg : ∀ j, 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test j ω') (Y_test j ω'))
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) (j : J) :
    Statistics.HasMarginalCoverage (P_cal.prod P_test)
      (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
      (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
      (reusableEConformalSet L n t αtilde)
      (1 - (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2))) := by
  rw [Statistics.hasMarginalCoverage_iff, sub_sub_cancel]
  simp only [mem_reusableEConformalSet_iff]
  have h_cal_score : ∀ i, Measurable (fun ω ↦ L (X_cal i ω) (Y_cal i ω)) :=
    fun i ↦ hL.comp ((hX_cal i).prodMk (hY_cal i))
  have h_test_score : Measurable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) :=
    hL.comp ((hX_test j).prodMk (hY_test j))
  have h_thresh_cal := measurable_reusableThreshold h_cal_score (t := t) (αtilde := αtilde)
  have hA : MeasurableSet {p : Ω_cal × Ω_test | L (X_test j p.2) (Y_test j p.2) ≤
      reusableThreshold L n t αtilde (fun i ↦ (X_cal i p.1, Y_cal i p.1))} :=
    measurableSet_le (h_test_score.comp measurable_snd) (h_thresh_cal.comp measurable_fst)
  have hE_cal : MeasurableSet
      {ω : Ω_cal | μ < (n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) + t} :=
    measurableSet_lt measurable_const (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      h_cal_score i).const_mul _).add_const _)
  have h_cal_cov := hoeffding_mean_lt_empiricalMean_add h_indep
    (fun i ↦ (h_cal_score i).aemeasurable) h_mem hab h_mean ht
  refine prod_marginal_coverage_aux hA hE_cal h_cal_cov fun ω hω ↦ ?_
  have h_pre : Prod.mk ω ⁻¹' {p : Ω_cal × Ω_test | L (X_test j p.2) (Y_test j p.2) ≤
      reusableThreshold L n t αtilde (fun i ↦ (X_cal i p.1, Y_cal i p.1))} =
      {ω' | L (X_test j ω') (Y_test j ω') ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) + t) / αtilde} := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, reusableThreshold_def]
  rw [h_pre]
  exact probReal_le_of_lt (h_nonneg j) (h_int j) (h_test_mean j) hω hα

/-- Additive-error product-measure `Statistics.HasMarginalCoverage` for reusable Hoeffding
calibration: error level `αtilde + Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)`. -/
theorem reusableCalibration_product_coverage_add
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {n : ℕ} {a b μ t αtilde : ℝ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴}
    (hL : Measurable (Function.uncurry L))
    (hX_cal : ∀ i, Measurable (X_cal i)) (hY_cal : ∀ i, Measurable (Y_cal i))
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (hX_test : ∀ j, Measurable (X_test j)) (hY_test : ∀ j, Measurable (Y_test j))
    (h_nonneg : ∀ j, 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test j ω') (Y_test j ω'))
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) (j : J) :
    Statistics.HasMarginalCoverage (P_cal.prod P_test)
      (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
      (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
      (reusableEConformalSet L n t αtilde)
      (αtilde + Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)) := by
  have h_prod := Statistics.hasMarginalCoverage_iff.mp
    (reusableCalibration_product_coverage hL hX_cal hY_cal h_indep h_mem hab h_mean
      hX_test hY_test h_nonneg h_int h_test_mean ht hα j)
  rw [sub_sub_cancel] at h_prod
  have hexp_pos : 0 < Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := Real.exp_pos _
  have h_alg :
      1 - (αtilde + Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)) ≤
        (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2)) := by
    nlinarith
  exact Statistics.hasMarginalCoverage_iff.mpr (h_alg.trans h_prod)

/-- Strict-threshold product-measure `Statistics.HasMarginalCoverage` for reusable Hoeffding
calibration on `(Ω_cal × Ω_test, P_cal.prod P_test)`. -/
theorem reusableCalibration_product_strict_coverage
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {n : ℕ} {a b μ t αtilde : ℝ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴}
    (hL : Measurable (Function.uncurry L))
    (hX_cal : ∀ i, Measurable (X_cal i)) (hY_cal : ∀ i, Measurable (Y_cal i))
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (hX_test : ∀ j, Measurable (X_test j)) (hY_test : ∀ j, Measurable (Y_test j))
    (h_nonneg : ∀ j, 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test j ω') (Y_test j ω'))
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) (j : J) :
    Statistics.HasMarginalCoverage (P_cal.prod P_test)
      (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
      (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
      (fun z_cal ↦ Statistics.strictScorePredictionSet L (reusableThreshold L n t αtilde z_cal))
      (1 - (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2))) := by
  rw [Statistics.hasMarginalCoverage_iff, sub_sub_cancel]
  simp only [Statistics.mem_strictScorePredictionSet_iff]
  have h_cal_score : ∀ i, Measurable (fun ω ↦ L (X_cal i ω) (Y_cal i ω)) :=
    fun i ↦ hL.comp ((hX_cal i).prodMk (hY_cal i))
  have h_test_score : Measurable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) :=
    hL.comp ((hX_test j).prodMk (hY_test j))
  have h_thresh_cal := measurable_reusableThreshold h_cal_score (t := t) (αtilde := αtilde)
  have hA : MeasurableSet {p : Ω_cal × Ω_test | L (X_test j p.2) (Y_test j p.2) <
      reusableThreshold L n t αtilde (fun i ↦ (X_cal i p.1, Y_cal i p.1))} :=
    measurableSet_lt (h_test_score.comp measurable_snd) (h_thresh_cal.comp measurable_fst)
  have hE_cal : MeasurableSet
      {ω : Ω_cal | μ < (n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) + t} :=
    measurableSet_lt measurable_const (((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      h_cal_score i).const_mul _).add_const _)
  have h_cal_cov := hoeffding_mean_lt_empiricalMean_add h_indep
    (fun i ↦ (h_cal_score i).aemeasurable) h_mem hab h_mean ht
  refine prod_marginal_coverage_aux hA hE_cal h_cal_cov fun ω hω ↦ ?_
  have h_pre : Prod.mk ω ⁻¹' {p : Ω_cal × Ω_test | L (X_test j p.2) (Y_test j p.2) <
      reusableThreshold L n t αtilde (fun i ↦ (X_cal i p.1, Y_cal i p.1))} =
      {ω' | L (X_test j ω') (Y_test j ω') <
        ((n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) + t) / αtilde} := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, reusableThreshold_def]
  rw [h_pre]
  exact probReal_lt_of_lt (h_nonneg j) (h_int j) (h_test_mean j) hω hα

/-- Direct simultaneous reusable calibration theorem for a non-conformity measure
`IsNonconformityMeasure L` with measurable calibration covariates and labels. -/
theorem IsNonconformityMeasure.reusableCalibration_multiple_predictions
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} (hL : IsNonconformityMeasure L) {n : ℕ} {a b μ t αtilde : ℝ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴}
    (hX_cal : ∀ i, Measurable (X_cal i)) (hY_cal : ∀ i, Measurable (Y_cal i))
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P_cal.real {ω | ∀ j : J, 1 - αtilde ≤ P_test.real {ω' |
        Y_test j ω' ∈ reusableEConformalSet L n t αtilde
          (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test j ω')}} :=
  Papers.arxiv_2506_19689.reusableCalibration_multiple_predictions h_indep
    (fun i ↦ (hL.measurable_comp (hX_cal i) (hY_cal i)).aemeasurable)
    h_mem hab h_mean (fun j ↦ hL.ae_nonneg (X_test j) (Y_test j)) h_int h_test_mean ht hα

/-- Direct product-measure marginal coverage theorem for a non-conformity measure
`IsNonconformityMeasure L` on `(Ω_cal × Ω_test, P_cal.prod P_test)`. -/
theorem IsNonconformityMeasure.reusableCalibration_product_coverage
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} (hL : IsNonconformityMeasure L) {n : ℕ} {a b μ t αtilde : ℝ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴}
    (hX_cal : ∀ i, Measurable (X_cal i)) (hY_cal : ∀ i, Measurable (Y_cal i))
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (hX_test : ∀ j, Measurable (X_test j)) (hY_test : ∀ j, Measurable (Y_test j))
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ)
    (ht : 0 ≤ t) (hα : 0 < αtilde) (j : J) :
    Statistics.HasMarginalCoverage (P_cal.prod P_test)
      (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
      (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
      (reusableEConformalSet L n t αtilde)
      (1 - (1 - αtilde) * (1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2))) :=
  Papers.arxiv_2506_19689.reusableCalibration_product_coverage hL.measurable hX_cal hY_cal
    h_indep h_mem hab h_mean hX_test hY_test
    (fun k ↦ hL.ae_nonneg (X_test k) (Y_test k)) h_int h_test_mean ht hα j

end ModifiedMarkovAndReusableCalibration

end Papers.arxiv_2506_19689
