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

public import Papers.arxiv_2506_19689.CifarCnn
public import Papers.arxiv_2506_19689.Methodology

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# CIFAR-10 Calibration Bounds, Coverage Guarantees, and Cardinality Distribution

Formalization under standard Lean axioms of Section 3.2 ("Inductive Conformal Prediction with
e-test statistics"), Equation `\label{main_cr}`, and Table 1 of A. A. Balinsky and A. D. Balinsky,
*"When Can We Reuse a Calibration Set for Multiple Conformal Predictions?"* (`arXiv:2506.19689v1`):

1. **CIFAR-10 Hoeffding Correction and Reusable Coverage Guarantee**:
   - Numerical constants (`cifar10EmpiricalMean`, `cifar10HoeffdingSlack`, `cifar10AlphaTilde`,
     `cifar10Threshold`) and exponential confidence bounds (`cifar10_hoeffding_exponent_eq`,
     `cifar10_calibration_confidence_gt`, `cifar10_corrected_mean_eq`,
     `cifar10_corrected_mean_lt`, `cifar10_hoeffding_threshold_lt`).
   - Multi-task reusable calibration guarantee for 10-class probability classifiers
     (`cifar10_reusable_calibration_guarantee`, `cifar10_reusable_calibration_confidence_gt`) and
     strict coverage at threshold `89 / 100` (`cifar10_strict_coverage_at_point_eight_nine`,
     `cifar10_calibration_event_strict_coverage_at_point_eight_nine`,
     `cifar10_hoeffdingThreshold_lt_point_eight_nine`,
     `cifar10_reusable_point_eight_nine_guarantee`).
2. **Prediction Set Cardinality Bounds and Empirical Size Distribution**:
   - Upper cardinality bound `≤ 9` at threshold `89 / 100` (`cifar10_predSet_card_le_nine`) and
     pigeonhole non-emptiness for thresholds `≥ 9 / 10`
     (`cifar10_predSet_nonempty_of_ge_nine_tenths`).
   - Bucketed prediction-set cardinality counter (`labelSetSizeBucket`,
     `labelSetSizeBucketCounts`, `sum_labelSetSizeBucketCounts_eq`) and the observed 5,000-sample
     distribution (`cifar10Table1Counts`, `cifar10_table1_total_eq`).

## Main declarations

- `Papers.arxiv_2506_19689.cifar10EmpiricalMean`,
  `Papers.arxiv_2506_19689.cifar10HoeffdingSlack`,
  `Papers.arxiv_2506_19689.cifar10AlphaTilde`,
  `Papers.arxiv_2506_19689.cifar10Threshold`,
  `Papers.arxiv_2506_19689.cifar10_hoeffding_exponent_eq`,
  `Papers.arxiv_2506_19689.cifar10_calibration_confidence_gt`,
  `Papers.arxiv_2506_19689.cifar10_corrected_mean_eq`,
  `Papers.arxiv_2506_19689.cifar10_corrected_mean_lt`,
  `Papers.arxiv_2506_19689.cifar10_hoeffding_threshold_lt`,
  `Papers.arxiv_2506_19689.cifar10_reusable_calibration_guarantee`,
  `Papers.arxiv_2506_19689.cifar10_reusable_calibration_confidence_gt`,
  `Papers.arxiv_2506_19689.cifar10_strict_coverage_at_point_eight_nine`,
  `Papers.arxiv_2506_19689.cifar10_calibration_event_strict_coverage_at_point_eight_nine`,
  `Papers.arxiv_2506_19689.cifar10_hoeffdingThreshold_lt_point_eight_nine`,
  `Papers.arxiv_2506_19689.cifar10_reusable_point_eight_nine_guarantee`.
- `Papers.arxiv_2506_19689.cifar10_predSet_card_le_nine`,
  `Papers.arxiv_2506_19689.cifar10_predSet_nonempty_of_ge_nine_tenths`,
  `Papers.arxiv_2506_19689.labelSetSizeBucket`,
  `Papers.arxiv_2506_19689.labelSetSizeBucketCounts`,
  `Papers.arxiv_2506_19689.sum_labelSetSizeBucketCounts_eq`,
  `Papers.arxiv_2506_19689.cifar10Table1Counts`,
  `Papers.arxiv_2506_19689.cifar10_table1_total_eq`.

## Source correspondence

From `main.tex` (`arXiv:2506.19689v1`):
- Section 3.2 (`Inductive Conformal Prediction with e-test statistics`), Equation `\label{main_cr}`,
  and Table 1: `cifar10EmpiricalMean`, `cifar10HoeffdingSlack`, `cifar10AlphaTilde`,
  `cifar10Threshold`, `cifar10_hoeffding_exponent_eq`, `cifar10_calibration_confidence_gt`,
  `cifar10_corrected_mean_eq`, `cifar10_corrected_mean_lt`, `cifar10_hoeffding_threshold_lt`,
  `cifar10_reusable_calibration_guarantee`, `cifar10_reusable_calibration_confidence_gt`,
  `cifar10_strict_coverage_at_point_eight_nine`,
  `cifar10_calibration_event_strict_coverage_at_point_eight_nine`,
  `cifar10_hoeffdingThreshold_lt_point_eight_nine`,
  `cifar10_reusable_point_eight_nine_guarantee`, `cifar10_predSet_card_le_nine`,
  `cifar10_predSet_nonempty_of_ge_nine_tenths`, `labelSetSizeBucket`, `labelSetSizeBucketCounts`,
  `sum_labelSetSizeBucketCounts_eq`, `cifar10Table1Counts`, `cifar10_table1_total_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Finset

namespace Papers.arxiv_2506_19689

/-! ### CIFAR-10 Hoeffding correction and reusable calibration guarantees -/

section HoeffdingCalibrationGuarantee

/-- Observed empirical mean non-conformity score `0.15795493` on the 5,000-sample CIFAR-10
calibration set. -/
noncomputable def cifar10EmpiricalMean : ℝ :=
  15795493 / 100000000

/-- Chosen Hoeffding concentration slack `t = 1 / 50 = 0.02`. -/
noncomputable def cifar10HoeffdingSlack : ℝ :=
  1 / 50

/-- Chosen target miscoverage parameter `αtilde = 1 / 5 = 0.2`. -/
noncomputable def cifar10AlphaTilde : ℝ :=
  1 / 5

/-- Resulting CIFAR-10 non-conformity cutoff threshold `0.89 = 89 / 100`. -/
noncomputable def cifar10Threshold : ℝ :=
  89 / 100

/-- Definitional unfolding of `cifar10EmpiricalMean`. -/
lemma cifar10EmpiricalMean_def : cifar10EmpiricalMean = 15795493 / 100000000 := rfl

/-- Definitional unfolding of `cifar10HoeffdingSlack`. -/
lemma cifar10HoeffdingSlack_def : cifar10HoeffdingSlack = 1 / 50 := rfl

/-- Definitional unfolding of `cifar10AlphaTilde`. -/
lemma cifar10AlphaTilde_def : cifar10AlphaTilde = 1 / 5 := rfl

/-- Definitional unfolding of `cifar10Threshold`. -/
lemma cifar10Threshold_def : cifar10Threshold = 89 / 100 := rfl

/-- Exact Hoeffding rate exponent `2 * 5000 * (1 / 50)^2 / (1 - 0)^2 = 4` for `n = 5000`
calibration points in `[0, 1]` with slack `t = 1 / 50`. -/
theorem cifar10_hoeffding_exponent_eq :
    2 * (cifar10CalibSize : ℝ) * cifar10HoeffdingSlack ^ 2 / (1 - 0 : ℝ) ^ 2 = 4 := by
  rw [cifar10CalibSize_def, cifar10HoeffdingSlack_def]
  norm_num

/-- Strict confidence bound `98 / 100 < 1 - Real.exp (-4)` for the Hoeffding calibration
confidence level on `n = 5000` samples with slack `t = 1 / 50`. -/
theorem cifar10_calibration_confidence_gt : (98 / 100 : ℝ) < 1 - Real.exp (-4) := by
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero), Real.exp_one_gt_d9]
  have hpow : (50 : ℝ) < Real.exp 1 ^ 4 := by
    calc (50 : ℝ) < (27 / 10 : ℝ) ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := by gcongr
  have hexp_neg4 : Real.exp (-4) = (Real.exp 1 ^ 4)⁻¹ := by
    rw [← Real.exp_nat_mul, mul_one, Real.exp_neg]
    norm_num
  have hinv : Real.exp (-4) < 1 / 50 := by
    rw [hexp_neg4, one_div]
    exact inv_strictAnti₀ (by positivity) hpow
  linarith

/-- Exact rational value `17795493 / 100000000` (`0.17795493`) of the Hoeffding-corrected
empirical mean `cifar10EmpiricalMean + cifar10HoeffdingSlack`. -/
theorem cifar10_corrected_mean_eq :
    cifar10EmpiricalMean + cifar10HoeffdingSlack = 17795493 / 100000000 := by
  rw [cifar10EmpiricalMean_def, cifar10HoeffdingSlack_def]
  norm_num

/-- Strict upper bound `cifar10EmpiricalMean + cifar10HoeffdingSlack < 178 / 1000` (`0.178`). -/
theorem cifar10_corrected_mean_lt :
    cifar10EmpiricalMean + cifar10HoeffdingSlack < 178 / 1000 := by
  rw [cifar10_corrected_mean_eq]
  norm_num

/-- Strict upper bound `(cifar10EmpiricalMean + cifar10HoeffdingSlack) / cifar10AlphaTilde <
cifar10Threshold` (`0.88977465 < 0.89`). -/
theorem cifar10_hoeffding_threshold_lt :
    (cifar10EmpiricalMean + cifar10HoeffdingSlack) / cifar10AlphaTilde < cifar10Threshold := by
  rw [cifar10_corrected_mean_eq, cifar10AlphaTilde_def, cifar10Threshold_def]
  norm_num

/-- **CIFAR-10 reusable calibration guarantee**: for any 10-class probability classifier `pHat`
taking values in `[0, 1]`, any 5,000-sample independent calibration sequence `(X_cal, Y_cal)` with
common expected non-conformity `μ`, and any family of test pairs `(X_test j, Y_test j)` (`j : J`)
with expected non-conformity at most `μ`, with `P_cal`-probability at least `1 - Real.exp (-4)`
(and hence strictly greater than `98 / 100`), the single empirical threshold
`reusableThreshold (Statistics.probScoreNonconformity pHat) 5000 (1 / 50) (1 / 5)` achieves
conditional test coverage at least `4 / 5` simultaneously across all `j : J`. -/
theorem cifar10_reusable_calibration_guarantee
    {Ω_cal Ω_test 𝒳 J : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {pHat : 𝒳 → Fin 10 → ℝ} (hp : ∀ x y, pHat x y ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℝ} {X_cal : Fin 5000 → Ω_cal → 𝒳} {Y_cal : Fin 5000 → Ω_cal → Fin 10}
    (h_indep : iIndepFun
      (fun i ω ↦ Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_meas_cal : ∀ i, AEMeasurable
      (fun ω ↦ Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mean : ∀ i,
      ∫ ω, Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → Fin 10}
    (h_meas_test : ∀ j, AEMeasurable
      (fun ω' ↦ Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j,
      ∫ ω', Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ∂P_test ≤ μ) :
    1 - Real.exp (-4) ≤ P_cal.real {ω | ∀ j : J, (4 / 5 : ℝ) ≤ P_test.real {ω' |
      Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ≤
        reusableThreshold (Statistics.probScoreNonconformity pHat) 5000
          (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω))}} := by
  have h_mem : ∀ i, ∀ᵐ ω ∂P_cal,
      Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω) ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ae_of_all _ fun ω ↦ Statistics.probScoreNonconformity_mem_Icc (hp _ _)
  have h_nonneg : ∀ j, 0 ≤ᵐ[P_test]
      fun ω' ↦ Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') :=
    fun j ↦ ae_of_all _ fun ω' ↦ Statistics.probScoreNonconformity_nonneg (hp _ _).2
  have h_int : ∀ j, Integrable
      (fun ω' ↦ Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω')) P_test := by
    intro j
    refine Integrable.of_bound (h_meas_test j).aestronglyMeasurable 1 (ae_of_all _ fun ω' ↦ ?_)
    have h_icc := Statistics.probScoreNonconformity_mem_Icc (hp (X_test j ω') (Y_test j ω'))
    rw [Real.norm_of_nonneg h_icc.1]
    exact h_icc.2
  have h_sim := reusableCalibration_multiple_predictions
    (a := 0) (b := 1) (t := 1 / 50) (αtilde := 1 / 5)
    h_indep h_meas_cal h_mem (by norm_num) h_mean h_nonneg h_int h_test_mean
    (by norm_num) (by norm_num)
  have hexp_eq :
      -2 * ((5000 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2 = -4 := by
    norm_num
  have hcov_eq : (1 - (1 / 5 : ℝ)) = 4 / 5 := by norm_num
  simp only [mem_reusableEConformalSet_iff] at h_sim
  rw [hexp_eq, hcov_eq] at h_sim
  exact h_sim

/-- Corollary of `cifar10_reusable_calibration_guarantee` expressed in terms of
`reusableEConformalSet` and strict `98 / 100` calibration confidence. -/
theorem cifar10_reusable_calibration_confidence_gt
    {Ω_cal Ω_test 𝒳 J : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {pHat : 𝒳 → Fin 10 → ℝ} (hp : ∀ x y, pHat x y ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℝ} {X_cal : Fin 5000 → Ω_cal → 𝒳} {Y_cal : Fin 5000 → Ω_cal → Fin 10}
    (h_indep : iIndepFun
      (fun i ω ↦ Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_meas_cal : ∀ i, AEMeasurable
      (fun ω ↦ Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mean : ∀ i,
      ∫ ω, Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → Fin 10}
    (h_meas_test : ∀ j, AEMeasurable
      (fun ω' ↦ Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j,
      ∫ ω', Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ∂P_test ≤ μ) :
    (98 / 100 : ℝ) < P_cal.real {ω | ∀ j : J, (4 / 5 : ℝ) ≤ P_test.real {ω' |
      Y_test j ω' ∈ reusableEConformalSet (Statistics.probScoreNonconformity pHat) 5000
        (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test j ω')}} := by
  have h_gar := cifar10_reusable_calibration_guarantee hp h_indep h_meas_cal h_mean
    h_meas_test h_test_mean
  simp only [mem_reusableEConformalSet_iff]
  exact lt_of_lt_of_le cifar10_calibration_confidence_gt h_gar

/-- **Strict coverage at threshold `89 / 100`**: whenever a nonnegative
integrable test score `ω' ↦ L (X_test ω') (Y_test ω')` has expectation at most
`cifar10EmpiricalMean + cifar10HoeffdingSlack`, the closed prediction set at cutoff `89 / 100`
achieves strictly greater than `8 / 10` (`80%`) test coverage. -/
theorem cifar10_strict_coverage_at_point_eight_nine
    {Ω_test 𝒳 𝒴 : Type*} [MeasurableSpace Ω_test]
    {P_test : Measure Ω_test} [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {X_test : Ω_test → 𝒳} {Y_test : Ω_test → 𝒴}
    (h_nonneg : 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test ω') (Y_test ω'))
    (h_int : Integrable (fun ω' ↦ L (X_test ω') (Y_test ω')) P_test)
    (h_mean : ∫ ω', L (X_test ω') (Y_test ω') ∂P_test ≤
      cifar10EmpiricalMean + cifar10HoeffdingSlack) :
    (8 / 10 : ℝ) < P_test.real {ω' | L (X_test ω') (Y_test ω') ≤ 89 / 100} := by
  have h_markov : (89 / 100 : ℝ) *
      P_test.real {ω' | (89 / 100 : ℝ) ≤ L (X_test ω') (Y_test ω')} ≤
      ∫ ω', L (X_test ω') (Y_test ω') ∂P_test :=
    mul_meas_ge_le_integral_of_nonneg h_nonneg h_int (89 / 100)
  have h_le_bound : P_test.real {ω' | (89 / 100 : ℝ) ≤ L (X_test ω') (Y_test ω')} ≤
      17795493 / 89000000 := by
    rw [cifar10_corrected_mean_eq] at h_mean
    linarith
  have h_strict_sub : {ω' | (89 / 100 : ℝ) < L (X_test ω') (Y_test ω')} ⊆
      {ω' | (89 / 100 : ℝ) ≤ L (X_test ω') (Y_test ω')} :=
    Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt
  have h_tail_lt : P_test.real {ω' | (89 / 100 : ℝ) < L (X_test ω') (Y_test ω')} < 1 / 5 := by
    have h_mono := measureReal_mono h_strict_sub (measure_ne_top P_test _)
    linarith
  have h_null : NullMeasurableSet {ω' | L (X_test ω') (Y_test ω') ≤ 89 / 100} P_test :=
    nullMeasurableSet_le h_int.aemeasurable aemeasurable_const
  have h_compl : {ω' | L (X_test ω') (Y_test ω') ≤ 89 / 100}ᶜ =
      {ω' | (89 / 100 : ℝ) < L (X_test ω') (Y_test ω')} := by
    ext ω'
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [← h_compl, probReal_compl_eq_one_sub₀ h_null] at h_tail_lt
  linarith

/-- Calibration-event version of `cifar10_strict_coverage_at_point_eight_nine`: on the calibration
event where the empirical mean plus `1 / 50` exceeds `μ` and the empirical mean is at most
`cifar10EmpiricalMean`, any test pair with expectation at most `μ` achieves strictly greater
than `8 / 10` test coverage at threshold `89 / 100`. -/
theorem cifar10_calibration_event_strict_coverage_at_point_eight_nine
    {Ω_cal Ω_test 𝒳 𝒴 : Type*} [MeasurableSpace Ω_test]
    {P_test : Measure Ω_test} [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {μ : ℝ}
    {X_cal : Fin 5000 → Ω_cal → 𝒳} {Y_cal : Fin 5000 → Ω_cal → 𝒴}
    {X_test : Ω_test → 𝒳} {Y_test : Ω_test → 𝒴}
    (h_nonneg : 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test ω') (Y_test ω'))
    (h_int : Integrable (fun ω' ↦ L (X_test ω') (Y_test ω')) P_test)
    (h_test_mean : ∫ ω', L (X_test ω') (Y_test ω') ∂P_test ≤ μ)
    {ω : Ω_cal}
    (hω : ω ∈ {ω | μ < (5000 : ℝ)⁻¹ * ∑ i : Fin 5000, L (X_cal i ω) (Y_cal i ω) + 1 / 50 ∧
      (5000 : ℝ)⁻¹ * ∑ i : Fin 5000, L (X_cal i ω) (Y_cal i ω) ≤ cifar10EmpiricalMean}) :
    (8 / 10 : ℝ) < P_test.real {ω' | L (X_test ω') (Y_test ω') ≤ 89 / 100} := by
  have hω_mem := Set.mem_ofPred_eq.mp hω
  have h_mean : ∫ ω', L (X_test ω') (Y_test ω') ∂P_test ≤
      cifar10EmpiricalMean + cifar10HoeffdingSlack := by
    rw [cifar10HoeffdingSlack_def]
    linarith [hω_mem.1, hω_mem.2]
  exact cifar10_strict_coverage_at_point_eight_nine h_nonneg h_int h_mean

/-- Monotonicity link from the empirical Hoeffding threshold to the fixed `89 / 100` threshold:
for any calibration sample size `n`, whenever the empirical calibration mean is at most
`cifar10EmpiricalMean`, `reusableThreshold` is strictly below `89 / 100`. -/
theorem cifar10_hoeffdingThreshold_lt_point_eight_nine
    {Ω_cal 𝒳 𝒴 : Type*} {L : 𝒳 → 𝒴 → ℝ} {n : ℕ}
    {X_cal : Fin n → Ω_cal → 𝒳} {Y_cal : Fin n → Ω_cal → 𝒴} {ω : Ω_cal}
    (h_emp : (n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) ≤ cifar10EmpiricalMean) :
    reusableThreshold L n (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω)) <
      89 / 100 := by
  rw [reusableThreshold_def]
  have h_num : (n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) + 1 / 50 ≤
      cifar10EmpiricalMean + cifar10HoeffdingSlack := by
    rw [cifar10HoeffdingSlack_def]
    linarith
  have h_div : ((n : ℝ)⁻¹ * ∑ i : Fin n, L (X_cal i ω) (Y_cal i ω) + 1 / 50) /
      (1 / 5 : ℝ) ≤ (cifar10EmpiricalMean + cifar10HoeffdingSlack) / cifar10AlphaTilde := by
    rw [cifar10AlphaTilde_def]
    gcongr
  exact lt_of_le_of_lt h_div (by simpa [cifar10Threshold_def] using cifar10_hoeffding_threshold_lt)

/-- Combined CIFAR-10 calibration-to-test guarantee: with `P_cal`-probability strictly above
`98 / 100`, whenever the empirical calibration mean is at most `cifar10EmpiricalMean`, every
prediction set `reusableEConformalSet` is nested inside `Statistics.scorePredictionSet L (89 / 100)`
and achieves strict `> 8 / 10` test coverage simultaneously across all tasks `j : J`. -/
theorem cifar10_reusable_point_eight_nine_guarantee
    {Ω_cal Ω_test 𝒳 𝒴 J : Type*} [MeasurableSpace Ω_cal] [MeasurableSpace Ω_test]
    {P_cal : Measure Ω_cal} {P_test : Measure Ω_test}
    [IsProbabilityMeasure P_cal] [IsProbabilityMeasure P_test]
    {L : 𝒳 → 𝒴 → ℝ} {μ : ℝ}
    {X_cal : Fin 5000 → Ω_cal → 𝒳} {Y_cal : Fin 5000 → Ω_cal → 𝒴}
    (h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_meas_cal : ∀ i, AEMeasurable (fun ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal)
    (h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc (0 : ℝ) 1)
    (h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = μ)
    {X_test : J → Ω_test → 𝒳} {Y_test : J → Ω_test → 𝒴}
    (h_nonneg : ∀ j, 0 ≤ᵐ[P_test] fun ω' ↦ L (X_test j ω') (Y_test j ω'))
    (h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test)
    (h_test_mean : ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ μ) :
    (98 / 100 : ℝ) < P_cal.real {ω |
      ((5000 : ℝ)⁻¹ * ∑ i : Fin 5000, L (X_cal i ω) (Y_cal i ω) ≤ cifar10EmpiricalMean) →
        (∀ x, reusableEConformalSet L 5000 (1 / 50) (1 / 5)
            (fun i ↦ (X_cal i ω, Y_cal i ω)) x ⊆
          Statistics.scorePredictionSet L (89 / 100) x) ∧
        ∀ j : J, (8 / 10 : ℝ) < P_test.real {ω' |
          Y_test j ω' ∈ Statistics.scorePredictionSet L (89 / 100) (X_test j ω')}} := by
  have h_hoeff := hoeffding_mean_lt_empiricalMean_add
    h_indep h_meas_cal h_mem (by norm_num) h_mean (by norm_num : (0 : ℝ) ≤ 1 / 50)
  have hexp_eq :
      -2 * ((5000 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2 = -4 := by
    norm_num
  rw [hexp_eq] at h_hoeff
  have h_sub : P_cal.real {ω | μ < (5000 : ℝ)⁻¹ * ∑ i : Fin 5000, L (X_cal i ω) (Y_cal i ω) +
      1 / 50} ≤
      P_cal.real {ω |
        ((5000 : ℝ)⁻¹ * ∑ i : Fin 5000, L (X_cal i ω) (Y_cal i ω) ≤ cifar10EmpiricalMean) →
          (∀ x, reusableEConformalSet L 5000 (1 / 50) (1 / 5)
              (fun i ↦ (X_cal i ω, Y_cal i ω)) x ⊆
            Statistics.scorePredictionSet L (89 / 100) x) ∧
          ∀ j : J, (8 / 10 : ℝ) < P_test.real {ω' |
            Y_test j ω' ∈ Statistics.scorePredictionSet L (89 / 100) (X_test j ω')}} := by
    refine measureReal_mono fun ω hω h_emp ↦ ⟨fun x ↦ ?_, fun j ↦ ?_⟩
    · rw [reusableEConformalSet_def]
      exact Statistics.scorePredictionSet_mono L x
        (cifar10_hoeffdingThreshold_lt_point_eight_nine h_emp).le
    · simp only [Statistics.mem_scorePredictionSet_iff]
      exact cifar10_calibration_event_strict_coverage_at_point_eight_nine
        (h_nonneg j) (h_int j) (h_test_mean j) ⟨hω, h_emp⟩
  exact lt_of_lt_of_le cifar10_calibration_confidence_gt (h_hoeff.trans h_sub)

end HoeffdingCalibrationGuarantee

/-! ### Prediction set cardinality bounds and empirical label-set size distribution -/

section CardinalityAndTable1

/-- Reciprocal cardinality bound on 10-class probability distributions at threshold `89 / 100`:
since `⌊1 / (1 - 89 / 100)⌋₊ = ⌊100 / 11⌋₊ = 9`, at most 9 of the 10 classes can belong to the
conformal prediction set. -/
theorem cifar10_predSet_card_le_nine (p : Fin 10 → ℝ)
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : ∑ y : Fin 10, p y = 1) :
    (Finset.univ.filter (fun y ↦ 1 - p y ≤ 89 / 100)).card ≤ 9 := by
  have h_floor := Statistics.card_filter_probScoreNonconformity_le_floor
    (pHat := fun _ : Unit ↦ p) (x := ()) (τ := 89 / 100) hp_nonneg hp_sum (by norm_num)
  have h_floor_eq : Nat.floor (1 / (1 - (89 / 100 : ℝ))) = 9 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    constructor <;> norm_num
  rw [h_floor_eq] at h_floor
  have h_filt : Finset.univ.filter (fun y : Fin 10 ↦ 1 - p y ≤ 89 / 100) =
      Finset.univ.filter (fun y : Fin 10 ↦
        Statistics.probScoreNonconformity (fun _ : Unit ↦ p) () y ≤ 89 / 100) := by
    refine Finset.filter_congr fun y _ ↦ ?_
    rw [Statistics.probScoreNonconformity_def]
  rw [h_filt]
  exact h_floor

/-- Pigeonhole non-emptiness for 10-class probability prediction sets: whenever `9 / 10 ≤ τ`,
at least one class satisfies `1 - p y ≤ τ`. -/
theorem cifar10_predSet_nonempty_of_ge_nine_tenths (p : Fin 10 → ℝ)
    (hp_sum : ∑ y : Fin 10, p y = 1) {τ : ℝ} (hτ : 9 / 10 ≤ τ) :
    (Finset.univ.filter (fun y ↦ 1 - p y ≤ τ)).Nonempty := by
  have h_ne := Statistics.nonempty_filter_probScoreNonconformity
    (pHat := fun _ : Unit ↦ p) (x := ()) (τ := τ) hp_sum (by norm_num; linarith)
  have h_filt : Finset.univ.filter (fun y : Fin 10 ↦ 1 - p y ≤ τ) =
      Finset.univ.filter
        (fun y : Fin 10 ↦ Statistics.probScoreNonconformity (fun _ : Unit ↦ p) () y ≤ τ) := by
    refine Finset.filter_congr fun y _ ↦ ?_
    rw [Statistics.probScoreNonconformity_def]
  rw [h_filt]
  exact h_ne

/-- Seven-bucket summary index for prediction set sizes: buckets `0` through `5` record exact
sizes `0` through `5`, and bucket `6` records all sizes `≥ 6` (`> 5`). -/
def labelSetSizeBucket (k : ℕ) : Fin 7 :=
  ⟨min k 6, Nat.lt_succ_of_le (Nat.min_le_right k 6)⟩

/-- Definitional unfolding of `labelSetSizeBucket`. -/
lemma labelSetSizeBucket_def (k : ℕ) :
    labelSetSizeBucket k = ⟨min k 6, Nat.lt_succ_of_le (Nat.min_le_right k 6)⟩ :=
  rfl

/-- For `k ≤ 5`, `labelSetSizeBucket k` equals `⟨k, by omega⟩`. -/
lemma labelSetSizeBucket_of_le_five {k : ℕ} (hk : k ≤ 5) :
    labelSetSizeBucket k = ⟨k, by omega⟩ := by
  ext
  simp [labelSetSizeBucket_def, Nat.min_eq_left (by omega : k ≤ 6)]

/-- For `6 ≤ k`, `labelSetSizeBucket k` equals `6` (the `> 5` bucket). -/
lemma labelSetSizeBucket_of_ge_six {k : ℕ} (hk : 6 ≤ k) :
    labelSetSizeBucket k = 6 := by
  ext
  simp [labelSetSizeBucket_def, Nat.min_eq_right hk]

/-- Histogram of prediction set sizes across the seven size buckets `0, 1, 2, 3, 4, 5, > 5`
for a sequence of `M` prediction set cardinalities `sizes : Fin M → ℕ`. -/
def labelSetSizeBucketCounts {M : ℕ} (sizes : Fin M → ℕ) (b : Fin 7) : ℕ :=
  (Finset.univ.filter (fun i : Fin M ↦ labelSetSizeBucket (sizes i) = b)).card

/-- Definitional unfolding of `labelSetSizeBucketCounts`. -/
lemma labelSetSizeBucketCounts_def {M : ℕ} (sizes : Fin M → ℕ) (b : Fin 7) :
    labelSetSizeBucketCounts sizes b =
      (Finset.univ.filter (fun i : Fin M ↦ labelSetSizeBucket (sizes i) = b)).card :=
  rfl

/-- Partition identity: the seven bucket counts of any `M`-element sample of prediction set
sizes sum to `M`. -/
theorem sum_labelSetSizeBucketCounts_eq {M : ℕ} (sizes : Fin M → ℕ) :
    ∑ b : Fin 7, labelSetSizeBucketCounts sizes b = M := by
  simp only [labelSetSizeBucketCounts_def]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun i : Fin M ↦ labelSetSizeBucket (sizes i))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Observed label-set size distribution across the 5,000-image CIFAR-10 conformal prediction
test set (`0`, `4150`, `663`, `160`, `26`, `1`, `0` for sizes `0`, `1`, `2`, `3`, `4`, `5`, `> 5`).
-/
def cifar10Table1Counts : Fin 7 → ℕ :=
  ![0, 4150, 663, 160, 26, 1, 0]

/-- Definitional unfolding of `cifar10Table1Counts`. -/
lemma cifar10Table1Counts_def :
    cifar10Table1Counts = ![0, 4150, 663, 160, 26, 1, 0] :=
  rfl

/-- The observed CIFAR-10 prediction-set size distribution sums to the full `5,000`-example
conformal prediction test set. -/
theorem cifar10_table1_total_eq : ∑ b : Fin 7, cifar10Table1Counts b = 5000 := by
  rw [cifar10Table1Counts_def]
  decide

end CardinalityAndTable1

end Papers.arxiv_2506_19689
