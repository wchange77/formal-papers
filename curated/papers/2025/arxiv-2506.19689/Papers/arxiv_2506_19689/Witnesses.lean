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

public import Papers.arxiv_2506_19689.CifarCaseStudy

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Intended-Domain Non-Vacuity and Sharpness Witnesses

Concrete non-degenerate witnesses verifying joint hypothesis satisfiability and sharpness for the
reusable calibration and CIFAR-10 results in `Papers.arxiv_2506_19689.Methodology` and
`Papers.arxiv_2506_19689.CifarCaseStudy`:

1. **CIFAR-10 intended-domain joint non-vacuity witness**
   (`exists_cifar10_intended_domain_nonvacuity_witness`): constructs a non-constant 10-class
   probability classifier `pHat : Fin 10 → Fin 10 → ℝ` satisfying `IsNonconformityMeasure`, a
   5,000-sample i.i.d. calibration space `P_cal`, a uniform 10-class test space `P_test`, three
   distinct shifted test tasks `Fin 3`, positive expectation `0 < μ < 1`, strictly positive good
   calibration mass `0 < P_cal.real G`, simultaneous conditional coverage (`≥ 1 - exp (-4)`),
   product-measure `Statistics.HasMarginalCoverage` (`> 0`), and strictly non-trivial test
   coverage in `(4 / 5, 1)` and `(8 / 10, 1)`.
2. **General modified-Markov and reusable-calibration nontrivial witness**
   (`exists_nontrivial_modifiedMarkov_witness`): constructs a `[Nontrivial (Fin 2)]` /
   `[Nontrivial Bool]` calibration-and-test pair verifying `modifiedMarkov_ineq`,
   `modifiedMarkov_strict_ineq`, `reusableCalibration_multiple_predictions`, and
   `reusableCalibration_product_coverage_add` with strictly positive lower bounds.
3. **Markov zero-expectation boundary sharpness witness**
   (`exists_zero_mean_markov_sharpness_witness`): constructs a `[Nontrivial Bool]` probability
   space with `Z = 0` (`∫ Z ∂P = 0`) and `αtilde = 1 / 5` where the non-strict rescaled Markov
   event has measure `1 > αtilde`, demonstrating sharpness of the `0 < ∫ Z ∂P` side condition.

## Main declarations

- `Papers.arxiv_2506_19689.exists_cifar10_intended_domain_nonvacuity_witness`.
- `Papers.arxiv_2506_19689.exists_nontrivial_modifiedMarkov_witness`.
- `Papers.arxiv_2506_19689.exists_zero_mean_markov_sharpness_witness`.

## Source correspondence

From `main.tex` (`arXiv:2506.19689v1`):
- Section 2:
  `exists_nontrivial_modifiedMarkov_witness`, `exists_zero_mean_markov_sharpness_witness`.
- Section 3.2: `exists_cifar10_intended_domain_nonvacuity_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2506_19689

/-! ### Helper discrete probability measures -/

section HelperMeasures

private lemma integrable_sum_dirac {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (s : Finset ι) (f : ι → ℝ) :
    Integrable f (∑ k ∈ s, Measure.dirac k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_dirac (by simp)).add_measure ih

private lemma integral_sum_dirac {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (s : Finset ι) (f : ι → ℝ) :
    ∫ x, f x ∂(∑ k ∈ s, Measure.dirac k) = ∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac (by simp))
        (integrable_sum_dirac s f), integral_dirac, ih, Finset.sum_insert ha]

private lemma sum_dirac_apply {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (s : Finset ι) (A : Set ι) :
    (∑ k ∈ s, Measure.dirac k) A = ∑ k ∈ s, A.indicator 1 k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply, ih, Finset.sum_insert ha]

private noncomputable def uniformFin10Measure : Measure (Fin 10) :=
  (1 / 10 : ℝ≥0∞) • ∑ k : Fin 10, Measure.dirac k

private lemma uniformFin10Measure_univ : uniformFin10Measure Set.univ = 1 := by
  rw [uniformFin10Measure, smul_apply, sum_dirac_apply]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma isProbabilityMeasure_uniformFin10Measure :
    IsProbabilityMeasure uniformFin10Measure :=
  ⟨uniformFin10Measure_univ⟩

private lemma integral_uniformFin10Measure (f : Fin 10 → ℝ) :
    ∫ k, f k ∂uniformFin10Measure = (1 / 10 : ℝ) * ∑ k : Fin 10, f k := by
  rw [uniformFin10Measure, integral_smul_measure, integral_sum_dirac]
  simp

private lemma measureReal_uniformFin10Measure (P : Fin 10 → Prop) [DecidablePred P] :
    uniformFin10Measure.real {k | P k} = ((Finset.univ.filter P).card : ℝ) / 10 := by
  rw [measureReal_def, uniformFin10Measure, smul_apply, sum_dirac_apply]
  have hsum : (∑ k : Fin 10, ({k' : Fin 10 | P k'}).indicator (1 : Fin 10 → ℝ≥0∞) k) =
      ((Finset.univ.filter P).card : ℝ≥0∞) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : P k
    · simp [hk]
    · simp [hk]
  rw [hsum, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div_mul_eq_div]

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private lemma integrable_fairCoinMeasure (f : Bool → ℝ) :
    Integrable f fairCoinMeasure :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

end HelperMeasures

/-! ### Intended-domain joint non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def witnessClassifier (x y : Fin 10) : ℝ :=
  if x = y then 23 / 25 else 2 / 225

private lemma witnessClassifier_mem_Icc (x y : Fin 10) :
    witnessClassifier x y ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [witnessClassifier]
  split_ifs <;> constructor <;> norm_num

private lemma witnessClassifier_sum (x : Fin 10) :
    ∑ y : Fin 10, witnessClassifier x y = 1 := by
  fin_cases x <;> simp [witnessClassifier, Fin.sum_univ_succ] <;> norm_num

private lemma witnessClassifier_nonconst (x : Fin 10) :
    ∃ y₁ y₂ : Fin 10, witnessClassifier x y₁ ≠ witnessClassifier x y₂ := by
  fin_cases x
  · exact ⟨0, 1, by norm_num [witnessClassifier]⟩
  · exact ⟨1, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨2, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨3, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨4, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨5, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨6, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨7, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨8, 0, by norm_num [witnessClassifier]⟩
  · exact ⟨9, 0, by norm_num [witnessClassifier]⟩

private def witnessShift (j : Fin 3) (ω' : Fin 10) : Fin 10 :=
  ω' + ⟨j.val, by omega⟩

private lemma witnessShift_add_nine_ne (j : Fin 3) :
    witnessShift j 9 ≠ ⟨j.val, by omega⟩ := by
  fin_cases j <;> decide

/-- **Intended-domain joint non-vacuity witness**: constructs an explicit non-degenerate
10-class probability classifier `pHat : Fin 10 → Fin 10 → ℝ` inducing a non-conformity measure
`IsNonconformityMeasure (Statistics.probScoreNonconformity pHat)`, a 5,000-sample independent
calibration space `P_cal`, a uniform 10-class test space `P_test`, non-degenerate `(X, Y)` pairs
with `0 < μ < 1`, and three distinct test tasks `Fin 3`, verifying that all hypotheses of
`cifar10_reusable_calibration_guarantee`,
`IsNonconformityMeasure.reusableCalibration_product_coverage`, and
`cifar10_strict_coverage_at_point_eight_nine` are jointly inhabited with strictly positive
calibration probability `0 < P_cal.real G`, positive product coverage, and strictly non-trivial
test coverage `4 / 5 < P_test.real ... < 1`. -/
theorem exists_cifar10_intended_domain_nonvacuity_witness :
    ∃ (P_cal : Measure (Fin 5000 → Fin 10)) (P_test : Measure (Fin 10))
      (_ : IsProbabilityMeasure P_cal) (_ : IsProbabilityMeasure P_test)
      (pHat : Fin 10 → Fin 10 → ℝ)
      (X_cal : Fin 5000 → (Fin 5000 → Fin 10) → Fin 10)
      (Y_cal : Fin 5000 → (Fin 5000 → Fin 10) → Fin 10)
      (X_test : Fin 3 → Fin 10 → Fin 10) (Y_test : Fin 3 → Fin 10 → Fin 10)
      (μ : ℝ) (G : Set (Fin 5000 → Fin 10)),
      (∀ x y, pHat x y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ y : Fin 10, pHat x y = 1) ∧
      (∀ x, ∃ y₁ y₂, pHat x y₁ ≠ pHat x y₂) ∧
      IsNonconformityMeasure (Statistics.probScoreNonconformity pHat) ∧
      iIndepFun
        (fun i ω ↦ Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω)) P_cal ∧
      (∀ i, AEMeasurable
        (fun ω ↦ Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω)) P_cal) ∧
      0 < μ ∧ μ < 1 ∧
      (∀ i, ∫ ω, Statistics.probScoreNonconformity pHat (X_cal i ω) (Y_cal i ω) ∂P_cal = μ) ∧
      (∀ j, AEMeasurable
        (fun ω' ↦ Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω')) P_test) ∧
      (∀ j, ∫ ω',
        Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ∂P_test ≤ μ) ∧
      (∀ j, ∫ ω',
        Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ∂P_test ≤
          cifar10EmpiricalMean + cifar10HoeffdingSlack) ∧
      0 < P_cal.real G ∧
      1 - Real.exp (-4) ≤ P_cal.real {ω | ∀ j : Fin 3, (4 / 5 : ℝ) ≤ P_test.real {ω' |
        Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ≤
          reusableThreshold (Statistics.probScoreNonconformity pHat) 5000
            (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω))}} ∧
      (∀ j : Fin 3, Statistics.HasMarginalCoverage (P_cal.prod P_test)
        (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
        (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
        (reusableEConformalSet (Statistics.probScoreNonconformity pHat) 5000 (1 / 50) (1 / 5))
        (1 - (1 - (1 / 5 : ℝ)) * (1 - Real.exp (-4)))) ∧
      (∀ ω ∈ G, ∀ j : Fin 3,
        (4 / 5 : ℝ) < P_test.real {ω' |
          Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ≤
            reusableThreshold (Statistics.probScoreNonconformity pHat) 5000
              (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω))} ∧
        P_test.real {ω' |
          Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ≤
            reusableThreshold (Statistics.probScoreNonconformity pHat) 5000
              (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω))} < 1) ∧
      (∀ j : Fin 3,
        (8 / 10 : ℝ) < P_test.real {ω' |
          Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ≤ 89 / 100} ∧
        P_test.real {ω' |
          Statistics.probScoreNonconformity pHat (X_test j ω') (Y_test j ω') ≤ 89 / 100} <
          1) := by
  have h_test_prob : IsProbabilityMeasure uniformFin10Measure :=
    isProbabilityMeasure_uniformFin10Measure
  let P_cal : Measure (Fin 5000 → Fin 10) := Measure.pi fun _ : Fin 5000 ↦ uniformFin10Measure
  have h_cal_prob : IsProbabilityMeasure P_cal := inferInstance
  let X_cal : Fin 5000 → (Fin 5000 → Fin 10) → Fin 10 := fun i ω ↦ ω i
  let Y_cal : Fin 5000 → (Fin 5000 → Fin 10) → Fin 10 :=
    fun i ω ↦ if (ω i).val < 9 then ω i else 0
  let X_test : Fin 3 → Fin 10 → Fin 10 := witnessShift
  let Y_test : Fin 3 → Fin 10 → Fin 10 :=
    fun j ω' ↦ if ω'.val < 9 then witnessShift j ω' else ⟨j.val, by omega⟩
  let baseScore : Fin 10 → ℝ := fun k ↦ if k.val < 9 then 2 / 25 else 223 / 225
  have hL : IsNonconformityMeasure (Statistics.probScoreNonconformity witnessClassifier) :=
    isNonconformityMeasure_probScoreNonconformity
      (fun x y ↦ (witnessClassifier_mem_Icc x y).2) (measurable_of_finite _)
  have h_cal_score_eq : ∀ i ω,
      Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω) =
        baseScore (ω i) := by
    intro i ω
    rw [Statistics.probScoreNonconformity_def]
    dsimp [X_cal, Y_cal, baseScore, witnessClassifier]
    split_ifs with h1 h2 h3
    · norm_num
    · exact False.elim (h2 rfl)
    · have hk : (ω i).val = 9 := by omega
      have hne : ω i ≠ 0 := by intro h0; rw [h0] at hk; simp at hk
      exact False.elim (hne h3)
    · norm_num
  have h_test_score_eq : ∀ j ω',
      Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω') =
        baseScore ω' := by
    intro j ω'
    rw [Statistics.probScoreNonconformity_def]
    dsimp [X_test, Y_test, baseScore, witnessClassifier]
    split_ifs with h1 h2 h3
    · norm_num
    · exact False.elim (h2 rfl)
    · have hk : ω' = 9 := Fin.ext (by omega)
      subst hk
      exact False.elim (witnessShift_add_nine_ne j h3)
    · norm_num
  have h_base_int : ∫ k, baseScore k ∂uniformFin10Measure = (77 / 450 : ℝ) := by
    rw [integral_uniformFin10Measure]
    simp [baseScore, Fin.sum_univ_succ]
    norm_num
  have h_indep : iIndepFun
      (fun i ω ↦ Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω))
      P_cal := by
    have h_fn : (fun i ω ↦
        Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω)) =
        fun i ω ↦ baseScore (ω i) := by
      ext i ω
      exact h_cal_score_eq i ω
    rw [h_fn]
    exact iIndepFun_pi fun _ ↦ (measurable_of_finite _).aemeasurable
  have h_meas_cal : ∀ i, AEMeasurable
      (fun ω ↦ Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω))
      P_cal := by
    intro i
    have h_fn : (fun ω ↦
        Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω)) =
        fun ω ↦ baseScore (ω i) := by
      ext ω
      exact h_cal_score_eq i ω
    rw [h_fn]
    exact ((measurable_of_finite baseScore).comp (measurable_pi_apply i)).aemeasurable
  have h_mean : ∀ i,
      ∫ ω, Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω) ∂P_cal =
        (77 / 450 : ℝ) := by
    intro i
    have h_fn : (fun ω ↦
        Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω)) =
        fun ω ↦ baseScore (ω i) := by
      ext ω
      exact h_cal_score_eq i ω
    rw [h_fn]
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 5000 ↦ uniformFin10Measure) i
    rw [← integral_map hmp.measurable.aemeasurable
      (measurable_of_finite baseScore).aestronglyMeasurable, hmp.map_eq, h_base_int]
  have h_meas_test : ∀ j, AEMeasurable
      (fun ω' ↦ Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω'))
      uniformFin10Measure := by
    intro j
    have h_fn : (fun ω' ↦
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω')) =
        baseScore := by
      ext ω'
      exact h_test_score_eq j ω'
    rw [h_fn]
    exact (measurable_of_finite baseScore).aemeasurable
  have h_test_mean : ∀ j,
      ∫ ω', Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω')
        ∂uniformFin10Measure ≤ (77 / 450 : ℝ) := by
    intro j
    have h_fn : (fun ω' ↦
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω')) =
        baseScore := by
      ext ω'
      exact h_test_score_eq j ω'
    rw [h_fn, h_base_int]
  have h_test_mean_cifar : ∀ j,
      ∫ ω', Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω')
        ∂uniformFin10Measure ≤ cifar10EmpiricalMean + cifar10HoeffdingSlack := by
    intro j
    refine (h_test_mean j).trans ?_
    rw [cifar10_corrected_mean_eq]
    norm_num
  let G : Set (Fin 5000 → Fin 10) :=
    Set.pi Set.univ fun _ : Fin 5000 ↦ {k : Fin 10 | k.val < 9}
  have h_sub_meas_real : uniformFin10Measure.real {k : Fin 10 | k.val < 9} = 9 / 10 := by
    rw [measureReal_uniformFin10Measure]
    have hcard : (Finset.univ.filter (fun k : Fin 10 ↦ k.val < 9)).card = 9 := by decide
    rw [hcard]
    norm_num
  have h_sub_meas : uniformFin10Measure {k : Fin 10 | k.val < 9} = 9 / 10 := by
    rw [← ofReal_measureReal, h_sub_meas_real, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hG_pos : 0 < P_cal.real G := by
    have hpi : P_cal G = (9 / 10 : ℝ≥0∞) ^ 5000 := by
      dsimp [P_cal, G]
      rw [Measure.pi_pi]
      simp [h_sub_meas]
    rw [measureReal_def, hpi, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofNat]
    positivity
  have h_gar := cifar10_reusable_calibration_guarantee witnessClassifier_mem_Icc
    h_indep h_meas_cal h_mean h_meas_test h_test_mean
  have h_prod : ∀ j : Fin 3,
      Statistics.HasMarginalCoverage (P_cal.prod uniformFin10Measure)
        (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
        (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
        (reusableEConformalSet
          (Statistics.probScoreNonconformity witnessClassifier) 5000 (1 / 50) (1 / 5))
        (1 - (1 - (1 / 5 : ℝ)) * (1 - Real.exp (-4))) := by
    intro j
    have h_int_test : ∀ k, Integrable
        (fun ω' ↦ Statistics.probScoreNonconformity witnessClassifier (X_test k ω') (Y_test k ω'))
        uniformFin10Measure := fun k ↦
      Integrable.of_bound (h_meas_test k).aestronglyMeasurable 1 (ae_of_all _ fun ω' ↦ by
        have h_icc := Statistics.probScoreNonconformity_mem_Icc
          (witnessClassifier_mem_Icc (X_test k ω') (Y_test k ω'))
        rw [Real.norm_of_nonneg h_icc.1]
        exact h_icc.2)
    have h_mem_cal : ∀ i, ∀ᵐ ω ∂P_cal,
        Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω) ∈
          Set.Icc (0 : ℝ) 1 :=
      fun i ↦ ae_of_all _ fun ω ↦
        Statistics.probScoreNonconformity_mem_Icc (witnessClassifier_mem_Icc _ _)
    have h_cov := hL.reusableCalibration_product_coverage
      (fun i ↦ measurable_pi_apply i) (fun i ↦ measurable_of_finite _)
      h_indep h_mem_cal (by norm_num) h_mean
      (fun k ↦ measurable_of_finite _) (fun k ↦ measurable_of_finite _)
      h_int_test h_test_mean (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num : (0 : ℝ) < 1 / 5) j
    have hexp_eq : -2 * ((5000 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2 = -4 := by
      norm_num
    rwa [hexp_eq] at h_cov
  have h_G_cov : ∀ ω ∈ G, ∀ j : Fin 3,
      (4 / 5 : ℝ) < uniformFin10Measure.real {ω' |
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω') ≤
          reusableThreshold (Statistics.probScoreNonconformity witnessClassifier) 5000
            (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω))} ∧
      uniformFin10Measure.real {ω' |
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω') ≤
          reusableThreshold (Statistics.probScoreNonconformity witnessClassifier) 5000
            (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω))} < 1 := by
    intro ω hω j
    have hω_lt : ∀ i : Fin 5000, (ω i).val < 9 := fun i ↦ hω i (Set.mem_univ i)
    have h_thresh : reusableThreshold
        (Statistics.probScoreNonconformity witnessClassifier) 5000
        (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω)) = 1 / 2 := by
      rw [reusableThreshold_def]
      have hsum : ∑ i : Fin 5000,
          Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω) =
          5000 * (2 / 25 : ℝ) := by
        have h_each : ∀ i ∈ (Finset.univ : Finset (Fin 5000)),
            Statistics.probScoreNonconformity witnessClassifier (X_cal i ω) (Y_cal i ω) =
              (2 / 25 : ℝ) := by
          intro i _
          rw [h_cal_score_eq]
          simp [baseScore, hω_lt i]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num
      rw [hsum]
      norm_num
    have hset : {ω' |
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω') ≤
          reusableThreshold (Statistics.probScoreNonconformity witnessClassifier) 5000
            (1 / 50) (1 / 5) (fun i ↦ (X_cal i ω, Y_cal i ω))} =
        {ω' : Fin 10 | ω'.val < 9} := by
      ext ω'
      rw [h_thresh, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h_test_score_eq]
      dsimp [baseScore]
      split_ifs with hlt
      · constructor <;> intro _ <;> first | exact hlt | norm_num
      · constructor
        · intro hle
          norm_num at hle
        · intro hlt'
          exact False.elim (hlt hlt')
    rw [hset, h_sub_meas_real]
    constructor <;> norm_num
  have h_89_cov : ∀ j : Fin 3,
      (8 / 10 : ℝ) < uniformFin10Measure.real {ω' |
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω') ≤
          89 / 100} ∧
      uniformFin10Measure.real {ω' |
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω') ≤
          89 / 100} < 1 := by
    intro j
    have hset : {ω' |
        Statistics.probScoreNonconformity witnessClassifier (X_test j ω') (Y_test j ω') ≤
          89 / 100} =
        {ω' : Fin 10 | ω'.val < 9} := by
      ext ω'
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h_test_score_eq]
      dsimp [baseScore]
      split_ifs with hlt
      · constructor <;> intro _ <;> first | exact hlt | norm_num
      · constructor
        · intro hle
          norm_num at hle
        · intro hlt'
          exact False.elim (hlt hlt')
    rw [hset, h_sub_meas_real]
    constructor <;> norm_num
  exact ⟨P_cal, uniformFin10Measure, h_cal_prob, h_test_prob, witnessClassifier,
    X_cal, Y_cal, X_test, Y_test, 77 / 450, G,
    witnessClassifier_mem_Icc, witnessClassifier_sum, witnessClassifier_nonconst, hL,
    h_indep, h_meas_cal, by norm_num, by norm_num, h_mean, h_meas_test, h_test_mean,
    h_test_mean_cifar, hG_pos, h_gar, h_prod, h_G_cov, h_89_cov⟩

/-- Concrete `[Nontrivial]` non-vacuity witness on `Bool` (`n = 2` fair coin flips) jointly
verifying `modifiedMarkov_ineq`, `modifiedMarkov_strict_ineq`,
`reusableCalibration_multiple_predictions`, and `reusableCalibration_product_coverage_add`
with strictly positive coverage lower bounds. -/
theorem exists_nontrivial_modifiedMarkov_witness :
    ∃ (P_cal : Measure (Fin 2 → Bool)) (P_test : Measure Bool)
      (_ : IsProbabilityMeasure P_cal) (_ : IsProbabilityMeasure P_test)
      (L : Bool → Bool → ℝ) (X_cal : Fin 2 → (Fin 2 → Bool) → Bool)
      (Y_cal : Fin 2 → (Fin 2 → Bool) → Bool)
      (X_test : Bool → Bool → Bool) (Y_test : Bool → Bool → Bool),
      Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
        IsNonconformityMeasure L ∧
        iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal ∧
        (∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = (1 / 2 : ℝ)) ∧
        (∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) P_test) ∧
        (∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂P_test ≤ (1 / 2 : ℝ)) ∧
        0 < 1 - (1 / 2 : ℝ) -
          Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) ∧
        1 - Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) ≤
          P_cal.real {ω | P_test.real {ω' |
            ((2 : ℝ)⁻¹ * ∑ i : Fin 2, L (X_cal i ω) (Y_cal i ω) + 1 / 2) / (1 / 2) ≤
              L (X_test true ω') (Y_test true ω')} ≤ 1 / 2} ∧
        1 - Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) ≤
          P_cal.real {ω | ∀ j : Bool, 1 - (1 / 2 : ℝ) ≤ P_test.real {ω' |
            Y_test j ω' ∈ reusableEConformalSet L 2 (1 / 2) (1 / 2)
              (fun i ↦ (X_cal i ω, Y_cal i ω)) (X_test j ω')}} ∧
        ∀ j : Bool, Statistics.HasMarginalCoverage (P_cal.prod P_test)
          (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
          (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
          (reusableEConformalSet L 2 (1 / 2) (1 / 2))
          ((1 / 2 : ℝ) + Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2)) := by
  have h_test_prob : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P_cal : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure
  have h_cal_prob : IsProbabilityMeasure P_cal := inferInstance
  let L : Bool → Bool → ℝ := fun x y ↦ if x = y then 1 else 0
  let X_cal : Fin 2 → (Fin 2 → Bool) → Bool := fun i ω ↦ ω i
  let Y_cal : Fin 2 → (Fin 2 → Bool) → Bool := fun _ _ ↦ true
  let X_test : Bool → Bool → Bool := fun j ω' ↦ if j then ω' else !ω'
  let Y_test : Bool → Bool → Bool := fun _ _ ↦ true
  have hL : IsNonconformityMeasure L :=
    ⟨fun x y ↦ by dsimp [L]; split_ifs <;> norm_num, measurable_of_finite _⟩
  have hX_cal : ∀ i, Measurable (X_cal i) := fun i ↦ measurable_pi_apply i
  have hY_cal : ∀ i, Measurable (Y_cal i) := fun _ ↦ measurable_const
  have hX_test : ∀ j, Measurable (X_test j) := fun _ ↦ measurable_of_finite _
  have hY_test : ∀ j, Measurable (Y_test j) := fun _ ↦ measurable_const
  have h_indep : iIndepFun (fun i ω ↦ L (X_cal i ω) (Y_cal i ω)) P_cal :=
    iIndepFun_pi (X := fun _ (b : Bool) ↦ if b = true then (1 : ℝ) else 0)
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have h_mem : ∀ i, ∀ᵐ ω ∂P_cal, L (X_cal i ω) (Y_cal i ω) ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ae_of_all _ fun ω ↦ by dsimp [L]; split_ifs <;> norm_num
  have h_mean : ∀ i, ∫ ω, L (X_cal i ω) (Y_cal i ω) ∂P_cal = (1 / 2 : ℝ) := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) i
    change ∫ ω, (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) (ω i) ∂P_cal = 1 / 2
    rw [← integral_map hmp.measurable.aemeasurable
      (measurable_of_finite (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).aestronglyMeasurable,
      hmp.map_eq, integral_fairCoinMeasure]
    norm_num
  have h_int : ∀ j, Integrable (fun ω' ↦ L (X_test j ω') (Y_test j ω')) fairCoinMeasure :=
    fun j ↦ integrable_fairCoinMeasure _
  have h_test_mean :
      ∀ j, ∫ ω', L (X_test j ω') (Y_test j ω') ∂fairCoinMeasure ≤ (1 / 2 : ℝ) := by
    intro j
    rw [integral_fairCoinMeasure]
    cases j <;> norm_num [L, X_test, Y_test]
  have hexp_lt : Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) < 1 / 2 := by
    have h_eq : (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) = -1 := by norm_num
    rw [h_eq, Real.exp_neg, inv_eq_one_div]
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    exact one_div_lt_one_div_of_lt (by positivity) h2
  have h_pos : 0 < 1 - (1 / 2 : ℝ) -
      Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) := by
    linarith
  have h_mm := modifiedMarkov_ineq (t := 1 / 2) (αtilde := 1 / 2)
    h_indep (fun i ↦ (hL.measurable_comp (hX_cal i) (hY_cal i)).aemeasurable)
    h_mem (by norm_num) h_mean (hL.ae_nonneg (X_test true) (Y_test true))
    (h_int true) (h_test_mean true) (by norm_num) (by norm_num)
  have h_sim := hL.reusableCalibration_multiple_predictions (t := 1 / 2) (αtilde := 1 / 2)
    hX_cal hY_cal h_indep h_mem (by norm_num) h_mean h_int h_test_mean (by norm_num) (by norm_num)
  have h_prod : ∀ j : Bool, Statistics.HasMarginalCoverage (P_cal.prod fairCoinMeasure)
      (fun i p ↦ X_cal i p.1) (fun i p ↦ Y_cal i p.1)
      (fun p ↦ X_test j p.2) (fun p ↦ Y_test j p.2)
      (reusableEConformalSet L 2 (1 / 2) (1 / 2))
      ((1 / 2 : ℝ) + Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2)) :=
    fun j ↦ reusableCalibration_product_coverage_add hL.measurable hX_cal hY_cal
      h_indep h_mem (by norm_num) h_mean hX_test hY_test
      (fun k ↦ hL.ae_nonneg (X_test k) (Y_test k)) h_int h_test_mean
      (by norm_num) (by norm_num) j
  exact ⟨P_cal, fairCoinMeasure, h_cal_prob, h_test_prob, L, X_cal, Y_cal, X_test, Y_test,
    inferInstance, inferInstance, hL, h_indep, h_mem, h_mean, h_int, h_test_mean,
    h_pos, h_mm, h_sim, h_prod⟩

/-- **Markov boundary sharpness witness at zero expectation**: on the `[Nontrivial Bool]` fair
coin probability space with `Z = 0` (`∫ Z ∂P = 0`) and `αtilde = 1 / 5`, the non-strict rescaled
Markov event `{ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω}` equals the entire sample space and has
measure `1 > αtilde`, showing why `0 < ∫ Z ∂P` is required for the non-strict rescaled Markov
tail bound. -/
theorem exists_zero_mean_markov_sharpness_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → ℝ) (αtilde : ℝ),
      Nontrivial Ω ∧
      0 < αtilde ∧ αtilde = 1 / 5 ∧
      (0 ≤ᵐ[P] Z) ∧ Integrable Z P ∧ (∫ ω, Z ω ∂P = 0) ∧
      P.real {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} = 1 ∧
      αtilde < P.real {ω | (∫ ω', Z ω' ∂P) / αtilde ≤ Z ω} := by
  have hP : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  refine ⟨Bool, inferInstance, fairCoinMeasure, hP, fun _ ↦ 0, 1 / 5, inferInstance,
    by norm_num, rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl, integrable_zero Bool ℝ _,
    by simp, ?_, ?_⟩
  · have hset :
        {ω : Bool | (∫ ω', (0 : ℝ) ∂fairCoinMeasure) / (1 / 5 : ℝ) ≤ 0} = Set.univ := by
      ext ω
      simp
    rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
  · have hset :
        {ω : Bool | (∫ ω', (0 : ℝ) ∂fairCoinMeasure) / (1 / 5 : ℝ) ≤ 0} = Set.univ := by
      ext ω
      simp
    rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
    norm_num

end Witnesses

end Papers.arxiv_2506_19689
