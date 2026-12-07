module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Martin-Maroto, Nabil Abderrahaman,
   Gonzalo G. de Polavieja, "Beyond ECE: Calibrated Size Ratio, Risk Assessment, and
   Confidence-Weighted Metrics", arXiv:2605.01796 (v1), https://arxiv.org/abs/2605.01796v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.DiracCombination
public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2605_01796.Defs
import Mathlib.Topology.Order.LeftRightLim

/-!
# Confidence-Weighted ROC Curves, Lebesgue–Stieltjes AUC, and Calibration Sensitivity

Formalization of the confidence-weighted ROC curve and Area Under the Curve (`cwAUC`), its
Lebesgue–Stieltjes, `[0, 1]`, trapezoidal, distributional, and Mann–Whitney representations, its
covariance gap to classical `classAUC`, strict-monotone invariance, sharpness counterexamples, and
a 3-class, 4-sample witness (`arXiv:2605.01796v1`).

## Main declarations
- `cwTPR`, `cwFPR`, `cwRocStieltjes`, `cwMidTPR`, `weightedRocAuc`, `cwAUC`, `classAUC`,
  `cwTrapezoidalRocArea`
- `cwAUC_eq_setIntegral_Icc`, `cwAUC_eq_distributionalAuc`, `cwAUC_eq_weighted_prob_gt_add_half_eq`,
  `classAUC_eq_empiricalAuc`, `cwTrapezoidalRocArea_eq_cwAUC`,
  `cwAUC_sub_classAUC_eq_covariance_div_mean`, `classAUC_comp_strictMono`

## Source correspondence
- `BeyondECE.tex`, Equation `\label{auc_equation_appendix}` (lines 280--287, 860--863) and
  Propositions `\label{thorem:AUC}` (lines 866--892), `\label{thorem:AUC_diffs}` (lines 289--292,
  903--916), `\label{cor:auc_invariance}` and Remark (lines 294--299, 925--943)

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2605_01796
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

section WeightedRoc
variable {ι κ : Type*} [Fintype ι]

/-- Sample-weighted class-`k` true positive rate at threshold `τ`. -/
noncomputable def weightedTPR (y : ι → κ) (weight score : ι → ℝ) (k : κ) (τ : ℝ) : ℝ :=
  (∑ i : ι, ({j : ι | y j = k ∧ τ ≤ score j}.indicator 1 i) * weight i) / cwP y weight k
/-- Sample-weighted class-`k` false positive rate at threshold `τ`. -/
noncomputable def weightedFPR (y : ι → κ) (weight score : ι → ℝ) (k : κ) (τ : ℝ) : ℝ :=
  (∑ i : ι, ({j : ι | y j ≠ k ∧ τ ≤ score j}.indicator 1 i) * weight i) / cwN y weight k
private lemma cwN_nonneg (y : ι → κ) {weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i) (k : κ) :
    0 ≤ cwN y weight k := (cwN_def y weight k) ▸ Finset.sum_nonneg fun i _ ↦
  mul_nonneg (hw i) (by by_cases hi : y i = k <;> simp [hi])
private lemma monotone_one_sub_weightedFPR (y : ι → κ) {weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i)
    (score : ι → ℝ) (k : κ) : Monotone (fun τ ↦ 1 - weightedFPR y weight score k τ) :=
  fun τ₁ τ₂ hτ ↦ sub_le_sub_left (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (by
      by_cases hy : y i ≠ k <;> [by_cases h2 : τ₂ ≤ score i <;> [simp [hy, le_trans hτ h2, h2];
        by_cases h1 : τ₁ ≤ score i <;> simp [hy, h1, h2]]; simp [hy]]) (hw i))
    (cwN_nonneg y hw k)) 1
/-- Stieltjes function of `τ ↦ 1 - weightedFPR y weight score k τ`, generating `-d(FPR)`. -/
noncomputable def weightedRocStieltjes (y : ι → κ) (weight score : ι → ℝ)
    (k : κ) : StieltjesFunction ℝ := by
  classical exact
    if h : Monotone (fun τ ↦ 1 - weightedFPR y weight score k τ) then h.stieltjesFunction else 0
/-- Symmetric midpoint sample-weighted TPR at threshold `τ`. -/
noncomputable def weightedMidTPR (y : ι → κ) (weight score : ι → ℝ) (k : κ) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (weightedTPR y weight score k τ +
    Function.rightLim (weightedTPR y weight score k) τ)
/-- Sample-weighted Lebesgue–Stieltjes ROC area integrating midpoint TPR against `-d(FPR)`. -/
noncomputable def weightedRocAuc (y : ι → κ) (weight score : ι → ℝ) (k : κ) : ℝ :=
  ∫ τ : ℝ, weightedMidTPR y weight score k τ ∂(weightedRocStieltjes y weight score k).measure
/-- Confidence-weighted class-`k` true positive rate at threshold `τ`. -/
noncomputable def cwTPR (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (τ : ℝ) : ℝ :=
  weightedTPR y (predictedConfidence yHat classConf) (fun i ↦ classConf i k) k τ
lemma cwTPR_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (τ : ℝ) :
    cwTPR y yHat classConf k τ = (∑ i : ι, ({j : ι | y j = k ∧ τ ≤ classConf j k}.indicator 1 i) *
      predictedConfidence yHat classConf i) / cwP y (predictedConfidence yHat classConf) k := by rfl
/-- Confidence-weighted class-`k` false positive rate at threshold `τ`. -/
noncomputable def cwFPR (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (τ : ℝ) : ℝ :=
  weightedFPR y (predictedConfidence yHat classConf) (fun i ↦ classConf i k) k τ
lemma cwFPR_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (τ : ℝ) :
    cwFPR y yHat classConf k τ = (∑ i : ι, ({j : ι | y j ≠ k ∧ τ ≤ classConf j k}.indicator 1 i) *
      predictedConfidence yHat classConf i) / cwN y (predictedConfidence yHat classConf) k := by rfl
/-- Under nonnegative predicted-class confidences, `τ ↦ 1 - cwFPR` is monotone. -/
lemma monotone_one_sub_cwFPR (y yHat : ι → κ) {classConf : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) (k : κ) :
    Monotone (fun τ ↦ 1 - cwFPR y yHat classConf k τ) :=
  monotone_one_sub_weightedFPR y hw (fun i ↦ classConf i k) k
/-- Stieltjes function of `τ ↦ 1 - cwFPR y yHat classConf k τ`, generating `-d(cwFPR)`. -/
noncomputable def cwRocStieltjes (y yHat : ι → κ) (classConf : ι → κ → ℝ)
    (k : κ) : StieltjesFunction ℝ := by
  classical exact
    if h : Monotone (fun τ ↦ 1 - cwFPR y yHat classConf k τ) then h.stieltjesFunction else 0
/-- Symmetric midpoint confidence-weighted TPR `(1 / 2) * (cwTPR(τ) + rightLim cwTPR(τ))`. -/
noncomputable def cwMidTPR (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (cwTPR y yHat classConf k τ + Function.rightLim (cwTPR y yHat classConf k) τ)
lemma cwMidTPR_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (τ : ℝ) :
    cwMidTPR y yHat classConf k τ = (1 / 2 : ℝ) *
      (cwTPR y yHat classConf k τ + Function.rightLim (cwTPR y yHat classConf k) τ) := by rfl
/-- Confidence-weighted ROC area `cwAUC`, integrating `cwMidTPR` against `cwRocStieltjes`. -/
noncomputable def cwAUC (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) : ℝ :=
  ∫ τ : ℝ, cwMidTPR y yHat classConf k τ ∂(cwRocStieltjes y yHat classConf k).measure
lemma cwAUC_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) : cwAUC y yHat classConf k =
    ∫ τ : ℝ, cwMidTPR y yHat classConf k τ ∂(cwRocStieltjes y yHat classConf k).measure := by rfl
/-- `cwAUC` specializes `weightedRocAuc` to predicted-class confidence weights. -/
lemma cwAUC_eq_weightedRocAuc (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) :
    cwAUC y yHat classConf k =
      weightedRocAuc y (predictedConfidence yHat classConf) (fun i ↦ classConf i k) k := by rfl
/-- Classical unweighted one-vs-rest `classAUC`, defined via `weightedRocAuc` with unit weights. -/
noncomputable def classAUC (y : ι → κ) (score : ι → ℝ) (k : κ) : ℝ :=
  weightedRocAuc y (fun _ ↦ 1) score k
lemma classAUC_def (y : ι → κ) (score : ι → ℝ) (k : κ) :
    classAUC y score k = weightedRocAuc y (fun _ ↦ 1) score k := by rfl
private lemma tendsto_sum {α : Type*} (s : Finset α) {l : Filter ℝ} {g : α → ℝ → ℝ} {c : α → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
private lemma tendsto_nhdsGT_step (P : ι → Prop) (weight score : ι → ℝ) (D τ : ℝ) :
    Tendsto (fun τ' : ℝ ↦ (∑ i : ι, ({j : ι | P j ∧ τ' ≤ score j}.indicator 1 i) * weight i) / D)
      (𝓝[>] τ) (𝓝 ((∑ i : ι, ({j : ι | P j ∧ τ < score j}.indicator 1 i) * weight i) / D)) := by
  refine Tendsto.div_const (tendsto_sum Finset.univ fun i _ ↦ ?_) D; by_cases hlt : τ < score i
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with τ' hτ'; by_cases hP : P i <;> simp [hP, hlt, hτ'.2.le]
  · refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with τ' (hτ' : τ < τ')
    by_cases hP : P i <;> simp [hP, hlt, not_le.mpr (lt_of_le_of_lt (not_lt.mp hlt) hτ')]
private lemma weightedMidTPR_eq_sum_rocIndicator (y : ι → κ) (weight score : ι → ℝ) (k : κ)
    (τ : ℝ) : weightedMidTPR y weight score k τ = (∑ i : ι, ({i' : ι | y i' = k}.indicator 1 i) *
      weight i * rocIndicator (score i) τ) / cwP y weight k := by
  have hlim : Function.rightLim (weightedTPR y weight score k) τ =
      (∑ i : ι, ({j : ι | y j = k ∧ τ < score j}.indicator 1 i) * weight i) / cwP y weight k :=
    rightLim_eq_of_tendsto (tendsto_nhdsGT_step _ weight score _ τ)
  rw [weightedMidTPR, hlim, weightedTPR, ← add_div, ← mul_div_assoc, ← Finset.sum_add_distrib,
    Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hy : y i = k
  · rcases lt_trichotomy τ (score i) with h | rfl | h
    · simp [hy, h, h.le]; ring
    · simp [hy, rocIndicator_self]; ring
    · simp [hy, not_le.mpr h, not_lt.mpr h.le, rocIndicator_of_gt h]
  · simp [hy]
private lemma weightedRocStieltjes_apply_of_pos (y : ι → κ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (score : ι → ℝ) {k : κ} (hN : 0 < cwN y w k) (τ : ℝ) : weightedRocStieltjes y w score k τ =
      (∑ j : ι, ({j' : ι | y j' ≠ k ∧ score j' ≤ τ}.indicator 1 j) * w j) / cwN y w k := by
  have hm := monotone_one_sub_weightedFPR y hw score k
  have hst : weightedRocStieltjes y w score k = hm.stieltjesFunction := by
    classical simp [weightedRocStieltjes, hm]
  have htend : Tendsto (fun t ↦ 1 - weightedFPR y w score k t) (𝓝[>] τ) (𝓝 (1 -
      (∑ j : ι, ({j' : ι | y j' ≠ k ∧ τ < score j'}.indicator 1 j) * w j) / cwN y w k)) :=
    tendsto_const_nhds.sub (tendsto_nhdsGT_step (fun j ↦ y j ≠ k) w score (cwN y w k) τ)
  rw [hst, Monotone.stieltjesFunction_eq, rightLim_eq_of_tendsto htend, one_sub_div hN.ne',
    cwN_def, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hy : y j ≠ k <;> [by_cases hle : score j ≤ τ <;> simp [hy, hle, not_lt, lt_of_not_ge];
    simp [hy]]
private lemma weightedRocStieltjes_eq_const_of_cwN_eq_zero (y : ι → κ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (score : ι → ℝ) {k : κ} (hN : cwN y w k = 0) :
    weightedRocStieltjes y w score k = StieltjesFunction.const ℝ 1 := by
  have hm := monotone_one_sub_weightedFPR y hw score k; ext τ
  have hst : weightedRocStieltjes y w score k = hm.stieltjesFunction := by
    classical simp [weightedRocStieltjes, hm]
  rw [hst, Monotone.stieltjesFunction_eq, StieltjesFunction.const_apply,
    show (fun t ↦ 1 - weightedFPR y w score k t) = fun _ ↦ 1 by ext; simp [weightedFPR, hN]]
  exact rightLim_eq_of_tendsto tendsto_const_nhds
private noncomputable def weightedNegScoreMeasure (y : ι → κ) (w score : ι → ℝ) (k : κ) :
    Measure ℝ := weightedDiracSum score
  (fun j ↦ (({j' : ι | y j' ≠ k}.indicator 1 j) * w j) / cwN y w k)
private lemma weightedRocStieltjes_measure_eq (y : ι → κ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (score : ι → ℝ) {k : κ} (hN : 0 < cwN y w k) :
    (weightedRocStieltjes y w score k).measure = weightedNegScoreMeasure y w score k := by
  let f := weightedRocStieltjes y w score k
  have hf_bot : Tendsto f atBot (𝓝 0) := by
    have hfeq : (f : ℝ → ℝ) = fun τ ↦ (∑ j : ι,
        ({j' : ι | y j' ≠ k ∧ score j' ≤ τ}.indicator 1 j) * w j) / cwN y w k :=
      funext (weightedRocStieltjes_apply_of_pos y hw score hN)
    rw [hfeq, show (0 : ℝ) = (∑ _j : ι, (0 : ℝ)) / cwN y w k by simp]
    refine Tendsto.div_const (tendsto_sum Finset.univ fun j _ ↦ tendsto_const_nhds.congr' ?_) _
    filter_upwards [Iio_mem_atBot (score j)] with τ (hτ : τ < score j)
    by_cases hy : y j ≠ k <;> simp [hy, not_le.mpr hτ]
  have hf_bdd : ∀ τ, |f τ| ≤ 1 := fun τ ↦ by
    rw [weightedRocStieltjes_apply_of_pos y hw score hN τ, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by by_cases h : y j ≠ k ∧ score j ≤ τ <;> simp [h])
        (hw j)) hN.le), div_le_one hN, cwN_def]
    exact Finset.sum_le_sum fun j _ ↦ by
      by_cases hy : y j ≠ k <;> by_cases hle : score j ≤ τ <;> simp [hy, hle, hw j]
  have _ : IsFiniteMeasure f.measure := f.isFiniteMeasure_of_forall_abs_le hf_bdd
  refine Measure.ext_of_Iic f.measure (weightedNegScoreMeasure y w score k) fun τ ↦ ?_
  rw [f.measure_Iic hf_bot τ, sub_zero, weightedRocStieltjes_apply_of_pos y hw score hN τ,
    weightedNegScoreMeasure, weightedDiracSum_apply _ _ measurableSet_Iic, Finset.sum_div,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (mul_nonneg
      (by by_cases h : y j ≠ k ∧ score j ≤ τ <;> simp [h]) (hw j)) hN.le)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hle : score j ≤ τ <;> by_cases hy : y j ≠ k <;> simp [hle, hy]
/-- Confidence-weighted joint sampling probability on a positive-negative sample pair `(i, j)`. -/
noncomputable def cwPairWeightProb (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ)
    (i j : ι) : ℝ := (predictedConfidence yHat classConf i * predictedConfidence yHat classConf j) /
  (cwP y (predictedConfidence yHat classConf) k * cwN y (predictedConfidence yHat classConf) k)
lemma cwPairWeightProb_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (i j : ι) :
    cwPairWeightProb y yHat classConf k i j = (predictedConfidence yHat classConf i *
      predictedConfidence yHat classConf j) / (cwP y (predictedConfidence yHat classConf) k *
        cwN y (predictedConfidence yHat classConf) k) := by rfl
/-- Confidence-weighted positive-class score distribution on `ℝ`. -/
noncomputable def cwPosScoreMeasure (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) : Measure ℝ :=
  weightedDiracSum (fun i ↦ classConf i k)
    (fun i ↦ (({i' : ι | y i' = k}.indicator 1 i) * predictedConfidence yHat classConf i) /
      cwP y (predictedConfidence yHat classConf) k)
lemma cwPosScoreMeasure_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) :
    cwPosScoreMeasure y yHat classConf k = ∑ i : ι, ENNReal.ofReal
      ((({i' : ι | y i' = k}.indicator 1 i) * predictedConfidence yHat classConf i) /
        cwP y (predictedConfidence yHat classConf) k) • Measure.dirac (classConf i k) := by rfl
/-- Confidence-weighted negative-class score distribution on `ℝ`. -/
noncomputable def cwNegScoreMeasure (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) : Measure ℝ :=
  weightedDiracSum (fun j ↦ classConf j k)
    (fun j ↦ (({j' : ι | y j' ≠ k}.indicator 1 j) * predictedConfidence yHat classConf j) /
      cwN y (predictedConfidence yHat classConf) k)
lemma cwNegScoreMeasure_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) :
    cwNegScoreMeasure y yHat classConf k = ∑ j : ι, ENNReal.ofReal
      ((({j' : ι | y j' ≠ k}.indicator 1 j) * predictedConfidence yHat classConf j) /
        cwN y (predictedConfidence yHat classConf) k) • Measure.dirac (classConf j k) := by rfl
/-- `cwPosScoreMeasure` is a probability measure for nonnegative confidences and `0 < cwP`. -/
lemma isProbabilityMeasure_cwPosScoreMeasure (y yHat : ι → κ) {classConf : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) {k : κ}
    (hP : 0 < cwP y (predictedConfidence yHat classConf) k) :
    IsProbabilityMeasure (cwPosScoreMeasure y yHat classConf k) :=
  isProbabilityMeasure_weightedDiracSum _
    (fun i ↦ div_nonneg (mul_nonneg (by by_cases hy : y i = k <;> simp [hy]) (hw i)) hP.le)
    (by rw [← Finset.sum_div, div_eq_one_iff_eq hP.ne', cwP_def];
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
/-- `cwNegScoreMeasure` is a probability measure for nonnegative confidences and `0 < cwN`. -/
lemma isProbabilityMeasure_cwNegScoreMeasure (y yHat : ι → κ) {classConf : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) {k : κ}
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) :
    IsProbabilityMeasure (cwNegScoreMeasure y yHat classConf k) :=
  isProbabilityMeasure_weightedDiracSum _
    (fun j ↦ div_nonneg (mul_nonneg (by by_cases hy : y j ≠ k <;> simp [hy]) (hw j)) hN.le)
    (by rw [← Finset.sum_div, div_eq_one_iff_eq hN.ne', cwN_def];
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
/-- The Lebesgue–Stieltjes measure of `cwRocStieltjes` equals `cwNegScoreMeasure`. -/
theorem cwRocStieltjes_measure_eq_cwNegScoreMeasure (y yHat : ι → κ) {classConf : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) {k : κ}
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) :
    (cwRocStieltjes y yHat classConf k).measure = cwNegScoreMeasure y yHat classConf k :=
  weightedRocStieltjes_measure_eq y hw (fun i ↦ classConf i k) hN
/-- Stieltjes jump mass at `τ` equals normalized negative-sample confidence mass at score `τ`. -/
theorem cwRocStieltjes_measureReal_singleton (y yHat : ι → κ) {classConf : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) {k : κ}
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) (τ : ℝ) :
    (cwRocStieltjes y yHat classConf k).measure.real {τ} =
      (∑ j : ι, ({j' : ι | y j' ≠ k ∧ classConf j' k = τ}.indicator 1 j) *
        predictedConfidence yHat classConf j) / cwN y (predictedConfidence yHat classConf) k := by
  rw [cwRocStieltjes_measure_eq_cwNegScoreMeasure y yHat hw hN, measureReal_def, cwNegScoreMeasure,
    weightedDiracSum_apply_of_measurableSingleton,
    ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by by_cases h : classConf j k = τ <;> simp [h])), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (by by_cases hy : y j ≠ k <;> simp [hy]) (hw j)) hN.le)]
  by_cases hτ : classConf j k = τ <;> by_cases hy : y j ≠ k <;> simp [hτ, hy]
/-- Midpoint `cwMidTPR` at `τ` equals the normalized positive-sample sum of `rocIndicator`. -/
theorem cwMidTPR_eq_sum_rocIndicator (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) (τ : ℝ) :
    cwMidTPR y yHat classConf k τ = (∑ i : ι, ({i' : ι | y i' = k}.indicator 1 i) *
      predictedConfidence yHat classConf i * rocIndicator (classConf i k) τ) /
      cwP y (predictedConfidence yHat classConf) k :=
  weightedMidTPR_eq_sum_rocIndicator y (predictedConfidence yHat classConf) (classConf · k) k τ
/-- When negative class-`k` confidence scores lie in `[0, 1]` and predicted-class confidences are
nonnegative, the Lebesgue–Stieltjes integral `cwAUC` over `ℝ` equals the integral over `[0, 1]`. -/
theorem cwAUC_eq_setIntegral_Icc (y yHat : ι → κ) {classConf : ι → κ → ℝ} {k : κ}
    (hscore : ∀ j, y j ≠ k → classConf j k ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) :
    cwAUC y yHat classConf k = ∫ τ in Set.Icc (0 : ℝ) 1,
      cwMidTPR y yHat classConf k τ ∂(cwRocStieltjes y yHat classConf k).measure := by
  rcases eq_or_lt_of_le (cwN_nonneg y hw k) with hN0 | hNpos
  · have hc : cwRocStieltjes y yHat classConf k = StieltjesFunction.const ℝ 1 :=
      weightedRocStieltjes_eq_const_of_cwN_eq_zero y hw (fun i ↦ classConf i k) hN0.symm
    rw [cwAUC_def, hc, StieltjesFunction.measure_const, Measure.restrict_zero]
  · rw [cwAUC_def, cwRocStieltjes_measure_eq_cwNegScoreMeasure y yHat hw hNpos, cwNegScoreMeasure,
      restrict_weightedDiracSum_eq_self measurableSet_Icc]
    intro j hpos; by_cases hy : y j ≠ k <;> [exact hscore j hy; simp [hy] at hpos]
private lemma weightedRocAuc_eq_double_sum (y : ι → κ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (score : ι → ℝ) (k : κ) : weightedRocAuc y w score k =
      (∑ i : ι, ∑ j : ι, ({i' : ι | y i' = k}.indicator 1 i) * ({j' : ι | y j' ≠ k}.indicator 1 j)
        * w i * w j * rocIndicator (score i) (score j)) / (cwP y w k * cwN y w k) := by
  rcases eq_or_lt_of_le (cwN_nonneg y hw k) with hN0 | hN
  · rw [weightedRocAuc, weightedRocStieltjes_eq_const_of_cwN_eq_zero y hw score hN0.symm,
      StieltjesFunction.measure_const, integral_zero_measure, ← hN0, mul_zero, div_zero]
  · rw [weightedRocAuc, weightedRocStieltjes_measure_eq y hw score hN, weightedNegScoreMeasure,
      integral_weightedDiracSum_of_nonneg _
        (fun j ↦ div_nonneg (mul_nonneg (by by_cases hy : y j ≠ k <;> simp [hy]) (hw j)) hN.le)]
    simp_rw [smul_eq_mul, weightedMidTPR_eq_sum_rocIndicator, div_mul_div_comm, ← Finset.sum_div]
    rw [mul_comm (cwN y w k) (cwP y w k)]; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- `cwAUC` equals `distributionalAuc` on `cwPosScoreMeasure` and `cwNegScoreMeasure`. -/
theorem cwAUC_eq_distributionalAuc (y yHat : ι → κ) {classConf : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) {k : κ}
    (hP : 0 < cwP y (predictedConfidence yHat classConf) k)
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) : cwAUC y yHat classConf k =
      distributionalAuc (cwPosScoreMeasure y yHat classConf k)
        (cwNegScoreMeasure y yHat classConf k) := by
  have _ := isProbabilityMeasure_cwPosScoreMeasure y yHat hw hP
  have _ := isProbabilityMeasure_cwNegScoreMeasure y yHat hw hN
  rw [distributionalAuc_def, integral_prod_symm _ (integrable_rocIndicator _ _), cwAUC_def,
    cwRocStieltjes_measure_eq_cwNegScoreMeasure y yHat hw hN]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_); dsimp only
  rw [cwMidTPR_eq_sum_rocIndicator, cwPosScoreMeasure, integral_weightedDiracSum_of_nonneg _
    (fun i ↦ div_nonneg (mul_nonneg (by by_cases hy : y i = k <;> simp [hy]) (hw i)) hP.le),
    Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, div_mul_eq_mul_div]
private lemma sum_subtype_eq_indicator (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    (∑ x : {x : ι // P x}, f x.1) = ∑ x : ι, ({x' : ι | P x'}.indicator 1 x) * f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp) f, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : P x <;> simp [hx]
private lemma sum_subtype_pos_neg [DecidableEq κ] (y : ι → κ) (k : κ) (g : ι → ι → ℝ) :
    (∑ i : {i : ι // y i = k}, ∑ j : {j : ι // y j ≠ k}, g i.1 j.1) = ∑ i : ι, ∑ j : ι,
      ({i' : ι | y i' = k}.indicator 1 i) * ({j' : ι | y j' ≠ k}.indicator 1 j) * g i j := by
  rw [sum_subtype_eq_indicator (fun i ↦ y i = k) (fun i ↦ ∑ j : {j : ι // y j ≠ k}, g i j.1)]
  simp_rw [sum_subtype_eq_indicator (fun j ↦ y j ≠ k), Finset.mul_sum]; simp_rw [← mul_assoc]
/-- Confidence-weighted Mann–Whitney probabilistic representation of `cwAUC`:
$\mathrm{cwAUC}^{(k)} = P_w(\mathrm{conf}^{(k)}(x^+) > \mathrm{conf}^{(k)}(x^-)) +
\frac{1}{2} P_w(\mathrm{conf}^{(k)}(x^+) = \mathrm{conf}^{(k)}(x^-))$. -/
theorem cwAUC_eq_weighted_prob_gt_add_half_eq [DecidableEq κ] (y yHat : ι → κ)
    {classConf : ι → κ → ℝ} (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) {k : κ}
    (hP : 0 < cwP y (predictedConfidence yHat classConf) k)
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) :
    cwAUC y yHat classConf k = (∑ i : {i : ι // y i = k}, ∑ j : {j : ι // y j ≠ k},
      cwPairWeightProb y yHat classConf k i.1 j.1 *
        ({p : ℝ × ℝ | p.2 < p.1}.indicator 1 (classConf i.1 k, classConf j.1 k))) +
      (1 / 2 : ℝ) * (∑ i : {i : ι // y i = k}, ∑ j : {j : ι // y j ≠ k},
        cwPairWeightProb y yHat classConf k i.1 j.1 *
          ({p : ℝ × ℝ | p.1 = p.2}.indicator 1 (classConf i.1 k, classConf j.1 k))) := by
  have hPN : cwP y (predictedConfidence yHat classConf) k *
      cwN y (predictedConfidence yHat classConf) k ≠ 0 := mul_ne_zero hP.ne' hN.ne'
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [cwAUC_eq_weightedRocAuc, weightedRocAuc_eq_double_sum y hw (fun i ↦ classConf i k) k,
    div_eq_iff hPN, Finset.sum_mul]; simp_rw [Finset.sum_mul]
  have hpair (i : {i : ι // y i = k}) (j : {j : ι // y j ≠ k}) :
      (cwPairWeightProb y yHat classConf k i.1 j.1 *
          ({p : ℝ × ℝ | p.2 < p.1}.indicator 1 (classConf i.1 k, classConf j.1 k)) +
        1 / 2 * (cwPairWeightProb y yHat classConf k i.1 j.1 *
          ({p : ℝ × ℝ | p.1 = p.2}.indicator 1 (classConf i.1 k, classConf j.1 k)))) *
        (cwP y (predictedConfidence yHat classConf) k *
          cwN y (predictedConfidence yHat classConf) k) =
      predictedConfidence yHat classConf i.1 * predictedConfidence yHat classConf j.1 *
        rocIndicator (classConf i.1 k) (classConf j.1 k) := by
    rw [cwPairWeightProb_def]
    rcases lt_trichotomy (classConf j.1 k) (classConf i.1 k) with h | h | h
    · simp only [Set.mem_ofPred_eq, h, Set.indicator_of_mem, Pi.one_apply, mul_one, ne_of_gt h,
        not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero, rocIndicator_of_lt h,
        div_mul_cancel₀ _ hPN]
    · simp only [Set.mem_ofPred_eq, h, lt_irrefl, not_false_eq_true, Set.indicator_of_notMem,
        mul_zero, Set.indicator_of_mem, Pi.one_apply, mul_one, zero_add, rocIndicator_self]
      rw [mul_assoc, div_mul_cancel₀ _ hPN]; ring
    · simp [not_lt.mpr h.le, ne_of_lt h, rocIndicator_of_gt h]
  simp_rw [hpair]; rw [sum_subtype_pos_neg y k (fun i j ↦ predictedConfidence yHat classConf i *
    predictedConfidence yHat classConf j * rocIndicator (classConf i k) (classConf j k))]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Setting predicted-class weights to `1` recovers classical unweighted Mann–Whitney
`empiricalAuc` on positive and negative class-`k` subsamples. -/
theorem classAUC_eq_empiricalAuc [DecidableEq κ] (y : ι → κ) (score : ι → ℝ) (k : κ) :
    classAUC y score k = empiricalAuc (fun i : {i : ι // y i = k} ↦ score i.1)
      (fun j : {j : ι // y j ≠ k} ↦ score j.1) := by
  have hP : cwP y (fun _ ↦ (1 : ℝ)) k = Fintype.card {i : ι // y i = k} := by
    simpa [cwP_def] using (sum_subtype_eq_indicator (fun i ↦ y i = k) (fun _ ↦ 1)).symm
  have hN : cwN y (fun _ ↦ (1 : ℝ)) k = Fintype.card {j : ι // y j ≠ k} := by
    simpa [cwN_def] using (sum_subtype_eq_indicator (fun j ↦ y j ≠ k) (fun _ ↦ 1)).symm
  rw [classAUC_def, weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one) score k, hP, hN,
    empiricalAuc_def, sum_subtype_pos_neg y k (fun i j ↦ rocIndicator (score i) (score j))]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Trapezoidal area under the confidence-weighted ROC polyline along a threshold grid `t`. -/
noncomputable def cwTrapezoidalRocArea (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) : ℝ := ∑ r : Fin m, (1 / 2 : ℝ) *
  (cwTPR y yHat classConf k (t r.castSucc) + cwTPR y yHat classConf k (t r.succ)) *
  (cwFPR y yHat classConf k (t r.castSucc) - cwFPR y yHat classConf k (t r.succ))
lemma cwTrapezoidalRocArea_def (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) : cwTrapezoidalRocArea y yHat classConf k t = ∑ r : Fin m, (1 / 2 : ℝ) *
  (cwTPR y yHat classConf k (t r.castSucc) + cwTPR y yHat classConf k (t r.succ)) *
  (cwFPR y yHat classConf k (t r.castSucc) - cwFPR y yHat classConf k (t r.succ)) := by rfl
private lemma sum_trapezoid_leftClosed_eq_rocIndicator {m : ℕ} {t : Fin (m + 1) → ℝ}
    (hmono : StrictMono t) {x s : ℝ} (hs₀ : t 0 ≤ s) (hsm : s < t (Fin.last m))
    (hsep : ∀ r : Fin m, t r.castSucc ≤ x → x < t r.succ → t r.castSucc ≤ s → s < t r.succ →
      x = s) : ∑ r : Fin m, (1 / 2 : ℝ) *
      (({u : ℝ | u ≤ x}.indicator 1 (t r.castSucc)) + ({u : ℝ | u ≤ x}.indicator 1 (t r.succ))) *
      (({u : ℝ | u ≤ s}.indicator 1 (t r.castSucc)) - ({u : ℝ | u ≤ s}.indicator 1 (t r.succ))) =
    rocIndicator x s := by
  have hS : (Finset.univ.filter fun p : Fin (m + 1) ↦ s < t p).Nonempty :=
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩⟩
  let p := (Finset.univ.filter fun q : Fin (m + 1) ↦ s < t q).min' hS
  have hp_lt : s < t p := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  obtain ⟨r₀, hr₀⟩ := Fin.eq_succ_of_ne_zero (fun h0 : p = 0 ↦ not_lt_of_ge hs₀ (h0 ▸ hp_lt))
  have hr₀_lt : s < t r₀.succ := hr₀ ▸ hp_lt
  have hr₀_le : t r₀.castSucc ≤ s := by
    by_contra hgt; push Not at hgt; exact not_lt_of_ge (hr₀ ▸ Finset.min'_le _ r₀.castSucc
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) r₀.castSucc_lt_succ
  rw [Finset.sum_eq_single r₀]
  · simp only [Set.mem_ofPred_eq, hr₀_le, Set.indicator_of_mem, Pi.one_apply, not_le.mpr hr₀_lt,
      not_false_eq_true, Set.indicator_of_notMem, sub_zero, mul_one]
    rcases lt_trichotomy s x with hlt | rfl | hgt
    · have hx₂ : t r₀.succ ≤ x := by
        by_contra hnx; push Not at hnx
        exact hlt.ne' (hsep r₀ (le_trans hr₀_le hlt.le) hnx hr₀_le hr₀_lt)
      simp [le_trans hr₀_le hlt.le, hx₂, rocIndicator_of_lt hlt]; norm_num
    · simp [hr₀_le, not_le.mpr hr₀_lt, rocIndicator_self]
    · simp [show ¬ t r₀.castSucc ≤ x from fun hle ↦
        hgt.ne (hsep r₀ hle (lt_trans hgt hr₀_lt) hr₀_le hr₀_lt),
        not_le.mpr (lt_trans hgt hr₀_lt), rocIndicator_of_gt hgt]
  · intro r _ hr_ne; by_cases h1 : t r.castSucc ≤ s
    · have h2 : t r.succ ≤ s := by
        by_contra hns; push Not at hns; rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · have hle : r.succ ≤ r₀.castSucc := Nat.succ_le_of_lt hlt; linarith [hmono.monotone hle]
        · have hle : r₀.succ ≤ r.castSucc := Nat.succ_le_of_lt hgt; linarith [hmono.monotone hle]
      simp [h1, h2]
    · simp [h1, show ¬ t r.succ ≤ s from fun hle ↦ h1 (le_trans (hmono r.castSucc_lt_succ).le hle)]
  · exact fun hmem ↦ absurd (Finset.mem_univ r₀) hmem
/-- On any strictly increasing threshold grid `t` covering all negative class-`k` scores in
`[t 0, t (Fin.last m))` and separating distinct positive-negative score pairs across grid bins,
`cwTrapezoidalRocArea` equals `cwAUC`. -/
theorem cwTrapezoidalRocArea_eq_cwAUC (y yHat : ι → κ) {classConf : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i) (k : κ) {m : ℕ} (t : Fin (m + 1) → ℝ)
    (hmono : StrictMono t) (hneg : ∀ j, y j ≠ k → t 0 ≤ classConf j k ∧ classConf j k < t
      (Fin.last m)) (hsep : ∀ r : Fin m, ∀ i j, y i = k → y j ≠ k → t r.castSucc ≤ classConf i k →
      classConf i k < t r.succ → t r.castSucc ≤ classConf j k → classConf j k < t r.succ →
      classConf i k = classConf j k) :
    cwTrapezoidalRocArea y yHat classConf k t = cwAUC y yHat classConf k := by
  let w := predictedConfidence yHat classConf
  rcases eq_or_lt_of_le (cwN_nonneg y hw k) with hN0 | _
  · have hc : cwRocStieltjes y yHat classConf k = StieltjesFunction.const ℝ 1 :=
      weightedRocStieltjes_eq_const_of_cwN_eq_zero y hw (fun i ↦ classConf i k) hN0.symm
    rw [cwAUC_def, hc, StieltjesFunction.measure_const, integral_zero_measure,
      cwTrapezoidalRocArea_def]; exact Finset.sum_eq_zero fun r _ ↦ by simp [cwFPR_def, ← hN0]
  rw [cwTrapezoidalRocArea_def, cwAUC_eq_weightedRocAuc,
    weightedRocAuc_eq_double_sum y hw (fun i ↦ classConf i k) k]
  let I (z τ : ℝ) : ℝ := ({u : ℝ | u ≤ z}.indicator 1 τ)
  have hsplit (P : ι → Prop) (i : ι) (τ : ℝ) :
      ({q : ι | P q ∧ τ ≤ classConf q k}.indicator (1 : ι → ℝ) i) =
        ({q : ι | P q}.indicator 1 i) * I (classConf i k) τ := by
    by_cases hy : P i <;> by_cases hτ : τ ≤ classConf i k <;> simp [I, hy, hτ]
  have hdiv (A B P N : ℝ) : (1 / 2 : ℝ) * (A / P) * (B / N) = ((1 / 2 : ℝ) * A * B) / (P * N) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  simp_rw [cwTPR_def, cwFPR_def, ← add_div, ← sub_div, hdiv, ← Finset.sum_div]; congr 1
  simp only [hsplit, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [mul_assoc (1 / 2 : ℝ), Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (∑ r : Fin m, _) = ∑ r : Fin m, (({q : ι | y q = k}.indicator 1 i) *
      ({q : ι | y q ≠ k}.indicator 1 j) * w i * w j) * ((1 / 2 : ℝ) * (I (classConf i k)
        (t r.castSucc) + I (classConf i k) (t r.succ)) * (I (classConf j k) (t r.castSucc) -
          I (classConf j k) (t r.succ))) from Finset.sum_congr rfl fun r _ ↦ by ring,
    ← Finset.mul_sum]
  by_cases hi : y i = k <;> [by_cases hj : y j ≠ k; simp [hi]]
  · exact congrArg _ (sum_trapezoid_leftClosed_eq_rocIndicator hmono (hneg j hj).1 (hneg j hj).2
      (fun r hx₁ hx₂ hs₁ hs₂ ↦ hsep r i j hi hj hx₁ hx₂ hs₁ hs₂))
  · simp [hj]
end WeightedRoc

/-- Type of positive-negative sample pairs `(i, j)` with `y i = k` and `y j ≠ k`. -/
abbrev PosNegPair {ι κ : Type*} (y : ι → κ) (k : κ) : Type _ :=
  {i : ι // y i = k} × {j : ι // y j ≠ k}
/-- Pairwise tie-adjusted ranking indicator $z_{ij}$ on `PosNegPair y k`. -/
noncomputable def pairRankScore {ι κ : Type*} (y : ι → κ) (classConf : ι → κ → ℝ) (k : κ)
    (p : PosNegPair y k) : ℝ := rocIndicator (classConf p.1.1 k) (classConf p.2.1 k)
lemma pairRankScore_def {ι κ : Type*} (y : ι → κ) (classConf : ι → κ → ℝ) (k : κ)
    (p : PosNegPair y k) : pairRankScore y classConf k p =
      rocIndicator (classConf p.1.1 k) (classConf p.2.1 k) := by rfl
/-- Pairwise predicted-class confidence product $w_{ij}$ on `PosNegPair y k`. -/
def pairConfWeight {ι κ : Type*} (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ)
    (p : PosNegPair y k) : ℝ :=
  predictedConfidence yHat classConf p.1.1 * predictedConfidence yHat classConf p.2.1
lemma pairConfWeight_def {ι κ : Type*} (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ)
    (p : PosNegPair y k) : pairConfWeight y yHat classConf k p =
      predictedConfidence yHat classConf p.1.1 * predictedConfidence yHat classConf p.2.1 := by rfl
/-- Positive `cwP` and `cwN` witness that `PosNegPair y k` is nonempty. -/
lemma nonempty_posNegPair {ι κ : Type*} [Fintype ι] {y yHat : ι → κ} {classConf : ι → κ → ℝ}
    {k : κ} (hP : 0 < cwP y (predictedConfidence yHat classConf) k)
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) : Nonempty (PosNegPair y k) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((cwP_def y _ k) ▸ hP.ne')
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((cwN_def y _ k) ▸ hN.ne')
  exact ⟨(⟨i, by_contra fun h ↦ by simp [h] at hi⟩, ⟨j, fun h ↦ by simp [h] at hj⟩)⟩
private lemma sum_pairConfWeight_eq_cwP_mul_cwN {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (y yHat : ι → κ) (classConf : ι → κ → ℝ) (k : κ) :
    ∑ p : PosNegPair y k, pairConfWeight y yHat classConf k p =
      cwP y (predictedConfidence yHat classConf) k *
        cwN y (predictedConfidence yHat classConf) k := by
  rw [Fintype.sum_prod_type]; simp_rw [pairConfWeight_def]; rw [sum_subtype_pos_neg y k
    (fun i j ↦ predictedConfidence yHat classConf i * predictedConfidence yHat classConf j),
    cwP_def, cwN_def, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Positive `cwP` and `cwN` imply positive `meanConfidence` of `pairConfWeight`. -/
lemma meanConfidence_pairConfWeight_pos {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {y yHat : ι → κ} {classConf : ι → κ → ℝ} {k : κ}
    (hP : 0 < cwP y (predictedConfidence yHat classConf) k)
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) :
    0 < meanConfidence (pairConfWeight y yHat classConf k) := by
  have _ : Nonempty (PosNegPair y k) := nonempty_posNegPair hP hN
  rw [meanConfidence_def, sum_pairConfWeight_eq_cwP_mul_cwN]
  exact div_pos (mul_pos hP hN) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Gap between confidence-weighted AUC and classical unweighted AUC as the normalized empirical
covariance $\mathrm{cwAUC}^{(k)} - \mathrm{AUC}^{(k)} =
\mathrm{Cov}(w_{ij}, z_{ij}) / \mathbb{E}[w_{ij}]$ over `PosNegPair y k`. -/
theorem cwAUC_sub_classAUC_eq_covariance_div_mean {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (y yHat : ι → κ) {classConf : ι → κ → ℝ} (hw : ∀ i, 0 ≤ predictedConfidence yHat classConf i)
    {k : κ} (hP : 0 < cwP y (predictedConfidence yHat classConf) k)
    (hN : 0 < cwN y (predictedConfidence yHat classConf) k) :
    cwAUC y yHat classConf k - classAUC y (fun i ↦ classConf i k) k =
      empiricalCovariance (pairConfWeight y yHat classConf k) (pairRankScore y classConf k) /
        meanConfidence (pairConfWeight y yHat classConf k) := by
  let w := predictedConfidence yHat classConf
  have _ : Nonempty (PosNegPair y k) := nonempty_posNegPair hP hN
  have hcard : (Fintype.card (PosNegPair y k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [empiricalCovariance_eq_mean_mul_sub, ← meanConfidence_def (pairConfWeight y yHat classConf k),
    sub_div, mul_div_cancel_left₀ _ (meanConfidence_pairConfWeight_pos hP hN).ne']; congr 1
  · rw [meanConfidence_def, sum_pairConfWeight_eq_cwP_mul_cwN, div_div_div_cancel_right₀ hcard,
      cwAUC_eq_weightedRocAuc, weightedRocAuc_eq_double_sum y hw (fun i ↦ classConf i k) k,
      Fintype.sum_prod_type]; congr 1; simp_rw [pairConfWeight_def, pairRankScore_def]
    rw [sum_subtype_pos_neg y k (fun i j ↦ w i * w j * rocIndicator (classConf i k)
      (classConf j k))]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [classAUC_eq_empiricalAuc, empiricalAuc_def, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type]; rfl
/-- Classical `classAUC` is invariant under composition with any `StrictMono` function `φ`. -/
theorem classAUC_comp_strictMono {ι κ : Type*} [Fintype ι] {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (y : ι → κ) (score : ι → ℝ) (k : κ) : classAUC y (φ ∘ score) k = classAUC y score k := by
  rw [classAUC_def, classAUC_def, weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one),
    weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one)]
  simp_rw [Function.comp_apply, rocIndicator_comp_strictMono hφ]
/-- Strictly increasing rescaling `φ(x) = x ^ 3` leaves classical `classAUC` unchanged while
changing `cwAUC` on a concrete `[0, 1]` confidence assignment. -/
theorem exists_cwAUC_sensitive_to_strictMono :
    ∃ (y yHat : Fin 3 → Fin 2) (classConf : Fin 3 → Fin 2 → ℝ) (φ : ℝ → ℝ),
      StrictMono φ ∧ IsPerClassConfidenceAssignment classConf ∧
      IsPerClassConfidenceAssignment (fun i c ↦ φ (classConf i c)) ∧
      classAUC y (φ ∘ fun i ↦ classConf i 0) 0 = classAUC y (fun i ↦ classConf i 0) 0 ∧
      cwAUC y yHat (fun i c ↦ φ (classConf i c)) 0 ≠ cwAUC y yHat classConf 0 := by
  let y : Fin 3 → Fin 2 := ![0, 0, 1]; let yHat : Fin 3 → Fin 2 := ![0, 1, 1]
  let s : Fin 3 → Fin 2 → ℝ := ![![4 / 5, 1 / 5], ![2 / 5, 3 / 5], ![1 / 2, 1 / 2]]
  let φ : ℝ → ℝ := fun x ↦ x ^ 3; have hφ : StrictMono φ := (by decide : Odd 3).strictMono_pow
  refine ⟨y, yHat, s, φ, hφ, ?_, ?_, classAUC_comp_strictMono hφ y _ 0, ?_⟩
  · rw [isPerClassConfidenceAssignment_iff]; intro i c; fin_cases i <;> fin_cases c <;> norm_num [s]
  · rw [isPerClassConfidenceAssignment_iff]; intro i c; fin_cases i <;> fin_cases c <;>
      norm_num [s, φ]
  · rw [cwAUC_eq_weightedRocAuc, cwAUC_eq_weightedRocAuc,
      weightedRocAuc_eq_double_sum y (fun i ↦ by fin_cases i <;> norm_num [yHat, s, φ]),
      weightedRocAuc_eq_double_sum y (fun i ↦ by fin_cases i <;> norm_num [yHat, s])]
    simp only [cwP_def, cwN_def, Fin.sum_univ_three, Set.indicator_apply, Set.mem_ofPred_eq,
      Pi.one_apply, predictedConfidence_apply, y, yHat, s, φ]; norm_num [rocIndicator_def]
/-- A weakly monotone (`Monotone`) plateau calibrator `φ(x) = max x (1 / 2)` collapses strictly
ordered `[0, 1]` scores into a tie and alters `classAUC`. -/
theorem exists_weaklyMonotone_classAUC_ne :
    ∃ (y : Fin 2 → Fin 2) (score : Fin 2 → ℝ) (φ : ℝ → ℝ),
      Monotone φ ∧ IsConfidenceAssignment score ∧ IsConfidenceAssignment (φ ∘ score) ∧
      classAUC y (φ ∘ score) 0 ≠ classAUC y score 0 := by
  let y : Fin 2 → Fin 2 := ![0, 1]; let score : Fin 2 → ℝ := ![2 / 5, 1 / 2]
  let φ : ℝ → ℝ := fun x ↦ max x (1 / 2)
  refine ⟨y, score, φ, fun _ _ hab ↦ max_le_max_right (1 / 2) hab, ?_, ?_, ?_⟩
  · rw [isConfidenceAssignment_iff]; intro i; fin_cases i <;> norm_num [score]
  · rw [isConfidenceAssignment_iff]; intro i; fin_cases i <;> norm_num [score, φ]
  · rw [classAUC_def, classAUC_def, weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one),
      weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one)]
    simp only [cwP_def, cwN_def, Fin.sum_univ_two, Function.comp_apply, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply, y, score, φ]; norm_num [rocIndicator_def]
private noncomputable def posCal (x : ℝ) : ℝ := if 0 ≤ x then x + 1 else (1 - x)⁻¹
private lemma strictMono_posCal : StrictMono posCal := fun a b hab ↦ by
  simp only [posCal]; split_ifs with ha hb hb <;> [linarith; linarith;
    linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 - a)];
    exact inv_strictAnti₀ (by linarith) (by linarith)]
/-- In a 3-class (`Fin 3`) problem, applying strictly increasing positive per-class calibrators
followed by per-sample simplex renormalization alters `classAUC`. -/
theorem exists_multiclass_renorm_strictMono_classAUC_ne :
    ∃ (y : Fin 2 → Fin 3) (s : Fin 2 → Fin 3 → ℝ) (φ : Fin 3 → ℝ → ℝ),
      IsPerClassConfidenceAssignment s ∧ (∀ i, ∑ c : Fin 3, s i c = 1) ∧
      (∀ c, StrictMono (φ c) ∧ ∀ x, 0 < φ c x) ∧
      classAUC y (fun i ↦ φ 0 (s i 0) / ∑ c : Fin 3, φ c (s i c)) 0 ≠
        classAUC y (fun i ↦ s i 0) 0 := by
  let y : Fin 2 → Fin 3 := ![0, 1]
  let s : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 1 / 2, 0], ![2 / 5, 0, 3 / 5]]
  let φ : Fin 3 → ℝ → ℝ := ![posCal, fun x ↦ 10 * posCal x, posCal]
  have hpos (x : ℝ) : 0 < posCal x := by
    simp only [posCal]; split_ifs <;> [linarith; exact inv_pos.mpr (by linarith)]
  refine ⟨y, s, φ, ?_, ?_, ?_, ?_⟩
  · rw [isPerClassConfidenceAssignment_iff]; intro i c; fin_cases i <;> fin_cases c <;> norm_num [s]
  · intro i; fin_cases i <;> simp [Fin.sum_univ_three, s] <;> norm_num
  · intro c; fin_cases c <;> [exact ⟨strictMono_posCal, hpos⟩;
      exact ⟨strictMono_posCal.const_mul (by norm_num), fun x ↦ mul_pos (by norm_num) (hpos x)⟩;
      exact ⟨strictMono_posCal, hpos⟩]
  · rw [classAUC_def, classAUC_def, weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one),
      weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one)]
    simp only [cwP_def, cwN_def, Fin.sum_univ_two, Fin.sum_univ_three, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply, y, s, φ, posCal]; norm_num [rocIndicator_def, posCal]
/-- Joint 3-class (`Fin 3`), 4-sample (`Fin 4`) intended-domain witness with strict and per-class
confidences, perfect pointwise calibration, `0 < empiricalAccuracy < 1`, `calibratedSizeRatio = 1`,
`0 < cwA < 1`, positive `cwP` and `cwN` for all classes, `0 < cwAUC < 1`, and `cwAUC ≠ classAUC`. -/
theorem exists_joint_multiclass_calibration_witness :
    ∃ (y yHat : Fin 4 → Fin 3) (classConf : Fin 4 → Fin 3 → ℝ),
      let conf := predictedConfidence yHat classConf
      IsMultiClass (Fin 3) ∧ IsPerClassConfidenceAssignment classConf ∧
      IsStrictConfidenceAssignment conf ∧ IsPerfectlyPointwiseCalibrated y yHat conf ∧
      (incorrectSamples y yHat).Nonempty ∧ 0 < empiricalAccuracy y yHat ∧
      empiricalAccuracy y yHat < 1 ∧ calibratedSizeRatio y yHat conf = 1 ∧ 0 < meanConfidence conf ∧
      0 < cwA y yHat conf ∧ cwA y yHat conf < 1 ∧ (∀ k : Fin 3, 0 < cwP y conf k ∧ 0 < cwN y conf k)
      ∧ 0 < cwAUC y yHat classConf 0 ∧ cwAUC y yHat classConf 0 < 1 ∧
      cwAUC y yHat classConf 0 ≠ classAUC y (fun i ↦ classConf i 0) 0 := by
  let y : Fin 4 → Fin 3 := ![0, 1, 2, 0]; let yHat : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  let s : Fin 4 → Fin 3 → ℝ :=
    ![![2 / 3, 1 / 6, 1 / 6], ![1 / 3, 2 / 3, 0], ![5 / 6, 2 / 3, 0], ![1 / 6, 5 / 6, 0]]
  have hpred : predictedConfidence yHat s = ![2 / 3, 2 / 3, 2 / 3, 0] := by
    ext i; fin_cases i <;> simp [yHat, s]
  have hstrict : IsStrictConfidenceAssignment (predictedConfidence yHat s) := by
    rw [isStrictConfidenceAssignment_iff, hpred]; intro i; fin_cases i <;> norm_num
  have hw : ∀ i, 0 ≤ predictedConfidence yHat s i :=
    fun i ↦ ((isStrictConfidenceAssignment_iff _).mp hstrict i).1
  have hPN : ∀ k : Fin 3, 0 < cwP y (predictedConfidence yHat s) k ∧
      0 < cwN y (predictedConfidence yHat s) k := fun k ↦ by
    fin_cases k <;> (simp only [cwP_def, cwN_def, Fin.sum_univ_four, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply, hpred, y]; norm_num)
  have hcw : cwAUC y yHat s 0 = 1 / 2 := by
    rw [cwAUC_eq_weightedRocAuc, weightedRocAuc_eq_double_sum y hw]
    simp only [cwP_def, cwN_def, Fin.sum_univ_four, Set.indicator_apply, Set.mem_ofPred_eq,
      Pi.one_apply, hpred, y, s]; norm_num [rocIndicator_def]
  have hcl : classAUC y (fun i ↦ s i 0) 0 = 1 / 4 := by
    rw [classAUC_def, weightedRocAuc_eq_double_sum y (fun _ ↦ zero_le_one)]
    simp only [cwP_def, cwN_def, Fin.sum_univ_four, Set.indicator_apply, Set.mem_ofPred_eq,
      Pi.one_apply, y, s]; norm_num [rocIndicator_def]
  refine ⟨y, yHat, s, by rw [isMultiClass_iff]; decide, ?_, hstrict, ?_,
    (incorrectSamples_nonempty_iff y yHat).mpr ⟨2, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, hPN,
    by linarith, by linarith, by linarith⟩
  · rw [isPerClassConfidenceAssignment_iff]; intro i c; fin_cases i <;> fin_cases c <;> norm_num [s]
  · rw [isPerfectlyPointwiseCalibrated_iff]
    refine ⟨hstrict.isConfidenceAssignment, fun c _ ⟨i, hi⟩ ↦ ?_⟩
    have hc : c = 2 / 3 ∨ c = 0 := by rw [mem_confFiber, hpred] at hi; fin_cases i <;> simp_all
    rcases hc with rfl | rfl
    · have hfib : confFiber (predictedConfidence yHat s) (2 / 3) = {0, 1, 2} := by
        ext j; rw [mem_confFiber, hpred]; fin_cases j <;> norm_num
      have hc2 : ({x ∈ ({0, 1, 2} : Finset (Fin 4)) | yHat x = y x}).card = 2 := by decide
      rw [empiricalCondProbCorrect_def, hfib, show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide]
      simp only [correctInd_eq_ite, Finset.sum_boole, hc2]; norm_num
    · rw [empiricalCondProbCorrect_def, show confFiber (predictedConfidence yHat s) 0 = {3} by
        ext j; rw [mem_confFiber, hpred]; fin_cases j <;> norm_num]
      simp [correctInd_eq_ite, y, yHat]
  all_goals
    simp only [empiricalAccuracy_def, calibratedSizeRatio_def, meanConfidence_def, cwA_def,
      Fin.sum_univ_four, correctInd_eq_ite, hpred, y, yHat]; norm_num

end Papers.arxiv_2605_01796
