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

public import PaperLib.Statistics.Classification.ConfusionMetrics
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Core Definitions for Calibrated Size Ratio, Calibration Regimes, and Confidence Weighting

Core definitions and foundational algebraic/measure-theoretic APIs for multi-class classification
with confidence assignments (`arXiv:2605.01796v1`):

- Empirical correctness indicators, empirical sample probability measure, empirical accuracy,
  mean confidence, conditional confidence on incorrect predictions, and empirical covariance.
- Multi-class confidence assignments and per-class confidence assignments.
- Calibrated Size Ratio (`calibratedSizeRatio`), its empirical-expectation and incorrect-sum
  representations, empirical CSR standard deviation, $z$-score, and Gaussian overconfidence risk
  probability $P_{\mathrm{risk}} = \Phi(z)$.
- Perfect limitwise calibration (`IsPerfectlyLimitwiseCalibrated`) and perfect pointwise
  calibration (`IsPerfectlyPointwiseCalibrated`).
- Confidence-weighted accuracy (`cwA`) and the confidence-weighted confusion matrix entries
  (`cwTP`, `cwFN`, `cwFP`, `cwTN`, `cwP`, `cwN`) together with per-class confidence-weighted
  accuracy (`cwAcc`).

## Main declarations

- `Papers.arxiv_2605_01796.IsConfidenceAssignment`,
  `Papers.arxiv_2605_01796.IsStrictConfidenceAssignment`,
  `Papers.arxiv_2605_01796.IsPerClassConfidenceAssignment`,
  `Papers.arxiv_2605_01796.predictedConfidence`
- `Papers.arxiv_2605_01796.calibratedSizeRatio`,
  `Papers.arxiv_2605_01796.csrEmpiricalStdDev`,
  `Papers.arxiv_2605_01796.csrZScore`,
  `Papers.arxiv_2605_01796.overconfidenceRiskProb`
- `Papers.arxiv_2605_01796.IsPerfectlyLimitwiseCalibrated`,
  `Papers.arxiv_2605_01796.IsPerfectlyPointwiseCalibrated`
- `Papers.arxiv_2605_01796.cwA`, `Papers.arxiv_2605_01796.cwTP`,
  `Papers.arxiv_2605_01796.cwFN`, `Papers.arxiv_2605_01796.cwFP`,
  `Papers.arxiv_2605_01796.cwTN`, `Papers.arxiv_2605_01796.cwP`,
  `Papers.arxiv_2605_01796.cwN`, `Papers.arxiv_2605_01796.cwAcc`

## Source correspondence

- `BeyondECE.tex`, Definition `\label{def:conf_assignment_setup}` (lines 162--164)
- `BeyondECE.tex`, Definition `\label{def:cal_dif}` (lines 170--174) and risk $P_{\mathrm{risk}}$
  (lines 221--225)
- `BeyondECE.tex`, Definition `\label{def:limit_calibration}` (lines 205--207)
- `BeyondECE.tex`, Definition `\label{def:cwA}` (lines 232--238)
- `BeyondECE.tex`, Definition `\label{definition:cw_CM}` (lines 255--265)
- `BeyondECE.tex`, Definition `\label{def:perfect_pointwise_calibration}` (lines 492--504)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01796

open MeasureTheory ProbabilityTheory

/-! ### Empirical sample measure, correctness indicator, and summary statistics -/

section EmpiricalBasics

/-- Uniform empirical measure on a sample index type `ι` equipped with its discrete
$\sigma$-algebra `⊤`. -/
noncomputable def empiricalSampleMeasure (ι : Type*) : @Measure ι ⊤ :=
  @ProbabilityTheory.uniformOn ι ⊤ Set.univ

lemma empiricalSampleMeasure_def (ι : Type*) :
    empiricalSampleMeasure ι = @ProbabilityTheory.uniformOn ι ⊤ Set.univ := by
  rfl

/-- On a nonempty finite sample index type, `empiricalSampleMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureEmpiricalSampleMeasure (ι : Type*) [Finite ι] [Nonempty ι] :
    @IsProbabilityMeasure ι ⊤ (empiricalSampleMeasure ι) := by
  let _ : MeasurableSpace ι := ⊤
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Expectation under `empiricalSampleMeasure ι` equals the arithmetic sample mean. -/
lemma integral_empiricalSampleMeasure {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∫ i, f i ∂empiricalSampleMeasure ι) = (∑ i : ι, f i) / (Fintype.card ι : ℝ) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have h : (∫ i, f i ∂ProbabilityTheory.uniformOn (Set.univ : Set ι)) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, f i :=
    TauCeti.Probability.integral_uniformOn_univ f
  simpa [empiricalSampleMeasure, smul_eq_mul, div_eq_inv_mul] using h

/-- Empirical covariance $\mathrm{Cov}_{\mathcal{D}}(f, g)$ of two sample quantities over a
dataset `ι`, defined via `ProbabilityTheory.covariance` under `empiricalSampleMeasure ι`. -/
noncomputable def empiricalCovariance {ι : Type*} (f g : ι → ℝ) : ℝ :=
  @ProbabilityTheory.covariance ι ⊤ f g (empiricalSampleMeasure ι)

lemma empiricalCovariance_def {ι : Type*} (f g : ι → ℝ) :
    empiricalCovariance f g =
      @ProbabilityTheory.covariance ι ⊤ f g (empiricalSampleMeasure ι) := by
  rfl

/-- Algebraic expansion $\mathrm{Cov}_{\mathcal{D}}(f, g) = \mathbb{E}_{\mathcal{D}}[fg] -
\mathbb{E}_{\mathcal{D}}[f]\mathbb{E}_{\mathcal{D}}[g]$ on a nonempty finite dataset. -/
lemma empiricalCovariance_eq_mean_mul_sub {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) :
    empiricalCovariance f g =
      (∑ i : ι, f i * g i) / (Fintype.card ι : ℝ) -
        ((∑ i : ι, f i) / (Fintype.card ι : ℝ)) * ((∑ i : ι, g i) / (Fintype.card ι : ℝ)) := by
  let _ : MeasurableSpace ι := ⊤
  let μ : Measure ι := empiricalSampleMeasure ι
  have _ : IsProbabilityMeasure μ := instIsProbabilityMeasureEmpiricalSampleMeasure ι
  have hf : MemLp f 2 μ := by
    refine MemLp.of_bound ?_ (∑ j : ι, |f j|) (Filter.Eventually.of_forall fun i ↦ ?_)
    · exact Measurable.aestronglyMeasurable fun _ _ ↦ trivial
    · rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i)
  have hg : MemLp g 2 μ := by
    refine MemLp.of_bound ?_ (∑ j : ι, |g j|) (Filter.Eventually.of_forall fun i ↦ ?_)
    · exact Measurable.aestronglyMeasurable fun _ _ ↦ trivial
    · rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) (Finset.mem_univ i)
  have hcov : cov[f, g; μ] = μ[f * g] - μ[f] * μ[g] :=
    ProbabilityTheory.covariance_eq_sub hf hg
  simpa only [empiricalCovariance, μ, Pi.mul_apply, integral_empiricalSampleMeasure] using hcov

@[simp]
lemma empiricalCovariance_const_left {ι : Type*} [Finite ι] [Nonempty ι] (c : ℝ) (g : ι → ℝ) :
    empiricalCovariance (fun _ : ι ↦ c) g = 0 := by
  let _ : MeasurableSpace ι := ⊤
  exact @ProbabilityTheory.covariance_const_left ι ⊤ g (empiricalSampleMeasure ι)
    (instIsProbabilityMeasureEmpiricalSampleMeasure ι) c

/-- Correctness indicator $\mathbf{1}[\hat{y}_i = y_i] \in \{0, 1\}$ for sample `i`. -/
noncomputable def correctInd {ι κ : Type*} (y yHat : ι → κ) (i : ι) : ℝ :=
  {j : ι | yHat j = y j}.indicator 1 i

lemma correctInd_def {ι κ : Type*} (y yHat : ι → κ) :
    correctInd y yHat = {j : ι | yHat j = y j}.indicator 1 := by
  rfl

@[simp]
lemma correctInd_of_eq {ι κ : Type*} {y yHat : ι → κ} {i : ι} (h : yHat i = y i) :
    correctInd y yHat i = 1 :=
  Set.indicator_of_mem h 1

@[simp]
lemma correctInd_of_ne {ι κ : Type*} {y yHat : ι → κ} {i : ι} (h : yHat i ≠ y i) :
    correctInd y yHat i = 0 :=
  Set.indicator_of_notMem h 1

lemma correctInd_eq_ite {ι κ : Type*} (y yHat : ι → κ) (i : ι) [Decidable (yHat i = y i)] :
    correctInd y yHat i = if yHat i = y i then 1 else 0 := by
  by_cases h : yHat i = y i <;> simp [h]

lemma correctInd_eq_zero_or_one {ι κ : Type*} (y yHat : ι → κ) (i : ι) :
    correctInd y yHat i = 0 ∨ correctInd y yHat i = 1 := by
  classical
  by_cases h : yHat i = y i
  · exact Or.inr (correctInd_of_eq h)
  · exact Or.inl (correctInd_of_ne h)

lemma correctInd_nonneg {ι κ : Type*} (y yHat : ι → κ) (i : ι) :
    0 ≤ correctInd y yHat i := by
  rcases correctInd_eq_zero_or_one y yHat i with h | h <;> linarith

lemma correctInd_le_one {ι κ : Type*} (y yHat : ι → κ) (i : ι) :
    correctInd y yHat i ≤ 1 := by
  rcases correctInd_eq_zero_or_one y yHat i with h | h <;> linarith

lemma one_sub_correctInd_nonneg {ι κ : Type*} (y yHat : ι → κ) (i : ι) :
    0 ≤ 1 - correctInd y yHat i := by
  linarith [correctInd_le_one y yHat i]

@[simp]
lemma one_sub_correctInd_sq {ι κ : Type*} (y yHat : ι → κ) (i : ι) :
    (1 - correctInd y yHat i) ^ 2 = 1 - correctInd y yHat i := by
  rcases correctInd_eq_zero_or_one y yHat i with h | h <;> rw [h] <;> norm_num

/-- Finite set of misclassified sample indices $\{i \in \mathcal{D} : \hat{y}_i \neq y_i\}$. -/
noncomputable def incorrectSamples {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ yHat i ≠ y i

@[simp]
lemma mem_incorrectSamples {ι κ : Type*} [Fintype ι] {y yHat : ι → κ} {i : ι} :
    i ∈ incorrectSamples y yHat ↔ yHat i ≠ y i := by
  classical
  simp [incorrectSamples]

lemma incorrectSamples_nonempty_iff {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) :
    (incorrectSamples y yHat).Nonempty ↔ ∃ i : ι, yHat i ≠ y i := by
  simp [Finset.Nonempty]

/-- Empirical accuracy $\bar{p} = \frac{1}{N} \sum_{i=1}^N \mathbf{1}[\hat{y}_i = y_i]$. -/
noncomputable def empiricalAccuracy {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) : ℝ :=
  (∑ i : ι, correctInd y yHat i) / (Fintype.card ι : ℝ)

lemma empiricalAccuracy_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) :
    empiricalAccuracy y yHat = (∑ i : ι, correctInd y yHat i) / (Fintype.card ι : ℝ) := by
  rfl

/-- `empiricalAccuracy` agrees with `ProbabilityTheory.classificationAccuracy` on `Finset.univ`. -/
@[simp]
lemma empiricalAccuracy_eq_classificationAccuracy {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (y yHat : ι → κ) :
    empiricalAccuracy y yHat = ProbabilityTheory.classificationAccuracy Finset.univ yHat y := by
  rw [empiricalAccuracy_def, ProbabilityTheory.classificationAccuracy_def, Finset.card_univ]
  congr 1
  simp_rw [correctInd_eq_ite]
  rw [Finset.sum_boole]

lemma empiricalAccuracy_eq_integral {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) :
    empiricalAccuracy y yHat = ∫ i, correctInd y yHat i ∂empiricalSampleMeasure ι :=
  (integral_empiricalSampleMeasure (correctInd y yHat)).symm

lemma empiricalAccuracy_nonneg {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) :
    0 ≤ empiricalAccuracy y yHat := by
  classical
  rw [empiricalAccuracy_eq_classificationAccuracy]
  exact ProbabilityTheory.classificationAccuracy_nonneg Finset.univ yHat y

lemma empiricalAccuracy_le_one {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) :
    empiricalAccuracy y yHat ≤ 1 := by
  classical
  rw [empiricalAccuracy_eq_classificationAccuracy]
  exact ProbabilityTheory.classificationAccuracy_le_one Finset.univ yHat y

lemma sum_one_sub_correctInd {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) :
    ∑ i : ι, (1 - correctInd y yHat i) = ((incorrectSamples y yHat).card : ℝ) := by
  classical
  have h : ∀ i : ι, 1 - correctInd y yHat i = if i ∈ incorrectSamples y yHat then 1 else 0 := by
    intro i
    by_cases hne : yHat i = y i <;> simp [hne]
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma incorrectSamples_card_eq_card_mul_one_sub_acc {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (y yHat : ι → κ) :
    ((incorrectSamples y yHat).card : ℝ) =
      (Fintype.card ι : ℝ) * (1 - empiricalAccuracy y yHat) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← sum_one_sub_correctInd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, empiricalAccuracy_def]
  field_simp [hN]

/-- Mean confidence $\bar{c} = \mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i] =
\frac{1}{N} \sum_{i=1}^N \mathrm{conf}_i$. -/
noncomputable def meanConfidence {ι : Type*} [Fintype ι] (conf : ι → ℝ) : ℝ :=
  (∑ i : ι, conf i) / (Fintype.card ι : ℝ)

lemma meanConfidence_def {ι : Type*} [Fintype ι] (conf : ι → ℝ) :
    meanConfidence conf = (∑ i : ι, conf i) / (Fintype.card ι : ℝ) := by
  rfl

lemma meanConfidence_eq_integral {ι : Type*} [Fintype ι] (conf : ι → ℝ) :
    meanConfidence conf = ∫ i, conf i ∂empiricalSampleMeasure ι :=
  (integral_empiricalSampleMeasure conf).symm

lemma card_mul_meanConfidence {ι : Type*} [Fintype ι] [Nonempty ι] (conf : ι → ℝ) :
    (Fintype.card ι : ℝ) * meanConfidence conf = ∑ i : ι, conf i := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanConfidence_def, mul_div_cancel₀ _ hN]

/-- Empirical conditional mean confidence on misclassified samples,
$\mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i \mid \hat{y}_i \neq y_i] =
\frac{\sum_{i=1}^N \mathrm{conf}_i \mathbf{1}[\hat{y}_i \neq y_i]}
{\sum_{i=1}^N \mathbf{1}[\hat{y}_i \neq y_i]}$. -/
noncomputable def meanIncorrectConfidence {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) : ℝ :=
  (∑ i : ι, conf i * (1 - correctInd y yHat i)) / (∑ i : ι, (1 - correctInd y yHat i))

lemma meanIncorrectConfidence_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) :
    meanIncorrectConfidence y yHat conf =
      (∑ i : ι, conf i * (1 - correctInd y yHat i)) / (∑ i : ι, (1 - correctInd y yHat i)) := by
  rfl

lemma meanIncorrectConfidence_eq_sum_incorrect {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) :
    meanIncorrectConfidence y yHat conf =
      (∑ i ∈ incorrectSamples y yHat, conf i) / ((incorrectSamples y yHat).card : ℝ) := by
  rw [meanIncorrectConfidence_def, sum_one_sub_correctInd]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (incorrectSamples y yHat))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : yHat i ≠ y i := mem_incorrectSamples.mp hi
    simp [hne]
  · intro i _ hi
    have heq : yHat i = y i := not_not.mp (mt mem_incorrectSamples.mpr hi)
    simp [heq]

end EmpiricalBasics

/-! ### Definition 1: Multi-Class Classification with Confidence Assignment -/

section ConfidenceAssignment

/-- Multi-class condition $K \ge 2$ on a finite class label type `κ`. -/
def IsMultiClass (κ : Type*) [Fintype κ] : Prop :=
  2 ≤ Fintype.card κ

@[simp]
lemma isMultiClass_iff (κ : Type*) [Fintype κ] :
    IsMultiClass κ ↔ 2 ≤ Fintype.card κ := by
  rfl

/-- Confidence assignment condition $\mathrm{conf}_i \in [0, 1]$ for all samples $i$. -/
def IsConfidenceAssignment {ι : Type*} (conf : ι → ℝ) : Prop :=
  ∀ i : ι, conf i ∈ Set.Icc (0 : ℝ) 1

@[simp]
lemma isConfidenceAssignment_iff {ι : Type*} (conf : ι → ℝ) :
    IsConfidenceAssignment conf ↔ ∀ i : ι, conf i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Strict confidence assignment condition $\mathrm{conf}_i \in [0, 1)$ for all samples $i$,
ensuring $1 - \mathrm{conf}_i > 0$ in the Calibrated Size Ratio and its standard deviation. -/
def IsStrictConfidenceAssignment {ι : Type*} (conf : ι → ℝ) : Prop :=
  ∀ i : ι, conf i ∈ Set.Ico (0 : ℝ) 1

@[simp]
lemma isStrictConfidenceAssignment_iff {ι : Type*} (conf : ι → ℝ) :
    IsStrictConfidenceAssignment conf ↔ ∀ i : ι, conf i ∈ Set.Ico (0 : ℝ) 1 := by
  rfl

lemma IsStrictConfidenceAssignment.isConfidenceAssignment {ι : Type*} {conf : ι → ℝ}
    (h : IsStrictConfidenceAssignment conf) : IsConfidenceAssignment conf :=
  fun i ↦ Set.Ico_subset_Icc_self (h i)

/-- Per-class confidence assignment condition $\mathrm{conf}_i^{(k)} \in [0, 1]$ for all samples
$i$ and classes $k$. -/
def IsPerClassConfidenceAssignment {ι κ : Type*} (classConf : ι → κ → ℝ) : Prop :=
  ∀ (i : ι) (k : κ), classConf i k ∈ Set.Icc (0 : ℝ) 1

@[simp]
lemma isPerClassConfidenceAssignment_iff {ι κ : Type*} (classConf : ι → κ → ℝ) :
    IsPerClassConfidenceAssignment classConf ↔
      ∀ (i : ι) (k : κ), classConf i k ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Predicted-class confidence $\mathrm{conf}_i^{(\hat{y}_i)}$ extracted from per-class confidence
scores `classConf` and predicted labels `yHat`. -/
def predictedConfidence {ι κ : Type*} (yHat : ι → κ) (classConf : ι → κ → ℝ) (i : ι) : ℝ :=
  classConf i (yHat i)

lemma predictedConfidence_def {ι κ : Type*} (yHat : ι → κ) (classConf : ι → κ → ℝ) :
    predictedConfidence yHat classConf = fun i ↦ classConf i (yHat i) := by
  rfl

@[simp]
lemma predictedConfidence_apply {ι κ : Type*} (yHat : ι → κ) (classConf : ι → κ → ℝ) (i : ι) :
    predictedConfidence yHat classConf i = classConf i (yHat i) := by
  rfl

lemma IsPerClassConfidenceAssignment.predictedConfidence {ι κ : Type*} {yHat : ι → κ}
    {classConf : ι → κ → ℝ} (h : IsPerClassConfidenceAssignment classConf) :
    IsConfidenceAssignment (predictedConfidence yHat classConf) := by
  intro i
  rw [predictedConfidence_apply]
  exact h i (yHat i)

/-- Independent multi-class sample with confidence assignment on a probability space $(\Omega, P)$:
each observation $(X_i, Y_i, \hat{Y}_i, \mathrm{Conf}_i)$ is mutually independent across samples
$i$ (`ProbabilityTheory.iIndepFun`) with $\mathrm{Conf}_i(\omega) \in [0, 1]$. -/
def IsIndepConfidenceSample {Ω ι X κ : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace κ] (P : Measure Ω) (x : ι → Ω → X) (Y YHat : ι → Ω → κ)
    (Conf : ι → Ω → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (fun i ω ↦ (x i ω, Y i ω, YHat i ω, Conf i ω)) P ∧
    ∀ (i : ι) (ω : Ω), Conf i ω ∈ Set.Icc (0 : ℝ) 1

@[simp]
lemma isIndepConfidenceSample_iff {Ω ι X κ : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace κ] (P : Measure Ω) (x : ι → Ω → X) (Y YHat : ι → Ω → κ)
    (Conf : ι → Ω → ℝ) :
    IsIndepConfidenceSample P x Y YHat Conf ↔
      ProbabilityTheory.iIndepFun (fun i ω ↦ (x i ω, Y i ω, YHat i ω, Conf i ω)) P ∧
        ∀ (i : ι) (ω : Ω), Conf i ω ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

end ConfidenceAssignment

/-! ### Definition 2: Calibrated Size Ratio and Overconfidence Risk -/

section CalibratedSizeRatio

/-- Calibrated Size Ratio
$\mathrm{CSR} = \frac{1}{N} \sum_{i=1}^N
\frac{1 - \mathbf{1}[\hat{y}_i = y_i]}{1 - \mathrm{conf}_i}$. -/
noncomputable def calibratedSizeRatio {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) : ℝ :=
  (∑ i : ι, (1 - correctInd y yHat i) / (1 - conf i)) / (Fintype.card ι : ℝ)

lemma calibratedSizeRatio_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) :
    calibratedSizeRatio y yHat conf =
      (∑ i : ι, (1 - correctInd y yHat i) / (1 - conf i)) / (Fintype.card ι : ℝ) := by
  rfl

/-- Empirical-expectation form of `calibratedSizeRatio`:
$\mathrm{CSR} = \mathbb{E}_{\mathcal{D}}\!\left[
\frac{1 - \mathbf{1}[\hat{y}_i = y_i]}{1 - \mathrm{conf}_i}\right]$. -/
lemma calibratedSizeRatio_eq_integral {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) :
    calibratedSizeRatio y yHat conf =
      ∫ i, (1 - correctInd y yHat i) / (1 - conf i) ∂empiricalSampleMeasure ι :=
  (integral_empiricalSampleMeasure fun i ↦ (1 - correctInd y yHat i) / (1 - conf i)).symm

/-- Incorrect-prediction sum form of `calibratedSizeRatio`:
$\mathrm{CSR} = \frac{1}{N} \sum_{i : \hat{y}_i \neq y_i} \frac{1}{1 - \mathrm{conf}_i}$. -/
lemma calibratedSizeRatio_eq_sum_incorrect {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) :
    calibratedSizeRatio y yHat conf =
      (∑ i ∈ incorrectSamples y yHat, 1 / (1 - conf i)) / (Fintype.card ι : ℝ) := by
  rw [calibratedSizeRatio_def]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (incorrectSamples y yHat))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : yHat i ≠ y i := mem_incorrectSamples.mp hi
    simp [hne]
  · intro i _ hi
    have heq : yHat i = y i := not_not.mp (mt mem_incorrectSamples.mpr hi)
    simp [heq]

lemma calibratedSizeRatio_nonneg {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) {conf : ι → ℝ}
    (hconf : ∀ i, conf i < 1) :
    0 ≤ calibratedSizeRatio y yHat conf := by
  rw [calibratedSizeRatio_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
  exact div_nonneg (one_sub_correctInd_nonneg y yHat i) (sub_nonneg.mpr (hconf i).le)

/-- Empirical standard-deviation estimator of CSR under the null hypothesis of limitwise
calibration, $\hat{\sigma}_{\mathrm{CSR}} =
\sqrt{\frac{1}{N^2} \sum_{i=1}^N \frac{\mathrm{conf}_i}{1 - \mathrm{conf}_i}}$. -/
noncomputable def csrEmpiricalStdDev {ι : Type*} [Fintype ι] (conf : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i : ι, conf i / (1 - conf i)) / ((Fintype.card ι : ℝ) ^ 2))

lemma csrEmpiricalStdDev_def {ι : Type*} [Fintype ι] (conf : ι → ℝ) :
    csrEmpiricalStdDev conf =
      Real.sqrt ((∑ i : ι, conf i / (1 - conf i)) / ((Fintype.card ι : ℝ) ^ 2)) := by
  rfl

/-- Standardized CSR $z$-score $z = (\mathrm{CSR} - 1) / \sigma_{\mathrm{CSR}}$. -/
noncomputable def csrZScore {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ)
    (σ : ℝ) : ℝ :=
  (calibratedSizeRatio y yHat conf - 1) / σ

lemma csrZScore_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (σ : ℝ) :
    csrZScore y yHat conf σ = (calibratedSizeRatio y yHat conf - 1) / σ := by
  rfl

/-- Gaussian risk probability $P_{\mathrm{risk}} = \Phi(z)$, where $\Phi$ is the cumulative
distribution function of the standard normal measure `gaussianReal 0 1`. -/
noncomputable def overconfidenceRiskProb (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

lemma overconfidenceRiskProb_def (z : ℝ) :
    overconfidenceRiskProb z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  rfl

lemma overconfidenceRiskProb_mono : Monotone overconfidenceRiskProb :=
  (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)).mono

end CalibratedSizeRatio

/-! ### Definition 3 & Definition 6: Limitwise and Pointwise Calibration -/

section CalibrationRegimes

/-- Single-sample correctness random variable
$\omega \mapsto \mathbf{1}[\hat{Y}_i(\omega) = Y_i(\omega)]$. -/
noncomputable def correctSampleRV {Ω κ : Type*} (y yHat : Ω → κ) (ω : Ω) : ℝ :=
  {ω' : Ω | yHat ω' = y ω'}.indicator 1 ω

lemma correctSampleRV_def {Ω κ : Type*} (y yHat : Ω → κ) :
    correctSampleRV y yHat = {ω' : Ω | yHat ω' = y ω'}.indicator 1 := by
  rfl

@[simp]
lemma correctSampleRV_apply_eq_correctInd {Ω ι κ : Type*} (Y YHat : ι → Ω → κ) (i : ι) (ω : Ω) :
    correctSampleRV (Y i) (YHat i) ω = correctInd (fun j ↦ Y j ω) (fun j ↦ YHat j ω) i := by
  by_cases h : YHat i ω = Y i ω <;> simp [correctSampleRV, correctInd, h]

/-- Single-sample CSR random variable
$Z_i(\omega) =
\frac{1 - \mathbf{1}[\hat{Y}_i(\omega) = Y_i(\omega)]}{1 - \mathrm{Conf}_i(\omega)}$. -/
noncomputable def csrTermRV {Ω κ : Type*} (y yHat : Ω → κ) (conf : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 - correctSampleRV y yHat ω) / (1 - conf ω)

lemma csrTermRV_def {Ω κ : Type*} (y yHat : Ω → κ) (conf : Ω → ℝ) :
    csrTermRV y yHat conf = fun ω ↦ (1 - correctSampleRV y yHat ω) / (1 - conf ω) := by
  rfl

/-- Random sample CSR $\mathrm{CSR}(\omega) = \frac{1}{N} \sum_{i \in \iota} Z_i(\omega)$ across a
finite index set `ι`. -/
noncomputable def csrSampleRV {Ω ι κ : Type*} [Fintype ι] (Y YHat : ι → Ω → κ)
    (Conf : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  calibratedSizeRatio (fun i ↦ Y i ω) (fun i ↦ YHat i ω) (fun i ↦ Conf i ω)

lemma csrSampleRV_def {Ω ι κ : Type*} [Fintype ι] (Y YHat : ι → Ω → κ) (Conf : ι → Ω → ℝ)
    (ω : Ω) :
    csrSampleRV Y YHat Conf ω =
      calibratedSizeRatio (fun i ↦ Y i ω) (fun i ↦ YHat i ω) (fun i ↦ Conf i ω) := by
  rfl

lemma csrSampleRV_eq_sum_csrTermRV {Ω ι κ : Type*} [Fintype ι] (Y YHat : ι → Ω → κ)
    (Conf : ι → Ω → ℝ) (ω : Ω) :
    csrSampleRV Y YHat Conf ω =
      (∑ i : ι, csrTermRV (Y i) (YHat i) (Conf i) ω) / (Fintype.card ι : ℝ) := by
  simp [csrSampleRV, calibratedSizeRatio, csrTermRV]

/-- Perfect limitwise calibration with respect to a limit probability measure $P$:
observations $\{(\hat{Y}_i, Y_i, \mathrm{Conf}_i)\}_{i \in \iota}$ are mutually independent and
identically distributed draws under $P$ with $\mathrm{Conf}_i(\omega) \in [0, 1]$ and
$\mathbb{E}_P[\mathbf{1}[\hat{Y}_i = Y_i] \mid \mathrm{Conf}_i] = \mathrm{Conf}_i$ almost
surely. -/
structure IsPerfectlyLimitwiseCalibrated {Ω ι κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace κ] (P : Measure Ω) (Y YHat : ι → Ω → κ) (Conf : ι → Ω → ℝ) : Prop where
  /-- $P$ is a probability measure on $\Omega$. -/
  isProb : IsProbabilityMeasure P
  /-- Each label variable $Y_i$ is measurable. -/
  measurable_y : ∀ i, Measurable (Y i)
  /-- Each predicted label variable $\hat{Y}_i$ is measurable. -/
  measurable_yHat : ∀ i, Measurable (YHat i)
  /-- Each confidence variable $\mathrm{Conf}_i$ is measurable. -/
  measurable_conf : ∀ i, Measurable (Conf i)
  /-- Confidence scores take values in $[0, 1]$. -/
  conf_mem_Icc : ∀ i ω, Conf i ω ∈ Set.Icc (0 : ℝ) 1
  /-- Observations $(\hat{Y}_i, Y_i, \mathrm{Conf}_i)$ are mutually independent across $i$. -/
  indep : ProbabilityTheory.iIndepFun (fun i ω ↦ (YHat i ω, Y i ω, Conf i ω)) P
  /-- Observations $(\hat{Y}_i, Y_i, \mathrm{Conf}_i)$ are identically distributed across $i$. -/
  ident : ∀ i j, ProbabilityTheory.IdentDistrib (fun ω ↦ (YHat i ω, Y i ω, Conf i ω))
    (fun ω ↦ (YHat j ω, Y j ω, Conf j ω)) P P
  /-- Conditional calibration $\mathbb{E}_P[\mathbf{1}[\hat{Y}_i = Y_i] \mid \mathrm{Conf}_i] =
  \mathrm{Conf}_i$ almost surely under $P$. -/
  condExp_correct : ∀ i,
    P[correctSampleRV (Y i) (YHat i) | MeasurableSpace.comap (Conf i) inferInstance] =ᵐ[P] Conf i

/-- Sample fiber $\{i \in \mathcal{D} : \mathrm{conf}_i = c\}$ of predictions assigned exact
confidence value `c`. -/
noncomputable def confFiber {ι : Type*} [Fintype ι] (conf : ι → ℝ) (c : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ conf i = c

@[simp]
lemma mem_confFiber {ι : Type*} [Fintype ι] {conf : ι → ℝ} {c : ℝ} {i : ι} :
    i ∈ confFiber conf c ↔ conf i = c := by
  classical
  simp [confFiber]

/-- Empirical conditional probability of correctness at confidence level `c`:
$P_{\mathcal{D}}(\hat{y}_i = y_i \mid \mathrm{conf}_i = c) =
\frac{\sum_{i : \mathrm{conf}_i = c} \mathbf{1}[\hat{y}_i = y_i]}
{|\{i : \mathrm{conf}_i = c\}|}$. -/
noncomputable def empiricalCondProbCorrect {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) (c : ℝ) : ℝ :=
  (∑ i ∈ confFiber conf c, correctInd y yHat i) / ((confFiber conf c).card : ℝ)

lemma empiricalCondProbCorrect_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ)
    (c : ℝ) :
    empiricalCondProbCorrect y yHat conf c =
      (∑ i ∈ confFiber conf c, correctInd y yHat i) / ((confFiber conf c).card : ℝ) := by
  rfl

/-- Perfect pointwise calibration on a finite dataset $\mathcal{D}$: $\mathrm{conf}_i \in [0, 1]$
for all $i$, and for every confidence value $c \in [0, 1]$ attained by at least one sample in
$\mathcal{D}$, the fraction of correct predictions among samples with $\mathrm{conf}_i = c$ is
exactly $c$. -/
def IsPerfectlyPointwiseCalibrated {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) : Prop :=
  IsConfidenceAssignment conf ∧
    ∀ c ∈ Set.Icc (0 : ℝ) 1, (confFiber conf c).Nonempty →
      empiricalCondProbCorrect y yHat conf c = c

@[simp]
lemma isPerfectlyPointwiseCalibrated_iff {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) :
    IsPerfectlyPointwiseCalibrated y yHat conf ↔
      IsConfidenceAssignment conf ∧
        ∀ c ∈ Set.Icc (0 : ℝ) 1, (confFiber conf c).Nonempty →
          empiricalCondProbCorrect y yHat conf c = c := by
  rfl

/-- Fiber-sum characterization of `IsPerfectlyPointwiseCalibrated`: on every confidence fiber
`confFiber conf c` ($c \in \mathbb{R}$), the number of correct predictions equals
$c \cdot |\{i : \mathrm{conf}_i = c\}|$. -/
lemma isPerfectlyPointwiseCalibrated_iff_fiber_sum {ι κ : Type*} [Fintype ι] (y yHat : ι → κ)
    (conf : ι → ℝ) :
    IsPerfectlyPointwiseCalibrated y yHat conf ↔
      IsConfidenceAssignment conf ∧
        ∀ c : ℝ, ∑ i ∈ confFiber conf c, correctInd y yHat i =
          c * ((confFiber conf c).card : ℝ) := by
  refine ⟨fun ⟨hconf, hcal⟩ ↦ ⟨hconf, fun c ↦ ?_⟩, fun ⟨hconf, hsum⟩ ↦ ⟨hconf, fun c _ hne ↦ ?_⟩⟩
  · by_cases hne : (confFiber conf c).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hc_eq : conf i₀ = c := mem_confFiber.mp hi₀
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := hc_eq ▸ hconf i₀
      have hcard_ne : ((confFiber conf c).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀⟩).ne'
      have hdiv := hcal c hc_mem ⟨i₀, hi₀⟩
      rw [empiricalCondProbCorrect_def, div_eq_iff hcard_ne] at hdiv
      exact hdiv
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · have hcard_ne : ((confFiber conf c).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [empiricalCondProbCorrect_def, hsum c, mul_div_cancel_right₀ c hcard_ne]

end CalibrationRegimes

/-! ### Definition 4 & Definition 5: Confidence-Weighted Accuracy and Confusion Matrix -/

section ConfidenceWeighted

/-- Confidence-Weighted Accuracy
$\mathrm{cwA} = \frac{\sum_{i=1}^N \mathrm{conf}_i \cdot \mathbf{1}[\hat{y}_i = y_i]}
{\sum_{i=1}^N \mathrm{conf}_i}$. -/
noncomputable def cwA {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) : ℝ :=
  (∑ i : ι, conf i * correctInd y yHat i) / (∑ i : ι, conf i)

lemma cwA_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) :
    cwA y yHat conf = (∑ i : ι, conf i * correctInd y yHat i) / (∑ i : ι, conf i) := by
  rfl

/-- Empirical-expectation ratio form of `cwA`:
$\mathrm{cwA} = \frac{\mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i \cdot \mathbf{1}[\hat{y}_i = y_i]]}
{\mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i]}$. -/
lemma cwA_eq_ratio_integral {ι κ : Type*} [Fintype ι] [Nonempty ι] (y yHat : ι → κ)
    (conf : ι → ℝ) :
    cwA y yHat conf =
      (∫ i, conf i * correctInd y yHat i ∂empiricalSampleMeasure ι) /
        (∫ i, conf i ∂empiricalSampleMeasure ι) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_empiricalSampleMeasure, integral_empiricalSampleMeasure, cwA_def,
    div_div_div_cancel_right₀ hN]

lemma cwA_nonneg {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) {conf : ι → ℝ}
    (hconf : ∀ i, 0 ≤ conf i) :
    0 ≤ cwA y yHat conf := by
  rw [cwA_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hconf i) (correctInd_nonneg y yHat i))
    (Finset.sum_nonneg fun i _ ↦ hconf i)

lemma cwA_le_one {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) {conf : ι → ℝ}
    (hconf : ∀ i, 0 ≤ conf i) :
    cwA y yHat conf ≤ 1 := by
  rw [cwA_def]
  by_cases hsum : ∑ i : ι, conf i = 0
  · rw [hsum, div_zero]; norm_num
  · have hpos : 0 < ∑ i : ι, conf i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hconf i) (Ne.symm hsum)
    rw [div_le_one hpos]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [hconf i, correctInd_le_one y yHat i]

/-- Class-$k$ confidence-weighted true positives
$\mathrm{cwTP}^{(k)} = \sum_{i=1}^N \mathrm{conf}_i \cdot \mathbf{1}[\hat{y}_i = y_i] \cdot
\mathbf{1}[y_i = k]$. -/
noncomputable def cwTP {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  ∑ i : ι, conf i * correctInd y yHat i * ({j : ι | y j = k}.indicator 1 i)

lemma cwTP_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwTP y yHat conf k =
      ∑ i : ι, conf i * correctInd y yHat i * ({j : ι | y j = k}.indicator 1 i) := by
  rfl

/-- Class-$k$ confidence-weighted false negatives
$\mathrm{cwFN}^{(k)} = \sum_{i=1}^N \mathrm{conf}_i \cdot \mathbf{1}[\hat{y}_i \neq y_i] \cdot
\mathbf{1}[y_i = k]$. -/
noncomputable def cwFN {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  ∑ i : ι, conf i * (1 - correctInd y yHat i) * ({j : ι | y j = k}.indicator 1 i)

lemma cwFN_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwFN y yHat conf k =
      ∑ i : ι, conf i * (1 - correctInd y yHat i) * ({j : ι | y j = k}.indicator 1 i) := by
  rfl

/-- Class-$k$ confidence-weighted false positives
$\mathrm{cwFP}^{(k)} = \sum_{i=1}^N \mathrm{conf}_i \cdot \mathbf{1}[\hat{y}_i \neq y_i] \cdot
\mathbf{1}[\hat{y}_i = k]$. -/
noncomputable def cwFP {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  ∑ i : ι, conf i * (1 - correctInd y yHat i) * ({j : ι | yHat j = k}.indicator 1 i)

lemma cwFP_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwFP y yHat conf k =
      ∑ i : ι, conf i * (1 - correctInd y yHat i) * ({j : ι | yHat j = k}.indicator 1 i) := by
  rfl

/-- Class-$k$ confidence-weighted true negatives
$\mathrm{cwTN}^{(k)} = \sum_{i=1}^N \mathrm{conf}_i \cdot \mathbf{1}[\hat{y}_i \neq k] \cdot
\mathbf{1}[y_i \neq k]$. -/
noncomputable def cwTN {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  ∑ i : ι, conf i * ({j : ι | yHat j ≠ k}.indicator 1 i) * ({j : ι | y j ≠ k}.indicator 1 i)

lemma cwTN_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwTN y yHat conf k =
      ∑ i : ι, conf i * ({j : ι | yHat j ≠ k}.indicator 1 i) *
        ({j : ι | y j ≠ k}.indicator 1 i) := by
  rfl

/-- Class-$k$ confidence-weighted positives
$\mathrm{cwP}^{(k)} = \sum_{i=1}^N \mathrm{conf}_i \cdot \mathbf{1}[y_i = k]$. -/
noncomputable def cwP {ι κ : Type*} [Fintype ι] (y : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  ∑ i : ι, conf i * ({j : ι | y j = k}.indicator 1 i)

lemma cwP_def {ι κ : Type*} [Fintype ι] (y : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwP y conf k = ∑ i : ι, conf i * ({j : ι | y j = k}.indicator 1 i) := by
  rfl

/-- Class-$k$ confidence-weighted negatives
$\mathrm{cwN}^{(k)} = \sum_{i=1}^N \mathrm{conf}_i \cdot \mathbf{1}[y_i \neq k]$. -/
noncomputable def cwN {ι κ : Type*} [Fintype ι] (y : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  ∑ i : ι, conf i * ({j : ι | y j ≠ k}.indicator 1 i)

lemma cwN_def {ι κ : Type*} [Fintype ι] (y : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwN y conf k = ∑ i : ι, conf i * ({j : ι | y j ≠ k}.indicator 1 i) := by
  rfl

/-- Per-class confidence-weighted one-vs-rest accuracy $\mathrm{cwAcc}^{(k)}$, defined via the
canonical `Statistics.binaryAccuracy` carrier on $(\mathrm{cwTP}^{(k)}, \mathrm{cwTN}^{(k)},
\mathrm{cwFP}^{(k)}, \mathrm{cwFN}^{(k)})$. -/
noncomputable def cwAcc {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  Statistics.binaryAccuracy (cwTP y yHat conf k) (cwTN y yHat conf k)
    (cwFP y yHat conf k) (cwFN y yHat conf k)

lemma cwAcc_def {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwAcc y yHat conf k =
      Statistics.binaryAccuracy (cwTP y yHat conf k) (cwTN y yHat conf k)
        (cwFP y yHat conf k) (cwFN y yHat conf k) := by
  rfl

end ConfidenceWeighted

end Papers.arxiv_2605_01796
