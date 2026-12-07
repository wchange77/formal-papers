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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2605_01796.Defs
import Mathlib.Analysis.Convex.Jensen

/-!
# Pointwise Calibration, Convexity Bounds, and Calibrated Size Ratio Inequalities

Pointwise calibration identities, sharpness witnesses, and Jensen-inequality lower bounds for the
Calibrated Size Ratio (`arXiv:2605.01796v1`):

- Conditional fiber decomposition of `calibratedSizeRatio` over the attained confidence values in a
  finite dataset, and exact identity $\mathrm{CSR} = 1$ under perfect pointwise calibration when all
  confidences satisfy $\mathrm{conf}_i < 1$.
- Sharpness of the hypothesis $\mathrm{conf}_i < 1$: the oracle assignment
  $\mathrm{conf}_i = \mathbf{1}[\hat{y}_i = y_i]$ is perfectly pointwise calibrated on every finite
  dataset, yet has $\mathrm{CSR} = 1 - \bar{p} < 1$ whenever at least one prediction is correct.
- Single high-confidence error bound showing that a single misclassified sample with
  $N(1 - \mathrm{conf}_{i_0}) < 1$ forces $\mathrm{CSR} > 1$.
- Strict convexity of $x \mapsto \frac{1}{1 - x}$ on $[0, 1)$, Jensen's lower bound
  $\mathrm{CSR} \ge \frac{1 - \bar{p}}{1 - \mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i \mid
  \hat{y}_i \neq y_i]}$, its overconfidence corollary ($\mathrm{CSR} > 1$ when mean incorrect
  confidence exceeds empirical accuracy), and the converse upper bound
  $\mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i \mid \hat{y}_i \neq y_i] \le \bar{p}$ whenever
  $\mathrm{CSR} = 1$.

## Main declarations

- `Papers.arxiv_2605_01796.calibratedSizeRatio_eq_sum_confFiber`
- `Papers.arxiv_2605_01796.calibratedSizeRatio_eq_one_of_perfectPointwiseCalibration`,
  `Papers.arxiv_2605_01796.calibratedSizeRatio_eq_one_of_strictConfidence`
- `Papers.arxiv_2605_01796.isPerfectlyPointwiseCalibrated_correctInd`,
  `Papers.arxiv_2605_01796.oracle_calibratedSizeRatio_eq_one_sub_acc`,
  `Papers.arxiv_2605_01796.oracle_calibratedSizeRatio_lt_one`
- `Papers.arxiv_2605_01796.one_lt_calibratedSizeRatio_of_single_incorrect`
- `Papers.arxiv_2605_01796.strictConvexOn_inv_one_sub`,
  `Papers.arxiv_2605_01796.convexOn_inv_one_sub`,
  `Papers.arxiv_2605_01796.meanIncorrectConfidence_mem_Ico`
- `Papers.arxiv_2605_01796.calibratedSizeRatio_ge_one_sub_acc_div_one_sub_meanIncorrect`,
  `Papers.arxiv_2605_01796.one_lt_calibratedSizeRatio_of_acc_lt_meanIncorrect`
- `Papers.arxiv_2605_01796.exists_incorrect_of_calibratedSizeRatio_pos`,
  `Papers.arxiv_2605_01796.meanIncorrectConfidence_le_empiricalAccuracy_of_csr_eq_one`

## Source correspondence

- `BeyondECE.tex`, Equation `\label{eq:CSR_conditional}` (lines 185--192) and single-error /
  overconfidence bounds (lines 194--198)
- `BeyondECE.tex`, Proposition `\label{theorem:PerfectCal_is_CSR_one}` (lines 570--580)
- `BeyondECE.tex`, Oracle boundary discussion for $\mathrm{conf}_i = 1$ (lines 564--567, 628--629)
- `BeyondECE.tex`, Proposition `\label{proposition:jensen_CSR}` (lines 682--712)
- `BeyondECE.tex`, Proposition
  `\label{proposition:_average_of_confidences for_incorrect_under_CSR_one}` (lines 719--729)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01796

/-! ### Conditional fiber decomposition and perfect pointwise calibration -/

section PointwiseCalibration

private lemma univ_filter_conf_eq_confFiber {ι : Type*} [Fintype ι] (conf : ι → ℝ) (c : ℝ) :
    (Finset.univ.filter fun i : ι ↦ conf i = c) = confFiber conf c := by
  ext i
  simp

private lemma sum_card_confFiber {ι : Type*} [Fintype ι] (conf : ι → ℝ) :
    ∑ c ∈ Finset.univ.image conf, ((confFiber conf c).card : ℝ) = (Fintype.card ι : ℝ) := by
  have hnat : ∑ c ∈ Finset.univ.image conf, (confFiber conf c).card = Fintype.card ι := by
    simp_rw [← univ_filter_conf_eq_confFiber]
    rw [← Finset.card_eq_sum_card_image conf Finset.univ, Finset.card_univ]
  exact_mod_cast hnat

/-- Conditional decomposition of `calibratedSizeRatio` over the confidence fibers of a nonempty
finite dataset:
$\mathrm{CSR} = \sum_{c \in \mathrm{conf}(\mathcal{D})}
\frac{|\{i : \mathrm{conf}_i = c\}|}{N} \cdot
\frac{1 - P_{\mathcal{D}}(\hat{y}_i = y_i \mid \mathrm{conf}_i = c)}{1 - c}$. -/
theorem calibratedSizeRatio_eq_sum_confFiber {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (y yHat : ι → κ) (conf : ι → ℝ) :
    calibratedSizeRatio y yHat conf =
      ∑ c ∈ Finset.univ.image conf,
        (((confFiber conf c).card : ℝ) / (Fintype.card ι : ℝ)) *
          ((1 - empiricalCondProbCorrect y yHat conf c) / (1 - c)) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [calibratedSizeRatio_def]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ Finset.mem_image_of_mem conf (Finset.mem_univ i))
    (fun i ↦ (1 - correctInd y yHat i) / (1 - conf i))
  rw [← hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [univ_filter_conf_eq_confFiber]
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hc
  have hi₀ : i₀ ∈ confFiber conf (conf i₀) := mem_confFiber.mpr rfl
  have hk : ((confFiber conf (conf i₀)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩).ne'
  have hsum_eq :
      ∑ i ∈ confFiber conf (conf i₀), (1 - correctInd y yHat i) / (1 - conf i) =
        (((confFiber conf (conf i₀)).card : ℝ) -
          ∑ i ∈ confFiber conf (conf i₀), correctInd y yHat i) / (1 - conf i₀) := by
    calc
      ∑ i ∈ confFiber conf (conf i₀), (1 - correctInd y yHat i) / (1 - conf i) =
          ∑ i ∈ confFiber conf (conf i₀), (1 - correctInd y yHat i) / (1 - conf i₀) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [mem_confFiber.mp hi]
      _ = (∑ i ∈ confFiber conf (conf i₀), (1 - correctInd y yHat i)) / (1 - conf i₀) :=
        (Finset.sum_div _ _ _).symm
      _ = (((confFiber conf (conf i₀)).card : ℝ) -
            ∑ i ∈ confFiber conf (conf i₀), correctInd y yHat i) / (1 - conf i₀) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq, empiricalCondProbCorrect_def]
  by_cases hD : 1 - conf i₀ = 0
  · rw [hD]
    simp
  · field_simp [hN, hk, hD]

/-- Under perfect pointwise calibration on a nonempty finite dataset with $\mathrm{conf}_i < 1$ for
every sample $i$, the Calibrated Size Ratio equals $1$. -/
theorem calibratedSizeRatio_eq_one_of_perfectPointwiseCalibration {ι κ : Type*} [Fintype ι]
    [Nonempty ι] {y yHat : ι → κ} {conf : ι → ℝ}
    (hcal : IsPerfectlyPointwiseCalibrated y yHat conf) (hconf : ∀ i, conf i < 1) :
    calibratedSizeRatio y yHat conf = 1 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨hIcc, hcond⟩ := (isPerfectlyPointwiseCalibrated_iff y yHat conf).mp hcal
  rw [calibratedSizeRatio_eq_sum_confFiber]
  have hterms :
      ∑ c ∈ Finset.univ.image conf,
        (((confFiber conf c).card : ℝ) / (Fintype.card ι : ℝ)) *
          ((1 - empiricalCondProbCorrect y yHat conf c) / (1 - c)) =
        ∑ c ∈ Finset.univ.image conf, ((confFiber conf c).card : ℝ) / (Fintype.card ι : ℝ) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hc
    have hi₀ : i₀ ∈ confFiber conf (conf i₀) := mem_confFiber.mpr rfl
    have hc_mem : conf i₀ ∈ Set.Icc (0 : ℝ) 1 := (isConfidenceAssignment_iff conf).mp hIcc i₀
    have heq : empiricalCondProbCorrect y yHat conf (conf i₀) = conf i₀ :=
      hcond (conf i₀) hc_mem ⟨i₀, hi₀⟩
    have hne : 1 - conf i₀ ≠ 0 := sub_ne_zero.mpr (hconf i₀).ne'
    rw [heq, div_self hne, mul_one]
  rw [hterms, ← Finset.sum_div, sum_card_confFiber, div_self hN]

/-- Under a strict confidence assignment ($\mathrm{conf}_i \in [0, 1)$ for all $i$) that is
perfectly pointwise calibrated on a nonempty finite dataset, `calibratedSizeRatio` equals $1$. -/
theorem calibratedSizeRatio_eq_one_of_strictConfidence {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {y yHat : ι → κ} {conf : ι → ℝ} (hstrict : IsStrictConfidenceAssignment conf)
    (hcal : IsPerfectlyPointwiseCalibrated y yHat conf) :
    calibratedSizeRatio y yHat conf = 1 :=
  calibratedSizeRatio_eq_one_of_perfectPointwiseCalibration hcal
    fun i ↦ ((isStrictConfidenceAssignment_iff conf).mp hstrict i).2

/-- The oracle confidence assignment $\mathrm{conf}_i = \mathbf{1}[\hat{y}_i = y_i] \in \{0, 1\}$
is perfectly pointwise calibrated on any finite dataset. -/
theorem isPerfectlyPointwiseCalibrated_correctInd {ι κ : Type*} [Fintype ι] (y yHat : ι → κ) :
    IsPerfectlyPointwiseCalibrated y yHat (correctInd y yHat) := by
  rw [isPerfectlyPointwiseCalibrated_iff_fiber_sum]
  refine ⟨(isConfidenceAssignment_iff _).mpr fun i ↦
    ⟨correctInd_nonneg y yHat i, correctInd_le_one y yHat i⟩, fun c ↦ ?_⟩
  have hcongr :
      ∑ i ∈ confFiber (correctInd y yHat) c, correctInd y yHat i =
        ∑ _ ∈ confFiber (correctInd y yHat) c, c := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact mem_confFiber.mp hi
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Sharpness of the condition $\mathrm{conf}_i < 1$: for the perfectly pointwise calibrated oracle
assignment $\mathrm{conf}_i = \mathbf{1}[\hat{y}_i = y_i]$, every misclassified sample has
$\mathrm{conf}_i = 0$ ($1 - \mathrm{conf}_i = 1$) while correct samples have numerator $0$, yielding
$\mathrm{CSR} = 1 - \bar{p}$. -/
theorem oracle_calibratedSizeRatio_eq_one_sub_acc {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (y yHat : ι → κ) :
    calibratedSizeRatio y yHat (correctInd y yHat) = 1 - empiricalAccuracy y yHat := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [calibratedSizeRatio_eq_sum_incorrect]
  have hsum :
      ∑ i ∈ incorrectSamples y yHat, (1 : ℝ) / (1 - correctInd y yHat i) =
        ((incorrectSamples y yHat).card : ℝ) := by
    have hcongr :
        ∑ i ∈ incorrectSamples y yHat, (1 : ℝ) / (1 - correctInd y yHat i) =
          ∑ _ ∈ incorrectSamples y yHat, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : yHat i ≠ y i := mem_incorrectSamples.mp hi
      simp [hne]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, incorrectSamples_card_eq_card_mul_one_sub_acc, mul_div_cancel_left₀ _ hN]

/-- Whenever at least one sample is correctly classified, the oracle confidence assignment
$\mathrm{conf}_i = \mathbf{1}[\hat{y}_i = y_i]$ satisfies $\mathrm{CSR} < 1$ despite being
perfectly pointwise calibrated. -/
theorem oracle_calibratedSizeRatio_lt_one {ι κ : Type*} [Fintype ι] {y yHat : ι → κ}
    (hcorr : ∃ i : ι, yHat i = y i) :
    calibratedSizeRatio y yHat (correctInd y yHat) < 1 := by
  obtain ⟨i₀, hi₀⟩ := hcorr
  have _ : Nonempty ι := ⟨i₀⟩
  rw [oracle_calibratedSizeRatio_eq_one_sub_acc]
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : (0 : ℝ) < ∑ i : ι, correctInd y yHat i := by
    have hle : correctInd y yHat i₀ ≤ ∑ i : ι, correctInd y yHat i :=
      Finset.single_le_sum (fun j _ ↦ correctInd_nonneg y yHat j) (Finset.mem_univ i₀)
    linarith [correctInd_of_eq hi₀]
  have hacc_pos : 0 < empiricalAccuracy y yHat := by
    rw [empiricalAccuracy_def]
    exact div_pos hsum_pos hN_pos
  linarith

/-- If all confidences satisfy $\mathrm{conf}_j < 1$ and there exists a single misclassified sample
$i_0$ with $N(1 - \mathrm{conf}_{i_0}) < 1$, then $\mathrm{CSR} > 1$. -/
theorem one_lt_calibratedSizeRatio_of_single_incorrect {ι κ : Type*} [Fintype ι]
    {y yHat : ι → κ} {conf : ι → ℝ} (hconf : ∀ j, conf j < 1)
    (h : ∃ i₀ : ι, yHat i₀ ≠ y i₀ ∧ (Fintype.card ι : ℝ) * (1 - conf i₀) < 1) :
    1 < calibratedSizeRatio y yHat conf := by
  obtain ⟨i₀, hne, hlt⟩ := h
  have _ : Nonempty ι := ⟨i₀⟩
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : 0 < 1 - conf i₀ := sub_pos.mpr (hconf i₀)
  have hterm_gt : 1 < (1 / (1 - conf i₀)) / (Fintype.card ι : ℝ) := by
    rw [div_div, one_lt_div (mul_pos hd_pos hN_pos)]
    linarith
  have hle_sum :
      (1 : ℝ) / (1 - conf i₀) ≤ ∑ j ∈ incorrectSamples y yHat, (1 : ℝ) / (1 - conf j) := by
    refine Finset.single_le_sum (f := fun j ↦ (1 : ℝ) / (1 - conf j)) (fun j _ ↦ ?_)
      (mem_incorrectSamples.mpr hne)
    exact div_nonneg zero_le_one (sub_nonneg.mpr (hconf j).le)
  rw [calibratedSizeRatio_eq_sum_incorrect]
  exact hterm_gt.trans_le (div_le_div_of_nonneg_right hle_sum hN_pos.le)

end PointwiseCalibration

/-! ### Convexity of $(1 - x)^{-1}$ and Jensen bounds on Calibrated Size Ratio -/

section JensenBounds

/-- The function $x \mapsto \frac{1}{1 - x}$ is strictly convex on $[0, 1)$. -/
theorem strictConvexOn_inv_one_sub :
    StrictConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun x ↦ 1 / (1 - x)) := by
  refine LinearOrder.strictConvexOn_of_lt (convex_Ico 0 1) ?_
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  have hu : 0 < 1 - x := sub_pos.mpr hx.2
  have hv : 0 < 1 - y := sub_pos.mpr hy.2
  have huv_eq : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination -hab
  rw [← sub_pos, huv_eq]
  have hdiff :
      a * (1 / (1 - x)) + b * (1 / (1 - y)) - 1 / (a * (1 - x) + b * (1 - y)) =
        (a * b * (y - x) ^ 2) / ((1 - x) * (1 - y) * (a * (1 - x) + b * (1 - y))) := by
    have hb_eq : b = 1 - a := by linarith
    field_simp [hu.ne', hv.ne', (by positivity : a * (1 - x) + b * (1 - y) ≠ 0)]
    rw [hb_eq]
    ring
  rw [hdiff]
  have hyx : 0 < y - x := sub_pos.mpr hxy
  positivity

/-- The function $x \mapsto \frac{1}{1 - x}$ is convex on $[0, 1)$. -/
theorem convexOn_inv_one_sub :
    ConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun x ↦ 1 / (1 - x)) :=
  strictConvexOn_inv_one_sub.convexOn

/-- When at least one prediction is incorrect and confidences satisfy $\mathrm{conf}_i \in [0, 1)$
for all $i$, the conditional mean confidence on misclassified samples lies in $[0, 1)$. -/
theorem meanIncorrectConfidence_mem_Ico {ι κ : Type*} [Fintype ι] {y yHat : ι → κ}
    {conf : ι → ℝ} (hinc : ∃ i : ι, yHat i ≠ y i) (hconf : IsStrictConfidenceAssignment conf) :
    meanIncorrectConfidence y yHat conf ∈ Set.Ico (0 : ℝ) 1 := by
  rw [meanIncorrectConfidence_eq_sum_incorrect]
  have hne : (incorrectSamples y yHat).Nonempty := (incorrectSamples_nonempty_iff y yHat).mpr hinc
  have hcard_pos : (0 : ℝ) < ((incorrectSamples y yHat).card : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦
    ((isStrictConfidenceAssignment_iff conf).mp hconf i).1) hcard_pos.le, ?_⟩
  rw [div_lt_one hcard_pos]
  calc
    ∑ i ∈ incorrectSamples y yHat, conf i <
        ∑ _ ∈ incorrectSamples y yHat, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
        ((isStrictConfidenceAssignment_iff conf).mp hconf i).2
    _ = ((incorrectSamples y yHat).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Jensen lower bound on `calibratedSizeRatio`: for any finite dataset with at least one incorrect
prediction and strict confidences $\mathrm{conf}_i \in [0, 1)$,
$\frac{1 - \bar{p}}{1 - \mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i \mid \hat{y}_i \neq y_i]} \le
\mathrm{CSR}$. -/
theorem calibratedSizeRatio_ge_one_sub_acc_div_one_sub_meanIncorrect {ι κ : Type*} [Fintype ι]
    {y yHat : ι → κ} {conf : ι → ℝ} (hinc : ∃ i : ι, yHat i ≠ y i)
    (hconf : IsStrictConfidenceAssignment conf) :
    (1 - empiricalAccuracy y yHat) / (1 - meanIncorrectConfidence y yHat conf) ≤
      calibratedSizeRatio y yHat conf := by
  obtain ⟨i₀, hi₀⟩ := hinc
  have _ : Nonempty ι := ⟨i₀⟩
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S := incorrectSamples y yHat
  have hS_ne : S.Nonempty := (incorrectSamples_nonempty_iff y yHat).mpr ⟨i₀, hi₀⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hjensen := convexOn_inv_one_sub.map_sum_le
    (t := S) (w := fun _ ↦ 1 / (S.card : ℝ)) (p := conf)
    (fun _ _ ↦ div_nonneg zero_le_one hS_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hS_pos.ne'])
    (fun i _ ↦ (isStrictConfidenceAssignment_iff conf).mp hconf i)
  simp only [smul_eq_mul] at hjensen
  have hmean : ∑ i ∈ S, 1 / (S.card : ℝ) * conf i = meanIncorrectConfidence y yHat conf := by
    rw [← Finset.mul_sum, one_div_mul_eq_div, meanIncorrectConfidence_eq_sum_incorrect]
  have hrhs :
      ∑ i ∈ S, 1 / (S.card : ℝ) * (1 / (1 - conf i)) =
        (∑ i ∈ S, 1 / (1 - conf i)) / (S.card : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hmean, hrhs] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen
    (div_nonneg (Nat.cast_nonneg S.card) hN_pos.le)
  have hlhs_eq :
      ((S.card : ℝ) / (Fintype.card ι : ℝ)) *
        (1 / (1 - meanIncorrectConfidence y yHat conf)) =
        (1 - empiricalAccuracy y yHat) / (1 - meanIncorrectConfidence y yHat conf) := by
    have hacc : ((S.card : ℝ) / (Fintype.card ι : ℝ)) = 1 - empiricalAccuracy y yHat := by
      dsimp only [S]
      rw [incorrectSamples_card_eq_card_mul_one_sub_acc, mul_div_cancel_left₀ _ hN_pos.ne']
    rw [hacc, mul_one_div]
  have hrhs_eq :
      ((S.card : ℝ) / (Fintype.card ι : ℝ)) *
        ((∑ i ∈ S, 1 / (1 - conf i)) / (S.card : ℝ)) =
        calibratedSizeRatio y yHat conf := by
    rw [calibratedSizeRatio_eq_sum_incorrect]
    dsimp only [S]
    field_simp [hS_pos.ne', hN_pos.ne']
  rwa [hlhs_eq, hrhs_eq] at hmul

/-- If at least one prediction is incorrect, $\mathrm{conf}_i \in [0, 1)$ for all $i$, and the mean
confidence on incorrect predictions exceeds the empirical accuracy $\bar{p}$, then
$\mathrm{CSR} > 1$. -/
theorem one_lt_calibratedSizeRatio_of_acc_lt_meanIncorrect {ι κ : Type*} [Fintype ι]
    {y yHat : ι → κ} {conf : ι → ℝ} (hinc : ∃ i : ι, yHat i ≠ y i)
    (hconf : IsStrictConfidenceAssignment conf)
    (hlt : empiricalAccuracy y yHat < meanIncorrectConfidence y yHat conf) :
    1 < calibratedSizeRatio y yHat conf := by
  have hmem := meanIncorrectConfidence_mem_Ico hinc hconf
  have hden_pos : 0 < 1 - meanIncorrectConfidence y yHat conf := sub_pos.mpr hmem.2
  have hone_lt :
      1 < (1 - empiricalAccuracy y yHat) / (1 - meanIncorrectConfidence y yHat conf) := by
    rw [one_lt_div hden_pos]
    linarith
  exact hone_lt.trans_le (calibratedSizeRatio_ge_one_sub_acc_div_one_sub_meanIncorrect hinc hconf)

/-- If `calibratedSizeRatio` is strictly positive, then at least one sample in the dataset is
misclassified. -/
theorem exists_incorrect_of_calibratedSizeRatio_pos {ι κ : Type*} [Fintype ι]
    {y yHat : ι → κ} {conf : ι → ℝ} (hpos : 0 < calibratedSizeRatio y yHat conf) :
    ∃ i : ι, yHat i ≠ y i := by
  by_contra h
  push Not at h
  have hemp : incorrectSamples y yHat = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact mem_incorrectSamples.mp hi (h i)
  rw [calibratedSizeRatio_eq_sum_incorrect, hemp, Finset.sum_empty, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- For any confidence profile with $\mathrm{conf}_i \in [0, 1)$ for all $i$ and
$\mathrm{CSR} = 1$, the conditional mean confidence on incorrect predictions does not exceed the
empirical accuracy $\bar{p}$. -/
theorem meanIncorrectConfidence_le_empiricalAccuracy_of_csr_eq_one {ι κ : Type*} [Fintype ι]
    {y yHat : ι → κ} {conf : ι → ℝ} (hconf : IsStrictConfidenceAssignment conf)
    (hcsr : calibratedSizeRatio y yHat conf = 1) :
    meanIncorrectConfidence y yHat conf ≤ empiricalAccuracy y yHat := by
  have hinc : ∃ i : ι, yHat i ≠ y i :=
    exists_incorrect_of_calibratedSizeRatio_pos (by linarith)
  have hmem := meanIncorrectConfidence_mem_Ico hinc hconf
  have hden_pos : 0 < 1 - meanIncorrectConfidence y yHat conf := sub_pos.mpr hmem.2
  have hjensen :=
    (calibratedSizeRatio_ge_one_sub_acc_div_one_sub_meanIncorrect hinc hconf).trans_eq hcsr
  rw [div_le_one hden_pos] at hjensen
  linarith

end JensenBounds

end Papers.arxiv_2605_01796
