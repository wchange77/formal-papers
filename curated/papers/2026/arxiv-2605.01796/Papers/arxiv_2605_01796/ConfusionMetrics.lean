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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2605_01796.Defs

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Confidence-Weighted Accuracy and Confusion-Matrix Metrics

Algebraic, covariance, calibration, and asymptotic properties of confidence-weighted accuracy
(`cwA`) and confidence-weighted confusion-matrix metrics (`arXiv:2605.01796v1`):

- Accuracy gain (`accuracyGain`), generic confusion-metric lifting (`cwMetric`), and
  confidence-weighted precision (`cwPrecision`), recall (`cwRecall`), specificity (`cwSpecificity`),
  and Matthews correlation coefficient (`cwMCC`), with `[0, 1]` and `[-1, 1]` range bounds.
- Covariance identity $\mathrm{cwA} = \bar{p} + \mathrm{Cov}_{\mathcal{D}}(\mathrm{conf},
  \mathbf{1}[\hat{y} = y]) / \bar{c}$, extremal oracle and constant profiles, and simultaneous
  pointwise calibration and zero covariance of the flat profile $\mathrm{conf}_i = \bar{p}$.
- Structural confusion identities, dataset realizability of integer confusion counts, and Zariski
  transfer of polynomial and rational metric identities to confidence-weighted datasets.
- Recovery of `cwA` from per-class `cwTP` and `cwP`, the macro-average identity
  $\sum_{k=1}^K \mathrm{cwAcc}^{(k)} = (K - 2) + 2\,\mathrm{cwA}$, binary $K = 2$ recovery,
  optimism for $K \ge 2$, and uniform $K \to \infty$ convergence to $1$.

## Main declarations

- `Papers.arxiv_2605_01796.accuracyGain`, `Papers.arxiv_2605_01796.cwMetric`,
  `Papers.arxiv_2605_01796.cwPrecision`, `Papers.arxiv_2605_01796.cwRecall`,
  `Papers.arxiv_2605_01796.cwSpecificity`, `Papers.arxiv_2605_01796.cwMCC`
- `Papers.arxiv_2605_01796.cwA_eq_empiricalAccuracy_add_covariance_div`,
  `Papers.arxiv_2605_01796.cwA_correctInd_eq_one`,
  `Papers.arxiv_2605_01796.cwA_const_eq_empiricalAccuracy`,
  `Papers.arxiv_2605_01796.flat_empiricalAccuracy_calibrated_and_uninformative`
- `Papers.arxiv_2605_01796.cw_confusion_basic_relations`,
  `Papers.arxiv_2605_01796.exists_dataset_classicalConfusion`,
  `Papers.arxiv_2605_01796.mvPolynomial_cwConfusion_eq_of_classical_eq`,
  `Papers.arxiv_2605_01796.rational_cwMetric_eq_of_classical_eq`
- `Papers.arxiv_2605_01796.cwA_from_cwTP_and_cwP`,
  `Papers.arxiv_2605_01796.sum_cwAcc_eq_card_sub_two_add_two_mul_cwA`,
  `Papers.arxiv_2605_01796.cwAcc_eq_cwA_of_card_eq_two`,
  `Papers.arxiv_2605_01796.cwA_le_macro_cwAcc`,
  `Papers.arxiv_2605_01796.macro_cwAcc_eq_cwA_iff`,
  `Papers.arxiv_2605_01796.tendsto_macro_cwAcc_one`

## Source correspondence

- `BeyondECE.tex`, extremal profiles (lines 246--248), derived metrics (lines 267--279),
  accuracy gain (lines 369--370), `\label{prop:cwA_covariance}` (lines 735--755),
  `\label{corollary:calibrated_yet_uselss}` (lines 758--767),
  `\label{proposition:cw_basic_relations}` (lines 771--788),
  `\label{theorem:generalized_metrics}` (lines 794--802),
  `\label{cwa_from_standard_metrics}` / `\label{theorem:cwA_sum_of_TP}` (lines 806--822), and
  `\label{theorem:cwA_macro}` with remarks (lines 826--857).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01796

private lemma indicator_one_apply {α : Type*} (P : α → Prop) (i : α) [Decidable (P i)] :
    ({j : α | P j}.indicator (1 : α → ℝ) i) = if P i then 1 else 0 := by
  by_cases h : P i <;> simp [h]

/-! ### Derived confidence-weighted confusion metrics, accuracy gain, and range bounds -/

section DerivedMetrics

variable {ι κ : Type*} [Fintype ι]

/-- Proportion of the remaining accuracy gap to `1` gained by confidence weighting:
$\mathrm{gain} = \frac{\mathrm{cwA} - \mathrm{Acc}}{1 - \min(\mathrm{cwA}, \mathrm{Acc})}$. -/
noncomputable def accuracyGain (y yHat : ι → κ) (conf : ι → ℝ) : ℝ :=
  (cwA y yHat conf - empiricalAccuracy y yHat) /
    (1 - min (cwA y yHat conf) (empiricalAccuracy y yHat))

lemma accuracyGain_def (y yHat : ι → κ) (conf : ι → ℝ) :
    accuracyGain y yHat conf = (cwA y yHat conf - empiricalAccuracy y yHat) /
      (1 - min (cwA y yHat conf) (empiricalAccuracy y yHat)) := by rfl

/-- Confidence-weighted generalization $\mathrm{cw}M^{(k)} =
M(\mathrm{cwTP}^{(k)}, \mathrm{cwFP}^{(k)}, \mathrm{cwFN}^{(k)}, \mathrm{cwTN}^{(k)})$ of a
confusion-matrix metric `M`. -/
noncomputable def cwMetric (M : ℝ → ℝ → ℝ → ℝ → ℝ) (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  M (cwTP y yHat conf k) (cwFP y yHat conf k) (cwFN y yHat conf k) (cwTN y yHat conf k)

lemma cwMetric_def (M : ℝ → ℝ → ℝ → ℝ → ℝ) (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwMetric M y yHat conf k =
      M (cwTP y yHat conf k) (cwFP y yHat conf k) (cwFN y yHat conf k) (cwTN y yHat conf k) := by
  rfl

/-- Class-`k` confidence-weighted precision, defined via `Statistics.binaryPrecision`. -/
noncomputable def cwPrecision (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  Statistics.binaryPrecision (cwTP y yHat conf k) (cwFP y yHat conf k)

lemma cwPrecision_def (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwPrecision y yHat conf k =
      Statistics.binaryPrecision (cwTP y yHat conf k) (cwFP y yHat conf k) := by rfl

/-- Class-`k` confidence-weighted recall (sensitivity), defined via `Statistics.binaryRecall`. -/
noncomputable def cwRecall (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  Statistics.binaryRecall (cwTP y yHat conf k) (cwFN y yHat conf k)

lemma cwRecall_def (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwRecall y yHat conf k =
      Statistics.binaryRecall (cwTP y yHat conf k) (cwFN y yHat conf k) := by rfl

/-- Class-`k` confidence-weighted specificity, defined via `Statistics.binaryRecall` on
$(\mathrm{cwTN}^{(k)}, \mathrm{cwFP}^{(k)})$. -/
noncomputable def cwSpecificity (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  Statistics.binaryRecall (cwTN y yHat conf k) (cwFP y yHat conf k)

lemma cwSpecificity_def (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwSpecificity y yHat conf k =
      Statistics.binaryRecall (cwTN y yHat conf k) (cwFP y yHat conf k) := by rfl

/-- Class-`k` confidence-weighted Matthews correlation coefficient, defined via
`Statistics.matthewsCorrCoeff`. -/
noncomputable def cwMCC (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : ℝ :=
  Statistics.matthewsCorrCoeff (cwTP y yHat conf k) (cwTN y yHat conf k)
    (cwFP y yHat conf k) (cwFN y yHat conf k)

lemma cwMCC_def (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwMCC y yHat conf k = Statistics.matthewsCorrCoeff (cwTP y yHat conf k) (cwTN y yHat conf k)
      (cwFP y yHat conf k) (cwFN y yHat conf k) := by rfl

private lemma cwTP_nonneg (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    0 ≤ cwTP y yHat conf k := by
  rw [cwTP_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hconf i) (correctInd_nonneg y yHat i))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i)

private lemma cwFN_nonneg (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    0 ≤ cwFN y yHat conf k := by
  rw [cwFN_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (hconf i) (one_sub_correctInd_nonneg y yHat i))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i)

private lemma cwFP_nonneg (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    0 ≤ cwFP y yHat conf k := by
  rw [cwFP_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (hconf i) (one_sub_correctInd_nonneg y yHat i))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i)

private lemma cwTN_nonneg (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    0 ≤ cwTN y yHat conf k := by
  rw [cwTN_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (hconf i) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i)

/-- For nonnegative confidences, per-class confidence-weighted accuracy lies in `[0, 1]`. -/
theorem cwAcc_mem_Icc (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    cwAcc y yHat conf k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cwAcc_def, Statistics.binaryAccuracy_def]
  have htp := cwTP_nonneg y yHat hconf k
  have htn := cwTN_nonneg y yHat hconf k
  have hfp := cwFP_nonneg y yHat hconf k
  have hfn := cwFN_nonneg y yHat hconf k
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  by_cases h0 : cwTP y yHat conf k + cwTN y yHat conf k +
      cwFP y yHat conf k + cwFN y yHat conf k = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h0))]; linarith

/-- For nonnegative confidences, confidence-weighted precision lies in `[0, 1]`. -/
theorem cwPrecision_mem_Icc (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    cwPrecision y yHat conf k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cwPrecision_def, Statistics.binaryPrecision_def]
  have htp := cwTP_nonneg y yHat hconf k
  have hfp := cwFP_nonneg y yHat hconf k
  refine ⟨div_nonneg htp (by linarith), ?_⟩
  by_cases h0 : cwTP y yHat conf k + cwFP y yHat conf k = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h0))]; linarith

/-- For nonnegative confidences, confidence-weighted recall lies in `[0, 1]`. -/
theorem cwRecall_mem_Icc (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    cwRecall y yHat conf k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cwRecall_def, Statistics.binaryRecall_def]
  have htp := cwTP_nonneg y yHat hconf k
  have hfn := cwFN_nonneg y yHat hconf k
  refine ⟨div_nonneg htp (by linarith), ?_⟩
  by_cases h0 : cwTP y yHat conf k + cwFN y yHat conf k = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h0))]; linarith

/-- For nonnegative confidences, confidence-weighted specificity lies in `[0, 1]`. -/
theorem cwSpecificity_mem_Icc (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    cwSpecificity y yHat conf k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cwSpecificity_def, Statistics.binaryRecall_def]
  have htn := cwTN_nonneg y yHat hconf k
  have hfp := cwFP_nonneg y yHat hconf k
  refine ⟨div_nonneg htn (by linarith), ?_⟩
  by_cases h0 : cwTN y yHat conf k + cwFP y yHat conf k = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h0))]; linarith

/-- For nonnegative confidences, confidence-weighted Matthews correlation coefficient lies in
`[-1, 1]`. -/
theorem cwMCC_mem_Icc (y yHat : ι → κ) {conf : ι → ℝ} (hconf : ∀ i, 0 ≤ conf i) (k : κ) :
    cwMCC y yHat conf k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [cwMCC_def, Statistics.matthewsCorrCoeff_def]
  set tp := cwTP y yHat conf k
  set tn := cwTN y yHat conf k
  set fp := cwFP y yHat conf k
  set fn := cwFN y yHat conf k
  have htp : 0 ≤ tp := cwTP_nonneg y yHat hconf k
  have htn : 0 ≤ tn := cwTN_nonneg y yHat hconf k
  have hfp : 0 ≤ fp := cwFP_nonneg y yHat hconf k
  have hfn : 0 ≤ fn := cwFN_nonneg y yHat hconf k
  set d := (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)
  by_cases h0 : Real.sqrt d = 0
  · rw [h0, div_zero]; exact ⟨by norm_num, by norm_num⟩
  · have hpos : 0 < Real.sqrt d := lt_of_le_of_ne (Real.sqrt_nonneg d) (Ne.symm h0)
    have h1 : 0 ≤ tp * tn * fp * fn := by positivity
    have h2 : 0 ≤ tp ^ 2 * (tn * fp + tn * fn + fp * fn) := by positivity
    have h3 : 0 ≤ fp ^ 2 * (tp * tn + tp * fn + tn * fn) := by positivity
    have h4 : 0 ≤ fn ^ 2 * (tp * tn + tp * fp + tn * fp) := by positivity
    have h5 : 0 ≤ tn ^ 2 * (tp * fp + tp * fn + fp * fn) := by positivity
    have hsq : (tp * tn - fp * fn) ^ 2 ≤ d := by dsimp only [d]; linarith
    have habs : |(tp * tn - fp * fn) / Real.sqrt d| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact abs_le.mp habs

end DerivedMetrics

/-! ### Confidence-weighted accuracy via covariance and extremal confidence profiles -/

private lemma correctInd_mul_self {ι κ : Type*} (y yHat : ι → κ) (i : ι) :
    correctInd y yHat i * correctInd y yHat i = correctInd y yHat i := by
  rcases correctInd_eq_zero_or_one y yHat i with h | h <;> rw [h] <;> ring

section CovarianceAndProfiles

variable {ι κ : Type*} [Fintype ι]

private lemma meanConfidence_const [Nonempty ι] (c : ℝ) :
    meanConfidence (fun _ : ι ↦ c) = c := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanConfidence_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ c hN]

/-- Confidence-weighted accuracy equals empirical accuracy plus the empirical covariance of
confidence and correctness divided by mean confidence. -/
theorem cwA_eq_empiricalAccuracy_add_covariance_div [Nonempty ι] (y yHat : ι → κ)
    {conf : ι → ℝ} (hc : meanConfidence conf ≠ 0) :
    cwA y yHat conf = empiricalAccuracy y yHat +
      empiricalCovariance conf (correctInd y yHat) / meanConfidence conf := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcov := empiricalCovariance_eq_mean_mul_sub conf (correctInd y yHat)
  rw [← meanConfidence_def conf, ← empiricalAccuracy_def y yHat] at hcov
  rw [hcov, cwA_def, ← card_mul_meanConfidence conf]; field_simp [hN, hc]; ring

/-- Oracle confidence profile $\mathrm{conf}_i = \mathbf{1}[\hat{y}_i = y_i]$ on a dataset with at
least one correct prediction attains $\mathrm{cwA} = 1$. -/
theorem cwA_correctInd_eq_one {y yHat : ι → κ} (h : ∃ i : ι, yHat i = y i) :
    cwA y yHat (correctInd y yHat) = 1 := by
  obtain ⟨i₀, hi₀⟩ := h
  have hpos : 0 < ∑ i : ι, correctInd y yHat i :=
    lt_of_lt_of_le (by rw [correctInd_of_eq hi₀]; exact zero_lt_one)
      (Finset.single_le_sum (fun i _ ↦ correctInd_nonneg y yHat i) (Finset.mem_univ i₀))
  rw [cwA_def]; simp_rw [correctInd_mul_self]; exact div_self hpos.ne'

/-- Any nonzero uniform confidence profile $\mathrm{conf}_i = c$ on a nonempty dataset yields
$\mathrm{cwA} = \bar{p}$. -/
theorem cwA_const_eq_empiricalAccuracy [Nonempty ι] (y yHat : ι → κ) {c : ℝ} (hc : c ≠ 0) :
    cwA y yHat (fun _ : ι ↦ c) = empiricalAccuracy y yHat := by
  have hmean : meanConfidence (fun _ : ι ↦ c) ≠ 0 := by rw [meanConfidence_const]; exact hc
  rw [cwA_eq_empiricalAccuracy_add_covariance_div y yHat hmean, empiricalCovariance_const_left,
    zero_div, add_zero]

/-- On a nonempty finite dataset, the flat empirical-accuracy confidence profile
$\mathrm{conf}_i = \bar{p}$ is simultaneously perfectly pointwise calibrated and completely
uninformative ($\mathrm{Cov}_{\mathcal{D}}(\mathrm{conf}_i, \mathbf{1}[\hat{y}_i = y_i]) = 0$). -/
theorem flat_empiricalAccuracy_calibrated_and_uninformative [Nonempty ι] (y yHat : ι → κ) :
    IsPerfectlyPointwiseCalibrated y yHat (fun _ : ι ↦ empiricalAccuracy y yHat) ∧
      empiricalCovariance (fun _ : ι ↦ empiricalAccuracy y yHat) (correctInd y yHat) = 0 := by
  set flatConf : ι → ℝ := fun _ ↦ empiricalAccuracy y yHat
  refine ⟨?_, empiricalCovariance_const_left _ _⟩
  rw [isPerfectlyPointwiseCalibrated_iff, isConfidenceAssignment_iff]
  refine ⟨fun _ ↦ ⟨empiricalAccuracy_nonneg y yHat, empiricalAccuracy_le_one y yHat⟩,
    fun c _ hne ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hne
  have hc : empiricalAccuracy y yHat = c := (mem_confFiber (conf := flatConf)).mp hi₀
  have huniv : confFiber flatConf c = Finset.univ := by ext i; simp [flatConf, hc]
  rw [empiricalCondProbCorrect_def, huniv, Finset.card_univ, ← empiricalAccuracy_def, hc]

/-- When empirical accuracy is nonzero, the flat calibrated profile $\mathrm{conf}_i = \bar{p}$
attains $\mathrm{cwA} = \bar{p}$. -/
theorem cwA_flat_empiricalAccuracy [Nonempty ι] {y yHat : ι → κ}
    (hp : empiricalAccuracy y yHat ≠ 0) :
    cwA y yHat (fun _ : ι ↦ empiricalAccuracy y yHat) = empiricalAccuracy y yHat :=
  cwA_const_eq_empiricalAccuracy y yHat hp

end CovarianceAndProfiles

/-! ### Structural confusion-matrix identities and algebraic metric transfer -/

section StructuralIdentities

variable {ι κ : Type*} [Fintype ι]

/-- Positive-class confidence mass decomposes as $\mathrm{cwP}^{(k)} = \mathrm{cwTP}^{(k)} +
\mathrm{cwFN}^{(k)}$. -/
theorem cwP_eq_cwTP_add_cwFN (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwP y conf k = cwTP y yHat conf k + cwFN y yHat conf k := by
  rw [cwP_def, cwTP_def, cwFN_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Negative-class confidence mass decomposes as $\mathrm{cwN}^{(k)} = \mathrm{cwFP}^{(k)} +
\mathrm{cwTN}^{(k)}$. -/
theorem cwN_eq_cwFP_add_cwTN (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwN y conf k = cwFP y yHat conf k + cwTN y yHat conf k := by
  classical
  rw [cwN_def, cwFP_def, cwTN_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [correctInd_eq_ite, indicator_one_apply]
  by_cases hy : y i = k <;> by_cases hyHat : yHat i = k
  · simp [hy, hyHat]
  · simp [hy, hyHat]
  · simp [hy, hyHat, Ne.symm hy]
  · simp [hy, hyHat]

private lemma cwP_add_cwN_eq_sum_conf (y : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwP y conf k + cwN y conf k = ∑ i : ι, conf i := by
  rw [cwP_def, cwN_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hy : y i = k <;> simp [hy]

private lemma cwTP_add_cwFP_add_cwFN_add_cwTN_eq_sum_conf (y yHat : ι → κ) (conf : ι → ℝ)
    (k : κ) :
    cwTP y yHat conf k + cwFP y yHat conf k + cwFN y yHat conf k + cwTN y yHat conf k =
      ∑ i : ι, conf i := by
  linarith [cwP_eq_cwTP_add_cwFN y yHat conf k, cwN_eq_cwFP_add_cwTN y yHat conf k,
    cwP_add_cwN_eq_sum_conf y conf k]

/-- Total positive and negative confidence masses sum to $N \bar{c}$. -/
theorem cwP_add_cwN_eq_card_mul_meanConfidence [Nonempty ι] (y : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwP y conf k + cwN y conf k = (Fintype.card ι : ℝ) * meanConfidence conf := by
  rw [cwP_add_cwN_eq_sum_conf, card_mul_meanConfidence]

/-- All four confidence-weighted confusion entries at class `k` sum to $N \bar{c}$. -/
theorem cwTP_add_cwFP_add_cwFN_add_cwTN_eq_card_mul_meanConfidence [Nonempty ι] (y yHat : ι → κ)
    (conf : ι → ℝ) (k : κ) :
    cwTP y yHat conf k + cwFP y yHat conf k + cwFN y yHat conf k + cwTN y yHat conf k =
      (Fintype.card ι : ℝ) * meanConfidence conf := by
  rw [cwTP_add_cwFP_add_cwFN_add_cwTN_eq_sum_conf, card_mul_meanConfidence]

/-- Combined four structural relations for the class-`k` confidence-weighted confusion matrix. -/
theorem cw_confusion_basic_relations [Nonempty ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwP y conf k = cwTP y yHat conf k + cwFN y yHat conf k ∧
      cwN y conf k = cwFP y yHat conf k + cwTN y yHat conf k ∧
      cwP y conf k + cwN y conf k = (Fintype.card ι : ℝ) * meanConfidence conf ∧
      cwTP y yHat conf k + cwFP y yHat conf k + cwFN y yHat conf k + cwTN y yHat conf k =
        (Fintype.card ι : ℝ) * meanConfidence conf :=
  ⟨cwP_eq_cwTP_add_cwFN y yHat conf k, cwN_eq_cwFP_add_cwTN y yHat conf k,
    cwP_add_cwN_eq_card_mul_meanConfidence y conf k,
    cwTP_add_cwFP_add_cwFN_add_cwTN_eq_card_mul_meanConfidence y yHat conf k⟩

/-- Structural linear relations characterizing any seven-tuple
$(\mathrm{TP}, \mathrm{FP}, \mathrm{FN}, \mathrm{TN}, \mathrm{P}, \mathrm{N}, \mathrm{Tot})$. -/
def IsConfusionStructuralTuple (tp fp fn tn p n tot : ℝ) : Prop :=
  p = tp + fn ∧ n = fp + tn ∧ p + n = tot ∧ tp + fp + fn + tn = tot

@[simp]
lemma isConfusionStructuralTuple_iff (tp fp fn tn p n tot : ℝ) :
    IsConfusionStructuralTuple tp fp fn tn p n tot ↔
      p = tp + fn ∧ n = fp + tn ∧ p + n = tot ∧ tp + fp + fn + tn = tot := by rfl

/-- Every confidence-weighted confusion seven-tuple on a nonempty finite dataset satisfies
`IsConfusionStructuralTuple`. -/
theorem isConfusionStructuralTuple_cw [Nonempty ι] (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    IsConfusionStructuralTuple (cwTP y yHat conf k) (cwFP y yHat conf k) (cwFN y yHat conf k)
      (cwTN y yHat conf k) (cwP y conf k) (cwN y conf k)
      ((Fintype.card ι : ℝ) * meanConfidence conf) := by
  rw [isConfusionStructuralTuple_iff]; exact cw_confusion_basic_relations y yHat conf k

/-- Seven-component confusion vector
$(\mathrm{cwTP}^{(k)}, \mathrm{cwFP}^{(k)}, \mathrm{cwFN}^{(k)}, \mathrm{cwTN}^{(k)},
\mathrm{cwP}^{(k)}, \mathrm{cwN}^{(k)}, N \bar{c})$ at class `k`. -/
noncomputable def cwConfusionVec (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) : Fin 7 → ℝ :=
  ![cwTP y yHat conf k, cwFP y yHat conf k, cwFN y yHat conf k, cwTN y yHat conf k,
    cwP y conf k, cwN y conf k, (Fintype.card ι : ℝ) * meanConfidence conf]

lemma cwConfusionVec_def (y yHat : ι → κ) (conf : ι → ℝ) (k : κ) :
    cwConfusionVec y yHat conf k =
      ![cwTP y yHat conf k, cwFP y yHat conf k, cwFN y yHat conf k, cwTN y yHat conf k,
        cwP y conf k, cwN y conf k, (Fintype.card ι : ℝ) * meanConfidence conf] := by rfl

end StructuralIdentities

section AlgebraicTransfer

private lemma sum_fin_ite_Ico {N lo hi : ℕ} (hhi : hi ≤ N) :
    (∑ i : Fin N, if lo ≤ (i : ℕ) ∧ (i : ℕ) < hi then (1 : ℝ) else 0) = ((hi - lo : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if lo ≤ m ∧ m < hi then (1 : ℝ) else 0) N,
    ← Finset.sum_filter]
  have hfilter : (Finset.range N).filter (fun m ↦ lo ≤ m ∧ m < hi) = Finset.Ico lo hi := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

/-- Every nonnegative integer confusion four-tuple `(a, b, c, d)` is realized at class `k` by an
explicit unweighted (`conf = 1`) dataset `Fin (a + b + c + d) → κ` when `2 ≤ Fintype.card κ`. -/
theorem exists_dataset_classicalConfusion {κ : Type*} [Fintype κ] (hκ : 2 ≤ Fintype.card κ)
    (k : κ) (a b c d : ℕ) :
    ∃ y yHat : Fin (a + b + c + d) → κ,
      cwTP y yHat (fun _ ↦ 1) k = (a : ℝ) ∧ cwFP y yHat (fun _ ↦ 1) k = (b : ℝ) ∧
        cwFN y yHat (fun _ ↦ 1) k = (c : ℝ) ∧ cwTN y yHat (fun _ ↦ 1) k = (d : ℝ) := by
  classical
  obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card κ) k
  let y : Fin (a + b + c + d) → κ := fun i ↦
    if (i : ℕ) < a then k else if (i : ℕ) < a + b then k'
    else if (i : ℕ) < a + b + c then k else k'
  let yHat : Fin (a + b + c + d) → κ := fun i ↦ if (i : ℕ) < a + b then k else k'
  refine ⟨y, yHat, ?_, ?_, ?_, ?_⟩
  · rw [cwTP_def]
    have h : ∀ i, 1 * correctInd y yHat i * ({j | y j = k}.indicator 1 i) =
        if 0 ≤ (i : ℕ) ∧ (i : ℕ) < a then (1 : ℝ) else 0 := fun i ↦ by
      rw [correctInd_eq_ite, indicator_one_apply]; dsimp only [y, yHat]
      split_ifs <;> simp_all; omega
    simp_rw [h]; simpa using sum_fin_ite_Ico (lo := 0) (by omega : a ≤ a + b + c + d)
  · rw [cwFP_def]
    have h : ∀ i, 1 * (1 - correctInd y yHat i) * ({j | yHat j = k}.indicator 1 i) =
        if a ≤ (i : ℕ) ∧ (i : ℕ) < a + b then (1 : ℝ) else 0 := fun i ↦ by
      rw [correctInd_eq_ite, indicator_one_apply]; dsimp only [y, yHat]
      split_ifs <;> simp_all; omega
    simp_rw [h]
    simpa [Nat.add_sub_cancel_left] using
      sum_fin_ite_Ico (lo := a) (by omega : a + b ≤ a + b + c + d)
  · rw [cwFN_def]
    have h : ∀ i, 1 * (1 - correctInd y yHat i) * ({j | y j = k}.indicator 1 i) =
        if a + b ≤ (i : ℕ) ∧ (i : ℕ) < a + b + c then (1 : ℝ) else 0 := fun i ↦ by
      rw [correctInd_eq_ite, indicator_one_apply]; dsimp only [y, yHat]
      split_ifs <;> simp_all <;> omega
    simp_rw [h]
    simpa [Nat.add_sub_cancel_left] using
      sum_fin_ite_Ico (lo := a + b) (by omega : a + b + c ≤ a + b + c + d)
  · rw [cwTN_def]
    have h : ∀ i, 1 * ({j | yHat j ≠ k}.indicator 1 i) * ({j | y j ≠ k}.indicator 1 i) =
        if a + b + c ≤ (i : ℕ) ∧ (i : ℕ) < a + b + c + d then (1 : ℝ) else 0 := fun i ↦ by
      have _ := i.isLt; rw [indicator_one_apply, indicator_one_apply]; dsimp only [y, yHat]
      split_ifs <;> simp_all <;> omega
    simp_rw [h]
    simpa [Nat.add_sub_cancel_left] using
      sum_fin_ite_Ico (lo := a + b + c) (le_refl (a + b + c + d))

private noncomputable def confusionStructuralSubst : Fin 7 → MvPolynomial (Fin 4) ℝ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
    MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 3,
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3]

private lemma eval_confusionStructuralTuple {tp fp fn tn p n tot : ℝ}
    (h : IsConfusionStructuralTuple tp fp fn tn p n tot) (P : MvPolynomial (Fin 7) ℝ) :
    MvPolynomial.eval ![tp, fp, fn, tn, p, n, tot] P =
      MvPolynomial.eval ![tp, fp, fn, tn]
        (MvPolynomial.eval₂ MvPolynomial.C confusionStructuralSubst P) := by
  rcases (isConfusionStructuralTuple_iff tp fp fn tn p n tot).mp h with ⟨hp, hn, _, htot⟩
  have hvec : ![tp, fp, fn, tn, p, n, tot] =
      MvPolynomial.eval ![tp, fp, fn, tn] ∘ confusionStructuralSubst := by
    ext j; fin_cases j <;> simp [confusionStructuralSubst, hp, hn, htot]
  rw [hvec, MvPolynomial.eval_assoc]

/-- Any multivariate polynomial identity $P = Q$ on classical confusion seven-tuples across all
nonempty multi-class datasets automatically holds on every confidence-weighted confusion vector. -/
theorem mvPolynomial_cwConfusion_eq_of_classical_eq {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] (hκ : 2 ≤ Fintype.card κ) (k : κ) (P Q : MvPolynomial (Fin 7) ℝ)
    (hClassical : ∀ (N : ℕ), 0 < N → ∀ (y₀ yHat₀ : Fin N → κ),
      MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) P =
        MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) Q)
    (y yHat : ι → κ) (conf : ι → ℝ) :
    MvPolynomial.eval (cwConfusionVec y yHat conf k) P =
      MvPolynomial.eval (cwConfusionVec y yHat conf k) Q := by
  let s : Fin 4 → Set ℝ := fun _ ↦ Set.range fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)
  have hs : ∀ j : Fin 4, (s j).Infinite := fun _ ↦
    Set.infinite_range_of_injective fun m₁ m₂ hm ↦ by
      have h1 : m₁ + 1 = m₂ + 1 := by exact_mod_cast hm
      omega
  have hpoly : MvPolynomial.eval₂ MvPolynomial.C confusionStructuralSubst P =
      MvPolynomial.eval₂ MvPolynomial.C confusionStructuralSubst Q := by
    refine MvPolynomial.funext_set s hs fun x hx ↦ ?_
    obtain ⟨a, ha⟩ := hx 0 trivial; obtain ⟨b, hb⟩ := hx 1 trivial
    obtain ⟨c, hc⟩ := hx 2 trivial; obtain ⟨d, hd⟩ := hx 3 trivial
    let N := (a + 1) + (b + 1) + (c + 1) + (d + 1)
    have hNpos : 0 < N := by omega
    have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
    obtain ⟨y₀, yHat₀, hTP, hFP, hFN, hTN⟩ :=
      exists_dataset_classicalConfusion hκ k (a + 1) (b + 1) (c + 1) (d + 1)
    have hx_eq : x = ![cwTP y₀ yHat₀ (fun _ ↦ 1) k, cwFP y₀ yHat₀ (fun _ ↦ 1) k,
        cwFN y₀ yHat₀ (fun _ ↦ 1) k, cwTN y₀ yHat₀ (fun _ ↦ 1) k] := by
      ext j; fin_cases j
      · simpa [hTP] using ha.symm
      · simpa [hFP] using hb.symm
      · simpa [hFN] using hc.symm
      · simpa [hTN] using hd.symm
    have hstr₀ := isConfusionStructuralTuple_cw y₀ yHat₀ (fun _ ↦ 1) k
    rw [hx_eq, ← eval_confusionStructuralTuple hstr₀ P,
      ← eval_confusionStructuralTuple hstr₀ Q, ← cwConfusionVec_def]
    exact hClassical N hNpos y₀ yHat₀
  rw [cwConfusionVec_def,
    eval_confusionStructuralTuple (isConfusionStructuralTuple_cw y yHat conf k), hpoly,
    ← eval_confusionStructuralTuple (isConfusionStructuralTuple_cw y yHat conf k)]

/-- Any rational confusion-metric identity $P_1 / Q_1 = P_2 / Q_2$ on nonempty classical datasets
with nonvanishing denominators transfers to every confidence-weighted dataset with nonvanishing
evaluated denominators. -/
theorem rational_cwMetric_eq_of_classical_eq {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] (hκ : 2 ≤ Fintype.card κ) (k : κ) (P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 7) ℝ)
    (hClassical : ∀ (N : ℕ), 0 < N → ∀ (y₀ yHat₀ : Fin N → κ),
      MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) Q₁ ≠ 0 →
      MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) Q₂ ≠ 0 →
      MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) P₁ /
          MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) Q₁ =
        MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) P₂ /
          MvPolynomial.eval (cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k) Q₂)
    (y yHat : ι → κ) (conf : ι → ℝ)
    (hQ₁ : MvPolynomial.eval (cwConfusionVec y yHat conf k) Q₁ ≠ 0)
    (hQ₂ : MvPolynomial.eval (cwConfusionVec y yHat conf k) Q₂ ≠ 0) :
    MvPolynomial.eval (cwConfusionVec y yHat conf k) P₁ /
        MvPolynomial.eval (cwConfusionVec y yHat conf k) Q₁ =
      MvPolynomial.eval (cwConfusionVec y yHat conf k) P₂ /
        MvPolynomial.eval (cwConfusionVec y yHat conf k) Q₂ := by
  have hCross := mvPolynomial_cwConfusion_eq_of_classical_eq hκ k
    ((P₁ * Q₂ - P₂ * Q₁) * Q₁ * Q₂) 0
    (fun N hN y₀ yHat₀ ↦ by
      set v := cwConfusionVec y₀ yHat₀ (fun _ ↦ 1) k
      simp only [map_mul, map_sub, map_zero]
      by_cases hv₁ : MvPolynomial.eval v Q₁ = 0
      · rw [hv₁, mul_zero, zero_mul]
      · by_cases hv₂ : MvPolynomial.eval v Q₂ = 0
        · rw [hv₂, mul_zero]
        · have hdiv := (div_eq_div_iff hv₁ hv₂).mp (hClassical N hN y₀ yHat₀ hv₁ hv₂)
          rw [hdiv, sub_self, zero_mul, zero_mul])
    y yHat conf
  simp only [map_mul, map_sub, map_zero, mul_assoc] at hCross
  have hmul := (mul_eq_zero.mp hCross).resolve_right (mul_ne_zero hQ₁ hQ₂)
  rw [div_eq_div_iff hQ₁ hQ₂]; linarith

end AlgebraicTransfer

/-! ### Recovery of `cwA` from per-class confusion totals and macro-averaged `cwAcc` -/

private lemma sum_classIndicator_eq_one {ι κ : Type*} [Fintype κ] (f : ι → κ) (i : ι) :
    (∑ k : κ, ({j : ι | f j = k}.indicator (1 : ι → ℝ) i)) = 1 := by
  classical
  simp_rw [indicator_one_apply]; simp

private lemma sum_tp_add_tn_indicators {ι κ : Type*} [Fintype κ] (y yHat : ι → κ) (i : ι) :
    (∑ k : κ, (correctInd y yHat i * ({j : ι | y j = k}.indicator (1 : ι → ℝ) i) +
        ({j : ι | yHat j ≠ k}.indicator (1 : ι → ℝ) i) *
          ({j : ι | y j ≠ k}.indicator (1 : ι → ℝ) i))) =
      ((Fintype.card κ : ℝ) - 2) + 2 * correctInd y yHat i := by
  classical
  have hterm : ∀ k : κ,
      correctInd y yHat i * ({j : ι | y j = k}.indicator (1 : ι → ℝ) i) +
        ({j : ι | yHat j ≠ k}.indicator (1 : ι → ℝ) i) *
          ({j : ι | y j ≠ k}.indicator (1 : ι → ℝ) i) =
        1 - ({j : ι | yHat j = k}.indicator (1 : ι → ℝ) i) -
          ({j : ι | y j = k}.indicator (1 : ι → ℝ) i) +
          2 * correctInd y yHat i * ({j : ι | y j = k}.indicator (1 : ι → ℝ) i) := fun k ↦ by
    simp_rw [correctInd_eq_ite, indicator_one_apply]
    by_cases hy : y i = k <;> by_cases hyHat : yHat i = k
    · simp [hy, hyHat]; norm_num
    · simp [hy, hyHat]
    · simp [hy, hyHat, Ne.symm hy]
    · simp [hy, hyHat]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_classIndicator_eq_one yHat i, sum_classIndicator_eq_one y i]; ring

section MacroAndSumIdentities

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Summing per-class confidence-weighted true positives over all classes recovers the total
confidence mass assigned to correct predictions. -/
theorem sum_cwTP_eq_sum_conf_mul_correctInd (y yHat : ι → κ) (conf : ι → ℝ) :
    ∑ k : κ, cwTP y yHat conf k = ∑ i : ι, conf i * correctInd y yHat i := by
  simp_rw [cwTP_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_classIndicator_eq_one, mul_one]

/-- Summing per-class confidence-weighted positives over all classes recovers total confidence
mass. -/
theorem sum_cwP_eq_sum_conf (y : ι → κ) (conf : ι → ℝ) :
    ∑ k : κ, cwP y conf k = ∑ i : ι, conf i := by
  simp_rw [cwP_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_classIndicator_eq_one, mul_one]

/-- Overall confidence-weighted accuracy equals total per-class true-positive mass normalized by
$N \bar{c}$. -/
theorem cwA_eq_sum_cwTP_div_card_mul_meanConfidence [Nonempty ι] (y yHat : ι → κ) (conf : ι → ℝ) :
    cwA y yHat conf =
      (∑ k : κ, cwTP y yHat conf k) / ((Fintype.card ι : ℝ) * meanConfidence conf) := by
  rw [cwA_def, sum_cwTP_eq_sum_conf_mul_correctInd, card_mul_meanConfidence]

/-- Overall confidence-weighted accuracy equals total per-class true-positive mass divided by total
per-class positive mass. -/
theorem cwA_eq_sum_cwTP_div_sum_cwP (y yHat : ι → κ) (conf : ι → ℝ) :
    cwA y yHat conf = (∑ k : κ, cwTP y yHat conf k) / (∑ k : κ, cwP y conf k) := by
  rw [cwA_def, sum_cwTP_eq_sum_conf_mul_correctInd, sum_cwP_eq_sum_conf]

/-- Combined representation of overall confidence-weighted accuracy from per-class `cwTP` and
`cwP` totals. -/
theorem cwA_from_cwTP_and_cwP [Nonempty ι] (y yHat : ι → κ) (conf : ι → ℝ) :
    cwA y yHat conf =
        (∑ k : κ, cwTP y yHat conf k) / ((Fintype.card ι : ℝ) * meanConfidence conf) ∧
      cwA y yHat conf = (∑ k : κ, cwTP y yHat conf k) / (∑ k : κ, cwP y conf k) :=
  ⟨cwA_eq_sum_cwTP_div_card_mul_meanConfidence y yHat conf, cwA_eq_sum_cwTP_div_sum_cwP y yHat conf⟩

/-- Sum of per-class confidence-weighted accuracies across all $K$ classes is an exact affine
function of overall confidence-weighted accuracy:
$\sum_{k \in \kappa} \mathrm{cwAcc}^{(k)} = (K - 2) + 2\,\mathrm{cwA}$. -/
theorem sum_cwAcc_eq_card_sub_two_add_two_mul_cwA (y yHat : ι → κ) {conf : ι → ℝ}
    (hsum : ∑ i : ι, conf i ≠ 0) :
    ∑ k : κ, cwAcc y yHat conf k = ((Fintype.card κ : ℝ) - 2) + 2 * cwA y yHat conf := by
  have hacc : ∀ k : κ, cwAcc y yHat conf k =
      (cwTP y yHat conf k + cwTN y yHat conf k) / (∑ i : ι, conf i) := fun k ↦ by
    rw [cwAcc_def, Statistics.binaryAccuracy_def]; congr 1
    linarith [cwTP_add_cwFP_add_cwFN_add_cwTN_eq_sum_conf y yHat conf k]
  simp_rw [hacc, ← Finset.sum_div]
  have hnum : (∑ k : κ, (cwTP y yHat conf k + cwTN y yHat conf k)) =
      ((Fintype.card κ : ℝ) - 2) * (∑ i : ι, conf i) +
        2 * (∑ i : ι, conf i * correctInd y yHat i) := by
    simp_rw [cwTP_def, cwTN_def, ← Finset.sum_add_distrib]; rw [Finset.sum_comm]
    have hfactor : (∑ i : ι, ∑ k : κ,
        (conf i * correctInd y yHat i * ({j : ι | y j = k}.indicator 1 i) +
          conf i * ({j : ι | yHat j ≠ k}.indicator 1 i) *
            ({j : ι | y j ≠ k}.indicator 1 i))) =
        ∑ i : ι, conf i * (((Fintype.card κ : ℝ) - 2) + 2 * correctInd y yHat i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← sum_tp_add_tn_indicators y yHat i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hmul2 : (∑ i : ι, conf i * (2 * correctInd y yHat i)) =
        2 * ∑ i : ι, conf i * correctInd y yHat i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul2]; ring
  rw [hnum, cwA_def]; field_simp [hsum]

/-- Binary classification ($K = 2$) recovery: for a two-class label type and nonzero total
confidence, every per-class confidence-weighted accuracy equals overall `cwA`. -/
theorem cwAcc_eq_cwA_of_card_eq_two (hK : Fintype.card κ = 2) (y yHat : ι → κ) {conf : ι → ℝ}
    (hsum : ∑ i : ι, conf i ≠ 0) (k : κ) : cwAcc y yHat conf k = cwA y yHat conf := by
  classical
  have htwo : ∀ k' : κ,
      cwTP y yHat conf k' + cwTN y yHat conf k' = ∑ i : ι, conf i * correctInd y yHat i := by
    intro k'; rw [cwTP_def, cwTN_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hcorr : yHat i = y i
    · rw [correctInd_of_eq hcorr]; simp_rw [indicator_one_apply]
      by_cases hy : y i = k' <;> simp [hcorr, hy]
    · rw [correctInd_of_ne hcorr]; simp_rw [indicator_one_apply]
      have huniv : ({yHat i, y i} : Finset κ) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, hK, Finset.card_pair hcorr])
      have hmem : k' ∈ ({yHat i, y i} : Finset κ) := huniv ▸ Finset.mem_univ k'
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · simp
      · rw [Finset.mem_singleton.mp hmem']; simp
  have heq : ∀ k' : κ, cwAcc y yHat conf k' = cwAcc y yHat conf k := fun k' ↦ by
    rw [cwAcc_def, cwAcc_def, Statistics.binaryAccuracy_def, Statistics.binaryAccuracy_def]
    congr 1
    · rw [htwo k', htwo k]
    · linarith [cwTP_add_cwFP_add_cwFN_add_cwTN_eq_sum_conf y yHat conf k',
        cwTP_add_cwFP_add_cwFN_add_cwTN_eq_sum_conf y yHat conf k]
  have hmacro := sum_cwAcc_eq_card_sub_two_add_two_mul_cwA y yHat hsum
  simp_rw [heq] at hmacro
  rw [Finset.sum_const, Finset.card_univ, hK, nsmul_eq_mul] at hmacro
  norm_num at hmacro; linarith

/-- For $K \ge 2$ classes and nonnegative confidences with positive total mass, macro-averaged
per-class confidence-weighted accuracy is at least overall `cwA`. -/
theorem cwA_le_macro_cwAcc (hK : 2 ≤ Fintype.card κ) (y yHat : ι → κ) {conf : ι → ℝ}
    (hconf : ∀ i, 0 ≤ conf i) (hpos : 0 < ∑ i : ι, conf i) :
    cwA y yHat conf ≤ (∑ k : κ, cwAcc y yHat conf k) / (Fintype.card κ : ℝ) := by
  have hKpos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hK2 : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hK
  rw [sum_cwAcc_eq_card_sub_two_add_two_mul_cwA y yHat hpos.ne', le_div_iff₀ hKpos]
  nlinarith [cwA_le_one y yHat hconf]

/-- For $K \ge 2$ classes and nonzero total confidence mass, macro-averaged per-class
confidence-weighted accuracy equals `cwA` if and only if $K = 2$ or $\mathrm{cwA} = 1$. -/
theorem macro_cwAcc_eq_cwA_iff (hK : 2 ≤ Fintype.card κ) (y yHat : ι → κ) {conf : ι → ℝ}
    (hsum : ∑ i : ι, conf i ≠ 0) :
    (∑ k : κ, cwAcc y yHat conf k) / (Fintype.card κ : ℝ) = cwA y yHat conf ↔
      Fintype.card κ = 2 ∨ cwA y yHat conf = 1 := by
  have hKpos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  rw [sum_cwAcc_eq_card_sub_two_add_two_mul_cwA y yHat hsum, div_eq_iff hKpos.ne']
  have hiff : ((Fintype.card κ : ℝ) - 2) + 2 * cwA y yHat conf =
      cwA y yHat conf * (Fintype.card κ : ℝ) ↔
      ((Fintype.card κ : ℝ) - 2) * (1 - cwA y yHat conf) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  exact or_congr (by exact_mod_cast Iff.rfl) Iff.rfl

/-- Decomposition of macro-averaged per-class confidence-weighted accuracy into the classifier-free
combinatorial floor $(K - 2) / K$ plus the signal term $2\,\mathrm{cwA} / K$. -/
theorem macro_cwAcc_eq_floor_add_signal (y yHat : ι → κ) {conf : ι → ℝ}
    (hsum : ∑ i : ι, conf i ≠ 0) :
    (∑ k : κ, cwAcc y yHat conf k) / (Fintype.card κ : ℝ) =
      ((Fintype.card κ : ℝ) - 2) / (Fintype.card κ : ℝ) +
        2 * cwA y yHat conf / (Fintype.card κ : ℝ) := by
  rw [sum_cwAcc_eq_card_sub_two_add_two_mul_cwA y yHat hsum, add_div]

/-- Uniform true-negative inflation bound: for any nonnegative confidence profile with nonzero
total mass, macro-averaged per-class accuracy is within $2 / K$ of `1`. -/
theorem abs_macro_cwAcc_sub_one_le_two_div_card (y yHat : ι → κ) {conf : ι → ℝ}
    (hconf : ∀ i, 0 ≤ conf i) (hsum : ∑ i : ι, conf i ≠ 0) :
    |(∑ k : κ, cwAcc y yHat conf k) / (Fintype.card κ : ℝ) - 1| ≤
      2 / (Fintype.card κ : ℝ) := by
  have hne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hsum (by simp)
  have _ : Nonempty κ := ⟨y hne.some⟩
  have hKpos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff : (∑ k : κ, cwAcc y yHat conf k) / (Fintype.card κ : ℝ) - 1 =
      2 * (cwA y yHat conf - 1) / (Fintype.card κ : ℝ) := by
    rw [sum_cwAcc_eq_card_sub_two_add_two_mul_cwA y yHat hsum]; field_simp [hKpos.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hKpos]
  refine div_le_div_of_nonneg_right ?_ hKpos.le
  have habs : |cwA y yHat conf - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [cwA_nonneg y yHat hconf], by linarith [cwA_le_one y yHat hconf]⟩
  linarith

end MacroAndSumIdentities

section Asymptotics

/-- As the number of classes $K \to \infty$, the macro-averaged per-class confidence-weighted
accuracy converges to `1` across any sequence of classifiers with bounded `cwA`. -/
theorem tendsto_macro_cwAcc_one {ι κ : ℕ → Type*} [∀ K, Fintype (ι K)] [∀ K, Fintype (κ K)]
    (hK : Filter.Tendsto (fun K ↦ Fintype.card (κ K)) Filter.atTop Filter.atTop)
    (y yHat : ∀ K, ι K → κ K) (conf : ∀ K, ι K → ℝ)
    (hsum : ∀ᶠ K in Filter.atTop, ∑ i : ι K, conf K i ≠ 0)
    (hbdd : ∃ B : ℝ, ∀ K, |cwA (y K) (yHat K) (conf K)| ≤ B) :
    Filter.Tendsto
      (fun K ↦ (∑ k : κ K, cwAcc (y K) (yHat K) (conf K) k) / (Fintype.card (κ K) : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨B, hB⟩ := hbdd
  have hinv : Filter.Tendsto (fun K ↦ ((Fintype.card (κ K) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hbound : Filter.Tendsto (fun K ↦ (2 * (B + 1)) * ((Fintype.card (κ K) : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by simpa using hinv.const_mul (2 * (B + 1))
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hsum, hK.eventually_gt_atTop 0] with K hsumK hKpos
  have hKposR : (0 : ℝ) < (Fintype.card (κ K) : ℝ) := Nat.cast_pos.mpr hKpos
  have hdiff : (∑ k : κ K, cwAcc (y K) (yHat K) (conf K) k) / (Fintype.card (κ K) : ℝ) - 1 =
      2 * (cwA (y K) (yHat K) (conf K) - 1) * ((Fintype.card (κ K) : ℝ))⁻¹ := by
    rw [sum_cwAcc_eq_card_sub_two_add_two_mul_cwA (y K) (yHat K) hsumK, div_eq_mul_inv]
    field_simp [hKposR.ne']; ring
  rw [Real.norm_eq_abs, hdiff, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (inv_pos.mpr hKposR)]
  have hsub : |cwA (y K) (yHat K) (conf K) - 1| ≤ B + 1 := by
    calc
      |cwA (y K) (yHat K) (conf K) - 1| ≤ |cwA (y K) (yHat K) (conf K)| + |(-1 : ℝ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (cwA (y K) (yHat K) (conf K)) (-1 : ℝ)
      _ ≤ B + 1 := by norm_num; exact hB K
  nlinarith [inv_pos.mpr hKposR]

end Asymptotics

end Papers.arxiv_2605_01796
