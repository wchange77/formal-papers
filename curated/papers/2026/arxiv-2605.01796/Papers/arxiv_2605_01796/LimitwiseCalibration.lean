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

public import Mathlib.Probability.CondVar
public import Papers.arxiv_2605_01796.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.StrongLaw

/-!
# Limitwise Calibration: Unbiasedness, Variance, and Consistency of CSR

Probabilistic theory of the Calibrated Size Ratio under perfect limitwise calibration
(`arXiv:2605.01796v1`): measurability, discrete-atom conditional calibration, automatic
integrability of $Z_i = (1 - \mathbf{1}[\hat{Y}_i = Y_i]) / (1 - \mathrm{Conf}_i)$ for
$\mathrm{Conf}_i < 1$, conditional and finite-sample unbiasedness $\mathbb{E}_P[\mathrm{CSR}] = 1$,
strong-law convergence $\mathrm{CSR}_N \to 1$, extended-real and $L^2$ variance identities via
conditional Bernoulli variance and the law of total variance, consistency of the empirical plug-in
standard deviation $\hat{\sigma}_{\mathrm{CSR}}$, and intended-domain non-vacuity.

## Main declarations

- `Papers.arxiv_2605_01796.measurable_correctSampleRV`,
  `Papers.arxiv_2605_01796.measurable_csrTermRV`,
  `Papers.arxiv_2605_01796.condProb_correct_of_limitwiseCalibrated`,
  `Papers.arxiv_2605_01796.integrable_csrTermRV`
- `Papers.arxiv_2605_01796.condExp_csrTermRV_ae_eq_one`,
  `Papers.arxiv_2605_01796.integral_csrTermRV_eq_one`,
  `Papers.arxiv_2605_01796.integral_csrSampleRV_eq_one`,
  `Papers.arxiv_2605_01796.tendsto_sum_csrTermRV_div_ae_one`,
  `Papers.arxiv_2605_01796.tendsto_csrSampleRV_ae_one`
- `Papers.arxiv_2605_01796.evariance_csrTermRV_eq_lintegral_odds`,
  `Papers.arxiv_2605_01796.memLp_two_csrTermRV_iff_integrable_odds`,
  `Papers.arxiv_2605_01796.condVar_csrTermRV_ae_eq_odds`,
  `Papers.arxiv_2605_01796.variance_csrTermRV_eq_integral_odds`,
  `Papers.arxiv_2605_01796.variance_csrSampleRV`,
  `Papers.arxiv_2605_01796.stdDev_csrSampleRV`
- `Papers.arxiv_2605_01796.tendsto_sqrt_card_mul_csrEmpiricalStdDev_ae`,
  `Papers.arxiv_2605_01796.tendsto_csrEmpiricalStdDev_div_stdDev_ae`,
  `Papers.arxiv_2605_01796.exists_nontrivial_limitwiseCalibrated_sample`

## Source correspondence

- `BeyondECE.tex`, Definition `\label{def:limit_calibration}` and Eq.
  `\label{eq:pointwise_calibration}` (lines 205--213)
- `BeyondECE.tex`, Proposition `\label{theorem:PerfectCal_is_CSR_one_limitwise}` (lines 584--613)
- `BeyondECE.tex`, Proposition `\label{theorem:std_csr_under_perfect_limitwise}` (lines 220--225
  and 657--675)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01796

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Section 1: Measurability, Discrete-Atom Bridge, and Automatic Integrability -/

private lemma csrTermRV_apply {Ω κ : Type*} (y yHat : Ω → κ) (conf : Ω → ℝ) (ω : Ω) :
    csrTermRV y yHat conf ω = (1 - correctSampleRV y yHat ω) / (1 - conf ω) :=
  congrFun (csrTermRV_def y yHat conf) ω

private lemma measurableSet_diagonal_eq {κ : Type*} [MeasurableSpace κ] [Countable κ]
    [MeasurableSingletonClass κ] : MeasurableSet {p : κ × κ | p.1 = p.2} := by
  have h_eq : {p : κ × κ | p.1 = p.2} = ⋃ k : κ, ({k} : Set κ) ×ˢ ({k} : Set κ) := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨a, rfl, h.symm⟩, fun ⟨_, ha, hb⟩ ↦ ha.trans hb.symm⟩
  exact h_eq ▸ MeasurableSet.iUnion fun k ↦
    (measurableSet_singleton k).prod (measurableSet_singleton k)

private noncomputable def csrTermMap {κ : Type*} (p : κ × κ × ℝ) : ℝ :=
  (1 - ({q : κ × κ | q.1 = q.2}.indicator (1 : κ × κ → ℝ) (p.1, p.2.1))) / (1 - p.2.2)

private lemma measurable_csrTermMap {κ : Type*} [MeasurableSpace κ] [Countable κ]
    [MeasurableSingletonClass κ] : Measurable (csrTermMap (κ := κ)) :=
  (measurable_const.sub ((measurable_const.indicator measurableSet_diagonal_eq).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).div
    (measurable_const.sub (measurable_snd.comp measurable_snd))

private lemma csrTermRV_eq_comp_csrTermMap {Ω κ : Type*} (y yHat : Ω → κ) (conf : Ω → ℝ) :
    csrTermRV y yHat conf = fun ω ↦ csrTermMap (yHat ω, y ω, conf ω) := by
  ext ω; rw [csrTermRV_apply, correctSampleRV_def]
  simp only [csrTermMap, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

private lemma measurable_oddsMap {κ : Type*} [MeasurableSpace κ] :
    Measurable (fun p : κ × κ × ℝ ↦ p.2.2 / (1 - p.2.2)) :=
  (measurable_snd.comp measurable_snd).div
    (measurable_const.sub (measurable_snd.comp measurable_snd))

private lemma iIndepFun_odds {Ω ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ]
    {P : Measure Ω} {Y YHat : ι → Ω → κ} {Conf : ι → Ω → ℝ}
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) :
    iIndepFun (fun i ω ↦ Conf i ω / (1 - Conf i ω)) P :=
  hCal.indep.comp (fun _ p ↦ p.2.2 / (1 - p.2.2)) (fun _ ↦ measurable_oddsMap)

private lemma identDistrib_odds {Ω ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ]
    {P : Measure Ω} {Y YHat : ι → Ω → κ} {Conf : ι → Ω → ℝ}
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) (i j : ι) :
    IdentDistrib (fun ω ↦ Conf i ω / (1 - Conf i ω))
      (fun ω ↦ Conf j ω / (1 - Conf j ω)) P P :=
  (hCal.ident i j).comp measurable_oddsMap

private noncomputable def confTruncSet {Ω : Type*} (conf : Ω → ℝ) (n : ℕ) : Set Ω :=
  conf ⁻¹' Set.Iic (1 - 1 / ((n : ℝ) + 1))

private lemma measurableSet_comap_confTruncSet {Ω : Type*} (conf : Ω → ℝ) (n : ℕ) :
    MeasurableSet[MeasurableSpace.comap conf inferInstance] (confTruncSet conf n) :=
  ⟨Set.Iic (1 - 1 / ((n : ℝ) + 1)), measurableSet_Iic, rfl⟩

private lemma inv_one_sub_le_on_confTruncSet {Ω : Type*} {conf : Ω → ℝ} {n : ℕ} {ω : Ω}
    (hω : ω ∈ confTruncSet conf n) : (1 - conf ω)⁻¹ ≤ (n : ℝ) + 1 := by
  simp only [confTruncSet, Set.mem_preimage, Set.mem_Iic] at hω
  simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (by linarith)

private lemma stronglyMeasurable_comap_conf_inv {Ω : Type*} (conf : Ω → ℝ) :
    StronglyMeasurable[MeasurableSpace.comap conf inferInstance] (fun ω ↦ (1 - conf ω)⁻¹) :=
  ((measurable_const.sub measurable_id).inv.stronglyMeasurable).comp_measurable
    (measurable_iff_comap_le.mpr le_rfl)

private lemma integrable_indicator_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hnn : ∀ ω ∈ A, 0 ≤ f ω) (hle : ∀ ω ∈ A, f ω ≤ C) :
    Integrable (A.indicator f) P := by
  refine Integrable.of_bound (hf.indicator hA).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hnn ω hω)]; exact hle ω hω
  · rw [Set.indicator_of_notMem hω, norm_zero]; exact hC

private lemma lintegral_ofReal_eq_iSup_confTruncSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {conf : Ω → ℝ} (hconf : Measurable conf) (hStrict : ∀ ω, conf ω < 1)
    (f : Ω → ℝ) (hf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) =
      ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((confTruncSet conf n).indicator f ω) ∂P := by
  let fn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal ((confTruncSet conf n).indicator f ω)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦ ENNReal.measurable_ofReal.comp
    (hf.indicator (hconf.comap_le _ (measurableSet_comap_confTruncSet conf n)))
  have hfn_mono : Monotone fn := fun a b hab ω ↦
    ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator_of_subset (fun _ hω ↦ by
      simp only [confTruncSet, Set.mem_preimage, Set.mem_Iic] at hω ⊢
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (a : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hab 1 : (a : ℝ) + 1 ≤ (b : ℝ) + 1)]) hf_nn ω)
  have hfn_sup : ∀ ω, ENNReal.ofReal (f ω) = ⨆ n : ℕ, fn n ω := fun ω ↦ by
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (sub_pos.mpr (hStrict ω))
    have hmem : ω ∈ confTruncSet conf n₀ := by
      simp only [confTruncSet, Set.mem_preimage, Set.mem_Iic]; linarith
    refine le_antisymm (le_trans (by simp [fn, hmem]) (le_iSup (fun n ↦ fn n ω) n₀))
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
    by_cases hω : ω ∈ confTruncSet conf n <;> simp [hω, hf_nn ω]
  rw [lintegral_congr hfn_sup, lintegral_iSup hfn_meas hfn_mono]

private lemma correctSampleRV_bounds {Ω ι κ : Type*} (Y YHat : ι → Ω → κ) (i : ι) (ω : Ω) :
    0 ≤ correctSampleRV (Y i) (YHat i) ω ∧ correctSampleRV (Y i) (YHat i) ω ≤ 1 ∧
      (1 - correctSampleRV (Y i) (YHat i) ω) ^ 2 = 1 - correctSampleRV (Y i) (YHat i) ω := by
  rw [correctSampleRV_apply_eq_correctInd]
  exact ⟨correctInd_nonneg _ _ i, correctInd_le_one _ _ i, one_sub_correctInd_sq _ _ i⟩

private lemma csrTermRV_nonneg {Ω ι κ : Type*} (Y YHat : ι → Ω → κ) {Conf : ι → Ω → ℝ} {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) (ω : Ω) :
    0 ≤ csrTermRV (Y i) (YHat i) (Conf i) ω := by
  rw [csrTermRV_apply]
  exact div_nonneg (by linarith [(correctSampleRV_bounds Y YHat i ω).2.1])
    (sub_nonneg.mpr (hStrict ω).le)

private lemma csrTermRV_le_on_confTruncSet {Ω ι κ : Type*} (Y YHat : ι → Ω → κ)
    {Conf : ι → Ω → ℝ} {i : ι} (hStrict : ∀ ω, Conf i ω < 1) {n : ℕ} {ω : Ω}
    (hω : ω ∈ confTruncSet (Conf i) n) :
    csrTermRV (Y i) (YHat i) (Conf i) ω ≤ (n : ℝ) + 1 := by
  rw [csrTermRV_apply, div_eq_mul_inv]
  exact (mul_le_mul (by linarith [(correctSampleRV_bounds Y YHat i ω).1])
    (inv_one_sub_le_on_confTruncSet hω) (inv_nonneg.mpr (sub_nonneg.mpr (hStrict ω).le))
    zero_le_one).trans_eq (one_mul _)

section SingleSample

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ] [Countable κ]
  [MeasurableSingletonClass κ] {P : Measure Ω} {Y YHat : ι → Ω → κ} {Conf : ι → Ω → ℝ}

/-- Under perfect limitwise calibration on a countable class space with measurable singletons,
each correctness indicator random variable $\mathbf{1}[\hat{Y}_i = Y_i]$ is measurable. -/
theorem measurable_correctSampleRV (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (i : ι) : Measurable (correctSampleRV (Y i) (YHat i)) :=
  correctSampleRV_def (Y i) (YHat i) ▸ measurable_const.indicator
    (measurableSet_diagonal_eq.preimage ((hCal.measurable_yHat i).prodMk (hCal.measurable_y i)))

/-- Under perfect limitwise calibration on a countable class space with measurable singletons,
each single-sample CSR random variable $Z_i = (1 - \mathbf{1}[\hat{Y}_i = Y_i]) /
(1 - \mathrm{Conf}_i)$ is measurable. -/
theorem measurable_csrTermRV (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) (i : ι) :
    Measurable (csrTermRV (Y i) (YHat i) (Conf i)) :=
  csrTermRV_eq_comp_csrTermMap (Y i) (YHat i) (Conf i) ▸ measurable_csrTermMap.comp
    ((hCal.measurable_yHat i).prodMk ((hCal.measurable_y i).prodMk (hCal.measurable_conf i)))

private lemma integrable_correctSampleRV (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (i : ι) : Integrable (correctSampleRV (Y i) (YHat i)) P := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  simpa using integrable_indicator_of_le (P := P) MeasurableSet.univ
    (measurable_correctSampleRV hCal i) zero_le_one
    (fun ω _ ↦ (correctSampleRV_bounds Y YHat i ω).1)
    (fun ω _ ↦ (correctSampleRV_bounds Y YHat i ω).2.1)

private lemma condExp_mul_one_sub_correctSampleRV
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) (i : ι) {f : Ω → ℝ}
    (hf : StronglyMeasurable[MeasurableSpace.comap (Conf i) inferInstance] f)
    (hInt : Integrable (f * fun ω ↦ 1 - correctSampleRV (Y i) (YHat i) ω) P) :
    P[f * fun ω ↦ 1 - correctSampleRV (Y i) (YHat i) ω |
        MeasurableSpace.comap (Conf i) inferInstance] =ᵐ[P] fun ω ↦ f ω * (1 - Conf i ω) := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  let g : Ω → ℝ := fun ω ↦ 1 - correctSampleRV (Y i) (YHat i) ω
  have hconst := condExp_const (μ := P) (hCal.measurable_conf i).comap_le (1 : ℝ)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hInt
      ((integrable_const (1 : ℝ)).sub (integrable_correctSampleRV hCal i)),
    condExp_sub (integrable_const (1 : ℝ)) (integrable_correctSampleRV hCal i)
      (MeasurableSpace.comap (Conf i) inferInstance),
    hCal.condExp_correct i] with ω hω₁ hω₂ hω₃
  change (P[f * g | MeasurableSpace.comap (Conf i) inferInstance]) ω = f ω * (1 - Conf i ω)
  have hg_cond : (P[g | MeasurableSpace.comap (Conf i) inferInstance]) ω = 1 - Conf i ω := by
    change (P[(fun _ : Ω ↦ (1 : ℝ)) - correctSampleRV (Y i) (YHat i) |
      MeasurableSpace.comap (Conf i) inferInstance]) ω = 1 - Conf i ω
    rw [hω₂, Pi.sub_apply, hconst, hω₃]
  rw [hω₁, Pi.mul_apply, hg_cond]

/-- Discrete-atom calibration bridge: under perfect limitwise calibration, at every confidence
value $c \in \mathbb{R}$ with $P(\mathrm{Conf}_i = c) \neq 0$,
$P(\hat{Y}_i = Y_i \wedge \mathrm{Conf}_i = c) / P(\mathrm{Conf}_i = c) = c$. -/
theorem condProb_correct_of_limitwiseCalibrated
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) (i : ι) {c : ℝ}
    (hc : P (Conf i ⁻¹' {c}) ≠ 0) :
    P.real {ω | YHat i ω = Y i ω ∧ Conf i ω = c} / P.real (Conf i ⁻¹' {c}) = c := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  have hm := (hCal.measurable_conf i).comap_le
  let s : Set Ω := Conf i ⁻¹' {c}
  have hs_m : MeasurableSet[MeasurableSpace.comap (Conf i) inferInstance] s :=
    ⟨{c}, measurableSet_singleton c, rfl⟩
  have hs : MeasurableSet s := hm s hs_m
  have ht : MeasurableSet {ω : Ω | YHat i ω = Y i ω} :=
    measurableSet_diagonal_eq.preimage ((hCal.measurable_yHat i).prodMk (hCal.measurable_y i))
  have hcond := setIntegral_condExp hm (integrable_correctSampleRV hCal i) hs_m
  rw [setIntegral_congr_ae hs ((hCal.condExp_correct i).mono fun ω hω _ ↦ hω),
    setIntegral_congr_fun hs fun ω hω ↦ hω, setIntegral_const, smul_eq_mul, mul_comm,
    correctSampleRV_def, setIntegral_indicator ht, Pi.one_def, setIntegral_const, smul_eq_mul,
    mul_one] at hcond
  have hset : s ∩ {ω : Ω | YHat i ω = Y i ω} = {ω | YHat i ω = Y i ω ∧ Conf i ω = c} := by
    ext ω; simp [s, and_comm]
  rw [hset] at hcond
  have hreal_ne : P.real s ≠ 0 := by
    rw [Measure.real, ne_eq, ENNReal.toReal_eq_zero_iff, not_or]
    exact ⟨hc, measure_ne_top P s⟩
  exact (div_eq_iff hreal_ne).mpr hcond.symm

private lemma integrable_indicator_confTruncSet_csrTermRV
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) (n : ℕ) :
    Integrable ((confTruncSet (Conf i) n).indicator (csrTermRV (Y i) (YHat i) (Conf i))) P := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  exact integrable_indicator_of_le
    ((hCal.measurable_conf i).comap_le _ (measurableSet_comap_confTruncSet (Conf i) n))
    (measurable_csrTermRV hCal i) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    (fun ω _ ↦ csrTermRV_nonneg Y YHat hStrict ω)
    fun _ hω ↦ csrTermRV_le_on_confTruncSet Y YHat hStrict hω

/-- Automatic integrability of `csrTermRV`: under perfect limitwise calibration with
$\mathrm{Conf}_i(\omega) < 1$ everywhere, $Z_i = (1 - \mathbf{1}[\hat{Y}_i = Y_i]) /
(1 - \mathrm{Conf}_i)$ is $P$-integrable without any uniform upper bound away from $1$ on
$\mathrm{Conf}_i$. -/
theorem integrable_csrTermRV (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) :
    Integrable (csrTermRV (Y i) (YHat i) (Conf i)) P := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  have hm := (hCal.measurable_conf i).comap_le
  have hZ_meas : Measurable (csrTermRV (Y i) (YHat i) (Conf i)) := measurable_csrTermRV hCal i
  have hZ_nn : ∀ ω, 0 ≤ csrTermRV (Y i) (YHat i) (Conf i) ω := csrTermRV_nonneg Y YHat hStrict
  refine ⟨hZ_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hZ_nn ω),
    lintegral_ofReal_eq_iSup_confTruncSet P (hCal.measurable_conf i) hStrict _ hZ_meas hZ_nn]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) ENNReal.one_lt_top
  let w : Ω → ℝ := (confTruncSet (Conf i) n).indicator (fun ω ↦ (1 - Conf i ω)⁻¹)
  have hwg_eq : (confTruncSet (Conf i) n).indicator (csrTermRV (Y i) (YHat i) (Conf i)) =
      w * fun ω ↦ 1 - correctSampleRV (Y i) (YHat i) ω := by
    ext ω; by_cases hω : ω ∈ confTruncSet (Conf i) n <;>
      simp [w, hω, csrTermRV_apply, div_eq_inv_mul]
  have hcond : P[(confTruncSet (Conf i) n).indicator (csrTermRV (Y i) (YHat i) (Conf i)) |
      MeasurableSpace.comap (Conf i) inferInstance] =ᵐ[P]
        (confTruncSet (Conf i) n).indicator 1 := by
    rw [hwg_eq]
    filter_upwards [condExp_mul_one_sub_correctSampleRV hCal i
      ((stronglyMeasurable_comap_conf_inv (Conf i)).indicator
        (measurableSet_comap_confTruncSet (Conf i) n))
      (hwg_eq ▸ integrable_indicator_confTruncSet_csrTermRV hCal hStrict n)] with ω hω
    rw [hω]
    by_cases hA : ω ∈ confTruncSet (Conf i) n
    · simp only [Set.indicator_of_mem hA, Pi.one_apply]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hStrict ω).ne')
    · simp only [Set.indicator_of_notMem hA, zero_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_indicator_confTruncSet_csrTermRV hCal hStrict n)
    (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun ω' _ ↦ hZ_nn ω') ω),
    ← integral_condExp hm, integral_congr_ae hcond,
    integral_indicator (hm _ (measurableSet_comap_confTruncSet (Conf i) n)), Pi.one_def,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.ofReal_le_one.mpr
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm))

/-! ### Section 2: Conditional Expectation and Single-Sample Moment Identities -/

/-- Conditional unbiasedness of each CSR summand: under perfect limitwise calibration with
$\mathrm{Conf}_i(\omega) < 1$ everywhere, $\mathbb{E}_P[Z_i \mid \mathrm{Conf}_i] = 1$ almost
surely. -/
theorem condExp_csrTermRV_ae_eq_one (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) :
    P[csrTermRV (Y i) (YHat i) (Conf i) |
        MeasurableSpace.comap (Conf i) inferInstance] =ᵐ[P] 1 := by
  have hfg_eq : csrTermRV (Y i) (YHat i) (Conf i) =
      (fun ω ↦ (1 - Conf i ω)⁻¹) * fun ω ↦ 1 - correctSampleRV (Y i) (YHat i) ω := by
    ext ω; simp only [csrTermRV_apply, Pi.mul_apply, div_eq_inv_mul]
  rw [hfg_eq]
  filter_upwards [condExp_mul_one_sub_correctSampleRV hCal i
    (stronglyMeasurable_comap_conf_inv (Conf i))
    (hfg_eq ▸ integrable_csrTermRV hCal hStrict)] with ω hω
  rw [hω, Pi.one_apply]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (hStrict ω).ne')

/-- Single-sample CSR expectation: under perfect limitwise calibration with
$\mathrm{Conf}_i(\omega) < 1$ everywhere, $\mathbb{E}_P[Z_i] = 1$. -/
theorem integral_csrTermRV_eq_one (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) :
    ∫ ω, csrTermRV (Y i) (YHat i) (Conf i) ω ∂P = 1 := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  rw [← integral_condExp (hCal.measurable_conf i).comap_le,
    integral_congr_ae (condExp_csrTermRV_ae_eq_one hCal hStrict), Pi.one_def, integral_const,
    probReal_univ, one_smul]

/-- Extended-real variance of a single CSR summand: under perfect limitwise calibration with
$\mathrm{Conf}_i(\omega) < 1$ everywhere (and with no extra integrability assumptions),
`evariance` of $Z_i$ equals the Lebesgue integral of `ENNReal.ofReal` applied to
$\mathrm{Conf}_i(\omega) / (1 - \mathrm{Conf}_i(\omega))$. -/
theorem evariance_csrTermRV_eq_lintegral_odds
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) :
    evariance (csrTermRV (Y i) (YHat i) (Conf i)) P =
      ∫⁻ ω, ENNReal.ofReal (Conf i ω / (1 - Conf i ω)) ∂P := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  have hm := (hCal.measurable_conf i).comap_le
  have hZ_meas : Measurable (csrTermRV (Y i) (YHat i) (Conf i)) := measurable_csrTermRV hCal i
  have hodds_meas : Measurable (fun ω ↦ Conf i ω / (1 - Conf i ω)) :=
    (hCal.measurable_conf i).div (measurable_const.sub (hCal.measurable_conf i))
  have hodds_nn : ∀ ω, 0 ≤ Conf i ω / (1 - Conf i ω) := fun ω ↦
    div_nonneg (hCal.conf_mem_Icc i ω).1 (sub_nonneg.mpr (hStrict ω).le)
  rw [evariance_eq_lintegral_ofReal, integral_csrTermRV_eq_one hCal hStrict,
    lintegral_ofReal_eq_iSup_confTruncSet P (hCal.measurable_conf i) hStrict
      (fun ω ↦ (csrTermRV (Y i) (YHat i) (Conf i) ω - 1) ^ 2)
      ((hZ_meas.sub measurable_const).pow_const 2) (fun _ ↦ sq_nonneg _),
    lintegral_ofReal_eq_iSup_confTruncSet P (hCal.measurable_conf i) hStrict
      (fun ω ↦ Conf i ω / (1 - Conf i ω)) hodds_meas hodds_nn]
  refine iSup_congr fun n ↦ ?_
  let A : Set Ω := confTruncSet (Conf i) n
  have hAm := measurableSet_comap_confTruncSet (Conf i) n
  have hA : MeasurableSet A := hm A hAm
  let u : Ω → ℝ := A.indicator fun ω ↦ ((1 - Conf i ω)⁻¹) ^ 2 - 2 * (1 - Conf i ω)⁻¹
  have hu_sm : StronglyMeasurable[MeasurableSpace.comap (Conf i) inferInstance] u :=
    (((stronglyMeasurable_comap_conf_inv (Conf i)).pow 2).sub
      ((stronglyMeasurable_comap_conf_inv (Conf i)).const_smul (2 : ℝ))).indicator hAm
  have hlhs_int : Integrable (A.indicator fun ω ↦
      (csrTermRV (Y i) (YHat i) (Conf i) ω - 1) ^ 2) P :=
    integrable_indicator_of_le hA ((hZ_meas.sub measurable_const).pow_const 2)
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 2) (fun _ _ ↦ sq_nonneg _) fun ω hω ↦ by
        nlinarith [csrTermRV_nonneg Y YHat hStrict ω,
          csrTermRV_le_on_confTruncSet Y YHat hStrict hω]
  have hrhs_int : Integrable (A.indicator fun ω ↦ Conf i ω / (1 - Conf i ω)) P :=
    integrable_indicator_of_le hA hodds_meas (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      (fun ω _ ↦ hodds_nn ω) fun ω hω ↦ by
        rw [div_eq_mul_inv]
        nlinarith [(hCal.conf_mem_Icc i ω).1, (hCal.conf_mem_Icc i ω).2,
          inv_one_sub_le_on_confTruncSet hω, inv_nonneg.mpr (sub_nonneg.mpr (hStrict ω).le)]
  have h1_int : Integrable (A.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hA
  have hdecomp : (u * fun ω ↦ 1 - correctSampleRV (Y i) (YHat i) ω) =
      (A.indicator fun ω ↦ (csrTermRV (Y i) (YHat i) (Conf i) ω - 1) ^ 2) -
        A.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases hω : ω ∈ A
    · simp only [u, Pi.mul_apply, Pi.sub_apply, Set.indicator_of_mem hω, Pi.one_apply,
        csrTermRV_apply, div_eq_mul_inv]
      linear_combination -((1 - Conf i ω)⁻¹ ^ 2) * (correctSampleRV_bounds Y YHat i ω).2.2
    · simp [u, hω]
  have hint_eq : ∫ ω, A.indicator (fun ω' ↦ (csrTermRV (Y i) (YHat i) (Conf i) ω' - 1) ^ 2) ω ∂P =
      ∫ ω, A.indicator (fun ω' ↦ Conf i ω' / (1 - Conf i ω')) ω ∂P := by
    have hsub_eq := integral_sub' hlhs_int h1_int
    rw [← hdecomp, ← integral_condExp hm] at hsub_eq
    have hcond := integral_congr_ae
      (condExp_mul_one_sub_correctSampleRV hCal i hu_sm (hdecomp.symm ▸ hlhs_int.sub h1_int))
    have hpoint : (fun ω ↦ u ω * (1 - Conf i ω)) =
        (A.indicator fun ω ↦ Conf i ω / (1 - Conf i ω)) - A.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hω : ω ∈ A
      · simp only [u, Pi.sub_apply, Set.indicator_of_mem hω, Pi.one_apply]
        have hne : 1 - Conf i ω ≠ 0 := sub_ne_zero.mpr (hStrict ω).ne'
        field_simp [hne]; ring
      · simp [u, hω]
    rw [hpoint, integral_sub' hrhs_int h1_int] at hcond
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int
    (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω),
    ← ofReal_integral_eq_lintegral_ofReal hrhs_int
    (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun ω' _ ↦ hodds_nn ω') ω), hint_eq]

/-- Square-integrability characterization of `csrTermRV`: under perfect limitwise calibration with
$\mathrm{Conf}_i(\omega) < 1$ everywhere, $Z_i \in L^2(P)$ if and only if
$\omega \mapsto \mathrm{Conf}_i(\omega) / (1 - \mathrm{Conf}_i(\omega))$ is $P$-integrable. -/
theorem memLp_two_csrTermRV_iff_integrable_odds
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) :
    MemLp (csrTermRV (Y i) (YHat i) (Conf i)) 2 P ↔
      Integrable (fun ω ↦ Conf i ω / (1 - Conf i ω)) P := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  rw [← evariance_lt_top_iff_memLp (measurable_csrTermRV hCal i).aestronglyMeasurable,
    evariance_csrTermRV_eq_lintegral_odds hCal hStrict]
  have hodds_meas : Measurable (fun ω ↦ Conf i ω / (1 - Conf i ω)) :=
    (hCal.measurable_conf i).div (measurable_const.sub (hCal.measurable_conf i))
  have hodds_nn : ∀ ω, 0 ≤ Conf i ω / (1 - Conf i ω) := fun ω ↦
    div_nonneg (hCal.conf_mem_Icc i ω).1 (sub_nonneg.mpr (hStrict ω).le)
  rw [lintegral_congr fun ω ↦ (Real.eNorm_of_nonneg (hodds_nn ω)).symm]
  exact ⟨fun hfin ↦ ⟨hodds_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr hfin⟩,
    fun hint ↦ hasFiniteIntegral_iff_eNorm.mp hint.2⟩

/-- Conditional Bernoulli variance of a single CSR summand: under perfect limitwise calibration
with $\mathrm{Conf}_i(\omega) < 1$ everywhere and $Z_i \in L^2(P)$,
$\mathrm{Var}_P(Z_i \mid \mathrm{Conf}_i) = \mathrm{Conf}_i / (1 - \mathrm{Conf}_i)$ almost
surely. -/
theorem condVar_csrTermRV_ae_eq_odds
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) (hMem : MemLp (csrTermRV (Y i) (YHat i) (Conf i)) 2 P) :
    condVar (MeasurableSpace.comap (Conf i) inferInstance)
        (csrTermRV (Y i) (YHat i) (Conf i)) P =ᵐ[P]
      fun ω ↦ Conf i ω / (1 - Conf i ω) := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  let f2 : Ω → ℝ := fun ω ↦ ((1 - Conf i ω)⁻¹) ^ 2
  have hZ2_eq : csrTermRV (Y i) (YHat i) (Conf i) ^ 2 =
      f2 * fun ω ↦ 1 - correctSampleRV (Y i) (YHat i) ω := by
    ext ω; dsimp only [Pi.pow_apply, Pi.mul_apply, f2]
    rw [csrTermRV_apply, div_pow, (correctSampleRV_bounds Y YHat i ω).2.2, div_eq_inv_mul,
      ← inv_pow]
  have hZ2_cond : P[csrTermRV (Y i) (YHat i) (Conf i) ^ 2 |
      MeasurableSpace.comap (Conf i) inferInstance] =ᵐ[P] fun ω ↦ f2 ω * (1 - Conf i ω) :=
    hZ2_eq.symm ▸ condExp_mul_one_sub_correctSampleRV hCal i
      ((stronglyMeasurable_comap_conf_inv (Conf i)).pow 2) (hZ2_eq ▸ hMem.integrable_sq)
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (hCal.measurable_conf i).comap_le hMem,
    hZ2_cond, condExp_csrTermRV_ae_eq_one hCal hStrict] with ω hvar hsq hmean
  rw [hvar, Pi.sub_apply, Pi.pow_apply, hsq, hmean, Pi.one_apply]; dsimp only [f2]
  have hne : 1 - Conf i ω ≠ 0 := sub_ne_zero.mpr (hStrict ω).ne'
  field_simp [hne]; ring

/-- Unconditional single-sample CSR variance via the law of total variance: under perfect
limitwise calibration with $\mathrm{Conf}_i(\omega) < 1$ everywhere and integrable confidence
odds, $\mathrm{Var}_P(Z_i) = \mathbb{E}_P[\mathrm{Conf}_i / (1 - \mathrm{Conf}_i)]$. -/
theorem variance_csrTermRV_eq_integral_odds
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) {i : ι}
    (hStrict : ∀ ω, Conf i ω < 1) (hInt : Integrable (fun ω ↦ Conf i ω / (1 - Conf i ω)) P) :
    variance (csrTermRV (Y i) (YHat i) (Conf i)) P =
      ∫ ω, Conf i ω / (1 - Conf i ω) ∂P := by
  have _ : IsProbabilityMeasure P := hCal.isProb
  have hMem := (memLp_two_csrTermRV_iff_integrable_odds hCal hStrict).mpr hInt
  have htot := integral_condVar_add_variance_condExp (hCal.measurable_conf i).comap_le hMem
  have hvar_cond : variance (P[csrTermRV (Y i) (YHat i) (Conf i) |
      MeasurableSpace.comap (Conf i) inferInstance]) P = 0 := by
    rw [variance_congr (condExp_csrTermRV_ae_eq_one hCal hStrict), Pi.one_def,
      ← covariance_self aemeasurable_const, covariance_const_left]
  rw [hvar_cond, add_zero] at htot
  exact htot.symm.trans (integral_congr_ae (condVar_csrTermRV_ae_eq_odds hCal hStrict hMem))

private lemma iIndepFun_csrTermRV (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) :
    iIndepFun (fun i ↦ csrTermRV (Y i) (YHat i) (Conf i)) P := by
  have heq : (fun i ↦ csrTermRV (Y i) (YHat i) (Conf i)) =
      fun i ↦ csrTermMap ∘ fun ω ↦ (YHat i ω, Y i ω, Conf i ω) := by
    ext i ω; rw [csrTermRV_eq_comp_csrTermMap, Function.comp_apply]
  exact heq ▸ hCal.indep.comp (fun _ ↦ csrTermMap) (fun _ ↦ measurable_csrTermMap)

private lemma identDistrib_csrTermRV (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (i j : ι) :
    IdentDistrib (csrTermRV (Y i) (YHat i) (Conf i)) (csrTermRV (Y j) (YHat j) (Conf j)) P P := by
  rw [csrTermRV_eq_comp_csrTermMap, csrTermRV_eq_comp_csrTermMap]
  exact (hCal.ident i j).comp measurable_csrTermMap

end SingleSample

/-! ### Section 3: Finite-Sample Moments and Strong-Law Asymptotics -/

section FiniteSample

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ] [Countable κ]
  [MeasurableSingletonClass κ] [Fintype ι] {P : Measure Ω}
  {Y YHat : ι → Ω → κ} {Conf : ι → Ω → ℝ}

/-- Finite-sample unbiasedness of the Calibrated Size Ratio: on any nonempty finite sample index
type `ι`, perfect limitwise calibration with $\mathrm{Conf}_i(\omega) < 1$ everywhere implies
$\mathbb{E}_P[\mathrm{CSR}] = 1$. -/
theorem integral_csrSampleRV_eq_one [Nonempty ι]
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) (hStrict : ∀ i ω, Conf i ω < 1) :
    ∫ ω, csrSampleRV Y YHat Conf ω ∂P = 1 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [funext (csrSampleRV_eq_sum_csrTermRV Y YHat Conf), integral_div,
    integral_finsetSum Finset.univ (fun i _ ↦ integrable_csrTermRV hCal (hStrict i)),
    Finset.sum_congr rfl (fun i _ ↦ integral_csrTermRV_eq_one hCal (hStrict i)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hN]

/-- Finite-sample variance of the Calibrated Size Ratio: on a finite sample index type `ι` with
base sample `i₀`, under perfect limitwise calibration with $\mathrm{Conf}_i(\omega) < 1$
everywhere and integrable confidence odds at `i₀`,
$\mathrm{Var}_P(\mathrm{CSR}) = \frac{1}{|\iota|}\,\mathbb{E}_P[\mathrm{Conf}_{i_0} /
(1 - \mathrm{Conf}_{i_0})]$. -/
theorem variance_csrSampleRV (i₀ : ι) (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (hStrict : ∀ i ω, Conf i ω < 1)
    (hInt : Integrable (fun ω ↦ Conf i₀ ω / (1 - Conf i₀ ω)) P) :
    variance (csrSampleRV Y YHat Conf) P =
      (1 / (Fintype.card ι : ℝ)) * ∫ ω, Conf i₀ ω / (1 - Conf i₀ ω) ∂P := by
  have _ : Nonempty ι := ⟨i₀⟩
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Z : ι → Ω → ℝ := fun i ↦ csrTermRV (Y i) (YHat i) (Conf i)
  have hInt_i : ∀ i, Integrable (fun ω ↦ Conf i ω / (1 - Conf i ω)) P :=
    fun i ↦ (identDistrib_odds hCal i i₀).integrable_iff.mpr hInt
  have hMem : ∀ i, MemLp (Z i) 2 P :=
    fun i ↦ (memLp_two_csrTermRV_iff_integrable_odds hCal (hStrict i)).mpr (hInt_i i)
  have heq : csrSampleRV Y YHat Conf =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * (∑ i ∈ Finset.univ, Z i) ω := by
    ext ω; rw [csrSampleRV_eq_sum_csrTermRV, Finset.sum_apply, div_eq_inv_mul]
  rw [heq, variance_const_mul, IndepFun.variance_sum (fun i _ ↦ hMem i)
    (fun i _ j _ hij ↦ (iIndepFun_csrTermRV hCal).indepFun hij)]
  have hterm : ∀ i, variance (Z i) P = ∫ ω, Conf i₀ ω / (1 - Conf i₀ ω) ∂P := fun i ↦
    (variance_csrTermRV_eq_integral_odds hCal (hStrict i) (hInt_i i)).trans
      (identDistrib_odds hCal i i₀).integral_eq
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hN]

/-- Standard deviation of the finite-sample Calibrated Size Ratio under perfect limitwise
calibration: $\sigma_{\mathrm{CSR}} = \sqrt{\frac{1}{|\iota|}\,\mathbb{E}_P[
\mathrm{Conf}_{i_0} / (1 - \mathrm{Conf}_{i_0})]}$. -/
theorem stdDev_csrSampleRV (i₀ : ι) (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (hStrict : ∀ i ω, Conf i ω < 1)
    (hInt : Integrable (fun ω ↦ Conf i₀ ω / (1 - Conf i₀ ω)) P) :
    Real.sqrt (variance (csrSampleRV Y YHat Conf) P) =
      Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∫ ω, Conf i₀ ω / (1 - Conf i₀ ω) ∂P) :=
  congrArg Real.sqrt (variance_csrSampleRV i₀ hCal hStrict hInt)

end FiniteSample

section Asymptotics

/-- Strong-law consistency of the scaled empirical CSR standard deviation: along an i.i.d.
sequence indexed by $\mathbb{N}$ under perfect limitwise calibration with integrable confidence
odds $\mathrm{Conf}_0 / (1 - \mathrm{Conf}_0)$, $\sqrt{N + 1}\,\hat{\sigma}_{\mathrm{CSR}} \to
\sqrt{\mathbb{E}_P[\mathrm{Conf}_0 / (1 - \mathrm{Conf}_0)]}$ almost surely as $N \to \infty$. -/
theorem tendsto_sqrt_card_mul_csrEmpiricalStdDev_ae {Ω κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace κ] {P : Measure Ω} {Y YHat : ℕ → Ω → κ} {Conf : ℕ → Ω → ℝ}
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (hInt : Integrable (fun ω ↦ Conf 0 ω / (1 - Conf 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      Real.sqrt (N + 1 : ℝ) * csrEmpiricalStdDev (fun i : Fin (N + 1) ↦ Conf i ω))
      atTop (𝓝 (Real.sqrt (∫ ω', Conf 0 ω' / (1 - Conf 0 ω') ∂P))) := by
  filter_upwards [strong_law_ae (fun n ω ↦ Conf n ω / (1 - Conf n ω)) hInt
    (fun _ _ hij ↦ (iIndepFun_odds hCal).indepFun hij)
    (fun n ↦ identDistrib_odds hCal n 0)] with ω hω
  refine ((Real.continuous_sqrt.tendsto _).comp (hω.comp (tendsto_add_atTop_nat 1))).congr
    fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [csrEmpiricalStdDev_def, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k ↦ Conf k ω / (1 - Conf k ω)) (N + 1),
    Nat.cast_add, Nat.cast_one, ← Real.sqrt_mul hNpos.le]
  congr 1; simp only [smul_eq_mul]; field_simp [hNpos.ne']

variable {Ω κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ] [Countable κ]
  [MeasurableSingletonClass κ] {P : Measure Ω} {Y YHat : ℕ → Ω → κ} {Conf : ℕ → Ω → ℝ}

/-- Strong law of large numbers for CSR partial averages: along an i.i.d. sequence indexed by
$\mathbb{N}$ under perfect limitwise calibration with $\mathrm{Conf}_n(\omega) < 1$ everywhere,
$\frac{1}{N} \sum_{i=0}^{N-1} Z_i(\omega) \to 1$ almost surely as $N \to \infty$. -/
theorem tendsto_sum_csrTermRV_div_ae_one (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (hStrict : ∀ n ω, Conf n ω < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (∑ i ∈ Finset.range N, csrTermRV (Y i) (YHat i) (Conf i) ω) / (N : ℝ)) atTop (𝓝 1) := by
  have hslln := strong_law_ae (fun n ↦ csrTermRV (Y n) (YHat n) (Conf n))
    (integrable_csrTermRV hCal (hStrict 0))
    (fun _ _ hij ↦ (iIndepFun_csrTermRV hCal).indepFun hij)
    (fun n ↦ identDistrib_csrTermRV hCal n 0)
  rw [integral_csrTermRV_eq_one hCal (hStrict 0)] at hslln
  filter_upwards [hslln] with ω hω
  exact hω.congr fun N ↦ by simp only [smul_eq_mul, div_eq_inv_mul]

/-- Strong-law consistency of the finite-sample `csrSampleRV` sequence: for an i.i.d. sequence
indexed by $\mathbb{N}$ under perfect limitwise calibration with $\mathrm{Conf}_n(\omega) < 1$
everywhere, the $(N + 1)$-sample CSR converges almost surely to $1$ as $N \to \infty$. -/
theorem tendsto_csrSampleRV_ae_one (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf)
    (hStrict : ∀ n ω, Conf n ω < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      csrSampleRV (fun i : Fin (N + 1) ↦ Y i) (fun i : Fin (N + 1) ↦ YHat i)
        (fun i : Fin (N + 1) ↦ Conf i) ω) atTop (𝓝 1) := by
  filter_upwards [tendsto_sum_csrTermRV_div_ae_one hCal hStrict] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [csrSampleRV_eq_sum_csrTermRV, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k ↦ csrTermRV (Y k) (YHat k) (Conf k) ω) (N + 1)]

/-- Relative consistency $\hat{\sigma}_{\mathrm{CSR}} / \sigma_{\mathrm{CSR}} \to 1$ almost
surely: under perfect limitwise calibration with $\mathrm{Conf}_n(\omega) < 1$ everywhere and
positive finite expected confidence odds, the empirical plug-in standard deviation is
asymptotically equivalent to the true finite-sample CSR standard deviation almost surely. -/
theorem tendsto_csrEmpiricalStdDev_div_stdDev_ae
    (hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf) (hStrict : ∀ n ω, Conf n ω < 1)
    (hInt : Integrable (fun ω ↦ Conf 0 ω / (1 - Conf 0 ω)) P)
    (hPos : 0 < ∫ ω', Conf 0 ω' / (1 - Conf 0 ω') ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      csrEmpiricalStdDev (fun i : Fin (N + 1) ↦ Conf i ω) /
        Real.sqrt (variance (csrSampleRV (fun i : Fin (N + 1) ↦ Y i)
          (fun i : Fin (N + 1) ↦ YHat i) (fun i : Fin (N + 1) ↦ Conf i)) P))
      atTop (𝓝 1) := by
  have hCalFin : ∀ N : ℕ, IsPerfectlyLimitwiseCalibrated P (fun i : Fin (N + 1) ↦ Y i)
      (fun i : Fin (N + 1) ↦ YHat i) (fun i : Fin (N + 1) ↦ Conf i) := fun _ ↦
    { isProb := hCal.isProb, measurable_y := fun i ↦ hCal.measurable_y i
      measurable_yHat := fun i ↦ hCal.measurable_yHat i
      measurable_conf := fun i ↦ hCal.measurable_conf i
      conf_mem_Icc := fun i ω ↦ hCal.conf_mem_Icc i ω
      indep := hCal.indep.precomp Fin.val_injective, ident := fun i j ↦ hCal.ident i j
      condExp_correct := fun i ↦ hCal.condExp_correct i }
  have hsqrt_ne : Real.sqrt (∫ ω', Conf 0 ω' / (1 - Conf 0 ω') ∂P) ≠ 0 :=
    (Real.sqrt_pos.mpr hPos).ne'
  filter_upwards [tendsto_sqrt_card_mul_csrEmpiricalStdDev_ae hCal hInt] with ω hω
  have hdiv := hω.div_const (Real.sqrt (∫ ω', Conf 0 ω' / (1 - Conf 0 ω') ∂P))
  rw [div_self hsqrt_ne] at hdiv
  refine hdiv.congr fun N ↦ ?_
  have hstd := stdDev_csrSampleRV (0 : Fin (N + 1)) (hCalFin N) (fun i ↦ hStrict i) hInt
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hstd
  rw [hstd, Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv]
  have hNsqrt_ne : Real.sqrt ((N : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change (Real.sqrt ((N : ℝ) + 1) * csrEmpiricalStdDev fun i : Fin (N + 1) ↦ Conf i ω) /
      Real.sqrt (∫ ω', Conf 0 ω' / (1 - Conf 0 ω') ∂P) =
    (csrEmpiricalStdDev fun i : Fin (N + 1) ↦ Conf i ω) /
      ((Real.sqrt ((N : ℝ) + 1))⁻¹ * Real.sqrt (∫ ω', Conf 0 ω' / (1 - Conf 0 ω') ∂P))
  field_simp [hNsqrt_ne, hsqrt_ne]

end Asymptotics

/-! ### Section 4: Concrete Intended-Domain Non-Vacuity -/

section NonVacuity

private def witnessY : Fin 8 → Fin 2 | 0 | 1 | 2 | 3 | 4 | 5 => 0 | 6 | 7 => 1
private def witnessYHat : Fin 8 → Fin 2 | 0 | 4 | 5 | 7 => 0 | 1 | 2 | 3 | 6 => 1
private noncomputable def witnessConf : Fin 8 → ℝ
  | 0 | 1 | 2 | 3 => (1 : ℝ) / 4 | 4 | 5 | 6 | 7 => (3 : ℝ) / 4

private lemma witnessConf_mem_Ioo (s : Fin 8) : witnessConf s ∈ Set.Ioo (0 : ℝ) 1 := by
  match s with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [witnessConf]; constructor <;> norm_num

/-- Non-vacuity of perfect limitwise calibration on an explicit multi-class (`Fin 2`),
multi-sample (`Fin 2`) probability space with non-constant confidence strictly inside $(0, 1)$,
exact finite-sample unbiasedness $\mathbb{E}_P[\mathrm{CSR}] = 1$, and strictly positive finite
variance $\mathrm{Var}_P(\mathrm{CSR}) = 5 / 6 > 0$. -/
theorem exists_nontrivial_limitwiseCalibrated_sample :
    IsMultiClass (Fin 2) ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Y YHat : Fin 2 → Ω → Fin 2) (Conf : Fin 2 → Ω → ℝ),
      IsPerfectlyLimitwiseCalibrated P Y YHat Conf ∧ (∀ i ω, Conf i ω ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∃ ω₁ ω₂, Conf 0 ω₁ ≠ Conf 0 ω₂) ∧ ∫ ω, csrSampleRV Y YHat Conf ω ∂P = 1 ∧
        variance (csrSampleRV Y YHat Conf) P = 5 / 6 ∧
        0 < variance (csrSampleRV Y YHat Conf) P := by
  refine ⟨by simp [isMultiClass_iff], Fin 2 → Fin 8, inferInstance, ?_⟩
  let μ₀ : Measure (Fin 8) := uniformOn (Set.univ : Set (Fin 8))
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOn Set.finite_univ
    Set.univ_nonempty
  let P : Measure (Fin 2 → Fin 8) := Measure.pi fun _ ↦ μ₀
  let Y : Fin 2 → (Fin 2 → Fin 8) → Fin 2 := fun i ω ↦ witnessY (ω i)
  let YHat : Fin 2 → (Fin 2 → Fin 8) → Fin 2 := fun i ω ↦ witnessYHat (ω i)
  let Conf : Fin 2 → (Fin 2 → Fin 8) → ℝ := fun i ω ↦ witnessConf (ω i)
  let tup : Fin 8 → Fin 2 × Fin 2 × ℝ := fun s ↦ (witnessYHat s, witnessY s, witnessConf s)
  have hmp : ∀ i : Fin 2, MeasurePreserving (Function.eval i) P μ₀ :=
    fun i ↦ measurePreserving_eval (μ := fun _ : Fin 2 ↦ μ₀) i
  have hint_eval : ∀ (i : Fin 2) (f : Fin 8 → ℝ), ∫ ω, f (ω i) ∂P = ∫ s, f s ∂μ₀ := fun i f ↦ by
    have hmap := integral_map (measurable_pi_apply i).aemeasurable
      (f := f) (by rw [(hmp i).map_eq]; exact (measurable_of_countable f).aestronglyMeasurable)
    simpa [(hmp i).map_eq] using hmap.symm
  have hCal : IsPerfectlyLimitwiseCalibrated P Y YHat Conf :=
    { isProb := inferInstance
      measurable_y := fun i ↦ (measurable_of_countable witnessY).comp (measurable_pi_apply i)
      measurable_yHat := fun i ↦ (measurable_of_countable witnessYHat).comp (measurable_pi_apply i)
      measurable_conf := fun i ↦ (measurable_of_countable witnessConf).comp (measurable_pi_apply i)
      conf_mem_Icc := fun i ω ↦ Set.Ioo_subset_Icc_self (witnessConf_mem_Ioo (ω i))
      indep := iIndepFun_pi fun _ ↦ (measurable_of_countable tup).aemeasurable
      ident := fun i j ↦
        ({ aemeasurable_fst := (measurable_pi_apply i).aemeasurable
           aemeasurable_snd := (measurable_pi_apply j).aemeasurable
           map_eq := by rw [(hmp i).map_eq, (hmp j).map_eq] } :
          IdentDistrib (Function.eval i) (Function.eval j) P P).comp (measurable_of_countable tup)
      condExp_correct := fun i ↦ by
        have hm : MeasurableSpace.comap (Conf i) inferInstance ≤
            (inferInstance : MeasurableSpace (Fin 2 → Fin 8)) :=
          ((measurable_of_countable witnessConf).comp (measurable_pi_apply i)).comap_le
        symm
        refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
          (fun _ _ _ ↦ Integrable.of_finite) (fun s hs _ ↦ ?_)
          (stronglyMeasurable_id.comp_measurable
            (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
        obtain ⟨B, hB, rfl⟩ := hs; classical
        have hset_eval : ∀ g : Fin 8 → ℝ, ∫ ω in Conf i ⁻¹' B, g (ω i) ∂P =
            (Fintype.card (Fin 8) : ℝ)⁻¹ •
              ∑ s : Fin 8, if witnessConf s ∈ B then g s else 0 := fun g ↦ by
          rw [← integral_indicator (hm _ ⟨B, hB, rfl⟩)]
          have heq : (Conf i ⁻¹' B).indicator (fun ω ↦ g (ω i)) =
              fun ω ↦ if witnessConf (ω i) ∈ B then g (ω i) else 0 := by
            ext ω; by_cases h : witnessConf (ω i) ∈ B <;> simp [Conf, Set.indicator, h]
          rw [heq, hint_eval i (fun s ↦ if witnessConf s ∈ B then g s else 0),
            TauCeti.Probability.integral_uniformOn_univ]
        have hcorr : correctSampleRV (Y i) (YHat i) =
            fun ω ↦ correctSampleRV witnessY witnessYHat (ω i) := by
          ext ω; simp [Y, YHat, correctSampleRV_def, Set.indicator]
        rw [hcorr, hset_eval witnessConf, hset_eval (correctSampleRV witnessY witnessYHat)]
        congr 1; simp only [Fin.sum_univ_eight, witnessConf, correctSampleRV_def, Set.indicator,
          Set.mem_ofPred_eq, Pi.one_apply, witnessY, witnessYHat]
        by_cases h1 : (1 : ℝ) / 4 ∈ B <;> by_cases h3 : (3 : ℝ) / 4 ∈ B <;>
          simp only [h1, h3, ↓reduceIte] <;> norm_num }
  have hodds_val : ∫ ω, Conf 0 ω / (1 - Conf 0 ω) ∂P = 5 / 3 := by
    rw [hint_eval 0 (fun s ↦ witnessConf s / (1 - witnessConf s)),
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_eight]
    simp only [witnessConf]; norm_num
  have hvar : variance (csrSampleRV Y YHat Conf) P = 5 / 6 := by
    rw [variance_csrSampleRV 0 hCal (fun i ω ↦ (witnessConf_mem_Ioo (ω i)).2) Integrable.of_finite,
      Fintype.card_fin, hodds_val]; norm_num
  refine ⟨P, Y, YHat, Conf, hCal, fun i ω ↦ witnessConf_mem_Ioo (ω i), ⟨fun _ ↦ 0, fun _ ↦ 4, ?_⟩,
    integral_csrSampleRV_eq_one hCal fun i ω ↦ (witnessConf_mem_Ioo (ω i)).2, hvar, by linarith⟩
  simp only [Conf, witnessConf]; norm_num

end NonVacuity

end Papers.arxiv_2605_01796
