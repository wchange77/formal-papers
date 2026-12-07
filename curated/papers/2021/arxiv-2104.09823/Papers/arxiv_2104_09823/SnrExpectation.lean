module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte Weedage, Clara Stegehuis, Suzan
   Bayhan, "Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless
   Networks", arXiv:2104.09823 (v1), https://arxiv.org/abs/2104.09823, DOI:
   https://doi.org/10.1109/TVT.2023.3242358. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.IncompleteGammaDeriv
public import Papers.arxiv_2104_09823.SnrDistribution

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density

/-!
# Exact Signal-to-Noise Ratio Log-Expectation and Appendix A Integrals

This module formalizes the exact expectation of `log₂(1 + SNR_j)` (Section IV-D, Theorem 1,
exact part) and its full Appendix A proof via the integral decomposition `I₁ + I₂ + I₃` and point
mass `R` at `c` for Weedage, Stegehuis, and Bayhan, *Impact of Multi-connectivity on Channel
Capacity and Outage Probability in Wireless Networks* (`arXiv:2104.09823v1`).

## Main declarations

* `integrable_logb_one_add_linkSNR`: integrability of `ω ↦ log₂(1 + SNR_j(ω))` under a homogeneous
  planar Poisson point process.
* `snrIntegralI1`, `snrIntegralI2`, `snrIntegralI3`, `snrAtomTermR`,
  `expectation_log_snr_decomp`: the Appendix A integral components `I₁`, `I₂`, `I₃`, cutoff point
  mass `R`, and decomposition identity.
* `snrSeriesTerm`, `snrSeriesG`, `summable_snrSeriesTerm`,
  `not_summable_snrSeriesTerm_of_lt_one`: the infinite series `G(j, ϕ)`, its summability for
  `1 ≤ c`, and divergence for `0 < c < 1`.
* `snrIntegralI1_eq`, `snrIntegralI2_eq`, `snrIntegralI3_eq`: closed-form incomplete-gamma and
  parameter-derivative evaluations of `I₁`, `I₂`, and `I₃`.
* `expectation_log_snr_eq`: exact closed-form formula for `E[log₂(1 + SNR_j)]` under a planar PPP.
* `expectation_log_snr_ne_appendix_atom_typo`: concrete planar-PPP counterexample at `j = 2` to the
  `Γ(j + 1)` denominator typo in the Appendix A point-mass term.

## Source correspondence

* `3.capacity_outage_analysis.tex`: `\label{thm:expectation_log_snr}`, `\label{eq:SNR_theorem}`,
  `\label{eq:GJ}` (lines 102-116).
* `7.appendix.tex`: `\label{eq:expectation_log_snr}`, `\label{eq:I1}`, `\label{eq:I2}`,
  `\label{eq:I3}`, `\label{eq:i1}`, `\label{eq:i2}`, `\label{eq:i3}`, `\label{eq:elogsnr}`,
  `\label{eq:defineG}` (lines 1-60).

## Formalization Notes

* Statement discrepancy in `7.appendix.tex`, line 7 and `\label{eq:elogsnr}` (line 53): the cutoff
  atom term `R` is written with denominator `Γ(k + 1)` / `Γ(j + 1)`, whereas `\label{eq:snr_pdf}`
  (`3.capacity_outage_analysis.tex`, line 88) and `\label{eq:SNR_theorem}` (line 108) carry the
  true denominator `Γ(j)`; see `expectation_log_snr_ne_appendix_atom_typo`. In addition, the
  intermediate display `\label{eq:i3}` (`7.appendix.tex`, line 47) writes `Γ(a, ϕ) - Γ(a, lbs * π)`
  inside `d/da`, while the preceding line 46, `\label{eq:elogsnr}` (line 54), and
  `\label{eq:SNR_theorem}` (line 109) state the true sign `Γ(a, lbs * π) - Γ(a, ϕ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Integrability and Appendix A Decomposition -/

/-- Under a homogeneous planar PPP with `0 < c` and `0 ≤ α`, the per-link spectral efficiency
`ω ↦ log₂(1 + SNR_j(ω))` is integrable with respect to `P`. -/
theorem integrable_logb_one_add_linkSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (j : ℕ) :
    Integrable (fun ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j))) P := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hmeasS : Measurable fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j) :=
    (measurable_linkSNR c α).comp ((measurable_kthNearestDist u₀ j).comp hPPP.measurable)
  have hmeas : Measurable fun ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) := by
    simp only [Real.logb]
    exact ((measurable_const.add hmeasS).log).div_const (Real.log 2)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.logb 2 (1 + c))
    (ae_of_all P fun ω ↦ ?_)
  have hpos : 0 < linkSNR c α (kthNearestDist (N ω) u₀ j) := linkSNR_pos hc α _
  have hle : linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ c := linkSNR_le_self hc.le hα _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnn : 0 ≤ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  rw [Real.norm_of_nonneg hnn]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hlog2.le

/-- Low-SNR integral component `I₁ = ∫ x in (0, 1], ln(1 + x) * f_{SNR_j}(x)`
(`\label{eq:I1}`). -/
def snrIntegralI1 (lbs c α : ℝ) (j : ℕ) : ℝ :=
  ∫ x in Set.Ioc (0 : ℝ) 1, Real.log (1 + x) * snrContPdf lbs c α j x

lemma snrIntegralI1_def :
    snrIntegralI1 = fun lbs c α (j : ℕ) ↦
      ∫ x in Set.Ioc (0 : ℝ) 1, Real.log (1 + x) * snrContPdf lbs c α j x := by rfl

@[simp, grind =]
lemma snrIntegralI1_apply (lbs c α : ℝ) (j : ℕ) :
    snrIntegralI1 lbs c α j =
      ∫ x in Set.Ioc (0 : ℝ) 1, Real.log (1 + x) * snrContPdf lbs c α j x := by rfl

/-- High-SNR residual logarithm integral `I₂ = ∫ x in (1, c], ln(1 + 1 / x) * f_{SNR_j}(x)`
(`\label{eq:I2}`). -/
def snrIntegralI2 (lbs c α : ℝ) (j : ℕ) : ℝ :=
  ∫ x in Set.Ioc (1 : ℝ) c, Real.log (1 + 1 / x) * snrContPdf lbs c α j x

lemma snrIntegralI2_def :
    snrIntegralI2 = fun lbs c α (j : ℕ) ↦
      ∫ x in Set.Ioc (1 : ℝ) c, Real.log (1 + 1 / x) * snrContPdf lbs c α j x := by rfl

@[simp, grind =]
lemma snrIntegralI2_apply (lbs c α : ℝ) (j : ℕ) :
    snrIntegralI2 lbs c α j =
      ∫ x in Set.Ioc (1 : ℝ) c, Real.log (1 + 1 / x) * snrContPdf lbs c α j x := by rfl

/-- High-SNR leading logarithm integral `I₃ = ∫ x in (1, c], ln(x) * f_{SNR_j}(x)`
(`\label{eq:I3}`). -/
def snrIntegralI3 (lbs c α : ℝ) (j : ℕ) : ℝ :=
  ∫ x in Set.Ioc (1 : ℝ) c, Real.log x * snrContPdf lbs c α j x

lemma snrIntegralI3_def :
    snrIntegralI3 = fun lbs c α (j : ℕ) ↦
      ∫ x in Set.Ioc (1 : ℝ) c, Real.log x * snrContPdf lbs c α j x := by rfl

@[simp, grind =]
lemma snrIntegralI3_apply (lbs c α : ℝ) (j : ℕ) :
    snrIntegralI3 lbs c α j =
      ∫ x in Set.Ioc (1 : ℝ) c, Real.log x * snrContPdf lbs c α j x := by rfl

/-- Point-mass contribution `R = log₂(1 + c) * (1 - Γ(j, lbs * π) / Γ(j))` at the SNR cutoff `c`
(`\label{eq:expectation_log_snr}`, `\label{eq:SNR_theorem}`). -/
def snrAtomTermR (lbs c : ℝ) (j : ℕ) : ℝ :=
  Real.logb 2 (1 + c) *
    (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ))

lemma snrAtomTermR_def :
    snrAtomTermR = fun lbs c (j : ℕ) ↦
      Real.logb 2 (1 + c) *
        (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ)) := by rfl

@[simp, grind =]
lemma snrAtomTermR_apply (lbs c : ℝ) (j : ℕ) :
    snrAtomTermR lbs c j =
      Real.logb 2 (1 + c) *
        (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ)) := by rfl

private lemma integrable_mul_snrContPdf_of_bound {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 0 < c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) {g : ℝ → ℝ} (hg : Measurable g) {s : Set ℝ}
    (hs : MeasurableSet s) (M : ℝ) (hbound : ∀ x ∈ s, 0 < x → x < c → |g x| ≤ M) :
    IntegrableOn (fun x ↦ g x * snrContPdf lbs c α j x) s := by
  have hint : IntegrableOn (fun x ↦ M * snrContPdf lbs c α j x) s :=
    ((integrable_snrContPdf hlbs hc hα hj).const_mul M).integrableOn
  refine hint.mono' (hg.mul (measurable_snrContPdf lbs c α j)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (snrContPdf_nonneg hlbs.le hc hα hj x)]
  by_cases hxc : 0 < x ∧ x < c
  · exact mul_le_mul_of_nonneg_right (hbound x hx hxc.1 hxc.2)
      (snrContPdf_nonneg hlbs.le hc hα hj x)
  · have hzero : snrContPdf lbs c α j x = 0 := by
      by_cases hx0 : x ≤ 0
      · exact snrContPdf_of_nonpos lbs c α j hx0
      · push Not at hx0
        exact snrContPdf_of_le lbs c α j (not_lt.mp fun hlt ↦ hxc ⟨hx0, hlt⟩)
    rw [hzero, mul_zero, mul_zero]

/-- Decomposition of `E[log₂(1 + SNR_j)]` into `(I₁ + I₂ + I₃) / ln(2) + R` for `0 < rate`,
`1 ≤ c`, `0 < α`, and `1 ≤ j` (`\label{eq:expectation_log_snr}`). -/
theorem expectation_log_snr_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) =
      (snrIntegralI1 (rate : ℝ) c α j + snrIntegralI2 (rate : ℝ) c α j +
        snrIntegralI3 (rate : ℝ) c α j) / Real.log 2 +
        snrAtomTermR (rate : ℝ) c j := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hmeasS : Measurable fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j) :=
    (measurable_linkSNR c α).comp ((measurable_kthNearestDist u₀ j).comp hPPP.measurable)
  let g : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + x)
  have hg_meas : Measurable g := by dsimp only [g, Real.logb]; fun_prop
  rw [← integral_map hmeasS.aemeasurable hg_meas.aestronglyMeasurable,
    map_linkSNR_eq hPPP hrate u₀ hc0 hα hj]
  let w : ℝ := 1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ)
  have hw_nn : 0 ≤ w := by
    dsimp only [w]; rw [← Real.regularizedUpperGamma_of_pos_left hj_pos]
    linarith [Real.regularizedUpperGamma_le_one (j : ℝ) ((rate : ℝ) * Real.pi)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint_g_vol : Integrable (fun x ↦ snrContPdf (rate : ℝ) c α j x • g x) volume := by
    have h1 := integrable_mul_snrContPdf_of_bound hrate_pos hc0 hα hj hg_meas MeasurableSet.univ
      (Real.logb 2 (1 + c)) fun x _ hx0 hxc ↦ by
        dsimp only [g, Real.logb]
        rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)]
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
          hlog2_pos.le
    rw [integrableOn_univ] at h1
    exact h1.congr (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hint_wd : Integrable g
      (volume.withDensity (fun x ↦ ENNReal.ofReal (snrContPdf (rate : ℝ) c α j x))) :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_snrContPdf _ _ _ _).aemeasurable
      (ae_of_all _ fun x ↦ snrContPdf_nonneg hrate_pos.le hc0 hα hj x)).mpr hint_g_vol
  have hint_atom : Integrable g (ENNReal.ofReal w • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint_wd hint_atom,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_snrContPdf _ _ _ _).aemeasurable
      (ae_of_all _ fun x ↦ snrContPdf_nonneg hrate_pos.le hc0 hα hj x),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw_nn, smul_eq_mul]
  have hsupp_eq : (∫ x, snrContPdf (rate : ℝ) c α j x • g x) =
      (∫ x in Ioc 0 c, Real.log (1 + x) * snrContPdf (rate : ℝ) c α j x) / Real.log 2 := by
    have hcongr : (fun x ↦ snrContPdf (rate : ℝ) c α j x • g x) =
        fun x ↦ (Real.log (1 + x) * snrContPdf (rate : ℝ) c α j x) / Real.log 2 := by
      ext x; dsimp only [g, Real.logb]; rw [smul_eq_mul]; ring
    rw [hcongr, integral_div]
    congr 1
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hpdf0 : snrContPdf (rate : ℝ) c α j x = 0 := by
      by_cases hx0 : x ≤ 0
      · exact snrContPdf_of_nonpos _ _ _ _ hx0
      · push Not at hx0
        exact snrContPdf_of_le _ _ _ _ (by by_contra hlt; push Not at hlt; exact hx ⟨hx0, hlt.le⟩)
    rw [hpdf0, mul_zero]
  rw [hsupp_eq]
  have hint_log1c : IntegrableOn
      (fun x ↦ Real.log (1 + x) * snrContPdf (rate : ℝ) c α j x) (Ioc 0 c) :=
    integrable_mul_snrContPdf_of_bound hrate_pos hc0 hα hj
      (by fun_prop : Measurable fun x : ℝ ↦ Real.log (1 + x)) measurableSet_Ioc
      (Real.log (1 + c)) fun x _ hx0 hxc ↦ by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by linarith) (by linarith)
  have hdisj_Ioc : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hc,
    setIntegral_union hdisj_Ioc measurableSet_Ioc
      (hint_log1c.mono_set (Ioc_subset_Ioc_right hc))
      (hint_log1c.mono_set (Ioc_subset_Ioc_left zero_le_one))]
  have hint_I2 : IntegrableOn
      (fun x ↦ Real.log (1 + 1 / x) * snrContPdf (rate : ℝ) c α j x) (Ioc 1 c) :=
    integrable_mul_snrContPdf_of_bound hrate_pos hc0 hα hj
      (by fun_prop : Measurable fun x : ℝ ↦ Real.log (1 + 1 / x)) measurableSet_Ioc
      (Real.log 2) fun x hx _ _ ↦ by
        have hx1 : 1 < x := hx.1
        have h1x : 0 < 1 / x := one_div_pos.mpr (zero_lt_one.trans hx1)
        have h1x_le : 1 / x ≤ 1 := div_le_one_of_le₀ hx1.le (zero_le_one.trans hx1.le)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by linarith) (by linarith)
  have hint_I3 : IntegrableOn
      (fun x ↦ Real.log x * snrContPdf (rate : ℝ) c α j x) (Ioc 1 c) :=
    integrable_mul_snrContPdf_of_bound hrate_pos hc0 hα hj
      (by fun_prop : Measurable fun x : ℝ ↦ Real.log x) measurableSet_Ioc
      (Real.log c) fun x hx _ hxc ↦ by
        rw [abs_of_nonneg (Real.log_nonneg hx.1.le)]
        exact Real.log_le_log (zero_lt_one.trans hx.1) hxc.le
  have hsplit_I23 : (∫ x in Ioc 1 c, Real.log (1 + x) * snrContPdf (rate : ℝ) c α j x) =
      snrIntegralI2 (rate : ℝ) c α j + snrIntegralI3 (rate : ℝ) c α j := by
    rw [snrIntegralI2_apply, snrIntegralI3_apply, ← integral_add hint_I2 hint_I3]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    have h1x_pos : 0 < 1 + 1 / x := by positivity
    have hmul : 1 + x = x * (1 + 1 / x) := by field_simp [hx_pos.ne']; ring
    rw [hmul, Real.log_mul hx_pos.ne' h1x_pos.ne']
    ring
  rw [hsplit_I23, snrIntegralI1_apply, snrAtomTermR_apply]
  dsimp only [g, w]
  ring

/-! ### Uniform Density Bound, Moment Integrals, and Series `G(j, ϕ)` -/

/-- The `i`-th summand of the SNR expectation series `G(j, ϕ)` (`\label{eq:GJ}`,
`\label{eq:defineG}`). -/
def snrSeriesTerm (lbs α φ : ℝ) (j i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * φ ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
      Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) φ +
    (-1 : ℝ) ^ i * φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
      (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
        Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) φ)

lemma snrSeriesTerm_def :
    snrSeriesTerm = fun lbs α φ (j i : ℕ) ↦
      (-1 : ℝ) ^ i * φ ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
          Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) φ +
        (-1 : ℝ) ^ i * φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
          (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
            Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) φ) := by rfl

@[simp, grind =]
lemma snrSeriesTerm_apply (lbs α φ : ℝ) (j i : ℕ) :
    snrSeriesTerm lbs α φ j i =
      (-1 : ℝ) ^ i * φ ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
          Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) φ +
        (-1 : ℝ) ^ i * φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
          (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
            Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) φ) := by rfl

/-- Infinite series `G(j, ϕ) = ∑' i : ℕ, snrSeriesTerm lbs α ϕ j i` (`\label{eq:GJ}`,
`\label{eq:defineG}`). -/
def snrSeriesG (lbs α φ : ℝ) (j : ℕ) : ℝ :=
  ∑' i : ℕ, snrSeriesTerm lbs α φ j i

lemma snrSeriesG_def :
    snrSeriesG = fun lbs α φ (j : ℕ) ↦ ∑' i : ℕ, snrSeriesTerm lbs α φ j i := by rfl

@[simp, grind =]
lemma snrSeriesG_apply (lbs α φ : ℝ) (j : ℕ) :
    snrSeriesG lbs α φ j = ∑' i : ℕ, snrSeriesTerm lbs α φ j i := by rfl

private lemma exists_pos_snrContPdf_le {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, snrContPdf lbs c α j x ≤ B := by
  let φ := snrScalePhi lbs c α
  have hφ : 0 < φ := snrScalePhi_pos hlbs hc α
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  let p : ℝ := (j : ℝ) + α / 2
  have hp : 0 < p := by positivity
  let m : ℕ := ⌈p⌉₊
  let B : ℝ := 2 * φ ^ (-α / 2) / (α * Real.Gamma (j : ℝ)) * ((m.factorial : ℝ) + 1)
  have hfac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB_pos, fun x ↦ ?_⟩
  by_cases hxc : 0 < x ∧ x < c
  · rw [snrContPdf_of_mem_Ioo lbs c α j hxc.1 hxc.2]
    let t : ℝ := φ * x ^ (-2 / α)
    have ht : 0 < t := mul_pos hφ (Real.rpow_pos_of_pos hxc.1 (-2 / α))
    have htx : x⁻¹ = φ ^ (-α / 2) * t ^ (α / 2) := by
      dsimp only [t]
      rw [Real.mul_rpow hφ.le (Real.rpow_nonneg hxc.1.le _), ← mul_assoc, ← Real.rpow_add hφ,
        show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, one_mul, ← Real.rpow_mul hxc.1.le,
        show (-2 / α) * (α / 2) = -1 by field_simp [hα.ne'], Real.rpow_neg_one]
    have hrewrite : 2 * t ^ j / (α * x * Real.Gamma (j : ℝ)) * Real.exp (-t) =
        2 * φ ^ (-α / 2) / (α * Real.Gamma (j : ℝ)) * (t ^ p * Real.exp (-t)) := by
      have ht_pow : (t ^ j : ℝ) * t ^ (α / 2) = t ^ p := by
        rw [← Real.rpow_natCast t j, ← Real.rpow_add ht]
      calc
        2 * t ^ j / (α * x * Real.Gamma (j : ℝ)) * Real.exp (-t)
          = 2 / (α * Real.Gamma (j : ℝ)) * ((t ^ j : ℝ) * x⁻¹) * Real.exp (-t) := by ring
        _ = 2 / (α * Real.Gamma (j : ℝ)) * ((t ^ j : ℝ) * (φ ^ (-α / 2) * t ^ (α / 2))) *
              Real.exp (-t) := by rw [htx]
        _ = 2 * φ ^ (-α / 2) / (α * Real.Gamma (j : ℝ)) *
              (((t ^ j : ℝ) * t ^ (α / 2)) * Real.exp (-t)) := by ring
        _ = 2 * φ ^ (-α / 2) / (α * Real.Gamma (j : ℝ)) * (t ^ p * Real.exp (-t)) := by
              rw [ht_pow]
    have htp_le : t ^ p ≤ 1 + t ^ m := by
      rcases le_or_gt t 1 with ht1 | ht1
      · linarith [Real.rpow_le_one ht.le ht1 hp.le, pow_nonneg ht.le m]
      · have h1 : t ^ p ≤ t ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil p)
        rw [Real.rpow_natCast] at h1
        linarith
    have hexp_le : (1 + t ^ m) * Real.exp (-t) ≤ (m.factorial : ℝ) + 1 := by
      have hpow_exp := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp t ht.le m)
      have h1_exp : 1 ≤ Real.exp t := Real.one_le_exp ht.le
      calc
        (1 + t ^ m) * Real.exp (-t)
          ≤ (Real.exp t + Real.exp t * (m.factorial : ℝ)) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
        _ = ((m.factorial : ℝ) + 1) * (Real.exp t * Real.exp (-t)) := by ring
        _ = (m.factorial : ℝ) + 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    change 2 * t ^ j / (α * x * Real.Gamma (j : ℝ)) * Real.exp (-t) ≤ B
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right htp_le (Real.exp_nonneg _)).trans hexp_le) (by positivity)
  · have hzero : snrContPdf lbs c α j x = 0 := by
      by_cases hx0 : x ≤ 0
      · exact snrContPdf_of_nonpos lbs c α j hx0
      · push Not at hx0
        exact snrContPdf_of_le lbs c α j (not_lt.mp fun hlt ↦ hxc ⟨hx0, hlt⟩)
    rw [hzero]; exact hB_pos.le

private lemma hasDerivAt_momentAntideriv {lbs c α q x : ℝ} (hlbs : 0 < lbs) (hc : 0 < c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (hx0 : 0 < x) (hxc : x < c) :
    HasDerivAt
      (fun y : ℝ ↦ (snrScalePhi lbs c α) ^ (α / 2 * q) / Real.Gamma (j : ℝ) *
        Real.upperIncompleteGamma (-α / 2 * q + (j : ℝ)) (snrScalePhi lbs c α * y ^ (-2 / α)))
      (x ^ q * snrContPdf lbs c α j x) x := by
  let φ := snrScalePhi lbs c α
  have hφ : 0 < φ := snrScalePhi_pos hlbs hc α
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
  have hu_pos : 0 < φ * x ^ (-2 / α) := mul_pos hφ (Real.rpow_pos_of_pos hx0 (-2 / α))
  have hinner : HasDerivAt (fun y : ℝ ↦ φ * y ^ (-2 / α))
      (φ * ((-2 / α) * x ^ (-2 / α - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul φ
  have houter := Real.hasDerivAt_upperIncompleteGamma (-α / 2 * q + (j : ℝ)) hu_pos
  refine ((houter.comp x hinner).const_mul (φ ^ (α / 2 * q) / Real.Gamma (j : ℝ))).congr_deriv ?_
  rw [snrContPdf_of_mem_Ioo lbs c α j hx0 hxc, Real.rpow_sub hx0, Real.rpow_one]
  change φ ^ (α / 2 * q) / Real.Gamma (j : ℝ) *
      (-((φ * x ^ (-2 / α)) ^ (-α / 2 * q + (j : ℝ) - 1) * Real.exp (-(φ * x ^ (-2 / α)))) *
        (φ * (-2 / α * (x ^ (-2 / α) / x)))) =
    x ^ q * (2 * (φ * x ^ (-2 / α)) ^ j / (α * x * Real.Gamma (j : ℝ)) *
      Real.exp (-(φ * x ^ (-2 / α))))
  have hexp_split : (φ * x ^ (-2 / α)) ^ (-α / 2 * q + (j : ℝ) - 1) =
      φ ^ (-α / 2 * q) * x ^ q * (φ * x ^ (-2 / α)) ^ ((j : ℝ) - 1) := by
    rw [show -α / 2 * q + (j : ℝ) - 1 = (-α / 2 * q) + ((j : ℝ) - 1) by ring,
      Real.rpow_add hu_pos, Real.mul_rpow hφ.le (Real.rpow_nonneg hx0.le _),
      ← Real.rpow_mul hx0.le, show (-2 / α) * (-α / 2 * q) = q by field_simp [hα.ne']]
  have hrpow_j : (φ * x ^ (-2 / α)) ^ ((j : ℝ) - 1) * (φ * x ^ (-2 / α)) =
      (φ * x ^ (-2 / α)) ^ j := by
    rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel, Real.rpow_natCast]
  have hφ_cancel : φ ^ (α / 2 * q) * φ ^ (-α / 2 * q) = 1 := by
    rw [← Real.rpow_add hφ, show α / 2 * q + (-α / 2 * q) = 0 by ring, Real.rpow_zero]
  rw [hexp_split]
  calc
    φ ^ (α / 2 * q) / Real.Gamma (j : ℝ) *
        (-(φ ^ (-α / 2 * q) * x ^ q * (φ * x ^ (-2 / α)) ^ ((j : ℝ) - 1) *
          Real.exp (-(φ * x ^ (-2 / α)))) * (φ * (-2 / α * (x ^ (-2 / α) / x))))
      = (φ ^ (α / 2 * q) * φ ^ (-α / 2 * q)) * x ^ q *
          (2 * ((φ * x ^ (-2 / α)) ^ ((j : ℝ) - 1) * (φ * x ^ (-2 / α))) /
            (α * x * Real.Gamma (j : ℝ)) * Real.exp (-(φ * x ^ (-2 / α)))) := by
          field_simp [hα.ne', hx0.ne', hγ]
    _ = x ^ q * (2 * (φ * x ^ (-2 / α)) ^ j / (α * x * Real.Gamma (j : ℝ)) *
          Real.exp (-(φ * x ^ (-2 / α)))) := by
          rw [hφ_cancel, one_mul, hrpow_j]

private lemma continuousAt_scale_rpow (φ α : ℝ) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (fun z : ℝ ↦ φ * z ^ (-2 / α)) y :=
  ContinuousAt.mul continuousAt_const (continuousAt_id.rpow_const (Or.inl hy.ne'))

private lemma integral_pow_mul_snrContPdf_Ioo {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (i + 1) * snrContPdf lbs c α j x =
      (snrScalePhi lbs c α) ^ (α / 2 * ((i : ℝ) + 1)) / Real.Gamma (j : ℝ) *
        Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) (snrScalePhi lbs c α) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let φ := snrScalePhi lbs c α
  let q : ℝ := (i : ℝ) + 1
  let s : ℝ := -α / 2 * q + (j : ℝ)
  let F : ℝ → ℝ := fun y ↦
    if y ≤ 0 then 0 else φ ^ (α / 2 * q) / Real.Gamma (j : ℝ) *
      Real.upperIncompleteGamma s (φ * y ^ (-2 / α))
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) y).congr ?_
      filter_upwards [Iio_mem_nhds hy] with z hz using (ite_eq_left hz.le).symm
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨(continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) 0).congr
        (fun _ hz ↦ ite_eq_left hz) (by dsimp only [F]; exact ite_eq_left le_rfl), ?_⟩
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      have hF0 : F 0 = 0 := by dsimp only [F]; exact ite_eq_left le_rfl
      rw [hF0]
      have hrpow : Tendsto (fun z : ℝ ↦ z ^ (-2 / α)) (𝓝[>] 0) atTop := by
        refine ((tendsto_rpow_atTop (div_pos two_pos hα)).comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
        dsimp only [Function.comp_apply]
        rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, neg_div]
      have hφ_pos : 0 < φ := snrScalePhi_pos hlbs hc0 α
      have hlim : Tendsto
          (fun z : ℝ ↦ φ ^ (α / 2 * q) / Real.Gamma (j : ℝ) *
            Real.upperIncompleteGamma s (φ * z ^ (-2 / α)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          ((Real.tendsto_upperIncompleteGamma_atTop s).comp
            (Filter.Tendsto.const_mul_atTop hφ_pos hrpow)).const_mul
              (φ ^ (α / 2 * q) / Real.Gamma (j : ℝ))
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      exact (ite_eq_right (not_le_of_gt hz)).symm
    · have hu_pos : 0 < φ * y ^ (-2 / α) :=
        mul_pos (snrScalePhi_pos hlbs hc0 α) (Real.rpow_pos_of_pos hy (-2 / α))
      have hcont_u : ContinuousAt (Real.upperIncompleteGamma s) (φ * y ^ (-2 / α)) :=
        (Real.continuousOn_upperIncompleteGamma_Ioi s).continuousAt (Ioi_mem_nhds hu_pos)
      have hcomp : ContinuousAt
          (fun z : ℝ ↦ Real.upperIncompleteGamma s (φ * z ^ (-2 / α))) y :=
        ContinuousAt.comp (f := fun z : ℝ ↦ φ * z ^ (-2 / α)) hcont_u
          (continuousAt_scale_rpow φ α hy)
      refine (hcomp.const_mul (φ ^ (α / 2 * q) / Real.Gamma (j : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hy] with z hz using (ite_eq_right (not_le_of_gt hz)).symm
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ (i + 1) * snrContPdf lbs c α j x) x := by
    intro x hx
    have hd := hasDerivAt_momentAntideriv (q := q) hlbs hc0 hα hj hx.1 (lt_of_lt_of_le hx.2 hc)
    have hq : x ^ q = x ^ (i + 1) := by
      dsimp only [q]; rw [← Nat.cast_add_one, Real.rpow_natCast]
    rw [hq] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx.1] with z hz using ite_eq_right (not_le_of_gt hz)
  have hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ x ^ (i + 1) * snrContPdf lbs c α j x := fun x hx ↦
    mul_nonneg (pow_nonneg hx.1.le _) (snrContPdf_nonneg hlbs.le hc0 hα hj x)
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg zero_le_one
    hF_cont.continuousOn hderiv hnn
  rw [_root_.intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  dsimp only [F] at hftc
  rw [ite_eq_right (not_le_of_gt zero_lt_one), ite_eq_left le_rfl, sub_zero, Real.one_rpow,
    mul_one] at hftc
  exact hftc

private lemma integral_inv_pow_mul_snrContPdf_Ioo {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    ∫ x in Set.Ioo (1 : ℝ) c, (1 / x) ^ (i + 1) * snrContPdf lbs c α j x =
      (snrScalePhi lbs c α) ^ (-α / 2 * ((i : ℝ) + 1)) / Real.Gamma (j : ℝ) *
        (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
          Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ))
            (snrScalePhi lbs c α)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let φ := snrScalePhi lbs c α
  let q : ℝ := -((i : ℝ) + 1)
  let s : ℝ := α / 2 * (1 + (i : ℝ)) + (j : ℝ)
  have hs_eq : -α / 2 * q + (j : ℝ) = s := by dsimp only [q, s]; ring
  have hexp_eq : α / 2 * q = -α / 2 * ((i : ℝ) + 1) := by dsimp only [q]; ring
  let F : ℝ → ℝ := fun y ↦
    φ ^ (-α / 2 * ((i : ℝ) + 1)) / Real.Gamma (j : ℝ) *
      Real.upperIncompleteGamma s (φ * y ^ (-2 / α))
  have hF_cont : ContinuousOn F (Icc 1 c) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    have hu_pos : 0 < φ * y ^ (-2 / α) :=
      mul_pos (snrScalePhi_pos hlbs hc0 α) (Real.rpow_pos_of_pos hy0 (-2 / α))
    have hcont_u : ContinuousAt (Real.upperIncompleteGamma s) (φ * y ^ (-2 / α)) :=
      (Real.continuousOn_upperIncompleteGamma_Ioi s).continuousAt (Ioi_mem_nhds hu_pos)
    have hcomp : ContinuousAt (fun z : ℝ ↦ Real.upperIncompleteGamma s (φ * z ^ (-2 / α))) y :=
      ContinuousAt.comp (f := fun z : ℝ ↦ φ * z ^ (-2 / α)) hcont_u
        (continuousAt_scale_rpow φ α hy0)
    exact (ContinuousAt.mul continuousAt_const hcomp).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (1 : ℝ) c,
      HasDerivAt F ((1 / x) ^ (i + 1) * snrContPdf lbs c α j x) x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hd := hasDerivAt_momentAntideriv (q := q) hlbs hc0 hα hj hx0 hx.2
    rw [hs_eq, hexp_eq] at hd
    have hq : x ^ q = (1 / x) ^ (i + 1) := by
      dsimp only [q]
      rw [← Nat.cast_add_one, Real.rpow_neg hx0.le, Real.rpow_natCast, one_div, inv_pow]
    rwa [hq] at hd
  have hnn : ∀ x ∈ Ioo (1 : ℝ) c, 0 ≤ (1 / x) ^ (i + 1) * snrContPdf lbs c α j x := fun x hx ↦
    mul_nonneg (pow_nonneg (one_div_nonneg.mpr (zero_le_one.trans hx.1.le)) _)
      (snrContPdf_nonneg hlbs.le hc0 hα hj x)
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hc
    hF_cont hderiv hnn
  rw [_root_.intervalIntegral.integral_of_le hc, integral_Ioc_eq_integral_Ioo] at hftc
  have hphi_c : φ * c ^ (-2 / α) = lbs * Real.pi := by
    dsimp only [φ]
    rw [snrScalePhi_apply, mul_assoc, ← Real.rpow_add hc0,
      show 2 / α + -2 / α = 0 by ring, Real.rpow_zero, mul_one]
  dsimp only [F] at hftc
  rw [hphi_c, Real.one_rpow, mul_one, ← mul_sub] at hftc
  exact hftc

private lemma integrableOn_seriesTerm_I1 {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ (-1 : ℝ) ^ i / ((i : ℝ) + 1) * (x ^ (i + 1) * snrContPdf lbs c α j x))
      (Ioo (0 : ℝ) 1) := by
  have hmeas : Measurable fun x : ℝ ↦ (-1 : ℝ) ^ i / ((i : ℝ) + 1) * x ^ (i + 1) := by fun_prop
  refine (integrable_mul_snrContPdf_of_bound hlbs hc hα hj hmeas measurableSet_Ioo 1
    fun x hx _ _ ↦ ?_).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1), abs_of_nonneg (pow_nonneg hx.1.le _)]
  have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h2 : x ^ (i + 1) ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
  nlinarith [pow_nonneg hx.1.le (i + 1)]

private lemma integrableOn_seriesTerm_I2 {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ (-1 : ℝ) ^ i / ((i : ℝ) + 1) * ((1 / x) ^ (i + 1) * snrContPdf lbs c α j x))
      (Ioo (1 : ℝ) c) := by
  have hmeas : Measurable fun x : ℝ ↦ (-1 : ℝ) ^ i / ((i : ℝ) + 1) * (1 / x) ^ (i + 1) := by
    fun_prop
  refine (integrable_mul_snrContPdf_of_bound hlbs hc hα hj hmeas measurableSet_Ioo 1
    fun x hx _ _ ↦ ?_).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo
  have hx_pos : 0 < x := zero_lt_one.trans hx.1
  have h1x_le : 1 / x ≤ 1 := div_le_one_of_le₀ hx.1.le hx_pos.le
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1),
    abs_of_nonneg (pow_nonneg (one_div_nonneg.mpr hx_pos.le) _)]
  have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h2 : (1 / x) ^ (i + 1) ≤ 1 := pow_le_one₀ (one_div_nonneg.mpr hx_pos.le) h1x_le
  nlinarith [pow_nonneg (one_div_nonneg.mpr hx_pos.le) (i + 1)]

private lemma summable_integral_norm_I1 {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    Summable fun i : ℕ ↦
      ∫ x in Set.Ioo (0 : ℝ) 1,
        ‖(-1 : ℝ) ^ i / ((i : ℝ) + 1) * (x ^ (i + 1) * snrContPdf lbs c α j x)‖ := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  obtain ⟨B, hB_pos, hB⟩ := exists_pos_snrContPdf_le hlbs hc0 hα hj
  have hdom : Summable fun i : ℕ ↦ B * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left B)
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hdom
  have hint_B : IntegrableOn (fun x : ℝ ↦ B / ((i : ℝ) + 1) * x ^ (i + 1)) (Ioo (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_pow (i + 1))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hmono : ∫ x in Ioo (0 : ℝ) 1,
      ‖(-1 : ℝ) ^ i / ((i : ℝ) + 1) * (x ^ (i + 1) * snrContPdf lbs c α j x)‖ ≤
      ∫ x in Ioo (0 : ℝ) 1, B / ((i : ℝ) + 1) * x ^ (i + 1) := by
    refine setIntegral_mono_on (integrableOn_seriesTerm_I1 hlbs hc0 hα hj i).norm hint_B
      measurableSet_Ioo fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1), abs_mul,
      abs_of_nonneg (pow_nonneg hx.1.le _),
      abs_of_nonneg (snrContPdf_nonneg hlbs.le hc0 hα hj x)]
    have hle := mul_le_mul_of_nonneg_left (hB x)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1)) (pow_nonneg hx.1.le (i + 1)))
    linarith [show 1 / ((i : ℝ) + 1) * x ^ (i + 1) * B = B / ((i : ℝ) + 1) * x ^ (i + 1) by ring]
  have hpow_int : ∫ x in Ioo (0 : ℝ) 1, B / ((i : ℝ) + 1) * x ^ (i + 1) =
      B / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← _root_.intervalIntegral.integral_of_le zero_le_one,
      _root_.intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (i + 1)), sub_zero]
    push_cast
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hi1, hi2]
    ring
  rw [hpow_int] at hmono
  refine hmono.trans ?_
  have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  rw [hcast, mul_one_div]
  refine div_le_div_of_nonneg_left hB_pos.le (sq_pos_of_pos (by positivity)) ?_
  nlinarith

private lemma summable_integral_norm_I2 {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    Summable fun i : ℕ ↦
      ∫ x in Set.Ioo (1 : ℝ) c,
        ‖(-1 : ℝ) ^ i / ((i : ℝ) + 1) * ((1 / x) ^ (i + 1) * snrContPdf lbs c α j x)‖ := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  obtain ⟨B, hB_pos, hB⟩ := exists_pos_snrContPdf_le hlbs hc0 hα hj
  rw [← summable_nat_add_iff 1]
  have hdom : Summable fun k : ℕ ↦ B * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left B)
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
  have hint_B : IntegrableOn
      (fun x : ℝ ↦ B / ((m : ℝ) + 1) * (1 / x) ^ (m + 1)) (Ioo (1 : ℝ) c) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ B / ((m : ℝ) + 1) * (1 / x) ^ (m + 1)) (Icc 1 c) :=
      continuousOn_const.mul ((continuousOn_const.div continuousOn_id
        fun x (hx : x ∈ Icc 1 c) ↦ (lt_of_lt_of_le zero_lt_one hx.1).ne').pow (m + 1))
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono : ∫ x in Ioo (1 : ℝ) c,
      ‖(-1 : ℝ) ^ m / ((m : ℝ) + 1) * ((1 / x) ^ (m + 1) * snrContPdf lbs c α j x)‖ ≤
      ∫ x in Ioo (1 : ℝ) c, B / ((m : ℝ) + 1) * (1 / x) ^ (m + 1) := by
    refine setIntegral_mono_on (integrableOn_seriesTerm_I2 hlbs hc0 hα hj m).norm hint_B
      measurableSet_Ioo fun x hx ↦ ?_
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), abs_mul,
      abs_of_nonneg (pow_nonneg (one_div_nonneg.mpr hx_pos.le) _),
      abs_of_nonneg (snrContPdf_nonneg hlbs.le hc0 hα hj x)]
    have hle := mul_le_mul_of_nonneg_left (hB x)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))
        (pow_nonneg (one_div_nonneg.mpr hx_pos.le) (m + 1)))
    linarith [show 1 / ((m : ℝ) + 1) * (1 / x) ^ (m + 1) * B =
      B / ((m : ℝ) + 1) * (1 / x) ^ (m + 1) by ring]
  have hinv_int : ∫ x in Ioo (1 : ℝ) c, (1 / x) ^ (m + 1) ≤ 1 / (m : ℝ) := by
    let G : ℝ → ℝ := fun x ↦ -(1 / (m : ℝ)) * x ^ (-(m : ℝ))
    have hG_cont : ContinuousOn G (Icc 1 c) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Icc 1 c) ↦
        Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne')
    have hG_deriv : ∀ x ∈ Ioo (1 : ℝ) c, HasDerivAt G ((1 / x) ^ (m + 1)) x := by
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx.1
      have hd := (Real.hasDerivAt_rpow_const (p := -(m : ℝ)) (Or.inl hx0.ne')).const_mul
        (-(1 / (m : ℝ)))
      refine hd.congr_deriv ?_
      have hr : x ^ (-(m : ℝ) - 1) = (1 / x) ^ (m + 1) := by
        rw [show -(m : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ)) by push_cast; ring,
          Real.rpow_neg hx0.le, Real.rpow_natCast, one_div, inv_pow]
      rw [hr]
      field_simp [hm_pos.ne']
    have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hc
      hG_cont hG_deriv fun x hx ↦
        pow_nonneg (one_div_nonneg.mpr (zero_lt_one.trans hx.1).le) (m + 1)
    rw [_root_.intervalIntegral.integral_of_le hc, integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc]
    dsimp only [G]
    rw [Real.one_rpow, mul_one]
    have hcrpow : 0 ≤ c ^ (-(m : ℝ)) := Real.rpow_nonneg hc0.le _
    have hnn_mul : 0 ≤ (1 / (m : ℝ)) * c ^ (-(m : ℝ)) := mul_nonneg (by positivity) hcrpow
    linarith
  have hpull : ∫ x in Ioo (1 : ℝ) c, B / ((m : ℝ) + 1) * (1 / x) ^ (m + 1) =
      B / ((m : ℝ) + 1) * ∫ x in Ioo (1 : ℝ) c, (1 / x) ^ (m + 1) := integral_const_mul _ _
  calc
    ∫ x in Ioo (1 : ℝ) c,
        ‖(-1 : ℝ) ^ m / ((m : ℝ) + 1) * ((1 / x) ^ (m + 1) * snrContPdf lbs c α j x)‖
      ≤ B / ((m : ℝ) + 1) * ∫ x in Ioo (1 : ℝ) c, (1 / x) ^ (m + 1) := by rwa [hpull] at hmono
    _ ≤ B / ((m : ℝ) + 1) * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv_int (by positivity)
    _ ≤ B * (1 / (m : ℝ) ^ 2) := by
        rw [mul_one_div, mul_one_div, div_div]
        refine div_le_div_of_nonneg_left hB_pos.le (sq_pos_of_pos hm_pos) ?_
        nlinarith

private lemma summable_snrSeriesTerm_part1 {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    Summable fun i : ℕ ↦
      (-1 : ℝ) ^ i * (snrScalePhi lbs c α) ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
        Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) (snrScalePhi lbs c α) := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_pos : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  have hdom := (summable_integral_norm_I1 hlbs hc hα hj).mul_left (Real.Gamma (j : ℝ))
  refine Summable.of_norm_bounded hdom fun i ↦ ?_
  have hident : (-1 : ℝ) ^ i * (snrScalePhi lbs c α) ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
      Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) (snrScalePhi lbs c α) =
      Real.Gamma (j : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
        (-1 : ℝ) ^ i / ((i : ℝ) + 1) * (x ^ (i + 1) * snrContPdf lbs c α j x) := by
    rw [integral_const_mul, integral_pow_mul_snrContPdf_Ioo hlbs hc hα hj i]
    field_simp [hγ_pos.ne']
  rw [hident, norm_mul, Real.norm_of_nonneg hγ_pos.le]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hγ_pos.le

private lemma summable_snrSeriesTerm_part2 {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    Summable fun i : ℕ ↦
      (-1 : ℝ) ^ i * (snrScalePhi lbs c α) ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
        (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
          Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (snrScalePhi lbs c α)) := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_pos : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  have hdom := (summable_integral_norm_I2 hlbs hc hα hj).mul_left (Real.Gamma (j : ℝ))
  refine Summable.of_norm_bounded hdom fun i ↦ ?_
  have hident : (-1 : ℝ) ^ i * (snrScalePhi lbs c α) ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
      (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
        Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (snrScalePhi lbs c α)) =
      Real.Gamma (j : ℝ) * ∫ x in Ioo (1 : ℝ) c,
        (-1 : ℝ) ^ i / ((i : ℝ) + 1) * ((1 / x) ^ (i + 1) * snrContPdf lbs c α j x) := by
    rw [integral_const_mul, integral_inv_pow_mul_snrContPdf_Ioo hlbs hc hα hj i]
    field_simp [hγ_pos.ne']
  rw [hident, norm_mul, Real.norm_of_nonneg hγ_pos.le]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hγ_pos.le

/-- For `0 < lbs`, `1 ≤ c`, `0 < α`, and `1 ≤ j`, the SNR expectation series
`snrSeriesTerm lbs α (snrScalePhi lbs c α) j` is summable (`\label{eq:GJ}`). -/
theorem summable_snrSeriesTerm {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α) {j : ℕ}
    (hj : 1 ≤ j) :
    Summable (snrSeriesTerm lbs α (snrScalePhi lbs c α) j) :=
  (summable_snrSeriesTerm_part1 hlbs hc hα hj).add (summable_snrSeriesTerm_part2 hlbs hc hα hj)

private lemma eventually_abs_snrSeriesTerm_part1_le {α φ ε : ℝ} (hα : 0 < α) (hφ : 0 < φ)
    (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ i : ℕ in atTop,
      |(-1 : ℝ) ^ i * φ ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
        Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) φ| ≤ ε := by
  let K : ℝ := φ ^ ((j : ℝ) - 1) * Real.exp (-φ)
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos hφ _) (Real.exp_pos _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (j : ℝ) / α)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (K / ε)
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with i hi
  have hi₁ : (N₁ : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hi
  have hi₂ : (N₂ : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hi
  let s₁ : ℝ := -α / 2 * ((i : ℝ) + 1) + (j : ℝ)
  have hs₁_le1 : s₁ - 1 ≤ 0 := by
    dsimp only [s₁]
    have hgt := (div_lt_iff₀ hα).mp hN₁
    nlinarith
  have hug_le : Real.upperIncompleteGamma s₁ φ ≤ φ ^ (-α / 2 * ((i : ℝ) + 1)) * K := by
    rw [Real.upperIncompleteGamma_eq_integral hφ.le]
    have hint1 := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₁) hφ
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi φ) :=
      (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hφ).congr_fun
        (fun _ _ ↦ by simp only [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioi
    have hint2 : IntegrableOn (fun t : ℝ ↦ φ ^ (s₁ - 1) * Real.exp (-t)) (Ioi φ) :=
      hint_exp.const_mul (φ ^ (s₁ - 1))
    have hle_int : ∫ t in Ioi φ, t ^ (s₁ - 1) * Real.exp (-t) ≤
        ∫ t in Ioi φ, φ ^ (s₁ - 1) * Real.exp (-t) :=
      setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t (ht : φ < t) ↦
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hφ ht.le hs₁_le1)
          (Real.exp_nonneg _)
    have heval : ∫ t in Ioi φ, φ ^ (s₁ - 1) * Real.exp (-t) = φ ^ (s₁ - 1) * Real.exp (-φ) := by
      rw [integral_const_mul]
      have h1 := Real.upperIncompleteGamma_one_left hφ.le
      rw [Real.upperIncompleteGamma_eq_integral hφ.le] at h1
      have hcongr : ∫ t in Ioi φ, Real.exp (-t) =
          ∫ t in Ioi φ, t ^ ((1 : ℝ) - 1) * Real.exp (-t) :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          simp only [sub_self, Real.rpow_zero, one_mul]
      rw [hcongr, h1]
    rw [heval] at hle_int
    refine hle_int.trans_eq ?_
    dsimp only [s₁, K]
    rw [show -α / 2 * ((i : ℝ) + 1) + (j : ℝ) - 1 = -α / 2 * ((i : ℝ) + 1) + ((j : ℝ) - 1)
      by ring, Real.rpow_add hφ, mul_assoc]
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.rpow_pos_of_pos hφ _), abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1),
    abs_of_nonneg (Real.upperIncompleteGamma_nonneg s₁ φ)]
  have hφ_cancel : φ ^ (α / 2 * ((i : ℝ) + 1)) * φ ^ (-α / 2 * ((i : ℝ) + 1)) = 1 := by
    rw [← Real.rpow_add hφ, show α / 2 * ((i : ℝ) + 1) + -α / 2 * ((i : ℝ) + 1) = 0 by ring,
      Real.rpow_zero]
  calc
    φ ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) * Real.upperIncompleteGamma s₁ φ
      ≤ φ ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) * (φ ^ (-α / 2 * ((i : ℝ) + 1)) * K) :=
        mul_le_mul_of_nonneg_left hug_le (by positivity)
    _ = (φ ^ (α / 2 * ((i : ℝ) + 1)) * φ ^ (-α / 2 * ((i : ℝ) + 1))) * K / ((i : ℝ) + 1) := by
        ring
    _ = K / ((i : ℝ) + 1) := by rw [hφ_cancel, one_mul]
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have hgt := (div_lt_iff₀ hε).mp hN₂
        nlinarith

/-- Sharpness of the cutoff hypothesis `1 ≤ c`: whenever `0 < lbs`, `0 < c`, `c < 1`, `0 < α`, and
`1 ≤ j`, `snrScalePhi lbs c α < lbs * π` and `snrSeriesTerm lbs α (snrScalePhi lbs c α) j` fails
to be summable. -/
theorem not_summable_snrSeriesTerm_of_lt_one {lbs c α : ℝ} (hlbs : 0 < lbs) (hc0 : 0 < c)
    (hc1 : c < 1) (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    ¬ Summable (snrSeriesTerm lbs α (snrScalePhi lbs c α) j) := by
  intro hsum
  let φ := snrScalePhi lbs c α
  have hφ : 0 < φ := snrScalePhi_pos hlbs hc0 α
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  have hφ_lt : φ < lbs * Real.pi := by
    dsimp only [φ]
    rw [snrScalePhi_apply]
    exact mul_lt_of_lt_one_right hlp (Real.rpow_lt_one hc0.le hc1 (div_pos two_pos hα))
  let m : ℝ := (φ + lbs * Real.pi) / 2
  have hφ_m : φ < m := by dsimp only [m]; linarith
  have hm_lp : m < lbs * Real.pi := by dsimp only [m]; linarith
  have hm_pos : 0 < m := hφ.trans hφ_m
  let q : ℝ := (m / φ) ^ (α / 2)
  have hq_gt : 1 < q := Real.one_lt_rpow ((one_lt_div hφ).mpr hφ_m) (div_pos hα two_pos)
  let δ : ℝ := q - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hq_gt
  let C₀ : ℝ := (lbs * Real.pi - m) * m ^ ((j : ℝ) - 1) * Real.exp (-(lbs * Real.pi))
  have hC₀_pos : 0 < C₀ :=
    mul_pos (mul_pos (sub_pos.mpr hm_lp) (Real.rpow_pos_of_pos hm_pos _)) (Real.exp_pos _)
  have hpart2_lb : ∀ i : ℕ,
      C₀ * δ ≤ |(-1 : ℝ) ^ i * φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
        (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
          Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) φ)| := by
    intro i
    let s₂ : ℝ := α / 2 * (1 + (i : ℝ)) + (j : ℝ)
    have hs₂_ge1 : 1 ≤ s₂ := by
      dsimp only [s₂]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith [mul_pos (div_pos hα two_pos) (by positivity : (0 : ℝ) < 1 + (i : ℝ))]
    have hdiff_eq : Real.upperIncompleteGamma s₂ φ - Real.upperIncompleteGamma s₂ (lbs * Real.pi) =
        ∫ t in Ioc φ (lbs * Real.pi), t ^ (s₂ - 1) * Real.exp (-t) := by
      rw [Real.upperIncompleteGamma_eq_integral hφ.le,
        Real.upperIncompleteGamma_eq_integral hlp.le]
      have hint := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₂) hφ
      have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hφ_lt.le))
      rw [Ioc_union_Ioi_eq_Ioi hφ_lt.le] at hu
      linarith
    have hint_lb : (lbs * Real.pi - m) * (m ^ (s₂ - 1) * Real.exp (-(lbs * Real.pi))) ≤
        ∫ t in Ioc φ (lbs * Real.pi), t ^ (s₂ - 1) * Real.exp (-t) := by
      have hint_sub : IntegrableOn (fun t : ℝ ↦ t ^ (s₂ - 1) * Real.exp (-t))
          (Ioc φ (lbs * Real.pi)) :=
        (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₂) hφ).mono_set Ioc_subset_Ioi_self
      have hsub_set : Ioc m (lbs * Real.pi) ⊆ Ioc φ (lbs * Real.pi) :=
        Ioc_subset_Ioc_left hφ_m.le
      have h1 : ∫ t in Ioc m (lbs * Real.pi), m ^ (s₂ - 1) * Real.exp (-(lbs * Real.pi)) ≤
          ∫ t in Ioc m (lbs * Real.pi), t ^ (s₂ - 1) * Real.exp (-t) := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_sub.mono_set hsub_set) measurableSet_Ioc fun t ht ↦ ?_
        exact mul_le_mul (Real.rpow_le_rpow hm_pos.le ht.1.le (sub_nonneg.mpr hs₂_ge1))
          (Real.exp_le_exp.mpr (neg_le_neg ht.2)) (Real.exp_nonneg _)
          (Real.rpow_nonneg (hm_pos.trans ht.1).le _)
      have h2 : ∫ t in Ioc m (lbs * Real.pi), t ^ (s₂ - 1) * Real.exp (-t) ≤
          ∫ t in Ioc φ (lbs * Real.pi), t ^ (s₂ - 1) * Real.exp (-t) := by
        refine setIntegral_mono_set hint_sub ?_ hsub_set.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (Real.rpow_nonneg (hφ.trans ht.1).le _) (Real.exp_nonneg _)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hm_lp.le, smul_eq_mul] at h1
      exact h1.trans h2
    have hdiff_nn : 0 ≤ Real.upperIncompleteGamma s₂ φ -
        Real.upperIncompleteGamma s₂ (lbs * Real.pi) := by
      rw [hdiff_eq]; exact le_trans (by positivity) hint_lb
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hφ _), abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1),
      abs_sub_comm, abs_of_nonneg hdiff_nn, hdiff_eq]
    have hq_pow : φ ^ (-α / 2 * ((i : ℝ) + 1)) * m ^ (s₂ - 1) =
        m ^ ((j : ℝ) - 1) * q ^ (i + 1) := by
      dsimp only [s₂, q]
      rw [show -α / 2 * ((i : ℝ) + 1) = -(α / 2 * (((i + 1 : ℕ) : ℝ))) by push_cast; ring,
        show α / 2 * (1 + (i : ℝ)) + (j : ℝ) - 1 = α / 2 * (((i + 1 : ℕ) : ℝ)) + ((j : ℝ) - 1)
          by push_cast; ring,
        Real.rpow_add hm_pos, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hm_pos hφ).le,
        Real.div_rpow hm_pos.le hφ.le, Real.rpow_neg hφ.le]
      field_simp [(Real.rpow_pos_of_pos hφ (α / 2 * ((i + 1 : ℕ) : ℝ))).ne']
    have hbern : δ ≤ q ^ (i + 1) / ((i : ℝ) + 1) := by
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (i + 1)
      have hq_eq : 1 + δ = q := by dsimp only [δ]; ring
      rw [hq_eq, Nat.cast_add_one] at hb
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc
      C₀ * δ ≤ C₀ * (q ^ (i + 1) / ((i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hbern hC₀_pos.le
      _ = φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
            ((lbs * Real.pi - m) * (m ^ (s₂ - 1) * Real.exp (-(lbs * Real.pi)))) := by
          dsimp only [C₀]
          calc
            (lbs * Real.pi - m) * m ^ ((j : ℝ) - 1) * Real.exp (-(lbs * Real.pi)) *
                (q ^ (i + 1) / ((i : ℝ) + 1))
              = (lbs * Real.pi - m) * (m ^ ((j : ℝ) - 1) * q ^ (i + 1)) *
                  Real.exp (-(lbs * Real.pi)) / ((i : ℝ) + 1) := by ring
            _ = (lbs * Real.pi - m) * (φ ^ (-α / 2 * ((i : ℝ) + 1)) * m ^ (s₂ - 1)) *
                  Real.exp (-(lbs * Real.pi)) / ((i : ℝ) + 1) := by rw [← hq_pow]
            _ = φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
                  ((lbs * Real.pi - m) * (m ^ (s₂ - 1) * Real.exp (-(lbs * Real.pi)))) := by ring
      _ ≤ φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
            ∫ t in Ioc φ (lbs * Real.pi), t ^ (s₂ - 1) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hint_lb (by positivity)
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_nhds] at htend
  have hpart1_ub := eventually_abs_snrSeriesTerm_part1_le hα hφ
    (by positivity : 0 < C₀ * δ / 2) j
  obtain ⟨i, hdist, hub⟩ := ((htend (C₀ * δ / 2) (by positivity)).and hpart1_ub).exists
  rw [Real.dist_eq, sub_zero, snrSeriesTerm_apply] at hdist
  let A : ℝ := (-1 : ℝ) ^ i * φ ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
    Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) φ
  let D : ℝ := (-1 : ℝ) ^ i * φ ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
    (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
      Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) φ)
  have hlb : C₀ * δ ≤ |D| := hpart2_lb i
  have hub' : |A| ≤ C₀ * δ / 2 := hub
  have hdist' : |A + D| < C₀ * δ / 2 := hdist
  have htri : |D| ≤ |A + D| + |A| := by
    have h := abs_add_le (A + D) (-A)
    rw [add_neg_cancel_comm, abs_neg] at h
    exact h
  linarith

/-! ### Closed-Form Appendix A Evaluations of `I₁`, `I₂`, and `I₃` -/

/-- Closed-form series evaluation of `I₁` (`\label{eq:i1}`). -/
theorem snrIntegralI1_eq {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α) {j : ℕ}
    (hj : 1 ≤ j) :
    snrIntegralI1 lbs c α j =
      1 / Real.Gamma (j : ℝ) *
        ∑' i : ℕ, (-1 : ℝ) ^ i * (snrScalePhi lbs c α) ^ (α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
          Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ)) (snrScalePhi lbs c α) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [snrIntegralI1_apply, integral_Ioc_eq_integral_Ioo]
  let F : ℕ → ℝ → ℝ := fun i x ↦
    (-1 : ℝ) ^ i / ((i : ℝ) + 1) * (x ^ (i + 1) * snrContPdf lbs c α j x)
  have hF_int : ∀ i : ℕ, Integrable (F i) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    integrableOn_seriesTerm_I1 hlbs hc0 hα hj
  have hpt : ∫ x in Ioo (0 : ℝ) 1, Real.log (1 + x) * snrContPdf lbs c α j x =
      ∫ x in Ioo (0 : ℝ) 1, ∑' i : ℕ, F i x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have habs : |-x| < 1 := by rw [abs_neg, abs_of_pos hx.1]; exact hx.2
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).neg
    rw [neg_neg, sub_neg_eq_add] at hlog
    rw [← hlog.tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    dsimp only [F]
    rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ)]
    ring
  rw [hpt, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (summable_integral_norm_I1 hlbs hc hα hj), ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, integral_pow_mul_snrContPdf_Ioo hlbs hc hα hj i]
  ring

/-- Closed-form series evaluation of `I₂` (`\label{eq:i2}`). -/
theorem snrIntegralI2_eq {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α) {j : ℕ}
    (hj : 1 ≤ j) :
    snrIntegralI2 lbs c α j =
      1 / Real.Gamma (j : ℝ) *
        ∑' i : ℕ, (-1 : ℝ) ^ i * (snrScalePhi lbs c α) ^ (-α / 2 * ((i : ℝ) + 1)) / ((i : ℝ) + 1) *
          (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ)) (lbs * Real.pi) -
            Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ))
              (snrScalePhi lbs c α)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [snrIntegralI2_apply, integral_Ioc_eq_integral_Ioo]
  let F : ℕ → ℝ → ℝ := fun i x ↦
    (-1 : ℝ) ^ i / ((i : ℝ) + 1) * ((1 / x) ^ (i + 1) * snrContPdf lbs c α j x)
  have hF_int : ∀ i : ℕ, Integrable (F i) (volume.restrict (Ioo (1 : ℝ) c)) :=
    integrableOn_seriesTerm_I2 hlbs hc0 hα hj
  have hpt : ∫ x in Ioo (1 : ℝ) c, Real.log (1 + 1 / x) * snrContPdf lbs c α j x =
      ∫ x in Ioo (1 : ℝ) c, ∑' i : ℕ, F i x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    have habs : |-(1 / x)| < 1 := by
      rw [abs_neg, abs_of_pos (one_div_pos.mpr hx_pos)]
      exact (div_lt_one hx_pos).mpr hx.1
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).neg
    rw [neg_neg, sub_neg_eq_add] at hlog
    rw [← hlog.tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    dsimp only [F]
    rw [neg_eq_neg_one_mul (1 / x), mul_pow, pow_succ (-1 : ℝ)]
    ring
  rw [hpt, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (summable_integral_norm_I2 hlbs hc hα hj), ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, integral_inv_pow_mul_snrContPdf_Ioo hlbs hc hα hj i]
  ring

private lemma hasDerivAt_deriv_upperIncompleteGamma_left (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a y) s)
      (-(Real.log x * x ^ (s - 1) * Real.exp (-x))) x := by
  let a₀ : ℝ := x / 2
  have ha₀ : 0 < a₀ := half_pos hx
  have hax : a₀ < x := half_lt_self hx
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t * t ^ (s - 1) * Real.exp (-t)) (Ioi 0) :=
    fun t ht ↦ (((Real.continuousAt_log ht.ne').mul
      (continuousAt_id.rpow_const (Or.inl ht.ne'))).mul
      (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log t * t ^ (s - 1) * Real.exp (-t))
      volume a₀ x :=
    (hcont.mono (by rw [uIcc_of_le hax.le]; exact fun t ht ↦ ha₀.trans_le ht.1)).intervalIntegrable
  have hderiv : HasDerivAt
      (fun y : ℝ ↦ ∫ t in a₀..y, Real.log t * t ^ (s - 1) * Real.exp (-t))
      (Real.log x * x ^ (s - 1) * Real.exp (-x)) x :=
    _root_.intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (((Real.continuousAt_log hx.ne').mul
        (continuousAt_id.rpow_const (Or.inl hx.ne'))).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)
  let c₀ : ℝ := deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a a₀) s
  refine (hderiv.const_sub c₀).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hax] with y hy
  have hy_pos : 0 < y := ha₀.trans hy
  dsimp only [c₀]
  rw [Real.deriv_upperIncompleteGamma_left s hy_pos, Real.deriv_upperIncompleteGamma_left s ha₀,
    _root_.intervalIntegral.integral_of_le hy.le]
  have hint_a₀ := Real.integrableOn_log_mul_rpow_mul_exp_neg_Ioi s ha₀
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_a₀.mono_set Ioc_subset_Ioi_self) (hint_a₀.mono_set (Ioi_subset_Ioi hy.le))
  rw [Ioc_union_Ioi_eq_Ioi hy.le] at hu
  linarith

/-- Closed-form incomplete-gamma and parameter-derivative evaluation of `I₃` (`\label{eq:i3}`). -/
theorem snrIntegralI3_eq {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α) {j : ℕ}
    (hj : 1 ≤ j) :
    snrIntegralI3 lbs c α j =
      α / (2 * Real.Gamma (j : ℝ)) *
        (Real.log (snrScalePhi lbs c α) *
            (Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) -
              Real.upperIncompleteGamma (j : ℝ) (snrScalePhi lbs c α)) -
          deriv (fun a : ℝ ↦
            Real.upperIncompleteGamma a (lbs * Real.pi) -
              Real.upperIncompleteGamma a (snrScalePhi lbs c α)) (j : ℝ)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let φ := snrScalePhi lbs c α
  have hφ : 0 < φ := snrScalePhi_pos hlbs hc0 α
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
  let F : ℝ → ℝ := fun x ↦
    α / (2 * Real.Gamma (j : ℝ)) *
      (Real.log φ * Real.upperIncompleteGamma (j : ℝ) (φ * x ^ (-2 / α)) -
        deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a (φ * x ^ (-2 / α))) (j : ℝ))
  have hF_cont : ContinuousOn F (Icc 1 c) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    have hu_pos : 0 < φ * y ^ (-2 / α) := mul_pos hφ (Real.rpow_pos_of_pos hy0 (-2 / α))
    have hu_cont : ContinuousAt (fun z : ℝ ↦ φ * z ^ (-2 / α)) y :=
      continuousAt_scale_rpow φ α hy0
    have hcont1 : ContinuousAt (Real.upperIncompleteGamma (j : ℝ)) (φ * y ^ (-2 / α)) :=
      (Real.continuousOn_upperIncompleteGamma_Ioi (j : ℝ)).continuousAt (Ioi_mem_nhds hu_pos)
    have hcont2 : ContinuousAt
        (fun u : ℝ ↦ deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a u) (j : ℝ))
        (φ * y ^ (-2 / α)) :=
      (hasDerivAt_deriv_upperIncompleteGamma_left (j : ℝ) hu_pos).continuousAt
    have hcomp1 : ContinuousAt
        (fun z : ℝ ↦ Real.upperIncompleteGamma (j : ℝ) (φ * z ^ (-2 / α))) y :=
      ContinuousAt.comp (f := fun z : ℝ ↦ φ * z ^ (-2 / α)) hcont1 hu_cont
    have hcomp2 : ContinuousAt
        (fun z : ℝ ↦
          deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a (φ * z ^ (-2 / α))) (j : ℝ)) y :=
      ContinuousAt.comp (f := fun z : ℝ ↦ φ * z ^ (-2 / α)) hcont2 hu_cont
    exact (ContinuousAt.mul continuousAt_const
      ((ContinuousAt.mul continuousAt_const hcomp1).sub hcomp2)).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (1 : ℝ) c, HasDerivAt F (Real.log x * snrContPdf lbs c α j x) x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    let u : ℝ := φ * x ^ (-2 / α)
    have hu_pos : 0 < u := mul_pos hφ (Real.rpow_pos_of_pos hx0 (-2 / α))
    have hinner : HasDerivAt (fun y : ℝ ↦ φ * y ^ (-2 / α))
        (φ * ((-2 / α) * x ^ (-2 / α - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul φ
    have hd1 := ((Real.hasDerivAt_upperIncompleteGamma (j : ℝ) hu_pos).comp x hinner).const_mul
      (Real.log φ)
    have hd2 := (hasDerivAt_deriv_upperIncompleteGamma_left (j : ℝ) hu_pos).comp x hinner
    refine ((hd1.sub hd2).const_mul (α / (2 * Real.Gamma (j : ℝ)))).congr_deriv ?_
    rw [snrContPdf_of_mem_Ioo lbs c α j hx0 hx.2, Real.rpow_sub hx0, Real.rpow_one]
    have hlog_u : Real.log φ - Real.log u = 2 / α * Real.log x := by
      dsimp only [u]
      rw [Real.log_mul hφ.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
      ring
    have hrpow_j : u ^ ((j : ℝ) - 1) * u = u ^ j := by
      rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel, Real.rpow_natCast]
    change α / (2 * Real.Gamma (j : ℝ)) *
        (Real.log φ * (-(u ^ ((j : ℝ) - 1) * Real.exp (-u)) * (φ * (-2 / α * (x ^ (-2 / α) / x)))) -
          -(Real.log u * u ^ ((j : ℝ) - 1) * Real.exp (-u)) *
            (φ * (-2 / α * (x ^ (-2 / α) / x)))) =
      Real.log x * (2 * u ^ j / (α * x * Real.Gamma (j : ℝ)) * Real.exp (-u))
    have hfactor : Real.log φ *
          (-(u ^ ((j : ℝ) - 1) * Real.exp (-u)) * (φ * (-2 / α * (x ^ (-2 / α) / x)))) -
        -(Real.log u * u ^ ((j : ℝ) - 1) * Real.exp (-u)) *
          (φ * (-2 / α * (x ^ (-2 / α) / x))) =
        (Real.log φ - Real.log u) * (u ^ ((j : ℝ) - 1) * (φ * x ^ (-2 / α))) *
          (2 / (α * x)) * Real.exp (-u) := by ring
    rw [hfactor, hlog_u]
    have hu_def : φ * x ^ (-2 / α) = u := rfl
    rw [hu_def, hrpow_j]
    field_simp [hα.ne', hx0.ne', hγ]
  have hnn : ∀ x ∈ Ioo (1 : ℝ) c, 0 ≤ Real.log x * snrContPdf lbs c α j x := fun x hx ↦
    mul_nonneg (Real.log_nonneg hx.1.le) (snrContPdf_nonneg hlbs.le hc0 hα hj x)
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hc
    hF_cont hderiv hnn
  rw [_root_.intervalIntegral.integral_of_le hc, ← snrIntegralI3_apply] at hftc
  have hphi_c : φ * c ^ (-2 / α) = lbs * Real.pi := by
    dsimp only [φ]
    rw [snrScalePhi_apply, mul_assoc, ← Real.rpow_add hc0,
      show 2 / α + -2 / α = 0 by ring, Real.rpow_zero, mul_one]
  dsimp only [F] at hftc
  rw [hphi_c, Real.one_rpow, mul_one] at hftc
  have hderiv_sub :
      deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a (lbs * Real.pi) -
        Real.upperIncompleteGamma a φ) (j : ℝ) =
      deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a (lbs * Real.pi)) (j : ℝ) -
        deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a φ) (j : ℝ) :=
    deriv_sub (Real.differentiableAt_upperIncompleteGamma_left (j : ℝ) hlp)
      (Real.differentiableAt_upperIncompleteGamma_left (j : ℝ) hφ)
  rw [hftc, hderiv_sub]
  ring

/-! ### Exact SNR Log-Expectation Formula (Theorem 1, Part 1) -/

/-- Exact closed-form formula for `E[log₂(1 + SNR_j)]` under a homogeneous planar PPP with
`0 < rate`, `1 ≤ c`, `0 < α`, and `1 ≤ j` (`\label{thm:expectation_log_snr}`,
`\label{eq:SNR_theorem}`). -/
theorem expectation_log_snr_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) =
      1 / (Real.log 2 * Real.Gamma (j : ℝ)) *
          snrSeriesG (rate : ℝ) α (snrScalePhi (rate : ℝ) c α) j +
        Real.logb 2 (1 + c) *
          (1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ)) +
        α / (2 * Real.log 2 * Real.Gamma (j : ℝ)) *
          (Real.log (snrScalePhi (rate : ℝ) c α) *
              (Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) -
                Real.upperIncompleteGamma (j : ℝ) (snrScalePhi (rate : ℝ) c α)) -
            deriv (fun a : ℝ ↦
              Real.upperIncompleteGamma a ((rate : ℝ) * Real.pi) -
                Real.upperIncompleteGamma a (snrScalePhi (rate : ℝ) c α)) (j : ℝ)) := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  rw [expectation_log_snr_decomp hPPP hrate u₀ hc hα hj,
    snrIntegralI1_eq hrate_pos hc hα hj,
    snrIntegralI2_eq hrate_pos hc hα hj,
    snrIntegralI3_eq hrate_pos hc hα hj,
    snrAtomTermR_apply, snrSeriesG_apply]
  have htsum := (summable_snrSeriesTerm_part1 hrate_pos hc hα hj).tsum_add
    (summable_snrSeriesTerm_part2 hrate_pos hc hα hj)
  have htsum_eq : (∑' i : ℕ, snrSeriesTerm (rate : ℝ) α (snrScalePhi (rate : ℝ) c α) j i) =
      (∑' i : ℕ, (-1 : ℝ) ^ i * (snrScalePhi (rate : ℝ) c α) ^ (α / 2 * ((i : ℝ) + 1)) /
          ((i : ℝ) + 1) *
          Real.upperIncompleteGamma (-α / 2 * ((i : ℝ) + 1) + (j : ℝ))
            (snrScalePhi (rate : ℝ) c α)) +
      (∑' i : ℕ, (-1 : ℝ) ^ i * (snrScalePhi (rate : ℝ) c α) ^ (-α / 2 * ((i : ℝ) + 1)) /
          ((i : ℝ) + 1) *
          (Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ))
              ((rate : ℝ) * Real.pi) -
            Real.upperIncompleteGamma (α / 2 * (1 + (i : ℝ)) + (j : ℝ))
              (snrScalePhi (rate : ℝ) c α))) := by
    rw [← htsum]
    rfl
  rw [htsum_eq]
  ring

/-- Concrete planar-PPP counterexample on `planarPoissonLaw 1` (`j = 2`, `c = 2`, `α = 2`,
`u₀ = 0`) showing that replacing `Γ(j)` by `Γ(j + 1)` in the cutoff atom term of
`\label{eq:elogsnr}` (`7.appendix.tex`, lines 7 and 53) yields a value strictly distinct from the
true expectation `E[log₂(1 + SNR_2)]`. -/
theorem expectation_log_snr_ne_appendix_atom_typo :
    (∫ μ, Real.logb 2 (1 + linkSNR 2 2 (kthNearestDist μ 0 2)) ∂planarPoissonLaw 1) ≠
      1 / (Real.log 2 * Real.Gamma (2 : ℝ)) *
          snrSeriesG 1 2 (snrScalePhi 1 2 2) 2 +
        Real.logb 2 (1 + 2) *
          (1 - Real.upperIncompleteGamma (2 : ℝ) (1 * Real.pi) / Real.Gamma ((2 + 1 : ℕ) : ℝ)) +
        2 / (2 * Real.log 2 * Real.Gamma (2 : ℝ)) *
          (Real.log (snrScalePhi 1 2 2) *
              (Real.upperIncompleteGamma (2 : ℝ) (1 * Real.pi) -
                Real.upperIncompleteGamma (2 : ℝ) (snrScalePhi 1 2 2)) -
            deriv (fun a : ℝ ↦
              Real.upperIncompleteGamma a (1 * Real.pi) -
                Real.upperIncompleteGamma a (snrScalePhi 1 2 2)) (2 : ℝ)) := by
  have hexact := expectation_log_snr_eq (isPoissonRandomMeasure_planarPoissonLaw 1)
    zero_lt_one 0 (by norm_num : (1 : ℝ) ≤ 2) two_pos (by decide : 1 ≤ 2)
  dsimp only [id] at hexact
  push_cast at hexact ⊢
  rw [hexact]
  intro heq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb : 0 < Real.logb 2 3 := div_pos (Real.log_pos (by norm_num)) hlog2
  have hug_pos : 0 < Real.upperIncompleteGamma 2 (1 * Real.pi) :=
    Real.upperIncompleteGamma_pos_of_pos_right (mul_pos zero_lt_one Real.pi_pos)
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG3 : Real.Gamma 3 = 2 := by
    have h := Real.Gamma_nat_eq_factorial 3
    norm_num at h ⊢
  rw [show (1 : ℝ) + 2 = 3 by norm_num, hG2, hG3] at heq
  nlinarith

end Papers.arxiv_2104_09823

end
