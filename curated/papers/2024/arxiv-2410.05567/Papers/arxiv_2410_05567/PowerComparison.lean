module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05567.LinearRegression
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2410_05567.PowerTools
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Exchangeable Local Power Comparison (Lemma S.23)

Formalizes **Lemma S.23** from
`ArxivVersionFinal.tex` (`arXiv:2410.05567v1`, lines 3184--3261),
comparing the exchangeable Gaussian asymptotic power $\pi(h, \rho)$ against the i.i.d.-error
asymptotic power $\pi(h, 0) = \Phi(h - z_\alpha)$ via $\Delta \pi(h, \rho) = \pi(h, \rho) -
\pi(h, 0)$.

## Main declarations

- `exchangeablePowerDiff`: power difference $\Delta \pi(h, \rho) = \pi(h, \rho) - \pi(h, 0)$.
- `exchangeableLocalPower_zero`, `exchangeableLocalPower_eq_chiSquared`: closed-form i.i.d. power
  $\pi(h, 0) = \Phi(h - z_\alpha)$ and $\chi_1^2$ integral representation of $\pi(h, \rho)$.
- `exchangeablePowerDiff_zero_signal`, `exists_lemmaS23_part1_counterexample`: erratum witness
  showing $\Delta \pi(0, \rho) = 0$ at $h = 0$.
- `exchangeablePowerDiff_pos_of_small_signal`: repaired **Lemma S.23(1)** (power gain for small
  positive signals $0 < h \le \frac{1}{2}\sqrt{1 - \rho}(z_\alpha + \sqrt{z_\alpha^2 + 12})$).
- `exchangeablePowerDiff_neg_of_large_signal`: **Lemma S.23(2)** (power loss for large signals
  with $0 < z_\alpha$).
- `tendsto_exchangeablePowerDiff_atTop`: **Lemma S.23(3)** (diminishing power difference
  $\lim_{h \to \infty} \Delta \pi(h, \rho) = 0$).

## Formalization Notes

- **Lemma S.23(1)** (`ArxivVersionFinal.tex` line 3200): the condition
  $h \le \frac{1}{2}\sqrt{1 - \rho}(z_\alpha + \sqrt{z_\alpha^2 + 12})$ with $h \in [0, \infty)$
  admits $h = 0$, where $\Delta \pi(0, \rho) = 0 \not> 0$. Restricting to $0 < h$ restores strict
  positivity.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_05567

/-! ### 1. Exchangeable Power Difference and $\chi_1^2$ Representation -/

section BasicIdentities

/-- Asymptotic power difference $\Delta \pi(h, \rho) = \pi(h, \rho) - \pi(h, 0)$ between
exchangeable correlation $\rho$ and independent errors $\rho = 0$. -/
noncomputable def exchangeablePowerDiff (h zα ρ : ℝ) : ℝ :=
  exchangeableLocalPower h zα ρ - exchangeableLocalPower h zα 0

lemma exchangeablePowerDiff_def (h zα ρ : ℝ) :
    exchangeablePowerDiff h zα ρ = exchangeableLocalPower h zα ρ - exchangeableLocalPower h zα 0 :=
  rfl

/-- At $\rho = 0$, $\pi(h, 0) = \Phi(h - z_\alpha)$. -/
theorem exchangeableLocalPower_zero (h zα : ℝ) :
    exchangeableLocalPower h zα 0 = stdNormalCdf (h - zα) := by
  rw [exchangeableLocalPower_def]
  simp only [zero_mul, zero_add, sub_zero, Real.sqrt_one, div_one, integral_const, probReal_univ,
    one_smul]

/-- $\pi(h, \rho)$ written as an expectation under `TauCeti.Probability.chiSquaredMeasure 1`. -/
theorem exchangeableLocalPower_eq_chiSquared (h zα ρ : ℝ) :
    exchangeableLocalPower h zα ρ =
      ∫ t : ℝ, stdNormalCdf (h / Real.sqrt (ρ * t + 1 - ρ) - zα)
        ∂TauCeti.Probability.chiSquaredMeasure 1 := by
  rw [exchangeableLocalPower_def, ← TauCeti.Probability.gaussianReal_map_sq]
  have hf_meas :
      AEStronglyMeasurable (fun t : ℝ ↦ stdNormalCdf (h / Real.sqrt (ρ * t + 1 - ρ) - zα))
        ((gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact continuous_stdNormalCdf.measurable.comp
      ((measurable_const.div (continuous_sqrt.measurable.comp
        (((measurable_const.mul measurable_id).add measurable_const).sub measurable_const))).sub
        measurable_const)
  rw [integral_map (continuous_pow 2).measurable.aemeasurable hf_meas]

/-- At zero signal $h = 0$, $\pi(0, \rho) = \Phi(-z_\alpha)$ identically in $\rho$, so
$\Delta \pi(0, \rho) = 0$. -/
theorem exchangeablePowerDiff_zero_signal (zα ρ : ℝ) :
    exchangeablePowerDiff 0 zα ρ = 0 := by
  rw [exchangeablePowerDiff_def, exchangeableLocalPower_zero, exchangeableLocalPower_def]
  simp only [zero_div, zero_sub, integral_const, probReal_univ, one_smul, sub_self]

/-- **Erratum counterexample for Lemma S.23(1)**: with $c_{\min} = 1/4$, $\rho = 1/2 \in
(0, 1 - c_{\min}]$, $z_\alpha = 1 > 0$, and $h = 0$, the threshold
$h \le \frac{1}{2}\sqrt{1 - \rho}(z_\alpha + \sqrt{z_\alpha^2 + 12})$ holds yet
$\Delta \pi(h, \rho) = 0 \not> 0$. -/
theorem exists_lemmaS23_part1_counterexample :
    ∃ (c_min ρ zα h : ℝ), c_min ∈ Set.Ioo 0 1 ∧ ρ ∈ Set.Ioc 0 (1 - c_min) ∧ 0 < zα ∧ 0 ≤ h ∧
      h ≤ (1 / 2 : ℝ) * Real.sqrt (1 - ρ) * (zα + Real.sqrt (zα ^ 2 + 12)) ∧
      ¬ 0 < exchangeablePowerDiff h zα ρ := by
  refine ⟨1 / 4, 1 / 2, 1, 0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, le_rfl, by positivity, ?_⟩
  rw [exchangeablePowerDiff_zero_signal]
  exact lt_irrefl 0

/-- Shared-carrier counterexample to Lemma S.23(1) (`\label{lemma: properties of D pi}`,
`ArxivVersionFinal.tex:L3195-3205`) at the unguarded zero-signal boundary $h = 0$: all stated
conditions on $(c_{\min}, \rho, z_\alpha, h)$ hold while $\Delta\pi(0, \rho) = 0 \not> 0$
(repaired for all $h > 0$ in `exchangeablePowerDiff_pos_of_small_signal`). -/
theorem counterexample_lemmaS23_part1 :
    ∃ (c_min ρ zα h : ℝ), c_min ∈ Set.Ioo 0 1 ∧ ρ ∈ Set.Ioc 0 (1 - c_min) ∧ 0 < zα ∧ 0 ≤ h ∧
      h ≤ (1 / 2 : ℝ) * Real.sqrt (1 - ρ) * (zα + Real.sqrt (zα ^ 2 + 12)) ∧
      ¬ 0 < exchangeablePowerDiff h zα ρ :=
  exists_lemmaS23_part1_counterexample

end BasicIdentities

/-! ### 2. Small-Signal Power Gain (Repaired Lemma S.23(1)) -/

section SmallSignal

private lemma hasDerivAt_inv_sqrt_affine {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    let s : ℝ → ℝ := fun y ↦ ρ * y + 1 - ρ
    HasDerivAt (fun y ↦ (Real.sqrt (s y))⁻¹) (-(1 / 2 : ℝ) * ρ * (s t * Real.sqrt (s t))⁻¹) t := by
  dsimp only
  set s : ℝ → ℝ := fun y ↦ ρ * y + 1 - ρ
  have hs_pos : 0 < s t := by dsimp [s]; nlinarith
  have hsq_pos : 0 < Real.sqrt (s t) := Real.sqrt_pos.mpr hs_pos
  have hs_deriv : HasDerivAt s ρ t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ ρ * y) ρ t := by
      simpa using (hasDerivAt_id t).const_mul ρ
    simpa [s] using (h1.add_const (1 : ℝ)).sub_const ρ
  have hsq_deriv : HasDerivAt (fun y ↦ Real.sqrt (s y)) (ρ / (2 * Real.sqrt (s t))) t :=
    hs_deriv.sqrt hs_pos.ne'
  refine (hsq_deriv.inv hsq_pos.ne').congr_deriv ?_
  dsimp only [s]
  have hsq2 : Real.sqrt (ρ * t + 1 - ρ) ^ 2 = ρ * t + 1 - ρ := Real.sq_sqrt hs_pos.le
  rw [hsq2]
  field_simp [hs_pos.ne', hsq_pos.ne']

private lemma hasDerivAt_mul_sqrt_affine {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {t : ℝ}
    (ht : 0 < t) :
    let s : ℝ → ℝ := fun y ↦ ρ * y + 1 - ρ
    HasDerivAt (fun y ↦ (s y * Real.sqrt (s y))⁻¹)
      (-(3 / 2 : ℝ) * ρ * (s t ^ 2 * Real.sqrt (s t))⁻¹) t := by
  dsimp only
  set s : ℝ → ℝ := fun y ↦ ρ * y + 1 - ρ
  have hs_pos : 0 < s t := by dsimp [s]; nlinarith
  have hsq_pos : 0 < Real.sqrt (s t) := Real.sqrt_pos.mpr hs_pos
  have hs_deriv : HasDerivAt s ρ t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ ρ * y) ρ t := by
      simpa using (hasDerivAt_id t).const_mul ρ
    simpa [s] using (h1.add_const (1 : ℝ)).sub_const ρ
  have hsq_deriv : HasDerivAt (fun y ↦ Real.sqrt (s y)) (ρ / (2 * Real.sqrt (s t))) t :=
    hs_deriv.sqrt hs_pos.ne'
  have hprod := hs_deriv.mul hsq_deriv
  have hprod_ne : s t * Real.sqrt (s t) ≠ 0 := mul_ne_zero hs_pos.ne' hsq_pos.ne'
  refine (hprod.inv hprod_ne).congr_deriv ?_
  dsimp only [Pi.mul_apply, s] at *
  have hsq2 : Real.sqrt (ρ * t + 1 - ρ) ^ 2 = ρ * t + 1 - ρ := Real.sq_sqrt hs_pos.le
  field_simp [hs_pos.ne', hsq_pos.ne']
  rw [hsq2]
  ring

private lemma integrable_stdNormalCdf_chiSq (h zα ρ : ℝ) :
    Integrable (fun t : ℝ ↦ stdNormalCdf (h / Real.sqrt (ρ * t + 1 - ρ) - zα))
      (TauCeti.Probability.chiSquaredMeasure 1) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact continuous_stdNormalCdf.measurable.comp
      ((measurable_const.div (continuous_sqrt.measurable.comp
        (((measurable_const.mul measurable_id).add measurable_const).sub measurable_const))).sub
        measurable_const)
  · rw [Real.norm_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _), stdNormalCdf_def]
    exact cdf_le_one _ _

/-- **Repaired Lemma S.23(1) (power gain with small positive signal)**: for
$\rho \in (0, 1 - c_{\min}]$ ($c_{\min} \in (0, 1)$), if
$0 < h \le \frac{1}{2}\sqrt{1 - \rho}(z_\alpha + \sqrt{z_\alpha^2 + 12})$, then
$\Delta \pi(h, \rho) > 0$. -/
theorem exchangeablePowerDiff_pos_of_small_signal {c_min ρ zα h : ℝ}
    (hc_min : c_min ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioc 0 (1 - c_min)) (hh_pos : 0 < h)
    (hh_le : h ≤ (1 / 2 : ℝ) * Real.sqrt (1 - ρ) * (zα + Real.sqrt (zα ^ 2 + 12))) :
    0 < exchangeablePowerDiff h zα ρ := by
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := by linarith [hρ.2, hc_min.1]
  let s : ℝ → ℝ := fun t ↦ ρ * t + 1 - ρ
  let q : ℝ → ℝ := fun t ↦ h / Real.sqrt (s t)
  let g : ℝ → ℝ := fun t ↦ stdNormalCdf (q t - zα)
  let g' : ℝ → ℝ := fun t ↦
    -(1 / 2 : ℝ) * h * ρ * stdNormalPdf (q t - zα) * (s t * Real.sqrt (s t))⁻¹
  have hs_pos {t : ℝ} (ht : 0 ≤ t) : 0 < s t := by dsimp [s]; nlinarith
  have hcont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
    refine continuous_stdNormalCdf.comp_continuousOn ?_
    refine ContinuousOn.sub ?_ continuousOn_const
    refine continuousOn_const.div (ContinuousOn.sqrt ?_) fun t ht ↦ ?_
    · exact ((continuous_const.mul continuous_id).add continuous_const).sub
        continuous_const |>.continuousOn
    · exact (Real.sqrt_pos.mpr (hs_pos ht)).ne'
  have hg_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt g (g' t) t := by
    have hq_deriv :
        HasDerivAt q (-(1 / 2 : ℝ) * h * ρ * (s t * Real.sqrt (s t))⁻¹) t := by
      have hinv := hasDerivAt_inv_sqrt_affine hρ0 hρ1 ht.le
      simpa [q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hinv.const_mul h
    have hu_deriv := hq_deriv.sub_const zα
    have hcdf := (hasDerivAt_stdNormalCdf (q t - zα)).comp t hu_deriv
    refine hcdf.congr_deriv ?_
    dsimp only [g']
    ring
  have hg_deriv2 {t : ℝ} (ht : 0 < t) :
      HasDerivAt g'
        (h * ρ ^ 2 * stdNormalPdf (q t - zα) * (3 + zα * q t - q t ^ 2) /
          (4 * s t ^ 2 * Real.sqrt (s t))) t := by
    have hs_p : 0 < s t := hs_pos ht.le
    have hsq_p : 0 < Real.sqrt (s t) := Real.sqrt_pos.mpr hs_p
    have hq_deriv :
        HasDerivAt q (-(1 / 2 : ℝ) * h * ρ * (s t * Real.sqrt (s t))⁻¹) t := by
      have hinv := hasDerivAt_inv_sqrt_affine hρ0 hρ1 ht.le
      simpa [q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hinv.const_mul h
    have hu_deriv := hq_deriv.sub_const zα
    have hpdf_deriv := (hasDerivAt_stdNormalPdf (q t - zα)).comp t hu_deriv
    have hden_deriv := hasDerivAt_mul_sqrt_affine hρ0 hρ1 ht
    have hprod := (hpdf_deriv.const_mul (-(1 / 2 : ℝ) * h * ρ)).mul hden_deriv
    refine hprod.congr_deriv ?_
    dsimp only [Function.comp_apply, s] at *
    have hq_def : q t = h / Real.sqrt (ρ * t + 1 - ρ) := rfl
    rw [hq_def]
    field_simp [hs_p.ne', hsq_p.ne']
    ring_nf
  have hsc : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) g := by
    refine strictConvexOn_of_deriv2_pos (convex_Ici 0) hcont fun t ht ↦ ?_
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    have hs_p : 0 < s t := hs_pos ht.le
    have hsq_p : 0 < Real.sqrt (s t) := Real.sqrt_pos.mpr hs_p
    have hderiv_ev : deriv g =ᶠ[𝓝 t] g' := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact (hg_deriv hy).deriv
    have h2 : (deriv^[2] g) t = deriv g' t := hderiv_ev.deriv_eq
    rw [h2, (hg_deriv2 ht).deriv]
    have hpdf_pos : 0 < stdNormalPdf (q t - zα) := by
      rw [stdNormalPdf_def]
      exact gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hq_pos : 0 < q t := div_pos hh_pos hsq_p
    have hq_lt : q t < (1 / 2 : ℝ) * (zα + Real.sqrt (zα ^ 2 + 12)) := by
      have hs_gt : 1 - ρ < s t := by dsimp [s]; nlinarith
      have hsq_gt : Real.sqrt (1 - ρ) < Real.sqrt (s t) := Real.sqrt_lt_sqrt (by linarith) hs_gt
      have hsq_1r : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr (by linarith)
      have hdiv_lt : h / Real.sqrt (s t) < h / Real.sqrt (1 - ρ) :=
        div_lt_div_of_pos_left hh_pos hsq_1r hsq_gt
      have hdiv_le : h / Real.sqrt (1 - ρ) ≤ (1 / 2 : ℝ) * (zα + Real.sqrt (zα ^ 2 + 12)) := by
        rw [div_le_iff₀ hsq_1r]
        linarith
      exact hdiv_lt.trans_le hdiv_le
    have hquad_pos : 0 < 3 + zα * q t - q t ^ 2 := by
      have hz_lt : |zα| < Real.sqrt (zα ^ 2 + 12) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hlo : -Real.sqrt (zα ^ 2 + 12) < 2 * q t - zα := by
        linarith [le_abs_self zα]
      have hhi : 2 * q t - zα < Real.sqrt (zα ^ 2 + 12) := by linarith
      have hsq_lt : (2 * q t - zα) ^ 2 < zα ^ 2 + 12 := by
        have habs : |2 * q t - zα| < Real.sqrt (zα ^ 2 + 12) := abs_lt.mpr ⟨hlo, hhi⟩
        have hsq := sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
        simpa [Real.sq_sqrt (by positivity : 0 ≤ zα ^ 2 + 12)] using hsq
      linarith
    positivity
  let μ := TauCeti.Probability.chiSquaredMeasure 1
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hid_int : Integrable (id : ℝ → ℝ) μ := by
    have h1 := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff
      (k := 1) zero_lt_one 1).2 (by norm_num)
    simp only [Real.rpow_one] at h1
    exact h1
  have hg_int : Integrable (g ∘ id) μ := integrable_stdNormalCdf_chiSq h zα ρ
  have hjensen := hsc.ae_eq_const_or_map_average_lt hcont isClosed_Ici
    (TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1) hid_int hg_int
  have have_id : (⨍ t : ℝ, t ∂μ) = 1 := by
    rw [average_eq_integral]
    exact TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one
  have hnot_const : ¬ ((id : ℝ → ℝ) =ᵐ[μ] Function.const ℝ (⨍ t : ℝ, t ∂μ)) := by
    intro hae
    rw [have_id] at hae
    have hzero : μ {t : ℝ | t ≠ 1} = 0 := ae_iff.mp hae
    have hsing : μ ({1} : Set ℝ) = 0 :=
      TauCeti.Probability.chiSquaredMeasure_singleton zero_lt_one 1
    have huniv : μ Set.univ = 0 := by
      have hsub : (Set.univ : Set ℝ) ⊆ ({1} : Set ℝ) ∪ {t : ℝ | t ≠ 1} := fun t _ ↦ by
        by_cases ht : t = 1 <;> simp [ht]
      exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
        rw [hsing, hzero, add_zero]))) bot_le
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  have hlt := hjensen.resolve_left hnot_const
  rw [average_eq_integral, average_eq_integral] at hlt
  have hid_one : (∫ t : ℝ, t ∂μ) = 1 :=
    TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one
  rw [hid_one] at hlt
  have hg1 : g 1 = exchangeableLocalPower h zα 0 := by
    rw [exchangeableLocalPower_zero]
    simp [g, q, s]
  have hgt : (∫ t : ℝ, g t ∂μ) = exchangeableLocalPower h zα ρ :=
    (exchangeableLocalPower_eq_chiSquared h zα ρ).symm
  rw [exchangeablePowerDiff_def, ← hgt, ← hg1]
  linarith

end SmallSignal

/-! ### 3. Large-Signal Power Loss and Asymptotic Limit (Lemma S.23(2)--(3)) -/

section LargeSignalAndLimit

private lemma abs_sub_le_cdf_arg_of_gt {h zα ρ t : ℝ} (hzα : 0 < zα) (hh : 2 * zα < h)
    (hρ0 : 0 < ρ) (ht : 1 < t) :
    (|h / Real.sqrt (ρ * t + 1 - ρ) - zα| ≤ h - zα) := by
  have hrt : 1 < ρ * t + 1 - ρ := by nlinarith
  have hsq_pos : 0 < Real.sqrt (ρ * t + 1 - ρ) := Real.sqrt_pos.mpr (by linarith)
  have hsq_gt : 1 < Real.sqrt (ρ * t + 1 - ρ) :=
    Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < ρ * t + 1 - ρ)
  have hdiv_pos : 0 < h / Real.sqrt (ρ * t + 1 - ρ) := div_pos (by linarith) hsq_pos
  have hdiv_le : h / Real.sqrt (ρ * t + 1 - ρ) ≤ h := div_le_self (by linarith) hsq_gt.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma stdNormalCdf_sub_ge_pdf_mul {h zα ρ t : ℝ} (hzα : 0 < zα) (hh : 2 * zα < h)
    (hρ0 : 0 < ρ) (ht : 1 < t) :
    h * stdNormalPdf (h - zα) * (1 - (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ))) ≤
      stdNormalCdf (h - zα) - stdNormalCdf (h / Real.sqrt (ρ * t + 1 - ρ) - zα) := by
  set a := h / Real.sqrt (ρ * t + 1 - ρ) - zα
  set b := h - zα
  have hrt : 1 < ρ * t + 1 - ρ := by nlinarith
  have hsq_pos : 0 < Real.sqrt (ρ * t + 1 - ρ) := Real.sqrt_pos.mpr (by linarith)
  have hsq_gt : 1 < Real.sqrt (ρ * t + 1 - ρ) :=
    Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < ρ * t + 1 - ρ)
  have hab : a < b := by
    have hlt : h / Real.sqrt (ρ * t + 1 - ρ) < h := (div_lt_self (by linarith) hsq_gt)
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope stdNormalCdf stdNormalPdf hab
    continuous_stdNormalCdf.continuousOn (fun x _ ↦ hasDerivAt_stdNormalCdf x)
  have hdiff : stdNormalCdf b - stdNormalCdf a = stdNormalPdf c * (b - a) := by
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
    linarith
  have hc_abs : |c| ≤ b := by
    have ha_abs : |a| ≤ b := abs_sub_le_cdf_arg_of_gt hzα hh hρ0 ht
    have hca : -(b) ≤ c := by linarith [hc.1, neg_abs_le a]
    have hcb : c ≤ b := by linarith [hc.2]
    exact abs_le.mpr ⟨hca, hcb⟩
  have hpdf_ge : stdNormalPdf b ≤ stdNormalPdf c := by
    rw [stdNormalPdf_def, stdNormalPdf_def, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hcsq : c ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
    linarith
  have hba_eq : b - a = h * (1 - (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ))) := by
    have hrpow : (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (ρ * t + 1 - ρ))⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
    rw [hrpow]
    dsimp only [a, b]
    rw [div_eq_mul_inv]
    ring
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab.le
  rw [hdiff, hba_eq]
  nlinarith [mul_le_mul_of_nonneg_right hpdf_ge hba_nn]

private lemma integrable_one_sub_rpow_chiSq (ρ : ℝ) (hρ0 : 0 < ρ) :
    IntegrableOn (fun t : ℝ ↦ 1 - (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ))) (Set.Ioi 1)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine Integrable.of_bound ?_ 1 ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.sub ((((measurable_const.mul measurable_id).add measurable_const).sub
      measurable_const).pow_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    have hrt : 1 < ρ * t + 1 - ρ := by nlinarith
    have hrp_pos : 0 < (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hrp_le : (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hrt.le (by norm_num)).trans_eq (Real.one_rpow _)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hrp_le)]
    linarith

private lemma chiSquared_Ioi_pos (a : ℝ) :
    0 < (TauCeti.Probability.chiSquaredMeasure 1).real (Set.Ioi a) := by
  let x₀ : ℝ := max (Real.sqrt (max a 0)) 0 + 1
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_sq : a < x₀ ^ 2 := by
    have h1 : Real.sqrt (max a 0) < x₀ := by
      dsimp [x₀]; linarith [le_max_left (Real.sqrt (max a 0)) 0]
    have h2 : max a 0 < x₀ ^ 2 := by
      calc
        max a 0 = Real.sqrt (max a 0) ^ 2 := (Real.sq_sqrt (le_max_right a 0)).symm
        _ < x₀ ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (max a 0)]) h1
    exact lt_of_le_of_lt (le_max_left a 0) h2
  have hsub : Real.toEReal ⁻¹' Set.Ioo (x₀ : EReal) ⊤ ⊆ (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Ioi a := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_Ioi] at hx ⊢
    have hxx₀ : x₀ < x := EReal.coe_lt_coe_iff.mp hx.1
    exact hx₀_sq.trans (sq_lt_sq' (by linarith) hxx₀)
  have hmeas_pos : 0 < (gaussianReal 0 1).real ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Ioi a) :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero (EReal.coe_lt_top x₀) hsub
  rw [← TauCeti.Probability.gaussianReal_map_sq, Measure.real_def,
    Measure.map_apply (continuous_pow 2).measurable measurableSet_Ioi]
  exact hmeas_pos

private lemma integral_chiSquaredPDFReal_mul_eq {g : ℝ → ℝ}
    (_hg_int : IntegrableOn g (Set.Ioi (1 : ℝ)) (TauCeti.Probability.chiSquaredMeasure 1)) :
    ∫ t in Set.Ioi (1 : ℝ), TauCeti.Probability.chiSquaredPDFReal 1 t * g t =
      ∫ t in Set.Ioi (1 : ℝ), g t ∂TauCeti.Probability.chiSquaredMeasure 1 := by
  rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity zero_lt_one,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (TauCeti.Probability.measurable_chiSquaredPDF 1)
      (ae_of_all _ fun t ↦ by
        rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top) g measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal,
    ENNReal.toReal_ofReal (TauCeti.Probability.chiSquaredPDFReal_nonneg zero_le_one t), smul_eq_mul]

/-- **Lemma S.23(2) (power loss with large signal)**: for $c_{\min} \in (0, 1)$,
$\rho \in (0, 1 - c_{\min}]$, and $z_\alpha > 0$, whenever
$h > \max(2 z_\alpha, \{z_\alpha \int_1^\infty f(t)[1 - (\rho t + 1 - \rho)^{-1/2}]\,dt\}^{-1}
\mathbb{P}\{\chi_1^2 < 1\})$, we have $\Delta \pi(h, \rho) < 0$. -/
theorem exchangeablePowerDiff_neg_of_large_signal {c_min ρ zα h : ℝ}
    (hc_min : c_min ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioc 0 (1 - c_min)) (hzα : 0 < zα)
    (hh : max (2 * zα)
      ((zα * ∫ t in Set.Ioi (1 : ℝ), TauCeti.Probability.chiSquaredPDFReal 1 t *
        (1 - (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ))))⁻¹ *
        (TauCeti.Probability.chiSquaredMeasure 1).real (Set.Iio 1)) < h) :
    exchangeablePowerDiff h zα ρ < 0 := by
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := by linarith [hρ.2, hc_min.1]
  have hh_2z : 2 * zα < h := (le_max_left _ _).trans_lt hh
  have hh_hz : 0 < h - zα := by linarith
  let μ := TauCeti.Probability.chiSquaredMeasure 1
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let dFun : ℝ → ℝ := fun t ↦
    stdNormalCdf (h / Real.sqrt (ρ * t + 1 - ρ) - zα) - stdNormalCdf (h - zα)
  have hd_int : Integrable dFun μ :=
    (integrable_stdNormalCdf_chiSq h zα ρ).sub (integrable_const _)
  have hdiff_eq : exchangeablePowerDiff h zα ρ = ∫ t : ℝ, dFun t ∂μ := by
    rw [exchangeablePowerDiff_def, exchangeableLocalPower_eq_chiSquared,
      exchangeableLocalPower_zero,
      integral_sub (integrable_stdNormalCdf_chiSq h zα ρ) (integrable_const _)]
    simp
  have hsplit : ∫ t : ℝ, dFun t ∂μ =
      (∫ t in Set.Iio 1, dFun t ∂μ) + ∫ t in Set.Ici 1, dFun t ∂μ := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1)
      measurableSet_Ici hd_int.integrableOn hd_int.integrableOn, Set.Iio_union_Ici,
      setIntegral_univ]
  have hIio_eq_Ioi : (∫ t in Set.Ici 1, dFun t ∂μ) = ∫ t in Set.Ioi 1, dFun t ∂μ := by
    refine setIntegral_congr_set ?_
    have hsing : μ ({1} : Set ℝ) = 0 :=
      TauCeti.Probability.chiSquaredMeasure_singleton zero_lt_one 1
    exact Filter.eventuallyEqSet_iff.mpr ((ae_iff.mpr (by
      refine le_antisymm ?_ bot_le
      exact (measure_mono (fun t ht ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff] at ht ⊢
        by_contra hne
        exact ht ⟨fun h1 ↦ lt_of_le_of_ne h1 (Ne.symm hne), fun h1 ↦ h1.le⟩)).trans
        hsing.le)).mono fun _ h ↦ h)
  have h1_le : ∫ t in Set.Iio 1, dFun t ∂μ ≤
      stdNormalPdf (h - zα) * (μ.real (Set.Iio 1) / zα) := by
    have hpt (t : ℝ) : dFun t ≤ stdNormalPdf (h - zα) / zα := by
      have hc1 : stdNormalCdf (h / Real.sqrt (ρ * t + 1 - ρ) - zα) ≤ 1 := by
        rw [stdNormalCdf_def]; exact cdf_le_one _ _
      have hmills := stdNormalTail_le_div_mul_pdf hh_hz
      rw [stdNormalTail_def] at hmills
      have hinv_le : 1 / (h - zα) ≤ 1 / zα := one_div_le_one_div_of_le hzα (by linarith)
      have hpdf_nn : 0 ≤ stdNormalPdf (h - zα) := by
        rw [stdNormalPdf_def]; exact gaussianPDFReal_nonneg 0 1 _
      calc
        dFun t ≤ 1 - stdNormalCdf (h - zα) := by dsimp [dFun]; linarith
        _ ≤ (1 / (h - zα)) * stdNormalPdf (h - zα) := hmills
        _ ≤ (1 / zα) * stdNormalPdf (h - zα) := mul_le_mul_of_nonneg_right hinv_le hpdf_nn
        _ = stdNormalPdf (h - zα) / zα := by ring
    calc
      ∫ t in Set.Iio 1, dFun t ∂μ ≤ ∫ _t in Set.Iio 1, stdNormalPdf (h - zα) / zα ∂μ :=
        setIntegral_mono_on hd_int.integrableOn (integrableOn_const (by finiteness))
          measurableSet_Iio fun t _ ↦ hpt t
      _ = μ.real (Set.Iio 1) * (stdNormalPdf (h - zα) / zα) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = stdNormalPdf (h - zα) * (μ.real (Set.Iio 1) / zα) := by ring
  let tailFun : ℝ → ℝ := fun t ↦ 1 - (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ))
  have htail_int : IntegrableOn tailFun (Set.Ioi 1) μ := integrable_one_sub_rpow_chiSq ρ hρ0
  have h2_le : ∫ t in Set.Ioi 1, dFun t ∂μ ≤
      -(h * stdNormalPdf (h - zα) * ∫ t in Set.Ioi 1, tailFun t ∂μ) := by
    have hneg_le : h * stdNormalPdf (h - zα) * ∫ t in Set.Ioi 1, tailFun t ∂μ ≤
        ∫ t in Set.Ioi 1, (-dFun t) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (htail_int.const_mul _) hd_int.neg.integrableOn
        measurableSet_Ioi fun t ht ↦ ?_
      rw [Set.mem_Ioi] at ht
      have hs := stdNormalCdf_sub_ge_pdf_mul hzα hh_2z hρ0 ht
      simpa [dFun, tailFun] using hs
    rw [integral_neg] at hneg_le
    linarith
  have htail_eq :
      ∫ t in Set.Ioi (1 : ℝ), TauCeti.Probability.chiSquaredPDFReal 1 t *
        (1 - (ρ * t + 1 - ρ) ^ (-(1 / 2 : ℝ))) =
      ∫ t in Set.Ioi (1 : ℝ), tailFun t ∂μ :=
    integral_chiSquaredPDFReal_mul_eq htail_int
  have htail_pos : 0 < ∫ t in Set.Ioi (1 : ℝ), tailFun t ∂μ := by
    have hsplit_tail : ∫ t in Set.Ioi (1 : ℝ), tailFun t ∂μ =
        (∫ t in Set.Ioc 1 2, tailFun t ∂μ) + ∫ t in Set.Ioi 2, tailFun t ∂μ := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 2 ∪ Set.Ioi 2 := by
        ext t
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun ht ↦ by
          by_cases h2 : t ≤ 2
          · exact Or.inl ⟨ht, h2⟩
          · exact Or.inr (lt_of_not_ge h2),
          fun ht ↦ ht.elim (fun h12 ↦ h12.1) (fun h2 ↦ by linarith)⟩
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (htail_int.mono_set Set.Ioc_subset_Ioi_self)
        (htail_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    have h12_nn : 0 ≤ ∫ t in Set.Ioc 1 2, tailFun t ∂μ := by
      refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      have hrt : 1 ≤ ρ * t + 1 - ρ := by nlinarith [ht.1]
      dsimp only [tailFun]
      rw [sub_nonneg]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hrt (by norm_num)).trans_eq (Real.one_rpow _)
    have h2_pos : 0 < ∫ t in Set.Ioi 2, tailFun t ∂μ := by
      let c : ℝ := 1 - (1 + ρ) ^ (-(1 / 2 : ℝ))
      have hrt_gt : 1 < 1 + ρ := by linarith
      have hc_pos : 0 < c := by
        dsimp only [c]
        rw [sub_pos]
        exact (Real.rpow_lt_rpow_of_neg zero_lt_one hrt_gt (by norm_num)).trans_eq (Real.one_rpow _)
      have hpt (t : ℝ) (ht : t ∈ Set.Ioi (2 : ℝ)) : c ≤ tailFun t := by
        rw [Set.mem_Ioi] at ht
        have hle : 1 + ρ ≤ ρ * t + 1 - ρ := by nlinarith
        dsimp only [c, tailFun]
        refine sub_le_sub_left ?_ 1
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hle (by norm_num)
      have hlow : μ.real (Set.Ioi 2) * c ≤ ∫ t in Set.Ioi 2, tailFun t ∂μ := by
        calc
          μ.real (Set.Ioi 2) * c = ∫ _t in Set.Ioi 2, c ∂μ := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ t in Set.Ioi 2, tailFun t ∂μ :=
            setIntegral_mono_on (integrableOn_const (by finiteness))
              (htail_int.mono_set (Set.Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi hpt
      exact lt_of_lt_of_le (mul_pos (chiSquared_Ioi_pos 2) hc_pos) hlow
    linarith
  have hh_thr : (zα * ∫ t in Set.Ioi 1, tailFun t ∂μ)⁻¹ * μ.real (Set.Iio 1) < h := by
    rw [← htail_eq]
    exact (le_max_right _ _).trans_lt hh
  have hden_pos : 0 < zα * ∫ t in Set.Ioi 1, tailFun t ∂μ := mul_pos hzα htail_pos
  have hbrack : μ.real (Set.Iio 1) / zα - h * ∫ t in Set.Ioi 1, tailFun t ∂μ < 0 := by
    have hlt' : μ.real (Set.Iio 1) / (zα * ∫ t in Set.Ioi 1, tailFun t ∂μ) < h := by
      simpa [div_eq_inv_mul] using hh_thr
    have hmul := (div_lt_iff₀ hden_pos).mp hlt'
    rw [sub_neg, div_lt_iff₀ hzα]
    linarith
  have hpdf_pos : 0 < stdNormalPdf (h - zα) := by
    rw [stdNormalPdf_def]; exact gaussianPDFReal_pos 0 1 _ one_ne_zero
  calc
    exchangeablePowerDiff h zα ρ = (∫ t in Set.Iio 1, dFun t ∂μ) + ∫ t in Set.Ioi 1, dFun t ∂μ := by
      rw [hdiff_eq, hsplit, hIio_eq_Ioi]
    _ ≤ stdNormalPdf (h - zα) * (μ.real (Set.Iio 1) / zα) +
          -(h * stdNormalPdf (h - zα) * ∫ t in Set.Ioi 1, tailFun t ∂μ) :=
        add_le_add h1_le h2_le
    _ = stdNormalPdf (h - zα) * (μ.real (Set.Iio 1) / zα - h * ∫ t in Set.Ioi 1, tailFun t ∂μ) := by
        ring
    _ < 0 := mul_neg_of_pos_of_neg hpdf_pos hbrack

/-- **Lemma S.23(3) (diminishing power difference)**: for any $\rho \in [0, 1 - c_{\min}]$
($c_{\min} \in (0, 1)$), $\lim_{h \to \infty} \Delta \pi(h, \rho) = 0$. -/
theorem tendsto_exchangeablePowerDiff_atTop {c_min ρ zα : ℝ}
    (hc_min : c_min ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Icc 0 (1 - c_min)) :
    Tendsto (fun h : ℝ ↦ exchangeablePowerDiff h zα ρ) atTop (𝓝 0) := by
  have hlim_rho (ρ₀ : ℝ) (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < 1) :
      Tendsto (fun h : ℝ ↦ exchangeableLocalPower h zα ρ₀) atTop (𝓝 1) := by
    have h_eq : (1 : ℝ) = ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 := by
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [exchangeableLocalPower_def]
    rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · refine Eventually.of_forall fun h ↦ ?_
      refine Measurable.aestronglyMeasurable ?_
      exact continuous_stdNormalCdf.measurable.comp
        ((measurable_const.div (continuous_sqrt.measurable.comp
          (((measurable_const.mul (measurable_id.pow_const 2)).add measurable_const).sub
            measurable_const))).sub measurable_const)
    · refine Eventually.of_forall fun h ↦ ae_of_all _ fun z ↦ ?_
      rw [Real.norm_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _), stdNormalCdf_def]
      exact cdf_le_one _ _
    · refine ae_of_all _ fun z ↦ ?_
      have hden_pos : 0 < Real.sqrt (ρ₀ * z ^ 2 + 1 - ρ₀) :=
        Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z])
      have harg : Tendsto (fun h : ℝ ↦ h / Real.sqrt (ρ₀ * z ^ 2 + 1 - ρ₀) - zα) atTop atTop :=
        (tendsto_id.atTop_div_const hden_pos).atTop_add tendsto_const_nhds
      simpa [stdNormalCdf_def, Function.comp_def] using
        (tendsto_cdf_atTop (gaussianReal 0 1)).comp harg
  have hρ_lim := hlim_rho ρ hρ.1 (by linarith [hρ.2, hc_min.1])
  have h0_lim := hlim_rho 0 le_rfl zero_lt_one
  simpa only [exchangeablePowerDiff_def, sub_self] using hρ_lim.sub h0_lim

end LargeSignalAndLimit

end Papers.arxiv_2410_05567
