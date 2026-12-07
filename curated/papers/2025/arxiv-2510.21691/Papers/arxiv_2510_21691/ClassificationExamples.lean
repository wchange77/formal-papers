module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v4),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2510_21691.ClassificationLowerBounds
public import Papers.arxiv_2510_21691.DiscreteClassificationBounds
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Quantile

/-!
# Unit-Square Binary Classification and Truncated Normal Calibration Example

This module formalizes Section 4.4, Example 1 (`ex:comparison`, `fig:unitsquare`) of Edward Berman,
Jacob Ginesin, Marco Pacini, and Robin Walters, *On Uncertainty Calibration for Equivariant
Functions* (`arXiv:2510.21691v4`), under standard Lean axioms. (The circle reflection, rotation,
and 12-class sharpness examples of Sections 4.4–4.5 are formalized in
`Papers.«arxiv-2510.21691».CircleClassificationExamples`.)

## Main declarations

* `Papers.«arxiv-2510.21691».integral_abs_half_sub_truncatedNormalMeasure_one_sub`,
  `Papers.«arxiv-2510.21691».truncatedNormal_half_unconstrained_bound_mem_Ioo`,
  `Papers.«arxiv-2510.21691».truncatedNormal_quarter_unconstrained_bound_mem_Ioo`,
  `Papers.«arxiv-2510.21691».truncatedNormal_three_quarters_unconstrained_bound_mem_Ioo`:
  truncated-normal symmetry `μ ↔ 1 - μ` and explicit numerical bounds for `σ = 0.1` at
  `μ ∈ {0.5, 0.25, 0.75}`.
* `Papers.«arxiv-2510.21691».unitSquareSet`, `Papers.«arxiv-2510.21691».unitSquareDensity`,
  `Papers.«arxiv-2510.21691».horizShiftSubgroup`,
  `Papers.«arxiv-2510.21691».isOrbitDecomposition_horizShift`,
  `Papers.«arxiv-2510.21691».majorityOrbitDissent_unitSquare_slice_eq`,
  `Papers.«arxiv-2510.21691».le_majorityOrbitDissent_unitSquare_of_mem_Icc`,
  `Papers.«arxiv-2510.21691».unitSquareFiberMeasure`,
  `Papers.«arxiv-2510.21691».ece_unitSquare_truncatedNormal_le`,
  `Papers.«arxiv-2510.21691».exists_unitSquare_truncatedNormal_calibration`:
  unit-square horizontal-orbit decomposition, slice majority dissent `1 - r`, and uniform
  `(1 - r)` invariant ECE bound tightening across all `[0, 1]`-truncated-normal means together
  with joint quantile-disintegration realization.

## Source correspondence

* Section 4.4, Example 1 (`ex:comparison`, `fig:unitsquare`, `main.tex:550-569`):
  `integral_abs_half_sub_truncatedNormalMeasure_one_sub`,
  `truncatedNormal_half_unconstrained_bound_mem_Ioo`,
  `truncatedNormal_quarter_unconstrained_bound_mem_Ioo`,
  `truncatedNormal_three_quarters_unconstrained_bound_mem_Ioo`,
  `unitSquareSet`, `unitSquareDensity`, `horizShiftSubgroup`, `isOrbitDecomposition_horizShift`,
  `majorityOrbitDissent_unitSquare_slice_eq`, `le_majorityOrbitDissent_unitSquare_of_mem_Icc`,
  `unitSquareFiberMeasure`, `ece_unitSquare_truncatedNormal_le`,
  `exists_unitSquare_truncatedNormal_calibration`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

/-! ### Truncated normal bounds and unit-square binary classification -/

section UnitSquareTruncatedNormal

/-- Truncating a nondegenerate Gaussian measure `gaussianReal μ v` (`v ≠ 0`) to `[0, 1]` yields a
probability measure. -/
theorem isProbabilityMeasure_truncatedNormal_Icc {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)) :=
  TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt hv
    (by norm_num : (0 : EReal) < 1)
    fun _ hx ↦ ⟨(EReal.coe_lt_coe_iff.1 hx.1).le, (EReal.coe_lt_coe_iff.1 hx.2).le⟩

/-- Reflecting `[0, 1]` via `p ↦ 1 - p` pushes `truncatedNormalMeasure μ v (Icc 0 1)` forward to
`truncatedNormalMeasure (1 - μ) v (Icc 0 1)`. -/
theorem truncatedNormalMeasure_Icc_map_one_sub (μ : ℝ) (v : ℝ≥0) :
    (TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)).map (fun p : ℝ ↦ 1 - p) =
      TauCeti.Probability.truncatedNormalMeasure (1 - μ) v (Icc (0 : ℝ) 1) := by
  have hmeas : Measurable (fun p : ℝ ↦ 1 - p) := measurable_const.sub measurable_id
  have hpre_Icc : (fun p : ℝ ↦ 1 - p) ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    ext p; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  ext B hB
  rw [Measure.map_apply hmeas hB, TauCeti.Probability.truncatedNormalMeasure_def,
    TauCeti.Probability.truncatedNormalMeasure_def,
    cond_apply isClosed_Icc.measurableSet, cond_apply isClosed_Icc.measurableSet,
    ← gaussianReal_map_const_sub (μ := μ) (v := v) 1,
    Measure.map_apply hmeas isClosed_Icc.measurableSet, hpre_Icc,
    Measure.map_apply hmeas (isClosed_Icc.measurableSet.inter hB)]
  have hinter : Icc (0 : ℝ) 1 ∩ (fun p : ℝ ↦ 1 - p) ⁻¹' B =
      (fun p : ℝ ↦ 1 - p) ⁻¹' (Icc (0 : ℝ) 1 ∩ B) := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_Icc]
    constructor <;> intro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hinter]

/-- Symmetry of the unconstrained calibration integral `∫ |1 / 2 - p|` under `μ ↔ 1 - μ` for a
Gaussian measure truncated to `[0, 1]`. -/
theorem integral_abs_half_sub_truncatedNormalMeasure_one_sub (μ : ℝ) (v : ℝ≥0) :
    ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure (1 - μ) v (Icc (0 : ℝ) 1) =
      ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1) := by
  have hmeas : Measurable (fun p : ℝ ↦ 1 - p) := measurable_const.sub measurable_id
  have habs_m : AEStronglyMeasurable (fun p : ℝ ↦ |1 / 2 - p|)
      ((TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)).map
        (fun p : ℝ ↦ 1 - p)) :=
    (continuous_const.sub continuous_id).abs.measurable.aestronglyMeasurable
  rw [← truncatedNormalMeasure_Icc_map_one_sub μ v, integral_map hmeas.aemeasurable habs_m]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [show (1 / 2 - (1 - p) : ℝ) = -(1 / 2 - p) by ring, abs_neg]

private lemma integrable_abs_half_sub_truncatedNormal_Icc (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun p : ℝ ↦ |1 / 2 - p|)
      (TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure
      (TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_truncatedNormal_Icc hv
  refine (integrable_const (1 : ℝ)).mono'
    (continuous_const.sub continuous_id).abs.measurable.aestronglyMeasurable ?_
  have hae : ∀ᵐ p ∂TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1),
      p ∈ Icc (0 : ℝ) 1 := by
    rw [TauCeti.Probability.truncatedNormalMeasure_def]
    exact ae_cond_mem isClosed_Icc.measurableSet
  filter_upwards [hae] with p ⟨hp0, hp1⟩
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma gaussianPDFReal_hundredth (μ p : ℝ) :
    gaussianPDFReal μ (1 / 100) p =
      10 / √(2 * π) * Real.exp (-50 * (p - μ) ^ 2) := by
  have hv_coe : ((1 / 100 : ℝ≥0) : ℝ) = 1 / 100 := by push_cast; norm_num
  have hsqrt : √(2 * π * (1 / 100 : ℝ)) = √(2 * π) / 10 := by
    rw [show 2 * π * (1 / 100 : ℝ) = (2 * π) * (1 / 10) ^ 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  rw [gaussianPDFReal_def, hv_coe, hsqrt, inv_div]
  dsimp only
  congr 2
  ring

private lemma integral_truncatedNormal_Icc_eq_intervalIntegral
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → ℝ} :
    ∫ p, g p ∂TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1) =
      (∫ p in (0 : ℝ)..1, g p * gaussianPDFReal μ v p) /
        (gaussianReal μ v).real (Icc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.truncatedNormalMeasure_eq_withDensity μ hv isClosed_Icc.measurableSet,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_truncatedNormalPDF μ v isClosed_Icc.measurableSet)
      (ae_of_all _ fun x ↦ by
        rw [TauCeti.Probability.truncatedNormalPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
  have hcongr : (fun p : ℝ ↦
      (TauCeti.Probability.truncatedNormalPDF μ v (Icc (0 : ℝ) 1) p).toReal • g p) =
      fun p : ℝ ↦
        ((Icc (0 : ℝ) 1).indicator (fun x ↦ g x * gaussianPDFReal μ v x) p) /
          (gaussianReal μ v).real (Icc (0 : ℝ) 1) := by
    ext p
    rw [TauCeti.Probability.toReal_truncatedNormalPDF, smul_eq_mul,
      TauCeti.Probability.truncatedNormalPDFReal_def]
    by_cases hp : p ∈ Icc (0 : ℝ) 1 <;> simp [hp]
    ring
  rw [hcongr, integral_div, integral_indicator isClosed_Icc.measurableSet,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_sub_mul_gaussianPDFReal_eq
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    ∫ p in a..b, (p - μ) * gaussianPDFReal μ v p =
      (v : ℝ) * (gaussianPDFReal μ v a - gaussianPDFReal μ v b) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hcont : Continuous (gaussianPDFReal μ v) :=
    continuous_iff_continuousAt.2 fun p ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v p).continuousAt
  have hint : IntervalIntegrable (fun p : ℝ ↦ (p - μ) * gaussianPDFReal μ v p) volume a b :=
    ((continuous_id.sub continuous_const).mul hcont).intervalIntegrable a b
  have hderiv : ∀ p ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(v : ℝ) * gaussianPDFReal μ v t)
        ((p - μ) * gaussianPDFReal μ v p) p := fun p _ ↦ by
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v p).const_mul (-(v : ℝ)) using 1
    field_simp [hv_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma gaussianReal_Icc_zero_one_ge_of_fourth_moment
    (μ : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∉ Icc (0 : ℝ) 1, δ ≤ |x - μ|) :
    1 - 3 * (v : ℝ) ^ 2 / δ ^ 4 ≤ (gaussianReal μ v).real (Icc (0 : ℝ) 1) := by
  have hm4 : MemLp (fun x : ℝ ↦ x - μ) 4 (gaussianReal μ v) :=
    (memLp_id_gaussianReal' 4 (by norm_num)).sub (memLp_const μ)
  have hint4 : Integrable (fun x : ℝ ↦ (x - μ) ^ 4) (gaussianReal μ v) := by
    refine hm4.integrable_norm_pow'.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show |x - μ| ^ 4 = (|x - μ| ^ 2) ^ 2 by ring, sq_abs]
    ring
  have hint_ind : Integrable ((Icc (0 : ℝ) 1)ᶜ.indicator (fun _ : ℝ ↦ δ ^ 4))
      (gaussianReal μ v) :=
    (integrable_const (δ ^ 4)).indicator isClosed_Icc.measurableSet.compl
  have hle : ∀ x : ℝ, (Icc (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ δ ^ 4) x ≤ (x - μ) ^ 4 := fun x ↦ by
    have hnn : 0 ≤ (x - μ) ^ 4 := by
      rw [show (x - μ) ^ 4 = ((x - μ) ^ 2) ^ 2 by ring]; positivity
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp [hx, hnn]
    · rw [Set.indicator_of_mem (mem_compl hx)]
      have h4 : δ ^ 4 ≤ |x - μ| ^ 4 := pow_le_pow_left₀ hδ.le (hdist x hx) 4
      have hsq4 : |x - μ| ^ 4 = (x - μ) ^ 4 := by
        rw [show |x - μ| ^ 4 = (|x - μ| ^ 2) ^ 2 by ring, sq_abs]; ring
      exact h4.trans_eq hsq4
  have hmono : δ ^ 4 * (gaussianReal μ v).real (Icc (0 : ℝ) 1)ᶜ ≤ 3 * (v : ℝ) ^ 2 := by
    have hi := integral_mono hint_ind hint4 hle
    rw [integral_indicator isClosed_Icc.measurableSet.compl, setIntegral_const, smul_eq_mul,
      TauCeti.Probability.integral_sub_pow_four_gaussianReal] at hi
    linarith
  have hcompl : (gaussianReal μ v).real (Icc (0 : ℝ) 1)ᶜ ≤ 3 * (v : ℝ) ^ 2 / δ ^ 4 :=
    (le_div_iff₀ (pow_pos hδ 4)).2 (by linarith)
  rw [measureReal_compl isClosed_Icc.measurableSet, probReal_univ] at hcompl
  linarith

private lemma gaussianReal_Icc_zero_one_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < (gaussianReal μ v).real (Icc (0 : ℝ) 1) :=
  ENNReal.toReal_pos
    (TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_iff.1
      (isProbabilityMeasure_truncatedNormal_Icc hv))
    (measure_ne_top _ _)

private lemma sqrt_two_pi_bounds : (2506 / 1000 : ℝ) < √(2 * π) ∧ √(2 * π) < 2507 / 1000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d4]),
    (Real.sqrt_lt (by positivity) (by norm_num)).2 (by linarith [Real.pi_lt_d4])⟩

private lemma exp_neg_twentyfive_half_le : Real.exp (-(25 / 2 : ℝ)) ≤ 1 / 4096 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpos : (4096 : ℝ) ≤ Real.exp (25 / 2 : ℝ) :=
    calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) hexp1 12
      _ = Real.exp 12 := by simp
      _ ≤ Real.exp (25 / 2 : ℝ) := Real.exp_le_exp.2 (by norm_num)
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hpos)

private lemma exp_neg_twentyfive_eighth_lt : Real.exp (-(25 / 8 : ℝ)) < 1 / 22 := by
  have h3 : (19683 / 1000 : ℝ) < Real.exp 3 :=
    calc (19683 / 1000 : ℝ) = (27 / 10 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
      _ = Real.exp 3 := by simp
  have h18 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
  have hpos : (22 : ℝ) < Real.exp (25 / 8 : ℝ) := by
    rw [show Real.exp (25 / 8 : ℝ) = Real.exp 3 * Real.exp (1 / 8 : ℝ) by
      rw [← Real.exp_add]; norm_num]
    nlinarith
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (by positivity) (by norm_num)).2 (by simpa using hpos)

/-- Explicit unconstrained calibration upper bound at `μ = 1 / 2` and `σ = 1 / 10` (`v = 1 / 100`)
for the `[0, 1]`-truncated Gaussian distribution: `1 / 2 + ∫ |1 / 2 - p| dμP ∈ (0.579, 0.581)`. -/
theorem truncatedNormal_half_unconstrained_bound_mem_Ioo :
    1 / 2 + ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure
        (1 / 2) (1 / 100 : ℝ≥0) (Icc (0 : ℝ) 1) ∈
      Ioo (579 / 1000 : ℝ) (581 / 1000) := by
  have hv : (1 / 100 : ℝ≥0) ≠ 0 := by norm_num
  have hcont : Continuous (fun p : ℝ ↦ |1 / 2 - p|) := (continuous_const.sub continuous_id).abs
  rw [integral_truncatedNormal_Icc_eq_intervalIntegral (1 / 2) hv]
  have hint_full : IntervalIntegrable
      (fun p : ℝ ↦ |1 / 2 - p| * gaussianPDFReal (1 / 2) (1 / 100) p) volume 0 1 :=
    (hcont.mul (continuous_iff_continuousAt.2 fun p ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal _ _ p).continuousAt)).intervalIntegrable
      0 1
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (hint_full.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)))
    (hint_full.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)))).symm
  have h1 : ∫ p in (0 : ℝ)..(1 / 2), |1 / 2 - p| * gaussianPDFReal (1 / 2) (1 / 100) p =
      (1 / 100 : ℝ) *
        (gaussianPDFReal (1 / 2) (1 / 100) (1 / 2) - gaussianPDFReal (1 / 2) (1 / 100) 0) := by
    have hc : EqOn (fun p ↦ |1 / 2 - p| * gaussianPDFReal (1 / 2) (1 / 100) p)
        (fun p ↦ -((p - 1 / 2) * gaussianPDFReal (1 / 2) (1 / 100) p))
        (uIcc (0 : ℝ) (1 / 2)) := fun p hp ↦ by
      rw [uIcc_of_le (by norm_num)] at hp
      dsimp only
      rw [abs_of_nonneg (by linarith [hp.2])]
      ring
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
      integral_sub_mul_gaussianPDFReal_eq (1 / 2) hv 0 (1 / 2)]
    norm_num; ring
  have h2 : ∫ p in (1 / 2 : ℝ)..1, |1 / 2 - p| * gaussianPDFReal (1 / 2) (1 / 100) p =
      (1 / 100 : ℝ) *
        (gaussianPDFReal (1 / 2) (1 / 100) (1 / 2) - gaussianPDFReal (1 / 2) (1 / 100) 1) := by
    have hc : EqOn (fun p ↦ |1 / 2 - p| * gaussianPDFReal (1 / 2) (1 / 100) p)
        (fun p ↦ (p - 1 / 2) * gaussianPDFReal (1 / 2) (1 / 100) p)
        (uIcc (1 / 2 : ℝ) 1) := fun p hp ↦ by
      rw [uIcc_of_le (by norm_num)] at hp
      dsimp only
      rw [abs_of_nonpos (by linarith [hp.1])]
      ring
    rw [intervalIntegral.integral_congr hc,
      integral_sub_mul_gaussianPDFReal_eq (1 / 2) hv (1 / 2) 1]
    norm_num
  have hnum_eq : ∫ p in (0 : ℝ)..1, |1 / 2 - p| * gaussianPDFReal (1 / 2) (1 / 100) p =
      (1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π)) := by
    rw [hsplit, h1, h2, gaussianPDFReal_hundredth, gaussianPDFReal_hundredth,
      gaussianPDFReal_hundredth]
    norm_num; ring
  obtain ⟨hs_gt, hs_lt⟩ := sqrt_two_pi_bounds
  have hexp_le := exp_neg_twentyfive_half_le
  have hexp_pos : 0 < Real.exp (-(25 / 2 : ℝ)) := Real.exp_pos _
  have hZ_ge : (622 / 625 : ℝ) ≤ (gaussianReal (1 / 2) (1 / 100)).real (Icc (0 : ℝ) 1) := by
    have h4 := gaussianReal_Icc_zero_one_ge_of_fourth_moment (1 / 2) (1 / 100) (δ := 1 / 2)
      (by norm_num) fun x hx ↦ by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
    norm_num at h4; exact h4
  have hZ_le : (gaussianReal (1 / 2) (1 / 100)).real (Icc (0 : ℝ) 1) ≤ 1 := measureReal_le_one
  have hZ_pos : 0 < (gaussianReal (1 / 2) (1 / 100)).real (Icc (0 : ℝ) 1) :=
    gaussianReal_Icc_zero_one_pos (1 / 2) hv
  have hnum_lb : (79 / 1000 : ℝ) < (1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π)) :=
    calc (79 / 1000 : ℝ) < (4095 / 4096) / (5 * (2507 / 1000)) := by norm_num
      _ ≤ (1 - Real.exp (-(25 / 2 : ℝ))) / (5 * (2507 / 1000)) :=
          div_le_div_of_nonneg_right (by linarith) (by norm_num)
      _ < (1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π)) :=
          div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  have hnum_ub : (1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π)) < 8 / 100 :=
    calc (1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π))
        < 1 / (5 * √(2 * π)) := div_lt_div_of_pos_right (by linarith) (by positivity)
      _ < 1 / (5 * (2506 / 1000)) :=
          div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
      _ < 8 / 100 := by norm_num
  rw [hnum_eq]
  refine ⟨?_, ?_⟩
  · have hdiv : (79 / 1000 : ℝ) < ((1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π))) /
        (gaussianReal (1 / 2) (1 / 100)).real (Icc (0 : ℝ) 1) :=
      calc (79 / 1000 : ℝ) < (1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π)) := hnum_lb
        _ = _ / 1 := (div_one _).symm
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hZ_pos hZ_le
    linarith
  · have hdiv : ((1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π))) /
        (gaussianReal (1 / 2) (1 / 100)).real (Icc (0 : ℝ) 1) < 81 / 1000 :=
      calc ((1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π))) /
            (gaussianReal (1 / 2) (1 / 100)).real (Icc (0 : ℝ) 1)
          ≤ ((1 - Real.exp (-(25 / 2 : ℝ))) / (5 * √(2 * π))) / (622 / 625) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hZ_ge
        _ < (8 / 100 : ℝ) / (622 / 625) := div_lt_div_of_pos_right hnum_ub (by norm_num)
        _ < 81 / 1000 := by norm_num
    linarith

/-- Explicit unconstrained calibration upper bound at `μ = 1 / 4` and `σ = 1 / 10` (`v = 1 / 100`)
for the `[0, 1]`-truncated Gaussian distribution: `1 / 2 + ∫ |1 / 2 - p| dμP ∈ (0.745, 0.755)`. -/
theorem truncatedNormal_quarter_unconstrained_bound_mem_Ioo :
    1 / 2 + ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure
        (1 / 4) (1 / 100 : ℝ≥0) (Icc (0 : ℝ) 1) ∈
      Ioo (745 / 1000 : ℝ) (755 / 1000) := by
  have hv : (1 / 100 : ℝ≥0) ≠ 0 := by norm_num
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.truncatedNormalMeasure (1 / 4) (1 / 100) (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_truncatedNormal_Icc hv
  have hint_abs := integrable_abs_half_sub_truncatedNormal_Icc (1 / 4) hv
  have hcont_pos : Continuous (fun p : ℝ ↦ max (p - 1 / 2) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hint_sub : Integrable (fun p : ℝ ↦ 1 / 2 - p)
      (TauCeti.Probability.truncatedNormalMeasure (1 / 4) (1 / 100) (Icc (0 : ℝ) 1)) :=
    hint_abs.mono' (continuous_const.sub continuous_id).measurable.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simp)
  have hint_pos : Integrable (fun p : ℝ ↦ 2 * max (p - 1 / 2) 0)
      (TauCeti.Probability.truncatedNormalMeasure (1 / 4) (1 / 100) (Icc (0 : ℝ) 1)) :=
    (hint_abs.const_mul 2).mono' (hcont_pos.const_mul 2).measurable.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (le_max_right _ _)]
        exact mul_le_mul_of_nonneg_left
          (max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)) zero_le_two)
  have hlin : ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure
        (1 / 4) (1 / 100) (Icc (0 : ℝ) 1) =
      ∫ p, (1 / 2 - p) ∂TauCeti.Probability.truncatedNormalMeasure
          (1 / 4) (1 / 100) (Icc (0 : ℝ) 1) +
        2 * ∫ p, max (p - 1 / 2) 0 ∂TauCeti.Probability.truncatedNormalMeasure
            (1 / 4) (1 / 100) (Icc (0 : ℝ) 1) := by
    have hs : (fun p : ℝ ↦ |1 / 2 - p|) = fun p ↦ (1 / 2 - p) + 2 * max (p - 1 / 2) 0 := by
      ext p; by_cases hp : p ≤ 1 / 2
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
    rw [hs, integral_add hint_sub hint_pos, integral_const_mul]
  have hg_cont : Continuous (gaussianPDFReal (1 / 4) (1 / 100)) :=
    continuous_iff_continuousAt.2 fun p ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal _ _ p).continuousAt
  have hZ_pos := gaussianReal_Icc_zero_one_pos (1 / 4) hv
  have hI_sub : ∫ p, (1 / 2 - p) ∂TauCeti.Probability.truncatedNormalMeasure
        (1 / 4) (1 / 100) (Icc (0 : ℝ) 1) =
      1 / 4 - (1 / 100 : ℝ) * (gaussianPDFReal (1 / 4) (1 / 100) 0 -
          gaussianPDFReal (1 / 4) (1 / 100) 1) /
        (gaussianReal (1 / 4) (1 / 100)).real (Icc (0 : ℝ) 1) := by
    rw [integral_truncatedNormal_Icc_eq_intervalIntegral (1 / 4) hv]
    have hc : EqOn (fun p ↦ (1 / 2 - p) * gaussianPDFReal (1 / 4) (1 / 100) p)
        (fun p ↦ (1 / 4 : ℝ) * gaussianPDFReal (1 / 4) (1 / 100) p -
          (p - 1 / 4) * gaussianPDFReal (1 / 4) (1 / 100) p) (uIcc (0 : ℝ) 1) := fun _ _ ↦ by
      ring
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_sub
        (f := fun p ↦ (1 / 4 : ℝ) * gaussianPDFReal (1 / 4) (1 / 100) p)
        (g := fun p ↦ (p - 1 / 4) * gaussianPDFReal (1 / 4) (1 / 100) p)
        ((continuous_const.mul hg_cont).intervalIntegrable 0 1)
        (((continuous_id'.sub continuous_const).mul hg_cont).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      integral_sub_mul_gaussianPDFReal_eq (1 / 4) hv 0 1]
    have hZ_eq : ∫ p in (0 : ℝ)..1, gaussianPDFReal (1 / 4) (1 / 100) p =
        (gaussianReal (1 / 4) (1 / 100)).real (Icc (0 : ℝ) 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        measureReal_def, gaussianReal_apply_eq_integral (1 / 4) hv (Icc 0 1),
        ENNReal.toReal_ofReal (setIntegral_nonneg isClosed_Icc.measurableSet
          fun p _ ↦ gaussianPDFReal_nonneg _ _ _)]
    rw [hZ_eq]
    push_cast
    field_simp [hZ_pos.ne']
  have hI_pos_le : ∫ p, max (p - 1 / 2) 0 ∂TauCeti.Probability.truncatedNormalMeasure
        (1 / 4) (1 / 100) (Icc (0 : ℝ) 1) ≤
      (1 / 100 : ℝ) * (gaussianPDFReal (1 / 4) (1 / 100) (1 / 2) -
          gaussianPDFReal (1 / 4) (1 / 100) 1) /
        (gaussianReal (1 / 4) (1 / 100)).real (Icc (0 : ℝ) 1) := by
    rw [integral_truncatedNormal_Icc_eq_intervalIntegral (1 / 4) hv]
    refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
    have h12 : IntervalIntegrable
        (fun p ↦ max (p - 1 / 2) 0 * gaussianPDFReal (1 / 4) (1 / 100) p) volume 0 (1 / 2) :=
      (hcont_pos.mul hg_cont).intervalIntegrable 0 (1 / 2)
    have h23 : IntervalIntegrable
        (fun p ↦ max (p - 1 / 2) 0 * gaussianPDFReal (1 / 4) (1 / 100) p) volume (1 / 2) 1 :=
      (hcont_pos.mul hg_cont).intervalIntegrable (1 / 2) 1
    rw [← intervalIntegral.integral_add_adjacent_intervals h12 h23]
    have hz1 : ∫ p in (0 : ℝ)..(1 / 2),
        max (p - 1 / 2) 0 * gaussianPDFReal (1 / 4) (1 / 100) p = 0 := by
      have hc : EqOn (fun p ↦ max (p - 1 / 2) 0 * gaussianPDFReal (1 / 4) (1 / 100) p)
          (fun _ : ℝ ↦ (0 : ℝ)) (uIcc (0 : ℝ) (1 / 2)) := fun p hp ↦ by
        rw [uIcc_of_le (by norm_num)] at hp
        have hle : p - 1 / 2 ≤ 0 := by linarith [hp.2]
        dsimp only
        rw [max_eq_right hle, zero_mul]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    rw [hz1, zero_add]
    calc ∫ p in (1 / 2 : ℝ)..1, max (p - 1 / 2) 0 * gaussianPDFReal (1 / 4) (1 / 100) p
        ≤ ∫ p in (1 / 2 : ℝ)..1, (p - 1 / 4) * gaussianPDFReal (1 / 4) (1 / 100) p := by
          refine intervalIntegral.integral_mono_on (by norm_num) h23
            (((continuous_id'.sub continuous_const).mul hg_cont).intervalIntegrable (1 / 2) 1)
            fun p hp ↦ ?_
          rw [max_eq_left (by linarith [hp.1])]
          exact mul_le_mul_of_nonneg_right (by linarith) (gaussianPDFReal_nonneg _ _ _)
      _ = (1 / 100 : ℝ) * (gaussianPDFReal (1 / 4) (1 / 100) (1 / 2) -
            gaussianPDFReal (1 / 4) (1 / 100) 1) :=
          integral_sub_mul_gaussianPDFReal_eq (1 / 4) hv (1 / 2) 1
  have hI_pos_nn : 0 ≤ ∫ p, max (p - 1 / 2) 0 ∂TauCeti.Probability.truncatedNormalMeasure
      (1 / 4) (1 / 100) (Icc (0 : ℝ) 1) := integral_nonneg fun p ↦ le_max_right _ _
  have hZ_ge : (577 / 625 : ℝ) ≤ (gaussianReal (1 / 4) (1 / 100)).real (Icc (0 : ℝ) 1) := by
    have h4 := gaussianReal_Icc_zero_one_ge_of_fourth_moment (1 / 4) (1 / 100) (δ := 1 / 4)
      (by norm_num) fun x hx ↦ by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
    norm_num at h4; exact h4
  have hg0_ub : (1 / 100 : ℝ) * gaussianPDFReal (1 / 4) (1 / 100) 0 < 1 / 550 := by
    rw [gaussianPDFReal_hundredth]
    have hfac : (1 / 100 : ℝ) * (10 / √(2 * π)) < 1 / 25 := by
      have : (25 : ℝ) / 10 < √(2 * π) := by linarith [sqrt_two_pi_bounds.1]
      calc (1 / 100 : ℝ) * (10 / √(2 * π)) = 1 / (10 * √(2 * π)) := by ring
        _ < 1 / (10 * (25 / 10)) := div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
        _ = 1 / 25 := by norm_num
    have hexp_lt : Real.exp (-50 * (0 - 1 / 4 : ℝ) ^ 2) < 1 / 22 := by
      convert exp_neg_twentyfive_eighth_lt using 2
      norm_num
    calc (1 / 100 : ℝ) * (10 / √(2 * π) * Real.exp (-50 * (0 - 1 / 4 : ℝ) ^ 2))
        = ((1 / 100 : ℝ) * (10 / √(2 * π))) * Real.exp (-50 * (0 - 1 / 4 : ℝ) ^ 2) := by ring
      _ ≤ (1 / 25 : ℝ) * Real.exp (-50 * (0 - 1 / 4 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hfac.le (Real.exp_pos _).le
      _ < (1 / 25 : ℝ) * (1 / 22) := mul_lt_mul_of_pos_left hexp_lt (by norm_num)
      _ = 1 / 550 := by norm_num
  have hg_half_eq : gaussianPDFReal (1 / 4) (1 / 100) (1 / 2) =
      gaussianPDFReal (1 / 4) (1 / 100) 0 := by
    rw [gaussianPDFReal_hundredth, gaussianPDFReal_hundredth]; norm_num
  have hg1_le : gaussianPDFReal (1 / 4) (1 / 100) 1 ≤ gaussianPDFReal (1 / 4) (1 / 100) 0 := by
    rw [gaussianPDFReal_hundredth, gaussianPDFReal_hundredth]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by norm_num)) (by positivity)
  have hg1_nn : 0 ≤ gaussianPDFReal (1 / 4) (1 / 100) 1 := gaussianPDFReal_nonneg _ _ _
  have hterm_ub : (1 / 100 : ℝ) * (gaussianPDFReal (1 / 4) (1 / 100) 0 -
        gaussianPDFReal (1 / 4) (1 / 100) 1) /
      (gaussianReal (1 / 4) (1 / 100)).real (Icc (0 : ℝ) 1) < 1 / 500 :=
    calc _ < (1 / 550 : ℝ) / (gaussianReal (1 / 4) (1 / 100)).real (Icc (0 : ℝ) 1) :=
          div_lt_div_of_pos_right (by nlinarith) hZ_pos
      _ ≤ (1 / 550 : ℝ) / (577 / 625) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hZ_ge
      _ < 1 / 500 := by norm_num
  have hterm_nn : 0 ≤ (1 / 100 : ℝ) * (gaussianPDFReal (1 / 4) (1 / 100) 0 -
        gaussianPDFReal (1 / 4) (1 / 100) 1) /
      (gaussianReal (1 / 4) (1 / 100)).real (Icc (0 : ℝ) 1) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hg1_le)) hZ_pos.le
  rw [hlin, hI_sub]
  rw [hg_half_eq] at hI_pos_le
  exact ⟨by linarith, by linarith⟩

/-- Explicit unconstrained calibration upper bound at `μ = 3 / 4` and `σ = 1 / 10` (`v = 1 / 100`)
for the `[0, 1]`-truncated Gaussian distribution: `1 / 2 + ∫ |1 / 2 - p| dμP ∈ (0.745, 0.755)`. -/
theorem truncatedNormal_three_quarters_unconstrained_bound_mem_Ioo :
    1 / 2 + ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure
        (3 / 4) (1 / 100 : ℝ≥0) (Icc (0 : ℝ) 1) ∈
      Ioo (745 / 1000 : ℝ) (755 / 1000) := by
  have hsym := integral_abs_half_sub_truncatedNormalMeasure_one_sub (1 / 4) (1 / 100 : ℝ≥0)
  rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at hsym
  rw [hsym]
  exact truncatedNormal_quarter_unconstrained_bound_mem_Ioo

/-- Strict ordering of the unconstrained `[0, 1]`-truncated Gaussian (`σ = 1 / 10`) calibration
upper bounds comparing `μ = 1 / 2` against `μ = 1 / 4` and `μ = 3 / 4`. -/
theorem truncatedNormal_unconstrained_bound_half_lt_quarter :
    1 / 2 + ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure
        (1 / 2) (1 / 100 : ℝ≥0) (Icc (0 : ℝ) 1) <
      1 / 2 + ∫ p, |1 / 2 - p| ∂TauCeti.Probability.truncatedNormalMeasure
          (1 / 4) (1 / 100 : ℝ≥0) (Icc (0 : ℝ) 1) := by
  linarith [truncatedNormal_half_unconstrained_bound_mem_Ioo.2,
    truncatedNormal_quarter_unconstrained_bound_mem_Ioo.1]

/-- Unit square `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquareSet`. -/
theorem unitSquareSet_def :
    unitSquareSet =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_unitSquareSet {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ unitSquareSet ↔ z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1 := by rfl

/-- Uniform probability density on the unit square `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`
(indicator function of `unitSquareSet`). -/
noncomputable def unitSquareDensity : EuclideanSpace ℝ (Fin 2) → ℝ :=
  unitSquareSet.indicator 1

/-- Definitional unfolding of `unitSquareDensity`. -/
theorem unitSquareDensity_def :
    unitSquareDensity = unitSquareSet.indicator 1 := by rfl

@[simp]
theorem unitSquareDensity_apply (z : EuclideanSpace ℝ (Fin 2)) :
    unitSquareDensity z = unitSquareSet.indicator 1 z := by rfl

private lemma measurableSet_unitSquareSet : MeasurableSet unitSquareSet :=
  ((isClosed_Icc.measurableSet.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (isClosed_Icc.measurableSet.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable))

private lemma measurable_unitSquareDensity : Measurable unitSquareDensity :=
  measurable_const.indicator measurableSet_unitSquareSet

/-- Horizontal axis subgroup `{v ∈ EuclideanSpace ℝ (Fin 2) | v 1 = 0}` generating horizontal
translations `(x, y) ↦ (x + t, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def horizShiftSubgroup : AddSubgroup (EuclideanSpace ℝ (Fin 2)) where
  carrier := {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    simp only [mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢; linarith
  neg_mem' := fun {a} ha ↦ by
    simp only [mem_ofPred_eq, PiLp.neg_apply] at ha ⊢; linarith

/-- Embedding `t ↦ Multiplicative.ofAdd ⟨![t, 0], _⟩` onto `Multiplicative horizShiftSubgroup`. -/
noncomputable def horizShiftOfReal (t : ℝ) : Multiplicative horizShiftSubgroup :=
  Multiplicative.ofAdd ⟨WithLp.toLp 2 ![t, 0], by
    change (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0
    simp⟩

/-- First-coordinate homomorphism `(g ↦ (Multiplicative.toAdd g).1 0)` inverse to
`horizShiftOfReal`. -/
def horizShiftToReal (g : Multiplicative horizShiftSubgroup) : ℝ :=
  (Multiplicative.toAdd g).1 0

@[simp]
theorem horizShiftToReal_ofReal (t : ℝ) : horizShiftToReal (horizShiftOfReal t) = t := by
  simp [horizShiftToReal, horizShiftOfReal]

@[simp]
theorem horizShiftOfReal_toReal (g : Multiplicative horizShiftSubgroup) :
    horizShiftOfReal (horizShiftToReal g) = g := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i
  · simp [horizShiftOfReal, horizShiftToReal]
  · change (0 : ℝ) = (Multiplicative.toAdd g).1 1
    exact ((Multiplicative.toAdd g).2 : (Multiplicative.toAdd g).1 1 = 0).symm

@[simp]
theorem horizShiftToReal_one : horizShiftToReal 1 = 0 := by
  simp [horizShiftToReal]

@[simp]
theorem horizShiftToReal_mul (g₁ g₂ : Multiplicative horizShiftSubgroup) :
    horizShiftToReal (g₁ * g₂) = horizShiftToReal g₁ + horizShiftToReal g₂ := by
  simp [horizShiftToReal, toAdd_mul]

@[simp]
theorem horizShiftOfReal_add (t₁ t₂ : ℝ) :
    horizShiftOfReal (t₁ + t₂) = horizShiftOfReal t₁ * horizShiftOfReal t₂ := by
  rw [← horizShiftOfReal_toReal (horizShiftOfReal t₁ * horizShiftOfReal t₂),
    horizShiftToReal_mul, horizShiftToReal_ofReal, horizShiftToReal_ofReal]

@[simp] theorem horizShift_smul_zero (g : Multiplicative horizShiftSubgroup)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (g • z) 0 = z 0 + horizShiftToReal g := by
  change ((Multiplicative.toAdd g).1 + z) 0 = z 0 + horizShiftToReal g
  simp [horizShiftToReal, add_comm]

@[simp] theorem horizShift_smul_one (g : Multiplicative horizShiftSubgroup)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (g • z) 1 = z 1 := by
  change ((Multiplicative.toAdd g).1 + z) 1 = z 1
  have hg1 : (Multiplicative.toAdd g).1 1 = 0 := (Multiplicative.toAdd g).2
  simp [hg1]

/-- Borel measurable space on `Multiplicative horizShiftSubgroup` induced from `ℝ`. -/
scoped instance instMeasurableSpaceHorizShift :
    MeasurableSpace (Multiplicative horizShiftSubgroup) :=
  MeasurableSpace.comap horizShiftToReal inferInstance

private lemma measurable_horizShiftToReal : Measurable horizShiftToReal :=
  Measurable.of_comap_le le_rfl

private lemma measurable_horizShiftOfReal : Measurable horizShiftOfReal := fun s hs ↦ by
  obtain ⟨t, ht, rfl⟩ := hs
  have hpre : horizShiftOfReal ⁻¹' (horizShiftToReal ⁻¹' t) = t := by
    ext x; simp
  rwa [hpre]

scoped instance instMeasurableMul₂HorizShift :
    MeasurableMul₂ (Multiplicative horizShiftSubgroup) where
  measurable_mul := by
    have heq : (fun p : Multiplicative horizShiftSubgroup × Multiplicative horizShiftSubgroup ↦
        p.1 * p.2) =
        fun p ↦ horizShiftOfReal (horizShiftToReal p.1 + horizShiftToReal p.2) := by
      ext ⟨g₁, g₂⟩
      rw [← horizShiftOfReal_toReal (g₁ * g₂), horizShiftToReal_mul]
    rw [heq]
    exact measurable_horizShiftOfReal.comp
      ((measurable_horizShiftToReal.comp measurable_fst).add
        (measurable_horizShiftToReal.comp measurable_snd))

private noncomputable def horizEquiv2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma horizEquiv2_symm_fst (p : ℝ × ℝ) : (horizEquiv2.symm p) 0 = p.1 := rfl
private lemma horizEquiv2_symm_snd (p : ℝ × ℝ) : (horizEquiv2.symm p) 1 = p.2 := rfl

private lemma horizEquiv2_symm_eq (x y : ℝ) :
    horizEquiv2.symm (x, y) = WithLp.toLp 2 ![x, y] := by
  ext i; fin_cases i <;> rfl

private noncomputable def horizProdEquiv :
    Multiplicative horizShiftSubgroup × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) where
  toFun := fun p ↦ horizEquiv2.symm (horizShiftToReal p.1, p.2)
  invFun := fun z ↦ (horizShiftOfReal (z 0), z 1)
  left_inv := fun ⟨g, y⟩ ↦ by ext <;> simp [horizEquiv2_symm_fst, horizEquiv2_symm_snd]
  right_inv := fun z ↦ by
    ext i; fin_cases i <;> simp [horizEquiv2_symm_fst, horizEquiv2_symm_snd]
  measurable_toFun :=
    horizEquiv2.symm.measurable.comp
      ((measurable_horizShiftToReal.comp measurable_fst).prodMk measurable_snd)
  measurable_invFun :=
    (measurable_horizShiftOfReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable

private lemma horizProdEquiv_fst (p : Multiplicative horizShiftSubgroup × ℝ) :
    (horizProdEquiv p) 0 = horizShiftToReal p.1 := rfl

private lemma horizProdEquiv_snd (p : Multiplicative horizShiftSubgroup × ℝ) :
    (horizProdEquiv p) 1 = p.2 := rfl

private lemma horizProdEquiv_act (g k : Multiplicative horizShiftSubgroup) (y : ℝ) :
    horizProdEquiv (g * k, y) = g • horizProdEquiv (k, y) := by
  ext i
  fin_cases i
  · simp [horizProdEquiv_fst, add_comm]
  · simp [horizProdEquiv_snd]

private noncomputable def horizShiftMeasEquiv :
    ℝ ≃ᵐ Multiplicative horizShiftSubgroup where
  toFun := horizShiftOfReal
  invFun := horizShiftToReal
  left_inv := horizShiftToReal_ofReal
  right_inv := horizShiftOfReal_toReal
  measurable_toFun := measurable_horizShiftOfReal
  measurable_invFun := measurable_horizShiftToReal

private lemma isMulRightInvariant_horizShift :
    (volume.map horizShiftOfReal).IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  have hmul : Measurable (· * g : Multiplicative horizShiftSubgroup → _) :=
    measurable_id.mul measurable_const
  have hcomp : ((· * g) ∘ horizShiftOfReal : ℝ → Multiplicative horizShiftSubgroup) =
      horizShiftOfReal ∘ (fun t : ℝ ↦ t + horizShiftToReal g) := by
    ext t
    rw [Function.comp_apply, Function.comp_apply,
      ← horizShiftOfReal_toReal (horizShiftOfReal t * g), horizShiftToReal_mul,
      horizShiftToReal_ofReal]
  rw [Measure.map_map hmul measurable_horizShiftOfReal, hcomp,
    ← Measure.map_map measurable_horizShiftOfReal (measurable_id'.add_const (horizShiftToReal g)),
    (measurePreserving_add_right volume (horizShiftToReal g)).map_eq]

private lemma sfinite_horizShift : SFinite (volume.map horizShiftOfReal) := by
  have : SigmaFinite (volume.map horizShiftMeasEquiv) := horizShiftMeasEquiv.sigmaFinite_map
  change SFinite (volume.map horizShiftMeasEquiv)
  infer_instance

private lemma measurableSet_singleton_one_horizShift :
    MeasurableSet ({(1 : Multiplicative horizShiftSubgroup)} : Set _) := by
  have hpre : ({(1 : Multiplicative horizShiftSubgroup)} : Set _) =
      horizShiftToReal ⁻¹' {(0 : ℝ)} := by
    ext g
    simp only [mem_singleton_iff, mem_preimage]
    exact ⟨fun h ↦ by subst h; simp, fun h ↦ by
      rw [← horizShiftOfReal_toReal g, h]; simp [horizShiftOfReal]⟩
  rw [hpre]
  exact measurable_horizShiftToReal (measurableSet_singleton 0)

/-- Ambient fiber measure `((volume.map horizShiftOfReal).prod ρ).map horizProdEquiv` before
restricting to the unit square via `unitSquareDensity`. -/
noncomputable def unitSquareFiberAmbient (ρ : Measure ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((volume.map horizShiftOfReal).prod ρ).map horizProdEquiv

/-- Conditional unit-square fiber measure obtained by weighting `unitSquareFiberAmbient ρ` with
`unitSquareDensity`. -/
noncomputable def unitSquareFiberMeasure (ρ : Measure ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (unitSquareFiberAmbient ρ).withDensity fun z ↦ ENNReal.ofReal (unitSquareDensity z)

private lemma horizProdEquiv_decomp (ρ : Measure ℝ) [SFinite ρ] :
    IsOrbitDecomposition (Multiplicative horizShiftSubgroup)
      {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0}
      (unitSquareFiberAmbient ρ)
      (ρ.map (fun y : ℝ ↦ WithLp.toLp 2 ![0, y]))
      (volume.map horizShiftOfReal) (fun _ _ ↦ 1) := by
  have : (volume.map horizShiftOfReal).IsMulRightInvariant := isMulRightInvariant_horizShift
  have : SFinite (volume.map horizShiftOfReal) := sfinite_horizShift
  have hdec := isOrbitDecomposition_of_prod_measurableEquiv (μG := volume.map horizShiftOfReal)
    ρ horizProdEquiv horizProdEquiv_act measurableSet_singleton_one_horizShift
  have him : horizProdEquiv '' ({(1 : Multiplicative horizShiftSubgroup)} ×ˢ (univ : Set ℝ)) =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0} := by
    ext z
    simp only [mem_image, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_ofPred_eq,
      Prod.exists]
    refine ⟨?_, fun hz ↦ ⟨1, z 1, rfl, ?_⟩⟩
    · rintro ⟨g, y, rfl, rfl⟩
      simp [horizProdEquiv_fst]
    · ext i; fin_cases i <;> simp [horizProdEquiv_fst, horizProdEquiv_snd, hz]
  have hν : ((Measure.dirac (1 : Multiplicative horizShiftSubgroup)).prod ρ).map horizProdEquiv =
      ρ.map (fun y : ℝ ↦ WithLp.toLp 2 ![0, y]) := by
    ext B hB
    have hm_y : Measurable (fun y : ℝ ↦ WithLp.toLp 2 ![0, y]) := by
      have heq : (fun y : ℝ ↦ WithLp.toLp 2 ![0, y]) = horizEquiv2.symm ∘ (fun y ↦ (0, y)) := by
        ext y i; fin_cases i <;> rfl
      rw [heq]
      exact horizEquiv2.symm.measurable.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply horizProdEquiv.measurable hB, Measure.map_apply hm_y hB,
      Measure.prod_apply (horizProdEquiv.measurable hB),
      lintegral_dirac' _ (measurable_measure_prodMk_left (horizProdEquiv.measurable hB))]
    have heq : Prod.mk (1 : Multiplicative horizShiftSubgroup) ⁻¹' (horizProdEquiv ⁻¹' B) =
        (fun y : ℝ ↦ WithLp.toLp 2 ![0, y]) ⁻¹' B := by
      ext y
      simp only [mem_preimage]
      rw [show horizProdEquiv (1, y) = WithLp.toLp 2 ![0, y] by
        ext i; fin_cases i <;> simp [horizProdEquiv_fst, horizProdEquiv_snd]]
    rw [heq]
  rw [unitSquareFiberAmbient]
  rwa [him, hν] at hdec

private lemma orbitMeasure_horizShift_eq (y x₀ : ℝ) :
    orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ (1 : ℝ)) (WithLp.toLp 2 ![x₀, y]) =
      volume.map (fun x : ℝ ↦ WithLp.toLp 2 ![x, y]) := by
  rw [orbitMeasure_def]
  simp only [ENNReal.ofReal_one]
  rw [show (fun _ : Multiplicative horizShiftSubgroup ↦ (1 : ℝ≥0∞)) = 1 from rfl,
    withDensity_one]
  have hsmul_m : Measurable
      (fun g : Multiplicative horizShiftSubgroup ↦ g • WithLp.toLp 2 ![x₀, y]) := by
    have heq : (fun g : Multiplicative horizShiftSubgroup ↦ g • WithLp.toLp 2 ![x₀, y]) =
        horizEquiv2.symm ∘ (fun g ↦ (x₀ + horizShiftToReal g, y)) := by
      ext g i; fin_cases i <;> simp [horizEquiv2_symm_fst, horizEquiv2_symm_snd]
    rw [heq]
    exact horizEquiv2.symm.measurable.comp
      ((measurable_const.add measurable_horizShiftToReal).prodMk measurable_const)
  have hmap_x : Measurable (fun x : ℝ ↦ WithLp.toLp 2 ![x, y]) := by
    have heq : (fun x : ℝ ↦ WithLp.toLp 2 ![x, y]) = horizEquiv2.symm ∘ (fun x ↦ (x, y)) := by
      ext x i; fin_cases i <;> rfl
    rw [heq]
    exact horizEquiv2.symm.measurable.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_map hsmul_m measurable_horizShiftOfReal]
  have hcomp : (fun g : Multiplicative horizShiftSubgroup ↦ g • WithLp.toLp 2 ![x₀, y]) ∘
      horizShiftOfReal = (fun x : ℝ ↦ WithLp.toLp 2 ![x, y]) ∘ (fun t : ℝ ↦ t + x₀) := by
    ext t i; fin_cases i <;> simp [add_comm]
  rw [hcomp, ← Measure.map_map hmap_x (measurable_id'.add_const x₀),
    (measurePreserving_add_right volume x₀).map_eq]

/-- Fundamental-domain orbit decomposition of `EuclideanSpace ℝ (Fin 2)` under horizontal
translations `Multiplicative horizShiftSubgroup` across the vertical axis `{z | z 0 = 0}`. -/
theorem isOrbitDecomposition_horizShift :
    IsOrbitDecomposition (Multiplicative horizShiftSubgroup)
      {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0}
      volume (volume.map (fun y : ℝ ↦ WithLp.toLp 2 ![0, y]))
      (volume.map horizShiftOfReal) (fun _ _ ↦ 1) := by
  have hmp_e0 : MeasurePreserving horizEquiv2.symm (volume.prod volume)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hmp_mult : MeasurePreserving horizShiftToReal (volume.map horizShiftOfReal) volume :=
    ⟨measurable_horizShiftToReal, by
      rw [Measure.map_map measurable_horizShiftToReal measurable_horizShiftOfReal,
        show horizShiftToReal ∘ horizShiftOfReal = id from funext horizShiftToReal_ofReal,
        Measure.map_id]⟩
  have h_prod_vol : ((volume.map horizShiftOfReal).prod volume).map horizProdEquiv =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    have hcomp_eq : (horizProdEquiv :
        Multiplicative horizShiftSubgroup × ℝ → EuclideanSpace ℝ (Fin 2)) =
        horizEquiv2.symm ∘ Prod.map horizShiftToReal id := by
      ext ⟨g, y⟩ i
      fin_cases i <;> rfl
    rw [hcomp_eq, ← Measure.map_map horizEquiv2.symm.measurable
        (hmp_mult.measurable.prodMap measurable_id),
      (hmp_mult.prod (MeasurePreserving.id volume)).map_eq, hmp_e0.map_eq]
  have hdec := horizProdEquiv_decomp (volume : Measure ℝ)
  rw [unitSquareFiberAmbient] at hdec
  rwa [h_prod_vol] at hdec

private lemma horizOrbit_disagree_Icc {w : ℝ → ℝ} {y x₀ : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hw01 : w y ∈ Icc (0 : ℝ) 1) (b : Bool) :
    ∫ z, unitSquareDensity z *
        {u : EuclideanSpace ℝ (Fin 2) | decide (u 0 ≤ w (u 1)) ≠ b}.indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z
        ∂(orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1)
            (WithLp.toLp 2 ![x₀, y])) =
      if b then 1 - w y else w y := by
  rw [orbitMeasure_horizShift_eq]
  have hmap_eq : (fun x : ℝ ↦ WithLp.toLp 2 ![x, y]) =
      horizEquiv2.symm ∘ (fun x : ℝ ↦ (x, y)) := by
    ext x i; fin_cases i <;> rfl
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ WithLp.toLp 2 ![x, y]) := by
    rw [hmap_eq]
    exact horizEquiv2.symm.measurableEmbedding.comp (MeasurableEmbedding.id.prodMk_right y)
  rw [hemb.integral_map]
  cases b
  · have hcongr : (fun x : ℝ ↦ unitSquareDensity (WithLp.toLp 2 ![x, y]) *
        {u : EuclideanSpace ℝ (Fin 2) | decide (u 0 ≤ w (u 1)) ≠ false}.indicator 1
          (WithLp.toLp 2 ![x, y])) = (Icc (0 : ℝ) (w y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext x
      have h0 : (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
      have h1 : (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := rfl
      dsimp only
      by_cases hx0 : 0 ≤ x <;> by_cases hxw : x ≤ w y
      · have hsq : WithLp.toLp 2 ![x, y] ∈ unitSquareSet := ⟨⟨hx0, hxw.trans hw01.2⟩, hy⟩
        have hdec : decide (x ≤ w y) ≠ false := by simp [hxw]
        rw [unitSquareDensity_apply, Set.indicator_of_mem hsq,
          Set.indicator_of_mem (by simpa [h0, h1] using hdec),
          Set.indicator_of_mem (by exact ⟨hx0, hxw⟩ : x ∈ Icc (0 : ℝ) (w y))]
        simp
      · have hdec : ¬ (decide (x ≤ w y) ≠ false) := by simp [hxw]
        have hxI : x ∉ Icc (0 : ℝ) (w y) := fun h ↦ hxw h.2
        rw [Set.indicator_of_notMem (by simpa [h0, h1] using hdec),
          Set.indicator_of_notMem hxI, mul_zero]
      · have hsq : WithLp.toLp 2 ![x, y] ∉ unitSquareSet := fun h ↦ hx0 h.1.1
        have hxI : x ∉ Icc (0 : ℝ) (w y) := fun h ↦ hx0 h.1
        rw [unitSquareDensity_apply, Set.indicator_of_notMem hsq,
          Set.indicator_of_notMem hxI, zero_mul]
      · have hsq : WithLp.toLp 2 ![x, y] ∉ unitSquareSet := fun h ↦ hx0 h.1.1
        have hxI : x ∉ Icc (0 : ℝ) (w y) := fun h ↦ hx0 h.1
        rw [unitSquareDensity_apply, Set.indicator_of_notMem hsq,
          Set.indicator_of_notMem hxI, zero_mul]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcongr, integral_indicator isClosed_Icc.measurableSet, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hw01.1]
  · have hcongr : (fun x : ℝ ↦ unitSquareDensity (WithLp.toLp 2 ![x, y]) *
        {u : EuclideanSpace ℝ (Fin 2) | decide (u 0 ≤ w (u 1)) ≠ true}.indicator 1
          (WithLp.toLp 2 ![x, y])) = (Ioc (w y) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext x
      have h0 : (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
      have h1 : (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := rfl
      dsimp only
      by_cases hwx : w y < x <;> by_cases hx1 : x ≤ 1
      · have hsq : WithLp.toLp 2 ![x, y] ∈ unitSquareSet := ⟨⟨hw01.1.trans hwx.le, hx1⟩, hy⟩
        have hdec : decide (x ≤ w y) ≠ true := by simp [not_le.2 hwx]
        rw [unitSquareDensity_apply, Set.indicator_of_mem hsq,
          Set.indicator_of_mem (by simpa [h0, h1] using hdec),
          Set.indicator_of_mem (by exact ⟨hwx, hx1⟩ : x ∈ Ioc (w y) 1)]
        simp
      · have hsq : WithLp.toLp 2 ![x, y] ∉ unitSquareSet := fun h ↦ hx1 h.1.2
        have hxI : x ∉ Ioc (w y) 1 := fun h ↦ hx1 h.2
        rw [unitSquareDensity_apply, Set.indicator_of_notMem hsq,
          Set.indicator_of_notMem hxI, zero_mul]
      · have hdec : ¬ (decide (x ≤ w y) ≠ true) := by simp [not_lt.1 hwx]
        have hxI : x ∉ Ioc (w y) 1 := fun h ↦ hwx h.1
        rw [Set.indicator_of_notMem (by simpa [h0, h1] using hdec),
          Set.indicator_of_notMem hxI, mul_zero]
      · have hsq : WithLp.toLp 2 ![x, y] ∉ unitSquareSet := fun h ↦ hx1 h.1.2
        have hxI : x ∉ Ioc (w y) 1 := fun h ↦ hx1 h.2
        rw [unitSquareDensity_apply, Set.indicator_of_notMem hsq,
          Set.indicator_of_notMem hxI, zero_mul]
    simp only [↓reduceIte]
    rw [hcongr, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hw01.2)]

/-- On the unit square `[0, 1] × [0, 1]` with horizontal translation orbits, any slice at height
`y ∈ [0, 1]` where the decision boundary satisfies `w y = r ∈ [1 / 2, 1]` (in particular `y = 0`
for `f(x, 0) = decide (x ≤ r)`) has majority label orbit dissent exactly `1 - r`. -/
theorem majorityOrbitDissent_unitSquare_slice_eq {w : ℝ → ℝ} {y r : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hw : w y = r) :
    majorityOrbitDissent
        (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
        unitSquareDensity (fun u ↦ decide (u 0 ≤ w (u 1))) (WithLp.toLp 2 ![0, y]) =
      1 - r := by
  have hw01 : w y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1, hw], by linarith [hr.2, hw]⟩
  rw [majorityOrbitDissent_def]
  have ht : ∀ b : Bool,
      (∫ z, unitSquareDensity z *
          {u : EuclideanSpace ℝ (Fin 2) | decide (u 0 ≤ w (u 1)) ≠ b}.indicator 1 z
          ∂(orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1)
              (WithLp.toLp 2 ![0, y]))) = if b then 1 - r else r := fun b ↦ by
    simpa [hw] using horizOrbit_disagree_Icc hy hw01 b
  simp_rw [ht]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ true) |>.trans_eq (by simp)) ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hr.1]
  · simp

/-- Whenever every horizontal slice `y ∈ [0, 1]` of the unit square has boundary width
`w y ∈ [1 - r, r]` (`r ∈ [1 / 2, 1]`), every horizontal orbit in `[0, 1] × [0, 1]` has majority
label orbit dissent at least `1 - r`. -/
theorem le_majorityOrbitDissent_unitSquare_of_mem_Icc {w : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hw : ∀ y ∈ Icc (0 : ℝ) 1, w y ∈ Icc (1 - r) r)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : z 1 ∈ Icc (0 : ℝ) 1) :
    1 - r ≤ majorityOrbitDissent
        (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
        unitSquareDensity (fun u ↦ decide (u 0 ≤ w (u 1))) z := by
  have hz_smul : horizShiftOfReal (-z 0) • z = WithLp.toLp 2 ![0, z 1] := by
    ext i; fin_cases i <;> simp
  have : (volume.map horizShiftOfReal).IsMulRightInvariant := isMulRightInvariant_horizShift
  have hdec := isOrbitDecomposition_horizShift
  have horb_eq : orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1) z =
      orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1) (WithLp.toLp 2 ![0, z 1]) := by
    rw [← hz_smul, hdec.orbitMeasure_smul]
  rw [majorityOrbitDissent_def, horb_eq]
  have hwz := hw (z 1) hz
  have hw01 : w (z 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hr.2, hwz.1], by linarith [hr.2, hwz.2]⟩
  refine Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ ?_
  rw [horizOrbit_disagree_Icc hz hw01 b]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwz.1
  · simp only [↓reduceIte]; linarith [hwz.2]

private lemma integrable_unitSquareDensity_ambient {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (Icc (0 : ℝ) 1)ᶜ = 0) :
    Integrable unitSquareDensity (unitSquareFiberAmbient ρ) ∧
      IsProbabilityMeasure (unitSquareFiberMeasure ρ) := by
  have : SFinite (volume.map horizShiftOfReal) := sfinite_horizShift
  have hcomp : unitSquareDensity ∘ horizProdEquiv =
      fun p : Multiplicative horizShiftSubgroup × ℝ ↦
        (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (horizShiftToReal p.1) *
          (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2 := by
    ext ⟨g, y⟩
    dsimp only [Function.comp_apply]
    by_cases hg : horizShiftToReal g ∈ Icc (0 : ℝ) 1 <;> by_cases hy : y ∈ Icc (0 : ℝ) 1
    · have hsq : horizProdEquiv (g, y) ∈ unitSquareSet :=
        ⟨by simpa [horizProdEquiv_fst] using hg, by simpa [horizProdEquiv_snd] using hy⟩
      rw [unitSquareDensity_apply, Set.indicator_of_mem hsq, Pi.one_apply,
        Set.indicator_of_mem hg, Set.indicator_of_mem hy, mul_one]
    · have hsq : horizProdEquiv (g, y) ∉ unitSquareSet := fun h ↦ hy h.2
      rw [unitSquareDensity_apply, Set.indicator_of_notMem hsq, Set.indicator_of_notMem hy,
        mul_zero]
    · have hsq : horizProdEquiv (g, y) ∉ unitSquareSet := fun h ↦ hg h.1
      rw [unitSquareDensity_apply, Set.indicator_of_notMem hsq, Set.indicator_of_notMem hg,
        zero_mul]
    · have hsq : horizProdEquiv (g, y) ∉ unitSquareSet := fun h ↦ hg h.1
      rw [unitSquareDensity_apply, Set.indicator_of_notMem hsq, Set.indicator_of_notMem hg,
        zero_mul]
  have hm_g : Measurable (fun g : Multiplicative horizShiftSubgroup ↦
      (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (horizShiftToReal g)) :=
    (measurable_const.indicator isClosed_Icc.measurableSet).comp measurable_horizShiftToReal
  have hint_g : Integrable (fun g : Multiplicative horizShiftSubgroup ↦
      (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (horizShiftToReal g))
      (volume.map horizShiftOfReal) := by
    rw [integrable_map_measure hm_g.aestronglyMeasurable measurable_horizShiftOfReal.aemeasurable]
    have hcomp_g : (fun t : ℝ ↦ (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))
        (horizShiftToReal (horizShiftOfReal t))) =
        (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext t; simp
    change Integrable (fun t : ℝ ↦
      (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))
        (horizShiftToReal (horizShiftOfReal t))) volume
    rw [hcomp_g]
    exact (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      ).integrable_indicator isClosed_Icc.measurableSet
  have hint_y : Integrable (fun y : ℝ ↦ (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) y) ρ :=
    (integrable_const (1 : ℝ)).indicator isClosed_Icc.measurableSet
  have hint_prod : Integrable (unitSquareDensity ∘ horizProdEquiv)
      ((volume.map horizShiftOfReal).prod ρ) := by
    rw [hcomp]
    exact hint_g.mul_prod hint_y
  have hint_amb : Integrable unitSquareDensity (unitSquareFiberAmbient ρ) :=
    (integrable_map_measure measurable_unitSquareDensity.aestronglyMeasurable
      horizProdEquiv.measurable.aemeasurable).2 hint_prod
  refine ⟨hint_amb, ?_⟩
  constructor
  rw [unitSquareFiberMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_amb
      (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z),
    unitSquareFiberAmbient, integral_map horizProdEquiv.measurable.aemeasurable
      measurable_unitSquareDensity.aestronglyMeasurable,
    show (fun a ↦ unitSquareDensity (horizProdEquiv a)) =
      unitSquareDensity ∘ horizProdEquiv from rfl,
    hcomp,
    integral_prod_mul
      (fun g : Multiplicative horizShiftSubgroup ↦
        (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (horizShiftToReal g))
      (fun y : ℝ ↦ (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) y),
    integral_map measurable_horizShiftOfReal.aemeasurable hm_g.aestronglyMeasurable]
  have h1 : (∫ t : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))
      (horizShiftToReal (horizShiftOfReal t)) ∂volume) = 1 := by
    simp only [horizShiftToReal_ofReal]
    rw [integral_indicator isClosed_Icc.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]
    norm_num
  have h2 : (∫ y : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) y ∂ρ) = 1 := by
    rw [integral_indicator isClosed_Icc.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    have hadd := measureReal_add_measureReal_compl (s := Icc (0 : ℝ) 1)
      isClosed_Icc.measurableSet (μ := ρ)
    have hcompl : ρ.real (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.real, hρ_supp, ENNReal.toReal_zero]
    have huniv : ρ.real univ = 1 := probReal_univ
    linarith
  rw [show (fun x ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
      (horizShiftToReal (horizShiftOfReal x))) =
      fun t : ℝ ↦ (Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))
        (horizShiftToReal (horizShiftOfReal t)) from rfl, h1, h2, mul_one, ENNReal.ofReal_one]

/-- Uniform `(1 - r)` invariant tightening of the expected calibration error upper bound on the
concrete unit square `[0, 1] × [0, 1] ⊂ EuclideanSpace ℝ (Fin 2)` under horizontal translation
invariance `Multiplicative horizShiftSubgroup` across all `[0, 1]`-truncated-normal means `μ : ℝ`
and nondegenerate variances `v ≠ 0`. -/
theorem ece_unitSquare_truncatedNormal_le
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw : ∀ y ∈ Icc (0 : ℝ) 1, w y ∈ Icc (1 - r) r)
    {h : EuclideanSpace ℝ (Fin 2) → Bool × ℝ}
    (hhY_meas : Measurable (Prod.fst ∘ h))
    (hh_inv : IsInvariant (Multiplicative horizShiftSubgroup) h)
    {ρ : ℝ → Measure ℝ}
    (hρ : ∀ᵐ p ∂TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1),
      IsProbabilityMeasure (ρ p) ∧ ρ p (Icc (0 : ℝ) 1)ᶜ = 0)
    (hacc_meas : AEStronglyMeasurable
      (fiberAcc (fun p ↦ unitSquareFiberMeasure (ρ p))
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ decide (z 0 ≤ w (z 1))) (Prod.fst ∘ h))
      (TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)))
    (hP2 : ∀ᵐ p ∂TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1),
      1 / 2 ≤ fiberAcc (fun p ↦ unitSquareFiberMeasure (ρ p))
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ decide (z 0 ≤ w (z 1))) (Prod.fst ∘ h) p) :
    let μP := TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)
    let f : EuclideanSpace ℝ (Fin 2) → Bool := fun z ↦ decide (z 0 ≤ w (z 1))
    let κ : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun p ↦ unitSquareFiberMeasure (ρ p)
    ece μP κ f h ≤ 1 - (1 - r) ∧
      μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} = 1 ∧
      ece μP κ f h ≤ 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - (1 - r) := by
  intro μP f κ
  have hprob_μP : IsProbabilityMeasure μP := isProbabilityMeasure_truncatedNormal_Icc hv
  have hsupp_μP : μP (Icc (0 : ℝ) 1)ᶜ = 0 := by
    refine ae_iff.1 ?_
    rw [show μP = TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1) from rfl,
      TauCeti.Probability.truncatedNormalMeasure_def]
    exact ae_cond_mem isClosed_Icc.measurableSet
  have hid := integrable_abs_half_sub_truncatedNormal_Icc μ hv
  have : SFinite (volume.map horizShiftOfReal) := sfinite_horizShift
  have hf_meas : Measurable f := by
    have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ w (z 1)} :=
      measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
        (hw_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
    have heq : f = fun z ↦ if z 0 ≤ w (z 1) then true else false := by
      ext z; by_cases hz : z 0 ≤ w (z 1) <;> simp [f, hz]
    rw [heq]
    exact Measurable.ite hset measurable_const measurable_const
  have hhY_inv : IsInvariant (Multiplicative horizShiftSubgroup) (Prod.fst ∘ h) :=
    hh_inv.comp Prod.fst
  let F : Set (EuclideanSpace ℝ (Fin 2)) := {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0}
  let g_y : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![0, y]
  have hg_y_meas : Measurable g_y := by
    have heq : g_y = horizEquiv2.symm ∘ (fun y : ℝ ↦ (0, y)) := by
      ext y i; fin_cases i <;> rfl
    rw [heq]
    exact horizEquiv2.symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hfiber_prob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p) := by
    filter_upwards [hρ] with p ⟨hρp, hρ_supp⟩
    exact (integrable_unitSquareDensity_ambient hρ_supp).2
  have hfiber_data : ∀ᵐ p ∂μP,
      κ p = (unitSquareFiberAmbient (ρ p)).withDensity
        (fun z ↦ ENNReal.ofReal (unitSquareDensity z)) ∧
      IsOrbitDecomposition (Multiplicative horizShiftSubgroup) F (unitSquareFiberAmbient (ρ p))
        ((ρ p).map g_y) (volume.map horizShiftOfReal) (fun _ _ ↦ 1) ∧
      Measurable unitSquareDensity ∧ (∀ z, 0 ≤ unitSquareDensity z) ∧
      Integrable unitSquareDensity (unitSquareFiberAmbient (ρ p)) ∧
      1 - r ≤ ∫ z in F, majorityOrbitDissent
        (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
        unitSquareDensity f z ∂((ρ p).map g_y) := by
    filter_upwards [hρ] with p ⟨hρp, hρ_supp⟩
    have ⟨hint_amb, _⟩ := integrable_unitSquareDensity_ambient hρ_supp
    have hdec := horizProdEquiv_decomp (ρ p)
    refine ⟨rfl, hdec, measurable_unitSquareDensity,
      fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z, hint_amb, ?_⟩
    have hmeas_orb : Measurable
        (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ (1 : ℝ))) :=
      hdec.measurable_orbitMeasure
    have hdiss_meas : Measurable
        (majorityOrbitDissent (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
          unitSquareDensity f) :=
      measurable_majorityOrbitDissent (Y := Bool) (hdec := hdec) measurable_unitSquareDensity
        hf_meas
    have horb_int : IntegrableOn
        (orbitDensity (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
          unitSquareDensity)
        F ((ρ p).map g_y) := by
      rw [funext (orbitDensity_def _ _)]
      exact hdec.integrable_orbitIntegral hmeas_orb hint_amb
    have hdiss_int : Integrable
        (majorityOrbitDissent (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
          unitSquareDensity f)
        ((ρ p).map g_y) := by
      rw [← hdec.restrict_eq_self]
      refine horb_int.mono' hdiss_meas.aestronglyMeasurable ?_
      have hq_ae : ∀ᵐ z ∂((ρ p).map g_y).restrict F,
          Integrable unitSquareDensity
            (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1) z) := by
        have hbind : Integrable unitSquareDensity
            (((ρ p).map g_y).bind
              (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))) :=
          hdec.bind_eq ▸ hint_amb
        rw [hdec.restrict_eq_self]
        exact (Measure.integrable_bind_iff hmeas_orb hbind.aestronglyMeasurable).1 hbind |>.1
      filter_upwards [hq_ae] with z hqz
      have hnn : 0 ≤ majorityOrbitDissent
          (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
          unitSquareDensity f z :=
        majorityOrbitDissent_nonneg _ (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)
          f z
      rw [Real.norm_of_nonneg hnn]
      refine (majorityOrbitDissent_le _ unitSquareDensity f z true).trans ?_
      rw [orbitDensity_def]
      refine integral_mono ?_ hqz fun u ↦ ?_
      · refine hqz.mono' (measurable_unitSquareDensity.mul
          (measurable_const.indicator
            ((measurableSet_singleton (true : Bool)).compl.preimage hf_meas))).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        have hqu_nn : 0 ≤ unitSquareDensity u :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hqu_nn]
        by_cases hu : f u = true
        · rw [Set.indicator_of_notMem (show u ∉ {w | f w ≠ true} from not_not.2 hu),
            abs_zero, mul_zero]
          exact hqu_nn
        · rw [Set.indicator_of_mem (hu : u ∈ {w | f w ≠ true}), Pi.one_apply, abs_one, mul_one]
      · by_cases hu : f u = true
        · rw [Set.indicator_of_notMem (show u ∉ {w | f w ≠ true} from not_not.2 hu), mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
        · rw [Set.indicator_of_mem (hu : u ∈ {w | f w ≠ true}), Pi.one_apply, mul_one]
    rw [hdec.restrict_eq_self,
      integral_map hg_y_meas.aemeasurable hdiss_meas.aestronglyMeasurable]
    have hdiss_y_int : Integrable (fun y : ℝ ↦
        majorityOrbitDissent (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
          unitSquareDensity f (g_y y)) (ρ p) :=
      (integrable_map_measure hdiss_meas.aestronglyMeasurable hg_y_meas.aemeasurable).1 hdiss_int
    calc 1 - r
        = ∫ _ : ℝ, (1 - r) ∂(ρ p) := by simp
      _ ≤ ∫ y : ℝ, majorityOrbitDissent
            (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
            unitSquareDensity f (g_y y) ∂(ρ p) := by
          refine integral_mono_ae (integrable_const _) hdiss_y_int ?_
          filter_upwards [compl_mem_ae_iff.2 hρ_supp] with y hy
          exact le_majorityOrbitDissent_unitSquare_of_mem_Icc hr hw (g_y y)
            (by simpa [g_y] using hy)
  have h1 := ece_le_one_sub_min_fiber_dissent_of_card_two
    (G := Multiplicative horizShiftSubgroup) (Y := Bool) Fintype.card_bool hsupp_μP
    hfiber_prob (Fp := fun _ ↦ F) (μFp := fun p ↦ unitSquareFiberAmbient (ρ p))
    (νp := fun p ↦ (ρ p).map g_y) (μG := volume.map horizShiftOfReal)
    (αp := fun _ _ _ ↦ 1) (qp := fun _ ↦ unitSquareDensity)
    hf_meas hhY_meas hhY_inv hfiber_data
  have hP2_real : μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} = 1 := by
    have hcompl_null : μP {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}ᶜ = 0 :=
      ae_iff.1 hP2
    have hnm : NullMeasurableSet {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} μP :=
      hacc_meas.aemeasurable.nullMeasurable measurableSet_Ici
    have hadd := measureReal_add_measureReal_compl₀ hnm (μ := μP)
    have h0 : μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}ᶜ = 0 := by
      rw [Measure.real, hcompl_null, ENNReal.toReal_zero]
    have huniv : μP.real univ = 1 := probReal_univ
    linarith
  have h3 := ece_le_min_fiber_majorityOrbitDissent
    (G := Multiplicative horizShiftSubgroup) (Y := Bool)
    hfiber_prob (Fp := fun _ ↦ F) (μFp := fun p ↦ unitSquareFiberAmbient (ρ p))
    (νp := fun p ↦ (ρ p).map g_y) (μG := volume.map horizShiftOfReal)
    (αp := fun _ _ _ ↦ 1) (qp := fun _ ↦ unitSquareDensity)
    hf_meas hhY_meas hhY_inv hacc_meas hid (hfiber_data.mono fun p hp _ ↦ hp)
  rw [hP2_real, mul_one] at h3
  exact ⟨h1, hP2_real, h3⟩

private lemma nullSingletonClass_truncatedNormal_Icc (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass (TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.truncatedNormalMeasure_eq_withDensity μ hv isClosed_Icc.measurableSet,
    withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    Real.volume_singleton, zero_smul, lintegral_zero_measure]

private lemma unitSquareFiberMeasure_dirac_apply {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (0 : ℝ) 1)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    unitSquareFiberMeasure (Measure.dirac y₀) B =
      ∫⁻ x in Icc (0 : ℝ) 1, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, y₀]) := by
  have : SFinite (volume.map horizShiftOfReal) := sfinite_horizShift
  rw [unitSquareFiberMeasure, withDensity_apply _ hB, ← lintegral_indicator hB]
  rw [unitSquareFiberAmbient,
    lintegral_map (measurable_unitSquareDensity.ennreal_ofReal.indicator hB)
      horizProdEquiv.measurable]
  have hprod_fun : Measurable fun p : Multiplicative horizShiftSubgroup × ℝ ↦
      B.indicator (fun z ↦ ENNReal.ofReal (unitSquareDensity z)) (horizProdEquiv p) :=
    ((measurable_unitSquareDensity.ennreal_ofReal.indicator hB).comp
      horizProdEquiv.measurable)
  rw [lintegral_prod_symm _ hprod_fun.aemeasurable,
    lintegral_dirac' _ hprod_fun.lintegral_prod_left']
  have hcomp_t : (fun g : Multiplicative horizShiftSubgroup ↦
      B.indicator (fun z ↦ ENNReal.ofReal (unitSquareDensity z)) (horizProdEquiv (g, y₀))) =
      (fun g ↦ (Icc (0 : ℝ) 1).indicator (fun t ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![t, y₀]))
        (horizShiftToReal g)) := by
    ext g
    have heq : horizProdEquiv (g, y₀) = WithLp.toLp 2 ![horizShiftToReal g, y₀] := by
      ext i; fin_cases i <;> simp [horizProdEquiv_fst, horizProdEquiv_snd]
    by_cases hg : horizShiftToReal g ∈ Icc (0 : ℝ) 1 <;>
      by_cases hmem : WithLp.toLp 2 ![horizShiftToReal g, y₀] ∈ B
    · have hsq : WithLp.toLp 2 ![horizShiftToReal g, y₀] ∈ unitSquareSet := ⟨hg, hy₀⟩
      rw [heq, Set.indicator_of_mem hmem, Set.indicator_of_mem hg, Set.indicator_of_mem hmem,
        unitSquareDensity_apply, Set.indicator_of_mem hsq, Pi.one_apply, ENNReal.ofReal_one]
    · rw [heq, Set.indicator_of_notMem hmem, Set.indicator_of_mem hg, Set.indicator_of_notMem hmem]
    · have hsq : WithLp.toLp 2 ![horizShiftToReal g, y₀] ∉ unitSquareSet := fun h ↦ hg h.1
      rw [heq, Set.indicator_of_mem hmem, Set.indicator_of_notMem hg,
        unitSquareDensity_apply, Set.indicator_of_notMem hsq, ENNReal.ofReal_zero]
    · rw [heq, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hg]
  have hm_t : Measurable fun t : ℝ ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![t, y₀]) := by
    have heq : (fun t : ℝ ↦ WithLp.toLp 2 ![t, y₀]) =
        horizEquiv2.symm ∘ (fun t : ℝ ↦ (t, y₀)) := by
      ext t i; fin_cases i <;> rfl
    rw [show (fun t : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![t, y₀])) =
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ (fun t : ℝ ↦ WithLp.toLp 2 ![t, y₀]) from rfl, heq]
    exact (measurable_const.indicator hB).comp
      (horizEquiv2.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hm_g : Measurable fun g : Multiplicative horizShiftSubgroup ↦
      (Icc (0 : ℝ) 1).indicator
        (fun t ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![t, y₀]))
        (horizShiftToReal g) :=
    (hm_t.indicator isClosed_Icc.measurableSet).comp measurable_horizShiftToReal
  rw [hcomp_t, lintegral_map hm_g measurable_horizShiftOfReal]
  simp only [horizShiftToReal_ofReal]
  rw [← lintegral_indicator isClosed_Icc.measurableSet]

/-- Joint non-vacuous realization of `ece_unitSquare_truncatedNormal_le` on the genuine uniform
unit square measure `volume.withDensity (ENNReal.ofReal ∘ unitSquareDensity)`: for any mean
`μ : ℝ`, variance `v ≠ 0`, and boundary width `r ∈ [1 / 2, 1]`, taking
`h z = (true, μP.quantile (z 1))` and `ρ p = Measure.dirac (cdf μP p)` yields a valid probability
disintegration pushing `μX` forward to `μP`, invariant under `horizShiftSubgroup`, with slice
majority dissent `1 - r`, and achieving both tightened ECE bounds. -/
theorem exists_unitSquare_truncatedNormal_calibration
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1) :
    let μP : Measure ℝ := TauCeti.Probability.truncatedNormalMeasure μ v (Icc (0 : ℝ) 1)
    let μX : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.withDensity fun z ↦ ENNReal.ofReal (unitSquareDensity z)
    let f : EuclideanSpace ℝ (Fin 2) → Bool := fun z ↦ decide (z 0 ≤ r)
    let h : EuclideanSpace ℝ (Fin 2) → Bool × ℝ := fun z ↦ (true, μP.quantile (z 1))
    let ρ : ℝ → Measure ℝ := fun p ↦ Measure.dirac (cdf μP p)
    let κ : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun p ↦ unitSquareFiberMeasure (ρ p)
    IsProbabilityMeasure μX ∧
      IsProbabilityMeasure μP ∧
      μX.map (Prod.snd ∘ h) = μP ∧
      IsInvariant (Multiplicative horizShiftSubgroup) h ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
        ∫⁻ p, κ p B ∂μP = μX B) ∧
      (∀ᵐ p ∂μP, κ p ((Prod.snd ∘ h) ⁻¹' {p})ᶜ = 0) ∧
      majorityOrbitDissent (orbitMeasure (volume.map horizShiftOfReal) (fun _ _ ↦ 1))
        unitSquareDensity f (WithLp.toLp 2 ![0, 0]) = 1 - r ∧
      ece μP κ f h ≤ 1 - (1 - r) ∧
      ece μP κ f h ≤ 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - (1 - r) := by
  intro μP μX f h ρ κ
  have hprob_μP : IsProbabilityMeasure μP := isProbabilityMeasure_truncatedNormal_Icc hv
  have hnull_μP : NullSingletonClass μP := nullSingletonClass_truncatedNormal_Icc μ hv
  have hcdf_mem : ∀ p : ℝ, cdf μP p ∈ Icc (0 : ℝ) 1 := fun p ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hcdf_meas : Measurable (cdf μP) := (monotone_cdf μP).measurable
  have hq_meas : Measurable μP.quantile := Measure.measurable_quantile μP
  have hh_inv : IsInvariant (Multiplicative horizShiftSubgroup) h := by
    rw [isInvariant_iff]; intro g z; simp [h]
  have hmp_e0 : MeasurePreserving horizEquiv2.symm (volume.prod volume)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hμX_eq : ∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
      μX B = ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ x in Icc (0 : ℝ) 1,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, y]) := by
    intro B hB
    rw [withDensity_apply _ hB, ← lintegral_indicator hB,
      ← hmp_e0.lintegral_comp (measurable_unitSquareDensity.ennreal_ofReal.indicator hB)]
    have hfun : (fun p : ℝ × ℝ ↦ B.indicator (fun z ↦ ENNReal.ofReal (unitSquareDensity z))
        (horizEquiv2.symm p)) =
        fun p : ℝ × ℝ ↦ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
          (fun p' ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (horizEquiv2.symm p')) p := by
      ext ⟨x, y⟩
      by_cases hxy : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1
      · have hsq : horizEquiv2.symm (x, y) ∈ unitSquareSet := by
          simpa [horizEquiv2_symm_eq] using hxy
        by_cases hmem : horizEquiv2.symm (x, y) ∈ B
        · rw [Set.indicator_of_mem hmem, unitSquareDensity_apply, Set.indicator_of_mem hsq,
            Pi.one_apply, ENNReal.ofReal_one, Set.indicator_of_mem (mk_mem_prod hxy.1 hxy.2),
            Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem (mk_mem_prod hxy.1 hxy.2),
            Set.indicator_of_notMem hmem]
      · have hsq : horizEquiv2.symm (x, y) ∉ unitSquareSet := by
          simpa [horizEquiv2_symm_eq] using hxy
        have hprod_n : (x, y) ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun h ↦ hxy ⟨h.1, h.2⟩
        by_cases hmem : horizEquiv2.symm (x, y) ∈ B
        · rw [Set.indicator_of_mem hmem, unitSquareDensity_apply, Set.indicator_of_notMem hsq,
            ENNReal.ofReal_zero, Set.indicator_of_notMem hprod_n]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hprod_n]
    have hm_prod : Measurable fun p : ℝ × ℝ ↦
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
          (fun p' ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (horizEquiv2.symm p')) p :=
      ((measurable_const.indicator hB).comp horizEquiv2.symm.measurable).indicator
        (isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet)
    rw [hfun, lintegral_prod_symm _ hm_prod.aemeasurable,
      ← lintegral_indicator isClosed_Icc.measurableSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, ← lintegral_indicator isClosed_Icc.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem (mk_mem_prod hx hy), Set.indicator_of_mem hx, horizEquiv2_symm_eq]
      · rw [Set.indicator_of_notMem (by exact fun h : (x, y) ∈ Icc 0 1 ×ˢ Icc 0 1 ↦ hx h.1),
          Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem hy]
      have hz : ∀ x : ℝ, (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
          (fun p' ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (horizEquiv2.symm p')) (x, y) = 0 :=
        fun x ↦ Set.indicator_of_notMem (by exact fun h : (x, y) ∈ Icc 0 1 ×ˢ Icc 0 1 ↦ hy h.2) _
      simp_rw [hz]
      rw [lintegral_zero]
  have hdisint : ∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
      ∫⁻ p, κ p B ∂μP = μX B := by
    intro B hB
    have hκ_eq : ∀ p : ℝ, κ p B = ∫⁻ x in Icc (0 : ℝ) 1,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, cdf μP p]) :=
      fun p ↦ unitSquareFiberMeasure_dirac_apply (hcdf_mem p) hB
    simp_rw [hκ_eq]
    have hm_y : Measurable fun y : ℝ ↦ ∫⁻ x in Icc (0 : ℝ) 1,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, y]) := by
      have heq : (fun y : ℝ ↦ ∫⁻ x in Icc (0 : ℝ) 1,
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, y])) =
          fun y : ℝ ↦ ∫⁻ x : ℝ, (Prod.fst ⁻¹' Icc (0 : ℝ) 1).indicator
            (fun p : ℝ × ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (horizEquiv2.symm p)) (x, y) := by
        ext y
        rw [← lintegral_indicator isClosed_Icc.measurableSet]
        refine lintegral_congr fun x ↦ ?_
        have hx_iff : (x, y) ∈ Prod.fst ⁻¹' Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := Iff.rfl
        by_cases hx : x ∈ Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_iff.2 hx), horizEquiv2_symm_eq]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_iff.1 hx)]
      rw [heq]
      exact (((measurable_const.indicator hB).comp horizEquiv2.symm.measurable).indicator
        (isClosed_Icc.measurableSet.preimage measurable_fst)).lintegral_prod_left'
    rw [← lintegral_map hm_y hcdf_meas, Measure.cdf_map_eq_volume_restrict μP, hμX_eq B hB]
  have hprob_μX : IsProbabilityMeasure μX := ⟨by
    have h1 : ∀ p : ℝ, κ p univ = 1 := fun p ↦ by
      rw [unitSquareFiberMeasure_dirac_apply (hcdf_mem p) MeasurableSet.univ]
      simp [Real.volume_Icc]
    have hd := hdisint univ MeasurableSet.univ
    simp_rw [h1] at hd
    simpa using hd.symm⟩
  have hmap_hP : μX.map (Prod.snd ∘ h) = μP := by
    have hhP_m : Measurable (Prod.snd ∘ h) :=
      hq_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    ext A hA
    rw [Measure.map_apply hhP_m hA, hμX_eq _ (hhP_m hA)]
    have hinner : ∀ y : ℝ, (∫⁻ x in Icc (0 : ℝ) 1,
        ((Prod.snd ∘ h) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (WithLp.toLp 2 ![x, y])) =
        (μP.quantile ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
      by_cases hyA : μP.quantile y ∈ A
      · have hcongr : ∀ x : ℝ, ((Prod.snd ∘ h) ⁻¹' A).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, y]) = 1 := fun x ↦
          Set.indicator_of_mem (by simpa [h] using hyA) _
        simp_rw [hcongr]
        rw [Set.indicator_of_mem (mem_preimage.2 hyA), setLIntegral_const, Real.volume_Icc,
          sub_zero, ENNReal.ofReal_one, one_mul]
      · have hcongr : ∀ x : ℝ, ((Prod.snd ∘ h) ⁻¹' A).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, y]) = 0 := fun x ↦
          Set.indicator_of_notMem (by simpa [h] using hyA) _
        simp_rw [hcongr]
        rw [Set.indicator_of_notMem (s := μP.quantile ⁻¹' A) (fun hm ↦ hyA hm), lintegral_zero]
    simp_rw [hinner, lintegral_indicator (hq_meas hA)]
    have hres_eq : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    rw [setLIntegral_const, one_mul, hres_eq, ← Measure.map_apply hq_meas hA,
      Measure.map_quantile_volume_Ioo]
  have hfib_supp : ∀ᵐ p ∂μP, κ p ((Prod.snd ∘ h) ⁻¹' {p})ᶜ = 0 := by
    have hhP_m : Measurable (Prod.snd ∘ h) :=
      hq_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    filter_upwards [Measure.quantile_cdf_ae μP] with p hp
    rw [unitSquareFiberMeasure_dirac_apply (hcdf_mem p) (hhP_m (measurableSet_singleton p)).compl]
    have hz : ∀ x : ℝ, (((Prod.snd ∘ h) ⁻¹' {p})ᶜ).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, cdf μP p]) = 0 := fun x ↦ by
      refine Set.indicator_of_notMem (not_not.2 ?_) _
      simpa [h] using hp
    simp_rw [hz]
    simp
  have hρ : ∀ᵐ p ∂μP, IsProbabilityMeasure (ρ p) ∧ ρ p (Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_of_all _ fun p ↦ ⟨inferInstance, by
      rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
        Set.indicator_of_notMem (not_not.2 (hcdf_mem p))]⟩
  have hacc_eq : ∀ p : ℝ, fiberAcc κ f (Prod.fst ∘ h) p = r := fun p ↦ by
    rw [fiberAcc_apply]
    have hset_eq : {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} =
        {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ r} := by
      ext z; simp [f, h]
    have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} :=
      hset_eq ▸ measurableSet_le
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const
    rw [integral_indicator_one hset, Measure.real,
      unitSquareFiberMeasure_dirac_apply (hcdf_mem p) hset]
    have hsub : (∫⁻ x in Icc (0 : ℝ) 1,
        {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, cdf μP p])) =
        ENNReal.ofReal r := by
      have hint_eq : ∫⁻ x in Icc (0 : ℝ) 1,
          {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 ![x, cdf μP p]) =
          ∫⁻ x in Icc (0 : ℝ) 1, (Icc (0 : ℝ) r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        refine setLIntegral_congr_fun isClosed_Icc.measurableSet fun x hx ↦ ?_
        by_cases hxr : x ≤ r
        · have hxmem : WithLp.toLp 2 ![x, cdf μP p] ∈
              {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} := by
            simp [f, h, hxr]
          rw [Set.indicator_of_mem hxmem, Set.indicator_of_mem (by exact ⟨hx.1, hxr⟩ : x ∈ Icc 0 r)]
        · have hxmem : WithLp.toLp 2 ![x, cdf μP p] ∉
              {z : EuclideanSpace ℝ (Fin 2) | f z = (Prod.fst ∘ h) z} := by
            simp [f, h, hxr]
          rw [Set.indicator_of_notMem hxmem,
            Set.indicator_of_notMem (by exact fun hI : x ∈ Icc (0 : ℝ) r ↦ hxr hI.2)]
      rw [hint_eq, lintegral_indicator isClosed_Icc.measurableSet, setLIntegral_const,
        Measure.restrict_apply isClosed_Icc.measurableSet, inter_eq_left.2
          (Icc_subset_Icc_right hr.2), Real.volume_Icc, sub_zero, one_mul]
    rw [hsub, ENNReal.toReal_ofReal (by linarith [hr.1])]
  have hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP :=
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ r) μP).congr
      (ae_of_all _ fun p ↦ (hacc_eq p).symm)
  have hP2 : ∀ᵐ p ∂μP, 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p :=
    ae_of_all _ fun p ↦ by rw [hacc_eq p]; exact hr.1
  have hbound := ece_unitSquare_truncatedNormal_le μ hv hr (w := fun _ ↦ r) measurable_const
    (fun _ _ ↦ ⟨by linarith [hr.1], le_rfl⟩) (h := h) measurable_const hh_inv hρ hacc_meas hP2
  have hdiss := majorityOrbitDissent_unitSquare_slice_eq (w := fun _ ↦ r) (y := 0) (r := r)
    (by norm_num) hr rfl
  exact ⟨hprob_μX, hprob_μP, hmap_hP, hh_inv, hdisint, hfib_supp, hdiss, hbound.1, hbound.2.2⟩

end UnitSquareTruncatedNormal

end Papers.arxiv_2510_21691
