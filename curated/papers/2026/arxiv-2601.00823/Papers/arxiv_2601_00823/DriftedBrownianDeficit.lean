module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin R. Ellis-Mohr, Max Hartman, Lav R.
   Varshney, "Energy-Aware Routing to Large Reasoning Models", arXiv:2601.00823 (v2),
   https://arxiv.org/abs/2601.00823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.Distributions.StdNormal.Basic

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.BrownianMotion.StrongMarkov
import PaperLib.Probability.FunctionalLimit.PathFunctionals
import TauCeti.Probability.BrownianMotion.Girsanov
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Tilted

/-!
# Running Minimum CDF of Drifted Brownian Motion

This module formalizes the Borodin–Salminen running-maximum and running-minimum tail formulas for
linearly drifted Brownian motion and the exact closed-form cumulative distribution function of the
non-negative deficit $D_T = (-\min_{0 \le t \le T} (\mu t + \sigma W_t))^+$ unconditionally under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_00823.processRunningMin` and
  `Papers.arxiv_2601_00823.brownianDeficit`: pathwise running minimum and deficit
  $(-\min_{0 \le t \le T} (\mu t + \sigma W_t))^+$ of a drifted Brownian motion, together with
  measurability and reflection-symmetry reductions to `ProbabilityTheory.processRunningMax`.
* `Papers.arxiv_2601_00823.borodinSalminen_drifted_max_prob`,
  `Papers.arxiv_2601_00823.borodinSalminen_drifted_max_prob_cdf`, and
  `Papers.arxiv_2601_00823.borodinSalminen_drifted_min_prob`: Borodin–Salminen formulas for the
  running maximum and running minimum tails of unit-volatility drifted Brownian motion, proved via
  Girsanov tilting and the strong Markov reflection principle on `[0, T]`.
* `Papers.arxiv_2601_00823.probReal_brownianDeficit_le`,
  `Papers.arxiv_2601_00823.probReal_brownianDeficit_gt`, and
  `Papers.arxiv_2601_00823.probReal_brownianDeficit_le_of_neg`: exact closed-form CDF and
  tail probability of `brownianDeficit`.

## Source correspondence

* `appendix.tex` (`arXiv:2601.00823v2`):
  * `\label{lem:reflectedrunningmin}` and `\eqref{eq:deficit_dist}`:
    `Papers.arxiv_2601_00823.probReal_brownianDeficit_le`,
    `Papers.arxiv_2601_00823.probReal_brownianDeficit_gt`,
    `Papers.arxiv_2601_00823.probReal_brownianDeficit_le_of_neg`.
  * `\eqref{eq:bs_formula}` (Borodin–Salminen formula 1.2.4):
    `Papers.arxiv_2601_00823.borodinSalminen_drifted_max_prob`,
    `Papers.arxiv_2601_00823.borodinSalminen_drifted_max_prob_cdf`,
    `Papers.arxiv_2601_00823.borodinSalminen_drifted_min_prob`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_00823

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Pathwise running minimum and deficit -/

section Definitions

/-- Pathwise running minimum $m_T(\omega) = \inf_{0 \le t \le T} X_t(\omega)$ of a real process
`X` over `[0, T]`. -/
def processRunningMin {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sInf ((fun t ↦ X t ω) '' Icc 0 T)

/-- Definitional expansion of `processRunningMin`. -/
theorem processRunningMin_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processRunningMin X T ω = sInf ((fun t ↦ X t ω) '' Icc 0 T) := rfl

/-- Duality `processRunningMin X T ω = -processRunningMax (-X) T ω`. -/
theorem processRunningMin_eq_neg_processRunningMax_neg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) :
    processRunningMin X T ω = -processRunningMax (fun t ω' ↦ -X t ω') T ω := by
  rw [processRunningMin_def, processRunningMax_def, ← Real.sInf_neg]
  congr 1
  ext y
  simp only [mem_image, mem_Icc, Set.mem_neg]
  constructor <;> rintro ⟨t, ht, hy⟩ <;> exact ⟨t, ht, by linarith⟩

/-- Borel measurability of `processRunningMin X T` when coordinate evaluations are measurable and
all sample paths are continuous. -/
@[fun_prop]
theorem measurable_processRunningMin {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) (T : ℝ≥0) :
    Measurable (processRunningMin X T) := by
  have heq : processRunningMin X T = fun ω ↦ -processRunningMax (fun t ω' ↦ -X t ω') T ω :=
    funext (processRunningMin_eq_neg_processRunningMax_neg X T)
  rw [heq]
  exact (measurable_processRunningMax (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg) T).neg

/-- Reflected running-minimum deficit
$D_T(\omega) = (-\min_{0 \le t \le T} (\mu t + \sigma W_t))^+$. -/
def brownianDeficit {Ω : Type*} (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  max 0 (-processRunningMin (driftedBrownian μ σ W) T ω)

/-- Definitional expansion of `brownianDeficit`. -/
theorem brownianDeficit_def {Ω : Type*} (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    brownianDeficit μ σ W T ω = max 0 (-processRunningMin (driftedBrownian μ σ W) T ω) := rfl

/-- Pointwise non-negativity `0 ≤ brownianDeficit μ σ W T ω`. -/
theorem brownianDeficit_nonneg {Ω : Type*} (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    0 ≤ brownianDeficit μ σ W T ω :=
  le_max_left _ _

/-- On a continuous sample path vanishing at `0`, `brownianDeficit μ σ W T ω` equals the
running maximum of `driftedBrownian (-μ) σ (-W)` on `[0, T]`. -/
theorem brownianDeficit_eq_processRunningMax_neg {Ω : Type*} {μ σ : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {ω : Ω} (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) :
    brownianDeficit μ σ W T ω =
      processRunningMax (driftedBrownian (-μ) σ (fun s ω' ↦ -W s ω')) T ω := by
  have hneg_proc : (fun t ω' ↦ -driftedBrownian μ σ W t ω') =
      driftedBrownian (-μ) σ (fun s ω' ↦ -W s ω') := by
    ext t ω'
    simp only [driftedBrownian_apply]
    ring
  have hmax_nonneg :
      0 ≤ processRunningMax (driftedBrownian (-μ) σ (fun s ω' ↦ -W s ω')) T ω := by
    have h0' : driftedBrownian (-μ) σ (fun s ω' ↦ -W s ω') 0 ω = 0 := by
      simp [driftedBrownian_apply, h0]
    exact h0' ▸ le_processRunningMax_of_mem_Icc
      (continuous_driftedBrownian (-μ) σ hcont.neg) ⟨le_rfl, T.2⟩
  rw [brownianDeficit_def, processRunningMin_eq_neg_processRunningMax_neg, neg_neg, hneg_proc]
  exact max_eq_right hmax_nonneg

private lemma processRunningMax_const_mul {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hcont : Continuous (Y · ω)) {σ : ℝ} (hσ : 0 ≤ σ) :
    processRunningMax (fun t ω' ↦ σ * Y t ω') T ω = σ * processRunningMax Y T ω := by
  have hcont_mul : Continuous (fun t ↦ (fun s ω' ↦ σ * Y s ω') t ω) := continuous_const.mul hcont
  obtain ⟨t₁, ht₁, heq₁⟩ :=
    exists_mem_Icc_eq_processRunningMax (X := fun t ω' ↦ σ * Y t ω') hcont_mul T
  obtain ⟨t₂, ht₂, heq₂⟩ := exists_mem_Icc_eq_processRunningMax hcont T
  refine le_antisymm ?_ ?_
  · rw [← heq₁]
    exact mul_le_mul_of_nonneg_left (le_processRunningMax_of_mem_Icc hcont ht₁) hσ
  · rw [← heq₂]
    exact le_processRunningMax_of_mem_Icc (X := fun t ω' ↦ σ * Y t ω') hcont_mul ht₂

/-- Scaling reduction: for `0 < σ` and a continuous sample path vanishing at `0`,
`brownianDeficit μ σ W T ω = σ * processRunningMax (driftedBrownian (-μ / σ) 1 (-W)) T ω`. -/
theorem brownianDeficit_eq_mul_processRunningMax {Ω : Type*} {μ σ : ℝ} (hσ : 0 < σ)
    {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω} (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) :
    brownianDeficit μ σ W T ω =
      σ * processRunningMax (driftedBrownian (-μ / σ) 1 (fun s ω' ↦ -W s ω')) T ω := by
  have hscaled : driftedBrownian (-μ) σ (fun s ω' ↦ -W s ω') =
      fun t ω' ↦ σ * driftedBrownian (-μ / σ) 1 (fun s ω' ↦ -W s ω') t ω' := by
    ext t ω'
    simp only [driftedBrownian_apply]
    field_simp [hσ.ne']
  rw [brownianDeficit_eq_processRunningMax_neg hcont h0, hscaled]
  exact processRunningMax_const_mul (continuous_driftedBrownian (-μ / σ) 1 hcont.neg) hσ.le

/-- Borel measurability of `brownianDeficit μ σ W T` when `W` has measurable coordinates and
everywhere-continuous sample paths. -/
@[fun_prop]
theorem measurable_brownianDeficit {Ω : Type*} [MeasurableSpace Ω] (μ σ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hmeas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) :
    Measurable (brownianDeficit μ σ W T) := by
  have heq : brownianDeficit μ σ W T =
      fun ω ↦ max 0 (-processRunningMin (driftedBrownian μ σ W) T ω) := rfl
  rw [heq]
  exact measurable_const.max (measurable_processRunningMin
    (measurable_driftedBrownian μ σ hmeas)
    (fun ω ↦ continuous_driftedBrownian μ σ (hcont ω)) T).neg

end Definitions

/-! ### Path-space law invariance and Gaussian exponential-tilt integral -/

section Helpers

private def driftedPathMap (μ σ : ℝ) (T : ℝ≥0) (γ : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨fun u : unitInterval ↦ μ * (T : ℝ) * (u : ℝ) + σ * γ u, by fun_prop⟩

private lemma continuous_driftedPathMap (μ σ : ℝ) (T : ℝ≥0) :
    Continuous (driftedPathMap μ σ T) := by
  let g₀ : C(unitInterval, ℝ) := ⟨fun u : unitInterval ↦ μ * (T : ℝ) * (u : ℝ), by fun_prop⟩
  have heq : driftedPathMap μ σ T = fun γ ↦ g₀ + σ • γ := by
    ext γ u
    rfl
  rw [heq]
  exact continuous_const.add (continuous_const_smul σ)

private lemma image_driftedBrownian_Icc_eq_range {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hT : 0 < T) {ω : Ω} (hcont : Continuous (W · ω)) (μ σ : ℝ) :
    (fun t ↦ driftedBrownian μ σ W t ω) '' Icc 0 T =
      Set.range (driftedPathMap μ σ T (pathOnIcc T W ω)) := by
  ext y
  simp only [mem_image, mem_Icc, Set.mem_range, driftedPathMap, ContinuousMap.coe_mk]
  constructor
  · rintro ⟨t, ⟨_, htT⟩, rfl⟩
    let u : unitInterval := ⟨(t : ℝ) / (T : ℝ), div_nonneg t.2 T.2,
      (div_le_one (NNReal.coe_pos.mpr hT)).mpr (NNReal.coe_le_coe.mpr htT)⟩
    refine ⟨u, ?_⟩
    rw [pathOnIcc_apply_of_continuous hcont u]
    have hmul : T * (u : ℝ).toNNReal = t := NNReal.eq (by
      change (T : ℝ) * ((u : ℝ).toNNReal : ℝ) = (t : ℝ)
      rw [Real.coe_toNNReal _ u.2.1]; exact mul_div_cancel₀ (t : ℝ) (NNReal.coe_pos.mpr hT).ne')
    rw [hmul, driftedBrownian_apply]
    change μ * (T : ℝ) * ((t : ℝ) / (T : ℝ)) + σ * W t ω = μ * (t : ℝ) + σ * W t ω
    rw [mul_assoc, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hT).ne']
  · rintro ⟨u, rfl⟩
    have hu1 : (u : ℝ).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.2.1]; exact u.2.2
    refine ⟨T * (u : ℝ).toNNReal, ⟨bot_le, by simpa using mul_le_mul_of_nonneg_left hu1 T.2⟩, ?_⟩
    rw [pathOnIcc_apply_of_continuous hcont u, driftedBrownian_apply, NNReal.coe_mul,
      Real.coe_toNNReal _ u.2.1, mul_assoc]

private lemma processRunningMax_drifted_ae_eq_supVal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) :
    processRunningMax (driftedBrownian μ σ W) T =ᵐ[P]
      (fun γ ↦ (driftedPathMap μ σ T γ).supVal) ∘ pathOnIcc T W := by
  filter_upwards [hW.cont] with ω hω
  rw [Function.comp_apply, processRunningMax_def, ContinuousMap.supVal_def,
    image_driftedBrownian_Icc_eq_range hT hω μ σ]

private lemma brownianDeficit_ae_eq_infVal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    brownianDeficit μ σ W T =ᵐ[P]
      (fun γ ↦ max 0 (-(driftedPathMap μ σ T γ).infVal)) ∘ pathOnIcc T W := by
  filter_upwards [hW.cont] with ω hω
  rw [Function.comp_apply, brownianDeficit_def, processRunningMin_def, ContinuousMap.infVal_def,
    image_driftedBrownian_Icc_eq_range hT hω μ σ]

private lemma hasLaw_of_ae_comp_pathOnIcc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {T : ℝ≥0} (hT : 0 < T)
    {F : C(unitInterval, ℝ) → ℝ} (hF : Continuous F)
    {X : Ω → ℝ} (hX : X =ᵐ[P] F ∘ pathOnIcc T W)
    {X₀ : (ℕ → C(unitInterval, ℝ)) → ℝ}
    (hX₀ : X₀ =ᵐ[stdWienerInfinitePi] F ∘ pathOnIcc T gluedWienerProcess) :
    HasLaw X (stdWienerInfinitePi.map X₀) P := by
  have hW_ae := (hW.hasLaw_pathOnIcc hT).aemeasurable
  have hG_ae := (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hT).aemeasurable
  refine (HasLaw.mk (hF.measurable.comp_aemeasurable hW_ae) ?_).congr hX
  rw [← AEMeasurable.map_map_of_aemeasurable hF.measurable.aemeasurable hW_ae,
    hW.map_pathOnIcc_eq isBrownianReal_gluedWienerProcess hT,
    AEMeasurable.map_map_of_aemeasurable hF.measurable.aemeasurable hG_ae,
    Measure.map_congr hX₀.symm]

private lemma setIntegral_exp_sub_gaussianReal (c : ℝ) {T : ℝ≥0} (hT : 0 < T)
    {s : Set ℝ} {a : ℝ} (hs₁ : Ioi a ⊆ s) (hs₂ : s ⊆ Ici a) :
    ∫ x in s, Real.exp (c * x - c ^ 2 * (T : ℝ) / 2) ∂gaussianReal 0 T =
      (1 / 2) * TauCeti.Real.erfc ((a - c * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) := by
  have hsplit : (fun x : ℝ ↦ Real.exp (c * x - c ^ 2 * (T : ℝ) / 2)) =
      fun x : ℝ ↦ Real.exp (-(c ^ 2 * (T : ℝ) / 2)) * Real.exp (c * x) := by
    ext x; rw [← Real.exp_add]; ring_nf
  rw [hsplit, integral_const_mul, setIntegral_exp_mul_gaussianReal, zero_mul, zero_add, zero_add]
  have hexp : Real.exp (-(c ^ 2 * (T : ℝ) / 2)) * Real.exp ((T : ℝ) * c ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -(c ^ 2 * (T : ℝ) / 2) + (T : ℝ) * c ^ 2 / 2 = 0 by ring,
      Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul]
  have := nullSingletonClass_gaussianReal (μ := (T : ℝ) * c) hT.ne'
  have hae : s =ᵐ[gaussianReal ((T : ℝ) * c) T] Ioi a := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [Filter.eventuallyEqSet_iff.mp
      (Ioi_ae_eq_Ici (μ := gaussianReal ((T : ℝ) * c) T) (a := a))] with x hx
    exact ⟨fun h ↦ hx.mpr (hs₂ h), fun h ↦ hs₁ h⟩
  rw [measureReal_congr hae, measureReal_Ioi_gaussianReal ((T : ℝ) * c) hT.ne' a,
    mul_comm (T : ℝ) c]
  ring

end Helpers

/-! ### Borodin–Salminen formula for drifted Brownian running maximum -/

section BorodinSalminen

private lemma measurable_pathOnIcc_comap {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (Y · ω)) (T : ℝ≥0) :
    Measurable[.comap (fun ω t ↦ Y t ω) inferInstance] (pathOnIcc T Y) := by
  let _ : MeasurableSpace Ω := .comap (fun ω t ↦ Y t ω) inferInstance
  rw [ContinuousMap.measurable_iff_eval]
  intro u
  have heq : (fun ω ↦ pathOnIcc T Y ω u) = Y (T * (u : ℝ).toNNReal) :=
    funext fun ω ↦ pathOnIcc_apply_of_continuous (hcont ω) u
  rw [heq]
  exact fun s hs ↦ ⟨_, measurable_pi_apply (T * (u : ℝ).toNNReal) hs, rfl⟩

private lemma ae_levelPassageTime_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsFilteredPreBrownianReal ℱ X Q)
    (hcont : ∀ ω, Continuous (X · ω)) (h0 : ∀ ω, X 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂Q, levelPassageTime X a ω ≠ ⊤ := by
  have := (hX.hasLaw_eval 0).isProbabilityMeasure
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦ (hX.adapted t).mono (ℱ.le t) le_rfl
  have hprob := hX.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) ha
  rw [driftedBrownian_zero_one] at hprob
  have hlt : ∀ᵐ ω ∂Q, levelPassageTime X a ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt (measurable_levelPassageTime hX_meas hcont a)
      measurable_const)).mpr hprob
  exact hlt.mono fun _ h ↦ h.ne

private lemma probReal_eq_setIntegral_tilted {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (α : ℝ) (T : ℝ≥0) (S : Set Ω) :
    P.real S =
      ∫ ω in S, Real.exp (α * (W T ω + α * (T : ℝ)) - α ^ 2 * (T : ℝ) / 2)
        ∂(P.tilted (fun ω ↦ (-α) * W T ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [setIntegral_tilted]
  have hZ : ∫ ω', Real.exp ((-α) * W T ω') ∂P = Real.exp (α ^ 2 * (T : ℝ) / 2) := by
    have hmgf := mgf_gaussianReal (hW.toIsPreBrownianReal.hasLaw_eval T) (-α)
    simpa [mgf] using hmgf.trans (by ring_nf)
  have h1 : ∀ ω,
      (Real.exp ((-α) * W T ω) / ∫ ω', Real.exp ((-α) * W T ω') ∂P) •
        Real.exp (α * (W T ω + α * (T : ℝ)) - α ^ 2 * (T : ℝ) / 2) = 1 := fun ω ↦ by
    rw [hZ, smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add,
      div_eq_one_iff_eq (Real.exp_pos _).ne']
    congr 1
    ring
  simp_rw [h1]
  simp

private lemma map_untopD_levelPassageTime_pathOnIcc_shifted_eq_neg {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFilteredPreBrownianReal ℱ X Q) (hcont : ∀ ω, Continuous (X · ω))
    (h0 : ∀ ω, X 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    let τ := levelPassageTime X a
    let τR : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
    let Y : ℝ≥0 → Ω → ℝ := shiftedBrownian X τ
    Q.map (fun ω ↦ (τR ω, pathOnIcc T Y ω)) = Q.map (fun ω ↦ (τR ω, -pathOnIcc T Y ω)) := by
  intro τ τR Y
  have := (hX.hasLaw_eval 0).isProbabilityMeasure
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦ (hX.adapted t).mono (ℱ.le t) le_rfl
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_levelPassageTime hX.adapted hcont a
  have hτ_fin : ∀ᵐ ω ∂Q, τ ω ≠ ⊤ := ae_levelPassageTime_ne_top hX hcont h0 ha
  have hY_cont : ∀ ω, Continuous (Y · ω) := fun ω ↦ by
    simp_rw [Y, shiftedBrownian_def]
    exact ((hcont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hY_bm : IsBrownianReal Y Q :=
    hX.isBrownianReal_shiftedBrownian (Eventually.of_forall hcont) hτ_st hτ_fin
  have hY_indep : Indep (.comap (fun ω t ↦ Y t ω) inferInstance) hτ_st.measurableSpace Q :=
    hX.indep_shiftedBrownian_stoppedMeasurableSpace hcont hτ_st hτ_fin
  have hτR_stop : Measurable[hτ_st.measurableSpace] τR := hτ_st.measurable.untopD 0
  have hτR_meas : Measurable τR := hτR_stop.mono hτ_st.measurableSpace_le le_rfl
  have hpath_meas : Measurable (pathOnIcc T Y) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro u
    have heq : (fun ω ↦ pathOnIcc T Y ω u) = Y (T * (u : ℝ).toNNReal) :=
      funext fun ω ↦ pathOnIcc_apply_of_continuous (hY_cont ω) u
    rw [heq]
    exact measurable_shiftedBrownian hX_meas hcont hτ_st _
  have h_indep : IndepFun τR (pathOnIcc T Y) Q := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le hY_indep.symm hτR_stop.comap_le
      (measurable_pathOnIcc_comap hY_cont T).comap_le
  have h_indep_neg : IndepFun τR (fun ω ↦ -pathOnIcc T Y ω) Q :=
    h_indep.comp measurable_id measurable_neg
  have hmap_neg : Q.map (fun ω ↦ -pathOnIcc T Y ω) = Q.map (pathOnIcc T Y) := by
    have heq : (fun ω ↦ -pathOnIcc T Y ω) = pathOnIcc T (-Y) := by
      ext ω u
      rw [ContinuousMap.neg_apply, pathOnIcc_apply_of_continuous (hY_cont ω),
        pathOnIcc_apply_of_continuous (hY_cont ω).neg]
      rfl
    rw [heq]
    exact hY_bm.neg.map_pathOnIcc_eq hY_bm hT
  have h1 := h_indep.map_prod_eq_prod_map_map hτR_meas.aemeasurable hpath_meas.aemeasurable
  have h2 :=
    h_indep_neg.map_prod_eq_prod_map_map hτR_meas.aemeasurable hpath_meas.neg.aemeasurable
  rw [h1, ← hmap_neg]
  exact h2.symm

private lemma borodinSalminen_drifted_max_prob_filtered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (α : ℝ) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ processRunningMax (driftedBrownian α 1 W) T ω} =
      (1 / 2) * TauCeti.Real.erfc ((a - α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) +
        (1 / 2) * Real.exp (2 * α * a) *
          TauCeti.Real.erfc ((a + α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases ha.eq_or_lt with rfl | ha_pos
  · have huniv : {ω | (0 : ℝ) ≤ processRunningMax (driftedBrownian α 1 W) T ω} = univ := by
      refine eq_univ_of_forall fun ω ↦ ?_
      have h0' : driftedBrownian α 1 W 0 ω = 0 := by simp [driftedBrownian_apply, h0 ω]
      exact h0' ▸ le_processRunningMax_of_mem_Icc (continuous_driftedBrownian α 1 (hcont ω))
        ⟨le_rfl, T.2⟩
    rw [huniv, zero_sub, zero_add, mul_zero, Real.exp_zero, mul_one, neg_div,
      TauCeti.Real.erfc_neg]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    ring
  let Q : Measure Ω := P.tilted (fun ω ↦ (-α) * W T ω)
  have := isProbabilityMeasure_tilted (hW.toIsPreBrownianReal.integrable_exp_mul_eval (-α) T)
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - (-α) * (min t T : ℝ≥0)
  have hX_filt : IsFilteredPreBrownianReal ℱ X Q := hW.sub_mul_min_tilted_mul_eval (-α) T
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦
    (hcont ω).sub (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hX_0 : ∀ ω, X 0 ω = 0 := fun ω ↦ by simp [X, h0 ω]
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦ (hX_filt.adapted t).mono (ℱ.le t) le_rfl
  have hmax_eq : ∀ ω, processRunningMax (driftedBrownian α 1 W) T ω = processRunningMax X T ω := by
    intro ω
    rw [processRunningMax_def, processRunningMax_def]
    congr 1
    refine image_congr fun t ht ↦ ?_
    simp only [X, min_eq_left ht.2, driftedBrownian_apply]
    ring
  simp_rw [hmax_eq]
  let τ := levelPassageTime X a
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_levelPassageTime hX_filt.adapted hX_cont a
  have hτ_meas : Measurable τ := measurable_levelPassageTime hX_meas hX_cont a
  have hτ_fin : ∀ᵐ ω ∂Q, τ ω ≠ ⊤ := ae_levelPassageTime_ne_top hX_filt hX_cont hX_0 ha_pos
  let f : Ω → ℝ := fun ω ↦ Real.exp (α * X T ω - α ^ 2 * (T : ℝ) / 2)
  have hP_eq_int (S : Set Ω) : P.real S = ∫ ω in S, f ω ∂Q := by
    rw [probReal_eq_setIntegral_tilted hW α T S]
    congr 2; ext ω; simp [f, X, min_self, sub_neg_eq_add]
  have hf_int : Integrable f Q := by
    have heq : f = fun ω ↦ Real.exp (-(α ^ 2 * (T : ℝ) / 2)) * Real.exp (α * X T ω) := by
      ext ω; dsimp only [f]; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (hX_filt.toIsPreBrownianReal.integrable_exp_mul_eval α T).const_mul _
  let A : Set Ω := {ω | a ≤ processRunningMax X T ω}
  let A₁ : Set Ω := {ω | a ≤ X T ω}
  let A₂ : Set Ω := {ω | τ ω ≤ T ∧ X T ω < a}
  have hA_eq : A = A₁ ∪ A₂ := by
    ext ω
    have hdual : a ≤ processRunningMax X T ω ↔ τ ω ≤ T :=
      (levelPassageTime_le_iff_le_processRunningMax (hX_cont ω) T a).symm
    simp only [A, A₁, A₂, mem_ofPred_eq, mem_union, hdual]
    refine ⟨fun hτ ↦ (le_or_gt a (X T ω)).imp id (fun h ↦ ⟨hτ, h⟩), fun h ↦ ?_⟩
    rcases h with h | h
    · exact hdual.mp (h.trans (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨bot_le, le_rfl⟩))
    · exact h.1
  have hdisj : Disjoint A₁ A₂ := disjoint_left.mpr fun _ h₁ h₂ ↦ not_le.mpr h₂.2 h₁
  have hA₂_meas : MeasurableSet A₂ :=
    (measurableSet_le hτ_meas measurable_const).inter
      (measurableSet_lt (hX_meas T) measurable_const)
  have hI₁ : ∫ ω in A₁, f ω ∂Q =
      (1 / 2) * TauCeti.Real.erfc ((a - α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) := by
    have hg_cont : Continuous (fun x : ℝ ↦ Real.exp (α * x - α ^ 2 * (T : ℝ) / 2)) := by fun_prop
    rw [show A₁ = X T ⁻¹' Ici a from rfl,
      ← setIntegral_map measurableSet_Ici hg_cont.aestronglyMeasurable
        (hX_meas T).aemeasurable, (hX_filt.toIsPreBrownianReal.hasLaw_eval T).map_eq]
    exact setIntegral_exp_sub_gaussianReal α hT Ioi_subset_Ici_self Subset.rfl
  let τR : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  let Y : ℝ≥0 → Ω → ℝ := shiftedBrownian X τ
  have hY_cont : ∀ ω, Continuous (Y · ω) := fun ω ↦ by
    simp_rw [Y, shiftedBrownian_def]
    exact ((hX_cont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hτR_meas : Measurable τR := (hτ_st.measurable.untopD 0).mono hτ_st.measurableSpace_le le_rfl
  have hpathY_meas : Measurable (pathOnIcc T Y) := by
    rw [ContinuousMap.measurable_iff_eval]; intro u
    have heq : (fun ω ↦ pathOnIcc T Y ω u) = Y (T * (u : ℝ).toNNReal) :=
      funext fun ω ↦ pathOnIcc_apply_of_continuous (hY_cont ω) u
    rw [heq]; exact measurable_shiftedBrownian hX_meas hX_cont hτ_st _
  have hjoint_eq :=
    map_untopD_levelPassageTime_pathOnIcc_shifted_eq_neg hX_filt hX_cont hX_0 hT ha_pos
  let evalRem : ℝ≥0 × C(unitInterval, ℝ) → ℝ := fun p ↦
    p.2 (projIcc (0 : ℝ) 1 zero_le_one (((T : ℝ) - (p.1 : ℝ)) / (T : ℝ)))
  have hevalRem_cont : Continuous evalRem :=
    continuous_eval.comp (continuous_snd.prodMk ((continuous_projIcc (h := zero_le_one)).comp
      ((continuous_const.sub (NNReal.continuous_coe.comp continuous_fst)).div_const (T : ℝ))))
  have hevalRem_path {ω : Ω} (hτT : τR ω ≤ T) :
      evalRem (τR ω, pathOnIcc T Y ω) = Y (T - τR ω) ω := by
    let r : ℝ := ((T : ℝ) - (τR ω : ℝ)) / (T : ℝ)
    have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτT)) T.2,
        (div_le_one (NNReal.coe_pos.mpr hT)).mpr (sub_le_self _ (τR ω).2)⟩
    let u : unitInterval := projIcc (0 : ℝ) 1 zero_le_one r
    have hmul : T * (u : ℝ).toNNReal = T - τR ω := NNReal.eq (by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ u.2.1,
        congrArg Subtype.val (projIcc_of_mem zero_le_one hr_mem), NNReal.coe_sub hτT]
      exact mul_div_cancel₀ _ (NNReal.coe_pos.mpr hT).ne')
    change pathOnIcc T Y ω u = Y (T - τR ω) ω
    rw [pathOnIcc_apply_of_continuous (hY_cont ω), hmul]
  let Φ : ℝ≥0 × C(unitInterval, ℝ) → ℝ := fun p ↦
    if p.1 ≤ T ∧ evalRem p < 0 then Real.exp (α * (a + evalRem p) - α ^ 2 * (T : ℝ) / 2) else 0
  have hΦ_meas : Measurable Φ :=
    Measurable.ite ((measurableSet_Iic.preimage measurable_fst).inter
      (measurableSet_Iio.preimage hevalRem_cont.measurable)) (by fun_prop) measurable_const
  have hXY_eq {ω : Ω} (hτT : τR ω ≤ T) (hfin : τ ω ≠ ⊤) :
      a + evalRem (τR ω, pathOnIcc T Y ω) = X T ω := by
    have hXτ : X (τR ω) ω = a := (levelPassageTime_spec_of_lt_top (hX_cont ω)
      (by simp [hX_0, ha_pos.le]) (lt_of_le_of_ne le_top hfin)).1
    rw [hevalRem_path hτT]; simp only [Y, shiftedBrownian_def, τR, tsub_add_cancel_of_le hτT, hXτ]
    ring
  have hτ_le_iff {ω : Ω} (hfin : τ ω ≠ ⊤) : τ ω ≤ T ↔ τR ω ≤ T := by
    cases hval : τ ω with
    | top => exact absurd hval hfin
    | coe u => simp only [τR, hval, WithTop.untopD_coe]; exact WithTop.coe_le_coe
  have hA₂_ae : A₂.indicator f =ᵐ[Q] fun ω ↦ Φ (τR ω, pathOnIcc T Y ω) := by
    filter_upwards [hτ_fin] with ω hfin
    by_cases hτT : τ ω ≤ T
    · have hτRT : τR ω ≤ T := (hτ_le_iff hfin).mp hτT
      have hXT := hXY_eq hτRT hfin
      by_cases hlt : X T ω < a
      · have hlt' : evalRem (τR ω, pathOnIcc T Y ω) < 0 := by linarith
        rw [Set.indicator_of_mem (s := A₂) ⟨hτT, hlt⟩]
        simp only [Φ, hτRT, hlt', and_self, ↓reduceIte, hXT, f]
      · have hge' : ¬ evalRem (τR ω, pathOnIcc T Y ω) < 0 := by linarith
        rw [Set.indicator_of_notMem (s := A₂) (fun h ↦ hlt h.2)]; simp [Φ, hge']
    · have hnotR : ¬ τR ω ≤ T := fun h ↦ hτT ((hτ_le_iff hfin).mpr h)
      rw [Set.indicator_of_notMem (s := A₂) (fun h ↦ hτT h.1)]; simp [Φ, hnotR]
  let g₂ : Ω → ℝ := {ω' | a < X T ω'}.indicator
    (fun ω' ↦ Real.exp (2 * α * a) * Real.exp (-α * X T ω' - α ^ 2 * (T : ℝ) / 2))
  have hneg_ae : (fun ω ↦ Φ (τR ω, -pathOnIcc T Y ω)) =ᵐ[Q] g₂ := by
    filter_upwards [hτ_fin] with ω hfin
    have heval_neg : evalRem (τR ω, -pathOnIcc T Y ω) = -evalRem (τR ω, pathOnIcc T Y ω) := rfl
    dsimp only [g₂]
    by_cases hXT_gt : a < X T ω
    · have hτT : τ ω ≤ T := (levelPassageTime_le_iff_le_processRunningMax (hX_cont ω) T a).mpr
        (hXT_gt.le.trans (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨bot_le, le_rfl⟩))
      have hτRT : τR ω ≤ T := (hτ_le_iff hfin).mp hτT
      have hXT := hXY_eq hτRT hfin
      have hcond : τR ω ≤ T ∧ -evalRem (τR ω, pathOnIcc T Y ω) < 0 := ⟨hτRT, by linarith⟩
      rw [Set.indicator_of_mem (s := {ω' | a < X T ω'}) hXT_gt]
      dsimp only [Φ]; rw [heval_neg]; simp only [hcond, and_self, ite_true]
      rw [show α * (a + -evalRem (τR ω, pathOnIcc T Y ω)) - α ^ 2 * (T : ℝ) / 2 =
          2 * α * a + (-α * X T ω - α ^ 2 * (T : ℝ) / 2) by linear_combination -α * hXT,
        Real.exp_add]
    · rw [Set.indicator_of_notMem (s := {ω' | a < X T ω'}) hXT_gt]
      by_cases hτRT : τR ω ≤ T
      · have hXT := hXY_eq hτRT hfin
        have hnot_lt : ¬ evalRem (τR ω, -pathOnIcc T Y ω) < 0 := by rw [heval_neg]; linarith
        simp [Φ, hnot_lt]
      · simp [Φ, hτRT]
  have hI₂ : ∫ ω in A₂, f ω ∂Q =
      (1 / 2) * Real.exp (2 * α * a) *
        TauCeti.Real.erfc ((a + α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) := by
    have hg_cont : Continuous (fun x : ℝ ↦ Real.exp (-α * x - α ^ 2 * (T : ℝ) / 2)) := by fun_prop
    have hmap : ∫ x in Ioi a, Real.exp (-α * x - α ^ 2 * (T : ℝ) / 2) ∂gaussianReal 0 T =
        ∫ ω in X T ⁻¹' Ioi a, Real.exp (-α * X T ω - α ^ 2 * (T : ℝ) / 2) ∂Q := by
      rw [← (hX_filt.toIsPreBrownianReal.hasLaw_eval T).map_eq]
      exact setIntegral_map measurableSet_Ioi hg_cont.aestronglyMeasurable (hX_meas T).aemeasurable
    calc ∫ ω in A₂, f ω ∂Q
        = ∫ ω, A₂.indicator f ω ∂Q := (integral_indicator hA₂_meas).symm
      _ = ∫ ω, Φ (τR ω, pathOnIcc T Y ω) ∂Q := integral_congr_ae hA₂_ae
      _ = ∫ p, Φ p ∂(Q.map (fun ω ↦ (τR ω, pathOnIcc T Y ω))) :=
          (integral_map (hτR_meas.prodMk hpathY_meas).aemeasurable
            hΦ_meas.aestronglyMeasurable).symm
      _ = ∫ p, Φ p ∂(Q.map (fun ω ↦ (τR ω, -pathOnIcc T Y ω))) := by rw [hjoint_eq]
      _ = ∫ ω, Φ (τR ω, -pathOnIcc T Y ω) ∂Q :=
          integral_map (hτR_meas.prodMk hpathY_meas.neg).aemeasurable hΦ_meas.aestronglyMeasurable
      _ = ∫ ω, g₂ ω ∂Q := integral_congr_ae hneg_ae
      _ = Real.exp (2 * α * a) *
            ∫ ω in X T ⁻¹' Ioi a, Real.exp (-α * X T ω - α ^ 2 * (T : ℝ) / 2) ∂Q := by
          simp only [g₂]
          rw [integral_indicator (measurableSet_lt measurable_const (hX_meas T)),
            integral_const_mul]; rfl
      _ = Real.exp (2 * α * a) *
            ∫ x in Ioi a, Real.exp (-α * x - (-α) ^ 2 * (T : ℝ) / 2) ∂gaussianReal 0 T := by
          congr 1; simpa only [neg_sq] using hmap.symm
      _ = (1 / 2) * Real.exp (2 * α * a) *
            TauCeti.Real.erfc ((a + α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) := by
          rw [setIntegral_exp_sub_gaussianReal (-α) hT Subset.rfl Ioi_subset_Ici_self,
            show a - -α * (T : ℝ) = a + α * (T : ℝ) by ring]; ring
  rw [hP_eq_int A, hA_eq, setIntegral_union hdisj hA₂_meas hf_int.integrableOn hf_int.integrableOn,
    hI₁, hI₂]

/-- **Borodin–Salminen formula 1.2.4 (complementary error function form)**: for any Brownian
motion `W`, drift `α`, horizon `T > 0`, and level `a ≥ 0`,
`P.real {ω | a ≤ processRunningMax (driftedBrownian α 1 W) T ω}` equals
`(1 / 2) * erfc ((a - α T) / √(2 T)) + (1 / 2) * exp (2 α a) * erfc ((a + α T) / √(2 T))`. -/
theorem borodinSalminen_drifted_max_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (α : ℝ) {T : ℝ≥0} (hT : 0 < T) {a : ℝ}
    (ha : 0 ≤ a) :
    P.real {ω | a ≤ processRunningMax (driftedBrownian α 1 W) T ω} =
      (1 / 2) * TauCeti.Real.erfc ((a - α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) +
        (1 / 2) * Real.exp (2 * α * a) *
          TauCeti.Real.erfc ((a + α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) := by
  have hlaw := hasLaw_of_ae_comp_pathOnIcc hW hT
    (ContinuousMap.continuous_supVal.comp (continuous_driftedPathMap α 1 T))
    (processRunningMax_drifted_ae_eq_supVal hW α 1 hT)
    (processRunningMax_drifted_ae_eq_supVal isBrownianReal_gluedWienerProcess α 1 hT)
  have hmeas_glued : Measurable (processRunningMax (driftedBrownian α 1 gluedWienerProcess) T) :=
    measurable_processRunningMax (measurable_driftedBrownian α 1 measurable_gluedWienerProcess)
      (fun ω ↦ continuous_driftedBrownian α 1 (continuous_gluedWienerProcess ω)) T
  have heq_prob : P.real {ω | a ≤ processRunningMax (driftedBrownian α 1 W) T ω} =
      stdWienerInfinitePi.real
        {ω | a ≤ processRunningMax (driftedBrownian α 1 gluedWienerProcess) T ω} := by
    rw [hlaw.measureReal_eq measurableSet_Ici, show {x : ℝ | a ≤ x} = Ici a from rfl,
      map_measureReal_apply hmeas_glued measurableSet_Ici]; rfl
  rw [heq_prob]
  exact borodinSalminen_drifted_max_prob_filtered
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
    continuous_gluedWienerProcess gluedWienerProcess_zero α hT ha

/-- **Borodin–Salminen formula 1.2.4 (standard normal CDF form)**: for any Brownian motion `W`,
drift `α`, horizon `T > 0`, and level `a ≥ 0`,
`P.real {ω | a ≤ processRunningMax (driftedBrownian α 1 W) T ω}` equals
`Φ ((α T - a) / √T) + exp (2 α a) * Φ (-(a + α T) / √T)`. -/
theorem borodinSalminen_drifted_max_prob_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (α : ℝ) {T : ℝ≥0} (hT : 0 < T) {a : ℝ}
    (ha : 0 ≤ a) :
    P.real {ω | a ≤ processRunningMax (driftedBrownian α 1 W) T ω} =
      ProbabilityTheory.stdNormalCDF ((α * (T : ℝ) - a) / Real.sqrt (T : ℝ)) +
        Real.exp (2 * α * a) *
          ProbabilityTheory.stdNormalCDF (-(a + α * (T : ℝ)) / Real.sqrt (T : ℝ)) := by
  have herfc (u : ℝ) :
      (1 / 2 : ℝ) * TauCeti.Real.erfc (u / √2) = ProbabilityTheory.stdNormalCDF (-u) := by
    rw [ProbabilityTheory.stdNormalCDF_neg, ProbabilityTheory.stdNormalCDF_eq_erf,
      TauCeti.Real.erfc_def]
    ring
  rw [borodinSalminen_drifted_max_prob hW α hT ha]
  have h1 : (a - α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ)) =
      ((a - α * (T : ℝ)) / Real.sqrt (T : ℝ)) / Real.sqrt 2 := by
    rw [Real.sqrt_mul zero_le_two, div_div, mul_comm (Real.sqrt 2)]
  have h2 : (a + α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ)) =
      ((a + α * (T : ℝ)) / Real.sqrt (T : ℝ)) / Real.sqrt 2 := by
    rw [Real.sqrt_mul zero_le_two, div_div, mul_comm (Real.sqrt 2)]
  rw [h1, h2, herfc, mul_assoc (1 / 2 : ℝ), mul_left_comm (1 / 2 : ℝ) (Real.exp (2 * α * a)),
    herfc,
    show -((a - α * (T : ℝ)) / Real.sqrt (T : ℝ)) = (α * (T : ℝ) - a) / Real.sqrt (T : ℝ) by ring,
    show -((a + α * (T : ℝ)) / Real.sqrt (T : ℝ)) = -(a + α * (T : ℝ)) / Real.sqrt (T : ℝ) by ring]

/-- **Borodin–Salminen formula 1.2.4 (running minimum form)**: for any Brownian motion `W`,
drift `α`, horizon `T > 0`, starting level `x : ℝ`, and target level `y ≤ x`,
`P.real {ω | sInf ((fun s : ℝ≥0 ↦ x + driftedBrownian α 1 W s ω) '' Icc 0 T) ≤ y}` equals
`(1 / 2) * erfc ((x - y + α T) / √(2 T))` plus
`(1 / 2) * exp (2 α (y - x)) * erfc ((x - y - α T) / √(2 T))`. -/
theorem borodinSalminen_drifted_min_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (α : ℝ) {T : ℝ≥0} (hT : 0 < T) {x y : ℝ}
    (hyx : y ≤ x) :
    P.real {ω | sInf ((fun s : ℝ≥0 ↦ x + driftedBrownian α 1 W s ω) '' Icc 0 T) ≤ y} =
      (1 / 2) * TauCeti.Real.erfc ((x - y + α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) +
        (1 / 2) * Real.exp (2 * α * (y - x)) *
          TauCeti.Real.erfc ((x - y - α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ))) := by
  let W' : ℝ≥0 → Ω → ℝ := fun s ω ↦ -W s ω
  have hW' : IsBrownianReal W' P := hW.neg
  have hae : {ω | sInf ((fun s : ℝ≥0 ↦ x + driftedBrownian α 1 W s ω) '' Icc 0 T) ≤ y} =ᵐ[P]
      {ω | x - y ≤ processRunningMax (driftedBrownian (-α) 1 W') T ω} := by
    filter_upwards [hW.cont] with ω hω
    let S : Set ℝ := (fun s : ℝ≥0 ↦ driftedBrownian (-α) 1 W' s ω) '' Icc 0 T
    let S' : Set ℝ := (fun z ↦ x - z) '' S
    have hS_ne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, T.2⟩, rfl⟩⟩
    have hS_bdd : BddAbove S :=
      (isCompact_Icc.image (continuous_driftedBrownian (-α) 1 hω.neg)).bddAbove
    have hS'_eq : (fun s : ℝ≥0 ↦ x + driftedBrownian α 1 W s ω) '' Icc 0 T = S' := by
      ext u
      simp only [S', S, mem_image, driftedBrownian_apply, W']
      exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, by linarith⟩,
        fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, hs, by linarith⟩⟩
    have hS'_bdd : BddBelow S' := by
      obtain ⟨M, hM⟩ := hS_bdd
      exact ⟨x - M, by rintro _ ⟨z, hz, rfl⟩; exact sub_le_sub_left (hM hz) x⟩
    have hinf_eq : sInf S' = x - sSup S := by
      refine le_antisymm ?_ (le_csInf (hS_ne.image _) ?_)
      · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
        exact csSup_le hS_ne fun z hz ↦ le_sub_comm.mp (csInf_le hS'_bdd ⟨z, hz, rfl⟩)
      · rintro _ ⟨z, hz, rfl⟩
        exact sub_le_sub_left (le_csSup hS_bdd hz) x
    change sInf ((fun s : ℝ≥0 ↦ x + driftedBrownian α 1 W s ω) '' Icc 0 T) ≤ y ↔
      x - y ≤ sSup S
    rw [hS'_eq, hinf_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [measureReal_congr hae,
    borodinSalminen_drifted_max_prob hW' (-α) hT (sub_nonneg.mpr hyx),
    show ((x - y) - (-α) * (T : ℝ)) / Real.sqrt (2 * (T : ℝ)) =
      (x - y + α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ)) by ring,
    show 2 * (-α) * (x - y) = 2 * α * (y - x) by ring,
    show ((x - y) + (-α) * (T : ℝ)) / Real.sqrt (2 * (T : ℝ)) =
      (x - y - α * (T : ℝ)) / Real.sqrt (2 * (T : ℝ)) by ring]

end BorodinSalminen

/-! ### Closed-form cumulative distribution of the drifted Brownian deficit -/

section DeficitCDF

private lemma prob_processRunningMax_drifted_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (a : ℝ) :
    P {ω | processRunningMax (driftedBrownian μ 1 W) T ω = a} = 0 := by
  have hlaw := hasLaw_of_ae_comp_pathOnIcc hW hT
    (ContinuousMap.continuous_supVal.comp (continuous_driftedPathMap μ 1 T))
    (processRunningMax_drifted_ae_eq_supVal hW μ 1 hT)
    (processRunningMax_drifted_ae_eq_supVal isBrownianReal_gluedWienerProcess μ 1 hT)
  have hmeas_glued : Measurable (processRunningMax (driftedBrownian μ 1 gluedWienerProcess) T) :=
    measurable_processRunningMax (measurable_driftedBrownian μ 1 measurable_gluedWienerProcess)
      (fun ω ↦ continuous_driftedBrownian μ 1 (continuous_gluedWienerProcess ω)) T
  rw [hlaw.measure_eq (measurableSet_singleton a),
    show {x : ℝ | x = a} = {a} from rfl,
    Measure.map_apply hmeas_glued (measurableSet_singleton a)]
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let θ : ℝ := -μ
  let Q₀ := stdWienerInfinitePi.tilted (fun ω ↦ θ * gluedWienerProcess T ω)
  let X₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    gluedWienerProcess t ω - θ * (min t T : ℝ≥0)
  have hX₀_cont : ∀ ω, Continuous (X₀ · ω) := fun ω ↦ (continuous_gluedWienerProcess ω).sub
    (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hmax_eq : ∀ ω, processRunningMax (driftedBrownian μ 1 gluedWienerProcess) T ω =
      processRunningMax X₀ T ω := fun ω ↦ by
    rw [processRunningMax_def, processRunningMax_def]
    exact congrArg sSup (image_congr fun t ht ↦ by
      simp only [X₀, θ, min_eq_left ht.2, driftedBrownian_apply]; ring)
  have hfold := (hfilt.sub_mul_min_tilted_mul_eval θ T).hasLaw_processRunningMax_foldedNormalMeasure
    hX₀_cont (fun ω ↦ by simp [gluedWienerProcess_zero]) hT
  have hpre : processRunningMax (driftedBrownian μ 1 gluedWienerProcess) T ⁻¹' {a} =
      {ω | processRunningMax X₀ T ω = a} := by ext ω; simp [hmax_eq]
  rw [hpre]
  exact absolutelyContinuous_tilted (hfilt.toIsPreBrownianReal.integrable_exp_mul_eval θ T)
    (by rw [hfold.measure_eq (measurableSet_singleton a)]; exact measure_singleton a)

/-- **Closed-form cumulative distribution of the drifted Brownian deficit**: for any Brownian
motion `W`, drift `μ : ℝ`, volatility `σ > 0`, horizon `T > 0`, and threshold `z ≥ 0`,
`P.real {ω | brownianDeficit μ σ W T ω ≤ z}` equals
`Φ ((z + μ T) / (σ √T)) - exp (-2 μ z / σ^2) * Φ ((μ T - z) / (σ √T))`. -/
theorem probReal_brownianDeficit_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | brownianDeficit μ σ W T ω ≤ z} =
      ProbabilityTheory.stdNormalCDF ((z + μ * (T : ℝ)) / (σ * Real.sqrt (T : ℝ))) -
        Real.exp (-2 * μ * z / σ ^ 2) *
          ProbabilityTheory.stdNormalCDF ((μ * (T : ℝ) - z) / (σ * Real.sqrt (T : ℝ))) := by
  have := (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ -W t ω
  have hW' : IsBrownianReal W' P := hW.neg
  let M : Ω → ℝ := processRunningMax (driftedBrownian (-μ / σ) 1 W') T
  have hne : ∀ᵐ ω ∂P, M ω ≠ z / σ :=
    ae_iff.mpr (by simpa using prob_processRunningMax_drifted_eq_zero hW' (-μ / σ) hT (z / σ))
  have hae_set : {ω | brownianDeficit μ σ W T ω ≤ z} =ᵐ[P] {ω | ¬ z / σ ≤ M ω} := by
    filter_upwards [hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero, hne] with ω hω h0 hne
    rw [brownianDeficit_eq_mul_processRunningMax hσ hω h0, ← le_div_iff₀' hσ]
    exact ⟨fun hle hge ↦ hne (le_antisymm hle hge), fun hnot ↦ le_of_not_ge hnot⟩
  have hlaw_M := hasLaw_of_ae_comp_pathOnIcc hW' hT
    (ContinuousMap.continuous_supVal.comp (continuous_driftedPathMap (-μ / σ) 1 T))
    (processRunningMax_drifted_ae_eq_supVal hW' (-μ / σ) 1 hT)
    (processRunningMax_drifted_ae_eq_supVal isBrownianReal_gluedWienerProcess (-μ / σ) 1 hT)
  have hP_le : P.real {ω | brownianDeficit μ σ W T ω ≤ z} = 1 - P.real {ω | z / σ ≤ M ω} := by
    rw [measureReal_congr hae_set,
      hlaw_M.measureReal_eq (p := fun x ↦ ¬ z / σ ≤ x) measurableSet_Ici.compl,
      hlaw_M.measureReal_eq (p := fun x ↦ z / σ ≤ x) measurableSet_Ici]
    have := hlaw_M.isProbabilityMeasure
    rw [show {x : ℝ | ¬ z / σ ≤ x} = (Ici (z / σ))ᶜ from rfl,
      show {x : ℝ | z / σ ≤ x} = Ici (z / σ) from rfl]
    linarith [measureReal_add_measureReal_compl (μ := stdWienerInfinitePi.map
      (processRunningMax (driftedBrownian (-μ / σ) 1 gluedWienerProcess) T))
      (measurableSet_Ici (a := z / σ)),
      probReal_univ (μ := stdWienerInfinitePi.map
        (processRunningMax (driftedBrownian (-μ / σ) 1 gluedWienerProcess) T))]
  rw [hP_le, borodinSalminen_drifted_max_prob_cdf hW' (-μ / σ) hT (div_nonneg hz hσ.le),
    show ((-μ / σ) * (T : ℝ) - z / σ) / Real.sqrt (T : ℝ) =
      -((z + μ * (T : ℝ)) / (σ * Real.sqrt (T : ℝ))) by field_simp [hσ.ne']; ring,
    show -(z / σ + (-μ / σ) * (T : ℝ)) / Real.sqrt (T : ℝ) =
      (μ * (T : ℝ) - z) / (σ * Real.sqrt (T : ℝ)) by field_simp [hσ.ne']; ring,
    show 2 * (-μ / σ) * (z / σ) = -2 * μ * z / σ ^ 2 by ring,
    ProbabilityTheory.stdNormalCDF_neg]
  ring

/-- **Complementary tail probability of the drifted Brownian deficit**: for `σ > 0`, `T > 0`,
and `z ≥ 0`, `P.real {ω | z < brownianDeficit μ σ W T ω}` equals
`1 - Φ ((z + μ T) / (σ √T)) + exp (-2 μ z / σ^2) * Φ ((μ T - z) / (σ √T))`. -/
theorem probReal_brownianDeficit_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z < brownianDeficit μ σ W T ω} =
      1 - ProbabilityTheory.stdNormalCDF ((z + μ * (T : ℝ)) / (σ * Real.sqrt (T : ℝ))) +
        Real.exp (-2 * μ * z / σ ^ 2) *
          ProbabilityTheory.stdNormalCDF ((μ * (T : ℝ) - z) / (σ * Real.sqrt (T : ℝ))) := by
  have := (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hlaw := hasLaw_of_ae_comp_pathOnIcc hW hT
    (continuous_const.max
      (ContinuousMap.continuous_infVal.comp (continuous_driftedPathMap μ σ T)).neg)
    (brownianDeficit_ae_eq_infVal hW μ σ hT)
    (brownianDeficit_ae_eq_infVal isBrownianReal_gluedWienerProcess μ σ hT)
  have := hlaw.isProbabilityMeasure
  have hsum : P.real {ω | brownianDeficit μ σ W T ω ≤ z} +
      P.real {ω | z < brownianDeficit μ σ W T ω} = 1 := by
    rw [hlaw.measureReal_eq (p := fun x ↦ x ≤ z) measurableSet_Iic,
      hlaw.measureReal_eq (p := fun x ↦ z < x) measurableSet_Ioi,
      show {x : ℝ | x ≤ z} = Iic z from rfl,
      show {x : ℝ | z < x} = (Iic z)ᶜ from by ext x; simp]
    simpa [probReal_univ] using
      measureReal_add_measureReal_compl (μ := stdWienerInfinitePi.map
        (brownianDeficit μ σ gluedWienerProcess T)) (measurableSet_Iic (a := z))
  linarith [probReal_brownianDeficit_le hW μ hσ hT hz]

/-- On negative thresholds `z < 0`, `brownianDeficit μ σ W T` has probability `0` of not
exceeding `z`. -/
theorem probReal_brownianDeficit_le_of_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {z : ℝ} (hz : z < 0) :
    P.real {ω | brownianDeficit μ σ W T ω ≤ z} = 0 := by
  have hempty : {ω | brownianDeficit μ σ W T ω ≤ z} = ∅ :=
    eq_empty_of_forall_notMem fun ω hle ↦ hz.not_ge ((brownianDeficit_nonneg μ σ W T ω).trans hle)
  rw [hempty, measureReal_empty]

end DeficitCDF

end Papers.arxiv_2601_00823
