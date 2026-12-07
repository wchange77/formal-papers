module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.ConformalCalibration

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Finite-Multiplier Fallback Counterexample and Joint Non-Vacuity for `PC-RACP` (Section 4)

This module proves:

1. **Necessity of the extended-real $\beta = +\infty \implies \mathcal{Y}$ conformal fallback**
   (`counterexample_pcRacp_finite_beta_no_fallback`): Even when every standing and local assumption
   of Section 4 holds (strict concavity and unique Lagrangian maximizers under both the true
   conditional law and the fitted Markov model, bounded measurable utilities, strictly positive
   known propensities, and strict action dominance), restricting the calibrated multiplier $\beta^*$
   or $\beta^{\mathrm{full}}(y)$ to finite real numbers $[0, \infty)$ (`literalSplitSet`,
   `literalFullSet`) without a fallback prediction set $\mathcal{Y}$ (`Set.univ`) at $+\infty$
   yields marginal policy-coupled coverage strictly below $1 - \alpha$ ($\le 1/2 < 3/4$) across
   every calibration sample size $m \in \mathbb{N}$ under both `piRA` and `piRAPref`, whereas the
   extended-real sets `pcRacpSet` and `pcRacpFullSet` achieve coverage at least $1 - \alpha$.
2. **Joint non-vacuity of Section 4 standing hypotheses**
   (`exists_pcRacp_standing_hypotheses_nonvacuous`): Exhibits a genuine continuous-outcome model on
   `unitInterval` satisfying all Section 4 hypotheses simultaneously, including almost-sure strict
   dominance at finite calibrated multipliers so both `piRAPref` and canonical `piRA` achieve
   marginal policy-coupled coverage at least $1 - \alpha$ on both `pcRacpFullSet` and `pcRacpSet`.

## Main declarations

* `Papers.arxiv_2607_02206.literalSplitSet`, `Papers.arxiv_2607_02206.literalFullSet`:
  literal finite-real-multiplier prediction-set formulas without an extended-real `⊤` fallback.
* `Papers.arxiv_2607_02206.counterexample_pcRacp_finite_beta_no_fallback`: counterexample to
  finite-real-multiplier `PC-RACP` without the `Set.univ` fallback at `⊤`.
* `Papers.arxiv_2607_02206.exists_pcRacp_standing_hypotheses_nonvacuous`: joint non-vacuity
  witness for all Section 4 standing and strict-dominance hypotheses.

## Source correspondence

* `04_cpset.tex` & `06_appendix.tex`:
  - Eqs. (4.2)–(4.3) (`04_cpset.tex:82-99`), Remark 4.1 Eqs. (4.4)–(4.5)
    (`04_cpset.tex:111-126`), Theorem 4.2 (`04_cpset.tex:131-163`), and
    Appendix B.9 Step 2 (`06_appendix.tex:1062-1100`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set Finset Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology unitInterval ProbabilityTheory

namespace Papers.arxiv_2607_02206

section LiteralFiniteBetaSets

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Literal finite-real-multiplier split prediction set formula evaluated at `β_star : ℝ` without
an extended-real `⊤` fallback to `Set.univ`. -/
@[nolint defsWithUnderscore]
noncomputable def literalSplitSet (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (aHat : 𝒳 → 𝒜) (β_star : ℝ) (x : 𝒳) (a : 𝒜) : Set 𝒴 := by
  classical
  exact if a = aHat x then
    {y : 𝒴 | theta κ_hat u u_max x (gOpt κ_hat u u_max x β_star) ≤ u a y}
  else
    {y : 𝒴 | gamma κ_hat u u_max x (gOpt κ_hat u u_max x β_star) a ≤ u a y}

/-- Literal finite-real-multiplier full prediction set formula evaluated at `β_full : 𝒴 → ℝ` and
`β_0 : ℝ` without an extended-real `⊤` fallback to `Set.univ`. -/
@[nolint defsWithUnderscore]
noncomputable def literalFullSet (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ)
    (u_max : ℝ) (aHat : 𝒳 → 𝒜) (β_full : 𝒴 → ℝ) (β_0 : ℝ) (x : 𝒳) (a : 𝒜) : Set 𝒴 := by
  classical
  exact if a = aHat x then
    {y : 𝒴 | theta κ_hat u u_max x (gOpt κ_hat u u_max x (β_full y)) ≤ u a y}
  else
    {y : 𝒴 | gamma κ_hat u u_max x (gOpt κ_hat u u_max x β_0) a ≤ u a y}

end LiteralFiniteBetaSets

section QuadraticUnitIntervalHelpers

private noncomputable def quadUtil (c d : ℝ) (y : unitInterval) : ℝ :=
  c - d * (1 - (y : ℝ)) ^ 2

private lemma measurable_quadUtil (c d : ℝ) : Measurable (quadUtil c d) :=
  measurable_const.sub
    (measurable_const.mul ((measurable_const.sub measurable_subtype_coe).pow_const 2))

private lemma quadUtil_bounds {c d : ℝ} (hd : 0 ≤ d) (y : unitInterval) :
    c - d ≤ quadUtil c d y ∧ quadUtil c d y ≤ c := by
  have hy₀ : 0 ≤ (y : ℝ) := y.2.1
  have hy₁ : (y : ℝ) ≤ 1 := y.2.2
  have hsq₀ : 0 ≤ (1 - (y : ℝ)) ^ 2 := sq_nonneg _
  have hsq₁ : (1 - (y : ℝ)) ^ 2 ≤ 1 := by nlinarith
  dsimp [quadUtil]
  exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def shiftUpper (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (v : unitInterval) : unitInterval :=
  ⟨1 - r + r * (v : ℝ), ⟨by nlinarith [v.2.1, v.2.2], by nlinarith [v.2.1, v.2.2]⟩⟩

private lemma measurable_shiftUpper (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Measurable (shiftUpper r hr₀ hr₁) :=
  Measurable.subtype_mk (measurable_const.add (measurable_const.mul measurable_subtype_coe))

private lemma quadUtil_comp_shiftUpper (c d r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    quadUtil c d ∘ shiftUpper r hr₀ hr₁ = quadUtil c (d * r ^ 2) := by
  ext v
  simp only [Function.comp_apply, quadUtil, shiftUpper]
  ring

private lemma upperQuantileVal_quadUtil {c d u_max t : ℝ} (hd : 0 < d) (hc : c ≤ u_max)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    upperQuantileVal ((volume : Measure unitInterval).map (quadUtil c d)) u_max (1 - t) =
      c - d * t ^ 2 := by
  let μ : Measure ℝ := (volume : Measure unitInterval).map (quadUtil c d)
  have hmeas := measurable_quadUtil c d
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc (c - d) u_max :=
    (ae_map_iff (p := fun z ↦ z ∈ Set.Icc (c - d) u_max) hmeas.aemeasurable
      measurableSet_Icc).mpr
      (ae_of_all _ fun y ↦ ⟨(quadUtil_bounds hd.le y).1, (quadUtil_bounds hd.le y).2.trans hc⟩)
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    set q := upperQuantileVal μ u_max (1 - t)
    have ht_pos : 0 < t := ht.1
    let δ : ℝ := min (t / 2) ((q - (c - d * t ^ 2)) / (2 * d * t))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    let s : ℝ := t - δ
    have hs₀ : 0 < s := by
      have hle : δ ≤ t / 2 := min_le_left _ _
      dsimp [s]; linarith
    have hst : s < t := by dsimp [s]; linarith
    have hs₁ : s ≤ 1 := hst.le.trans ht.2
    have hq_gt : c - d * s ^ 2 < q := by
      have hδ_le : δ ≤ (q - (c - d * t ^ 2)) / (2 * d * t) := min_le_right _ _
      have hmul : δ * (2 * d * t) ≤ q - (c - d * t ^ 2) :=
        (le_div_iff₀ (by positivity)).mp hδ_le
      have hδ_sq : 0 < d * δ ^ 2 := mul_pos hd (sq_pos_of_pos hδ_pos)
      dsimp [s]
      nlinarith
    let u_pt : unitInterval := ⟨1 - s, ⟨by linarith, by linarith⟩⟩
    have hsub : Set.Iic u_pt ⊆ quadUtil c d ⁻¹' Set.Iio q := fun y hy ↦ by
      have hy_le : (y : ℝ) ≤ 1 - s := Subtype.coe_le_coe.mpr hy
      simp only [Set.mem_preimage, Set.mem_Iio, quadUtil]
      have hsq : s ^ 2 ≤ (1 - (y : ℝ)) ^ 2 := by nlinarith [y.2.2]
      nlinarith
    have hvol : ENNReal.ofReal (1 - s) ≤ μ (Set.Iio q) := by
      rw [Measure.map_apply hmeas measurableSet_Iio]
      calc ENNReal.ofReal (1 - s)
          = (volume : Measure unitInterval) (Set.Iic u_pt) := by simp [u_pt]
        _ ≤ (volume : Measure unitInterval) (quadUtil c d ⁻¹' Set.Iio q) := measure_mono hsub
    have hlt_q : μ (Set.Iio q) ≤ ENNReal.ofReal (1 - t) :=
      measure_lt_upperQuantileVal_le μ hsupp ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hle_real : 1 - s ≤ 1 - t :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith [ht.2])).mp (hvol.trans hlt_q)
    linarith
  · refine le_upperQuantileVal_of_measure_le μ ⟨ht.1.le, ht.2⟩ ?_ ?_
    · have hnonneg : 0 ≤ d * t ^ 2 := mul_nonneg hd.le (sq_nonneg t)
      linarith
    · change ENNReal.ofReal t ≤ μ (Set.Ici (c - d * t ^ 2))
      rw [Measure.map_apply hmeas measurableSet_Ici]
      let u_pt : unitInterval := ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
      have hsub : Set.Ioi u_pt ⊆ quadUtil c d ⁻¹' Set.Ici (c - d * t ^ 2) := fun y hy ↦ by
        have hy_gt : 1 - t < (y : ℝ) := Subtype.coe_lt_coe.mpr hy
        simp only [Set.mem_preimage, Set.mem_Ici, quadUtil]
        have hsq : (1 - (y : ℝ)) ^ 2 ≤ t ^ 2 := by nlinarith [y.2.2]
        nlinarith
      calc ENNReal.ofReal t
          = (volume : Measure unitInterval) (Set.Ioi u_pt) := by simp [u_pt]
        _ ≤ (volume : Measure unitInterval) (quadUtil c d ⁻¹' Set.Ici (c - d * t ^ 2)) :=
              measure_mono hsub

private lemma maximizerSet_eq_singleton_of_quadTheta {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max D : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hD : 0 < D)
    (hθ : ∀ s ∈ Set.Icc (0 : ℝ) 1, theta κ u u_max x s = u_max - D * s ^ 2)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∀ s ∈ maximizerSet κ u u_max x β, s = min 1 (β / (2 * D)) := by
  intro s hs_mem
  obtain ⟨hs, hs_eq⟩ := (mem_maximizerSet_iff κ u u_max x β s).mp hs_mem
  set s₀ := min 1 (β / (2 * D))
  have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hβ (by positivity)), min_le_left _ _⟩
  by_contra hs_ne
  have hlt : theta κ u u_max x s + β * s < theta κ u u_max x s₀ + β * s₀ := by
    rw [hθ s hs, hθ s₀ hs₀]
    rcases le_or_gt β (2 * D) with hβ_le | hβ_gt
    · have hs₀_eq : s₀ = β / (2 * D) := min_eq_right ((div_le_one (by positivity)).mpr hβ_le)
      rw [hs₀_eq] at hs_ne ⊢
      have hsq : 0 < (s - β / (2 * D)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne)
      have hmul : 0 < D * (s - β / (2 * D)) ^ 2 := mul_pos hD hsq
      have hid : (u_max - D * (β / (2 * D)) ^ 2 + β * (β / (2 * D))) -
          (u_max - D * s ^ 2 + β * s) = D * (s - β / (2 * D)) ^ 2 := by
        field_simp [hD.ne']
        ring
      linarith
    · have hs₀_eq : s₀ = 1 := min_eq_left ((one_le_div (by positivity)).mpr hβ_gt.le)
      rw [hs₀_eq] at hs_ne ⊢
      have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs_ne
      have hfactor : (u_max - D * 1 ^ 2 + β * 1) - (u_max - D * s ^ 2 + β * s) =
          (1 - s) * (β - D * (1 + s)) := by ring
      have hpos : 0 < (1 - s) * (β - D * (1 + s)) :=
        mul_pos (sub_pos.mpr hs_lt) (by nlinarith [hs.1, hD])
      linarith
  have hs₀_le : theta κ u u_max x s₀ + β * s₀ ≤ mBeta κ u u_max β x :=
    theta_add_le_mBeta κ hu hmin hmax hs₀
  linarith

private lemma subsingleton_maximizerSet_of_quadTheta {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max D : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hD : 0 < D)
    (hθ : ∀ s ∈ Set.Icc (0 : ℝ) 1, theta κ u u_max x s = u_max - D * s ^ 2)
    {β : ℝ} (hβ : 0 ≤ β) :
    (maximizerSet κ u u_max x β).Subsingleton := fun s₁ h₁ s₂ h₂ ↦
  (maximizerSet_eq_singleton_of_quadTheta κ x hu hmin hmax hD hθ hβ s₁ h₁).trans
    (maximizerSet_eq_singleton_of_quadTheta κ x hu hmin hmax hD hθ hβ s₂ h₂).symm

private lemma gOpt_eq_of_quadTheta {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max D : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hD : 0 < D)
    (hθ : ∀ s ∈ Set.Icc (0 : ℝ) 1, theta κ u u_max x s = u_max - D * s ^ 2)
    {β : ℝ} (hβ : 0 ≤ β) :
    gOpt κ u u_max x β = min 1 (β / (2 * D)) := by
  rw [gOpt_def]
  exact maximizerSet_eq_singleton_of_quadTheta κ x hu hmin hmax hD hθ hβ _
    (tHigh_mem_maximizerSet κ hu hmin hmax)

end QuadraticUnitIntervalHelpers

section CanonicalSampleModel

private abbrev RawCoord : Type := unitInterval × (Fin 2 → unitInterval)

private noncomputable def rawCoordLaw : Measure RawCoord :=
  (volume : Measure unitInterval).prod (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval))

private instance instIsProbabilityMeasureRawCoordLaw : IsProbabilityMeasure rawCoordLaw := by
  dsimp [rawCoordLaw]
  infer_instance

private abbrev SampleSpace (m : ℕ) : Type := Option (Fin m) → RawCoord

private noncomputable def sampleLaw (m : ℕ) : Measure (SampleSpace m) :=
  Measure.pi fun _ : Option (Fin m) ↦ rawCoordLaw

private instance instIsProbabilityMeasureSampleLaw (m : ℕ) :
    IsProbabilityMeasure (sampleLaw m) := by
  dsimp [sampleLaw]
  infer_instance

private lemma sampleLaw_map_eval (m : ℕ) (o : Option (Fin m)) :
    (sampleLaw m).map (Function.eval o) = rawCoordLaw := by
  dsimp [sampleLaw]
  rw [Measure.pi_map_eval]
  simp

private noncomputable def unitPotentialLaw (φ : Fin 2 → unitInterval → unitInterval) :
    Measure (Unit × (Fin 2 → unitInterval)) :=
  (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map
    (fun v ↦ ((), fun a ↦ φ a (v a)))

private lemma isProbabilityMeasure_unitPotentialLaw {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) :
    IsProbabilityMeasure (unitPotentialLaw φ) := by
  dsimp [unitPotentialLaw]
  have hm : Measurable fun v : Fin 2 → unitInterval ↦ ((), fun a ↦ φ a (v a)) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun a ↦ (hφ a).comp (measurable_pi_apply a))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private noncomputable def binaryPropensity (a₁ : Fin 2) (p₁ : ℝ) (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1)
    (_x : Unit) (a : Fin 2) : ℝ≥0 :=
  if a = a₁ then ⟨p₁, hp₀⟩ else ⟨1 - p₁, sub_nonneg.mpr hp₁⟩

private lemma binaryPropensity_sum {a₀ a₁ : Fin 2} (hne : a₁ ≠ a₀) {p₁ : ℝ}
    (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) (x : Unit) :
    ∑ a : Fin 2, binaryPropensity a₁ p₁ hp₀ hp₁ x a = 1 := by
  rw [Fin.sum_univ_two, ← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_one]
  rcases (by fin_cases a₁ <;> simp : a₁ = 0 ∨ a₁ = 1) with rfl | rfl <;>
    rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with rfl | rfl
  · exact absurd rfl hne
  · simp only [binaryPropensity, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
    change p₁ + (1 - p₁) = 1; ring
  · simp only [binaryPropensity, show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte]
    change (1 - p₁) + p₁ = 1; ring
  · exact absurd rfl hne

private lemma binaryPropensity_pos {a₁ : Fin 2} {p₁ : ℝ} (hp₀ : 0 < p₁) (hp₁ : p₁ < 1)
    (x : Unit) (a : Fin 2) :
    0 < binaryPropensity a₁ p₁ hp₀.le hp₁.le x a := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero]
  by_cases h : a = a₁
  · simp only [binaryPropensity, h, ↓reduceIte]
    exact hp₀
  · simp only [binaryPropensity, h, ↓reduceIte]
    exact sub_pos.mpr hp₁

private noncomputable def rawAction (a₀ a₁ : Fin 2) (p₁ : ℝ) (c : RawCoord) : Fin 2 := by
  classical
  exact if (c.1 : ℝ) ≤ p₁ then a₁ else a₀

private lemma measurable_rawAction (a₀ a₁ : Fin 2) (p₁ : ℝ) :
    Measurable (rawAction a₀ a₁ p₁) := by
  classical
  have heq : rawAction a₀ a₁ p₁ = fun c : RawCoord ↦ if (c.1 : ℝ) ≤ p₁ then a₁ else a₀ := rfl
  rw [heq]
  exact Measurable.ite
    (measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const)
    measurable_const measurable_const

private noncomputable def rawCalibObs (φ : Fin 2 → unitInterval → unitInterval)
    (a₀ a₁ : Fin 2) (p₁ : ℝ) (c : RawCoord) : Unit × Fin 2 × unitInterval :=
  let a := rawAction a₀ a₁ p₁ c
  ((), a, φ a (c.2 a))

private lemma measurable_rawCalibObs {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) (a₀ a₁ : Fin 2) (p₁ : ℝ) :
    Measurable (rawCalibObs φ a₀ a₁ p₁) := by
  have ha := measurable_rawAction a₀ a₁ p₁
  refine measurable_const.prodMk (ha.prodMk ?_)
  intro s hs
  have hpre : (fun c : RawCoord ↦ φ (rawAction a₀ a₁ p₁ c) (c.2 (rawAction a₀ a₁ p₁ c))) ⁻¹' s =
      ⋃ a : Fin 2, (rawAction a₀ a₁ p₁ ⁻¹' {a}) ∩
        ((fun c : RawCoord ↦ φ a (c.2 a)) ⁻¹' s) := by
    ext c; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    (ha (measurableSet_singleton a)).inter
      (((hφ a).comp ((measurable_pi_apply a).comp measurable_snd)) hs)

private lemma hasLaw_rawCalibObs {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) {a₀ a₁ : Fin 2} (hne : a₁ ≠ a₀)
    {p₁ : ℝ} (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) :
    HasLaw (rawCalibObs φ a₀ a₁ p₁)
      (loggedObsLaw (unitPotentialLaw φ) (binaryPropensity a₁ p₁ hp₀ hp₁)) rawCoordLaw := by
  refine hasLaw_loggedObsLaw_of_behaviorPolicy (P := rawCoordLaw)
    (P_XY := unitPotentialLaw φ) (π_b := binaryPropensity a₁ p₁ hp₀ hp₁)
    (X := fun _ : RawCoord ↦ ()) (A := rawAction a₀ a₁ p₁)
    (Y := fun c a ↦ φ a (c.2 a))
    measurable_const (measurable_rawAction a₀ a₁ p₁)
    (fun a ↦ (hφ a).comp ((measurable_pi_apply a).comp measurable_snd)) ?_
  intro a E hE
  let g : (Fin 2 → unitInterval) → Unit × (Fin 2 → unitInterval) :=
    fun v ↦ ((), fun a' ↦ φ a' (v a'))
  have hg : Measurable g :=
    measurable_const.prodMk
      (measurable_pi_iff.mpr fun a' ↦ (hφ a').comp (measurable_pi_apply a'))
  let S_a : Set unitInterval := {u : unitInterval | (if (u : ℝ) ≤ p₁ then a₁ else a₀) = a}
  have hprod_eq :
      ((fun c : RawCoord ↦ ((), fun a' ↦ φ a' (c.2 a'))) ⁻¹' E ∩
        {c : RawCoord | rawAction a₀ a₁ p₁ c = a}) = S_a ×ˢ (g ⁻¹' E) := by
    ext ⟨u, v⟩
    simp [S_a, g, rawAction, and_comm]
  rw [hprod_eq]
  dsimp [rawCoordLaw]
  rw [Measure.prod_prod]
  have hP_XY : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)) (g ⁻¹' E) =
      unitPotentialLaw φ E := by
    rw [unitPotentialLaw, Measure.map_apply hg hE]
  have hlint : ∫⁻ xy in E, (binaryPropensity a₁ p₁ hp₀ hp₁ xy.1 a : ℝ≥0∞) ∂unitPotentialLaw φ =
      (binaryPropensity a₁ p₁ hp₀ hp₁ () a : ℝ≥0∞) * unitPotentialLaw φ E := by
    have hconst : (fun xy : Unit × (Fin 2 → unitInterval) ↦
        (binaryPropensity a₁ p₁ hp₀ hp₁ xy.1 a : ℝ≥0∞)) =
        fun _ ↦ (binaryPropensity a₁ p₁ hp₀ hp₁ () a : ℝ≥0∞) := by
      ext ⟨⟨⟩, _⟩; rfl
    rw [hconst, setLIntegral_const]
  rw [hP_XY, hlint]
  congr 1
  let u_p : unitInterval := ⟨p₁, ⟨hp₀, hp₁⟩⟩
  have ha_cases : a = a₁ ∨ a = a₀ := by
    fin_cases a₁ <;> fin_cases a₀ <;> fin_cases a <;> simp at hne ⊢
  rcases ha_cases with rfl | rfl
  · have hS : S_a = Set.Iic u_p := by
      ext u
      simp only [S_a, Set.mem_ofPred_eq, Set.mem_Iic, ← Subtype.coe_le_coe, u_p]
      by_cases h : (u : ℝ) ≤ p₁ <;> simp [h, hne.symm]
    rw [hS, unitInterval.volume_Iic]
    simp only [binaryPropensity, ↓reduceIte, u_p, ENNReal.ofReal_eq_coe_nnreal hp₀]
    rfl
  · have hS : S_a = Set.Ioi u_p := by
      ext u
      simp only [S_a, Set.mem_ofPred_eq, Set.mem_Ioi, ← Subtype.coe_lt_coe, u_p]
      by_cases h : (u : ℝ) ≤ p₁
      · simp [h, hne]
      · simp [h, not_le.mp h]
    rw [hS, unitInterval.volume_Ioi]
    simp only [binaryPropensity, hne.symm, ↓reduceIte, u_p,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp₁)]
    rfl

private lemma hasLaw_sampleCalib {m : ℕ} {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) {a₀ a₁ : Fin 2} (hne : a₁ ≠ a₀)
    {p₁ : ℝ} (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) (i : Fin m) :
    HasLaw (fun ω : SampleSpace m ↦ rawCalibObs φ a₀ a₁ p₁ (ω (some i)))
      (loggedObsLaw (unitPotentialLaw φ) (binaryPropensity a₁ p₁ hp₀ hp₁)) (sampleLaw m) := by
  have hm_obs := measurable_rawCalibObs hφ a₀ a₁ p₁
  have hm_eval : Measurable (Function.eval (some i) : SampleSpace m → RawCoord) :=
    measurable_pi_apply (some i)
  refine ⟨(hm_obs.comp hm_eval).aemeasurable, ?_⟩
  change ((sampleLaw m).map (rawCalibObs φ a₀ a₁ p₁ ∘ Function.eval (some i))) = _
  rw [← Measure.map_map hm_obs hm_eval, sampleLaw_map_eval m (some i)]
  exact (hasLaw_rawCalibObs hφ hne hp₀ hp₁).map_eq

private lemma hasLaw_sampleTest (m : ℕ) {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) :
    HasLaw (fun ω : SampleSpace m ↦ ((), fun a ↦ φ a ((ω none).2 a)))
      (unitPotentialLaw φ) (sampleLaw m) := by
  let g : (Fin 2 → unitInterval) → Unit × (Fin 2 → unitInterval) :=
    fun v ↦ ((), fun a ↦ φ a (v a))
  have hg : Measurable g :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun a ↦ (hφ a).comp (measurable_pi_apply a))
  have hm_eval : Measurable (Function.eval (none : Option (Fin m)) : SampleSpace m → RawCoord) :=
    measurable_pi_apply none
  refine ⟨(hg.comp (measurable_snd.comp hm_eval)).aemeasurable, ?_⟩
  change (sampleLaw m).map (g ∘ Prod.snd ∘ Function.eval none) = unitPotentialLaw φ
  rw [← Measure.map_map hg (measurable_snd.comp hm_eval),
    ← Measure.map_map measurable_snd hm_eval,
    sampleLaw_map_eval m none]
  dsimp [rawCoordLaw, unitPotentialLaw]
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma iIndepFun_sampleCalibAndTest (m : ℕ) {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) (a₀ a₁ : Fin 2) (p₁ : ℝ) :
    iIndepFun
      (calibAndTestFamily
        (fun i (ω : SampleSpace m) ↦ rawCalibObs φ a₀ a₁ p₁ (ω (some i)))
        (fun _ ↦ ())
        (fun ω a ↦ φ a ((ω none).2 a)))
      (sampleLaw m) := by
  let F : (o : Option (Fin m)) → RawCoord → CalibOrTestSpace Unit (Fin 2) unitInterval o
    | none => fun c ↦ ((), fun a ↦ φ a (c.2 a))
    | some _ => rawCalibObs φ a₀ a₁ p₁
  have hF : ∀ o, Measurable (F o) := fun o ↦ by
    cases o with
    | none =>
        exact measurable_const.prodMk
          (measurable_pi_iff.mpr fun a ↦
            (hφ a).comp ((measurable_pi_apply a).comp measurable_snd))
    | some _ => exact measurable_rawCalibObs hφ a₀ a₁ p₁
  have heq : calibAndTestFamily
      (fun i (ω : SampleSpace m) ↦ rawCalibObs φ a₀ a₁ p₁ (ω (some i)))
      (fun _ ↦ ()) (fun ω a ↦ φ a ((ω none).2 a)) = fun o ω ↦ F o (ω o) := by
    ext o ω
    cases o <;> rfl
  rw [heq]
  exact iIndepFun_pi fun o ↦ (hF o).aemeasurable

private lemma condUtilDist_condDistrib_sampleTest (m : ℕ)
    {φ : Fin 2 → unitInterval → unitInterval} (hφ : ∀ a, Measurable (φ a))
    {u : Fin 2 → unitInterval → ℝ} (hu : ∀ a, Measurable (u a)) (x : Unit) (a : Fin 2) :
    condUtilDist
      (condDistrib (fun ω : SampleSpace m ↦ fun a' ↦ φ a' ((ω none).2 a'))
        (fun _ : SampleSpace m ↦ ()) (sampleLaw m))
      u x a = ((volume : Measure unitInterval).map (φ a)).map (u a) := by
  cases x
  let X_test : SampleSpace m → Unit := fun _ ↦ ()
  let Y_test : SampleSpace m → Fin 2 → unitInterval := fun ω a' ↦ φ a' ((ω none).2 a')
  have hY_meas : Measurable Y_test :=
    measurable_pi_iff.mpr fun a' ↦
      (hφ a').comp ((measurable_pi_apply a').comp (measurable_snd.comp (measurable_pi_apply none)))
  have hX_map : (sampleLaw m).map X_test = Measure.dirac () := by
    ext s hs
    rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' () hs]
    by_cases h : () ∈ s <;> simp [h]
  have hcomp := (compProd_map_condDistrib (μ := sampleLaw m)
    (X := X_test) (Y := Y_test) measurable_const.aemeasurable hY_meas.aemeasurable).symm
  rw [hX_map, (hasLaw_sampleTest m hφ).map_eq] at hcomp
  let h_vec : (Fin 2 → unitInterval) → (Fin 2 → unitInterval) := fun v a' ↦ φ a' (v a')
  have hh_vec : Measurable h_vec :=
    measurable_pi_iff.mpr fun a' ↦ (hφ a').comp (measurable_pi_apply a')
  have hcond_eq : condDistrib Y_test X_test (sampleLaw m) () =
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map h_vec := by
    ext B hB
    have hlhs : ((Measure.dirac ()) ⊗ₘ condDistrib Y_test X_test (sampleLaw m))
        (Set.univ ×ˢ B) = condDistrib Y_test X_test (sampleLaw m) () B := by
      rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ,
        lintegral_dirac]
    have hrhs : unitPotentialLaw φ (Set.univ ×ˢ B) =
        ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map h_vec) B := by
      dsimp [unitPotentialLaw]
      have hg : Measurable fun v : Fin 2 → unitInterval ↦ ((), h_vec v) :=
        measurable_const.prodMk hh_vec
      rw [Measure.map_apply hg (MeasurableSet.univ.prod hB), Measure.map_apply hh_vec hB]
      congr 1
      ext v
      simp
    rw [← hlhs, ← hcomp, hrhs]
  have hu_eval : Measurable fun y : Fin 2 → unitInterval ↦ u a (y a) :=
    (hu a).comp (measurable_pi_apply a)
  rw [condUtilDist_def, hcond_eq, Measure.map_map hu_eval hh_vec]
  have hproj : ((fun y : Fin 2 → unitInterval ↦ u a (y a)) ∘ h_vec) =
      (u a ∘ φ a) ∘ Function.eval a := rfl
  rw [hproj, ← Measure.map_map ((hu a).comp (hφ a)) (measurable_pi_apply a),
    Measure.pi_map_eval]
  simp [Measure.map_map (hu a) (hφ a)]

end CanonicalSampleModel

section Counterexample1FiniteBetaFallback

private noncomputable def uFallback : Fin 2 → unitInterval → ℝ
  | 0 => quadUtil (-1 / 2) 1
  | 1 => quadUtil 1 1

private lemma measurable_uFallback (a : Fin 2) : Measurable (uFallback a) := by
  fin_cases a <;> exact measurable_quadUtil _ _

private lemma uFallback_min (a : Fin 2) (y : unitInterval) :
    (-3 / 2 : ℝ) ≤ uFallback a y := by
  fin_cases a
  · have h := (quadUtil_bounds (c := -1 / 2) (d := 1) zero_le_one y).1
    dsimp [uFallback]; linarith
  · have h := (quadUtil_bounds (c := 1) (d := 1) zero_le_one y).1
    dsimp [uFallback]; linarith

private lemma uFallback_max (a : Fin 2) (y : unitInterval) :
    uFallback a y ≤ (1 : ℝ) := by
  fin_cases a
  · have h := (quadUtil_bounds (c := -1 / 2) (d := 1) zero_le_one y).2
    dsimp [uFallback]; linarith
  · exact (quadUtil_bounds (c := 1) (d := 1) zero_le_one y).2

private lemma uFallback_zero_le (y : unitInterval) : uFallback 0 y ≤ -1 / 2 :=
  (quadUtil_bounds (c := -1 / 2) (d := 1) zero_le_one y).2

private noncomputable def pHatFallback : Fin 2 → Kernel Unit unitInterval := fun _ ↦
  Kernel.const Unit
    ((volume : Measure unitInterval).map (shiftUpper (1 / 2) (by norm_num) (by norm_num)))

private instance instIsMarkovKernelPHatFallback (a : Fin 2) :
    IsMarkovKernel (pHatFallback a) := by
  dsimp [pHatFallback]
  have hm := measurable_shiftUpper (1 / 2) (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure
      ((volume : Measure unitInterval).map (shiftUpper (1 / 2) (by norm_num) (by norm_num))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  infer_instance

private lemma gamma_hatFallback_zero {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : Unit) :
    gamma (liftActionOutcomeKernel pHatFallback) uFallback 1 x t 0 =
      -1 / 2 - (1 / 4) * t ^ 2 := by
  rw [gamma_liftActionOutcomeKernel pHatFallback measurable_uFallback 1 x t 0]
  dsimp [pHatFallback, uFallback]
  have hm := measurable_shiftUpper (1 / 2) (by norm_num) (by norm_num)
  rw [Measure.map_map (measurable_quadUtil (-1 / 2) 1) hm,
    quadUtil_comp_shiftUpper (-1 / 2) 1 (1 / 2)]
  have hq := upperQuantileVal_quadUtil (c := -1 / 2) (d := 1 * (1 / 2) ^ 2) (u_max := 1)
    (by norm_num) (by norm_num) ht
  linarith

private lemma gamma_hatFallback_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Unit) :
    gamma (liftActionOutcomeKernel pHatFallback) uFallback 1 x t 1 =
      1 - (1 / 4) * t ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [gamma_liftActionOutcomeKernel pHatFallback measurable_uFallback 1 x 0 1]
    simp
  · rw [gamma_liftActionOutcomeKernel pHatFallback measurable_uFallback 1 x t 1]
    dsimp [pHatFallback, uFallback]
    have hm := measurable_shiftUpper (1 / 2) (by norm_num) (by norm_num)
    rw [Measure.map_map (measurable_quadUtil 1 1) hm,
      quadUtil_comp_shiftUpper 1 1 (1 / 2)]
    have hq := upperQuantileVal_quadUtil (c := 1) (d := 1 * (1 / 2) ^ 2) (u_max := 1)
      (by norm_num) le_rfl ⟨ht_pos, ht.2⟩
    linarith

private lemma theta_hatFallback {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Unit) :
    theta (liftActionOutcomeKernel pHatFallback) uFallback 1 x t =
      1 - (1 / 4) * t ^ 2 := by
  let κ_hat := liftActionOutcomeKernel pHatFallback
  refine le_antisymm ?_ ?_
  · rw [theta_def, Finset.sup'_le_iff]
    intro a _
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [gamma_def, sub_zero, upperQuantileVal_one]; norm_num
      · rw [gamma_hatFallback_zero ⟨ht_pos, ht.2⟩ x]
        nlinarith [ht.2]
    · rw [gamma_hatFallback_one ht x]
  · calc 1 - (1 / 4) * t ^ 2
        = gamma κ_hat uFallback 1 x t 1 := (gamma_hatFallback_one ht x).symm
      _ ≤ theta κ_hat uFallback 1 x t := gamma_le_theta κ_hat uFallback 1 x t 1

private lemma theta_trueFallback (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Unit) :
    theta (condDistrib (fun ω : SampleSpace m ↦ fun a' ↦ (ω none).2 a')
      (fun _ : SampleSpace m ↦ ()) (sampleLaw m)) uFallback 1 x t = 1 - 1 * t ^ 2 := by
  let κ := condDistrib (fun ω : SampleSpace m ↦ fun a' ↦ (ω none).2 a')
    (fun _ : SampleSpace m ↦ ()) (sampleLaw m)
  have hcond := condUtilDist_condDistrib_sampleTest m (φ := fun _ ↦ id)
    (fun _ ↦ measurable_id) measurable_uFallback x
  dsimp only [id] at hcond
  have hγ1 : gamma κ uFallback 1 x t 1 = 1 - 1 * t ^ 2 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [gamma_def, sub_zero, upperQuantileVal_one]; ring
    · rw [gamma_def, hcond 1, Measure.map_id]
      exact upperQuantileVal_quadUtil zero_lt_one le_rfl ⟨ht_pos, ht.2⟩
  refine le_antisymm ?_ (hγ1 ▸ gamma_le_theta κ uFallback 1 x t 1)
  rw [theta_def, Finset.sup'_le_iff]
  intro a _
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [gamma_def, sub_zero, upperQuantileVal_one]; linarith
    · rw [gamma_def, hcond 0, Measure.map_id]
      dsimp [uFallback]
      rw [upperQuantileVal_quadUtil zero_lt_one (by norm_num) ⟨ht_pos, ht.2⟩]
      nlinarith [ht.2]
  · exact hγ1.le

private lemma learnedPolicy_hatFallback {n_learn : ℕ} (hn : 0 < n_learn)
    (X_learn : Fin n_learn → Unit) (x : Unit) :
    learnedPolicy (liftActionOutcomeKernel pHatFallback) uFallback 1
      (learnedBeta (liftActionOutcomeKernel pHatFallback) uFallback 1 (1 / 4) X_learn) x = 1 := by
  let κ_hat := liftActionOutcomeKernel pHatFallback
  set β_hat := learnedBeta κ_hat uFallback 1 (1 / 4) X_learn
  have hemp := learnedBeta_attains κ_hat measurable_uFallback uFallback_min uFallback_max
    (by norm_num : (0 : ℝ) < 1 / 4) hn X_learn
  have hconst_sum : empiricalMeanCoverage κ_hat uFallback 1 X_learn β_hat =
      gOpt κ_hat uFallback 1 () β_hat := by
    rw [empiricalMeanCoverage_def]
    have h_eq : ∀ i : Fin n_learn, X_learn i = () := fun _ ↦ rfl
    simp_rw [h_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n_learn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  have ht_ge : (3 / 4 : ℝ) ≤ gOpt κ_hat uFallback 1 x β_hat := by
    cases x; linarith
  have ht_mem : gOpt κ_hat uFallback 1 x β_hat ∈ Set.Icc (0 : ℝ) 1 := by
    rw [gOpt_def]; exact tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min uFallback_max
  have ht_pos : 0 < gOpt κ_hat uFallback 1 x β_hat := by linarith
  rw [learnedPolicy_def, learnedCoverage_def, optAction_def]
  refine finiteArgmax_eq_of_strict_max fun a ha ↦ ?_
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · rw [gamma_hatFallback_zero ⟨ht_pos, ht_mem.2⟩ x, gamma_hatFallback_one ht_mem x]
    nlinarith [ht_mem.2]
  · exact absurd rfl ha

private lemma half_le_of_theta_hatFallback_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {y : unitInterval}
    (hy : theta (liftActionOutcomeKernel pHatFallback) uFallback 1 () t ≤ uFallback 1 y) :
    (⟨1 / 2, by norm_num⟩ : unitInterval) ≤ y := by
  rw [theta_hatFallback ht ()] at hy
  dsimp [uFallback, quadUtil] at hy
  have hge : (3 / 4 : ℝ) ≤ 1 - (1 - (y : ℝ)) ^ 2 := by nlinarith [ht.1, ht.2]
  rw [← Subtype.coe_le_coe]
  change (1 / 2 : ℝ) ≤ (y : ℝ)
  by_contra hlt
  push Not at hlt
  nlinarith

/-- **Counterexample to finite-real-multiplier `PC-RACP` without the `⊤ ↦ Set.univ` fallback**:
There exists an instance satisfying every standing and local hypothesis of Section 4 (for all
sample sizes `0 < n_learn` and `m : ℕ`, including strict concavity / unique Lagrangian maximizers
under both the true conditional distribution and the fitted Markov model, bounded measurable
utilities, and strictly positive propensities) such that for **every** real-valued split multiplier
rule `β_star : Ω → ℝ` and **every** real-valued full multiplier family `β_full : Ω → 𝒴 → ℝ` with
`β_0 : Ω → ℝ`, both `literalSplitSet` and `literalFullSet` suffer marginal policy-coupled coverage
`< ENNReal.ofReal (1 - α)` under both `piRA` and `piRAPref`, whereas the extended-real sets
`pcRacpSet` and `pcRacpFullSet` achieve marginal coverage `≥ ENNReal.ofReal (1 - α)`. -/
theorem counterexample_pcRacp_finite_beta_no_fallback {n_learn : ℕ} (hn : 0 < n_learn) (m : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (P_XY : Measure (Unit × (Fin 2 → unitInterval))) (_ : IsProbabilityMeasure P_XY)
      (P_hat : Fin 2 → Kernel Unit unitInterval) (_ : ∀ a, IsMarkovKernel (P_hat a))
      (u : Fin 2 → unitInterval → ℝ) (u_min u_max α : ℝ)
      (π_b : Unit → Fin 2 → ℝ≥0)
      (X_learn : Fin n_learn → Ω → Unit)
      (Z_cal : Fin m → Ω → Unit × Fin 2 × unitInterval)
      (X_test : Ω → Unit) (Y_test : Ω → Fin 2 → unitInterval),
      let κ_hat := liftActionOutcomeKernel P_hat
      let β_hat : Ω → ℝ := fun ω ↦ learnedBeta κ_hat u u_max α (fun j ↦ X_learn j ω)
      let aHat : Ω → Unit → Fin 2 := fun ω x ↦ learnedPolicy κ_hat u u_max (β_hat ω) x
      (∀ a, Measurable (u a)) ∧
      (∀ a y, u_min ≤ u a y) ∧ (∀ a y, u a y ≤ u_max) ∧
      0 < α ∧ α < 1 ∧
      (∀ a, Measurable fun x ↦ π_b x a) ∧
      (∀ x, ∑ a : Fin 2, π_b x a = 1) ∧ (∀ x a, 0 < π_b x a) ∧
      (∀ j, Measurable (X_learn j)) ∧ (∀ i, Measurable (Z_cal i)) ∧
      Measurable X_test ∧ (∀ a, Measurable fun ω ↦ Y_test ω a) ∧
      IndepFun (fun ω j ↦ X_learn j ω) (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) P ∧
      iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P ∧
      (∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P) ∧
      HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P ∧
      (∀ x, ∀ β : ℝ, 0 ≤ β →
        (maximizerSet (condDistrib Y_test X_test P) u u_max x β).Subsingleton) ∧
      (∀ x, ∀ β : ℝ, 0 ≤ β → (maximizerSet κ_hat u u_max x β).Subsingleton) ∧
      (∀ (β_star : Ω → ℝ),
        P {ω | let C := literalSplitSet κ_hat u u_max (aHat ω) (β_star ω)
               let a_sel := piRA u u_max C (X_test ω)
               Y_test ω a_sel ∈ C (X_test ω) a_sel} < ENNReal.ofReal (1 - α) ∧
        P {ω | let C := literalSplitSet κ_hat u u_max (aHat ω) (β_star ω)
               let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
               Y_test ω a_sel ∈ C (X_test ω) a_sel} < ENNReal.ofReal (1 - α)) ∧
      (∀ (β_full : Ω → unitInterval → ℝ) (β_0 : Ω → ℝ),
        P {ω | let C := literalFullSet κ_hat u u_max (aHat ω) (β_full ω) (β_0 ω)
               let a_sel := piRA u u_max C (X_test ω)
               Y_test ω a_sel ∈ C (X_test ω) a_sel} < ENNReal.ofReal (1 - α) ∧
        P {ω | let C := literalFullSet κ_hat u u_max (aHat ω) (β_full ω) (β_0 ω)
               let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
               Y_test ω a_sel ∈ C (X_test ω) a_sel} < ENNReal.ofReal (1 - α)) ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpFullSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} := by
  let φ_id : Fin 2 → unitInterval → unitInterval := fun _ ↦ id
  have hφ_id : ∀ a, Measurable (φ_id a) := fun _ ↦ measurable_id
  let P_XY := unitPotentialLaw φ_id
  have hP_XY_prob : IsProbabilityMeasure P_XY := isProbabilityMeasure_unitPotentialLaw hφ_id
  let π_b := binaryPropensity (1 : Fin 2) (1 / 2) (by norm_num) (by norm_num)
  let X_learn : Fin n_learn → SampleSpace m → Unit := fun _ _ ↦ ()
  let Z_cal : Fin m → SampleSpace m → Unit × Fin 2 × unitInterval :=
    fun i ω ↦ rawCalibObs φ_id 0 1 (1 / 2) (ω (some i))
  let X_test : SampleSpace m → Unit := fun _ ↦ ()
  let Y_test : SampleSpace m → Fin 2 → unitInterval := fun ω a ↦ (ω none).2 a
  refine ⟨SampleSpace m, inferInstance, sampleLaw m, inferInstance,
    P_XY, hP_XY_prob, pHatFallback, inferInstance, uFallback, -3 / 2, 1, 1 / 4, π_b,
    X_learn, Z_cal, X_test, Y_test, ?_⟩
  let κ_hat := liftActionOutcomeKernel pHatFallback
  have hZ_meas : ∀ i, Measurable (Z_cal i) := fun i ↦
    (measurable_rawCalibObs hφ_id 0 1 (1 / 2)).comp (measurable_pi_apply (some i))
  have hY_meas : ∀ a, Measurable fun ω ↦ Y_test ω a := fun a ↦
    (measurable_pi_apply a).comp (measurable_snd.comp (measurable_pi_apply none))
  have hindep_learn : IndepFun (fun ω j ↦ X_learn j ω)
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) (sampleLaw m) :=
    indepFun_const_left (fun _ : Fin n_learn ↦ ()) _
  have hindep_cal := iIndepFun_sampleCalibAndTest m hφ_id 0 1 (1 / 2)
  have hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) (sampleLaw m) :=
    fun i ↦ hasLaw_sampleCalib hφ_id (by decide) (by norm_num) (by norm_num) i
  have htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY (sampleLaw m) :=
    hasLaw_sampleTest m hφ_id
  have huniq_true : ∀ x, ∀ β : ℝ, 0 ≤ β →
      (maximizerSet (condDistrib Y_test X_test (sampleLaw m)) uFallback 1 x β).Subsingleton :=
    fun x _ hβ ↦ subsingleton_maximizerSet_of_quadTheta
      (condDistrib Y_test X_test (sampleLaw m)) x measurable_uFallback uFallback_min uFallback_max
      zero_lt_one (fun s hs ↦ theta_trueFallback m hs x) hβ
  have huniq_hat : ∀ x, ∀ β : ℝ, 0 ≤ β →
      (maximizerSet κ_hat uFallback 1 x β).Subsingleton :=
    fun x _ hβ ↦ subsingleton_maximizerSet_of_quadTheta κ_hat x measurable_uFallback uFallback_min
      uFallback_max (by norm_num) (fun s hs ↦ theta_hatFallback hs x) hβ
  have hπ_sum : ∀ x, ∑ a : Fin 2, π_b x a = 1 :=
    binaryPropensity_sum (by decide : (1 : Fin 2) ≠ 0) (by norm_num) (by norm_num)
  have hπ_pos : ∀ x a, 0 < π_b x a :=
    binaryPropensity_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcov_repaired := pcRacp_algorithm1_fixedModel_coverage (π_b := π_b) hn P_XY κ_hat
    measurable_uFallback uFallback_min uFallback_max (fun _ ↦ measurable_const)
    hπ_sum hπ_pos (fun _ ↦ measurable_const) hZ_meas measurable_const hY_meas
    hindep_learn hindep_cal hcal_law htest_law (by norm_num : (0 : ℝ) < 1 / 4)
  let half_pt : unitInterval := ⟨1 / 2, by norm_num⟩
  let E_half : Set (SampleSpace m) := {ω | half_pt ≤ Y_test ω 1}
  have hP_half : sampleLaw m E_half = ENNReal.ofReal (1 / 2) := by
    have hmap_1 : (sampleLaw m).map (fun ω ↦ Y_test ω 1) = (volume : Measure unitInterval) := by
      have hm1 : Measurable fun xy : Unit × (Fin 2 → unitInterval) ↦ xy.2 1 :=
        (measurable_pi_apply 1).comp measurable_snd
      have hcomp : (fun ω : SampleSpace m ↦ Y_test ω 1) =
          (fun xy : Unit × (Fin 2 → unitInterval) ↦ xy.2 1) ∘
            (fun ω ↦ (X_test ω, Y_test ω)) := rfl
      rw [hcomp, ← Measure.map_map hm1 (measurable_const.prodMk (measurable_pi_iff.mpr hY_meas)),
        htest_law.map_eq]
      dsimp [P_XY, unitPotentialLaw, φ_id]
      rw [Measure.map_map hm1
        (measurable_const.prodMk (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a))]
      change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map
        (Function.eval 1) = _
      rw [Measure.pi_map_eval]
      simp
    have hpre : E_half = (fun ω : SampleSpace m ↦ Y_test ω 1) ⁻¹' Set.Ici half_pt := rfl
    rw [hpre, ← Measure.map_apply (hY_meas 1) measurableSet_Ici, hmap_1,
      unitInterval.volume_Ici]
    norm_num [half_pt]
  have hhalf_lt : sampleLaw m E_half < ENNReal.ofReal (1 - 1 / 4) := by
    rw [hP_half]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have haHat_eq : ∀ ω, (fun x ↦ learnedPolicy κ_hat uFallback 1
      (learnedBeta κ_hat uFallback 1 (1 / 4) (fun j ↦ X_learn j ω)) x) = fun _ ↦ 1 :=
    fun ω ↦ funext fun x ↦ learnedPolicy_hatFallback hn (fun j ↦ X_learn j ω) x
  have h_mem_half_split : ∀ (b : ℝ) (a : Fin 2) (y : unitInterval),
      (a = 0 → gOpt κ_hat uFallback 1 () b = 0) →
      y ∈ literalSplitSet κ_hat uFallback 1 (fun _ ↦ 1) b () a →
      a = 1 ∧ half_pt ≤ y := by
    intro b a y ha0 hy
    set t := gOpt κ_hat uFallback 1 () b
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [show t = tHigh κ_hat uFallback 1 () b from gOpt_def _ _ _ _ _]
      exact tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min uFallback_max
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · have ht0 : t = 0 := ha0 rfl
      dsimp [literalSplitSet] at hy
      simp only [show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte, Set.mem_ofPred_eq] at hy
      rw [show gOpt κ_hat uFallback 1 () b = 0 from ht0, gamma_def, sub_zero,
        upperQuantileVal_one] at hy
      linarith [uFallback_zero_le y]
    · refine ⟨rfl, ?_⟩
      dsimp [literalSplitSet] at hy
      simp only [↓reduceIte, Set.mem_ofPred_eq] at hy
      exact half_le_of_theta_hatFallback_le ht hy
  have h_pos_dom_split : ∀ (b : ℝ), 0 < gOpt κ_hat uFallback 1 () b →
      infUtility uFallback 1 (literalSplitSet κ_hat uFallback 1 (fun _ ↦ 1) b () 0) 0 <
        infUtility uFallback 1 (literalSplitSet κ_hat uFallback 1 (fun _ ↦ 1) b () 1) 1 := by
    intro b ht_pos
    set t := gOpt κ_hat uFallback 1 () b
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [show t = tHigh κ_hat uFallback 1 () b from gOpt_def _ _ _ _ _]
      exact tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min uFallback_max
    have h0_eq : infUtility uFallback 1
        (literalSplitSet κ_hat uFallback 1 (fun _ ↦ 1) b () 0) 0 =
        gamma κ_hat uFallback 1 () t 0 := by
      dsimp [literalSplitSet]
      simp only [show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte, ← optimalThresholdSet_def]
      exact infUtility_optimalThresholdSet κ_hat 0 (measurable_uFallback 0)
        (uFallback_min 0) (uFallback_max 0) ht
    have h1_ge : theta κ_hat uFallback 1 () t ≤
        infUtility uFallback 1 (literalSplitSet κ_hat uFallback 1 (fun _ ↦ 1) b () 1) 1 := by
      dsimp [literalSplitSet]
      simp only [↓reduceIte]
      exact le_infUtility_setOf_ge
        (theta_le_u_max κ_hat measurable_uFallback uFallback_min uFallback_max ht) 1
    rw [h0_eq, gamma_hatFallback_zero ⟨ht_pos, ht.2⟩ ()]
    rw [theta_hatFallback ht ()] at h1_ge
    nlinarith [ht.2]
  refine ⟨measurable_uFallback, uFallback_min, uFallback_max, by norm_num, by norm_num,
    fun _ ↦ measurable_const, hπ_sum, hπ_pos,
    fun _ ↦ measurable_const, hZ_meas, measurable_const, hY_meas,
    hindep_learn, hindep_cal, hcal_law, htest_law, huniq_true, huniq_hat,
    ?_, ?_, hcov_repaired.1, hcov_repaired.2⟩
  · intro β_star
    refine ⟨lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_) hhalf_lt,
      lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_) hhalf_lt⟩
    · dsimp only [Set.mem_ofPred_eq, X_test] at hω
      rw [haHat_eq ω] at hω
      let C := literalSplitSet κ_hat uFallback 1 (fun _ ↦ 1) (β_star ω)
      let a_sel := piRA uFallback 1 C ()
      change Y_test ω a_sel ∈ C () a_sel at hω
      have ha0 : a_sel = 0 → gOpt κ_hat uFallback 1 () (β_star ω) = 0 := fun ha ↦ by
        have ht_nonneg : 0 ≤ gOpt κ_hat uFallback 1 () (β_star ω) := by
          rw [gOpt_def]; exact (tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min
            uFallback_max).1
        rcases eq_or_lt_of_le ht_nonneg with h0 | hpos
        · exact h0.symm
        · have h1 : a_sel = 1 := by
            dsimp [a_sel]; rw [piRA_def]
            exact finiteArgmax_eq_of_strict_max fun a ha_ne ↦ by
              rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
              · exact h_pos_dom_split (β_star ω) hpos
              · exact absurd rfl ha_ne
          exact absurd (ha.symm.trans h1) (by decide)
      obtain ⟨ha_eq, hge⟩ := h_mem_half_split (β_star ω) a_sel (Y_test ω a_sel) ha0 hω
      change half_pt ≤ Y_test ω 1
      rwa [← ha_eq]
    · dsimp only [Set.mem_ofPred_eq, X_test] at hω
      rw [haHat_eq ω] at hω
      let C := literalSplitSet κ_hat uFallback 1 (fun _ ↦ 1) (β_star ω)
      let a_sel := piRAPref uFallback 1 (fun _ ↦ 1) C ()
      change Y_test ω a_sel ∈ C () a_sel at hω
      have ha0 : a_sel = 0 → gOpt κ_hat uFallback 1 () (β_star ω) = 0 := fun ha ↦ by
        have ht_nonneg : 0 ≤ gOpt κ_hat uFallback 1 () (β_star ω) := by
          rw [gOpt_def]; exact (tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min
            uFallback_max).1
        rcases eq_or_lt_of_le ht_nonneg with h0 | hpos
        · exact h0.symm
        · have hdom := h_pos_dom_split (β_star ω) hpos
          have hnu := infUtility_piRAPref_eq_nuRA uFallback 1 (fun _ ↦ 1) C ()
          change infUtility uFallback 1 (C () a_sel) a_sel = nuRA uFallback 1 C () at hnu
          rw [ha] at hnu
          exact False.elim (not_lt_of_ge (hnu ▸ infUtility_le_nuRA uFallback 1 C () 1) hdom)
      obtain ⟨ha_eq, hge⟩ := h_mem_half_split (β_star ω) a_sel (Y_test ω a_sel) ha0 hω
      change half_pt ≤ Y_test ω 1
      rwa [← ha_eq]
  · intro β_full β_0
    have h_full_dom : ∀ (bf : unitInterval → ℝ) (b0 : ℝ), 0 < gOpt κ_hat uFallback 1 () b0 →
        infUtility uFallback 1 (literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) bf b0 () 0) 0 <
          infUtility uFallback 1 (literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) bf b0 () 1) 1 := by
      intro bf b0 ht_pos
      set t0 := gOpt κ_hat uFallback 1 () b0
      have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [show t0 = tHigh κ_hat uFallback 1 () b0 from gOpt_def _ _ _ _ _]
        exact tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min uFallback_max
      have h0_eq : infUtility uFallback 1
          (literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) bf b0 () 0) 0 =
          gamma κ_hat uFallback 1 () t0 0 := by
        dsimp [literalFullSet]
        simp only [show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte, ← optimalThresholdSet_def]
        exact infUtility_optimalThresholdSet κ_hat 0 (measurable_uFallback 0)
          (uFallback_min 0) (uFallback_max 0) ht0
      have hsub : literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) bf b0 () 1 ⊆
          {y : unitInterval | (3 / 4 : ℝ) ≤ uFallback 1 y} := by
        intro y hy
        dsimp [literalFullSet] at hy
        simp only [↓reduceIte, Set.mem_ofPred_eq] at hy ⊢
        have hty : gOpt κ_hat uFallback 1 () (bf y) ∈ Set.Icc (0 : ℝ) 1 := by
          rw [gOpt_def]; exact tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min uFallback_max
        rw [theta_hatFallback hty ()] at hy
        nlinarith [hty.1, hty.2]
      have h1_ge : (3 / 4 : ℝ) ≤ infUtility uFallback 1
          (literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) bf b0 () 1) 1 :=
        (le_infUtility_setOf_ge (by norm_num : (3 / 4 : ℝ) ≤ 1) 1).trans
          (infUtility_antitone_set uFallback_min uFallback_max hsub 1)
      rw [h0_eq, gamma_hatFallback_zero ⟨ht_pos, ht0.2⟩ ()]
      nlinarith [ht0.2]
    have h_mem_half_full : ∀ (bf : unitInterval → ℝ) (b0 : ℝ) (a : Fin 2) (y : unitInterval),
        (a = 0 → gOpt κ_hat uFallback 1 () b0 = 0) →
        y ∈ literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) bf b0 () a →
        a = 1 ∧ half_pt ≤ y := by
      intro bf b0 a y ha0 hy
      rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
      · have ht0 : gOpt κ_hat uFallback 1 () b0 = 0 := ha0 rfl
        dsimp [literalFullSet] at hy
        simp only [show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte, Set.mem_ofPred_eq] at hy
        rw [ht0, gamma_def, sub_zero, upperQuantileVal_one] at hy
        linarith [uFallback_zero_le y]
      · refine ⟨rfl, ?_⟩
        dsimp [literalFullSet] at hy
        simp only [↓reduceIte, Set.mem_ofPred_eq] at hy
        have hty : gOpt κ_hat uFallback 1 () (bf y) ∈ Set.Icc (0 : ℝ) 1 := by
          rw [gOpt_def]; exact tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min uFallback_max
        exact half_le_of_theta_hatFallback_le hty hy
    refine ⟨lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_) hhalf_lt,
      lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_) hhalf_lt⟩
    · dsimp only [Set.mem_ofPred_eq, X_test] at hω
      rw [haHat_eq ω] at hω
      let C := literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) (β_full ω) (β_0 ω)
      let a_sel := piRA uFallback 1 C ()
      change Y_test ω a_sel ∈ C () a_sel at hω
      have ha0 : a_sel = 0 → gOpt κ_hat uFallback 1 () (β_0 ω) = 0 := fun ha ↦ by
        have ht_nonneg : 0 ≤ gOpt κ_hat uFallback 1 () (β_0 ω) := by
          rw [gOpt_def]; exact (tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min
            uFallback_max).1
        rcases eq_or_lt_of_le ht_nonneg with h0 | hpos
        · exact h0.symm
        · have h1 : a_sel = 1 := by
            dsimp [a_sel]; rw [piRA_def]
            exact finiteArgmax_eq_of_strict_max fun a ha_ne ↦ by
              rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
              · exact h_full_dom (β_full ω) (β_0 ω) hpos
              · exact absurd rfl ha_ne
          exact absurd (ha.symm.trans h1) (by decide)
      obtain ⟨ha_eq, hge⟩ := h_mem_half_full (β_full ω) (β_0 ω) a_sel (Y_test ω a_sel) ha0 hω
      change half_pt ≤ Y_test ω 1
      rwa [← ha_eq]
    · dsimp only [Set.mem_ofPred_eq, X_test] at hω
      rw [haHat_eq ω] at hω
      let C := literalFullSet κ_hat uFallback 1 (fun _ ↦ 1) (β_full ω) (β_0 ω)
      let a_sel := piRAPref uFallback 1 (fun _ ↦ 1) C ()
      change Y_test ω a_sel ∈ C () a_sel at hω
      have ha0 : a_sel = 0 → gOpt κ_hat uFallback 1 () (β_0 ω) = 0 := fun ha ↦ by
        have ht_nonneg : 0 ≤ gOpt κ_hat uFallback 1 () (β_0 ω) := by
          rw [gOpt_def]; exact (tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min
            uFallback_max).1
        rcases eq_or_lt_of_le ht_nonneg with h0 | hpos
        · exact h0.symm
        · have hdom := h_full_dom (β_full ω) (β_0 ω) hpos
          have hnu := infUtility_piRAPref_eq_nuRA uFallback 1 (fun _ ↦ 1) C ()
          change infUtility uFallback 1 (C () a_sel) a_sel = nuRA uFallback 1 C () at hnu
          rw [ha] at hnu
          exact False.elim (not_lt_of_ge (hnu ▸ infUtility_le_nuRA uFallback 1 C () 1) hdom)
      obtain ⟨ha_eq, hge⟩ := h_mem_half_full (β_full ω) (β_0 ω) a_sel (Y_test ω a_sel) ha0 hω
      change half_pt ≤ Y_test ω 1
      rwa [← ha_eq]

end Counterexample1FiniteBetaFallback

section StandingHypothesesNonVacuity

private noncomputable def uniformBoolLaw : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma uniformBoolLaw_singleton (x : Bool) : uniformBoolLaw {x} = 1 / 2 := by
  cases x <;> simp [uniformBoolLaw]

private instance instIsProbabilityMeasureUniformBoolLaw : IsProbabilityMeasure uniformBoolLaw :=
  ⟨by
    simp only [uniformBoolLaw, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩

private noncomputable def pHatWellSpec : Fin 2 → Kernel Bool unitInterval := fun _ ↦
  Kernel.const Bool (volume : Measure unitInterval)

private instance instIsMarkovKernelPHatWellSpec (a : Fin 2) :
    IsMarkovKernel (pHatWellSpec a) := by dsimp [pHatWellSpec]; infer_instance

private lemma theta_hatWellSpec {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Bool) :
    theta (liftActionOutcomeKernel pHatWellSpec) uFallback 1 x t = 1 - 1 * t ^ 2 := by
  let κ_hat := liftActionOutcomeKernel pHatWellSpec
  have hγ1 : gamma κ_hat uFallback 1 x t 1 = 1 - 1 * t ^ 2 := by
    rw [gamma_liftActionOutcomeKernel pHatWellSpec measurable_uFallback 1 x t 1]
    dsimp [pHatWellSpec, uFallback]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · exact upperQuantileVal_quadUtil zero_lt_one le_rfl ⟨ht_pos, ht.2⟩
  refine le_antisymm ?_ (hγ1 ▸ gamma_le_theta κ_hat uFallback 1 x t 1)
  rw [theta_def, Finset.sup'_le_iff]
  intro a _
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [gamma_def, sub_zero, upperQuantileVal_one]; linarith
    · rw [gamma_liftActionOutcomeKernel pHatWellSpec measurable_uFallback 1 x t 0]
      dsimp [pHatWellSpec, uFallback]
      rw [upperQuantileVal_quadUtil zero_lt_one (by norm_num) ⟨ht_pos, ht.2⟩]
      nlinarith [ht.2]
  · exact hγ1.le

private abbrev NonvacPotential : Type := Bool × (Fin 2 → unitInterval)

private noncomputable def nonvacPotentialLaw : Measure NonvacPotential :=
  uniformBoolLaw.prod (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval))

private instance : IsProbabilityMeasure nonvacPotentialLaw := by
  dsimp [nonvacPotentialLaw]; infer_instance

private abbrev NonvacCoord : Type := unitInterval × NonvacPotential

private noncomputable def nonvacCoordLaw : Measure NonvacCoord :=
  (volume : Measure unitInterval).prod nonvacPotentialLaw

private instance : IsProbabilityMeasure nonvacCoordLaw := by
  dsimp [nonvacCoordLaw]; infer_instance

private abbrev NonvacSpace (n_learn m : ℕ) : Type :=
  (Fin n_learn → Bool) × (Option (Fin m) → NonvacCoord)

private noncomputable def nonvacLaw (n_learn m : ℕ) : Measure (NonvacSpace n_learn m) :=
  (Measure.pi fun _ : Fin n_learn ↦ uniformBoolLaw).prod
    (Measure.pi fun _ : Option (Fin m) ↦ nonvacCoordLaw)

private instance (n_learn m : ℕ) : IsProbabilityMeasure (nonvacLaw n_learn m) := by
  dsimp [nonvacLaw]; infer_instance

private noncomputable def nonvacPropensity (_x : Bool) (_a : Fin 2) : ℝ≥0 := 1 / 2

private lemma nonvacPropensity_sum (x : Bool) : ∑ a : Fin 2, nonvacPropensity x a = 1 := by
  rw [Fin.sum_univ_two, ← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_one]
  norm_num [nonvacPropensity]

private noncomputable def nonvacAction (c : NonvacCoord) : Fin 2 := by
  classical
  exact if (c.1 : ℝ) ≤ 1 / 2 then 1 else 0

private lemma measurable_nonvacAction : Measurable nonvacAction := by
  classical
  exact Measurable.ite
    (measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const)
    measurable_const measurable_const

private noncomputable def nonvacCalibObs (c : NonvacCoord) : Bool × Fin 2 × unitInterval :=
  let a := nonvacAction c
  (c.2.1, a, c.2.2 a)

private lemma measurable_nonvacCalibObs : Measurable nonvacCalibObs := by
  have ha := measurable_nonvacAction
  refine (measurable_fst.comp measurable_snd).prodMk (ha.prodMk fun s hs ↦ ?_)
  have hpre : (fun c : NonvacCoord ↦ c.2.2 (nonvacAction c)) ⁻¹' s =
      ⋃ a : Fin 2, (nonvacAction ⁻¹' {a}) ∩ ((fun c : NonvacCoord ↦ c.2.2 a) ⁻¹' s) := by
    ext c; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    (ha (measurableSet_singleton a)).inter
      (((measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)) hs)

private lemma nonvacLaw_map_snd (n_learn m : ℕ) :
    (nonvacLaw n_learn m).map Prod.snd =
      Measure.pi fun _ : Option (Fin m) ↦ nonvacCoordLaw := by
  dsimp [nonvacLaw]; rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma hasLaw_nonvacCalib {n_learn m : ℕ} (i : Fin m) :
    HasLaw (fun ω : NonvacSpace n_learn m ↦ nonvacCalibObs (ω.2 (some i)))
      (loggedObsLaw nonvacPotentialLaw nonvacPropensity) (nonvacLaw n_learn m) := by
  have hraw : HasLaw nonvacCalibObs (loggedObsLaw nonvacPotentialLaw nonvacPropensity)
      nonvacCoordLaw := by
    refine hasLaw_loggedObsLaw_of_behaviorPolicy (P := nonvacCoordLaw)
      (P_XY := nonvacPotentialLaw) (π_b := nonvacPropensity)
      (X := fun c : NonvacCoord ↦ c.2.1) (A := nonvacAction) (Y := fun c : NonvacCoord ↦ c.2.2)
      (measurable_fst.comp measurable_snd) measurable_nonvacAction
      (fun a ↦ (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)) ?_
    intro a E hE
    let S_a : Set unitInterval := {u : unitInterval | nonvacAction (u, (false, fun _ ↦ 0)) = a}
    have hprod_eq :
        ((fun c : NonvacCoord ↦ c.2) ⁻¹' E ∩ {c : NonvacCoord | nonvacAction c = a}) =
          S_a ×ˢ E := by ext ⟨u, xy⟩; simp [S_a, nonvacAction, and_comm]
    rw [hprod_eq]; dsimp [nonvacCoordLaw]; rw [Measure.prod_prod]
    have hlint : ∫⁻ xy in E, (nonvacPropensity xy.1 a : ℝ≥0∞) ∂nonvacPotentialLaw =
        (1 / 2 : ℝ≥0∞) * nonvacPotentialLaw E := by
      have hconst : (fun xy : NonvacPotential ↦ (nonvacPropensity xy.1 a : ℝ≥0∞)) =
          fun _ ↦ (1 / 2 : ℝ≥0∞) := funext fun ⟨_, _⟩ ↦ by simp [nonvacPropensity]
      rw [hconst, setLIntegral_const]
    rw [hlint]; congr 1
    let half : unitInterval := ⟨1 / 2, by norm_num⟩
    have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]; simp
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · have hS : S_a = Set.Ioi half := by
        ext u; simp only [S_a, nonvacAction, Set.mem_ofPred_eq, Set.mem_Ioi, ← Subtype.coe_lt_coe,
          half]
        split_ifs with h
        · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hlt ↦ absurd hlt (not_lt.mpr h)⟩
        · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩
      rw [hS, unitInterval.volume_Ioi, show (1 - (half : ℝ)) = 1 / 2 by norm_num [half], hhalf]
    · have hS : S_a = Set.Iic half := by
        ext u; simp only [S_a, nonvacAction, Set.mem_ofPred_eq, Set.mem_Iic, ← Subtype.coe_le_coe,
          half]
        split_ifs with h
        · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
        · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hle ↦ absurd hle h⟩
      rw [hS, unitInterval.volume_Iic, show (half : ℝ) = 1 / 2 from rfl, hhalf]
  have hm_eval : Measurable (Function.eval (some i) : (Option (Fin m) → NonvacCoord) → _) :=
    measurable_pi_apply (some i)
  refine ⟨(measurable_nonvacCalibObs.comp (hm_eval.comp measurable_snd)).aemeasurable, ?_⟩
  change (nonvacLaw n_learn m).map (nonvacCalibObs ∘ Function.eval (some i) ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_nonvacCalibObs (hm_eval.comp measurable_snd),
    ← Measure.map_map hm_eval measurable_snd, nonvacLaw_map_snd, Measure.pi_map_eval]
  simp [hraw.map_eq]

private lemma hasLaw_nonvacTest (n_learn m : ℕ) :
    HasLaw (fun ω : NonvacSpace n_learn m ↦ ((ω.2 none).2.1, (ω.2 none).2.2))
      nonvacPotentialLaw (nonvacLaw n_learn m) := by
  have hm_eval : Measurable (Function.eval (none : Option (Fin m)) :
      (Option (Fin m) → NonvacCoord) → _) := measurable_pi_apply none
  refine ⟨(measurable_snd.comp (hm_eval.comp measurable_snd)).aemeasurable, ?_⟩
  change (nonvacLaw n_learn m).map (Prod.snd ∘ Function.eval none ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_snd (hm_eval.comp measurable_snd),
    ← Measure.map_map hm_eval measurable_snd, nonvacLaw_map_snd, Measure.pi_map_eval]
  simp [nonvacCoordLaw, Measure.map_snd_prod]

private lemma iIndepFun_nonvacCalibAndTest (n_learn m : ℕ) :
    iIndepFun
      (calibAndTestFamily
        (fun i (ω : NonvacSpace n_learn m) ↦ nonvacCalibObs (ω.2 (some i)))
        (fun ω ↦ (ω.2 none).2.1) (fun ω ↦ (ω.2 none).2.2))
      (nonvacLaw n_learn m) := by
  let F : (o : Option (Fin m)) → NonvacCoord → CalibOrTestSpace Bool (Fin 2) unitInterval o
    | none => fun c ↦ c.2
    | some _ => nonvacCalibObs
  have hF : ∀ o, Measurable (F o) := fun o ↦ by
    cases o with | none => exact measurable_snd | some _ => exact measurable_nonvacCalibObs
  have heq : calibAndTestFamily
      (fun i (ω : NonvacSpace n_learn m) ↦ nonvacCalibObs (ω.2 (some i)))
      (fun ω ↦ (ω.2 none).2.1) (fun ω ↦ (ω.2 none).2.2) = fun o ω ↦ F o (ω.2 o) := by
    ext o ω; cases o <;> rfl
  rw [heq, iIndepFun_iff_measure_inter_preimage_eq_mul]
  have hpi : iIndepFun (fun o (ω' : Option (Fin m) → NonvacCoord) ↦ F o (ω' o))
      (Measure.pi fun _ : Option (Fin m) ↦ nonvacCoordLaw) :=
    iIndepFun_pi fun o ↦ (hF o).aemeasurable
  intro S sets hsets
  have hm : ∀ o ∈ S, MeasurableSet ((fun ω' : Option (Fin m) → NonvacCoord ↦
      F o (ω' o)) ⁻¹' sets o) := fun o ho ↦ ((hF o).comp (measurable_pi_apply o)) (hsets o ho)
  have hm_inter : MeasurableSet
      (⋂ o ∈ S, (fun ω' : Option (Fin m) → NonvacCoord ↦ F o (ω' o)) ⁻¹' sets o) :=
    MeasurableSet.biInter S.countable_toSet hm
  rw [show (⋂ o ∈ S, (fun ω : NonvacSpace n_learn m ↦ F o (ω.2 o)) ⁻¹' sets o) =
      Prod.snd ⁻¹' (⋂ o ∈ S, (fun ω' : Option (Fin m) → NonvacCoord ↦ F o (ω' o)) ⁻¹' sets o)
      by ext ω; simp,
    ← Measure.map_apply measurable_snd hm_inter, nonvacLaw_map_snd,
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi S hsets]
  refine Finset.prod_congr rfl fun o ho ↦ ?_
  rw [show ((fun ω : NonvacSpace n_learn m ↦ F o (ω.2 o)) ⁻¹' sets o) =
      Prod.snd ⁻¹' ((fun ω' : Option (Fin m) → NonvacCoord ↦ F o (ω' o)) ⁻¹' sets o) from rfl,
    ← Measure.map_apply measurable_snd (hm o ho), nonvacLaw_map_snd]

private lemma condDistrib_nonvacTest (n_learn m : ℕ) (x : Bool) :
    condDistrib (fun ω : NonvacSpace n_learn m ↦ (ω.2 none).2.2)
      (fun ω : NonvacSpace n_learn m ↦ (ω.2 none).2.1) (nonvacLaw n_learn m) x =
      Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval) := by
  let X_t : NonvacSpace n_learn m → Bool := fun ω ↦ (ω.2 none).2.1
  let Y_t : NonvacSpace n_learn m → Fin 2 → unitInterval := fun ω ↦ (ω.2 none).2.2
  have hX_meas : Measurable X_t :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply none).comp measurable_snd))
  have hY_meas : Measurable Y_t :=
    measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply none).comp measurable_snd))
  have hX_map : (nonvacLaw n_learn m).map X_t = uniformBoolLaw := by
    have hcomp : X_t = Prod.fst ∘ (fun ω : NonvacSpace n_learn m ↦ (X_t ω, Y_t ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (hX_meas.prodMk hY_meas),
      (hasLaw_nonvacTest n_learn m).map_eq]
    dsimp [nonvacPotentialLaw]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hcomp := (compProd_map_condDistrib (μ := nonvacLaw n_learn m)
    (X := X_t) (Y := Y_t) hX_meas.aemeasurable hY_meas.aemeasurable).symm
  rw [hX_map, (hasLaw_nonvacTest n_learn m).map_eq] at hcomp
  ext B hB
  have hlhs : (uniformBoolLaw ⊗ₘ condDistrib Y_t X_t (nonvacLaw n_learn m)) ({x} ×ˢ B) =
      (1 / 2 : ℝ≥0∞) * condDistrib Y_t X_t (nonvacLaw n_learn m) x B := by
    rw [Measure.compProd_apply_prod (measurableSet_singleton x) hB, Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, uniformBoolLaw_singleton, smul_eq_mul]
  have hrhs : nonvacPotentialLaw ({x} ×ˢ B) =
      (1 / 2 : ℝ≥0∞) * (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)) B := by
    dsimp [nonvacPotentialLaw]; rw [Measure.prod_prod, uniformBoolLaw_singleton]
  have heq_mul : (1 / 2 : ℝ≥0∞) * condDistrib Y_t X_t (nonvacLaw n_learn m) x B =
      (1 / 2 : ℝ≥0∞) * (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)) B := by
    rw [← hlhs, ← hcomp, hrhs]
  exact (ENNReal.mul_right_inj (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp heq_mul

private lemma theta_trueNonvac (n_learn m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Bool) :
    theta (condDistrib (fun ω : NonvacSpace n_learn m ↦ (ω.2 none).2.2)
      (fun ω : NonvacSpace n_learn m ↦ (ω.2 none).2.1) (nonvacLaw n_learn m))
      uFallback 1 x t = 1 - 1 * t ^ 2 := by
  let κ := condDistrib (fun ω : NonvacSpace n_learn m ↦ (ω.2 none).2.2)
    (fun ω : NonvacSpace n_learn m ↦ (ω.2 none).2.1) (nonvacLaw n_learn m)
  have hcond : ∀ a : Fin 2, condUtilDist κ uFallback x a =
      (volume : Measure unitInterval).map (uFallback a) := fun a ↦ by
    rw [condUtilDist_def, condDistrib_nonvacTest n_learn m x]
    change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map
      (uFallback a ∘ Function.eval a) = _
    rw [← Measure.map_map (measurable_uFallback a) (measurable_pi_apply a), Measure.pi_map_eval]
    simp
  have hγ1 : gamma κ uFallback 1 x t 1 = 1 - 1 * t ^ 2 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [gamma_def, sub_zero, upperQuantileVal_one]; ring
    · rw [gamma_def, hcond 1]; exact upperQuantileVal_quadUtil zero_lt_one le_rfl ⟨ht_pos, ht.2⟩
  refine le_antisymm ?_ (hγ1 ▸ gamma_le_theta κ uFallback 1 x t 1)
  rw [theta_def, Finset.sup'_le_iff]
  intro a _
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [gamma_def, sub_zero, upperQuantileVal_one]; linarith
    · rw [gamma_def, hcond 0]; dsimp [uFallback]
      rw [upperQuantileVal_quadUtil zero_lt_one (by norm_num) ⟨ht_pos, ht.2⟩]
      nlinarith [ht.2]
  · exact hγ1.le

/-- **Joint non-vacuity witness for Section 4 (`PC-RACP`)**:
For every positive learning sample size `0 < n_learn` and every calibration sample size `m : ℕ`,
there exists a non-degenerate continuous counterfactual model on `Bool × unitInterval` satisfying
all standing and local hypotheses of Section 4—including unique pointwise Lagrangian maximizers
under both the true conditional law and the fitted model, bounded measurable utilities, strictly
positive propensities, and almost-sure strict dominance of non-selected actions at finite
calibrated multipliers—so that both `piRAPref` and canonical `piRA` achieve marginal policy-coupled
coverage `≥ ENNReal.ofReal (1 - α)` on both `pcRacpFullSet` and `pcRacpSet`. -/
theorem exists_pcRacp_standing_hypotheses_nonvacuous {n_learn : ℕ} (hn : 0 < n_learn) (m : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (P_XY : Measure (Bool × (Fin 2 → unitInterval))) (_ : IsProbabilityMeasure P_XY)
      (P_hat : Fin 2 → Kernel Bool unitInterval) (_ : ∀ a, IsMarkovKernel (P_hat a))
      (u : Fin 2 → unitInterval → ℝ) (u_min u_max α : ℝ)
      (π_b : Bool → Fin 2 → ℝ≥0)
      (X_learn : Fin n_learn → Ω → Bool)
      (Z_cal : Fin m → Ω → Bool × Fin 2 × unitInterval)
      (X_test : Ω → Bool) (Y_test : Ω → Fin 2 → unitInterval),
      let κ_hat := liftActionOutcomeKernel P_hat
      let β_hat : Ω → ℝ := fun ω ↦ learnedBeta κ_hat u u_max α (fun j ↦ X_learn j ω)
      let aHat : Ω → Bool → Fin 2 := fun ω x ↦ learnedPolicy κ_hat u u_max (β_hat ω) x
      (∀ a, Measurable (u a)) ∧ (∀ a y, u_min ≤ u a y) ∧ (∀ a y, u a y ≤ u_max) ∧
      0 < α ∧ α < 1 ∧ (∀ a, Measurable fun x ↦ π_b x a) ∧
      (∀ x, ∑ a : Fin 2, π_b x a = 1) ∧ (∀ x a, 0 < π_b x a) ∧
      (∀ j, Measurable (X_learn j)) ∧ (∀ i, Measurable (Z_cal i)) ∧
      Measurable X_test ∧ (∀ a, Measurable fun ω ↦ Y_test ω a) ∧
      IndepFun (fun ω j ↦ X_learn j ω) (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) P ∧
      iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P ∧
      (∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P) ∧
      HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P ∧
      (∀ x, ∀ β : ℝ, 0 ≤ β →
        (maximizerSet (condDistrib Y_test X_test P) u u_max x β).Subsingleton) ∧
      (∀ x, ∀ β : ℝ, 0 ≤ β → (maximizerSet κ_hat u u_max x β).Subsingleton) ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpFullSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpFullSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRA u u_max C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRA u u_max C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} := by
  let X_learn : Fin n_learn → NonvacSpace n_learn m → Bool := fun j ω ↦ ω.1 j
  let Z_cal : Fin m → NonvacSpace n_learn m → Bool × Fin 2 × unitInterval :=
    fun i ω ↦ nonvacCalibObs (ω.2 (some i))
  let X_test : NonvacSpace n_learn m → Bool := fun ω ↦ (ω.2 none).2.1
  let Y_test : NonvacSpace n_learn m → Fin 2 → unitInterval := fun ω ↦ (ω.2 none).2.2
  refine ⟨NonvacSpace n_learn m, inferInstance, nonvacLaw n_learn m, inferInstance,
    nonvacPotentialLaw, inferInstance, pHatWellSpec, inferInstance, uFallback, -3 / 2, 1, 1 / 4,
    nonvacPropensity, X_learn, Z_cal, X_test, Y_test, ?_⟩
  let κ_hat := liftActionOutcomeKernel pHatWellSpec
  have hX_learn_meas : ∀ j, Measurable (X_learn j) := fun j ↦
    (measurable_pi_apply j).comp measurable_fst
  have hZ_meas : ∀ i, Measurable (Z_cal i) := fun i ↦
    measurable_nonvacCalibObs.comp ((measurable_pi_apply (some i)).comp measurable_snd)
  have hX_test_meas : Measurable X_test :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply none).comp measurable_snd))
  have hY_meas : ∀ a, Measurable fun ω ↦ Y_test ω a := fun a ↦ (measurable_pi_apply a).comp
    (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply none).comp measurable_snd)))
  have hindep_learn : IndepFun (fun ω j ↦ X_learn j ω)
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) (nonvacLaw n_learn m) := by
    let g : (Option (Fin m) → NonvacCoord) →
        (Fin m → Bool × Fin 2 × unitInterval) × (Bool × (Fin 2 → unitInterval)) :=
      fun ω' ↦ (fun i ↦ nonvacCalibObs (ω' (some i)), ((ω' none).2.1, (ω' none).2.2))
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    change nonvacLaw n_learn m (Prod.fst ⁻¹' s ∩ (g ∘ Prod.snd) ⁻¹' t) =
      nonvacLaw n_learn m (Prod.fst ⁻¹' s) * nonvacLaw n_learn m ((g ∘ Prod.snd) ⁻¹' t)
    have hpre : Prod.fst ⁻¹' s ∩ (g ∘ Prod.snd) ⁻¹' t = s ×ˢ (g ⁻¹' t) := by ext ω; simp
    have hpre_l : (Prod.fst : NonvacSpace n_learn m → _) ⁻¹' s = s ×ˢ Set.univ := by ext ω; simp
    have hpre_r : (g ∘ Prod.snd : NonvacSpace n_learn m → _) ⁻¹' t = Set.univ ×ˢ (g ⁻¹' t) := by
      ext ω; simp
    dsimp [nonvacLaw]
    rw [hpre, hpre_l, hpre_r, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, measure_univ, one_mul]
  have hindep_cal := iIndepFun_nonvacCalibAndTest n_learn m
  have hcal_law : ∀ i : Fin m,
      HasLaw (Z_cal i) (loggedObsLaw nonvacPotentialLaw nonvacPropensity) (nonvacLaw n_learn m) :=
    fun i ↦ hasLaw_nonvacCalib i
  have htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) nonvacPotentialLaw
      (nonvacLaw n_learn m) := hasLaw_nonvacTest n_learn m
  have huniq_true : ∀ x, ∀ β : ℝ, 0 ≤ β → (maximizerSet (condDistrib Y_test X_test
      (nonvacLaw n_learn m)) uFallback 1 x β).Subsingleton :=
    fun x _ hβ ↦ subsingleton_maximizerSet_of_quadTheta
      (condDistrib Y_test X_test (nonvacLaw n_learn m)) x measurable_uFallback
      uFallback_min uFallback_max zero_lt_one (fun s hs ↦ theta_trueNonvac n_learn m hs x) hβ
  have huniq_hat : ∀ x, ∀ β : ℝ, 0 ≤ β →
      (maximizerSet κ_hat uFallback 1 x β).Subsingleton :=
    fun x _ hβ ↦ subsingleton_maximizerSet_of_quadTheta κ_hat x measurable_uFallback uFallback_min
      uFallback_max zero_lt_one (fun s hs ↦ theta_hatWellSpec hs x) hβ
  have haHat_eq : ∀ ω, (fun x ↦ learnedPolicy κ_hat uFallback 1
      (learnedBeta κ_hat uFallback 1 (1 / 4) (fun j ↦ X_learn j ω)) x) = fun _ ↦ 1 := by
    intro ω; funext x
    set β_hat := learnedBeta κ_hat uFallback 1 (1 / 4) (fun j ↦ X_learn j ω)
    have hemp := learnedBeta_attains κ_hat measurable_uFallback uFallback_min uFallback_max
      (by norm_num : (0 : ℝ) < 1 / 4) hn (fun j ↦ X_learn j ω)
    have hconst_sum : empiricalMeanCoverage κ_hat uFallback 1 (fun j ↦ X_learn j ω) β_hat =
        gOpt κ_hat uFallback 1 x β_hat := by
      have h_eq : ∀ j : Fin n_learn, gOpt κ_hat uFallback 1 (X_learn j ω) β_hat =
          gOpt κ_hat uFallback 1 x β_hat := fun j ↦ by
        rw [gOpt_eq_of_quadTheta κ_hat (X_learn j ω) measurable_uFallback uFallback_min
            uFallback_max zero_lt_one (fun s hs ↦ theta_hatWellSpec hs _)
            (learnedBeta_nonneg _ _ _ _ _),
          gOpt_eq_of_quadTheta κ_hat x measurable_uFallback uFallback_min uFallback_max
            zero_lt_one (fun s hs ↦ theta_hatWellSpec hs _) (learnedBeta_nonneg _ _ _ _ _)]
      rw [empiricalMeanCoverage_def]
      simp_rw [h_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n_learn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn_ne]
    have ht_ge : (3 / 4 : ℝ) ≤ gOpt κ_hat uFallback 1 x β_hat := by linarith
    have ht_mem : gOpt κ_hat uFallback 1 x β_hat ∈ Set.Icc (0 : ℝ) 1 := by
      rw [gOpt_def]; exact tHigh_mem_Icc κ_hat measurable_uFallback uFallback_min uFallback_max
    have ht_pos : 0 < gOpt κ_hat uFallback 1 x β_hat := by linarith
    rw [learnedPolicy_def, learnedCoverage_def, optAction_def]
    refine finiteArgmax_eq_of_strict_max fun a ha ↦ ?_
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · rw [gamma_liftActionOutcomeKernel pHatWellSpec measurable_uFallback 1 x _ 0,
        gamma_liftActionOutcomeKernel pHatWellSpec measurable_uFallback 1 x _ 1]
      dsimp [pHatWellSpec, uFallback]
      rw [upperQuantileVal_quadUtil zero_lt_one (by norm_num) ⟨ht_pos, ht_mem.2⟩,
        upperQuantileVal_quadUtil zero_lt_one le_rfl ⟨ht_pos, ht_mem.2⟩]
      nlinarith [ht_mem.2]
    · exact absurd rfl ha
  have hπ_pos : ∀ x a, 0 < nonvacPropensity x a := fun _ _ ↦ by norm_num [nonvacPropensity]
  have hcov_pref := pcRacp_algorithm1_fixedModel_coverage (π_b := nonvacPropensity) hn
    nonvacPotentialLaw κ_hat measurable_uFallback uFallback_min uFallback_max
    (fun _ ↦ measurable_const) nonvacPropensity_sum hπ_pos hX_learn_meas hZ_meas
    hX_test_meas hY_meas hindep_learn hindep_cal hcal_law htest_law
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hae_ne_one : ∀ᵐ ω ∂nonvacLaw n_learn m, ∀ i : Fin m, (ω.2 (some i)).2.2 1 ≠ 1 := by
    rw [eventually_all]; intro i
    have hm_y1 : Measurable fun ω : NonvacSpace n_learn m ↦ (ω.2 (some i)).2.2 1 :=
      (measurable_pi_apply 1).comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply (some i)).comp measurable_snd)))
    have hmap_y1 : (nonvacLaw n_learn m).map (fun ω ↦ (ω.2 (some i)).2.2 1) =
        (volume : Measure unitInterval) := by
      change (nonvacLaw n_learn m).map
        (Function.eval 1 ∘ Prod.snd ∘ Prod.snd ∘ Function.eval (some i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply 1) (measurable_snd.comp (measurable_snd.comp
            ((measurable_pi_apply (some i)).comp measurable_snd))),
        ← Measure.map_map measurable_snd
          (measurable_snd.comp ((measurable_pi_apply (some i)).comp measurable_snd)),
        ← Measure.map_map measurable_snd ((measurable_pi_apply (some i)).comp measurable_snd),
        ← Measure.map_map (measurable_pi_apply (some i)) measurable_snd,
        nonvacLaw_map_snd, Measure.pi_map_eval]
      simp only [nonvacCoordLaw, nonvacPotentialLaw, Measure.map_snd_prod, measure_univ, one_smul,
        Finset.prod_const_one, Measure.pi_map_eval]
    rw [ae_iff, show {ω : NonvacSpace n_learn m | ¬ (ω.2 (some i)).2.2 1 ≠ 1} =
        (fun ω ↦ (ω.2 (some i)).2.2 1) ⁻¹' {(1 : unitInterval)} by ext ω; simp,
      ← Measure.map_apply hm_y1 (measurableSet_singleton 1), hmap_y1]
    exact nonpos_iff_eq_zero.mp ((measure_mono (Set.singleton_subset_iff.mpr
      (Set.mem_Ici.mpr le_rfl))).trans_eq (by rw [unitInterval.volume_Ici]; norm_num))
  have hb0_pos_ae : ∀ᵐ ω ∂nonvacLaw n_learn m, ∀ x : Bool,
      0 < pcRacpBetaFullMax κ_hat uFallback 1 nonvacPropensity (fun _ ↦ 1) (1 / 4)
        (fun i ↦ Z_cal i ω) x := by
    refine hae_ne_one.mono fun ω hne1 x ↦ ?_
    have hpos_0 : 0 < pcRacpBetaFull κ_hat uFallback 1 nonvacPropensity (fun _ ↦ 1) (1 / 4)
        (fun i ↦ Z_cal i ω) x 0 := by
      by_contra hle0
      have hle_zero := not_lt.mp hle0
      rw [pcRacpBetaFull_le_iff_of_nonneg κ_hat measurable_uFallback uFallback_min uFallback_max
        nonvacPropensity (fun _ ↦ 1) (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun i ↦ Z_cal i ω) x
        0 0] at hle_zero
      have hg0 : gOpt κ_hat uFallback 1 x 0 = 0 := by
        simpa using gOpt_eq_of_quadTheta κ_hat x measurable_uFallback uFallback_min uFallback_max
          zero_lt_one (fun s hs ↦ theta_hatWellSpec hs x) le_rfl
      have hnot_test : ¬ pcRacpRel κ_hat uFallback 1 (x, 1, 0) 0 := by
        rw [pcRacpRel_def]
        rintro (htop | hsc)
        · exact ENNReal.zero_ne_top htop
        · rw [calibScore_def, ENNReal.toReal_zero, hg0,
            theta_hatWellSpec ⟨le_rfl, zero_le_one⟩ x] at hsc
          dsimp [uFallback, quadUtil] at hsc; norm_num at hsc
      have hnot_cal : ∀ i : Fin m,
          ¬ (pcRacpSel (fun _ ↦ 1) (Z_cal i ω) ∧
            pcRacpRel κ_hat uFallback 1 (Z_cal i ω) 0) := by
        intro i ⟨hsel, hrel⟩
        have ha1 : (Z_cal i ω).2.1 = 1 := (pcRacpSel_def _ _).mp hsel
        have hy_eq : (Z_cal i ω).2.2 = (ω.2 (some i)).2.2 1 := by
          dsimp [Z_cal, nonvacCalibObs] at ha1 ⊢; rw [ha1]
        have hg0_cal : gOpt κ_hat uFallback 1 (Z_cal i ω).1 0 = 0 := by
          simpa using gOpt_eq_of_quadTheta κ_hat (Z_cal i ω).1 measurable_uFallback
            uFallback_min uFallback_max zero_lt_one (fun s hs ↦ theta_hatWellSpec hs _) le_rfl
        rcases (pcRacpRel_def _ _ _ _ _).mp hrel with htop | hsc
        · exact ENNReal.zero_ne_top htop
        · rw [calibScore_def, ha1, hy_eq, ENNReal.toReal_zero, hg0_cal,
            theta_hatWellSpec ⟨le_rfl, zero_le_one⟩ (Z_cal i ω).1] at hsc
          dsimp [uFallback, quadUtil] at hsc
          have hy_lt : ((ω.2 (some i)).2.2 1 : ℝ) < 1 :=
            lt_of_le_of_ne ((ω.2 (some i)).2.2 1).2.2 fun hv ↦ hne1 i (Subtype.ext hv)
          nlinarith [sq_pos_of_pos (sub_pos.mpr hy_lt)]
      simp only [hnot_cal, hnot_test, ↓reduceIte, Finset.sum_const_zero, add_zero,
        nonpos_iff_eq_zero, mul_eq_zero] at hle_zero
      rcases hle_zero with h1 | h2
      · exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 4)).ne' h1
      · have hw_pos : (0 : ℝ≥0∞) < (((nonvacPropensity x 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          simp [hπ_pos x 1]
        exact (pos_of_gt (lt_of_lt_of_le hw_pos le_add_self)).ne' h2
    exact hpos_0.trans_le (pcRacpBetaFull_le_pcRacpBetaFullMax _ _ _ _ _ _ _ x 0)
  have hstrict_of_pos : ∀ (x : Bool) {b : ℝ}, 0 < b → ∀ a ≠ (1 : Fin 2),
      gamma κ_hat uFallback 1 x (gOpt κ_hat uFallback 1 x b) a <
        theta κ_hat uFallback 1 x (gOpt κ_hat uFallback 1 x b) := by
    intro x b hb_pos a ha
    have hg := gOpt_eq_of_quadTheta κ_hat x measurable_uFallback uFallback_min uFallback_max
      zero_lt_one (fun s hs ↦ theta_hatWellSpec hs x) hb_pos.le
    have ht_pos : 0 < gOpt κ_hat uFallback 1 x b := by
      rw [hg]; exact lt_min zero_lt_one (by positivity)
    have ht_le : gOpt κ_hat uFallback 1 x b ≤ 1 := by rw [hg]; exact min_le_left _ _
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · rw [gamma_liftActionOutcomeKernel pHatWellSpec measurable_uFallback 1 x _ 0,
        theta_hatWellSpec ⟨ht_pos.le, ht_le⟩ x]
      dsimp [pHatWellSpec, uFallback]
      rw [upperQuantileVal_quadUtil zero_lt_one (by norm_num) ⟨ht_pos, ht_le⟩]
      nlinarith [ht_le]
    · exact absurd rfl ha
  have hstrict_full : ∀ᵐ ω ∂nonvacLaw n_learn m,
      pcRacpBetaFullMax κ_hat uFallback 1 nonvacPropensity (fun _ ↦ 1) (1 / 4)
        (fun i ↦ Z_cal i ω) (X_test ω) ≠ ⊤ →
      let b := (pcRacpBetaFullMax κ_hat uFallback 1 nonvacPropensity (fun _ ↦ 1) (1 / 4)
        (fun i ↦ Z_cal i ω) (X_test ω)).toReal
      ∀ a ≠ (1 : Fin 2),
        gamma κ_hat uFallback 1 (X_test ω) (gOpt κ_hat uFallback 1 (X_test ω) b) a <
          theta κ_hat uFallback 1 (X_test ω) (gOpt κ_hat uFallback 1 (X_test ω) b) :=
    hb0_pos_ae.mono fun ω hb0_pos hb0_ne ↦
      hstrict_of_pos (X_test ω) (ENNReal.toReal_pos (hb0_pos (X_test ω)).ne' hb0_ne)
  have hstrict_split : ∀ᵐ ω ∂nonvacLaw n_learn m,
      pcRacpBetaStar κ_hat uFallback 1 nonvacPropensity (fun _ ↦ 1) (1 / 4)
        (fun i ↦ Z_cal i ω) (X_test ω) ≠ ⊤ →
      let b := (pcRacpBetaStar κ_hat uFallback 1 nonvacPropensity (fun _ ↦ 1) (1 / 4)
        (fun i ↦ Z_cal i ω) (X_test ω)).toReal
      ∀ a ≠ (1 : Fin 2),
        gamma κ_hat uFallback 1 (X_test ω) (gOpt κ_hat uFallback 1 (X_test ω) b) a <
          theta κ_hat uFallback 1 (X_test ω) (gOpt κ_hat uFallback 1 (X_test ω) b) :=
    hb0_pos_ae.mono fun ω hb0_pos hbStar_ne ↦ hstrict_of_pos (X_test ω)
      (ENNReal.toReal_pos ((hb0_pos (X_test ω)).trans_le
        (pcRacpBetaFullMax_le_pcRacpBetaStar _ _ _ _ _ _ _ (X_test ω))).ne' hbStar_ne)
  have hcov_piRA := pcRacp_full_and_split_coverage_piRA (π_b := nonvacPropensity)
    nonvacPotentialLaw κ_hat measurable_uFallback uFallback_min uFallback_max
    (fun _ ↦ measurable_const) nonvacPropensity_sum
    (measurable_const : Measurable (fun _ : Bool ↦ (1 : Fin 2)))
    (fun x ↦ hπ_pos x 1) hZ_meas hX_test_meas hY_meas hindep_cal hcal_law htest_law
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hstrict_full hstrict_split
  refine ⟨measurable_uFallback, uFallback_min, uFallback_max, by norm_num, by norm_num,
    fun _ ↦ measurable_const, nonvacPropensity_sum, hπ_pos,
    hX_learn_meas, hZ_meas, hX_test_meas, hY_meas,
    hindep_learn, hindep_cal, hcal_law, htest_law, huniq_true, huniq_hat,
    hcov_pref.1, hcov_pref.2, ?_, ?_⟩
  · refine hcov_piRA.1.trans (measure_mono fun ω hω ↦ ?_)
    dsimp only [Set.mem_ofPred_eq] at hω ⊢; rwa [haHat_eq ω]
  · refine hcov_piRA.2.trans (measure_mono fun ω hω ↦ ?_)
    dsimp only [Set.mem_ofPred_eq] at hω ⊢; rwa [haHat_eq ω]

end StandingHypothesesNonVacuity

end Papers.arxiv_2607_02206
