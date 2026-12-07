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

public import Papers.arxiv_2607_02206.FallbackCounterexample

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Tie-Breaking Mismatch Counterexample for Two-Step `PC-RACP` (Section 4)

This module proves `counterexample_pcRacp_tie_breaking_mismatch` (and re-exports
`FallbackCounterexample`):

* Even when every standing and local assumption of Section 4 holds (strict concavity and unique
  Lagrangian maximizers for all $x$ and all $\beta \ge 0$ under both the true conditional law and
  the fitted Markov model, bounded measurable utilities, strictly positive known propensities, and
  a strictly unique Step 2 maximizer $\hat{a}(x)$ at $\hat{g}(x, \hat{\beta})$), and even on an
  event of probability $343/512$ where the calibrated multiplier $\beta^*$ (and
  $\beta_0^{\mathrm{full}}$) is strictly finite ($< \top$), canonical set-only tie-breaking `piRA`
  on both `pcRacpFullSet` and `pcRacpSet` can switch to a tied action at $\beta^* < \hat{\beta}$
  and suffer marginal policy-coupled coverage strictly below $1 - \alpha$ ($\le 169/512 < 3/4$),
  whereas `piRAPref` achieves marginal coverage $\ge 1 - \alpha$.

## Main declarations

* `Papers.arxiv_2607_02206.counterexample_pcRacp_tie_breaking_mismatch`: counterexample showing
  canonical set-only `piRA` can violate marginal `1 - α` coverage on both `pcRacpFullSet` and
  `pcRacpSet` when Step 3 calibration induces an action tie at finite $\beta^* \ne \hat{\beta}$.

## Source correspondence

* `04_cpset.tex` & `06_appendix.tex`:
  - `04_cpset.tex:104`, `04_cpset.tex:125`, Theorem 4.2
    (`04_cpset.tex:131-137`), and Appendix B.9 Steps 1 & 3 (`06_appendix.tex:1029-1036`,
    `06_appendix.tex:1105-1112`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set Finset Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology unitInterval ProbabilityTheory

namespace Papers.arxiv_2607_02206

section TieBreakingHelpers

private noncomputable def quadUtilTie (c d : ℝ) (y : unitInterval) : ℝ :=
  c - d * (1 - (y : ℝ)) ^ 2

private lemma measurable_quadUtilTie (c d : ℝ) : Measurable (quadUtilTie c d) :=
  measurable_const.sub
    (measurable_const.mul ((measurable_const.sub measurable_subtype_coe).pow_const 2))

private lemma quadUtilTie_bounds {c d : ℝ} (hd : 0 ≤ d) (y : unitInterval) :
    c - d ≤ quadUtilTie c d y ∧ quadUtilTie c d y ≤ c := by
  have hy₀ : 0 ≤ (y : ℝ) := y.2.1
  have hy₁ : (y : ℝ) ≤ 1 := y.2.2
  have hsq₀ : 0 ≤ (1 - (y : ℝ)) ^ 2 := sq_nonneg _
  have hsq₁ : (1 - (y : ℝ)) ^ 2 ≤ 1 := by nlinarith
  dsimp [quadUtilTie]
  exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def shiftUpperTie (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (v : unitInterval) : unitInterval :=
  ⟨1 - r + r * (v : ℝ), ⟨by nlinarith [v.2.1, v.2.2], by nlinarith [v.2.1, v.2.2]⟩⟩

private lemma measurable_shiftUpperTie (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Measurable (shiftUpperTie r hr₀ hr₁) :=
  Measurable.subtype_mk (measurable_const.add (measurable_const.mul measurable_subtype_coe))

private lemma quadUtilTie_comp_shiftUpperTie (c d r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    quadUtilTie c d ∘ shiftUpperTie r hr₀ hr₁ = quadUtilTie c (d * r ^ 2) := by
  ext v
  simp only [Function.comp_apply, quadUtilTie, shiftUpperTie]
  ring

private lemma upperQuantileVal_quadUtilTie {c d u_max t : ℝ} (hd : 0 < d) (hc : c ≤ u_max)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    upperQuantileVal ((volume : Measure unitInterval).map (quadUtilTie c d)) u_max (1 - t) =
      c - d * t ^ 2 := by
  let μ : Measure ℝ := (volume : Measure unitInterval).map (quadUtilTie c d)
  have hmeas := measurable_quadUtilTie c d
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hsupp : ∀ᵐ z ∂μ, z ∈ Set.Icc (c - d) u_max :=
    (ae_map_iff (p := fun z ↦ z ∈ Set.Icc (c - d) u_max) hmeas.aemeasurable
      measurableSet_Icc).mpr
      (ae_of_all _ fun y ↦
        ⟨(quadUtilTie_bounds hd.le y).1, (quadUtilTie_bounds hd.le y).2.trans hc⟩)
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
    have hsub : Set.Iic u_pt ⊆ quadUtilTie c d ⁻¹' Set.Iio q := fun y hy ↦ by
      have hy_le : (y : ℝ) ≤ 1 - s := Subtype.coe_le_coe.mpr hy
      simp only [Set.mem_preimage, Set.mem_Iio, quadUtilTie]
      have hsq : s ^ 2 ≤ (1 - (y : ℝ)) ^ 2 := by nlinarith [y.2.2]
      nlinarith
    have hvol : ENNReal.ofReal (1 - s) ≤ μ (Set.Iio q) := by
      rw [Measure.map_apply hmeas measurableSet_Iio]
      calc ENNReal.ofReal (1 - s)
          = (volume : Measure unitInterval) (Set.Iic u_pt) := by simp [u_pt]
        _ ≤ (volume : Measure unitInterval) (quadUtilTie c d ⁻¹' Set.Iio q) := measure_mono hsub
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
      have hsub : Set.Ioi u_pt ⊆ quadUtilTie c d ⁻¹' Set.Ici (c - d * t ^ 2) := fun y hy ↦ by
        have hy_gt : 1 - t < (y : ℝ) := Subtype.coe_lt_coe.mpr hy
        simp only [Set.mem_preimage, Set.mem_Ici, quadUtilTie]
        have hsq : (1 - (y : ℝ)) ^ 2 ≤ t ^ 2 := by nlinarith [y.2.2]
        nlinarith
      calc ENNReal.ofReal t
          = (volume : Measure unitInterval) (Set.Ioi u_pt) := by simp [u_pt]
        _ ≤ (volume : Measure unitInterval) (quadUtilTie c d ⁻¹' Set.Ici (c - d * t ^ 2)) :=
              measure_mono hsub

private lemma maximizerSet_eq_singleton_of_quadThetaTie {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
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

private lemma subsingleton_maximizerSet_of_quadThetaTie {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max D : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hD : 0 < D)
    (hθ : ∀ s ∈ Set.Icc (0 : ℝ) 1, theta κ u u_max x s = u_max - D * s ^ 2)
    {β : ℝ} (hβ : 0 ≤ β) :
    (maximizerSet κ u u_max x β).Subsingleton := fun s₁ h₁ s₂ h₂ ↦
  (maximizerSet_eq_singleton_of_quadThetaTie κ x hu hmin hmax hD hθ hβ s₁ h₁).trans
    (maximizerSet_eq_singleton_of_quadThetaTie κ x hu hmin hmax hD hθ hβ s₂ h₂).symm

private lemma gOpt_eq_of_quadThetaTie {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max D : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hD : 0 < D)
    (hθ : ∀ s ∈ Set.Icc (0 : ℝ) 1, theta κ u u_max x s = u_max - D * s ^ 2)
    {β : ℝ} (hβ : 0 ≤ β) :
    gOpt κ u u_max x β = min 1 (β / (2 * D)) := by
  rw [gOpt_def]
  exact maximizerSet_eq_singleton_of_quadThetaTie κ x hu hmin hmax hD hθ hβ _
    (tHigh_mem_maximizerSet κ hu hmin hmax)

private abbrev RawCoordTie : Type := unitInterval × (Fin 2 → unitInterval)

private noncomputable def rawCoordLawTie : Measure RawCoordTie :=
  (volume : Measure unitInterval).prod (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval))

private instance instIsProbabilityMeasureRawCoordLawTie : IsProbabilityMeasure rawCoordLawTie := by
  dsimp [rawCoordLawTie]
  infer_instance

private abbrev TieSampleSpace : Type := Option (Fin 3) → RawCoordTie

private noncomputable def tieSampleLaw : Measure TieSampleSpace :=
  Measure.pi fun _ : Option (Fin 3) ↦ rawCoordLawTie

private instance instIsProbabilityMeasureTieSampleLaw : IsProbabilityMeasure tieSampleLaw := by
  dsimp [tieSampleLaw]
  infer_instance

private lemma tieSampleLaw_map_eval (o : Option (Fin 3)) :
    tieSampleLaw.map (Function.eval o) = rawCoordLawTie := by
  dsimp [tieSampleLaw]
  rw [Measure.pi_map_eval]
  simp

private noncomputable def tiePotentialLaw (φ : Fin 2 → unitInterval → unitInterval) :
    Measure (Unit × (Fin 2 → unitInterval)) :=
  (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map
    (fun v ↦ ((), fun a ↦ φ a (v a)))

private lemma isProbabilityMeasure_tiePotentialLaw {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) :
    IsProbabilityMeasure (tiePotentialLaw φ) := by
  dsimp [tiePotentialLaw]
  have hm : Measurable fun v : Fin 2 → unitInterval ↦ ((), fun a ↦ φ a (v a)) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun a ↦ (hφ a).comp (measurable_pi_apply a))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private noncomputable def tiePropensity (a₁ : Fin 2) (p₁ : ℝ) (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1)
    (_x : Unit) (a : Fin 2) : ℝ≥0 :=
  if a = a₁ then ⟨p₁, hp₀⟩ else ⟨1 - p₁, sub_nonneg.mpr hp₁⟩

private lemma tiePropensity_sum {a₀ a₁ : Fin 2} (hne : a₁ ≠ a₀) {p₁ : ℝ}
    (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) (x : Unit) :
    ∑ a : Fin 2, tiePropensity a₁ p₁ hp₀ hp₁ x a = 1 := by
  rw [Fin.sum_univ_two, ← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_one]
  rcases (by fin_cases a₁ <;> simp : a₁ = 0 ∨ a₁ = 1) with rfl | rfl <;>
    rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with rfl | rfl
  · exact absurd rfl hne
  · simp only [tiePropensity, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
    change p₁ + (1 - p₁) = 1; ring
  · simp only [tiePropensity, show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte]
    change (1 - p₁) + p₁ = 1; ring
  · exact absurd rfl hne

private lemma tiePropensity_pos {a₁ : Fin 2} {p₁ : ℝ} (hp₀ : 0 < p₁) (hp₁ : p₁ < 1)
    (x : Unit) (a : Fin 2) :
    0 < tiePropensity a₁ p₁ hp₀.le hp₁.le x a := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero]
  by_cases h : a = a₁
  · simp only [tiePropensity, h, ↓reduceIte]
    exact hp₀
  · simp only [tiePropensity, h, ↓reduceIte]
    exact sub_pos.mpr hp₁

private noncomputable def tieRawAction (a₀ a₁ : Fin 2) (p₁ : ℝ) (c : RawCoordTie) : Fin 2 := by
  classical
  exact if (c.1 : ℝ) ≤ p₁ then a₁ else a₀

private lemma measurable_tieRawAction (a₀ a₁ : Fin 2) (p₁ : ℝ) :
    Measurable (tieRawAction a₀ a₁ p₁) := by
  classical
  have heq : tieRawAction a₀ a₁ p₁ = fun c : RawCoordTie ↦ if (c.1 : ℝ) ≤ p₁ then a₁ else a₀ := rfl
  rw [heq]
  exact Measurable.ite
    (measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const)
    measurable_const measurable_const

private noncomputable def tieRawCalibObs (φ : Fin 2 → unitInterval → unitInterval)
    (a₀ a₁ : Fin 2) (p₁ : ℝ) (c : RawCoordTie) : Unit × Fin 2 × unitInterval :=
  let a := tieRawAction a₀ a₁ p₁ c
  ((), a, φ a (c.2 a))

private lemma measurable_tieRawCalibObs {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) (a₀ a₁ : Fin 2) (p₁ : ℝ) :
    Measurable (tieRawCalibObs φ a₀ a₁ p₁) := by
  have ha := measurable_tieRawAction a₀ a₁ p₁
  refine measurable_const.prodMk (ha.prodMk ?_)
  intro s hs
  have hpre : (fun c : RawCoordTie ↦
      φ (tieRawAction a₀ a₁ p₁ c) (c.2 (tieRawAction a₀ a₁ p₁ c))) ⁻¹' s =
      ⋃ a : Fin 2, (tieRawAction a₀ a₁ p₁ ⁻¹' {a}) ∩
        ((fun c : RawCoordTie ↦ φ a (c.2 a)) ⁻¹' s) := by
    ext c; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    (ha (measurableSet_singleton a)).inter
      (((hφ a).comp ((measurable_pi_apply a).comp measurable_snd)) hs)

private lemma hasLaw_tieSampleCalib {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) {a₀ a₁ : Fin 2} (hne : a₁ ≠ a₀)
    {p₁ : ℝ} (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) (i : Fin 3) :
    HasLaw (fun ω : TieSampleSpace ↦ tieRawCalibObs φ a₀ a₁ p₁ (ω (some i)))
      (loggedObsLaw (tiePotentialLaw φ) (tiePropensity a₁ p₁ hp₀ hp₁)) tieSampleLaw := by
  have hraw : HasLaw (tieRawCalibObs φ a₀ a₁ p₁)
      (loggedObsLaw (tiePotentialLaw φ) (tiePropensity a₁ p₁ hp₀ hp₁)) rawCoordLawTie := by
    refine hasLaw_loggedObsLaw_of_behaviorPolicy (P := rawCoordLawTie)
      (P_XY := tiePotentialLaw φ) (π_b := tiePropensity a₁ p₁ hp₀ hp₁)
      (X := fun _ : RawCoordTie ↦ ()) (A := tieRawAction a₀ a₁ p₁)
      (Y := fun c a ↦ φ a (c.2 a))
      measurable_const (measurable_tieRawAction a₀ a₁ p₁)
      (fun a ↦ (hφ a).comp ((measurable_pi_apply a).comp measurable_snd)) ?_
    intro a E hE
    let g : (Fin 2 → unitInterval) → Unit × (Fin 2 → unitInterval) :=
      fun v ↦ ((), fun a' ↦ φ a' (v a'))
    have hg : Measurable g :=
      measurable_const.prodMk
        (measurable_pi_iff.mpr fun a' ↦ (hφ a').comp (measurable_pi_apply a'))
    let S_a : Set unitInterval := {u : unitInterval | (if (u : ℝ) ≤ p₁ then a₁ else a₀) = a}
    have hprod_eq :
        ((fun c : RawCoordTie ↦ ((), fun a' ↦ φ a' (c.2 a'))) ⁻¹' E ∩
          {c : RawCoordTie | tieRawAction a₀ a₁ p₁ c = a}) = S_a ×ˢ (g ⁻¹' E) := by
      ext ⟨u, v⟩
      simp [S_a, g, tieRawAction, and_comm]
    rw [hprod_eq]
    dsimp [rawCoordLawTie]
    rw [Measure.prod_prod]
    have hP_XY : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)) (g ⁻¹' E) =
        tiePotentialLaw φ E := by
      rw [tiePotentialLaw, Measure.map_apply hg hE]
    have hlint : ∫⁻ xy in E, (tiePropensity a₁ p₁ hp₀ hp₁ xy.1 a : ℝ≥0∞) ∂tiePotentialLaw φ =
        (tiePropensity a₁ p₁ hp₀ hp₁ () a : ℝ≥0∞) * tiePotentialLaw φ E := by
      have hconst : (fun xy : Unit × (Fin 2 → unitInterval) ↦
          (tiePropensity a₁ p₁ hp₀ hp₁ xy.1 a : ℝ≥0∞)) =
          fun _ ↦ (tiePropensity a₁ p₁ hp₀ hp₁ () a : ℝ≥0∞) := by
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
      simp only [tiePropensity, ↓reduceIte, u_p, ENNReal.ofReal_eq_coe_nnreal hp₀]
      rfl
    · have hS : S_a = Set.Ioi u_p := by
        ext u
        simp only [S_a, Set.mem_ofPred_eq, Set.mem_Ioi, ← Subtype.coe_lt_coe, u_p]
        by_cases h : (u : ℝ) ≤ p₁
        · simp [h, hne]
        · simp [h, not_le.mp h]
      rw [hS, unitInterval.volume_Ioi]
      simp only [tiePropensity, hne.symm, ↓reduceIte, u_p,
        ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp₁)]
      rfl
  have hm_obs := measurable_tieRawCalibObs hφ a₀ a₁ p₁
  have hm_eval : Measurable (Function.eval (some i) : TieSampleSpace → RawCoordTie) :=
    measurable_pi_apply (some i)
  refine ⟨(hm_obs.comp hm_eval).aemeasurable, ?_⟩
  change (tieSampleLaw.map (tieRawCalibObs φ a₀ a₁ p₁ ∘ Function.eval (some i))) = _
  rw [← Measure.map_map hm_obs hm_eval, tieSampleLaw_map_eval (some i)]
  exact hraw.map_eq

private lemma hasLaw_tieSampleTest {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) :
    HasLaw (fun ω : TieSampleSpace ↦ ((), fun a ↦ φ a ((ω none).2 a)))
      (tiePotentialLaw φ) tieSampleLaw := by
  let g : (Fin 2 → unitInterval) → Unit × (Fin 2 → unitInterval) :=
    fun v ↦ ((), fun a ↦ φ a (v a))
  have hg : Measurable g :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun a ↦ (hφ a).comp (measurable_pi_apply a))
  have hm_eval : Measurable (Function.eval (none : Option (Fin 3)) :
      TieSampleSpace → RawCoordTie) :=
    measurable_pi_apply none
  refine ⟨(hg.comp (measurable_snd.comp hm_eval)).aemeasurable, ?_⟩
  change tieSampleLaw.map (g ∘ Prod.snd ∘ Function.eval none) = tiePotentialLaw φ
  rw [← Measure.map_map hg (measurable_snd.comp hm_eval),
    ← Measure.map_map measurable_snd hm_eval,
    tieSampleLaw_map_eval none]
  dsimp [rawCoordLawTie, tiePotentialLaw]
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma iIndepFun_tieSampleCalibAndTest {φ : Fin 2 → unitInterval → unitInterval}
    (hφ : ∀ a, Measurable (φ a)) (a₀ a₁ : Fin 2) (p₁ : ℝ) :
    iIndepFun
      (calibAndTestFamily
        (fun i (ω : TieSampleSpace) ↦ tieRawCalibObs φ a₀ a₁ p₁ (ω (some i)))
        (fun _ ↦ ())
        (fun ω a ↦ φ a ((ω none).2 a)))
      tieSampleLaw := by
  let F : (o : Option (Fin 3)) → RawCoordTie → CalibOrTestSpace Unit (Fin 2) unitInterval o
    | none => fun c ↦ ((), fun a ↦ φ a (c.2 a))
    | some _ => tieRawCalibObs φ a₀ a₁ p₁
  have hF : ∀ o, Measurable (F o) := fun o ↦ by
    cases o with
    | none =>
        exact measurable_const.prodMk
          (measurable_pi_iff.mpr fun a ↦
            (hφ a).comp ((measurable_pi_apply a).comp measurable_snd))
    | some _ => exact measurable_tieRawCalibObs hφ a₀ a₁ p₁
  have heq : calibAndTestFamily
      (fun i (ω : TieSampleSpace) ↦ tieRawCalibObs φ a₀ a₁ p₁ (ω (some i)))
      (fun _ ↦ ()) (fun ω a ↦ φ a ((ω none).2 a)) = fun o ω ↦ F o (ω o) := by
    ext o ω
    cases o <;> rfl
  rw [heq]
  exact iIndepFun_pi fun o ↦ (hF o).aemeasurable

private lemma condUtilDist_condDistrib_tieSampleTest
    {φ : Fin 2 → unitInterval → unitInterval} (hφ : ∀ a, Measurable (φ a))
    {u : Fin 2 → unitInterval → ℝ} (hu : ∀ a, Measurable (u a)) (x : Unit) (a : Fin 2) :
    condUtilDist
      (condDistrib (fun ω : TieSampleSpace ↦ fun a' ↦ φ a' ((ω none).2 a'))
        (fun _ : TieSampleSpace ↦ ()) tieSampleLaw)
      u x a = ((volume : Measure unitInterval).map (φ a)).map (u a) := by
  cases x
  let X_test : TieSampleSpace → Unit := fun _ ↦ ()
  let Y_test : TieSampleSpace → Fin 2 → unitInterval := fun ω a' ↦ φ a' ((ω none).2 a')
  have hY_meas : Measurable Y_test :=
    measurable_pi_iff.mpr fun a' ↦
      (hφ a').comp ((measurable_pi_apply a').comp (measurable_snd.comp (measurable_pi_apply none)))
  have hX_map : tieSampleLaw.map X_test = Measure.dirac () := by
    ext s hs
    rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' () hs]
    by_cases h : () ∈ s <;> simp [h]
  have hcomp := (compProd_map_condDistrib (μ := tieSampleLaw)
    (X := X_test) (Y := Y_test) measurable_const.aemeasurable hY_meas.aemeasurable).symm
  rw [hX_map, (hasLaw_tieSampleTest hφ).map_eq] at hcomp
  let h_vec : (Fin 2 → unitInterval) → (Fin 2 → unitInterval) := fun v a' ↦ φ a' (v a')
  have hh_vec : Measurable h_vec :=
    measurable_pi_iff.mpr fun a' ↦ (hφ a').comp (measurable_pi_apply a')
  have hcond_eq : condDistrib Y_test X_test tieSampleLaw () =
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map h_vec := by
    ext B hB
    have hlhs : ((Measure.dirac ()) ⊗ₘ condDistrib Y_test X_test tieSampleLaw)
        (Set.univ ×ˢ B) = condDistrib Y_test X_test tieSampleLaw () B := by
      rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ,
        lintegral_dirac]
    have hrhs : tiePotentialLaw φ (Set.univ ×ˢ B) =
        ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure unitInterval)).map h_vec) B := by
      dsimp [tiePotentialLaw]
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

end TieBreakingHelpers

section Counterexample2TieBreakingMismatch

private noncomputable def tieFavAction : Fin 2 :=
  finiteArgmax (fun _ : Fin 2 ↦ (0 : ℝ))

private noncomputable def tieLearnAction : Fin 2 :=
  if tieFavAction = 0 then 1 else 0

private lemma tieLearnAction_ne_tieFavAction : tieLearnAction ≠ tieFavAction := by
  dsimp [tieLearnAction]
  by_cases h : tieFavAction = 0
  · simp only [h, ↓reduceIte]; decide
  · simp only [h, ↓reduceIte]; exact Ne.symm h

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin2_eq_fav_or_learn (a : Fin 2) :
    a = tieFavAction ∨ a = tieLearnAction := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_one tieFavAction with hb | hb <;>
    simp [tieLearnAction, hb]

private noncomputable def uTie : Fin 2 → unitInterval → ℝ := fun _ ↦ quadUtilTie 1 (1 / 2)

private lemma measurable_uTie (a : Fin 2) : Measurable (uTie a) :=
  measurable_quadUtilTie 1 (1 / 2)

private lemma uTie_min (a : Fin 2) (y : unitInterval) : (1 / 2 : ℝ) ≤ uTie a y := by
  have h := (quadUtilTie_bounds (c := 1) (d := 1 / 2) (by norm_num) y).1
  dsimp [uTie]; linarith

private lemma uTie_max (a : Fin 2) (y : unitInterval) : uTie a y ≤ 1 :=
  (quadUtilTie_bounds (c := 1) (d := 1 / 2) (by norm_num) y).2

private noncomputable def shiftLowerQuarter (v : unitInterval) : unitInterval :=
  ⟨(v : ℝ) / 4, ⟨by linarith [v.2.1], by linarith [v.2.2]⟩⟩

private lemma measurable_shiftLowerQuarter : Measurable shiftLowerQuarter :=
  Measurable.subtype_mk (measurable_subtype_coe.div_const 4)

private lemma uTie_shiftLowerQuarter_le (a : Fin 2) (v : unitInterval) :
    uTie a (shiftLowerQuarter v) ≤ 23 / 32 := by
  dsimp [uTie, quadUtilTie, shiftLowerQuarter]
  have hv₀ : 0 ≤ (v : ℝ) := v.2.1
  have hv₁ : (v : ℝ) ≤ 1 := v.2.2
  nlinarith

private lemma uTie_shiftUpperQuarter_ge (a : Fin 2) (v : unitInterval) :
    (31 / 32 : ℝ) ≤ uTie a (shiftUpperTie (1 / 4) (by norm_num) (by norm_num) v) := by
  dsimp [uTie, quadUtilTie, shiftUpperTie]
  have hv₀ : 0 ≤ (v : ℝ) := v.2.1
  have hv₁ : (v : ℝ) ≤ 1 := v.2.2
  nlinarith

private noncomputable def φTie (a : Fin 2) : unitInterval → unitInterval :=
  if a = tieLearnAction then shiftUpperTie (1 / 4) (by norm_num) (by norm_num)
  else shiftLowerQuarter

private lemma measurable_φTie (a : Fin 2) : Measurable (φTie a) := by
  dsimp [φTie]
  split_ifs
  · exact measurable_shiftUpperTie (1 / 4) (by norm_num) (by norm_num)
  · exact measurable_shiftLowerQuarter

private noncomputable def truncHalf (v : unitInterval) : unitInterval := by
  classical
  exact if (v : ℝ) < 1 / 2 then 0 else v

private lemma measurable_truncHalf : Measurable truncHalf := by
  classical
  have heq : truncHalf = fun v : unitInterval ↦ if (v : ℝ) < 1 / 2 then 0 else v := rfl
  rw [heq]
  exact Measurable.ite
    (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const measurable_id

private lemma uTie_truncHalf_le (a : Fin 2) (v : unitInterval) :
    uTie a (truncHalf v) ≤ uTie a v := by
  classical
  dsimp [uTie, quadUtilTie, truncHalf]
  split_ifs with hv
  · simp only [Icc.coe_zero]
    nlinarith [v.2.1, v.2.2]
  · exact le_rfl

private noncomputable def pHatTie (a : Fin 2) : Kernel Unit unitInterval :=
  if a = tieLearnAction then Kernel.const Unit (volume : Measure unitInterval)
  else Kernel.const Unit ((volume : Measure unitInterval).map truncHalf)

private instance instIsMarkovKernelPHatTie (a : Fin 2) : IsMarkovKernel (pHatTie a) := by
  dsimp [pHatTie]
  split_ifs
  · infer_instance
  · have _ : IsProbabilityMeasure ((volume : Measure unitInterval).map truncHalf) :=
      (Measure.isProbabilityMeasure_map_iff measurable_truncHalf.aemeasurable).mpr inferInstance
    infer_instance

private lemma gamma_hatTie_learn {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Unit) :
    gamma (liftActionOutcomeKernel pHatTie) uTie 1 x t tieLearnAction =
      1 - (1 / 2) * t ^ 2 := by
  rw [gamma_liftActionOutcomeKernel pHatTie measurable_uTie 1 x t tieLearnAction]
  dsimp [pHatTie]
  simp only [↓reduceIte, Kernel.const_apply]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · exact upperQuantileVal_quadUtilTie (by norm_num) le_rfl ⟨ht_pos, ht.2⟩

private lemma gamma_hatTie_fav_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Unit) :
    gamma (liftActionOutcomeKernel pHatTie) uTie 1 x t tieFavAction ≤
      1 - (1 / 2) * t ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [gamma_def, sub_zero, upperQuantileVal_one]; norm_num
  · rw [← gamma_hatTie_learn ht x,
      gamma_liftActionOutcomeKernel pHatTie measurable_uTie 1 x t tieFavAction,
      gamma_liftActionOutcomeKernel pHatTie measurable_uTie 1 x t tieLearnAction]
    dsimp [pHatTie]
    simp only [tieLearnAction_ne_tieFavAction.symm, ↓reduceIte, Kernel.const_apply]
    let μ₀ : Measure ℝ := ((volume : Measure unitInterval).map truncHalf).map (uTie tieFavAction)
    let μ₁ : Measure ℝ := (volume : Measure unitInterval).map (uTie tieLearnAction)
    have hμ₀_eq : μ₀ = (volume : Measure unitInterval).map (uTie tieFavAction ∘ truncHalf) :=
      Measure.map_map (measurable_uTie _) measurable_truncHalf
    have hμ₀_prob : IsProbabilityMeasure μ₀ := by
      rw [hμ₀_eq]
      exact (Measure.isProbabilityMeasure_map_iff
        ((measurable_uTie _).comp measurable_truncHalf).aemeasurable).mpr inferInstance
    have hμ₁_prob : IsProbabilityMeasure μ₁ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_uTie _).aemeasurable).mpr inferInstance
    have hsupp₀ : ∀ᵐ z ∂μ₀, z ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      rw [hμ₀_eq]
      exact (ae_map_iff (p := fun z ↦ z ∈ Set.Icc (1 / 2 : ℝ) 1)
        ((measurable_uTie _).comp measurable_truncHalf).aemeasurable measurableSet_Icc).mpr
        (ae_of_all _ fun v ↦ ⟨uTie_min _ _, uTie_max _ _⟩)
    have hsupp₁ : ∀ᵐ z ∂μ₁, z ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      (ae_map_iff (p := fun z ↦ z ∈ Set.Icc (1 / 2 : ℝ) 1)
        (measurable_uTie _).aemeasurable measurableSet_Icc).mpr
        (ae_of_all _ fun v ↦ ⟨uTie_min _ _, uTie_max _ _⟩)
    have hlt1 : 1 - t < 1 := by linarith
    rw [upperQuantileVal_of_lt_one μ₀ 1 hlt1, upperQuantileVal_of_lt_one μ₁ 1 hlt1]
    have hbdd₁ : BddAbove {z : ℝ | cdf μ₁ z ≤ 1 - t} :=
      ⟨1, fun z hz ↦ le_of_not_gt fun hz1 ↦ by
        have hz' : cdf μ₁ z ≤ 1 - t := hz
        have hcdf1 : cdf μ₁ 1 = 1 :=
          Measure.cdf_eq_one_of_ae_le μ₁ (hsupp₁.mono fun _ hw ↦ hw.2)
        have hmono := monotone_cdf μ₁ hz1.le
        linarith⟩
    have hne₀ : {z : ℝ | cdf μ₀ z ≤ 1 - t}.Nonempty := by
      refine ⟨0, ?_⟩
      change cdf μ₀ 0 ≤ 1 - t
      rw [Measure.cdf_eq_zero_of_ae_lt μ₀ (hsupp₀.mono fun z hz ↦ by linarith [hz.1])]
      linarith [ht.2]
    refine csSup_le_csSup hbdd₁ hne₀ fun z hz ↦ ?_
    change cdf μ₁ z ≤ 1 - t
    have hcdf_le : cdf μ₁ z ≤ cdf μ₀ z := by
      rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, hμ₀_eq,
        Measure.map_apply (measurable_uTie _) measurableSet_Iic,
        Measure.map_apply ((measurable_uTie _).comp measurable_truncHalf) measurableSet_Iic]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun v hv ↦ ?_)
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iic] at hv ⊢
      exact (uTie_truncHalf_le tieFavAction v).trans hv
    exact hcdf_le.trans hz

private lemma theta_hatTie {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Unit) :
    theta (liftActionOutcomeKernel pHatTie) uTie 1 x t = 1 - (1 / 2) * t ^ 2 := by
  let κ_hat := liftActionOutcomeKernel pHatTie
  refine le_antisymm ?_
    ((gamma_hatTie_learn ht x).symm ▸ gamma_le_theta κ_hat uTie 1 x t tieLearnAction)
  rw [theta_def, Finset.sup'_le_iff]
  intro a _
  rcases fin2_eq_fav_or_learn a with rfl | rfl
  · exact gamma_hatTie_fav_le ht x
  · exact (gamma_hatTie_learn ht x).le

private lemma gamma_hatTie_fav_eq_of_le_half {t : ℝ} (ht₀ : 0 ≤ t) (ht_half : t ≤ 1 / 2)
    (x : Unit) :
    gamma (liftActionOutcomeKernel pHatTie) uTie 1 x t tieFavAction =
      1 - (1 / 2) * t ^ 2 := by
  refine le_antisymm (gamma_hatTie_fav_le ⟨ht₀, by linarith⟩ x) ?_
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · rw [gamma_def, sub_zero, upperQuantileVal_one]; norm_num
  · rw [gamma_liftActionOutcomeKernel pHatTie measurable_uTie 1 x t tieFavAction]
    dsimp [pHatTie]
    simp only [tieLearnAction_ne_tieFavAction.symm, ↓reduceIte, Kernel.const_apply]
    have hm := (measurable_uTie tieFavAction).comp measurable_truncHalf
    rw [Measure.map_map (measurable_uTie tieFavAction) measurable_truncHalf]
    have _ : IsProbabilityMeasure
        ((volume : Measure unitInterval).map (uTie tieFavAction ∘ truncHalf)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    refine le_upperQuantileVal_of_measure_le _ ⟨ht₀, by linarith⟩ (by nlinarith) ?_
    change ENNReal.ofReal t ≤
      ((volume : Measure unitInterval).map (uTie tieFavAction ∘ truncHalf))
        (Set.Ici (1 - (1 / 2) * t ^ 2))
    rw [Measure.map_apply hm measurableSet_Ici]
    let u_pt : unitInterval := ⟨1 - t, ⟨by linarith, by linarith⟩⟩
    have hsub : Set.Ioi u_pt ⊆
        (uTie tieFavAction ∘ truncHalf) ⁻¹' Set.Ici (1 - (1 / 2) * t ^ 2) := fun v hv ↦ by
      classical
      have hv_gt : 1 - t < (v : ℝ) := Subtype.coe_lt_coe.mpr hv
      have hv_half : ¬ ((v : ℝ) < 1 / 2) := by linarith
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Ici, truncHalf, hv_half,
        ↓reduceIte, uTie, quadUtilTie]
      nlinarith [v.2.2]
    calc ENNReal.ofReal t
        = (volume : Measure unitInterval) (Set.Ioi u_pt) := by simp [u_pt]
      _ ≤ (volume : Measure unitInterval)
            ((uTie tieFavAction ∘ truncHalf) ⁻¹' Set.Ici (1 - (1 / 2) * t ^ 2)) :=
            measure_mono hsub

private lemma gamma_hatTie_fav_lt_at_threeQuarters (x : Unit) :
    gamma (liftActionOutcomeKernel pHatTie) uTie 1 x (3 / 4) tieFavAction <
      gamma (liftActionOutcomeKernel pHatTie) uTie 1 x (3 / 4) tieLearnAction := by
  rw [gamma_hatTie_learn ⟨by norm_num, by norm_num⟩ x]
  suffices hlt : gamma (liftActionOutcomeKernel pHatTie) uTie 1 x (3 / 4) tieFavAction < 9 / 16 by
    linarith
  by_contra hge
  push Not at hge
  rw [gamma_liftActionOutcomeKernel pHatTie measurable_uTie 1 x (3 / 4) tieFavAction] at hge
  dsimp [pHatTie] at hge
  simp only [tieLearnAction_ne_tieFavAction.symm, ↓reduceIte, Kernel.const_apply] at hge
  have hm := (measurable_uTie tieFavAction).comp measurable_truncHalf
  let μ₀ := (volume : Measure unitInterval).map (uTie tieFavAction ∘ truncHalf)
  have hmap_eq : ((volume : Measure unitInterval).map truncHalf).map (uTie tieFavAction) = μ₀ :=
    Measure.map_map (measurable_uTie tieFavAction) measurable_truncHalf
  rw [hmap_eq] at hge
  have _ : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hsupp₀ : ∀ᵐ z ∂μ₀, z ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    (ae_map_iff (p := fun z ↦ z ∈ Set.Icc (1 / 2 : ℝ) 1) hm.aemeasurable measurableSet_Icc).mpr
      (ae_of_all _ fun v ↦ ⟨uTie_min _ _, uTie_max _ _⟩)
  let u_third : unitInterval := ⟨1 / 3, by norm_num⟩
  have hsub : Set.Iic u_third ⊆
      (uTie tieFavAction ∘ truncHalf) ⁻¹' Set.Iio (upperQuantileVal μ₀ 1 (1 - 3 / 4)) := by
    intro v hv
    classical
    have hv_le : (v : ℝ) ≤ 1 / 3 := Subtype.coe_le_coe.mpr hv
    have hv_lt : (v : ℝ) < 1 / 2 := by linarith
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iio, truncHalf, hv_lt, ↓reduceIte,
      uTie, quadUtilTie, Icc.coe_zero]
    linarith
  have hvol : ENNReal.ofReal (1 / 3) ≤ μ₀ (Set.Iio (upperQuantileVal μ₀ 1 (1 - 3 / 4))) := by
    rw [Measure.map_apply hm measurableSet_Iio]
    calc ENNReal.ofReal (1 / 3)
        = (volume : Measure unitInterval) (Set.Iic u_third) := by simp [u_third]
      _ ≤ _ := measure_mono hsub
  have hlt_q : μ₀ (Set.Iio (upperQuantileVal μ₀ 1 (1 - 3 / 4))) ≤ ENNReal.ofReal (1 - 3 / 4) :=
    measure_lt_upperQuantileVal_le μ₀ hsupp₀ ⟨by norm_num, by norm_num⟩
  have hbad : (1 / 3 : ℝ) ≤ 1 - 3 / 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hvol.trans hlt_q)
  linarith

private lemma theta_trueTie {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Unit) :
    theta (condDistrib (fun ω : TieSampleSpace ↦ fun a' ↦ φTie a' ((ω none).2 a'))
      (fun _ : TieSampleSpace ↦ ()) tieSampleLaw) uTie 1 x t = 1 - (1 / 32) * t ^ 2 := by
  let κ := condDistrib (fun ω : TieSampleSpace ↦ fun a' ↦ φTie a' ((ω none).2 a'))
    (fun _ : TieSampleSpace ↦ ()) tieSampleLaw
  have hcond := condUtilDist_condDistrib_tieSampleTest measurable_φTie measurable_uTie x
  have hγ_learn : gamma κ uTie 1 x t tieLearnAction = 1 - (1 / 32) * t ^ 2 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [gamma_def, sub_zero, upperQuantileVal_one]; norm_num
    · rw [gamma_def, hcond tieLearnAction]
      dsimp [φTie, uTie]
      simp only [↓reduceIte]
      rw [Measure.map_map (measurable_quadUtilTie 1 (1 / 2))
        (measurable_shiftUpperTie (1 / 4) (by norm_num) (by norm_num)),
        quadUtilTie_comp_shiftUpperTie 1 (1 / 2) (1 / 4)]
      have hq := upperQuantileVal_quadUtilTie (c := 1) (d := (1 / 2) * (1 / 4) ^ 2) (u_max := 1)
        (by norm_num) le_rfl ⟨ht_pos, ht.2⟩
      linarith
  refine le_antisymm ?_ (hγ_learn ▸ gamma_le_theta κ uTie 1 x t tieLearnAction)
  rw [theta_def, Finset.sup'_le_iff]
  intro a _
  rcases fin2_eq_fav_or_learn a with rfl | rfl
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [gamma_def, sub_zero, upperQuantileVal_one]; norm_num
    · rw [gamma_def, hcond tieFavAction]
      dsimp [φTie]
      simp only [tieLearnAction_ne_tieFavAction.symm, ↓reduceIte]
      have hm := (measurable_uTie tieFavAction).comp measurable_shiftLowerQuarter
      let μ_fav := (volume : Measure unitInterval).map (uTie tieFavAction ∘ shiftLowerQuarter)
      have hmap_eq :
          ((volume : Measure unitInterval).map shiftLowerQuarter).map (uTie tieFavAction) =
          μ_fav :=
        Measure.map_map (measurable_uTie tieFavAction) measurable_shiftLowerQuarter
      rw [hmap_eq]
      have _ : IsProbabilityMeasure μ_fav :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
      have hsupp : ∀ᵐ z ∂μ_fav, z ∈ Set.Icc (1 / 2 : ℝ) (23 / 32) :=
        (ae_map_iff (p := fun z ↦ z ∈ Set.Icc (1 / 2 : ℝ) (23 / 32))
          hm.aemeasurable measurableSet_Icc).mpr
          (ae_of_all _ fun v ↦ ⟨uTie_min _ _, uTie_shiftLowerQuarter_le _ v⟩)
      have hlt1 : 1 - t < 1 := by linarith
      rw [upperQuantileVal_of_lt_one μ_fav 1 hlt1]
      have hne : {z : ℝ | cdf μ_fav z ≤ 1 - t}.Nonempty := by
        refine ⟨0, ?_⟩
        change cdf μ_fav 0 ≤ 1 - t
        rw [Measure.cdf_eq_zero_of_ae_lt μ_fav (hsupp.mono fun z hz ↦ by linarith [hz.1])]
        linarith [ht.2]
      have hle_23 : sSup {z : ℝ | cdf μ_fav z ≤ 1 - t} ≤ 23 / 32 := by
        refine csSup_le hne fun z hz ↦ le_of_not_gt fun hgt ↦ ?_
        have hz' : cdf μ_fav z ≤ 1 - t := hz
        have hcdf1 : cdf μ_fav (23 / 32) = 1 :=
          Measure.cdf_eq_one_of_ae_le μ_fav (hsupp.mono fun _ hw ↦ hw.2)
        have hmono := monotone_cdf μ_fav hgt.le
        linarith
      nlinarith [ht.2]
  · exact hγ_learn.le

private lemma learnedPolicy_hatTie {n_learn : ℕ} (hn : 0 < n_learn)
    (X_learn : Fin n_learn → Unit) (x : Unit) :
    learnedPolicy (liftActionOutcomeKernel pHatTie) uTie 1
      (learnedBeta (liftActionOutcomeKernel pHatTie) uTie 1 (1 / 4) X_learn) x =
      tieLearnAction := by
  let κ_hat := liftActionOutcomeKernel pHatTie
  have hg_eq : ∀ b : ℝ, 0 ≤ b → gOpt κ_hat uTie 1 () b = min 1 b := fun b hb ↦ by
    have h := gOpt_eq_of_quadThetaTie κ_hat () measurable_uTie uTie_min uTie_max
      (D := 1 / 2) (by norm_num) (fun s hs ↦ theta_hatTie hs ()) hb
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simpa [h2] using h
  have hemp_eq : ∀ b : ℝ, 0 ≤ b →
      empiricalMeanCoverage κ_hat uTie 1 X_learn b = min 1 b := fun b hb ↦ by
    rw [empiricalMeanCoverage_def]
    have h_eq : ∀ j : Fin n_learn, X_learn j = () := fun _ ↦ rfl
    simp_rw [h_eq, hg_eq b hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn_ne : (n_learn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  set β_hat := learnedBeta κ_hat uTie 1 (1 / 4) X_learn
  have hβ_nonneg := learnedBeta_nonneg κ_hat uTie 1 (1 / 4) X_learn
  have hβ_le : β_hat ≤ 3 / 4 := by
    rw [learnedBeta_le_iff κ_hat measurable_uTie uTie_min uTie_max
      (by norm_num : (0 : ℝ) < 1 / 4) hn X_learn (by norm_num : (0 : ℝ) ≤ 3 / 4),
      hemp_eq (3 / 4) (by norm_num)]
    norm_num
  have hβ_ge : (3 / 4 : ℝ) ≤ β_hat := by
    have hatt := learnedBeta_attains κ_hat measurable_uTie uTie_min uTie_max
      (by norm_num : (0 : ℝ) < 1 / 4) hn X_learn
    rw [hemp_eq β_hat hβ_nonneg] at hatt
    have hmin_le : min 1 β_hat ≤ β_hat := min_le_right 1 β_hat
    linarith
  have hβ_eq : β_hat = 3 / 4 := le_antisymm hβ_le hβ_ge
  have hcov_eq : learnedCoverage κ_hat uTie 1 β_hat x = 3 / 4 := by
    cases x
    rw [learnedCoverage_def, hβ_eq, hg_eq (3 / 4) (by norm_num)]
    norm_num
  rw [learnedPolicy_def, hcov_eq, optAction_def]
  refine finiteArgmax_eq_of_strict_max fun a ha ↦ ?_
  rcases fin2_eq_fav_or_learn a with rfl | rfl
  · exact gamma_hatTie_fav_lt_at_threeQuarters x
  · exact absurd rfl ha

/-- **Counterexample to canonical set-only tie-breaking `piRA` under Step 3 calibration shift**:
There exists an instance with `n_learn = 1` and `m = 3` satisfying every standing and local
hypothesis of Section 4 (strict concavity and unique Lagrangian maximizers for all `x` and all
`β ≥ 0` under both the true conditional law and the fitted Markov model, bounded measurable
utilities, strictly positive known propensities, and strictly unique Step 2 maximizer `aHat`) on
which `pcRacpBetaStar` and `pcRacpBetaFullMax` are finite (`< ⊤`) with probability `343/512`, yet
canonical `piRA` on both `pcRacpFullSet` and `pcRacpSet` achieves marginal coverage
`≤ 169/512 < 3/4 = 1 - α`, whereas `piRAPref` achieves marginal coverage `≥ ENNReal.ofReal (1 - α)`.
-/
theorem counterexample_pcRacp_tie_breaking_mismatch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (P_XY : Measure (Unit × (Fin 2 → unitInterval))) (_ : IsProbabilityMeasure P_XY)
      (P_hat : Fin 2 → Kernel Unit unitInterval) (_ : ∀ a, IsMarkovKernel (P_hat a))
      (u : Fin 2 → unitInterval → ℝ) (u_min u_max α : ℝ)
      (π_b : Unit → Fin 2 → ℝ≥0)
      (X_learn : Fin 1 → Ω → Unit)
      (Z_cal : Fin 3 → Ω → Unit × Fin 2 × unitInterval)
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
      (∀ i : Fin 3, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P) ∧
      HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P ∧
      (∀ x, ∀ β : ℝ, 0 ≤ β →
        (maximizerSet (condDistrib Y_test X_test P) u u_max x β).Subsingleton) ∧
      (∀ x, ∀ β : ℝ, 0 ≤ β → (maximizerSet κ_hat u u_max x β).Subsingleton) ∧
      (∀ ω x, ∀ a ≠ aHat ω x,
        gamma κ_hat u u_max x (learnedCoverage κ_hat u u_max (β_hat ω) x) a <
          gamma κ_hat u u_max x (learnedCoverage κ_hat u u_max (β_hat ω) x) (aHat ω x)) ∧
      ENNReal.ofReal (343 / 512) ≤
        P {ω | pcRacpBetaStar κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω) (X_test ω) < ⊤} ∧
      P {ω | let C := pcRacpFullSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
             let a_sel := piRA u u_max C (X_test ω)
             Y_test ω a_sel ∈ C (X_test ω) a_sel} < ENNReal.ofReal (1 - α) ∧
      P {ω | let C := pcRacpSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
             let a_sel := piRA u u_max C (X_test ω)
             Y_test ω a_sel ∈ C (X_test ω) a_sel} < ENNReal.ofReal (1 - α) ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpFullSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} ∧
      ENNReal.ofReal (1 - α) ≤ P {ω |
        let C := pcRacpSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
        let a_sel := piRAPref u u_max (aHat ω) C (X_test ω)
        Y_test ω a_sel ∈ C (X_test ω) a_sel} := by
  let P_XY := tiePotentialLaw φTie
  have hP_XY_prob : IsProbabilityMeasure P_XY :=
    isProbabilityMeasure_tiePotentialLaw measurable_φTie
  let π_b := tiePropensity tieLearnAction (7 / 8) (by norm_num) (by norm_num)
  let X_learn : Fin 1 → TieSampleSpace → Unit := fun _ _ ↦ ()
  let Z_cal : Fin 3 → TieSampleSpace → Unit × Fin 2 × unitInterval :=
    fun i ω ↦ tieRawCalibObs φTie tieFavAction tieLearnAction (7 / 8) (ω (some i))
  let X_test : TieSampleSpace → Unit := fun _ ↦ ()
  let Y_test : TieSampleSpace → Fin 2 → unitInterval := fun ω a ↦ φTie a ((ω none).2 a)
  refine ⟨TieSampleSpace, inferInstance, tieSampleLaw, inferInstance,
    P_XY, hP_XY_prob, pHatTie, inferInstance, uTie, 1 / 2, 1, 1 / 4, π_b,
    X_learn, Z_cal, X_test, Y_test, ?_⟩
  let κ_hat := liftActionOutcomeKernel pHatTie
  have hZ_meas : ∀ i, Measurable (Z_cal i) := fun i ↦
    (measurable_tieRawCalibObs measurable_φTie tieFavAction tieLearnAction (7 / 8)).comp
      (measurable_pi_apply (some i))
  have hY_meas : ∀ a, Measurable fun ω ↦ Y_test ω a := fun a ↦
    (measurable_φTie a).comp ((measurable_pi_apply a).comp
      (measurable_snd.comp (measurable_pi_apply none)))
  have hindep_learn : IndepFun (fun ω j ↦ X_learn j ω)
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) tieSampleLaw :=
    indepFun_const_left (fun _ : Fin 1 ↦ ()) _
  have hindep_cal :=
    iIndepFun_tieSampleCalibAndTest measurable_φTie tieFavAction tieLearnAction (7 / 8)
  have hcal_law : ∀ i : Fin 3, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) tieSampleLaw :=
    fun i ↦ hasLaw_tieSampleCalib measurable_φTie tieLearnAction_ne_tieFavAction
      (by norm_num) (by norm_num) i
  have htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY tieSampleLaw :=
    hasLaw_tieSampleTest measurable_φTie
  have huniq_true : ∀ x, ∀ β : ℝ, 0 ≤ β →
      (maximizerSet (condDistrib Y_test X_test tieSampleLaw) uTie 1 x β).Subsingleton :=
    fun x _ hβ ↦ subsingleton_maximizerSet_of_quadThetaTie
      (condDistrib Y_test X_test tieSampleLaw) x measurable_uTie uTie_min uTie_max
      (by norm_num) (fun s hs ↦ theta_trueTie hs x) hβ
  have huniq_hat : ∀ x, ∀ β : ℝ, 0 ≤ β →
      (maximizerSet κ_hat uTie 1 x β).Subsingleton :=
    fun x _ hβ ↦ subsingleton_maximizerSet_of_quadThetaTie κ_hat x measurable_uTie uTie_min
      uTie_max (by norm_num) (fun s hs ↦ theta_hatTie hs x) hβ
  have hπ_sum : ∀ x, ∑ a : Fin 2, π_b x a = 1 :=
    tiePropensity_sum tieLearnAction_ne_tieFavAction (by norm_num) (by norm_num)
  have hπ_pos : ∀ x a, 0 < π_b x a :=
    tiePropensity_pos (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num)
  have hcov_repaired := pcRacp_algorithm1_fixedModel_coverage (π_b := π_b) zero_lt_one P_XY κ_hat
    measurable_uTie uTie_min uTie_max (fun _ ↦ measurable_const)
    hπ_sum hπ_pos (fun _ ↦ measurable_const) hZ_meas measurable_const hY_meas
    hindep_learn hindep_cal hcal_law htest_law (by norm_num : (0 : ℝ) < 1 / 4)
  have hg_eq : ∀ b : ℝ, 0 ≤ b → gOpt κ_hat uTie 1 () b = min 1 b := fun b hb ↦ by
    have h := gOpt_eq_of_quadThetaTie κ_hat () measurable_uTie uTie_min uTie_max
      (D := 1 / 2) (by norm_num) (fun s hs ↦ theta_hatTie hs ()) hb
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simpa [h2] using h
  have haHat_eq : ∀ ω, (fun x ↦ learnedPolicy κ_hat uTie 1
      (learnedBeta κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω)) x) = fun _ ↦ tieLearnAction :=
    fun ω ↦ funext fun x ↦ learnedPolicy_hatTie zero_lt_one (fun j ↦ X_learn j ω) x
  have hstrict_step2 : ∀ ω x, ∀ a ≠ learnedPolicy κ_hat uTie 1
      (learnedBeta κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω)) x,
      gamma κ_hat uTie 1 x
        (learnedCoverage κ_hat uTie 1
          (learnedBeta κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω)) x) a <
      gamma κ_hat uTie 1 x
        (learnedCoverage κ_hat uTie 1
          (learnedBeta κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω)) x)
        (learnedPolicy κ_hat uTie 1
          (learnedBeta κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω)) x) := by
    intro ω x a ha
    rw [learnedPolicy_hatTie zero_lt_one _ x] at ha ⊢
    have hβ_eq : learnedBeta κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω) = 3 / 4 := by
      apply le_antisymm
      · rw [learnedBeta_le_iff κ_hat measurable_uTie uTie_min uTie_max
          (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one _ (by norm_num : (0 : ℝ) ≤ 3 / 4),
          empiricalMeanCoverage_def, Fin.sum_univ_one, Nat.cast_one, div_one]
        change (1 : ℝ) - 1 / 4 ≤ gOpt κ_hat uTie 1 () (3 / 4)
        rw [hg_eq (3 / 4) (by norm_num)]; norm_num
      · have hatt := learnedBeta_attains κ_hat measurable_uTie uTie_min uTie_max
          (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one (fun j ↦ X_learn j ω)
        have hnn := learnedBeta_nonneg κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω)
        rw [empiricalMeanCoverage_def, Fin.sum_univ_one, Nat.cast_one, div_one] at hatt
        change (1 : ℝ) - 1 / 4 ≤ gOpt κ_hat uTie 1 () _ at hatt
        rw [hg_eq _ hnn] at hatt
        have hle := min_le_right 1 (learnedBeta κ_hat uTie 1 (1 / 4) (fun j ↦ X_learn j ω))
        linarith
    cases x
    rw [learnedCoverage_def, hβ_eq, hg_eq (3 / 4) (by norm_num)]
    have hmin_eq : min (1 : ℝ) (3 / 4) = 3 / 4 := by norm_num
    rw [hmin_eq]
    rcases fin2_eq_fav_or_learn a with rfl | rfl
    · exact gamma_hatTie_fav_lt_at_threeQuarters ()
    · exact absurd rfl ha
  let p_pt : unitInterval := ⟨7 / 8, by norm_num⟩
  let S_act : Set RawCoordTie := Set.Iic p_pt ×ˢ Set.univ
  have hS_act_meas : MeasurableSet S_act := measurableSet_Iic.prod MeasurableSet.univ
  let E_all1 : Set TieSampleSpace := ⋂ i : Fin 3, (fun ω : TieSampleSpace ↦ ω (some i)) ⁻¹' S_act
  have hE_all1_meas : MeasurableSet E_all1 :=
    MeasurableSet.iInter fun i ↦ hS_act_meas.preimage (measurable_pi_apply (some i))
  have hP_E_all1 : tieSampleLaw E_all1 = ENNReal.ofReal (343 / 512) := by
    have hindep_coord : iIndepFun (fun (o : Option (Fin 3)) (ω : TieSampleSpace) ↦ ω o)
        tieSampleLaw :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    let emb : Fin 3 ↪ Option (Fin 3) := ⟨some, Option.some_injective _⟩
    let sets : Option (Fin 3) → Set RawCoordTie := fun _ ↦ S_act
    have hinter_eq : E_all1 =
        ⋂ o ∈ (Finset.univ : Finset (Fin 3)).map emb,
          (fun ω : TieSampleSpace ↦ ω o) ⁻¹' sets o := by
      ext ω
      simp [E_all1, sets, emb]
    rw [hinter_eq,
      hindep_coord.measure_inter_preimage_eq_mul _ (fun _ _ ↦ hS_act_meas),
      Finset.prod_map]
    have h_each : ∀ i : Fin 3,
        tieSampleLaw ((fun ω : TieSampleSpace ↦ ω (some i)) ⁻¹' S_act) =
          ENNReal.ofReal (7 / 8) := fun i ↦ by
      rw [← Measure.map_apply (measurable_pi_apply (some i)) hS_act_meas,
        tieSampleLaw_map_eval (some i)]
      dsimp [rawCoordLawTie, S_act]
      rw [Measure.prod_prod, unitInterval.volume_Iic, measure_univ, mul_one]
    trans (∏ _i : Fin 3, ENNReal.ofReal (7 / 8))
    · exact Finset.prod_congr rfl fun i _ ↦ h_each i
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 7 / 8)]
      norm_num
  let w_nn : ℝ≥0 := (π_b () tieLearnAction)⁻¹
  have hw_val : (w_nn : ℝ) = 8 / 7 := by
    dsimp [w_nn, π_b, tiePropensity]
    simp only [↓reduceIte]
    change (7 / 8 : ℝ)⁻¹ = 8 / 7
    norm_num
  let w : ℝ≥0∞ := (w_nn : ℝ≥0∞)
  have hw_ofReal : w = ENNReal.ofReal (8 / 7) := by
    rw [← hw_val, ENNReal.ofReal_coe_nnreal]
  have h_on_E_all1 : ∀ ω ∈ E_all1,
      pcRacpBetaStar κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
        (fun i ↦ Z_cal i ω) () ≤ ENNReal.ofReal (1 / 2) ∧
      (let C_full := pcRacpFullSet κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
         (fun i ↦ Z_cal i ω)
       piRA uTie 1 C_full () = tieFavAction ∧ Y_test ω tieFavAction ∉ C_full () tieFavAction) ∧
      (let C_split := pcRacpSet κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
         (fun i ↦ Z_cal i ω)
       piRA uTie 1 C_split () = tieFavAction ∧
         Y_test ω tieFavAction ∉ C_split () tieFavAction) := by
    intro ω hω
    classical
    have hact_i : ∀ i : Fin 3, (Z_cal i ω).1 = () ∧ (Z_cal i ω).2.1 = tieLearnAction ∧
        (31 / 32 : ℝ) ≤ uTie tieLearnAction (Z_cal i ω).2.2 := fun i ↦ by
      have hi : ω (some i) ∈ S_act := Set.mem_iInter.mp hω i
      have hi_le : ((ω (some i)).1 : ℝ) ≤ 7 / 8 := Subtype.coe_le_coe.mpr hi.1
      have hraw : tieRawAction tieFavAction tieLearnAction (7 / 8) (ω (some i)) =
          tieLearnAction := by
        dsimp [tieRawAction]; simp [hi_le]
      refine ⟨rfl, ?_, ?_⟩
      · dsimp [Z_cal, tieRawCalibObs]; exact hraw
      · dsimp [Z_cal, tieRawCalibObs]
        rw [hraw]
        dsimp [φTie]
        simp only [↓reduceIte]
        exact uTie_shiftUpperQuarter_ge tieLearnAction _
    have hsel_i : ∀ i : Fin 3, pcRacpSel (fun _ ↦ tieLearnAction) (Z_cal i ω) :=
      fun i ↦ (pcRacpSel_def _ _).mpr (hact_i i).2.1
    have hw_i : ∀ i : Fin 3,
        (propensityWeight π_b (fun _ ↦ tieLearnAction) (Z_cal i ω) : ℝ≥0∞) = w := fun i ↦ by
      rw [propensityWeight_def, (hact_i i).1]
    set bStar := pcRacpBetaStar κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
      (fun i ↦ Z_cal i ω) ()
    have hbStar_le : bStar ≤ ENNReal.ofReal (1 / 2) := by
      rw [pcRacpBetaStar_le_iff_of_ne_top κ_hat measurable_uTie uTie_min uTie_max
        π_b (fun _ ↦ tieLearnAction) (1 / 4) (fun i ↦ Z_cal i ω) () ENNReal.ofReal_ne_top]
      have hrel_half : ∀ i : Fin 3,
          pcRacpRel κ_hat uTie 1 (Z_cal i ω) (ENNReal.ofReal (1 / 2)) := fun i ↦ by
        rw [pcRacpRel_def]; right
        rw [calibScore_def, (hact_i i).1, (hact_i i).2.1,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
          hg_eq (1 / 2) (by norm_num)]
        have hmin_half : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
        rw [hmin_half, theta_hatTie ⟨by norm_num, by norm_num⟩ ()]
        linarith [(hact_i i).2.2]
      simp only [hsel_i, hrel_half, and_self, ↓reduceIte, hw_i]
      change ENNReal.ofReal (1 - 1 / 4) * ((∑ _i : Fin 3, w) + w) ≤ ∑ _i : Fin 3, w
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, hw_ofReal]
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hbStar_ne : bStar ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbStar_le
    have hbStar_toReal_le : bStar.toReal ≤ 1 / 2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbStar_le
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    set b0 := pcRacpBetaFullMax κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
      (fun i ↦ Z_cal i ω) ()
    have hb0_le_bStar : b0 ≤ bStar :=
      pcRacpBetaFullMax_le_pcRacpBetaStar κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
        (fun i ↦ Z_cal i ω) ()
    have hb0_ne : b0 ≠ ⊤ := ne_top_of_le_ne_top hbStar_ne hb0_le_bStar
    have hb0_eq_bStar : b0 = bStar := by
      refine le_antisymm hb0_le_bStar ?_
      have hbFull0_le : pcRacpBetaFull κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
          (fun i ↦ Z_cal i ω) () 0 ≤ b0 :=
        pcRacpBetaFull_le_pcRacpBetaFullMax _ _ _ _ _ _ _ _ 0
      rw [pcRacpBetaFull_le_iff_of_nonneg κ_hat measurable_uTie uTie_min uTie_max
        π_b (fun _ ↦ tieLearnAction) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (fun i ↦ Z_cal i ω) () 0 b0] at hbFull0_le
      have hnot_zero : ¬ pcRacpRel κ_hat uTie 1 ((), tieLearnAction, 0) b0 := by
        rw [pcRacpRel_def]
        rintro (htop | hsc)
        · exact hb0_ne htop
        · rw [calibScore_def, hg_eq b0.toReal (@ENNReal.toReal_nonneg b0)] at hsc
          have hb0_half : b0.toReal ≤ 1 / 2 :=
            (ENNReal.toReal_mono hbStar_ne hb0_le_bStar).trans hbStar_toReal_le
          have hmin_b0 : min (1 : ℝ) b0.toReal = b0.toReal :=
            min_eq_right (by linarith)
          rw [hmin_b0, theta_hatTie (t := b0.toReal)
            ⟨@ENNReal.toReal_nonneg b0, by linarith⟩ ()] at hsc
          dsimp [uTie, quadUtilTie] at hsc
          nlinarith [@ENNReal.toReal_nonneg b0]
      simp only [hnot_zero, ↓reduceIte, add_zero] at hbFull0_le
      exact (pcRacpBetaStar_le_iff_of_ne_top κ_hat measurable_uTie uTie_min uTie_max
        π_b (fun _ ↦ tieLearnAction) (1 / 4) (fun i ↦ Z_cal i ω) () hb0_ne).mpr hbFull0_le
    let C_split := pcRacpSet κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
      (fun i ↦ Z_cal i ω)
    let C_full := pcRacpFullSet κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
      (fun i ↦ Z_cal i ω)
    have htStar_eq : gOpt κ_hat uTie 1 () bStar.toReal = bStar.toReal := by
      rw [hg_eq bStar.toReal (@ENNReal.toReal_nonneg bStar)]
      exact min_eq_right (by linarith)
    have hsplit_sets_eq : C_split () tieFavAction = C_split () tieLearnAction := by
      dsimp only [C_split]
      rw [pcRacpSet_of_ne_of_ne_top (aHat := fun _ ↦ tieLearnAction) _ _ _ _ _ _
          tieLearnAction_ne_tieFavAction.symm hbStar_ne,
        pcRacpSet_aHat_of_ne_top (aHat := fun _ ↦ tieLearnAction) _ _ _ _ _ _ hbStar_ne]
      change {y : unitInterval | gamma κ_hat uTie 1 ()
          (gOpt κ_hat uTie 1 () bStar.toReal) tieFavAction ≤ uTie tieFavAction y} =
        {y : unitInterval | theta κ_hat uTie 1 ()
          (gOpt κ_hat uTie 1 () bStar.toReal) ≤ uTie tieLearnAction y}
      rw [htStar_eq,
        gamma_hatTie_fav_eq_of_le_half (@ENNReal.toReal_nonneg bStar) hbStar_toReal_le (),
        theta_hatTie (t := bStar.toReal) ⟨@ENNReal.toReal_nonneg bStar, by linarith⟩ ()]
      rfl
    have hsplit_pi : piRA uTie 1 C_split () = tieFavAction := by
      rw [piRA_def]
      have hconst : (fun a : Fin 2 ↦ infUtility uTie 1 (C_split () a) a) =
          fun _ ↦ infUtility uTie 1 (C_split () tieFavAction) tieFavAction := by
        ext a
        rcases fin2_eq_fav_or_learn a with rfl | rfl
        · rfl
        · rw [← hsplit_sets_eq, infUtility_def, infUtility_def]; rfl
      rw [hconst]
      exact finiteArgmax_const _ 0
    have hsplit_miss : Y_test ω tieFavAction ∉ C_split () tieFavAction := by
      dsimp only [C_split]
      rw [pcRacpSet_of_ne_of_ne_top (aHat := fun _ ↦ tieLearnAction) _ _ _ _ _ _
        tieLearnAction_ne_tieFavAction.symm hbStar_ne]
      simp only [Set.mem_ofPred_eq, not_le]
      change uTie tieFavAction (Y_test ω tieFavAction) <
        gamma κ_hat uTie 1 () (gOpt κ_hat uTie 1 () bStar.toReal) tieFavAction
      rw [htStar_eq,
        gamma_hatTie_fav_eq_of_le_half (@ENNReal.toReal_nonneg bStar) hbStar_toReal_le ()]
      have hy_le : uTie tieFavAction (Y_test ω tieFavAction) ≤ 23 / 32 := by
        dsimp [Y_test, φTie]
        simp only [tieLearnAction_ne_tieFavAction.symm, ↓reduceIte]
        exact uTie_shiftLowerQuarter_le _ _
      nlinarith [@ENNReal.toReal_nonneg bStar]
    have hfull_miss : Y_test ω tieFavAction ∉ C_full () tieFavAction := fun hmem ↦
      hsplit_miss (pcRacpFullSet_subset_pcRacpSet κ_hat measurable_uTie uTie_min uTie_max
        π_b (fun _ ↦ tieLearnAction) (1 / 4) (fun i ↦ Z_cal i ω) () tieFavAction hmem)
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin 3 ↦ uTie tieLearnAction (Z_cal i ω).2.2)
    let y_min : unitInterval := (Z_cal i₀ ω).2.2
    have hy_min_le : ∀ i : Fin 3,
        uTie tieLearnAction y_min ≤ uTie tieLearnAction (Z_cal i ω).2.2 := fun i ↦ by
      dsimp [y_min]
      rw [← hi₀_eq]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    have hy_min_mem : y_min ∈ C_full () tieLearnAction := by
      rw [mem_pcRacpFullSet_aHat_iff]
      set b_y := pcRacpBetaFull κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
        (fun i ↦ Z_cal i ω) () y_min
      have hb_y_mem : pcRacpBetaFull κ_hat uTie 1 π_b (fun _ ↦ tieLearnAction) (1 / 4)
          (fun i ↦ Z_cal i ω) () y_min ≤ b_y := le_rfl
      rw [pcRacpBetaFull_le_iff_of_nonneg κ_hat measurable_uTie uTie_min uTie_max
        π_b (fun _ ↦ tieLearnAction) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (fun i ↦ Z_cal i ω) () y_min b_y] at hb_y_mem
      by_contra hnot_rel
      have hi₀_not : ¬ pcRacpRel κ_hat uTie 1 (Z_cal i₀ ω) b_y := by
        have hz_eq : Z_cal i₀ ω = ((), tieLearnAction, y_min) :=
          Prod.ext (hact_i i₀).1 (Prod.ext (hact_i i₀).2.1 rfl)
        rwa [hz_eq]
      simp only [hsel_i, true_and, hw_i, hnot_rel, ↓reduceIte, add_zero] at hb_y_mem
      change ENNReal.ofReal (1 - 1 / 4) * ((∑ _i : Fin 3, w) + w) ≤
        ∑ i : Fin 3, if pcRacpRel κ_hat uTie 1 (Z_cal i ω) b_y then w else 0 at hb_y_mem
      have hsum_le_2w :
          (∑ i : Fin 3, if pcRacpRel κ_hat uTie 1 (Z_cal i ω) b_y then w else 0) ≤ 2 * w := by
        rw [Fin.sum_univ_three]
        rcases (by fin_cases i₀ <;> simp : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) with rfl | rfl | rfl
        · simp only [hi₀_not, ↓reduceIte, zero_add]
          calc (if pcRacpRel κ_hat uTie 1 (Z_cal 1 ω) b_y then w else 0) +
                (if pcRacpRel κ_hat uTie 1 (Z_cal 2 ω) b_y then w else 0)
              ≤ w + w := add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)
            _ = 2 * w := (two_mul w).symm
        · simp only [hi₀_not, ↓reduceIte, add_zero]
          calc (if pcRacpRel κ_hat uTie 1 (Z_cal 0 ω) b_y then w else 0) +
                (if pcRacpRel κ_hat uTie 1 (Z_cal 2 ω) b_y then w else 0)
              ≤ w + w := add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)
            _ = 2 * w := (two_mul w).symm
        · simp only [hi₀_not, ↓reduceIte, add_zero]
          calc (if pcRacpRel κ_hat uTie 1 (Z_cal 0 ω) b_y then w else 0) +
                (if pcRacpRel κ_hat uTie 1 (Z_cal 1 ω) b_y then w else 0)
              ≤ w + w := add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)
            _ = 2 * w := (two_mul w).symm
      have h3w_le_2w := hb_y_mem.trans hsum_le_2w
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, hw_ofReal] at h3w_le_2w
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)] at h3w_le_2w
      have hbad := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h3w_le_2w
      norm_num at hbad
    have hy_min_le_theta : uTie tieLearnAction y_min ≤
        theta κ_hat uTie 1 () (gOpt κ_hat uTie 1 () b0.toReal) := by
      rw [hb0_eq_bStar, htStar_eq,
        theta_hatTie (t := bStar.toReal) ⟨@ENNReal.toReal_nonneg bStar, by linarith⟩ ()]
      by_contra hgt
      push Not at hgt
      have hb_pos : 0 < bStar.toReal := by
        by_contra hle0
        have heq0 : bStar.toReal = 0 :=
          le_antisymm (not_lt.mp hle0) (@ENNReal.toReal_nonneg bStar)
        rw [heq0] at hgt
        have hy_le1 := uTie_max tieLearnAction y_min
        linarith
      let δ : ℝ := min (bStar.toReal / 2)
        ((uTie tieLearnAction y_min - (1 - (1 / 2) * bStar.toReal ^ 2)) / bStar.toReal)
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) hb_pos)
      let r : ℝ := bStar.toReal - δ
      have hr_nonneg : 0 ≤ r := by
        have hle : δ ≤ bStar.toReal / 2 := min_le_left _ _
        dsimp [r]; linarith
      have hr_lt : r < bStar.toReal := by dsimp [r]; linarith
      have hθ_r_le : 1 - (1 / 2) * r ^ 2 ≤ uTie tieLearnAction y_min := by
        have hδ_le : δ ≤ (uTie tieLearnAction y_min -
            (1 - (1 / 2) * bStar.toReal ^ 2)) / bStar.toReal := min_le_right _ _
        have hmul : δ * bStar.toReal ≤
            uTie tieLearnAction y_min - (1 - (1 / 2) * bStar.toReal ^ 2) :=
          (le_div_iff₀ hb_pos).mp hδ_le
        dsimp [r]
        nlinarith [sq_nonneg δ]
      have hbStar_le_r : bStar ≤ ENNReal.ofReal r := by
        rw [pcRacpBetaStar_le_iff_of_ne_top κ_hat measurable_uTie uTie_min uTie_max
          π_b (fun _ ↦ tieLearnAction) (1 / 4) (fun i ↦ Z_cal i ω) () ENNReal.ofReal_ne_top]
        have hrel_r : ∀ i : Fin 3,
            pcRacpRel κ_hat uTie 1 (Z_cal i ω) (ENNReal.ofReal r) := fun i ↦ by
          rw [pcRacpRel_def]; right
          rw [calibScore_def, (hact_i i).1, (hact_i i).2.1,
            ENNReal.toReal_ofReal hr_nonneg, hg_eq r hr_nonneg,
            min_eq_right (by linarith : r ≤ 1),
            theta_hatTie ⟨hr_nonneg, by linarith⟩ ()]
          linarith [hy_min_le i]
        simp only [hsel_i, hrel_r, and_self, ↓reduceIte, hw_i]
        change ENNReal.ofReal (1 - 1 / 4) * ((∑ _i : Fin 3, w) + w) ≤ ∑ _i : Fin 3, w
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, hw_ofReal]
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      have hb_le_r_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbStar_le_r
      rw [ENNReal.toReal_ofReal hr_nonneg] at hb_le_r_real
      linarith
    have hfull_inf_eq :
        infUtility uTie 1 (C_full () tieFavAction) tieFavAction =
          infUtility uTie 1 (C_full () tieLearnAction) tieLearnAction := by
      refine le_antisymm
        (infUtility_le_at_aHat_pcRacpFullSet κ_hat measurable_uTie uTie_min uTie_max
          π_b (fun _ ↦ tieLearnAction) (1 / 4) (fun i ↦ Z_cal i ω) () hb0_ne tieFavAction) ?_
      have hinf_fav : infUtility uTie 1 (C_full () tieFavAction) tieFavAction =
          theta κ_hat uTie 1 () (gOpt κ_hat uTie 1 () b0.toReal) := by
        have ht0_mem : gOpt κ_hat uTie 1 () b0.toReal ∈ Set.Icc (0 : ℝ) 1 := by
          rw [gOpt_def]; exact tHigh_mem_Icc κ_hat measurable_uTie uTie_min uTie_max
        dsimp only [C_full]
        rw [pcRacpFullSet_of_ne_of_ne_top (aHat := fun _ ↦ tieLearnAction) _ _ _ _ _ _
            tieLearnAction_ne_tieFavAction.symm hb0_ne, ← optimalThresholdSet_def,
          infUtility_optimalThresholdSet κ_hat tieFavAction (measurable_uTie _)
            (uTie_min _) (uTie_max _) ht0_mem,
          hb0_eq_bStar, htStar_eq,
          gamma_hatTie_fav_eq_of_le_half (@ENNReal.toReal_nonneg bStar) hbStar_toReal_le (),
          theta_hatTie (t := bStar.toReal) ⟨@ENNReal.toReal_nonneg bStar, by linarith⟩ ()]
      have hinf_learn_le : infUtility uTie 1 (C_full () tieLearnAction) tieLearnAction ≤
          uTie tieLearnAction y_min := by
        rw [infUtility_of_nonempty uTie 1 ⟨y_min, hy_min_mem⟩ tieLearnAction]
        exact csInf_le ⟨1 / 2, fun _ ⟨y', _, hy'⟩ ↦ hy' ▸ uTie_min _ y'⟩ ⟨y_min, hy_min_mem, rfl⟩
      rw [hinf_fav]
      exact hinf_learn_le.trans hy_min_le_theta
    have hfull_pi : piRA uTie 1 C_full () = tieFavAction := by
      rw [piRA_def]
      have hconst : (fun a : Fin 2 ↦ infUtility uTie 1 (C_full () a) a) =
          fun _ ↦ infUtility uTie 1 (C_full () tieFavAction) tieFavAction := by
        ext a
        rcases fin2_eq_fav_or_learn a with rfl | rfl
        · rfl
        · exact hfull_inf_eq.symm
      rw [hconst]
      exact finiteArgmax_const _ 0
    exact ⟨hbStar_le, ⟨hfull_pi, hfull_miss⟩, ⟨hsplit_pi, hsplit_miss⟩⟩
  have hcompl_lt : tieSampleLaw E_all1ᶜ < ENNReal.ofReal (1 - 1 / 4) := by
    rw [prob_compl_eq_one_sub hE_all1_meas, hP_E_all1,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  refine ⟨measurable_uTie, uTie_min, uTie_max, by norm_num, by norm_num,
    fun _ ↦ measurable_const, hπ_sum, hπ_pos,
    fun _ ↦ measurable_const, hZ_meas, measurable_const, hY_meas,
    hindep_learn, hindep_cal, hcal_law, htest_law, huniq_true, huniq_hat,
    hstrict_step2, ?_, ?_, ?_, hcov_repaired.1, hcov_repaired.2⟩
  · rw [← hP_E_all1]
    refine measure_mono fun ω hω ↦ ?_
    dsimp only [Set.mem_ofPred_eq, X_test]
    rw [haHat_eq ω]
    exact lt_of_le_of_lt (h_on_E_all1 ω hω).1 ENNReal.ofReal_lt_top
  · refine lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_) hcompl_lt
    dsimp only [Set.mem_ofPred_eq, X_test] at hω
    rw [haHat_eq ω] at hω
    intro hE
    obtain ⟨hpi, hmiss⟩ := (h_on_E_all1 ω hE).2.1
    rw [hpi] at hω
    exact hmiss hω
  · refine lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_) hcompl_lt
    dsimp only [Set.mem_ofPred_eq, X_test] at hω
    rw [haHat_eq ω] at hω
    intro hE
    obtain ⟨hpi, hmiss⟩ := (h_on_E_all1 ω hE).2.2
    rw [hpi] at hω
    exact hmiss hω

end Counterexample2TieBreakingMismatch

end Papers.arxiv_2607_02206
