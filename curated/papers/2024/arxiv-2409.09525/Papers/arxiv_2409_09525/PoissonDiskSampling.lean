module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhou Hu, Harpreet S. Dhillon, R. Michael
   Buehrer, "Foundations of Vision-Based Localization: A New Approach to Localizability Analysis
   Using Stochastic Geometry", arXiv:2409.09525 (v1), https://arxiv.org/abs/2409.09525. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09525.Model
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Conditional Uniform Disk Sampling Representation (`arXiv:2409.09525v1`)

This module develops the conditional Poisson–disk sampling representation and large-map spatial
averaging shared across Sections II, IV, V, and VI of `arXiv:2409.09525v1`:

- **Conditional uniform disk distribution**: `uniformDisk dv := uniformBallMeasure 0 dv`, intensity
  identification `smul_uniformDisk_eq_restrict`, and equivalence
  `map_toMeasure_window_ball_landmarkPPP` with `finitePoissonLaw (meanVisibleCountNN lam dv)`.
- **Remark 1 (`\label{rem:localizability}`) large-map spatial decoupling**:
  `abs_integral_localizabilityProb_uniformDisk_sub_le` and
  `tendsto_integral_localizabilityProb_uniformDisk_atTop` prove that for a candidate location drawn
  uniformly from `Metric.ball 0 R`, the overlap-zone probability `(2 * dv / R) ^ 2` vanishes as
  `R → ∞` and the average localizability probability converges to `localizabilityProbIndep`.
- **Poisson disk sampling expectation & event-probability formulas**:
  `lintegral_window_ball_landmarkPPP`, `prob_real_window_ball_landmarkPPP`,
  `prob_real_window_ball_inter_visibleCount_eq`, and two-realization Fubini reduction
  `prob_real_prod_landmarkPPP_eq_integral`.

## Main declarations

- `uniformDisk`, `tupleToConfig`: conditional uniform disk probability law and finite-tuple
  configuration map.
- `abs_integral_localizabilityProb_uniformDisk_sub_le`,
  `tendsto_integral_localizabilityProb_uniformDisk_atTop`: Remark 1 asymptotic decoupling on
  expanding disks.
- `smul_uniformDisk_eq_restrict`, `map_toMeasure_window_ball_landmarkPPP`: conditional PPP
  identification on `Metric.ball 0 dv`.
- `lintegral_window_ball_landmarkPPP`, `prob_real_window_ball_landmarkPPP`,
  `prob_real_window_ball_inter_visibleCount_eq`, `prob_real_prod_landmarkPPP_eq_integral`:
  Poisson series decompositions and Fubini reduction for `landmarkPPP lam`.

## Source correspondence

- `IEEE-2024_Final.tex` (`arXiv:2409.09525v1`):
  - Remark 1 (`\label{rem:localizability}`) and conditional uniform distribution of PPP points in a
    visibility disk (`\label{sec:case1}`, `\label{lem2}`, `\label{lem4}`, `\label{lem5}`,
    `\label{sec:case2}`, `\label{sec:case3}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2409_09525

/-! ### Uniform Disk Measure and Large-Map Spatial Decoupling -/

/-- Uniform probability distribution on the open planar visibility disk `Metric.ball 0 dv`. -/
def uniformDisk (dv : ℝ) : Measure PlanarPoint :=
  uniformBallMeasure (0 : PlanarPoint) dv

/-- Defining equation for `uniformDisk`. -/
theorem uniformDisk_def (dv : ℝ) :
    uniformDisk dv = uniformBallMeasure (0 : PlanarPoint) dv := by
  unfold uniformDisk
  rfl

/-- `uniformDisk dv` is a probability measure whenever `0 ≤ dv`. -/
theorem isProbabilityMeasure_uniformDisk {dv : ℝ} (hdv : 0 ≤ dv) :
    IsProbabilityMeasure (uniformDisk dv) := by
  rw [uniformDisk_def]
  exact isProbabilityMeasure_uniformBallMeasure hdv

/-- Points drawn from `uniformDisk dv` lie in `Metric.ball 0 dv` almost surely when `0 < dv`. -/
theorem ae_mem_ball_uniformDisk {dv : ℝ} (hdv : 0 < dv) :
    ∀ᵐ z ∂uniformDisk dv, z ∈ Metric.ball (0 : PlanarPoint) dv := by
  rw [uniformDisk_def]
  exact ae_mem_ball_uniformBallMeasure hdv

/-- `uniformDisk dv` has no atoms when `0 < dv`. -/
theorem nullSingletonClass_uniformDisk {dv : ℝ} (hdv : 0 < dv) :
    NullSingletonClass (uniformDisk dv) := by
  refine ⟨fun p ↦ ?_⟩
  rw [uniformDisk_def]
  exact uniformBallMeasure_absolutelyContinuous hdv.ne' (measure_singleton p)

/-- **Remark 1 (overlap-zone probability)** (`\label{rem:localizability}`): under a candidate
location chosen uniformly on `Metric.ball 0 R` (`0 < R`, `0 ≤ dv`, `2 * dv ≤ R`), the probability of
falling in the near-origin disk `Metric.ball 0 (2 * dv)` equals `(2 * dv / R) ^ 2`. -/
theorem uniformDisk_real_ball_two_mul {dv R : ℝ} (hdv : 0 ≤ dv) (hR : 0 < R) (hle : 2 * dv ≤ R) :
    (uniformDisk R).real (Metric.ball (0 : PlanarPoint) (2 * dv)) = (2 * dv / R) ^ 2 := by
  have hsub : Metric.ball (0 : PlanarPoint) (2 * dv) ⊆ Metric.ball (0 : PlanarPoint) R :=
    Metric.ball_subset_ball hle
  rw [measureReal_def, uniformDisk_def,
    uniformBallMeasure_apply hR.ne' (Metric.ball (0 : PlanarPoint) (2 * dv)), ENNReal.toReal_div,
    inter_comm, inter_eq_left.mpr hsub, ← measureReal_def, ← measureReal_def,
    volume_real_planarBall 0 (by linarith), volume_real_planarBall 0 hR.le]
  field_simp [Real.pi_pos.ne', hR.ne']

/-- **Remark 1 (quantitative decoupling bound)** (`\label{rem:localizability}`): averaging
`localizabilityProb lam dv x meas overlap` over `x ~ uniformDisk R` differs from
`localizabilityProbIndep lam dv 0 meas overlap` by at most `(2 * dv / R) ^ 2`. -/
theorem abs_integral_localizabilityProb_uniformDisk_sub_le {α : Type*} (lam : ℝ≥0) {dv R : ℝ}
    (hdv : 0 ≤ dv) (hR : 0 < R) (hle : 2 * dv ≤ R)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}) :
    |∫ x, localizabilityProb lam dv x meas overlap ∂(uniformDisk R) -
        localizabilityProbIndep lam dv 0 meas overlap| ≤ (2 * dv / R) ^ 2 := by
  have := isProbabilityMeasure_uniformDisk hR.le
  let f : PlanarPoint → ℝ := fun x ↦ localizabilityProb lam dv x meas overlap
  let c : ℝ := localizabilityProbIndep lam dv 0 meas overlap
  let B : Set PlanarPoint := Metric.ball (0 : PlanarPoint) (2 * dv)
  have hf_meas : Measurable f := measurable_localizabilityProb lam dv meas overlap hm
  have hf_int : Integrable f (uniformDisk R) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (localizabilityProb_nonneg lam dv x meas overlap)]
    exact localizabilityProb_le_one lam dv x meas overlap
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    rw [localizabilityProbIndep_def]
    exact measureReal_nonneg
  have hc_le : c ≤ 1 := by
    dsimp only [c]
    rw [localizabilityProbIndep_def]
    exact measureReal_le_one
  have hpt (x : PlanarPoint) : ‖f x - c‖ ≤ B.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB, Real.norm_eq_abs, abs_le]
      have hf0 : 0 ≤ f x := localizabilityProb_nonneg lam dv x meas overlap
      have hf1 : f x ≤ 1 := localizabilityProb_le_one lam dv x meas overlap
      exact ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hxB]
      have hx_norm : 2 * dv ≤ ‖x‖ := by
        simpa [B, Metric.mem_ball, dist_zero_right] using hxB
      have hm_x : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
          overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
        have hpre : (Prod.map id (PointConfig.shift x)) ⁻¹'
            {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
              overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))} =
            {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
              overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
          ext ⟨ω₁, ω₂⟩
          simp [landmarkPattern_zero_shift]
        rw [← hpre]
        exact hm.preimage (measurable_id.prodMap (PointConfig.measurable_shift x))
      have heq_x : f x = c := by
        dsimp only [f, c]
        rw [localizabilityProb_eq_localizabilityProbIndep lam hx_norm meas overlap hm_x,
          localizabilityProbIndep_eq_origin lam dv x meas overlap hm]
      simp [heq_x]
  have hind_int : Integrable (B.indicator fun _ ↦ (1 : ℝ)) (uniformDisk R) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_ball
  have hsub_eq : ∫ x, f x ∂(uniformDisk R) - c = ∫ x, (f x - c) ∂(uniformDisk R) := by
    rw [integral_sub hf_int (integrable_const c), integral_const, probReal_univ, one_smul]
  calc
    |∫ x, f x ∂(uniformDisk R) - c| = ‖∫ x, (f x - c) ∂(uniformDisk R)‖ := by
      rw [hsub_eq, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x - c‖ ∂(uniformDisk R) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) x ∂(uniformDisk R) :=
      integral_mono (hf_int.sub (integrable_const c)).norm hind_int hpt
    _ = (uniformDisk R).real B := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]
    _ = (2 * dv / R) ^ 2 := uniformDisk_real_ball_two_mul hdv hR hle

/-- **Remark 1 (asymptotic spatial decoupling)** (`\label{rem:localizability}`): as the map radius
`R → ∞`, the average of `localizabilityProb lam dv x meas overlap` over a uniformly selected
candidate `x ∈ Metric.ball 0 R` converges to `localizabilityProbIndep lam dv 0 meas overlap`. -/
theorem tendsto_integral_localizabilityProb_uniformDisk_atTop {α : Type*} (lam : ℝ≥0)
    {dv : ℝ} (hdv : 0 ≤ dv) (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}) :
    Tendsto (fun R : ℝ ↦ ∫ x, localizabilityProb lam dv x meas overlap ∂(uniformDisk R))
      atTop (𝓝 (localizabilityProbIndep lam dv 0 meas overlap)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_div : Tendsto (fun R : ℝ ↦ 2 * dv / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim_sq : Tendsto (fun R : ℝ ↦ (2 * dv / R) ^ 2) atTop (𝓝 0) := by
    simpa using hlim_div.pow 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_sq
  filter_upwards [eventually_gt_atTop (max 0 (2 * dv))] with R hR
  have hR_pos : 0 < R := (le_max_left 0 (2 * dv)).trans_lt hR
  have hle : 2 * dv ≤ R := ((le_max_right 0 (2 * dv)).trans_lt hR).le
  rw [Real.norm_eq_abs]
  exact abs_integral_localizabilityProb_uniformDisk_sub_le lam hdv hR_pos hle meas overlap hm

/-! ### Conditional Poisson Sampling Representation -/

/-- Intensity-measure identification: scaling `uniformDisk dv` by the mean visible count
`meanVisibleCountNN lam dv` yields `(lam • volume).restrict (Metric.ball 0 dv)` for `0 ≤ dv`. -/
theorem smul_uniformDisk_eq_restrict (lam : ℝ≥0) {dv : ℝ} (hdv : 0 ≤ dv) :
    ((meanVisibleCountNN lam dv : ℝ≥0∞) • uniformDisk dv) =
      ((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)).restrict
        (Metric.ball (0 : PlanarPoint) dv) := by
  ext s hs
  rw [smul_apply, smul_eq_mul, uniformDisk_def, Measure.restrict_apply hs]
  rcases hdv.eq_or_lt with rfl | hpos
  · rw [← ENNReal.ofReal_coe_nnreal, coe_meanVisibleCountNN, meanVisibleCount_def]
    simp
  · rw [uniformBallMeasure_apply hpos.ne' s, coe_meanVisibleCountNN_eq_smul_volume lam 0 hdv,
      smul_apply, smul_eq_mul, mul_assoc,
      ENNReal.mul_div_cancel
        (Metric.measure_ball_pos (volume : Measure PlanarPoint) (0 : PlanarPoint) hpos).ne'
        (measure_ball_lt_top (μ := (volume : Measure PlanarPoint))).ne,
      inter_comm, smul_apply, smul_eq_mul]

/-- Law equivalence between windowed `landmarkPPP lam` on `Metric.ball 0 dv` (pushed forward to
counting measures) and `finitePoissonLaw (meanVisibleCountNN lam dv) (uniformDisk dv)`. -/
theorem map_toMeasure_window_ball_landmarkPPP (lam : ℝ≥0) {dv : ℝ} (hdv : 0 ≤ dv) :
    ((landmarkPPP lam).map fun ω ↦ (ω.window (Metric.ball (0 : PlanarPoint) dv)).toMeasure) =
      finitePoissonLaw (meanVisibleCountNN lam dv) (uniformDisk dv) := by
  have := isProbabilityMeasure_uniformDisk hdv
  have hwin :
      (landmarkPPP lam).map (PointConfig.window (Metric.ball (0 : PlanarPoint) dv)) =
        windowPoissonConfigMeasure lam (volume : Measure PlanarPoint)
          (Metric.ball (0 : PlanarPoint) dv) := by
    rw [landmarkPPP_def, windowPoissonConfigMeasure_of_measurableSet lam volume measurableSet_ball]
  have hprm1 :
      IsPoissonRandomMeasure
        (windowPoissonConfigMeasure lam (volume : Measure PlanarPoint)
          (Metric.ball (0 : PlanarPoint) dv))
        PointConfig.toMeasure
        (((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)).restrict
          (Metric.ball (0 : PlanarPoint) dv)) := by
    simpa [NNReal.smul_def] using
      isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure lam
        (volume : Measure PlanarPoint) measurableSet_ball
  have hprm2 :
      IsPoissonRandomMeasure
        (finitePoissonLaw (meanVisibleCountNN lam dv) (uniformDisk dv))
        id
        (((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)).restrict
          (Metric.ball (0 : PlanarPoint) dv)) := by
    rw [← smul_uniformDisk_eq_restrict lam hdv]
    exact isPoissonRandomMeasure_finitePoissonLaw (meanVisibleCountNN lam dv) (uniformDisk dv)
  have hcomp :
      (fun ω : PointConfig PlanarPoint ↦ (ω.window (Metric.ball (0 : PlanarPoint) dv)).toMeasure) =
        PointConfig.toMeasure ∘ PointConfig.window (Metric.ball (0 : PlanarPoint) dv) :=
    rfl
  rw [hcomp, ← Measure.map_map PointConfig.measurable_toMeasure
    (measurable_window_of_measurableSet measurableSet_ball), hwin]
  simpa only [Measure.map_id] using hprm1.map_eq hprm2

/-- Finite point configuration formed by the range of a finite tuple `x : Fin k → PlanarPoint`. -/
def tupleToConfig {k : ℕ} (x : Fin k → PlanarPoint) : PointConfig PlanarPoint :=
  PointConfig.ofFinset (Finset.univ.image x)

/-- Defining equation for `tupleToConfig`. -/
theorem tupleToConfig_def {k : ℕ} (x : Fin k → PlanarPoint) :
    tupleToConfig x = PointConfig.ofFinset (Finset.univ.image x) := by
  unfold tupleToConfig
  rfl

/-- Underlying finset of `tupleToConfig` is `Finset.univ.image x`. -/
@[simp, grind =]
theorem pts_tupleToConfig {k : ℕ} (x : Fin k → PlanarPoint) :
    (tupleToConfig x).pts = (Finset.univ.image x : Set PlanarPoint) := by
  simp [tupleToConfig_def]

/-- When all points of `x` lie in `Metric.ball 0 dv`, `landmarkPattern dv 0 (tupleToConfig x)`
equals `Finset.univ.image x`. -/
theorem landmarkPattern_tupleToConfig {k : ℕ} {dv : ℝ} {x : Fin k → PlanarPoint}
    (hx : ∀ i, x i ∈ Metric.ball (0 : PlanarPoint) dv) :
    landmarkPattern dv 0 (tupleToConfig x) = Finset.univ.image x := by
  ext z
  simp only [mem_landmarkPattern, add_zero, pts_tupleToConfig, Finset.mem_coe, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, _⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    simpa [Metric.mem_ball, dist_zero_right] using hx i

private lemma card_image_inter_eq_sum {k : ℕ} [DecidableEq PlanarPoint]
    (x : Fin k → PlanarPoint) (Λ : Set PlanarPoint) [DecidablePred (· ∈ Λ)] :
    (((Finset.univ : Finset (Fin k)).image x : Set PlanarPoint) ∩ Λ).ncard =
      ∑ i : Fin k, if x i ∈ Λ ∧ ∀ j : Fin k, j < i → x j ≠ x i then 1 else 0 := by
  let s : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ x i ∈ Λ ∧ ∀ j : Fin k, j < i → x j ≠ x i
  have hinj : Set.InjOn x s := by
    intro a ha b hb hab
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (hb.2 a hlt)
    · rfl
    · exact absurd hab.symm (ha.2 b hgt)
  have himg : (s.image x : Set PlanarPoint) =
      ((Finset.univ : Finset (Fin k)).image x : Set PlanarPoint) ∩ Λ := by
    ext y
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_inter_iff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' := Finset.mem_filter.mp hi
      exact ⟨⟨i, rfl⟩, hi'.2.1⟩
    · rintro ⟨⟨i, rfl⟩, hxΛ⟩
      let S : Finset (Fin k) := Finset.univ.filter fun j ↦ x j = x i
      have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      let i₀ := S.min' hSne
      have hi₀_mem := Finset.mem_filter.mp (S.min'_mem hSne)
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_mem.2 ▸ hxΛ,
        fun j hj hjeq ↦ ?_⟩, hi₀_mem.2⟩
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjeq.trans hi₀_mem.2⟩
      exact absurd (S.min'_le j hj_mem) (not_le_of_gt hj)
  rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_filter]

/-- Measurability of `tupleToConfig : (Fin k → PlanarPoint) → PointConfig PlanarPoint`. -/
@[fun_prop]
theorem measurable_tupleToConfig (k : ℕ) :
    Measurable (tupleToConfig (k := k)) := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ _ hΛm
  have heq : (fun x : Fin k → PlanarPoint ↦ ((tupleToConfig x).pts ∩ Λ).ncard) =
      fun x ↦ ∑ i : Fin k, if x i ∈ Λ ∧ ∀ j : Fin k, j < i → x j ≠ x i then 1 else 0 := by
    ext x
    rw [pts_tupleToConfig, card_image_inter_eq_sum]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine measurable_const.ite ?_ measurable_const
  have hset : {x : Fin k → PlanarPoint | x i ∈ Λ ∧ ∀ j : Fin k, j < i → x j ≠ x i} =
      ((fun x ↦ x i) ⁻¹' Λ) ∩ ⋂ j : Fin k, if j < i then {x | x j ≠ x i} else Set.univ := by
    ext x
    simp
  rw [hset]
  refine (hΛm.preimage (by fun_prop : Measurable fun x : Fin k → PlanarPoint ↦ x i)).inter ?_
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : j < i
  · simp only [hij, ↓reduceIte]
    exact (measurableSet_eq_fun
      (by fun_prop : Measurable fun x : Fin k → PlanarPoint ↦ x j)
      (by fun_prop : Measurable fun x : Fin k → PlanarPoint ↦ x i)).compl
  · simp [hij]

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma sum_dirac_eq_toMeasure_of_injOn {k : ℕ} {y : ℕ → PlanarPoint}
    (hinj : Set.InjOn y (Finset.range k : Set ℕ)) :
    (∑ i ∈ Finset.range k, Measure.dirac (y i)) =
      (PointConfig.ofFinset ((Finset.range k).image y)).toMeasure := by
  classical
  ext A hA
  rw [finset_sum_measure_apply _ _ A, PointConfig.toMeasure_apply _ hA, PointConfig.pts_ofFinset,
    ← (((Finset.range k).image y).finite_toSet.inter_of_left A).cast_ncard_eq, ENat.toENNReal_coe]
  have himg : ((Finset.range k).image y : Set PlanarPoint) ∩ A =
      (((Finset.range k).filter fun i ↦ y i ∈ A).image y : Set PlanarPoint) := by
    ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_inter_iff, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hzA⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hzA⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' := Finset.mem_filter.mp hi
      exact ⟨⟨i, Finset.mem_range.mp hi'.1, rfl⟩, hi'.2⟩
  rw [himg, Set.ncard_coe_finset,
    Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)),
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hA]
  by_cases hi : y i ∈ A
  · simp [hi]
  · simp [hi]

private lemma ae_injOn_range_infinitePi {μ : Measure PlanarPoint} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k : ℕ) :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ μ), Set.InjOn y (Finset.range k : Set ℕ) := by
  have hind := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
    (fun _ : ℕ ↦ measurable_id)
  have hpair (i j : ℕ) (hij : i ≠ j) :
      ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ μ), y i ≠ y j := by
    have hij_ind := hind.indepFun hij
    have hm :
        (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun y : ℕ → PlanarPoint ↦ (y i, y j)) =
          μ.prod μ := by
      have hi := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).map_eq
      have hj := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).map_eq
      rw [hij_ind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable]
      exact congrArg₂ Measure.prod hi hj
    have hdiag : MeasurableSet {p : PlanarPoint × PlanarPoint | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hnull : (μ.prod μ) {p : PlanarPoint × PlanarPoint | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hdiag]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun a ↦ ?_)
      have hsec : Prod.mk a ⁻¹' {p : PlanarPoint × PlanarPoint | p.1 = p.2} = {a} := by
        ext b
        simp [eq_comm]
      dsimp only
      rw [hsec, measure_singleton]
      rfl
    have hpre :
        (Measure.infinitePi (fun _ : ℕ ↦ μ)) {y : ℕ → PlanarPoint | y i = y j} = 0 := by
      have h1 : (fun y : ℕ → PlanarPoint ↦ (y i, y j)) ⁻¹'
          {p : PlanarPoint × PlanarPoint | p.1 = p.2} =
          {y : ℕ → PlanarPoint | y i = y j} := rfl
      rw [← h1, ← Measure.map_apply
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag, hm, hnull]
    exact ae_iff.mpr (by simpa [ne_eq, compl_def] using hpre)
  have hall : ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      ∀ i : Fin k, ∀ j : Fin k, i ≠ j → y i.1 ≠ y j.1 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
    · filter_upwards [hpair i.1 j.1 (Fin.val_ne_of_ne hij)] with y hy _
      exact hy
  filter_upwards [hall] with y hy i hi j hj hxy
  by_contra hne
  exact hy ⟨i, Finset.mem_range.mp hi⟩ ⟨j, Finset.mem_range.mp hj⟩
    (fun heq ↦ hne (congrArg Fin.val heq)) hxy

private lemma map_restrict_fin_infinitePi {μ : Measure PlanarPoint} [IsProbabilityMeasure μ]
    (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun y (i : Fin k) ↦ y i.1) =
      Measure.pi (fun _ : Fin k ↦ μ) := by
  have hind := (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
    (fun _ : ℕ ↦ measurable_id)).precomp (Fin.val_injective (n := k))
  have hlaw (i : Fin k) : HasLaw (fun y : ℕ → PlanarPoint ↦ y i.1) μ
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1).hasLaw
  exact (hind.hasLaw_pi hlaw).map_eq

/-- **Poisson disk sampling expectation identity**: for `0 < dv` and any measurable `F`
on `PointConfig PlanarPoint` that depends only on `ω.window (Metric.ball 0 dv)`, the
`landmarkPPP lam` Lebesgue integral equals the `Poisson(m)` mixture of `k`-fold i.i.d.
`uniformDisk dv` integrals. -/
theorem lintegral_window_ball_landmarkPPP (lam : ℝ≥0) {dv : ℝ} (hdv : 0 < dv)
    {F : PointConfig PlanarPoint → ℝ≥0∞} (hFm : Measurable F)
    (hFinv : ∀ ω, F (ω.window (Metric.ball (0 : PlanarPoint) dv)) = F ω) :
    ∫⁻ ω, F ω ∂(landmarkPPP lam) =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-meanVisibleCount lam dv) *
          meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) *
        ∫⁻ x : Fin k → PlanarPoint, F (tupleToConfig x)
          ∂(Measure.pi fun _ : Fin k ↦ uniformDisk dv) := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have := nullSingletonClass_uniformDisk hdv
  let mNN := meanVisibleCountNN lam dv
  let U := uniformDisk dv
  have hmeas_win : Measurable fun ω : PointConfig PlanarPoint ↦
      (ω.window (Metric.ball (0 : PlanarPoint) dv)).toMeasure :=
    PointConfig.measurable_toMeasure.comp (measurable_window_of_measurableSet measurableSet_ball)
  have h1 : ∫⁻ ω, F ω ∂(landmarkPPP lam) =
      ∫⁻ ξ, F (PointConfig.ofMeasure ξ) ∂(finitePoissonLaw mNN U) := by
    calc ∫⁻ ω, F ω ∂(landmarkPPP lam)
        = ∫⁻ ω, F (PointConfig.ofMeasure
            (ω.window (Metric.ball (0 : PlanarPoint) dv)).toMeasure) ∂(landmarkPPP lam) := by
          refine lintegral_congr fun ω ↦ ?_
          rw [PointConfig.ofMeasure_toMeasure, hFinv]
      _ = ∫⁻ ξ, F (PointConfig.ofMeasure ξ)
            ∂((landmarkPPP lam).map fun ω ↦
              (ω.window (Metric.ball (0 : PlanarPoint) dv)).toMeasure) :=
          (lintegral_map (hFm.comp PointConfig.measurable_ofMeasure) hmeas_win).symm
      _ = ∫⁻ ξ, F (PointConfig.ofMeasure ξ) ∂(finitePoissonLaw mNN U) := by
          rw [map_toMeasure_window_ball_landmarkPPP lam hdv.le]
  have hcomp2 : (fun ξ ↦ F (PointConfig.ofMeasure ξ)) = F ∘ PointConfig.ofMeasure := rfl
  rw [h1, hcomp2, lintegral_finitePoissonLaw mNN U (hFm.comp PointConfig.measurable_ofMeasure),
    lintegral_countable']
  refine tsum_congr fun k ↦ ?_
  have hrate : poissonMeasure mNN {k} =
      ENNReal.ofReal (Real.exp (-meanVisibleCount lam dv) *
        meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) := by
    rw [poissonMeasure_singleton, coe_meanVisibleCountNN]
  rw [mul_comm, hrate]
  congr 1
  have hinj := ae_injOn_range_infinitePi (μ := U) k
  have hcongr : ∫⁻ y : ℕ → PlanarPoint,
        (F ∘ PointConfig.ofMeasure) (∑ i ∈ Finset.range k, Measure.dirac (y i))
        ∂Measure.infinitePi (fun _ : ℕ ↦ U) =
      ∫⁻ y : ℕ → PlanarPoint,
        (F ∘ tupleToConfig) (fun i : Fin k ↦ y i.1)
        ∂Measure.infinitePi (fun _ : ℕ ↦ U) := by
    refine lintegral_congr_ae (hinj.mono fun y hy ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [sum_dirac_eq_toMeasure_of_injOn hy, PointConfig.ofMeasure_toMeasure, tupleToConfig_def]
    congr 2
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hiz⟩ ↦ ⟨⟨i, hi⟩, hiz⟩, fun ⟨i, hiz⟩ ↦ ⟨i.1, i.2, hiz⟩⟩
  have hres : Measurable fun y : ℕ → PlanarPoint ↦ fun i : Fin k ↦ y i.1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [hcongr, ← lintegral_map (hFm.comp (measurable_tupleToConfig k)) hres,
    map_restrict_fin_infinitePi k]
  rfl

/-- **Poisson disk sampling event probability**: for `0 < dv` and any measurable `E`
invariant under `PointConfig.window (Metric.ball 0 dv)`, `(landmarkPPP lam).real E` equals the
`Poisson(m)` sum of `(Measure.pi fun _ : Fin k ↦ uniformDisk dv).real {x | tupleToConfig x ∈ E}`.
-/
theorem prob_real_window_ball_landmarkPPP (lam : ℝ≥0) {dv : ℝ} (hdv : 0 < dv)
    {E : Set (PointConfig PlanarPoint)} (hEm : MeasurableSet E)
    (hEinv : ∀ ω, ω.window (Metric.ball (0 : PlanarPoint) dv) ∈ E ↔ ω ∈ E) :
    (landmarkPPP lam).real E =
      ∑' k : ℕ, (Real.exp (-meanVisibleCount lam dv) *
          meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) *
        (Measure.pi fun _ : Fin k ↦ uniformDisk dv).real {x | tupleToConfig x ∈ E} := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have hm0 : 0 ≤ meanVisibleCount lam dv := meanVisibleCount_nonneg lam dv
  have hlin := lintegral_window_ball_landmarkPPP lam hdv
    (F := E.indicator 1) (measurable_one.indicator hEm) fun ω ↦ by
      by_cases hω : ω ∈ E
      · have hω' : ω.window (Metric.ball 0 dv) ∈ E := (hEinv ω).mpr hω
        simp [hω, hω']
      · have hω' : ω.window (Metric.ball 0 dv) ∉ E := fun h ↦ hω ((hEinv ω).mp h)
        simp [hω, hω']
  rw [lintegral_indicator_one hEm] at hlin
  have hterm (k : ℕ) :
      ENNReal.ofReal (Real.exp (-meanVisibleCount lam dv) *
          meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) *
        ∫⁻ x : Fin k → PlanarPoint, E.indicator 1 (tupleToConfig x)
          ∂(Measure.pi fun _ : Fin k ↦ uniformDisk dv) =
      ENNReal.ofReal ((Real.exp (-meanVisibleCount lam dv) *
          meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) *
        (Measure.pi fun _ : Fin k ↦ uniformDisk dv).real {x | tupleToConfig x ∈ E}) := by
    have hpre : MeasurableSet {x : Fin k → PlanarPoint | tupleToConfig x ∈ E} :=
      hEm.preimage (measurable_tupleToConfig k)
    have hind : (fun x : Fin k → PlanarPoint ↦ E.indicator (1 : PointConfig PlanarPoint → ℝ≥0∞)
        (tupleToConfig x)) = {x | tupleToConfig x ∈ E}.indicator 1 := by
      ext x
      by_cases hx : tupleToConfig x ∈ E
      · simp [hx]
      · simp [hx]
    rw [hind, lintegral_indicator_one hpre, measureReal_def,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm] at hlin
  have hsumm : Summable fun k : ℕ ↦ (Real.exp (-meanVisibleCount lam dv) *
      meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) *
      (Measure.pi fun _ : Fin k ↦ uniformDisk dv).real {x | tupleToConfig x ∈ E} := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) measureReal_nonneg)
      (fun k ↦ mul_le_of_le_one_right (by positivity) measureReal_le_one) ?_
    simpa [one_mul] using hasSum_pow_poissonMeasure (meanVisibleCountNN lam dv) 1 |>.summable
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (by positivity) measureReal_nonneg) hsumm] at hlin
  rw [measureReal_def, hlin, ENNReal.toReal_ofReal (tsum_nonneg fun k ↦
    mul_nonneg (by positivity) measureReal_nonneg)]

/-- **Single-count disk sampling probability**: for `0 < dv`, `k : ℕ`, and measurable `E` invariant
under `PointConfig.window (Metric.ball 0 dv)`,
`(landmarkPPP lam).real (E ∩ {ω | visibleCount dv 0 ω = k})` equals
`P[N_0 = k] * (Measure.pi fun _ : Fin k ↦ uniformDisk dv).real {x | tupleToConfig x ∈ E}`. -/
theorem prob_real_window_ball_inter_visibleCount_eq (lam : ℝ≥0) {dv : ℝ} (hdv : 0 < dv) (k : ℕ)
    {E : Set (PointConfig PlanarPoint)} (hEm : MeasurableSet E)
    (hEinv : ∀ ω, ω.window (Metric.ball (0 : PlanarPoint) dv) ∈ E ↔ ω ∈ E) :
    (landmarkPPP lam).real (E ∩ {ω | visibleCount dv 0 ω = k}) =
      (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) *
        (Measure.pi fun _ : Fin k ↦ uniformDisk dv).real {x | tupleToConfig x ∈ E} := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have := nullSingletonClass_uniformDisk hdv
  let Fset := E ∩ {ω : PointConfig PlanarPoint | visibleCount dv 0 ω = k}
  have hm_cnt : MeasurableSet {ω : PointConfig PlanarPoint | visibleCount dv 0 ω = k} :=
    measurableSet_eq_fun (measurable_visibleCount dv 0) measurable_const
  have hFinv : ∀ ω, ω.window (Metric.ball (0 : PlanarPoint) dv) ∈ Fset ↔ ω ∈ Fset := by
    intro ω
    have hvc : visibleCount dv 0 (ω.window (Metric.ball (0 : PlanarPoint) dv)) =
        visibleCount dv 0 ω := by
      simp only [visibleCount_def, landmarkPattern_window_ball]
    simp only [Fset, mem_inter_iff, mem_ofPred_eq, hEinv ω, hvc]
  rw [prob_real_window_ball_landmarkPPP lam hdv (hEm.inter hm_cnt) hFinv]
  have hae_distinct (j : ℕ) :
      ∀ᵐ x ∂(Measure.pi fun _ : Fin j ↦ uniformDisk dv),
        Function.Injective x ∧ ∀ i, x i ∈ Metric.ball (0 : PlanarPoint) dv := by
    have hae_mem : ∀ᵐ x ∂(Measure.pi fun _ : Fin j ↦ uniformDisk dv),
        ∀ i, x i ∈ Metric.ball (0 : PlanarPoint) dv := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval (fun _ : Fin j ↦ uniformDisk dv) i).quasiMeasurePreserving.ae
        (ae_mem_ball_uniformDisk hdv)
    have hae_inj : ∀ᵐ x ∂(Measure.pi fun _ : Fin j ↦ uniformDisk dv), Function.Injective x := by
      have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin j ↦ uniformDisk dv),
          ∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → x i₁ ≠ x i₂ := by
        rw [ae_all_iff]
        intro i₁
        rw [ae_all_iff]
        intro i₂
        by_cases h : i₁ = i₂
        · exact Eventually.of_forall fun _ hne ↦ absurd h hne
        · have hind := (iIndepFun_pi (fun _ : Fin j ↦ measurable_id.aemeasurable)
            (μ := fun _ : Fin j ↦ uniformDisk dv)).indepFun h
          have hm : (Measure.pi fun _ : Fin j ↦ uniformDisk dv).map
              (fun x : Fin j → PlanarPoint ↦ (x i₁, x i₂)) =
              (uniformDisk dv).prod (uniformDisk dv) := by
            have h1 := (measurePreserving_eval (fun _ : Fin j ↦ uniformDisk dv) i₁).map_eq
            have h2 := (measurePreserving_eval (fun _ : Fin j ↦ uniformDisk dv) i₂).map_eq
            rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply i₁).aemeasurable
              (measurable_pi_apply i₂).aemeasurable]
            exact congrArg₂ Measure.prod h1 h2
          have hdiag : MeasurableSet {p : PlanarPoint × PlanarPoint | p.1 = p.2} :=
            measurableSet_eq_fun measurable_fst measurable_snd
          have hnull : ((uniformDisk dv).prod (uniformDisk dv))
              {p : PlanarPoint × PlanarPoint | p.1 = p.2} = 0 := by
            rw [Measure.prod_apply hdiag]
            refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun a ↦ ?_)
            have hsec : Prod.mk a ⁻¹' {p : PlanarPoint × PlanarPoint | p.1 = p.2} = {a} := by
              ext b
              simp [eq_comm]
            dsimp only
            rw [hsec, measure_singleton]
            rfl
          have hpre : (Measure.pi fun _ : Fin j ↦ uniformDisk dv)
              {x : Fin j → PlanarPoint | x i₁ = x i₂} = 0 := by
            have h1 : (fun x : Fin j → PlanarPoint ↦ (x i₁, x i₂)) ⁻¹'
                {p : PlanarPoint × PlanarPoint | p.1 = p.2} =
                {x : Fin j → PlanarPoint | x i₁ = x i₂} := rfl
            rw [← h1, ← Measure.map_apply
              ((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)) hdiag, hm, hnull]
          exact ae_iff.mpr (by simpa [h, ne_eq, compl_def] using hpre)
      filter_upwards [hall] with x hx i₁ i₂ h12
      by_contra hne
      exact hx i₁ i₂ hne h12
    exact hae_inj.and hae_mem
  have hterm (j : ℕ) :
      (Measure.pi fun _ : Fin j ↦ uniformDisk dv).real {x | tupleToConfig x ∈ Fset} =
        if j = k then
          (Measure.pi fun _ : Fin k ↦ uniformDisk dv).real {x | tupleToConfig x ∈ E}
        else 0 := by
    have hae_eq : {x : Fin j → PlanarPoint | tupleToConfig x ∈ Fset} =ᵐ[
        Measure.pi fun _ : Fin j ↦ uniformDisk dv]
        if j = k then {x : Fin j → PlanarPoint | tupleToConfig x ∈ E} else ∅ := by
      filter_upwards [hae_distinct j] with x ⟨hinj, hball⟩
      have hcnt : visibleCount dv 0 (tupleToConfig x) = j := by
        rw [visibleCount_def, landmarkPattern_tupleToConfig hball,
          Finset.card_image_of_injective _ hinj, Finset.card_fin]
      by_cases hjk : j = k
      · subst hjk
        simp only [Fset, mem_inter_iff, mem_ofPred_eq, hcnt, and_true, ↓reduceIte]
      · simp only [Fset, mem_inter_iff, mem_ofPred_eq, hcnt, hjk, and_false, ↓reduceIte,
          mem_empty_iff_false]
    rw [measureReal_congr hae_eq]
    split_ifs with hjk
    · subst hjk
      rfl
    · simp
  rw [tsum_eq_single k]
  · rw [hterm k]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro j hj
    rw [hterm j]
    split_ifs with h
    · exact absurd h hj
    · exact mul_zero _

/-- **Two-realization Fubini reduction**: for a measurable event `E` on
`PointConfig PlanarPoint × PointConfig PlanarPoint`,
`((landmarkPPP lam).prod (landmarkPPP lam)).real E` equals the expectation over `ω₂` of the
real probability `(landmarkPPP lam).real {ω₁ | (ω₁, ω₂) ∈ E}`. -/
theorem prob_real_prod_landmarkPPP_eq_integral (lam : ℝ≥0)
    {E : Set (PointConfig PlanarPoint × PointConfig PlanarPoint)} (hEm : MeasurableSet E) :
    ((landmarkPPP lam).prod (landmarkPPP lam)).real E =
      ∫ ω₂, (landmarkPPP lam).real {ω₁ | (ω₁, ω₂) ∈ E} ∂(landmarkPPP lam) := by
  have hprob := Measure.prod_apply_symm hEm
    (μ := landmarkPPP lam) (ν := landmarkPPP lam)
  have hmeas_sec : Measurable fun ω₂ : PointConfig PlanarPoint ↦
      (landmarkPPP lam) {ω₁ | (ω₁, ω₂) ∈ E} := by
    have hm := Measurable.lintegral_prod_left' (μ := landmarkPPP lam)
      (measurable_one.indicator hEm)
    convert hm using 1
    ext ω₂
    exact (lintegral_indicator_one (measurable_prodMk_right hEm)).symm
  have hint : Integrable (fun ω₂ : PointConfig PlanarPoint ↦
      (landmarkPPP lam).real {ω₁ | (ω₁, ω₂) ∈ E}) (landmarkPPP lam) := by
    refine Integrable.of_bound hmeas_sec.ennreal_toReal.aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun ω₂ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have heq_fun : (fun ω₂ : PointConfig PlanarPoint ↦
      ENNReal.ofReal ((landmarkPPP lam).real {ω₁ | (ω₁, ω₂) ∈ E})) =
      fun ω₂ ↦ (landmarkPPP lam) {ω₁ | (ω₁, ω₂) ∈ E} := by
    ext ω₂
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlin := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hint.aestronglyMeasurable
  rw [measureReal_def, hprob, hlin, heq_fun]
  rfl

end Papers.arxiv_2409_09525
