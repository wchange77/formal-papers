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

public import Papers.arxiv_2409_09525.PoissonDiskSampling

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.Radius

/-!
# Conditional Radial Law and Range-Interval Overlap Integral (`arXiv:2409.09525v1`)

This module establishes the radial `Beta(2, 1)` density, interval hit probability, and closed-form
annular overlap expectation shared by Sections IV, VI, and VII of `arXiv:2409.09525v1`:

- **Conditional radial law and density (`\label{lem2}`)**: `uniformDiskRadiusLaw dv` equals the
  scaled `Beta(2, 1)` distribution `(betaMeasure 2 1).map (dv * ·)` and has Lebesgue density
  `rangeCondDensity dv r = (2 * r / dv ^ 2) * δ(0 ≤ r ≤ dv)`.
- **Interval hit probability (`\label{lem3}`)**: `rangeIntervalProb dv ε r` equals
  `(uniformDiskRadiusLaw dv).real {R | |R - r| ≤ ε}` with all three explicit regimes
  (`0 ≤ ε < dv/2`, `dv/2 ≤ ε < dv`, and `dv ≤ ε`).
- **Range-overlap expectation (`\label{the1}`, `\label{lem12}`, `\label{the3}`)**:
  `rangeOverlapFrac dv ε = (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4)` on
  `0 ≤ ε ≤ dv` (and `1` for `dv ≤ ε`) equals
  `∫ r, rangeIntervalProb dv ε r ∂uniformDiskRadiusLaw dv`, and satisfies
  `0 ≤ rangeOverlapFrac dv ε ≤ 1` with monotonicity in `ε`.

## Main declarations

- `uniformDiskRadiusLaw`, `rangeCondDensity`, `uniformDiskRadiusLaw_eq_withDensity`: conditional
  radial measure and density `f_R(r)`.
- `rangeIntervalProb`, `prob_uniformDiskRadiusLaw_abs_sub_le`,
  `rangeIntervalProb_eq_of_lt_half`, `rangeIntervalProb_eq_of_half_le_lt`,
  `rangeIntervalProb_eq_one_of_le`: conditional probability `P[|R - r| ≤ ε | N_x = k]`.
- `rangeOverlapFrac`, `integral_rangeIntervalProb_eq`: closed-form radial overlap expectation.

## Source correspondence

- `IEEE-2024_Final.tex` (`arXiv:2409.09525v1`):
  - `\label{lem2}`, `\label{lem3}`, `\label{eq:lem3-c1}`, `\label{eq:lem3-c2}`,
    `\label{eq:lem3-c3}`, `\label{the1}`, `\label{lem12}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2409_09525

/-! ### Conditional Radial Law (`Beta(2, 1)`) and Density `f_R` -/

/-- Radial law of a point drawn from `uniformDisk dv`. -/
def uniformDiskRadiusLaw (dv : ℝ) : Measure ℝ :=
  (uniformDisk dv).map (fun z : PlanarPoint ↦ ‖z‖)

/-- Defining equation for `uniformDiskRadiusLaw`. -/
theorem uniformDiskRadiusLaw_def (dv : ℝ) :
    uniformDiskRadiusLaw dv = (uniformDisk dv).map (fun z : PlanarPoint ↦ ‖z‖) := by
  unfold uniformDiskRadiusLaw
  rfl

/-- `uniformDiskRadiusLaw dv` is a probability measure whenever `0 ≤ dv`. -/
theorem isProbabilityMeasure_uniformDiskRadiusLaw {dv : ℝ} (hdv : 0 ≤ dv) :
    IsProbabilityMeasure (uniformDiskRadiusLaw dv) := by
  have := isProbabilityMeasure_uniformDisk hdv
  refine ⟨?_⟩
  rw [uniformDiskRadiusLaw_def, Measure.map_apply measurable_norm MeasurableSet.univ]
  simp

/-- `uniformDiskRadiusLaw dv` equals the scaled `Beta(2, 1)` law `(betaMeasure 2 1).map (dv * ·)`
for `0 ≤ dv`. -/
theorem uniformDiskRadiusLaw_eq_map_beta {dv : ℝ} (hdv : 0 ≤ dv) :
    uniformDiskRadiusLaw dv = (betaMeasure 2 1).map (fun t : ℝ ↦ dv * t) := by
  have hfin : Module.finrank ℝ PlanarPoint = 2 := by
    rw [finrank_euclideanSpace_fin]
  have h := TauCeti.Probability.map_norm_sub_uniformBallMeasure (0 : PlanarPoint) hdv
  simpa only [sub_zero, hfin, Nat.cast_ofNat, uniformDisk_def, uniformDiskRadiusLaw_def] using h

/-- Cumulative distribution function of `uniformDiskRadiusLaw dv` for `0 ≤ dv`. -/
theorem cdf_uniformDiskRadiusLaw {dv : ℝ} (hdv : 0 ≤ dv) (x : ℝ) :
    cdf (uniformDiskRadiusLaw dv) x =
      if x < 0 then 0 else if dv ≤ x then 1 else (x / dv) ^ 2 := by
  have hfin : Module.finrank ℝ PlanarPoint = 2 := by
    rw [finrank_euclideanSpace_fin]
  have h := TauCeti.Probability.cdf_map_norm_sub_uniformBallMeasure (0 : PlanarPoint) hdv x
  simpa only [sub_zero, hfin, uniformDisk_def, uniformDiskRadiusLaw_def] using h

/-- Conditional radial probability density `f_R(r) = (2 * r / dv ^ 2) * δ(0 ≤ r ≤ dv)`
(`\label{lem2}`). -/
def rangeCondDensity (dv r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ dv then 2 * r / dv ^ 2 else 0

/-- Defining equation for `rangeCondDensity`. -/
theorem rangeCondDensity_def (dv r : ℝ) :
    rangeCondDensity dv r = if 0 ≤ r ∧ r ≤ dv then 2 * r / dv ^ 2 else 0 := by
  unfold rangeCondDensity
  rfl

@[simp, grind =]
theorem rangeCondDensity_of_mem {dv r : ℝ} (hr0 : 0 ≤ r) (hrdv : r ≤ dv) :
    rangeCondDensity dv r = 2 * r / dv ^ 2 := by
  simp [rangeCondDensity_def, hr0, hrdv]

@[simp, grind =]
theorem rangeCondDensity_of_not_mem {dv r : ℝ} (h : ¬ (0 ≤ r ∧ r ≤ dv)) :
    rangeCondDensity dv r = 0 := by
  simp [rangeCondDensity_def, h]

theorem rangeCondDensity_nonneg (dv r : ℝ) : 0 ≤ rangeCondDensity dv r := by
  rw [rangeCondDensity_def]
  split_ifs with h
  · have hr0 := h.1
    positivity
  · exact le_rfl

@[fun_prop]
theorem measurable_rangeCondDensity (dv : ℝ) : Measurable (rangeCondDensity dv) := by
  have heq : rangeCondDensity dv = (Icc 0 dv).indicator (fun r ↦ 2 * r / dv ^ 2) := by
    ext r
    by_cases h : r ∈ Icc 0 dv
    · rw [indicator_of_mem h, rangeCondDensity_of_mem h.1 h.2]
    · rw [indicator_of_notMem h, rangeCondDensity_of_not_mem (by rwa [← mem_Icc])]
  rw [heq]
  exact (by fun_prop : Measurable fun r : ℝ ↦ 2 * r / dv ^ 2).indicator measurableSet_Icc

private lemma beta_two_one_eq : ProbabilityTheory.beta 2 1 = (1 / 2 : ℝ) := by
  rw [ProbabilityTheory.beta]
  norm_num [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
    show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

private lemma betaPDFReal_two_one_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal 2 1 t = 2 * t := by
  rw [betaPDFReal]
  have ht' : 0 < t ∧ t < 1 := ht
  simp only [ht', and_self, ↓reduceIte, beta_two_one_eq]
  have h1 : t ^ ((2 : ℝ) - 1) = t := by
    rw [show (2 : ℝ) - 1 = (1 : ℝ) by norm_num, Real.rpow_one]
  have h2 : (1 - t) ^ ((1 : ℝ) - 1) = 1 := by
    rw [sub_self, Real.rpow_zero]
  rw [h1, h2]
  ring

/-- **Lemma 2** (`\label{lem2}`): For `0 < dv`, `uniformDiskRadiusLaw dv` has Lebesgue probability
density `rangeCondDensity dv r = (2 * r / dv ^ 2) * δ(0 ≤ r ≤ dv)`. -/
theorem uniformDiskRadiusLaw_eq_withDensity {dv : ℝ} (hdv : 0 < dv) :
    uniformDiskRadiusLaw dv =
      volume.withDensity (fun r ↦ ENNReal.ofReal (rangeCondDensity dv r)) := by
  rw [uniformDiskRadiusLaw_eq_map_beta hdv.le, betaMeasure_eq_withDensity_ofReal]
  have hfun : (fun t : ℝ ↦ dv * t) = fun t ↦ 0 + dv * t := by
    ext t
    simp
  rw [hfun, TauCeti.Probability.map_affine_withDensity_volume _ hdv.ne']
  refine withDensity_congr_ae ?_
  have hnull : ({(0 : ℝ), dv} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]
    exact ((Set.finite_singleton dv).insert (0 : ℝ)).measure_zero volume
  filter_upwards [hnull] with r hr
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hr
  rcases hr with ⟨hr0, hrdv⟩
  rw [TauCeti.Probability.affineDensity_apply, sub_zero, abs_of_pos hdv]
  by_cases hmem : r ∈ Ioo (0 : ℝ) dv
  · have ht : r / dv ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hmem.1 hdv, (div_lt_one hdv).mpr hmem.2⟩
    rw [betaPDFReal_two_one_eq _ ht, rangeCondDensity_of_mem hmem.1.le hmem.2.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hdv.le)]
    congr 1
    field_simp [hdv.ne']
  · have hnot_ioo : ¬ (0 < r / dv ∧ r / dv < 1) := by
      rintro ⟨ht0, ht1⟩
      exact hmem ⟨(div_pos_iff_of_pos_right hdv).mp ht0, (div_lt_one hdv).mp ht1⟩
    have hnot_icc : ¬ (0 ≤ r ∧ r ≤ dv) := by
      rintro ⟨h0, hle⟩
      exact hmem ⟨lt_of_le_of_ne h0 (Ne.symm hr0), lt_of_le_of_ne hle hrdv⟩
    rw [betaPDFReal]
    simp only [hnot_ioo, ↓reduceIte, rangeCondDensity_of_not_mem hnot_icc,
      ENNReal.ofReal_zero, mul_zero]

/-- Integration against `uniformDiskRadiusLaw dv` (for `0 < dv`) reduces to the interval integral
`∫ r in 0..dv, (2 * r / dv ^ 2) * g r`. -/
theorem integral_uniformDiskRadiusLaw {dv : ℝ} (hdv : 0 < dv) (g : ℝ → ℝ) :
    ∫ r, g r ∂(uniformDiskRadiusLaw dv) =
      ∫ r in (0 : ℝ)..dv, (2 * r / dv ^ 2) * g r := by
  rw [uniformDiskRadiusLaw_eq_withDensity hdv]
  have hm : Measurable (fun r ↦ ENNReal.ofReal (rangeCondDensity dv r)) :=
    ENNReal.measurable_ofReal.comp (measurable_rangeCondDensity dv)
  have hlt : ∀ᵐ r : ℝ ∂volume, ENNReal.ofReal (rangeCondDensity dv r) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt,
    intervalIntegral.integral_of_le hdv.le]
  have hind : (fun r : ℝ ↦ (ENNReal.ofReal (rangeCondDensity dv r)).toReal • g r) =
      (Icc 0 dv).indicator (fun r ↦ (2 * r / dv ^ 2) * g r) := by
    ext r
    rw [ENNReal.toReal_ofReal (rangeCondDensity_nonneg dv r), smul_eq_mul]
    by_cases hr : r ∈ Icc 0 dv
    · simp [hr, rangeCondDensity_of_mem hr.1 hr.2]
    · simp [hr, rangeCondDensity_of_not_mem (by simpa [mem_Icc] using hr)]
  rw [hind, integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-! ### Conditional Interval Hit Probability (`\label{lem3}`) -/

/-- Closed-form conditional probability `P[|R - r| ≤ ε | N_x = k]` (`\label{lem3}`):
`(min (r + ε) dv ^ 2 - max (r - ε) 0 ^ 2) / dv ^ 2` for `0 < dv` and `0 ≤ ε` on `r ∈ [0, dv]`. -/
def rangeIntervalProb (dv ε r : ℝ) : ℝ :=
  if dv ≤ 0 ∨ ε < 0 then 0
  else (min (max (r + ε) 0) dv ^ 2 - min (max (r - ε) 0) dv ^ 2) / dv ^ 2

/-- Defining equation for `rangeIntervalProb`. -/
theorem rangeIntervalProb_def (dv ε r : ℝ) :
    rangeIntervalProb dv ε r =
      if dv ≤ 0 ∨ ε < 0 then 0
      else (min (max (r + ε) 0) dv ^ 2 - min (max (r - ε) 0) dv ^ 2) / dv ^ 2 := by
  unfold rangeIntervalProb
  rfl

/-- Simpler formula on the intended domain `0 < dv`, `0 ≤ ε`, `0 ≤ r ≤ dv`:
`rangeIntervalProb dv ε r = (min (r + ε) dv ^ 2 - max (r - ε) 0 ^ 2) / dv ^ 2`. -/
theorem rangeIntervalProb_of_mem {dv ε r : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (hr0 : 0 ≤ r) (hrdv : r ≤ dv) :
    rangeIntervalProb dv ε r = (min (r + ε) dv ^ 2 - max (r - ε) 0 ^ 2) / dv ^ 2 := by
  have hcond : ¬ (dv ≤ 0 ∨ ε < 0) := by
    rintro (h1 | h2)
    · linarith
    · linarith
  rw [rangeIntervalProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  have h1 : max (r + ε) 0 = r + ε := max_eq_left (by linarith)
  have h2 : min (max (r - ε) 0) dv = max (r - ε) 0 :=
    min_eq_left (max_le (by linarith) hdv.le)
  rw [h1, h2]

theorem rangeIntervalProb_nonneg (dv ε r : ℝ) : 0 ≤ rangeIntervalProb dv ε r := by
  rw [rangeIntervalProb_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    rcases h with ⟨hdv, hε⟩
    apply div_nonneg _ (sq_nonneg dv)
    have hle : min (max (r - ε) 0) dv ≤ min (max (r + ε) 0) dv :=
      min_le_min_right dv (max_le_max_right 0 (by linarith))
    have h0 : 0 ≤ min (max (r - ε) 0) dv := le_min (le_max_right _ _) hdv.le
    nlinarith

theorem rangeIntervalProb_le_one (dv ε r : ℝ) : rangeIntervalProb dv ε r ≤ 1 := by
  rw [rangeIntervalProb_def]
  split_ifs with h
  · exact zero_le_one
  · push Not at h
    rcases h with ⟨hdv, _⟩
    rw [div_le_one (sq_pos_of_pos hdv)]
    have h1 : min (max (r + ε) 0) dv ≤ dv := min_le_right _ _
    have h2 : 0 ≤ min (max (r + ε) 0) dv := le_min (le_max_right _ _) hdv.le
    have h3 : 0 ≤ min (max (r - ε) 0) dv ^ 2 := sq_nonneg _
    nlinarith

@[fun_prop]
theorem measurable_rangeIntervalProb (dv ε : ℝ) : Measurable (rangeIntervalProb dv ε) := by
  unfold rangeIntervalProb
  by_cases h : dv ≤ 0 ∨ ε < 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    fun_prop

/-- **Lemma 3 (integral form)** (`\label{lem3}`): For `0 < dv` and `0 ≤ ε`, the probability under
`uniformDiskRadiusLaw dv` that `|R - r| ≤ ε` equals `rangeIntervalProb dv ε r`. -/
theorem prob_uniformDiskRadiusLaw_abs_sub_le {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) (r : ℝ) :
    (uniformDiskRadiusLaw dv).real {R | |R - r| ≤ ε} = rangeIntervalProb dv ε r := by
  have := isProbabilityMeasure_uniformDiskRadiusLaw hdv.le
  have hnull : NullSingletonClass (uniformDiskRadiusLaw dv) := by
    refine ⟨fun a ↦ ?_⟩
    rw [uniformDiskRadiusLaw_eq_withDensity hdv]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton a)
  have hset : {R : ℝ | |R - r| ≤ ε} = Icc (r - ε) (r + ε) := by
    ext R
    simp only [mem_ofPred_eq, abs_sub_le_iff, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hae : (Icc (r - ε) (r + ε) : Set ℝ) =ᵐ[uniformDiskRadiusLaw dv] Ioc (r - ε) (r + ε) :=
    Ioc_ae_eq_Icc.symm
  have hioc : (uniformDiskRadiusLaw dv).real (Ioc (r - ε) (r + ε)) =
      cdf (uniformDiskRadiusLaw dv) (r + ε) - cdf (uniformDiskRadiusLaw dv) (r - ε) := by
    have hle : r - ε ≤ r + ε := by linarith
    have hsub : Iic (r - ε) ⊆ Iic (r + ε) := Iic_subset_Iic.mpr hle
    have hdiff : Ioc (r - ε) (r + ε) = Iic (r + ε) \ Iic (r - ε) := by
      ext y
      simp [mem_Ioc, and_comm]
    rw [hdiff, measureReal_sdiff hsub measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real]
  have eval_cdf (u : ℝ) :
      cdf (uniformDiskRadiusLaw dv) u = min (max u 0) dv ^ 2 / dv ^ 2 := by
    rw [cdf_uniformDiskRadiusLaw hdv.le]
    split_ifs with hu0 hudv
    · have hm : min (max u 0) dv = 0 := by
        rw [max_eq_right hu0.le, min_eq_left hdv.le]
      simp [hm]
    · have hm : min (max u 0) dv = dv := by
        rw [max_eq_left (not_lt.mp hu0), min_eq_right hudv]
      rw [hm, div_self (sq_pos_of_pos hdv).ne']
    · have hm : min (max u 0) dv = u := by
        rw [max_eq_left (not_lt.mp hu0), min_eq_left (not_le.mp hudv).le]
      rw [hm, div_pow]
  have hcond : ¬ (dv ≤ 0 ∨ ε < 0) := by
    rintro (h1 | h2)
    · linarith
    · linarith
  rw [hset, measureReal_congr hae, hioc, eval_cdf (r + ε), eval_cdf (r - ε),
    rangeIntervalProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, sub_div]

/-- **Lemma 3, Case 1** (`\label{eq:lem3-c1}`): When `0 ≤ ε < dv / 2` and `r ∈ [0, dv]`,
`rangeIntervalProb dv ε r` splits into `(r + ε)^2 / dv^2`, `4 * ε * r / dv^2`, and
`1 - (r - ε)^2 / dv^2`. -/
theorem rangeIntervalProb_eq_of_lt_half {dv ε r : ℝ} (hε0 : 0 ≤ ε) (hε : ε < dv / 2)
    (hr0 : 0 ≤ r) (hrdv : r ≤ dv) :
    rangeIntervalProb dv ε r =
      if r < ε then (r + ε) ^ 2 / dv ^ 2
      else if r < dv - ε then 4 * ε * r / dv ^ 2
      else 1 - (r - ε) ^ 2 / dv ^ 2 := by
  have hdv : 0 < dv := by linarith
  rw [rangeIntervalProb_of_mem hdv hε0 hr0 hrdv]
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · have hrε : ε ≤ r := not_lt.mp h1
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have hrdvε : dv - ε ≤ r := not_lt.mp h2
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp [hdv.ne']

/-- **Lemma 3, Case 2** (`\label{eq:lem3-c2}`): When `dv / 2 ≤ ε < dv` and `r ∈ [0, dv]`,
`rangeIntervalProb dv ε r` splits into `(r + ε)^2 / dv^2`, `1`, and `1 - (r - ε)^2 / dv^2`. -/
theorem rangeIntervalProb_eq_of_half_le_lt {dv ε r : ℝ} (hdv : 0 < dv)
    (hε1 : dv / 2 ≤ ε) (hε2 : ε < dv) (hr0 : 0 ≤ r) (hrdv : r ≤ dv) :
    rangeIntervalProb dv ε r =
      if r < dv - ε then (r + ε) ^ 2 / dv ^ 2
      else if r < ε then 1
      else 1 - (r - ε) ^ 2 / dv ^ 2 := by
  have hε0 : 0 ≤ ε := by linarith
  rw [rangeIntervalProb_of_mem hdv hε0 hr0 hrdv]
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · have hrdvε : dv - ε ≤ r := not_lt.mp h1
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    simpa using div_self (sq_pos_of_pos hdv).ne'
  · have hrε : ε ≤ r := not_lt.mp h2
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp [hdv.ne']

/-- **Lemma 3, Case 3** (`\label{eq:lem3-c3}`): When `dv ≤ ε` (with `0 < dv`) and `r ∈ [0, dv]`,
`rangeIntervalProb dv ε r = 1` (noting this already holds at the boundary `ε = dv` as well as for
`dv < ε`). -/
theorem rangeIntervalProb_eq_one_of_le {dv ε r : ℝ} (hdv : 0 < dv) (hε : dv ≤ ε)
    (hr0 : 0 ≤ r) (hrdv : r ≤ dv) :
    rangeIntervalProb dv ε r = 1 := by
  have hε0 : 0 ≤ ε := le_trans hdv.le hε
  rw [rangeIntervalProb_of_mem hdv hε0 hr0 hrdv, min_eq_right (by linarith),
    max_eq_right (by linarith)]
  simpa using div_self (sq_pos_of_pos hdv).ne'

/-! ### Exact Range-Overlap Expectation (`\label{the1}`, `\label{lem12}`) -/

/-- Expected normalized range-overlap fraction `E_{R ~ f_R}[P[|R' - R| ≤ ε]]`:
equals `(8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4)` for `0 ≤ ε < dv` and `1`
for `dv ≤ ε` (when `0 < dv`). -/
def rangeOverlapFrac (dv ε : ℝ) : ℝ :=
  if dv ≤ 0 ∨ ε < 0 then 0
  else if ε < dv then (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4)
  else 1

/-- Defining equation for `rangeOverlapFrac`. -/
theorem rangeOverlapFrac_def (dv ε : ℝ) :
    rangeOverlapFrac dv ε =
      if dv ≤ 0 ∨ ε < 0 then 0
      else if ε < dv then (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4)
      else 1 := by
  unfold rangeOverlapFrac
  rfl

theorem rangeOverlapFrac_of_lt {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε) (hε : ε < dv) :
    rangeOverlapFrac dv ε = (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4) := by
  have hcond : ¬ (dv ≤ 0 ∨ ε < 0) := by
    rintro (h1 | h2)
    · linarith
    · linarith
  simp [rangeOverlapFrac_def, hcond, hε]

theorem rangeOverlapFrac_of_le {dv ε : ℝ} (hdv : 0 < dv) (hε : dv ≤ ε) :
    rangeOverlapFrac dv ε = 1 := by
  have hε0 : 0 ≤ ε := hdv.le.trans hε
  have hcond : ¬ (dv ≤ 0 ∨ ε < 0) := by
    rintro (h1 | h2)
    · linarith
    · linarith
  have hnot : ¬ ε < dv := not_lt.mpr hε
  simp [rangeOverlapFrac_def, hcond, hnot]

/-- Unified formula valid across `0 ≤ ε ≤ dv` (continuous at `ε = dv`). -/
theorem rangeOverlapFrac_of_mem_Icc {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε) (hε : ε ≤ dv) :
    rangeOverlapFrac dv ε = (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4) := by
  rcases hε.eq_or_lt with rfl | hlt
  · rw [rangeOverlapFrac_of_le hdv le_rfl]
    field_simp [hdv.ne']
    ring
  · exact rangeOverlapFrac_of_lt hdv hε0 hlt

theorem rangeOverlapFrac_nonneg (dv ε : ℝ) : 0 ≤ rangeOverlapFrac dv ε := by
  rw [rangeOverlapFrac_def]
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    rcases h1 with ⟨hdv, hε0⟩
    apply div_nonneg _ (by positivity)
    have hpoly : 8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4 =
        8 * dv ^ 2 * ε * (dv - ε) + 2 * dv ^ 2 * ε ^ 2 + ε ^ 4 := by
      ring
    rw [hpoly]
    have hsub : 0 ≤ dv - ε := by linarith
    positivity
  · exact zero_le_one

theorem rangeOverlapFrac_le_one (dv ε : ℝ) : rangeOverlapFrac dv ε ≤ 1 := by
  rw [rangeOverlapFrac_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · push Not at h1
    rcases h1 with ⟨hdv, _⟩
    rw [div_le_one (by positivity)]
    have hdiff : 3 * dv ^ 4 - (8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) =
        (dv - ε) ^ 3 * (3 * dv + ε) := by
      ring
    have hpos : 0 ≤ (dv - ε) ^ 3 * (3 * dv + ε) := by
      rcases le_or_gt 0 (3 * dv + ε) with h3 | _
      · have hsub : 0 ≤ dv - ε := by linarith
        positivity
      · linarith
    linarith
  · exact le_rfl

@[simp, grind =]
theorem rangeOverlapFrac_zero_right {dv : ℝ} (hdv : 0 < dv) :
    rangeOverlapFrac dv 0 = 0 := by
  rw [rangeOverlapFrac_of_lt hdv le_rfl hdv]
  ring

/-- Monotonicity of `rangeOverlapFrac dv` on `[0, ∞)` when `0 < dv`. -/
theorem rangeOverlapFrac_mono {dv ε₁ ε₂ : ℝ} (hdv : 0 < dv)
    (hε₁ : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) :
    rangeOverlapFrac dv ε₁ ≤ rangeOverlapFrac dv ε₂ := by
  by_cases h₂ : dv ≤ ε₂
  · rw [rangeOverlapFrac_of_le hdv h₂]
    exact rangeOverlapFrac_le_one dv ε₁
  · push Not at h₂
    have h₁ : ε₁ < dv := lt_of_le_of_lt h12 h₂
    rw [rangeOverlapFrac_of_lt hdv hε₁ h₁, rangeOverlapFrac_of_lt hdv (hε₁.trans h12) h₂]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    let u₁ := dv - ε₁
    let u₂ := dv - ε₂
    have hdiff :
        (8 * dv ^ 3 * ε₂ - 6 * dv ^ 2 * ε₂ ^ 2 + ε₂ ^ 4) -
          (8 * dv ^ 3 * ε₁ - 6 * dv ^ 2 * ε₁ ^ 2 + ε₁ ^ 4) =
        (u₁ - u₂) * ((2 * dv - u₁ - u₂) * (u₁ ^ 2 + u₂ ^ 2) +
          2 * dv * (u₁ + u₂) ^ 2) := by
      dsimp [u₁, u₂]
      ring
    have hpos : 0 ≤ (u₁ - u₂) * ((2 * dv - u₁ - u₂) * (u₁ ^ 2 + u₂ ^ 2) +
        2 * dv * (u₁ + u₂) ^ 2) := by
      have hu12 : 0 ≤ u₁ - u₂ := by
        dsimp [u₁, u₂]
        linarith
      have hu2d : 0 ≤ 2 * dv - u₁ - u₂ := by
        dsimp [u₁, u₂]
        linarith
      positivity
    linarith

private lemma intervalIntegral_linear_mul_min_sq {dv ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ dv) :
    ∫ r in (0 : ℝ)..dv, r * min (r + ε) dv ^ 2 =
      dv ^ 4 / 2 - (dv - ε) ^ 4 / 4 - ε * (dv - ε) ^ 3 / 3 := by
  have hcont : Continuous fun r : ℝ ↦ r * min (r + ε) dv ^ 2 := by fun_prop
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (dv - ε))
    (hcont.intervalIntegrable (μ := volume) (dv - ε) dv)
  rw [← hadj]
  have hleft : ∫ r in (0 : ℝ)..(dv - ε), r * min (r + ε) dv ^ 2 =
      ∫ r in (0 : ℝ)..(dv - ε), (r ^ 3 + 2 * ε * r ^ 2 + ε ^ 2 * r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith)] at hr
    have hr2 : r ≤ dv - ε := hr.2
    rw [min_eq_left (by linarith)]
    ring
  have hright : ∫ r in (dv - ε)..dv, r * min (r + ε) dv ^ 2 =
      ∫ r in (dv - ε)..dv, dv ^ 2 * r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith)] at hr
    have hr1 : dv - ε ≤ r := hr.1
    rw [min_eq_right (by linarith)]
    ring
  have hftc1 : ∫ r in (0 : ℝ)..(dv - ε), (r ^ 3 + 2 * ε * r ^ 2 + ε ^ 2 * r) =
      (dv - ε) ^ 4 / 4 + 2 * ε * (dv - ε) ^ 3 / 3 + ε ^ 2 * (dv - ε) ^ 2 / 2 := by
    let F : ℝ → ℝ := fun r ↦ r ^ 4 / 4 + 2 * ε * r ^ 3 / 3 + ε ^ 2 * r ^ 2 / 2
    have hderiv : ∀ r ∈ uIcc 0 (dv - ε),
        HasDerivAt F (r ^ 3 + 2 * ε * r ^ 2 + ε ^ 2 * r) r := fun r _ ↦ by
      have hd := (((hasDerivAt_pow 4 r).div_const 4).add
        (((hasDerivAt_pow 3 r).const_mul (2 * ε)).div_const 3)).add
        (((hasDerivAt_pow 2 r).const_mul (ε ^ 2)).div_const 2)
      convert hd using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun r : ℝ ↦ r ^ 3 + 2 * ε * r ^ 2 + ε ^ 2 * r).intervalIntegrable
        (μ := volume) 0 (dv - ε))]
    simp [F]
  have hftc2 : ∫ r in (dv - ε)..dv, dv ^ 2 * r =
      dv ^ 2 * (dv ^ 2 / 2 - (dv - ε) ^ 2 / 2) := by
    let G : ℝ → ℝ := fun r ↦ dv ^ 2 * (r ^ 2 / 2)
    have hderiv : ∀ r ∈ uIcc (dv - ε) dv, HasDerivAt G (dv ^ 2 * r) r := fun r _ ↦ by
      have hd := ((hasDerivAt_pow 2 r).div_const 2).const_mul (dv ^ 2)
      convert hd using 1
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun r : ℝ ↦ dv ^ 2 * r).intervalIntegrable
        (μ := volume) (dv - ε) dv)]
    dsimp [G]
    ring
  rw [hleft, hright, hftc1, hftc2]
  ring

private lemma intervalIntegral_linear_mul_max_sq {dv ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ dv) :
    ∫ r in (0 : ℝ)..dv, r * max (r - ε) 0 ^ 2 =
      (dv - ε) ^ 4 / 4 + ε * (dv - ε) ^ 3 / 3 := by
  have hcont : Continuous fun r : ℝ ↦ r * max (r - ε) 0 ^ 2 := by fun_prop
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 ε) (hcont.intervalIntegrable (μ := volume) ε dv)
  rw [← hadj]
  have hleft : ∫ r in (0 : ℝ)..ε, r * max (r - ε) 0 ^ 2 = 0 := by
    have h0 : ∫ r in (0 : ℝ)..ε, r * max (r - ε) 0 ^ 2 = ∫ _ in (0 : ℝ)..ε, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hε0] at hr
      have hr2 : r ≤ ε := hr.2
      rw [max_eq_right (by linarith)]
      ring
    rw [h0, intervalIntegral.integral_zero]
  have hright : ∫ r in ε..dv, r * max (r - ε) 0 ^ 2 =
      ∫ r in ε..dv, (r ^ 3 - 2 * ε * r ^ 2 + ε ^ 2 * r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hε] at hr
    have hr1 : ε ≤ r := hr.1
    rw [max_eq_left (by linarith)]
    ring
  have hftc : ∫ r in ε..dv, (r ^ 3 - 2 * ε * r ^ 2 + ε ^ 2 * r) =
      (dv - ε) ^ 4 / 4 + ε * (dv - ε) ^ 3 / 3 := by
    let F : ℝ → ℝ := fun r ↦ r ^ 4 / 4 - 2 * ε * r ^ 3 / 3 + ε ^ 2 * r ^ 2 / 2
    have hderiv : ∀ r ∈ uIcc ε dv,
        HasDerivAt F (r ^ 3 - 2 * ε * r ^ 2 + ε ^ 2 * r) r := fun r _ ↦ by
      have hd := (((hasDerivAt_pow 4 r).div_const 4).sub
        (((hasDerivAt_pow 3 r).const_mul (2 * ε)).div_const 3)).add
        (((hasDerivAt_pow 2 r).const_mul (ε ^ 2)).div_const 2)
      convert hd using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun r : ℝ ↦ r ^ 3 - 2 * ε * r ^ 2 + ε ^ 2 * r).intervalIntegrable
        (μ := volume) ε dv)]
    dsimp [F]
    ring
  rw [hleft, zero_add, hright, hftc]

/-- Exact evaluation of `∫ r, rangeIntervalProb dv ε r ∂uniformDiskRadiusLaw dv =
rangeOverlapFrac dv ε` for `0 < dv` and `0 ≤ ε`. Note that on `0 ≤ ε < dv`, both `0 ≤ ε < dv / 2`
and `dv / 2 ≤ ε < dv` yield `(8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) / (3 * dv ^ 4)` as
highlighted in the proof of Theorem 1 (`\label{the1}`). -/
theorem integral_rangeIntervalProb_eq {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) :
    ∫ r, rangeIntervalProb dv ε r ∂(uniformDiskRadiusLaw dv) = rangeOverlapFrac dv ε := by
  rw [integral_uniformDiskRadiusLaw hdv]
  by_cases hle : ε ≤ dv
  · rw [rangeOverlapFrac_of_mem_Icc hdv hε hle]
    have hcongr : ∫ r in (0 : ℝ)..dv, (2 * r / dv ^ 2) * rangeIntervalProb dv ε r =
        (2 / dv ^ 4) * ∫ r in (0 : ℝ)..dv,
          (r * min (r + ε) dv ^ 2 - r * max (r - ε) 0 ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hdv.le] at hr
      rw [rangeIntervalProb_of_mem hdv hε hr.1 hr.2]
      field_simp [hdv.ne']
    have hsub := intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r : ℝ ↦ r * min (r + ε) dv ^ 2).intervalIntegrable
        (μ := volume) 0 dv)
      ((by fun_prop : Continuous fun r : ℝ ↦ r * max (r - ε) 0 ^ 2).intervalIntegrable
        (μ := volume) 0 dv)
    rw [hcongr, hsub, intervalIntegral_linear_mul_min_sq hε hle,
      intervalIntegral_linear_mul_max_sq hε hle]
    field_simp [hdv.ne']
    ring
  · push Not at hle
    rw [rangeOverlapFrac_of_le hdv hle.le]
    have hcongr : ∫ r in (0 : ℝ)..dv, (2 * r / dv ^ 2) * rangeIntervalProb dv ε r =
        ∫ r in (0 : ℝ)..dv, (2 * r / dv ^ 2) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hdv.le] at hr
      rw [rangeIntervalProb_eq_one_of_le hdv hle.le hr.1 hr.2, mul_one]
    let H : ℝ → ℝ := fun r ↦ r ^ 2 / dv ^ 2
    have hderiv : ∀ r ∈ uIcc 0 dv, HasDerivAt H (2 * r / dv ^ 2) r := fun r _ ↦ by
      have hd := (hasDerivAt_pow 2 r).div_const (dv ^ 2)
      convert hd using 1
      norm_num
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * r / dv ^ 2).intervalIntegrable
        (μ := volume) 0 dv)]
    dsimp [H]
    rw [zero_pow two_ne_zero, zero_div, sub_zero, div_self (sq_pos_of_pos hdv).ne']

end Papers.arxiv_2409_09525
