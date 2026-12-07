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

public import PaperLib.Probability.Distributions.SizeBias
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Spatial PPP System Model, Link Capacity, and Base-Station Degree Law

This module formalizes Section III and Sections IV-A and IV-B of Weedage, Stegehuis, and Bayhan,
*Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless Networks*
(`arXiv:2104.09823v1`), on canonical planar Lebesgue, Poisson point process, negative-binomial,
and size-bias carriers.

## Main declarations

* `Plane2D`, `planarPoissonLaw`, `isPoissonRandomMeasure_planarPoissonLaw`: canonical
  two-dimensional Euclidean carrier and concrete homogeneous planar Poisson point process law.
* `diskCount`, `hasLaw_diskCount`, `diskCount_prob_eq`: closed-disk point counts and Poisson disk
  count probabilities.
* `shannonLinkCapacity`, `userLinkBandwidth`, `bsBandwidth`, `linkSNR`, `userChannelCapacity`,
  `sumChannelCapacity`: per-link Shannon capacity, bandwidth allocation, bounded path-loss SNR, and
  multi-connectivity sum capacity.
* `bsDegreeShape`, `bsDegreeMeasure`, `bsDegreeMeasure_real_singleton`, `integral_bsDegreeMeasure`,
  `integral_inv_natSizeBias`, `integral_userBandwidth_natSizeBias_bsDegreeMeasure`,
  `userBandwidth_natSizeBias_bsDegreeMeasure_ne_paper`: negative-binomial base-station degree
  approximation and size-biased per-user bandwidth expectation.

## Source correspondence

* `2.system_model.tex`: `\label{eq:number_of_basestations}`, `\label{eq:number_of_users}`.
* `3.capacity_outage_analysis.tex`: `\label{eq:Cj}`, `\label{eq:W_j}`, `\label{eq:W_BS_j}`,
  `\label{eq:definition_snr}`, `\label{eq:channel_capacity}`, `\label{eq:sum_channel_capacity}`,
  `\label{eq:degree_distribution}`, `\label{eq:expectation_w_general}`.

## Formalization Notes

* Statement discrepancy in `\label{eq:expectation_w_general}` (`3.capacity_outage_analysis.tex`,
  lines 52-56): for a discrete degree law `μ` on `ℕ` with positive finite mean, the size-biased
  reciprocal expectation equals `(wTotBar / (lbs * E[D])) * (1 - μ {0})` because the sum starts at
  `n = 1` and omits the zero-degree mass `μ {0}`. For `bsDegreeMeasure a k (lu / lbs)` (`a > 0`,
  `k ≥ 1`, `lbs > 0`, `lu > 0`), `μ {0} = (a / (k * (lu / lbs) + a)) ^ a > 0`, formalized in
  `integral_userBandwidth_natSizeBias_bsDegreeMeasure` and
  `userBandwidth_natSizeBias_bsDegreeMeasure_ne_paper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Canonical Planar Carrier and Homogeneous PPP Law -/

/-- The two-dimensional Euclidean plane modeling base-station and user locations. -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)

/-- The canonical Giry-space probability law of a homogeneous planar Poisson point process on
`EuclideanSpace ℝ (Fin 2)` with spatial density `rate`. -/
def planarPoissonLaw (rate : ℝ≥0) : Measure (Measure (EuclideanSpace ℝ (Fin 2))) :=
  (rate • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).poissonLaw

lemma planarPoissonLaw_def :
    planarPoissonLaw = fun rate : ℝ≥0 ↦
      (rate • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).poissonLaw := by rfl

/-- `planarPoissonLaw rate` is a probability measure on `Measure (EuclideanSpace ℝ (Fin 2))`. -/
instance isProbabilityMeasure_planarPoissonLaw (rate : ℝ≥0) :
    IsProbabilityMeasure (planarPoissonLaw rate) := by
  rw [planarPoissonLaw_def]; infer_instance

private lemma coe_smul_volume (rate : ℝ≥0) :
    ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) =
      rate • (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Measure.ext fun _ _ ↦ by simp

/-- Under `planarPoissonLaw rate`, the identity random measure is a homogeneous planar Poisson
random measure with intensity `(rate : ℝ≥0∞) • volume`. -/
theorem isPoissonRandomMeasure_planarPoissonLaw (rate : ℝ≥0) :
    TauCeti.Probability.IsPoissonRandomMeasure (planarPoissonLaw rate) id
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  rw [coe_smul_volume rate, planarPoissonLaw_def]
  exact TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf

/-! ### Section III: Closed-Disk Point Counts and Poisson Probabilities -/

/-- Number of points of a planar measure `μ` inside the closed disk `Metric.closedBall u₀ r`. -/
def diskCount (μ : Measure (EuclideanSpace ℝ (Fin 2))) (u₀ : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : ℕ :=
  ⌊(μ (Metric.closedBall u₀ r)).toNNReal⌋₊

lemma diskCount_def :
    diskCount = fun (μ : Measure (EuclideanSpace ℝ (Fin 2))) u₀ r ↦
      ⌊(μ (Metric.closedBall u₀ r)).toNNReal⌋₊ := by rfl

@[simp, grind =]
lemma diskCount_apply (μ : Measure (EuclideanSpace ℝ (Fin 2))) (u₀ : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) :
    diskCount μ u₀ r = ⌊(μ (Metric.closedBall u₀ r)).toNNReal⌋₊ := by rfl

/-- Evaluating the closed-disk point count at fixed center `u₀` and radius `r` is Giry-measurable
in the planar measure `μ`. -/
@[fun_prop]
theorem measurable_diskCount (u₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ diskCount μ u₀ r := by
  simp only [diskCount_apply]
  exact (by fun_prop : Measurable fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊).comp
    (Measure.measurable_coe measurableSet_closedBall)

private lemma intensity_closedBall_eq {rate : ℝ≥0} (u₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) :
    (((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (Metric.closedBall u₀ r)) =
      ENNReal.ofReal ((rate : ℝ) * Real.pi * r ^ 2) := by
  rw [smul_apply, smul_eq_mul, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul rate.coe_nonneg]
  congr 1; ring

/-- Under a homogeneous planar Poisson random measure of spatial density `rate`, the number of
points in a closed disk of radius `r ≥ 0` has Poisson law with parameter `rate * π * r ^ 2`. -/
theorem hasLaw_diskCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (u₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    HasLaw (fun ω ↦ diskCount (N ω) u₀ r)
      (poissonMeasure (Real.toNNReal ((rate : ℝ) * Real.pi * r ^ 2))) P := by
  have hvol := intensity_closedBall_eq (rate := rate) u₀ hr
  have hfin : (((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (Metric.closedBall u₀ r)) < ∞ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hparam : (((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (Metric.closedBall u₀ r)).toNNReal =
      Real.toNNReal ((rate : ℝ) * Real.pi * r ^ 2) := by
    rw [hvol, ENNReal.ofReal, ENNReal.toNNReal_coe]
  simpa only [diskCount_apply, hparam] using hPPP.hasLaw_natFloor measurableSet_closedBall hfin

/-- Closed-disk count mass function for a homogeneous planar Poisson point process of spatial
density `rate`, formalizing `\label{eq:number_of_basestations}` and `\label{eq:number_of_users}`. -/
theorem diskCount_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (u₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    P.real {ω | diskCount (N ω) u₀ r = n} =
      ((rate : ℝ) * Real.pi * r ^ 2) ^ n / (n.factorial : ℝ) *
        Real.exp (-((rate : ℝ) * Real.pi * r ^ 2)) := by
  have hLaw := hasLaw_diskCount hPPP u₀ hr
  have hmeas : Measurable fun ω ↦ diskCount (N ω) u₀ r :=
    (measurable_diskCount u₀ r).comp hPPP.measurable
  have hpre : {ω | diskCount (N ω) u₀ r = n} = (fun ω ↦ diskCount (N ω) u₀ r) ⁻¹' {n} := rfl
  have hnonneg : 0 ≤ (rate : ℝ) * Real.pi * r ^ 2 := by positivity
  rw [hpre, ← map_measureReal_apply hmeas (measurableSet_singleton n), hLaw.map_eq,
    ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal _ hnonneg]
  ring

/-! ### Section IV-A: Link Capacity, Bandwidth Allocation, and Bounded Path-Loss SNR -/

/-- Shannon link capacity `w * log₂(1 + snr)` for allocated bandwidth `w` and signal-to-noise
ratio `snr` (`\label{eq:Cj}`). -/
def shannonLinkCapacity (w snr : ℝ) : ℝ := w * Real.logb 2 (1 + snr)

lemma shannonLinkCapacity_def : shannonLinkCapacity = fun w snr ↦ w * Real.logb 2 (1 + snr) := by
  rfl

@[simp, grind =]
lemma shannonLinkCapacity_apply (w snr : ℝ) :
    shannonLinkCapacity w snr = w * Real.logb 2 (1 + snr) := by rfl

/-- Per-user link bandwidth `wBS / dBS` under equal sharing among `dBS` connected users
(`\label{eq:W_j}`). -/
def userLinkBandwidth (wBS : ℝ) (dBS : ℕ) : ℝ := wBS / (dBS : ℝ)

lemma userLinkBandwidth_def : userLinkBandwidth = fun wBS (dBS : ℕ) ↦ wBS / (dBS : ℝ) := by rfl

@[simp, grind =]
lemma userLinkBandwidth_apply (wBS : ℝ) (dBS : ℕ) :
    userLinkBandwidth wBS dBS = wBS / (dBS : ℝ) := by rfl

/-- Per-base-station spectrum allocation `wTot / (lbs * area)` for total spectrum `wTot`, base
station density `lbs`, and coverage area `area` (`\label{eq:W_BS_j}`). -/
def bsBandwidth (wTot lbs area : ℝ) : ℝ := wTot / (lbs * area)

lemma bsBandwidth_def : bsBandwidth = fun wTot lbs area ↦ wTot / (lbs * area) := by rfl

@[simp, grind =]
lemma bsBandwidth_apply (wTot lbs area : ℝ) : bsBandwidth wTot lbs area = wTot / (lbs * area) := by
  rfl

/-- Rewriting `bsBandwidth` in terms of the total bandwidth per unit area `wTot / area`
(`\label{eq:W_BS_j}`). -/
theorem bsBandwidth_eq_div (wTot lbs area : ℝ) :
    bsBandwidth wTot lbs area = (wTot / area) / lbs := by
  rw [bsBandwidth_apply, div_div, mul_comm]

/-- Bounded path-loss signal-to-noise ratio `c` for `r < 1` and `c * r ^ (-α)` for `r ≥ 1`, where
`c = P_tx / σ` and `α` is the path-loss exponent (`\label{eq:definition_snr}`). -/
def linkSNR (c α r : ℝ) : ℝ := if r < 1 then c else c * r ^ (-α)

lemma linkSNR_def : linkSNR = fun c α r ↦ if r < 1 then c else c * r ^ (-α) := by rfl

lemma linkSNR_apply (c α r : ℝ) : linkSNR c α r = if r < 1 then c else c * r ^ (-α) := by rfl

@[simp, grind =]
lemma linkSNR_of_lt_one (c α : ℝ) {r : ℝ} (hr : r < 1) : linkSNR c α r = c := by
  rw [linkSNR_apply, ite_eq_left hr]

@[simp, grind =]
lemma linkSNR_of_one_le (c α : ℝ) {r : ℝ} (hr : 1 ≤ r) : linkSNR c α r = c * r ^ (-α) := by
  rw [linkSNR_apply, ite_eq_right (not_lt.mpr hr)]

/-- `linkSNR c α` is Borel-measurable in the link distance. -/
@[fun_prop]
theorem measurable_linkSNR (c α : ℝ) : Measurable (linkSNR c α) := by
  unfold linkSNR
  exact Measurable.ite measurableSet_Iio measurable_const
    (measurable_const.mul (measurable_id.pow_const (-α)))

/-- For `0 < c`, the bounded path-loss SNR `linkSNR c α r` is strictly positive for all `r : ℝ`. -/
theorem linkSNR_pos {c : ℝ} (hc : 0 < c) (α r : ℝ) : 0 < linkSNR c α r := by
  by_cases h1 : r < 1
  · simp [h1, hc]
  · have hr1 : 1 ≤ r := not_lt.mp h1
    rw [linkSNR_of_one_le c α hr1]
    exact mul_pos hc (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hr1) (-α))

/-- For `0 ≤ c` and `0 ≤ α`, the bounded path-loss SNR never exceeds the cutoff `c`. -/
theorem linkSNR_le_self {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (r : ℝ) : linkSNR c α r ≤ c := by
  by_cases h1 : r < 1
  · simp [h1]
  · have hr1 : 1 ≤ r := not_lt.mp h1
    rw [linkSNR_of_one_le c α hr1]
    exact mul_le_of_le_one_right hc (Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr hα))

/-- Per-link user channel capacity `(wTotBar / (lbs * dBS)) * log₂(1 + snr)`
(`\label{eq:channel_capacity}`). -/
def userChannelCapacity (wTotBar lbs : ℝ) (dBS : ℕ) (snr : ℝ) : ℝ :=
  wTotBar / (lbs * (dBS : ℝ)) * Real.logb 2 (1 + snr)

lemma userChannelCapacity_def :
    userChannelCapacity = fun wTotBar lbs (dBS : ℕ) snr ↦
      wTotBar / (lbs * (dBS : ℝ)) * Real.logb 2 (1 + snr) := by rfl

@[simp, grind =]
lemma userChannelCapacity_apply (wTotBar lbs : ℝ) (dBS : ℕ) (snr : ℝ) :
    userChannelCapacity wTotBar lbs dBS snr =
      wTotBar / (lbs * (dBS : ℝ)) * Real.logb 2 (1 + snr) := by rfl

/-- Substituting `userLinkBandwidth (wTotBar / lbs) dBS` into `shannonLinkCapacity` recovers
`userChannelCapacity` (`\label{eq:channel_capacity}`). -/
theorem shannonLinkCapacity_userLinkBandwidth (wTotBar lbs : ℝ) (dBS : ℕ) (snr : ℝ) :
    shannonLinkCapacity (userLinkBandwidth (wTotBar / lbs) dBS) snr =
      userChannelCapacity wTotBar lbs dBS snr := by simp [div_div]

/-- Total multi-connectivity channel capacity summed across `k` base-station links
(`\label{eq:sum_channel_capacity}`). -/
def sumChannelCapacity (wTotBar lbs : ℝ) (k : ℕ) (dBS : Fin k → ℕ) (snr : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, userChannelCapacity wTotBar lbs (dBS j) (snr j)

lemma sumChannelCapacity_def :
    sumChannelCapacity = fun wTotBar lbs k dBS snr ↦
      ∑ j : Fin k, userChannelCapacity wTotBar lbs (dBS j) (snr j) := by rfl

@[simp, grind =]
lemma sumChannelCapacity_apply (wTotBar lbs : ℝ) (k : ℕ) (dBS : Fin k → ℕ) (snr : Fin k → ℝ) :
    sumChannelCapacity wTotBar lbs k dBS snr =
      ∑ j : Fin k, userChannelCapacity wTotBar lbs (dBS j) (snr j) := by rfl

/-- When all `k` connected base stations share a common degree `d`, the bandwidth factor pulls out
of `sumChannelCapacity` (`\label{eq:sum_channel_capacity}`). -/
theorem sumChannelCapacity_const_degree (wTotBar lbs : ℝ) (k d : ℕ) (dBS : Fin k → ℕ)
    (snr : Fin k → ℝ) (hd : ∀ j : Fin k, dBS j = d) :
    sumChannelCapacity wTotBar lbs k dBS snr =
      wTotBar / (lbs * (d : ℝ)) * ∑ j : Fin k, Real.logb 2 (1 + snr j) := by
  simp only [sumChannelCapacity_apply, userChannelCapacity_apply, hd, ← Finset.mul_sum]

/-! ### Section IV-B: Base-Station Degree Law and Size-Biased Bandwidth Expectation -/

/-- Tabulated gamma/negative-binomial shape parameters `a_1, ..., a_5` for `k ∈ {1, ..., 5}`
(`\label{eq:degree_distribution}`). -/
def bsDegreeShape : Fin 5 → ℝ := ![3.5, 7.2, 11.1, 15.2, 21.2]

lemma bsDegreeShape_def : bsDegreeShape = ![3.5, 7.2, 11.1, 15.2, 21.2] := by rfl

@[simp] lemma bsDegreeShape_zero : bsDegreeShape 0 = 3.5 := by rfl
@[simp] lemma bsDegreeShape_one : bsDegreeShape 1 = 7.2 := by rfl
@[simp] lemma bsDegreeShape_two : bsDegreeShape 2 = 11.1 := by rfl
@[simp] lemma bsDegreeShape_three : bsDegreeShape 3 = 15.2 := by rfl
@[simp] lemma bsDegreeShape_four : bsDegreeShape 4 = 21.2 := by rfl

/-- Every tabulated degree-distribution shape parameter `a_k` (`k ∈ {1, ..., 5}`) is positive. -/
theorem bsDegreeShape_pos (i : Fin 5) : 0 < bsDegreeShape i := by fin_cases i <;> norm_num

/-- Negative-binomial base-station degree approximation `NB(a, a / (k * lam + a))` for shape `a`,
connectivity `k`, and user-to-base-station density ratio `lam = lu / lbs`
(`\label{eq:degree_distribution}`). -/
def bsDegreeMeasure (a : ℝ) (k : ℕ) (lam : ℝ) : Measure ℕ :=
  TauCeti.Probability.negativeBinomialMeasure a (a / ((k : ℝ) * lam + a))

lemma bsDegreeMeasure_def :
    bsDegreeMeasure = fun a (k : ℕ) lam ↦
      TauCeti.Probability.negativeBinomialMeasure a (a / ((k : ℝ) * lam + a)) := by rfl

lemma bsDegreeMeasure_apply (a : ℝ) (k : ℕ) (lam : ℝ) :
    bsDegreeMeasure a k lam =
      TauCeti.Probability.negativeBinomialMeasure a (a / ((k : ℝ) * lam + a)) := by rfl

private lemma bsDegreeSuccess_bounds {a lam : ℝ} {k : ℕ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    0 < a / ((k : ℝ) * lam + a) ∧ a / ((k : ℝ) * lam + a) ≤ 1 := by
  have hkl : 0 ≤ (k : ℝ) * lam := mul_nonneg (Nat.cast_nonneg k) hlam
  have hden : 0 < (k : ℝ) * lam + a := by linarith
  exact ⟨div_pos ha hden, (div_le_one hden).mpr (by linarith)⟩

/-- For `0 < a` and `0 ≤ lam`, `bsDegreeMeasure a k lam` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_bsDegreeMeasure {a lam : ℝ} {k : ℕ} (ha : 0 < a)
    (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (bsDegreeMeasure a k lam) := by
  obtain ⟨hp0, hp1⟩ := bsDegreeSuccess_bounds (k := k) ha hlam
  rw [bsDegreeMeasure_apply]
  exact TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure ha.le hp0 hp1

/-- Point mass formula for `bsDegreeMeasure a k lam` at `n : ℕ`, matching
`\label{eq:degree_distribution}` verbatim. -/
theorem bsDegreeMeasure_real_singleton {a lam : ℝ} {k : ℕ} (ha : 0 < a) (hlam : 0 ≤ lam)
    (n : ℕ) :
    (bsDegreeMeasure a k lam).real {n} =
      Real.Gamma ((n : ℝ) + a) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma a) *
        a ^ a * ((k : ℝ) * lam) ^ n / ((k : ℝ) * lam + a) ^ (a + (n : ℝ)) := by
  obtain ⟨hp0, hp1⟩ := bsDegreeSuccess_bounds (k := k) ha hlam
  have hkl : 0 ≤ (k : ℝ) * lam := mul_nonneg (Nat.cast_nonneg k) hlam
  have hden : 0 < (k : ℝ) * lam + a := by linarith
  rw [bsDegreeMeasure_apply,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton ha.le hp0 hp1 n,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma ha.ne' n,
    ← Real.Gamma_nat_eq_factorial n]
  change Real.Gamma ((n : ℝ) + a) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma a) *
      (a / ((k : ℝ) * lam + a)) ^ a * (1 - a / ((k : ℝ) * lam + a)) ^ n = _
  have h1p : 1 - a / ((k : ℝ) * lam + a) = (k : ℝ) * lam / ((k : ℝ) * lam + a) := by
    field_simp [hden.ne']; ring
  rw [Real.div_rpow ha.le hden.le a, h1p, div_pow, ← Real.rpow_natCast ((k : ℝ) * lam + a) n]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgn : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hda : ((k : ℝ) * lam + a) ^ a ≠ 0 := (Real.rpow_pos_of_pos hden a).ne'
  have hdn : ((k : ℝ) * lam + a) ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hden (n : ℝ)).ne'
  have hdan : ((k : ℝ) * lam + a) ^ (a + (n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hden (a + (n : ℝ))).ne'
  field_simp [hga, hgn, hda, hdn, hdan]
  rw [Real.rpow_add hden a (n : ℝ)]
  ring

/-- The degree count `n ↦ (n : ℝ)` is integrable under `bsDegreeMeasure a k lam` for `0 < a` and
`0 ≤ lam`. -/
theorem integrable_bsDegreeMeasure {a lam : ℝ} {k : ℕ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (bsDegreeMeasure a k lam) := by
  have _ := bsDegreeSuccess_bounds (k := k) ha hlam
  rw [bsDegreeMeasure_apply]
  have hmem : MemLp id (1 : ℝ≥0)
      ((TauCeti.Probability.negativeBinomialMeasure a (a / ((k : ℝ) * lam + a))).map
        (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1
  exact (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.mp
    (memLp_one_iff_integrable.mp hmem)

/-- The expected base-station degree under `bsDegreeMeasure a k lam` equals `k * lam`. -/
theorem integral_bsDegreeMeasure {a lam : ℝ} {k : ℕ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    ∫ n : ℕ, (n : ℝ) ∂bsDegreeMeasure a k lam = (k : ℝ) * lam := by
  obtain ⟨hp0, hp1⟩ := bsDegreeSuccess_bounds (k := k) ha hlam
  have hkl : 0 ≤ (k : ℝ) * lam := mul_nonneg (Nat.cast_nonneg k) hlam
  have hden : 0 < (k : ℝ) * lam + a := by linarith
  have hmap := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure ha.le hp0 hp1
  rw [integral_map Measurable.of_discrete.aemeasurable aemeasurable_id'.aestronglyMeasurable]
    at hmap
  rw [bsDegreeMeasure_apply]
  refine hmap.trans ?_
  field_simp [ha.ne', hden.ne']; ring

/-- Under any measure `μ` on `ℕ` with positive finite mean, the reciprocal bandwidth map
`n ↦ wTotBar / (lbs * n)` is integrable with respect to `ProbabilityTheory.natSizeBias μ`. -/
theorem integrable_inv_natSizeBias {μ : Measure ℕ}
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) (hMean : 0 < ∫ n : ℕ, (n : ℝ) ∂μ)
    (wTotBar lbs : ℝ) :
    Integrable (fun n : ℕ ↦ wTotBar / (lbs * (n : ℝ))) (ProbabilityTheory.natSizeBias μ) := by
  have hlint_eq : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂μ) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    simp_rw [ENNReal.ofReal_natCast] at h1
    exact h1.symm
  have _ : IsProbabilityMeasure (ProbabilityTheory.natSizeBias μ) :=
    ProbabilityTheory.isProbabilityMeasure_natSizeBias
      (by rw [hlint_eq]; exact ENNReal.ofReal_pos.mpr hMean)
      (by rw [hlint_eq]; exact ENNReal.ofReal_ne_top)
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable |wTotBar / lbs|
    (ae_of_all _ fun n ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have habs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [← div_div, abs_div, habs]
    exact div_le_self (abs_nonneg _) hn1

/-- Exact size-biased reciprocal bandwidth expectation for a discrete degree law `μ` on `ℕ`:
because size-biasing is supported on `n ≥ 1`, the sum omits `n = 0` and carries the factor
`1 - μ.real {0}` (`\label{eq:expectation_w_general}`). -/
theorem integral_inv_natSizeBias {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) (hMean : 0 < ∫ n : ℕ, (n : ℝ) ∂μ)
    (wTotBar lbs : ℝ) :
    ∫ n : ℕ, wTotBar / (lbs * (n : ℝ)) ∂ProbabilityTheory.natSizeBias μ =
      wTotBar / (lbs * ∫ n : ℕ, (n : ℝ) ∂μ) * (1 - μ.real {0}) := by
  have _ := hMean
  rw [ProbabilityTheory.integral_natSizeBias_of_integrable hInt]
  have hpoint : (fun n : ℕ ↦ (n : ℝ) * (wTotBar / (lbs * (n : ℝ)))) =
      ({0}ᶜ : Set ℕ).indicator (fun _ ↦ wTotBar / lbs) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [indicator_of_mem (mem_compl_singleton_iff.mpr hn)]
      calc
        (n : ℝ) * (wTotBar / (lbs * (n : ℝ))) = ((n : ℝ) * wTotBar) / ((n : ℝ) * lbs) := by
          rw [mul_div_assoc, mul_comm lbs (n : ℝ)]
        _ = wTotBar / lbs := mul_div_mul_left wTotBar lbs hnr
  rw [hpoint, integral_indicator (measurableSet_singleton 0).compl, setIntegral_const,
    smul_eq_mul, probReal_compl_eq_one_sub (measurableSet_singleton 0)]
  ring

/-- When a probability law `μ` on `ℕ` assigns zero mass to `0` and has mean `k * (lu / lbs)` with
`0 < lbs`, the size-biased per-user bandwidth expectation simplifies to `wTotBar / (k * lu)`
(`\label{eq:expectation_w_general}`). -/
theorem integral_inv_natSizeBias_of_measure_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} {lbs lu : ℝ}
    (hk : 1 ≤ k) (hlbs : 0 < lbs) (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / lbs)) (h0 : μ {0} = 0) (wTotBar : ℝ) :
    ∫ n : ℕ, wTotBar / (lbs * (n : ℝ)) ∂ProbabilityTheory.natSizeBias μ =
      wTotBar / ((k : ℝ) * lu) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂μ := by rw [hMean]; positivity
  have hreal0 : μ.real {0} = 0 := by simp [measureReal_def, h0]
  rw [integral_inv_natSizeBias hInt hMean_pos, hMean, hreal0, sub_zero, mul_one]
  congr 1; field_simp [hlbs.ne']

/-- Exact size-biased per-user bandwidth expectation under the negative-binomial base-station
degree model `bsDegreeMeasure a k (lu / lbs)`, repairing the omitted `1 - μ {0}` factor in
`\label{eq:expectation_w_general}`. -/
theorem integral_userBandwidth_natSizeBias_bsDegreeMeasure {a lbs lu : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlbs : 0 < lbs) (hlu : 0 < lu) (wTotBar : ℝ) :
    ∫ n : ℕ, wTotBar / (lbs * (n : ℝ)) ∂ProbabilityTheory.natSizeBias
        (bsDegreeMeasure a k (lu / lbs)) =
      wTotBar / ((k : ℝ) * lu) * (1 - (a / ((k : ℝ) * (lu / lbs) + a)) ^ a) := by
  have hlam : 0 ≤ lu / lbs := (div_pos hlu hlbs).le
  let _ : IsProbabilityMeasure (bsDegreeMeasure a k (lu / lbs)) :=
    isProbabilityMeasure_bsDegreeMeasure ha hlam
  have hInt := integrable_bsDegreeMeasure (k := k) ha hlam
  have hMean_eq := integral_bsDegreeMeasure (k := k) ha hlam
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂bsDegreeMeasure a k (lu / lbs) := by
    rw [hMean_eq]; exact mul_pos hk_pos (div_pos hlu hlbs)
  obtain ⟨hp0, hp1⟩ := bsDegreeSuccess_bounds (k := k) ha hlam
  rw [integral_inv_natSizeBias hInt hMean_pos, hMean_eq, bsDegreeMeasure_apply,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero ha.le hp0 hp1]
  congr 2; field_simp [hlbs.ne']

/-- For all positive model parameters (`0 < a`, `1 ≤ k`, `0 < lbs`, `0 < lu`, `0 < wTotBar`), the
exact size-biased per-user bandwidth expectation under `bsDegreeMeasure a k (lu / lbs)` is strictly
smaller than `wTotBar / (k * lu)`, and in particular differs from the unadjusted right-hand side of
`\label{eq:expectation_w_general}`. -/
theorem userBandwidth_natSizeBias_bsDegreeMeasure_lt_paper {a lbs lu wTotBar : ℝ} {k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hlbs : 0 < lbs) (hlu : 0 < lu) (hw : 0 < wTotBar) :
    ∫ n : ℕ, wTotBar / (lbs * (n : ℝ)) ∂ProbabilityTheory.natSizeBias
        (bsDegreeMeasure a k (lu / lbs)) <
      wTotBar / ((k : ℝ) * lu) := by
  rw [integral_userBandwidth_natSizeBias_bsDegreeMeasure ha hk hlbs hlu wTotBar]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbase_pos : 0 < a / ((k : ℝ) * (lu / lbs) + a) :=
    (bsDegreeSuccess_bounds (k := k) ha (div_pos hlu hlbs).le).1
  have hrpow_pos : 0 < (a / ((k : ℝ) * (lu / lbs) + a)) ^ a :=
    Real.rpow_pos_of_pos hbase_pos a
  exact mul_lt_of_lt_one_right (div_pos hw (mul_pos hk_pos hlu)) (by linarith)

/-- Concrete standing-parameter counterexample (`k = 1`, `a_1 = bsDegreeShape 0 = 3.5`,
`lbs = 1 / 100`, `lu = 1 / 10`, `wTotBar = 1`) witnessing that the size-biased bandwidth
expectation under `bsDegreeMeasure` differs from `wTotBar / (k * lu)` in
`\label{eq:expectation_w_general}`. -/
theorem userBandwidth_natSizeBias_bsDegreeMeasure_ne_paper :
    ∫ n : ℕ, (1 : ℝ) / ((1 / 100 : ℝ) * (n : ℝ)) ∂ProbabilityTheory.natSizeBias
        (bsDegreeMeasure (bsDegreeShape 0) 1 ((1 / 10 : ℝ) / (1 / 100 : ℝ))) ≠
      (1 : ℝ) / (((1 : ℕ) : ℝ) * (1 / 10 : ℝ)) :=
  (userBandwidth_natSizeBias_bsDegreeMeasure_lt_paper
    (bsDegreeShape_pos 0) (le_refl 1) (by norm_num) (by norm_num) zero_lt_one).ne

end Papers.arxiv_2104_09823

end
