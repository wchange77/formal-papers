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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2104_09823.SystemModel
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Nearest Base-Station Distance Distribution on a Planar PPP

This module formalizes the geometric `j`-th nearest base-station distance `R_j`, its tail
probability identity, and its Lebesgue probability density in Section IV-C of Weedage, Stegehuis,
and Bayhan, *Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless
Networks* (`arXiv:2104.09823v1`).

## Main declarations

* `kthNearestDist`, `kthNearestDist_nonneg`, `kthNearestDist_mono_index`,
  `measurable_kthNearestDist`, `lt_kthNearestDist_iff_diskCount_le`: geometric `j`-th nearest
  point distance on a planar measure and its deterministic closed-disk count duality.
* `kthNearestDist_tail_prob_eq_diskCount`, `kthNearestDist_tail_prob_eq_sum`,
  `kthNearestDist_tail_prob_eq_upperIncompleteGamma`, `kthNearestDist_tail_prob_le_eq_lt`,
  `kthNearestDist_prob_eq_zero`: tail probability identities for `R_j` on a planar PPP.
* `nearestDistPdf`, `integral_nearestDistPdf_Ioi`, `map_kthNearestDist_eq_withDensity`,
  `integral_paper_nearestDistPdf_eq_half`, `integral_paper_nearestDistPdf_ne_one`: true density
  law of `R_j` and counterexample to the `Γ(j + 1)` denominator typo.

## Source correspondence

* `3.capacity_outage_analysis.tex`: `\label{eq:distance_probability}` and the unnumbered display
  for `f_{R_j}(r)` (line 73).

## Formalization Notes

* Statement discrepancy in the unnumbered display `f_{R_j}(r)` (`3.capacity_outage_analysis.tex`,
  line 73): differentiating `1 - Γ(j, lbs * π * r ^ 2) / Γ(j)` yields denominator `r * Γ(j)` rather
  than `r * Γ(j + 1)`; with `Γ(j + 1)`, the density integrates over `(0, ∞)` to `1 / j` (`1 / 2` at
  `j = 2`), formalized in `map_kthNearestDist_eq_withDensity` and
  `integral_paper_nearestDistPdf_ne_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-- Geometric Euclidean distance from `u₀` to the `j`-th nearest point of a planar measure `μ`,
defined as the infimum of radii `r ≥ 0` whose closed ball around `u₀` has mass at least `j`. -/
def kthNearestDist (μ : Measure (EuclideanSpace ℝ (Fin 2))) (u₀ : EuclideanSpace ℝ (Fin 2))
    (j : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)}

lemma kthNearestDist_def :
    kthNearestDist = fun (μ : Measure (EuclideanSpace ℝ (Fin 2))) u₀ (j : ℕ) ↦
      sInf {r : ℝ | 0 ≤ r ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)} := by rfl

@[simp, grind =]
lemma kthNearestDist_apply (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    kthNearestDist μ u₀ j =
      sInf {r : ℝ | 0 ≤ r ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)} := by rfl

/-- `kthNearestDist μ u₀ j` is nonnegative for all measures `μ`, centers `u₀`, and indices `j`. -/
theorem kthNearestDist_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    0 ≤ kthNearestDist μ u₀ j := by
  rw [kthNearestDist_apply]; exact Real.sInf_nonneg fun _ hr ↦ hr.1

/-- Monotonicity of `kthNearestDist μ u₀ j` in the index `j` whenever the `j₂`-th threshold radius
set is nonempty. -/
theorem kthNearestDist_mono_index {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2)} {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hne : {r : ℝ | 0 ≤ r ∧ (j₂ : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)}.Nonempty) :
    kthNearestDist μ u₀ j₁ ≤ kthNearestDist μ u₀ j₂ := by
  rw [kthNearestDist_apply, kthNearestDist_apply]
  exact csInf_le_csInf ⟨0, fun _ hr ↦ hr.1⟩ hne fun _ hr ↦
    ⟨hr.1, le_trans (Nat.cast_le.mpr hj) hr.2⟩

private lemma exists_nat_closedBall_ge_of_univ_eq_top {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (huniv : μ Set.univ = ∞) (u₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    ∃ m : ℕ, (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ (m : ℝ)) := by
  have hcover : (⋃ m : ℕ, Metric.closedBall u₀ (m : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
    exact ⟨⌈dist x u₀⌉₊, Nat.le_ceil _⟩
  have hmono : Monotone fun m : ℕ ↦ Metric.closedBall u₀ (m : ℝ) := fun m₁ m₂ hm ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm)
  have htend : Tendsto (fun m : ℕ ↦ μ (Metric.closedBall u₀ (m : ℝ))) atTop (𝓝 ∞) := by
    rw [← huniv, ← hcover]; exact tendsto_measure_iUnion_atTop hmono
  obtain ⟨m, hm⟩ := (htend.eventually (Ioi_mem_nhds ENNReal.coe_lt_top)).exists
  exact ⟨m, hm.le⟩

/-- Monotonicity of `kthNearestDist μ u₀ j` in `j` for any planar measure of infinite total
mass. -/
theorem kthNearestDist_mono_index_of_univ_eq_top {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (huniv : μ Set.univ = ∞) (u₀ : EuclideanSpace ℝ (Fin 2)) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    kthNearestDist μ u₀ j₁ ≤ kthNearestDist μ u₀ j₂ := by
  obtain ⟨m, hm⟩ := exists_nat_closedBall_ge_of_univ_eq_top huniv u₀ j₂
  exact kthNearestDist_mono_index hj ⟨(m : ℝ), Nat.cast_nonneg m, hm⟩

/-- `kthNearestDist · u₀ j` is Giry-measurable in the planar measure `μ`. -/
@[fun_prop]
theorem measurable_kthNearestDist (u₀ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ kthNearestDist μ u₀ j := by
  let E : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
    ⋃ m : ℕ, {μ | (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ (m : ℝ))}
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun m ↦
      measurableSet_Ici.preimage (Measure.measurable_coe measurableSet_closedBall)
  refine measurable_of_Iio fun t ↦ ?_
  change MeasurableSet {μ | kthNearestDist μ u₀ j < t}
  by_cases ht : t ≤ 0
  · have hemp : {μ : Measure (EuclideanSpace ℝ (Fin 2)) | kthNearestDist μ u₀ j < t} = ∅ := by
      ext μ
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact le_trans ht (kthNearestDist_nonneg μ u₀ j)
    rw [hemp]; exact MeasurableSet.empty
  · push Not at ht
    let Qset : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
      ⋃ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < t},
        {μ | (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ (q.1 : ℝ))}
    have hQ : MeasurableSet Qset :=
      MeasurableSet.iUnion fun q ↦
        measurableSet_Ici.preimage (Measure.measurable_coe measurableSet_closedBall)
    suffices hset :
        {μ : Measure (EuclideanSpace ℝ (Fin 2)) | kthNearestDist μ u₀ j < t} = Eᶜ ∪ Qset by
      rw [hset]; exact hE.compl.union hQ
    ext μ
    simp only [Set.mem_ofPred_eq, mem_union, mem_compl_iff, E, Qset, mem_iUnion, Subtype.exists]
    have hbdd : BddBelow {r : ℝ | 0 ≤ r ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)} :=
      ⟨0, fun _ hr ↦ hr.1⟩
    constructor
    · intro hlt
      by_cases hμE : ∃ m : ℕ, (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ (m : ℝ))
      · right
        obtain ⟨m, hm⟩ := hμE
        have hne : {r : ℝ | 0 ≤ r ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)}.Nonempty :=
          ⟨(m : ℝ), Nat.cast_nonneg m, hm⟩
        rw [kthNearestDist_apply] at hlt
        obtain ⟨r, ⟨hr0, hrj⟩, hrt⟩ := (csInf_lt_iff hbdd hne).mp hlt
        obtain ⟨q, hrq, hqt⟩ := exists_rat_btwn hrt
        exact ⟨q, ⟨le_trans hr0 hrq.le, hqt⟩,
          le_trans hrj (measure_mono (Metric.closedBall_subset_closedBall hrq.le))⟩
      · exact Or.inl hμE
    · rintro (hnotE | ⟨q, ⟨hq0, hqt⟩, hqj⟩)
      · have hemp : {r : ℝ | 0 ≤ r ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun _ hrj ↦ hnotE ⟨⌈r⌉₊, le_trans hrj
            (measure_mono (Metric.closedBall_subset_closedBall (Nat.le_ceil r)))⟩
        rw [kthNearestDist_apply, hemp, Real.sInf_empty]; exact ht
      · rw [kthNearestDist_apply]
        have hmem : (q : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ r)} :=
          ⟨hq0, hqj⟩
        exact lt_of_le_of_lt (csInf_le hbdd hmem) hqt

/-- Deterministic duality between the `j`-th nearest distance and closed-disk counts on any
locally finite, integer-valued planar measure of infinite total mass: `r < R_j` holds if and only
if the closed disk of radius `r` contains at most `j - 1` points. -/
theorem lt_kthNearestDist_iff_diskCount_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued) (huniv : μ Set.univ = ∞)
    (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 ≤ r) :
    r < kthNearestDist μ u₀ j ↔ diskCount μ u₀ r ≤ j - 1 := by
  have hfin_r : μ (Metric.closedBall u₀ r) < ∞ := (isCompact_closedBall u₀ r).measure_lt_top
  obtain ⟨c, hc⟩ : ∃ c : ℕ, μ (Metric.closedBall u₀ r) = c :=
    hint.exists_eq_natCast measurableSet_closedBall hfin_r
  have hdisk : diskCount μ u₀ r = c := by simp [diskCount_apply, hc]
  obtain ⟨m₀, hm₀⟩ := exists_nat_closedBall_ge_of_univ_eq_top huniv u₀ j
  have hne : {s : ℝ | 0 ≤ s ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ s)}.Nonempty :=
    ⟨(m₀ : ℝ), Nat.cast_nonneg m₀, hm₀⟩
  have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ (j : ℝ≥0∞) ≤ μ (Metric.closedBall u₀ s)} :=
    ⟨0, fun _ hs ↦ hs.1⟩
  constructor
  · intro hlt
    rw [hdisk]
    by_contra hnot
    push Not at hnot
    have hle : kthNearestDist μ u₀ j ≤ r := by
      rw [kthNearestDist_apply]
      exact csInf_le hbdd ⟨hr, by rw [hc]; exact Nat.cast_le.mpr (by omega)⟩
    exact (not_le_of_gt hlt) hle
  · intro hle
    rw [hdisk] at hle
    have hcj : (μ (Metric.closedBall u₀ r)) < (j : ℝ≥0∞) := by
      rw [hc]; exact_mod_cast (by omega : c < j)
    let B : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun m ↦ Metric.closedBall u₀ (r + 1 / ((m : ℝ) + 1))
    have hanti : Antitone B := fun m₁ m₂ hm ↦
      Metric.closedBall_subset_closedBall (by gcongr)
    have hiInter : (⋂ m : ℕ, B m) = Metric.closedBall u₀ r := by
      ext x
      simp only [mem_iInter, B, Metric.mem_closedBall]
      constructor
      · intro hx
        have htend : Tendsto (fun m : ℕ ↦ r + 1 / ((m : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [add_zero] at htend
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hx
      · intro hx m
        have hpos : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
        linarith
    have hB0_fin : μ (B 0) ≠ ∞ :=
      (isCompact_closedBall u₀ (r + 1 / (((0 : ℕ) : ℝ) + 1))).measure_lt_top.ne
    have htendB : Tendsto (fun m : ℕ ↦ μ (B m)) atTop (𝓝 (μ (Metric.closedBall u₀ r))) := by
      rw [← hiInter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
        hanti ⟨0, hB0_fin⟩
    obtain ⟨m, hm⟩ := (htendB.eventually (isOpen_Iio.mem_nhds hcj)).exists
    have hstep : r + 1 / ((m : ℝ) + 1) ≤ kthNearestDist μ u₀ j := by
      rw [kthNearestDist_apply]
      refine le_csInf hne fun s ⟨_, hsj⟩ ↦ ?_
      by_contra hlt_s
      push Not at hlt_s
      exact (not_lt_of_ge
        (le_trans hsj (measure_mono (Metric.closedBall_subset_closedBall hlt_s.le)))) hm
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith

private lemma coe_smul_volume_plane (rate : ℝ≥0) :
    ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) =
      rate • (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Measure.ext fun _ _ ↦ by simp

private lemma volume_plane2D_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = ∞ := by
  by_contra hlt
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ < ∞ :=
    lt_top_iff_ne_top.mpr hlt
  let V : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal
  let r : ℝ := V / Real.pi + 1
  have hr : 1 ≤ r := by
    have hVdiv : 0 ≤ V / Real.pi := div_nonneg ENNReal.toReal_nonneg Real.pi_pos.le
    dsimp only [r]; linarith
  have hle : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ := measure_mono (subset_univ _)
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (sq_nonneg r)] at hle
  have hreal : r ^ 2 * Real.pi ≤ V := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle
  have hmul : r * Real.pi = V + Real.pi := by dsimp only [r]; field_simp [Real.pi_pos.ne']
  have hsq : r * Real.pi ≤ r ^ 2 * Real.pi :=
    mul_le_mul_of_nonneg_right (by nlinarith) Real.pi_pos.le
  linarith [Real.pi_pos]

private lemma ae_planarPPP_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) ∧ (N ω).IsIntegerValued ∧ N ω Set.univ = ∞ := by
  have hPPP' : TauCeti.Probability.IsPoissonRandomMeasure P N
      (rate • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    rwa [← coe_smul_volume_plane rate]
  have hloc : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) := hPPP'.ae_isLocallyFiniteMeasure
  have hint : ∀ᵐ ω ∂P, (N ω).IsIntegerValued := hPPP'.ae_isIntegerValued
  have hΛuniv : (((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) Set.univ) = ∞ := by
    rw [smul_apply, smul_eq_mul, volume_plane2D_univ, ENNReal.mul_top]
    exact ENNReal.coe_ne_zero.mpr hrate.ne'
  have huniv : ∀ᵐ ω ∂P, N ω Set.univ = ∞ := hPPP.ae_eq_top MeasurableSet.univ hΛuniv
  filter_upwards [hloc, hint, huniv] with ω h1 h2 h3 using ⟨h1, h2, h3⟩

/-- First equality of `\label{eq:distance_probability}`: on a homogeneous planar PPP of positive
density `rate`, `P(R_j > r) = P(N_{BS}(π r ^ 2) ≤ j - 1)` for `1 ≤ j` and `0 ≤ r`. -/
theorem kthNearestDist_tail_prob_eq_diskCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : 0 ≤ r) :
    P.real {ω | r < kthNearestDist (N ω) u₀ j} =
      P.real {ω | diskCount (N ω) u₀ r ≤ j - 1} := by
  refine measureReal_congr ?_
  filter_upwards [ae_planarPPP_good hPPP hrate] with ω ⟨hloc, hint, huniv⟩
  exact @lt_kthNearestDist_iff_diskCount_le _ hloc hint huniv u₀ j hj r hr

/-- Second equality of `\label{eq:distance_probability}`: Poisson series expansion of `P(R_j > r)`
over `0 ≤ i ≤ j - 1`. -/
theorem kthNearestDist_tail_prob_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : 0 ≤ r) :
    P.real {ω | r < kthNearestDist (N ω) u₀ j} =
      ∑ i ∈ Finset.range j,
        ((rate : ℝ) * Real.pi * r ^ 2) ^ i / Real.Gamma ((i : ℝ) + 1) *
          Real.exp (-((rate : ℝ) * Real.pi * r ^ 2)) := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  rw [kthNearestDist_tail_prob_eq_diskCount hPPP hrate u₀ hj hr]
  have hmeas : Measurable fun ω ↦ diskCount (N ω) u₀ r :=
    (measurable_diskCount u₀ r).comp hPPP.measurable
  have hset : {ω | diskCount (N ω) u₀ r ≤ j - 1} =
      ⋃ i ∈ Finset.range j, {ω | diskCount (N ω) u₀ r = i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    exact ⟨fun hle ↦ ⟨diskCount (N ω) u₀ r, by omega, rfl⟩, fun ⟨_, hi, heq⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range j) : Set ℕ)
      (fun i ↦ {ω | diskCount (N ω) u₀ r = i}) := fun i _ k _ hik ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hik (h1.symm.trans h2)
  rw [hset, measureReal_biUnion_finset hdisj
    (fun i _ ↦ (measurableSet_singleton i).preimage hmeas)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diskCount_prob_eq hPPP u₀ hr i, Real.Gamma_nat_eq_factorial i]

/-- Third equality of `\label{eq:distance_probability}`: regularized upper incomplete gamma form
`P(R_j > r) = Γ(j, rate * π * r ^ 2) / Γ(j)` for `0 < rate`, `1 ≤ j`, and `0 ≤ r`. -/
theorem kthNearestDist_tail_prob_eq_upperIncompleteGamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : 0 ≤ r) :
    P.real {ω | r < kthNearestDist (N ω) u₀ j} =
      Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi * r ^ 2) / Real.Gamma (j : ℝ) := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hx_nonneg : 0 ≤ (rate : ℝ) * Real.pi * r ^ 2 := by positivity
  rw [kthNearestDist_tail_prob_eq_sum hPPP hrate u₀ hj hr,
    ← Real.regularizedUpperGamma_of_pos_left hj_pos,
    Real.regularizedUpperGamma_natCast (by omega : j ≠ 0) hx_nonneg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.Gamma_nat_eq_factorial i]; ring

/-- Atom-freeness of the `j`-th nearest distance tail: `P(R_j ≥ r) = P(R_j > r)` for every `r : ℝ`
when `0 < rate` and `1 ≤ j`. -/
theorem kthNearestDist_tail_prob_le_eq_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) (r : ℝ) :
    P.real {ω | r ≤ kthNearestDist (N ω) u₀ j} =
      P.real {ω | r < kthNearestDist (N ω) u₀ j} := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  by_cases hr : r ≤ 0
  · have huniv_le : {ω | r ≤ kthNearestDist (N ω) u₀ j} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_trans hr (kthNearestDist_nonneg (N ω) u₀ j)
    have h0 : P.real {ω | 0 < kthNearestDist (N ω) u₀ j} = 1 := by
      rw [kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ hj le_rfl]
      simp [Real.upperIncompleteGamma_zero_right hj_pos, (Real.Gamma_pos_of_pos hj_pos).ne']
    have hmono : P.real {ω | 0 < kthNearestDist (N ω) u₀ j} ≤
        P.real {ω | r < kthNearestDist (N ω) u₀ j} :=
      measureReal_mono (fun ω hω ↦ lt_of_le_of_lt hr hω)
    have hle1 : P.real {ω | r < kthNearestDist (N ω) u₀ j} ≤ 1 := measureReal_le_one
    rw [huniv_le, probReal_univ]; linarith
  · push Not at hr
    let s : ℕ → ℝ := fun m ↦ r * (1 - 1 / ((m : ℝ) + 1))
    have hs_nonneg (m : ℕ) : 0 ≤ s m := by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact mul_nonneg hr.le (sub_nonneg.mpr h1)
    have hs_lt (m : ℕ) : s m < r := by
      dsimp only [s]
      have hpos : 0 < r * (1 / ((m : ℝ) + 1)) := by positivity
      linarith
    have hs_mono : Monotone s := fun m₁ m₂ hm ↦ by dsimp only [s]; gcongr
    let A : ℕ → Set Ω := fun m ↦ {ω | s m < kthNearestDist (N ω) u₀ j}
    have hA_anti : Antitone A := fun m₁ m₂ hm ω hω ↦ lt_of_le_of_lt (hs_mono hm) hω
    have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
      (measurable_kthNearestDist u₀ j).comp hPPP.measurable
    have hA_meas (m : ℕ) : NullMeasurableSet (A m) P :=
      (measurableSet_Ioi.preimage hmeasR).nullMeasurableSet
    have htend_s : Tendsto s atTop (𝓝 r) := by
      have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [s] using tendsto_const_nhds.mul hsub
    have hiInter : (⋂ m : ℕ, A m) = {ω | r ≤ kthNearestDist (N ω) u₀ j} := by
      ext ω
      simp only [mem_iInter, A, Set.mem_ofPred_eq]
      exact ⟨fun hω ↦ le_of_tendsto htend_s (Eventually.of_forall fun m ↦ (hω m).le),
        fun hω m ↦ lt_of_lt_of_le (hs_lt m) hω⟩
    have htend_meas :
        Tendsto (fun m : ℕ ↦ P (A m)) atTop (𝓝 (P {ω | r ≤ kthNearestDist (N ω) u₀ j})) := by
      rw [← hiInter]
      exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
    have htend_real :
        Tendsto (fun m : ℕ ↦ P.real (A m)) atTop
          (𝓝 (P.real {ω | r ≤ kthNearestDist (N ω) u₀ j})) := by
      simp only [measureReal_def]
      exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend_meas
    have hcont : Continuous fun y : ℝ ↦
        Real.regularizedUpperGamma (j : ℝ) ((rate : ℝ) * Real.pi * y ^ 2) :=
      (Real.continuous_regularizedUpperGamma (j : ℝ)).comp (by fun_prop)
    have htend_val :
        Tendsto (fun m : ℕ ↦ P.real (A m)) atTop
          (𝓝 (P.real {ω | r < kthNearestDist (N ω) u₀ j})) := by
      have heq : (fun m : ℕ ↦ P.real (A m)) = fun m : ℕ ↦
          Real.regularizedUpperGamma (j : ℝ) ((rate : ℝ) * Real.pi * (s m) ^ 2) := by
        ext m
        rw [kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ hj (hs_nonneg m),
          Real.regularizedUpperGamma_of_pos_left hj_pos]
      rw [heq, kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ hj hr.le,
        ← Real.regularizedUpperGamma_of_pos_left hj_pos]
      exact (hcont.tendsto r).comp htend_s
    exact tendsto_nhds_unique htend_real htend_val

/-- Every single radius `r : ℝ` has zero probability of coinciding with `kthNearestDist (N ω) u₀ j`
under a homogeneous planar PPP with `0 < rate` and `1 ≤ j`. -/
theorem kthNearestDist_prob_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) (r : ℝ) :
    P.real {ω | kthNearestDist (N ω) u₀ j = r} = 0 := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
    (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  have hunion : {ω | r ≤ kthNearestDist (N ω) u₀ j} =
      {ω | kthNearestDist (N ω) u₀ j = r} ∪ {ω | r < kthNearestDist (N ω) u₀ j} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_union, le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint {ω | kthNearestDist (N ω) u₀ j = r}
      {ω | r < kthNearestDist (N ω) u₀ j} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ (ne_of_gt h2) h1
  have hadd := measureReal_union (μ := P) hdisj (measurableSet_Ioi.preimage hmeasR)
  have heq := kthNearestDist_tail_prob_le_eq_lt hPPP hrate u₀ hj r
  rw [hunion] at heq; linarith

/-- Probability density function of the `j`-th nearest base-station distance `R_j`, repairing the
`Γ(j + 1)` denominator typo in `3.capacity_outage_analysis.tex` (line 73) to `Γ(j)`. -/
def nearestDistPdf (lbs : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  if 0 < r then
    2 * (lbs * Real.pi * r ^ 2) ^ j / (r * Real.Gamma (j : ℝ)) *
      Real.exp (-(lbs * Real.pi * r ^ 2))
  else 0

lemma nearestDistPdf_def :
    nearestDistPdf = fun lbs (j : ℕ) r ↦
      if 0 < r then
        2 * (lbs * Real.pi * r ^ 2) ^ j / (r * Real.Gamma (j : ℝ)) *
          Real.exp (-(lbs * Real.pi * r ^ 2))
      else 0 := by rfl

lemma nearestDistPdf_apply (lbs : ℝ) (j : ℕ) (r : ℝ) :
    nearestDistPdf lbs j r =
      if 0 < r then
        2 * (lbs * Real.pi * r ^ 2) ^ j / (r * Real.Gamma (j : ℝ)) *
          Real.exp (-(lbs * Real.pi * r ^ 2))
      else 0 := by rfl

@[simp, grind =]
lemma nearestDistPdf_of_pos (lbs : ℝ) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    nearestDistPdf lbs j r =
      2 * (lbs * Real.pi * r ^ 2) ^ j / (r * Real.Gamma (j : ℝ)) *
        Real.exp (-(lbs * Real.pi * r ^ 2)) := by
  rw [nearestDistPdf_apply, ite_eq_left hr]

@[simp, grind =]
lemma nearestDistPdf_of_nonpos (lbs : ℝ) (j : ℕ) {r : ℝ} (hr : r ≤ 0) :
    nearestDistPdf lbs j r = 0 := by
  rw [nearestDistPdf_apply, ite_eq_right (not_lt.mpr hr)]

/-- `nearestDistPdf lbs j` is Borel-measurable. -/
@[fun_prop]
theorem measurable_nearestDistPdf (lbs : ℝ) (j : ℕ) : Measurable (nearestDistPdf lbs j) := by
  unfold nearestDistPdf
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- For `0 ≤ lbs` and `1 ≤ j`, `nearestDistPdf lbs j r` is nonnegative for all `r : ℝ`. -/
theorem nearestDistPdf_nonneg {lbs : ℝ} (hlbs : 0 ≤ lbs) {j : ℕ} (hj : 1 ≤ j) (r : ℝ) :
    0 ≤ nearestDistPdf lbs j r := by
  by_cases hr : 0 < r
  · rw [nearestDistPdf_of_pos lbs j hr]
    have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
    have hγ : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
    positivity
  · simp [not_lt.mp hr]

private lemma disjoint_Iic_Ioc (a b : ℝ) : Disjoint (Iic a) (Ioc a b) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1

private lemma setLIntegral_ofReal_eq_zero {f : ℝ → ℝ} (hf : Measurable f) {s : Set ℝ}
    (hs : MeasurableSet s) (h0 : ∀ x ∈ s, f x ≤ 0) :
    ∫⁻ x in s, ENNReal.ofReal (f x) = 0 :=
  (setLIntegral_eq_zero_iff hs hf.ennreal_ofReal).mpr
    (ae_of_all _ fun x hx ↦ ENNReal.ofReal_eq_zero.mpr (h0 x hx))

private lemma hasDerivAt_one_sub_regUpperGamma_sq {lbs : ℝ} (hlbs : 0 < lbs) {j : ℕ}
    (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.regularizedUpperGamma (j : ℝ) (lbs * Real.pi * s ^ 2))
      (nearestDistPdf lbs j r) r := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hu_pos : 0 < lbs * Real.pi * r ^ 2 := by positivity
  have hinner : HasDerivAt (fun s : ℝ ↦ lbs * Real.pi * s ^ 2)
      (lbs * Real.pi * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_mul (lbs * Real.pi)
  have houter := (Real.hasDerivAt_regularizedUpperGamma hj_pos hu_pos).const_sub 1
  refine (houter.comp r hinner).congr_deriv ?_
  rw [nearestDistPdf_of_pos lbs j hr, neg_neg]
  have hrpow : (lbs * Real.pi * r ^ 2) ^ ((j : ℝ) - 1) * (lbs * Real.pi * r ^ 2) =
      (lbs * Real.pi * r ^ 2) ^ j := by
    rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel, Real.rpow_natCast]
  have hγ : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
  symm
  calc
    2 * (lbs * Real.pi * r ^ 2) ^ j / (r * Real.Gamma (j : ℝ)) *
        Real.exp (-(lbs * Real.pi * r ^ 2))
      = 2 * ((lbs * Real.pi * r ^ 2) ^ ((j : ℝ) - 1) * (lbs * Real.pi * r ^ 2)) /
          (r * Real.Gamma (j : ℝ)) * Real.exp (-(lbs * Real.pi * r ^ 2)) := by rw [hrpow]
    _ = (lbs * Real.pi * r ^ 2) ^ ((j : ℝ) - 1) * Real.exp (-(lbs * Real.pi * r ^ 2)) /
          Real.Gamma (j : ℝ) * (lbs * Real.pi * (2 * r)) := by field_simp [hr.ne', hγ]

/-- `nearestDistPdf lbs j` integrates to `1` over `(0, ∞)` for `0 < lbs` and `1 ≤ j`. -/
theorem integral_nearestDistPdf_Ioi {lbs : ℝ} (hlbs : 0 < lbs) {j : ℕ} (hj : 1 ≤ j) :
    ∫ r in Set.Ioi (0 : ℝ), nearestDistPdf lbs j r = 1 := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  let g : ℝ → ℝ := fun s ↦ 1 - Real.regularizedUpperGamma (j : ℝ) (lbs * Real.pi * s ^ 2)
  have hcont : Continuous g :=
    continuous_const.sub ((Real.continuous_regularizedUpperGamma (j : ℝ)).comp (by fun_prop))
  have htend_sq : Tendsto (fun s : ℝ ↦ lbs * Real.pi * s ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num))
  have htend_g : Tendsto g atTop (𝓝 1) := by
    simpa [g] using tendsto_const_nhds.sub
      ((Real.tendsto_regularizedUpperGamma_atTop (j : ℝ)).comp htend_sq)
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    hcont.continuousAt.continuousWithinAt
    (fun r hr ↦ hasDerivAt_one_sub_regUpperGamma_sq hlbs hj hr)
    (fun r _ ↦ nearestDistPdf_nonneg hlbs.le hj r) htend_g
  have hg0 : g 0 = 0 := by simp [g, Real.regularizedUpperGamma_zero_right hj_pos]
  linarith

/-- Pushforward law of the `j`-th nearest base-station distance `R_j`: for `0 < rate` and `1 ≤ j`,
`P.map (fun ω ↦ kthNearestDist (N ω) u₀ j)` is absolutely continuous with respect to Lebesgue
measure with density `nearestDistPdf (rate : ℝ) j`. -/
theorem map_kthNearestDist_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) :
    P.map (fun ω ↦ kthNearestDist (N ω) u₀ j) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (nearestDistPdf (rate : ℝ) j r)) := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
    (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  let g : ℝ → ℝ := fun s ↦ 1 - Real.regularizedUpperGamma (j : ℝ) ((rate : ℝ) * Real.pi * s ^ 2)
  have hcont_g : Continuous g :=
    continuous_const.sub ((Real.continuous_regularizedUpperGamma (j : ℝ)).comp (by fun_prop))
  have hg0 : g 0 = 0 := by simp [g, Real.regularizedUpperGamma_zero_right hj_pos]
  have hIic0 : ∫⁻ s in Iic (0 : ℝ), ENNReal.ofReal (nearestDistPdf (rate : ℝ) j s) = 0 :=
    setLIntegral_ofReal_eq_zero (measurable_nearestDistPdf _ _) measurableSet_Iic fun s hs ↦ by
      rw [nearestDistPdf_of_nonpos _ _ hs]
  have hIic (r : ℝ) :
      (volume.withDensity (fun s ↦ ENNReal.ofReal (nearestDistPdf (rate : ℝ) j s))) (Iic r) =
        P.map (fun ω ↦ kthNearestDist (N ω) u₀ j) (Iic r) := by
    rw [withDensity_apply _ measurableSet_Iic, Measure.map_apply hmeasR measurableSet_Iic]
    by_cases hr : r ≤ 0
    · rw [setLIntegral_ofReal_eq_zero (measurable_nearestDistPdf _ _) measurableSet_Iic fun s hs ↦
        by rw [nearestDistPdf_of_nonpos _ _ (le_trans hs hr)]]
      have hsub : ((fun ω ↦ kthNearestDist (N ω) u₀ j) ⁻¹' Iic r) ⊆
          {ω | kthNearestDist (N ω) u₀ j = 0} := fun ω hω ↦
        le_antisymm (le_trans hω hr) (kthNearestDist_nonneg (N ω) u₀ j)
      have h0prob : P {ω | kthNearestDist (N ω) u₀ j = 0} = 0 := by
        have h := kthNearestDist_prob_eq_zero hPPP hrate u₀ hj 0
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
        exact h.resolve_right (measure_ne_top P _)
      exact (measure_mono_null hsub h0prob).symm
    · push Not at hr
      have hsplit : Iic r = Iic 0 ∪ Ioc 0 r := (Iic_union_Ioc_eq_Iic hr.le).symm
      nth_rw 1 [hsplit]
      rw [lintegral_union measurableSet_Ioc (disjoint_Iic_Ioc 0 r), hIic0, zero_add]
      have hint_Ioc : IntegrableOn (nearestDistPdf (rate : ℝ) j) (Ioc 0 r) :=
        _root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont_g.continuousOn
          (fun s hs ↦ hasDerivAt_one_sub_regUpperGamma_sq hrate_pos hj hs.1)
          (fun s _ ↦ nearestDistPdf_nonneg hrate_pos.le hj s)
      have hftc : ∫ s in Ioc 0 r, nearestDistPdf (rate : ℝ) j s = g r := by
        have h := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hr.le
          hcont_g.continuousOn
          (fun s hs ↦ hasDerivAt_one_sub_regUpperGamma_sq hrate_pos hj hs.1)
          (fun s _ ↦ nearestDistPdf_nonneg hrate_pos.le hj s)
        rw [_root_.intervalIntegral.integral_of_le hr.le, hg0, sub_zero] at h; exact h
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (ae_of_all _ fun s ↦ nearestDistPdf_nonneg hrate_pos.le hj s), hftc]
      have hcdf : P.real ((fun ω ↦ kthNearestDist (N ω) u₀ j) ⁻¹' Iic r) = g r := by
        have hcompl : ((fun ω ↦ kthNearestDist (N ω) u₀ j) ⁻¹' Iic r) =
            {ω | r < kthNearestDist (N ω) u₀ j}ᶜ := by
          ext ω; simp only [mem_preimage, mem_Iic, mem_compl_iff, Set.mem_ofPred_eq, not_lt]
        have hmeas_gt : MeasurableSet {ω | r < kthNearestDist (N ω) u₀ j} :=
          measurableSet_Ioi.preimage hmeasR
        rw [hcompl, probReal_compl_eq_one_sub hmeas_gt,
          kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ hj hr.le,
          ← Real.regularizedUpperGamma_of_pos_left hj_pos]
      rw [← hcdf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have _ : IsFiniteMeasure
      (volume.withDensity (fun s ↦ ENNReal.ofReal (nearestDistPdf (rate : ℝ) j s))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2)]
    have hint_Ioi : IntegrableOn (nearestDistPdf (rate : ℝ) j) (Ioi (0 : ℝ)) := by
      refine integrableOn_Ioi_deriv_of_nonneg hcont_g.continuousAt.continuousWithinAt
        (fun s hs ↦ hasDerivAt_one_sub_regUpperGamma_sq hrate_pos hj hs)
        (fun s _ ↦ nearestDistPdf_nonneg hrate_pos.le hj s) (l := 1) ?_
      have htend_sq : Tendsto (fun s : ℝ ↦ (rate : ℝ) * Real.pi * s ^ 2) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num))
      simpa [g] using tendsto_const_nhds.sub
        ((Real.tendsto_regularizedUpperGamma_atTop (j : ℝ)).comp htend_sq)
    rw [hIic0, zero_add, ← ofReal_integral_eq_lintegral_ofReal hint_Ioi
      (ae_of_all _ fun s ↦ nearestDistPdf_nonneg hrate_pos.le hj s),
      integral_nearestDistPdf_Ioi hrate_pos hj]
    exact ENNReal.ofReal_lt_top
  exact (Measure.ext_of_Iic _ _ hIic).symm

/-- At `j = 2` and any `0 < lbs`, the unnumbered formula in `3.capacity_outage_analysis.tex`
(line 73) with `Γ(j + 1)` in the denominator integrates over `(0, ∞)` to `1 / 2` rather than `1`. -/
theorem integral_paper_nearestDistPdf_eq_half {lbs : ℝ} (hlbs : 0 < lbs) :
    (∫ r in Set.Ioi (0 : ℝ),
        2 * (lbs * Real.pi * r ^ 2) ^ 2 / (r * Real.Gamma ((2 : ℝ) + 1)) *
          Real.exp (-(lbs * Real.pi * r ^ 2))) = 1 / 2 := by
  have heq : EqOn
      (fun r : ℝ ↦ 2 * (lbs * Real.pi * r ^ 2) ^ 2 / (r * Real.Gamma ((2 : ℝ) + 1)) *
        Real.exp (-(lbs * Real.pi * r ^ 2)))
      (fun r : ℝ ↦ (1 / 2 : ℝ) * nearestDistPdf lbs 2 r) (Set.Ioi 0) := by
    intro r hr
    dsimp only
    rw [nearestDistPdf_of_pos lbs 2 hr, Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_nearestDistPdf_Ioi hlbs (by norm_num : 1 ≤ 2), mul_one]

/-- Counterexample showing that the `Γ(j + 1)` formula in `3.capacity_outage_analysis.tex`
(line 73) does not integrate to `1` over `(0, ∞)` at `j = 2` for any `0 < lbs`. -/
theorem integral_paper_nearestDistPdf_ne_one {lbs : ℝ} (hlbs : 0 < lbs) :
    (∫ r in Set.Ioi (0 : ℝ),
        2 * (lbs * Real.pi * r ^ 2) ^ 2 / (r * Real.Gamma ((2 : ℝ) + 1)) *
          Real.exp (-(lbs * Real.pi * r ^ 2))) ≠ 1 := by
  rw [integral_paper_nearestDistPdf_eq_half hlbs]; norm_num

end Papers.arxiv_2104_09823

end
