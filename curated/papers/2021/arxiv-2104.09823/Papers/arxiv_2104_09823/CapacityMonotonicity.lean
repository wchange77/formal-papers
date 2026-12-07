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

public import Papers.arxiv_2104_09823.HighSnrCapacity
public import Papers.arxiv_2104_09823.LinkFailures

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expected Multi-Connectivity Channel Capacity, Theorem 2 Monotonicity, and Non-Vacuity

This module formalizes Section IV-E (including Theorem 2) of Weedage, Stegehuis, and Bayhan,
*Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless Networks*
(`arXiv:2104.09823v1`), together with a concrete joint intended-domain non-vacuity witness on
`planarPoissonLaw`.

## Main declarations

* `integrable_userChannelCapacity_natSizeBias`, `expectation_channel_j_of_measure_zero`,
  `expectation_channel_j_bsDegreeMeasure`, `expectation_sumChannelCapacity_of_measure_zero`:
  joint integrability and product-law expected per-link and sum channel capacity
  (`\label{eq:expectation_channel_j}`).
* `highSnrCapApprox`, `abs_expectation_channel_one_sub_le`,
  `abs_expectation_userChannelCapacity_one_sub_le`, `expectation_channel_gt_one_asymp`:
  high-SNR per-link capacity approximations and error bounds
  (`\label{eq:expected_channel_approx_jgeq1}`).
* `sum_range_harmonic`, `highSnrSumCapApprox`, `sum_highSnrCapApprox_eq`: harmonic summation
  identity and high-SNR expected sum capacity formula (`\label{eq:c_sum_approx}`).
* `strictAntiOn_highSnrSumCapApprox`, `highSnrSumCapApprox_not_strictAnti_of_one_lt`: Theorem 2
  (`\label{th:decreasing_snr}`) for `lbs * π < 1` and sharpness witness for `1 < lbs * π`.
* `intended_domain_nonvacuity_witness`: joint realization of all standing hypotheses on
  `planarPoissonLaw (1 / 100)`.

## Source correspondence

* `3.capacity_outage_analysis.tex`: Section IV-E (`\label{eq:expectation_channel_j}`,
  `\label{eq:expected_channel_approx_jgeq1}`, `\label{eq:c_sum_approx}`, Theorem 2
  `\label{th:decreasing_snr}`, lines 137-179).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section IV-E: Expected Channel Capacity -/

/-- Joint integrability of `userChannelCapacity` under the product of a size-biased degree law
`natSizeBias μ` (with positive finite mean) and a homogeneous planar PPP `(P, N)` for `0 < c` and
`0 ≤ α`. -/
theorem integrable_userChannelCapacity_natSizeBias {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) {μ : Measure ℕ} (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ)
    (hMean : 0 < ∫ n : ℕ, (n : ℝ) ∂μ) (wTotBar : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α) {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun z : ℕ × Ω ↦ userChannelCapacity wTotBar (rate : ℝ) z.1
        (linkSNR c α (kthNearestDist (N z.2) u₀ j)))
      ((ProbabilityTheory.natSizeBias μ).prod P) := by
  have hlint_eq : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂μ) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    simp_rw [ENNReal.ofReal_natCast] at h1
    exact h1.symm
  let _ : IsProbabilityMeasure (ProbabilityTheory.natSizeBias μ) :=
    ProbabilityTheory.isProbabilityMeasure_natSizeBias
      (by rw [hlint_eq]; exact ENNReal.ofReal_pos.mpr hMean)
      (by rw [hlint_eq]; exact ENNReal.ofReal_ne_top)
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have h1 := integrable_inv_natSizeBias hInt hMean wTotBar (rate : ℝ)
  have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
    (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  let _ : IsProbabilityMeasure
      (volume.withDensity fun r ↦ ENNReal.ofReal (nearestDistPdf (rate : ℝ) j r)) := by
    rw [← map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj]
    exact (Measure.isProbabilityMeasure_map_iff hmeasR.aemeasurable).mpr inferInstance
  have hmeas_log : Measurable fun r : ℝ ↦ Real.logb 2 (1 + linkSNR c α r) := by
    unfold Real.logb
    fun_prop
  have hIntMap : Integrable (fun r : ℝ ↦ Real.logb 2 (1 + linkSNR c α r))
      (volume.withDensity fun r ↦ ENNReal.ofReal (nearestDistPdf (rate : ℝ) j r)) := by
    refine Integrable.of_bound hmeas_log.aestronglyMeasurable (Real.logb 2 (1 + c))
      (ae_of_all _ fun r ↦ ?_)
    have hpos : 0 < linkSNR c α r := linkSNR_pos hc α r
    have hle : linkSNR c α r ≤ c := linkSNR_le_self hc.le hα r
    have hnonneg : 0 ≤ Real.logb 2 (1 + linkSNR c α r) :=
      Real.logb_nonneg one_lt_two (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  rw [← map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj] at hIntMap
  have h2 : Integrable (fun ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j))) P :=
    (integrable_map_measure hmeas_log.aestronglyMeasurable hmeasR.aemeasurable).mp hIntMap
  simpa only [userChannelCapacity_apply] using h1.mul_prod h2

/-- Expected per-link channel capacity `\label{eq:expectation_channel_j}` under a zero-atom
degree distribution `μ` on `ℕ` with mean `k * (lu / rate)` independent of the planar PPP
`(P, N)`: joint integrability and `E[C_j] = (wTotBar / (k * lu)) * E[log₂(1 + SNR_j)]`. -/
theorem expectation_channel_j_of_measure_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} (hk : 1 ≤ k) {lu : ℝ} (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / (rate : ℝ))) (h0 : μ {0} = 0)
    (wTotBar : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun z : ℕ × Ω ↦ userChannelCapacity wTotBar (rate : ℝ) z.1
        (linkSNR c α (kthNearestDist (N z.2) u₀ j)))
      ((ProbabilityTheory.natSizeBias μ).prod P) ∧
    (∫ z : ℕ × Ω, userChannelCapacity wTotBar (rate : ℝ) z.1
        (linkSNR c α (kthNearestDist (N z.2) u₀ j))
      ∂((ProbabilityTheory.natSizeBias μ).prod P)) =
      wTotBar / ((k : ℝ) * lu) *
        ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂μ := by rw [hMean]; positivity
  refine ⟨integrable_userChannelCapacity_natSizeBias hPPP hrate hInt hMean_pos wTotBar u₀ hc hα hj,
    ?_⟩
  have hlint_eq : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂μ) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    simp_rw [ENNReal.ofReal_natCast] at h1
    exact h1.symm
  let _ : IsProbabilityMeasure (ProbabilityTheory.natSizeBias μ) :=
    ProbabilityTheory.isProbabilityMeasure_natSizeBias
      (by rw [hlint_eq]; exact ENNReal.ofReal_pos.mpr hMean_pos)
      (by rw [hlint_eq]; exact ENNReal.ofReal_ne_top)
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  simp only [userChannelCapacity_apply]
  rw [MeasureTheory.integral_prod_mul
      (f := fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
      (g := fun ω : Ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j))),
    integral_inv_natSizeBias_of_measure_zero hInt hk hrate_pos hlu hMean h0 wTotBar]

/-- Expected per-link channel capacity under the negative-binomial degree distribution
`bsDegreeMeasure a k (lu / rate)` independent of `(P, N)`, carrying the zero-degree adjustment
factor `1 - (a / (k * (lu / rate) + a)) ^ a` from `\label{eq:expectation_w_general}`. -/
theorem expectation_channel_j_bsDegreeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) {a lu : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (hlu : 0 < lu)
    (wTotBar : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun z : ℕ × Ω ↦ userChannelCapacity wTotBar (rate : ℝ) z.1
        (linkSNR c α (kthNearestDist (N z.2) u₀ j)))
      ((ProbabilityTheory.natSizeBias (bsDegreeMeasure a k (lu / (rate : ℝ)))).prod P) ∧
    (∫ z : ℕ × Ω, userChannelCapacity wTotBar (rate : ℝ) z.1
        (linkSNR c α (kthNearestDist (N z.2) u₀ j))
      ∂((ProbabilityTheory.natSizeBias (bsDegreeMeasure a k (lu / (rate : ℝ)))).prod P)) =
      wTotBar / ((k : ℝ) * lu) *
          (1 - (a / ((k : ℝ) * (lu / (rate : ℝ)) + a)) ^ a) *
        ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hlam : 0 ≤ lu / (rate : ℝ) := (div_pos hlu hrate_pos).le
  let _ : IsProbabilityMeasure (bsDegreeMeasure a k (lu / (rate : ℝ))) :=
    isProbabilityMeasure_bsDegreeMeasure ha hlam
  have hInt := integrable_bsDegreeMeasure (k := k) ha hlam
  have hMean_eq := integral_bsDegreeMeasure (k := k) ha hlam
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂bsDegreeMeasure a k (lu / (rate : ℝ)) := by
    rw [hMean_eq]; exact mul_pos hk_pos (div_pos hlu hrate_pos)
  refine ⟨integrable_userChannelCapacity_natSizeBias hPPP hrate hInt hMean_pos wTotBar u₀ hc hα hj,
    ?_⟩
  have hlint_eq : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂bsDegreeMeasure a k (lu / (rate : ℝ))) =
      ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂bsDegreeMeasure a k (lu / (rate : ℝ))) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    simp_rw [ENNReal.ofReal_natCast] at h1
    exact h1.symm
  let _ : IsProbabilityMeasure
      (ProbabilityTheory.natSizeBias (bsDegreeMeasure a k (lu / (rate : ℝ)))) :=
    ProbabilityTheory.isProbabilityMeasure_natSizeBias
      (by rw [hlint_eq]; exact ENNReal.ofReal_pos.mpr hMean_pos)
      (by rw [hlint_eq]; exact ENNReal.ofReal_ne_top)
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  simp only [userChannelCapacity_apply]
  rw [MeasureTheory.integral_prod_mul
      (f := fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
      (g := fun ω : Ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j))),
    integral_userBandwidth_natSizeBias_bsDegreeMeasure ha hk hrate_pos hlu wTotBar]

private lemma sum_fin_succ_eq_Icc (k : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin k, f (j.1 + 1)) = ∑ m ∈ Finset.Icc 1 k, f m := by
  refine Finset.sum_bij (fun (j : Fin k) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

/-- Expected multi-connectivity sum channel capacity `E[C^k_{sum}]`
(`\label{eq:sum_channel_capacity}`, Section IV-E line 153) under i.i.d. size-biased degrees from a
zero-atom law `μ` independent of `(P, N)`:
`E[C^k_{sum}] = (wTotBar / (k * lu)) * ∑_{j=1}^k E[log₂(1 + SNR_j)]`. -/
theorem expectation_sumChannelCapacity_of_measure_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} (hk : 1 ≤ k) {lu : ℝ} (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / (rate : ℝ))) (h0 : μ {0} = 0)
    (wTotBar : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α) :
    (∫ z : (Fin k → ℕ) × Ω, sumChannelCapacity wTotBar (rate : ℝ) k z.1
        (fun j : Fin k ↦ linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1)))
      ∂((Measure.pi fun _ : Fin k ↦ ProbabilityTheory.natSizeBias μ).prod P)) =
      wTotBar / ((k : ℝ) * lu) *
        ∑ j ∈ Finset.Icc 1 k,
          ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hMean_pos : 0 < ∫ n : ℕ, (n : ℝ) ∂μ := by rw [hMean]; positivity
  have hlint_eq : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂μ) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun n ↦ Nat.cast_nonneg n)
    simp_rw [ENNReal.ofReal_natCast] at h1
    exact h1.symm
  let ν : Measure ℕ := ProbabilityTheory.natSizeBias μ
  let _ : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_natSizeBias
      (by rw [hlint_eq]; exact ENNReal.ofReal_pos.mpr hMean_pos)
      (by rw [hlint_eq]; exact ENNReal.ofReal_ne_top)
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hint1 : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ))) ν :=
    integrable_inv_natSizeBias hInt hMean_pos wTotBar (rate : ℝ)
  have hint_prod (j : Fin k) :
      Integrable (fun z : (Fin k → ℕ) × Ω ↦
          userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
            (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1))))
        ((Measure.pi fun _ : Fin k ↦ ν).prod P) := by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have hmeas_j : Measurable fun d : Fin k → ℕ ↦ d j := measurable_pi_apply j
    have h1_map : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
        (Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
      rw [hmp.map_eq]
      exact hint1
    have h1j : Integrable (fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (Measure.pi fun _ : Fin k ↦ ν) :=
      (integrable_map_measure (g := fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
        Measurable.of_discrete.aestronglyMeasurable hmeas_j.aemeasurable).mp h1_map
    have h2j := integrable_logb_one_add_linkSNR hPPP u₀ hc hα (j.1 + 1)
    simpa only [userChannelCapacity_apply] using h1j.mul_prod h2j
  simp only [sumChannelCapacity_apply]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod j]
  have hterm (j : Fin k) :
      (∫ z : (Fin k → ℕ) × Ω,
          userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
            (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1)))
        ∂((Measure.pi fun _ : Fin k ↦ ν).prod P)) =
        wTotBar / ((k : ℝ) * lu) *
          ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1))) ∂P := by
    simp only [userChannelCapacity_apply]
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have hmeas_j : Measurable fun d : Fin k → ℕ ↦ d j := measurable_pi_apply j
    have heval_int :
        (∫ x : Fin k → ℕ, wTotBar / ((rate : ℝ) * (x j : ℝ)) ∂Measure.pi fun _ : Fin k ↦ ν) =
          ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by
      calc
        (∫ x : Fin k → ℕ, wTotBar / ((rate : ℝ) * (x j : ℝ)) ∂Measure.pi fun _ : Fin k ↦ ν)
          = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ))
              ∂(Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
            rw [integral_map hmeas_j.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
        _ = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by rw [hmp.map_eq]
    rw [MeasureTheory.integral_prod_mul
        (f := fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (g := fun ω : Ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1)))),
      heval_int,
      integral_inv_natSizeBias_of_measure_zero hInt hk hrate_pos hlu hMean h0 wTotBar]
  simp_rw [hterm, ← Finset.mul_sum,
    sum_fin_succ_eq_Icc k
      (fun m ↦ ∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ m)) ∂P)]

/-- High-SNR per-link capacity approximation (`\label{eq:expected_channel_approx_jgeq1}`,
`3.capacity_outage_analysis.tex`, lines 144-145), guarded to positive domain parameters `0 < lu`,
`0 < lbs`, `0 < c`, `0 < α`, `1 ≤ k`, and `1 ≤ j`. -/
def highSnrCapApprox (wTotBar lu lbs c α : ℝ) (k j : ℕ) : ℝ :=
  if 0 < lu ∧ 0 < lbs ∧ 0 < c ∧ 0 < α ∧ 1 ≤ k ∧ 1 ≤ j then
    wTotBar / ((k : ℝ) * lu) * (α / (2 * Real.log 2) *
      (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
        if j = 1 then lbs * Real.pi else (harmonic (j - 1) : ℝ)))
  else 0

lemma highSnrCapApprox_def :
    highSnrCapApprox = fun wTotBar lu lbs c α (k j : ℕ) ↦
      if 0 < lu ∧ 0 < lbs ∧ 0 < c ∧ 0 < α ∧ 1 ≤ k ∧ 1 ≤ j then
        wTotBar / ((k : ℝ) * lu) * (α / (2 * Real.log 2) *
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
            if j = 1 then lbs * Real.pi else (harmonic (j - 1) : ℝ)))
      else 0 := by rfl

lemma highSnrCapApprox_apply (wTotBar lu lbs c α : ℝ) (k j : ℕ) :
    highSnrCapApprox wTotBar lu lbs c α k j =
      if 0 < lu ∧ 0 < lbs ∧ 0 < c ∧ 0 < α ∧ 1 ≤ k ∧ 1 ≤ j then
        wTotBar / ((k : ℝ) * lu) * (α / (2 * Real.log 2) *
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
            if j = 1 then lbs * Real.pi else (harmonic (j - 1) : ℝ)))
      else 0 := by rfl

@[simp, grind =]
lemma highSnrCapApprox_of_pos (wTotBar : ℝ) {lu lbs c α : ℝ} (hlu : 0 < lu) (hlbs : 0 < lbs)
    (hc : 0 < c) (hα : 0 < α) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    highSnrCapApprox wTotBar lu lbs c α k j =
      wTotBar / ((k : ℝ) * lu) * (α / (2 * Real.log 2) *
        (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
          if j = 1 then lbs * Real.pi else (harmonic (j - 1) : ℝ))) := by
  rw [highSnrCapApprox_apply, ite_eq_left ⟨hlu, hlbs, hc, hα, hk, hj⟩]

/-- Scaled `j = 1` high-SNR capacity approximation error bound. -/
theorem abs_expectation_channel_one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (hlp1 : (rate : ℝ) * Real.pi ≤ 1) (u₀ : EuclideanSpace ℝ (Fin 2))
    {wTotBar lu c α : ℝ} (hw : 0 ≤ wTotBar) (hlu : 0 < lu) (hc : Real.exp 1 ≤ c) (hα : 0 < α)
    {k : ℕ} (hk : 1 ≤ k) :
    |wTotBar / ((k : ℝ) * lu) *
          (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ 1)) ∂P) -
        highSnrCapApprox wTotBar lu (rate : ℝ) c α k 1| ≤
      wTotBar / ((k : ℝ) * lu) *
        ((1 + α / (2 * Real.log 2)) * (snrScalePhi (rate : ℝ) c α)⁻¹ +
          α / (8 * Real.log 2) * ((rate : ℝ) * Real.pi) ^ 2 +
          Real.log c * c⁻¹ / Real.log 2 +
          (Real.log 2)⁻¹ * ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ 1))⁻¹ ∂P) := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpre : 0 ≤ wTotBar / ((k : ℝ) * lu) := div_nonneg hw (mul_pos hk_pos hlu).le
  rw [highSnrCapApprox_of_pos wTotBar hlu hrate_pos hc0 hα hk (le_refl 1), ite_eq_left rfl,
    ← mul_sub, abs_mul, abs_of_nonneg hpre]
  exact mul_le_mul_of_nonneg_left
    (abs_expectation_log_snr_one_sub_le hPPP hrate hlp1 u₀ hc hα) hpre

/-- Quantitative `j = 1` high-SNR approximation error bound for the product-law expected channel
capacity `E[C_1]` (`\label{eq:expected_channel_approx_jgeq1}`, line 144). -/
theorem abs_expectation_userChannelCapacity_one_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (hlp1 : (rate : ℝ) * Real.pi ≤ 1) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} (hk : 1 ≤ k) {lu : ℝ} (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / (rate : ℝ))) (h0 : μ {0} = 0)
    {wTotBar : ℝ} (hw : 0 ≤ wTotBar) (u₀ : EuclideanSpace ℝ (Fin 2))
    {c α : ℝ} (hc : Real.exp 1 ≤ c) (hα : 0 < α) :
    |(∫ z : ℕ × Ω, userChannelCapacity wTotBar (rate : ℝ) z.1
          (linkSNR c α (kthNearestDist (N z.2) u₀ 1))
        ∂((ProbabilityTheory.natSizeBias μ).prod P)) -
        highSnrCapApprox wTotBar lu (rate : ℝ) c α k 1| ≤
      wTotBar / ((k : ℝ) * lu) *
        ((1 + α / (2 * Real.log 2)) * (snrScalePhi (rate : ℝ) c α)⁻¹ +
          α / (8 * Real.log 2) * ((rate : ℝ) * Real.pi) ^ 2 +
          Real.log c * c⁻¹ / Real.log 2 +
          (Real.log 2)⁻¹ * ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ 1))⁻¹ ∂P) := by
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  rw [(expectation_channel_j_of_measure_zero hPPP hrate hInt hk hlu hMean h0 wTotBar u₀ hc0
    hα.le (le_refl 1)).2]
  exact abs_expectation_channel_one_sub_le hPPP hrate hlp1 u₀ hw hlu hc hα hk

/-- Repaired high-SNR expansion of the product-law expected channel capacity `E[C_j]` for `j ≥ 2`
(`\label{eq:expected_channel_approx_jgeq1}`, line 145), retaining the scaled Geddes residual
`-(wTotBar / (k * lu)) * (α / (2 ln 2 * Γ(j))) * G_j(rate * π)`. -/
theorem expectation_channel_gt_one_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} (hk : 1 ≤ k) {lu : ℝ} (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / (rate : ℝ))) (h0 : μ {0} = 0)
    (wTotBar : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 2 ≤ j) :
    ∃ δ₁ δ₂ δ₃ δ₄ : ℝ → ℝ,
      (∀ {c : ℝ}, 1 ≤ c →
        (∫ z : ℕ × Ω, userChannelCapacity wTotBar (rate : ℝ) z.1
            (linkSNR c α (kthNearestDist (N z.2) u₀ j))
          ∂((ProbabilityTheory.natSizeBias μ).prod P)) -
            (highSnrCapApprox wTotBar lu (rate : ℝ) c α k j -
              wTotBar / ((k : ℝ) * lu) * (α / (2 * Real.log 2 * Real.Gamma (j : ℝ)) *
                Real.geddesIncompleteGammaSeries j ((rate : ℝ) * Real.pi))) =
          δ₁ c + δ₂ c + δ₃ c + δ₄ c) ∧
      δ₁ =O[atTop] (fun c : ℝ ↦ Real.exp (-snrScalePhi (rate : ℝ) c α) *
        (snrScalePhi (rate : ℝ) c α) ^ j) ∧
      (fun c : ℝ ↦ δ₁ c + δ₂ c) =O[atTop] (fun c : ℝ ↦
        (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
          (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ))) ∧
      δ₃ =O[atTop] (fun c : ℝ ↦ Real.log c * c⁻¹) ∧
      δ₄ =O[atTop] (fun c : ℝ ↦ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P) := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  obtain ⟨d₁, d₂, d₃, d₄, hsplit, hd1, hd12, hd3, hd4⟩ :=
    expectation_log_snr_gt_one_asymp hPPP hrate u₀ hα hj
  let s : ℝ := wTotBar / ((k : ℝ) * lu)
  refine ⟨fun c ↦ s * d₁ c, fun c ↦ s * d₂ c, fun c ↦ s * d₃ c, fun c ↦ s * d₄ c,
    ?_, hd1.const_mul_left s, ?_, hd3.const_mul_left s, hd4.const_mul_left s⟩
  · intro c hc
    have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hj1 : 1 ≤ j := le_trans (by decide) hj
    rw [(expectation_channel_j_of_measure_zero hPPP hrate hInt hk hlu hMean h0 wTotBar u₀ hc0
        hα.le hj1).2,
      highSnrCapApprox_of_pos wTotBar hlu hrate_pos hc0 hα hk hj1,
      ite_eq_right (by omega : j ≠ 1)]
    have hmul : s * (d₁ c + d₂ c + d₃ c + d₄ c) = s * d₁ c + s * d₂ c + s * d₃ c + s * d₄ c := by
      ring
    rw [← hmul, ← hsplit hc]
    dsimp only [s]
    ring
  · simpa only [← mul_add] using hd12.const_mul_left s

/-! ### Sum Capacity Identity, Theorem 2, and Non-Vacuity Witness -/

/-- Harmonic-number summation identity `∑_{j=0}^{k-1} H_j = k * H_k - k`
(`3.capacity_outage_analysis.tex`, line 159). -/
theorem sum_range_harmonic (k : ℕ) :
    (∑ j ∈ Finset.range k, (harmonic j : ℝ)) =
      (k : ℝ) * (harmonic k : ℝ) - (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_add_one]
    field_simp [(Nat.cast_add_one_pos k).ne']
    ring

/-- High-SNR expected sum channel capacity approximation `\label{eq:c_sum_approx}`:
`E[C^k_{sum}] ≈ (wTotBar / lu) * (α / (2 ln 2)) * (ln ϕ + γ + 1 - (H_k + lbs * π / k))`,
guarded to positive domain parameters `0 < lu`, `0 < lbs`, `0 < c`, `0 < α`, and `1 ≤ k`. -/
def highSnrSumCapApprox (wTotBar lu lbs c α : ℝ) (k : ℕ) : ℝ :=
  if 0 < lu ∧ 0 < lbs ∧ 0 < c ∧ 0 < α ∧ 1 ≤ k then
    wTotBar / lu * (α / (2 * Real.log 2) *
      (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
        ((harmonic k : ℝ) + lbs * Real.pi / (k : ℝ))))
  else 0

lemma highSnrSumCapApprox_def :
    highSnrSumCapApprox = fun wTotBar lu lbs c α (k : ℕ) ↦
      if 0 < lu ∧ 0 < lbs ∧ 0 < c ∧ 0 < α ∧ 1 ≤ k then
        wTotBar / lu * (α / (2 * Real.log 2) *
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
            ((harmonic k : ℝ) + lbs * Real.pi / (k : ℝ))))
      else 0 := by rfl

lemma highSnrSumCapApprox_apply (wTotBar lu lbs c α : ℝ) (k : ℕ) :
    highSnrSumCapApprox wTotBar lu lbs c α k =
      if 0 < lu ∧ 0 < lbs ∧ 0 < c ∧ 0 < α ∧ 1 ≤ k then
        wTotBar / lu * (α / (2 * Real.log 2) *
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
            ((harmonic k : ℝ) + lbs * Real.pi / (k : ℝ))))
      else 0 := by rfl

@[simp, grind =]
lemma highSnrSumCapApprox_of_pos (wTotBar : ℝ) {lu lbs c α : ℝ} (hlu : 0 < lu) (hlbs : 0 < lbs)
    (hc : 0 < c) (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    highSnrSumCapApprox wTotBar lu lbs c α k =
      wTotBar / lu * (α / (2 * Real.log 2) *
        (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
          ((harmonic k : ℝ) + lbs * Real.pi / (k : ℝ)))) := by
  rw [highSnrSumCapApprox_apply, ite_eq_left ⟨hlu, hlbs, hc, hα, hk⟩]

/-- Exact summation identity `∑ j ∈ Finset.Icc 1 k, highSnrCapApprox ... k j = highSnrSumCapApprox`
for all `0 < lu`, `0 < lbs`, `0 < c`, `0 < α`, and `1 ≤ k` (`\label{eq:c_sum_approx}`). -/
theorem sum_highSnrCapApprox_eq {wTotBar lu lbs c α : ℝ} (hlu : 0 < lu) (hlbs : 0 < lbs)
    (hc : 0 < c) (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, highSnrCapApprox wTotBar lu lbs c α k j) =
      highSnrSumCapApprox wTotBar lu lbs c α k := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
    highSnrCapApprox_of_pos wTotBar hlu hlbs hc hα hk (le_refl 1), ite_eq_left rfl]
  have hrest :
      (∑ j ∈ Finset.Ico 2 (k + 1), highSnrCapApprox wTotBar lu lbs c α k j) =
        ∑ m ∈ Finset.Ico 1 k,
          wTotBar / ((k : ℝ) * lu) * (α / (2 * Real.log 2) *
            (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
              (harmonic m : ℝ))) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h
      have hj1 := (Finset.mem_Ico.mp hj₁).1
      have hj2 := (Finset.mem_Ico.mp hj₂).1
      omega
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.succ_sub_one m⟩
    · intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [highSnrCapApprox_of_pos wTotBar hlu hlbs hc hα hk (by omega), ite_eq_right (by omega)]
  rw [hrest, ← Finset.mul_sum, ← mul_add, ← Finset.mul_sum]
  have hharm :
      (∑ m ∈ Finset.Ico 1 k,
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant - (harmonic m : ℝ))) =
        ((k - 1 : ℕ) : ℝ) * (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant) -
          ((k : ℝ) * (harmonic k : ℝ) - (k : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsum_h : (∑ m ∈ Finset.Ico 1 k, (harmonic m : ℝ)) =
        (k : ℝ) * (harmonic k : ℝ) - (k : ℝ) := by
      have h0 := sum_range_harmonic k
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk, harmonic_zero, Rat.cast_zero,
        zero_add] at h0
      exact h0
    rw [hsum_h]
  rw [hharm, Nat.cast_pred hk, highSnrSumCapApprox_of_pos wTotBar hlu hlbs hc hα hk]
  field_simp [hlu.ne', hk_ne]
  ring

/-- **Theorem 2 (`\label{th:decreasing_snr}`)**: in the high-SNR regime (`0 < wTotBar`, `0 < lu`,
`0 < lbs`, `0 < c`, `0 < α`, `lbs * π < 1`), the high-SNR expected sum capacity
`k ↦ highSnrSumCapApprox` is strictly decreasing on `k ≥ 1`. -/
theorem strictAntiOn_highSnrSumCapApprox {wTotBar lu lbs c α : ℝ} (hw : 0 < wTotBar) (hlu : 0 < lu)
    (hlbs : 0 < lbs) (hlp1 : lbs * Real.pi < 1) (hc : 0 < c) (hα : 0 < α) :
    StrictAntiOn (fun k : ℕ ↦ highSnrSumCapApprox wTotBar lu lbs c α k) (Set.Ici 1) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      highSnrSumCapApprox wTotBar lu lbs c α (k + 1) <
        highSnrSumCapApprox wTotBar lu lbs c α k := by
    intro k hk
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hdiff_sub :
        ((harmonic k : ℝ) + lbs * Real.pi / (k : ℝ)) <
          ((harmonic (k + 1) : ℝ) + lbs * Real.pi / ((k + 1 : ℕ) : ℝ)) := by
      rw [← sub_pos, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
      have hpos : 0 < ((k : ℝ) - lbs * Real.pi) / ((k : ℝ) * ((k : ℝ) + 1)) :=
        div_pos (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
          (mul_pos hk_pos (by linarith))
      refine hpos.trans_eq ?_
      field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]
      ring
    have hcoef_pos : 0 < wTotBar / lu * (α / (2 * Real.log 2)) :=
      mul_pos (div_pos hw hlu) (div_pos hα (mul_pos two_pos (Real.log_pos one_lt_two)))
    have h1 : highSnrSumCapApprox wTotBar lu lbs c α (k + 1) =
        wTotBar / lu * (α / (2 * Real.log 2)) *
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
            ((harmonic (k + 1) : ℝ) + lbs * Real.pi / ((k + 1 : ℕ) : ℝ))) := by
      rw [highSnrSumCapApprox_of_pos wTotBar hlu hlbs hc hα (by omega : 1 ≤ k + 1)]; ring
    have h2 : highSnrSumCapApprox wTotBar lu lbs c α k =
        wTotBar / lu * (α / (2 * Real.log 2)) *
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
            ((harmonic k : ℝ) + lbs * Real.pi / (k : ℝ))) := by
      rw [highSnrSumCapApprox_of_pos wTotBar hlu hlbs hc hα hk]; ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left (by linarith) hcoef_pos
  intro k₁ hk₁ k₂ hk₂ hlt
  have hk1_ge : 1 ≤ k₁ := hk₁
  have hstep' : ∀ m : ℕ, k₁ < m →
      highSnrSumCapApprox wTotBar lu lbs c α m <
        highSnrSumCapApprox wTotBar lu lbs c α k₁ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hstep k₁ hk1_ge
    | succ n hn ih => exact (hstep n (le_trans hk1_ge (Nat.le_of_lt hn))).trans ih
  exact hstep' k₂ hlt

/-- Sharpness witness for Theorem 2: whenever `1 < lbs * π` (with `0 < wTotBar`, `0 < lu`,
`0 < lbs`, `0 < c`, `0 < α`), `highSnrSumCapApprox` strictly increases from `k = 1` to `k = 2`. -/
theorem highSnrSumCapApprox_not_strictAnti_of_one_lt {wTotBar lu lbs c α : ℝ} (hw : 0 < wTotBar)
    (hlu : 0 < lu) (hlbs : 0 < lbs) (hlp : 1 < lbs * Real.pi) (hc : 0 < c) (hα : 0 < α) :
    highSnrSumCapApprox wTotBar lu lbs c α 1 < highSnrSumCapApprox wTotBar lu lbs c α 2 := by
  have hcoef_pos : 0 < wTotBar / lu * (α / (2 * Real.log 2)) :=
    mul_pos (div_pos hw hlu) (div_pos hα (mul_pos two_pos (Real.log_pos one_lt_two)))
  have hharm1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic_succ, harmonic_zero]
  have hharm2 : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic_succ, harmonic_zero]
  rw [highSnrSumCapApprox_of_pos wTotBar hlu hlbs hc hα (le_refl 1),
    highSnrSumCapApprox_of_pos wTotBar hlu hlbs hc hα (by decide : 1 ≤ 2),
    Nat.cast_one, Nat.cast_ofNat, hharm1, hharm2]
  have hcomp : (3 / 2 : ℝ) + lbs * Real.pi / 2 < 1 + lbs * Real.pi / 1 := by linarith
  have hlhs : wTotBar / lu * (α / (2 * Real.log 2) *
      (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
        (1 + lbs * Real.pi / 1))) =
      wTotBar / lu * (α / (2 * Real.log 2)) *
        (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
          (1 + lbs * Real.pi / 1)) := by ring
  have hrhs : wTotBar / lu * (α / (2 * Real.log 2) *
      (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
        ((3 / 2 : ℝ) + lbs * Real.pi / 2))) =
      wTotBar / lu * (α / (2 * Real.log 2)) *
        (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant + 1 -
          ((3 / 2 : ℝ) + lbs * Real.pi / 2)) := by ring
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left (by linarith) hcoef_pos

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness on the canonical planar Poisson law
`planarPoissonLaw (1 / 100)` (`rate = 1 / 100`, `u₀ = 0`, `c = 10000`, `α = 2`, `k = 2`,
`wTotBar = 10 ^ 6`, `lu = 1 / 10`, `p = 1 / 4`), simultaneously realizing the PPP hypothesis,
the sparse-density and high-SNR regime inequalities `lbs * π < 1 < ϕ`, the uniform `j = 1`
capacity error estimate, Theorem 2's strict capacity decrease from `k = 1` to `k = 2`, and
strict outage reduction under dual connectivity (`bernoulliFailLaw`). -/
theorem intended_domain_nonvacuity_witness :
    let rate : ℝ≥0 := 1 / 100
    TauCeti.Probability.IsPoissonRandomMeasure (planarPoissonLaw rate) id
        ((rate : ℝ≥0∞) • volume) ∧
      (rate : ℝ) * Real.pi < 1 ∧
      1 < snrScalePhi (rate : ℝ) 10000 2 ∧
      |(∫ μ, Real.logb 2 (1 + linkSNR 10000 2 (kthNearestDist μ 0 1)) ∂planarPoissonLaw rate) -
          (2 : ℝ) / (2 * Real.log 2) *
            (Real.log (snrScalePhi (rate : ℝ) 10000 2) + Real.eulerMascheroniConstant -
              (rate : ℝ) * Real.pi)| ≤
        (1 + (2 : ℝ) / (2 * Real.log 2)) * (snrScalePhi (rate : ℝ) 10000 2)⁻¹ +
          (2 : ℝ) / (8 * Real.log 2) * ((rate : ℝ) * Real.pi) ^ 2 +
          Real.log 10000 * (10000 : ℝ)⁻¹ / Real.log 2 +
          (Real.log 2)⁻¹ * ∫ μ, (linkSNR 10000 2 (kthNearestDist μ 0 1))⁻¹ ∂planarPoissonLaw rate ∧
      highSnrSumCapApprox 1000000 (1 / 10) (rate : ℝ) 10000 2 2 <
        highSnrSumCapApprox 1000000 (1 / 10) (rate : ℝ) 10000 2 1 ∧
      (bernoulliFailLaw 2 (1 / 4)).real {b : Fin 2 → Bool | ∀ j : Fin 2, b j = true} <
        (bernoulliFailLaw 1 (1 / 4)).real {b : Fin 1 → Bool | ∀ j : Fin 1, b j = true} := by
  let rate : ℝ≥0 := 1 / 100
  have hrate : 0 < rate := by norm_num [rate]
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hPPP := isPoissonRandomMeasure_planarPoissonLaw rate
  have hcoe : (rate : ℝ) = 1 / 100 := by norm_num [rate]
  have hlp1 : (rate : ℝ) * Real.pi < 1 := by
    rw [hcoe]
    linarith [Real.pi_lt_four]
  have hphi_gt : 1 < snrScalePhi (rate : ℝ) 10000 2 := by
    rw [snrScalePhi_apply, hcoe, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    linarith [Real.pi_gt_three]
  have hc_ge : Real.exp 1 ≤ 10000 := by linarith [Real.exp_one_lt_d9]
  have herr := abs_expectation_log_snr_one_sub_le hPPP hrate hlp1.le 0 hc_ge two_pos
  have hdec := strictAntiOn_highSnrSumCapApprox (c := 10000)
    (by norm_num : (0 : ℝ) < 1000000) (by norm_num : (0 : ℝ) < 1 / 10) hrate_pos
    hlp1 (by norm_num : (0 : ℝ) < 10000) two_pos (by simp : (1 : ℕ) ∈ Set.Ici 1)
    (by simp : (2 : ℕ) ∈ Set.Ici 1) (by decide : 1 < 2)
  have hout1 := (bernoulliFailLaw_all_true 1 (le_refl 1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).1
  have hout2 := (bernoulliFailLaw_all_true 2 (by decide) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).1
  refine ⟨hPPP, hlp1, hphi_gt, herr, hdec, ?_⟩
  rw [hout1, hout2]
  norm_num

end Papers.arxiv_2104_09823

end
