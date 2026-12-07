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

public import Papers.arxiv_2104_09823.LinkFailures

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Distance-Threshold and Line-of-Sight Multi-Connectivity Link Failures

This module formalizes Sections V-C and V-D of Weedage, Stegehuis, and Bayhan, *Impact of
Multi-connectivity on Channel Capacity and Outage Probability in Wireless Networks*
(`arXiv:2104.09823v1`), covering deterministic distance-threshold link failures and mmWave
line-of-sight (LoS) link failures on a homogeneous planar Poisson point process.

## Main declarations

* `distanceFailure_link_prob`, `distanceFailure_expected_capacity`,
  `distanceFailure_outage_eq_first_le`, `distanceFailure_outage_prob`: Section V-C distance
  threshold failures via `failureWeightedSumCapacity`, `userChannelCapacity`, and `natSizeBias`.
* `losFailFunc`, `losFailProb`, `losFailFunc_eq`, `losFailFunc_eighteen_eq`, `losFailProb_mem_Icc`,
  `losFailProb_eighteen_mem_Icc`: repaired general-`rLoS` non-LoS probability profile.
* `losFailKernel`, `losUserFailKernel`, `losIndepFailKernel`: conditional independent Bernoulli
  LoS failure Markov kernels.
* `losFailure_expected_capacity`, `losFailure_link_prob`, `losFailure_coupled_outage_prob`,
  `losFailure_outage_prob`: Section V-D LoS expected channel capacity and outage formulas.
* `one_lt_paper_losFailFunc_one_two`, `paper_losFailFunc_hundred_lt_zero`,
  `losFailure_outage_ne_paper`, `losFailure_capacity_tail_ne_paper`: standing-assumption
  discrepancy witnesses for `4.link_failures.tex` lines 115, 121, 127, and 135-136.

## Source correspondence

* `4.link_failures.tex`: `\label{eq:distance_channel}`, `\label{eq:distance_outage}`,
  `\label{eq:LoS_channel}`, `\label{eq:los_outage}` (lines 88-138).
* `tikz-failure-models.tex`: `\label{tikz:det_distance_failure}`.

## Formalization Notes

* Copy-paste `18` typo in the non-LoS profile (`4.link_failures.tex`, lines 115 and 121): prints
  `1 - r⁻¹ * (rLoS + r * exp(-r / (2 * rLoS)) - 18 * exp(-r / (2 * rLoS)))` instead of replacing
  `18` by `rLoS` (`(1 - rLoS / r) * (1 - exp(-r / (2 * rLoS)))`). For `rLoS ≠ 18`, the printed
  expression exits `[0, 1]` (`one_lt_paper_losFailFunc_one_two` at `rLoS = 1, r = 2` and
  `paper_losFailFunc_hundred_lt_zero` at `rLoS = 100, r = 101`), whereas `losFailProb rLoS r`
  with `rLoS` replacing `18` belongs to `[0, 1]` for all `0 ≤ rLoS` (`losFailProb_mem_Icc`).
* Statement discrepancy in `\label{eq:LoS_channel}` (`4.link_failures.tex`, lines 125-128): for
  `R_j > rLoS`, the non-LoS failure probability is `p_j = g(R_j)` (`4.link_failures.tex`, lines 115
  and 121), so the link-survival weight `1 - p_j` in the `(rLoS, ∞)` integral equals `1 - g(r)`
  rather than `g(r)` (line 126 also writes `SNR_j ^ (-α)` before writing `c * r ^ (-α)` on line
  127). Formalized in `losFailure_expected_capacity` and `losFailure_capacity_tail_ne_paper`.
* Statement discrepancy in `\label{eq:los_outage}` (`4.link_failures.tex`, lines 133-137): line 134
  evaluates `\P(D_U = 0) = ∏_{j=1}^k \E[p_j] = ∏_{j=1}^k ∫_{rLoS}^∞ g(r) f_{R_j}(r) dr`, whereas
  lines 135-136 replace each factor by `\P(R_j ≥ rLoS) - ∫_{rLoS}^∞ g(r) f_{R_j}(r) dr` (the
  survival probability on `(rLoS, ∞)`) and drop grouping parentheses on line 136. Formalized in
  `losFailure_outage_prob` and `losFailure_outage_ne_paper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

private lemma measurable_logb_two_dl : Measurable (Real.logb 2) := by
  unfold Real.logb
  fun_prop

private lemma integrable_logb_one_add_linkSNR_dl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hN : Measurable N) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (j : ℕ) :
    Integrable (fun ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j))) P := by
  have hmeas : Measurable fun ω ↦ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) :=
    measurable_logb_two_dl.comp (measurable_const.add ((measurable_linkSNR c α).comp
      ((measurable_kthNearestDist u₀ j).comp hN)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.logb 2 (1 + c))
    (ae_of_all _ fun ω ↦ ?_)
  have hpos : 0 < linkSNR c α (kthNearestDist (N ω) u₀ j) := linkSNR_pos hc α _
  have hle : linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ c := linkSNR_le_self hc.le hα _
  have hnonneg : 0 ≤ Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) :=
    Real.logb_nonneg one_lt_two (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

private lemma sum_fin_succ_eq_sum_Icc_dl {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    (∑ j : Fin k, f (j.1 + 1)) = ∑ m ∈ Finset.Icc 1 k, f m := by
  refine Finset.sum_bij (fun (j : Fin k) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

/-! ### Section V-C: Distance Link Failures -/

/-- Single-link distance-failure probability `P(R_j > rMax) = Γ(j, rate * π * rMax ^ 2) / Γ(j)`
(`4.link_failures.tex`, line 91). -/
theorem distanceFailure_link_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) :
    P.real {ω | rMax < kthNearestDist (N ω) u₀ j} =
      Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi * rMax ^ 2) /
        Real.Gamma (j : ℝ) :=
  kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ hj hrMax

/-- Expected multi-connectivity channel capacity `failureWeightedSumCapacity` of
`userChannelCapacity` under i.i.d. zero-atom size-biased BS degrees (`natSizeBias μ`) and
distance-threshold failures (`R_j > rMax`) for `1 ≤ rMax`, splitting into the continuous path-loss
integral on `(1, rMax]` and the bounded-SNR atom contribution on `R_j ≤ 1`
(`\label{eq:distance_channel}`). -/
theorem distanceFailure_expected_capacity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} (hk : 1 ≤ k) {lu : ℝ} (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / (rate : ℝ))) (h0 : μ {0} = 0)
    (wTotBar : ℝ) {c α rMax : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (hrMax : 1 ≤ rMax) :
    (∫ z : (Fin k → ℕ) × Ω,
        failureWeightedSumCapacity k
          (fun j ↦ if rMax < kthNearestDist (N z.2) u₀ (j.1 + 1) then (1 : ℝ) else 0)
          (fun j ↦ userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
            (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1))))
        ∂((Measure.pi fun _ : Fin k ↦ ProbabilityTheory.natSizeBias μ).prod P)) =
      wTotBar / ((k : ℝ) * lu) *
        ∑ j ∈ Finset.Icc 1 k,
          ((∫ r in Set.Ioc 1 rMax,
              Real.logb 2 (1 + c * r ^ (-α)) * nearestDistPdf (rate : ℝ) j r) +
            Real.logb 2 (1 + c) *
              (1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) /
                Real.Gamma (j : ℝ))) := by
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
          (1 - if rMax < kthNearestDist (N z.2) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
            userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
              (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1))))
        ((Measure.pi fun _ : Fin k ↦ ν).prod P) := by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have h1j : Integrable (fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (Measure.pi fun _ : Fin k ↦ ν) := by
      have h1_map : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
          (Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
        rw [hmp.map_eq]; exact hint1
      exact (integrable_map_measure (g := fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
        Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp h1_map
    have h2_full := integrable_logb_one_add_linkSNR_dl P hPPP.measurable u₀ hc hα (j.1 + 1)
    have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ (j.1 + 1) :=
      (measurable_kthNearestDist u₀ (j.1 + 1)).comp hPPP.measurable
    have hmeas_ind : Measurable fun ω : Ω ↦
        1 - if rMax < kthNearestDist (N ω) u₀ (j.1 + 1) then (1 : ℝ) else 0 :=
      measurable_const.sub (Measurable.ite (measurableSet_Ioi.preimage hmeasR)
        measurable_const measurable_const)
    have h2j : Integrable (fun ω : Ω ↦
        (1 - if rMax < kthNearestDist (N ω) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
          Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1)))) P := by
      refine h2_full.mono' (hmeas_ind.aestronglyMeasurable.mul h2_full.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.logb_nonneg one_lt_two
        (by linarith [linkSNR_pos hc α (kthNearestDist (N ω) u₀ (j.1 + 1))]))]
      refine mul_le_of_le_one_left (Real.logb_nonneg one_lt_two
        (by linarith [linkSNR_pos hc α (kthNearestDist (N ω) u₀ (j.1 + 1))])) ?_
      by_cases hlt : rMax < kthNearestDist (N ω) u₀ (j.1 + 1)
      · rw [Real.norm_eq_abs, ite_eq_left hlt, sub_self, abs_zero]; exact zero_le_one
      · rw [Real.norm_eq_abs, ite_eq_right hlt, sub_zero, abs_one]
    have hrewrite :
        (fun z : (Fin k → ℕ) × Ω ↦
          (1 - if rMax < kthNearestDist (N z.2) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
            userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
              (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1)))) =
          fun z ↦ (wTotBar / ((rate : ℝ) * (z.1 j : ℝ))) *
            ((1 - if rMax < kthNearestDist (N z.2) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
              Real.logb 2 (1 + linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1)))) := by
      ext z; simp only [userChannelCapacity_apply]; ring
    rw [hrewrite]
    exact h1j.mul_prod h2j
  rw [integral_failureWeightedSumCapacity k _ _ hint_prod]
  have hterm (j : Fin k) :
      (∫ z : (Fin k → ℕ) × Ω,
          (1 - if rMax < kthNearestDist (N z.2) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
            userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
              (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1)))
        ∂((Measure.pi fun _ : Fin k ↦ ν).prod P)) =
        wTotBar / ((k : ℝ) * lu) *
          ((∫ r in Set.Ioc 1 rMax,
              Real.logb 2 (1 + c * r ^ (-α)) * nearestDistPdf (rate : ℝ) (j.1 + 1) r) +
            Real.logb 2 (1 + c) *
              (1 - Real.upperIncompleteGamma ((j.1 + 1 : ℕ) : ℝ) ((rate : ℝ) * Real.pi) /
                Real.Gamma ((j.1 + 1 : ℕ) : ℝ))) := by
    have hrewrite :
        (fun z : (Fin k → ℕ) × Ω ↦
          (1 - if rMax < kthNearestDist (N z.2) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
            userChannelCapacity wTotBar (rate : ℝ) (z.1 j)
              (linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1)))) =
          fun z ↦ (wTotBar / ((rate : ℝ) * (z.1 j : ℝ))) *
            ((1 - if rMax < kthNearestDist (N z.2) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
              Real.logb 2 (1 + linkSNR c α (kthNearestDist (N z.2) u₀ (j.1 + 1)))) := by
      ext z; simp only [userChannelCapacity_apply]; ring
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have heval_int :
        (∫ d : Fin k → ℕ, wTotBar / ((rate : ℝ) * (d j : ℝ)) ∂Measure.pi fun _ : Fin k ↦ ν) =
          ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by
      calc
        (∫ d : Fin k → ℕ, wTotBar / ((rate : ℝ) * (d j : ℝ)) ∂Measure.pi fun _ : Fin k ↦ ν)
          = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ))
              ∂(Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
            rw [integral_map (measurable_pi_apply j).aemeasurable
              Measurable.of_discrete.aestronglyMeasurable]
        _ = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by rw [hmp.map_eq]
    rw [hrewrite, MeasureTheory.integral_prod_mul
        (f := fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (g := fun ω : Ω ↦
          (1 - if rMax < kthNearestDist (N ω) u₀ (j.1 + 1) then (1 : ℝ) else 0) *
            Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1)))),
      heval_int, integral_inv_natSizeBias_of_measure_zero hInt hk hrate_pos hlu hMean h0 wTotBar]
    congr 1
    let R : Ω → ℝ := fun ω ↦ kthNearestDist (N ω) u₀ (j.1 + 1)
    have hmeasR : Measurable R := (measurable_kthNearestDist u₀ (j.1 + 1)).comp hPPP.measurable
    have hind_eq : (fun ω : Ω ↦
        (1 - if rMax < R ω then (1 : ℝ) else 0) * Real.logb 2 (1 + linkSNR c α (R ω))) =
        (R ⁻¹' Set.Iic rMax).indicator (fun ω ↦ Real.logb 2 (1 + linkSNR c α (R ω))) := by
      ext ω
      by_cases hω : R ω ≤ rMax
      · rw [ite_eq_right (not_lt.mpr hω), sub_zero, one_mul,
          Set.indicator_of_mem (show ω ∈ R ⁻¹' Set.Iic rMax from hω)]
      · rw [ite_eq_left (not_le.mp hω), sub_self, zero_mul,
          Set.indicator_of_notMem (show ω ∉ R ⁻¹' Set.Iic rMax from hω)]
    rw [hind_eq, integral_indicator (measurableSet_Iic.preimage hmeasR)]
    have hj1 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1
    have hint : Integrable (fun ω ↦ Real.logb 2 (1 + linkSNR c α (R ω))) P :=
      integrable_logb_one_add_linkSNR_dl P hPPP.measurable u₀ hc hα (j.1 + 1)
    have hsplit : R ⁻¹' Set.Iic rMax = {ω | R ω ≤ 1} ∪ (R ⁻¹' Set.Ioc 1 rMax) := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, Set.mem_ofPred_eq, mem_Ioc]
      exact ⟨fun h ↦ if h1 : R ω ≤ 1 then Or.inl h1 else Or.inr ⟨not_le.mp h1, h⟩,
        fun h ↦ h.elim (fun h1 ↦ le_trans h1 hrMax) And.right⟩
    have hdisj : Disjoint {ω | R ω ≤ 1} (R ⁻¹' Set.Ioc 1 rMax) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ (not_lt_of_ge h1) h2.1
    rw [hsplit, setIntegral_union hdisj (measurableSet_Ioc.preimage hmeasR)
      hint.integrableOn hint.integrableOn]
    have hle1_eq : (∫ ω in {ω | R ω ≤ 1}, Real.logb 2 (1 + linkSNR c α (R ω)) ∂P) =
        Real.logb 2 (1 + c) *
          (1 - Real.upperIncompleteGamma ((j.1 + 1 : ℕ) : ℝ) ((rate : ℝ) * Real.pi) /
            Real.Gamma ((j.1 + 1 : ℕ) : ℝ)) := by
      have hunion1 : {ω | R ω ≤ 1} = {ω | R ω < 1} ∪ {ω | R ω = 1} := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_union, le_iff_lt_or_eq]
      have hdisj1 : Disjoint {ω | R ω < 1} {ω | R ω = 1} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h1) h2
      have hnull1 : P {ω | R ω = 1} = 0 := by
        have h0p := kthNearestDist_prob_eq_zero hPPP hrate u₀ hj1 1
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0p
        exact h0p.resolve_right (measure_ne_top P _)
      rw [hunion1, setIntegral_union hdisj1 ((measurableSet_singleton 1).preimage hmeasR)
        hint.integrableOn hint.integrableOn, setIntegral_measure_zero _ hnull1, add_zero]
      have hmeas_lt1 : MeasurableSet {ω | R ω < 1} := measurableSet_Iio.preimage hmeasR
      have hcongr1 : EqOn (fun ω ↦ Real.logb 2 (1 + linkSNR c α (R ω)))
          (fun _ ↦ Real.logb 2 (1 + c)) {ω | R ω < 1} := fun ω hω ↦ by
        dsimp only; rw [linkSNR_of_lt_one c α hω]
      rw [setIntegral_congr_fun hmeas_lt1 hcongr1, setIntegral_const, smul_eq_mul, mul_comm]
      change Real.logb 2 (1 + c) * P.real {ω | kthNearestDist (N ω) u₀ (j.1 + 1) < 1} = _
      rw [← linkSNR_prob_eq_self_eq_lt_one hPPP hrate u₀ hc zero_lt_two hj1,
        linkSNR_prob_eq_self hPPP hrate u₀ hc zero_lt_two hj1]
    have hIoc_eq : (∫ ω in R ⁻¹' Set.Ioc 1 rMax, Real.logb 2 (1 + linkSNR c α (R ω)) ∂P) =
        ∫ r in Set.Ioc 1 rMax,
          Real.logb 2 (1 + c * r ^ (-α)) * nearestDistPdf (rate : ℝ) (j.1 + 1) r := by
      have hmeas_g : Measurable fun r : ℝ ↦ Real.logb 2 (1 + linkSNR c α r) :=
        measurable_logb_two_dl.comp (measurable_const.add (measurable_linkSNR c α))
      rw [← MeasureTheory.setIntegral_map measurableSet_Ioc hmeas_g.aestronglyMeasurable
        hmeasR.aemeasurable, map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj1,
        setIntegral_withDensity_eq_setIntegral_toReal_smul
          (measurable_nearestDistPdf _ _).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [ENNReal.toReal_ofReal (nearestDistPdf_nonneg hrate_pos.le hj1 r),
        linkSNR_of_one_le c α hr.1.le, smul_eq_mul, mul_comm]
    rw [hle1_eq, hIoc_eq, add_comm]
  simp_rw [hterm, ← Finset.mul_sum,
    sum_fin_succ_eq_sum_Icc_dl k fun m ↦
      (∫ r in Set.Ioc 1 rMax,
          Real.logb 2 (1 + c * r ^ (-α)) * nearestDistPdf (rate : ℝ) m r) +
        Real.logb 2 (1 + c) *
          (1 - Real.upperIncompleteGamma (m : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (m : ℝ))]

private lemma volume_plane2D_univ_eq_top :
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

/-- Under distance-threshold failures with `1 ≤ k`, all `k` nearest links fail (`R_j > rMax` for
all `1 ≤ j ≤ k`) with the same probability as `R_1 ≥ rMax` because `R_1 ≤ R_j` almost surely
(`\label{eq:distance_outage}`). -/
theorem distanceFailure_outage_eq_first_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 1 ≤ k) (rMax : ℝ) :
    P.real {ω | ∀ j ∈ Finset.Icc 1 k, rMax < kthNearestDist (N ω) u₀ j} =
      P.real {ω | rMax ≤ kthNearestDist (N ω) u₀ 1} := by
  have hΛuniv :
      (((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) Set.univ) = ∞ := by
    rw [smul_apply, smul_eq_mul, volume_plane2D_univ_eq_top, ENNReal.mul_top]
    exact ENNReal.coe_ne_zero.mpr hrate.ne'
  have huniv : ∀ᵐ ω ∂P, N ω Set.univ = ∞ := hPPP.ae_eq_top MeasurableSet.univ hΛuniv
  have heq_lt : P.real {ω | ∀ j ∈ Finset.Icc 1 k, rMax < kthNearestDist (N ω) u₀ j} =
      P.real {ω | rMax < kthNearestDist (N ω) u₀ 1} := by
    refine measureReal_congr ?_
    filter_upwards [huniv] with ω hω
    exact ⟨fun hall ↦ hall 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩),
      fun h1 j hj ↦ lt_of_lt_of_le h1
        (kthNearestDist_mono_index_of_univ_eq_top hω u₀ (Finset.mem_Icc.mp hj).1)⟩
  rw [heq_lt, kthNearestDist_tail_prob_le_eq_lt hPPP hrate u₀ (le_refl 1) rMax]

/-- Closed-form outage probability `P(∀ j ∈ Icc 1 k, R_j > rMax) = exp(-rate * π * rMax ^ 2)` under
distance-threshold failures on a planar PPP (`\label{eq:distance_outage}`). -/
theorem distanceFailure_outage_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 1 ≤ k) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) :
    P.real {ω | ∀ j ∈ Finset.Icc 1 k, rMax < kthNearestDist (N ω) u₀ j} =
      Real.exp (-((rate : ℝ) * Real.pi * rMax ^ 2)) := by
  rw [distanceFailure_outage_eq_first_le hPPP hrate u₀ hk rMax,
    kthNearestDist_tail_prob_le_eq_lt hPPP hrate u₀ (le_refl 1) rMax,
    kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ (le_refl 1) hrMax]
  have hx : 0 ≤ (rate : ℝ) * Real.pi * rMax ^ 2 := by positivity
  rw [Nat.cast_one, Real.upperIncompleteGamma_one_left hx, Real.Gamma_one, div_one]

/-! ### Section V-D: Line-of-Sight (LoS) Link Failures -/

/-- Repaired non-LoS distance-failure profile
`g(r) = 1 - r⁻¹ * (rLoS + r * exp(-r / (2 * rLoS)) - rLoS * exp(-r / (2 * rLoS)))`, replacing the
hardcoded `18` typo in `4.link_failures.tex` lines 115 and 121 with the cutoff `rLoS`. -/
def losFailFunc (rLoS r : ℝ) : ℝ :=
  1 - r⁻¹ * (rLoS + r * Real.exp (-r / (2 * rLoS)) - rLoS * Real.exp (-r / (2 * rLoS)))

lemma losFailFunc_def :
    losFailFunc = fun rLoS r ↦
      1 - r⁻¹ * (rLoS + r * Real.exp (-r / (2 * rLoS)) - rLoS * Real.exp (-r / (2 * rLoS))) := by
  rfl

@[simp, grind =]
lemma losFailFunc_apply (rLoS r : ℝ) :
    losFailFunc rLoS r =
      1 - r⁻¹ * (rLoS + r * Real.exp (-r / (2 * rLoS)) - rLoS * Real.exp (-r / (2 * rLoS))) := by
  rfl

/-- Repaired piecewise non-LoS link-failure probability: `0` for `r ≤ rLoS` and
`losFailFunc rLoS r` for `r > rLoS` (`4.link_failures.tex`, lines 113-116). -/
def losFailProb (rLoS r : ℝ) : ℝ :=
  if r ≤ rLoS then 0 else losFailFunc rLoS r

lemma losFailProb_def :
    losFailProb = fun rLoS r ↦ if r ≤ rLoS then 0 else losFailFunc rLoS r := by rfl

lemma losFailProb_apply (rLoS r : ℝ) :
    losFailProb rLoS r = if r ≤ rLoS then 0 else losFailFunc rLoS r := by rfl

@[simp, grind =]
lemma losFailProb_of_le (rLoS : ℝ) {r : ℝ} (hr : r ≤ rLoS) : losFailProb rLoS r = 0 := by
  rw [losFailProb_apply, ite_eq_left hr]

@[simp, grind =]
lemma losFailProb_of_lt (rLoS : ℝ) {r : ℝ} (hr : rLoS < r) :
    losFailProb rLoS r = losFailFunc rLoS r := by
  rw [losFailProb_apply, ite_eq_right (not_le_of_gt hr)]

@[fun_prop]
private lemma measurable_losFailFunc (rLoS : ℝ) : Measurable (losFailFunc rLoS) := by
  unfold losFailFunc
  fun_prop

@[fun_prop]
private lemma measurable_losFailProb (rLoS : ℝ) : Measurable (losFailProb rLoS) := by
  unfold losFailProb
  exact Measurable.ite measurableSet_Iic measurable_const (measurable_losFailFunc rLoS)

/-- Factorization of `losFailFunc rLoS r` as `(1 - rLoS / r) * (1 - exp(-r / (2 * rLoS)))` for all
`r ≠ 0`. -/
theorem losFailFunc_eq (rLoS : ℝ) {r : ℝ} (hr : r ≠ 0) :
    losFailFunc rLoS r = (1 - rLoS / r) * (1 - Real.exp (-r / (2 * rLoS))) := by
  rw [losFailFunc_apply]
  field_simp [hr]
  ring

/-- At the standard 3GPP urban microcell cutoff `rLoS = 18` and any `r ≠ 0`, `losFailFunc 18 r`
factors as `(1 - 18 / r) * (1 - exp(-r / 36))`. -/
theorem losFailFunc_eighteen_eq {r : ℝ} (hr : r ≠ 0) :
    losFailFunc 18 r = (1 - 18 / r) * (1 - Real.exp (-r / 36)) := by
  rw [losFailFunc_eq 18 hr, show (2 : ℝ) * 18 = 36 by norm_num]

/-- For every nonnegative LoS threshold `0 ≤ rLoS`, the repaired non-LoS failure probability
`losFailProb rLoS r` lies in `[0, 1]` for all `r : ℝ`. -/
theorem losFailProb_mem_Icc {rLoS : ℝ} (hrLoS : 0 ≤ rLoS) (r : ℝ) :
    losFailProb rLoS r ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hr : r ≤ rLoS
  · simp [hr]
  · push Not at hr
    have hr0 : 0 < r := lt_of_le_of_lt hrLoS hr
    rw [losFailProb_of_lt rLoS hr, losFailFunc_eq rLoS hr0.ne']
    rcases eq_or_lt_of_le hrLoS with rfl | hrLoS_pos
    · simp
    · have hdiv_pos : 0 < rLoS / r := div_pos hrLoS_pos hr0
      have hdiv_lt : rLoS / r < 1 := (div_lt_one hr0).mpr hr
      have hexp_pos : 0 < Real.exp (-r / (2 * rLoS)) := Real.exp_pos _
      have hexp_lt : Real.exp (-r / (2 * rLoS)) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
      refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
      calc
        (1 - rLoS / r) * (1 - Real.exp (-r / (2 * rLoS))) ≤ (1 - rLoS / r) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ 1 := by linarith

/-- At `rLoS = 18`, `losFailProb 18 r` lies in `[0, 1]` for every `r : ℝ`. -/
theorem losFailProb_eighteen_mem_Icc (r : ℝ) : losFailProb 18 r ∈ Set.Icc (0 : ℝ) 1 :=
  losFailProb_mem_Icc (by norm_num) r

/-- Counterexample (`rLoS = 1`, `r = 2`, active regime `r > rLoS > 0`) witnessing that the
hardcoded `18` formula printed in `4.link_failures.tex` lines 115 and 121 exceeds `1` whenever
`rLoS` is smaller than `18`. -/
theorem one_lt_paper_losFailFunc_one_two :
    (1 : ℝ) <
      1 - (2 : ℝ)⁻¹ * (1 + 2 * Real.exp (-2 / (2 * 1)) - 18 * Real.exp (-2 / (2 * 1))) := by
  have hexp_ge : 1 / 3 ≤ Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
  have heq : (1 : ℝ) - (2 : ℝ)⁻¹ * (1 + 2 * Real.exp (-2 / (2 * 1)) -
      18 * Real.exp (-2 / (2 * 1))) = 1 / 2 + 8 * Real.exp (-1 : ℝ) := by
    rw [show (-2 : ℝ) / (2 * 1) = -1 by norm_num]
    ring
  rw [heq]
  linarith

/-- Counterexample (`rLoS = 100`, `r = 101`, active regime `r > rLoS > 0`) witnessing that the
hardcoded `18` formula printed in `4.link_failures.tex` lines 115 and 121 becomes negative whenever
`rLoS` is larger than `18`. -/
theorem paper_losFailFunc_hundred_lt_zero :
    1 - (101 : ℝ)⁻¹ * (100 + 101 * Real.exp (-101 / (2 * 100)) -
        18 * Real.exp (-101 / (2 * 100))) < 0 := by
  have hexp_ge : 99 / 200 ≤ Real.exp (-101 / (2 * 100) : ℝ) := by
    have h := Real.add_one_le_exp (-101 / (2 * 100) : ℝ)
    linarith
  have heq : (1 : ℝ) - (101 : ℝ)⁻¹ * (100 + 101 * Real.exp (-101 / (2 * 100)) -
      18 * Real.exp (-101 / (2 * 100))) =
      (1 - 83 * Real.exp (-101 / (2 * 100) : ℝ)) / 101 := by
    ring
  rw [heq]
  linarith

/-- Conditional independent Bernoulli LoS link-failure Markov kernel on a planar PPP space `Ω`,
mapping each point configuration `ω` to `k` conditionally independent link failures with
probabilities `losFailProb rLoS (kthNearestDist (N ω) u₀ (j.1 + 1))`. -/
def losFailKernel {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hN : Measurable N) (u₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (rLoS : ℝ) :
    Kernel Ω (Fin k → Bool) :=
  bernoulliFailKernel k
    (fun ω (j : Fin k) ↦ losFailProb rLoS (kthNearestDist (N ω) u₀ (j.1 + 1)))
    (fun j ↦ (measurable_losFailProb rLoS).comp ((measurable_kthNearestDist u₀ (j.1 + 1)).comp hN))

/-- For `0 ≤ rLoS`, `losFailKernel hN u₀ k rLoS` is a Markov kernel. -/
theorem isMarkovKernel_losFailKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    (u₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {rLoS : ℝ} (hrLoS : 0 ≤ rLoS) :
    IsMarkovKernel (losFailKernel hN u₀ k rLoS) := by
  unfold losFailKernel
  exact isMarkovKernel_bernoulliFailKernel fun ω j ↦ losFailProb_mem_Icc hrLoS _

/-- Conditional independent Bernoulli LoS link-failure Markov kernel on `(Fin k → ℕ) × Ω`,
driving joint `(degree, PPP, failure)` capacity expectations. -/
def losUserFailKernel {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hN : Measurable N) (u₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (rLoS : ℝ) :
    Kernel ((Fin k → ℕ) × Ω) (Fin k → Bool) :=
  bernoulliFailKernel k
    (fun z (j : Fin k) ↦ losFailProb rLoS (kthNearestDist (N z.2) u₀ (j.1 + 1)))
    (fun j ↦ ((measurable_losFailProb rLoS).comp
      ((measurable_kthNearestDist u₀ (j.1 + 1)).comp hN)).comp measurable_snd)

/-- For `0 ≤ rLoS`, `losUserFailKernel hN u₀ k rLoS` is a Markov kernel. -/
theorem isMarkovKernel_losUserFailKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    (u₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {rLoS : ℝ} (hrLoS : 0 ≤ rLoS) :
    IsMarkovKernel (losUserFailKernel hN u₀ k rLoS) := by
  unfold losUserFailKernel
  exact isMarkovKernel_bernoulliFailKernel fun z j ↦ losFailProb_mem_Icc hrLoS _

/-- Conditional independent Bernoulli LoS link-failure Markov kernel on `k` independent PPP
realizations `Fin k → Ω` (modeling the independent-link outage approximation on line 131 of
`4.link_failures.tex`). -/
def losIndepFailKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    (u₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (rLoS : ℝ) :
    Kernel (Fin k → Ω) (Fin k → Bool) :=
  bernoulliFailKernel k
    (fun ωs (j : Fin k) ↦ losFailProb rLoS (kthNearestDist (N (ωs j)) u₀ (j.1 + 1)))
    (fun j ↦ ((measurable_losFailProb rLoS).comp
      ((measurable_kthNearestDist u₀ (j.1 + 1)).comp hN)).comp (measurable_pi_apply j))

/-- For `0 ≤ rLoS`, `losIndepFailKernel hN u₀ k rLoS` is a Markov kernel. -/
theorem isMarkovKernel_losIndepFailKernel {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N)
    (u₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {rLoS : ℝ} (hrLoS : 0 ≤ rLoS) :
    IsMarkovKernel (losIndepFailKernel hN u₀ k rLoS) := by
  unfold losIndepFailKernel
  exact isMarkovKernel_bernoulliFailKernel fun ωs j ↦ losFailProb_mem_Icc hrLoS _

/-- Repaired expected multi-connectivity channel capacity `failureWeightedSumCapacity` of
`userChannelCapacity` under i.i.d. zero-atom size-biased BS degrees (`natSizeBias μ`), a planar PPP
`(P, N)` at rate `rate`, and the conditional Bernoulli LoS failure kernel
`losUserFailKernel hPPP.measurable u₀ k rLoS`, carrying the true survival factor
`1 - losFailFunc rLoS r` on `(rLoS, ∞)` (`\label{eq:LoS_channel}`). -/
theorem losFailure_expected_capacity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) μ) {k : ℕ} (hk : 1 ≤ k) {lu : ℝ} (hlu : 0 < lu)
    (hMean : ∫ n : ℕ, (n : ℝ) ∂μ = (k : ℝ) * (lu / (rate : ℝ))) (h0 : μ {0} = 0)
    (wTotBar : ℝ) {c α rLoS : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (hrLoS : 1 ≤ rLoS) :
    (∫ z : ((Fin k → ℕ) × Ω) × (Fin k → Bool),
        failureWeightedSumCapacity k (fun j ↦ if z.2 j then (1 : ℝ) else 0)
          (fun j ↦ userChannelCapacity wTotBar (rate : ℝ) (z.1.1 j)
            (linkSNR c α (kthNearestDist (N z.1.2) u₀ (j.1 + 1))))
        ∂(((Measure.pi fun _ : Fin k ↦ ProbabilityTheory.natSizeBias μ).prod P) ⊗ₘ
          losUserFailKernel hPPP.measurable u₀ k rLoS)) =
      wTotBar / ((k : ℝ) * lu) *
        ∑ j ∈ Finset.Icc 1 k,
          ((∫ ω in {ω | kthNearestDist (N ω) u₀ j ≤ rLoS},
              Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) +
            ∫ r in Set.Ioi rLoS,
              (1 - losFailFunc rLoS r) * Real.logb 2 (1 + c * r ^ (-α)) *
                nearestDistPdf (rate : ℝ) j r) := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hrLoS_pos : 0 < rLoS := lt_of_lt_of_le zero_lt_one hrLoS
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
  have hint_cap (j : Fin k) :
      Integrable (fun z₁ : (Fin k → ℕ) × Ω ↦
          userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
            (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1))))
        ((Measure.pi fun _ : Fin k ↦ ν).prod P) := by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have h1j : Integrable (fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (Measure.pi fun _ : Fin k ↦ ν) := by
      have h1_map : Integrable (fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
          (Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
        rw [hmp.map_eq]; exact hint1
      exact (integrable_map_measure (g := fun n : ℕ ↦ wTotBar / ((rate : ℝ) * (n : ℝ)))
        Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp h1_map
    have h2j := integrable_logb_one_add_linkSNR_dl P hPPP.measurable u₀ hc hα (j.1 + 1)
    simpa only [userChannelCapacity_apply] using h1j.mul_prod h2j
  unfold losUserFailKernel
  rw [integral_failureWeightedSumCapacity_compProd _ k _ _
    (fun _ _ ↦ losFailProb_mem_Icc hrLoS_pos.le _) _ hint_cap]
  have hterm (j : Fin k) :
      (∫ z₁ : (Fin k → ℕ) × Ω,
          (1 - losFailProb rLoS (kthNearestDist (N z₁.2) u₀ (j.1 + 1))) *
            userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
              (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1)))
        ∂((Measure.pi fun _ : Fin k ↦ ν).prod P)) =
        wTotBar / ((k : ℝ) * lu) *
          ((∫ ω in {ω | kthNearestDist (N ω) u₀ (j.1 + 1) ≤ rLoS},
              Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1))) ∂P) +
            ∫ r in Set.Ioi rLoS,
              (1 - losFailFunc rLoS r) * Real.logb 2 (1 + c * r ^ (-α)) *
                nearestDistPdf (rate : ℝ) (j.1 + 1) r) := by
    have hsplit_fun :
        (fun z₁ : (Fin k → ℕ) × Ω ↦
          (1 - losFailProb rLoS (kthNearestDist (N z₁.2) u₀ (j.1 + 1))) *
            userChannelCapacity wTotBar (rate : ℝ) (z₁.1 j)
              (linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1)))) =
          fun z₁ ↦ (wTotBar / ((rate : ℝ) * (z₁.1 j : ℝ))) *
            ((1 - losFailProb rLoS (kthNearestDist (N z₁.2) u₀ (j.1 + 1))) *
              Real.logb 2 (1 + linkSNR c α (kthNearestDist (N z₁.2) u₀ (j.1 + 1)))) := by
      ext z₁; simp only [userChannelCapacity_apply]; ring
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ ν) j
    have heval_int :
        (∫ d : Fin k → ℕ, wTotBar / ((rate : ℝ) * (d j : ℝ)) ∂Measure.pi fun _ : Fin k ↦ ν) =
          ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by
      calc
        (∫ d : Fin k → ℕ, wTotBar / ((rate : ℝ) * (d j : ℝ)) ∂Measure.pi fun _ : Fin k ↦ ν)
          = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ))
              ∂(Measure.map (Function.eval j) (Measure.pi fun _ : Fin k ↦ ν)) := by
            rw [integral_map (measurable_pi_apply j).aemeasurable
              Measurable.of_discrete.aestronglyMeasurable]
        _ = ∫ n : ℕ, wTotBar / ((rate : ℝ) * (n : ℝ)) ∂ν := by rw [hmp.map_eq]
    rw [hsplit_fun, MeasureTheory.integral_prod_mul
        (f := fun d : Fin k → ℕ ↦ wTotBar / ((rate : ℝ) * (d j : ℝ)))
        (g := fun ω : Ω ↦
          (1 - losFailProb rLoS (kthNearestDist (N ω) u₀ (j.1 + 1))) *
            Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ (j.1 + 1)))),
      heval_int, integral_inv_natSizeBias_of_measure_zero hInt hk hrate_pos hlu hMean h0 wTotBar]
    congr 1
    let R : Ω → ℝ := fun ω ↦ kthNearestDist (N ω) u₀ (j.1 + 1)
    have hmeasR : Measurable R := (measurable_kthNearestDist u₀ (j.1 + 1)).comp hPPP.measurable
    have hmeas_F : Measurable fun r : ℝ ↦
        (1 - losFailProb rLoS r) * Real.logb 2 (1 + linkSNR c α r) :=
      (measurable_const.sub (measurable_losFailProb rLoS)).mul
        (measurable_logb_two_dl.comp (measurable_const.add (measurable_linkSNR c α)))
    have hint_all : Integrable (fun ω ↦
        (1 - losFailProb rLoS (R ω)) * Real.logb 2 (1 + linkSNR c α (R ω))) P := by
      refine Integrable.of_bound (hmeas_F.comp hmeasR).aestronglyMeasurable
        (Real.logb 2 (1 + c)) (ae_of_all _ fun ω ↦ ?_)
      have hpos : 0 < linkSNR c α (R ω) := linkSNR_pos hc α (R ω)
      have hle : linkSNR c α (R ω) ≤ c := linkSNR_le_self hc.le hα (R ω)
      have hlog0 : 0 ≤ Real.logb 2 (1 + linkSNR c α (R ω)) :=
        Real.logb_nonneg one_lt_two (by linarith)
      have hlog_le : Real.logb 2 (1 + linkSNR c α (R ω)) ≤ Real.logb 2 (1 + c) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
      have hmem := losFailProb_mem_Icc hrLoS_pos.le (R ω)
      have h1p0 : 0 ≤ 1 - losFailProb rLoS (R ω) := sub_nonneg.mpr hmem.2
      have h1p1 : 1 - losFailProb rLoS (R ω) ≤ 1 := by linarith [hmem.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1p0, abs_of_nonneg hlog0]
      calc
        (1 - losFailProb rLoS (R ω)) * Real.logb 2 (1 + linkSNR c α (R ω))
          ≤ 1 * Real.logb 2 (1 + linkSNR c α (R ω)) := mul_le_mul_of_nonneg_right h1p1 hlog0
        _ = Real.logb 2 (1 + linkSNR c α (R ω)) := one_mul _
        _ ≤ Real.logb 2 (1 + c) := hlog_le
    have hmeas_le : MeasurableSet {ω | R ω ≤ rLoS} := measurableSet_Iic.preimage hmeasR
    rw [← integral_add_compl hmeas_le hint_all]
    have hcompl : ({ω | R ω ≤ rLoS}ᶜ : Set Ω) = R ⁻¹' Set.Ioi rLoS := by
      ext ω; simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le, mem_preimage, mem_Ioi]
    have h1 : (∫ ω in {ω | R ω ≤ rLoS},
        (1 - losFailProb rLoS (R ω)) * Real.logb 2 (1 + linkSNR c α (R ω)) ∂P) =
        ∫ ω in {ω | R ω ≤ rLoS}, Real.logb 2 (1 + linkSNR c α (R ω)) ∂P := by
      refine setIntegral_congr_fun hmeas_le fun ω hω ↦ ?_
      rw [losFailProb_of_le rLoS hω, sub_zero, one_mul]
    have hj1 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1
    have h2 : (∫ ω in R ⁻¹' Set.Ioi rLoS,
        (1 - losFailProb rLoS (R ω)) * Real.logb 2 (1 + linkSNR c α (R ω)) ∂P) =
        ∫ r in Set.Ioi rLoS,
          (1 - losFailFunc rLoS r) * Real.logb 2 (1 + c * r ^ (-α)) *
            nearestDistPdf (rate : ℝ) (j.1 + 1) r := by
      rw [← MeasureTheory.setIntegral_map measurableSet_Ioi hmeas_F.aestronglyMeasurable
        hmeasR.aemeasurable, map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj1,
        setIntegral_withDensity_eq_setIntegral_toReal_smul
          (measurable_nearestDistPdf _ _).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [ENNReal.toReal_ofReal (nearestDistPdf_nonneg hrate_pos.le hj1 r),
        losFailProb_of_lt rLoS hr, linkSNR_of_one_le c α (le_trans hrLoS hr.le),
        smul_eq_mul, mul_comm]
    rw [hcompl, h1, h2]
  simp_rw [hterm, ← Finset.mul_sum,
    sum_fin_succ_eq_sum_Icc_dl k fun m ↦
      (∫ ω in {ω | kthNearestDist (N ω) u₀ m ≤ rLoS},
          Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ m)) ∂P) +
        ∫ r in Set.Ioi rLoS,
          (1 - losFailFunc rLoS r) * Real.logb 2 (1 + c * r ^ (-α)) *
            nearestDistPdf (rate : ℝ) m r]

/-- Single-link non-LoS failure probability expectation `E[losFailProb rLoS R_j] =
∫_{rLoS}^∞ losFailFunc rLoS r * f_{R_j}(r) dr` (`4.link_failures.tex`, lines 133-134). -/
theorem losFailure_link_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {rLoS : ℝ} (hrLoS : 0 < rLoS)
    {j : ℕ} (hj : 1 ≤ j) :
    (∫ ω, losFailProb rLoS (kthNearestDist (N ω) u₀ j) ∂P) =
      ∫ r in Set.Ioi rLoS, losFailFunc rLoS r * nearestDistPdf (rate : ℝ) j r := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  let R : Ω → ℝ := fun ω ↦ kthNearestDist (N ω) u₀ j
  have hmeasR : Measurable R := (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  have hint : Integrable (fun ω ↦ losFailProb rLoS (R ω)) P :=
    Integrable.of_bound ((measurable_losFailProb rLoS).comp hmeasR).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        have hmem := losFailProb_mem_Icc hrLoS.le (R ω)
        rw [Real.norm_of_nonneg hmem.1]
        exact hmem.2)
  have hmeas_le : MeasurableSet {ω | R ω ≤ rLoS} := measurableSet_Iic.preimage hmeasR
  rw [← integral_add_compl hmeas_le hint]
  have h1 : (∫ ω in {ω | R ω ≤ rLoS}, losFailProb rLoS (R ω) ∂P) = 0 := by
    have hcongr : EqOn (fun ω ↦ losFailProb rLoS (R ω)) (fun _ ↦ (0 : ℝ)) {ω | R ω ≤ rLoS} :=
      fun ω hω ↦ losFailProb_of_le rLoS hω
    rw [setIntegral_congr_fun hmeas_le hcongr, integral_zero]
  have hcompl : ({ω | R ω ≤ rLoS}ᶜ : Set Ω) = R ⁻¹' Set.Ioi rLoS := by
    ext ω; simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le, mem_preimage, mem_Ioi]
  rw [h1, zero_add, hcompl,
    ← MeasureTheory.setIntegral_map measurableSet_Ioi
      (measurable_losFailProb rLoS).aestronglyMeasurable hmeasR.aemeasurable,
    map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_nearestDistPdf _ _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal (nearestDistPdf_nonneg hrate_pos.le hj r),
    losFailProb_of_lt rLoS hr, smul_eq_mul, mul_comm]

/-- Joint outage probability `{z | ∀ j, z.2 j = true}` on the coupled spatial PPP space
`P ⊗ₘ losFailKernel hPPP.measurable u₀ k rLoS`, evaluating to `E[∏ j, losFailProb rLoS R_{j+1}]`
prior to the independent-link factorization on line 133 of `4.link_failures.tex`. -/
theorem losFailure_coupled_outage_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (u₀ : EuclideanSpace ℝ (Fin 2)) {rLoS : ℝ} (hrLoS : 0 ≤ rLoS) (k : ℕ) :
    (P ⊗ₘ losFailKernel hPPP.measurable u₀ k rLoS).real
        {z : Ω × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} =
      ∫ ω : Ω, (∏ j : Fin k, losFailProb rLoS (kthNearestDist (N ω) u₀ (j.1 + 1))) ∂P := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  unfold losFailKernel
  exact compProd_bernoulliFailKernel_all_true P k _ _ fun ω j ↦ losFailProb_mem_Icc hrLoS _

/-- Repaired multi-connectivity LoS outage probability under independent link failures
`((Measure.pi fun _ : Fin k ↦ P) ⊗ₘ losIndepFailKernel hPPP.measurable u₀ k rLoS).real
{z | ∀ j, z.2 j = true}`, matching line 134 of `4.link_failures.tex` (`\label{eq:los_outage}`) and
bounding `k`-link outage above by the `j = 1` link failure probability for `1 ≤ k`. -/
theorem losFailure_outage_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {rLoS : ℝ} (hrLoS : 0 < rLoS)
    {k : ℕ} (hk : 1 ≤ k) :
    ((Measure.pi fun _ : Fin k ↦ P) ⊗ₘ losIndepFailKernel hPPP.measurable u₀ k rLoS).real
        {z : (Fin k → Ω) × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} =
      (∏ j ∈ Finset.Icc 1 k,
        ∫ r in Set.Ioi rLoS, losFailFunc rLoS r * nearestDistPdf (rate : ℝ) j r) ∧
      ((Measure.pi fun _ : Fin k ↦ P) ⊗ₘ losIndepFailKernel hPPP.measurable u₀ k rLoS).real
          {z : (Fin k → Ω) × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} ≤
        ∫ r in Set.Ioi rLoS, losFailFunc rLoS r * nearestDistPdf (rate : ℝ) 1 r := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have heq :
      ((Measure.pi fun _ : Fin k ↦ P) ⊗ₘ losIndepFailKernel hPPP.measurable u₀ k rLoS).real
          {z : (Fin k → Ω) × (Fin k → Bool) | ∀ j : Fin k, z.2 j = true} =
        ∏ j ∈ Finset.Icc 1 k,
          ∫ r in Set.Ioi rLoS, losFailFunc rLoS r * nearestDistPdf (rate : ℝ) j r := by
    unfold losIndepFailKernel
    rw [compProd_bernoulliFailKernel_all_true (Measure.pi fun _ : Fin k ↦ P) k _ _
      (fun ωs j ↦ losFailProb_mem_Icc hrLoS.le _)]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (fun (j : Fin k) (ω : Ω) ↦
      losFailProb rLoS (kthNearestDist (N ω) u₀ (j.1 + 1)))]
    have hlink (j : Fin k) :
        (∫ ω : Ω, losFailProb rLoS (kthNearestDist (N ω) u₀ (j.1 + 1)) ∂P) =
          ∫ r in Set.Ioi rLoS, losFailFunc rLoS r * nearestDistPdf (rate : ℝ) (j.1 + 1) r :=
      losFailure_link_prob hPPP hrate u₀ hrLoS (Nat.succ_pos j.1)
    simp_rw [hlink]
    refine Finset.prod_bij (fun (j : Fin k) _ ↦ j.1 + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
        exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  have hfac_mem (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
      (∫ r in Set.Ioi rLoS, losFailFunc rLoS r * nearestDistPdf (rate : ℝ) j r) ∈
        Set.Icc (0 : ℝ) 1 := by
    rw [← losFailure_link_prob hPPP hrate u₀ hrLoS (Finset.mem_Icc.mp hj).1]
    have hint_j : Integrable (fun ω : Ω ↦ losFailProb rLoS (kthNearestDist (N ω) u₀ j)) P :=
      Integrable.of_bound
        ((measurable_losFailProb rLoS).comp
          ((measurable_kthNearestDist u₀ j).comp hPPP.measurable)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          have hm := losFailProb_mem_Icc hrLoS.le (kthNearestDist (N ω) u₀ j)
          rw [Real.norm_of_nonneg hm.1]
          exact hm.2)
    exact ⟨integral_nonneg fun ω ↦ (losFailProb_mem_Icc hrLoS.le _).1,
      (integral_mono hint_j (integrable_const 1)
        fun ω ↦ (losFailProb_mem_Icc hrLoS.le _).2).trans_eq (by simp)⟩
  rw [← Finset.mul_prod_erase (Finset.Icc 1 k)
    (fun j ↦ ∫ r in Set.Ioi rLoS, losFailFunc rLoS r * nearestDistPdf (rate : ℝ) j r) hmem1]
  exact mul_le_of_le_one_right (hfac_mem 1 hmem1).1
    (Finset.prod_le_one₀ (fun j hj ↦ (hfac_mem j (Finset.mem_of_mem_erase hj)).1)
      (fun j hj ↦ (hfac_mem j (Finset.mem_of_mem_erase hj)).2))

private lemma integrable_nearestDistPdf_dl {lbs : ℝ} (hlbs : 0 < lbs) {j : ℕ} (hj : 1 ≤ j) :
    Integrable (nearestDistPdf lbs j) volume := by
  let rate : ℝ≥0 := Real.toNNReal lbs
  have hrate : 0 < rate := Real.toNNReal_pos.mpr hlbs
  have hcoe : (rate : ℝ) = lbs := Real.coe_toNNReal lbs hlbs.le
  have hPPP := isPoissonRandomMeasure_planarPoissonLaw rate
  have hmeasR : Measurable fun μ : Measure Plane2D ↦ kthNearestDist μ 0 j :=
    measurable_kthNearestDist 0 j
  have hprob : IsProbabilityMeasure
      ((planarPoissonLaw rate).map (fun μ ↦ kthNearestDist μ 0 j)) :=
    (Measure.isProbabilityMeasure_map_iff hmeasR.aemeasurable).mpr inferInstance
  have hmap := map_kthNearestDist_eq_withDensity hPPP hrate 0 hj
  dsimp only [id_eq] at hmap
  rw [hmap, hcoe] at hprob
  have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (volume.withDensity (fun r ↦ ENNReal.ofReal (nearestDistPdf lbs j r))) :=
    integrable_const 1
  rw [MeasureTheory.integrable_withDensity_iff (measurable_nearestDistPdf lbs j).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint1
  refine hint1.congr (ae_of_all _ fun r ↦ ?_)
  dsimp only
  rw [one_mul, ENNReal.toReal_ofReal (nearestDistPdf_nonneg hlbs.le hj r)]

private lemma integral_nearestDistPdf_one_Ioi_dl {lbs a : ℝ} (hlbs : 0 < lbs) (ha : 0 ≤ a) :
    (∫ r in Set.Ioi a, nearestDistPdf lbs 1 r) = Real.exp (-(lbs * Real.pi * a ^ 2)) := by
  let rate : ℝ≥0 := Real.toNNReal lbs
  have hrate : 0 < rate := Real.toNNReal_pos.mpr hlbs
  have hcoe : (rate : ℝ) = lbs := Real.coe_toNNReal lbs hlbs.le
  have hPPP := isPoissonRandomMeasure_planarPoissonLaw rate
  have hmeasR : Measurable fun μ : Measure Plane2D ↦ kthNearestDist μ 0 1 :=
    measurable_kthNearestDist 0 1
  have hmap := map_kthNearestDist_eq_withDensity hPPP hrate 0 (le_refl 1)
  dsimp only [id_eq] at hmap
  have h1 : (∫ r in Set.Ioi a, (1 : ℝ)
      ∂volume.withDensity (fun r ↦ ENNReal.ofReal (nearestDistPdf lbs 1 r))) =
      ∫ r in Set.Ioi a, nearestDistPdf lbs 1 r := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_nearestDistPdf lbs 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp [ENNReal.toReal_ofReal (nearestDistPdf_nonneg hlbs.le (le_refl 1) r)]
  rw [← h1, ← hcoe, ← hmap, MeasureTheory.setIntegral_one_eq_measureReal,
    map_measureReal_apply hmeasR measurableSet_Ioi]
  change (planarPoissonLaw rate).real {μ | a < kthNearestDist (id μ) 0 1} = _
  rw [kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate 0 (le_refl 1) ha,
    Nat.cast_one, Real.upperIncompleteGamma_one_left (by positivity), Real.Gamma_one, div_one]

private lemma integral_nearestDistPdf_one_Ioc_dl {lbs a b : ℝ} (hlbs : 0 < lbs) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    (∫ r in Set.Ioc a b, nearestDistPdf lbs 1 r) =
      Real.exp (-(lbs * Real.pi * a ^ 2)) - Real.exp (-(lbs * Real.pi * b ^ 2)) := by
  have hint := integrable_nearestDistPdf_dl hlbs (le_refl 1)
  have hsplit : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt_of_ge h1.2) h2
  have hu := setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn
    (f := nearestDistPdf lbs 1)
  rw [← hsplit, integral_nearestDistPdf_one_Ioi_dl hlbs ha,
    integral_nearestDistPdf_one_Ioi_dl hlbs (le_trans ha hab)] at hu
  linarith

private lemma four_lt_exp_four_point_zero_five_pi_dl :
    (4 : ℝ) < Real.exp ((405 / 100 : ℝ) * Real.pi) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : (405 / 100 : ℝ) * Real.pi + 1 ≤ Real.exp ((405 / 100 : ℝ) * Real.pi) :=
    Real.add_one_le_exp _
  linarith

private lemma losFailFunc_eighteen_mem_Icc_of_gt {r : ℝ} (hr : 18 < r) :
    0 ≤ losFailFunc 18 r ∧ losFailFunc 18 r ≤ 1 := by
  have h := losFailProb_eighteen_mem_Icc r
  rwa [losFailProb_of_lt 18 hr] at h

private lemma losFailFunc_eighteen_le_one_third {r : ℝ} (hr18 : 18 < r) (hr27 : r ≤ 27) :
    losFailFunc 18 r ≤ 1 / 3 := by
  have hr0 : 0 < r := by linarith
  rw [losFailFunc_eighteen_eq hr0.ne']
  have hexp_pos : 0 < Real.exp (-r / 36) := Real.exp_pos _
  have hexp_le : 1 - Real.exp (-r / 36) ≤ 1 := by linarith
  have h18r : 18 / 27 ≤ 18 / r := div_le_div_of_nonneg_left (by norm_num) hr0 hr27
  have hsub_nonneg : 0 ≤ 1 - 18 / r := by
    have hlt : 18 / r < 1 := (div_lt_one hr0).mpr hr18
    linarith
  calc
    (1 - 18 / r) * (1 - Real.exp (-r / 36)) ≤ (1 - 18 / r) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le hsub_nonneg
    _ = 1 - 18 / r := mul_one _
    _ ≤ 1 - 18 / 27 := by linarith
    _ = 1 / 3 := by norm_num

private lemma integral_losFailFunc_eighteen_lt_half_exp :
    (∫ r in Set.Ioi (18 : ℝ), losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r) <
      (1 / 2 : ℝ) * Real.exp (-((18 : ℝ) ^ 2 * (1 / 100) * Real.pi)) := by
  have hpdf_int := integrable_nearestDistPdf_dl (by norm_num : (0 : ℝ) < 1 / 100) (le_refl 1)
  have hint_prod : IntegrableOn (fun r : ℝ ↦ losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r)
      (Set.Ioi 18) := by
    refine hpdf_int.integrableOn.mono'
      ((measurable_losFailFunc 18).mul (measurable_nearestDistPdf _ _)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r (hr : 18 < r) ↦ ?_)
    obtain ⟨hg0, hg1⟩ := losFailFunc_eighteen_mem_Icc_of_gt hr
    have hf0 := nearestDistPdf_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (le_refl 1) r
    rw [Real.norm_of_nonneg (mul_nonneg hg0 hf0)]
    exact mul_le_of_le_one_left hf0 hg1
  have hsplit : Set.Ioi (18 : ℝ) = Set.Ioc 18 27 ∪ Set.Ioi 27 :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num : (18 : ℝ) ≤ 27)).symm
  have hdisj : Disjoint (Set.Ioc (18 : ℝ) 27) (Set.Ioi 27) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt_of_ge h1.2) h2
  have hint1 : IntegrableOn (fun r : ℝ ↦ losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r)
      (Set.Ioc 18 27) := hint_prod.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun r : ℝ ↦ losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r)
      (Set.Ioi 27) := hint_prod.mono_set (Ioi_subset_Ioi (by norm_num : (18 : ℝ) ≤ 27))
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have h1 : (∫ r in Set.Ioc (18 : ℝ) 27, losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r) ≤
      (1 / 3 : ℝ) * (Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) -
        Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2))) := by
    rw [← integral_nearestDistPdf_one_Ioc_dl (by norm_num) (by norm_num) (by norm_num),
      ← integral_const_mul]
    refine setIntegral_mono_on hint1 (hpdf_int.integrableOn.const_mul _) measurableSet_Ioc
      fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_right (losFailFunc_eighteen_le_one_third hr.1 hr.2)
      (nearestDistPdf_nonneg (by norm_num) (le_refl 1) r)
  have h2 : (∫ r in Set.Ioi (27 : ℝ), losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r) ≤
      Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) := by
    rw [← integral_nearestDistPdf_one_Ioi_dl (by norm_num) (by norm_num)]
    refine setIntegral_mono_on hint2 hpdf_int.integrableOn measurableSet_Ioi fun r (hr : 27 < r) ↦
      mul_le_of_le_one_left (nearestDistPdf_nonneg (by norm_num) (le_refl 1) r)
        (losFailFunc_eighteen_mem_Icc_of_gt (by linarith)).2
  have hexp_eq : Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) =
      Real.exp ((405 / 100 : ℝ) * Real.pi) * Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp27_pos : 0 < Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) := Real.exp_pos _
  have h4 := four_lt_exp_four_point_zero_five_pi_dl
  have hcomm : Real.exp (-((18 : ℝ) ^ 2 * (1 / 100) * Real.pi)) =
      Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) := by congr 1; ring
  rw [hcomm]
  nlinarith

/-- Standing-parameter counterexample (`lbs = 1 / 100`, `rLoS = 18`, `k = 1`, `j = 1`) showing that
the true LoS outage probability strictly differs from the subtracted expression printed in
`\label{eq:los_outage}`. -/
theorem losFailure_outage_ne_paper :
    (∫ r in Set.Ioi (18 : ℝ), losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r) ≠
      Real.upperIncompleteGamma (1 : ℝ) ((18 : ℝ) ^ 2 * (1 / 100) * Real.pi) / Real.Gamma (1 : ℝ) -
        ∫ r in Set.Ioi (18 : ℝ), losFailFunc 18 r * nearestDistPdf (1 / 100) 1 r := by
  have hx : 0 ≤ (18 : ℝ) ^ 2 * (1 / 100) * Real.pi := by positivity
  rw [Real.upperIncompleteGamma_one_left hx, Real.Gamma_one, div_one]
  have hlt := integral_losFailFunc_eighteen_lt_half_exp
  linarith

/-- Standing-parameter counterexample (`lbs = 1 / 100`, `rLoS = 18`, `j = 1`, and any `0 < c`,
`0 ≤ α`, in particular `c = 10 ^ 3.5`, `α = 2`) showing that the true LoS tail capacity integral
with survival weight `1 - losFailFunc 18 r` strictly differs from the `losFailFunc 18 r` integral
printed in `\label{eq:LoS_channel}`. -/
theorem losFailure_capacity_tail_ne_paper {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α) :
    (∫ r in Set.Ioi (18 : ℝ),
        (1 - losFailFunc 18 r) * Real.logb 2 (1 + c * r ^ (-α)) * nearestDistPdf (1 / 100) 1 r) ≠
      ∫ r in Set.Ioi (18 : ℝ),
        losFailFunc 18 r * Real.logb 2 (1 + c * r ^ (-α)) * nearestDistPdf (1 / 100) 1 r := by
  let L : ℝ → ℝ := fun r ↦ Real.logb 2 (1 + c * r ^ (-α))
  have hmeas_L : Measurable L :=
    measurable_logb_two_dl.comp
      (measurable_const.add (measurable_const.mul (measurable_id.pow_const (-α))))
  have hL_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ L r :=
    Real.logb_nonneg one_lt_two (by linarith [mul_pos hc (Real.rpow_pos_of_pos hr (-α))])
  have hL_pos {r : ℝ} (hr : 0 < r) : 0 < L r :=
    Real.logb_pos one_lt_two (by linarith [mul_pos hc (Real.rpow_pos_of_pos hr (-α))])
  have hL_anti {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) : L r₂ ≤ L r₁ := by
    have hrpow : r₂ ^ (-α) ≤ r₁ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hr₁ hle (neg_nonpos.mpr hα)
    exact Real.logb_le_logb_of_le one_lt_two
      (by linarith [mul_pos hc (Real.rpow_pos_of_pos (lt_of_lt_of_le hr₁ hle) (-α))])
      (by linarith [mul_le_mul_of_nonneg_left hrpow hc.le])
  have hpdf_int := integrable_nearestDistPdf_dl (by norm_num : (0 : ℝ) < 1 / 100) (le_refl 1)
  have hint_w (w : ℝ → ℝ) (hw_meas : Measurable w)
      (hw_bdd : ∀ r > (18 : ℝ), |w r| ≤ 1) :
      IntegrableOn (fun r : ℝ ↦ w r * L r * nearestDistPdf (1 / 100) 1 r) (Set.Ioi 18) := by
    refine (hpdf_int.integrableOn.const_mul (L 18)).mono'
      ((hw_meas.mul hmeas_L).mul (measurable_nearestDistPdf _ _)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r (hr : 18 < r) ↦ ?_)
    have hr0 : 0 < r := by linarith
    have hf0 := nearestDistPdf_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (le_refl 1) r
    have hwL : |w r| * L r ≤ L 18 := by
      calc
        |w r| * L r ≤ 1 * L 18 :=
          mul_le_mul (hw_bdd r hr) (hL_anti (by norm_num) hr.le) (hL_nonneg hr0) zero_le_one
        _ = L 18 := one_mul _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hL_nonneg hr0), abs_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_right hwL hf0
  have hint_true := hint_w (fun r ↦ 1 - losFailFunc 18 r)
    (measurable_const.sub (measurable_losFailFunc 18)) fun r hr ↦ by
      obtain ⟨hg0, hg1⟩ := losFailFunc_eighteen_mem_Icc_of_gt hr
      rw [abs_le]; constructor <;> linarith
  have hint_paper := hint_w (losFailFunc 18) (measurable_losFailFunc 18) fun r hr ↦ by
    obtain ⟨hg0, hg1⟩ := losFailFunc_eighteen_mem_Icc_of_gt hr
    rw [abs_le]; constructor <;> linarith
  suffices hpos_diff : 0 <
      (∫ r in Set.Ioi (18 : ℝ),
          (1 - losFailFunc 18 r) * L r * nearestDistPdf (1 / 100) 1 r) -
        ∫ r in Set.Ioi (18 : ℝ),
          losFailFunc 18 r * L r * nearestDistPdf (1 / 100) 1 r by
    exact (ne_of_lt (sub_pos.mp hpos_diff)).symm
  rw [← integral_sub hint_true hint_paper]
  let D : ℝ → ℝ := fun r ↦
    (1 - losFailFunc 18 r) * L r * nearestDistPdf (1 / 100) 1 r -
      losFailFunc 18 r * L r * nearestDistPdf (1 / 100) 1 r
  change 0 < ∫ r in Set.Ioi (18 : ℝ), D r
  have hint_diff : IntegrableOn D (Set.Ioi 18) := hint_true.sub hint_paper
  have hsplit : Set.Ioi (18 : ℝ) = Set.Ioc 18 27 ∪ Set.Ioi 27 :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num : (18 : ℝ) ≤ 27)).symm
  have hdisj : Disjoint (Set.Ioc (18 : ℝ) 27) (Set.Ioi 27) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt_of_ge h1.2) h2
  have hint_diff1 : IntegrableOn D (Set.Ioc 18 27) := hint_diff.mono_set Ioc_subset_Ioi_self
  have hint_diff2 : IntegrableOn D (Set.Ioi 27) :=
    hint_diff.mono_set (Ioi_subset_Ioi (by norm_num : (18 : ℝ) ≤ 27))
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_diff1 hint_diff2]
  have hlow1 : ((1 / 3 : ℝ) * L 27) *
      (Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) -
        Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2))) ≤
      ∫ r in Set.Ioc (18 : ℝ) 27, D r := by
    rw [← integral_nearestDistPdf_one_Ioc_dl (by norm_num) (by norm_num) (by norm_num),
      ← integral_const_mul]
    refine setIntegral_mono_on (hpdf_int.integrableOn.const_mul _) hint_diff1
      measurableSet_Ioc fun r hr ↦ ?_
    dsimp only [D]
    have hg := losFailFunc_eighteen_le_one_third hr.1 hr.2
    have hLr : L 27 ≤ L r := hL_anti (by linarith [hr.1]) hr.2
    have hf0 := nearestDistPdf_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (le_refl 1) r
    have hL27_0 : 0 ≤ L 27 := hL_nonneg (by norm_num)
    have hcoef : (1 / 3 : ℝ) * L 27 ≤ (1 - 2 * losFailFunc 18 r) * L r :=
      mul_le_mul (by linarith) hLr hL27_0 (by linarith)
    calc
      (1 / 3 : ℝ) * L 27 * nearestDistPdf (1 / 100) 1 r
        ≤ (1 - 2 * losFailFunc 18 r) * L r * nearestDistPdf (1 / 100) 1 r :=
          mul_le_mul_of_nonneg_right hcoef hf0
      _ = (1 - losFailFunc 18 r) * L r * nearestDistPdf (1 / 100) 1 r -
            losFailFunc 18 r * L r * nearestDistPdf (1 / 100) 1 r := by ring
  have hlow2 : (-L 27) * Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) ≤
      ∫ r in Set.Ioi (27 : ℝ), D r := by
    rw [← integral_nearestDistPdf_one_Ioi_dl (by norm_num) (by norm_num), ← integral_const_mul]
    refine setIntegral_mono_on (hpdf_int.integrableOn.const_mul _) hint_diff2
      measurableSet_Ioi fun r (hr : 27 < r) ↦ ?_
    dsimp only [D]
    obtain ⟨_, hg1⟩ := losFailFunc_eighteen_mem_Icc_of_gt (by linarith)
    have hLr0 : 0 ≤ L r := hL_nonneg (by linarith)
    have hLr : L r ≤ L 27 := hL_anti (by norm_num) hr.le
    have hf0 := nearestDistPdf_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (le_refl 1) r
    have hcoef : -L 27 ≤ (1 - 2 * losFailFunc 18 r) * L r := by nlinarith
    calc
      -L 27 * nearestDistPdf (1 / 100) 1 r
        ≤ (1 - 2 * losFailFunc 18 r) * L r * nearestDistPdf (1 / 100) 1 r :=
          mul_le_mul_of_nonneg_right hcoef hf0
      _ = (1 - losFailFunc 18 r) * L r * nearestDistPdf (1 / 100) 1 r -
            losFailFunc 18 r * L r * nearestDistPdf (1 / 100) 1 r := by ring
  have hexp_eq : Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) =
      Real.exp ((405 / 100 : ℝ) * Real.pi) * Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp27_pos : 0 < Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) := Real.exp_pos _
  have hL27_pos : 0 < L 27 := hL_pos (by norm_num)
  have h4 := four_lt_exp_four_point_zero_five_pi_dl
  have h4_mul :
      4 * Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) <
        Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) := by
    rw [hexp_eq]
    exact mul_lt_mul_of_pos_right h4 hexp27_pos
  have hcomb :
      0 <
        (1 / 3 : ℝ) * L 27 *
            (Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) -
              Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2))) +
          (-L 27) * Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) := by
    have hdiff_pos :
        0 <
          Real.exp (-((1 / 100 : ℝ) * Real.pi * 18 ^ 2)) -
            4 * Real.exp (-((1 / 100 : ℝ) * Real.pi * 27 ^ 2)) :=
      sub_pos.mpr h4_mul
    have hmul_pos := div_pos (mul_pos hL27_pos hdiff_pos) (by norm_num : (0 : ℝ) < 3)
    linarith
  linarith

end Papers.arxiv_2104_09823

end
