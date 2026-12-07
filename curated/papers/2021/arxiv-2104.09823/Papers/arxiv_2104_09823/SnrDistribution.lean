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

public import Papers.arxiv_2104_09823.NearestDistance

import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed Continuous-Plus-Atom Signal-to-Noise Ratio Distribution

This module formalizes the signal-to-noise ratio scale parameter `ϕ`, cumulative distribution
function, cutoff atom at `c`, and mixed continuous-plus-Dirac pushforward law in Section IV-C of
Weedage, Stegehuis, and Bayhan, *Impact of Multi-connectivity on Channel Capacity and Outage
Probability in Wireless Networks* (`arXiv:2104.09823v1`).

## Main declarations

* `snrScalePhi`, `snrScalePhi_pos`: SNR spatial scale parameter `ϕ = lbs * π * c ^ (2 / α)`.
* `snrContPdf`, `snrContPdf_nonneg`, `integral_snrContPdf_Ioc`, `integrable_snrContPdf`:
  continuous Lebesgue density component of `SNR_j` on `(0, c)`.
* `linkSNR_cdf_of_lt`, `linkSNR_prob_eq_self_eq_lt_one`, `linkSNR_prob_eq_self`,
  `linkSNR_prob_gt_self`, `map_linkSNR_eq`: CDF on `(0, c)`, point mass at `c`, zero mass above
  `c`, and mixed Lebesgue-density plus Dirac-atom law of `SNR_j`.

## Source correspondence

* `3.capacity_outage_analysis.tex`: `\label{eq:snr_pdf}` and surrounding CDF/density derivations
  (lines 75-101).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-- SNR spatial scale factor `ϕ = lbs * π * c ^ (2 / α)` (`\label{eq:snr_pdf}`). -/
def snrScalePhi (lbs c α : ℝ) : ℝ := lbs * Real.pi * c ^ (2 / α)

lemma snrScalePhi_def : snrScalePhi = fun lbs c α ↦ lbs * Real.pi * c ^ (2 / α) := by rfl

@[simp, grind =]
lemma snrScalePhi_apply (lbs c α : ℝ) : snrScalePhi lbs c α = lbs * Real.pi * c ^ (2 / α) := by rfl

/-- For `0 < lbs` and `0 < c`, the SNR scale factor `snrScalePhi lbs c α` is strictly positive. -/
theorem snrScalePhi_pos {lbs c : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (α : ℝ) :
    0 < snrScalePhi lbs c α := by
  rw [snrScalePhi_apply]
  exact mul_pos (mul_pos hlbs Real.pi_pos) (Real.rpow_pos_of_pos hc (2 / α))

/-- Continuous density component of the `j`-th link SNR on `(0, c)` (`\label{eq:snr_pdf}`). -/
def snrContPdf (lbs c α : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x < c then
    2 * (snrScalePhi lbs c α * x ^ (-2 / α)) ^ j / (α * x * Real.Gamma (j : ℝ)) *
      Real.exp (-(snrScalePhi lbs c α * x ^ (-2 / α)))
  else 0

lemma snrContPdf_def :
    snrContPdf = fun lbs c α (j : ℕ) x ↦
      if 0 < x ∧ x < c then
        2 * (snrScalePhi lbs c α * x ^ (-2 / α)) ^ j / (α * x * Real.Gamma (j : ℝ)) *
          Real.exp (-(snrScalePhi lbs c α * x ^ (-2 / α)))
      else 0 := by rfl

lemma snrContPdf_apply (lbs c α : ℝ) (j : ℕ) (x : ℝ) :
    snrContPdf lbs c α j x =
      if 0 < x ∧ x < c then
        2 * (snrScalePhi lbs c α * x ^ (-2 / α)) ^ j / (α * x * Real.Gamma (j : ℝ)) *
          Real.exp (-(snrScalePhi lbs c α * x ^ (-2 / α)))
      else 0 := by rfl

@[simp, grind =]
lemma snrContPdf_of_mem_Ioo (lbs c α : ℝ) (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hxc : x < c) :
    snrContPdf lbs c α j x =
      2 * (snrScalePhi lbs c α * x ^ (-2 / α)) ^ j / (α * x * Real.Gamma (j : ℝ)) *
        Real.exp (-(snrScalePhi lbs c α * x ^ (-2 / α))) := by
  rw [snrContPdf_apply, ite_eq_left ⟨hx0, hxc⟩]

@[simp, grind =]
lemma snrContPdf_of_nonpos (lbs c α : ℝ) (j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    snrContPdf lbs c α j x = 0 := by
  rw [snrContPdf_apply, ite_eq_right fun h ↦ (not_lt_of_ge hx) h.1]

@[simp, grind =]
lemma snrContPdf_of_le (lbs c α : ℝ) (j : ℕ) {x : ℝ} (hcx : c ≤ x) :
    snrContPdf lbs c α j x = 0 := by
  rw [snrContPdf_apply, ite_eq_right fun h ↦ (not_lt_of_ge hcx) h.2]

/-- `snrContPdf lbs c α j` is Borel-measurable. -/
@[fun_prop]
theorem measurable_snrContPdf (lbs c α : ℝ) (j : ℕ) : Measurable (snrContPdf lbs c α j) := by
  unfold snrContPdf
  have hset : {x : ℝ | 0 < x ∧ x < c} = Set.Ioo 0 c := rfl
  exact Measurable.ite (by rw [hset]; exact measurableSet_Ioo) (by fun_prop) measurable_const

/-- For `0 ≤ lbs`, `0 < c`, `0 < α`, and `1 ≤ j`, `snrContPdf lbs c α j x` is nonnegative. -/
theorem snrContPdf_nonneg {lbs c α : ℝ} (hlbs : 0 ≤ lbs) (hc : 0 < c) (hα : 0 < α) {j : ℕ}
    (hj : 1 ≤ j) (x : ℝ) :
    0 ≤ snrContPdf lbs c α j x := by
  by_cases hx : 0 < x ∧ x < c
  · rw [snrContPdf_of_mem_Ioo lbs c α j hx.1 hx.2]
    have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
    have hγ : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
    have hphi : 0 ≤ snrScalePhi lbs c α := by
      rw [snrScalePhi_apply]
      exact mul_nonneg (mul_nonneg hlbs Real.pi_pos.le) (Real.rpow_pos_of_pos hc (2 / α)).le
    have hpow : 0 ≤ (snrScalePhi lbs c α * x ^ (-2 / α)) ^ j :=
      pow_nonneg (mul_nonneg hphi (Real.rpow_nonneg hx.1.le (-2 / α))) j
    have hx0 : 0 < x := hx.1
    positivity
  · rw [snrContPdf_apply, ite_eq_right hx]

private lemma linkSNR_le_iff_of_lt {c α r x : ℝ} (hc : 0 < c) (hα : 0 < α) (hx0 : 0 < x)
    (hxc : x < c) :
    linkSNR c α r ≤ x ↔ (c / x) ^ (1 / α) ≤ r := by
  have h1rpow : 1 < (c / x) ^ (1 / α) :=
    Real.one_lt_rpow ((one_lt_div hx0).mpr hxc) (one_div_pos.mpr hα)
  by_cases hr1 : r < 1
  · rw [linkSNR_of_lt_one c α hr1]
    exact ⟨fun hcx ↦ False.elim ((not_lt_of_ge hcx) hxc),
      fun hle ↦ False.elim ((not_lt_of_ge hle) (lt_trans hr1 h1rpow))⟩
  · have hr_ge1 : 1 ≤ r := not_lt.mp hr1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    rw [linkSNR_of_one_le c α hr_ge1, Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
    have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr_pos α
    rw [div_le_iff₀ hrα_pos, ← div_le_iff₀' hx0,
      ← Real.rpow_le_rpow_iff (div_pos hc hx0).le hrα_pos.le (one_div_pos.mpr hα),
      ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- Cumulative distribution function of the `j`-th link SNR on `(0, c)`:
`P(SNR_j ≤ x) = Γ(j, ϕ * x ^ (-2 / α)) / Γ(j)` (`\label{eq:snr_pdf}`). -/
theorem linkSNR_cdf_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α x : ℝ} (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) (hx0 : 0 < x) (hxc : x < c) :
    P.real {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ x} =
      Real.upperIncompleteGamma (j : ℝ) (snrScalePhi (rate : ℝ) c α * x ^ (-2 / α)) /
        Real.Gamma (j : ℝ) := by
  have hset : {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ x} =
      {ω | (c / x) ^ (1 / α) ≤ kthNearestDist (N ω) u₀ j} :=
    Set.ext fun _ ↦ linkSNR_le_iff_of_lt hc hα hx0 hxc
  have hrad_nonneg : 0 ≤ (c / x) ^ (1 / α) := (Real.rpow_pos_of_pos (div_pos hc hx0) _).le
  rw [hset, kthNearestDist_tail_prob_le_eq_lt hPPP hrate u₀ hj,
    kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ hj hrad_nonneg]
  congr 2
  rw [snrScalePhi_apply, ← Real.rpow_natCast ((c / x) ^ (1 / α)) 2,
    ← Real.rpow_mul (div_pos hc hx0).le, show 1 / α * (2 : ℕ) = 2 / α by push_cast; ring,
    Real.div_rpow hc.le hx0.le (2 / α), div_eq_mul_inv, ← Real.rpow_neg hx0.le,
    show -(2 / α) = -2 / α by ring]
  ring

/-- Point mass of `SNR_j` at the cutoff `c`: `P(SNR_j = c) = P(R_j < 1)` (`\label{eq:snr_pdf}`). -/
theorem linkSNR_prob_eq_self_eq_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    P.real {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) = c} =
      P.real {ω | kthNearestDist (N ω) u₀ j < 1} := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
    (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  have hset : {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) = c} =
      {ω | kthNearestDist (N ω) u₀ j ≤ 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    by_cases h1 : kthNearestDist (N ω) u₀ j < 1
    · rw [linkSNR_of_lt_one c α h1]; exact ⟨fun _ ↦ h1.le, fun _ ↦ rfl⟩
    · have hge1 : 1 ≤ kthNearestDist (N ω) u₀ j := not_lt.mp h1
      rw [linkSNR_of_one_le c α hge1]
      constructor
      · intro heq
        by_contra hgt; push Not at hgt
        have hlt1 : kthNearestDist (N ω) u₀ j ^ (-α) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hgt (neg_neg_of_pos hα)
        linarith [mul_lt_of_lt_one_right hc hlt1]
      · intro hle1
        rw [le_antisymm hle1 hge1, Real.one_rpow, mul_one]
  have hunion : {ω | kthNearestDist (N ω) u₀ j ≤ 1} =
      {ω | kthNearestDist (N ω) u₀ j < 1} ∪ {ω | kthNearestDist (N ω) u₀ j = 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_union, le_iff_lt_or_eq]
  have hdisj : Disjoint {ω | kthNearestDist (N ω) u₀ j < 1}
      {ω | kthNearestDist (N ω) u₀ j = 1} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ (ne_of_lt h1) h2
  rw [hset, hunion, measureReal_union (μ := P) hdisj ((measurableSet_singleton 1).preimage hmeasR),
    kthNearestDist_prob_eq_zero hPPP hrate u₀ hj 1, add_zero]

/-- Explicit incomplete-gamma formula for the cutoff point mass `P(SNR_j = c)`
(`\label{eq:snr_pdf}`). -/
theorem linkSNR_prob_eq_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    P.real {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) = c} =
      1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ) := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
    (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  rw [linkSNR_prob_eq_self_eq_lt_one hPPP hrate u₀ hc hα hj]
  have hcompl : {ω | kthNearestDist (N ω) u₀ j < 1} =
      {ω | 1 ≤ kthNearestDist (N ω) u₀ j}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_compl_iff, not_le]
  have hmeas_ge : MeasurableSet {ω | 1 ≤ kthNearestDist (N ω) u₀ j} :=
    measurableSet_Ici.preimage hmeasR
  rw [hcompl, probReal_compl_eq_one_sub hmeas_ge,
    kthNearestDist_tail_prob_le_eq_lt hPPP hrate u₀ hj 1,
    kthNearestDist_tail_prob_eq_upperIncompleteGamma hPPP hrate u₀ hj zero_le_one]
  simp

/-- Zero probability mass above the cutoff `c`: `P(SNR_j > c) = 0` (`\label{eq:snr_pdf}`). -/
theorem linkSNR_prob_gt_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (u₀ : EuclideanSpace ℝ (Fin 2))
    {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (j : ℕ) :
    P.real {ω | c < linkSNR c α (kthNearestDist (N ω) u₀ j)} = 0 := by
  have hemp : {ω | c < linkSNR c α (kthNearestDist (N ω) u₀ j)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact linkSNR_le_self hc hα _
  rw [hemp, measureReal_empty]

private lemma disjoint_Iic_Ioc_snr (a b : ℝ) : Disjoint (Iic a) (Ioc a b) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1

private lemma setLIntegral_ofReal_eq_zero_snr {f : ℝ → ℝ} (hf : Measurable f) {s : Set ℝ}
    (hs : MeasurableSet s) (h0 : ∀ x ∈ s, f x ≤ 0) :
    ∫⁻ x in s, ENNReal.ofReal (f x) = 0 :=
  (setLIntegral_eq_zero_iff hs hf.ennreal_ofReal).mpr
    (ae_of_all _ fun x hx ↦ ENNReal.ofReal_eq_zero.mpr (h0 x hx))

private lemma hasDerivAt_snrCdf_of_mem_Ioo {lbs c α x : ℝ} (hlbs : 0 < lbs) (hc : 0 < c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (hx0 : 0 < x) (hxc : x < c) :
    HasDerivAt (fun y : ℝ ↦
        if y ≤ 0 then 0
        else Real.regularizedUpperGamma (j : ℝ) (snrScalePhi lbs c α * y ^ (-2 / α)))
      (snrContPdf lbs c α j x) x := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hu_pos : 0 < snrScalePhi lbs c α * x ^ (-2 / α) :=
    mul_pos (snrScalePhi_pos hlbs hc α) (Real.rpow_pos_of_pos hx0 (-2 / α))
  have hinner : HasDerivAt (fun y : ℝ ↦ snrScalePhi lbs c α * y ^ (-2 / α))
      (snrScalePhi lbs c α * ((-2 / α) * x ^ (-2 / α - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul (snrScalePhi lbs c α)
  have houter := Real.hasDerivAt_regularizedUpperGamma hj_pos hu_pos
  have hcomp : HasDerivAt
      (fun y : ℝ ↦ Real.regularizedUpperGamma (j : ℝ) (snrScalePhi lbs c α * y ^ (-2 / α)))
      (snrContPdf lbs c α j x) x := by
    refine (houter.comp x hinner).congr_deriv ?_
    rw [snrContPdf_of_mem_Ioo lbs c α j hx0 hxc, Real.rpow_sub hx0, Real.rpow_one]
    have hrpow_u : (snrScalePhi lbs c α * x ^ (-2 / α)) ^ ((j : ℝ) - 1) *
        (snrScalePhi lbs c α * x ^ (-2 / α)) = (snrScalePhi lbs c α * x ^ (-2 / α)) ^ j := by
      rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel, Real.rpow_natCast]
    have hγ : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
    symm
    calc
      2 * (snrScalePhi lbs c α * x ^ (-2 / α)) ^ j / (α * x * Real.Gamma (j : ℝ)) *
          Real.exp (-(snrScalePhi lbs c α * x ^ (-2 / α)))
        = 2 * ((snrScalePhi lbs c α * x ^ (-2 / α)) ^ ((j : ℝ) - 1) *
            (snrScalePhi lbs c α * x ^ (-2 / α))) / (α * x * Real.Gamma (j : ℝ)) *
            Real.exp (-(snrScalePhi lbs c α * x ^ (-2 / α))) := by rw [hrpow_u]
      _ = -((snrScalePhi lbs c α * x ^ (-2 / α)) ^ ((j : ℝ) - 1) *
            Real.exp (-(snrScalePhi lbs c α * x ^ (-2 / α))) / Real.Gamma (j : ℝ)) *
            (snrScalePhi lbs c α * (-2 / α * (x ^ (-2 / α) / x))) := by
          field_simp [hα.ne', hx0.ne', hγ]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx0] with y hy
  exact ite_eq_right (not_le_of_gt hy)

private lemma continuous_snrCdfAux {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (hα : 0 < α)
    (j : ℕ) :
    Continuous fun y : ℝ ↦
      if y ≤ 0 then 0
      else Real.regularizedUpperGamma (j : ℝ) (snrScalePhi lbs c α * y ^ (-2 / α)) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) y).congr ?_
    filter_upwards [Iio_mem_nhds hy] with z hz using (ite_eq_left hz.le).symm
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨(continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0) 0).congr
      (fun _ hz ↦ ite_eq_left hz) (ite_eq_left le_rfl), ?_⟩
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, ite_eq_left (le_rfl : (0 : ℝ) ≤ 0)]
    have hrpow : Tendsto (fun z : ℝ ↦ z ^ (-2 / α)) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop (div_pos two_pos hα)).comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      dsimp only [Function.comp_apply]
      rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, neg_div]
    have hlim : Tendsto
        (fun z : ℝ ↦ Real.regularizedUpperGamma (j : ℝ) (snrScalePhi lbs c α * z ^ (-2 / α)))
        (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_regularizedUpperGamma_atTop (j : ℝ)).comp
        (Filter.Tendsto.const_mul_atTop (snrScalePhi_pos hlbs hc α) hrpow)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    exact (ite_eq_right (not_le_of_gt hz)).symm
  · have hcont_pos : ContinuousAt
        (fun z : ℝ ↦ Real.regularizedUpperGamma (j : ℝ) (snrScalePhi lbs c α * z ^ (-2 / α))) y :=
      (Real.continuous_regularizedUpperGamma (j : ℝ)).continuousAt.comp
        (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hy.ne')))
    refine hcont_pos.congr ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz using (ite_eq_right (not_le_of_gt hz)).symm

/-- For `0 < lbs`, `0 < c`, `0 < α`, `1 ≤ j`, and `0 < x ≤ c`, `snrContPdf lbs c α j` integrates
over `(0, x]` to the regularized upper incomplete gamma CDF value. -/
theorem integral_snrContPdf_Ioc {lbs c α x : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) (hx0 : 0 < x) (hxc : x ≤ c) :
    ∫ y in Set.Ioc 0 x, snrContPdf lbs c α j y =
      Real.upperIncompleteGamma (j : ℝ) (snrScalePhi lbs c α * x ^ (-2 / α)) /
        Real.Gamma (j : ℝ) := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hx0.le
    (continuous_snrCdfAux hlbs hc hα j).continuousOn
    (fun y hy ↦ hasDerivAt_snrCdf_of_mem_Ioo hlbs hc hα hj hy.1 (lt_of_lt_of_le hy.2 hxc))
    (fun y _ ↦ snrContPdf_nonneg hlbs.le hc hα hj y)
  rw [_root_.intervalIntegral.integral_of_le hx0.le, ite_eq_right (not_le_of_gt hx0),
    ite_eq_left le_rfl, sub_zero, Real.regularizedUpperGamma_of_pos_left hj_pos] at hftc
  exact hftc

/-- `snrContPdf lbs c α j` is integrable on `ℝ` with respect to Lebesgue measure for `0 < lbs`,
`0 < c`, `0 < α`, and `1 ≤ j`. -/
theorem integrable_snrContPdf {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    Integrable (snrContPdf lbs c α j) volume := by
  have hint_Ioc : IntegrableOn (snrContPdf lbs c α j) (Ioc 0 c) :=
    _root_.intervalIntegral.integrableOn_deriv_of_nonneg
      (continuous_snrCdfAux hlbs hc hα j).continuousOn
      (fun y hy ↦ hasDerivAt_snrCdf_of_mem_Ioo hlbs hc hα hj hy.1 hy.2)
      (fun y _ ↦ snrContPdf_nonneg hlbs.le hc hα hj y)
  have hsupp : Function.support (snrContPdf lbs c α j) ⊆ Ioc 0 c := fun y hy ↦ by
    by_contra hnot; apply hy
    by_cases hy0 : y ≤ 0
    · exact snrContPdf_of_nonpos lbs c α j hy0
    · push Not at hy0
      exact snrContPdf_of_le lbs c α j
        (by by_contra hlt; push Not at hlt; exact hnot ⟨hy0, hlt.le⟩)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hint_Ioc

/-- Mixed continuous-plus-atom pushforward law of `SNR_j = linkSNR c α R_j` under a homogeneous
planar PPP with `0 < rate`, `0 < c`, `0 < α`, and `1 ≤ j`, formalizing `\label{eq:snr_pdf}`:
continuous density `snrContPdf (rate : ℝ) c α j` on `(0, c)` plus a Dirac point mass of weight
`1 - Γ(j, rate * π) / Γ(j)` at `c`. -/
theorem map_linkSNR_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    P.map (fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (snrContPdf (rate : ℝ) c α j x)) +
        ENNReal.ofReal (1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) /
          Real.Gamma (j : ℝ)) • Measure.dirac c := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hmeasS : Measurable fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j) :=
    (measurable_linkSNR c α).comp ((measurable_kthNearestDist u₀ j).comp hPPP.measurable)
  let w : ℝ := 1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ)
  have hw_nonneg : 0 ≤ w := by
    dsimp only [w]; rw [← Real.regularizedUpperGamma_of_pos_left hj_pos]
    linarith [Real.regularizedUpperGamma_le_one (j : ℝ) ((rate : ℝ) * Real.pi)]
  have hint_all := integrable_snrContPdf hrate_pos hc hα hj
  have _ : IsFiniteMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (snrContPdf (rate : ℝ) c α j x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_all
        (ae_of_all _ fun x ↦ snrContPdf_nonneg hrate_pos.le hc hα hj x)]
    exact ENNReal.ofReal_lt_top
  have _ : IsFiniteMeasure (ENNReal.ofReal w • Measure.dirac c) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hphi_c : snrScalePhi (rate : ℝ) c α * c ^ (-2 / α) = (rate : ℝ) * Real.pi := by
    rw [snrScalePhi_apply, mul_assoc, ← Real.rpow_add hc,
      show 2 / α + -2 / α = 0 by ring, Real.rpow_zero, mul_one]
  have hIic0 : ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (snrContPdf (rate : ℝ) c α j y) = 0 :=
    setLIntegral_ofReal_eq_zero_snr (measurable_snrContPdf _ _ _ _) measurableSet_Iic fun y hy ↦ by
      rw [snrContPdf_of_nonpos _ _ _ _ hy]
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hmeasS measurableSet_Iic, add_apply, withDensity_apply _ measurableSet_Iic,
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases hx0 : x ≤ 0
  · have hemp : ((fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j)) ⁻¹' Iic x) = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt hx0 (linkSNR_pos hc α (kthNearestDist (N ω) u₀ j))
    have hzero_wd : ∫⁻ y in Iic x, ENNReal.ofReal (snrContPdf (rate : ℝ) c α j y) = 0 :=
      setLIntegral_ofReal_eq_zero_snr (measurable_snrContPdf _ _ _ _) measurableSet_Iic
        fun y hy ↦ by rw [snrContPdf_of_nonpos _ _ _ _ (le_trans hy hx0)]
    rw [hemp, measure_empty, hzero_wd, indicator_of_notMem (not_le.mpr (lt_of_le_of_lt hx0 hc)),
      mul_zero, add_zero]
  · push Not at hx0
    by_cases hxc : x < c
    · have hsplit : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx0.le).symm
      rw [indicator_of_notMem (not_le.mpr hxc), mul_zero, add_zero]
      nth_rw 2 [hsplit]
      rw [lintegral_union measurableSet_Ioc (disjoint_Iic_Ioc_snr 0 x), hIic0, zero_add,
        ← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn
          (ae_of_all _ fun y ↦ snrContPdf_nonneg hrate_pos.le hc hα hj y),
        integral_snrContPdf_Ioc hrate_pos hc hα hj hx0 hxc.le]
      have hprob := linkSNR_cdf_of_lt hPPP hrate u₀ hc hα hj hx0 hxc
      have hpre : ((fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j)) ⁻¹' Iic x) =
          {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ x} := rfl
      rw [hpre, ← hprob, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    · have hcx : c ≤ x := not_lt.mp hxc
      have huniv_pre : ((fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j)) ⁻¹' Iic x) =
          Set.univ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (linkSNR_le_self hc.le hα.le _) hcx
      rw [huniv_pre, measure_univ, indicator_of_mem (hcx : c ∈ Iic x), Pi.one_apply, mul_one]
      have hIoc_cx : ∫⁻ y in Ioc c x, ENNReal.ofReal (snrContPdf (rate : ℝ) c α j y) = 0 :=
        setLIntegral_ofReal_eq_zero_snr (measurable_snrContPdf _ _ _ _) measurableSet_Ioc
          fun y hy ↦ by rw [snrContPdf_of_le _ _ _ _ hy.1.le]
      rw [(Iic_union_Ioc_eq_Iic hcx).symm,
        lintegral_union measurableSet_Ioc (disjoint_Iic_Ioc_snr c x), hIoc_cx, add_zero,
        (Iic_union_Ioc_eq_Iic hc.le).symm,
        lintegral_union measurableSet_Ioc (disjoint_Iic_Ioc_snr 0 c), hIic0, zero_add,
        ← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn
          (ae_of_all _ fun y ↦ snrContPdf_nonneg hrate_pos.le hc hα hj y),
        integral_snrContPdf_Ioc hrate_pos hc hα hj hc le_rfl, hphi_c]
      have hnonneg_ug : 0 ≤ Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) /
          Real.Gamma (j : ℝ) := by
        rw [← Real.regularizedUpperGamma_of_pos_left hj_pos]
        exact Real.regularizedUpperGamma_nonneg _ _
      rw [← ENNReal.ofReal_add hnonneg_ug hw_nonneg]
      dsimp only [w]; rw [add_sub_cancel, ENNReal.ofReal_one]

end Papers.arxiv_2104_09823

end
