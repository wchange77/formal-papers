module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Makki, Mohamed-Slim Alouini,
   "Coded-Caching using Adaptive Transmission", arXiv:2103.07234 (v1),
   https://arxiv.org/abs/2103.07234. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07234.SystemModel
public import Papers.arxiv_2103_07234.DecodingMethods
import Papers.arxiv_2103_07234.ExponentialIntegrals

/-!
# Adaptive Rate/Power Optimization and Performance Comparisons

This module formalizes the adaptive rate-and-power optimization problem (Eq. (12),
`main.tex:590–593`) and the analytical performance comparisons across Methods 1–4 and
resource-allocation strategies (Section III.B and Section IV, Figs. 3–5) of Behrooz Makki and
Mohamed-Slim Alouini, *"Coded-Caching using Adaptive Transmission"* (`arXiv:2103.07234v1`), under
standard Lean axioms.

## Main declarations

* Pointwise dominance of Method 1 over Method 3 (`method3JointStp_le_method1JointStp`,
  `method3ProductStp_le_method1ProductStp`, `method3AvgProductStp_le_method1AvgProductStp`),
  Method 2 over Method 4 (`method4JointStp_le_method2JointStp`,
  `method4AvgStp_le_method2AvgStp`), and Method 1 at corner rate splits over Method 2
  (`method2JointStp_le_method1JointStp_cornerRateSplit`,
  `method2JointStp_le_method1ProductStp_cornerRateSplit`,
  `method2AvgStp_le_method1AvgProductStp_cornerRateSplit`).
* Optimal successful transmission probabilities (`optMethod1JointStp` through `optMethod4AvgStp`)
  with nonemptiness, boundedness above, and `[0, 1]` range bounds.
* Global dominance of Method 1 over Methods 2–4 and Method 2 over Method 4 across all system
  parameter settings (`optMethod3JointStp_le_optMethod1JointStp`,
  `optMethod4JointStp_le_optMethod2JointStp`, `optMethod2JointStp_le_optMethod1JointStp`,
  `optMethod4JointStp_le_optMethod1JointStp`, and product/average analogues).
* Power-only optimization with equal rate splitting (`optPowerEqualRateMethod1JointStp` through
  `optPowerEqualRateMethod4AvgStp`), rate-split invariance of Method 2
  (`optPowerEqualRateMethod2JointStp_eq_optMethod2JointStp`), and strict suboptimality of
  uniform-power equal-rate allocation in Method 4 on `paperBenchmark`
  (`method4JointStp_uniformPowerEqualRateSplit_lt_optMethod4JointStp`).

## Source correspondence

* Section III.A–D (Eqs. (7), (13), (15), (16), `main.tex:555–561, 598–602, 618–625, 638–649`):
  pointwise dominance relations.
* Section III.B & III (Eq. (12), `main.tex:590–593, 611–613`): optimal STP formulations,
  rate-split invariance of Method 2, and global method hierarchy.
* Section IV (`main.tex:653–701`, Figs. 3–5): comparison against equal rate splitting and
  uniform power allocation `α = √2 / 2` on `paperBenchmark`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace Papers.arxiv_2103_07234

/-! ### Private measure-monotonicity and supremum helpers -/

private lemma probReal_mono_of_ae {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] {E₁ E₂ : Set Ω}
    (hae : ∀ᵐ ω ∂prob, ω ∈ E₁ → ω ∈ E₂) :
    prob.real E₁ ≤ prob.real E₂ :=
  ENNReal.toReal_mono (measure_ne_top prob _) (measure_mono_ae hae)

private lemma probReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] {E : Set Ω} (hae : ∀ᵐ ω ∂prob, ω ∈ E) :
    prob.real E = 1 := by
  have hset : E =ᵐ[prob] Set.univ := by
    rw [Filter.eventuallyEqSet_iff]
    exact hae.mono fun _ h ↦ ⟨fun _ ↦ trivial, fun _ ↦ h⟩
  rw [measureReal_congr hset, probReal_univ]

private lemma sinr_div_le_self {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    a * x / (1 + b * x) ≤ a * x :=
  div_le_self (mul_nonneg ha hx) (le_add_of_nonneg_right (mul_nonneg hb hx))

private lemma feasible_nonempty (params : CodedCachingParams) :
    ∃ alloc, IsFeasibleAllocation params alloc :=
  ⟨uniformPowerEqualRateSplit params, isFeasibleAllocation_uniformPowerEqualRateSplit params⟩

private lemma feasible_set_nonempty {params : CodedCachingParams}
    (f : ResourceAllocation → ℝ) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc}.Nonempty :=
  let ⟨a, ha⟩ := feasible_nonempty params
  ⟨f a, a, ha, rfl⟩

private lemma feasible_set_bddAbove {params : CodedCachingParams}
    (f : ResourceAllocation → ℝ) (hf : ∀ alloc, f alloc ≤ 1) :
    BddAbove {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc} :=
  ⟨1, by rintro v ⟨alloc, _, rfl⟩; exact hf alloc⟩

private lemma sSup_feasible_nonneg {params : CodedCachingParams} {f : ResourceAllocation → ℝ}
    (hbdd : BddAbove {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc})
    (hf0 : ∀ alloc, 0 ≤ f alloc) :
    0 ≤ sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc} :=
  let ⟨a, ha⟩ := feasible_nonempty params
  (hf0 a).trans (le_csSup hbdd ⟨a, ha, rfl⟩)

private lemma sSup_feasible_le_one {params : CodedCachingParams}
    (f : ResourceAllocation → ℝ) (hf1 : ∀ alloc, f alloc ≤ 1) :
    sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc} ≤ 1 :=
  csSup_le (feasible_set_nonempty f) (by rintro v ⟨alloc, _, rfl⟩; exact hf1 alloc)

private lemma sSup_feasible_le_of_pointwise {params : CodedCachingParams}
    {f g : ResourceAllocation → ℝ} (hg1 : ∀ alloc, g alloc ≤ 1)
    (hfg : ∀ alloc, IsFeasibleAllocation params alloc → f alloc ≤ g alloc) :
    sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc} ≤
      sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = g alloc} := by
  refine csSup_le (feasible_set_nonempty f) ?_
  rintro v ⟨alloc, hfeas, rfl⟩
  exact (hfg alloc hfeas).trans (le_csSup (feasible_set_bddAbove g hg1) ⟨alloc, hfeas, rfl⟩)

private lemma sSup_feasible_le_of_map {params : CodedCachingParams}
    {f g : ResourceAllocation → ℝ} (hg1 : ∀ alloc, g alloc ≤ 1)
    (φ : ResourceAllocation → ResourceAllocation)
    (hφ_feas : ∀ alloc, IsFeasibleAllocation params alloc → IsFeasibleAllocation params (φ alloc))
    (hφ_le : ∀ alloc, IsFeasibleAllocation params alloc → f alloc ≤ g (φ alloc)) :
    sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc} ≤
      sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = g alloc} := by
  refine csSup_le (feasible_set_nonempty f) ?_
  rintro v ⟨alloc, hfeas, rfl⟩
  exact (hφ_le alloc hfeas).trans
    (le_csSup (feasible_set_bddAbove g hg1) ⟨φ alloc, hφ_feas alloc hfeas, rfl⟩)

private lemma equalRate_set_nonempty (g : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ℝ) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1), v = g alpha h0 h1}.Nonempty :=
  ⟨g 0 le_rfl zero_le_one, 0, le_rfl, zero_le_one, rfl⟩

private lemma equalRate_set_bddAbove {params : CodedCachingParams}
    (f : ResourceAllocation → ℝ) (hf1 : ∀ alloc, f alloc ≤ 1) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = f (equalRateSplit params alpha h0 h1)} :=
  ⟨1, by rintro v ⟨alpha, h0, h1, rfl⟩; exact hf1 _⟩

private lemma sSup_equalRate_nonneg {params : CodedCachingParams} {f : ResourceAllocation → ℝ}
    (hbdd : BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = f (equalRateSplit params alpha h0 h1)})
    (hf0 : ∀ alloc, 0 ≤ f alloc) :
    0 ≤ sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = f (equalRateSplit params alpha h0 h1)} :=
  (hf0 _).trans (le_csSup hbdd ⟨0, le_rfl, zero_le_one, rfl⟩)

private lemma sSup_equalRate_le_one {params : CodedCachingParams}
    (f : ResourceAllocation → ℝ) (hf1 : ∀ alloc, f alloc ≤ 1) :
    sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = f (equalRateSplit params alpha h0 h1)} ≤ 1 :=
  csSup_le (equalRate_set_nonempty _) (by rintro v ⟨alpha, h0, h1, rfl⟩; exact hf1 _)

private lemma uniformPowerEqualRate_le_sSup_equalRate {params : CodedCachingParams}
    (f : ResourceAllocation → ℝ) (hf1 : ∀ alloc, f alloc ≤ 1) :
    f (uniformPowerEqualRateSplit params) ≤
      sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
        v = f (equalRateSplit params alpha h0 h1)} :=
  le_csSup (equalRate_set_bddAbove f hf1)
    ⟨(uniformPowerEqualRateSplit params).alpha,
      (uniformPowerEqualRateSplit params).alpha_nonneg,
      (uniformPowerEqualRateSplit params).alpha_le_one, rfl⟩

private lemma sSup_equalRate_le_sSup_feasible {params : CodedCachingParams}
    (f : ResourceAllocation → ℝ) (hf1 : ∀ alloc, f alloc ≤ 1) :
    sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = f (equalRateSplit params alpha h0 h1)} ≤
      sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = f alloc} := by
  refine csSup_le (equalRate_set_nonempty _) ?_
  rintro v ⟨alpha, h0, h1, rfl⟩
  exact le_csSup (feasible_set_bddAbove f hf1)
    ⟨equalRateSplit params alpha h0 h1, isFeasibleAllocation_equalRateSplit params alpha h0 h1, rfl⟩

private lemma probReal_inter_log_one_add_mul_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) {X Y : Ω → ℝ} (hXY : IndepFun X Y prob) (c₁ c₂ r₁ r₂ : ℝ) :
    prob.real {ω | r₁ ≤ Real.log (1 + c₁ * X ω)} *
        prob.real {ω | r₂ ≤ Real.log (1 + c₂ * Y ω)} =
      prob.real ({ω | r₁ ≤ Real.log (1 + c₁ * X ω)} ∩
        {ω | r₂ ≤ Real.log (1 + c₂ * Y ω)}) := by
  let S₁ : Set ℝ := {x | r₁ ≤ Real.log (1 + c₁ * x)}
  let S₂ : Set ℝ := {y | r₂ ≤ Real.log (1 + c₂ * y)}
  have h := hXY.measure_inter_preimage_eq_mul S₁ S₂
    (measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop)))
    (measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop)))
  change prob.real (X ⁻¹' S₁) * prob.real (Y ⁻¹' S₂) = prob.real (X ⁻¹' S₁ ∩ Y ⁻¹' S₂)
  rw [Measure.real, Measure.real, Measure.real, h, ENNReal.toReal_mul]

private lemma log_one_add_sinr_le_log_one_add_mul {a b x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    Real.log (1 + a * x / (1 + b * x)) ≤ Real.log (1 + a * x) := by
  have hden : 0 < 1 + b * x := by linarith [mul_nonneg hb hx]
  have harg : 0 < 1 + a * x / (1 + b * x) := by
    linarith [div_nonneg (mul_nonneg ha hx) hden.le]
  exact Real.log_le_log harg (add_le_add_right (sinr_div_le_self ha hb hx) 1)

private lemma log_one_add_sinr_add_linear_nonneg {a b c x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ Real.log (1 + a * y / (1 + b * y) + c * x) := by
  have hden : 0 ≤ 1 + b * y := by linarith [mul_nonneg hb hy]
  exact Real.log_nonneg (by linarith [div_nonneg (mul_nonneg ha hy) hden, mul_nonneg hc hx])

/-! ### Pointwise method dominance -/

/-- For any feasible allocation, cache `C₁`'s success probability under Method 3 is at most its
success probability under Method 1. -/
theorem method3Cache1Prob_le_method1Cache1Prob (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    net.prob.real (method3Cache1Event params alloc net) ≤ method1Cache1Prob params alloc net := by
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g1LT, net.ae_pos_g1HT] with ω _ _ ⟨hmrc, hlt, hht⟩
  refine ⟨hmrc, ?_⟩
  change alloc.r11 ≤ Real.log (1 + params.power * net.g1LT ω) at hlt
  change alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω) at hht
  change 2 * params.rate1 ≤ Real.log (1 + params.power * net.g1LT ω) +
    Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω)
  linarith [hfeas.1]

/-- For any feasible allocation, cache `C₂`'s success probability under Method 3 is at most its
success probability under Method 1. -/
theorem method3Cache2Prob_le_method1Cache2Prob (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    net.prob.real (method3Cache2Event params alloc net) ≤ method1Cache2Prob params alloc net := by
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω _ _ ⟨hmrc, hht, hlt⟩
  refine ⟨hmrc, ?_⟩
  change alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω) at hht
  change alloc.r22 ≤ Real.log (1 + params.power * net.g2LT ω) at hlt
  change 2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
    Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω)
  linarith [hfeas.2]

/-- For any feasible allocation, the exact joint STP under Method 3 is at most the exact joint STP
under Method 1. -/
theorem method3JointStp_le_method1JointStp (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method3JointStp params alloc net ≤ method1JointStp params alloc net := by
  rw [method3JointStp_eq_mul, method1JointStp_eq_mul]
  exact mul_le_mul
    (method3Cache1Prob_le_method1Cache1Prob params alloc hfeas net)
    (method3Cache2Prob_le_method1Cache2Prob params alloc hfeas net)
    measureReal_nonneg (method1Cache1Prob_nonneg params alloc net)

/-- For any feasible allocation, the separate-decoding packet probability `γ̆₁₁ γ̆₁₂` at cache
`C₁` is at most the joint post-SIC decoding probability `γ₁`. -/
theorem breveGamma11_mul_breveGamma12_le_gamma1 (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    breveGamma11 params alloc net * breveGamma12 params alloc net ≤ gamma1 params alloc net := by
  change net.prob.real {ω | alloc.r11 ≤ Real.log (1 + params.power * net.g1LT ω)} *
      net.prob.real {ω | alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω)} ≤
    gamma1 params alloc net
  rw [probReal_inter_log_one_add_mul_eq_mul net.prob net.indepFun_g1]
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g1LT, net.ae_pos_g1HT] with ω _ _ ⟨hlt, hht⟩
  change alloc.r11 ≤ Real.log (1 + params.power * net.g1LT ω) at hlt
  change alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω) at hht
  change 2 * params.rate1 ≤ Real.log (1 + params.power * net.g1LT ω) +
    Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω)
  linarith [hfeas.1]

/-- For any feasible allocation, the separate-decoding packet probability `γ̆₂₁ γ̆₂₂` at cache
`C₂` is at most the joint post-SIC decoding probability `γ₂`. -/
theorem breveGamma21_mul_breveGamma22_le_gamma2 (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    breveGamma21 params alloc net * breveGamma22 params alloc net ≤ gamma2 params alloc net := by
  change net.prob.real {ω | alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) *
      params.power * net.g2HT ω)} *
      net.prob.real {ω | alloc.r22 ≤ Real.log (1 + params.power * net.g2LT ω)} ≤
    gamma2 params alloc net
  rw [probReal_inter_log_one_add_mul_eq_mul net.prob net.indepFun_g2.symm]
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω _ _ ⟨hht, hlt⟩
  change alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω) at hht
  change alloc.r22 ≤ Real.log (1 + params.power * net.g2LT ω) at hlt
  change 2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
    Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω)
  linarith [hfeas.2]

private lemma method3_branch_le (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    eta1 params alloc net * breveGamma11 params alloc net * breveGamma12 params alloc net ≤
        eta1 params alloc net * gamma1 params alloc net ∧
      eta2 params alloc net * breveGamma21 params alloc net * breveGamma22 params alloc net ≤
        eta2 params alloc net * gamma2 params alloc net := by
  rw [mul_assoc (eta1 params alloc net), mul_assoc (eta2 params alloc net)]
  exact ⟨mul_le_mul_of_nonneg_left
      (breveGamma11_mul_breveGamma12_le_gamma1 params alloc hfeas net)
      (eta1_nonneg params alloc net),
    mul_le_mul_of_nonneg_left
      (breveGamma21_mul_breveGamma22_le_gamma2 params alloc hfeas net)
      (eta2_nonneg params alloc net)⟩

/-- For any feasible allocation, the Method 3 product STP is at most the Method 1 product STP. -/
theorem method3ProductStp_le_method1ProductStp (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method3ProductStp params alloc net ≤ method1ProductStp params alloc net := by
  rcases method3_branch_le params alloc hfeas net with ⟨h1, h2⟩
  change (eta1 params alloc net * breveGamma11 params alloc net * breveGamma12 params alloc net) *
      (eta2 params alloc net * breveGamma21 params alloc net * breveGamma22 params alloc net) ≤
    (eta1 params alloc net * gamma1 params alloc net) *
      (eta2 params alloc net * gamma2 params alloc net)
  exact mul_le_mul h1 h2
    (mul_nonneg (mul_nonneg (eta2_nonneg _ _ _) (breveGamma21_nonneg _ _ _))
      (breveGamma22_nonneg _ _ _))
    (mul_nonneg (eta1_nonneg params alloc net) (gamma1_nonneg params alloc net))

/-- For any feasible allocation, the Method 3 average product STP is at most the Method 1 average
product STP. -/
theorem method3AvgProductStp_le_method1AvgProductStp (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method3AvgProductStp params alloc net ≤ method1AvgProductStp params alloc net := by
  rcases method3_branch_le params alloc hfeas net with ⟨h1, h2⟩
  change (eta1 params alloc net * breveGamma11 params alloc net * breveGamma12 params alloc net +
      eta2 params alloc net * breveGamma21 params alloc net * breveGamma22 params alloc net) / 2 ≤
    (eta1 params alloc net * gamma1 params alloc net +
      eta2 params alloc net * gamma2 params alloc net) / 2
  linarith

/-- For any feasible allocation, cache `C₁`'s success probability under Method 4 is at most `γ̄₁`
under Method 2. -/
theorem method4Cache1Prob_le_barGamma1 (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    net.prob.real (method4Cache1Event params alloc net) ≤ barGamma1 params alloc net := by
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g1LT, net.ae_pos_g1HT] with ω _ _ ⟨hlt, hht⟩
  change alloc.r11 ≤ Real.log (1 + params.power * net.g1LT ω) at hlt
  change alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω /
    (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω)) at hht
  change 2 * params.rate1 ≤ Real.log (1 + params.power * net.g1LT ω) +
    Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω /
      (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω))
  linarith [hfeas.1]

/-- For any feasible allocation, cache `C₂`'s success probability under Method 4 is at most `γ̄₂`
under Method 2. -/
theorem method4Cache2Prob_le_barGamma2 (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    net.prob.real (method4Cache2Event params alloc net) ≤ barGamma2 params alloc net := by
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω _ _ ⟨hht, hlt⟩
  change alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω /
    (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω)) at hht
  change alloc.r22 ≤ Real.log (1 + params.power * net.g2LT ω) at hlt
  change 2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
    Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω /
      (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω))
  linarith [hfeas.2]

/-- For any feasible allocation, the exact joint STP under Method 4 is at most the exact joint STP
under Method 2. -/
theorem method4JointStp_le_method2JointStp (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method4JointStp params alloc net ≤ method2JointStp params alloc net := by
  rw [method4JointStp_eq_mul, ← method4Cache1Prob_eq_mul, ← method4Cache2Prob_eq_mul,
    method2JointStp_eq_mul]
  exact mul_le_mul
    (method4Cache1Prob_le_barGamma1 params alloc hfeas net)
    (method4Cache2Prob_le_barGamma2 params alloc hfeas net)
    measureReal_nonneg (barGamma1_nonneg params alloc net)

/-- For any feasible allocation, the average per-node STP under Method 4 is at most the average
per-node STP under Method 2. -/
theorem method4AvgStp_le_method2AvgStp (params : CodedCachingParams)
    (alloc : ResourceAllocation) (hfeas : IsFeasibleAllocation params alloc)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method4AvgStp params alloc net ≤ method2AvgStp params alloc net := by
  rw [method4AvgStp_eq, ← method4Cache1Prob_eq_mul, ← method4Cache2Prob_eq_mul,
    method2AvgStp_eq]
  linarith [method4Cache1Prob_le_barGamma1 params alloc hfeas net,
    method4Cache2Prob_le_barGamma2 params alloc hfeas net]

/-- Pointwise dominance `γ̄₁ ≤ γ₁` of post-SIC joint decoding over interference-as-noise joint
decoding at cache `C₁`. -/
theorem barGamma1_le_gamma1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    barGamma1 params alloc net ≤ gamma1 params alloc net := by
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g1LT, net.ae_pos_g1HT] with ω _ hg1HT hω
  change 2 * params.rate1 ≤ Real.log (1 + params.power * net.g1LT ω) +
    Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω /
      (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω)) at hω
  change 2 * params.rate1 ≤ Real.log (1 + params.power * net.g1LT ω) +
    Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω)
  have hlog := log_one_add_sinr_le_log_one_add_mul
    (mul_nonneg alloc.alpha_sq_nonneg params.power_pos.le)
    (mul_nonneg alloc.one_sub_alpha_sq_nonneg params.power_pos.le) hg1HT.le
  linarith

/-- Pointwise dominance `γ̄₂ ≤ γ₂` of post-SIC joint decoding over interference-as-noise joint
decoding at cache `C₂`. -/
theorem barGamma2_le_gamma2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    barGamma2 params alloc net ≤ gamma2 params alloc net := by
  refine probReal_mono_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω _ hg2HT hω
  change 2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
    Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω /
      (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω)) at hω
  change 2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
    Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω)
  have hlog := log_one_add_sinr_le_log_one_add_mul
    (mul_nonneg alloc.one_sub_alpha_sq_nonneg params.power_pos.le)
    (mul_nonneg alloc.alpha_sq_nonneg params.power_pos.le) hg2HT.le
  linarith

/-- At the corner rate split `(2R, 0, 0, 2R̃)` (where `R̃₁ = 0`), cache `C₁`'s MRC interference
decoding probability `η₁` equals `1`. -/
theorem eta1_cornerRateSplit_eq_one (params : CodedCachingParams) (alpha : ℝ)
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    eta1 params (cornerRateSplit params alpha h0 h1) net = 1 := by
  refine probReal_eq_one_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g1LT, net.ae_pos_g1HT] with ω hg1LT hg1HT
  change (0 : ℝ) ≤ Real.log (1 + (1 - alpha ^ 2) * params.power * net.g1HT ω /
    (1 + alpha ^ 2 * params.power * net.g1HT ω) + params.power * net.g1LT ω)
  exact log_one_add_sinr_add_linear_nonneg
    (mul_nonneg (sub_nonneg.mpr (by nlinarith)) params.power_pos.le)
    (mul_nonneg (sq_nonneg alpha) params.power_pos.le)
    params.power_pos.le hg1LT.le hg1HT.le

/-- At the corner rate split `(2R, 0, 0, 2R̃)` (where `R₂ = 0`), cache `C₂`'s MRC interference
decoding probability `η₂` equals `1`. -/
theorem eta2_cornerRateSplit_eq_one (params : CodedCachingParams) (alpha : ℝ)
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    eta2 params (cornerRateSplit params alpha h0 h1) net = 1 := by
  refine probReal_eq_one_of_ae net.prob ?_
  filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω hg2LT hg2HT
  change (0 : ℝ) ≤ Real.log (1 + alpha ^ 2 * params.power * net.g2HT ω /
    (1 + (1 - alpha ^ 2) * params.power * net.g2HT ω) + params.power * net.g2LT ω)
  exact log_one_add_sinr_add_linear_nonneg
    (mul_nonneg (sq_nonneg alpha) params.power_pos.le)
    (mul_nonneg (sub_nonneg.mpr (by nlinarith)) params.power_pos.le)
    params.power_pos.le hg2LT.le hg2HT.le

/-- For any resource allocation `alloc`, the Method 2 joint STP at `alloc` is bounded above by the
Method 1 product STP at the corner rate split with the same power parameter `alloc.alpha`. -/
theorem method2JointStp_le_method1ProductStp_cornerRateSplit
    (params : CodedCachingParams) (alloc : ResourceAllocation)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method2JointStp params alloc net ≤
      method1ProductStp params
        (cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one) net := by
  let c := cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one
  have hb1 : barGamma1 params alloc net ≤ gamma1 params c net :=
    (barGamma1_eq_of_alpha_eq params rfl net).symm ▸ barGamma1_le_gamma1 params c net
  have hb2 : barGamma2 params alloc net ≤ gamma2 params c net :=
    (barGamma2_eq_of_alpha_eq params rfl net).symm ▸ barGamma2_le_gamma2 params c net
  rw [method2JointStp_eq_mul]
  change barGamma1 params alloc net * barGamma2 params alloc net ≤
    (eta1 params c net * gamma1 params c net) * (eta2 params c net * gamma2 params c net)
  rw [eta1_cornerRateSplit_eq_one, eta2_cornerRateSplit_eq_one, one_mul, one_mul]
  exact mul_le_mul hb1 hb2 (barGamma2_nonneg params alloc net) (gamma1_nonneg params c net)

/-- For any resource allocation `alloc`, the Method 2 joint STP at `alloc` is bounded above by the
Method 1 exact joint STP at the corner rate split with the same power parameter `alloc.alpha`. -/
theorem method2JointStp_le_method1JointStp_cornerRateSplit
    (params : CodedCachingParams) (alloc : ResourceAllocation)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method2JointStp params alloc net ≤
      method1JointStp params
        (cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one) net :=
  (method2JointStp_le_method1ProductStp_cornerRateSplit params alloc net).trans
    (method1ProductStp_le_method1JointStp params _ net)

/-- For any resource allocation `alloc`, the Method 2 average STP at `alloc` is bounded above by the
Method 1 average product STP at the corner rate split with the same power parameter `alloc.alpha`.
-/
theorem method2AvgStp_le_method1AvgProductStp_cornerRateSplit
    (params : CodedCachingParams) (alloc : ResourceAllocation)
    {Ω : Type*} [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    method2AvgStp params alloc net ≤
      method1AvgProductStp params
        (cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one) net := by
  let c := cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one
  have hb1 : barGamma1 params alloc net ≤ gamma1 params c net :=
    (barGamma1_eq_of_alpha_eq params rfl net).symm ▸ barGamma1_le_gamma1 params c net
  have hb2 : barGamma2 params alloc net ≤ gamma2 params c net :=
    (barGamma2_eq_of_alpha_eq params rfl net).symm ▸ barGamma2_le_gamma2 params c net
  rw [method2AvgStp_eq]
  change (barGamma1 params alloc net + barGamma2 params alloc net) / 2 ≤
    (eta1 params c net * gamma1 params c net + eta2 params c net * gamma2 params c net) / 2
  rw [eta1_cornerRateSplit_eq_one, eta2_cornerRateSplit_eq_one, one_mul, one_mul]
  linarith

/-! ### Optimal STP definitions (`eq:eqoptprob`) and boundedness -/

section

variable (params : CodedCachingParams) {Ω : Type*} [MeasurableSpace Ω]

/-- Optimal exact joint STP under Method 1 over all feasible rate-and-power allocations. -/
def optMethod1JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method1JointStp params alloc net}

/-- Nonemptiness of the feasible Method 1 joint STP value set. -/
theorem optMethod1JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method1JointStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method1JointStp params alloc net)

/-- Upper boundedness of the feasible Method 1 joint STP value set. -/
theorem optMethod1JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method1JointStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method1JointStp_le_one params alloc net

/-- Nonnegativity of `optMethod1JointStp`. -/
theorem optMethod1JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod1JointStp params net :=
  sSup_feasible_nonneg (optMethod1JointStp_bddAbove params net)
    (method1JointStp_nonneg params · net)

/-- Upper bound `optMethod1JointStp ≤ 1`. -/
theorem optMethod1JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod1JointStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method1JointStp_le_one params alloc net

/-- Optimal product STP `(η₁ γ₁) (η₂ γ₂)` under Method 1 over all feasible allocations. -/
def optMethod1ProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method1ProductStp params alloc net}

/-- Nonemptiness of the feasible Method 1 product STP value set. -/
theorem optMethod1ProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method1ProductStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method1ProductStp params alloc net)

/-- Upper boundedness of the feasible Method 1 product STP value set. -/
theorem optMethod1ProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method1ProductStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method1ProductStp_le_one params alloc net

/-- Nonnegativity of `optMethod1ProductStp`. -/
theorem optMethod1ProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod1ProductStp params net :=
  sSup_feasible_nonneg (optMethod1ProductStp_bddAbove params net)
    (method1ProductStp_nonneg params · net)

/-- Upper bound `optMethod1ProductStp ≤ 1`. -/
theorem optMethod1ProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod1ProductStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method1ProductStp_le_one params alloc net

/-- Optimal average product STP `(η₁ γ₁ + η₂ γ₂) / 2` under Method 1 over all feasible
allocations. -/
def optMethod1AvgProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
    v = method1AvgProductStp params alloc net}

/-- Nonemptiness of the feasible Method 1 average product STP value set. -/
theorem optMethod1AvgProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method1AvgProductStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method1AvgProductStp params alloc net)

/-- Upper boundedness of the feasible Method 1 average product STP value set. -/
theorem optMethod1AvgProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method1AvgProductStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method1AvgProductStp_le_one params alloc net

/-- Nonnegativity of `optMethod1AvgProductStp`. -/
theorem optMethod1AvgProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod1AvgProductStp params net :=
  sSup_feasible_nonneg (optMethod1AvgProductStp_bddAbove params net)
    (method1AvgProductStp_nonneg params · net)

/-- Upper bound `optMethod1AvgProductStp ≤ 1`. -/
theorem optMethod1AvgProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod1AvgProductStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method1AvgProductStp_le_one params alloc net

/-- Optimal exact joint STP under Method 2 over all feasible allocations. -/
def optMethod2JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method2JointStp params alloc net}

/-- Nonemptiness of the feasible Method 2 joint STP value set. -/
theorem optMethod2JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method2JointStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method2JointStp params alloc net)

/-- Upper boundedness of the feasible Method 2 joint STP value set. -/
theorem optMethod2JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method2JointStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method2JointStp_le_one params alloc net

/-- Nonnegativity of `optMethod2JointStp`. -/
theorem optMethod2JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod2JointStp params net :=
  sSup_feasible_nonneg (optMethod2JointStp_bddAbove params net)
    (method2JointStp_nonneg params · net)

/-- Upper bound `optMethod2JointStp ≤ 1`. -/
theorem optMethod2JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod2JointStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method2JointStp_le_one params alloc net

/-- Optimal average per-node STP `(γ̄₁ + γ̄₂) / 2` under Method 2 over all feasible
allocations. -/
def optMethod2AvgStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method2AvgStp params alloc net}

/-- Nonemptiness of the feasible Method 2 average STP value set. -/
theorem optMethod2AvgStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method2AvgStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method2AvgStp params alloc net)

/-- Upper boundedness of the feasible Method 2 average STP value set. -/
theorem optMethod2AvgStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method2AvgStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method2AvgStp_le_one params alloc net

/-- Nonnegativity of `optMethod2AvgStp`. -/
theorem optMethod2AvgStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod2AvgStp params net :=
  sSup_feasible_nonneg (optMethod2AvgStp_bddAbove params net)
    (method2AvgStp_nonneg params · net)

/-- Upper bound `optMethod2AvgStp ≤ 1`. -/
theorem optMethod2AvgStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod2AvgStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method2AvgStp_le_one params alloc net

/-- Optimal exact joint STP under Method 3 over all feasible allocations. -/
def optMethod3JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method3JointStp params alloc net}

/-- Nonemptiness of the feasible Method 3 joint STP value set. -/
theorem optMethod3JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method3JointStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method3JointStp params alloc net)

/-- Upper boundedness of the feasible Method 3 joint STP value set. -/
theorem optMethod3JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method3JointStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method3JointStp_le_one params alloc net

/-- Nonnegativity of `optMethod3JointStp`. -/
theorem optMethod3JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod3JointStp params net :=
  sSup_feasible_nonneg (optMethod3JointStp_bddAbove params net)
    (method3JointStp_nonneg params · net)

/-- Upper bound `optMethod3JointStp ≤ 1`. -/
theorem optMethod3JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod3JointStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method3JointStp_le_one params alloc net

/-- Optimal product STP under Method 3 over all feasible allocations. -/
def optMethod3ProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method3ProductStp params alloc net}

/-- Nonemptiness of the feasible Method 3 product STP value set. -/
theorem optMethod3ProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method3ProductStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method3ProductStp params alloc net)

/-- Upper boundedness of the feasible Method 3 product STP value set. -/
theorem optMethod3ProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method3ProductStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method3ProductStp_le_one params alloc net

/-- Nonnegativity of `optMethod3ProductStp`. -/
theorem optMethod3ProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod3ProductStp params net :=
  sSup_feasible_nonneg (optMethod3ProductStp_bddAbove params net)
    (method3ProductStp_nonneg params · net)

/-- Upper bound `optMethod3ProductStp ≤ 1`. -/
theorem optMethod3ProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod3ProductStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method3ProductStp_le_one params alloc net

/-- Optimal average product STP under Method 3 over all feasible allocations. -/
def optMethod3AvgProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
    v = method3AvgProductStp params alloc net}

/-- Nonemptiness of the feasible Method 3 average product STP value set. -/
theorem optMethod3AvgProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method3AvgProductStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method3AvgProductStp params alloc net)

/-- Upper boundedness of the feasible Method 3 average product STP value set. -/
theorem optMethod3AvgProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method3AvgProductStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method3AvgProductStp_le_one params alloc net

/-- Nonnegativity of `optMethod3AvgProductStp`. -/
theorem optMethod3AvgProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod3AvgProductStp params net :=
  sSup_feasible_nonneg (optMethod3AvgProductStp_bddAbove params net)
    (method3AvgProductStp_nonneg params · net)

/-- Upper bound `optMethod3AvgProductStp ≤ 1`. -/
theorem optMethod3AvgProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod3AvgProductStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method3AvgProductStp_le_one params alloc net

/-- Optimal exact joint STP under Method 4 over all feasible allocations. -/
def optMethod4JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method4JointStp params alloc net}

/-- Nonemptiness of the feasible Method 4 joint STP value set. -/
theorem optMethod4JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method4JointStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method4JointStp params alloc net)

/-- Upper boundedness of the feasible Method 4 joint STP value set. -/
theorem optMethod4JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method4JointStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method4JointStp_le_one params alloc net

/-- Nonnegativity of `optMethod4JointStp`. -/
theorem optMethod4JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod4JointStp params net :=
  sSup_feasible_nonneg (optMethod4JointStp_bddAbove params net)
    (method4JointStp_nonneg params · net)

/-- Upper bound `optMethod4JointStp ≤ 1`. -/
theorem optMethod4JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod4JointStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method4JointStp_le_one params alloc net

/-- Optimal average per-node STP `(γ̆₁₁ γ̂₁₂ + γ̂₂₁ γ̆₂₂) / 2` under Method 4 over all feasible
allocations. -/
def optMethod4AvgStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ alloc, IsFeasibleAllocation params alloc ∧ v = method4AvgStp params alloc net}

/-- Nonemptiness of the feasible Method 4 average STP value set. -/
theorem optMethod4AvgStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ alloc, IsFeasibleAllocation params alloc ∧
      v = method4AvgStp params alloc net}.Nonempty :=
  feasible_set_nonempty (fun alloc ↦ method4AvgStp params alloc net)

/-- Upper boundedness of the feasible Method 4 average STP value set. -/
theorem optMethod4AvgStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ a, IsFeasibleAllocation params a ∧ v = method4AvgStp params a net} :=
  feasible_set_bddAbove _ fun alloc ↦ method4AvgStp_le_one params alloc net

/-- Nonnegativity of `optMethod4AvgStp`. -/
theorem optMethod4AvgStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optMethod4AvgStp params net :=
  sSup_feasible_nonneg (optMethod4AvgStp_bddAbove params net)
    (method4AvgStp_nonneg params · net)

/-- Upper bound `optMethod4AvgStp ≤ 1`. -/
theorem optMethod4AvgStp_le_one (net : RayleighFadingNetwork params Ω) :
    optMethod4AvgStp params net ≤ 1 :=
  sSup_feasible_le_one _ fun alloc ↦ method4AvgStp_le_one params alloc net

/-! ### Global dominance of Method 1 over Methods 2, 3, and 4 -/

/-- Global dominance of Method 1 over Method 3 for optimal exact joint STP across all system
parameters. -/
theorem optMethod3JointStp_le_optMethod1JointStp (net : RayleighFadingNetwork params Ω) :
    optMethod3JointStp params net ≤ optMethod1JointStp params net :=
  sSup_feasible_le_of_pointwise (fun alloc ↦ method1JointStp_le_one params alloc net)
    fun alloc hfeas ↦ method3JointStp_le_method1JointStp params alloc hfeas net

/-- Global dominance of Method 1 over Method 3 for optimal product STP across all system
parameters. -/
theorem optMethod3ProductStp_le_optMethod1ProductStp (net : RayleighFadingNetwork params Ω) :
    optMethod3ProductStp params net ≤ optMethod1ProductStp params net :=
  sSup_feasible_le_of_pointwise (fun alloc ↦ method1ProductStp_le_one params alloc net)
    fun alloc hfeas ↦ method3ProductStp_le_method1ProductStp params alloc hfeas net

/-- Global dominance of Method 1 over Method 3 for optimal average product STP across all system
parameters. -/
theorem optMethod3AvgProductStp_le_optMethod1AvgProductStp (net : RayleighFadingNetwork params Ω) :
    optMethod3AvgProductStp params net ≤ optMethod1AvgProductStp params net :=
  sSup_feasible_le_of_pointwise (fun alloc ↦ method1AvgProductStp_le_one params alloc net)
    fun alloc hfeas ↦ method3AvgProductStp_le_method1AvgProductStp params alloc hfeas net

/-- Global dominance of Method 2 over Method 4 for optimal exact joint STP across all system
parameters. -/
theorem optMethod4JointStp_le_optMethod2JointStp (net : RayleighFadingNetwork params Ω) :
    optMethod4JointStp params net ≤ optMethod2JointStp params net :=
  sSup_feasible_le_of_pointwise (fun alloc ↦ method2JointStp_le_one params alloc net)
    fun alloc hfeas ↦ method4JointStp_le_method2JointStp params alloc hfeas net

/-- Global dominance of Method 2 over Method 4 for optimal average per-node STP across all system
parameters. -/
theorem optMethod4AvgStp_le_optMethod2AvgStp (net : RayleighFadingNetwork params Ω) :
    optMethod4AvgStp params net ≤ optMethod2AvgStp params net :=
  sSup_feasible_le_of_pointwise (fun alloc ↦ method2AvgStp_le_one params alloc net)
    fun alloc hfeas ↦ method4AvgStp_le_method2AvgStp params alloc hfeas net

/-- Global dominance of Method 1 product STP over Method 2 exact joint STP across all system
parameters. -/
theorem optMethod2JointStp_le_optMethod1ProductStp (net : RayleighFadingNetwork params Ω) :
    optMethod2JointStp params net ≤ optMethod1ProductStp params net :=
  sSup_feasible_le_of_map (fun alloc ↦ method1ProductStp_le_one params alloc net)
    (fun alloc ↦ cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one)
    (fun alloc _ ↦ isFeasibleAllocation_cornerRateSplit params alloc.alpha
      alloc.alpha_nonneg alloc.alpha_le_one)
    (fun alloc _ ↦ method2JointStp_le_method1ProductStp_cornerRateSplit params alloc net)

/-- Global dominance of Method 1 over Method 2 for optimal exact joint STP across all system
parameters. -/
theorem optMethod2JointStp_le_optMethod1JointStp (net : RayleighFadingNetwork params Ω) :
    optMethod2JointStp params net ≤ optMethod1JointStp params net :=
  sSup_feasible_le_of_map (fun alloc ↦ method1JointStp_le_one params alloc net)
    (fun alloc ↦ cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one)
    (fun alloc _ ↦ isFeasibleAllocation_cornerRateSplit params alloc.alpha
      alloc.alpha_nonneg alloc.alpha_le_one)
    (fun alloc _ ↦ method2JointStp_le_method1JointStp_cornerRateSplit params alloc net)

/-- Global dominance of Method 1 average product STP over Method 2 average per-node STP across
all system parameters. -/
theorem optMethod2AvgStp_le_optMethod1AvgProductStp (net : RayleighFadingNetwork params Ω) :
    optMethod2AvgStp params net ≤ optMethod1AvgProductStp params net :=
  sSup_feasible_le_of_map (fun alloc ↦ method1AvgProductStp_le_one params alloc net)
    (fun alloc ↦ cornerRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one)
    (fun alloc _ ↦ isFeasibleAllocation_cornerRateSplit params alloc.alpha
      alloc.alpha_nonneg alloc.alpha_le_one)
    (fun alloc _ ↦ method2AvgStp_le_method1AvgProductStp_cornerRateSplit params alloc net)

/-- Global dominance of Method 1 over Method 4 for optimal exact joint STP across all system
parameters. -/
theorem optMethod4JointStp_le_optMethod1JointStp (net : RayleighFadingNetwork params Ω) :
    optMethod4JointStp params net ≤ optMethod1JointStp params net :=
  (optMethod4JointStp_le_optMethod2JointStp params net).trans
    (optMethod2JointStp_le_optMethod1JointStp params net)

/-- Global dominance of Method 1 average product STP over Method 4 average per-node STP across
all system parameters. -/
theorem optMethod4AvgStp_le_optMethod1AvgProductStp (net : RayleighFadingNetwork params Ω) :
    optMethod4AvgStp params net ≤ optMethod1AvgProductStp params net :=
  (optMethod4AvgStp_le_optMethod2AvgStp params net).trans
    (optMethod2AvgStp_le_optMethod1AvgProductStp params net)

/-! ### Power-only optimization with equal rate split and uniform power comparison -/

/-- Optimal Method 1 exact joint STP under power-only optimization with equal rate splitting
`(R, R, R̃, R̃)`. -/
def optPowerEqualRateMethod1JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method1JointStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 1 joint STP value set. -/
theorem optPowerEqualRateMethod1JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method1JointStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method1JointStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 1 joint STP value set. -/
theorem optPowerEqualRateMethod1JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method1JointStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method1JointStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod1JointStp`. -/
theorem optPowerEqualRateMethod1JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod1JointStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod1JointStp_bddAbove params net)
    (method1JointStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod1JointStp ≤ 1`. -/
theorem optPowerEqualRateMethod1JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod1JointStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method1JointStp_le_one params · net)

/-- Optimal Method 1 product STP under power-only optimization with equal rate splitting. -/
def optPowerEqualRateMethod1ProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method1ProductStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 1 product STP value set. -/
theorem optPowerEqualRateMethod1ProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method1ProductStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method1ProductStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 1 product STP value set. -/
theorem optPowerEqualRateMethod1ProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method1ProductStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method1ProductStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod1ProductStp`. -/
theorem optPowerEqualRateMethod1ProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod1ProductStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod1ProductStp_bddAbove params net)
    (method1ProductStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod1ProductStp ≤ 1`. -/
theorem optPowerEqualRateMethod1ProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod1ProductStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method1ProductStp_le_one params · net)

/-- Optimal Method 1 average product STP under power-only optimization with equal rate
splitting. -/
def optPowerEqualRateMethod1AvgProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method1AvgProductStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 1 average product STP value set. -/
theorem optPowerEqualRateMethod1AvgProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method1AvgProductStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method1AvgProductStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 1 average product STP value set. -/
theorem optPowerEqualRateMethod1AvgProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method1AvgProductStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method1AvgProductStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod1AvgProductStp`. -/
theorem optPowerEqualRateMethod1AvgProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod1AvgProductStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod1AvgProductStp_bddAbove params net)
    (method1AvgProductStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod1AvgProductStp ≤ 1`. -/
theorem optPowerEqualRateMethod1AvgProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod1AvgProductStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method1AvgProductStp_le_one params · net)

/-- Optimal Method 2 exact joint STP under power-only optimization with equal rate splitting. -/
def optPowerEqualRateMethod2JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method2JointStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 2 joint STP value set. -/
theorem optPowerEqualRateMethod2JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method2JointStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method2JointStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 2 joint STP value set. -/
theorem optPowerEqualRateMethod2JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method2JointStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method2JointStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod2JointStp`. -/
theorem optPowerEqualRateMethod2JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod2JointStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod2JointStp_bddAbove params net)
    (method2JointStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod2JointStp ≤ 1`. -/
theorem optPowerEqualRateMethod2JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod2JointStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method2JointStp_le_one params · net)

/-- Optimal Method 2 average STP under power-only optimization with equal rate splitting. -/
def optPowerEqualRateMethod2AvgStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method2AvgStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 2 average STP value set. -/
theorem optPowerEqualRateMethod2AvgStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method2AvgStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method2AvgStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 2 average STP value set. -/
theorem optPowerEqualRateMethod2AvgStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method2AvgStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method2AvgStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod2AvgStp`. -/
theorem optPowerEqualRateMethod2AvgStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod2AvgStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod2AvgStp_bddAbove params net)
    (method2AvgStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod2AvgStp ≤ 1`. -/
theorem optPowerEqualRateMethod2AvgStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod2AvgStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method2AvgStp_le_one params · net)

/-- Optimal Method 3 exact joint STP under power-only optimization with equal rate splitting. -/
def optPowerEqualRateMethod3JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method3JointStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 3 joint STP value set. -/
theorem optPowerEqualRateMethod3JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method3JointStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method3JointStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 3 joint STP value set. -/
theorem optPowerEqualRateMethod3JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method3JointStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method3JointStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod3JointStp`. -/
theorem optPowerEqualRateMethod3JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod3JointStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod3JointStp_bddAbove params net)
    (method3JointStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod3JointStp ≤ 1`. -/
theorem optPowerEqualRateMethod3JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod3JointStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method3JointStp_le_one params · net)

/-- Optimal Method 3 product STP under power-only optimization with equal rate splitting. -/
def optPowerEqualRateMethod3ProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method3ProductStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 3 product STP value set. -/
theorem optPowerEqualRateMethod3ProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method3ProductStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method3ProductStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 3 product STP value set. -/
theorem optPowerEqualRateMethod3ProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method3ProductStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method3ProductStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod3ProductStp`. -/
theorem optPowerEqualRateMethod3ProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod3ProductStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod3ProductStp_bddAbove params net)
    (method3ProductStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod3ProductStp ≤ 1`. -/
theorem optPowerEqualRateMethod3ProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod3ProductStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method3ProductStp_le_one params · net)

/-- Optimal Method 3 average product STP under power-only optimization with equal rate
splitting. -/
def optPowerEqualRateMethod3AvgProductStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method3AvgProductStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 3 average product STP value set. -/
theorem optPowerEqualRateMethod3AvgProductStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method3AvgProductStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method3AvgProductStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 3 average product STP value set. -/
theorem optPowerEqualRateMethod3AvgProductStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method3AvgProductStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method3AvgProductStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod3AvgProductStp`. -/
theorem optPowerEqualRateMethod3AvgProductStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod3AvgProductStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod3AvgProductStp_bddAbove params net)
    (method3AvgProductStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod3AvgProductStp ≤ 1`. -/
theorem optPowerEqualRateMethod3AvgProductStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod3AvgProductStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method3AvgProductStp_le_one params · net)

/-- Optimal Method 4 exact joint STP under power-only optimization with equal rate splitting. -/
def optPowerEqualRateMethod4JointStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method4JointStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 4 joint STP value set. -/
theorem optPowerEqualRateMethod4JointStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method4JointStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method4JointStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 4 joint STP value set. -/
theorem optPowerEqualRateMethod4JointStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method4JointStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method4JointStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod4JointStp`. -/
theorem optPowerEqualRateMethod4JointStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod4JointStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod4JointStp_bddAbove params net)
    (method4JointStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod4JointStp ≤ 1`. -/
theorem optPowerEqualRateMethod4JointStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod4JointStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method4JointStp_le_one params · net)

/-- Optimal Method 4 average STP under power-only optimization with equal rate splitting. -/
def optPowerEqualRateMethod4AvgStp (net : RayleighFadingNetwork params Ω) : ℝ :=
  sSup {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
    v = method4AvgStp params (equalRateSplit params alpha h0 h1) net}

/-- Nonemptiness of the equal-rate power-optimized Method 4 average STP value set. -/
theorem optPowerEqualRateMethod4AvgStp_nonempty (net : RayleighFadingNetwork params Ω) :
    {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method4AvgStp params (equalRateSplit params alpha h0 h1) net}.Nonempty :=
  equalRate_set_nonempty fun alpha h0 h1 ↦
    method4AvgStp params (equalRateSplit params alpha h0 h1) net

/-- Upper boundedness of the equal-rate power-optimized Method 4 average STP value set. -/
theorem optPowerEqualRateMethod4AvgStp_bddAbove (net : RayleighFadingNetwork params Ω) :
    BddAbove {v | ∃ (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      v = method4AvgStp params (equalRateSplit params alpha h0 h1) net} :=
  equalRate_set_bddAbove _ (method4AvgStp_le_one params · net)

/-- Nonnegativity of `optPowerEqualRateMethod4AvgStp`. -/
theorem optPowerEqualRateMethod4AvgStp_nonneg (net : RayleighFadingNetwork params Ω) :
    0 ≤ optPowerEqualRateMethod4AvgStp params net :=
  sSup_equalRate_nonneg (optPowerEqualRateMethod4AvgStp_bddAbove params net)
    (method4AvgStp_nonneg params · net)

/-- Upper bound `optPowerEqualRateMethod4AvgStp ≤ 1`. -/
theorem optPowerEqualRateMethod4AvgStp_le_one (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod4AvgStp params net ≤ 1 :=
  sSup_equalRate_le_one _ (method4AvgStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 1 optimal joint STP. -/
theorem method1JointStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod1JointStp
    (net : RayleighFadingNetwork params Ω) :
    method1JointStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod1JointStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method1JointStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 1 optimal product STP. -/
theorem method1ProductStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod1ProductStp
    (net : RayleighFadingNetwork params Ω) :
    method1ProductStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod1ProductStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method1ProductStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 1 optimal avg product STP. -/
theorem method1AvgProductStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod1AvgProductStp
    (net : RayleighFadingNetwork params Ω) :
    method1AvgProductStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod1AvgProductStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method1AvgProductStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 2 optimal joint STP. -/
theorem method2JointStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod2JointStp
    (net : RayleighFadingNetwork params Ω) :
    method2JointStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod2JointStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method2JointStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 2 optimal average STP. -/
theorem method2AvgStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod2AvgStp
    (net : RayleighFadingNetwork params Ω) :
    method2AvgStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod2AvgStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method2AvgStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 3 optimal joint STP. -/
theorem method3JointStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod3JointStp
    (net : RayleighFadingNetwork params Ω) :
    method3JointStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod3JointStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method3JointStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 3 optimal product STP. -/
theorem method3ProductStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod3ProductStp
    (net : RayleighFadingNetwork params Ω) :
    method3ProductStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod3ProductStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method3ProductStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 3 optimal avg product STP. -/
theorem method3AvgProductStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod3AvgProductStp
    (net : RayleighFadingNetwork params Ω) :
    method3AvgProductStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod3AvgProductStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method3AvgProductStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 4 optimal joint STP. -/
theorem method4JointStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod4JointStp
    (net : RayleighFadingNetwork params Ω) :
    method4JointStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod4JointStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method4JointStp_le_one params · net)

/-- Uniform power with equal rate split is at most equal-rate Method 4 optimal average STP. -/
theorem method4AvgStp_uniformPowerEqualRateSplit_le_optPowerEqualRateMethod4AvgStp
    (net : RayleighFadingNetwork params Ω) :
    method4AvgStp params (uniformPowerEqualRateSplit params) net ≤
      optPowerEqualRateMethod4AvgStp params net :=
  uniformPowerEqualRate_le_sSup_equalRate _ (method4AvgStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 1 exact joint STP. -/
theorem optPowerEqualRateMethod1JointStp_le_optMethod1JointStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod1JointStp params net ≤ optMethod1JointStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method1JointStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 1 product STP. -/
theorem optPowerEqualRateMethod1ProductStp_le_optMethod1ProductStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod1ProductStp params net ≤ optMethod1ProductStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method1ProductStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 1 avg product STP. -/
theorem optPowerEqualRateMethod1AvgProductStp_le_optMethod1AvgProductStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod1AvgProductStp params net ≤ optMethod1AvgProductStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method1AvgProductStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 2 exact joint STP. -/
theorem optPowerEqualRateMethod2JointStp_le_optMethod2JointStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod2JointStp params net ≤ optMethod2JointStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method2JointStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 2 average STP. -/
theorem optPowerEqualRateMethod2AvgStp_le_optMethod2AvgStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod2AvgStp params net ≤ optMethod2AvgStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method2AvgStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 3 exact joint STP. -/
theorem optPowerEqualRateMethod3JointStp_le_optMethod3JointStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod3JointStp params net ≤ optMethod3JointStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method3JointStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 3 product STP. -/
theorem optPowerEqualRateMethod3ProductStp_le_optMethod3ProductStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod3ProductStp params net ≤ optMethod3ProductStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method3ProductStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 3 avg product STP. -/
theorem optPowerEqualRateMethod3AvgProductStp_le_optMethod3AvgProductStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod3AvgProductStp params net ≤ optMethod3AvgProductStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method3AvgProductStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 4 exact joint STP. -/
theorem optPowerEqualRateMethod4JointStp_le_optMethod4JointStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod4JointStp params net ≤ optMethod4JointStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method4JointStp_le_one params · net)

/-- Equal-rate power optimization is at most joint optimization in Method 4 average STP. -/
theorem optPowerEqualRateMethod4AvgStp_le_optMethod4AvgStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod4AvgStp params net ≤ optMethod4AvgStp params net :=
  sSup_equalRate_le_sSup_feasible _ (method4AvgStp_le_one params · net)

/-- Rate-split invariance of optimal exact joint STP in Method 2: optimizing only over power `α`
with equal rate splitting achieves the same optimum as optimizing over all feasible allocations. -/
theorem optPowerEqualRateMethod2JointStp_eq_optMethod2JointStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod2JointStp params net = optMethod2JointStp params net := by
  refine le_antisymm (optPowerEqualRateMethod2JointStp_le_optMethod2JointStp params net) ?_
  refine csSup_le (optMethod2JointStp_nonempty params net) ?_
  rintro v ⟨alloc, _, rfl⟩
  rw [method2JointStp_eq_of_alpha_eq params (rfl : alloc.alpha =
    (equalRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one).alpha) net]
  exact le_csSup (optPowerEqualRateMethod2JointStp_bddAbove params net)
    ⟨alloc.alpha, alloc.alpha_nonneg, alloc.alpha_le_one, rfl⟩

/-- Rate-split invariance of optimal average STP in Method 2: optimizing only over power `α`
with equal rate splitting achieves the same optimum as optimizing over all feasible allocations. -/
theorem optPowerEqualRateMethod2AvgStp_eq_optMethod2AvgStp
    (net : RayleighFadingNetwork params Ω) :
    optPowerEqualRateMethod2AvgStp params net = optMethod2AvgStp params net := by
  refine le_antisymm (optPowerEqualRateMethod2AvgStp_le_optMethod2AvgStp params net) ?_
  refine csSup_le (optMethod2AvgStp_nonempty params net) ?_
  rintro v ⟨alloc, _, rfl⟩
  rw [method2AvgStp_eq_of_alpha_eq params (rfl : alloc.alpha =
    (equalRateSplit params alloc.alpha alloc.alpha_nonneg alloc.alpha_le_one).alpha) net]
  exact le_csSup (optPowerEqualRateMethod2AvgStp_bddAbove params net)
    ⟨alloc.alpha, alloc.alpha_nonneg, alloc.alpha_le_one, rfl⟩

private lemma uniformPower_alpha_props :
    let u := uniformPowerEqualRateSplit params
    0 < u.alpha ∧ u.alpha < 1 ∧ u.alpha ^ 2 = 1 / 2 := by
  let u := uniformPowerEqualRateSplit params
  have ha_eq : u.alpha = Real.sqrt 2 / 2 := rfl
  refine ⟨by rw [ha_eq]; positivity, ?_, ?_⟩
  · rw [ha_eq, div_lt_one (by norm_num)]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  · rw [ha_eq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma hatGamma12_uniformPowerEqualRateSplit_eq_zero_of_log_two_le
    (hr1 : Real.log 2 ≤ params.rate1) (net : RayleighFadingNetwork params Ω) :
    hatGamma12 params (uniformPowerEqualRateSplit params) net = 0 := by
  let u := uniformPowerEqualRateSplit params
  rcases uniformPower_alpha_props params with ⟨ha0, ha1, hsq⟩
  rw [hatGamma12_eq params u ha0 ha1 net]
  have hcond : -Real.log (1 - u.alpha ^ 2) ≤ u.r12 := by
    have hlog : -Real.log (1 - u.alpha ^ 2) = Real.log 2 := by
      rw [hsq, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    change -Real.log (1 - u.alpha ^ 2) ≤ params.rate1
    linarith
  exact ite_eq_left hcond

private lemma hatGamma21_uniformPowerEqualRateSplit_eq_zero_of_log_two_le
    (hr2 : Real.log 2 ≤ params.rate2) (net : RayleighFadingNetwork params Ω) :
    hatGamma21 params (uniformPowerEqualRateSplit params) net = 0 := by
  let u := uniformPowerEqualRateSplit params
  rcases uniformPower_alpha_props params with ⟨ha0, ha1, hsq⟩
  rw [hatGamma21_eq params u ha0 ha1 net]
  have hcond : -2 * Real.log u.alpha ≤ u.r21 := by
    have hlog : -2 * Real.log u.alpha = Real.log 2 := by
      calc
        -2 * Real.log u.alpha = -Real.log (u.alpha ^ 2) := by rw [Real.log_pow]; ring
        _ = -Real.log ((2 : ℝ)⁻¹) := by rw [hsq]; norm_num
        _ = Real.log 2 := by rw [Real.log_inv, neg_neg]
    change -2 * Real.log u.alpha ≤ params.rate2
    linarith
  exact ite_eq_left hcond

/-- Whenever `log 2 ≤ R`, the non-adaptive baseline combining uniform power (`α = √2 / 2`) and
equal rate splitting achieves zero exact joint STP in Method 4 because cache `C₁`'s high-traffic
SINR saturates below `1` while its required rate is `R ≥ log 2`. -/
theorem method4JointStp_uniformPowerEqualRateSplit_eq_zero_of_log_two_le
    (hr1 : Real.log 2 ≤ params.rate1) (net : RayleighFadingNetwork params Ω) :
    method4JointStp params (uniformPowerEqualRateSplit params) net = 0 := by
  rw [method4JointStp_eq_mul,
    hatGamma12_uniformPowerEqualRateSplit_eq_zero_of_log_two_le params hr1 net,
    mul_zero, zero_mul]

/-- Whenever `log 2 ≤ R` and `log 2 ≤ R̃`, the non-adaptive baseline combining uniform power
(`α = √2 / 2`) and equal rate splitting achieves zero average per-node STP in Method 4. -/
theorem method4AvgStp_uniformPowerEqualRateSplit_eq_zero_of_log_two_le
    (hr1 : Real.log 2 ≤ params.rate1) (hr2 : Real.log 2 ≤ params.rate2)
    (net : RayleighFadingNetwork params Ω) :
    method4AvgStp params (uniformPowerEqualRateSplit params) net = 0 := by
  rw [method4AvgStp_eq,
    hatGamma12_uniformPowerEqualRateSplit_eq_zero_of_log_two_le params hr1 net,
    hatGamma21_uniformPowerEqualRateSplit_eq_zero_of_log_two_le params hr2 net]
  ring

private lemma hatGamma12_cornerRateSplit_half_pos
    (net : RayleighFadingNetwork params Ω) :
    0 < hatGamma12 params (cornerRateSplit params (1 / 2) (by norm_num) (by norm_num)) net := by
  let c := cornerRateSplit params (1 / 2) (by norm_num) (by norm_num)
  rw [hatGamma12_eq params c (by change (0 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 1; norm_num) net]
  have hnot : ¬ (-Real.log (1 - c.alpha ^ 2) ≤ c.r12) := by
    change ¬ (-Real.log (1 - (1 / 2 : ℝ) ^ 2) ≤ 0)
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 2) (by norm_num)]
  rw [ite_eq_right hnot]
  exact Real.exp_pos _

private lemma hatGamma21_cornerRateSplit_half_pos
    (net : RayleighFadingNetwork params Ω) :
    0 < hatGamma21 params (cornerRateSplit params (1 / 2) (by norm_num) (by norm_num)) net := by
  let c := cornerRateSplit params (1 / 2) (by norm_num) (by norm_num)
  rw [hatGamma21_eq params c (by change (0 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 1; norm_num) net]
  have hnot : ¬ (-2 * Real.log c.alpha ≤ c.r21) := by
    change ¬ (-2 * Real.log (1 / 2 : ℝ) ≤ 0)
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
  rw [ite_eq_right hnot]
  exact Real.exp_pos _

/-- For all system parameters `params`, the corner rate split `(2R, 0, 0, 2R̃)` with `α = 1 / 2`
achieves strictly positive exact joint STP in Method 4. -/
theorem method4JointStp_cornerRateSplit_half_pos
    (net : RayleighFadingNetwork params Ω) :
    0 < method4JointStp params
      (cornerRateSplit params (1 / 2) (by norm_num) (by norm_num)) net := by
  rw [method4JointStp_eq_mul, breveGamma11_eq, breveGamma22_eq]
  exact mul_pos
    (mul_pos (Real.exp_pos _) (hatGamma12_cornerRateSplit_half_pos params net))
    (mul_pos (hatGamma21_cornerRateSplit_half_pos params net) (Real.exp_pos _))

/-- For all system parameters `params`, the corner rate split `(2R, 0, 0, 2R̃)` with `α = 1 / 2`
achieves strictly positive average per-node STP in Method 4. -/
theorem method4AvgStp_cornerRateSplit_half_pos
    (net : RayleighFadingNetwork params Ω) :
    0 < method4AvgStp params
      (cornerRateSplit params (1 / 2) (by norm_num) (by norm_num)) net := by
  let c := cornerRateSplit params (1 / 2) (by norm_num) (by norm_num)
  rw [method4AvgStp_eq, breveGamma11_eq, breveGamma22_eq]
  have h1 : 0 < Real.exp (-(params.lambda1 * (Real.exp c.r11 - 1) / params.power)) *
      hatGamma12 params c net :=
    mul_pos (Real.exp_pos _) (hatGamma12_cornerRateSplit_half_pos params net)
  have h2 : 0 < hatGamma21 params c net *
      Real.exp (-(params.lambda2 * (Real.exp c.r22 - 1) / params.power)) :=
    mul_pos (hatGamma21_cornerRateSplit_half_pos params net) (Real.exp_pos _)
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa using Real.log_le_log (by norm_num) h2e

/-- On `paperBenchmark` (`R = R̃ = 1 ≥ log 2`), the non-adaptive uniform-power equal-rate
allocation yields `0` exact joint STP in Method 4, strictly below `optMethod4JointStp`. -/
theorem method4JointStp_uniformPowerEqualRateSplit_lt_optMethod4JointStp
    (net : RayleighFadingNetwork paperBenchmark Ω) :
    method4JointStp paperBenchmark (uniformPowerEqualRateSplit paperBenchmark) net <
      optMethod4JointStp paperBenchmark net := by
  have hr1 : Real.log 2 ≤ paperBenchmark.rate1 := by change Real.log 2 ≤ 1; exact log_two_le_one
  have hzero : method4JointStp paperBenchmark (uniformPowerEqualRateSplit paperBenchmark) net = 0 :=
    method4JointStp_uniformPowerEqualRateSplit_eq_zero_of_log_two_le paperBenchmark hr1 net
  have hpos : 0 < method4JointStp paperBenchmark
      (cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num)) net :=
    method4JointStp_cornerRateSplit_half_pos paperBenchmark net
  have hle_opt : method4JointStp paperBenchmark
      (cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num)) net ≤
      optMethod4JointStp paperBenchmark net :=
    le_csSup (optMethod4JointStp_bddAbove paperBenchmark net)
      ⟨_, isFeasibleAllocation_cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num),
        rfl⟩
  linarith

/-- On `paperBenchmark` (`R = R̃ = 1 ≥ log 2`), the non-adaptive uniform-power equal-rate
allocation yields `0` average per-node STP in Method 4, strictly below `optMethod4AvgStp`. -/
theorem method4AvgStp_uniformPowerEqualRateSplit_lt_optMethod4AvgStp
    (net : RayleighFadingNetwork paperBenchmark Ω) :
    method4AvgStp paperBenchmark (uniformPowerEqualRateSplit paperBenchmark) net <
      optMethod4AvgStp paperBenchmark net := by
  have hr1 : Real.log 2 ≤ paperBenchmark.rate1 := by change Real.log 2 ≤ 1; exact log_two_le_one
  have hr2 : Real.log 2 ≤ paperBenchmark.rate2 := by change Real.log 2 ≤ 1; exact log_two_le_one
  have hzero : method4AvgStp paperBenchmark (uniformPowerEqualRateSplit paperBenchmark) net = 0 :=
    method4AvgStp_uniformPowerEqualRateSplit_eq_zero_of_log_two_le paperBenchmark hr1 hr2 net
  have hpos : 0 < method4AvgStp paperBenchmark
      (cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num)) net :=
    method4AvgStp_cornerRateSplit_half_pos paperBenchmark net
  have hle_opt : method4AvgStp paperBenchmark
      (cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num)) net ≤
      optMethod4AvgStp paperBenchmark net :=
    le_csSup (optMethod4AvgStp_bddAbove paperBenchmark net)
      ⟨_, isFeasibleAllocation_cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num),
        rfl⟩
  linarith

end

end Papers.arxiv_2103_07234

end
