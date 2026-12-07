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
import Papers.arxiv_2103_07234.ExponentialIntegrals
public import Papers.arxiv_2103_07234.DecodingMethods
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source Discrepancies and Explicit Counterexamples

This module formalizes explicit counterexamples on `canonicalRayleighNetwork` (satisfying all
standing and feasibility assumptions of `arXiv:2103.07234v1`) for four mathematical discrepancies
in the compiled source of Behrooz Makki and Mohamed-Slim Alouini, *"Coded-Caching using Adaptive
Transmission"* (`arXiv:2103.07234v1`), under standard Lean axioms:

1. **Joint STP vs. per-node arithmetic average**: The joint successful transmission probability
   `Pr(C₁ succeeds ∩ C₂ succeeds)` across independent links equals `p₁ p₂`, which is strictly
   less than the arithmetic average `(p₁ + p₂) / 2` whenever `p₁, p₂ ∈ (0, 1)`.
2. **Same-node event dependence in Methods 1 and 3**: On a fixed cache link, the MRC interference
   decoding event and the post-SIC data decoding event share the same channel gains
   `(gᵢᴸᵀ, gᵢᴴᵀ)`. By positive association, the exact per-node probability strictly exceeds the
   product approximation when the data-decoding event implies the MRC event almost surely while
   the MRC event has probability strictly less than `1`.
3. **Printed integral formula for `η₁` (Equation `(8)`)**: The printed final expression for `η₁`
   omits the lower limit clamping `max 0 ...`, omits the prefactor `λ₁`, reverses the exponent
   sign from `-λ₁` to `+λ₁`, and swaps `α²` with `1 - α²` in the denominator of the exponent.
4. **Unclamped lower limit for `η₂` (Equation `(9)`) and rate-threshold substitution in `γ₂`
   (Equation `(11)`)**: The printed integral for `η₂` omits `max 0` on the lower integration
   limit (contributing spurious mass over negative values of `P g₂ᴸᵀ`), and the Jensen upper bound
   for `γ₂` uses `θ₁ = eᴿ - 1` rather than `θ₂ = e^{R̃} - 1`.

## Main declarations

* `Papers.arxiv_2103_07234.exists_method4JointStp_lt_method4AvgStp` and
  `Papers.arxiv_2103_07234.exists_method4JointStp_ne_method4AvgStp`: counterexamples showing
  `method4JointStp < method4AvgStp` and `method4JointStp ≠ method4AvgStp` on `paperBenchmark`.
* `Papers.arxiv_2103_07234.exists_eta1_mul_gamma1_lt_method1Cache1Prob` and
  `Papers.arxiv_2103_07234.exists_method1ProductStp_lt_method1JointStp`: counterexamples showing
  `η₁ γ₁ < method1Cache1Prob` and `method1ProductStp < method1JointStp` in Method 1.
* `Papers.arxiv_2103_07234.exists_method3ProductStp_lt_method3JointStp`: counterexample showing
  `method3ProductStp < method3JointStp` on `paperBenchmark` in Method 3.
* `Papers.arxiv_2103_07234.paperPrintedEq8Rhs` and
  `Papers.arxiv_2103_07234.exists_eta1_ne_paperPrintedEq8Rhs`: counterexample showing `η₁`
  differs from the printed integral formula in Equation `(8)`.
* `Papers.arxiv_2103_07234.paperPrintedEq9Rhs`,
  `Papers.arxiv_2103_07234.exists_eta2_ne_paperPrintedEq9Rhs`, and
  `Papers.arxiv_2103_07234.exists_gamma2_gt_eq11_with_theta1`: counterexamples for the unclamped
  lower limit in `η₂` (Equation `(9)`) and the `θ₁` substitution in the Jensen bound for `γ₂`
  (Equation `(11)`).

## Source correspondence

* Section III (`main.tex:543-561, 598-602, 618-625, 638-649`, Eqs. `(5)`, `(7)`, `(12)`, `(13)`,
  `(15)`, `(16)`): `exists_method4JointStp_lt_method4AvgStp`,
  `exists_method4JointStp_ne_method4AvgStp`, `exists_eta1_mul_gamma1_lt_method1Cache1Prob`,
  `exists_method1ProductStp_lt_method1JointStp`, `exists_method3ProductStp_lt_method3JointStp`.
* Section III.A (`main.tex:565-577, 586-588`, Eqs. `(8)`, `(9)`, `(11)`): `paperPrintedEq8Rhs`,
  `exists_eta1_ne_paperPrintedEq8Rhs`, `paperPrintedEq9Rhs`, `exists_eta2_ne_paperPrintedEq9Rhs`,
  `exists_gamma2_gt_eq11_with_theta1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Papers.arxiv_2103_07234

/-! ### Private parameter, probability, and integration helpers -/

private def unitChannelParams (r1 r2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) :
    CodedCachingParams where
  lambda1 := 1
  lambda2 := 1
  power := 1
  rate1 := r1
  rate2 := r2
  lambda1_pos := zero_lt_one
  lambda2_pos := zero_lt_one
  power_pos := zero_lt_one
  rate1_nonneg := hr1
  rate2_nonneg := hr2

private lemma expMeasure_real_Ioc_zero_pos {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    0 < (expMeasure lam).real (Ioc 0 δ) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hdiff : Ioc 0 δ = Ioi 0 \ Ioi δ := by
    ext x
    simp only [mem_Ioc, mem_sdiff, mem_Ioi, not_lt]
  rw [hdiff, measureReal_sdiff (Ioi_subset_Ioi hδ.le) measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_expMeasure hlam 0,
    TauCeti.Probability.measureReal_Ioi_expMeasure hlam δ,
    ite_eq_left le_rfl, ite_eq_left hδ.le, mul_zero, neg_zero, Real.exp_zero]
  have hexp : Real.exp (-(lam * δ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  linarith

private lemma probReal_sinr_add_linear_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {lam P a b r : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob) (hY : HasLaw Y (expMeasure lam) prob) :
    prob.real {ω | r ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)} < 1 := by
  set E : Set Ω := {ω | r ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))
  have her : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hden : 0 < 2 * (a + 1) * P := by positivity
  set δ : ℝ := (Real.exp r - 1) / (2 * (a + 1) * P)
  have hδ : 0 < δ := div_pos her hden
  set A : Set Ω := X ⁻¹' Ioc 0 δ ∩ Y ⁻¹' Ioc 0 δ
  have hAE : A ⊆ Eᶜ := by
    rintro ω ⟨⟨hx0, hxδ⟩, ⟨hy0, hyδ⟩⟩ hω
    have h1by : 1 ≤ 1 + b * P * Y ω := by
      linarith [mul_nonneg (mul_nonneg hb hP.le) hy0.le]
    have hsinr : a * P * Y ω / (1 + b * P * Y ω) ≤ a * P * δ := by
      calc a * P * Y ω / (1 + b * P * Y ω)
          ≤ a * P * Y ω := div_le_self (by positivity) h1by
        _ ≤ a * P * δ := mul_le_mul_of_nonneg_left hyδ (mul_nonneg ha hP.le)
    have hlin : P * X ω ≤ P * δ := mul_le_mul_of_nonneg_left hxδ hP.le
    have hsum : (a + 1) * P * δ = (Real.exp r - 1) / 2 := by
      dsimp [δ]
      field_simp [hP.ne', (by linarith : a + 1 ≠ 0)]
    have harg_lt : 1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω < Real.exp r := by linarith
    have harg_pos : 0 < 1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω := by positivity
    have hlog_lt : Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω) < r := by
      simpa [Real.log_exp] using Real.log_lt_log harg_pos harg_lt
    exact hlog_lt.not_ge hω
  have hA_pos : 0 < prob.real A := by
    have hinter := hXY.measure_inter_preimage_eq_mul (Ioc 0 δ) (Ioc 0 δ)
      measurableSet_Ioc measurableSet_Ioc
    have hprob : prob.real A =
        (expMeasure lam).real (Ioc 0 δ) * (expMeasure lam).real (Ioc 0 δ) := by
      dsimp [A]
      rw [measureReal_def, hinter, ENNReal.toReal_mul,
        ← Measure.map_apply hX_meas measurableSet_Ioc,
        ← Measure.map_apply hY_meas measurableSet_Ioc, hX.map_eq, hY.map_eq]
      rfl
    rw [hprob]
    exact mul_pos (expMeasure_real_Ioc_zero_pos hlam hδ) (expMeasure_real_Ioc_zero_pos hlam hδ)
  have hcompl : prob.real Eᶜ = 1 - prob.real E := by
    rw [measureReal_compl hE, probReal_univ]
  have hmono : prob.real A ≤ prob.real Eᶜ := measureReal_mono hAE
  linarith

private lemma probReal_log_add_log_pos
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {lam P c r : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (hc : 0 < c)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob) (hY : HasLaw Y (expMeasure lam) prob) :
    0 < prob.real {ω | r ≤ Real.log (1 + P * X ω) + Real.log (1 + c * P * Y ω)} := by
  set E : Set Ω := {ω | r ≤ Real.log (1 + P * X ω) + Real.log (1 + c * P * Y ω)}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const
      ((Real.measurable_log.comp (by fun_prop)).add (Real.measurable_log.comp (by fun_prop)))
  set u : ℝ := Real.exp r / P
  have hu : 0 ≤ u := div_nonneg (Real.exp_pos r).le hP.le
  set A : Set Ω := X ⁻¹' Ioi u ∩ Y ⁻¹' Ioi 0
  have hAE : A ⊆ E := by
    rintro ω ⟨hx, hy⟩
    change u < X ω at hx
    change 0 < Y ω at hy
    have hPu : Real.exp r < P * X ω := by
      have : u * P < X ω * P := mul_lt_mul_of_pos_right hx hP
      have huP : u * P = Real.exp r := div_mul_cancel₀ _ hP.ne'
      linarith
    have hlog1 : r < Real.log (1 + P * X ω) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos r) (by linarith)
    have hlog2 : 0 < Real.log (1 + c * P * Y ω) :=
      Real.log_pos (by linarith [mul_pos (mul_pos hc hP) hy])
    change r ≤ Real.log (1 + P * X ω) + Real.log (1 + c * P * Y ω)
    linarith
  have hA_pos : 0 < prob.real A := by
    have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    have hinter := hXY.measure_inter_preimage_eq_mul (Ioi u) (Ioi 0)
      measurableSet_Ioi measurableSet_Ioi
    have hprob : prob.real A =
        (expMeasure lam).real (Ioi u) * (expMeasure lam).real (Ioi 0) := by
      dsimp [A]
      rw [measureReal_def, hinter, ENNReal.toReal_mul,
        ← Measure.map_apply hX_meas measurableSet_Ioi,
        ← Measure.map_apply hY_meas measurableSet_Ioi, hX.map_eq, hY.map_eq]
      rfl
    rw [hprob, TauCeti.Probability.measureReal_Ioi_expMeasure hlam u,
      TauCeti.Probability.measureReal_Ioi_expMeasure hlam 0,
      ite_eq_left hu, ite_eq_left le_rfl]
    positivity
  exact lt_of_lt_of_le hA_pos (measureReal_mono hAE)

/-! ### Discrepancy 1: Joint STP vs. per-node arithmetic average -/

/-- Counterexample on `paperBenchmark` with a corner rate split showing that the exact joint
successful transmission probability under Method 4 is strictly less than the per-node arithmetic
average because both per-node success probabilities lie strictly between `0` and `1`. -/
theorem exists_method4JointStp_lt_method4AvgStp :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      method4JointStp params alloc (canonicalRayleighNetwork params) <
        method4AvgStp params alloc (canonicalRayleighNetwork params) := by
  let params := paperBenchmark
  let alloc := cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num)
  let net := canonicalRayleighNetwork params
  have hfeas : IsFeasibleAllocation params alloc :=
    isFeasibleAllocation_cornerRateSplit paperBenchmark (1 / 2) (by norm_num) (by norm_num)
  have hα_eq : alloc.alpha = 1 / 2 := rfl
  have hr11_eq : alloc.r11 = 2 := by change 2 * (1 : ℝ) = 2; ring
  have hr12_eq : alloc.r12 = 0 := rfl
  have hr21_eq : alloc.r21 = 0 := rfl
  have hr22_eq : alloc.r22 = 2 := by change 2 * (1 : ℝ) = 2; ring
  have hlam1_eq : params.lambda1 = 1 := rfl
  have hlam2_eq : params.lambda2 = 1 / 10 := rfl
  have hpow_eq : params.power = 10 := rfl
  have hα0 : 0 < alloc.alpha := by rw [hα_eq]; norm_num
  have hα1 : alloc.alpha < 1 := by rw [hα_eq]; norm_num
  have hb11_pos : 0 < breveGamma11 params alloc net := by
    rw [breveGamma11_eq]
    exact Real.exp_pos _
  have hb11_lt : breveGamma11 params alloc net < 1 := by
    rw [breveGamma11_eq, hlam1_eq, hr11_eq, hpow_eq, Real.exp_lt_one_iff]
    have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hh12_eq : hatGamma12 params alloc net = 1 := by
    rw [hatGamma12_eq params alloc hα0 hα1 net, hlam1_eq, hr12_eq, hα_eq, hpow_eq]
    have hcond : ¬ (-Real.log (1 - (1 / 2 : ℝ) ^ 2) ≤ 0) := by
      rw [not_le, neg_pos]
      exact Real.log_neg (by norm_num) (by norm_num)
    rw [ite_eq_right hcond]
    simp
  have hh21_eq : hatGamma21 params alloc net = 1 := by
    rw [hatGamma21_eq params alloc hα0 hα1 net, hlam2_eq, hr21_eq, hα_eq, hpow_eq]
    have hcond : ¬ (-2 * Real.log (1 / 2 : ℝ) ≤ 0) := by
      have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    rw [ite_eq_right hcond]
    simp
  have hb22_pos : 0 < breveGamma22 params alloc net := by
    rw [breveGamma22_eq]
    exact Real.exp_pos _
  have hb22_lt : breveGamma22 params alloc net < 1 := by
    rw [breveGamma22_eq, hlam2_eq, hr22_eq, hpow_eq, Real.exp_lt_one_iff]
    have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  set p₁ : ℝ := breveGamma11 params alloc net * hatGamma12 params alloc net
  set p₂ : ℝ := hatGamma21 params alloc net * breveGamma22 params alloc net
  have hp1_pos : 0 < p₁ := by dsimp [p₁]; rw [hh12_eq, mul_one]; exact hb11_pos
  have hp1_lt : p₁ < 1 := by dsimp [p₁]; rw [hh12_eq, mul_one]; exact hb11_lt
  have hp2_pos : 0 < p₂ := by dsimp [p₂]; rw [hh21_eq, one_mul]; exact hb22_pos
  have hp2_lt : p₂ < 1 := by dsimp [p₂]; rw [hh21_eq, one_mul]; exact hb22_lt
  have hgap : 0 < p₁ * (1 - p₂) + p₂ * (1 - p₁) := by nlinarith
  refine ⟨params, alloc, hfeas, hα0, hα1, ?_⟩
  rw [method4JointStp_eq_mul, method4AvgStp_eq]
  change p₁ * p₂ < (p₁ + p₂) / 2
  linarith

/-- Counterexample on `paperBenchmark` with a corner rate split showing that the exact joint
successful transmission probability under Method 4 differs from the per-node arithmetic average. -/
theorem exists_method4JointStp_ne_method4AvgStp :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      method4JointStp params alloc (canonicalRayleighNetwork params) ≠
        method4AvgStp params alloc (canonicalRayleighNetwork params) := by
  obtain ⟨params, alloc, hfeas, h0, h1, hlt⟩ := exists_method4JointStp_lt_method4AvgStp
  exact ⟨params, alloc, hfeas, h0, h1, hlt.ne⟩

/-! ### Discrepancy 2: Non-independence of same-node decoding events in Methods 1 and 3 -/

/-- Counterexample showing that in Method 1, the product `η₁ γ₁` can be strictly less than the
exact single-cache decoding probability `method1Cache1Prob` because the post-SIC packet event can
almost surely imply the MRC interference-decoding event while `η₁ < 1`. -/
theorem exists_eta1_mul_gamma1_lt_method1Cache1Prob :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      eta1 params alloc (canonicalRayleighNetwork params) *
          gamma1 params alloc (canonicalRayleighNetwork params) <
        method1Cache1Prob params alloc (canonicalRayleighNetwork params) := by
  let params := unitChannelParams (Real.log 3 / 2) 1
    (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) zero_le_one
  let alloc : ResourceAllocation := {
    alpha := Real.sqrt 2 / 2
    r11 := 0
    r12 := Real.log 3
    r21 := Real.log (3 / 2)
    r22 := 2 - Real.log (3 / 2)
    alpha_nonneg := by positivity
    alpha_le_one := by
      rw [div_le_one (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    r11_nonneg := le_rfl
    r12_nonneg := Real.log_nonneg (by norm_num)
    r21_nonneg := Real.log_nonneg (by norm_num)
    r22_nonneg := by
      have hlog : Real.log (3 / 2 : ℝ) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
  }
  have hfeas : IsFeasibleAllocation params alloc := by
    rw [isFeasibleAllocation_iff]
    constructor <;> dsimp [params, unitChannelParams, alloc] <;> ring
  have hα0 : 0 < alloc.alpha := by dsimp [alloc]; positivity
  have hα1 : alloc.alpha < 1 := by
    dsimp [alloc]
    rw [div_lt_one (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let net := canonicalRayleighNetwork params
  have hα_sq : alloc.alpha ^ 2 = 1 / 2 := by
    dsimp [alloc]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hae_sub : (method1Cache1Event params alloc net : Set (Fin 4 → ℝ)) =ᵐ[net.prob]
      method1PacketEvent1 params alloc net := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [net.ae_pos_g1LT, net.ae_pos_g1HT] with ω hx hy
    change (ω ∈ method1MrcEvent1 params alloc net ∧ ω ∈ method1PacketEvent1 params alloc net) ↔
      ω ∈ method1PacketEvent1 params alloc net
    rw [and_iff_right_iff_imp]
    intro hpkt
    change 2 * (Real.log 3 / 2) ≤
      Real.log (1 + 1 * net.g1LT ω) + Real.log (1 + alloc.alpha ^ 2 * 1 * net.g1HT ω) at hpkt
    change Real.log (3 / 2) ≤
      Real.log (1 + (1 - alloc.alpha ^ 2) * 1 * net.g1HT ω /
        (1 + alloc.alpha ^ 2 * 1 * net.g1HT ω) + 1 * net.g1LT ω)
    rw [hα_sq] at hpkt ⊢
    set x : ℝ := net.g1LT ω
    set y : ℝ := net.g1HT ω
    have hlog_eq : Real.log (1 + 1 * x) + Real.log (1 + (1 / 2) * 1 * y) =
        Real.log ((1 + x) * (1 + y / 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      ring
    have hmul_ge : 3 ≤ (1 + x) * (1 + y / 2) := by
      have h1 : Real.log 3 ≤ Real.log ((1 + x) * (1 + y / 2)) := by
        linarith [hpkt, hlog_eq]
      exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp h1
    have hden : 0 < 1 + y / 2 := by positivity
    have hnum : 0 ≤ y / 2 + (x - 1 / 2) * (1 + y / 2) := by nlinarith
    have hdiv : 0 ≤ (y / 2 + (x - 1 / 2) * (1 + y / 2)) / (1 + y / 2) :=
      div_nonneg hnum hden.le
    have hid : (y / 2 + (x - 1 / 2) * (1 + y / 2)) / (1 + y / 2) =
        (1 - 1 / 2) * 1 * y / (1 + (1 / 2) * 1 * y) + 1 * x - 1 / 2 := by
      field_simp [hden.ne']
      ring
    have hsinr_ge : (3 / 2 : ℝ) ≤
        1 + (1 - 1 / 2) * 1 * y / (1 + (1 / 2) * 1 * y) + 1 * x := by linarith
    exact Real.log_le_log (by norm_num) hsinr_ge
  have hcache_eq : method1Cache1Prob params alloc net = gamma1 params alloc net :=
    measureReal_congr hae_sub
  have hgamma1_pos : 0 < gamma1 params alloc net := by
    change 0 < net.prob.real {ω | 2 * params.rate1 ≤
      Real.log (1 + params.power * net.g1LT ω) +
        Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω)}
    exact probReal_log_add_log_pos params.lambda1_pos params.power_pos (sq_pos_of_pos hα0)
      net.measurable_g1LT net.measurable_g1HT net.indepFun_g1 net.law_g1LT net.law_g1HT
  have heta1_lt : eta1 params alloc net < 1 := by
    change net.prob.real {ω | alloc.r21 ≤
      Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω /
        (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω) + params.power * net.g1LT ω)} < 1
    exact probReal_sinr_add_linear_lt_one params.lambda1_pos params.power_pos
      alloc.one_sub_alpha_sq_nonneg alloc.alpha_sq_nonneg
      (by dsimp [alloc]; exact Real.log_pos (by norm_num))
      net.measurable_g1LT net.measurable_g1HT net.indepFun_g1 net.law_g1LT net.law_g1HT
  refine ⟨params, alloc, hfeas, hα0, hα1, ?_⟩
  rw [hcache_eq]
  exact mul_lt_of_lt_one_left hgamma1_pos heta1_lt

/-- Counterexample showing that in Method 1, the 4-factor product approximation
`method1ProductStp` can be strictly less than `method1JointStp` due to positive association of
same-node events. -/
theorem exists_method1ProductStp_lt_method1JointStp :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      method1ProductStp params alloc (canonicalRayleighNetwork params) <
        method1JointStp params alloc (canonicalRayleighNetwork params) := by
  obtain ⟨params, alloc, hfeas, hα0, hα1, hlt1⟩ := exists_eta1_mul_gamma1_lt_method1Cache1Prob
  let net := canonicalRayleighNetwork params
  have heta2_pos : 0 < eta2 params alloc net := by
    have hle : net.prob.real {ω | alloc.r12 ≤ Real.log (1 + params.power * net.g2LT ω)} ≤
        eta2 params alloc net := by
      refine ENNReal.toReal_mono (measure_ne_top net.prob _) (measure_mono_ae ?_)
      filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω hx hy
      intro hlt
      change alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω /
        (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω) + params.power * net.g2LT ω)
      have hsinr : 0 ≤ alloc.alpha ^ 2 * params.power * net.g2HT ω /
          (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω) := by
        have h1 := alloc.alpha_sq_nonneg
        have h2 := alloc.one_sub_alpha_sq_nonneg
        have h3 := params.power_pos.le
        positivity
      have harg : 0 < 1 + params.power * net.g2LT ω := by
        have h3 := params.power_pos.le
        positivity
      exact le_trans hlt (Real.log_le_log harg (by linarith))
    have hlt_pos :
        0 < net.prob.real {ω | alloc.r12 ≤ Real.log (1 + params.power * net.g2LT ω)} := by
      rw [probReal_le_log_one_add_mul_expMeasure params.lambda2_pos params.power_pos
        alloc.r12_nonneg net.law_g2LT]
      exact Real.exp_pos _
    exact lt_of_lt_of_le hlt_pos hle
  have hgamma2_pos : 0 < gamma2 params alloc net := by
    change 0 < net.prob.real {ω | 2 * params.rate2 ≤
      Real.log (1 + params.power * net.g2LT ω) +
        Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω)}
    exact probReal_log_add_log_pos params.lambda2_pos params.power_pos
      (sub_pos.mpr (by nlinarith [alloc.alpha_nonneg]))
      net.measurable_g2LT net.measurable_g2HT net.indepFun_g2 net.law_g2LT net.law_g2HT
  have hpos2 : 0 < eta2 params alloc net * gamma2 params alloc net := mul_pos heta2_pos hgamma2_pos
  have hle2 :
      eta2 params alloc net * gamma2 params alloc net ≤ method1Cache2Prob params alloc net :=
    eta2_mul_gamma2_le_method1Cache2Prob params alloc net
  refine ⟨params, alloc, hfeas, hα0, hα1, ?_⟩
  rw [method1JointStp_eq_mul]
  have h1 :
      method1ProductStp params alloc net <
        method1Cache1Prob params alloc net * (eta2 params alloc net * gamma2 params alloc net) :=
    mul_lt_mul_of_pos_right hlt1 hpos2
  have h2 :
      method1Cache1Prob params alloc net * (eta2 params alloc net * gamma2 params alloc net) ≤
        method1Cache1Prob params alloc net * method1Cache2Prob params alloc net :=
    mul_le_mul_of_nonneg_left hle2 (method1Cache1Prob_nonneg params alloc net)
  exact h1.trans_le h2

/-- Counterexample on `paperBenchmark` showing that in Method 3, the 6-factor product
approximation `method3ProductStp` can be strictly less than `method3JointStp` because the LT
sub-packet decoding events can almost surely imply the MRC interference-decoding events while
`η₁ < 1`. -/
theorem exists_method3ProductStp_lt_method3JointStp :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      method3ProductStp params alloc (canonicalRayleighNetwork params) <
        method3JointStp params alloc (canonicalRayleighNetwork params) := by
  let params := paperBenchmark
  let alloc : ResourceAllocation := {
    alpha := Real.sqrt 2 / 2
    r11 := Real.log 2
    r12 := 2 - Real.log 2
    r21 := Real.log 2
    r22 := 2 - Real.log 2
    alpha_nonneg := by positivity
    alpha_le_one := by
      rw [div_le_one (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    r11_nonneg := Real.log_nonneg (by norm_num)
    r12_nonneg := by
      have hlog : Real.log (2 : ℝ) ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    r21_nonneg := Real.log_nonneg (by norm_num)
    r22_nonneg := by
      have hlog : Real.log (2 : ℝ) ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
  }
  have hrate1_eq : params.rate1 = 1 := rfl
  have hrate2_eq : params.rate2 = 1 := rfl
  have hfeas : IsFeasibleAllocation params alloc := by
    rw [isFeasibleAllocation_iff, hrate1_eq, hrate2_eq]
    constructor <;> dsimp [alloc] <;> ring
  have hα0 : 0 < alloc.alpha := by dsimp [alloc]; positivity
  have hα1 : alloc.alpha < 1 := by
    dsimp [alloc]
    rw [div_lt_one (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let net := canonicalRayleighNetwork params
  have hc1_ae : (method3Cache1Event params alloc net : Set (Fin 4 → ℝ)) =ᵐ[net.prob]
      method3LtEvent1 params alloc net ∩ method3HtEvent1 params alloc net := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [net.ae_pos_g1LT, net.ae_pos_g1HT] with ω hx hy
    change (ω ∈ method1MrcEvent1 params alloc net ∧
      (ω ∈ method3LtEvent1 params alloc net ∧ ω ∈ method3HtEvent1 params alloc net)) ↔
      (ω ∈ method3LtEvent1 params alloc net ∧ ω ∈ method3HtEvent1 params alloc net)
    rw [and_iff_right_iff_imp]
    rintro ⟨hlt, _⟩
    change alloc.r11 ≤ Real.log (1 + params.power * net.g1LT ω) at hlt
    change alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω /
      (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω) + params.power * net.g1LT ω)
    have hr_eq : alloc.r21 = alloc.r11 := rfl
    have hsinr : 0 ≤ (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω /
        (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω) := by
      have h1 := alloc.one_sub_alpha_sq_nonneg
      have h2 := alloc.alpha_sq_nonneg
      have h3 := params.power_pos.le
      positivity
    have harg : 0 < 1 + params.power * net.g1LT ω := by
      have h3 := params.power_pos.le
      positivity
    rw [hr_eq]
    exact le_trans hlt (Real.log_le_log harg (by linarith))
  have hc2_ae : (method3Cache2Event params alloc net : Set (Fin 4 → ℝ)) =ᵐ[net.prob]
      method3HtEvent2 params alloc net ∩ method3LtEvent2 params alloc net := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω hx hy
    change (ω ∈ method1MrcEvent2 params alloc net ∧
      (ω ∈ method3HtEvent2 params alloc net ∧ ω ∈ method3LtEvent2 params alloc net)) ↔
      (ω ∈ method3HtEvent2 params alloc net ∧ ω ∈ method3LtEvent2 params alloc net)
    rw [and_iff_right_iff_imp]
    rintro ⟨_, hlt⟩
    change alloc.r22 ≤ Real.log (1 + params.power * net.g2LT ω) at hlt
    change alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω /
      (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω) + params.power * net.g2LT ω)
    have hr_eq : alloc.r12 = alloc.r22 := rfl
    have hsinr : 0 ≤ alloc.alpha ^ 2 * params.power * net.g2HT ω /
        (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω) := by
      have h1 := alloc.one_sub_alpha_sq_nonneg
      have h2 := alloc.alpha_sq_nonneg
      have h3 := params.power_pos.le
      positivity
    have harg : 0 < 1 + params.power * net.g2LT ω := by
      have h3 := params.power_pos.le
      positivity
    rw [hr_eq]
    exact le_trans hlt (Real.log_le_log harg (by linarith))
  have hc1_prob : net.prob.real (method3Cache1Event params alloc net) =
      breveGamma11 params alloc net * breveGamma12 params alloc net := by
    rw [measureReal_congr hc1_ae]
    let S₁ : Set ℝ := {x | alloc.r11 ≤ Real.log (1 + params.power * x)}
    let S₂ : Set ℝ := {y | alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * y)}
    have hS₁ : MeasurableSet S₁ :=
      measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))
    have hS₂ : MeasurableSet S₂ :=
      measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))
    have hinter := net.indepFun_g1.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
    change net.prob.real (net.g1LT ⁻¹' S₁ ∩ net.g1HT ⁻¹' S₂) =
      net.prob.real (net.g1LT ⁻¹' S₁) * net.prob.real (net.g1HT ⁻¹' S₂)
    rw [Measure.real, hinter, ENNReal.toReal_mul]
    rfl
  have hc2_prob : net.prob.real (method3Cache2Event params alloc net) =
      breveGamma21 params alloc net * breveGamma22 params alloc net := by
    rw [measureReal_congr hc2_ae]
    let S₁ : Set ℝ := {y | alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * y)}
    let S₂ : Set ℝ := {x | alloc.r22 ≤ Real.log (1 + params.power * x)}
    have hS₁ : MeasurableSet S₁ :=
      measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))
    have hS₂ : MeasurableSet S₂ :=
      measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))
    have hinter := net.indepFun_g2.symm.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
    change net.prob.real (net.g2HT ⁻¹' S₁ ∩ net.g2LT ⁻¹' S₂) =
      net.prob.real (net.g2HT ⁻¹' S₁) * net.prob.real (net.g2LT ⁻¹' S₂)
    rw [Measure.real, hinter, ENNReal.toReal_mul]
    rfl
  have hb11_pos : 0 < breveGamma11 params alloc net := by
    rw [breveGamma11_eq]; exact Real.exp_pos _
  have hb12_pos : 0 < breveGamma12 params alloc net := by
    rw [breveGamma12_eq params alloc hα0 net]; exact Real.exp_pos _
  have hb21_pos : 0 < breveGamma21 params alloc net := by
    rw [breveGamma21_eq params alloc hα1 net]; exact Real.exp_pos _
  have hb22_pos : 0 < breveGamma22 params alloc net := by
    rw [breveGamma22_eq]; exact Real.exp_pos _
  have heta1_lt : eta1 params alloc net < 1 := by
    change net.prob.real {ω | alloc.r21 ≤
      Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω /
        (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω) + params.power * net.g1LT ω)} < 1
    exact probReal_sinr_add_linear_lt_one params.lambda1_pos params.power_pos
      alloc.one_sub_alpha_sq_nonneg alloc.alpha_sq_nonneg
      (by dsimp [alloc]; exact Real.log_pos (by norm_num))
      net.measurable_g1LT net.measurable_g1HT net.indepFun_g1 net.law_g1LT net.law_g1HT
  have heta_prod_lt : eta1 params alloc net * eta2 params alloc net < 1 := by
    have h1 := eta1_nonneg params alloc net
    have h2 := eta2_nonneg params alloc net
    have h3 := eta2_le_one params alloc net
    nlinarith
  set B : ℝ :=
    (breveGamma11 params alloc net * breveGamma12 params alloc net) *
      (breveGamma21 params alloc net * breveGamma22 params alloc net)
  have hB_pos : 0 < B := mul_pos (mul_pos hb11_pos hb12_pos) (mul_pos hb21_pos hb22_pos)
  refine ⟨params, alloc, hfeas, hα0, hα1, ?_⟩
  rw [method3JointStp_eq_mul, hc1_prob, hc2_prob]
  have hprod_eq : method3ProductStp params alloc net =
      (eta1 params alloc net * eta2 params alloc net) * B := by
    change (eta1 params alloc net * breveGamma11 params alloc net * breveGamma12 params alloc net) *
      (eta2 params alloc net * breveGamma21 params alloc net * breveGamma22 params alloc net) =
      (eta1 params alloc net * eta2 params alloc net) * B
    dsimp [B]
    ring
  rw [hprod_eq]
  exact mul_lt_of_lt_one_left hB_pos heta_prod_lt

/-! ### Discrepancy 3: Printed final integral formula for `η₁` -/

/-- Literal printed right-hand side of the final integral expression for `η₁` in Equation `(8)`
(`main.tex:565-572`) of the source preprint, with unclamped lower limit, missing `λ₁`
prefactor, positive exponent sign `+λ₁`, and swapped weights `α²` and `1 - α²` in the exponent
denominator. -/
@[expose] def paperPrintedEq8Rhs (params : CodedCachingParams) (alloc : ResourceAllocation) : ℝ :=
  Real.exp (-(params.lambda1 * (Real.exp alloc.r21 - 1) / params.power)) +
    ∫ y in ((alloc.alpha ^ 2 * Real.exp alloc.r21 - 1) / (alloc.alpha ^ 2 * params.power))..
        ((Real.exp alloc.r21 - 1) / params.power),
      Real.exp (params.lambda1 * (y + (Real.exp alloc.r21 - 1 - params.power * y) /
        (alloc.alpha ^ 2 * params.power -
          (1 - alloc.alpha ^ 2) * params.power * (Real.exp alloc.r21 - 1 - params.power * y))))

/-- Definitional unfolding of `paperPrintedEq8Rhs`. -/
lemma paperPrintedEq8Rhs_def (params : CodedCachingParams) (alloc : ResourceAllocation) :
    paperPrintedEq8Rhs params alloc =
      Real.exp (-(params.lambda1 * (Real.exp alloc.r21 - 1) / params.power)) +
        ∫ y in ((alloc.alpha ^ 2 * Real.exp alloc.r21 - 1) / (alloc.alpha ^ 2 * params.power))..
            ((Real.exp alloc.r21 - 1) / params.power),
          Real.exp (params.lambda1 * (y + (Real.exp alloc.r21 - 1 - params.power * y) /
            (alloc.alpha ^ 2 * params.power -
              (1 - alloc.alpha ^ 2) * params.power *
                (Real.exp alloc.r21 - 1 - params.power * y)))) :=
  rfl

/-- Counterexample showing that `η₁` differs from `paperPrintedEq8Rhs`: at
`(λ₁, P, α, R̃₁) = (1, 1, 4 / 5, 1)`, the printed formula evaluates strictly above `1` while
`η₁ ≤ 1`. -/
theorem exists_eta1_ne_paperPrintedEq8Rhs :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      eta1 params alloc (canonicalRayleighNetwork params) ≠
        paperPrintedEq8Rhs params alloc := by
  let params := unitChannelParams 1 1 zero_le_one zero_le_one
  let alloc : ResourceAllocation := {
    alpha := 4 / 5
    r11 := 1
    r12 := 1
    r21 := 1
    r22 := 1
    alpha_nonneg := by norm_num
    alpha_le_one := by norm_num
    r11_nonneg := by norm_num
    r12_nonneg := by norm_num
    r21_nonneg := by norm_num
    r22_nonneg := by norm_num
  }
  have hfeas : IsFeasibleAllocation params alloc := by
    rw [isFeasibleAllocation_iff]
    constructor <;> dsimp [params, unitChannelParams, alloc] <;> ring
  have hα0 : 0 < alloc.alpha := by norm_num [alloc]
  have hα1 : alloc.alpha < 1 := by norm_num [alloc]
  let net := canonicalRayleighNetwork params
  set a : ℝ := ((alloc.alpha ^ 2 * Real.exp alloc.r21 - 1) / (alloc.alpha ^ 2 * params.power))
  set b : ℝ := (Real.exp alloc.r21 - 1) / params.power
  have ha_eq : a = Real.exp 1 - 25 / 16 := by
    dsimp [a, params, unitChannelParams, alloc]
    ring
  have hb_eq : b = Real.exp 1 - 1 := by
    dsimp [b, params, unitChannelParams, alloc]
    ring
  have hab : a ≤ b := by linarith [ha_eq, hb_eq]
  let f : ℝ → ℝ := fun y ↦
    Real.exp (params.lambda1 * (y + (Real.exp alloc.r21 - 1 - params.power * y) /
      (alloc.alpha ^ 2 * params.power -
        (1 - alloc.alpha ^ 2) * params.power * (Real.exp alloc.r21 - 1 - params.power * y))))
  have hf_den : ∀ y ∈ uIcc a b,
      7 / 16 ≤ alloc.alpha ^ 2 * params.power -
        (1 - alloc.alpha ^ 2) * params.power * (Real.exp alloc.r21 - 1 - params.power * y) := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    dsimp [params, unitChannelParams, alloc]
    linarith [hy.1, hy.2, ha_eq, hb_eq]
  have hf_cont : ContinuousOn f (uIcc a b) := by
    refine ContinuousOn.rexp (continuousOn_const.mul (continuousOn_id.add ?_))
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    have hden := hf_den y hy
    dsimp [params, unitChannelParams, alloc] at hden ⊢
    linarith
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hf_ge_two : ∀ y ∈ Icc a b, (2 : ℝ) ≤ f y := by
    intro y hy
    set D : ℝ := alloc.alpha ^ 2 * params.power -
      (1 - alloc.alpha ^ 2) * params.power * (Real.exp alloc.r21 - 1 - params.power * y)
    have hD_pos : 0 < D := by
      have hden := hf_den y (uIcc_of_le hab ▸ hy)
      dsimp [D, params, unitChannelParams, alloc] at hden ⊢
      linarith
    have hD_le_one : D ≤ 1 := by
      dsimp [D, params, unitChannelParams, alloc]
      linarith [hy.2, hb_eq]
    have hnum_nonneg : 0 ≤ Real.exp alloc.r21 - 1 - params.power * y := by
      dsimp [params, unitChannelParams, alloc]
      linarith [hy.2, hb_eq]
    have hdiv_ge : Real.exp alloc.r21 - 1 - params.power * y ≤
        (Real.exp alloc.r21 - 1 - params.power * y) / D := by
      rw [le_div_iff₀ hD_pos]
      nlinarith
    have hexp_arg : 1 ≤ params.lambda1 *
        (y + (Real.exp alloc.r21 - 1 - params.power * y) / D) := by
      dsimp [params, unitChannelParams, alloc] at hdiv_ge ⊢
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := hexp1.le
    exact h2e.trans (Real.exp_le_exp.mpr hexp_arg)
  have hint_ge : (9 / 8 : ℝ) ≤ ∫ y in a..b, f y := by
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf_int hf_ge_two
    have hconst : (∫ _y in a..b, (2 : ℝ)) = 9 / 8 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ha_eq, hb_eq]
      ring
    linarith
  have hrhs_gt : 1 < paperPrintedEq8Rhs params alloc := by
    rw [paperPrintedEq8Rhs_def]
    have hfirst : 0 < Real.exp (-(params.lambda1 * (Real.exp alloc.r21 - 1) / params.power)) :=
      Real.exp_pos _
    change 1 < Real.exp (-(params.lambda1 * (Real.exp alloc.r21 - 1) / params.power)) +
      ∫ y in a..b, f y
    linarith
  have heta1_le : eta1 params alloc net ≤ 1 := eta1_le_one params alloc net
  exact ⟨params, alloc, hfeas, hα0, hα1, (heta1_le.trans_lt hrhs_gt).ne⟩

/-! ### Discrepancy 4: Unclamped lower limit for `η₂` and `θ₁` substitution in `γ₂` -/

/-- Literal printed right-hand side of the final integral expression for `η₂` in Equation `(9)`
(`main.tex:574-577`) of the source preprint, omitting `max 0` clamping on the lower integration
limit. -/
@[expose] def paperPrintedEq9Rhs (params : CodedCachingParams) (alloc : ResourceAllocation) : ℝ :=
  Real.exp (-(params.lambda2 * (Real.exp alloc.r12 - 1) / params.power)) +
    ∫ y in (((1 - alloc.alpha ^ 2) * Real.exp alloc.r12 - 1) /
        ((1 - alloc.alpha ^ 2) * params.power))..((Real.exp alloc.r12 - 1) / params.power),
      params.lambda2 * Real.exp (-(params.lambda2 * (y +
        ((Real.exp alloc.r12 - 1) - params.power * y) /
          (alloc.alpha ^ 2 * params.power -
            (1 - alloc.alpha ^ 2) * params.power *
              ((Real.exp alloc.r12 - 1) - params.power * y)))))

/-- Definitional unfolding of `paperPrintedEq9Rhs`. -/
lemma paperPrintedEq9Rhs_def (params : CodedCachingParams) (alloc : ResourceAllocation) :
    paperPrintedEq9Rhs params alloc =
      Real.exp (-(params.lambda2 * (Real.exp alloc.r12 - 1) / params.power)) +
        ∫ y in (((1 - alloc.alpha ^ 2) * Real.exp alloc.r12 - 1) /
            ((1 - alloc.alpha ^ 2) * params.power))..((Real.exp alloc.r12 - 1) / params.power),
          params.lambda2 * Real.exp (-(params.lambda2 * (y +
            ((Real.exp alloc.r12 - 1) - params.power * y) /
              (alloc.alpha ^ 2 * params.power -
                (1 - alloc.alpha ^ 2) * params.power *
                  ((Real.exp alloc.r12 - 1) - params.power * y))))) :=
  rfl

/-- Counterexample showing that `η₂` differs from `paperPrintedEq9Rhs` when the unclamped lower
limit `((1 - α²) e^{R₂} - 1) / ((1 - α²) P)` is negative, because the nonnegative integrand is
strictly positive on a subinterval of `[L_raw, 0]`. -/
theorem exists_eta2_ne_paperPrintedEq9Rhs :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      eta2 params alloc (canonicalRayleighNetwork params) ≠
        paperPrintedEq9Rhs params alloc := by
  let params := unitChannelParams 1 1 zero_le_one zero_le_one
  let alloc : ResourceAllocation := {
    alpha := 4 / 5
    r11 := 3 / 2
    r12 := 1 / 2
    r21 := 1
    r22 := 1
    alpha_nonneg := by norm_num
    alpha_le_one := by norm_num
    r11_nonneg := by norm_num
    r12_nonneg := by norm_num
    r21_nonneg := by norm_num
    r22_nonneg := by norm_num
  }
  have hfeas : IsFeasibleAllocation params alloc := by
    rw [isFeasibleAllocation_iff]
    constructor <;> dsimp [params, unitChannelParams, alloc] <;> ring
  have hα0 : 0 < alloc.alpha := by norm_num [alloc]
  have hα1 : alloc.alpha < 1 := by norm_num [alloc]
  let net := canonicalRayleighNetwork params
  set L_raw : ℝ :=
    ((1 - alloc.alpha ^ 2) * Real.exp alloc.r12 - 1) / ((1 - alloc.alpha ^ 2) * params.power)
  set U : ℝ := (Real.exp alloc.r12 - 1) / params.power
  have hL_eq : L_raw = Real.exp (1 / 2) - 25 / 9 := by
    dsimp [L_raw, params, unitChannelParams, alloc]
    ring
  have hU_eq : U = Real.exp (1 / 2) - 1 := by
    dsimp [U, params, unitChannelParams, alloc]
    ring
  have hexp_half_ge : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hlt3 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hL_lt_half : L_raw < -1 / 2 := by linarith [hL_eq, hexp_half_lt]
  have hL_neg : L_raw < 0 := by linarith
  have hU_nonneg : 0 ≤ U := by linarith [hU_eq, hexp_half_ge]
  let g : ℝ → ℝ := fun y ↦
    params.lambda2 * Real.exp (-(params.lambda2 * (y +
      ((Real.exp alloc.r12 - 1) - params.power * y) /
        (alloc.alpha ^ 2 * params.power -
          (1 - alloc.alpha ^ 2) * params.power *
            ((Real.exp alloc.r12 - 1) - params.power * y)))))
  have hg_meas : Measurable g :=
    measurable_const.mul (Real.measurable_exp.comp (by fun_prop))
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ mul_nonneg params.lambda2_pos.le (Real.exp_nonneg _)
  have hg_bound : ∀ y ∈ Icc L_raw U, ‖g y‖ ≤ Real.exp (16 / 9) := by
    intro y hy
    rw [Real.norm_of_nonneg (hg_nonneg y)]
    dsimp [g, params, unitChannelParams, alloc]
    rw [one_mul, one_mul]
    set D : ℝ := (4 / 5 : ℝ) ^ 2 * 1 - (1 - (4 / 5) ^ 2) * 1 * (Real.exp (1 / 2) - 1 - 1 * y)
    have hD_eq : D = (9 / 25 : ℝ) * (y - L_raw) := by
      dsimp [D]
      rw [hL_eq]
      ring
    have hdiv_nonneg : 0 ≤ (Real.exp (1 / 2) - 1 - 1 * y) / D := by
      rcases eq_or_lt_of_le hy.1 with rfl | hLy
      · have hD0 : D = 0 := by rw [hD_eq, sub_self, mul_zero]
        rw [hD0, div_zero]
      · have hD_pos : 0 < D := by rw [hD_eq]; linarith
        have hnum_nonneg : 0 ≤ Real.exp (1 / 2) - 1 - 1 * y := by
          linarith [hy.2, hU_eq]
        exact div_nonneg hnum_nonneg hD_pos.le
    have hy_ge : -(16 / 9 : ℝ) ≤ y := by linarith [hy.1, hL_eq, hexp_half_ge]
    have hexp_le : -(y + (Real.exp (1 / 2) - 1 - 1 * y) / D) ≤ 16 / 9 := by linarith
    exact Real.exp_le_exp.mpr hexp_le
  have hint_sub : ∀ {u v : ℝ}, L_raw ≤ u → u ≤ v → v ≤ U →
      IntervalIntegrable g volume u v := by
    intro u v hLu huv hvU
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.aestronglyMeasurable
      (Real.exp (16 / 9)) (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
    exact hg_bound y ⟨hLu.trans hy.1.le, hy.2.trans hvU⟩
  have hsplit_all : (∫ y in L_raw..U, g y) =
      (∫ y in L_raw..0, g y) + (∫ y in 0..U, g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub le_rfl hL_neg.le hU_nonneg)
      (hint_sub hL_neg.le hU_nonneg le_rfl)).symm
  have heta2_eq : eta2 params alloc net =
      Real.exp (-(params.lambda2 * (Real.exp alloc.r12 - 1) / params.power)) +
        ∫ y in 0..U, g y := by
    have heta := eta2_eq_integral params alloc hα0 hα1 net
    have hlow_eq :
        ((Real.exp alloc.r12 - 1) - alloc.alpha ^ 2 / (1 - alloc.alpha ^ 2)) / params.power =
          L_raw := by
      dsimp [L_raw, params, unitChannelParams, alloc]
      ring
    rw [hlow_eq, max_eq_left hL_neg.le] at heta
    exact heta
  have hrhs_eq : paperPrintedEq9Rhs params alloc =
      eta2 params alloc net + ∫ y in L_raw..0, g y := by
    rw [paperPrintedEq9Rhs_def]
    change Real.exp (-(params.lambda2 * (Real.exp alloc.r12 - 1) / params.power)) +
      ∫ y in L_raw..U, g y = eta2 params alloc net + ∫ y in L_raw..0, g y
    rw [hsplit_all, heta2_eq]
    ring
  have hsplit_neg : (∫ y in L_raw..0, g y) =
      (∫ y in L_raw..(-1 / 2), g y) + (∫ y in (-1 / 2)..0, g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub le_rfl hL_lt_half.le (by linarith))
      (hint_sub hL_lt_half.le (by norm_num) hU_nonneg)).symm
  have hnonneg_part : 0 ≤ ∫ y in L_raw..(-1 / 2), g y :=
    intervalIntegral.integral_nonneg hL_lt_half.le fun y _ ↦ hg_nonneg y
  have hg_pos_half : ∀ y ∈ Icc (-1 / 2 : ℝ) 0, Real.exp (-15) ≤ g y := by
    intro y hy
    dsimp [g, params, unitChannelParams, alloc]
    rw [one_mul, one_mul]
    set D : ℝ := (4 / 5 : ℝ) ^ 2 * 1 - (1 - (4 / 5) ^ 2) * 1 * (Real.exp (1 / 2) - 1 - 1 * y)
    have hnum_nonneg : 0 ≤ Real.exp (1 / 2) - 1 - 1 * y := by linarith [hy.2, hexp_half_ge]
    have hnum_le : Real.exp (1 / 2) - 1 - 1 * y ≤ 3 / 2 := by linarith [hy.1, hexp_half_lt]
    have hD_ge : (1 / 10 : ℝ) ≤ D := by
      dsimp [D]
      linarith
    have hdiv_le : (Real.exp (1 / 2) - 1 - 1 * y) / D ≤ 15 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hexp_ge : -15 ≤ -(y + (Real.exp (1 / 2) - 1 - 1 * y) / D) := by linarith [hy.2]
    exact Real.exp_le_exp.mpr hexp_ge
  have hpos_part : (1 / 2 : ℝ) * Real.exp (-15) ≤ ∫ y in (-1 / 2)..0, g y := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      intervalIntegrable_const (hint_sub hL_lt_half.le (by norm_num) hU_nonneg) hg_pos_half
    have hconst : (∫ _y in (-1 / 2 : ℝ)..0, Real.exp (-15)) = (1 / 2 : ℝ) * Real.exp (-15) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hint_neg_pos : 0 < ∫ y in L_raw..0, g y := by
    have hexp15 : 0 < Real.exp (-15 : ℝ) := Real.exp_pos _
    linarith
  refine ⟨params, alloc, hfeas, hα0, hα1, ?_⟩
  linarith

/-- Counterexample showing that substituting `θ₁ = e^{R} - 1` in place of `θ₂ = e^{R̃} - 1`
in the Jensen upper bound for `γ₂` (Equation `(11)`, `main.tex:586-588`) yields a value
strictly smaller than `γ₂` (for instance, at `(λ₂, P, α, R, R̃) = (1, 1, 1 / 2, 2, 0)`, where
`γ₂ = 1` while the `θ₁` expression is `< 1`). -/
theorem exists_gamma2_gt_eq11_with_theta1 :
    ∃ (params : CodedCachingParams) (alloc : ResourceAllocation),
      IsFeasibleAllocation params alloc ∧ 0 < alloc.alpha ∧ alloc.alpha < 1 ∧
      let theta1 : ℝ := Real.exp params.rate1 - 1
      Real.exp (-2 * params.lambda2 * theta1 / params.power) +
        ((alloc.alpha ^ 2 - 1) *
          Real.exp (-2 * params.lambda2 * theta1 / (params.power * (1 - alloc.alpha ^ 2))) /
          alloc.alpha ^ 2) *
          (1 - Real.exp (-2 * params.lambda2 * alloc.alpha ^ 2 * theta1 /
            (params.power * (alloc.alpha ^ 2 - 1)))) <
        gamma2 params alloc (canonicalRayleighNetwork params) := by
  let params := unitChannelParams 2 0 (by norm_num) le_rfl
  let alloc := equalRateSplit params (1 / 2) (by norm_num) (by norm_num)
  let net := canonicalRayleighNetwork params
  have hfeas : IsFeasibleAllocation params alloc :=
    isFeasibleAllocation_equalRateSplit params (1 / 2) (by norm_num) (by norm_num)
  have hα_eq : alloc.alpha = 1 / 2 := rfl
  have hlam2_eq : params.lambda2 = 1 := rfl
  have hpow_eq : params.power = 1 := rfl
  have hrate1_eq : params.rate1 = 2 := rfl
  have hrate2_eq : params.rate2 = 0 := rfl
  have hα0 : 0 < alloc.alpha := by rw [hα_eq]; norm_num
  have hα1 : alloc.alpha < 1 := by rw [hα_eq]; norm_num
  have hgamma2_eq : gamma2 params alloc net = 1 := by
    have hae : (method1PacketEvent2 params alloc net : Set (Fin 4 → ℝ)) =ᵐ[net.prob] Set.univ := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [net.ae_pos_g2LT, net.ae_pos_g2HT] with ω hx hy
      change (2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
        Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω)) ↔ True
      rw [iff_true, hrate2_eq, hpow_eq, hα_eq, mul_zero]
      have h1 : 0 ≤ Real.log (1 + 1 * net.g2LT ω) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (1 + (1 - (1 / 2 : ℝ) ^ 2) * 1 * net.g2HT ω) :=
        Real.log_nonneg (by linarith)
      linarith
    change net.prob.real (method1PacketEvent2 params alloc net) = 1
    rw [measureReal_congr hae, probReal_univ]
  refine ⟨params, alloc, hfeas, hα0, hα1, ?_⟩
  rw [hgamma2_eq, hlam2_eq, hpow_eq, hrate1_eq, hα_eq]
  dsimp only
  set theta1 : ℝ := Real.exp 2 - 1
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have htheta1 : 3 < theta1 := by
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp (1 : ℝ) * Real.exp 1 = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    dsimp [theta1]
    linarith
  have hexp_neg2 : Real.exp (-2 * theta1) < 1 / 64 := by
    have hexp6 : (64 : ℝ) < Real.exp (2 * theta1) := by
      have hlt : (6 : ℝ) < 2 * theta1 := by linarith
      have hpow : (64 : ℝ) < Real.exp 6 := by
        have h6 : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h6]
        calc (64 : ℝ) = 2 ^ 6 := by norm_num
          _ < Real.exp 1 ^ 6 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      exact hpow.trans (Real.exp_lt_exp.mpr hlt)
    rw [show (-2 * theta1 : ℝ) = -(2 * theta1) by ring, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hterm2_lt :
      (((1 / 2 : ℝ) ^ 2 - 1) *
        Real.exp (-2 * 1 * theta1 / (1 * (1 - (1 / 2) ^ 2))) / (1 / 2) ^ 2) *
        (1 - Real.exp (-2 * 1 * (1 / 2) ^ 2 * theta1 / (1 * ((1 / 2) ^ 2 - 1)))) <
      3 * Real.exp (-2 * theta1) := by
    have hcoeff :
        (((1 / 2 : ℝ) ^ 2 - 1) *
          Real.exp (-2 * 1 * theta1 / (1 * (1 - (1 / 2) ^ 2))) / (1 / 2) ^ 2) *
          (1 - Real.exp (-2 * 1 * (1 / 2) ^ 2 * theta1 / (1 * ((1 / 2) ^ 2 - 1)))) =
        3 * Real.exp (-8 / 3 * theta1) * (Real.exp (2 / 3 * theta1) - 1) := by
      have ha1 : -2 * 1 * theta1 / (1 * (1 - (1 / 2 : ℝ) ^ 2)) = -8 / 3 * theta1 := by ring
      have ha2 : -2 * 1 * (1 / 2 : ℝ) ^ 2 * theta1 / (1 * ((1 / 2) ^ 2 - 1)) =
          2 / 3 * theta1 := by ring
      rw [ha1, ha2]
      ring
    have hmul :
        3 * Real.exp (-8 / 3 * theta1) * (Real.exp (2 / 3 * theta1) - 1) <
        3 * Real.exp (-8 / 3 * theta1) * Real.exp (2 / 3 * theta1) := by
      have hpos : 0 < 3 * Real.exp (-8 / 3 * theta1) := by positivity
      exact mul_lt_mul_of_pos_left (sub_one_lt _) hpos
    have hexp_simp :
        3 * Real.exp (-8 / 3 * theta1) * Real.exp (2 / 3 * theta1) =
        3 * Real.exp (-2 * theta1) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith
  have harg1 : -2 * 1 * theta1 / 1 = -2 * theta1 := by ring
  rw [harg1]
  linarith

end Papers.arxiv_2103_07234

end
