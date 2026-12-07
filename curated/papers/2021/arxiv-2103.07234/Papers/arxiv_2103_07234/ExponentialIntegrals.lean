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

public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Hypoexponential.Cdf
import TauCeti.Probability.Distributions.Hypoexponential.Operations
import TauCeti.Probability.Cdf
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exponential, SINR, and Linear-Combination Tail Lemmas

This module proves elementary logarithmic concavity and exponential-tail identities used in the
outage and successful-transmission probability analysis of adaptive coded-caching schemes.

## Main declarations

* `Papers.arxiv_2103_07234.log_one_add_add_log_one_add_le` — two-point Jensen inequality for
  `x ↦ log (1 + x)` on `[0, ∞)`.
* `Papers.arxiv_2103_07234.probReal_le_log_one_add_mul_expMeasure` — upper tail probability of
  `log (1 + c * X)` for an exponential variable `X`.
* `Papers.arxiv_2103_07234.probReal_le_log_one_add_sinr_expMeasure` — upper tail probability of
  `log (1 + a * X / (1 + b * X))` for an exponential variable `X`.
* `Papers.arxiv_2103_07234.probReal_le_add_mul_expMeasure` — upper tail probability of
  `X + c * Y` for independent identically distributed exponential variables with `c ≠ 1`.
* `Papers.arxiv_2103_07234.probReal_le_add_self_expMeasure` — upper tail probability of
  `X + Y` for independent identically distributed exponential variables.
* `Papers.arxiv_2103_07234.probReal_le_linear_add_sinr_expMeasure` — integral representation for
  the upper tail probability of `P * X + a * P * Y / (1 + b * P * Y)` for independent identically
  distributed exponential variables `X` and `Y`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Finset Nat

namespace Papers.arxiv_2103_07234

/-! ### Logarithmic concavity helper -/

/-- Two-point Jensen inequality for `x ↦ Real.log (1 + x)` on `[0, ∞)`:
`log (1 + x) + log (1 + y) ≤ 2 * log (1 + (x + y) / 2)`. -/
theorem log_one_add_add_log_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + x) + Real.log (1 + y) ≤ 2 * Real.log (1 + (x + y) / 2) := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hxy : (1 + x) * (1 + y) ≤ (1 + (x + y) / 2) ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have hpow : 2 * Real.log (1 + (x + y) / 2) = Real.log ((1 + (x + y) / 2) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  rw [← Real.log_mul hx1.ne' hy1.ne', hpow]
  exact Real.log_le_log (mul_pos hx1 hy1) hxy

/-! ### Single-variable exponential and SINR tails -/

/-- Under `expMeasure lam`, a measurable set agreeing with `Ici u` (`0 ≤ u`) on `(0, ∞)` has
real measure `exp (-(lam * u))`. -/
private lemma expMeasure_real_eq_exp_of_Ioi {lam u : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u)
    {S : Set ℝ} (hiff : ∀ x, 0 < x → (x ∈ S ↔ u ≤ x)) :
    (expMeasure lam).real S = Real.exp (-(lam * u)) := by
  have h1 : S =ᵐ[expMeasure lam] Ici u := by
    rw [Filter.eventuallyEqSet_iff]
    exact (TauCeti.Probability.ae_pos_expMeasure lam).mono hiff
  have hae : S =ᵐ[expMeasure lam] Ioi u := h1.trans Ioi_ae_eq_Ici.symm
  rw [measureReal_congr hae, TauCeti.Probability.measureReal_Ioi_expMeasure hlam u, ite_eq_left hu]

/-- Under `expMeasure lam`, a measurable set disjoint from `(0, ∞)` has real measure `0`. -/
private lemma expMeasure_real_eq_zero_of_Ioi {lam : ℝ} (hlam : 0 < lam) {S : Set ℝ}
    (hempty : ∀ x, 0 < x → x ∉ S) :
    (expMeasure lam).real S = 0 := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  exact (TauCeti.Probability.ae_pos_expMeasure lam).mono hempty

/-- Upper tail probability of `Real.log (1 + c * X)` when `X` follows `expMeasure lam` with
`0 < lam`, `0 < c`, and `0 ≤ r`. -/
theorem probReal_le_log_one_add_mul_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {X : Ω → ℝ} {lam c r : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hr : 0 ≤ r)
    (hX : HasLaw X (expMeasure lam) prob) :
    prob.real {ω | r ≤ Real.log (1 + c * X ω)} =
      Real.exp (-(lam * (Real.exp r - 1) / c)) := by
  set S : Set ℝ := {x | r ≤ Real.log (1 + c * x)}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))
  rw [hX.measureReal_eq hS]
  set u : ℝ := (Real.exp r - 1) / c
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hr)) hc.le
  have hiff : ∀ x, 0 < x → (x ∈ S ↔ u ≤ x) := by
    intro x hx
    have h1cx : 0 < 1 + c * x := by positivity
    simp only [S, mem_ofPred_eq, Real.le_log_iff_exp_le h1cx, u, div_le_iff₀' hc]
    constructor <;> intro h <;> linarith
  rw [expMeasure_real_eq_exp_of_Ioi hlam hu hiff]
  congr 1
  ring

/-- Upper tail probability of `Real.log (1 + a * X / (1 + b * X))` when `X` follows
`expMeasure lam` with `0 < lam`, `0 < a`, `0 < b`, and `0 ≤ r`. -/
theorem probReal_le_log_one_add_sinr_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {X : Ω → ℝ} {lam a b r : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hX : HasLaw X (expMeasure lam) prob) :
    prob.real {ω | r ≤ Real.log (1 + a * X ω / (1 + b * X ω))} =
      if -Real.log (b / (a + b)) ≤ r then 0
      else Real.exp (-(lam * (Real.exp r - 1) / (a - b * (Real.exp r - 1)))) := by
  set S : Set ℝ := {x | r ≤ Real.log (1 + a * x / (1 + b * x))}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))
  rw [hX.measureReal_eq hS]
  have hbab : 0 < b / (a + b) := by positivity
  have hexp_thresh : Real.exp (-Real.log (b / (a + b))) = (a + b) / b := by
    rw [Real.exp_neg, Real.exp_log hbab, inv_div]
  have hthresh_iff : -Real.log (b / (a + b)) ≤ r ↔ a - b * (Real.exp r - 1) ≤ 0 := by
    rw [← Real.exp_le_exp, hexp_thresh, div_le_iff₀ hb]
    constructor <;> intro h <;> linarith
  by_cases hcond : -Real.log (b / (a + b)) ≤ r
  · rw [ite_eq_left hcond]
    have hden_nonpos : a - b * (Real.exp r - 1) ≤ 0 := hthresh_iff.mp hcond
    have her_gt : 0 < Real.exp r - 1 := by
      have h1 : 1 < (a + b) / b := (one_lt_div hb).mpr (by linarith)
      have h2 : (a + b) / b ≤ Real.exp r := by
        rw [← hexp_thresh]
        exact Real.exp_le_exp.mpr hcond
      linarith
    refine expMeasure_real_eq_zero_of_Ioi hlam fun x hx hxS => ?_
    have h1bx : 0 < 1 + b * x := by positivity
    have harg : 0 < 1 + a * x / (1 + b * x) := by positivity
    have h1 : Real.exp r ≤ 1 + a * x / (1 + b * x) :=
      (Real.le_log_iff_exp_le harg).mp hxS
    have h2 : (Real.exp r - 1) * (1 + b * x) ≤ a * x :=
      (le_div_iff₀ h1bx).mp (by linarith)
    have h3 : Real.exp r - 1 ≤ (a - b * (Real.exp r - 1)) * x := by linarith
    have h4 : (a - b * (Real.exp r - 1)) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hden_nonpos hx.le
    linarith
  · rw [ite_eq_right hcond]
    have hden_pos : 0 < a - b * (Real.exp r - 1) :=
      lt_of_not_ge (hthresh_iff.not.mp hcond)
    set u : ℝ := (Real.exp r - 1) / (a - b * (Real.exp r - 1))
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hr)) hden_pos.le
    have hiff : ∀ x, 0 < x → (x ∈ S ↔ u ≤ x) := by
      intro x hx
      have h1bx : 0 < 1 + b * x := by positivity
      have harg : 0 < 1 + a * x / (1 + b * x) := by positivity
      simp only [S, mem_ofPred_eq, Real.le_log_iff_exp_le harg, u, div_le_iff₀' hden_pos]
      rw [← sub_le_iff_le_add', le_div_iff₀ h1bx]
      constructor <;> intro h <;> linarith
    rw [expMeasure_real_eq_exp_of_Ioi hlam hu hiff]
    congr 1
    ring

/-! ### Linear combinations of two independent exponentials -/

/-- Upper tail probability `prob.real {ω | u ≤ Z₀ ω + Z₁ ω}` for independent exponential variables
`Z₀ ~ expMeasure r₀` and `Z₁ ~ expMeasure r₁` with positive rates, expressed via the
hypoexponential cdf on `Unit ⊕ Unit`. -/
private lemma probReal_le_add_eq_one_sub_cdf_hypoexponential
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {Z₀ Z₁ : Ω → ℝ} {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hZ : IndepFun Z₀ Z₁ prob)
    (hZ₀ : HasLaw Z₀ (expMeasure r₀) prob)
    (hZ₁ : HasLaw Z₁ (expMeasure r₁) prob)
    (u : ℝ) :
    prob.real {ω | u ≤ Z₀ ω + Z₁ ω} =
      1 - cdf (TauCeti.Probability.hypoexponentialMeasure
        (Sum.elim (fun _ : Unit => r₀) (fun _ : Unit => r₁))) u := by
  let _ : IsProbabilityMeasure (expMeasure r₀) := isProbabilityMeasure_expMeasure hr₀
  let _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  let r : Unit ⊕ Unit → ℝ := Sum.elim (fun _ : Unit => r₀) (fun _ : Unit => r₁)
  have hr : ∀ i, 0 < r i := by
    rintro (⟨⟩ | ⟨⟩) <;> assumption
  have hlaw_sum : HasLaw (fun ω => Z₀ ω + Z₁ ω)
      (TauCeti.Probability.hypoexponentialMeasure r) prob := by
    have hadd := hZ.hasLaw_add hZ₀ hZ₁
    rw [← TauCeti.Probability.hypoexponentialMeasure_of_unique (fun _ : Unit => r₀),
      ← TauCeti.Probability.hypoexponentialMeasure_of_unique (fun _ : Unit => r₁),
      TauCeti.Probability.hypoexponentialMeasure_conv_hypoexponentialMeasure] at hadd
    exact hadd
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypoexponentialMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
  have hcont : Continuous (cdf (TauCeti.Probability.hypoexponentialMeasure r)) :=
    TauCeti.Probability.continuous_cdf_hypoexponentialMeasure hr
  have _ : NullSingletonClass (TauCeti.Probability.hypoexponentialMeasure r) :=
    ⟨fun x => (Measure.continuousAt_cdf_iff _ x).1 hcont.continuousAt⟩
  have h_ici : (TauCeti.Probability.hypoexponentialMeasure r).real {x | u ≤ x} =
      (TauCeti.Probability.hypoexponentialMeasure r).real (Ici u) := rfl
  rw [hlaw_sum.measureReal_eq measurableSet_Ici, h_ici,
    measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Upper tail probability of `X + c * Y` for independent exponential variables `X, Y` of common
positive rate `lam` when `0 < c`, `c ≠ 1`, and `0 ≤ u`. -/
theorem probReal_le_add_mul_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {X Y : Ω → ℝ} {lam c u : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hc1 : c ≠ 1) (hu : 0 ≤ u)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob)
    (hY : HasLaw Y (expMeasure lam) prob) :
    prob.real {ω | u ≤ X ω + c * Y ω} =
      Real.exp (-(lam * u)) +
        (c * Real.exp (-(lam * u / c)) / (c - 1)) *
          (1 - Real.exp (-(lam * (c - 1) * u / c))) := by
  classical
  have hcY : HasLaw (fun ω => c * Y ω) (expMeasure (lam / c)) prob := by
    have hmap := (hasLaw_map (X := fun y : ℝ => c * y) (by fun_prop)).comp hY
    rw [TauCeti.Probability.expMeasure_map_const_mul hc] at hmap
    exact hmap
  have hXYc : IndepFun X (fun ω => c * Y ω) prob :=
    hXY.comp measurable_id (measurable_const.mul measurable_id)
  let r : Unit ⊕ Unit → ℝ := Sum.elim (fun _ : Unit => lam) (fun _ : Unit => lam / c)
  have hr : ∀ i, 0 < r i := by
    rintro (⟨⟩ | ⟨⟩)
    · exact hlam
    · exact div_pos hlam hc
  have hinj : Function.Injective r := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
    · rfl
    · simp only [r, Sum.elim_inl, Sum.elim_inr] at h
      have hc_eq : c = 1 := by
        rw [eq_div_iff hc.ne'] at h
        nlinarith
      exact absurd hc_eq hc1
    · simp only [r, Sum.elim_inr, Sum.elim_inl] at h
      have hc_eq : c = 1 := by
        rw [div_eq_iff hc.ne'] at h
        nlinarith
      exact absurd hc_eq hc1
    · rfl
  rw [probReal_le_add_eq_one_sub_cdf_hypoexponential hlam (div_pos hlam hc) hXYc hX hcY u,
    TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hr hinj hu, sub_sub_cancel]
  have herase_l : Finset.univ.erase (Sum.inl () : Unit ⊕ Unit) = {Sum.inr ()} := by
    ext x
    rcases x with ⟨⟩ | ⟨⟩ <;> simp
  have herase_r : Finset.univ.erase (Sum.inr () : Unit ⊕ Unit) = {Sum.inl ()} := by
    ext x
    rcases x with ⟨⟩ | ⟨⟩ <;> simp
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    herase_l, herase_r, Finset.prod_singleton, r, Sum.elim_inl, Sum.elim_inr]
  have hexp_mul : Real.exp (-(lam * u / c)) * Real.exp (-(lam * (c - 1) * u / c)) =
      Real.exp (-(lam * u)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hc.ne']
    ring
  have harg : -(lam / c * u) = -(lam * u / c) := by ring
  rw [harg]
  have hc_sub : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hden1 : lam / c - lam ≠ 0 := by
    intro h
    have h' : lam = lam * c := by
      have := sub_eq_zero.mp h
      rw [div_eq_iff hc.ne'] at this
      linarith
    exact hc1 (by nlinarith)
  have hden2 : lam - lam / c ≠ 0 := by
    intro h
    have h' : lam = lam / c := sub_eq_zero.mp h
    rw [eq_div_iff hc.ne'] at h'
    exact hc1 (by nlinarith)
  calc
    Real.exp (-(lam * u)) * ((lam / c) / (lam / c - lam)) +
        Real.exp (-(lam * u / c)) * (lam / (lam - lam / c))
        = Real.exp (-(lam * u)) +
            (c * Real.exp (-(lam * u / c)) / (c - 1) -
              c / (c - 1) * Real.exp (-(lam * u))) := by
          field_simp [hc.ne', hc_sub, hden1, hden2]
          ring
    _ = Real.exp (-(lam * u)) +
          (c * Real.exp (-(lam * u / c)) / (c - 1)) *
            (1 - Real.exp (-(lam * (c - 1) * u / c))) := by
          rw [mul_sub, mul_one, ← hexp_mul]
          ring

/-- Upper tail probability of `X + Y` for independent exponential variables `X, Y` of common
positive rate `lam` when `0 ≤ u`. -/
theorem probReal_le_add_self_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {X Y : Ω → ℝ} {lam u : ℝ}
    (hlam : 0 < lam) (hu : 0 ≤ u)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob)
    (hY : HasLaw Y (expMeasure lam) prob) :
    prob.real {ω | u ≤ X ω + Y ω} =
      Real.exp (-(lam * u)) * (1 + lam * u) := by
  classical
  let r : Unit ⊕ Unit → ℝ := Sum.elim (fun _ : Unit => lam) (fun _ : Unit => lam)
  have hr : ∀ i, 0 < r i := by
    rintro (⟨⟩ | ⟨⟩) <;> exact hlam
  rw [probReal_le_add_eq_one_sub_cdf_hypoexponential hlam hlam hXY hX hY u,
    TauCeti.Probability.cdf_hypoexponentialMeasure_eq hr hu, sub_sub_cancel]
  have himg : Finset.univ.image r = {lam} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨⟩ | ⟨⟩), rfl⟩ <;> rfl
    · rintro rfl
      exact ⟨Sum.inl (), rfl⟩
  have hcard : #{i : Unit ⊕ Unit | r i = lam} = 2 := by
    have hfilt : (Finset.univ.filter fun i : Unit ⊕ Unit => r i = lam) = Finset.univ := by
      ext (⟨⟩ | ⟨⟩) <;> simp [r]
    rw [hfilt, Finset.card_univ, Fintype.card_sum, Fintype.card_unit]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hrange : Finset.range 2 = {0, 1} := by decide
  have hother : ∀ z : ℝ, (∏ i with r i ≠ lam, (z + r i)) = 1 := by
    intro z
    have hempty : (Finset.univ.filter fun i : Unit ⊕ Unit => r i ≠ lam) = ∅ := by
      ext (⟨⟩ | ⟨⟩) <;> simp [r]
    rw [hempty, Finset.prod_empty]
  have hprod : (∏ i : Unit ⊕ Unit, r i) = lam ^ 2 := by
    simp only [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton, r,
      Sum.elim_inl, Sum.elim_inr, sq]
  have hcoeff1 : TauCeti.Probability.hypoexponentialCoeff r lam 1 = 0 := by
    rw [TauCeti.Probability.hypoexponentialCoeff_def, hcard]
    simp only [Nat.reduceSub, Nat.factorial_one, div_one, hother, hprod]
    rw [iteratedDeriv_one, deriv_const']
    simp
  have hcoeff2 : TauCeti.Probability.hypoexponentialCoeff r lam 2 = lam ^ 2 := by
    rw [TauCeti.Probability.hypoexponentialCoeff_def, hcard]
    simp only [Nat.sub_self, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      hother, hprod]
  rw [himg, Finset.sum_singleton, hcard, hIcc, Finset.sum_insert (by decide),
    Finset.sum_singleton, hcoeff1, hcoeff2, hrange, Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [zero_div, zero_mul, zero_add, div_self (pow_ne_zero 2 hlam.ne'), one_mul,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]

/-! ### Joint exponential and SINR tail integral -/

/-- Upper tail probability of `P * X + a * P * Y / (1 + b * P * Y)` for independent exponential
variables `X, Y` of common positive rate `lam`, expressed as a tail plus a finite integral. -/
theorem probReal_le_linear_add_sinr_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {lam P a b t : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob)
    (hY : HasLaw Y (expMeasure lam) prob) :
    prob.real {ω | t ≤ P * X ω + a * P * Y ω / (1 + b * P * Y ω)} =
      Real.exp (-(lam * t / P)) +
        ∫ y in max 0 ((t - a / b) / P)..(t / P),
          lam * Real.exp (-(lam * (y + (t - P * y) / (a * P - b * P * (t - P * y))))) := by
  set μ : Measure ℝ := expMeasure lam
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hlam
  set S : Set (ℝ × ℝ) := {z | t ≤ P * z.1 + a * P * z.2 / (1 + b * P * z.2)}
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  set P0 : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hP0 : MeasurableSet P0 := measurableSet_Ioi.prod measurableSet_Ioi
  have hae1 : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, 0 < z.1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    change ∀ᵐ x ∂(μ.prod μ).fst, 0 < x
    rw [Measure.fst_prod]
    exact TauCeti.Probability.ae_pos_expMeasure lam
  have hae2 : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, 0 < z.2 := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    change ∀ᵐ x ∂(μ.prod μ).snd, 0 < x
    rw [Measure.snd_prod]
    exact TauCeti.Probability.ae_pos_expMeasure lam
  have hSP0 : (S : Set (ℝ × ℝ)) =ᵐ[μ.prod μ] (S ∩ P0 : Set (ℝ × ℝ)) := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae1, hae2] with z hz1 hz2
    simp only [mem_inter_iff, P0, mem_prod, mem_Ioi, hz1, hz2, and_self, and_true]
  set L : ℝ := max 0 ((t - a / b) / P)
  set U : ℝ := t / P
  have hL0 : 0 ≤ L := le_max_left _ _
  have hU0 : 0 ≤ U := div_nonneg ht hP.le
  have hLU : L ≤ U := by
    refine max_le hU0 ?_
    exact div_le_div_of_nonneg_right (sub_le_self t (div_nonneg ha.le hb.le)) hP.le
  set g : ℝ → ℝ :=
    fun y => Real.exp (-(lam * ((t - P * y) / (a * P - b * P * (t - P * y)))))
  set phi : ℝ → ℝ≥0∞ :=
    fun y => (Ioi U).indicator 1 y + (Ioo L U).indicator (fun y => ENNReal.ofReal (g y)) y
  have hsec_ae : (fun y => μ (Prod.mk y ⁻¹' (S ∩ P0))) =ᵐ[μ] phi := by
    have haeU : ∀ᵐ y ∂μ, y ≠ U := by
      rw [ae_iff]
      convert measure_singleton (μ := μ) U using 2
      ext y
      simp
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam, haeU] with y hy0 hyU
    rcases lt_trichotomy y U with hy_lt | rfl | hy_gt
    · have hy_not_Ioi : y ∉ Ioi U := not_lt.mpr hy_lt.le
      have htPy : 0 < t - P * y := by
        have : P * y < t := (lt_div_iff₀' hP).mp hy_lt
        linarith
      by_cases hyL : L < y
      · have hy_Ioo : y ∈ Ioo L U := ⟨hyL, hy_lt⟩
        have hden : 0 < a * P - b * P * (t - P * y) := by
          have h1 : (t - a / b) / P < y := lt_of_le_of_lt (le_max_right _ _) hyL
          have h2 : t - a / b < P * y := (div_lt_iff₀' hP).mp h1
          have h3 : b * (t - P * y) < a := (lt_div_iff₀' hb).mp (by linarith)
          have h4 : P * (b * (t - P * y)) < P * a := mul_lt_mul_of_pos_left h3 hP
          linarith
        set u : ℝ := (t - P * y) / (a * P - b * P * (t - P * y))
        have hu : 0 < u := div_pos htPy hden
        have hpre : Prod.mk y ⁻¹' (S ∩ P0) = Ici u := by
          ext z
          simp only [mem_preimage, mem_inter_iff, S, P0, mem_ofPred_eq, mem_prod, mem_Ioi,
            hy0, true_and, mem_Ici, u, div_le_iff₀' hden]
          constructor
          · rintro ⟨hzS, hz0⟩
            have h1bz : 0 < 1 + b * P * z := by positivity
            have h1 : (t - P * y) * (1 + b * P * z) ≤ a * P * z :=
              (le_div_iff₀ h1bz).mp (by linarith)
            linarith
          · intro hz
            have hz0 : 0 < z := by nlinarith
            have h1bz : 0 < 1 + b * P * z := by positivity
            have h1 : t - P * y ≤ a * P * z / (1 + b * P * z) :=
              (le_div_iff₀ h1bz).mpr (by linarith)
            exact ⟨by linarith, hz0⟩
        rw [hpre, measure_congr (Ioi_ae_eq_Ici (μ := μ) (a := u)).symm,
          TauCeti.Probability.measure_Ioi_expMeasure hlam u, ite_eq_left hu.le]
        simp [phi, hy_not_Ioi, hy_Ioo, g, u]
      · have hy_not_Ioo : y ∉ Ioo L U := fun h => hyL h.1
        have hy_le_L : y ≤ L := not_lt.mp hyL
        have hy_le_quot : y ≤ (t - a / b) / P := by
          rcases le_max_iff.mp hy_le_L with h0 | h1
          · exact absurd h0 hy0.not_ge
          · exact h1
        have hden : a * P - b * P * (t - P * y) ≤ 0 := by
          have h1 : P * y ≤ t - a / b := (le_div_iff₀' hP).mp hy_le_quot
          have h2 : a ≤ b * (t - P * y) := (div_le_iff₀' hb).mp (by linarith)
          have h3 : P * a ≤ P * (b * (t - P * y)) := mul_le_mul_of_nonneg_left h2 hP.le
          linarith
        have hpre : Prod.mk y ⁻¹' (S ∩ P0) = ∅ := by
          ext z
          simp only [mem_preimage, mem_inter_iff, S, P0, mem_ofPred_eq, mem_prod, mem_Ioi,
            hy0, true_and, mem_empty_iff_false, iff_false, not_and]
          intro hzS hz0
          have h1bz : 0 < 1 + b * P * z := by positivity
          have h1 : (t - P * y) * (1 + b * P * z) ≤ a * P * z :=
            (le_div_iff₀ h1bz).mp (by linarith)
          have h2 : t - P * y ≤ (a * P - b * P * (t - P * y)) * z := by linarith
          have h3 : (a * P - b * P * (t - P * y)) * z ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hden hz0.le
          linarith
        rw [hpre, measure_empty]
        simp [phi, hy_not_Ioi, hy_not_Ioo]
    · exact absurd rfl hyU
    · have hy_Ioi : y ∈ Ioi U := hy_gt
      have hy_not_Ioo : y ∉ Ioo L U := fun h => hy_gt.not_gt h.2
      have hPy : t < P * y := (div_lt_iff₀' hP).mp hy_gt
      have hpre : Prod.mk y ⁻¹' (S ∩ P0) = Ioi 0 := by
        ext z
        simp only [mem_preimage, mem_inter_iff, S, P0, mem_ofPred_eq, mem_prod, mem_Ioi,
          hy0, true_and, and_iff_right_iff_imp]
        intro hz0
        have hsinr : 0 ≤ a * P * z / (1 + b * P * z) := by positivity
        linarith
      rw [hpre, TauCeti.Probability.measure_Ioi_expMeasure hlam 0, ite_eq_left le_rfl]
      simp [phi, hy_Ioi, hy_not_Ioo]
  have hmeas_Ioi : Measurable ((Ioi U).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioi
  set h : ℝ → ℝ := (Ioo L U).indicator g
  have h_meas : Measurable h :=
    (Real.measurable_exp.comp (by fun_prop)).indicator measurableSet_Ioo
  have h_nonneg : ∀ y, 0 ≤ h y := by
    intro y
    by_cases hy : y ∈ Ioo L U
    · simp [h, hy, g, Real.exp_nonneg]
    · simp [h, hy]
  have h_bound : ∀ y, ‖h y‖ ≤ 1 := by
    intro y
    by_cases hy : y ∈ Ioo L U
    · simp only [h, indicator_of_mem hy, Real.norm_of_nonneg (Real.exp_nonneg _), g]
      rw [Real.exp_le_one_iff, neg_nonpos]
      have htPy : 0 < t - P * y := by
        have : P * y < t := (lt_div_iff₀' hP).mp hy.2
        linarith
      have hden : 0 < a * P - b * P * (t - P * y) := by
        have h1 : (t - a / b) / P < y := lt_of_le_of_lt (le_max_right _ _) hy.1
        have h2 : t - a / b < P * y := (div_lt_iff₀' hP).mp h1
        have h3 : b * (t - P * y) < a := (lt_div_iff₀' hb).mp (by linarith)
        have h4 : P * (b * (t - P * y)) < P * a := mul_lt_mul_of_pos_left h3 hP
        linarith
      exact mul_nonneg hlam.le (div_nonneg htPy.le hden.le)
    · simp [h, hy]
  have h_int : Integrable h μ :=
    Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all _ h_bound)
  have h_ind_eq : (Ioo L U).indicator (fun y => ENNReal.ofReal (g y)) =
      fun y => ENNReal.ofReal (h y) := by
    ext y
    by_cases hy : y ∈ Ioo L U <;> simp [h, hy]
  have hlint : ∫⁻ y, μ (Prod.mk y ⁻¹' (S ∩ P0)) ∂μ =
      ENNReal.ofReal (Real.exp (-(lam * t / P)) + ∫ y, h y ∂μ) := by
    rw [lintegral_congr_ae hsec_ae, lintegral_add_left hmeas_Ioi,
      lintegral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measure_Ioi_expMeasure hlam U, ite_eq_left hU0,
      h_ind_eq, ← ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ h_nonneg),
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (integral_nonneg h_nonneg)]
    have hUarg : -(lam * U) = -(lam * t / P) := by
      simp only [U]
      ring
    rw [hUarg]
  have hint_eq : ∫ y, h y ∂μ = ∫ y in L..U,
      lam * Real.exp (-(lam * (y + (t - P * y) / (a * P - b * P * (t - P * y))))) := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam h]
    have hfun : (fun y => (lam * Real.exp (-(lam * y))) • h y) =
        (Ioo L U).indicator (fun y =>
          lam * Real.exp (-(lam * (y + (t - P * y) / (a * P - b * P * (t - P * y)))))) := by
      ext y
      by_cases hy : y ∈ Ioo L U
      · simp only [h, indicator_of_mem hy, smul_eq_mul, g, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · simp [h, hy]
    have hsub : Ioo L U ⊆ Ioi 0 := fun y hy => lt_of_le_of_lt hL0 hy.1
    rw [hfun, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLU]
  rw [(hXY.hasLaw_prod hX hY).measureReal_eq hS, measureReal_congr hSP0, measureReal_def,
    Measure.prod_apply (hS.inter hP0), hlint, hint_eq,
    ENNReal.toReal_ofReal (add_nonneg (Real.exp_nonneg _) (hint_eq ▸ integral_nonneg h_nonneg))]

end Papers.arxiv_2103_07234

end
