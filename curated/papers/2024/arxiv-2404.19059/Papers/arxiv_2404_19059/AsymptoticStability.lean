module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, Paweł Przybyłowicz,
   "Convergence and stability of randomized implicit two-stage Runge-Kutta schemes",
   arXiv:2404.19059, https://arxiv.org/abs/2404.19059v1, DOI:
   https://doi.org/10.1007/s10543-024-01050-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19059.Defs
public import Papers.arxiv_2404_19059.MeanSquareStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Stability and Stability in Probability for Randomized Implicit RK2 Schemes

Formalizes Sections 3.2 (interval of mean-square stability), 3.3 (regions of asymptotic stability
and stability in probability, and A-stability comparison), and 4 (stiff ODE test problem `(T)`) of
Bochacik–Przybyłowicz (`arXiv:2404.19059v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `msIntervalFn`, `mem_regionMSInterval_iff_msIntervalFn_neg`, `strictAntiOn_msIntervalFn`,
  `strictMonoOn_msIntervalFn`, `exists_regionMSInterval_eq_Ioo`: exact characterization and
  numerical enclosure `(-x₀, 0)` with `4.03 < x₀ < 4.04` for the mean-square stability interval.
- `integrable_log_dahlquistFactor`, `integrable_log_sq_dahlquistFactor`,
  `integral_log_dahlquistFactor_lt_zero_iff`: integrability and sign characterization of
  `E[log |1 + z / (1 - z τ₁)|]`.
- `regionAS_eq_regionSP`, `regionSP_eq_leftHalfPlane`, `regionAS_eq_leftHalfPlane`,
  `regionAS_eq_log_lt_zero`: equivalence `ℛ_{AS} = ℛ_{SP} = {E[log |...|] < 0} = ℂ_-`.
- `a_stable_AS_and_SP_not_MS`: asymptotic and in-probability A-stability vs. lack of mean-square
  A-stability.
- `stiffTestRHS`, `stiffTestExact`, `stiffTestExact_zero`, `hasDerivAt_stiffTestExact`:
  stiff linear test problem `(T)` and verification of its closed-form exact solution.

## Source correspondence

- `main.tex` (`arXiv:2404.19059v1`), Sections 3.2–4 (L582–685):
  `f:MS:interval`, `eq:MS:interval`, `f:AS=SP`, `eq:as-sp-1`, `eq:ln-sq-1`, `rem:A-stab`, and
  `eq:num-test`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Interval

namespace Papers.arxiv_2404_19059

section MSInterval

/-- Auxiliary real function `a ↦ a² / (1 - a) - 2 log(1 - a)` governing membership in the
real mean-square stability interval `ℐ_{MS}`. -/
noncomputable def msIntervalFn (a : ℝ) : ℝ := a ^ 2 / (1 - a) - 2 * Real.log (1 - a)

/-- Definitional unfolding of `msIntervalFn`. -/
lemma msIntervalFn_def (a : ℝ) :
    msIntervalFn a = a ^ 2 / (1 - a) - 2 * Real.log (1 - a) := by rfl

/-- Value of `msIntervalFn` at `0`. -/
@[simp] theorem msIntervalFn_zero : msIntervalFn 0 = 0 := by
  simp [msIntervalFn_def]

/-- Integral characterization of membership in `ℐ_{MS} = ℛ_{MS} ∩ ℝ`. -/
theorem mem_regionMSInterval_iff_integral_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {a : ℝ} :
    a ∈ regionMSInterval μ τ ↔
      a < 0 ∧ ∫ t in (0 : ℝ)..1, (1 + a / (1 - a * t)) ^ 2 < 1 := by
  rw [mem_regionMSInterval_iff]
  constructor
  · intro ha
    have hlhp : (a : ℂ) ∈ leftHalfPlane := regionMS_subset_leftHalfPlane hτ ha
    have ha0 : a < 0 := by simpa [mem_leftHalfPlane_iff] using hlhp
    have hms : msFactorReal (a : ℂ) < 1 :=
      (mem_regionMS_iff_msFactorReal_lt_one hτ (Or.inr (by simpa using by linarith))).mp ha
    have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖ ^ 2 = (1 + a / (1 - a * t)) ^ 2 := fun t _ ↦ by
      have hcast : (1 : ℂ) + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ)) =
          ((1 + a / (1 - a * t) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [msFactorReal_def, intervalIntegral.integral_congr hpt] at hms
    exact ⟨ha0, hms⟩
  · rintro ⟨ha0, hint⟩
    have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖ ^ 2 = (1 + a / (1 - a * t)) ^ 2 := fun t _ ↦ by
      have hcast : (1 : ℂ) + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ)) =
          ((1 + a / (1 - a * t) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hms : msFactorReal (a : ℂ) < 1 := by
      rwa [msFactorReal_def, intervalIntegral.integral_congr hpt]
    exact (mem_regionMS_iff_msFactorReal_lt_one hτ (Or.inr (by simpa using by linarith))).mpr hms

/-- Algebraic characterization of membership in `ℐ_{MS}`: `a ∈ ℐ_{MS}` iff `a < 0` and
`msIntervalFn a < 0`. -/
theorem mem_regionMSInterval_iff_msIntervalFn_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {a : ℝ} :
    a ∈ regionMSInterval μ τ ↔ a < 0 ∧ msIntervalFn a < 0 := by
  rw [mem_regionMSInterval_iff]
  constructor
  · intro ha
    have hlhp : (a : ℂ) ∈ leftHalfPlane := regionMS_subset_leftHalfPlane hτ ha
    have ha0 : a < 0 := by simpa [mem_leftHalfPlane_iff] using hlhp
    have hms : msFactorReal (a : ℂ) < 1 :=
      (mem_regionMS_iff_msFactorReal_lt_one hτ (Or.inr (by simpa using by linarith))).mp ha
    rw [msFactorReal_def, msFactor_real_formula ha0] at hms
    refine ⟨ha0, ?_⟩
    rw [msIntervalFn_def]
    linarith
  · rintro ⟨ha0, hneg⟩
    have hms : msFactorReal (a : ℂ) < 1 := by
      rw [msFactorReal_def, msFactor_real_formula ha0]
      rw [msIntervalFn_def] at hneg
      linarith
    exact (mem_regionMS_iff_msFactorReal_lt_one hτ (Or.inr (by simpa using by linarith))).mpr hms

private lemma hasDerivAt_msIntervalFn {a : ℝ} (ha : a < 1) :
    HasDerivAt msIntervalFn ((2 - a ^ 2) / (1 - a) ^ 2) a := by
  have hfn : msIntervalFn = fun s : ℝ ↦ s ^ 2 / (1 - s) - 2 * Real.log (1 - s) :=
    funext msIntervalFn_def
  rw [hfn]
  have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) a :=
    ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id' a)).congr_deriv (by ring)
  have hne : 1 - a ≠ 0 := by linarith
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * a) a := by
    simpa using hasDerivAt_pow 2 a
  have hdiv : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 - s))
      ((2 * a * (1 - a) - a ^ 2 * (-1)) / (1 - a) ^ 2) a := hpow.div h1s hne
  have hlog : HasDerivAt (fun s : ℝ ↦ 2 * Real.log (1 - s)) (2 * (-1 / (1 - a))) a := by
    simpa [div_eq_mul_inv] using (h1s.log hne).const_mul 2
  refine (hdiv.sub hlog).congr_deriv ?_
  field_simp [hne]
  ring

private lemma continuousOn_msIntervalFn_of_lt_one {s : Set ℝ} (hs : ∀ a ∈ s, a < 1) :
    ContinuousOn msIntervalFn s :=
  fun a ha ↦ (hasDerivAt_msIntervalFn (hs a ha)).continuousAt.continuousWithinAt

/-- `msIntervalFn` is strictly decreasing on `(-∞, -√2]`. -/
theorem strictAntiOn_msIntervalFn :
    StrictAntiOn msIntervalFn (Set.Iic (-Real.sqrt 2)) := by
  have hlt1 : ∀ a ∈ Set.Iic (-Real.sqrt 2), a < 1 := fun a ha ↦ by
    have ha' : a ≤ -Real.sqrt 2 := Set.mem_Iic.mp ha
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic _)
    (f' := fun a ↦ (2 - a ^ 2) / (1 - a) ^ 2)
    (continuousOn_msIntervalFn_of_lt_one hlt1) ?_ ?_
  · intro a ha
    rw [interior_Iic] at ha
    exact (hasDerivAt_msIntervalFn (hlt1 a ha.le)).hasDerivWithinAt
  · intro a ha
    rw [interior_Iic, Set.mem_Iio] at ha
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnum : 2 - a ^ 2 < 0 := by nlinarith [Real.sqrt_nonneg 2]
    have hden : 0 < (1 - a) ^ 2 := by
      have : a < 1 := hlt1 a ha.le
      positivity
    exact div_neg_of_neg_of_pos hnum hden

/-- `msIntervalFn` is strictly increasing on `[-√2, 0]`. -/
theorem strictMonoOn_msIntervalFn :
    StrictMonoOn msIntervalFn (Set.Icc (-Real.sqrt 2) 0) := by
  have hlt1 : ∀ a ∈ Set.Icc (-Real.sqrt 2) 0, a < 1 := fun a ha ↦ by
    have ha' : a ≤ 0 := (Set.mem_Icc.mp ha).2
    linarith
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := fun a ↦ (2 - a ^ 2) / (1 - a) ^ 2)
    (continuousOn_msIntervalFn_of_lt_one hlt1) ?_ ?_
  · intro a ha
    rw [interior_Icc] at ha
    exact (hasDerivAt_msIntervalFn (hlt1 a (Set.Ioo_subset_Icc_self ha))).hasDerivWithinAt
  · intro a ha
    rw [interior_Icc, Set.mem_Ioo] at ha
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnum : 0 < 2 - a ^ 2 := by nlinarith [Real.sqrt_nonneg 2, ha.1, ha.2]
    have hden : 0 < (1 - a) ^ 2 := by
      have : a < 1 := hlt1 a (Set.Ioo_subset_Icc_self ha)
      positivity
    exact div_pos hnum hden

/-- Certified upper bound: `msIntervalFn (-4.03) < 0`. -/
theorem msIntervalFn_neg_403_lt_zero : msIntervalFn (-4.03) < 0 := by
  rw [msIntervalFn_def]
  let x : ℝ := 162409 / 100600
  let y : ℝ := x - 1
  have hy_nonneg : 0 ≤ y := by norm_num [y, x]
  have hy_le : |y| ≤ 1 := by norm_num [y, x]
  have hbound := Real.exp_bound hy_le (n := 6) (by norm_num)
  have hy_eq : |y| = y := abs_of_nonneg hy_nonneg
  have hexp_y : Real.exp y ≤
      (∑ m ∈ Finset.range 6, y ^ m / m.factorial) +
        y ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ))) := by
    have h1 := (abs_sub_le_iff.mp hbound).1
    rw [hy_eq] at h1
    linarith
  have hexp_y_lt : Real.exp y < 1.84856 := by
    refine lt_of_le_of_lt hexp_y ?_
    norm_num [y, x, Finset.sum_range_succ, Nat.factorial]
  have hexp_x : Real.exp x = Real.exp 1 * Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_lt : Real.exp x < 503 / 100 := by
    rw [hexp_x]
    have hmul : Real.exp 1 * Real.exp y < 2.7182818286 * 1.84856 :=
      mul_lt_mul' Real.exp_one_lt_d9.le hexp_y_lt (Real.exp_pos _).le (by norm_num)
    linarith
  have hlog : x < Real.log (503 / 100) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
  have heq1 : (-4.03 : ℝ) ^ 2 / (1 - (-4.03 : ℝ)) = 2 * x := by norm_num [x]
  have heq2 : (1 - (-4.03 : ℝ)) = 503 / 100 := by norm_num
  rw [heq1, heq2]
  linarith

/-- Certified lower bound: `0 < msIntervalFn (-4.04)`. -/
theorem zero_lt_msIntervalFn_neg_404 : 0 < msIntervalFn (-4.04) := by
  rw [msIntervalFn_def]
  let x : ℝ := 163216 / 100800
  have hsum : ∑ m ∈ Finset.range 7, x ^ m / m.factorial ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg (by norm_num [x]) 7
  have hnum : (504 / 100 : ℝ) < ∑ m ∈ Finset.range 7, x ^ m / m.factorial := by
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have hexp_gt : (504 / 100 : ℝ) < Real.exp x := lt_of_lt_of_le hnum hsum
  have hlog : Real.log (504 / 100) < x := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  have heq1 : (-4.04 : ℝ) ^ 2 / (1 - (-4.04 : ℝ)) = 2 * x := by norm_num [x]
  have heq2 : (1 - (-4.04 : ℝ)) = 504 / 100 := by norm_num
  rw [heq1, heq2]
  linarith

/-- Exact interval form `ℐ_{MS} = (-x₀, 0)` with certified bounds `4.03 < x₀ < 4.04`. -/
theorem exists_regionMSInterval_eq_Ioo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) :
    ∃ x₀ : ℝ, 4.03 < x₀ ∧ x₀ < 4.04 ∧ regionMSInterval μ τ = Set.Ioo (-x₀) 0 := by
  have hcont : ContinuousOn (fun a ↦ -msIntervalFn a) (Set.Icc (-4.04) (-4.03)) := by
    refine (continuousOn_msIntervalFn_of_lt_one fun a ha ↦ ?_).neg
    linarith [(Set.mem_Icc.mp ha).2]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-msIntervalFn (-4.04)) (-msIntervalFn (-4.03)) :=
    ⟨by linarith [zero_lt_msIntervalFn_neg_404], by linarith [msIntervalFn_neg_403_lt_zero]⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc (by norm_num : (-4.04 : ℝ) ≤ -4.03) hcont h0_mem
  have hc_zero : msIntervalFn c = 0 := by linarith
  have hc_lt : c < -4.03 := by
    refine lt_of_le_of_ne hc_mem.2 fun h ↦ ?_
    rw [h] at hc_zero
    linarith [msIntervalFn_neg_403_lt_zero]
  have hc_gt : -4.04 < c := by
    refine lt_of_le_of_ne hc_mem.1 fun h ↦ ?_
    rw [← h] at hc_zero
    linarith [zero_lt_msIntervalFn_neg_404]
  refine ⟨-c, by linarith, by linarith, ?_⟩
  ext a
  rw [mem_regionMSInterval_iff_msIntervalFn_neg hτ, Set.mem_Ioo]
  have hsqrt : Real.sqrt 2 < 4.03 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hle_sqrt : c ≤ -Real.sqrt 2 := by linarith
  constructor
  · rintro ⟨ha0, hfn⟩
    refine ⟨?_, ha0⟩
    by_contra hle
    have ha_le : a ≤ c := by linarith
    have ha_mem : a ∈ Set.Iic (-Real.sqrt 2) := ha_le.trans hle_sqrt
    have hge : msIntervalFn c ≤ msIntervalFn a :=
      strictAntiOn_msIntervalFn.antitoneOn ha_mem hle_sqrt ha_le
    linarith
  · rintro ⟨hca, ha0⟩
    refine ⟨ha0, ?_⟩
    rcases le_or_gt a (-Real.sqrt 2) with ha_le | ha_gt
    · have hlt : msIntervalFn a < msIntervalFn c :=
        strictAntiOn_msIntervalFn hle_sqrt ha_le (by linarith)
      linarith
    · have ha_mem : a ∈ Set.Icc (-Real.sqrt 2) 0 := ⟨ha_gt.le, ha0.le⟩
      have h0_mem' : (0 : ℝ) ∈ Set.Icc (-Real.sqrt 2) 0 :=
        ⟨by linarith [Real.sqrt_nonneg 2], le_rfl⟩
      have hlt : msIntervalFn a < msIntervalFn 0 := strictMonoOn_msIntervalFn ha_mem h0_mem' ha0
      linarith [msIntervalFn_zero]

end MSInterval

section AsymptoticAndInProbability

private lemma measurable_log_dahlquist (z : ℂ) :
    Measurable fun t : ℝ ↦ Real.log ‖1 + z / (1 - z * (t : ℂ))‖ := by
  have h1 : Measurable fun t : ℝ ↦ 1 + z / (1 - z * (t : ℂ)) :=
    Measurable.const_add (Measurable.const_div (Measurable.const_sub
      (Measurable.const_mul Complex.continuous_ofReal.measurable z) 1) z) 1
  exact Real.measurable_log.comp (continuous_norm.measurable.comp h1)

private lemma measurable_dahlquistIterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) (k : ℕ) :
    Measurable (dahlquistIterate τ z k) := by
  have hmeas := ((isUniformIID_iff μ τ).mp hτ).1
  have hfn : dahlquistIterate τ z k =
      fun ω ↦ ∏ j ∈ Finset.Icc 1 k, (1 + z / (1 - z * (τ j ω : ℂ))) :=
    funext fun ω ↦ dahlquistIterate_def τ z k ω
  rw [hfn]
  refine Finset.measurable_prod (Finset.Icc 1 k) fun j hj ↦ ?_
  refine Measurable.const_add (Measurable.const_div (Measurable.const_sub
    (Measurable.const_mul (Complex.continuous_ofReal.measurable.comp
      (hmeas j (Finset.mem_Icc.mp hj).1)) z) 1) z) 1

private lemma intervalIntegrable_log_sq (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ 2) volume a b := by
  suffices h0 : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ 2) volume 0 c from
    IntervalIntegrable.trans (h0 a).symm (h0 b)
  have h01 : IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ 2) volume 0 1 := by
    have hrpow : IntervalIntegrable (fun x : ℝ ↦ 16 * x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul 16
    refine hrpow.mono_fun (Real.measurable_log.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx_pos : 0 < x := hx.1
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx.2
    have hlower : -(x ^ (-(1 / 4 : ℝ))) / (1 / 4 : ℝ) ≤ Real.log x :=
      Real.neg_rpow_div_le_log hx_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    have habs : |Real.log x| ≤ 4 * x ^ (-(1 / 4 : ℝ)) := by
      rw [abs_of_nonpos hlog_nonpos]
      linarith
    have hsq : (Real.log x) ^ 2 ≤ (4 * x ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [← sq_abs (Real.log x)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hrpow_sq : (4 * x ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * x ^ (-(1 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))]
    linarith [hsq, hrpow_sq]
  have hnonneg : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ 2) volume 0 c := by
    intro c hc
    rcases le_or_gt c 1 with hc1 | hc1
    · refine h01.mono_set ?_
      rw [Set.uIcc_of_le hc, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right hc1
    · refine h01.trans ?_
      refine ((Real.continuousOn_log.mono ?_).pow 2).intervalIntegrable
      intro x hx
      rw [Set.uIcc_of_le hc1.le] at hx
      exact ne_of_gt (by linarith [hx.1])
  intro c
  rcases le_total 0 c with hc | hc
  · exact hnonneg c hc
  · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
    have heq : (fun x : ℝ ↦ (Real.log (-x)) ^ 2) = fun x : ℝ ↦ (Real.log x) ^ 2 :=
      funext fun x ↦ by simp [Real.log_neg_eq_log]
    rw [heq]
    exact hnonneg (-c) (by linarith)

private lemma intervalIntegrable_log_linear (a b : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖a + b * (t : ℂ)‖) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ ↦ (Real.log ‖a + b * (t : ℂ)‖) ^ 2) volume 0 1 := by
  by_cases hb : b = 0
  · subst hb
    simp [intervalIntegrable_const]
  · let c : ℂ := a / b
    by_cases hcim : c.im = 0
    · have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hcim
      have hlin : ∀ t : ℝ, a + b * (t : ℂ) = b * ((t + c.re : ℝ) : ℂ) := fun t ↦ by
        have hac : a = b * (c.re : ℂ) := by
          rw [← hc_eq]
          exact (mul_div_cancel₀ a hb).symm
        rw [hac]
        push_cast
        ring
      have hnorm : ∀ t : ℝ, t ≠ -c.re →
          Real.log ‖a + b * (t : ℂ)‖ = Real.log ‖b‖ + Real.log (t + c.re) := fun t ht ↦ by
        rw [hlin t, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpos1 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
        have hpos2 : |t + c.re| ≠ 0 := abs_ne_zero.mpr (by intro h; apply ht; linarith)
        rw [Real.log_mul hpos1 hpos2, Real.log_abs]
      have hae : (fun t : ℝ ↦ Real.log ‖a + b * (t : ℂ)‖) =ᵐ[volume]
          fun t : ℝ ↦ Real.log ‖b‖ + Real.log (t + c.re) := by
        have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -c.re := ae_iff.mpr (by
          rw [show {t : ℝ | ¬t ≠ -c.re} = {-c.re} by ext t; simp]
          exact Real.volume_singleton)
        filter_upwards [hne] with t ht
        exact hnorm t ht
      have hl1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (t + c.re)) volume 0 1 := by
        simpa using
          (intervalIntegral.intervalIntegrable_log' (a := 0 + c.re) (b := 1 + c.re)).comp_add_right
            c.re
      have hl2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log (t + c.re)) ^ 2) volume 0 1 := by
        simpa using (intervalIntegrable_log_sq (0 + c.re) (1 + c.re)).comp_add_right c.re
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖b‖ + Real.log (t + c.re)) volume 0 1 :=
        intervalIntegrable_const.add hl1
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ (Real.log ‖b‖ + Real.log (t + c.re)) ^ 2) volume 0 1 := by
        have hexp : (fun t : ℝ ↦ (Real.log ‖b‖ + Real.log (t + c.re)) ^ 2) =
            fun t : ℝ ↦ (Real.log ‖b‖) ^ 2 + (2 * Real.log ‖b‖) * Real.log (t + c.re) +
              (Real.log (t + c.re)) ^ 2 := by
          ext t; ring
        rw [hexp]
        exact (intervalIntegrable_const.add (hl1.const_mul (2 * Real.log ‖b‖))).add hl2
      have hae2 : (fun t : ℝ ↦ (Real.log ‖a + b * (t : ℂ)‖) ^ 2) =ᵐ[volume]
          fun t : ℝ ↦ (Real.log ‖b‖ + Real.log (t + c.re)) ^ 2 := by
        filter_upwards [hae] with t ht
        rw [ht]
      exact ⟨hint1.congr_ae (ae_restrict_of_ae hae.symm),
        hint2.congr_ae (ae_restrict_of_ae hae2.symm)⟩
    · have hne : ∀ t : ℝ, a + b * (t : ℂ) ≠ 0 := fun t ht ↦ by
        have hct : c = ((-t : ℝ) : ℂ) := by
          dsimp [c]
          rw [div_eq_iff hb]
          push_cast
          linear_combination ht
        exact hcim (by rw [hct, Complex.ofReal_im])
      have hcont : Continuous fun t : ℝ ↦ Real.log ‖a + b * (t : ℂ)‖ := by
        refine Continuous.log ?_ fun t ↦ norm_ne_zero_iff.mpr (hne t)
        exact (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).norm
      exact ⟨hcont.intervalIntegrable 0 1, (hcont.pow 2).intervalIntegrable 0 1⟩

private lemma log_dahlquist_ae_eq (z : ℂ) :
    (fun t : ℝ ↦ Real.log ‖1 + z / (1 - z * (t : ℂ))‖) =ᵐ[volume]
      fun t : ℝ ↦ Real.log ‖(1 + z) + (-z) * (t : ℂ)‖ - Real.log ‖1 + (-z) * (t : ℂ)‖ := by
  by_cases hz : z = 0
  · subst hz
    exact Filter.Eventually.of_forall fun t ↦ by simp
  · let S : Set ℝ := {(z⁻¹).re, ((1 + z) / z).re}
    have hnull : volume S = 0 := Set.Finite.measure_zero (Set.toFinite S) volume
    have hnot : ∀ᵐ t : ℝ ∂volume, t ∉ S := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hnot] with t ht
    have ht1 : 1 - z * (t : ℂ) ≠ 0 := by
      intro h
      apply ht
      left
      have htz : (t : ℂ) = z⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination -h)
      rw [← htz, Complex.ofReal_re]
    have ht1' : 1 + (-z) * (t : ℂ) ≠ 0 := by simpa [sub_eq_add_neg] using ht1
    have ht2 : (1 + z) + (-z) * (t : ℂ) ≠ 0 := by
      intro h
      apply ht
      right
      have htz : (t : ℂ) = (1 + z) / z := by
        rw [eq_div_iff hz]
        linear_combination -h
      rw [← htz, Complex.ofReal_re]
      exact Set.mem_singleton _
    have hrew : 1 + z / (1 - z * (t : ℂ)) =
        ((1 + z) + (-z) * (t : ℂ)) / (1 + (-z) * (t : ℂ)) := by
      rw [show (1 + z) + (-z) * (t : ℂ) = (1 - z * (t : ℂ)) + z by ring,
        show 1 + (-z) * (t : ℂ) = 1 - z * (t : ℂ) by ring, add_div, div_self ht1]
    rw [hrew, norm_div]
    have h1 : ‖(1 + z) + (-z) * (t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr ht2
    have h2 : ‖1 + (-z) * (t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr ht1'
    rw [Real.log_div h1 h2]

private lemma intervalIntegrable_log_dahlquist (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖1 + z / (1 - z * (t : ℂ))‖) volume 0 1 := by
  have h1 := (intervalIntegrable_log_linear (1 + z) (-z)).1
  have h2 := (intervalIntegrable_log_linear 1 (-z)).1
  exact (h1.sub h2).congr_ae (ae_restrict_of_ae (log_dahlquist_ae_eq z).symm)

private lemma intervalIntegrable_log_sq_dahlquist (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log ‖1 + z / (1 - z * (t : ℂ))‖) ^ 2) volume 0 1 := by
  have h1 := (intervalIntegrable_log_linear (1 + z) (-z)).2
  have h2 := (intervalIntegrable_log_linear 1 (-z)).2
  have hbound : IntervalIntegrable (fun t : ℝ ↦
      2 * (Real.log ‖(1 + z) + (-z) * (t : ℂ)‖) ^ 2 +
        2 * (Real.log ‖1 + (-z) * (t : ℂ)‖) ^ 2) volume 0 1 :=
    (h1.const_mul 2).add (h2.const_mul 2)
  have hint_diff : IntervalIntegrable (fun t : ℝ ↦
      (Real.log ‖(1 + z) + (-z) * (t : ℂ)‖ - Real.log ‖1 + (-z) * (t : ℂ)‖) ^ 2) volume 0 1 := by
    refine hbound.mono_fun ?_ ?_
    · exact (((measurable_const.add
        (measurable_const.mul Complex.continuous_ofReal.measurable)).norm.log).sub
        ((measurable_const.add
          (measurable_const.mul Complex.continuous_ofReal.measurable)).norm.log)).pow_const
        2 |>.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only
      have hle : (Real.log ‖(1 + z) + (-z) * (t : ℂ)‖ - Real.log ‖1 + (-z) * (t : ℂ)‖) ^ 2 ≤
          2 * (Real.log ‖(1 + z) + (-z) * (t : ℂ)‖) ^ 2 +
            2 * (Real.log ‖1 + (-z) * (t : ℂ)‖) ^ 2 := by
        nlinarith [sq_nonneg (Real.log ‖(1 + z) + (-z) * (t : ℂ)‖ + Real.log ‖1 + (-z) * (t : ℂ)‖)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact hle
  have hae : (fun t : ℝ ↦ (Real.log ‖1 + z / (1 - z * (t : ℂ))‖) ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ (Real.log ‖(1 + z) + (-z) * (t : ℂ)‖ - Real.log ‖1 + (-z) * (t : ℂ)‖) ^ 2 := by
    filter_upwards [log_dahlquist_ae_eq z] with t ht
    rw [ht]
  exact hint_diff.congr_ae (ae_restrict_of_ae hae.symm)

/-- For every `z : ℂ`, `log |1 + z / (1 - z τ₁)|` is `μ`-integrable. -/
theorem integrable_log_dahlquistFactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) :
    Integrable (fun ω ↦ Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖) μ := by
  have hlaw : HasLaw (τ 1) (TauCeti.Probability.uniformMeasure 0 1) μ :=
    ((isUniformIID_iff μ τ).mp hτ).2.1 1 le_rfl
  have hint_u : Integrable (fun t : ℝ ↦ Real.log ‖1 + z / (1 - z * (t : ℂ))‖)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.integrable_uniformMeasure
      (intervalIntegrable_log_dahlquist z).1
  exact hlaw.integrable_fun_comp hint_u

/-- For every `z : ℂ`, `(log |1 + z / (1 - z τ₁)|)²` is `μ`-integrable. -/
theorem integrable_log_sq_dahlquistFactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) :
    Integrable (fun ω ↦ (Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖) ^ 2) μ := by
  have hlaw : HasLaw (τ 1) (TauCeti.Probability.uniformMeasure 0 1) μ :=
    ((isUniformIID_iff μ τ).mp hτ).2.1 1 le_rfl
  have hint_u : Integrable (fun t : ℝ ↦ (Real.log ‖1 + z / (1 - z * (t : ℂ))‖) ^ 2)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.integrable_uniformMeasure
      (intervalIntegrable_log_sq_dahlquist z).1
  exact hlaw.integrable_fun_comp hint_u

private lemma integral_log_dahlquist_eq_interval (z : ℂ) :
    (∫ t in (0 : ℝ)..1, Real.log ‖1 + z / (1 - z * (t : ℂ))‖) =
      ∫ t in (0 : ℝ)..1, (Real.log ‖1 + z * (t : ℂ)‖ - Real.log ‖1 - z * (t : ℂ)‖) := by
  have h1 := (intervalIntegrable_log_linear (1 + z) (-z)).1
  have h2 := (intervalIntegrable_log_linear 1 (-z)).1
  have h3 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖1 + z * (t : ℂ)‖) volume 0 1 := by
    simpa using (intervalIntegrable_log_linear 1 z).1
  have h4 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖1 - z * (t : ℂ)‖) volume 0 1 := by
    simpa [sub_eq_add_neg] using h2
  have hae : ∫ t in (0 : ℝ)..1, Real.log ‖1 + z / (1 - z * (t : ℂ))‖ =
      ∫ t in (0 : ℝ)..1,
        (Real.log ‖(1 + z) + (-z) * (t : ℂ)‖ - Real.log ‖1 + (-z) * (t : ℂ)‖) :=
    intervalIntegral.integral_congr_ae ((log_dahlquist_ae_eq z).mono fun _ h _ ↦ h)
  have hsub : ∫ t in (0 : ℝ)..1, Real.log ‖(1 + z) + (-z) * (t : ℂ)‖ =
      ∫ t in (0 : ℝ)..1, Real.log ‖1 + z * (t : ℂ)‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ Real.log ‖1 + z * (s : ℂ)‖) (a := 0) (b := 1) 1
    simp only [sub_zero, sub_self] at hcomp
    refine Eq.trans ?_ hcomp
    congr 1 with t
    congr 1
    congr 1
    push_cast
    ring
  have hsub2 : ∫ t in (0 : ℝ)..1, Real.log ‖1 + (-z) * (t : ℂ)‖ =
      ∫ t in (0 : ℝ)..1, Real.log ‖1 - z * (t : ℂ)‖ := by
    congr 1 with t; rw [neg_mul, ← sub_eq_add_neg]
  rw [hae, intervalIntegral.integral_sub h1 h2, hsub, hsub2, ← intervalIntegral.integral_sub h3 h4]

private lemma integral_log_dahlquistFactor_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) :
    ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ =
      ∫ t in (0 : ℝ)..1, (Real.log ‖1 + z * (t : ℂ)‖ - Real.log ‖1 - z * (t : ℂ)‖) := by
  have hlaw : HasLaw (τ 1) (TauCeti.Probability.uniformMeasure 0 1) μ :=
    ((isUniformIID_iff μ τ).mp hτ).2.1 1 le_rfl
  rw [show (fun ω ↦ Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖) =
      (fun t : ℝ ↦ Real.log ‖1 + z / (1 - z * (t : ℂ))‖) ∘ τ 1 from rfl,
    hlaw.integral_comp (measurable_log_dahlquist z).aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  norm_num
  exact integral_log_dahlquist_eq_interval z

private lemma integral_log_dahlquistFactor_neg_of_re_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {z : ℂ} (hz : z.re < 0) :
    ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ < 0 := by
  rw [integral_log_dahlquistFactor_eq hτ z]
  have hi : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖1 - z * (t : ℂ)‖ - Real.log ‖1 + z * (t : ℂ)‖) volume 0 1 := by
    have h1 := (intervalIntegrable_log_linear 1 (-z)).1
    have h2 := (intervalIntegrable_log_linear 1 z).1
    simpa [sub_eq_add_neg] using h1.sub h2
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < Real.log ‖1 - z * (t : ℂ)‖ - Real.log ‖1 + z * (t : ℂ)‖ := fun t ht ↦ by
    have hsq : ‖1 + z * (t : ℂ)‖ ^ 2 < ‖1 - z * (t : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im,
        Complex.sub_im, Complex.one_im, Complex.mul_im, zero_add, zero_sub]
      have hre_t : z.re * t < 0 := mul_neg_of_neg_of_pos hz ht.1
      nlinarith
    have hnorm_lt : ‖1 + z * (t : ℂ)‖ < ‖1 - z * (t : ℂ)‖ := by
      nlinarith [norm_nonneg (1 + z * (t : ℂ)), norm_nonneg (1 - z * (t : ℂ))]
    by_cases h0 : 1 + z * (t : ℂ) = 0
    · have hzt : z * (t : ℂ) = -1 := by linear_combination h0
      have hsub : 1 - z * (t : ℂ) = 2 := by rw [hzt]; norm_num
      rw [h0, norm_zero, Real.log_zero, hsub, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact sub_pos.mpr (Real.log_pos (by norm_num))
    · exact sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr h0) hnorm_lt)
  have hint_pos := intervalIntegral.intervalIntegral_pos_of_pos_on hi hpos zero_lt_one
  have hneg : -(∫ t in (0 : ℝ)..1,
      (Real.log ‖1 + z * (t : ℂ)‖ - Real.log ‖1 - z * (t : ℂ)‖)) =
      ∫ t in (0 : ℝ)..1, (Real.log ‖1 - z * (t : ℂ)‖ - Real.log ‖1 + z * (t : ℂ)‖) := by
    rw [← intervalIntegral.integral_neg]
    congr 1 with t
    ring
  linarith

private lemma integral_log_dahlquistFactor_pos_of_re_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {z : ℂ} (hz : 0 < z.re) :
    0 < ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ := by
  rw [integral_log_dahlquistFactor_eq hτ z]
  have hi : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖1 + z * (t : ℂ)‖ - Real.log ‖1 - z * (t : ℂ)‖) volume 0 1 := by
    have h1 := (intervalIntegrable_log_linear 1 z).1
    have h2 := (intervalIntegrable_log_linear 1 (-z)).1
    simpa [sub_eq_add_neg] using h1.sub h2
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < Real.log ‖1 + z * (t : ℂ)‖ - Real.log ‖1 - z * (t : ℂ)‖ := fun t ht ↦ by
    have hsq : ‖1 - z * (t : ℂ)‖ ^ 2 < ‖1 + z * (t : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im,
        Complex.sub_im, Complex.one_im, Complex.mul_im, zero_add, zero_sub]
      have hre_t : 0 < z.re * t := mul_pos hz ht.1
      nlinarith
    have hnorm_lt : ‖1 - z * (t : ℂ)‖ < ‖1 + z * (t : ℂ)‖ := by
      nlinarith [norm_nonneg (1 - z * (t : ℂ)), norm_nonneg (1 + z * (t : ℂ))]
    by_cases h0 : 1 - z * (t : ℂ) = 0
    · have hzt : z * (t : ℂ) = 1 := by linear_combination -h0
      have hadd : 1 + z * (t : ℂ) = 2 := by rw [hzt]; norm_num
      rw [h0, norm_zero, Real.log_zero, hadd, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact sub_pos.mpr (Real.log_pos (by norm_num))
    · exact sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr h0) hnorm_lt)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hi hpos zero_lt_one

private lemma integral_log_dahlquistFactor_zero_of_re_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {z : ℂ} (hz : z.re = 0) :
    ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ = 0 := by
  rw [integral_log_dahlquistFactor_eq hτ z]
  have h0 : ∀ t : ℝ, ‖1 + z * (t : ℂ)‖ = ‖1 - z * (t : ℂ)‖ := fun t ↦ by
    have hstar : star (1 - z * (t : ℂ)) = 1 + z * (t : ℂ) := by
      apply Complex.ext
      · simp [hz]
      · simp [Complex.conj_ofReal, hz]
    rw [← hstar, norm_star]
  simp [h0]

/-- Sign equivalence: `E[log |1 + z / (1 - z τ₁)|] < 0` if and only if `z ∈ ℂ_-`. -/
theorem integral_log_dahlquistFactor_lt_zero_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) :
    (∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ < 0) ↔ z ∈ leftHalfPlane := by
  rw [mem_leftHalfPlane_iff]
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · exact iff_of_true (integral_log_dahlquistFactor_neg_of_re_neg hτ hneg) hneg
  · exact iff_of_false (by rw [integral_log_dahlquistFactor_zero_of_re_zero hτ hzero]; norm_num)
      (by linarith)
  · exact iff_of_false (by linarith [integral_log_dahlquistFactor_pos_of_re_pos hτ hpos])
      (by linarith)

private lemma ae_one_add_div_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {z : ℂ} (hz : z ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ ω ∂μ, 1 + z / (1 - z * (τ j ω : ℂ)) ≠ 0 := by
  obtain ⟨hmeas, hlaw, _⟩ := (isUniformIID_iff μ τ).mp hτ
  have hnz := ae_one_sub_mul_tau_ne_zero hτ z hj
  let c : ℝ := ((1 + z) / z).re
  have hnull_u : TauCeti.Probability.uniformMeasure 0 1 {c} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hvol : volume ({c} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null Set.inter_subset_left Real.volume_singleton
    simp [hvol]
  have hnull_pre : μ (τ j ⁻¹' {c}) = 0 := by
    rw [← Measure.map_apply (hmeas j hj) (measurableSet_singleton c),
      (hlaw j hj).map_eq, hnull_u]
  have hne_c : ∀ᵐ ω ∂μ, τ j ω ≠ c := ae_iff.mpr (by simpa [Set.preimage] using hnull_pre)
  filter_upwards [hnz, hne_c] with ω hden htc hzero
  have hnum : 1 + z - z * (τ j ω : ℂ) = 0 := by
    have h := congrArg (· * (1 - z * (τ j ω : ℂ))) hzero
    rw [zero_mul, add_mul, one_mul, div_mul_cancel₀ _ hden] at h
    linear_combination h
  have htc' : (τ j ω : ℂ) = (1 + z) / z := by
    rw [eq_div_iff hz]
    linear_combination -hnum
  exact htc (by dsimp [c]; rw [← htc', Complex.ofReal_re])

private lemma norm_dahlquistIterate_eq_exp_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ‖dahlquistIterate τ z k ω‖ =
      Real.exp (∑ j ∈ Finset.range k, Real.log ‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖) := by
  have hall : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 + z / (1 - z * (τ (j + 1) ω : ℂ)) ≠ 0 := by
    rw [ae_all_iff]
    exact fun j ↦ ae_one_add_div_ne_zero hτ hz (Nat.succ_pos j)
  filter_upwards [hall] with ω hω k
  rw [dahlquistIterate_def]
  have hreindex : (∏ j ∈ Finset.Icc 1 k, (1 + z / (1 - z * (τ j ω : ℂ)))) =
      ∏ j ∈ Finset.range k, (1 + z / (1 - z * (τ (j + 1) ω : ℂ))) := by
    refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩, by simp⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
  rw [hreindex, norm_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (Real.exp_log (norm_pos_iff.mpr (hω j))).symm

private lemma strong_law_log_dahlquist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k : ℕ ↦
        (∑ j ∈ Finset.range k, Real.log ‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖) / (k : ℝ))
      Filter.atTop (nhds (∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ)) := by
  obtain ⟨_, hlaw, hind⟩ := (isUniformIID_iff μ τ).mp hτ
  let g : ℝ → ℝ := fun t ↦ Real.log ‖1 + z / (1 - z * (t : ℂ))‖
  let X : ℕ → Ω → ℝ := fun j ω ↦ g (τ (j + 1) ω)
  have hg_meas : Measurable g := measurable_log_dahlquist z
  have hint0 : Integrable (X 0) μ := integrable_log_dahlquistFactor hτ z
  have hindX : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j := by
    have hi : iIndepFun X μ := hind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    exact fun _ _ hij ↦ hi.indepFun hij
  have hident : ∀ j, IdentDistrib (X j) (X 0) μ μ := fun j ↦
    ((hlaw (j + 1) (Nat.succ_pos j)).identDistrib (hlaw 1 le_rfl)).comp hg_meas
  exact ProbabilityTheory.strong_law_ae_real X hint0 hindX hident

private lemma measurePreserving_sub_one_uniformMeasure :
    MeasurePreserving (fun t : ℝ ↦ 1 - t)
      (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) where
  measurable := measurable_const.sub measurable_id
  map_eq := by
    ext s hs
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) =
        ((fun t : ℝ ↦ 1 - t) ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    have hvol_map : volume.map (fun t : ℝ ↦ 1 - t) = volume := by
      have hcomp : (fun t : ℝ ↦ 1 - t) = (fun t : ℝ ↦ t + 1) ∘ (fun t : ℝ ↦ (-1 : ℝ) * t) := by
        ext t; dsimp; ring
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0), abs_inv, abs_neg, abs_one, inv_one,
        ENNReal.ofReal_one, one_smul, map_add_right_eq_self]
    have hm : Measurable (fun t : ℝ ↦ 1 - t) := by fun_prop
    rw [Measure.map_apply hm hs, TauCeti.Probability.uniformMeasure_eq_smul,
      sub_zero, ENNReal.ofReal_one, inv_one, one_smul, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.restrict_apply (hm hs), Measure.restrict_apply hs, ← hpre,
      ← Measure.map_apply hm (hs.inter measurableSet_Ioo), hvol_map]

/-- Every asymptotically stable point is stable in probability: `ℛ_{AS} ⊆ ℛ_{SP}`. -/
theorem regionAS_subset_regionSP {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : regionAS μ τ ⊆ regionSP μ τ := by
  intro z hz
  have hprob : IsProbabilityMeasure μ :=
    (((isUniformIID_iff μ τ).mp hτ).2.1 1 le_rfl).isProbabilityMeasure
  rw [mem_regionAS_iff] at hz
  rw [mem_regionSP_iff]
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun k ↦ (measurable_dahlquistIterate hτ z k).aestronglyMeasurable) hz

/-- Every point of the open left half-plane is asymptotically stable: `ℂ_- ⊆ ℛ_{AS}`. -/
theorem leftHalfPlane_subset_regionAS {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : leftHalfPlane ⊆ regionAS μ τ := by
  intro z hz
  have hzne : z ≠ 0 := by
    intro h0; subst h0; rw [mem_leftHalfPlane_iff] at hz; simp at hz
  have hm_neg : ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ < 0 :=
    (integral_log_dahlquistFactor_lt_zero_iff hτ z).mpr hz
  rw [mem_regionAS_iff]
  filter_upwards [strong_law_log_dahlquist hτ z, norm_dahlquistIterate_eq_exp_sum hτ hzne]
    with ω hlim hnorm
  let m : ℝ := ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, Real.log ‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖
  have hS_bot : Filter.Tendsto S Filter.atTop Filter.atBot := by
    have hlt : ∀ᶠ k : ℕ in Filter.atTop, S k / (k : ℝ) < m / 2 :=
      hlim (Iio_mem_nhds (by linarith [hm_neg]))
    have hge1 : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k := Filter.eventually_ge_atTop 1
    have hle : ∀ᶠ k : ℕ in Filter.atTop, S k ≤ (m / 2) * (k : ℝ) := by
      filter_upwards [hlt, hge1] with k hk1 hk2
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk2
      exact (div_lt_iff₀ hkpos).mp hk1 |>.le
    have hm2 : Filter.Tendsto (fun k : ℕ ↦ (m / 2) * (k : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atBot_mono' Filter.atTop hle hm2
  have hexp : Filter.Tendsto (fun k : ℕ ↦ ‖dahlquistIterate τ z k ω‖) Filter.atTop (nhds 0) := by
    simp_rw [hnorm]
    exact Real.tendsto_exp_atBot.comp hS_bot
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hexp

/-- Every point stable in probability lies in the open left half-plane: `ℛ_{SP} ⊆ ℂ_-`. -/
theorem regionSP_subset_leftHalfPlane {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : regionSP μ τ ⊆ leftHalfPlane := by
  intro z hz
  have hprob : IsProbabilityMeasure μ :=
    (((isUniformIID_iff μ τ).mp hτ).2.1 1 le_rfl).isProbabilityMeasure
  rw [mem_leftHalfPlane_iff]
  by_contra hnot
  have hre : 0 ≤ z.re := not_lt.mp hnot
  rcases eq_or_lt_of_le hre with hre0 | hre_pos
  · have hzre : z.re = 0 := hre0.symm
    have hden_ne : ∀ t : ℝ, 1 - z * (t : ℂ) ≠ 0 := fun t h ↦ by
      have : (1 - z * (t : ℂ)).re = 0 := by rw [h, Complex.zero_re]
      simp [hzre] at this
    have hnum_ne : ∀ t : ℝ, 1 + z / (1 - z * (t : ℂ)) ≠ 0 := fun t h ↦ by
      have h1 : 1 - z * (t : ℂ) + z = 0 := by
        have := congrArg (· * (1 - z * (t : ℂ))) h
        rwa [zero_mul, add_mul, one_mul, div_mul_cancel₀ _ (hden_ne t)] at this
      have hre1 : (1 - z * (t : ℂ) + z).re = 0 := by rw [h1, Complex.zero_re]
      simp [hzre] at hre1
    let g : ℝ → ℝ := fun t ↦ Real.log ‖1 + z / (1 - z * (t : ℂ))‖
    have hg_symm : ∀ t : ℝ, g (1 - t) = -g t := fun t ↦ by
      have hstar : ∀ s : ℝ, ‖1 + z * (s : ℂ)‖ = ‖1 - z * (s : ℂ)‖ := fun s ↦ by
        have hs : star (1 - z * (s : ℂ)) = 1 + z * (s : ℂ) := by
          apply Complex.ext <;> simp [hzre, Complex.conj_ofReal]
        rw [← hs, norm_star]
      have hratio : ∀ s : ℝ, ‖1 + z / (1 - z * (s : ℂ))‖ =
          ‖1 - z * ((1 - s : ℝ) : ℂ)‖ / ‖1 - z * (s : ℂ)‖ := fun s ↦ by
        have hrew : 1 + z / (1 - z * (s : ℂ)) =
            (1 + z * ((1 - s : ℝ) : ℂ)) / (1 - z * (s : ℂ)) := by
          field_simp [hden_ne s]
          push_cast
          ring
        rw [hrew, norm_div, hstar (1 - s)]
      have hprod : ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ =
          (‖1 + z / (1 - z * (t : ℂ))‖)⁻¹ := by
        rw [hratio (1 - t), hratio t]
        simp only [sub_sub_cancel, inv_div]
      dsimp [g]
      rw [hprod, Real.log_inv]
    obtain ⟨_, hlaw, hind⟩ := (isUniformIID_iff μ τ).mp hτ
    let X : ℕ → Ω → ℝ := fun j ω ↦ g (τ (j + 1) ω)
    let Y : ℕ → Ω → ℝ := fun j ω ↦ g (1 - τ (j + 1) ω)
    have hg_meas : Measurable g := measurable_log_dahlquist z
    have hY_eq : ∀ j ω, Y j ω = -X j ω := fun j ω ↦ hg_symm (τ (j + 1) ω)
    have hX_ind : iIndepFun X μ := hind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hY_ind : iIndepFun Y μ :=
      hind.comp (fun _ t ↦ g (1 - t)) (fun _ ↦ hg_meas.comp (measurable_const.sub measurable_id))
    have hident_j : ∀ j : ℕ, IdentDistrib (X j) (Y j) μ μ := fun j ↦ by
      have hlaw1 : HasLaw (τ (j + 1)) (TauCeti.Probability.uniformMeasure 0 1) μ :=
        hlaw (j + 1) (Nat.succ_pos j)
      have hlaw2 : HasLaw (fun ω ↦ 1 - τ (j + 1) ω) (TauCeti.Probability.uniformMeasure 0 1) μ :=
        measurePreserving_sub_one_uniformMeasure.fun_comp_hasLaw hlaw1
      exact (hlaw1.identDistrib hlaw2).comp hg_meas
    have hpi : IdentDistrib (fun ω j ↦ X j ω) (fun ω j ↦ Y j ω) μ μ :=
      IdentDistrib.pi hident_j hX_ind hY_ind
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, X j ω
    have hsum_meas : ∀ k : ℕ, Measurable fun f : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, f j := fun k ↦
      Finset.measurable_sum (Finset.range k) fun j _ ↦ measurable_pi_apply j
    have hident_S : ∀ k : ℕ, IdentDistrib (S k) (fun ω ↦ -S k ω) μ μ := fun k ↦ by
      have hc := hpi.comp (hsum_meas k)
      have hneg_eq : (fun ω ↦ ∑ j ∈ Finset.range k, Y j ω) = fun ω ↦ -S k ω := by
        ext ω
        simp only [S, hY_eq, Finset.sum_neg_distrib]
      simpa [Function.comp_def, S, hneg_eq] using hc
    have hmeas_ge : ∀ k : ℕ, (1 / 2 : ℝ≥0∞) ≤ μ {ω | 0 ≤ S k ω} := fun k ↦ by
      have heq_pos_neg : μ {ω | 0 ≤ S k ω} = μ {ω | S k ω ≤ 0} := by
        have heq := (hident_S k).measure_mem_eq (measurableSet_Ici (a := (0 : ℝ)))
        simpa [Set.preimage, neg_nonneg] using heq
      have huniv : (Set.univ : Set Ω) ⊆ {ω | 0 ≤ S k ω} ∪ {ω | S k ω ≤ 0} := fun ω _ ↦
        le_total 0 (S k ω)
      have hadd : (1 : ℝ≥0∞) ≤ μ {ω | 0 ≤ S k ω} + μ {ω | S k ω ≤ 0} := by
        calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
          _ ≤ μ ({ω | 0 ≤ S k ω} ∪ {ω | S k ω ≤ 0}) := measure_mono huniv
          _ ≤ μ {ω | 0 ≤ S k ω} + μ {ω | S k ω ≤ 0} := measure_union_le _ _
      rw [← heq_pos_neg, ← two_mul] at hadd
      calc (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * 1 := by simp [one_div]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * μ {ω | 0 ≤ S k ω}) := by gcongr
        _ = μ {ω | 0 ≤ S k ω} := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    have hnorm_S : ∀ k ω, ‖dahlquistIterate τ z k ω‖ = Real.exp (S k ω) := fun k ω ↦ by
      rw [dahlquistIterate_def]
      have hreindex : (∏ j ∈ Finset.Icc 1 k, (1 + z / (1 - z * (τ j ω : ℂ)))) =
          ∏ j ∈ Finset.range k, (1 + z / (1 - z * (τ (j + 1) ω : ℂ))) := by
        refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩, by simp⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
      rw [hreindex, norm_prod]
      dsimp only [S, X, g]
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (Real.exp_log (norm_pos_iff.mpr (hnum_ne (τ (j + 1) ω)))).symm
    have hsub : ∀ k : ℕ, {ω | 0 ≤ S k ω} ⊆ {ω | (1 / 2 : ℝ) ≤ ‖dahlquistIterate τ z k ω - 0‖} :=
      fun k ω hω ↦ by
        rw [Set.mem_ofPred_eq, sub_zero, hnorm_S]
        have h1 : (1 : ℝ) ≤ Real.exp (S k ω) := Real.one_le_exp hω
        linarith
    have hsp := (MeasureTheory.tendstoInMeasure_iff_norm.mp ((mem_regionSP_iff μ τ).mp hz))
      (1 / 2 : ℝ) (by norm_num)
    have hge_half :
        ∀ k : ℕ, (1 / 2 : ℝ≥0∞) ≤ μ {ω | (1 / 2 : ℝ) ≤ ‖dahlquistIterate τ z k ω - 0‖} :=
      fun k ↦ (hmeas_ge k).trans (measure_mono (hsub k))
    have hlim_ge := ge_of_tendsto hsp (Filter.Eventually.of_forall hge_half)
    norm_num at hlim_ge
  · have hzne : z ≠ 0 := by intro h0; subst h0; simp at hre_pos
    have hm_pos : 0 < ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ :=
      integral_log_dahlquistFactor_pos_of_re_pos hτ hre_pos
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae ((mem_regionSP_iff μ τ).mp hz)
    have hevent : ∃ ω,
        Filter.Tendsto (fun k : ℕ ↦
            (∑ j ∈ Finset.range k, Real.log ‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖) / (k : ℝ))
          Filter.atTop (nhds (∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ)) ∧
        (∀ k : ℕ, ‖dahlquistIterate τ z k ω‖ =
          Real.exp (∑ j ∈ Finset.range k, Real.log ‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖)) ∧
        Filter.Tendsto (fun i : ℕ ↦ dahlquistIterate τ z (ns i) ω) Filter.atTop (nhds 0) := by
      have hae := (strong_law_log_dahlquist hτ z).and
        ((norm_dahlquistIterate_eq_exp_sum hτ hzne).and hns_ae)
      exact hae.exists
    obtain ⟨ω, hlim, hnorm, htend0⟩ := hevent
    let m : ℝ := ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ
    let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, Real.log ‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖
    have hS_top : Filter.Tendsto S Filter.atTop Filter.atTop := by
      have hgt : ∀ᶠ k : ℕ in Filter.atTop, m / 2 < S k / (k : ℝ) :=
        hlim (Ioi_mem_nhds (by linarith [hm_pos]))
      have hge1 : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k := Filter.eventually_ge_atTop 1
      have hge : ∀ᶠ k : ℕ in Filter.atTop, (m / 2) * (k : ℝ) ≤ S k := by
        filter_upwards [hgt, hge1] with k hk1 hk2
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk2
        exact (lt_div_iff₀ hkpos).mp hk1 |>.le
      have hm2 : Filter.Tendsto (fun k : ℕ ↦ (m / 2) * (k : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
      exact Filter.tendsto_atTop_mono' Filter.atTop hge hm2
    have hnorm_top : Filter.Tendsto (fun i : ℕ ↦ ‖dahlquistIterate τ z (ns i) ω‖)
        Filter.atTop Filter.atTop := by
      have heq : (fun i : ℕ ↦ ‖dahlquistIterate τ z (ns i) ω‖) = fun i ↦ Real.exp (S (ns i)) := by
        ext i; exact hnorm (ns i)
      rw [heq]
      exact Real.tendsto_exp_atTop.comp (hS_top.comp hns_mono.tendsto_atTop)
    have hnorm_zero : Filter.Tendsto (fun i : ℕ ↦ ‖dahlquistIterate τ z (ns i) ω‖)
        Filter.atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mp htend0
    have hge1 : ∀ᶠ i : ℕ in Filter.atTop, 1 ≤ ‖dahlquistIterate τ z (ns i) ω‖ :=
      hnorm_top (Filter.Ici_mem_atTop 1)
    linarith [ge_of_tendsto hnorm_zero hge1]

/-- Equivalence of asymptotic stability and stability in probability: `ℛ_{AS} = ℛ_{SP}`. -/
theorem regionAS_eq_regionSP {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : regionAS μ τ = regionSP μ τ := by
  refine subset_antisymm (regionAS_subset_regionSP hτ) ?_
  exact (regionSP_subset_leftHalfPlane hτ).trans (leftHalfPlane_subset_regionAS hτ)

/-- The stability in probability region coincides with the open left half-plane: `ℛ_{SP} = ℂ_-`. -/
theorem regionSP_eq_leftHalfPlane {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : regionSP μ τ = leftHalfPlane :=
  subset_antisymm (regionSP_subset_leftHalfPlane hτ)
    ((leftHalfPlane_subset_regionAS hτ).trans (regionAS_subset_regionSP hτ))

/-- The asymptotic stability region coincides with the open left half-plane: `ℛ_{AS} = ℂ_-`. -/
theorem regionAS_eq_leftHalfPlane {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : regionAS μ τ = leftHalfPlane :=
  (regionAS_eq_regionSP hτ).trans (regionSP_eq_leftHalfPlane hτ)

/-- Characterization of `ℛ_{AS}` via the log-expectation criterion. -/
theorem regionAS_eq_log_lt_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) :
    regionAS μ τ = {z : ℂ | ∫ ω, Real.log ‖1 + z / (1 - z * (τ 1 ω : ℂ))‖ ∂μ < 0} := by
  rw [regionAS_eq_leftHalfPlane hτ]
  ext z
  exact (integral_log_dahlquistFactor_lt_zero_iff hτ z).symm

end AsymptoticAndInProbability

section AStabilityComparison

/-- Schemes `(S1)` and `(S2)` are asymptotically A-stable and A-stable in probability,
but not A-stable in the mean-square sense. -/
theorem a_stable_AS_and_SP_not_MS {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) :
    leftHalfPlane ⊆ regionAS μ τ ∧ leftHalfPlane ⊆ regionSP μ τ ∧
      ¬ (leftHalfPlane ⊆ regionMS μ τ) :=
  ⟨(regionAS_eq_leftHalfPlane hτ).symm.subset,
    (regionSP_eq_leftHalfPlane hτ).symm.subset,
    not_leftHalfPlane_subset_regionMS hτ⟩

end AStabilityComparison

section StiffTestProblem

/-- Right-hand side `f(t, x) = -50 (x - cos t)` of the stiff test problem `(T)`. -/
noncomputable def stiffTestRHS (t x : ℝ) : ℝ := -50 * (x - Real.cos t)

/-- Definitional unfolding of `stiffTestRHS`. -/
lemma stiffTestRHS_def (t x : ℝ) : stiffTestRHS t x = -50 * (x - Real.cos t) := by rfl

/-- Exact solution `z(t) = (1 / 2501) (exp(-50 t) + 2500 cos t + 50 sin t)` to `(T)`. -/
noncomputable def stiffTestExact (t : ℝ) : ℝ :=
  (1 / 2501 : ℝ) * (Real.exp (-50 * t) + 2500 * Real.cos t + 50 * Real.sin t)

/-- Definitional unfolding of `stiffTestExact`. -/
lemma stiffTestExact_def (t : ℝ) :
    stiffTestExact t =
      (1 / 2501 : ℝ) * (Real.exp (-50 * t) + 2500 * Real.cos t + 50 * Real.sin t) := by rfl

/-- Initial condition `z(0) = 1` for `stiffTestExact`. -/
@[simp] theorem stiffTestExact_zero : stiffTestExact 0 = 1 := by
  simp [stiffTestExact_def]
  norm_num

/-- `stiffTestExact` satisfies the differential equation `z'(t) = -50 (z(t) - cos t)` on `ℝ`. -/
theorem hasDerivAt_stiffTestExact (t : ℝ) :
    HasDerivAt stiffTestExact (stiffTestRHS t (stiffTestExact t)) t := by
  rw [stiffTestRHS_def, stiffTestExact_def]
  have hfn : stiffTestExact = fun s : ℝ ↦
      (1 / 2501 : ℝ) * (Real.exp (-50 * s) + 2500 * Real.cos s + 50 * Real.sin s) :=
    funext stiffTestExact_def
  rw [hfn]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-50 * s)) (Real.exp (-50 * t) * (-50)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-50 : ℝ) * s) (-50) t := by
      simpa using (hasDerivAt_id' t).const_mul (-50 : ℝ)
    exact hlin.exp
  have hcos : HasDerivAt (fun s : ℝ ↦ 2500 * Real.cos s) (2500 * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul 2500
  have hsin : HasDerivAt (fun s : ℝ ↦ 50 * Real.sin s) (50 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul 50
  refine (((hexp.add hcos).add hsin).const_mul (1 / 2501 : ℝ)).congr_deriv ?_
  ring

end StiffTestProblem

end Papers.arxiv_2404_19059
