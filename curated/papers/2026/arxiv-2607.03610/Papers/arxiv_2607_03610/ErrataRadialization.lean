module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Formalization Note: Second-Order Radialization Remainder

Formalizes concrete counterexamples on genuine carriers (satisfying every standing and local
assumption of `arXiv:2607.03610v1`) together with sharp repaired statements for the second-order
radialization remainder (Section 18):

- `rademacherBoolMeasure`, `integral_rademacherBoolMeasure`: symmetric Rademacher law on `Bool`.
- `radializationRemainder_counterexample`: globally `C^2` function `t ↦ |t| ^ (5 / 2)` with
  `h'(0) = h''(0) = 0` and finite-third-moment Rademacher perturbation whose expected increment
  equals `σ ^ (5 / 2)`, disproving an `O(σ^3)` remainder under `C^2` regularity alone.
- `radialization_littleO_repaired`: sharp `o(σ^2)` remainder under global `C^2` with bounded
  second derivative and finite second moment.
- `radialization_bigO_repaired`: sharp `O(σ^3)` remainder under global `C^2` with globally
  Lipschitz second derivative `D²h` and finite third moment `𝔼[‖η‖^3] < ∞`.
- `radialization_trace_repaired`, `radialization_trace_bigO_repaired`: trace forms on
  `EuclideanSpace ℝ (Fin d)` writing `𝔼[D²h(x)(η, η)] = tr(∇²h(x) 𝔼[η ηᵀ])`.

## Formalization notes

In Section 18 (`Orientation-Free Excitation and Hidden-Manifold Example`), the second-order
radialization lemma assumes only `C^2` regularity near `x` yet writes an `O(σ^3)` remainder.
`radializationRemainder_counterexample` refutes `O(σ^3)` under `C^2` regularity alone, while
`radialization_littleO_repaired` proves `o(σ^2)` under bounded `D²h` and
`radialization_bigO_repaired` proves `O(σ^3)` under globally Lipschitz `D²h` and finite third
moment.
-/

public section

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace Papers.arxiv_2607_03610

/-- Symmetric Rademacher probability measure on `Bool`: `(1/2) δ_true + (1/2) δ_false`. -/
noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `rademacherBoolMeasure`. -/
theorem rademacherBoolMeasure_def :
    rademacherBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

instance instIsProbabilityMeasureRademacherBoolMeasure :
    IsProbabilityMeasure rademacherBoolMeasure where
  measure_univ := by
    simp only [rademacherBoolMeasure_def, one_div, Bool.univ_eq, add_apply, smul_apply,
      MeasurableSpace.measurableSet_top, Measure.dirac_apply', mem_insert_iff, Bool.true_eq_false,
      mem_singleton_iff, or_true, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
      Bool.false_eq_true, or_false]
    exact ENNReal.inv_two_add_inv_two

/-- Integral evaluation against `rademacherBoolMeasure`. -/
@[simp] theorem integral_rademacherBoolMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂rademacherBoolMeasure = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  rw [rademacherBoolMeasure_def, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · norm_num
  · exact Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)
  · exact Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)

private lemma contDiff_two_abs_rpow_five_halves :
    ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ (5 / 2 : ℝ)) ∧
      deriv (fun t : ℝ ↦ |t| ^ (5 / 2 : ℝ)) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦ |t| ^ (5 / 2 : ℝ))) 0 = 0 := by
  let h : ℝ → ℝ := fun t ↦ |t| ^ (5 / 2 : ℝ)
  let h₁ : ℝ → ℝ := fun t ↦ (5 / 2 : ℝ) * t * |t| ^ (1 / 2 : ℝ)
  let h₂ : ℝ → ℝ := fun t ↦ (15 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ)
  have hh₁ : ∀ t : ℝ, HasDerivAt h (h₁ t) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : h =ᶠ[𝓝 t] fun y : ℝ ↦ (-y) ^ (5 / 2 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with y hy
        simp [h, abs_of_neg hy]
      have hneg : 0 < -t := neg_pos.2 ht
      have hd0 := (@Real.hasDerivAt_rpow_const (-t) (5 / 2 : ℝ) (Or.inl hneg.ne')).comp t
        (HasDerivAt.neg (hasDerivAt_id t))
      have hd : HasDerivAt (fun y : ℝ ↦ (-y) ^ (5 / 2 : ℝ))
          ((5 / 2 : ℝ) * (-t) ^ ((5 / 2 : ℝ) - 1) * (-1)) t := hd0
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      have hsplit : (-t) ^ ((5 / 2 : ℝ) - 1) = (-t) * (-t) ^ (1 / 2 : ℝ) := by
        have h12 : ((5 / 2 : ℝ) - 1) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [h12, Real.rpow_add hneg, Real.rpow_one]
      dsimp only [h₁]
      rw [hsplit, abs_of_neg ht]
      ring
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have h0 : h 0 = 0 := by simp [h]
      have h10 : h₁ 0 = 0 := by simp [h₁]
      rw [h0, h10]
      simp only [zero_add, sub_zero, smul_eq_mul, mul_zero]
      have hc : Continuous (fun y : ℝ ↦ |y| ^ (3 / 2 : ℝ)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
      have htend : Tendsto (fun y : ℝ ↦ |y| ^ (3 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (hc.tendsto 0)
      refine Asymptotics.isLittleO_iff.2 fun c hc_pos ↦ ?_
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc_pos)] with y hy
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _), Real.norm_eq_abs]
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have h52 : |y| ^ (5 / 2 : ℝ) = |y| * |y| ^ (3 / 2 : ℝ) := by
          have h12 : (5 / 2 : ℝ) = 1 + (3 / 2 : ℝ) := by norm_num
          rw [h12, Real.rpow_add (abs_pos.2 hy0), Real.rpow_one]
        rw [h52, mul_comm]
        exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
    · have hev : h =ᶠ[𝓝 t] fun y : ℝ ↦ y ^ (5 / 2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht] with y hy
        simp [h, abs_of_pos hy]
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ (5 / 2 : ℝ))
          ((5 / 2 : ℝ) * t ^ ((5 / 2 : ℝ) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.ne')
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      have hsplit : t ^ ((5 / 2 : ℝ) - 1) = t * t ^ (1 / 2 : ℝ) := by
        have h12 : ((5 / 2 : ℝ) - 1) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [h12, Real.rpow_add ht, Real.rpow_one]
      dsimp only [h₁]
      rw [hsplit, abs_of_pos ht]
      ring
  have hh₂ : ∀ t : ℝ, HasDerivAt h₁ (h₂ t) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : h₁ =ᶠ[𝓝 t] fun y : ℝ ↦ -(5 / 2 : ℝ) * (-y) ^ (3 / 2 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with y hy
        have hneg : 0 < -y := neg_pos.2 hy
        have h12 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
        simp only [h₁, abs_of_neg hy]
        rw [h12, Real.rpow_add hneg, Real.rpow_one]
        ring
      have hneg : 0 < -t := neg_pos.2 ht
      have hd : HasDerivAt (fun y : ℝ ↦ -(5 / 2 : ℝ) * (-y) ^ (3 / 2 : ℝ))
          (-(5 / 2 : ℝ) * ((3 / 2 : ℝ) * (-t) ^ ((3 / 2 : ℝ) - 1) * (-1))) t := by
        simpa using ((Real.hasDerivAt_rpow_const (Or.inl hneg.ne')).comp t
          (HasDerivAt.neg (hasDerivAt_id t))).const_mul (-(5 / 2 : ℝ))
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      have h12 : ((3 / 2 : ℝ) - 1) = (1 / 2 : ℝ) := by norm_num
      dsimp only [h₂]
      rw [h12, abs_of_neg ht]
      ring
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have h10 : h₁ 0 = 0 := by simp [h₁]
      have h20 : h₂ 0 = 0 := by simp [h₂]
      rw [h10, h20]
      simp only [zero_add, sub_zero, smul_eq_mul, mul_zero]
      have hc : Continuous (fun y : ℝ ↦ (5 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
      have htend : Tendsto (fun y : ℝ ↦ (5 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (hc.tendsto 0)
      refine Asymptotics.isLittleO_iff.2 fun c hc_pos ↦ ?_
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc_pos)] with y hy
      have hnonneg : 0 ≤ (5 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg y) _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
      calc
        (5 / 2 : ℝ) * |y| * |y| ^ (1 / 2 : ℝ) =
            ((5 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) * |y| := by ring
        _ ≤ c * |y| := mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
    · have hev : h₁ =ᶠ[𝓝 t] fun y : ℝ ↦ (5 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht] with y hy
        have h12 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
        simp only [h₁, abs_of_pos hy]
        rw [h12, Real.rpow_add hy, Real.rpow_one]
        ring
      have hd : HasDerivAt (fun y : ℝ ↦ (5 / 2 : ℝ) * y ^ (3 / 2 : ℝ))
          ((5 / 2 : ℝ) * ((3 / 2 : ℝ) * t ^ ((3 / 2 : ℝ) - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (5 / 2 : ℝ)
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      have h12 : ((3 / 2 : ℝ) - 1) = (1 / 2 : ℝ) := by norm_num
      dsimp only [h₂]
      rw [h12, abs_of_pos ht]
      ring
  have hderiv_eq : deriv h = h₁ := funext fun t ↦ (hh₁ t).deriv
  have hderiv2_eq : deriv h₁ = h₂ := funext fun t ↦ (hh₂ t).deriv
  have hh₂_cont : Continuous h₂ :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
  have hh₁_c1 : ContDiff ℝ 1 h₁ :=
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hh₂ t).differentiableAt, hderiv2_eq ▸ hh₂_cont⟩
  have hh_c2 : ContDiff ℝ 2 h :=
    (contDiff_succ_iff_deriv (n := 1)).2
      ⟨fun t ↦ (hh₁ t).differentiableAt, by simp, hderiv_eq ▸ hh₁_c1⟩
  refine ⟨hh_c2, ?_, ?_⟩
  · rw [hderiv_eq]; simp [h₁]
  · rw [hderiv_eq, hderiv2_eq]; simp [h₂]

/-- Counterexample to the `O(σ^3)` second-order radialization remainder claim under `C^2`
regularity alone: on `ℝ` (`d = 1`) with symmetric Rademacher perturbation
`η(true) = 1, η(false) = -1` and `h(t) = |t| ^ (5 / 2)`, `h` is globally `C^2` with
`h'(0) = h''(0) = 0`, `η` is orientation-free with finite third moment, yet
`𝔼[h(0 + σ η) - h(0)] = σ ^ (5 / 2)` for `σ > 0`, which is not `O(σ^3)` as `σ → 0^+`. -/
theorem radializationRemainder_counterexample :
    ∃ (ℙ : Measure Bool) (_ : IsProbabilityMeasure ℙ) (η : Bool → ℝ) (h : ℝ → ℝ),
      ContDiff ℝ 2 h ∧
      deriv h 0 = 0 ∧
      deriv (deriv h) 0 = 0 ∧
      ∫ b, η b ∂ℙ = 0 ∧
      ∫ b, η b * η b ∂ℙ = 1 ∧
      Integrable (fun b ↦ |η b| ^ 3) ℙ ∧
      (∀ σ > 0, ∫ b, (h (0 + σ * η b) - h 0) ∂ℙ = σ ^ (5 / 2 : ℝ)) ∧
      ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun σ ↦ ∫ b, (h (0 + σ * η b) - h 0) ∂ℙ -
          (σ ^ 2 / 2) * (deriv (deriv h) 0 * ∫ b, η b * η b ∂ℙ))
        (fun σ ↦ σ ^ 3) := by
  let η : Bool → ℝ := fun b ↦ if b then 1 else -1
  let h : ℝ → ℝ := fun t ↦ |t| ^ (5 / 2 : ℝ)
  obtain ⟨hh_c2, hd1, hd2⟩ := contDiff_two_abs_rpow_five_halves
  have hint_eq : ∀ σ > 0,
      ∫ b, (h (0 + σ * η b) - h 0) ∂rademacherBoolMeasure = σ ^ (5 / 2 : ℝ) := by
    intro σ hσ
    rw [integral_rademacherBoolMeasure]
    dsimp only [η, h]
    simp [abs_of_pos hσ]
    ring
  refine ⟨rademacherBoolMeasure, inferInstance, η, h, hh_c2, hd1, hd2, ?_, ?_, ?_, hint_eq, ?_⟩
  · rw [integral_rademacherBoolMeasure]; dsimp [η]; norm_num
  · rw [integral_rademacherBoolMeasure]; dsimp [η]; norm_num
  · exact Integrable.of_finite
  · intro hO
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.1 hO
    let M : ℝ := max c 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    let δ : ℝ := 1 / (M + 1) ^ 2
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨σ, hσ_ev, hσ_mem⟩ := (hc.and (Ioc_mem_nhdsGT hδ_pos)).exists
    have hσ_pos : 0 < σ := hσ_mem.1
    have hσ_le : σ ≤ δ := hσ_mem.2
    rw [hint_eq σ hσ_pos, hd2] at hσ_ev
    simp only [zero_mul, mul_zero, sub_zero] at hσ_ev
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hσ_pos.le _),
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hσ_pos.le 3)] at hσ_ev
    have hle_M : σ ^ (5 / 2 : ℝ) ≤ M * σ ^ 3 :=
      hσ_ev.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg hσ_pos.le 3))
    have hpow_eq : σ ^ (5 / 2 : ℝ) = σ ^ 2 * σ ^ (1 / 2 : ℝ) := by
      have h12 : (5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) := by norm_num
      rw [h12, Real.rpow_add hσ_pos, Real.rpow_two]
    have hpow3_eq : σ ^ 3 = (σ ^ 2 * σ ^ (1 / 2 : ℝ)) * σ ^ (1 / 2 : ℝ) := by
      have hsq : σ ^ (1 / 2 : ℝ) * σ ^ (1 / 2 : ℝ) = σ := by
        rw [← Real.rpow_add hσ_pos]
        norm_num
      calc
        σ ^ 3 = σ ^ 2 * σ := by ring
        _ = σ ^ 2 * (σ ^ (1 / 2 : ℝ) * σ ^ (1 / 2 : ℝ)) := by rw [hsq]
        _ = (σ ^ 2 * σ ^ (1 / 2 : ℝ)) * σ ^ (1 / 2 : ℝ) := by ring
    have hpos_fac : 0 < σ ^ 2 * σ ^ (1 / 2 : ℝ) :=
      mul_pos (pow_pos hσ_pos 2) (Real.rpow_pos_of_pos hσ_pos _)
    rw [hpow_eq, hpow3_eq] at hle_M
    have h1_le : 1 ≤ M * σ ^ (1 / 2 : ℝ) := by
      have hle' : 1 * (σ ^ 2 * σ ^ (1 / 2 : ℝ)) ≤
          (M * σ ^ (1 / 2 : ℝ)) * (σ ^ 2 * σ ^ (1 / 2 : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_right hle' hpos_fac
    have hsqrt_le : σ ^ (1 / 2 : ℝ) ≤ 1 / (M + 1) := by
      have hδ_eq : δ = (1 / (M + 1)) ^ 2 := by
        dsimp only [δ]
        rw [div_pow, one_pow]
      rw [hδ_eq] at hσ_le
      have hle_sq : σ ^ (1 / 2 : ℝ) ≤ ((1 / (M + 1)) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hσ_pos.le hσ_le (by norm_num)
      have hsimp : ((1 / (M + 1)) ^ 2) ^ (1 / 2 : ℝ) = 1 / (M + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hM_lt : M * σ ^ (1 / 2 : ℝ) < 1 := by
      have h1 : M * σ ^ (1 / 2 : ℝ) ≤ M * (1 / (M + 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hM_pos.le
      have h2 : M * (1 / (M + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith
      linarith
    linarith

private lemma clm_bilin_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ} (hT : ‖T‖ ≤ M) (u : E) :
    ‖T u u‖ ≤ M * ‖u‖ ^ 2 := by
  calc
    ‖T u u‖ ≤ ‖T u‖ * ‖u‖ := (T u).le_opNorm u
    _ ≤ (‖T‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg u)
    _ ≤ (M * ‖u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (norm_nonneg u)) (norm_nonneg u)
    _ = M * ‖u‖ ^ 2 := by ring

private lemma integral_one_sub : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s * s / 2) (1 - t) t :=
    fun t _ ↦ ((hasDerivAt_id t).sub
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)).congr_deriv
      (by simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma taylor_second_order_integral_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (hh_c2 : ContDiff ℝ 2 h) (x u : E) (σ : ℝ) :
    h (x + σ • u) - h x - σ * fderiv ℝ h x u -
      (σ ^ 2 / 2) * fderiv ℝ (fderiv ℝ h) x u u =
    σ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) *
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
        fderiv ℝ (fderiv ℝ h) x u u) := by
  let v : E := σ • u
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using (hasDerivAt_id t).smul_const v |>.const_add x
  have hf1 : ContDiff ℝ 1 (fderiv ℝ h) := hh_c2.fderiv_right (m := 1) le_rfl
  have hg1 : ∀ t : ℝ, HasDerivAt (fun s ↦ fderiv ℝ h (γ s) v)
      (fderiv ℝ (fderiv ℝ h) (γ t) v v) t := by
    intro t
    have hfd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (γ t)) (γ t) :=
      (hf1.differentiable (by decide) (γ t)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      (hfd.comp_hasDerivAt t (hγ t))
  let F : ℝ → ℝ := fun t ↦ h (γ t) + (1 - t) * fderiv ℝ h (γ t) v
  have hF : ∀ t : ℝ, HasDerivAt F
      ((1 - t) * fderiv ℝ (fderiv ℝ h) (γ t) v v) t := by
    intro t
    have h0 : HasDerivAt (fun s ↦ h (γ s)) (fderiv ℝ h (γ t) v) t :=
      (hh_c2.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact (h0.add (h1t.mul (hg1 t))).congr_deriv (by ring)
  have hcont_f2 : Continuous (fderiv ℝ (fderiv ℝ h)) := hf1.continuous_fderiv (by decide)
  have hcont_integrand : Continuous (fun t : ℝ ↦ (1 - t) * fderiv ℝ (fderiv ℝ h) (γ t) v v) := by
    refine (continuous_const.sub continuous_id).mul ?_
    have hcont_γ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact ((hcont_f2.comp hcont_γ).clm_apply continuous_const).clm_apply continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ h) (γ t) v v = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      (hcont_integrand.intervalIntegrable 0 1)
  have hF_sub : F 1 - F 0 = h (x + σ • u) - h x - σ * fderiv ℝ h x u := by
    simp only [F, γ, v, one_smul, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_mul]
    rw [(fderiv ℝ h x).map_smul σ u, smul_eq_mul]
    ring
  have hscale : ∀ t : ℝ, (1 - t) * fderiv ℝ (fderiv ℝ h) (γ t) v v =
      σ ^ 2 * ((1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u) := by
    intro t
    simp only [γ, v, smul_smul]
    rw [(fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u)).map_smul σ u,
      smul_apply,
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u).map_smul σ u,
      smul_eq_mul, smul_eq_mul]
    ring
  have hconst_int : ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ h) x u u =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x u u := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u) volume 0 1 := by
    refine ((continuous_const.sub continuous_id).mul ?_).intervalIntegrable 0 1
    have hcont_arg : Continuous (fun t : ℝ ↦ x + (t * σ) • u) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact ((hcont_f2.comp hcont_arg).clm_apply continuous_const).clm_apply continuous_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * fderiv ℝ (fderiv ℝ h) x u u) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  rw [hF_sub] at hftc
  simp_rw [hscale, intervalIntegral.integral_const_mul] at hftc
  rw [← hftc]
  have hsub_int : ∫ t in (0 : ℝ)..1, (1 - t) *
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u) =
      (∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u) -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x u u := by
    have hfun : (fun t : ℝ ↦ (1 - t) *
        (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u)) =
        fun t : ℝ ↦ (1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
          (1 - t) * fderiv ℝ (fderiv ℝ h) x u u := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_sub hint1 hint2, hconst_int]
  rw [hsub_int]
  ring

private lemma aestronglyMeasurable_radialRemainder {E Ω : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ : Measure Ω) (h : E → ℝ) (hh_c2 : ContDiff ℝ 2 h) (x : E)
    (η : Ω → E) (hη_meas : AEStronglyMeasurable η ℙ) (σ : ℝ) :
    AEStronglyMeasurable (fun ω ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • η ω) (η ω) (η ω) -
        fderiv ℝ (fderiv ℝ h) x (η ω) (η ω))) ℙ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) x
  let W : ℝ → E → ℝ := fun σ u ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
    (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - B u u)
  change AEStronglyMeasurable (fun ω ↦ W σ (η ω)) ℙ
  by_cases hσ : σ = 0
  · subst hσ
    have h0 : (fun ω ↦ W 0 (η ω)) = 0 := by ext ω; simp [W, B]
    rw [h0]
    exact aestronglyMeasurable_zero
  · have hfn : (fun ω ↦ W σ (η ω)) = fun ω ↦ (σ ^ 2)⁻¹ *
        (h (x + σ • η ω) - h x - σ * fderiv ℝ h x (η ω) - (σ ^ 2 / 2) * B (η ω) (η ω)) := by
      ext ω
      have hid := taylor_second_order_integral_remainder h hh_c2 x (η ω) σ
      change h (x + σ • η ω) - h x - σ * fderiv ℝ h x (η ω) -
        (σ ^ 2 / 2) * B (η ω) (η ω) = σ ^ 2 * W σ (η ω) at hid
      rw [hid, inv_mul_cancel_left₀ (pow_ne_zero 2 hσ)]
    rw [hfn]
    have hcont_shift : Continuous (fun y : E ↦ h (x + σ • y)) :=
      hh_c2.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))
    have hterm1 : AEStronglyMeasurable (fun ω ↦ h (x + σ • η ω) - h x) ℙ :=
      (hcont_shift.comp_aestronglyMeasurable hη_meas).sub aestronglyMeasurable_const
    have hterm2 : AEStronglyMeasurable (fun ω ↦ σ * fderiv ℝ h x (η ω)) ℙ :=
      ((fderiv ℝ h x).continuous.comp_aestronglyMeasurable hη_meas).const_mul σ
    have hB_meas : AEStronglyMeasurable (fun ω ↦ B (η ω) (η ω)) ℙ :=
      (B.isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk continuous_id)).comp_aestronglyMeasurable hη_meas
    exact ((hterm1.sub hterm2).sub (hB_meas.const_mul (σ ^ 2 / 2))).const_mul (σ ^ 2)⁻¹

/-- Sharp repaired second-order radialization expansion (`o(σ^2)` form): under global `C^2`
regularity with bounded second derivative `‖D²h(y)‖ ≤ M` and finite second moment
`𝔼[‖η‖^2] < ∞`, an orientation-free perturbation (`𝔼[η] = 0`) satisfies
`𝔼[h(x + σ η) - h(x)] = (σ^2 / 2) 𝔼[D²h(x)(η, η)] + o(σ^2)` as `σ → 0`. -/
theorem radialization_littleO_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    (h : E → ℝ) (x : E)
    (hh_c2 : ContDiff ℝ 2 h)
    (hh_bdd : ∃ M : ℝ, ∀ y : E, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ M)
    (η : Ω → E) (hη_meas : AEStronglyMeasurable η ℙ)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) ℙ)
    (hη_mean : ∫ ω, η ω ∂ℙ = 0) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun σ : ℝ ↦ (∫ ω, (h (x + σ • η ω) - h x) ∂ℙ) -
        (σ ^ 2 / 2) * ∫ ω, fderiv ℝ (fderiv ℝ h) x (η ω) (η ω) ∂ℙ)
      (fun σ : ℝ ↦ σ ^ 2) := by
  obtain ⟨M, hM⟩ := hh_bdd
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ y : E, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ M' :=
    fun y ↦ (hM y).trans (le_max_left M 0)
  have hη_int : Integrable η ℙ := by
    refine (hη_sq.add (integrable_const (1 : ℝ))).mono' hη_meas ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hn : 0 ≤ ‖η ω‖ := norm_nonneg (η ω)
    change ‖η ω‖ ≤ ‖η ω‖ ^ 2 + 1
    nlinarith
  let B : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) x
  have hB_meas : AEStronglyMeasurable (fun ω ↦ B (η ω) (η ω)) ℙ :=
    (B.isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)).comp_aestronglyMeasurable hη_meas
  have hB_int : Integrable (fun ω ↦ B (η ω) (η ω)) ℙ := by
    refine (hη_sq.const_mul ‖B‖).mono' hB_meas ?_
    exact Eventually.of_forall fun ω ↦ clm_bilin_norm_le B le_rfl (η ω)
  let W : ℝ → E → ℝ := fun σ u ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
    (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u)
  have hW_bound : ∀ σ u, ‖W σ u‖ ≤ M' * ‖u‖ ^ 2 := by
    intro σ u
    have hnorm : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) * (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
          fderiv ℝ (fderiv ℝ h) x u u)‖ ≤ (1 - t) * (2 * M' * ‖u‖ ^ 2) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht0]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      have h1 : ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u‖ ≤ M' * ‖u‖ ^ 2 :=
        clm_bilin_norm_le _ (hM' _) u
      have h2 : ‖fderiv ℝ (fderiv ℝ h) x u u‖ ≤ M' * ‖u‖ ^ 2 :=
        clm_bilin_norm_le _ (hM' x) u
      calc
        ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u‖
            ≤ ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u‖ +
              ‖fderiv ℝ (fderiv ℝ h) x u u‖ := norm_sub_le _ _
        _ ≤ M' * ‖u‖ ^ 2 + M' * ‖u‖ ^ 2 := add_le_add h1 h2
        _ = 2 * M' * ‖u‖ ^ 2 := by ring
    have hint_bound : ∫ t in (0 : ℝ)..1, (1 - t) * (2 * M' * ‖u‖ ^ 2) = M' * ‖u‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub]
      ring
    calc
      ‖W σ u‖ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (2 * M' * ‖u‖ ^ 2) :=
        intervalIntegral.norm_integral_le_of_norm_le (zero_le_one : (0 : ℝ) ≤ 1)
          (Eventually.of_forall fun t ht ↦
            hnorm t (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
      _ = M' * ‖u‖ ^ 2 := hint_bound
  have hW_meas : ∀ σ : ℝ, AEStronglyMeasurable (fun ω ↦ W σ (η ω)) ℙ :=
    fun σ ↦ aestronglyMeasurable_radialRemainder ℙ h hh_c2 x η hη_meas σ
  have hW_tendsto : ∀ u : E, Tendsto (fun σ : ℝ ↦ W σ u) (𝓝 0) (𝓝 0) := by
    intro u
    have hf1 : ContDiff ℝ 1 (fderiv ℝ h) := hh_c2.fderiv_right (m := 1) le_rfl
    have hcont_f2 : Continuous (fderiv ℝ (fderiv ℝ h)) := hf1.continuous_fderiv (by decide)
    have hint_meas : ∀ σ : ℝ, AEStronglyMeasurable
        (fun t : ℝ ↦ (1 - t) *
          (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u))
        (volume.restrict (Set.uIoc 0 1)) := by
      intro σ
      refine ((continuous_const.sub continuous_id).mul ?_).aestronglyMeasurable
      have hcont_arg : Continuous (fun t : ℝ ↦ x + (t * σ) • u) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact (((hcont_f2.comp hcont_arg).clm_apply continuous_const).clm_apply
        continuous_const).sub continuous_const
    have hbound : ∀ σ : ℝ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        ‖(1 - t) * (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
          fderiv ℝ (fderiv ℝ h) x u u)‖ ≤ 2 * M' * ‖u‖ ^ 2 := by
      intro σ
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      have ht1 : 1 - t ≤ 1 := sub_le_self 1 ht.1.le
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht0]
      have hsub : ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
          fderiv ℝ (fderiv ℝ h) x u u‖ ≤ 2 * M' * ‖u‖ ^ 2 := by
        calc
          ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u‖
              ≤ ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u‖ +
                ‖fderiv ℝ (fderiv ℝ h) x u u‖ := norm_sub_le _ _
          _ ≤ M' * ‖u‖ ^ 2 + M' * ‖u‖ ^ 2 :=
            add_le_add (clm_bilin_norm_le _ (hM' _) u) (clm_bilin_norm_le _ (hM' x) u)
          _ = 2 * M' * ‖u‖ ^ 2 := by ring
      calc
        (1 - t) * ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
            fderiv ℝ (fderiv ℝ h) x u u‖
            ≤ 1 * (2 * M' * ‖u‖ ^ 2) := mul_le_mul ht1 hsub (norm_nonneg _) zero_le_one
        _ = 2 * M' * ‖u‖ ^ 2 := one_mul _
    have hpt : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        Tendsto (fun σ : ℝ ↦ (1 - t) *
          (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u))
        (𝓝 0) (𝓝 0) := by
      refine Eventually.of_forall fun t _ ↦ ?_
      have harg : Tendsto (fun σ : ℝ ↦ x + (t * σ) • u) (𝓝 0) (𝓝 x) := by
        have hc : Continuous (fun σ : ℝ ↦ x + (t * σ) • u) :=
          continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
        simpa using (hc.tendsto 0)
      have hf2t : Tendsto (fun σ : ℝ ↦ fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u)
          (𝓝 0) (𝓝 (fderiv ℝ (fderiv ℝ h) x u u)) := by
        have hc : Continuous (fun T : E →L[ℝ] E →L[ℝ] ℝ ↦ T u u) :=
          (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).continuous
        exact (hc.tendsto _).comp ((hcont_f2.tendsto x).comp harg)
      have hsub0 : Tendsto (fun σ : ℝ ↦
          fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u)
          (𝓝 0) (𝓝 0) := by
        simpa [sub_self] using hf2t.sub_const (fderiv ℝ (fderiv ℝ h) x u u)
      simpa [mul_zero] using (tendsto_const_nhds (x := 1 - t)).mul hsub0
    have htend_int := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * M' * ‖u‖ ^ 2) (Eventually.of_forall hint_meas)
      (Eventually.of_forall hbound) intervalIntegrable_const hpt
    simpa [W] using htend_int
  have houter_tendsto : Tendsto (fun σ : ℝ ↦ ∫ ω, W σ (η ω) ∂ℙ) (𝓝 0) (𝓝 0) := by
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ M' * ‖η ω‖ ^ 2) (Eventually.of_forall hW_meas)
      (Eventually.of_forall fun σ ↦ Eventually.of_forall fun ω ↦ hW_bound σ (η ω))
      (hη_sq.const_mul M') (Eventually.of_forall fun ω ↦ hW_tendsto (η ω))
    simpa using htend
  have hident : ∀ σ : ℝ,
      (∫ ω, (h (x + σ • η ω) - h x) ∂ℙ) -
        (σ ^ 2 / 2) * ∫ ω, B (η ω) (η ω) ∂ℙ =
      σ ^ 2 * ∫ ω, W σ (η ω) ∂ℙ := by
    intro σ
    have hW_int : Integrable (fun ω ↦ W σ (η ω)) ℙ :=
      (hη_sq.const_mul M').mono' (hW_meas σ) (Eventually.of_forall fun ω ↦ hW_bound σ (η ω))
    have h1_int : Integrable (fun ω ↦ σ * fderiv ℝ h x (η ω)) ℙ :=
      ((fderiv ℝ h x).integrable_comp hη_int).const_mul σ
    have h2_int : Integrable (fun ω ↦ (σ ^ 2 / 2) * B (η ω) (η ω)) ℙ :=
      hB_int.const_mul (σ ^ 2 / 2)
    have h3_int : Integrable (fun ω ↦ σ ^ 2 * W σ (η ω)) ℙ :=
      hW_int.const_mul (σ ^ 2)
    have hfun : (fun ω ↦ h (x + σ • η ω) - h x) =
        fun ω ↦ (σ * fderiv ℝ h x (η ω) + (σ ^ 2 / 2) * B (η ω) (η ω)) +
          σ ^ 2 * W σ (η ω) := by
      ext ω
      have hid := taylor_second_order_integral_remainder h hh_c2 x (η ω) σ
      change h (x + σ • η ω) - h x - σ * fderiv ℝ h x (η ω) -
        (σ ^ 2 / 2) * B (η ω) (η ω) = σ ^ 2 * W σ (η ω) at hid
      linarith
    rw [hfun,
      integral_add (f := fun ω ↦ σ * fderiv ℝ h x (η ω) + (σ ^ 2 / 2) * B (η ω) (η ω))
        (g := fun ω ↦ σ ^ 2 * W σ (η ω)) (h1_int.add h2_int) h3_int,
      integral_add (f := fun ω ↦ σ * fderiv ℝ h x (η ω))
        (g := fun ω ↦ (σ ^ 2 / 2) * B (η ω) (η ω)) h1_int h2_int,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (fderiv ℝ h x).integral_comp_comm hη_int, hη_mean, map_zero, mul_zero, zero_add]
    ring
  have hident_fun :
      (fun σ : ℝ ↦ (∫ ω, (h (x + σ • η ω) - h x) ∂ℙ) -
        (σ ^ 2 / 2) * ∫ ω, B (η ω) (η ω) ∂ℙ) =
      fun σ : ℝ ↦ σ ^ 2 * ∫ ω, W σ (η ω) ∂ℙ := funext hident
  rw [hident_fun]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [houter_tendsto.eventually (Metric.ball_mem_nhds 0 hc)] with σ hσ
  rw [Real.dist_eq, sub_zero] at hσ
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ.le (norm_nonneg (σ ^ 2))

/-- Sharp repaired second-order radialization expansion (`O(σ^3)` form): under global `C^2`
regularity with globally Lipschitz second derivative `‖D²h(y₁) - D²h(y₂)‖ ≤ L ‖y₁ - y₂‖` and
finite third moment `𝔼[‖η‖^3] < ∞`, an orientation-free perturbation (`𝔼[η] = 0`) satisfies
`𝔼[h(x + σ η) - h(x)] = (σ^2 / 2) 𝔼[D²h(x)(η, η)] + O(σ^3)` as `σ → 0`. -/
theorem radialization_bigO_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    (h : E → ℝ) (x : E)
    (hh_c2 : ContDiff ℝ 2 h)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hh_lip : ∀ y₁ y₂ : E, ‖fderiv ℝ (fderiv ℝ h) y₁ - fderiv ℝ (fderiv ℝ h) y₂‖ ≤ L * ‖y₁ - y₂‖)
    (η : Ω → E) (hη_meas : AEStronglyMeasurable η ℙ)
    (hη_cube : Integrable (fun ω ↦ ‖η ω‖ ^ 3) ℙ)
    (hη_mean : ∫ ω, η ω ∂ℙ = 0) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun σ : ℝ ↦ (∫ ω, (h (x + σ • η ω) - h x) ∂ℙ) -
        (σ ^ 2 / 2) * ∫ ω, fderiv ℝ (fderiv ℝ h) x (η ω) (η ω) ∂ℙ)
      (fun σ : ℝ ↦ σ ^ 3) := by
  have hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) ℙ := by
    refine (hη_cube.add (integrable_const (1 : ℝ))).mono'
      ((hη_meas.norm).pow 2) (Eventually.of_forall fun ω ↦ ?_)
    have hn : 0 ≤ ‖η ω‖ := norm_nonneg (η ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖η ω‖ ^ 2 ≤ ‖η ω‖ ^ 3 + 1
    nlinarith [sq_nonneg (‖η ω‖ - 1)]
  have hη_int : Integrable η ℙ := by
    refine (hη_sq.add (integrable_const (1 : ℝ))).mono' hη_meas (Eventually.of_forall fun ω ↦ ?_)
    have hn : 0 ≤ ‖η ω‖ := norm_nonneg (η ω)
    change ‖η ω‖ ≤ ‖η ω‖ ^ 2 + 1
    nlinarith
  let B : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) x
  have hB_meas : AEStronglyMeasurable (fun ω ↦ B (η ω) (η ω)) ℙ :=
    (B.isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)).comp_aestronglyMeasurable hη_meas
  have hB_int : Integrable (fun ω ↦ B (η ω) (η ω)) ℙ := by
    refine (hη_sq.const_mul ‖B‖).mono' hB_meas ?_
    exact Eventually.of_forall fun ω ↦ clm_bilin_norm_le B le_rfl (η ω)
  let W : ℝ → E → ℝ := fun σ u ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
    (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - B u u)
  have hW_bound : ∀ σ u, ‖W σ u‖ ≤ (L * |σ| / 2) * ‖u‖ ^ 3 := by
    intro σ u
    have hnorm : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) * (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - B u u)‖ ≤
          (1 - t) * (L * |σ| * ‖u‖ ^ 3) := by
      intro t ht
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have ht_ge : 0 ≤ t := ht.1.le
      have ht_le : t ≤ 1 := ht.2
      have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht_le
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht0]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      have hsub_bilin :
          fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - B u u =
            (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) - B) u u := rfl
      rw [hsub_bilin]
      have hlip_pt : ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) - B‖ ≤ L * (|σ| * ‖u‖) := by
        calc
          ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) - B‖
              ≤ L * ‖(x + (t * σ) • u) - x‖ := hh_lip _ x
          _ = L * ‖(t * σ) • u‖ := by simp [add_sub_cancel_left]
          _ = L * (|t| * |σ| * ‖u‖) := by rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
          _ ≤ L * (1 * |σ| * ‖u‖) := by
            gcongr
            rwa [abs_of_nonneg ht_ge]
          _ = L * (|σ| * ‖u‖) := by ring
      calc
        ‖(fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) - B) u u‖
            ≤ (L * (|σ| * ‖u‖)) * ‖u‖ ^ 2 := clm_bilin_norm_le _ hlip_pt u
        _ = L * |σ| * ‖u‖ ^ 3 := by ring
    have hint_bound :
        ∫ t in (0 : ℝ)..1, (1 - t) * (L * |σ| * ‖u‖ ^ 3) = (L * |σ| / 2) * ‖u‖ ^ 3 := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub]
      ring
    calc
      ‖W σ u‖ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (L * |σ| * ‖u‖ ^ 3) :=
        intervalIntegral.norm_integral_le_of_norm_le (zero_le_one : (0 : ℝ) ≤ 1)
          (Eventually.of_forall fun t ht ↦
            hnorm t (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
      _ = (L * |σ| / 2) * ‖u‖ ^ 3 := hint_bound
  have hW_meas : ∀ σ : ℝ, AEStronglyMeasurable (fun ω ↦ W σ (η ω)) ℙ :=
    fun σ ↦ aestronglyMeasurable_radialRemainder ℙ h hh_c2 x η hη_meas σ
  have hident : ∀ σ : ℝ,
      (∫ ω, (h (x + σ • η ω) - h x) ∂ℙ) - (σ ^ 2 / 2) * ∫ ω, B (η ω) (η ω) ∂ℙ =
        σ ^ 2 * ∫ ω, W σ (η ω) ∂ℙ := by
    intro σ
    have hW_int : Integrable (fun ω ↦ W σ (η ω)) ℙ :=
      (hη_cube.const_mul (L * |σ| / 2)).mono' (hW_meas σ)
        (Eventually.of_forall fun ω ↦ hW_bound σ (η ω))
    have h1_int : Integrable (fun ω ↦ σ * fderiv ℝ h x (η ω)) ℙ :=
      ((fderiv ℝ h x).integrable_comp hη_int).const_mul σ
    have h2_int : Integrable (fun ω ↦ (σ ^ 2 / 2) * B (η ω) (η ω)) ℙ :=
      hB_int.const_mul (σ ^ 2 / 2)
    have h3_int : Integrable (fun ω ↦ σ ^ 2 * W σ (η ω)) ℙ := hW_int.const_mul (σ ^ 2)
    have hfun : (fun ω ↦ h (x + σ • η ω) - h x) =
        fun ω ↦ (σ * fderiv ℝ h x (η ω) + (σ ^ 2 / 2) * B (η ω) (η ω)) +
          σ ^ 2 * W σ (η ω) := by
      ext ω
      have hid := taylor_second_order_integral_remainder h hh_c2 x (η ω) σ
      change h (x + σ • η ω) - h x - σ * fderiv ℝ h x (η ω) -
        (σ ^ 2 / 2) * B (η ω) (η ω) = σ ^ 2 * W σ (η ω) at hid
      linarith
    rw [hfun,
      integral_add (f := fun ω ↦ σ * fderiv ℝ h x (η ω) + (σ ^ 2 / 2) * B (η ω) (η ω))
        (g := fun ω ↦ σ ^ 2 * W σ (η ω)) (h1_int.add h2_int) h3_int,
      integral_add (f := fun ω ↦ σ * fderiv ℝ h x (η ω))
        (g := fun ω ↦ (σ ^ 2 / 2) * B (η ω) (η ω)) h1_int h2_int,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (fderiv ℝ h x).integral_comp_comm hη_int, hη_mean, map_zero, mul_zero, zero_add]
    ring
  let C : ℝ := (L / 2) * ∫ ω, ‖η ω‖ ^ 3 ∂ℙ
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg hL_nonneg zero_le_two)
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (η ω)) 3)
  refine Asymptotics.isBigO_iff.2 ⟨C, Eventually.of_forall fun σ ↦ ?_⟩
  rw [hident σ]
  have hint_W_le : ‖∫ ω, W σ (η ω) ∂ℙ‖ ≤ (L * |σ| / 2) * ∫ ω, ‖η ω‖ ^ 3 ∂ℙ := by
    calc
      ‖∫ ω, W σ (η ω) ∂ℙ‖ ≤ ∫ ω, ‖W σ (η ω)‖ ∂ℙ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (L * |σ| / 2) * ‖η ω‖ ^ 3 ∂ℙ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hη_cube.const_mul (L * |σ| / 2)) (Eventually.of_forall fun ω ↦ hW_bound σ (η ω))
      _ = (L * |σ| / 2) * ∫ ω, ‖η ω‖ ^ 3 ∂ℙ := integral_const_mul _ _
  simp only [norm_mul, Real.norm_eq_abs, abs_pow]
  calc
    |σ| ^ 2 * |∫ ω, W σ (η ω) ∂ℙ| ≤ |σ| ^ 2 * ((L * |σ| / 2) * ∫ ω, ‖η ω‖ ^ 3 ∂ℙ) :=
      mul_le_mul_of_nonneg_left hint_W_le (sq_nonneg _)
    _ = C * |σ| ^ 3 := by dsimp [C]; ring

/-- Hessian matrix `D²h(x)(e_i, e_j)` in the standard basis of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hessianMatrix {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ j)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix h x = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix h x i j =
      fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by rfl

/-- Second-moment / covariance matrix `∫ η_i η_j dℙ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def covMatrix {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℙ : Measure Ω) (η : Ω → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, η ω i * η ω j ∂ℙ

/-- Definitional unfolding of `covMatrix`. -/
theorem covMatrix_def {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℙ : Measure Ω) (η : Ω → EuclideanSpace ℝ (Fin d)) :
    covMatrix ℙ η = Matrix.of fun i j ↦ ∫ ω, η ω i * η ω j ∂ℙ := by rfl

/-- Entrywise evaluation of `covMatrix`. -/
@[simp, grind =]
theorem covMatrix_apply {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℙ : Measure Ω) (η : Ω → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    covMatrix ℙ η i j = ∫ ω, η ω i * η ω j ∂ℙ := by rfl

private lemma expectation_secondDeriv_eq_trace_cov {d : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (η : Ω → EuclideanSpace ℝ (Fin d)) (hη_meas : AEStronglyMeasurable η ℙ)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) ℙ) :
    ∫ ω, fderiv ℝ (fderiv ℝ h) x (η ω) (η ω) ∂ℙ =
      Matrix.trace (hessianMatrix h x * covMatrix ℙ η) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ h) x
  have hexpand : ∀ ω : Ω, B (η ω) (η ω) =
      ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j) := by
    intro ω
    have hη_eq : η ω = ∑ i : Fin d, η ω i • e i := (e.sum_repr (η ω)).symm
    conv_lhs =>
      arg 1
      rw [hη_eq]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply]
    conv_lhs =>
      arg 2
      rw [hη_eq]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hij_int : ∀ i j : Fin d, Integrable (fun ω ↦ η ω i * η ω j) ℙ := by
    intro i j
    have hi_meas : AEStronglyMeasurable (fun ω ↦ η ω i) ℙ :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable hη_meas
    have hj_meas : AEStronglyMeasurable (fun ω ↦ η ω j) ℙ :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_aestronglyMeasurable hη_meas
    refine hη_sq.mono' (hi_meas.mul hj_meas) ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hi_le : |η ω i| ≤ ‖η ω‖ := PiLp.norm_apply_le (η ω) i
    have hj_le : |η ω j| ≤ ‖η ω‖ := PiLp.norm_apply_le (η ω) j
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |η ω i| * |η ω j| ≤ ‖η ω‖ * ‖η ω‖ := mul_le_mul hi_le hj_le (abs_nonneg _) (norm_nonneg _)
      _ = ‖η ω‖ ^ 2 := by ring
  change ∫ ω, B (η ω) (η ω) ∂ℙ = Matrix.trace (hessianMatrix h x * covMatrix ℙ η)
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hij_int i j).const_mul _]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hessianMatrix_apply, covMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hij_int i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- Trace form (`o(σ^2)`) of the repaired second-order radialization expansion on
`EuclideanSpace ℝ (Fin d)`. -/
theorem radialization_trace_repaired {d : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hh_c2 : ContDiff ℝ 2 h)
    (hh_bdd : ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ M)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (hη_meas : AEStronglyMeasurable η ℙ)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) ℙ)
    (hη_mean : ∫ ω, η ω ∂ℙ = 0) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun σ : ℝ ↦ (∫ ω, (h (x + σ • η ω) - h x) ∂ℙ) -
        (σ ^ 2 / 2) * Matrix.trace (hessianMatrix h x * covMatrix ℙ η))
      (fun σ : ℝ ↦ σ ^ 2) := by
  have hbase := radialization_littleO_repaired ℙ h x hh_c2 hh_bdd η hη_meas hη_sq hη_mean
  have htr := expectation_secondDeriv_eq_trace_cov ℙ h x η hη_meas hη_sq
  simpa only [htr] using hbase

/-- Trace form (`O(σ^3)`) of the repaired second-order radialization expansion on
`EuclideanSpace ℝ (Fin d)` under globally Lipschitz `D²h` and finite third moment. -/
theorem radialization_trace_bigO_repaired {d : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsFiniteMeasure ℙ]
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hh_c2 : ContDiff ℝ 2 h)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hh_lip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fderiv ℝ h) y₁ - fderiv ℝ (fderiv ℝ h) y₂‖ ≤ L * ‖y₁ - y₂‖)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (hη_meas : AEStronglyMeasurable η ℙ)
    (hη_cube : Integrable (fun ω ↦ ‖η ω‖ ^ 3) ℙ)
    (hη_mean : ∫ ω, η ω ∂ℙ = 0) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun σ : ℝ ↦ (∫ ω, (h (x + σ • η ω) - h x) ∂ℙ) -
        (σ ^ 2 / 2) * Matrix.trace (hessianMatrix h x * covMatrix ℙ η))
      (fun σ : ℝ ↦ σ ^ 3) := by
  have hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) ℙ := by
    refine (hη_cube.add (integrable_const (1 : ℝ))).mono'
      ((hη_meas.norm).pow 2) (Eventually.of_forall fun ω ↦ ?_)
    have hn : 0 ≤ ‖η ω‖ := norm_nonneg (η ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖η ω‖ ^ 2 ≤ ‖η ω‖ ^ 3 + 1
    nlinarith [sq_nonneg (‖η ω‖ - 1)]
  have hbase := radialization_bigO_repaired ℙ h x hh_c2 hL_nonneg hh_lip η hη_meas hη_cube hη_mean
  have htr := expectation_secondDeriv_eq_trace_cov ℙ h x η hη_meas hη_sq
  simpa only [htr] using hbase

end Papers.arxiv_2607_03610
