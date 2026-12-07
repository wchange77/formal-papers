module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Giuseppe Caire, Sławomir
   Stańczak, "Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse
   synchronization", arXiv:2308.02324 (v1), https://arxiv.org/abs/2308.02324. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Log-Cosine Integral, Phase-Shift Closed Form, and Gain Monotonicity

This module formalizes the definite log-cosine integral and the closed-form expectation and
monotonicity lemmas from Appendix A of Miretti, Caire, and Stańczak (`arXiv:2308.02324v1`):

* `integral_zero_two_pi_log_one_add_mul_cos`, `integral_zero_pi_log_one_add_mul_cos`, and
  `integral_neg_pi_pi_log_one_add_mul_cos`: evaluation of `∫ log (1 + c * cos θ) dθ` over
  `[0, 2π]`, `[0, π]`, and `[-π, π]` for `|c| < 1` via the complex mean value property.
* `expected_log_one_add_norm_sq_phaseShift` and
  `expected_log_one_add_mul_norm_sq_phaseShift`: closed-form expectation of
  `log (1 + ‖x + exp (I * θ) * y‖ ^ 2 * P)` for a uniformly distributed phase on `[0, 2π]`.
* `closedFormGain`, `closedFormGain_def`, `closedFormGain_apply`, `strictMonoOn_closedFormGain`,
  `closedFormGain_zero`, and `closedFormGain_pos_gt`: strict monotonicity of the closed-form gain
  on `[0, ∞)` and strict improvement over the single-term rate.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_02324

noncomputable section

open Complex MeasureTheory Real

/-! ### Definite log-cosine integrals -/

private lemma one_sub_sq_pos {c : ℝ} (hc : |c| < 1) : 0 < 1 - c ^ 2 := by
  have := abs_lt.mp hc
  nlinarith

private lemma poissonRatio_spec {c : ℝ} (hc0 : c ≠ 0) (hc : |c| < 1) :
    let r := (1 - Real.sqrt (1 - c ^ 2)) / c
    |r| < 1 ∧ 1 + r ^ 2 = 2 / (1 + Real.sqrt (1 - c ^ 2)) ∧ 2 * r = c * (1 + r ^ 2) := by
  intro r
  have h1c : 0 < 1 - c ^ 2 := one_sub_sq_pos hc
  have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c.le
  have hspos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr h1c
  have hden : 0 < 1 + Real.sqrt (1 - c ^ 2) := by linarith
  have hr : r = c / (1 + Real.sqrt (1 - c ^ 2)) := by
    dsimp [r]; field_simp; nlinarith
  have hr_abs : |r| < 1 := by
    rw [hr, abs_div, abs_of_pos hden]
    exact (div_lt_one hden).mpr (by linarith)
  have h1 : 1 + r ^ 2 = 2 / (1 + Real.sqrt (1 - c ^ 2)) := by
    rw [hr]; field_simp; nlinarith
  have h2 : 2 * r = c * (1 + r ^ 2) := by
    rw [h1, hr]; field_simp
  exact ⟨hr_abs, h1, h2⟩

private lemma norm_sq_one_add_mul_exp (r θ : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      1 + r ^ 2 + 2 * r * Real.cos θ := by
  let w : ℂ := (1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * θ)
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hre : w.re = 1 + r * Real.cos θ := by
    simp [w, hexp, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have him : w.im = r * Real.sin θ := by
    simp [w, hexp, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  change ‖w‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma one_add_mul_mem_slitPlane {r : ℝ} (hr : |r| < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (1 : ℂ) + (r : ℂ) * z ∈ Complex.slitPlane := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have habs : |r * z.re| < 1 := by
    rw [abs_mul]
    calc |r| * |z.re| ≤ |r| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z)
          (abs_nonneg r)
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hz (abs_nonneg r)
      _ < 1 := by simpa using hr
  have hre : 0 < ((1 : ℂ) + (r : ℂ) * z).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [(abs_lt.mp habs).1]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)

private lemma one_add_mul_cos_pos {c : ℝ} (hc : |c| < 1) (θ : ℝ) : 0 < 1 + c * Real.cos θ := by
  have habs : |c * Real.cos θ| < 1 := by
    rw [abs_mul]
    calc |c| * |Real.cos θ| ≤ |c| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg c)
      _ < 1 := by simpa using hc
  linarith [(abs_lt.mp habs).1]

private lemma integrable_log_one_add_mul_cos {c : ℝ} (hc : |c| < 1) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ Real.log (1 + c * Real.cos θ)) volume a b :=
  (Continuous.log (by fun_prop) fun θ ↦ (one_add_mul_cos_pos hc θ).ne').intervalIntegrable a b

private lemma integral_zero_two_pi_log_one_add_mul_cos_aux {c : ℝ} (hc0 : c ≠ 0) (hc : |c| < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 + c * Real.cos θ) =
      2 * Real.pi * Real.log ((1 + Real.sqrt (1 - c ^ 2)) / 2) := by
  let r : ℝ := (1 - Real.sqrt (1 - c ^ 2)) / c
  obtain ⟨hr, hr1, hr2⟩ := poissonRatio_spec hc0 hc
  let f : ℂ → ℂ := fun z ↦ Complex.log (1 + (r : ℂ) * z)
  have hf_slit : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 + (r : ℂ) * z ∈ Complex.slitPlane :=
    fun _ hz ↦ one_add_mul_mem_slitPlane hr hz
  have hf_cont : ContinuousOn f (Metric.closedBall 0 1) := ContinuousOn.clog (by fun_prop) hf_slit
  have hf_dc : DiffContOnCl ℂ f (Metric.ball 0 (|1| : ℝ)) := by
    rw [abs_one]
    exact ⟨DifferentiableOn.clog (by fun_prop) fun _ hz ↦
      hf_slit _ (Metric.ball_subset_closedBall hz), by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  have havg : Real.circleAverage f 0 1 = 0 := by rw [hf_dc.circleAverage]; simp [f]
  have hf_int : CircleIntegrable f 0 1 := by
    rw [circleIntegrable_def]
    refine (hf_cont.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦ ?_).intervalIntegrable
    simp [Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)]
  have hre_avg : Real.circleAverage (Complex.reCLM ∘ f) 0 1 = 0 := by
    rw [Complex.reCLM.circleAverage_comp_comm hf_int, havg, map_zero]
  have hint_zero :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖1 + (r : ℂ) * circleMap 0 1 θ‖ = 0 := by
    rw [Real.circleAverage_def, smul_eq_mul] at hre_avg
    have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Complex.reCLM ∘ f) (circleMap 0 1 θ) = 0 :=
      (mul_eq_zero.mp hre_avg).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
    simpa [f, Complex.log_re] using hmul
  have hint_two :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * Real.log ‖1 + (r : ℂ) * circleMap 0 1 θ‖ = 0 := by
    rw [intervalIntegral.integral_const_mul, hint_zero, mul_zero]
  have heq :
      Set.EqOn (fun θ ↦ 2 * Real.log ‖1 + (r : ℂ) * circleMap 0 1 θ‖)
        (fun θ ↦ Real.log (1 + r ^ 2) + Real.log (1 + c * Real.cos θ))
        (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    have hcm : circleMap 0 1 θ = Complex.exp (Complex.I * θ) := by simp [circleMap, mul_comm]
    have h2log :
        2 * Real.log ‖(1 : ℂ) + (r : ℂ) * circleMap 0 1 θ‖ =
          Real.log (‖(1 : ℂ) + (r : ℂ) * circleMap 0 1 θ‖ ^ 2) := by
      rw [Real.log_pow]; norm_num
    dsimp only
    rw [h2log, hcm, norm_sq_one_add_mul_exp]
    have hfac : 1 + r ^ 2 + 2 * r * Real.cos θ = (1 + r ^ 2) * (1 + c * Real.cos θ) := by
      have hr2' : 2 * r = c * (1 + r ^ 2) := hr2
      rw [hr2']; ring
    rw [hfac, Real.log_mul (by positivity) (one_add_mul_cos_pos hc θ).ne']
  have hint_split :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.log (1 + r ^ 2) + Real.log (1 + c * Real.cos θ)) = 0 := by
    rw [← intervalIntegral.integral_congr heq]; exact hint_two
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (integrable_log_one_add_mul_cos hc 0 (2 * Real.pi)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_split
  have h1c : 0 < 1 - c ^ 2 := one_sub_sq_pos hc
  have hspos : 0 < 1 + Real.sqrt (1 - c ^ 2) := by positivity
  have hlog : Real.log (1 + r ^ 2) = -Real.log ((1 + Real.sqrt (1 - c ^ 2)) / 2) := by
    rw [hr1, Real.log_div two_ne_zero hspos.ne', Real.log_div hspos.ne' two_ne_zero]; ring
  rw [hlog] at hint_split
  linarith

/-- Evaluation of the definite log-cosine integral over `[0, 2π]`. -/
theorem integral_zero_two_pi_log_one_add_mul_cos {c : ℝ} (hc : |c| < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 + c * Real.cos θ) =
      2 * Real.pi * Real.log ((1 + Real.sqrt (1 - c ^ 2)) / 2) := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · exact integral_zero_two_pi_log_one_add_mul_cos_aux hc0 hc

/-- Evaluation of the definite log-cosine integral over `[0, π]`. -/
theorem integral_zero_pi_log_one_add_mul_cos {c : ℝ} (hc : |c| < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log (1 + c * Real.cos θ) =
      Real.pi * Real.log ((1 + Real.sqrt (1 - c ^ 2)) / 2) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (integrable_log_one_add_mul_cos hc 0 Real.pi)
    (integrable_log_one_add_mul_cos hc Real.pi (2 * Real.pi))
  have hrefl :
      ∫ θ in Real.pi..(2 * Real.pi), Real.log (1 + c * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.log (1 + c * Real.cos θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.log (1 + c * Real.cos θ)) (2 * Real.pi) (a := Real.pi) (b := 2 * Real.pi)
    have hsub1 : 2 * Real.pi - 2 * Real.pi = 0 := by ring
    have hsub2 : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hsub1, hsub2] at hcomp
    simpa [Real.cos_two_pi_sub] using hcomp
  have hfull := integral_zero_two_pi_log_one_add_mul_cos hc
  linarith

/-- Evaluation of the definite log-cosine integral over `[-π, π]`. -/
theorem integral_neg_pi_pi_log_one_add_mul_cos {c : ℝ} (hc : |c| < 1) :
    ∫ θ in (-Real.pi)..Real.pi, Real.log (1 + c * Real.cos θ) =
      2 * Real.pi * Real.log ((1 + Real.sqrt (1 - c ^ 2)) / 2) := by
  have hper : Function.Periodic (fun θ ↦ Real.log (1 + c * Real.cos θ)) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.cos_periodic θ]
  have heq := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hpi, zero_add] at heq
  rw [heq, integral_zero_two_pi_log_one_add_mul_cos hc]

/-! ### Phase-shift expectation and closed-form gain -/

private lemma norm_sq_add_exp_mul (x y : ℂ) (θ : ℝ) :
    ‖x + Complex.exp (Complex.I * θ) * y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖x‖ * ‖y‖ * Real.cos (θ + (starRingEnd ℂ x * y).arg) := by
  let w : ℂ := starRingEnd ℂ x * y
  have hnsq := Complex.normSq_add x (Complex.exp (Complex.I * θ) * y)
  simp only [Complex.normSq_eq_norm_sq, Complex.norm_mul, Complex.norm_exp_I_mul_ofReal,
    one_mul] at hnsq
  have hre : (x * starRingEnd ℂ (Complex.exp (Complex.I * θ) * y)).re =
      ‖x‖ * ‖y‖ * Real.cos (θ + w.arg) := by
    have hconj : (x * starRingEnd ℂ (Complex.exp (Complex.I * θ) * y)).re =
        (w * Complex.exp (Complex.I * θ)).re := by
      rw [← Complex.conj_re]
      congr 1
      simp only [w, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hw : w * Complex.exp (Complex.I * θ) =
        (‖w‖ : ℂ) * Complex.exp (Complex.I * ((θ + w.arg : ℝ) : ℂ)) := by
      calc w * Complex.exp (Complex.I * θ)
          = (‖w‖ : ℂ) *
              (Complex.exp ((w.arg : ℂ) * Complex.I) * Complex.exp (Complex.I * θ)) := by
                rw [← mul_assoc, Complex.norm_mul_exp_arg_mul_I w]
        _ = (‖w‖ : ℂ) * Complex.exp (Complex.I * ((θ + w.arg : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hconj, hw, mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    have hnormw : ‖w‖ = ‖x‖ * ‖y‖ := by simp [w]
    simp only [hnormw, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
  linarith

/-- Closed-form expectation of `log (1 + ‖x + exp (I * θ) * y‖ ^ 2)` under a uniform phase on
`[0, 2π]`. -/
theorem expected_log_one_add_norm_sq_phaseShift (x y : ℂ) :
    ∫ θ, Real.log (1 + ‖x + Complex.exp (Complex.I * θ) * y‖ ^ 2)
        ∂(TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) =
      Real.log ((1 + (‖x‖ ^ 2 + ‖y‖ ^ 2) +
        Real.sqrt ((1 + (‖x‖ ^ 2 + ‖y‖ ^ 2)) ^ 2 - (2 * ‖x‖ * ‖y‖) ^ 2)) / 2) := by
  let a : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2
  let b : ℝ := 2 * ‖x‖ * ‖y‖
  let c : ℝ := b / (1 + a)
  let φ : ℝ := (starRingEnd ℂ x * y).arg
  have ha_nonneg : 0 ≤ a := by positivity
  have ha1_pos : 0 < 1 + a := by positivity
  have hb_nonneg : 0 ≤ b := by positivity
  have hba : b ≤ a := by
    have hsq : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
    dsimp [a, b]; linarith
  have hc_nonneg : 0 ≤ c := div_nonneg hb_nonneg ha1_pos.le
  have hc_abs : |c| < 1 := by
    rw [abs_of_nonneg hc_nonneg]
    exact (div_lt_one ha1_pos).mpr (by linarith)
  rw [TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le, sub_zero, smul_eq_mul]
  have heq :
      (fun θ : ℝ ↦ Real.log (1 + ‖x + Complex.exp (Complex.I * θ) * y‖ ^ 2)) =
        (fun θ : ℝ ↦ Real.log (1 + a) + Real.log (1 + c * Real.cos (θ + φ))) := by
    ext θ
    rw [norm_sq_add_exp_mul x y θ]
    have hmul : 1 + (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ‖x‖ * ‖y‖ * Real.cos (θ + φ)) =
        (1 + a) * (1 + c * Real.cos (θ + φ)) := by
      dsimp [a, b, c]; field_simp; ring
    rw [hmul, Real.log_mul ha1_pos.ne' (one_add_mul_cos_pos hc_abs (θ + φ)).ne']
  have hint_shift : IntervalIntegrable (fun θ ↦ Real.log (1 + c * Real.cos (θ + φ))) volume 0
      (2 * Real.pi) :=
    (Continuous.log (by fun_prop) fun θ ↦
      (one_add_mul_cos_pos hc_abs (θ + φ)).ne').intervalIntegrable 0 (2 * Real.pi)
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const hint_shift,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hshift :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 + c * Real.cos (θ + φ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 + c * Real.cos θ) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ ↦ Real.log (1 + c * Real.cos θ)) φ,
      zero_add, add_comm (2 * Real.pi) φ]
    have hper : Function.Periodic (fun θ ↦ Real.log (1 + c * Real.cos θ)) (2 * Real.pi) :=
      fun θ ↦ by simp [Real.cos_periodic θ]
    exact (hper.intervalIntegral_add_eq φ 0).trans (by simp)
  rw [hshift, integral_zero_two_pi_log_one_add_mul_cos hc_abs]
  have h2pi : (2 * Real.pi)⁻¹ *
      (2 * Real.pi * Real.log (1 + a) +
        2 * Real.pi * Real.log ((1 + Real.sqrt (1 - c ^ 2)) / 2)) =
      Real.log (1 + a) + Real.log ((1 + Real.sqrt (1 - c ^ 2)) / 2) := by
    field_simp [Real.pi_ne_zero]
  have h1c : 0 ≤ 1 - c ^ 2 := by
    have := abs_lt.mp hc_abs; nlinarith
  have hs_pos : 0 < (1 + Real.sqrt (1 - c ^ 2)) / 2 := by positivity
  rw [h2pi, ← Real.log_mul ha1_pos.ne' hs_pos.ne']
  congr 1
  have hsqrt : (1 + a) * Real.sqrt (1 - c ^ 2) = Real.sqrt ((1 + a) ^ 2 - b ^ 2) := by
    have hdisc : (1 + a) ^ 2 * (1 - c ^ 2) = (1 + a) ^ 2 - b ^ 2 := by
      dsimp [c]; field_simp
    conv_lhs => rw [← Real.sqrt_sq ha1_pos.le, ← Real.sqrt_mul (sq_nonneg (1 + a)), hdisc]
  linarith

/-- Closed-form two-term non-coherent gain function
`log ((1 + A + u + √((1 + A + u)^2 - 4 A u)) / 2)`. -/
def closedFormGain (A u : ℝ) : ℝ :=
  Real.log ((1 + (A + u) + Real.sqrt ((1 + (A + u)) ^ 2 - 4 * A * u)) / 2)

/-- Definitional equation for `closedFormGain`. -/
theorem closedFormGain_def :
    closedFormGain = fun A u ↦
      Real.log ((1 + (A + u) + Real.sqrt ((1 + (A + u)) ^ 2 - 4 * A * u)) / 2) := by
  unfold closedFormGain; rfl

/-- Application lemma for `closedFormGain`. -/
@[simp]
theorem closedFormGain_apply (A u : ℝ) :
    closedFormGain A u =
      Real.log ((1 + (A + u) + Real.sqrt ((1 + (A + u)) ^ 2 - 4 * A * u)) / 2) := by
  unfold closedFormGain; rfl

/-- Scaled closed-form expectation of `log (1 + ‖x + exp (I * θ) * y‖ ^ 2 * P)` under a uniform
phase on `[0, 2π]`. -/
theorem expected_log_one_add_mul_norm_sq_phaseShift (x y : ℂ) (P : ℝ) (hP : 0 ≤ P) :
    ∫ θ, Real.log (1 + ‖x + Complex.exp (Complex.I * θ) * y‖ ^ 2 * P)
        ∂(TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) =
      closedFormGain (‖x‖ ^ 2 * P) (‖y‖ ^ 2 * P) := by
  let s : ℝ := Real.sqrt P
  have hs2 : s ^ 2 = P := Real.sq_sqrt hP
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg P
  have heq :
      (fun θ : ℝ ↦ Real.log (1 + ‖x + Complex.exp (Complex.I * θ) * y‖ ^ 2 * P)) =
        (fun θ : ℝ ↦
          Real.log (1 + ‖(s : ℂ) * x + Complex.exp (Complex.I * θ) * ((s : ℂ) * y)‖ ^ 2)) := by
    ext θ
    have hfac :
        (s : ℂ) * x + Complex.exp (Complex.I * θ) * ((s : ℂ) * y) =
          (s : ℂ) * (x + Complex.exp (Complex.I * θ) * y) := by ring
    rw [hfac, Complex.norm_mul, Complex.norm_of_nonneg hs_nonneg, mul_pow, hs2, mul_comm]
  rw [heq, expected_log_one_add_norm_sq_phaseShift ((s : ℂ) * x) ((s : ℂ) * y),
    closedFormGain_apply]
  have hx : ‖(s : ℂ) * x‖ ^ 2 = ‖x‖ ^ 2 * P := by
    rw [Complex.norm_mul, Complex.norm_of_nonneg hs_nonneg, mul_pow, hs2, mul_comm]
  have hy : ‖(s : ℂ) * y‖ ^ 2 = ‖y‖ ^ 2 * P := by
    rw [Complex.norm_mul, Complex.norm_of_nonneg hs_nonneg, mul_pow, hs2, mul_comm]
  have hxy : (2 * ‖(s : ℂ) * x‖ * ‖(s : ℂ) * y‖) ^ 2 = 4 * (‖x‖ ^ 2 * P) * (‖y‖ ^ 2 * P) := by
    calc (2 * ‖(s : ℂ) * x‖ * ‖(s : ℂ) * y‖) ^ 2
        = 4 * ‖(s : ℂ) * x‖ ^ 2 * ‖(s : ℂ) * y‖ ^ 2 := by ring
      _ = 4 * (‖x‖ ^ 2 * P) * (‖y‖ ^ 2 * P) := by rw [hx, hy]
  rw [hx, hy, hxy]

private lemma closedFormGain_disc_eq (A u : ℝ) :
    (1 + (A + u)) ^ 2 - 4 * A * u = (1 + u - A) ^ 2 + 4 * A := by
  ring

private lemma strictMonoOn_add_sqrt_disc {A : ℝ} (hA : 0 ≤ A) :
    StrictMonoOn (fun u ↦ u + Real.sqrt ((1 + u - A) ^ 2 + 4 * A)) (Set.Ici (0 : ℝ)) := by
  intro u₁ hu₁ u₂ hu₂ hu
  have hu₁' : 0 ≤ u₁ := hu₁
  have hu₂' : 0 ≤ u₂ := hu₂
  rcases hA.eq_or_lt with rfl | hA_pos
  · have h1 : Real.sqrt ((1 + u₁ - 0) ^ 2 + 4 * 0) = 1 + u₁ := by
      simpa using Real.sqrt_sq (by linarith : 0 ≤ 1 + u₁)
    have h2 : Real.sqrt ((1 + u₂ - 0) ^ 2 + 4 * 0) = 1 + u₂ := by
      simpa using Real.sqrt_sq (by linarith : 0 ≤ 1 + u₂)
    dsimp only; rw [h1, h2]; linarith
  · let s₁ : ℝ := Real.sqrt ((1 + u₁ - A) ^ 2 + 4 * A)
    let s₂ : ℝ := Real.sqrt ((1 + u₂ - A) ^ 2 + 4 * A)
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
    have hlb₁ : A - 1 - u₁ < s₁ := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hlb₂ : A - 1 - u₂ < s₂ := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hsq1 : s₁ ^ 2 = (1 + u₁ - A) ^ 2 + 4 * A := Real.sq_sqrt (by positivity)
    have hsq2 : s₂ ^ 2 = (1 + u₂ - A) ^ 2 + 4 * A := Real.sq_sqrt (by positivity)
    have hprod_lt : (s₁ - s₂) * (s₁ + s₂) < (u₂ - u₁) * (s₁ + s₂) := by
      have hdiff_sq : (s₁ - s₂) * (s₁ + s₂) = (u₂ - u₁) * (2 * A - 2 - u₁ - u₂) := by
        calc (s₁ - s₂) * (s₁ + s₂) = s₁ ^ 2 - s₂ ^ 2 := by ring
          _ = (1 + u₁ - A) ^ 2 + 4 * A - ((1 + u₂ - A) ^ 2 + 4 * A) := by rw [hsq1, hsq2]
          _ = (u₂ - u₁) * (2 * A - 2 - u₁ - u₂) := by ring
      rw [hdiff_sq]
      exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hu)
    have hdiff_lt : s₁ - s₂ < u₂ - u₁ := lt_of_mul_lt_mul_right hprod_lt (by positivity)
    dsimp only; linarith

/-- For any `A ≥ 0`, `closedFormGain A` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_closedFormGain {A : ℝ} (hA : 0 ≤ A) :
    StrictMonoOn (closedFormGain A) (Set.Ici (0 : ℝ)) := by
  intro u₁ hu₁ u₂ hu₂ hu
  have hu₁' : 0 ≤ u₁ := hu₁
  have harg₁_pos :
      0 < (1 + (A + u₁) + Real.sqrt ((1 + (A + u₁)) ^ 2 - 4 * A * u₁)) / 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt ((1 + (A + u₁)) ^ 2 - 4 * A * u₁) := Real.sqrt_nonneg _
    linarith
  have hmono := strictMonoOn_add_sqrt_disc hA hu₁ hu₂ hu
  dsimp only at hmono
  simp only [closedFormGain_apply, closedFormGain_disc_eq]
  apply Real.log_lt_log
  · rw [← closedFormGain_disc_eq]; exact harg₁_pos
  · linarith

/-- At `u = 0`, `closedFormGain A 0` reduces to `log (1 + A)` for `A ≥ 0`. -/
theorem closedFormGain_zero (A : ℝ) (hA : 0 ≤ A) :
    closedFormGain A 0 = Real.log (1 + A) := by
  rw [closedFormGain_apply]
  have h1 : (1 + (A + 0)) ^ 2 - 4 * A * 0 = (1 + A) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (by linarith)]
  congr 1; ring

/-- For `A ≥ 0` and `u > 0`, `closedFormGain A u` strictly exceeds `log (1 + A)`. -/
theorem closedFormGain_pos_gt {A u : ℝ} (hA : 0 ≤ A) (hu : 0 < u) :
    Real.log (1 + A) < closedFormGain A u := by
  rw [← closedFormGain_zero A hA]
  exact strictMonoOn_closedFormGain hA le_rfl hu.le hu

end

end Papers.arxiv_2308_02324
