module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_01489.Example2D
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unbounded Optimality Gaps of Classic Inverse Optimization in 2D

This module formalizes the exact actual and perceived optimality gaps (AOG and POG) of the
classic inverse optimization facet policy $\bar{x}_{\mathrm{IO}}(u) = \tilde{x}(\theta_u, u)$
in the two-dimensional motivating example, showing that both gaps diverge to $\infty$ as
$u \to \infty$.

## Main declarations

* `Papers.arxiv_2402_01489.example2D_io_aog_eq`, `example2D_io_aog_eq_of_mem_optSet`, and
  `example2D_io_aog_unbounded`: exact formula $\mathrm{AOG} = \sqrt{2}(u - 1) / 4$ and
  unboundedness as $u \to \infty$.
* `Papers.arxiv_2402_01489.example2D_io_pog_eq`, `example2D_io_pog_eq_of_mem_optSet`,
  `example2D_io_pog_gt`, and `example2D_io_pog_unbounded`: exact formula
  $\mathrm{POG} = (2 / \pi)(\sqrt{1 + u^2} - (u + 1) / 2)$, lower bound $(u - 1) / \pi$, and
  unboundedness as $u \to \infty$.
* `Papers.arxiv_2402_01489.example2D_io_aog_pog_unbounded` and
  `example2D_io_aog_pog_unbounded_of_mem_optSet`: simultaneous unboundedness of AOG and POG for
  the classic IO facet policy as $u \to \infty$.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 2.2 (`subsec:risk_neutral_pipeline`): Proposition 1 (`prop:unbd_pog_aog`).
* Appendix A.2 (`sec:proof_prelim`): Lemmas `lemma:2d_exp_aog` and `lemma:2d_exp_pog`, and proof
  of Proposition 1.

## Formalization Notes

* In Appendix A.2 (`lemma:2d_exp_pog`, `arXiv:2402.01489`), the intermediate integral over
  $\delta \in (0, \pi / 2)$ omits the uniform density factor $2 / \pi$, obtaining
  $\sqrt{1 + u^2} - (u + 1) / 2 > (u - 1) / 2$ instead of the exact
  $(2 / \pi)(\sqrt{1 + u^2} - (u + 1) / 2) > (u - 1) / \pi$. Unboundedness remains valid with
  $\bar{u}_{\mathrm{POG}} = \pi v + 2$ (replacing $2v + 1$ in Appendix A.2).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2402_01489

/-! ### Unbounded AOG and POG of the Classic IO Facet Policy -/

private lemma intervalIntegral_ite_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∫ x in a..c, (if x ≤ b then f x else g x) =
      (∫ x in a..b, f x) + ∫ x in b..c, g x := by
  have hint_f : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hint_g : IntervalIntegrable g volume b c := hg.intervalIntegrable b c
  have h_ae1 : ∀ᵐ x ∂volume.restrict (Set.uIoc a b),
      f x = (if x ≤ b then f x else g x) := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp [hx.2]
  have h_ae2 : ∀ᵐ x ∂volume.restrict (Set.uIoc b c),
      g x = (if x ≤ b then f x else g x) := by
    rw [Set.uIoc_of_le hbc, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [hx.1.not_ge]
  have hint1 : IntervalIntegrable (fun x ↦ if x ≤ b then f x else g x) volume a b :=
    hint_f.congr_ae h_ae1
  have hint2 : IntervalIntegrable (fun x ↦ if x ≤ b then f x else g x) volume b c :=
    hint_g.congr_ae h_ae2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  · exact intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp (h_ae1.mono fun x hx ↦ hx.symm))
  · exact intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp (h_ae2.mono fun x hx ↦ hx.symm))

/-- Exact actual optimality gap $\sqrt{2}(u - 1) / 4$ of the uniform facet policy
$t \mapsto (ut, 1 - t)$ on $t \in [0, 1]$ against $(0, 1)$. -/
theorem example2D_io_aog_eq (u : ℝ) :
    (example2DProblem u).actualOptGap (volume.restrict (Set.Icc (0 : ℝ) 1))
        example2DThetaStar (fun t ↦ WithLp.toLp 2 ![u * t, 1 - t]) (fun _ ↦ example2DX01) =
      √2 * (u - 1) / 4 := by
  rw [ForwardProblem.actualOptGap_def]
  have hint : ∀ t : ℝ,
      (example2DProblem u).obj example2DThetaStar (WithLp.toLp 2 ![u * t, 1 - t]) -
        (example2DProblem u).obj example2DThetaStar example2DX01 =
      (√2 / 2 * (u - 1)) * t := by
    intro t
    rw [example2DProblem_obj, example2DProblem_obj, example2DThetaStar_def]
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
      Real.cos_pi_div_four, Real.sin_pi_div_four,
      example2DX01_apply_zero, example2DX01_apply_one]
    change √2 / 2 * (u * t) + √2 / 2 * (1 - t) - (√2 / 2 * 0 + √2 / 2 * 1) = _
    ring
  simp_rw [hint]
  rw [show (∫ t, (√2 / 2 * (u - 1)) * t ∂volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫ t in Set.Icc (0 : ℝ) 1, (√2 / 2 * (u - 1)) * t from rfl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

/-- For $u > 1$, the actual optimality gap of the uniform facet policy with respect to any
ground-truth optimal decision policy equals $\sqrt{2}(u - 1) / 4$. -/
theorem example2D_io_aog_eq_of_mem_optSet {u : ℝ} (hu : 1 < u)
    {xOptStar : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxOpt : ∀ t, xOptStar t ∈ (example2DProblem u).optSet example2DThetaStar ()) :
    (example2DProblem u).actualOptGap (volume.restrict (Set.Icc (0 : ℝ) 1))
        example2DThetaStar (fun t ↦ WithLp.toLp 2 ![u * t, 1 - t]) xOptStar =
      √2 * (u - 1) / 4 := by
  have huniq : xOptStar = fun _ ↦ example2DX01 := by
    funext t
    have ht := hxOpt t
    rwa [example2D_optSet_thetaStar hu, Set.mem_singleton_iff] at ht
  rw [huniq]
  exact example2D_io_aog_eq u

/-- The actual optimality gap of the classic IO facet policy is unbounded above as $u \to \infty$.
-/
theorem example2D_io_aog_unbounded :
    ∀ v : ℝ, 0 ≤ v → ∃ uBar > 1, ∀ u > uBar,
      v < (example2DProblem u).actualOptGap (volume.restrict (Set.Icc (0 : ℝ) 1))
        example2DThetaStar (fun t ↦ WithLp.toLp 2 ![u * t, 1 - t]) (fun _ ↦ example2DX01) := by
  intro v hv
  have hv_nonneg : 0 ≤ 2 * √2 * v := by positivity
  refine ⟨2 * √2 * v + 2, by linarith, fun u hu ↦ ?_⟩
  rw [example2D_io_aog_eq u]
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h1 : 2 * √2 * v < u - 1 := by linarith
  have h2 : √2 * (2 * √2 * v) < √2 * (u - 1) :=
    mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr zero_lt_two)
  have h3 : √2 * (2 * √2 * v) = 4 * v := by
    calc
      √2 * (2 * √2 * v) = 2 * (√2 * √2) * v := by ring
      _ = 2 * 2 * v := by rw [hsq]
      _ = 4 * v := by ring
  linarith

/-- Exact perceived optimality gap $(2 / \pi)(\sqrt{1 + u^2} - (u + 1) / 2)$ of the uniform facet
policy for $u > 1$. -/
theorem example2D_io_pog_eq {u : ℝ} (hu : 1 < u) :
    (example2DProblem u).perceivedOptGap
        (example2DAngleMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (fun p ↦ example2DTheta p.1) (fun p ↦ WithLp.toLp 2 ![u * p.2, 1 - p.2])
        (fun p ↦ if p.1 ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) =
      (2 / Real.pi) * (√(1 + u ^ 2) - (u + 1) / 2) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu0
  let μ_t : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμt_prob : IsProbabilityMeasure μ_t := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  set f : ℝ × ℝ → ℝ := fun p ↦
    (example2DProblem u).obj (example2DTheta p.1) (WithLp.toLp 2 ![u * p.2, 1 - p.2]) -
      (example2DProblem u).obj (example2DTheta p.1)
        (if p.1 ≤ example2DDeltaU u then example2DX01 else example2DXu0 u)
  have hf_eq : ∀ p : ℝ × ℝ, f p =
      (Real.cos p.1 * (u * p.2) + Real.sin p.1 * (1 - p.2)) -
        (if p.1 ≤ example2DDeltaU u then Real.sin p.1 else u * Real.cos p.1) := by
    intro p
    dsimp only [f]
    rw [example2DProblem_obj, example2DProblem_obj]
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one]
    change (Real.cos p.1 * (u * p.2) + Real.sin p.1 * (1 - p.2)) - _ = _
    split_ifs
    · simp only [example2DX01_apply_zero, example2DX01_apply_one, mul_zero, mul_one, zero_add]
    · simp only [example2DXu0_apply_zero, example2DXu0_apply_one, mul_zero, add_zero]
      ring
  have hf_meas : Measurable f := by
    have hf' : f = fun p : ℝ × ℝ ↦
        (Real.cos p.1 * (u * p.2) + Real.sin p.1 * (1 - p.2)) -
          (if p.1 ≤ example2DDeltaU u then Real.sin p.1 else u * Real.cos p.1) :=
      funext hf_eq
    rw [hf']
    refine Measurable.sub (by fun_prop) ?_
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (by fun_prop) (by fun_prop)
  have hf_bdd : ∀ p : ℝ × ℝ, p.2 ∈ Set.Icc (0 : ℝ) 1 → |f p| ≤ 2 * u + 3 := by
    intro p hp2
    rw [hf_eq]
    have hcos : |Real.cos p.1| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin p.1| ≤ 1 := Real.abs_sin_le_one _
    have h1 : |Real.cos p.1 * (u * p.2)| ≤ u := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hu0.le hp2.1)]
      calc
        |Real.cos p.1| * (u * p.2) ≤ 1 * (u * 1) :=
          mul_le_mul hcos (mul_le_mul_of_nonneg_left hp2.2 hu0.le)
            (mul_nonneg hu0.le hp2.1) zero_le_one
        _ = u := by ring
    have h2 : |Real.sin p.1 * (1 - p.2)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp2.2)]
      calc
        |Real.sin p.1| * (1 - p.2) ≤ 1 * (1 - 0) :=
          mul_le_mul hsin (by linarith [hp2.1]) (sub_nonneg.mpr hp2.2) zero_le_one
        _ = 1 := by ring
    have h3 : |if p.1 ≤ example2DDeltaU u then Real.sin p.1 else u * Real.cos p.1| ≤ u := by
      split_ifs
      · exact hsin.trans hu.le
      · rw [abs_mul, abs_of_nonneg hu0.le]
        nlinarith
    calc
      |(Real.cos p.1 * (u * p.2) + Real.sin p.1 * (1 - p.2)) -
          (if p.1 ≤ example2DDeltaU u then Real.sin p.1 else u * Real.cos p.1)|
          ≤ |Real.cos p.1 * (u * p.2) + Real.sin p.1 * (1 - p.2)| +
            |if p.1 ≤ example2DDeltaU u then Real.sin p.1 else u * Real.cos p.1| :=
        abs_sub _ _
      _ ≤ (|Real.cos p.1 * (u * p.2)| + |Real.sin p.1 * (1 - p.2)|) + u := by
        gcongr
        exact abs_add_le _ _
      _ ≤ 2 * u + 3 := by linarith
  have hf_int : Integrable f (example2DAngleMeasure.prod μ_t) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (2 * u + 3) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(example2DAngleMeasure.prod μ_t), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with p hp
    simpa [Real.norm_eq_abs] using hf_bdd p hp
  rw [ForwardProblem.perceivedOptGap_def]
  change ∫ p, f p ∂(example2DAngleMeasure.prod μ_t) = _
  rw [integral_prod _ hf_int]
  have hinner : ∀ δ : ℝ, ∫ t, f (δ, t) ∂μ_t =
      if δ ≤ example2DDeltaU u then (u * Real.cos δ - Real.sin δ) / 2
      else (-u * Real.cos δ + Real.sin δ) / 2 := by
    intro δ
    change ∫ t in Set.Icc (0 : ℝ) 1, f (δ, t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hf_eq]
    split_ifs with hle
    · have hid : ∀ t : ℝ, (Real.cos δ * (u * t) + Real.sin δ * (1 - t)) - Real.sin δ =
          (u * Real.cos δ - Real.sin δ) * t := fun t ↦ by ring
      simp_rw [hid]
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
      ring
    · have hid : ∀ t : ℝ, (Real.cos δ * (u * t) + Real.sin δ * (1 - t)) - u * Real.cos δ =
          (u * Real.cos δ - Real.sin δ) * t + (Real.sin δ - u * Real.cos δ) := fun t ↦ by ring
      simp_rw [hid]
      rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num
      ring
  simp_rw [hinner]
  rw [example2DAngleMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  congr 1
  rw [intervalIntegral_ite_le hmem.1.le hmem.2.le
    (fun δ ↦ (u * Real.cos δ - Real.sin δ) / 2)
    (fun δ ↦ (-u * Real.cos δ + Real.sin δ) / 2) (by fun_prop) (by fun_prop)]
  have htheta := example2DThetaU_eq_example2DTheta hu0.le
  have hcos_du : Real.cos (example2DDeltaU u) = 1 / √(1 + u ^ 2) := by
    simpa using congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) htheta.symm
  have hsin_du : Real.sin (example2DDeltaU u) = u / √(1 + u ^ 2) := by
    simpa using congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) htheta.symm
  have hint1 : ∫ δ in (0 : ℝ)..example2DDeltaU u, (u * Real.cos δ - Real.sin δ) / 2 =
      (√(1 + u ^ 2) - 1) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos, integral_sin,
      Real.sin_zero, Real.cos_zero, hsin_du, hcos_du]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    nlinarith [Real.mul_self_sqrt hpos.le]
  have hint2 : ∫ δ in example2DDeltaU u..Real.pi / 2, (-u * Real.cos δ + Real.sin δ) / 2 =
      (√(1 + u ^ 2) - u) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos, integral_sin,
      Real.sin_pi_div_two, Real.cos_pi_div_two, hsin_du, hcos_du]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    nlinarith [Real.mul_self_sqrt hpos.le]
  rw [hint1, hint2]
  ring

/-- Lower bound $(u - 1) / \pi < \mathrm{POG}$ for the classic IO facet policy when $u > 1$. -/
theorem example2D_io_pog_gt {u : ℝ} (hu : 1 < u) :
    (u - 1) / Real.pi <
      (example2DProblem u).perceivedOptGap
        (example2DAngleMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (fun p ↦ example2DTheta p.1) (fun p ↦ WithLp.toLp 2 ![u * p.2, 1 - p.2])
        (fun p ↦ if p.1 ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) := by
  rw [example2D_io_pog_eq hu]
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hsqrt : u < √(1 + u ^ 2) := calc
    u = √(u ^ 2) := (Real.sqrt_sq hu0.le).symm
    _ < √(1 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  have hdiff : (u - 1) / 2 < √(1 + u ^ 2) - (u + 1) / 2 := by linarith
  have hmul : (2 / Real.pi) * ((u - 1) / 2) <
      (2 / Real.pi) * (√(1 + u ^ 2) - (u + 1) / 2) :=
    mul_lt_mul_of_pos_left hdiff (by positivity)
  have heq : (2 / Real.pi) * ((u - 1) / 2) = (u - 1) / Real.pi := by ring
  linarith

/-- The perceived optimality gap of the classic IO facet policy is unbounded above as
$u \to \infty$. -/
theorem example2D_io_pog_unbounded :
    ∀ v : ℝ, 0 ≤ v → ∃ uBar > 1, ∀ u > uBar,
      v < (example2DProblem u).perceivedOptGap
        (example2DAngleMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (fun p ↦ example2DTheta p.1) (fun p ↦ WithLp.toLp 2 ![u * p.2, 1 - p.2])
        (fun p ↦ if p.1 ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) := by
  intro v hv
  have hnonneg : 0 ≤ Real.pi * v := mul_nonneg Real.pi_pos.le hv
  refine ⟨Real.pi * v + 2, by linarith, fun u hu ↦ ?_⟩
  have hu1 : 1 < u := by linarith
  have hgt := example2D_io_pog_gt hu1
  have hv_lt : v < (u - 1) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [show Real.pi * v = v * Real.pi by ring]
  exact hv_lt.trans hgt

/-- Both the actual and perceived optimality gaps of the classic IO facet policy become arbitrarily
large as $u \to \infty$. -/
theorem example2D_io_aog_pog_unbounded :
    ∀ v : ℝ, 0 ≤ v → ∃ uBar > 1, ∀ u > uBar,
      v < (example2DProblem u).actualOptGap (volume.restrict (Set.Icc (0 : ℝ) 1))
          example2DThetaStar (fun t ↦ WithLp.toLp 2 ![u * t, 1 - t]) (fun _ ↦ example2DX01) ∧
        v < (example2DProblem u).perceivedOptGap
          (example2DAngleMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
          (fun p ↦ example2DTheta p.1) (fun p ↦ WithLp.toLp 2 ![u * p.2, 1 - p.2])
          (fun p ↦ if p.1 ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) := by
  intro v hv
  obtain ⟨u₁, hu₁, haog⟩ := example2D_io_aog_unbounded v hv
  obtain ⟨u₂, hu₂, hpog⟩ := example2D_io_pog_unbounded v hv
  refine ⟨max u₁ u₂, lt_of_lt_of_le hu₁ (le_max_left _ _), fun u hu ↦ ?_⟩
  exact ⟨haog u ((le_max_left u₁ u₂).trans_lt hu), hpog u ((le_max_right u₁ u₂).trans_lt hu)⟩

/-- Exact perceived optimality gap $(2 / \pi)(\sqrt{1 + u^2} - (u + 1) / 2)$ of the uniform facet
policy for $u > 1$ with respect to any `optSet`-valued observed decision policy `xHat`
(independent of tie-breaking at $\delta_u$). -/
theorem example2D_io_pog_eq_of_mem_optSet {u : ℝ} (hu : 1 < u)
    {xHat : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxHat : ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioo 0 (Real.pi / 2) →
      xHat p ∈ (example2DProblem u).optSet (example2DTheta p.1) ()) :
    (example2DProblem u).perceivedOptGap
        (example2DAngleMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (fun p ↦ example2DTheta p.1) (fun p ↦ WithLp.toLp 2 ![u * p.2, 1 - p.2]) xHat =
      (2 / Real.pi) * (√(1 + u ^ 2) - (u + 1) / 2) := by
  let μ_t : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμt_prob : IsProbabilityMeasure μ_t := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← example2D_io_pog_eq hu, ForwardProblem.perceivedOptGap_def,
    ForwardProblem.perceivedOptGap_def]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(example2DAngleMeasure.prod μ_t),
      p.1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ p.1 ≠ example2DDeltaU u :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (example2DAngleMeasure_ae_ne_deltaU u)
  filter_upwards [hae] with p ⟨hp_mem, hp_ne⟩
  have hx_eq : xHat p = if p.1 ≤ example2DDeltaU u then example2DX01 else example2DXu0 u := by
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · simp only [hlt.le, ↓reduceIte]
      have hmem := hxHat p hp_mem
      rwa [example2D_optSet_lt hu ⟨hp_mem.1, hlt⟩, Set.mem_singleton_iff] at hmem
    · simp only [hgt.not_ge, ↓reduceIte]
      have hmem := hxHat p hp_mem
      rwa [example2D_optSet_gt hu ⟨hgt, hp_mem.2⟩, Set.mem_singleton_iff] at hmem
  rw [hx_eq]

/-- Simultaneous unboundedness of AOG and POG as $u \to \infty$ for the classic IO facet policy
under arbitrary `optSet`-valued reference optimal decisions `xOptStar` and `xHat`. -/
theorem example2D_io_aog_pog_unbounded_of_mem_optSet :
    ∀ v : ℝ, 0 ≤ v → ∃ uBar > 1, ∀ u > uBar,
      ∀ (xOptStar : ℝ → EuclideanSpace ℝ (Fin 2))
        (xHat : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ t, xOptStar t ∈ (example2DProblem u).optSet example2DThetaStar ()) →
        (∀ p : ℝ × ℝ, p.1 ∈ Set.Ioo 0 (Real.pi / 2) →
          xHat p ∈ (example2DProblem u).optSet (example2DTheta p.1) ()) →
        v < (example2DProblem u).actualOptGap (volume.restrict (Set.Icc (0 : ℝ) 1))
            example2DThetaStar (fun t ↦ WithLp.toLp 2 ![u * t, 1 - t]) xOptStar ∧
          v < (example2DProblem u).perceivedOptGap
            (example2DAngleMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
            (fun p ↦ example2DTheta p.1) (fun p ↦ WithLp.toLp 2 ![u * p.2, 1 - p.2]) xHat := by
  intro v hv
  obtain ⟨uBar, huBar, h⟩ := example2D_io_aog_pog_unbounded v hv
  refine ⟨uBar, huBar, fun u hu xOptStar xHat hxOpt hxHat ↦ ?_⟩
  have hu1 : 1 < u := huBar.trans hu
  rw [example2D_io_aog_eq_of_mem_optSet hu1 hxOpt, ← example2D_io_aog_eq u,
    example2D_io_pog_eq_of_mem_optSet hu1 hxHat, ← example2D_io_pog_eq hu1]
  exact h u hu

end Papers.arxiv_2402_01489
