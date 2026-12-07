module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Gaucher, Ephraim Linder, Adam Smith,
   Jonathan Ullman, Lydia Zakynthinou, "A Simple Presentation of Robust Membership Inference
   Attacks", arXiv:2610.36458 (v1), https://arxiv.org/abs/2610.36458v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36458.BinaryModel

import Mathlib.MeasureTheory.Group.IntegralConvolution
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.BetaBinomial.Moments
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Moments and Chebyshev Tail Bounds for the Binary Model (`arXiv:2610.36458v1`)

This module formalizes exact and bounded second and fourth central moments of the Beta,
Binomial, and Beta--Binomial distributions, posterior inner-product Chebyshev bounds, and
concentration of the posterior error and sample-mean residual norms from Section
`\label{sec:binary}` of Gaucher, Linder, Smith, Ullman, and Zakynthinou (`arXiv:2610.36458v1`),
under standard Lean axioms.

## Main declarations

- **Beta and posterior moments**: `betaMeasure_central_fourth_moment_eq`,
  `betaMeasure_central_fourth_moment_le_mul_variance`, `betaMeasure_central_fourth_moment_le`,
  `betaMeasure_symm_central_fourth_moment_eq`, `binary_posterior_coord_moments`,
  `binary_posterior_coord_fourth_moment_le_mul_var`, `real_abs_sub_integral_ge_le_of_var_le`,
  `binaryPosteriorKernel_real_inner_abs_gt_le`, `binaryPosteriorKernel_real_inner_gt_le`,
  `binaryJointMeasure_real_inner_posterior_gt_le`.
- **Marginal posterior error moments and tails**: `integral_coord_sub_binaryPosteriorMean_sq`,
  `integral_norm_sq_sub_binaryPosteriorMean`,
  `integral_coord_sub_binaryPosteriorMean_pow_four_le`, `variance_sum_le_of_integral_sq_le`,
  `memLp_norm_sq_sub_of_ae_coord_le_one`, `variance_norm_sq_sub_binaryPosteriorMean_le`,
  `binaryJointMeasure_real_norm_sq_sub_posteriorMean_dev_le`.
- **Binomial and residual moments and tails**: `binomial_central_fourth_moment_eq`,
  `binomial_central_fourth_moment_le_mul`, `integral_sampleMean_sub_binaryPosteriorMean_sq`,
  `integral_norm_sq_sampleMean_sub_binaryPosteriorMean`,
  `integral_sampleMean_sub_binaryPosteriorMean_pow_four_le`,
  `variance_norm_sq_sampleMean_sub_binaryPosteriorMean_le`,
  `binaryMeanMarginal_real_norm_sq_sampleMean_sub_posteriorMean_dev_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Beta, posterior, and marginal second/fourth moments -/

section Moments

/-- Exact fourth central moment of $\mathrm{Beta}(a, b)$ ($a, b > 0$). -/
theorem betaMeasure_central_fourth_moment_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, (t - a / (a + b)) ^ 4 ∂betaMeasure a b =
      3 * a * b * (2 * (a + b) ^ 2 + a * b * (a + b - 6)) /
        ((a + b) ^ 4 * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
  let _ := isProbabilityMeasureBeta ha hb; let m : ℝ := a / (a + b)
  have hint := TauCeti.Probability.integrable_pow_betaMeasure ha hb
  have hi1 : Integrable (fun t : ℝ ↦ t) (betaMeasure a b) := by simpa using hint 1
  have hm (k : ℕ) : ∫ t : ℝ, t ^ k ∂betaMeasure a b =
      ∏ i ∈ Finset.range k, (a + i) / (a + b + i) :=
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod ha hb k
  have hm2 := hm 2; have hm3 := hm 3; have hm4 := hm 4
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
    Nat.cast_one, Nat.cast_ofNat, div_mul_div_comm] at hm2 hm3 hm4
  have h12 : Integrable (fun t : ℝ ↦ t ^ 4 - 4 * m * t ^ 3) (betaMeasure a b) :=
    (hint 4).sub ((hint 3).const_mul (4 * m))
  have h123 : Integrable (fun t : ℝ ↦ t ^ 4 - 4 * m * t ^ 3 + 6 * m ^ 2 * t ^ 2)
      (betaMeasure a b) := h12.add ((hint 2).const_mul (6 * m ^ 2))
  have h1234 : Integrable (fun t : ℝ ↦ t ^ 4 - 4 * m * t ^ 3 + 6 * m ^ 2 * t ^ 2 -
      4 * m ^ 3 * t) (betaMeasure a b) := h123.sub (hi1.const_mul (4 * m ^ 3))
  rw [show (fun t : ℝ ↦ (t - m) ^ 4) = fun t ↦
        t ^ 4 - 4 * m * t ^ 3 + 6 * m ^ 2 * t ^ 2 - 4 * m ^ 3 * t + m ^ 4 from by ext t; ring,
    integral_add h1234 (integrable_const _), integral_sub h123 (hi1.const_mul (4 * m ^ 3)),
    integral_add h12 ((hint 2).const_mul (6 * m ^ 2)), integral_sub (hint 4) ((hint 3).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hm4, hm3, hm2, TauCeti.Probability.integral_id_betaMeasure ha hb]
  have ⟨hS, h1, h2, h3⟩ : a + b ≠ 0 ∧ a + b + 1 ≠ 0 ∧ a + b + 2 ≠ 0 ∧ a + b + 3 ≠ 0 :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  dsimp only [m]; field_simp [hS, h1, h2, h3]; ring

/-- Fourth central moment of $\mathrm{Beta}(a, b)$ bounded by $\frac{3}{a + b + 3}$ times its
variance. -/
lemma betaMeasure_central_fourth_moment_le_mul_variance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, (t - a / (a + b)) ^ 4 ∂betaMeasure a b ≤
      3 / (a + b + 3) * Var[id; betaMeasure a b] := by
  rw [betaMeasure_central_fourth_moment_eq ha hb, TauCeti.Probability.variance_id_betaMeasure ha hb]
  have hS : 0 < a + b := add_pos ha hb
  have hnum : 2 * (a + b) ^ 2 + a * b * (a + b - 6) ≤ (a + b) ^ 2 * (a + b + 2) := by
    have hnn : 0 ≤ (a + b) ^ 2 - a * b := by nlinarith [mul_pos ha hb]
    nlinarith [mul_nonneg hnn hS.le, mul_pos ha hb]
  have ⟨h1, h2, h3⟩ : a + b + 1 ≠ 0 ∧ a + b + 2 ≠ 0 ∧ a + b + 3 ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  calc _ ≤ 3 * a * b * ((a + b) ^ 2 * (a + b + 2)) /
          ((a + b) ^ 4 * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by gcongr
    _ = 3 / (a + b + 3) * (a * b / ((a + b) ^ 2 * (a + b + 1))) := by
        field_simp [hS.ne', h1, h2, h3]

/-- Fourth central moment of $\mathrm{Beta}(a, b)$ ($a, b > 0$) is at most
$\frac{3}{4(a + b)^2}$. -/
theorem betaMeasure_central_fourth_moment_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, (t - a / (a + b)) ^ 4 ∂betaMeasure a b ≤ 3 / (4 * (a + b) ^ 2) := by
  refine (betaMeasure_central_fourth_moment_le_mul_variance ha hb).trans ?_
  rw [TauCeti.Probability.variance_id_betaMeasure ha hb]
  have hS : 0 < a + b := add_pos ha hb
  have hab : a * b ≤ (a + b) ^ 2 / 4 := by nlinarith [sq_nonneg (a - b)]
  calc 3 / (a + b + 3) * (a * b / ((a + b) ^ 2 * (a + b + 1)))
      ≤ 3 / (a + b) * (((a + b) ^ 2 / 4) / ((a + b) ^ 2 * (a + b))) :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hS (by linarith))
          (div_le_div₀ (by positivity) hab (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))) (by positivity) (by positivity)
    _ = 3 / (4 * (a + b) ^ 2) := by field_simp [hS.ne']

/-- Exact fourth central moment of $\mathrm{Beta}(\kappa, \kappa)$ ($\kappa > 0$). -/
lemma betaMeasure_symm_central_fourth_moment_eq {κ : ℝ} (hκ : 0 < κ) :
    ∫ t : ℝ, (t - 1 / 2) ^ 4 ∂betaMeasure κ κ = 3 / (16 * (2 * κ + 1) * (2 * κ + 3)) := by
  rw [← (by field_simp [hκ.ne']; ring : κ / (κ + κ) = 1 / 2),
    betaMeasure_central_fourth_moment_eq hκ hκ, show κ + κ = 2 * κ by ring]
  have ⟨h1, h2, h3⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + 2 ≠ 0 ∧ 2 * κ + 3 ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  field_simp [hκ.ne', h1, h2, h3]; ring

private lemma binary_post_shape_sum {n k : ℕ} (hk : k ≤ n) (κ : ℝ) :
    (κ + (k : ℝ)) + (κ + ((n - k : ℕ) : ℝ)) = 2 * κ + n := by rw [Nat.cast_sub hk]; ring

private lemma measurePreserving_binaryPosterior_eval (n d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ p j) (binaryPosteriorKernel n d κ x)
      (betaMeasure (κ + binaryCoordCount x j) (κ + ((n - binaryCoordCount x j : ℕ) : ℝ))) := by
  let ν : Fin d → Measure ℝ := fun k ↦
    betaMeasure (κ + binaryCoordCount x k) (κ + ((n - binaryCoordCount x k : ℕ) : ℝ))
  let _ (k : Fin d) : IsProbabilityMeasure (ν k) := isProbabilityMeasureBeta
    (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
  refine ⟨(PiLp.continuous_apply 2 _ j).measurable, ?_⟩
  rw [binaryPosteriorKernel_apply, Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ)
    j).measurable (WithLp.measurable_toLp 2 (Fin d → ℝ))]
  exact (measurePreserving_eval ν j).map_eq

private lemma memLp_binaryPosterior_eval (n d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    MemLp (fun p : EuclideanSpace ℝ (Fin d) ↦ p j) 2 (binaryPosteriorKernel n d κ x) := by
  let _ := isMarkovKernel_binaryPosteriorKernel n d hκ
  refine MemLp.of_bound (PiLp.continuous_apply 2 _ j).measurable.aestronglyMeasurable 1 ?_
  filter_upwards [(measurePreserving_binaryPosterior_eval n d hκ x j).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_mem_Icc_betaMeasure _ _)] with p hp
  have hp' : p j ∈ Set.Icc (0 : ℝ) 1 := by simpa using hp
  rw [Real.norm_eq_abs, abs_of_nonneg hp'.1]; exact hp'.2

/-- Coordinatewise mean, variance, and fourth central moment of `binaryPosteriorKernel n d κ x`
(`clm:binary-posterior`). -/
theorem binary_posterior_coord_moments {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    ∫ p, p j ∂binaryPosteriorKernel n d κ x = (binaryPosteriorMean κ x) j ∧
      Var[fun p ↦ p j; binaryPosteriorKernel n d κ x] =
        (binaryPosteriorMean κ x) j * (1 - (binaryPosteriorMean κ x) j) / (2 * κ + n + 1) ∧
      Var[fun p ↦ p j; binaryPosteriorKernel n d κ x] ≤ 1 / (4 * (2 * κ + n + 1)) ∧
      ∫ p, (p j - (binaryPosteriorMean κ x) j) ^ 4 ∂binaryPosteriorKernel n d κ x ≤
        3 / (4 * (2 * κ + n) ^ 2) := by
  let a : ℝ := κ + binaryCoordCount x j; let b : ℝ := κ + ((n - binaryCoordCount x j : ℕ) : ℝ)
  have ha : 0 < a := add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _)
  have hb : 0 < b := add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _)
  let _ := isProbabilityMeasureBeta ha hb
  have hab : a + b = 2 * κ + n := binary_post_shape_sum (binaryCoordCount_le x j) κ
  have hm_eq : a / (a + b) = (binaryPosteriorMean κ x) j := by rw [hab, binaryPosteriorMean_apply]
  have hmp := measurePreserving_binaryPosterior_eval n d hκ x j
  have hm_j : Measurable (fun p : EuclideanSpace ℝ (Fin d) ↦ p j) :=
    (PiLp.continuous_apply 2 _ j).measurable
  have hvar : Var[fun p ↦ p j; binaryPosteriorKernel n d κ x] =
      (binaryPosteriorMean κ x) j * (1 - (binaryPosteriorMean κ x) j) / (2 * κ + n + 1) := by
    change Var[id ∘ (fun p : EuclideanSpace ℝ (Fin d) ↦ p j); binaryPosteriorKernel n d κ x] = _
    rw [← variance_map aestronglyMeasurable_id.aemeasurable hm_j.aemeasurable, hmp.map_eq,
      TauCeti.Probability.variance_id_betaMeasure ha hb, ← hm_eq, hab]
    have ⟨h0, h1⟩ : 2 * κ + n ≠ 0 ∧ 2 * κ + n + 1 ≠ 0 := ⟨by positivity, by positivity⟩
    field_simp [h0, h1]; rw [← hab]; ring
  refine ⟨?_, hvar, ?_, ?_⟩
  · change ∫ p, id (p j) ∂binaryPosteriorKernel n d κ x = _
    rw [← integral_map hm_j.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
    exact (TauCeti.Probability.integral_id_betaMeasure ha hb).trans hm_eq
  · rw [hvar]; have hden : 0 < 2 * κ + n + 1 := by positivity
    exact (div_le_div_of_nonneg_right (b := (1 / 4 : ℝ))
      (by nlinarith [sq_nonneg ((binaryPosteriorMean κ x) j - 1 / 2)]) hden.le).trans_eq
      (by field_simp [hden.ne'])
  · rw [← hm_eq, ← integral_map (f := fun t : ℝ ↦ (t - a / (a + b)) ^ 4) hm_j.aemeasurable
      ((measurable_id.sub measurable_const).pow_const 4).aestronglyMeasurable, hmp.map_eq, ← hab]
    exact betaMeasure_central_fourth_moment_le ha hb

/-- Stronger posterior 4th central moment bound involving `(2 * κ + n + 3)⁻¹` and the posterior
variance. -/
lemma binary_posterior_coord_fourth_moment_le_mul_var {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (j : Fin d) :
    ∫ p, (p j - (binaryPosteriorMean κ x) j) ^ 4 ∂binaryPosteriorKernel n d κ x ≤
      3 / (2 * κ + n + 3) * Var[fun p ↦ p j; binaryPosteriorKernel n d κ x] := by
  let a : ℝ := κ + binaryCoordCount x j; let b : ℝ := κ + ((n - binaryCoordCount x j : ℕ) : ℝ)
  have ha : 0 < a := add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _)
  have hb : 0 < b := add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _)
  have hab : a + b = 2 * κ + n := binary_post_shape_sum (binaryCoordCount_le x j) κ
  have hm_j : Measurable (fun p : EuclideanSpace ℝ (Fin d) ↦ p j) :=
    (PiLp.continuous_apply 2 _ j).measurable
  rw [← (by rw [hab, binaryPosteriorMean_apply] : a / (a + b) = (binaryPosteriorMean κ x) j)]
  change _ ≤ 3 / (2 * κ + n + 3) * Var[id ∘ (fun p ↦ p j); binaryPosteriorKernel n d κ x]
  rw [← integral_map (f := fun t : ℝ ↦ (t - a / (a + b)) ^ 4) hm_j.aemeasurable
      ((measurable_id.sub measurable_const).pow_const 4).aestronglyMeasurable,
    ← variance_map aestronglyMeasurable_id.aemeasurable hm_j.aemeasurable,
    (measurePreserving_binaryPosterior_eval n d hκ x j).map_eq, ← hab]
  exact betaMeasure_central_fourth_moment_le_mul_variance ha hb

/-- Chebyshev tail bound for a square-integrable real random variable with variance at most
$V$. -/
lemma real_abs_sub_integral_ge_le_of_var_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {m V t : ℝ}
    (hm : ∫ ω, X ω ∂μ = m) (hV : Var[X; μ] ≤ V) (ht : 0 < t) :
    μ.real {ω | t ≤ |X ω - m|} ≤ V / t ^ 2 := by
  have hcheb := meas_ge_le_variance_div_sq hX ht; rw [hm] at hcheb
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [← measureReal_def, ENNReal.toReal_ofReal
    (div_nonneg (variance_nonneg (X := X) (μ := μ)) (sq_nonneg t))] at hto
  exact hto.trans (div_le_div_of_nonneg_right hV (sq_nonneg t))

/-- Chebyshev tail bound on `⟪u, p - binaryPosteriorMean κ x⟫_ℝ` under `binaryPosteriorKernel`. -/
lemma binaryPosteriorKernel_real_inner_abs_gt_le {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (u : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    (binaryPosteriorKernel n d κ x).real {p | t ≤ |⟪u, p - binaryPosteriorMean κ x⟫_ℝ|} ≤
      ‖u‖ ^ 2 / (4 * (2 * κ + n + 1) * t ^ 2) := by
  let ν : Fin d → Measure ℝ := fun j ↦
    betaMeasure (κ + binaryCoordCount x j) (κ + ((n - binaryCoordCount x j : ℕ) : ℝ))
  let _ (j : Fin d) : IsProbabilityMeasure (ν j) := isProbabilityMeasureBeta
    (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _))
  let _ := isMarkovKernel_binaryPosteriorKernel n d hκ
  let m := binaryPosteriorMean κ x; let f : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ⟪u, p - m⟫_ℝ
  have hf_meas : Measurable f :=
    (continuous_const.inner (continuous_id.sub continuous_const)).measurable
  let g : Fin d → ℝ → ℝ := fun j y ↦ u j * (y - m j)
  have hg_mem (j : Fin d) : MemLp (g j) 2 (ν j) := MemLp.of_bound
    (continuous_const.mul (continuous_id.sub continuous_const)).aestronglyMeasurable (|u j|) (by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure _ _] with y hy
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_sub_le_one_of_mem_Icc hy (binaryPosteriorMean_mem_Icc hκ x j)))
  have hmem_f : MemLp f 2 (binaryPosteriorKernel n d κ x) := by
    have hae (j : Fin d) : ∀ᵐ p ∂binaryPosteriorKernel n d κ x, p j ∈ Set.Icc (0 : ℝ) 1 :=
      (measurePreserving_binaryPosterior_eval n d hκ x j).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_mem_Icc_betaMeasure _ _)
    refine MemLp.of_bound hf_meas.aestronglyMeasurable (∑ j : Fin d, |u j|) ?_
    filter_upwards [ae_all_iff.mpr hae] with p hp
    rw [Real.norm_eq_abs, show f p = ∑ j : Fin d, u j * (p j - m j) by
      simp [f, PiLp.inner_apply, mul_comm]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_sub_le_one_of_mem_Icc (hp j) (binaryPosteriorMean_mem_Icc hκ x j))
  have hmean0 : ∫ p, f p ∂binaryPosteriorKernel n d κ x = 0 := by
    have hint (j : Fin d) : Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ u j * (p j - m j))
        (binaryPosteriorKernel n d κ x) :=
      (((memLp_binaryPosterior_eval n d hκ x j).sub (memLp_const (m j))).integrable
        one_le_two).const_mul _
    simp_rw [show ∀ p, f p = ∑ j : Fin d, u j * (p j - m j) from fun p ↦ by
      simp [f, PiLp.inner_apply, mul_comm]]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, integral_sub ((memLp_binaryPosterior_eval n d hκ x j).integrable
        one_le_two) (integrable_const _), (binary_posterior_coord_moments hκ x j).1,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hvar : Var[f; binaryPosteriorKernel n d κ x] ≤ ‖u‖ ^ 2 / (4 * (2 * κ + n + 1)) := by
    rw [show binaryPosteriorKernel n d κ x = (Measure.pi ν).map (WithLp.toLp 2) from rfl,
      variance_map hf_meas.aemeasurable (WithLp.measurable_toLp 2 _).aemeasurable]
    change Var[fun q : Fin d → ℝ ↦ f (WithLp.toLp 2 q); Measure.pi ν] ≤ _
    rw [show (fun q : Fin d → ℝ ↦ f (WithLp.toLp 2 q)) = ∑ j : Fin d, fun q ↦ g j (q j) from by
        ext q; simp [f, g, PiLp.inner_apply, mul_comm], variance_sum_pi hg_mem]
    calc ∑ j : Fin d, Var[g j; ν j] = ∑ j : Fin d, (u j) ^ 2 * Var[id; ν j] :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [show g j = fun y ↦ u j * (y - m j) from rfl, variance_const_mul,
              show (fun y : ℝ ↦ y - m j) = (fun y ↦ id y - m j) from rfl,
              variance_sub_const aestronglyMeasurable_id]
      _ ≤ ∑ j : Fin d, (u j) ^ 2 * (1 / (4 * (2 * κ + n + 1))) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
            dsimp only [ν]; rw [← (measurePreserving_binaryPosterior_eval n d hκ x j).map_eq,
              variance_map aestronglyMeasurable_id.aemeasurable
                (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.aemeasurable]
            exact (binary_posterior_coord_moments hκ x j).2.2.1) (sq_nonneg _)
      _ = ‖u‖ ^ 2 / (4 * (2 * κ + n + 1)) := by
          rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
  simpa only [sub_zero, div_div] using real_abs_sub_integral_ge_le_of_var_le hmem_f hmean0 hvar ht

/-- One-sided Chebyshev tail bound on `⟪u, p - binaryPosteriorMean κ x⟫_ℝ` under
`binaryPosteriorKernel`. -/
lemma binaryPosteriorKernel_real_inner_gt_le {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x : Fin n → (Fin d → Bool)) (u : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    (binaryPosteriorKernel n d κ x).real {p | t < ⟪u, p - binaryPosteriorMean κ x⟫_ℝ} ≤
      ‖u‖ ^ 2 / (4 * (2 * κ + n + 1) * t ^ 2) := by
  let _ := isMarkovKernel_binaryPosteriorKernel n d hκ
  exact (measureReal_mono (fun _ hp ↦ (Set.mem_ofPred_eq.mp hp).le.trans (le_abs_self _))).trans
    (binaryPosteriorKernel_real_inner_abs_gt_le hκ x u ht)

/-- Joint-measure posterior inner-product Chebyshev bound when `‖a - p̄‖ ≤ R`. -/
theorem binaryJointMeasure_real_inner_posterior_gt_le {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    {R t : ℝ} (ht : 0 < t) :
    (binaryJointMeasure n d κ A).real
        {q | ‖q.2 - binaryPosteriorMean κ q.1.2‖ ≤ R ∧
          t < ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ} ≤
      R ^ 2 / (4 * (2 * κ + n + 1) * t ^ 2) := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  let _ := isMarkovKernel_binaryPosteriorKernel n d hκ
  let S : Set ((EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)) :=
    {q | ‖q.2 - binaryPosteriorMean κ q.1.2‖ ≤ R ∧
      t < ⟪q.2 - binaryPosteriorMean κ q.1.2, q.1.1 - binaryPosteriorMean κ q.1.2⟫_ℝ}
  have hm_pm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ binaryPosteriorMean κ q.1.2) :=
    (measurable_binaryPosteriorMean κ).comp measurable_fst.snd
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_snd.sub hm_pm).norm (measurable_const (a := R))).inter
      (measurableSet_lt (measurable_const (a := t)) ((continuous_inner (𝕜 := ℝ)).measurable.comp
        ((measurable_snd.sub hm_pm).prodMk (measurable_fst.fst.sub hm_pm))))
  rw [binaryJointMeasure_def, measureReal_markovJoint_eq_posterior (betaPriorMeasure d κ)
    (binarySampleKernel n d) A (binaryMeanMarginal n d κ) (binaryPosteriorKernel n d κ)
    (map_swap_betaPrior_compProd_binarySampleKernel n d hκ) hS]
  have hpt (x : Fin n → (Fin d → Bool)) (a : EuclideanSpace ℝ (Fin d)) :
      (binaryPosteriorKernel n d κ x).real {p | ((p, x), a) ∈ S} ≤
        R ^ 2 / (4 * (2 * κ + n + 1) * t ^ 2) := by
    by_cases ha : ‖a - binaryPosteriorMean κ x‖ ≤ R
    · have h0 : 0 ≤ 4 * (2 * κ + n + 1) * t ^ 2 := by positivity
      exact ((measureReal_mono fun p (hp : p ∈ {p | ((p, x), a) ∈ S}) ↦ hp.2).trans
        (binaryPosteriorKernel_real_inner_gt_le hκ x (a - binaryPosteriorMean κ x) ht)).trans
        (by gcongr)
    · rw [show {p | ((p, x), a) ∈ S} = ∅ by ext p; simp [S, ha], measureReal_empty]; positivity
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg)
    (integrable_const (R ^ 2 / (4 * (2 * κ + n + 1) * t ^ 2))) (ae_of_all _ fun x ↦
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (integrable_const (R ^ 2 / (4 * (2 * κ + n + 1) * t ^ 2)))
        (ae_of_all _ fun a ↦ hpt x a)).trans_eq (by simp))).trans_eq (by simp)

private lemma integrable_coord_sub_binaryPosteriorMean_pow {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    (j : Fin d) (m : ℕ) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
        EuclideanSpace ℝ (Fin d) ↦ (q.1.1 j - (binaryPosteriorMean κ q.1.2) j) ^ m)
      (binaryJointMeasure n d κ A) := by
  let _ := isProbabilityMeasure_binaryJointMeasure n d hκ A
  refine Integrable.of_bound ((((PiLp.continuous_apply 2 _ j).measurable.comp
      measurable_fst.fst).sub ((PiLp.continuous_apply 2 _ j).measurable.comp
        ((measurable_binaryPosteriorMean κ).comp measurable_fst.snd))).pow_const
      m).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Icc_binaryJointMeasure hκ A] with q hq
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _)
    (abs_sub_le_one_of_mem_Icc (hq j) (binaryPosteriorMean_mem_Icc hκ q.1.2 j))

/-- Exact marginal second moment of each posterior error coordinate $p_j - \bar{p}_\kappa(x)_j$
for arbitrary $\kappa > 0$. -/
theorem integral_coord_sub_binaryPosteriorMean_sq {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] (j : Fin d) :
    ∫ q, (q.1.1 j - (binaryPosteriorMean κ q.1.2) j) ^ 2 ∂binaryJointMeasure n d κ A =
      κ / (2 * (2 * κ + 1) * (2 * κ + n)) := by
  let _ := isProbabilityMeasureBeta hκ hκ; let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  let _ := isMarkovKernel_binaryPosteriorKernel n d hκ
  let _ := TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure hκ hκ n
  rw [integral_binaryJoint_eq_posterior hκ A (fun p x ↦ (p j - (binaryPosteriorMean κ x) j) ^ 2)
    (integrable_coord_sub_binaryPosteriorMean_pow hκ A j 2)]
  have hinner (x : Fin n → (Fin d → Bool)) :
      ∫ p, (p j - (binaryPosteriorMean κ x) j) ^ 2 ∂binaryPosteriorKernel n d κ x =
        ((n : ℝ) * κ + κ ^ 2 + n * (binaryCoordCount x j : ℝ) -
          (binaryCoordCount x j : ℝ) ^ 2) / ((2 * κ + n) ^ 2 * (2 * κ + n + 1)) := by
    have hm := binary_posterior_coord_moments hκ x j
    rw [← hm.1, ← variance_eq_integral (memLp_binaryPosterior_eval n d hκ x j).aemeasurable,
      hm.2.1, binaryPosteriorMean_apply]
    have ⟨h0, h1⟩ : 2 * κ + n ≠ 0 ∧ 2 * κ + n + 1 ≠ 0 := ⟨by positivity, by positivity⟩
    field_simp [h0, h1]; ring
  simp_rw [hinner]
  have hlaw : HasLaw (fun x : Fin n → (Fin d → Bool) ↦ (binaryCoordCount x j : ℝ))
      ((TauCeti.Probability.betaBinomialMeasure n κ κ).map (Nat.cast : ℕ → ℝ))
      (binaryMeanMarginal n d κ) :=
    (hasLaw_map Measurable.of_discrete.aemeasurable).comp (hasLaw_binaryCoordCount hκ j)
  rw [← integral_map (f := fun k : ℝ ↦ ((n : ℝ) * κ + κ ^ 2 + (n : ℝ) * k - k ^ 2) /
        ((2 * κ + n) ^ 2 * (2 * κ + n + 1)))
      (φ := fun x : Fin n → (Fin d → Bool) ↦ (binaryCoordCount x j : ℝ))
      Measurable.of_discrete.aemeasurable (((measurable_const.add (measurable_const.mul
        measurable_id)).sub (measurable_id.pow_const 2)).div_const _).aestronglyMeasurable,
    hlaw.map_eq]
  have hint (f : ℝ → ℝ) := TauCeti.Probability.integrable_map_cast_betaBinomialMeasure f n κ κ
  rw [integral_div, integral_sub (hint _) (hint _),
    integral_add (integrable_const _) ((hint (fun k : ℝ ↦ k)).const_mul (n : ℝ)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    TauCeti.Probability.integral_id_map_cast_betaBinomialMeasure hκ hκ n,
    TauCeti.Probability.integral_sq_id_map_cast_betaBinomialMeasure hκ hκ n]
  have ⟨h2k, h2kn, h2kn1⟩ : 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 ∧ 2 * κ + n + 1 ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  field_simp [hκ.ne', h2k, h2kn, h2kn1]; ring

/-- Exact marginal second moment of $\|p - \bar{p}_\kappa(x)\|^2$ for arbitrary $\kappa > 0$. -/
theorem integral_norm_sq_sub_binaryPosteriorMean {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    ∫ q, ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 ∂binaryJointMeasure n d κ A =
      d * (κ / (2 * (2 * κ + 1) * (2 * κ + n))) := by
  simp_rw [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_coord_sub_binaryPosteriorMean_pow hκ A j 2,
    Finset.sum_congr rfl fun j _ ↦ integral_coord_sub_binaryPosteriorMean_sq hκ A j]; simp

/-- Marginal fourth moment of each posterior error coordinate $p_j - \bar{p}_\kappa(x)_j$. -/
theorem integral_coord_sub_binaryPosteriorMean_pow_four_le {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] (j : Fin d) :
    ∫ q, (q.1.1 j - (binaryPosteriorMean κ q.1.2) j) ^ 4 ∂binaryJointMeasure n d κ A ≤
      3 / (2 * κ + n + 3) * (κ / (2 * (2 * κ + 1) * (2 * κ + n))) := by
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  rw [integral_binaryJoint_eq_posterior hκ A (fun p x ↦ (p j - (binaryPosteriorMean κ x) j) ^ 4)
    (integrable_coord_sub_binaryPosteriorMean_pow hκ A j 4)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    (Integrable.const_mul (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (1 / (4 * (2 * κ + n + 1))) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg
          (variance_nonneg (X := fun p ↦ p j) (μ := binaryPosteriorKernel n d κ x))]
        exact (binary_posterior_coord_moments hκ x j).2.2.1)) _)
    (ae_of_all _ fun x ↦ binary_posterior_coord_fourth_moment_le_mul_var hκ x j)).trans_eq ?_
  rw [integral_const_mul, ← integral_coord_sub_binaryPosteriorMean_sq hκ A j,
    integral_binaryJoint_eq_posterior hκ A (fun p x ↦ (p j - (binaryPosteriorMean κ x) j) ^ 2)
      (integrable_coord_sub_binaryPosteriorMean_pow hκ A j 2)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [variance_eq_integral (memLp_binaryPosterior_eval n d hκ x j).aemeasurable,
    (binary_posterior_coord_moments hκ x j).1]

/-- Variance upper bound for a sum of independent random variables with bounded second
moments. -/
lemma variance_sum_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : Fin d → Ω → ℝ} {B : ℝ} (hind : iIndepFun Z μ)
    (hZ : ∀ j, MemLp (Z j) 2 μ) (hB : ∀ j, ∫ ω, Z j ω ^ 2 ∂μ ≤ B) :
    Var[∑ j : Fin d, Z j; μ] ≤ d * B := by
  rw [IndepFun.variance_sum (fun j _ ↦ hZ j) (fun _ _ _ _ hij ↦ hind.indepFun hij)]
  exact (Finset.sum_le_sum fun j _ ↦
    (variance_le_expectation_sq (hZ j).aestronglyMeasurable).trans (hB j)).trans_eq (by simp)

/-- Square-integrability of `‖u - v‖ ^ 2` when coordinates differ by at most $1$ almost
surely. -/
lemma memLp_norm_sq_sub_of_ae_coord_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : Measurable u) (hv : Measurable v) (hbd : ∀ᵐ ω ∂μ, ∀ j : Fin d, |u ω j - v ω j| ≤ 1) :
    MemLp (fun ω ↦ ‖u ω - v ω‖ ^ 2) 2 μ := by
  refine MemLp.of_bound ((hu.sub hv).norm.pow_const 2).aestronglyMeasurable d ?_
  filter_upwards [hbd] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (norm_sq_le_of_coord_abs_le fun j ↦ hω j).trans_eq (by simp)

/-- Variance bound on $\|p - \bar{p}_\kappa(x)\|^2$ under `binaryJointMeasure n d κ A`. -/
theorem variance_norm_sq_sub_binaryPosteriorMean_le {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A] :
    Var[fun q ↦ ‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2; binaryJointMeasure n d κ A] ≤
      d * (3 / (2 * κ + n + 3) * (κ / (2 * (2 * κ + 1) * (2 * κ + n)))) := by
  let _ := isProbabilityMeasure_betaPriorMeasure d hκ
  let _ := isProbabilityMeasure_binaryJointMeasure n d hκ A
  let μ₀ := betaPriorMeasure d κ ⊗ₘ binarySampleKernel n d
  have hmp : MeasurePreserving (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1) (binaryJointMeasure n d κ A) μ₀ :=
    ⟨measurable_fst, map_fst_binaryJointMeasure n d hκ A⟩
  have hmp_p : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) ↦ w.1)
      μ₀ (betaPriorMeasure d κ) := ⟨measurable_fst, by rw [← Measure.fst, Measure.fst_compProd]⟩
  let colCount : (Fin n → Bool) → ℕ :=
    fun c ↦ (Finset.univ.filter fun i : Fin n ↦ c i = true).card
  let f : Fin d → ℝ × (Fin n → Bool) → ℝ :=
    fun _ w ↦ (w.1 - (κ + (colCount w.2 : ℝ)) / (2 * κ + n)) ^ 2
  have hf_meas (j : Fin d) : Measurable (f j) := (measurable_fst.sub ((measurable_const.add
    ((Measurable.of_discrete (f := fun c : Fin n → Bool ↦ (colCount c : ℝ))).comp
      measurable_snd)).div_const _)).pow_const 2
  let Z : Fin d → EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) → ℝ :=
    fun j w ↦ (w.1 j - (binaryPosteriorMean κ w.2) j) ^ 2
  have hZ_eq (j : Fin d) : Z j = fun w ↦ f j (w.1 j, fun i ↦ w.2 i j) := by
    ext w; simp [Z, f, binaryPosteriorMean_apply, binaryCoordCount_def, colCount]
  have hZ_meas (j : Fin d) : Measurable (Z j) := hZ_eq j ▸ (hf_meas j).comp
    (((PiLp.continuous_apply 2 _ j).measurable.comp measurable_fst).prodMk
      ((Measurable.of_discrete (f := fun x : Fin n → (Fin d → Bool) ↦ fun i ↦ x i j)).comp
        measurable_snd))
  have hindep : iIndepFun Z μ₀ :=
    (show Z = fun j w ↦ f j (w.1 j, fun i ↦ w.2 i j) from funext hZ_eq) ▸
      iIndepFun_binaryPriorSample_coords (n := n) (d := d) hκ f hf_meas
  have hZ_mem (j : Fin d) : MemLp (Z j) 2 μ₀ := by
    refine MemLp.of_bound (hZ_meas j).aestronglyMeasurable 1 ?_
    filter_upwards [hmp_p.quasiMeasurePreserving.ae (ae_mem_Icc_betaPriorMeasure d hκ)] with w hw
    have hw' : ∀ j : Fin d, w.1 j ∈ Set.Icc (0 : ℝ) 1 := by simpa using hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact abs_sub_le_one_of_mem_Icc (hw' j) (binaryPosteriorMean_mem_Icc hκ w.2 j)
  have hm_norm : Measurable (fun w : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) ↦
      ‖w.1 - binaryPosteriorMean κ w.2‖ ^ 2) := (continuous_norm.measurable.comp
    (measurable_fst.sub ((measurable_binaryPosteriorMean κ).comp measurable_snd))).pow_const 2
  change Var[(fun w : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) ↦
      ‖w.1 - binaryPosteriorMean κ w.2‖ ^ 2) ∘ Prod.fst; binaryJointMeasure n d κ A] ≤ _
  rw [← variance_map hm_norm.aemeasurable measurable_fst.aemeasurable, hmp.map_eq,
    show (fun w : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) ↦
        ‖w.1 - binaryPosteriorMean κ w.2‖ ^ 2) = ∑ j : Fin d, Z j from by
      ext w; simp [Z, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs]]
  refine variance_sum_le_of_integral_sq_le hindep hZ_mem fun j ↦ ?_
  rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
    ((hZ_meas j).pow_const 2).aestronglyMeasurable]
  simpa [Z, show ∀ a : ℝ, (a ^ 2) ^ 2 = a ^ 4 from fun a ↦ by ring] using
    integral_coord_sub_binaryPosteriorMean_pow_four_le hκ A j

/-- Chebyshev tail bound on $\|p - \bar{p}_\kappa(x)\|^2$ deviating from its marginal mean. -/
theorem binaryJointMeasure_real_norm_sq_sub_posteriorMean_dev_le {n d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel A]
    {t : ℝ} (ht : 0 < t) :
    (binaryJointMeasure n d κ A).real
        {q | t ≤ |‖q.1.1 - binaryPosteriorMean κ q.1.2‖ ^ 2 -
          d * (κ / (2 * (2 * κ + 1) * (2 * κ + n)))|} ≤
      d * (3 / (2 * κ + n + 3) * (κ / (2 * (2 * κ + 1) * (2 * κ + n)))) / t ^ 2 := by
  let _ := isProbabilityMeasure_binaryJointMeasure n d hκ A
  refine real_abs_sub_integral_ge_le_of_var_le
    (memLp_norm_sq_sub_of_ae_coord_le_one measurable_fst.fst
      ((measurable_binaryPosteriorMean κ).comp measurable_fst.snd) ?_)
    (integral_norm_sq_sub_binaryPosteriorMean hκ A)
    (variance_norm_sq_sub_binaryPosteriorMean_le hκ A) ht
  filter_upwards [ae_mem_Icc_binaryJointMeasure hκ A] with q hq j
  exact abs_sub_le_one_of_mem_Icc (hq j) (binaryPosteriorMean_mem_Icc hκ q.1.2 j)

/-- Exact fourth central moment of the binomial distribution $\mathrm{Bin}(n, p)$. -/
theorem binomial_central_fourth_moment_eq (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - n * (p : ℝ)) ^ 4 ∂binomial n p =
      (n : ℝ) * (p : ℝ) * (1 - p) * (1 + 3 * ((n : ℝ) - 2) * (p : ℝ) * (1 - p)) := by
  induction n with
  | zero => simp [ProbabilityTheory.binomial_zero]
  | succ n ih =>
    have hint_conv : Integrable (fun k : ℕ ↦ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 4)
        (binomial n p ∗ binomial 1 p) := by
      rw [TauCeti.Probability.binomial_conv_binomial n 1 p]; exact integrable_binomial _
    rw [← TauCeti.Probability.binomial_conv_binomial n 1 p, integral_conv hint_conv]
    have hstep (k₁ : ℕ) :
        ∫ k₂ : ℕ, (((k₁ + k₂ : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 4 ∂binomial 1 p =
          ((k₁ : ℝ) - n * (p : ℝ)) ^ 4 + 6 * (p : ℝ) * (1 - p) * ((k₁ : ℝ) - n * (p : ℝ)) ^ 2 +
            4 * (p : ℝ) * (1 - p) * (1 - 2 * p) * ((k₁ : ℝ) - n * (p : ℝ)) +
            (p : ℝ) * (1 - p) * (1 - 3 * (p : ℝ) * (1 - p)) := by
      rw [binomial_one_eq_bernoulliMeasure, integral_bernoulliMeasure]
      simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, add_zero]; ring
    simp_rw [hstep]
    have hid : ∫ k₁ : ℕ, (k₁ : ℝ) ∂binomial n p = (p : ℝ) * n :=
      integral_of_hasLaw_binomial ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hm1 : ∫ k₁ : ℕ, ((k₁ : ℝ) - n * (p : ℝ)) ∂binomial n p = 0 := by
      rw [integral_sub (integrable_binomial _) (integrable_const _), hid, integral_const,
        probReal_univ, smul_eq_mul, one_mul]; ring
    have hm2 : ∫ k₁ : ℕ, ((k₁ : ℝ) - n * (p : ℝ)) ^ 2 ∂binomial n p =
        (n : ℝ) * (p : ℝ) * (1 - p) := by
      have hsq : ∫ k₁ : ℕ, (k₁ : ℝ) ^ 2 ∂binomial n p =
          (p : ℝ) * (1 - p) * n + ((p : ℝ) * n) ^ 2 := by
        have hi := TauCeti.Probability.integral_sq_id_map_cast_binomial n p
        rwa [integral_map Measurable.of_discrete.aemeasurable
          (continuous_pow 2).aestronglyMeasurable] at hi
      rw [show (fun k₁ : ℕ ↦ ((k₁ : ℝ) - n * (p : ℝ)) ^ 2) = fun k₁ : ℕ ↦
          ((k₁ : ℝ) ^ 2 - (2 * n * p) * (k₁ : ℝ)) + (n * (p : ℝ)) ^ 2 from by ext k₁; ring,
        integral_add (integrable_binomial _) (integrable_const _),
        integral_sub (integrable_binomial _) (integrable_binomial _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul, hsq, hid]; ring
    rw [integral_add (integrable_binomial _) (integrable_const _),
      integral_add (integrable_binomial _) (integrable_binomial _),
      integral_add (integrable_binomial _) (integrable_binomial _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, ih, hm2, hm1]
    push_cast; ring

/-- Upper bound $\mathbb{E}[(K - np)^4] \le n^2 p (1 - p)$ for $\mathrm{Bin}(n, p)$. -/
lemma binomial_central_fourth_moment_le_mul (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - n * (p : ℝ)) ^ 4 ∂binomial n p ≤ (n : ℝ) ^ 2 * (p : ℝ) * (1 - p) := by
  rw [binomial_central_fourth_moment_eq n p]
  have hpq : (p : ℝ) * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  rcases n with _ | _ | n
  · simp
  · norm_num; nlinarith [mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]
  · have hnn : 0 ≤ ((n + 2 : ℕ) : ℝ) - 2 := by push_cast; linarith
    have hnn' : 0 ≤ ((n + 2 : ℕ) : ℝ) * (p : ℝ) * (1 - p) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.2.1) (sub_nonneg.mpr p.2.2)
    have hfac : 1 + 3 * (((n + 2 : ℕ) : ℝ) - 2) * (p : ℝ) * (1 - p) ≤
        1 + 3 * (((n + 2 : ℕ) : ℝ) - 2) * (1 / 4) := by nlinarith
    have hlin : 1 + 3 * (((n + 2 : ℕ) : ℝ) - 2) * (1 / 4) ≤ ((n + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    calc ((n + 2 : ℕ) : ℝ) * (p : ℝ) * (1 - p) *
          (1 + 3 * (((n + 2 : ℕ) : ℝ) - 2) * (p : ℝ) * (1 - p))
        ≤ ((n + 2 : ℕ) : ℝ) * (p : ℝ) * (1 - p) *
            (1 + 3 * (((n + 2 : ℕ) : ℝ) - 2) * (1 / 4)) := mul_le_mul_of_nonneg_left hfac hnn'
      _ ≤ ((n + 2 : ℕ) : ℝ) * (p : ℝ) * (1 - p) * ((n + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlin hnn'
      _ = ((n + 2 : ℕ) : ℝ) ^ 2 * (p : ℝ) * (1 - p) := by ring

/-- Exact marginal second moment of each residual coordinate
$\bar{x}_j - \bar{p}_\kappa(x)_j$ for $n > 0, \kappa > 0$. -/
theorem integral_sampleMean_sub_binaryPosteriorMean_sq {n d : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : 0 < κ)
    (j : Fin d) :
    ∫ x, (sampleMean (fun i ↦ boolVec (x i)) j - (binaryPosteriorMean κ x) j) ^ 2
        ∂binaryMeanMarginal n d κ =
      κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n)) := by
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  let _ := TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure hκ hκ n
  have hlaw : HasLaw (fun x : Fin n → (Fin d → Bool) ↦ (binaryCoordCount x j : ℝ))
      ((TauCeti.Probability.betaBinomialMeasure n κ κ).map (Nat.cast : ℕ → ℝ))
      (binaryMeanMarginal n d κ) :=
    (hasLaw_map Measurable.of_discrete.aemeasurable).comp (hasLaw_binaryCoordCount hκ j)
  rw [show (fun x : Fin n → (Fin d → Bool) ↦
        (sampleMean (fun i ↦ boolVec (x i)) j - (binaryPosteriorMean κ x) j) ^ 2) =
      fun x ↦ (2 * κ / (n * (2 * κ + n))) ^ 2 * ((binaryCoordCount x j : ℝ) - (n : ℝ) / 2) ^ 2 by
        ext x; have hs := sampleMean_boolVec_sub_binaryPosteriorMean_apply hn hκ.le x j
        rw [PiLp.sub_apply] at hs; simp only [hs]; ring,
    ← integral_map (f := fun k : ℝ ↦ (2 * κ / (n * (2 * κ + n))) ^ 2 * (k - (n : ℝ) / 2) ^ 2)
      (φ := fun x : Fin n → (Fin d → Bool) ↦ (binaryCoordCount x j : ℝ))
      Measurable.of_discrete.aemeasurable (measurable_const.mul
        ((measurable_id.sub measurable_const).pow_const 2)).aestronglyMeasurable,
    hlaw.map_eq, integral_const_mul]
  have hmean : ∫ k : ℝ, k ∂((TauCeti.Probability.betaBinomialMeasure n κ κ).map
      (Nat.cast : ℕ → ℝ)) = (n : ℝ) / 2 := by
    rw [TauCeti.Probability.integral_id_map_cast_betaBinomialMeasure hκ hκ n]
    field_simp [hκ.ne']; ring
  have hvar : Var[id; ((TauCeti.Probability.betaBinomialMeasure n κ κ).map
      (Nat.cast : ℕ → ℝ))] =
      ∫ k : ℝ, (k - (n : ℝ) / 2) ^ 2 ∂((TauCeti.Probability.betaBinomialMeasure n κ κ).map
        (Nat.cast : ℕ → ℝ)) := by
    rw [variance_eq_integral aestronglyMeasurable_id.aemeasurable,
      show ∫ k : ℝ, id k ∂((TauCeti.Probability.betaBinomialMeasure n κ κ).map
        (Nat.cast : ℕ → ℝ)) = (n : ℝ) / 2 from hmean]; rfl
  rw [← hvar, TauCeti.Probability.variance_id_map_cast_betaBinomialMeasure hκ hκ n]
  have ⟨hn_ne, h1, h2⟩ : (n : ℝ) ≠ 0 ∧ 2 * κ + 1 ≠ 0 ∧ 2 * κ + n ≠ 0 :=
    ⟨Nat.cast_ne_zero.mpr hn.ne', by positivity, by positivity⟩
  field_simp [hκ.ne', hn_ne, h1, h2]; ring

/-- Exact marginal second moment of $\|\bar{x} - \bar{p}_\kappa(x)\|^2$ for $n > 0, \kappa > 0$. -/
theorem integral_norm_sq_sampleMean_sub_binaryPosteriorMean {n d : ℕ} (hn : 0 < n) {κ : ℝ}
    (hκ : 0 < κ) :
    ∫ x, ‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ^ 2
        ∂binaryMeanMarginal n d κ =
      d * (κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))) := by
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  simp_rw [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum Finset.univ fun j _ ↦
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
        have hs := abs_sampleMean_boolVec_sub_binaryPosteriorMean_coord_le hn hκ.le x j
        rw [PiLp.sub_apply] at hs; exact hs.trans ((div_le_one (by positivity)).mpr (by linarith))),
    Finset.sum_congr rfl fun j _ ↦ integral_sampleMean_sub_binaryPosteriorMean_sq hn hκ j]; simp

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h4 := (show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring).symm ▸
    pow_le_pow_left₀ (sq_nonneg _) h2 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

/-- Fourth-moment bound on each residual coordinate $\bar{x}_j - \bar{p}_\kappa(x)_j$
for arbitrary $n > 0, \kappa > 0$. -/
theorem integral_sampleMean_sub_binaryPosteriorMean_pow_four_le {n d : ℕ} (hn : 0 < n)
    {κ : ℝ} (hκ : 0 < κ) (j : Fin d) :
    ∫ x, (sampleMean (fun i ↦ boolVec (x i)) j - (binaryPosteriorMean κ x) j) ^ 4
        ∂binaryMeanMarginal n d κ ≤
      56 * (κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))) ^ 2 := by
  let _ := isProbabilityMeasureBeta hκ hκ; let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  let c : ℝ := (2 * κ / (n * (2 * κ + n))) ^ 4; have hc0 : 0 ≤ c := by positivity
  let g₄ : ℕ → ℝ := fun k ↦ c * ((k : ℝ) - (n : ℝ) / 2) ^ 4
  rw [show (fun x : Fin n → (Fin d → Bool) ↦
        (sampleMean (fun i ↦ boolVec (x i)) j - (binaryPosteriorMean κ x) j) ^ 4) =
      fun x ↦ g₄ (binaryCoordCount x j) by
        ext x; have hs := sampleMean_boolVec_sub_binaryPosteriorMean_apply hn hκ.le x j
        rw [PiLp.sub_apply] at hs; simp only [g₄, hs, c]; ring,
    ← integral_map (f := g₄) (φ := fun x : Fin n → (Fin d → Bool) ↦ binaryCoordCount x j)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    (hasLaw_binaryCoordCount hκ j).map_eq,
    TauCeti.Probability.integral_betaBinomialMeasure_eq_integral hκ hκ n]
  have hpt : ∀ᵐ t ∂betaMeasure κ κ,
      ∫ k : ℕ, c * ((k : ℝ) - (n : ℝ) / 2) ^ 4 ∂binomial n (Set.projIcc 0 1 zero_le_one t) ≤
        c * 8 * ((n : ℝ) ^ 2 * t * (1 - t) + (n : ℝ) ^ 4 * (t - 1 / 2) ^ 4) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure κ κ] with t ht
    have ht_proj : (Set.projIcc 0 1 zero_le_one t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩)
    calc ∫ k : ℕ, c * ((k : ℝ) - (n : ℝ) / 2) ^ 4 ∂binomial n (Set.projIcc 0 1 zero_le_one t)
        = c * ∫ k : ℕ, ((k : ℝ) - (n : ℝ) / 2) ^ 4 ∂binomial n (Set.projIcc 0 1 zero_le_one t) :=
          integral_const_mul c _
      _ ≤ c * ∫ k : ℕ, 8 * (((k : ℝ) - n * t) ^ 4 + (n : ℝ) ^ 4 * (t - 1 / 2) ^ 4)
            ∂binomial n (Set.projIcc 0 1 zero_le_one t) :=
          mul_le_mul_of_nonneg_left (integral_mono (integrable_binomial _) (integrable_binomial _)
            fun k ↦ (show (k : ℝ) - (n : ℝ) / 2 = ((k : ℝ) - n * t) + n * (t - 1 / 2) by ring) ▸
              (add_pow_four_le _ _).trans_eq (by ring)) hc0
      _ = c * 8 * ((∫ k : ℕ, ((k : ℝ) - n * t) ^ 4 ∂binomial n (Set.projIcc 0 1 zero_le_one t)) +
            (n : ℝ) ^ 4 * (t - 1 / 2) ^ 4) := by
          rw [integral_const_mul, integral_add (integrable_binomial _) (integrable_const _),
            integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
      _ ≤ c * 8 * ((n : ℝ) ^ 2 * t * (1 - t) + (n : ℝ) ^ 4 * (t - 1 / 2) ^ 4) := by
          have hb := binomial_central_fourth_moment_le_mul n (Set.projIcc 0 1 zero_le_one t)
          rw [ht_proj] at hb; gcongr
  have hint := TauCeti.Probability.integrable_pow_betaMeasure hκ hκ
  have hint1 : Integrable (fun t : ℝ ↦ t) (betaMeasure κ κ) := by simpa using hint 1
  have hInt_p : Integrable (fun t : ℝ ↦ t * (1 - t)) (betaMeasure κ κ) :=
    (show (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ t - t ^ 2 by ext t; ring) ▸ hint1.sub (hint 2)
  have hInt_np : Integrable (fun t : ℝ ↦ (n : ℝ) ^ 2 * t * (1 - t)) (betaMeasure κ κ) := by
    simpa only [mul_assoc] using hInt_p.const_mul ((n : ℝ) ^ 2)
  have hInt_4 : Integrable (fun t : ℝ ↦ (t - 1 / 2) ^ 4) (betaMeasure κ κ) :=
    Integrable.of_bound ((continuous_id.sub continuous_const).pow 4).aestronglyMeasurable 1 (by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure κ κ] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (t - 1 / 2) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg (t - 1 / 2)])
  have hInt_sum : Integrable (fun t : ℝ ↦
      (n : ℝ) ^ 2 * t * (1 - t) + (n : ℝ) ^ 4 * (t - 1 / 2) ^ 4) (betaMeasure κ κ) :=
    hInt_np.add (hInt_4.const_mul ((n : ℝ) ^ 4))
  have hLHS_int : Integrable (fun t : ℝ ↦ ∫ k : ℕ, c * ((k : ℝ) - (n : ℝ) / 2) ^ 4
      ∂binomial n (Set.projIcc 0 1 zero_le_one t)) (betaMeasure κ κ) := by
    let pI : ℝ → ℝ := fun t ↦ (Set.projIcc 0 1 zero_le_one t : ℝ)
    have hpI_m : Measurable pI := (continuous_subtype_val.comp continuous_projIcc).measurable
    simp_rw [integral_binomial, smul_eq_mul]
    refine integrable_finsetSum _ fun k _ ↦ Integrable.of_bound (((measurable_const.mul
      (hpI_m.pow_const k)).mul ((measurable_const.sub hpI_m).pow_const (n - k))).mul
        measurable_const).aestronglyMeasurable
      ((n.choose k : ℝ) * (c * ((k : ℝ) - (n : ℝ) / 2) ^ 4)) (ae_of_all _ fun t ↦ ?_)
    have hp : 0 ≤ pI t ∧ pI t ≤ 1 := (Set.projIcc 0 1 zero_le_one t).2
    have hp0 : 0 ≤ pI t := hp.1
    have hq0 : 0 ≤ 1 - pI t := sub_nonneg.mpr hp.2
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : pI t ^ k * (1 - pI t) ^ (n - k) ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg hq0 _) (pow_le_one₀ hp0 hp.2)).trans
        (pow_le_one₀ hq0 (by linarith))
    calc (n.choose k : ℝ) * pI t ^ k * (1 - pI t) ^ (n - k) * (c * ((k : ℝ) - n / 2) ^ 4)
        = (n.choose k : ℝ) * (pI t ^ k * (1 - pI t) ^ (n - k)) *
            (c * ((k : ℝ) - n / 2) ^ 4) := by ring
      _ ≤ (n.choose k : ℝ) * 1 * (c * ((k : ℝ) - n / 2) ^ 4) := by gcongr
      _ = _ := by ring
  have hint_p_val : ∫ t : ℝ, t * (1 - t) ∂betaMeasure κ κ = κ / (2 * (2 * κ + 1)) := by
    have hm2 : ∫ t : ℝ, t ^ 2 ∂betaMeasure κ κ = κ * (κ + 1) / ((κ + κ) * (κ + κ + 1)) := by
      rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hκ hκ 2, Finset.prod_range_succ,
        Finset.prod_range_one]; simp [div_mul_div_comm]
    rw [show (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ t - t ^ 2 from by ext t; ring,
      integral_sub hint1 (hint 2), TauCeti.Probability.integral_id_betaMeasure hκ hκ, hm2]
    have h2k : 2 * κ + 1 ≠ 0 := by positivity
    field_simp [hκ.ne', h2k]; ring
  refine (integral_mono_ae hLHS_int (hInt_sum.const_mul (c * 8)) hpt).trans ?_
  rw [integral_const_mul, integral_add hInt_np (hInt_4.const_mul ((n : ℝ) ^ 4)),
    show ∫ t : ℝ, (n : ℝ) ^ 2 * t * (1 - t) ∂betaMeasure κ κ =
      (n : ℝ) ^ 2 * ∫ t : ℝ, t * (1 - t) ∂betaMeasure κ κ from by
      simp_rw [mul_assoc]; exact integral_const_mul _ _,
    integral_const_mul, hint_p_val, betaMeasure_symm_central_fourth_moment_eq hκ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ⟨h2k, h2k3, h2kn⟩ : 0 < 2 * κ + 1 ∧ 0 < 2 * κ + 3 ∧ 0 < 2 * κ + n :=
    ⟨by positivity, by positivity, by positivity⟩
  have hpow1 : (2 * κ + 1) * (2 * κ) ≤ (2 * κ + n) ^ 2 := by nlinarith
  have hpow2 : (n : ℝ) ^ 2 * (2 * κ + 1) ≤ (2 * κ + n) ^ 2 * (2 * κ + 3) :=
    mul_le_mul (pow_le_pow_left₀ hn_pos.le (by linarith) 2) (by linarith) h2k.le (sq_nonneg _)
  calc c * 8 * ((n : ℝ) ^ 2 * (κ / (2 * (2 * κ + 1))) +
          (n : ℝ) ^ 4 * (3 / (16 * (2 * κ + 1) * (2 * κ + 3))))
      = (32 * κ ^ 4 * ((2 * κ + 1) * (2 * κ)) * (2 * κ + 3) +
          24 * κ ^ 4 * ((n : ℝ) ^ 2 * (2 * κ + 1))) /
          (n ^ 2 * (2 * κ + 1) ^ 2 * (2 * κ + 3) * (2 * κ + n) ^ 4) := by
        dsimp only [c]; field_simp [hn_pos.ne', h2k.ne', h2k3.ne', h2kn.ne']; ring
    _ ≤ (32 * κ ^ 4 * (2 * κ + n) ^ 2 * (2 * κ + 3) +
          24 * κ ^ 4 * ((2 * κ + n) ^ 2 * (2 * κ + 3))) /
          (n ^ 2 * (2 * κ + 1) ^ 2 * (2 * κ + 3) * (2 * κ + n) ^ 4) := by gcongr
    _ = 56 * (κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))) ^ 2 := by
        field_simp [hn_pos.ne', h2k.ne', h2k3.ne', h2kn.ne']; ring

/-- Variance bound on $\|\bar{x} - \bar{p}_\kappa(x)\|^2$ under `binaryMeanMarginal n d κ`. -/
theorem variance_norm_sq_sampleMean_sub_binaryPosteriorMean_le {n d : ℕ} (hn : 0 < n) {κ : ℝ}
    (hκ : 0 < κ) :
    Var[fun x ↦ ‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ^ 2;
        binaryMeanMarginal n d κ] ≤
      d * (56 * (κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))) ^ 2) := by
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  let Z : Fin d → (Fin n → (Fin d → Bool)) → ℝ := fun j x ↦
    (sampleMean (fun i ↦ boolVec (x i)) j - (binaryPosteriorMean κ x) j) ^ 2
  have hindep : iIndepFun Z (binaryMeanMarginal n d κ) := by
    rw [show Z = fun j x ↦ (fun k : ℕ ↦ (2 * κ / (n * (2 * κ + n)) *
        ((k : ℝ) - n / 2)) ^ 2) (binaryCoordCount x j) from funext fun j ↦ by
      ext x; have hs := sampleMean_boolVec_sub_binaryPosteriorMean_apply hn hκ.le x j
      rw [PiLp.sub_apply] at hs; simp only [Z, hs]; ring]
    exact (iIndepFun_binaryCoordCount hκ).comp
      (fun (_ : Fin d) (k : ℕ) ↦ (2 * κ / (n * (2 * κ + n)) * ((k : ℝ) - n / 2)) ^ 2)
      fun _ ↦ Measurable.of_discrete
  have hZ_mem (j : Fin d) : MemLp (Z j) 2 (binaryMeanMarginal n d κ) :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
      have hs := abs_sampleMean_boolVec_sub_binaryPosteriorMean_coord_le hn hκ.le x j
      rw [PiLp.sub_apply] at hs; exact hs.trans ((div_le_one (by positivity)).mpr (by linarith)))
  rw [show (fun x : Fin n → (Fin d → Bool) ↦
        ‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ^ 2) =
      ∑ j : Fin d, Z j from by ext x; simp [Z, EuclideanSpace.norm_sq_eq, PiLp.sub_apply]]
  refine variance_sum_le_of_integral_sq_le hindep hZ_mem fun j ↦ ?_
  simpa [Z, show ∀ a : ℝ, (a ^ 2) ^ 2 = a ^ 4 from fun a ↦ by ring] using
    integral_sampleMean_sub_binaryPosteriorMean_pow_four_le hn hκ j

/-- Chebyshev tail bound on $\|\bar{x} - \bar{p}_\kappa(x)\|^2$ deviating from its marginal mean. -/
theorem binaryMeanMarginal_real_norm_sq_sampleMean_sub_posteriorMean_dev_le {n d : ℕ} (hn : 0 < n)
    {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    (binaryMeanMarginal n d κ).real
        {x | t ≤ |‖sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x‖ ^ 2 -
          d * (κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n)))|} ≤
      d * (56 * (κ ^ 2 / (n * (2 * κ + 1) * (2 * κ + n))) ^ 2) / t ^ 2 := by
  let _ := isProbabilityMeasure_binaryMeanMarginal n d hκ
  refine real_abs_sub_integral_ge_le_of_var_le
    (memLp_norm_sq_sub_of_ae_coord_le_one Measurable.of_discrete (measurable_binaryPosteriorMean κ)
      (ae_of_all _ fun x j ↦ by
        have hs := abs_sampleMean_boolVec_sub_binaryPosteriorMean_coord_le hn hκ.le x j
        rw [PiLp.sub_apply] at hs; exact hs.trans ((div_le_one (by positivity)).mpr (by linarith))))
    (integral_norm_sq_sampleMean_sub_binaryPosteriorMean hn hκ)
    (variance_norm_sq_sampleMean_sub_binaryPosteriorMean_le hn hκ) ht

end Moments

end Papers.arxiv_2610_36458
