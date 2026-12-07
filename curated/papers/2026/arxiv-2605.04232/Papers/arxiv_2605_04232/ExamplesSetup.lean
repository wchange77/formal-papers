module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04232.ConcentrationCore
public import Papers.arxiv_2605_04232.PNDecomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Shared Parameters, Uniform Moments, and PN Decomposition Helpers for Worked Examples

This module provides the IEEE 754 single-precision floating-point parameters, `Uniform[-1, 1]`
product-distribution moment lemmas, conditional uniform restriction identities, and polynomial
PN-decomposition evaluation helpers shared across the worked examples of Yichen Tao, Hongfei Fu,
Jiawei Chen, and Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via
Concentration Inequalities" (`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.singlePrecEps`, `singlePrecDelta`, `exUniformDist`, `exSpanningSign`,
  and `ae_mem_Icc_exUniformDist`: single-precision parameters (`ε = 2 ^ (-24 : ℤ)`,
  `δ = 2 ^ (-150 : ℤ)`), independent `Uniform[-1, 1]` marginals over `Fin 3 → ℝ`, and the
  unconstrained `VarSign.spanning` specification.
* `Papers.arxiv_2605_04232.integral_uniform_negOne_one_one`, `integral_uniform_negOne_one_id`,
  `integral_uniform_negOne_one_sq`, `integral_uniform_negOne_one_abs`,
  `integral_uniform_negOne_one_abs_pow`, `cond_uniform_subset_Ioc`, `cond_uniform_subset_Icc`,
  `integral_sub_const_sq`, and `uniform_variance_eq`: uniform raw/absolute moments and conditional
  uniform sub-interval measures.
* `Papers.arxiv_2605_04232.absBoundPoly_spanning_X0_X1_terms`: exact closed-form evaluation of
  `absBoundPoly exSpanningSign` on trilinear polynomials of the form
  `c₀₁ * x₀ * x₁ + c₂ * x₂ + c₀₁₂ * x₀ * x₁ * x₂`.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 2.3, Section 3.1,
  Section 3.2, and Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped BigOperators Function

namespace Papers.arxiv_2605_04232

/-! ### 1. Floating-Point Parameters and Input Distributions -/

/-- IEEE 754 binary32 (single-precision) unit round-off `ε = 2 ^ (-24 : ℤ)`. -/
def singlePrecEps : ℝ := (2 : ℝ) ^ (-24 : ℤ)

/-- IEEE 754 binary32 (single-precision) subnormal underflow bound `δ = 2 ^ (-150 : ℤ)`. -/
def singlePrecDelta : ℝ := ((2 : ℝ) ^ (-30 : ℤ)) ^ 5

theorem singlePrecEps_def : singlePrecEps = (2 : ℝ) ^ (-24 : ℤ) := by rw [singlePrecEps]

theorem singlePrecDelta_def : singlePrecDelta = (2 : ℝ) ^ (-150 : ℤ) := by
  rw [singlePrecDelta, ← zpow_natCast, ← zpow_mul]; norm_num

theorem singlePrecEps_pos : 0 < singlePrecEps := by rw [singlePrecEps_def]; positivity
theorem singlePrecDelta_pos : 0 < singlePrecDelta := by rw [singlePrecDelta]; positivity

theorem singlePrecEps_eq_inv : singlePrecEps = (1 / (2 ^ 24 : ℝ)) := by
  rw [singlePrecEps_def, zpow_neg, one_div]; norm_num

theorem singlePrecDelta_le_two_pow_neg_60 : singlePrecDelta ≤ (2 : ℝ) ^ (-60 : ℤ) := by
  rw [singlePrecDelta_def]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Independent `Uniform[-1, 1]` marginals for three input variables `x₀, x₁, x₂`. -/
def exUniformDist : Fin 3 → Measure ℝ := fun _ ↦ uniformMeasure (-1) 1

theorem exUniformDist_def (j : Fin 3) : exUniformDist j = uniformMeasure (-1) 1 := by
  rw [exUniformDist]

instance (j : Fin 3) : IsProbabilityMeasure (exUniformDist j) :=
  isProbabilityMeasure_uniformMeasure (by norm_num)

theorem exUniformDist_hasAllMoments (j : Fin 3) : HasAllMoments (exUniformDist j) :=
  hasAllMoments_uniformMeasure (by norm_num)

/-- Unconstrained sign specification (`VarSign.spanning`) on all three inputs. -/
def exSpanningSign : Fin 3 → VarSign := fun _ ↦ VarSign.spanning

theorem exSpanningSign_def (j : Fin 3) : exSpanningSign j = VarSign.spanning := by
  rw [exSpanningSign]

/-! ### 2. Uniform Moments and Conditional Sub-Interval Measures -/

private lemma uniform_negOne_one_pow_integral (k : ℕ) :
    ∫ t, t ^ k ∂uniformMeasure (-1) 1 = (1 - (-1 : ℝ) ^ (k + 1)) / (2 * (k + 1 : ℝ)) := by
  rw [integral_pow_uniformMeasure (by norm_num), one_pow]; ring

private lemma uniform_negOne_one_posPart_pow_integral {k : ℕ} (hk : 1 ≤ k) :
    ∫ t, posPart t ^ k ∂uniformMeasure (-1) 1 = 1 / (2 * (k + 1 : ℝ)) := by
  rw [integral_posPart_pow_uniformMeasure (by norm_num) (by norm_num) hk, one_pow]; ring

private lemma uniform_negOne_one_negPart_pow_integral {k : ℕ} (hk : 1 ≤ k) :
    ∫ t, negPart t ^ k ∂uniformMeasure (-1) 1 = 1 / (2 * (k + 1 : ℝ)) := by
  rw [integral_negPart_pow_uniformMeasure (by norm_num) (by norm_num) hk, neg_neg, one_pow]; ring

theorem integral_uniform_negOne_one_one : ∫ _ : ℝ, (1 : ℝ) ∂uniformMeasure (-1) 1 = 1 := by
  have := isProbabilityMeasure_uniformMeasure (a := (-1 : ℝ)) (b := 1) (by norm_num); simp

theorem integral_uniform_negOne_one_id : ∫ t : ℝ, t ∂uniformMeasure (-1) 1 = 0 := by
  simpa using uniform_negOne_one_pow_integral 1

theorem integral_uniform_negOne_one_sq : ∫ t : ℝ, t ^ 2 ∂uniformMeasure (-1) 1 = 1 / 3 := by
  rw [uniform_negOne_one_pow_integral 2]; norm_num

theorem integral_uniform_negOne_one_cube : ∫ t : ℝ, t ^ 3 ∂uniformMeasure (-1) 1 = 0 := by
  rw [uniform_negOne_one_pow_integral 3]; norm_num

theorem integral_uniform_negOne_one_pow_four :
    ∫ t : ℝ, t ^ 4 ∂uniformMeasure (-1) 1 = 1 / 5 := by
  rw [uniform_negOne_one_pow_integral 4]; norm_num

theorem integral_uniform_negOne_one_posPart :
    ∫ t : ℝ, posPart t ∂uniformMeasure (-1) 1 = 1 / 4 := by
  simpa using (uniform_negOne_one_posPart_pow_integral (k := 1) le_rfl).trans (by norm_num)

theorem integral_uniform_negOne_one_negPart :
    ∫ t : ℝ, negPart t ∂uniformMeasure (-1) 1 = 1 / 4 := by
  simpa using (uniform_negOne_one_negPart_pow_integral (k := 1) le_rfl).trans (by norm_num)

theorem integral_uniform_negOne_one_posPart_sq :
    ∫ t : ℝ, posPart t ^ 2 ∂uniformMeasure (-1) 1 = 1 / 6 :=
  (uniform_negOne_one_posPart_pow_integral (k := 2) (by omega)).trans (by norm_num)

theorem integral_uniform_negOne_one_negPart_sq :
    ∫ t : ℝ, negPart t ^ 2 ∂uniformMeasure (-1) 1 = 1 / 6 :=
  (uniform_negOne_one_negPart_pow_integral (k := 2) (by omega)).trans (by norm_num)

theorem integral_uniform_negOne_one_abs : ∫ t : ℝ, |t| ∂uniformMeasure (-1) 1 = 1 / 2 := by
  rw [show (fun t : ℝ ↦ |t|) = fun t ↦ posPart t + negPart t from
      funext fun t ↦ (posPart_add_negPart t).symm,
    integral_add (by simpa using integrable_posPart_pow_uniformMeasure (-1) 1 1)
      (by simpa using integrable_negPart_pow_uniformMeasure (-1) 1 1),
    integral_uniform_negOne_one_posPart, integral_uniform_negOne_one_negPart]
  norm_num

theorem integral_uniform_negOne_one_abs_pow (k : ℕ) (hk : 1 ≤ k) :
    ∫ t : ℝ, |t| ^ k ∂uniformMeasure (-1) 1 = 1 / (k + 1 : ℝ) := by
  have heq : (fun t : ℝ ↦ |t| ^ k) = fun t ↦ posPart t ^ k + negPart t ^ k := by
    ext t; rcases le_total 0 t with ht | ht <;>
      simp [abs_of_nonneg, abs_of_nonpos, ht, zero_pow (by omega : k ≠ 0)]
  rw [heq, integral_add (integrable_posPart_pow_uniformMeasure (-1) 1 k)
      (integrable_negPart_pow_uniformMeasure (-1) 1 k),
    uniform_negOne_one_posPart_pow_integral hk, uniform_negOne_one_negPart_pow_integral hk]
  field_simp; ring

theorem ae_mem_Icc_exUniformDist :
    ∀ᵐ x ∂Measure.pi exUniformDist, ∀ j : Fin 3, x j ∈ Set.Icc (-1 : ℝ) 1 :=
  ae_all_iff.mpr fun j ↦ (measurePreserving_eval exUniformDist j).quasiMeasurePreserving.ae
    (ae_mem_Ioc_uniformMeasure.mono fun _ ht ↦ Ioc_subset_Icc_self ht)

private lemma uniform_singleton_null (a b c : ℝ) : uniformMeasure a b ({c} : Set ℝ) = 0 := by
  rw [uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

theorem uniform_Icc_eq_one {a b : ℝ} (hab : a < b) :
    uniformMeasure a b (Set.Icc a b) = 1 := by
  have _ := isProbabilityMeasure_uniformMeasure hab
  have h1 : uniformMeasure a b (Set.Ioc a b) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Ioc]; exact ae_iff.mp ae_mem_Ioc_uniformMeasure
  exact le_antisymm prob_le_one (h1 ▸ measure_mono Set.Ioc_subset_Icc_self)

theorem uniform_real_Ioc_sub {c d : ℝ} (h1 : -1 ≤ c) (hcd : c ≤ d) (h2 : d ≤ 1) :
    (uniformMeasure (-1) 1).real (Set.Ioc c d) = (d - c) / 2 := by
  have hI : Set.Ioc c d ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc c d :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc h1 h2)
  rw [measureReal_def, uniformMeasure_apply, hI, Real.volume_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  ring

theorem cond_uniform_subset_Ioc {a b c d : ℝ} (hab : a < b) (_hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) :
    ProbabilityTheory.cond (uniformMeasure a b) (Set.Ioc c d) = uniformMeasure c d := by
  ext s _
  have h1 : Set.Ioc c d ∩ Set.Ioc a b = Set.Ioc c d :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc hac hdb)
  have h2 : Set.Ioc c d ∩ s ∩ Set.Ioc a b = s ∩ Set.Ioc c d := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun ⟨⟨ht, hs⟩, _⟩ ↦ ⟨hs, ht⟩,
      fun ⟨hs, ht⟩ ↦ ⟨⟨ht, hs⟩, hac.trans_lt ht.1, ht.2.trans hdb⟩⟩
  rw [ProbabilityTheory.cond_apply measurableSet_Ioc, uniformMeasure_apply, uniformMeasure_apply,
    uniformMeasure_apply, h1, h2, Real.volume_Ioc]
  have hb_ne : ENNReal.ofReal (b - a) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  have hb_top : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hb_top))
      (Or.inl (ENNReal.inv_ne_top.mpr hb_ne)), inv_inv, mul_assoc,
    mul_left_comm (ENNReal.ofReal (d - c))⁻¹ (ENNReal.ofReal (b - a))⁻¹,
    ← mul_assoc (ENNReal.ofReal (b - a)) (ENNReal.ofReal (b - a))⁻¹,
    ENNReal.mul_inv_cancel hb_ne hb_top, one_mul]

theorem cond_uniform_subset_Icc {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) :
    ProbabilityTheory.cond (uniformMeasure a b) (Set.Icc c d) = uniformMeasure c d := by
  rw [Measure.cond_Icc_eq_cond_Ioc _ (uniform_singleton_null a b c)]
  exact cond_uniform_subset_Ioc hab hcd hac hdb

theorem integral_sub_const_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf1 : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (c : ℝ) :
    ∫ ω, (f ω - c) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - 2 * c * (∫ ω, f ω ∂P) + c ^ 2 := by
  have heq : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 + (-2 * c) * f ω) + c ^ 2 :=
    funext fun ω ↦ by ring
  have hfn : Integrable (fun ω ↦ (-2 * c) * f ω) P := hf1.const_mul (-2 * c)
  have h12 : Integrable (fun ω ↦ f ω ^ 2 + (-2 * c) * f ω) P := hf2.add hfn
  rw [heq, integral_add h12 (integrable_const _),
    integral_add (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ (-2 * c) * f ω) hf2 hfn,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

theorem uniform_variance_eq {a b : ℝ} (hab : a < b) :
    ∫ t, (t - (a + b) / 2) ^ 2 ∂uniformMeasure a b = (b - a) ^ 2 / 12 := by
  have _ := isProbabilityMeasure_uniformMeasure hab
  have hi1 : Integrable (fun t : ℝ ↦ t) (uniformMeasure a b) := by
    simpa only [pow_one] using integrable_pow_uniformMeasure a b 1
  rw [integral_sub_const_sq hi1 (integrable_pow_uniformMeasure a b 2),
    integral_pow_uniformMeasure hab 2]
  have h1 : ∫ t, t ∂uniformMeasure a b = (b ^ 2 - a ^ 2) / (2 * (b - a)) := by
    simpa [one_add_one_eq_two] using integral_pow_uniformMeasure hab 1
  rw [h1]; have : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring

theorem integrable_pi_three {D : Fin 3 → Measure ℝ} (hD : ∀ j, HasAllMoments (D j))
    (g0 g1 g2 : ℝ → ℝ) (i0 : Integrable g0 (D 0)) (i1 : Integrable g1 (D 1))
    (i2 : Integrable g2 (D 2)) :
    Integrable (fun x : Fin 3 → ℝ ↦ g0 (x 0) * g1 (x 1) * g2 (x 2)) (Measure.pi D) := by
  have _ : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
  let f : Fin 3 → ℝ → ℝ := fun j t ↦ match j with | 0 => g0 t | 1 => g1 t | 2 => g2 t
  rw [show (fun x : Fin 3 → ℝ ↦ g0 (x 0) * g1 (x 1) * g2 (x 2)) =
      fun x ↦ ∏ j : Fin 3, f j (x j) from by ext x; simp [f, Fin.prod_univ_three, mul_assoc]]
  exact MeasureTheory.Integrable.fintype_prod fun j ↦ by fin_cases j <;> assumption

theorem integral_pi_three {D : Fin 3 → Measure ℝ} (hD : ∀ j, HasAllMoments (D j))
    (g0 g1 g2 : ℝ → ℝ) :
    ∫ x : Fin 3 → ℝ, g0 (x 0) * g1 (x 1) * g2 (x 2) ∂Measure.pi D =
      (∫ t, g0 t ∂D 0) * (∫ t, g1 t ∂D 1) * (∫ t, g2 t ∂D 2) := by
  have _ : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
  let f : Fin 3 → ℝ → ℝ := fun j t ↦ match j with | 0 => g0 t | 1 => g1 t | 2 => g2 t
  rw [show (fun x : Fin 3 → ℝ ↦ g0 (x 0) * g1 (x 1) * g2 (x 2)) =
      fun x ↦ ∏ j : Fin 3, f j (x j) from by ext x; simp [f, Fin.prod_univ_three, mul_assoc],
    MeasureTheory.integral_fintype_prod_eq_prod f (μ := D), Fin.prod_univ_three]

theorem integrable_abs_pow_hasAllMoments {μ : Measure ℝ} (hμ : HasAllMoments μ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) μ :=
  (hμ.integrable_pow k).mono (continuous_abs.pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ by simp)

theorem integral_pi_fin_sum_abs_x2 {k : ℕ} {D : Fin 3 → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (c : Fin k → ℝ) (a0 a1 b2 : Fin k → ℕ) :
    ∫ x : Fin 3 → ℝ,
        (∑ i : Fin k, c i * |x 0| ^ a0 i * |x 1| ^ a1 i * (x 2) ^ b2 i) ∂Measure.pi D =
      ∑ i : Fin k, ((c i * ∫ t, |t| ^ a0 i ∂D 0) * (∫ t, |t| ^ a1 i ∂D 1) *
        (∫ t, t ^ b2 i ∂D 2)) := by
  have hi : ∀ i : Fin k, Integrable (fun x : Fin 3 → ℝ ↦
      c i * |x 0| ^ a0 i * |x 1| ^ a1 i * (x 2) ^ b2 i) (Measure.pi D) := fun i ↦ by
    simpa only [mul_assoc] using integrable_pi_three hD (fun t ↦ c i * |t| ^ a0 i)
      (fun t ↦ |t| ^ a1 i) (fun t ↦ t ^ b2 i)
      ((integrable_abs_pow_hasAllMoments (hD 0) (a0 i)).const_mul (c i))
      (integrable_abs_pow_hasAllMoments (hD 1) (a1 i)) ((hD 2).integrable_pow (b2 i))
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [mul_assoc, integral_const_mul] using integral_pi_three hD
    (fun t ↦ c i * |t| ^ a0 i) (fun t ↦ |t| ^ a1 i) (fun t ↦ t ^ b2 i)

theorem integral_pi_fin_sum_all_abs {k : ℕ} {D : Fin 3 → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (c : Fin k → ℝ) (a0 a1 a2 : Fin k → ℕ) :
    ∫ x : Fin 3 → ℝ,
        (∑ i : Fin k, c i * |x 0| ^ a0 i * |x 1| ^ a1 i * |x 2| ^ a2 i) ∂Measure.pi D =
      ∑ i : Fin k, ((c i * ∫ t, |t| ^ a0 i ∂D 0) * (∫ t, |t| ^ a1 i ∂D 1) *
        (∫ t, |t| ^ a2 i ∂D 2)) := by
  have hi : ∀ i : Fin k, Integrable (fun x : Fin 3 → ℝ ↦
      c i * |x 0| ^ a0 i * |x 1| ^ a1 i * |x 2| ^ a2 i) (Measure.pi D) := fun i ↦ by
    simpa only [mul_assoc] using integrable_pi_three hD (fun t ↦ c i * |t| ^ a0 i)
      (fun t ↦ |t| ^ a1 i) (fun t ↦ |t| ^ a2 i)
      ((integrable_abs_pow_hasAllMoments (hD 0) (a0 i)).const_mul (c i))
      (integrable_abs_pow_hasAllMoments (hD 1) (a1 i))
      (integrable_abs_pow_hasAllMoments (hD 2) (a2 i))
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [mul_assoc, integral_const_mul] using integral_pi_three hD
    (fun t ↦ c i * |t| ^ a0 i) (fun t ↦ |t| ^ a1 i) (fun t ↦ |t| ^ a2 i)

/-! ### 3. Polynomial PN Decomposition Helper -/

private lemma pnEval_absBoundPoly_eq (x : Fin 3 → ℝ) (q : MvPolynomial (Fin 3) ℝ) :
    pnEval x (absBoundPoly exSpanningSign q) =
      ∑ s ∈ (pnTransformPoly exSpanningSign q).support,
        |(pnTransformPoly exSpanningSign q).coeff s| * ∏ v ∈ s.support, pnAssign x v ^ s v := by
  rw [absBoundPoly_def, pnEval_add, posTermsPoly_def, negTermsPoly_def,
    pnEval_sum, pnEval_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  set P := pnTransformPoly exSpanningSign q
  have hnz : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  by_cases hc : 0 < P.coeff s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
      pnEval_monomial, pnEval_zero, add_zero, abs_of_pos hc]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
      pnEval_zero, pnEval_neg, pnEval_monomial, zero_add,
      abs_of_neg (lt_of_le_of_ne (not_lt.mp hc) hnz), neg_mul]

/-- Closed-form PN magnitude evaluation on trilinear polynomials
`c₀₁ * x₀ * x₁ + c₂ * x₂ + c₀₁₂ * x₀ * x₁ * x₂` under `exSpanningSign`. -/
theorem absBoundPoly_spanning_X0_X1_terms (x : Fin 3 → ℝ) (c01 c2 c012 : ℝ) :
    pnEval x (absBoundPoly exSpanningSign
        (MvPolynomial.C c01 * MvPolynomial.X 0 * MvPolynomial.X 1 +
         MvPolynomial.C c2 * MvPolynomial.X 2 +
         MvPolynomial.C c012 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)) =
      |c01| * |x 0| * |x 1| + |c2| * |x 2| + |c012| * |x 0| * |x 1| * |x 2| := by
  classical
  let d01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let d2 : Fin 3 →₀ ℕ := Finsupp.single 2 1
  let d012 : Fin 3 →₀ ℕ := d01 + d2
  let q : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.monomial d01 c01 + MvPolynomial.monomial d2 c2 + MvPolynomial.monomial d012 c012
  have hq_eq : MvPolynomial.C c01 * MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 +
      MvPolynomial.C c2 * MvPolynomial.X 2 +
      MvPolynomial.C c012 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 = q := by
    simp only [q, d01, d2, d012, MvPolynomial.X, MvPolynomial.C_apply,
      MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
  have hne01_2 : d01 ≠ d2 := fun h ↦ by simpa [d01, d2] using DFunLike.congr_fun h 2
  have hne01_012 : d01 ≠ d012 := fun h ↦ by simpa [d01, d012, d2] using DFunLike.congr_fun h 2
  have hne2_012 : d2 ≠ d012 := fun h ↦ by simpa [d01, d012, d2] using DFunLike.congr_fun h 0
  have hdisj01 : Disjoint (Finsupp.single (0 : Fin 3) 1).support (Finsupp.single 1 1).support := by
    rw [Finsupp.support_single 0 one_ne_zero, Finsupp.support_single 1 one_ne_zero]; decide
  have hdisj012 : Disjoint d01.support d2.support := by
    rw [Finsupp.support_add_eq hdisj01, Finsupp.support_single 0 one_ne_zero,
      Finsupp.support_single 1 one_ne_zero, Finsupp.support_single 2 one_ne_zero]; decide
  have hsupp_sub : q.support ⊆ {d01, d2, d012} := fun d hd ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
      · simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)]
      · simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)]
    · simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h3)]
  have hf_one : ∀ j : Fin 3, pnFactorPoly exSpanningSign j 1 =
      MvPolynomial.X (PNVar.pos j) - MvPolynomial.X (PNVar.neg j) := fun j ↦ by
    simp [pnFactorPoly_def, exSpanningSign_def]
  let sg (j : Fin 3) (b : Fin 2) : PNVar 3 := if b = 0 then PNVar.pos j else PNVar.neg j
  let e01 (b0 b1 : Fin 2) : PNVar 3 →₀ ℕ :=
    Finsupp.single (sg 0 b0) 1 + Finsupp.single (sg 1 b1) 1
  let e2 (b2 : Fin 2) : PNVar 3 →₀ ℕ := Finsupp.single (sg 2 b2) 1
  let e012 (b0 b1 b2 : Fin 2) : PNVar 3 →₀ ℕ := e01 b0 b1 + e2 b2
  let P01 : MvPolynomial (PNVar 3) ℝ :=
    ∑ b : Fin 2 × Fin 2, MvPolynomial.monomial (e01 b.1 b.2) ((-1 : ℝ) ^ (b.1.1 + b.2.1) * c01)
  let P2 : MvPolynomial (PNVar 3) ℝ :=
    ∑ b2 : Fin 2, MvPolynomial.monomial (e2 b2) ((-1 : ℝ) ^ b2.1 * c2)
  let P012 : MvPolynomial (PNVar 3) ℝ :=
    ∑ b : Fin 2 × Fin 2 × Fin 2,
      MvPolynomial.monomial (e012 b.1 b.2.1 b.2.2)
        ((-1 : ℝ) ^ (b.1.1 + b.2.1.1 + b.2.2.1) * c012)
  have hsg_ne : ∀ j b j' b', sg j b = sg j' b' → j = j' ∧ b = b' := by
    intro j b j' b' h
    fin_cases j <;> fin_cases j' <;> fin_cases b <;> fin_cases b' <;> simp_all [sg]
  have htr : pnTransformPoly exSpanningSign q = P01 + P2 + P012 := by
    rw [pnTransformPoly_def, Finset.sum_subset hsupp_sub (fun d _ hd ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul])]
    rw [Finset.sum_insert (by simp [hne01_2, hne01_012]),
      Finset.sum_insert (by simp [hne2_012]), Finset.sum_singleton]
    have hc_01 : q.coeff d01 = c01 := by
      simp [q, MvPolynomial.coeff_monomial, hne01_2.symm, hne01_012.symm]
    have hc_2 : q.coeff d2 = c2 := by
      simp [q, MvPolynomial.coeff_monomial, hne01_2, hne2_012.symm]
    have hc_012 : q.coeff d012 = c012 := by
      simp [q, MvPolynomial.coeff_monomial, hne01_012, hne2_012]
    have hp_d01 : (d01.prod fun j a ↦ pnFactorPoly exSpanningSign j a) =
        (MvPolynomial.X (PNVar.pos 0) - MvPolynomial.X (PNVar.neg 0)) *
          (MvPolynomial.X (PNVar.pos 1) - MvPolynomial.X (PNVar.neg 1)) := by
      dsimp only [d01]
      rw [Finsupp.prod_add_index_of_disjoint hdisj01,
        Finsupp.prod_single_index (pnFactorPoly_zero _ _),
        Finsupp.prod_single_index (pnFactorPoly_zero _ _), hf_one 0, hf_one 1]
    have hp_d2 : (d2.prod fun j a ↦ pnFactorPoly exSpanningSign j a) =
        MvPolynomial.X (PNVar.pos 2) - MvPolynomial.X (PNVar.neg 2) := by
      dsimp only [d2]
      rw [Finsupp.prod_single_index (pnFactorPoly_zero _ _), hf_one 2]
    have hp_d012 : (d012.prod fun j a ↦ pnFactorPoly exSpanningSign j a) =
        (d01.prod fun j a ↦ pnFactorPoly exSpanningSign j a) *
          (d2.prod fun j a ↦ pnFactorPoly exSpanningSign j a) := by
      dsimp only [d012]
      exact Finsupp.prod_add_index_of_disjoint (g := fun j a ↦ pnFactorPoly exSpanningSign j a)
        hdisj012
    rw [hc_01, hc_2, hc_012, hp_d012, hp_d01, hp_d2]
    have hP01 : MvPolynomial.C c01 *
        ((MvPolynomial.X (PNVar.pos 0) - MvPolynomial.X (PNVar.neg 0)) *
          (MvPolynomial.X (PNVar.pos 1) - MvPolynomial.X (PNVar.neg 1))) = P01 := by
      simp only [P01, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        sg, Fin.isValue, ↓reduceIte, one_ne_zero, e01, MvPolynomial.X, MvPolynomial.C_apply,
        MvPolynomial.monomial_mul_monomial, zero_add, mul_one, mul_add, add_mul, sub_eq_add_neg,
        mul_neg, neg_mul]
      norm_num [one_mul, neg_one_mul, map_neg]; ring
    have hP2 : MvPolynomial.C c2 *
        (MvPolynomial.X (PNVar.pos 2) - MvPolynomial.X (PNVar.neg 2)) = P2 := by
      simp only [P2, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
        neg_one_mul, sg, Fin.isValue, ↓reduceIte, one_ne_zero, e2, MvPolynomial.X,
        MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
        sub_eq_add_neg, mul_add, mul_neg, map_neg]
    have hP012 : MvPolynomial.C c012 *
        (((MvPolynomial.X (PNVar.pos 0) - MvPolynomial.X (PNVar.neg 0)) *
            (MvPolynomial.X (PNVar.pos 1) - MvPolynomial.X (PNVar.neg 1))) *
          (MvPolynomial.X (PNVar.pos 2) - MvPolynomial.X (PNVar.neg 2))) = P012 := by
      simp only [P012, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        sg, Fin.isValue, ↓reduceIte, one_ne_zero, e012, e01, e2, MvPolynomial.X,
        MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one, mul_add,
        add_mul, sub_eq_add_neg, mul_neg, neg_mul]
      norm_num [one_mul, neg_one_mul, map_neg]; ring
    rw [hP01, hP2, hP012]; ring
  have hval_e01 : ∀ b0 b1, e01 b0 b1 (sg 0 b0) = 1 ∧ e01 b0 b1 (sg 1 b1) = 1 := fun b0 b1 ↦ by
    have h01 : sg 0 b0 ≠ sg 1 b1 := fun h ↦ by cases (hsg_ne 0 b0 1 b1 h).1
    simp [e01, h01, h01.symm]
  have h01_zero : ∀ b0 b1 b2, e01 b0 b1 (sg 2 b2) = 0 := fun b0 b1 b2 ↦ by
    have h0 : sg 0 b0 ≠ sg 2 b2 := fun h ↦ by cases (hsg_ne 0 b0 2 b2 h).1
    have h1 : sg 1 b1 ≠ sg 2 b2 := fun h ↦ by cases (hsg_ne 1 b1 2 b2 h).1
    simp [e01, h0, h1]
  have h2_zero : ∀ b2 j b, j ≠ 2 → e2 b2 (sg j b) = 0 := fun b2 j b hj ↦ by
    have hne : sg 2 b2 ≠ sg j b := fun h ↦ hj (hsg_ne 2 b2 j b h).1.symm
    simp [e2, hne]
  have hall_ne : (∀ b0 b1 b2, e01 b0 b1 ≠ e2 b2) ∧
      (∀ b0 b1 b0' b1' b2', e01 b0 b1 ≠ e012 b0' b1' b2') ∧
      (∀ b2 b0' b1' b2', e2 b2 ≠ e012 b0' b1' b2') := by
    refine ⟨fun b0 b1 b2 h ↦ ?_, fun b0 b1 b0' b1' b2' h ↦ ?_, fun b2 b0' b1' b2' h ↦ ?_⟩
    · have := DFunLike.congr_fun h (sg 0 b0)
      rw [(hval_e01 b0 b1).1, h2_zero b2 0 b0 (by decide)] at this; omega
    · have := DFunLike.congr_fun h (sg 2 b2')
      have hpos : e012 b0' b1' b2' (sg 2 b2') ≥ 1 := by simp [e012, e2]
      rw [h01_zero b0 b1 b2'] at this; omega
    · have := DFunLike.congr_fun h (sg 0 b0')
      have hpos : e012 b0' b1' b2' (sg 0 b0') ≥ 1 := by
        simp [e012, e01, Finsupp.add_apply, (hval_e01 b0' b1').1]
      rw [h2_zero b2 0 b0' (by decide)] at this; omega
  have he_inj : ∀ b0 b1 b0' b1', e01 b0 b1 = e01 b0' b1' → b0 = b0' ∧ b1 = b1' := by
    intro b0 b1 b0' b1' h
    have h0 := DFunLike.congr_fun h (sg 0 b0)
    have h1 := DFunLike.congr_fun h (sg 1 b1)
    rw [(hval_e01 b0 b1).1] at h0; rw [(hval_e01 b0 b1).2] at h1
    constructor <;> by_contra hne
    · have ha : sg 0 b0' ≠ sg 0 b0 := fun e ↦ hne (hsg_ne 0 b0' 0 b0 e).2.symm
      have hb : sg 1 b1' ≠ sg 0 b0 := fun e ↦ by cases (hsg_ne 1 b1' 0 b0 e).1
      simp [e01, ha, hb] at h0
    · have ha : sg 0 b0' ≠ sg 1 b1 := fun e ↦ by cases (hsg_ne 0 b0' 1 b1 e).1
      have hb : sg 1 b1' ≠ sg 1 b1 := fun e ↦ hne (hsg_ne 1 b1' 1 b1 e).2.symm
      simp [e01, ha, hb] at h1
  have he2_inj : ∀ b2 b2', e2 b2 = e2 b2' → b2 = b2' := by
    intro b2 b2' h
    have h2 := DFunLike.congr_fun h (sg 2 b2)
    by_contra hne
    have ha : sg 2 b2' ≠ sg 2 b2 := fun e ↦ hne (hsg_ne 2 b2' 2 b2 e).2.symm
    simp [e2, ha] at h2
  have he_inj3 : ∀ b0 b1 b2 b0' b1' b2',
      e012 b0 b1 b2 = e012 b0' b1' b2' → b0 = b0' ∧ b1 = b1' ∧ b2 = b2' := by
    intro b0 b1 b2 b0' b1' b2' h
    have h2 := DFunLike.congr_fun h (sg 2 b2)
    have hb2 : b2 = b2' := by
      by_contra hne
      have ha : sg 2 b2' ≠ sg 2 b2 := fun e ↦ hne (hsg_ne 2 b2' 2 b2 e).2.symm
      have hz := h01_zero b0 b1 b2; have hz' := h01_zero b0' b1' b2
      simp [e012, e2, Finsupp.add_apply, hz, hz', ha] at h2
    subst hb2
    have he01 : e01 b0 b1 = e01 b0' b1' := add_right_cancel h
    obtain ⟨hb0, hb1⟩ := he_inj b0 b1 b0' b1' he01
    exact ⟨hb0, hb1, rfl⟩
  let S_all : Finset (PNVar 3 →₀ ℕ) :=
    (Finset.univ.image fun b : Fin 2 × Fin 2 ↦ e01 b.1 b.2) ∪
    (Finset.univ.image fun b2 : Fin 2 ↦ e2 b2) ∪
    (Finset.univ.image fun b : Fin 2 × Fin 2 × Fin 2 ↦ e012 b.1 b.2.1 b.2.2)
  have hP_supp_sub : (P01 + P2 + P012).support ⊆ S_all := by
    intro s hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
      · obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h1)
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
            (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)).symm⟩))
      · obtain ⟨b2, _, hb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨b2, Finset.mem_univ _,
            (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)).symm⟩))
    · obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h3)
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
          (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)).symm⟩)
  have hd12 : Disjoint (Finset.univ.image fun b : Fin 2 × Fin 2 ↦ e01 b.1 b.2)
      (Finset.univ.image fun b2 : Fin 2 ↦ e2 b2) := by
    rw [Finset.disjoint_left]; rintro s hs1 hs2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨b2, _, h⟩ := Finset.mem_image.mp hs2; exact hall_ne.1 b.1 b.2 b2 h.symm
  have hd123 : Disjoint ((Finset.univ.image fun b : Fin 2 × Fin 2 ↦ e01 b.1 b.2) ∪
      (Finset.univ.image fun b2 : Fin 2 ↦ e2 b2))
      (Finset.univ.image fun b : Fin 2 × Fin 2 × Fin 2 ↦ e012 b.1 b.2.1 b.2.2) := by
    rw [Finset.disjoint_left]; rintro s hs12 hs3
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hs3
    rcases Finset.mem_union.mp hs12 with hs1 | hs2
    · obtain ⟨b, _, h⟩ := Finset.mem_image.mp hs1; exact hall_ne.2.1 b.1 b.2 b'.1 b'.2.1 b'.2.2 h
    · obtain ⟨b2, _, h⟩ := Finset.mem_image.mp hs2; exact hall_ne.2.2 b2 b'.1 b'.2.1 b'.2.2 h
  have h_eval_e01 : ∀ b0 b1, ∏ v ∈ (e01 b0 b1).support, pnAssign x v ^ (e01 b0 b1) v =
      pnAssign x (sg 0 b0) * pnAssign x (sg 1 b1) := fun b0 b1 ↦ by
    have hdisj : Disjoint (Finsupp.single (sg 0 b0) 1).support
        (Finsupp.single (sg 1 b1) 1).support := by
      rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero,
        Finset.disjoint_singleton]
      exact fun h ↦ by cases (hsg_ne 0 b0 1 b1 h).1
    dsimp only [e01]
    rw [Finsupp.support_add_eq hdisj, Finsupp.support_single _ one_ne_zero,
      Finsupp.support_single _ one_ne_zero, Finset.prod_union (by
        rw [Finset.disjoint_singleton]; exact fun h ↦ by cases (hsg_ne 0 b0 1 b1 h).1),
      Finset.prod_singleton, Finset.prod_singleton]
    change pnAssign x (sg 0 b0) ^ e01 b0 b1 (sg 0 b0) *
        pnAssign x (sg 1 b1) ^ e01 b0 b1 (sg 1 b1) = _
    rw [(hval_e01 b0 b1).1, (hval_e01 b0 b1).2, pow_one, pow_one]
  have h_eval_e2 : ∀ b2, ∏ v ∈ (e2 b2).support, pnAssign x v ^ (e2 b2) v =
      pnAssign x (sg 2 b2) := fun b2 ↦ by simp [e2]
  have h_eval_e012 : ∀ b0 b1 b2, ∏ v ∈ (e012 b0 b1 b2).support, pnAssign x v ^ (e012 b0 b1 b2) v =
      pnAssign x (sg 0 b0) * pnAssign x (sg 1 b1) * pnAssign x (sg 2 b2) := fun b0 b1 b2 ↦ by
    have hdisj : Disjoint (e01 b0 b1).support (e2 b2).support := by
      dsimp only [e2]
      rw [Finsupp.support_single _ one_ne_zero, Finset.disjoint_singleton_right]
      exact Finsupp.notMem_support_iff.mpr (h01_zero b0 b1 b2)
    dsimp only [e012]
    rw [Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
    have hL : ∏ v ∈ (e01 b0 b1).support, pnAssign x v ^ (e01 b0 b1 + e2 b2) v =
        pnAssign x (sg 0 b0) * pnAssign x (sg 1 b1) := by
      rw [← h_eval_e01 b0 b1]; refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv2 : (e2 b2) v = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hv)
      simp [Finsupp.add_apply, hv2]
    have hR : ∏ v ∈ (e2 b2).support, pnAssign x v ^ (e01 b0 b1 + e2 b2) v =
        pnAssign x (sg 2 b2) := by
      rw [← h_eval_e2 b2]; refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv01 : (e01 b0 b1) v = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)
      simp [Finsupp.add_apply, hv01]
    rw [hL, hR]
  have hc01 : ∀ b : Fin 2 × Fin 2, |(P01 + P2 + P012).coeff (e01 b.1 b.2)| = |c01| := fun b ↦ by
    simp only [P01, P2, P012, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single b (fun y _ hy ↦ ite_eq_right_iff.mpr fun heq ↦
        (hy (by obtain ⟨h0, h1⟩ := he_inj y.1 y.2 b.1 b.2 heq; exact Prod.ext h0 h1)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_zero (fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ (hall_ne.1 b.1 b.2 y h.symm).elim),
      Finset.sum_eq_zero (fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
        (hall_ne.2.1 b.1 b.2 y.1 y.2.1 y.2.2 h.symm).elim)]
    simp [abs_mul]
  have hc2 : ∀ b2 : Fin 2, |(P01 + P2 + P012).coeff (e2 b2)| = |c2| := fun b2 ↦ by
    simp only [P01, P2, P012, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_zero (fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ (hall_ne.1 y.1 y.2 b2 h).elim),
      Finset.sum_eq_single b2 (fun y _ hy ↦ ite_eq_right_iff.mpr fun heq ↦
        (hy (he2_inj y b2 heq)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_zero (fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
        (hall_ne.2.2 b2 y.1 y.2.1 y.2.2 h.symm).elim)]
    simp [abs_mul]
  have hc012 : ∀ b : Fin 2 × Fin 2 × Fin 2,
      |(P01 + P2 + P012).coeff (e012 b.1 b.2.1 b.2.2)| = |c012| := fun b ↦ by
    simp only [P01, P2, P012, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_zero (fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
        (hall_ne.2.1 y.1 y.2 b.1 b.2.1 b.2.2 h).elim),
      Finset.sum_eq_zero (fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
        (hall_ne.2.2 y b.1 b.2.1 b.2.2 h).elim),
      Finset.sum_eq_single b (fun y _ hy ↦ ite_eq_right_iff.mpr fun heq ↦
        (hy (by obtain ⟨h0, h1, h2⟩ := he_inj3 y.1 y.2.1 y.2.2 b.1 b.2.1 b.2.2 heq
                exact Prod.ext h0 (Prod.ext h1 h2))).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [abs_mul]
  rw [hq_eq, pnEval_absBoundPoly_eq, htr,
    Finset.sum_subset hP_supp_sub (fun s _ hs ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hs, abs_zero, zero_mul])]
  dsimp only [S_all]
  rw [Finset.sum_union hd123, Finset.sum_union hd12,
    Finset.sum_image (fun b _ b' _ h ↦ by
      obtain ⟨h0, h1⟩ := he_inj b.1 b.2 b'.1 b'.2 h; exact Prod.ext h0 h1),
    Finset.sum_image (fun b2 _ b2' _ h ↦ he2_inj b2 b2' h),
    Finset.sum_image (fun b _ b' _ h ↦ by
      obtain ⟨h0, h1, h2⟩ := he_inj3 b.1 b.2.1 b.2.2 b'.1 b'.2.1 b'.2.2 h
      exact Prod.ext h0 (Prod.ext h1 h2))]
  simp_rw [hc01, hc2, hc012, h_eval_e01, h_eval_e2, h_eval_e012]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sg, Fin.isValue, ↓reduceIte, one_ne_zero,
    pnAssign_pos, pnAssign_neg]
  rw [← posPart_add_negPart (x 0), ← posPart_add_negPart (x 1), ← posPart_add_negPart (x 2)]; ring

end Papers.arxiv_2605_04232

end

end
