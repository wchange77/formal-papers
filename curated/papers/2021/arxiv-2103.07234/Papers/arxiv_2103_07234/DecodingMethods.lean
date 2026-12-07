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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2103_07234.ExponentialIntegrals
import PaperLib.Probability.Independence.PositiveAssociation

/-!
# Decoding Methods and Successful Transmission Probabilities

This module formalizes Section III of Behrooz Makki and Mohamed-Slim Alouini,
*"Coded-Caching using Adaptive Transmission"* (`arXiv:2103.07234v1`), in Lean with standard
axioms. It defines the decoding events, exact success probabilities, integral representations,
positive-association bounds, and Jensen upper bounds for Methods 1–4:

* **Method 1** (Section III.A): LT buffering with MRC and SIC at HT followed by joint one-shot
  packet decoding.
* **Method 2** (Section III.B): LT buffering with joint one-shot packet decoding treating HT
  interference as additive noise, including rate-split invariance.
* **Method 3** (Section III.C): Separate sub-packet decoding in LT and HT with MRC and SIC.
* **Method 4** (Section III.D): Separate sub-packet decoding in LT and HT treating HT
  interference as additive noise.

## Source correspondence

* Section III (Eq. (5), `main.tex:543–546`): `jointStpProb`, `avgPerNodeStpProb`,
  `jointStpProb_le_avgPerNodeStpProb`.
* Section III.A (Eqs. (7)–(11), `main.tex:555–588`): Method 1 events, probabilities,
  positive-association bounds, integral representations for `η₁, η₂`, and Jensen bounds for
  `γ₁, γ₂`.
* Section III.B (Eqs. (13)–(14), `main.tex:598–608`): Method 2 events, probabilities,
  rate-split invariance, and Jensen bounds for `γ̄₁, γ̄₂`.
* Section III.C (Eq. (15), `main.tex:618–625`): Method 3 events, closed-form sub-packet
  probabilities, and 3-event positive-association bound.
* Section III.D (Eq. (16), `main.tex:638–649`): Method 4 events, closed-form SINR threshold
  probabilities, and factorization identities.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Papers.arxiv_2103_07234

/-! ### Private positive-association, measurability, and tail helpers -/

private lemma probReal_le_one' {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (E : Set Ω) : prob.real E ≤ 1 :=
  (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

private lemma mul3_le_one_of_nonneg {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc1 : c ≤ 1) : a * b * c ≤ 1 :=
  mul_le_one_of_nonneg (mul_nonneg ha0 hb0) (mul_le_one_of_nonneg ha0 ha1 hb1) hc1

private lemma prod2_le_one {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd1 : d ≤ 1) : (a * b) * (c * d) ≤ 1 :=
  mul_le_one_of_nonneg (mul_nonneg ha0 hb0)
    (mul_le_one_of_nonneg ha0 ha1 hb1) (mul_le_one_of_nonneg hc0 hc1 hd1)

private lemma avg2_le_one {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd1 : d ≤ 1) : (a * b + c * d) / 2 ≤ 1 := by
  linarith [mul_le_one_of_nonneg ha0 ha1 hb1, mul_le_one_of_nonneg hc0 hc1 hd1]

private lemma prod3_le_one {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ 1)
    (hb₁ : 0 ≤ b₁) (hb₁' : b₁ ≤ 1) (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (ha₂' : a₂ ≤ 1) (hb₂ : 0 ≤ b₂) (hb₂' : b₂ ≤ 1) (hc₂' : c₂ ≤ 1) :
    (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) ≤ 1 :=
  mul_le_one_of_nonneg (mul_nonneg (mul_nonneg ha₁ hb₁) hc₁)
    (mul3_le_one_of_nonneg ha₁ ha₁' hb₁ hb₁' hc₁')
    (mul3_le_one_of_nonneg ha₂ ha₂' hb₂ hb₂' hc₂')

private lemma avg3_le_one {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ 1)
    (hb₁ : 0 ≤ b₁) (hb₁' : b₁ ≤ 1) (hc₁' : c₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (ha₂' : a₂ ≤ 1) (hb₂ : 0 ≤ b₂) (hb₂' : b₂ ≤ 1) (hc₂' : c₂ ≤ 1) :
    (a₁ * b₁ * c₁ + a₂ * b₂ * c₂) / 2 ≤ 1 := by
  linarith [mul3_le_one_of_nonneg ha₁ ha₁' hb₁ hb₁' hc₁',
    mul3_le_one_of_nonneg ha₂ ha₂' hb₂ hb₂' hc₂']

private lemma measurableSet_log_one_add_mul_fst (c r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | r ≤ Real.log (1 + c * p.1)} :=
  measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))

private lemma measurableSet_log_one_add_mul_snd (c r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | r ≤ Real.log (1 + c * p.2)} :=
  measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))

private lemma measurableSet_sinr_snd (a b r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | r ≤ Real.log (1 + a * p.2 / (1 + b * p.2))} :=
  measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))

private lemma measurableSet_sinr_add_linear (a b c r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | r ≤ Real.log (1 + a * p.2 / (1 + b * p.2) + c * p.1)} :=
  measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop))

private lemma measurableSet_log_add_log (a b r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | r ≤ Real.log (1 + a * p.1) + Real.log (1 + b * p.2)} :=
  measurableSet_le measurable_const
    ((Real.measurable_log.comp (by fun_prop)).add (Real.measurable_log.comp (by fun_prop)))

private lemma measurableSet_log_add_sinr (a b c r : ℝ) :
    MeasurableSet
      {p : ℝ × ℝ | r ≤ Real.log (1 + c * p.1) + Real.log (1 + a * p.2 / (1 + b * p.2))} :=
  measurableSet_le measurable_const
    ((Real.measurable_log.comp (by fun_prop)).add (Real.measurable_log.comp (by fun_prop)))

private lemma probReal_mul_le_probReal_inter_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {P₁ P₂ : ℝ → ℝ → Prop}
    (hXY : IndepFun X Y prob) (hX : Measurable X) (hY : Measurable Y)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω)
    (hP₁_meas : MeasurableSet {p : ℝ × ℝ | P₁ p.1 p.2})
    (hP₂_meas : MeasurableSet {p : ℝ × ℝ | P₂ p.1 p.2})
    (hP₁_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → P₁ x₁ y₁ → P₁ x₂ y₂)
    (hP₂_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → P₂ x₁ y₁ → P₂ x₂ y₂) :
    prob.real {ω | P₁ (X ω) (Y ω)} * prob.real {ω | P₂ (X ω) (Y ω)} ≤
      prob.real ({ω | P₁ (X ω) (Y ω)} ∩ {ω | P₂ (X ω) (Y ω)}) := by
  classical
  let clamp (P : ℝ → ℝ → Prop) : (Fin 2 → ℝ) → ℝ :=
    ({v : Fin 2 → ℝ | P (max 0 (v 0)) (max 0 (v 1))}).indicator (fun _ ↦ 1)
  have hmono : ∀ {P : ℝ → ℝ → Prop},
      (∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → P x₁ y₁ → P x₂ y₂) →
      Monotone (clamp P) := by
    intro P hP u v huv; dsimp [clamp]
    by_cases h1 : P (max 0 (u 0)) (max 0 (u 1))
    · have h2 : P (max 0 (v 0)) (max 0 (v 1)) :=
        hP (le_max_left _ _) (max_le_max_left _ (huv 0))
          (le_max_left _ _) (max_le_max_left _ (huv 1)) h1
      simp [h1, h2]
    · by_cases h2 : P (max 0 (v 0)) (max 0 (v 1)) <;> simp [h1, h2]
  have hmeas : ∀ {P : ℝ → ℝ → Prop},
      MeasurableSet {p : ℝ × ℝ | P p.1 p.2} → Measurable (clamp P) := by
    intro P hP
    have h : Measurable (fun v : Fin 2 → ℝ ↦ (max 0 (v 0), max 0 (v 1))) :=
      (measurable_const.max (measurable_pi_apply 0)).prodMk
        (measurable_const.max (measurable_pi_apply 1))
    exact measurable_const.indicator (hP.preimage h)
  have hmem : ∀ {P : ℝ → ℝ → Prop}, MeasurableSet {p : ℝ × ℝ | P p.1 p.2} →
      MemLp (fun ω ↦ clamp P (fun j ↦ ![X, Y] j ω)) 2 prob := by
    intro P hP
    have hm : Measurable (fun ω ↦ clamp P (fun j ↦ ![X, Y] j ω)) :=
      (hmeas hP).comp (measurable_pi_iff.mpr fun j ↦ by fin_cases j <;> assumption)
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    by_cases h : P (max 0 (X ω)) (max 0 (Y ω)) <;>
      simp [clamp, Set.indicator_apply, Set.mem_ofPred_eq, h]
  have hint : ∀ {P : ℝ → ℝ → Prop}, MeasurableSet {p : ℝ × ℝ | P p.1 p.2} →
      ∫ ω, clamp P (fun j ↦ ![X, Y] j ω) ∂prob = prob.real {ω | P (X ω) (Y ω)} := by
    intro P hP
    have hae : (fun ω ↦ clamp P (fun j ↦ ![X, Y] j ω)) =ᵐ[prob]
        ({ω | P (X ω) (Y ω)}).indicator 1 := by
      filter_upwards [hX_pos, hY_pos] with ω hx hy
      dsimp [clamp]
      by_cases hω : P (X ω) (Y ω) <;> simp [max_eq_right hx.le, max_eq_right hy.le, hω]
    have hset : (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | P p.1 p.2} = {ω | P (X ω) (Y ω)} := rfl
    rw [integral_congr_ae hae, ← hset, integral_indicator_one (hP.preimage (hX.prodMk hY))]
  let F₁ : Ω → ℝ := fun ω ↦ clamp P₁ (fun j ↦ ![X, Y] j ω)
  let F₂ : Ω → ℝ := fun ω ↦ clamp P₂ (fun j ↦ ![X, Y] j ω)
  have hcov : 0 ≤ cov[F₁, F₂; prob] :=
    (hXY.isPosAssociated_pair hX.aemeasurable hY.aemeasurable).covariance_comp_nonneg
      id (hmono hP₁_mono) (hmono hP₂_mono) (hmeas hP₁_meas) (hmeas hP₂_meas)
      (hmem hP₁_meas) (hmem hP₂_meas)
  rw [covariance_eq_sub (hmem hP₁_meas) (hmem hP₂_meas)] at hcov
  have hprod : (fun ω ↦ F₁ ω * F₂ ω) =
      fun ω ↦ clamp (fun x y ↦ P₁ x y ∧ P₂ x y) (fun j ↦ ![X, Y] j ω) := by
    ext ω
    simp only [F₁, F₂, clamp, Set.indicator_apply, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h1 : P₁ (max 0 (X ω)) (max 0 (Y ω)) <;>
      by_cases h2 : P₂ (max 0 (X ω)) (max 0 (Y ω)) <;> simp [h1, h2]
  have hint12 : ∫ ω, F₁ ω * F₂ ω ∂prob =
      prob.real ({ω | P₁ (X ω) (Y ω)} ∩ {ω | P₂ (X ω) (Y ω)}) := by
    rw [hprod, hint (P := fun x y ↦ P₁ x y ∧ P₂ x y) (hP₁_meas.inter hP₂_meas)]; rfl
  have hcov' : 0 ≤ ∫ ω, F₁ ω * F₂ ω ∂prob - (∫ ω, F₁ ω ∂prob) * (∫ ω, F₂ ω ∂prob) := hcov
  rw [hint hP₁_meas, hint hP₂_meas, hint12] at hcov'
  linarith

private lemma probReal_mul_three_le_probReal_inter_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {P₁ P₂ P₃ : ℝ → ℝ → Prop}
    (hXY : IndepFun X Y prob) (hX : Measurable X) (hY : Measurable Y)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω)
    (hP₁_meas : MeasurableSet {p : ℝ × ℝ | P₁ p.1 p.2})
    (hP₂_meas : MeasurableSet {p : ℝ × ℝ | P₂ p.1 p.2})
    (hP₃_meas : MeasurableSet {p : ℝ × ℝ | P₃ p.1 p.2})
    (hP₁_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → P₁ x₁ y₁ → P₁ x₂ y₂)
    (hP₂_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → P₂ x₁ y₁ → P₂ x₂ y₂)
    (hP₃_mono : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → P₃ x₁ y₁ → P₃ x₂ y₂) :
    prob.real {ω | P₁ (X ω) (Y ω)} * prob.real {ω | P₂ (X ω) (Y ω)} *
        prob.real {ω | P₃ (X ω) (Y ω)} ≤
      prob.real ({ω | P₁ (X ω) (Y ω)} ∩ ({ω | P₂ (X ω) (Y ω)} ∩ {ω | P₃ (X ω) (Y ω)})) := by
  have h23 := probReal_mul_le_probReal_inter_of_indepFun hXY hX hY hX_pos hY_pos
    hP₂_meas hP₃_meas hP₂_mono hP₃_mono
  have h123 := probReal_mul_le_probReal_inter_of_indepFun
    (P₁ := P₁) (P₂ := fun x y ↦ P₂ x y ∧ P₃ x y)
    hXY hX hY hX_pos hY_pos hP₁_meas (hP₂_meas.inter hP₃_meas) hP₁_mono
    (fun _ _ _ _ hx1 hx2 hy1 hy2 ⟨h2, h3⟩ ↦
      ⟨hP₂_mono hx1 hx2 hy1 hy2 h2, hP₃_mono hx1 hx2 hy1 hy2 h3⟩)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h23
    (measureReal_nonneg (μ := prob) (s := {ω | P₁ (X ω) (Y ω)}))).trans h123

private lemma mono_sinr_add_linear {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
      r ≤ Real.log (1 + a * y₁ / (1 + b * y₁) + c * x₁) →
      r ≤ Real.log (1 + a * y₂ / (1 + b * y₂) + c * x₂) := by
  intro x₁ x₂ y₁ y₂ hx1 hx12 hy1 hy12 hr
  have hden1 : 0 < 1 + b * y₁ := by linarith [mul_nonneg hb hy1]
  have hden2 : 0 < 1 + b * y₂ := by linarith [mul_nonneg hb (le_trans hy1 hy12)]
  have hsinr : a * y₁ / (1 + b * y₁) ≤ a * y₂ / (1 + b * y₂) := by
    rw [div_le_div_iff₀ hden1 hden2]; nlinarith
  have hlin : c * x₁ ≤ c * x₂ := mul_le_mul_of_nonneg_left hx12 hc
  have harg1 : 0 < 1 + a * y₁ / (1 + b * y₁) + c * x₁ := by
    linarith [div_nonneg (mul_nonneg ha hy1) hden1.le, mul_nonneg hc hx1]
  exact le_trans hr (Real.log_le_log harg1 (by linarith))

private lemma mono_log_add_log {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
      r ≤ Real.log (1 + a * x₁) + Real.log (1 + b * y₁) →
      r ≤ Real.log (1 + a * x₂) + Real.log (1 + b * y₂) := by
  intro x₁ x₂ y₁ y₂ hx1 hx12 hy1 hy12 hr
  exact le_trans hr (add_le_add
    (Real.log_le_log (by linarith [mul_nonneg ha hx1]) (by nlinarith))
    (Real.log_le_log (by linarith [mul_nonneg hb hy1]) (by nlinarith)))

private lemma mono_log_one_add_mul {c r : ℝ} (hc : 0 ≤ c) :
    ∀ ⦃x₁ x₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ →
      r ≤ Real.log (1 + c * x₁) → r ≤ Real.log (1 + c * x₂) :=
  fun _ _ hx1 _ hr ↦ le_trans hr (Real.log_le_log (by linarith [mul_nonneg hc hx1]) (by nlinarith))

private lemma probReal_le_log_one_add_sinr_add_linear
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {lam P a b r : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob) (hY : HasLaw Y (expMeasure lam) prob)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω) :
    prob.real {ω | r ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)} =
      Real.exp (-(lam * (Real.exp r - 1) / P)) +
        ∫ y in max 0 (((Real.exp r - 1) - a / b) / P)..((Real.exp r - 1) / P),
          lam * Real.exp (-(lam * (y + ((Real.exp r - 1) - P * y) /
            (a * P - b * P * ((Real.exp r - 1) - P * y))))) := by
  have hcongr :
      {ω | r ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)} =ᵐ[prob]
      {ω | Real.exp r - 1 ≤ P * X ω + a * P * Y ω / (1 + b * P * Y ω)} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hX_pos, hY_pos] with ω hx hy
    rw [Real.le_log_iff_exp_le (by positivity)]
    constructor <;> intro h <;> linarith
  rw [measureReal_congr hcongr]
  exact probReal_le_linear_add_sinr_expMeasure hlam hP ha hb (sub_nonneg.mpr (Real.one_le_exp hr))
    hXY hX hY

private lemma probReal_le_log_one_add_add
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {X Y : Ω → ℝ} {lam P r : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (hr : 0 ≤ r)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob) (hY : HasLaw Y (expMeasure lam) prob)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω) :
    prob.real {ω | r ≤ Real.log (1 + P * Y ω + P * X ω)} =
      Real.exp (-(lam * ((Real.exp r - 1) / P))) *
        (1 + lam * ((Real.exp r - 1) / P)) := by
  have hcongr : {ω | r ≤ Real.log (1 + P * Y ω + P * X ω)} =ᵐ[prob]
      {ω | (Real.exp r - 1) / P ≤ X ω + Y ω} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hX_pos, hY_pos] with ω hx hy
    rw [Real.le_log_iff_exp_le (by positivity), div_le_iff₀' hP]
    constructor <;> intro h <;> linarith
  rw [measureReal_congr hcongr]
  exact probReal_le_add_self_expMeasure hlam
    (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hr)) hP.le) hXY hX hY

private lemma probReal_two_mul_le_log_add_le
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {P c R : ℝ} (hP : 0 < P) (hc : 0 ≤ c)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω) :
    prob.real {ω | 2 * R ≤ Real.log (1 + P * X ω) + Real.log (1 + c * P * Y ω)} ≤
      prob.real {ω | 2 * (Real.exp R - 1) / P ≤ X ω + c * Y ω} := by
  refine ENNReal.toReal_mono (measure_ne_top prob _) (measure_mono_ae ?_)
  filter_upwards [hX_pos, hY_pos] with ω hx hy hω
  have hj := log_one_add_add_log_one_add_le
    (by positivity : 0 ≤ P * X ω) (by positivity : 0 ≤ c * P * Y ω)
  have hexp : Real.exp R ≤ 1 + (P * X ω + c * P * Y ω) / 2 :=
    (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
  rw [div_le_iff₀' hP]; linarith

private lemma probReal_two_mul_le_log_add_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {lam P c R : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (hc : 0 < c) (hc1 : c ≠ 1) (hR : 0 ≤ R)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob) (hY : HasLaw Y (expMeasure lam) prob)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω) :
    prob.real {ω | 2 * R ≤ Real.log (1 + P * X ω) + Real.log (1 + c * P * Y ω)} ≤
      Real.exp (-2 * lam * (Real.exp R - 1) / P) +
        (c * Real.exp (-2 * lam * (Real.exp R - 1) / (P * c)) / (c - 1)) *
          (1 - Real.exp (-2 * lam * (c - 1) * (Real.exp R - 1) / (P * c))) := by
  have hu : 0 ≤ 2 * (Real.exp R - 1) / P :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hR))) hP.le
  have hmono := probReal_two_mul_le_log_add_le hP hc.le hX_pos hY_pos (R := R)
  rw [probReal_le_add_mul_expMeasure hlam hc hc1 hu hXY hX hY] at hmono
  refine hmono.trans_eq ?_
  have h1 : -(lam * (2 * (Real.exp R - 1) / P)) = -2 * lam * (Real.exp R - 1) / P := by ring
  have h2 : -(lam * (2 * (Real.exp R - 1) / P) / c) =
      -2 * lam * (Real.exp R - 1) / (P * c) := by field_simp [hP.ne', hc.ne']
  have h3 : -(lam * (c - 1) * (2 * (Real.exp R - 1) / P) / c) =
      -2 * lam * (c - 1) * (Real.exp R - 1) / (P * c) := by field_simp [hP.ne', hc.ne']
  rw [h1, h2, h3]

private lemma probReal_two_mul_le_log_add_sinr_le
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {lam P a b R : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R)
    (hXY : IndepFun X Y prob)
    (hX : HasLaw X (expMeasure lam) prob) (hY : HasLaw Y (expMeasure lam) prob)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω) :
    let t : ℝ := 2 * (Real.exp R - 1)
    prob.real {ω | 2 * R ≤
        Real.log (1 + P * X ω) + Real.log (1 + a * P * Y ω / (1 + b * P * Y ω))} ≤
      Real.exp (-(lam * t / P)) +
        ∫ y in max 0 ((t - a / b) / P)..(t / P),
          lam * Real.exp (-(lam * (y + (t - P * y) / (a * P - b * P * (t - P * y))))) := by
  intro t
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hR))
  have hae : {ω | 2 * R ≤
      Real.log (1 + P * X ω) + Real.log (1 + a * P * Y ω / (1 + b * P * Y ω))} ≤ᵐ[prob]
      {ω | t ≤ P * X ω + a * P * Y ω / (1 + b * P * Y ω)} := by
    filter_upwards [hX_pos, hY_pos] with ω hx hy hω
    have hj := log_one_add_add_log_one_add_le
      (by positivity : 0 ≤ P * X ω) (by positivity : 0 ≤ a * P * Y ω / (1 + b * P * Y ω))
    have hexp : Real.exp R ≤ 1 + (P * X ω + a * P * Y ω / (1 + b * P * Y ω)) / 2 :=
      (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
    dsimp [t]; linarith
  have hmono : prob.real {ω | 2 * R ≤
      Real.log (1 + P * X ω) + Real.log (1 + a * P * Y ω / (1 + b * P * Y ω))} ≤
      prob.real {ω | t ≤ P * X ω + a * P * Y ω / (1 + b * P * Y ω)} :=
    ENNReal.toReal_mono (measure_ne_top prob _) (measure_mono_ae hae)
  rwa [probReal_le_linear_add_sinr_expMeasure hlam hP ha hb ht hXY hX hY] at hmono

private lemma probReal_le_log_one_add_zero' {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) [IsProbabilityMeasure prob] {r : ℝ} (hr : 0 ≤ r)
    {S : Set Ω} (hS : ∀ ω, ω ∈ S ↔ r ≤ Real.log (1 + 0)) :
    prob.real S = if r = 0 then 1 else 0 := by
  have h : S = {_ω : Ω | r ≤ Real.log (1 + 0)} := Set.ext hS
  rw [h]; simp only [add_zero, Real.log_one]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hempty : {_ω : Ω | r ≤ 0} = (∅ : Set Ω) := by ext ω; simp [not_le.mpr hr_pos]
    simp [hempty, hr0]

private lemma probReal_le_log_one_add_mul_expMeasure' {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} {X : Ω → ℝ} {lam c r : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hr : 0 ≤ r) (hX : HasLaw X (expMeasure lam) prob)
    {S : Set Ω} (hS : ∀ ω, ω ∈ S ↔ r ≤ Real.log (1 + c * X ω)) :
    prob.real S = Real.exp (-(lam * (Real.exp r - 1) / c)) := by
  have h : S = {ω | r ≤ Real.log (1 + c * X ω)} := Set.ext hS
  rw [h]; exact probReal_le_log_one_add_mul_expMeasure hlam hc hr hX

private lemma probReal_le_log_one_add_add'
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {X Y : Ω → ℝ} {lam P r : ℝ} (hlam : 0 < lam) (hP : 0 < P) (hr : 0 ≤ r)
    (hXY : IndepFun X Y prob) (hX : HasLaw X (expMeasure lam) prob)
    (hY : HasLaw Y (expMeasure lam) prob)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω)
    {S : Set Ω} (hS : ∀ ω, ω ∈ S ↔ r ≤ Real.log (1 + P * Y ω + P * X ω)) :
    prob.real S =
      Real.exp (-(lam * ((Real.exp r - 1) / P))) * (1 + lam * ((Real.exp r - 1) / P)) := by
  have h : S = {ω | r ≤ Real.log (1 + P * Y ω + P * X ω)} := Set.ext hS
  rw [h]; exact probReal_le_log_one_add_add hlam hP hr hXY hX hY hX_pos hY_pos

private lemma probReal_two_mul_le_log_add_self_le
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} {lam P R : ℝ} (hlam : 0 < lam) (hP : 0 < P) (hR : 0 ≤ R)
    (hXY : IndepFun X Y prob) (hX : HasLaw X (expMeasure lam) prob)
    (hY : HasLaw Y (expMeasure lam) prob)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω)
    {S : Set Ω} (hS : ∀ ω, ω ∈ S ↔ 2 * R ≤ Real.log (1 + P * X ω) + Real.log (1 + P * Y ω)) :
    prob.real S ≤
      Real.exp (-(lam * (2 * (Real.exp R - 1) / P))) *
        (1 + lam * (2 * (Real.exp R - 1) / P)) := by
  have hu : 0 ≤ 2 * (Real.exp R - 1) / P :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hR))) hP.le
  have hmono := probReal_two_mul_le_log_add_le hP (c := 1) zero_le_one hX_pos hY_pos (R := R)
  simp only [one_mul] at hmono
  rw [probReal_le_add_self_expMeasure hlam hu hXY hX hY] at hmono
  have h : S = {ω | 2 * R ≤ Real.log (1 + P * X ω) + Real.log (1 + P * Y ω)} := Set.ext hS
  rwa [← h] at hmono

private lemma probReal_inter_fst_sinr_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) {X Y : Ω → ℝ} (hXY : IndepFun X Y prob) (P a b r₁ r₂ : ℝ) :
    prob.real ({ω | r₁ ≤ Real.log (1 + P * X ω)} ∩
        {ω | r₂ ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω))}) =
      prob.real {ω | r₁ ≤ Real.log (1 + P * X ω)} *
        prob.real {ω | r₂ ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω))} := by
  let S₁ : Set ℝ := {x | r₁ ≤ Real.log (1 + P * x)}
  let S₂ : Set ℝ := {y | r₂ ≤ Real.log (1 + a * P * y / (1 + b * P * y))}
  have h := hXY.measure_inter_preimage_eq_mul S₁ S₂
    (measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop)))
    (measurableSet_le measurable_const (Real.measurable_log.comp (by fun_prop)))
  change prob.real (X ⁻¹' S₁ ∩ Y ⁻¹' S₂) = prob.real (X ⁻¹' S₁) * prob.real (Y ⁻¹' S₂)
  rw [Measure.real, h, ENNReal.toReal_mul]; rfl

private lemma probReal_sinr_add_linear_mul_log_add_log_le
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y prob) (hX : Measurable X) (hY : Measurable Y)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω)
    {a b P r₁ r₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) :
    prob.real {ω | r₁ ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)} *
        prob.real {ω | r₂ ≤ Real.log (1 + P * X ω) + Real.log (1 + b * P * Y ω)} ≤
      prob.real ({ω | r₁ ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)} ∩
        {ω | r₂ ≤ Real.log (1 + P * X ω) + Real.log (1 + b * P * Y ω)}) :=
  probReal_mul_le_probReal_inter_of_indepFun hXY hX hY hX_pos hY_pos
    (measurableSet_sinr_add_linear _ _ _ _) (measurableSet_log_add_log _ _ _)
    (mono_sinr_add_linear (mul_nonneg ha hP) (mul_nonneg hb hP) hP)
    (mono_log_add_log hP (mul_nonneg hb hP))

private lemma probReal_mrc_mul_two_le_inter
    {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y prob) (hX : Measurable X) (hY : Measurable Y)
    (hX_pos : ∀ᵐ ω ∂prob, 0 < X ω) (hY_pos : ∀ᵐ ω ∂prob, 0 < Y ω)
    {a b P r_mrc r_lt r_ht : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) :
    prob.real {ω | r_mrc ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)} *
        prob.real {ω | r_lt ≤ Real.log (1 + P * X ω)} *
        prob.real {ω | r_ht ≤ Real.log (1 + b * P * Y ω)} ≤
      prob.real ({ω | r_mrc ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω) + P * X ω)} ∩
        ({ω | r_lt ≤ Real.log (1 + P * X ω)} ∩
          {ω | r_ht ≤ Real.log (1 + b * P * Y ω)})) :=
  probReal_mul_three_le_probReal_inter_of_indepFun hXY hX hY hX_pos hY_pos
    (measurableSet_sinr_add_linear (a * P) (b * P) P r_mrc)
    (measurableSet_log_one_add_mul_fst P r_lt)
    (measurableSet_log_one_add_mul_snd (b * P) r_ht)
    (mono_sinr_add_linear (mul_nonneg ha hP) (mul_nonneg hb hP) hP)
    (fun _ _ _ _ hx1 hx12 _ _ hr ↦ mono_log_one_add_mul hP hx1 hx12 hr)
    (fun _ _ _ _ _ _ hy1 hy12 hr ↦ mono_log_one_add_mul (mul_nonneg hb hP) hy1 hy12 hr)

private lemma probReal_sinr_ht_eq {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} {Y : Ω → ℝ} {lam P a b r : ℝ}
    (hlam : 0 < lam) (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hr : 0 ≤ r)
    (hY : HasLaw Y (expMeasure lam) prob) :
    prob.real {ω | r ≤ Real.log (1 + a * P * Y ω / (1 + b * P * Y ω))} =
      if -Real.log b ≤ r then 0
      else Real.exp (-(lam * (Real.exp r - 1) / (a * P - b * P * (Real.exp r - 1)))) := by
  have h := probReal_le_log_one_add_sinr_expMeasure hlam (mul_pos ha hP) (mul_pos hb hP) hr hY
  have hfrac : b * P / (a * P + b * P) = b := by
    calc b * P / (a * P + b * P) = b * P / ((a + b) * P) := by ring
      _ = b := by rw [hab, one_mul, mul_div_cancel_right₀ _ hP.ne']
  rwa [hfrac] at h

/-! ### General successful transmission probability helpers -/

/-- Joint successful transmission probability `Pr(E₁ ∩ E₂)` that both cache nodes succeed. -/
@[expose] def jointStpProb {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) (E₁ E₂ : Set Ω) : ℝ :=
  prob.real (E₁ ∩ E₂)

/-- Definitional unfolding of `jointStpProb`. -/
lemma jointStpProb_def {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω) (E₁ E₂ : Set Ω) :
    jointStpProb prob E₁ E₂ = prob.real (E₁ ∩ E₂) := rfl

/-- Nonnegativity of `jointStpProb`. -/
theorem jointStpProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    (E₁ E₂ : Set Ω) : 0 ≤ jointStpProb prob E₁ E₂ := measureReal_nonneg

/-- Upper bound `jointStpProb ≤ 1` on any probability space. -/
theorem jointStpProb_le_one {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (E₁ E₂ : Set Ω) :
    jointStpProb prob E₁ E₂ ≤ 1 := probReal_le_one' prob _

/-- Average per-node successful transmission probability `(Pr(E₁) + Pr(E₂)) / 2`. -/
@[expose] def avgPerNodeStpProb {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) (E₁ E₂ : Set Ω) : ℝ :=
  (prob.real E₁ + prob.real E₂) / 2

/-- Definitional unfolding of `avgPerNodeStpProb`. -/
lemma avgPerNodeStpProb_def {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω) (E₁ E₂ : Set Ω) :
    avgPerNodeStpProb prob E₁ E₂ = (prob.real E₁ + prob.real E₂) / 2 := rfl

/-- Nonnegativity of `avgPerNodeStpProb`. -/
theorem avgPerNodeStpProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    (E₁ E₂ : Set Ω) : 0 ≤ avgPerNodeStpProb prob E₁ E₂ :=
  div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) zero_le_two

/-- Upper bound `avgPerNodeStpProb ≤ 1` on any probability space. -/
theorem avgPerNodeStpProb_le_one {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] (E₁ E₂ : Set Ω) :
    avgPerNodeStpProb prob E₁ E₂ ≤ 1 := by
  rw [avgPerNodeStpProb]
  linarith [probReal_le_one' prob E₁, probReal_le_one' prob E₂]

/-- The joint success probability `Pr(E₁ ∩ E₂)` is bounded above by the average per-node
success probability `(Pr(E₁) + Pr(E₂)) / 2`. -/
theorem jointStpProb_le_avgPerNodeStpProb {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) [IsProbabilityMeasure prob] (E₁ E₂ : Set Ω) :
    jointStpProb prob E₁ E₂ ≤ avgPerNodeStpProb prob E₁ E₂ := by
  rw [jointStpProb, avgPerNodeStpProb]
  linarith [measureReal_mono (μ := prob) (Set.inter_subset_left (s := E₁) (t := E₂)),
    measureReal_mono (μ := prob) (Set.inter_subset_right (s := E₁) (t := E₂))]

/-! ### Method 1: Joint decoding at HT using MRC and SIC -/

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Method 1 MRC interference-decoding event for `X̃₁` at cache `C₁`. -/
@[expose] def method1MrcEvent1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω /
    (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω) + params.power * net.g1LT ω)}

/-- Method 1 post-SIC joint packet-decoding event for `X` at cache `C₁`. -/
@[expose] def method1PacketEvent1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | 2 * params.rate1 ≤ Real.log (1 + params.power * net.g1LT ω) +
    Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω)}

/-- Method 1 MRC interference-decoding event for `X₂` at cache `C₂`. -/
@[expose] def method1MrcEvent2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω /
    (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω) + params.power * net.g2LT ω)}

/-- Method 1 post-SIC joint packet-decoding event for `X̃` at cache `C₂`. -/
@[expose] def method1PacketEvent2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | 2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
    Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω)}

/-- Method 1 overall decoding success event at cache `C₁`. -/
@[expose] def method1Cache1Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  method1MrcEvent1 params alloc net ∩ method1PacketEvent1 params alloc net

/-- Method 1 overall decoding success event at cache `C₂`. -/
@[expose] def method1Cache2Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  method1MrcEvent2 params alloc net ∩ method1PacketEvent2 params alloc net

/-- Probability `η₁` that cache `C₁` decodes `X̃₁` via MRC in Method 1. -/
@[expose] def eta1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method1MrcEvent1 params alloc net)

/-- Nonnegativity of `eta1`. -/
theorem eta1_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ eta1 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method1MrcEvent1 params alloc net)

/-- Upper bound `eta1 ≤ 1`. -/
theorem eta1_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) :
    eta1 params alloc net ≤ 1 := probReal_le_one' net.prob (method1MrcEvent1 params alloc net)

/-- Probability `γ₁` that cache `C₁` decodes `X` after SIC in Method 1. -/
@[expose] def gamma1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method1PacketEvent1 params alloc net)

/-- Nonnegativity of `gamma1`. -/
theorem gamma1_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ gamma1 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method1PacketEvent1 params alloc net)

/-- Upper bound `gamma1 ≤ 1`. -/
theorem gamma1_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) :
    gamma1 params alloc net ≤ 1 := probReal_le_one' net.prob (method1PacketEvent1 params alloc net)

/-- Probability `η₂` that cache `C₂` decodes `X₂` via MRC in Method 1. -/
@[expose] def eta2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method1MrcEvent2 params alloc net)

/-- Nonnegativity of `eta2`. -/
theorem eta2_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ eta2 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method1MrcEvent2 params alloc net)

/-- Upper bound `eta2 ≤ 1`. -/
theorem eta2_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) :
    eta2 params alloc net ≤ 1 := probReal_le_one' net.prob (method1MrcEvent2 params alloc net)

/-- Probability `γ₂` that cache `C₂` decodes `X̃` after SIC in Method 1. -/
@[expose] def gamma2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method1PacketEvent2 params alloc net)

/-- Nonnegativity of `gamma2`. -/
theorem gamma2_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ gamma2 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method1PacketEvent2 params alloc net)

/-- Upper bound `gamma2 ≤ 1`. -/
theorem gamma2_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) :
    gamma2 params alloc net ≤ 1 := probReal_le_one' net.prob (method1PacketEvent2 params alloc net)

/-- Exact decoding success probability at cache `C₁` under Method 1. -/
@[expose] def method1Cache1Prob (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method1Cache1Event params alloc net)

/-- Nonnegativity of `method1Cache1Prob`. -/
theorem method1Cache1Prob_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method1Cache1Prob params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method1Cache1Event params alloc net)

/-- Upper bound `method1Cache1Prob ≤ 1`. -/
theorem method1Cache1Prob_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method1Cache1Prob params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method1Cache1Event params alloc net)

/-- Exact decoding success probability at cache `C₂` under Method 1. -/
@[expose] def method1Cache2Prob (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method1Cache2Event params alloc net)

/-- Nonnegativity of `method1Cache2Prob`. -/
theorem method1Cache2Prob_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method1Cache2Prob params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method1Cache2Event params alloc net)

/-- Upper bound `method1Cache2Prob ≤ 1`. -/
theorem method1Cache2Prob_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method1Cache2Prob params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method1Cache2Event params alloc net)

/-- Exact joint successful transmission probability under Method 1. -/
@[expose] def method1JointStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  jointStpProb net.prob (method1Cache1Event params alloc net) (method1Cache2Event params alloc net)

/-- Nonnegativity of `method1JointStp`. -/
theorem method1JointStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method1JointStp params alloc net :=
  jointStpProb_nonneg net.prob
    (method1Cache1Event params alloc net) (method1Cache2Event params alloc net)

/-- Upper bound `method1JointStp ≤ 1`. -/
theorem method1JointStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method1JointStp params alloc net ≤ 1 :=
  jointStpProb_le_one net.prob
    (method1Cache1Event params alloc net) (method1Cache2Event params alloc net)

/-- Product approximation `(η₁ γ₁) (η₂ γ₂)` to the joint STP under Method 1. -/
@[expose] def method1ProductStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  (eta1 params alloc net * gamma1 params alloc net) *
    (eta2 params alloc net * gamma2 params alloc net)

/-- Nonnegativity of `method1ProductStp`. -/
theorem method1ProductStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method1ProductStp params alloc net :=
  mul_nonneg
    (mul_nonneg (eta1_nonneg params alloc net) (gamma1_nonneg params alloc net))
    (mul_nonneg (eta2_nonneg params alloc net) (gamma2_nonneg params alloc net))

/-- Upper bound `method1ProductStp ≤ 1`. -/
theorem method1ProductStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method1ProductStp params alloc net ≤ 1 :=
  prod2_le_one (eta1_nonneg params alloc net) (eta1_le_one params alloc net)
    (gamma1_nonneg params alloc net) (gamma1_le_one params alloc net)
    (eta2_nonneg params alloc net) (eta2_le_one params alloc net) (gamma2_le_one params alloc net)

/-- Average product STP `(η₁ γ₁ + η₂ γ₂) / 2` under Method 1. -/
@[expose] def method1AvgProductStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  (eta1 params alloc net * gamma1 params alloc net +
    eta2 params alloc net * gamma2 params alloc net) / 2

/-- Nonnegativity of `method1AvgProductStp`. -/
theorem method1AvgProductStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method1AvgProductStp params alloc net :=
  div_nonneg (add_nonneg
      (mul_nonneg (eta1_nonneg params alloc net) (gamma1_nonneg params alloc net))
      (mul_nonneg (eta2_nonneg params alloc net) (gamma2_nonneg params alloc net)))
    zero_le_two

/-- Upper bound `method1AvgProductStp ≤ 1`. -/
theorem method1AvgProductStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method1AvgProductStp params alloc net ≤ 1 :=
  avg2_le_one (eta1_nonneg params alloc net) (eta1_le_one params alloc net)
    (gamma1_le_one params alloc net) (eta2_nonneg params alloc net)
    (eta2_le_one params alloc net) (gamma2_le_one params alloc net)

/-- Factorization of `method1JointStp` across the independent link-1 and link-2 channels. -/
theorem method1JointStp_eq_mul (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method1JointStp params alloc net =
      method1Cache1Prob params alloc net * method1Cache2Prob params alloc net :=
  net.probReal_inter_cache1_cache2 _ _
    ((measurableSet_sinr_add_linear ((1 - alloc.alpha ^ 2) * params.power)
        (alloc.alpha ^ 2 * params.power) params.power alloc.r21).inter
      (measurableSet_log_add_log params.power (alloc.alpha ^ 2 * params.power) (2 * params.rate1)))
    ((measurableSet_sinr_add_linear (alloc.alpha ^ 2 * params.power)
        ((1 - alloc.alpha ^ 2) * params.power) params.power alloc.r12).inter
      (measurableSet_log_add_log params.power ((1 - alloc.alpha ^ 2) * params.power)
        (2 * params.rate2)))

/-- Positive-association lower bound `η₁ γ₁ ≤ Pr(C₁ succeeds)` in Method 1. -/
theorem eta1_mul_gamma1_le_method1Cache1Prob (params : CodedCachingParams)
    (alloc : ResourceAllocation) (net : RayleighFadingNetwork params Ω) :
    eta1 params alloc net * gamma1 params alloc net ≤
      method1Cache1Prob params alloc net :=
  probReal_sinr_add_linear_mul_log_add_log_le net.indepFun_g1 net.measurable_g1LT
    net.measurable_g1HT net.ae_pos_g1LT net.ae_pos_g1HT alloc.one_sub_alpha_sq_nonneg
    alloc.alpha_sq_nonneg params.power_pos.le

/-- Positive-association lower bound `η₂ γ₂ ≤ Pr(C₂ succeeds)` in Method 1. -/
theorem eta2_mul_gamma2_le_method1Cache2Prob (params : CodedCachingParams)
    (alloc : ResourceAllocation) (net : RayleighFadingNetwork params Ω) :
    eta2 params alloc net * gamma2 params alloc net ≤
      method1Cache2Prob params alloc net :=
  probReal_sinr_add_linear_mul_log_add_log_le net.indepFun_g2 net.measurable_g2LT
    net.measurable_g2HT net.ae_pos_g2LT net.ae_pos_g2HT alloc.alpha_sq_nonneg
    alloc.one_sub_alpha_sq_nonneg params.power_pos.le

/-- Product approximation `(η₁ γ₁) (η₂ γ₂)` is a conservative lower bound on `method1JointStp`. -/
theorem method1ProductStp_le_method1JointStp (params : CodedCachingParams)
    (alloc : ResourceAllocation) (net : RayleighFadingNetwork params Ω) :
    method1ProductStp params alloc net ≤ method1JointStp params alloc net := by
  rw [method1ProductStp, method1JointStp_eq_mul]
  exact mul_le_mul (eta1_mul_gamma1_le_method1Cache1Prob params alloc net)
    (eta2_mul_gamma2_le_method1Cache2Prob params alloc net)
    (mul_nonneg (eta2_nonneg params alloc net) (gamma2_nonneg params alloc net))
    (method1Cache1Prob_nonneg params alloc net)

/-- Exact integral representation for `η₁` when `0 < α < 1`. -/
theorem eta1_eq_integral (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    eta1 params alloc net =
      Real.exp (-(params.lambda1 * (Real.exp alloc.r21 - 1) / params.power)) +
        ∫ y in max 0 (((Real.exp alloc.r21 - 1) - (1 - alloc.alpha ^ 2) / alloc.alpha ^ 2) /
            params.power)..((Real.exp alloc.r21 - 1) / params.power),
          params.lambda1 * Real.exp (-(params.lambda1 * (y +
            ((Real.exp alloc.r21 - 1) - params.power * y) /
              ((1 - alloc.alpha ^ 2) * params.power -
                alloc.alpha ^ 2 * params.power *
                  ((Real.exp alloc.r21 - 1) - params.power * y))))) :=
  probReal_le_log_one_add_sinr_add_linear params.lambda1_pos params.power_pos
    (sub_pos.mpr (by nlinarith)) (sq_pos_of_pos halpha0) alloc.r21_nonneg
    net.indepFun_g1 net.law_g1LT net.law_g1HT net.ae_pos_g1LT net.ae_pos_g1HT

/-- Boundary formula for `η₁` at `α = 0`. -/
theorem eta1_alpha_zero (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 0) (net : RayleighFadingNetwork params Ω) :
    eta1 params alloc net =
      Real.exp (-(params.lambda1 * ((Real.exp alloc.r21 - 1) / params.power))) *
        (1 + params.lambda1 * ((Real.exp alloc.r21 - 1) / params.power)) :=
  probReal_le_log_one_add_add' params.lambda1_pos params.power_pos alloc.r21_nonneg
    net.indepFun_g1 net.law_g1LT net.law_g1HT net.ae_pos_g1LT net.ae_pos_g1HT
    fun ω ↦ by simp [method1MrcEvent1, halpha]

/-- Boundary formula for `η₁` at `α = 1`. -/
theorem eta1_alpha_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 1) (net : RayleighFadingNetwork params Ω) :
    eta1 params alloc net =
      Real.exp (-(params.lambda1 * (Real.exp alloc.r21 - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure' params.lambda1_pos params.power_pos
    alloc.r21_nonneg net.law_g1LT fun ω ↦ by simp [method1MrcEvent1, halpha, add_comm]

/-- Exact integral representation for `η₂` when `0 < α < 1`. -/
theorem eta2_eq_integral (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    eta2 params alloc net =
      Real.exp (-(params.lambda2 * (Real.exp alloc.r12 - 1) / params.power)) +
        ∫ y in max 0 (((Real.exp alloc.r12 - 1) - alloc.alpha ^ 2 / (1 - alloc.alpha ^ 2)) /
            params.power)..((Real.exp alloc.r12 - 1) / params.power),
          params.lambda2 * Real.exp (-(params.lambda2 * (y +
            ((Real.exp alloc.r12 - 1) - params.power * y) /
              (alloc.alpha ^ 2 * params.power -
                (1 - alloc.alpha ^ 2) * params.power *
                  ((Real.exp alloc.r12 - 1) - params.power * y))))) :=
  probReal_le_log_one_add_sinr_add_linear params.lambda2_pos params.power_pos
    (sq_pos_of_pos halpha0) (sub_pos.mpr (by nlinarith)) alloc.r12_nonneg
    net.indepFun_g2 net.law_g2LT net.law_g2HT net.ae_pos_g2LT net.ae_pos_g2HT

/-- Boundary formula for `η₂` at `α = 0`. -/
theorem eta2_alpha_zero (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 0) (net : RayleighFadingNetwork params Ω) :
    eta2 params alloc net =
      Real.exp (-(params.lambda2 * (Real.exp alloc.r12 - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure' params.lambda2_pos params.power_pos
    alloc.r12_nonneg net.law_g2LT fun ω ↦ by simp [method1MrcEvent2, halpha, add_comm]

/-- Boundary formula for `η₂` at `α = 1`. -/
theorem eta2_alpha_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 1) (net : RayleighFadingNetwork params Ω) :
    eta2 params alloc net =
      Real.exp (-(params.lambda2 * ((Real.exp alloc.r12 - 1) / params.power))) *
        (1 + params.lambda2 * ((Real.exp alloc.r12 - 1) / params.power)) :=
  probReal_le_log_one_add_add' params.lambda2_pos params.power_pos alloc.r12_nonneg
    net.indepFun_g2 net.law_g2LT net.law_g2HT net.ae_pos_g2LT net.ae_pos_g2HT
    fun ω ↦ by simp [method1MrcEvent2, halpha]

/-- Jensen upper bound on `γ₁` when `0 < α < 1`. -/
theorem gamma1_le_jensen (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    let theta1 : ℝ := Real.exp params.rate1 - 1
    gamma1 params alloc net ≤
      Real.exp (-2 * params.lambda1 * theta1 / params.power) +
        (alloc.alpha ^ 2 *
          Real.exp (-2 * params.lambda1 * theta1 / (params.power * alloc.alpha ^ 2)) /
          (alloc.alpha ^ 2 - 1)) *
          (1 - Real.exp (-2 * params.lambda1 * (alloc.alpha ^ 2 - 1) * theta1 /
            (params.power * alloc.alpha ^ 2))) :=
  probReal_two_mul_le_log_add_mul_le params.lambda1_pos params.power_pos
    (sq_pos_of_pos halpha0) (ne_of_lt (by nlinarith)) params.rate1_nonneg
    net.indepFun_g1 net.law_g1LT net.law_g1HT net.ae_pos_g1LT net.ae_pos_g1HT

/-- Exact closed form for `γ₁` at `α = 0`. -/
theorem gamma1_alpha_zero (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 0) (net : RayleighFadingNetwork params Ω) :
    gamma1 params alloc net =
      Real.exp (-(params.lambda1 * (Real.exp (2 * params.rate1) - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure' params.lambda1_pos params.power_pos
    (by linarith [params.rate1_nonneg]) net.law_g1LT fun ω ↦ by simp [method1PacketEvent1, halpha]

/-- Jensen upper bound on `γ₁` at `α = 1`. -/
theorem gamma1_alpha_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 1) (net : RayleighFadingNetwork params Ω) :
    gamma1 params alloc net ≤
      Real.exp (-(params.lambda1 * (2 * (Real.exp params.rate1 - 1) / params.power))) *
        (1 + params.lambda1 * (2 * (Real.exp params.rate1 - 1) / params.power)) :=
  probReal_two_mul_le_log_add_self_le params.lambda1_pos params.power_pos params.rate1_nonneg
    net.indepFun_g1 net.law_g1LT net.law_g1HT net.ae_pos_g1LT net.ae_pos_g1HT
    fun ω ↦ by simp [method1PacketEvent1, halpha]

/-- Jensen upper bound on `γ₂` when `0 < α < 1`. -/
theorem gamma2_le_jensen (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    let theta2 : ℝ := Real.exp params.rate2 - 1
    gamma2 params alloc net ≤
      Real.exp (-2 * params.lambda2 * theta2 / params.power) +
        ((alloc.alpha ^ 2 - 1) *
          Real.exp (-2 * params.lambda2 * theta2 / (params.power * (1 - alloc.alpha ^ 2))) /
          alloc.alpha ^ 2) *
          (1 - Real.exp (-2 * params.lambda2 * alloc.alpha ^ 2 * theta2 /
            (params.power * (alloc.alpha ^ 2 - 1)))) := by
  intro theta2
  have hc : 0 < 1 - alloc.alpha ^ 2 := sub_pos.mpr (by nlinarith)
  have hc1 : 1 - alloc.alpha ^ 2 ≠ 1 := by
    have : 0 < alloc.alpha ^ 2 := sq_pos_of_pos halpha0; linarith
  have hmono := probReal_two_mul_le_log_add_mul_le params.lambda2_pos params.power_pos hc hc1
    params.rate2_nonneg net.indepFun_g2 net.law_g2LT net.law_g2HT net.ae_pos_g2LT net.ae_pos_g2HT
  dsimp only [theta2]
  have hexp3 : -2 * params.lambda2 * (1 - alloc.alpha ^ 2 - 1) * (Real.exp params.rate2 - 1) /
      (params.power * (1 - alloc.alpha ^ 2)) =
      -2 * params.lambda2 * alloc.alpha ^ 2 * (Real.exp params.rate2 - 1) /
        (params.power * (alloc.alpha ^ 2 - 1)) := by
    field_simp [hc.ne', (by nlinarith : alloc.alpha ^ 2 - 1 ≠ 0), params.power_ne_zero]; ring
  rw [hexp3] at hmono
  refine hmono.trans_eq ?_
  field_simp [halpha0.ne']; ring

/-- Jensen upper bound on `γ₂` at `α = 0`. -/
theorem gamma2_alpha_zero (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 0) (net : RayleighFadingNetwork params Ω) :
    gamma2 params alloc net ≤
      Real.exp (-(params.lambda2 * (2 * (Real.exp params.rate2 - 1) / params.power))) *
        (1 + params.lambda2 * (2 * (Real.exp params.rate2 - 1) / params.power)) :=
  probReal_two_mul_le_log_add_self_le params.lambda2_pos params.power_pos params.rate2_nonneg
    net.indepFun_g2 net.law_g2LT net.law_g2HT net.ae_pos_g2LT net.ae_pos_g2HT
    fun ω ↦ by simp [method1PacketEvent2, halpha]

/-- Exact closed form for `γ₂` at `α = 1`. -/
theorem gamma2_alpha_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 1) (net : RayleighFadingNetwork params Ω) :
    gamma2 params alloc net =
      Real.exp (-(params.lambda2 * (Real.exp (2 * params.rate2) - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure' params.lambda2_pos params.power_pos
    (by linarith [params.rate2_nonneg]) net.law_g2LT fun ω ↦ by simp [method1PacketEvent2, halpha]

/-! ### Method 2: Joint decoding at HT treating interference as noise -/

/-- Method 2 joint packet-decoding event at cache `C₁` treating HT interference as noise. -/
@[expose] def method2Cache1Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | 2 * params.rate1 ≤ Real.log (1 + params.power * net.g1LT ω) +
    Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω /
      (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω))}

/-- Method 2 joint packet-decoding event at cache `C₂` treating HT interference as noise. -/
@[expose] def method2Cache2Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | 2 * params.rate2 ≤ Real.log (1 + params.power * net.g2LT ω) +
    Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω /
      (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω))}

/-- Probability `γ̄₁` that cache `C₁` decodes `X` in Method 2. -/
@[expose] def barGamma1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method2Cache1Event params alloc net)

/-- Nonnegativity of `barGamma1`. -/
theorem barGamma1_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ barGamma1 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method2Cache1Event params alloc net)

/-- Upper bound `barGamma1 ≤ 1`. -/
theorem barGamma1_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : barGamma1 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method2Cache1Event params alloc net)

/-- Probability `γ̄₂` that cache `C₂` decodes `X̃` in Method 2. -/
@[expose] def barGamma2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method2Cache2Event params alloc net)

/-- Nonnegativity of `barGamma2`. -/
theorem barGamma2_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ barGamma2 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method2Cache2Event params alloc net)

/-- Upper bound `barGamma2 ≤ 1`. -/
theorem barGamma2_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : barGamma2 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method2Cache2Event params alloc net)

/-- Exact joint successful transmission probability under Method 2. -/
@[expose] def method2JointStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  jointStpProb net.prob (method2Cache1Event params alloc net) (method2Cache2Event params alloc net)

/-- Nonnegativity of `method2JointStp`. -/
theorem method2JointStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method2JointStp params alloc net :=
  jointStpProb_nonneg net.prob
    (method2Cache1Event params alloc net) (method2Cache2Event params alloc net)

/-- Upper bound `method2JointStp ≤ 1`. -/
theorem method2JointStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method2JointStp params alloc net ≤ 1 :=
  jointStpProb_le_one net.prob
    (method2Cache1Event params alloc net) (method2Cache2Event params alloc net)

/-- Average per-node STP `(γ̄₁ + γ̄₂) / 2` under Method 2. -/
@[expose] def method2AvgStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  avgPerNodeStpProb net.prob
    (method2Cache1Event params alloc net) (method2Cache2Event params alloc net)

/-- Nonnegativity of `method2AvgStp`. -/
theorem method2AvgStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method2AvgStp params alloc net :=
  avgPerNodeStpProb_nonneg net.prob
    (method2Cache1Event params alloc net) (method2Cache2Event params alloc net)

/-- Upper bound `method2AvgStp ≤ 1`. -/
theorem method2AvgStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method2AvgStp params alloc net ≤ 1 :=
  avgPerNodeStpProb_le_one net.prob
    (method2Cache1Event params alloc net) (method2Cache2Event params alloc net)

/-- Factorization of `method2JointStp` across the independent link-1 and link-2 channels. -/
theorem method2JointStp_eq_mul (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) :
    method2JointStp params alloc net = barGamma1 params alloc net * barGamma2 params alloc net :=
  net.probReal_inter_cache1_cache2 _ _
    (measurableSet_log_add_sinr (alloc.alpha ^ 2 * params.power)
      ((1 - alloc.alpha ^ 2) * params.power) params.power (2 * params.rate1))
    (measurableSet_log_add_sinr ((1 - alloc.alpha ^ 2) * params.power)
      (alloc.alpha ^ 2 * params.power) params.power (2 * params.rate2))

/-- Expansion of `method2AvgStp` as `(γ̄₁ + γ̄₂) / 2`. -/
theorem method2AvgStp_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method2AvgStp params alloc net =
      (barGamma1 params alloc net + barGamma2 params alloc net) / 2 := rfl

/-- Rate-split invariance of `γ̄₁`: `barGamma1` depends only on `α`. -/
theorem barGamma1_eq_of_alpha_eq (params : CodedCachingParams)
    {alloc₁ alloc₂ : ResourceAllocation} (h : alloc₁.alpha = alloc₂.alpha)
    (net : RayleighFadingNetwork params Ω) :
    barGamma1 params alloc₁ net = barGamma1 params alloc₂ net :=
  show net.prob.real (method2Cache1Event params alloc₁ net) =
      net.prob.real (method2Cache1Event params alloc₂ net) from by
    simp [method2Cache1Event, h]

/-- Rate-split invariance of `γ̄₂`: `barGamma2` depends only on `α`. -/
theorem barGamma2_eq_of_alpha_eq (params : CodedCachingParams)
    {alloc₁ alloc₂ : ResourceAllocation} (h : alloc₁.alpha = alloc₂.alpha)
    (net : RayleighFadingNetwork params Ω) :
    barGamma2 params alloc₁ net = barGamma2 params alloc₂ net :=
  show net.prob.real (method2Cache2Event params alloc₁ net) =
      net.prob.real (method2Cache2Event params alloc₂ net) from by
    simp [method2Cache2Event, h]

/-- Rate-split invariance of `method2JointStp`. -/
theorem method2JointStp_eq_of_alpha_eq (params : CodedCachingParams)
    {alloc₁ alloc₂ : ResourceAllocation} (h : alloc₁.alpha = alloc₂.alpha)
    (net : RayleighFadingNetwork params Ω) :
    method2JointStp params alloc₁ net = method2JointStp params alloc₂ net :=
  show jointStpProb net.prob
        (method2Cache1Event params alloc₁ net) (method2Cache2Event params alloc₁ net) =
      jointStpProb net.prob
        (method2Cache1Event params alloc₂ net) (method2Cache2Event params alloc₂ net) from by
    simp [method2Cache1Event, method2Cache2Event, h]

/-- Rate-split invariance of `method2AvgStp`. -/
theorem method2AvgStp_eq_of_alpha_eq (params : CodedCachingParams)
    {alloc₁ alloc₂ : ResourceAllocation} (h : alloc₁.alpha = alloc₂.alpha)
    (net : RayleighFadingNetwork params Ω) :
    method2AvgStp params alloc₁ net = method2AvgStp params alloc₂ net :=
  show avgPerNodeStpProb net.prob
        (method2Cache1Event params alloc₁ net) (method2Cache2Event params alloc₁ net) =
      avgPerNodeStpProb net.prob
        (method2Cache1Event params alloc₂ net) (method2Cache2Event params alloc₂ net) from by
    simp [method2Cache1Event, method2Cache2Event, h]

/-- Jensen upper bound on `γ̄₁` when `0 < α < 1`. -/
theorem barGamma1_le_jensen (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    let t1 : ℝ := 2 * (Real.exp params.rate1 - 1)
    barGamma1 params alloc net ≤
      Real.exp (-(params.lambda1 * t1 / params.power)) +
        ∫ y in max 0 ((t1 - alloc.alpha ^ 2 / (1 - alloc.alpha ^ 2)) / params.power)..
            (t1 / params.power),
          params.lambda1 * Real.exp (-(params.lambda1 * (y + (t1 - params.power * y) /
            (alloc.alpha ^ 2 * params.power -
              (1 - alloc.alpha ^ 2) * params.power * (t1 - params.power * y))))) :=
  probReal_two_mul_le_log_add_sinr_le params.lambda1_pos params.power_pos
    (sq_pos_of_pos halpha0) (sub_pos.mpr (by nlinarith)) params.rate1_nonneg
    net.indepFun_g1 net.law_g1LT net.law_g1HT net.ae_pos_g1LT net.ae_pos_g1HT

/-- Jensen upper bound on `γ̄₂` when `0 < α < 1`. -/
theorem barGamma2_le_jensen (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    let t2 : ℝ := 2 * (Real.exp params.rate2 - 1)
    barGamma2 params alloc net ≤
      Real.exp (-(params.lambda2 * t2 / params.power)) +
        ∫ y in max 0 ((t2 - (1 - alloc.alpha ^ 2) / alloc.alpha ^ 2) / params.power)..
            (t2 / params.power),
          params.lambda2 * Real.exp (-(params.lambda2 * (y + (t2 - params.power * y) /
            ((1 - alloc.alpha ^ 2) * params.power -
              alloc.alpha ^ 2 * params.power * (t2 - params.power * y))))) :=
  probReal_two_mul_le_log_add_sinr_le params.lambda2_pos params.power_pos
    (sub_pos.mpr (by nlinarith)) (sq_pos_of_pos halpha0) params.rate2_nonneg
    net.indepFun_g2 net.law_g2LT net.law_g2HT net.ae_pos_g2LT net.ae_pos_g2HT

/-! ### Method 3: Separate sub-packet decoding using MRC and SIC -/

/-- Method 3 low-traffic sub-packet decoding event for `X₁` at cache `C₁`. -/
@[expose] def method3LtEvent1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r11 ≤ Real.log (1 + params.power * net.g1LT ω)}

/-- Method 3 high-traffic post-SIC sub-packet decoding event for `X₂` at cache `C₁`. -/
@[expose] def method3HtEvent1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω)}

/-- Method 3 high-traffic post-SIC sub-packet decoding event for `X̃₁` at cache `C₂`. -/
@[expose] def method3HtEvent2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω)}

/-- Method 3 low-traffic sub-packet decoding event for `X̃₂` at cache `C₂`. -/
@[expose] def method3LtEvent2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r22 ≤ Real.log (1 + params.power * net.g2LT ω)}

/-- Probability `γ̆₁₁` that cache `C₁` decodes `X₁` during the LT phase in Method 3. -/
@[expose] def breveGamma11 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method3LtEvent1 params alloc net)

/-- Nonnegativity of `breveGamma11`. -/
theorem breveGamma11_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ breveGamma11 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method3LtEvent1 params alloc net)

/-- Upper bound `breveGamma11 ≤ 1`. -/
theorem breveGamma11_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : breveGamma11 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method3LtEvent1 params alloc net)

/-- Probability `γ̆₁₂` that cache `C₁` decodes `X₂` during the HT phase in Method 3. -/
@[expose] def breveGamma12 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method3HtEvent1 params alloc net)

/-- Nonnegativity of `breveGamma12`. -/
theorem breveGamma12_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ breveGamma12 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method3HtEvent1 params alloc net)

/-- Upper bound `breveGamma12 ≤ 1`. -/
theorem breveGamma12_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : breveGamma12 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method3HtEvent1 params alloc net)

/-- Probability `γ̆₂₁` that cache `C₂` decodes `X̃₁` during the HT phase in Method 3. -/
@[expose] def breveGamma21 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method3HtEvent2 params alloc net)

/-- Nonnegativity of `breveGamma21`. -/
theorem breveGamma21_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ breveGamma21 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method3HtEvent2 params alloc net)

/-- Upper bound `breveGamma21 ≤ 1`. -/
theorem breveGamma21_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : breveGamma21 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method3HtEvent2 params alloc net)

/-- Probability `γ̆₂₂` that cache `C₂` decodes `X̃₂` during the LT phase in Method 3. -/
@[expose] def breveGamma22 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method3LtEvent2 params alloc net)

/-- Nonnegativity of `breveGamma22`. -/
theorem breveGamma22_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ breveGamma22 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method3LtEvent2 params alloc net)

/-- Upper bound `breveGamma22 ≤ 1`. -/
theorem breveGamma22_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : breveGamma22 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method3LtEvent2 params alloc net)

/-- Method 3 overall decoding success event at cache `C₁`. -/
@[expose] def method3Cache1Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  method1MrcEvent1 params alloc net ∩
    (method3LtEvent1 params alloc net ∩ method3HtEvent1 params alloc net)

/-- Method 3 overall decoding success event at cache `C₂`. -/
@[expose] def method3Cache2Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  method1MrcEvent2 params alloc net ∩
    (method3HtEvent2 params alloc net ∩ method3LtEvent2 params alloc net)

/-- Exact joint successful transmission probability under Method 3. -/
@[expose] def method3JointStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  jointStpProb net.prob (method3Cache1Event params alloc net) (method3Cache2Event params alloc net)

/-- Nonnegativity of `method3JointStp`. -/
theorem method3JointStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method3JointStp params alloc net :=
  jointStpProb_nonneg net.prob
    (method3Cache1Event params alloc net) (method3Cache2Event params alloc net)

/-- Upper bound `method3JointStp ≤ 1`. -/
theorem method3JointStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method3JointStp params alloc net ≤ 1 :=
  jointStpProb_le_one net.prob
    (method3Cache1Event params alloc net) (method3Cache2Event params alloc net)

/-- Product approximation `(η₁ γ̆₁₁ γ̆₁₂) (η₂ γ̆₂₁ γ̆₂₂)` under Method 3. -/
@[expose] def method3ProductStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  (eta1 params alloc net * breveGamma11 params alloc net * breveGamma12 params alloc net) *
    (eta2 params alloc net * breveGamma21 params alloc net * breveGamma22 params alloc net)

/-- Nonnegativity of `method3ProductStp`. -/
theorem method3ProductStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method3ProductStp params alloc net :=
  mul_nonneg (mul_nonneg (mul_nonneg (eta1_nonneg params alloc net)
      (breveGamma11_nonneg params alloc net)) (breveGamma12_nonneg params alloc net))
    (mul_nonneg (mul_nonneg (eta2_nonneg params alloc net) (breveGamma21_nonneg params alloc net))
      (breveGamma22_nonneg params alloc net))

/-- Upper bound `method3ProductStp ≤ 1`. -/
theorem method3ProductStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method3ProductStp params alloc net ≤ 1 :=
  prod3_le_one (eta1_nonneg params alloc net) (eta1_le_one params alloc net)
    (breveGamma11_nonneg params alloc net) (breveGamma11_le_one params alloc net)
    (breveGamma12_nonneg params alloc net) (breveGamma12_le_one params alloc net)
    (eta2_nonneg params alloc net) (eta2_le_one params alloc net)
    (breveGamma21_nonneg params alloc net) (breveGamma21_le_one params alloc net)
    (breveGamma22_le_one params alloc net)

/-- Average product STP `(η₁ γ̆₁₁ γ̆₁₂ + η₂ γ̆₂₁ γ̆₂₂) / 2` under Method 3. -/
@[expose] def method3AvgProductStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  (eta1 params alloc net * breveGamma11 params alloc net * breveGamma12 params alloc net +
    eta2 params alloc net * breveGamma21 params alloc net * breveGamma22 params alloc net) / 2

/-- Nonnegativity of `method3AvgProductStp`. -/
theorem method3AvgProductStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method3AvgProductStp params alloc net :=
  div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (eta1_nonneg params alloc net)
      (breveGamma11_nonneg params alloc net)) (breveGamma12_nonneg params alloc net))
    (mul_nonneg (mul_nonneg (eta2_nonneg params alloc net) (breveGamma21_nonneg params alloc net))
      (breveGamma22_nonneg params alloc net))) zero_le_two

/-- Upper bound `method3AvgProductStp ≤ 1`. -/
theorem method3AvgProductStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method3AvgProductStp params alloc net ≤ 1 :=
  avg3_le_one (eta1_nonneg params alloc net) (eta1_le_one params alloc net)
    (breveGamma11_nonneg params alloc net) (breveGamma11_le_one params alloc net)
    (breveGamma12_le_one params alloc net)
    (eta2_nonneg params alloc net) (eta2_le_one params alloc net)
    (breveGamma21_nonneg params alloc net) (breveGamma21_le_one params alloc net)
    (breveGamma22_le_one params alloc net)

/-- Closed-form Rayleigh tail formula for `γ̆₁₁`. -/
theorem breveGamma11_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : breveGamma11 params alloc net =
      Real.exp (-(params.lambda1 * (Real.exp alloc.r11 - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure params.lambda1_pos params.power_pos
    alloc.r11_nonneg net.law_g1LT

/-- Closed-form Rayleigh tail formula for `γ̆₁₂` when `0 < α`. -/
theorem breveGamma12_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : 0 < alloc.alpha) (net : RayleighFadingNetwork params Ω) :
    breveGamma12 params alloc net =
      Real.exp (-(params.lambda1 * (Real.exp alloc.r12 - 1) /
        (alloc.alpha ^ 2 * params.power))) :=
  probReal_le_log_one_add_mul_expMeasure params.lambda1_pos
    (mul_pos (sq_pos_of_pos halpha) params.power_pos) alloc.r12_nonneg net.law_g1HT

/-- Boundary formula for `γ̆₁₂` at `α = 0`. -/
theorem breveGamma12_alpha_zero (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 0) (net : RayleighFadingNetwork params Ω) :
    breveGamma12 params alloc net = if alloc.r12 = 0 then 1 else 0 :=
  show net.prob.real (method3HtEvent1 params alloc net) = if alloc.r12 = 0 then 1 else 0 from
    probReal_le_log_one_add_zero' net.prob alloc.r12_nonneg fun ω ↦ by
      simp [method3HtEvent1, halpha]

/-- Closed-form Rayleigh tail formula for `γ̆₂₁` when `α < 1`. -/
theorem breveGamma21_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    breveGamma21 params alloc net =
      Real.exp (-(params.lambda2 * (Real.exp alloc.r21 - 1) /
        ((1 - alloc.alpha ^ 2) * params.power))) :=
  probReal_le_log_one_add_mul_expMeasure params.lambda2_pos
    (mul_pos (sub_pos.mpr (by nlinarith [alloc.alpha_nonneg])) params.power_pos)
    alloc.r21_nonneg net.law_g2HT

/-- Boundary formula for `γ̆₂₁` at `α = 1`. -/
theorem breveGamma21_alpha_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 1) (net : RayleighFadingNetwork params Ω) :
    breveGamma21 params alloc net = if alloc.r21 = 0 then 1 else 0 :=
  show net.prob.real (method3HtEvent2 params alloc net) = if alloc.r21 = 0 then 1 else 0 from
    probReal_le_log_one_add_zero' net.prob alloc.r21_nonneg fun ω ↦ by
      simp [method3HtEvent2, halpha]

/-- Closed-form Rayleigh tail formula for `γ̆₂₂`. -/
theorem breveGamma22_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : breveGamma22 params alloc net =
      Real.exp (-(params.lambda2 * (Real.exp alloc.r22 - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure params.lambda2_pos params.power_pos
    alloc.r22_nonneg net.law_g2LT

/-- Factorization of `method3JointStp` across the independent link-1 and link-2 channels. -/
theorem method3JointStp_eq_mul (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method3JointStp params alloc net =
      net.prob.real (method3Cache1Event params alloc net) *
        net.prob.real (method3Cache2Event params alloc net) :=
  net.probReal_inter_cache1_cache2 _ _
    ((measurableSet_sinr_add_linear ((1 - alloc.alpha ^ 2) * params.power)
        (alloc.alpha ^ 2 * params.power) params.power alloc.r21).inter
      ((measurableSet_log_one_add_mul_fst params.power alloc.r11).inter
        (measurableSet_log_one_add_mul_snd (alloc.alpha ^ 2 * params.power) alloc.r12)))
    ((measurableSet_sinr_add_linear (alloc.alpha ^ 2 * params.power)
        ((1 - alloc.alpha ^ 2) * params.power) params.power alloc.r12).inter
      ((measurableSet_log_one_add_mul_snd ((1 - alloc.alpha ^ 2) * params.power) alloc.r21).inter
        (measurableSet_log_one_add_mul_fst params.power alloc.r22)))

/-- Three-event positive-association lower bound `method3ProductStp ≤ method3JointStp`. -/
theorem method3ProductStp_le_method3JointStp (params : CodedCachingParams)
    (alloc : ResourceAllocation) (net : RayleighFadingNetwork params Ω) :
    method3ProductStp params alloc net ≤ method3JointStp params alloc net := by
  have hc1 := probReal_mrc_mul_two_le_inter (r_mrc := alloc.r21) (r_lt := alloc.r11)
    (r_ht := alloc.r12) net.indepFun_g1 net.measurable_g1LT net.measurable_g1HT
    net.ae_pos_g1LT net.ae_pos_g1HT alloc.one_sub_alpha_sq_nonneg alloc.alpha_sq_nonneg
    params.power_pos.le
  have hc2 := probReal_mrc_mul_two_le_inter (r_mrc := alloc.r12) (r_lt := alloc.r22)
    (r_ht := alloc.r21) net.indepFun_g2 net.measurable_g2LT net.measurable_g2HT
    net.ae_pos_g2LT net.ae_pos_g2HT alloc.alpha_sq_nonneg alloc.one_sub_alpha_sq_nonneg
    params.power_pos.le
  rw [Set.inter_comm {ω | alloc.r22 ≤ Real.log (1 + params.power * net.g2LT ω)}] at hc2
  rw [method3ProductStp,
    show eta2 params alloc net * breveGamma21 params alloc net * breveGamma22 params alloc net =
      eta2 params alloc net * breveGamma22 params alloc net * breveGamma21 params alloc net by ring,
    method3JointStp_eq_mul]
  exact mul_le_mul hc1 hc2 (mul_nonneg (mul_nonneg (eta2_nonneg params alloc net)
    (breveGamma22_nonneg params alloc net)) (breveGamma21_nonneg params alloc net))
    measureReal_nonneg

/-! ### Method 4: Separate sub-packet decoding treating interference as noise -/

/-- Method 4 high-traffic sub-packet decoding event for `X₂` at cache `C₁` treating `X̃₁` as
noise. -/
@[expose] def method4HtEvent1 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r12 ≤ Real.log (1 + alloc.alpha ^ 2 * params.power * net.g1HT ω /
    (1 + (1 - alloc.alpha ^ 2) * params.power * net.g1HT ω))}

/-- Method 4 high-traffic sub-packet decoding event for `X̃₁` at cache `C₂` treating `X₂` as
noise. -/
@[expose] def method4HtEvent2 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  {ω | alloc.r21 ≤ Real.log (1 + (1 - alloc.alpha ^ 2) * params.power * net.g2HT ω /
    (1 + alloc.alpha ^ 2 * params.power * net.g2HT ω))}

/-- Probability `γ̂₁₂` that cache `C₁` decodes `X₂` during the HT phase in Method 4. -/
@[expose] def hatGamma12 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method4HtEvent1 params alloc net)

/-- Nonnegativity of `hatGamma12`. -/
theorem hatGamma12_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ hatGamma12 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method4HtEvent1 params alloc net)

/-- Upper bound `hatGamma12 ≤ 1`. -/
theorem hatGamma12_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : hatGamma12 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method4HtEvent1 params alloc net)

/-- Probability `γ̂₂₁` that cache `C₂` decodes `X̃₁` during the HT phase in Method 4. -/
@[expose] def hatGamma21 (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  net.prob.real (method4HtEvent2 params alloc net)

/-- Nonnegativity of `hatGamma21`. -/
theorem hatGamma21_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ hatGamma21 params alloc net :=
  measureReal_nonneg (μ := net.prob) (s := method4HtEvent2 params alloc net)

/-- Upper bound `hatGamma21 ≤ 1`. -/
theorem hatGamma21_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : hatGamma21 params alloc net ≤ 1 :=
  probReal_le_one' net.prob (method4HtEvent2 params alloc net)

/-- Method 4 overall decoding success event at cache `C₁`. -/
@[expose] def method4Cache1Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  method3LtEvent1 params alloc net ∩ method4HtEvent1 params alloc net

/-- Method 4 overall decoding success event at cache `C₂`. -/
@[expose] def method4Cache2Event (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : Set Ω :=
  method4HtEvent2 params alloc net ∩ method3LtEvent2 params alloc net

/-- Exact joint successful transmission probability under Method 4. -/
@[expose] def method4JointStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  jointStpProb net.prob (method4Cache1Event params alloc net) (method4Cache2Event params alloc net)

/-- Nonnegativity of `method4JointStp`. -/
theorem method4JointStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method4JointStp params alloc net :=
  jointStpProb_nonneg net.prob
    (method4Cache1Event params alloc net) (method4Cache2Event params alloc net)

/-- Upper bound `method4JointStp ≤ 1`. -/
theorem method4JointStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method4JointStp params alloc net ≤ 1 :=
  jointStpProb_le_one net.prob
    (method4Cache1Event params alloc net) (method4Cache2Event params alloc net)

/-- Average per-node STP `(γ̆₁₁ γ̂₁₂ + γ̂₂₁ γ̆₂₂) / 2` under Method 4. -/
@[expose] def method4AvgStp (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : ℝ :=
  avgPerNodeStpProb net.prob
    (method4Cache1Event params alloc net) (method4Cache2Event params alloc net)

/-- Nonnegativity of `method4AvgStp`. -/
theorem method4AvgStp_nonneg (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : 0 ≤ method4AvgStp params alloc net :=
  avgPerNodeStpProb_nonneg net.prob
    (method4Cache1Event params alloc net) (method4Cache2Event params alloc net)

/-- Upper bound `method4AvgStp ≤ 1`. -/
theorem method4AvgStp_le_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method4AvgStp params alloc net ≤ 1 :=
  avgPerNodeStpProb_le_one net.prob
    (method4Cache1Event params alloc net) (method4Cache2Event params alloc net)

/-- Piecewise closed form for `γ̂₁₂` when `0 < α < 1`. -/
theorem hatGamma12_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    hatGamma12 params alloc net =
      if -Real.log (1 - alloc.alpha ^ 2) ≤ alloc.r12 then 0
      else Real.exp (-(params.lambda1 * (Real.exp alloc.r12 - 1) /
        (alloc.alpha ^ 2 * params.power -
          (1 - alloc.alpha ^ 2) * params.power * (Real.exp alloc.r12 - 1)))) :=
  probReal_sinr_ht_eq params.lambda1_pos params.power_pos (sq_pos_of_pos halpha0)
    (sub_pos.mpr (by nlinarith)) (by ring) alloc.r12_nonneg net.law_g1HT

/-- Boundary formula for `γ̂₁₂` at `α = 0`. -/
theorem hatGamma12_alpha_zero (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 0) (net : RayleighFadingNetwork params Ω) :
    hatGamma12 params alloc net = if alloc.r12 = 0 then 1 else 0 :=
  show net.prob.real (method4HtEvent1 params alloc net) = if alloc.r12 = 0 then 1 else 0 from
    probReal_le_log_one_add_zero' net.prob alloc.r12_nonneg fun ω ↦ by
      simp [method4HtEvent1, halpha]

/-- Boundary formula for `γ̂₁₂` at `α = 1`. -/
theorem hatGamma12_alpha_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 1) (net : RayleighFadingNetwork params Ω) :
    hatGamma12 params alloc net =
      Real.exp (-(params.lambda1 * (Real.exp alloc.r12 - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure' params.lambda1_pos params.power_pos
    alloc.r12_nonneg net.law_g1HT fun ω ↦ by simp [method4HtEvent1, halpha]

/-- Piecewise closed form for `γ̂₂₁` when `0 < α < 1`. -/
theorem hatGamma21_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha0 : 0 < alloc.alpha) (halpha1 : alloc.alpha < 1) (net : RayleighFadingNetwork params Ω) :
    hatGamma21 params alloc net =
      if -2 * Real.log alloc.alpha ≤ alloc.r21 then 0
      else Real.exp (-(params.lambda2 * (Real.exp alloc.r21 - 1) /
        ((1 - alloc.alpha ^ 2) * params.power -
          alloc.alpha ^ 2 * params.power * (Real.exp alloc.r21 - 1)))) := by
  have h := probReal_sinr_ht_eq params.lambda2_pos params.power_pos
    (a := 1 - alloc.alpha ^ 2) (b := alloc.alpha ^ 2) (sub_pos.mpr (by nlinarith))
    (sq_pos_of_pos halpha0) (by ring) alloc.r21_nonneg net.law_g2HT
  have hlog : -Real.log (alloc.alpha ^ 2) = -2 * Real.log alloc.alpha := by
    rw [Real.log_pow]; ring
  rwa [hlog] at h

/-- Boundary formula for `γ̂₂₁` at `α = 0`. -/
theorem hatGamma21_alpha_zero (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 0) (net : RayleighFadingNetwork params Ω) :
    hatGamma21 params alloc net =
      Real.exp (-(params.lambda2 * (Real.exp alloc.r21 - 1) / params.power)) :=
  probReal_le_log_one_add_mul_expMeasure' params.lambda2_pos params.power_pos
    alloc.r21_nonneg net.law_g2HT fun ω ↦ by simp [method4HtEvent2, halpha]

/-- Boundary formula for `γ̂₂₁` at `α = 1`. -/
theorem hatGamma21_alpha_one (params : CodedCachingParams) (alloc : ResourceAllocation)
    (halpha : alloc.alpha = 1) (net : RayleighFadingNetwork params Ω) :
    hatGamma21 params alloc net = if alloc.r21 = 0 then 1 else 0 :=
  show net.prob.real (method4HtEvent2 params alloc net) = if alloc.r21 = 0 then 1 else 0 from
    probReal_le_log_one_add_zero' net.prob alloc.r21_nonneg fun ω ↦ by
      simp [method4HtEvent2, halpha]

/-- Factorization of cache-1 decoding probability `Pr(C₁ succeeds) = γ̆₁₁ γ̂₁₂` in Method 4. -/
theorem method4Cache1Prob_eq_mul (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : net.prob.real (method4Cache1Event params alloc net) =
      breveGamma11 params alloc net * hatGamma12 params alloc net :=
  probReal_inter_fst_sinr_eq_mul net.prob net.indepFun_g1
    params.power (alloc.alpha ^ 2) (1 - alloc.alpha ^ 2) alloc.r11 alloc.r12

/-- Factorization of cache-2 decoding probability `Pr(C₂ succeeds) = γ̂₂₁ γ̆₂₂` in Method 4. -/
theorem method4Cache2Prob_eq_mul (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : net.prob.real (method4Cache2Event params alloc net) =
      hatGamma21 params alloc net * breveGamma22 params alloc net := by
  rw [method4Cache2Event, Set.inter_comm, method3LtEvent2, method4HtEvent2,
    probReal_inter_fst_sinr_eq_mul net.prob net.indepFun_g2
      params.power (1 - alloc.alpha ^ 2) (alloc.alpha ^ 2) alloc.r22 alloc.r21, mul_comm]
  rfl

/-- Factorization of `method4JointStp` into the four sub-packet probabilities. -/
theorem method4JointStp_eq_mul (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method4JointStp params alloc net =
      (breveGamma11 params alloc net * hatGamma12 params alloc net) *
        (hatGamma21 params alloc net * breveGamma22 params alloc net) := by
  have hinter : method4JointStp params alloc net =
      net.prob.real (method4Cache1Event params alloc net) *
        net.prob.real (method4Cache2Event params alloc net) :=
    net.probReal_inter_cache1_cache2 _ _
      ((measurableSet_log_one_add_mul_fst _ _).inter (measurableSet_sinr_snd _ _ _))
      ((measurableSet_sinr_snd _ _ _).inter (measurableSet_log_one_add_mul_fst _ _))
  rw [hinter, method4Cache1Prob_eq_mul, method4Cache2Prob_eq_mul]

/-- Expansion of `method4AvgStp` as `(γ̆₁₁ γ̂₁₂ + γ̂₂₁ γ̆₂₂) / 2`. -/
theorem method4AvgStp_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (net : RayleighFadingNetwork params Ω) : method4AvgStp params alloc net =
      (breveGamma11 params alloc net * hatGamma12 params alloc net +
        hatGamma21 params alloc net * breveGamma22 params alloc net) / 2 := by
  rw [method4AvgStp, avgPerNodeStpProb,
    method4Cache1Prob_eq_mul params alloc net, method4Cache2Prob_eq_mul params alloc net]

end

end Papers.arxiv_2103_07234

end
