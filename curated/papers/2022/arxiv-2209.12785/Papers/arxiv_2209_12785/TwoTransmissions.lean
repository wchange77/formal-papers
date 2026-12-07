module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Guanghua Yang,
   Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis, "Outage Performance of Cross-Packet
   HARQ", arXiv:2209.12785 (v1), https://arxiv.org/abs/2209.12785. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Generalized
public import Papers.arxiv_2209_12785.SystemModel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exact and Asymptotic Outage Analysis of Two-Round Cross-Packet HARQ

This module formalizes the exact and high-SNR asymptotic outage probability analysis and diversity
order for two-round cross-packet hybrid automatic repeat request (XP-HARQ, `K = 2`) over
independent Rayleigh block-fading channels under standard Lean axioms.

## Main declarations

- `snrThresholdTwo`, `unitStep`: conditional SNR threshold and Heaviside unit step function.
- `phiAsymp`, `outageProbTwoAsymp`: high-SNR asymptotic auxiliary integral and two-round outage
  probability expressions.
- `outageProb_two_eq_integral_cond`, `outageProb_two_eq_phiIntegral`: conditional expectation
  representation and integral reduction of the two-round XP-HARQ outage probability.
- `phiIntegral_eq_mellin`, `phiIntegral_eq_foxH`, `outageProb_two_eq_foxH`: Mellin–Barnes and
  generalized upper incomplete Fox's $H$-function representations of the exact two-round outage
  probability.
- `phiIntegral_isLittleO`, `outageProb_two_isLittleO_intermediate`, `outageProb_two_isLittleO`:
  high-SNR asymptotic expansions of the auxiliary integral and two-round outage probability.
- `two_rpow_mul_log_sub_pos`: strict positivity of the leading high-SNR outage coefficient.
- `hasDiversityOrder_outageProb_two`, `diversityOrder_outageProb_two`,
  `diversityOrder_outageProb_two_canonical`: proof that two-round XP-HARQ achieves full diversity
  order `2` and instantiation on the canonical two-round Rayleigh product space.

## Source correspondence

Formalizes Section III-A and Appendix A of `arXiv:2209.12785v1` (`shi_WCL2022_0705.tex`):
conditional outage expectation `\eqref{eqn:outage_expk}`, integral reduction
`\eqref{eqn:outagek2_exp_expt}`, Mellin–Barnes integral `\eqref{exp3}`, Fox's $H$-function
representations `\eqref{eqn:varphi_ana_res}`, Theorem 1 (`\label{THEOREM I}`,
`\eqref{eqn:varphi_asy_fin}`), high-SNR outage approximation `\eqref{eqn:pout_asy_k2}`, and
diversity order `\eqref{div_ord}` (`d_2 = 2`).
-/

namespace Papers.arxiv_2209_12785

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

section Definitions

/-- Conditional first-round SNR outage threshold
`min (2 ^ R₁ - 1) (2 ^ (R₁ + R₂) / (1 + γ₂) - 1)` given second-round SNR `γ₂`. -/
noncomputable def snrThresholdTwo (R₁ R₂ γ₂ : ℝ) : ℝ :=
  min (2 ^ R₁ - 1) (2 ^ (R₁ + R₂) / (1 + γ₂) - 1)

/-- Unfolding lemma for `snrThresholdTwo`. -/
theorem snrThresholdTwo_def (R₁ R₂ γ₂ : ℝ) :
    snrThresholdTwo R₁ R₂ γ₂ = min (2 ^ R₁ - 1) (2 ^ (R₁ + R₂) / (1 + γ₂) - 1) := rfl

/-- Heaviside unit step function `u(x) = 1` for `x ≥ 0` and `0` for `x < 0`. -/
noncomputable def unitStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Unfolding lemma for `unitStep`. -/
theorem unitStep_def (x : ℝ) : unitStep x = if 0 ≤ x then 1 else 0 := rfl

@[simp]
theorem unitStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : unitStep x = 1 :=
  ite_eq_left hx

@[simp]
theorem unitStep_of_neg {x : ℝ} (hx : x < 0) : unitStep x = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- High-SNR asymptotic approximation of `phiIntegral P₁ P₂ σsq R₁ R₂`. -/
noncomputable def phiAsymp (P₁ P₂ σsq R₁ R₂ : ℝ) : ℝ :=
  Real.exp (σsq / P₁) *
    (Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
      Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1))) -
    Real.exp (σsq / P₁ + σsq / P₂) * (σsq ^ 2 / (P₁ * P₂)) * 2 ^ (R₁ + R₂) * R₁ * Real.log 2

/-- Unfolding lemma for `phiAsymp`. -/
theorem phiAsymp_def (P₁ P₂ σsq R₁ R₂ : ℝ) :
    phiAsymp P₁ P₂ σsq R₁ R₂ =
      Real.exp (σsq / P₁) *
        (Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
          Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1))) -
        Real.exp (σsq / P₁ + σsq / P₂) * (σsq ^ 2 / (P₁ * P₂)) *
          2 ^ (R₁ + R₂) * R₁ * Real.log 2 := rfl

/-- High-SNR asymptotic approximation of the two-round XP-HARQ outage probability. -/
noncomputable def outageProbTwoAsymp (P₁ P₂ σsq R₁ R₂ : ℝ) : ℝ :=
  ((2 ^ (R₁ + R₂) * R₁ * Real.log 2 - (2 ^ R₁ - 1)) * σsq ^ 2) / (P₁ * P₂)

/-- Unfolding lemma for `outageProbTwoAsymp`. -/
theorem outageProbTwoAsymp_def (P₁ P₂ σsq R₁ R₂ : ℝ) :
    outageProbTwoAsymp P₁ P₂ σsq R₁ R₂ =
      ((2 ^ (R₁ + R₂) * R₁ * Real.log 2 - (2 ^ R₁ - 1)) * σsq ^ 2) / (P₁ * P₂) := rfl

end Definitions

section ExactAnalysis

private lemma measurable_snrThresholdTwo (R₁ R₂ : ℝ) : Measurable (snrThresholdTwo R₁ R₂) := by
  unfold snrThresholdTwo
  exact measurable_const.min
    ((measurable_const.div (measurable_const.add measurable_id)).sub measurable_const)

private lemma measurable_unitStep : Measurable unitStep :=
  measurable_const.ite measurableSet_Ici measurable_const

private lemma aestronglyMeasurable_condOutage (P₁ σsq R₁ R₂ : ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x₂ : ℝ ↦
      (1 - Real.exp (-(snrThresholdTwo R₁ R₂ x₂ * σsq / P₁))) *
        unitStep (2 ^ (R₁ + R₂) - 1 - x₂)) μ := by
  have hm1 : Measurable (fun x₂ ↦ 1 - Real.exp (-(snrThresholdTwo R₁ R₂ x₂ * σsq / P₁))) :=
    measurable_const.sub (((measurable_snrThresholdTwo R₁ R₂).mul_const σsq).div_const P₁).neg.exp
  have hm2 : Measurable (fun x₂ ↦ unitStep (2 ^ (R₁ + R₂) - 1 - x₂)) :=
    measurable_unitStep.comp (measurable_const.sub measurable_id)
  exact (hm1.mul hm2).aestronglyMeasurable

private lemma hasLaw_integral_comp {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {μ : Measure ℝ} {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X μ ℙ)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g μ) :
    (∫ x, g x ∂μ) = ∫ ω, g (X ω) ∂ℙ := by
  have hg' : AEStronglyMeasurable g (Measure.map X ℙ) := hX.map_eq ▸ hg
  rw [← hX.map_eq, integral_map hX.aemeasurable hg']

private lemma inner_expMeasure_snrThresholdTwo
    {lam₁ R₁ R₂ x₂ : ℝ} (hlam₁ : 0 < lam₁) (hR₁ : 0 ≤ R₁) (hx₂ : 0 < x₂) :
    (∫ x₁ : ℝ, (if x₁ < snrThresholdTwo R₁ R₂ x₂ then (1 : ℝ) else 0)
        ∂(ProbabilityTheory.expMeasure lam₁)) =
      (1 - Real.exp (-(snrThresholdTwo R₁ R₂ x₂ * lam₁))) *
        unitStep (2 ^ (R₁ + R₂) - 1 - x₂) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam₁) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam₁
  set th : ℝ := snrThresholdTwo R₁ R₂ x₂
  have h1x₂ : 0 < 1 + x₂ := by linarith
  rcases lt_or_ge 0 th with hth | hth
  · have hlt_div : 0 < 2 ^ (R₁ + R₂) / (1 + x₂) - 1 :=
      lt_of_lt_of_le hth (min_le_right _ _)
    have hstep : 0 ≤ 2 ^ (R₁ + R₂) - 1 - x₂ := by
      rw [sub_pos, lt_div_iff₀ h1x₂, one_mul] at hlt_div
      linarith
    rw [unitStep_of_nonneg hstep, mul_one]
    have hind_eq : (fun x₁ : ℝ ↦ if x₁ < th then (1 : ℝ) else 0) = (Iio th).indicator 1 := by
      ext x₁
      by_cases hx : x₁ < th <;> simp [hx]
    have hIic : (ProbabilityTheory.expMeasure lam₁).real (Iio th) =
        (ProbabilityTheory.expMeasure lam₁).real (Iic th) := by
      rw [← Iio_union_right,
        measureReal_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _)]
      simp only [measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
    rw [hind_eq, integral_indicator_one measurableSet_Iio, hIic,
      ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hlam₁ th,
      ite_eq_left hth.le, mul_comm lam₁ th]
  · have hae : ∀ᵐ x₁ ∂(ProbabilityTheory.expMeasure lam₁),
        (if x₁ < th then (1 : ℝ) else 0) = 0 := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₁] with x₁ hx₁
      exact ite_eq_right (not_lt.mpr (hth.trans hx₁.le))
    rw [integral_eq_zero_of_ae hae]
    have hR₁_ge : (0 : ℝ) ≤ 2 ^ R₁ - 1 := by
      have hpow : (1 : ℝ) ≤ 2 ^ R₁ := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR₁
      linarith
    rcases eq_or_lt_of_le hth with hth0 | hth_neg
    · simp [hth0]
    · have hlt_div : 2 ^ (R₁ + R₂) / (1 + x₂) - 1 < 0 := by
        by_contra! hle
        exact not_lt.mpr (le_min hR₁_ge hle) hth_neg
      have hneg : 2 ^ (R₁ + R₂) - 1 - x₂ < 0 := by
        rw [sub_neg, div_lt_iff₀ h1x₂, one_mul] at hlt_div
        linarith
      rw [unitStep_of_neg hneg, mul_zero]

/-- Conditional expectation representation of the two-round XP-HARQ outage probability. -/
theorem outageProb_two_eq_integral_cond
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {γ : Fin 2 → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun γ ℙ)
    {P₁ P₂ σsq R₁ R₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σsq) (hR₁ : 0 ≤ R₁)
    (hlaw₁ : ProbabilityTheory.HasLaw (γ 0) (ProbabilityTheory.expMeasure (σsq / P₁)) ℙ)
    (hlaw₂ : ProbabilityTheory.HasLaw (γ 1) (ProbabilityTheory.expMeasure (σsq / P₂)) ℙ) :
    outageProb ℙ ![R₁, R₂] γ =
      ∫ ω, (1 - Real.exp (-(snrThresholdTwo R₁ R₂ (γ 1 ω) * σsq / P₁))) *
        unitStep (2 ^ (R₁ + R₂) - 1 - γ 1 ω) ∂ℙ := by
  have hlam₁ : 0 < σsq / P₁ := div_pos hσ hP₁
  have hlam₂ : 0 < σsq / P₂ := div_pos hσ hP₂
  let μ₁ := ProbabilityTheory.expMeasure (σsq / P₁)
  let μ₂ := ProbabilityTheory.expMeasure (σsq / P₂)
  have _ : IsProbabilityMeasure μ₁ := ProbabilityTheory.isProbabilityMeasure_expMeasure hlam₁
  have _ : IsProbabilityMeasure μ₂ := ProbabilityTheory.isProbabilityMeasure_expMeasure hlam₂
  have hpair : ProbabilityTheory.HasLaw (fun ω ↦ (γ 0 ω, γ 1 ω)) (μ₁.prod μ₂) ℙ :=
    (hind.indepFun (by decide : (0 : Fin 2) ≠ 1)).hasLaw_prod hlaw₁ hlaw₂
  have hae₀ : ∀ᵐ ω ∂ℙ, 0 < γ 0 ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw₁
  have hae₁ : ∀ᵐ ω ∂ℙ, 0 < γ 1 ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw₂
  have hae_ev : outageEvent ![R₁, R₂] γ =ᵐ[ℙ]
      {ω | γ 0 ω < snrThresholdTwo R₁ R₂ (γ 1 ω)} := by
    filter_upwards [hae₀, hae₁] with ω hω₀ hω₁
    simp only [outageEvent_def, Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.val_zero,
      Fin.val_one, zero_add]
    have hγ : ∀ l : Fin 2, -1 < (fun j ↦ γ j ω) l := fun l ↦ by
      fin_cases l <;> simp <;> linarith
    have h1 : accumMI (fun l ↦ γ l ω) 1 < accumRate ![R₁, R₂] 1 ↔
        γ 0 ω < 2 ^ R₁ - 1 := by
      rw [accumMI_lt_accumRate_iff hγ]
      have hprod : (∏ l : Fin 2, if (l : ℕ) < 1 then 1 + γ l ω else 1) = 1 + γ 0 ω := by
        rw [Fin.prod_univ_two]; simp
      have hrate : accumRate ![R₁, R₂] 1 = R₁ := by
        rw [accumRate_def, Fin.sum_univ_two]; simp
      rw [hprod, hrate, lt_sub_iff_add_lt, add_comm (γ 0 ω) 1]
    have h2 : accumMI (fun l ↦ γ l ω) (1 + 1) < accumRate ![R₁, R₂] (1 + 1) ↔
        γ 0 ω < 2 ^ (R₁ + R₂) / (1 + γ 1 ω) - 1 := by
      rw [accumMI_lt_accumRate_iff hγ]
      have hprod : (∏ l : Fin 2, if (l : ℕ) < 1 + 1 then 1 + γ l ω else 1) =
          (1 + γ 0 ω) * (1 + γ 1 ω) := by
        rw [Fin.prod_univ_two]; simp
      have hrate : accumRate ![R₁, R₂] (1 + 1) = R₁ + R₂ := by
        rw [accumRate_def, Fin.sum_univ_two]; simp
      rw [hprod, hrate, lt_sub_iff_add_lt, add_comm (γ 0 ω) 1, lt_div_iff₀ (by linarith)]
    rw [h1, h2, ← lt_min_iff]
    rfl
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < snrThresholdTwo R₁ R₂ p.2}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_fst ((measurable_snrThresholdTwo R₁ R₂).comp measurable_snd)
  have hprob : outageProb ℙ ![R₁, R₂] γ = (μ₁.prod μ₂).real S := by
    rw [outageProb_def, measureReal_congr hae_ev]
    exact hpair.measureReal_eq hS
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 < snrThresholdTwo R₁ R₂ p.2 then 1 else 0
  have hF_eq : F = S.indicator 1 := by
    ext p
    dsimp [F, S]
    rw [Set.indicator_apply]
    simp
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    refine Integrable.of_bound
      ((Measurable.ite hS measurable_const measurable_const).aestronglyMeasurable) 1
      (Eventually.of_forall fun p ↦ ?_)
    dsimp [F]
    split_ifs <;> norm_num
  have hfubini : (μ₁.prod μ₂).real S =
      ∫ x₂ : ℝ, (1 - Real.exp (-(snrThresholdTwo R₁ R₂ x₂ * σsq / P₁))) *
        unitStep (2 ^ (R₁ + R₂) - 1 - x₂) ∂μ₂ := by
    rw [← integral_indicator_one hS, ← hF_eq, integral_prod_symm F hF_int]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (σsq / P₂)] with x₂ hx₂
    simpa [F, mul_div_assoc] using inner_expMeasure_snrThresholdTwo hlam₁ hR₁ hx₂
  rw [hprob, hfubini]
  exact hasLaw_integral_comp hlaw₂ (aestronglyMeasurable_condOutage P₁ σsq R₁ R₂ μ₂)

/-- Integral reduction of the exact two-round XP-HARQ outage probability. -/
theorem outageProb_two_eq_phiIntegral
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {γ : Fin 2 → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun γ ℙ)
    {P₁ P₂ σsq R₁ R₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σsq)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hlaw₁ : ProbabilityTheory.HasLaw (γ 0) (ProbabilityTheory.expMeasure (σsq / P₁)) ℙ)
    (hlaw₂ : ProbabilityTheory.HasLaw (γ 1) (ProbabilityTheory.expMeasure (σsq / P₂)) ℙ) :
    outageProb ℙ ![R₁, R₂] γ =
      (1 - Real.exp (-(σsq / P₁) * (2 ^ R₁ - 1))) *
        (1 - Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1))) +
        Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
        Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1)) -
        phiIntegral P₁ P₂ σsq R₁ R₂ := by
  rw [outageProb_two_eq_integral_cond hind hP₁ hP₂ hσ hR₁ hlaw₁ hlaw₂]
  have hlam₁ : 0 < σsq / P₁ := div_pos hσ hP₁
  have hlam₂ : 0 < σsq / P₂ := div_pos hσ hP₂
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (σsq / P₂)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam₂
  let g : ℝ → ℝ := fun x ↦
    (1 - Real.exp (-(snrThresholdTwo R₁ R₂ x * σsq / P₁))) *
      unitStep (2 ^ (R₁ + R₂) - 1 - x)
  rw [← hasLaw_integral_comp hlaw₂ (aestronglyMeasurable_condOutage P₁ σsq R₁ R₂ _),
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam₂]
  simp only [smul_eq_mul]
  let a : ℝ := 2 ^ R₂ - 1
  let b : ℝ := 2 ^ (R₁ + R₂) - 1
  have ha₀ : 0 ≤ a := by
    have h1 : (1 : ℝ) ≤ 2 ^ R₂ := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR₂
    linarith
  have hab : a ≤ b := by
    have h12 : (2 : ℝ) ^ R₂ ≤ 2 ^ (R₁ + R₂) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    linarith
  let h : ℝ → ℝ := fun x ↦ (σsq / P₂) * Real.exp (-((σsq / P₂) * x)) * g x
  have hpdf_int :
      IntegrableOn (fun x : ℝ ↦ (σsq / P₂) * Real.exp (-((σsq / P₂) * x))) (Ioi 0) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam₂
        (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  have hh_int : IntegrableOn h (Ioi 0) := by
    refine hpdf_int.mono' ?_ ?_
    · have hm : Measurable h :=
        ((measurable_const.mul (measurable_const.mul measurable_id).neg.exp)).mul
          ((measurable_const.sub
            (((measurable_snrThresholdTwo R₁ R₂).mul_const σsq).div_const P₁).neg.exp).mul
            (measurable_unitStep.comp (measurable_const.sub measurable_id)))
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hpdf_pos : 0 ≤ (σsq / P₂) * Real.exp (-((σsq / P₂) * x)) :=
        mul_nonneg hlam₂.le (Real.exp_pos _).le
      have hg_bound : ‖g x‖ ≤ 1 := by
        dsimp [g]
        rcases le_or_gt x b with hxb | hxb
        · have hstep : 0 ≤ 2 ^ (R₁ + R₂) - 1 - x := by dsimp [b] at hxb; linarith
          rw [unitStep_of_nonneg hstep, mul_one]
          have hpow₁ : (1 : ℝ) ≤ 2 ^ R₁ := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR₁
          have hth_nonneg : 0 ≤ snrThresholdTwo R₁ R₂ x := by
            rw [snrThresholdTwo_def, le_min_iff]
            refine ⟨by linarith, ?_⟩
            have h1x : 0 < 1 + x := by linarith
            rw [le_sub_iff_add_le, zero_add, le_div_iff₀ h1x, one_mul]
            dsimp [b] at hxb
            linarith
          have hexp_le : Real.exp (-(snrThresholdTwo R₁ R₂ x * σsq / P₁)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hexp_pos : 0 ≤ Real.exp (-(snrThresholdTwo R₁ R₂ x * σsq / P₁)) :=
            (Real.exp_pos _).le
          rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
          linarith
        · have hstep : 2 ^ (R₁ + R₂) - 1 - x < 0 := by dsimp [b] at hxb; linarith
          rw [unitStep_of_neg hstep, mul_zero, abs_zero]
          exact zero_le_one
      rw [norm_mul, Real.norm_of_nonneg hpdf_pos]
      exact mul_le_of_le_one_right hpdf_pos hg_bound
  have hsplit1 : (∫ x in Ioi 0, h x) = (∫ x in Ioc 0 b, h x) + ∫ x in Ioi b, h x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hh_int.mono_set Ioc_subset_Ioi_self) (hh_int.mono_set (Ioi_subset_Ioi (ha₀.trans hab))),
      Ioc_union_Ioi_eq_Ioi (ha₀.trans hab)]
  have htail : (∫ x in Ioi b, h x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hstep : 2 ^ (R₁ + R₂) - 1 - x < 0 := by linarith [mem_Ioi.mp hx]
    simp [h, g, unitStep_of_neg hstep]
  have hsplit2 : (∫ x in Ioc 0 b, h x) = (∫ x in Ioc 0 a, h x) + ∫ x in Ioc a b, h x := by
    have hunion : Ioc 0 a ∪ Ioc a b = Ioc 0 b := by
      ext x
      simp only [mem_union, mem_Ioc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hab⟩
        · exact ⟨lt_of_le_of_lt ha₀ h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_or_gt x a with hxa | hxa
        · exact Or.inl ⟨h1, hxa⟩
        · exact Or.inr ⟨hxa, h2⟩
    rw [← hunion,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hh_int.mono_set Ioc_subset_Ioi_self)
        (hh_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha₀)))]
  have hpart1 : (∫ x in Ioc 0 a, h x) =
      (1 - Real.exp (-(σsq / P₁) * (2 ^ R₁ - 1))) *
        (1 - Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1))) := by
    have hcongr : Set.EqOn h
        (fun x ↦ (1 - Real.exp (-(σsq / P₁) * (2 ^ R₁ - 1))) *
          ((σsq / P₂) * Real.exp (-((σsq / P₂) * x)))) (uIcc 0 a) := by
      intro x hx
      rw [uIcc_of_le ha₀] at hx
      have hxb : 0 ≤ 2 ^ (R₁ + R₂) - 1 - x := by
        have hxa : x ≤ b := hx.2.trans hab
        dsimp [b] at hxa
        linarith
      have hmin : snrThresholdTwo R₁ R₂ x = 2 ^ R₁ - 1 := by
        rw [snrThresholdTwo_def, min_eq_left]
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have h1xa : 1 + x ≤ 2 ^ R₂ := by dsimp [a] at hx; linarith [hx.2]
        rw [sub_le_sub_iff_right, le_div_iff₀ h1x, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left h1xa (Real.rpow_pos_of_pos (by norm_num) R₁).le
      dsimp [h, g]
      rw [unitStep_of_nonneg hxb, mul_one, hmin]
      ring_nf
    rw [← intervalIntegral.integral_of_le ha₀, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ uIcc 0 a,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-((σsq / P₂) * t)))
          ((σsq / P₂) * Real.exp (-((σsq / P₂) * x))) x := by
      intro x _
      have hd : HasDerivAt (-(Real.exp ∘ fun t : ℝ ↦ -((σsq / P₂) * t)))
          (-(Real.exp (-((σsq / P₂) * x)) * -(σsq / P₂ * 1))) x :=
        ((Real.hasDerivAt_exp (-((σsq / P₂) * x))).comp x
          ((hasDerivAt_id x).const_mul (σsq / P₂)).neg).neg
      convert hd using 2
      · rfl
      · ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (σsq / P₂) * Real.exp (-((σsq / P₂) * t)))
        volume 0 a := (Continuous.intervalIntegrable (by fun_prop) 0 a)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_zero, neg_zero, Real.exp_zero, a]
    ring_nf
  have hpart2 : (∫ x in Ioc a b, h x) =
      Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
        Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1)) - phiIntegral P₁ P₂ σsq R₁ R₂ := by
    let f₁ : ℝ → ℝ := fun x ↦ (σsq / P₂) * Real.exp (-((σsq / P₂) * x))
    let f₂ : ℝ → ℝ := fun x ↦
      (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
        Real.exp (-(2 ^ (R₁ + R₂) * σsq / ((1 + x) * P₁)) - (σsq / P₂) * (1 + x))
    have hcongr : Set.EqOn h (fun x ↦ f₁ x - f₂ x) (uIcc a b) := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hxb : 0 ≤ 2 ^ (R₁ + R₂) - 1 - x := by dsimp [b] at hx; linarith [hx.2]
      have h1x : 0 < 1 + x := by linarith [ha₀.trans hx.1]
      have hmin : snrThresholdTwo R₁ R₂ x = 2 ^ (R₁ + R₂) / (1 + x) - 1 := by
        rw [snrThresholdTwo_def, min_eq_right]
        have hax : 2 ^ R₂ ≤ 1 + x := by dsimp [a] at hx; linarith [hx.1]
        rw [sub_le_sub_iff_right, div_le_iff₀ h1x, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hax (Real.rpow_pos_of_pos (by norm_num) R₁).le
      dsimp [h, g, f₁, f₂]
      rw [unitStep_of_nonneg hxb, mul_one, hmin]
      have hexp1 : Real.exp (-((σsq / P₂) * x)) *
          Real.exp (-((2 ^ (R₁ + R₂) / (1 + x) - 1) * σsq / P₁)) =
          Real.exp (σsq / P₁ + σsq / P₂) *
            Real.exp (-(2 ^ (R₁ + R₂) * σsq / ((1 + x) * P₁)) - (σsq / P₂) * (1 + x)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [h1x.ne', hP₁.ne', hP₂.ne']
        ring
      linear_combination -(σsq / P₂) * hexp1
    have hint1 : IntervalIntegrable f₁ volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) a b)
    have hint2 : IntervalIntegrable f₂ volume a b := by
      dsimp [f₂]
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le hab] at hx
      have h1x : 1 + x ≠ 0 := by linarith [ha₀.trans hx.1]
      have h1xP : (1 + x) * P₁ ≠ 0 := mul_ne_zero h1x hP₁.ne'
      exact (by fun_prop (disch := assumption) : ContinuousAt (fun w : ℝ ↦
        (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
          Real.exp (-(2 ^ (R₁ + R₂) * σsq / ((1 + w) * P₁)) - (σsq / P₂) * (1 + w)))
        x).continuousWithinAt
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hint1 hint2]
    have hf1_eq : (∫ x in a..b, f₁ x) =
        Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
          Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1)) := by
      have hderiv : ∀ x ∈ uIcc a b,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-((σsq / P₂) * t))) (f₁ x) x := by
        intro x _
        have hd : HasDerivAt (-(Real.exp ∘ fun t : ℝ ↦ -((σsq / P₂) * t)))
            (-(Real.exp (-((σsq / P₂) * x)) * -(σsq / P₂ * 1))) x :=
          ((Real.hasDerivAt_exp (-((σsq / P₂) * x))).comp x
            ((hasDerivAt_id x).const_mul (σsq / P₂)).neg).neg
        convert hd using 2
        · rfl
        · ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
      simp only [a, b]
      ring_nf
    have hf2_eq : (∫ x in a..b, f₂ x) = phiIntegral P₁ P₂ σsq R₁ R₂ := by
      have hcongr2 : (∫ x in a..b, f₂ x) =
          ∫ x in a..b, (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
            Real.exp (-(2 ^ (R₁ + R₂) * σsq / ((x + 1) * P₁)) - (σsq / P₂) * (x + 1)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [f₂]
        ring_nf
      have hshift : (∫ x in a..b, f₂ x) =
          ∫ z in (a + 1)..(b + 1),
            (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
              Real.exp (-(2 ^ (R₁ + R₂) * σsq / (z * P₁)) - (σsq / P₂) * z) := by
        rw [hcongr2]
        exact intervalIntegral.integral_comp_add_right
          (fun z : ℝ ↦ (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
            Real.exp (-(2 ^ (R₁ + R₂) * σsq / (z * P₁)) - (σsq / P₂) * z)) 1 (a := a) (b := b)
      have ha1 : a + 1 = 2 ^ R₂ := by dsimp [a]; ring
      have hb1 : b + 1 = 2 ^ (R₁ + R₂) := by dsimp [b]; ring
      rw [hshift, ha1, hb1, intervalIntegral.integral_const_mul, phiIntegral_def]
    rw [hf1_eq, hf2_eq]
  rw [hsplit1, htail, add_zero, hsplit2, hpart1, hpart2]
  ring

private lemma continuous_upperGamma_integral_vertical_aux (a : ℂ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ ↦
      ∫ r in Ioi x, (r : ℂ) ^ (a + t * Complex.I - 1) * Complex.exp (-r)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r : ℝ ↦ r ^ (a.re - 1) * Real.exp (-r))
    (Eventually.of_forall fun t ↦ ContinuousOn.aestronglyMeasurable (fun r hr ↦
      ((_root_.continuousAt_cpow_const
        (Complex.ofReal_mem_slitPlane.2 (hx.trans hr))).comp
        Complex.continuous_ofReal.continuousAt |>.mul (by fun_prop)).continuousWithinAt)
      measurableSet_Ioi)
    (Eventually.of_forall fun t ↦ ?_)
    (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := a.re) hx) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : x < r)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans hr),
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : x < r)
    have hrew : ∀ t : ℝ, (r : ℂ) ^ (a + t * Complex.I - 1) * Complex.exp (-r) =
        Complex.exp ((a + t * Complex.I - 1) * Real.log r) * Complex.exp (-r) :=
      fun t ↦ by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hx.trans hr).ne'),
          Complex.ofReal_log (hx.trans hr).le,
          mul_comm (Complex.log (r : ℂ)) (a + t * Complex.I - 1)]
    simp_rw [hrew]
    exact Continuous.continuousAt (by fun_prop)

private lemma norm_upperGamma_integral_le_aux (b : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖∫ t in Ioi x, (t : ℂ) ^ (b - 1) * Complex.exp (-t)‖ ≤
      Real.upperIncompleteGamma b.re x := by
  rw [Real.upperIncompleteGamma_eq_integral hx.le]
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans hr), Complex.sub_re,
    Complex.one_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integrable_gamma_mul_upperGamma_integral_cpow
    {c A w : ℝ} (hc : 0 < c) (hA : 0 < A) (hw : 0 < w) :
    Integrable (fun t : ℝ ↦
      Complex.Gamma (c + t * Complex.I) *
        (∫ u in Ioi A, (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) *
        (w : ℂ) ^ (-(c + t * Complex.I))) := by
  have hΓ_int : Integrable (fun t : ℝ ↦ ‖Complex.Gamma (c + t * Complex.I)‖) volume :=
    (Complex.verticalIntegrable_Gamma fun n _ ↦ by
      linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]).norm
  let K : ℝ := Real.upperIncompleteGamma (c + 1) A * w ^ (-c)
  refine (hΓ_int.const_mul K).mono' ?_ ?_
  · have hΓ_cont : Continuous (fun t : ℝ ↦ Complex.Gamma (c + t * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro t
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
      have hre : c = -m := by simpa using congrArg Complex.re hm
      linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]
    have huig_cont : Continuous (fun t : ℝ ↦
        ∫ u in Ioi A, (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) := by
      have h_eq : (fun t : ℝ ↦
            ∫ u in Ioi A, (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) =
          fun t : ℝ ↦
            ∫ u in Ioi A, (u : ℂ) ^ ((c + 1 : ℂ) + t * Complex.I - 1) * Complex.exp (-u) :=
        funext fun t ↦ setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          rw [show (c + 1 : ℂ) + t * Complex.I - 1 = (c : ℂ) + t * Complex.I by ring]
      rw [h_eq]
      exact continuous_upperGamma_integral_vertical_aux (c + 1) hA
    have hpow_cont : Continuous (fun t : ℝ ↦ (w : ℂ) ^ (-(c + t * Complex.I))) := by
      have h_eq : (fun t : ℝ ↦ (w : ℂ) ^ (-(c + t * Complex.I))) =
          fun t : ℝ ↦ Complex.exp (-(c + t * Complex.I) * Real.log w) :=
        funext fun t ↦ by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'),
            Complex.ofReal_log hw.le,
            mul_comm (Complex.log (w : ℂ)) (-(c + t * Complex.I))]
      rw [h_eq]
      fun_prop
    exact ((hΓ_cont.mul huig_cont).mul hpow_cont).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    have huig : ‖∫ u in Ioi A, (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)‖ ≤
        Real.upperIncompleteGamma (c + 1) A := by
      have h_eq : (∫ u in Ioi A, (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) =
          ∫ u in Ioi A, (u : ℂ) ^ (((c + t * Complex.I) + 1) - 1) * Complex.exp (-u) := by
        simp only [add_sub_cancel_right]
      rw [h_eq]
      simpa using norm_upperGamma_integral_le_aux ((c + t * Complex.I) + 1) hA
    have hpow : ‖(w : ℂ) ^ (-(c + t * Complex.I))‖ = w ^ (-c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hw]
      simp
    rw [norm_mul, norm_mul, hpow]
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huig (norm_nonneg (Complex.Gamma (c + t * Complex.I))))
      (Real.rpow_nonneg hw.le (-c))
    refine hle.trans_eq ?_
    dsimp [K]
    ring

/-- Closed-form representation of `phiIntegral` via Yilmaz–Alouini's generalized upper
incomplete Fox's $H$-function. -/
theorem phiIntegral_eq_foxH {P₁ P₂ σsq R₁ R₂ c : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σsq) (hR₁ : 0 ≤ R₁) (hc : 0 < c) :
    (phiIntegral P₁ P₂ σsq R₁ R₂ : ℂ) =
      Complex.exp (σsq / P₁ + σsq / P₂) *
        Complex.upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ R₂)]
          ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) -
      Complex.exp (σsq / P₁ + σsq / P₂) *
        Complex.upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ (R₁ + R₂))]
          ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) := by
  have hA : (0 : ℝ) < 2 ^ R₂ := Real.rpow_pos_of_pos (by norm_num) R₂
  have hAB : (2 : ℝ) ^ R₂ ≤ 2 ^ (R₁ + R₂) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hlam₁ : 0 < 2 ^ (R₁ + R₂) * σsq / P₁ :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hσ) hP₁
  have hlam₂ : 0 < σsq / P₂ := div_pos hσ hP₂
  have hfox := Complex.integral_Ioo_exp_neg_div_sub_mul_eq_foxH hA hAB hlam₁ hlam₂ hc
  have hint_eq : (∫ z in (2 ^ R₂)..(2 ^ (R₁ + R₂)),
      Real.exp (-(2 ^ (R₁ + R₂) * σsq / (z * P₁)) - (σsq / P₂) * z)) =
      ∫ z in (2 ^ R₂)..(2 ^ (R₁ + R₂)),
        Real.exp (-((2 ^ (R₁ + R₂) * σsq / P₁) / z) - (σsq / P₂) * z) := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    ring_nf
  have harg : (2 ^ (R₁ + R₂) * σsq / P₁) * (σsq / P₂) =
      2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) := by
    ring
  rw [phiIntegral_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp,
    hint_eq, hfox, harg]
  have hcancel : ((σsq / P₂ : ℝ) : ℂ) * ((σsq / P₂ : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam₂.ne')
  have hexp_eq : ((σsq / P₁ + σsq / P₂ : ℝ) : ℂ) = (σsq : ℂ) / (P₁ : ℂ) + (σsq : ℂ) / (P₂ : ℂ) := by
    push_cast
    ring
  rw [hexp_eq]
  set H₁ := Complex.upperIncompleteFoxH 1 1
    ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ R₂)]
    ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
    c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ)
  set H₂ := Complex.upperIncompleteFoxH 1 1
    ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ (R₁ + R₂))]
    ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
    c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ)
  calc
    ((σsq / P₂ : ℝ) : ℂ) * Complex.exp ((σsq : ℂ) / (P₁ : ℂ) + (σsq : ℂ) / (P₂ : ℂ)) *
        (((σsq / P₂ : ℝ) : ℂ)⁻¹ * (H₁ - H₂))
      = Complex.exp ((σsq : ℂ) / (P₁ : ℂ) + (σsq : ℂ) / (P₂ : ℂ)) *
          ((((σsq / P₂ : ℝ) : ℂ) * ((σsq / P₂ : ℝ) : ℂ)⁻¹) * (H₁ - H₂)) := by ring
    _ = Complex.exp ((σsq : ℂ) / (P₁ : ℂ) + (σsq : ℂ) / (P₂ : ℂ)) * (1 * (H₁ - H₂)) := by
          rw [hcancel]
    _ = Complex.exp ((σsq : ℂ) / (P₁ : ℂ) + (σsq : ℂ) / (P₂ : ℂ)) * H₁ -
          Complex.exp ((σsq : ℂ) / (P₁ : ℂ) + (σsq : ℂ) / (P₂ : ℂ)) * H₂ := by ring

/-- Mellin–Barnes contour integral representation of `phiIntegral`. -/
theorem phiIntegral_eq_mellin {P₁ P₂ σsq R₁ R₂ c : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σsq) (hR₁ : 0 ≤ R₁) (hc : 0 < c) :
    (phiIntegral P₁ P₂ σsq R₁ R₂ : ℂ) =
      Complex.exp (σsq / P₁ + σsq / P₂) * (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, Complex.Gamma (c + t * Complex.I) *
          ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
          ((∫ u in Ioi ((σsq / P₂) * 2 ^ R₂),
              (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) -
            ∫ u in Ioi ((σsq / P₂) * 2 ^ (R₁ + R₂)),
              (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) := by
  have hA₁ : 0 < (σsq / P₂) * 2 ^ R₂ :=
    mul_pos (div_pos hσ hP₂) (Real.rpow_pos_of_pos (by norm_num) _)
  have hA₂ : 0 < (σsq / P₂) * 2 ^ (R₁ + R₂) :=
    mul_pos (div_pos hσ hP₂) (Real.rpow_pos_of_pos (by norm_num) _)
  have hw : 0 < 2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sq_pos_of_pos hσ))
      (mul_pos hP₁ hP₂)
  rw [phiIntegral_eq_foxH hP₁ hP₂ hσ hR₁ hc,
    Complex.upperIncompleteFoxH_one_one ((σsq / P₂) * 2 ^ R₂) hc _,
    Complex.upperIncompleteFoxH_one_one ((σsq / P₂) * 2 ^ (R₁ + R₂)) hc _,
    max_eq_left hA₁.le, max_eq_left hA₂.le]
  have hint₁ := integrable_gamma_mul_upperGamma_integral_cpow hc hA₁ hw
  have hint₂ := integrable_gamma_mul_upperGamma_integral_cpow hc hA₂ hw
  rw [← mul_sub, ← mul_sub, ← integral_sub hint₁ hint₂]
  have hcongr : (∫ t : ℝ,
      Complex.Gamma (c + t * Complex.I) *
        (∫ u in Ioi ((σsq / P₂) * 2 ^ R₂), (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) *
        ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) ^ (-(c + t * Complex.I)) -
      Complex.Gamma (c + t * Complex.I) *
        (∫ u in Ioi ((σsq / P₂) * 2 ^ (R₁ + R₂)),
          (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) *
        ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) ^ (-(c + t * Complex.I))) =
      ∫ t : ℝ, Complex.Gamma (c + t * Complex.I) *
        ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
        ((∫ u in Ioi ((σsq / P₂) * 2 ^ R₂),
            (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) -
          ∫ u in Ioi ((σsq / P₂) * 2 ^ (R₁ + R₂)),
            (u : ℂ) ^ (c + t * Complex.I) * Complex.exp (-u)) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    ring
  rw [hcongr]
  ring

/-- Closed-form exact outage probability of two-round XP-HARQ via Yilmaz–Alouini's generalized
upper incomplete Fox's $H$-function. -/
theorem outageProb_two_eq_foxH
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {γ : Fin 2 → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun γ ℙ)
    {P₁ P₂ σsq R₁ R₂ c : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σsq)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hc : 0 < c)
    (hlaw₁ : ProbabilityTheory.HasLaw (γ 0) (ProbabilityTheory.expMeasure (σsq / P₁)) ℙ)
    (hlaw₂ : ProbabilityTheory.HasLaw (γ 1) (ProbabilityTheory.expMeasure (σsq / P₂)) ℙ) :
    (outageProb ℙ ![R₁, R₂] γ : ℂ) =
      ((1 - Real.exp (-(σsq / P₁) * (2 ^ R₁ - 1))) *
        (1 - Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1))) +
        Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
        Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1)) : ℝ) -
      Complex.exp (σsq / P₁ + σsq / P₂) *
        Complex.upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ R₂)]
          ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) +
      Complex.exp (σsq / P₁ + σsq / P₂) *
        Complex.upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ (R₁ + R₂))]
          ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) := by
  rw [outageProb_two_eq_phiIntegral hind hP₁ hP₂ hσ hR₁ hR₂ hlaw₁ hlaw₂,
    Complex.ofReal_sub, phiIntegral_eq_foxH hP₁ hP₂ hσ hR₁ hc]
  ring

end ExactAnalysis

section AsymptoticAnalysis

private lemma abs_one_sub_exp_neg_le {u : ℝ} (hu : 0 ≤ u) : |1 - Real.exp (-u)| ≤ u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  rw [abs_of_nonneg (sub_nonneg.mpr h2)]
  linarith

private lemma abs_exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have hlow : 0 ≤ Real.exp (-u) - (1 - u) := by linarith [Real.add_one_le_exp (-u)]
  have hderiv : ∀ t ∈ uIcc 0 u,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + x) (Real.exp (-t) * -1 + 1) t := by
    intro t _
    have hd : HasDerivAt (Real.exp ∘ Neg.neg + id) (Real.exp (-t) * -1 + 1) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).add (hasDerivAt_id t)
    convert hd using 2
    rfl
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t) * -1 + 1) volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  have hftc : (∫ t in 0..u, (Real.exp (-t) * -1 + 1)) = Real.exp (-u) - (1 - u) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint₁]
    simp
    ring
  have hmono : (∫ t in 0..u, (Real.exp (-t) * -1 + 1)) ≤ ∫ t in 0..u, t :=
    intervalIntegral.integral_mono_on hu hint₁ hint₂ fun t _ ↦ by
      linarith [Real.add_one_le_exp (-t)]
  have hid : (∫ t in 0..u, (t : ℝ)) = u ^ 2 / 2 := by
    simp [integral_id]
  rw [abs_of_nonneg hlow]
  linarith

private lemma abs_exp_sub_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.exp u - 1 - u| ≤ 2 * u ^ 2 := by
  have hlow : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  have hlin : ∀ t ∈ Icc 0 u, Real.exp t - 1 ≤ 3 * t := by
    intro t ht
    have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt Real.exp (Real.exp s) s :=
      fun s _ ↦ Real.hasDerivAt_exp s
    have hint₁ : IntervalIntegrable Real.exp volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hint₂ : IntervalIntegrable (fun _ : ℝ ↦ (3 : ℝ)) volume 0 t :=
      intervalIntegrable_const
    have hftc : (∫ s in 0..t, Real.exp s) = Real.exp t - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint₁, Real.exp_zero]
    have hmono : (∫ s in 0..t, Real.exp s) ≤ ∫ _ in 0..t, (3 : ℝ) := by
      refine intervalIntegral.integral_mono_on ht.1 hint₁ hint₂ fun s hs ↦ ?_
      have h1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (hs.2.trans (ht.2.trans hu1))
      have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      linarith
    have hconst : (∫ _ in 0..t, (3 : ℝ)) = 3 * t := by
      simp [mul_comm]
    linarith
  have hderiv : ∀ t ∈ uIcc 0 u, HasDerivAt (fun x : ℝ ↦ Real.exp x - x) (Real.exp t - 1) t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).sub (hasDerivAt_id t)
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ Real.exp t - 1) volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ 3 * t) volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  have hftc : (∫ t in 0..u, (Real.exp t - 1)) = Real.exp u - 1 - u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint₁, Real.exp_zero, sub_zero]
    ring
  have hmono : (∫ t in 0..u, (Real.exp t - 1)) ≤ ∫ t in 0..u, 3 * t :=
    intervalIntegral.integral_mono_on hu0 hint₁ hint₂ fun t ht ↦ hlin t ht
  have hquad : (∫ t in 0..u, 3 * t) = 3 / 2 * u ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    simp [integral_id]
    ring
  rw [abs_of_nonneg hlow]
  have hu_sq : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

private lemma tendsto_const_div_fst (a b : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ a / (b * p.1)) (atTop ×ˢ atTop) (𝓝 0) := by
  have h : (fun p : ℝ × ℝ ↦ a / (b * p.1)) = fun p : ℝ × ℝ ↦ (a / b) / p.1 := by
    ext p
    ring
  rw [h]
  exact (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop atTop)).comp tendsto_fst

private lemma tendsto_const_div_snd (a b : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ a / (b * p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
  have h : (fun p : ℝ × ℝ ↦ a / (b * p.2)) = fun p : ℝ × ℝ ↦ (a / b) / p.2 := by
    ext p
    ring
  rw [h]
  exact (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop atTop)).comp tendsto_snd

private lemma isLittleO_of_bound_tendsto {α : Type*} {l : Filter α}
    {f g : α → ℝ} {C : α → ℝ}
    (hbound : ∀ᶠ x in l, ‖f x‖ ≤ C x * ‖g x‖)
    (hC : Tendsto C l (𝓝 0)) : f =o[l] g := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hbound, hC.eventually (gt_mem_nhds hc)] with x hbx hCx
  exact hbx.trans (mul_le_mul_of_nonneg_right hCx.le (norm_nonneg (g x)))

private lemma phiIntegral_sub_phiAsymp_eq
    {P₁ P₂ σsq R₁ R₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    phiIntegral P₁ P₂ σsq R₁ R₂ - phiAsymp P₁ P₂ σsq R₁ R₂ =
      (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
        ∫ z in (2 ^ R₂)..(2 ^ (R₁ + R₂)),
          (Real.exp (-(2 ^ (R₁ + R₂) * σsq / (z * P₁)) - (σsq / P₂) * z) -
            Real.exp (-((σsq / P₂) * z)) + 2 ^ (R₁ + R₂) * σsq / (z * P₁)) := by
  rcases eq_or_ne σsq 0 with rfl | hσ0
  · simp [phiIntegral_def, phiAsymp_def]
  let A : ℝ := 2 ^ R₂
  let B : ℝ := 2 ^ (R₁ + R₂)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) R₂
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) (R₁ + R₂)
  have hlam₂ : σsq / P₂ ≠ 0 := div_ne_zero hσ0 hP₂.ne'
  have hint1 : IntervalIntegrable
      (fun z : ℝ ↦ Real.exp (-(B * σsq / (z * P₁)) - (σsq / P₂) * z)) volume A B := by
    refine ContinuousOn.intervalIntegrable fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rcases mem_uIcc.mp hz with ⟨hAz, _⟩ | ⟨hBz, _⟩ <;> linarith
    have hzP : z * P₁ ≠ 0 := mul_ne_zero hz0 hP₁.ne'
    exact (by fun_prop (disch := assumption) : ContinuousAt
      (fun w : ℝ ↦ Real.exp (-(B * σsq / (w * P₁)) - (σsq / P₂) * w)) z).continuousWithinAt
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-((σsq / P₂) * z))) volume A B :=
    (Continuous.intervalIntegrable (by fun_prop) A B)
  have hint3 : IntervalIntegrable (fun z : ℝ ↦ B * σsq / (z * P₁)) volume A B := by
    refine ContinuousOn.intervalIntegrable fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rcases mem_uIcc.mp hz with ⟨hAz, _⟩ | ⟨hBz, _⟩ <;> linarith
    have hzP : z * P₁ ≠ 0 := mul_ne_zero hz0 hP₁.ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun w : ℝ ↦ B * σsq / (w * P₁)) z).continuousWithinAt
  have hint2_val : (∫ z in A..B, Real.exp (-((σsq / P₂) * z))) =
      (σsq / P₂)⁻¹ * (Real.exp (-((σsq / P₂) * A)) - Real.exp (-((σsq / P₂) * B))) := by
    have hderiv : ∀ z ∈ uIcc A B,
        HasDerivAt (fun t : ℝ ↦ -((σsq / P₂)⁻¹ * Real.exp (-((σsq / P₂) * t))))
          (-((σsq / P₂)⁻¹ * (Real.exp (-((σsq / P₂) * z)) * -(σsq / P₂ * 1)))) z :=
      fun z _ ↦ (((Real.hasDerivAt_exp (-((σsq / P₂) * z))).comp z
        ((hasDerivAt_id z).const_mul (σsq / P₂)).neg).const_mul (σsq / P₂)⁻¹).neg
    have hint2' : IntervalIntegrable
        (fun z : ℝ ↦ -((σsq / P₂)⁻¹ * (Real.exp (-((σsq / P₂) * z)) * -(σsq / P₂ * 1))))
        volume A B :=
      (Continuous.intervalIntegrable (by fun_prop) A B)
    have hcongr : (∫ z in A..B, Real.exp (-((σsq / P₂) * z))) =
        ∫ z in A..B, -((σsq / P₂)⁻¹ * (Real.exp (-((σsq / P₂) * z)) * -(σsq / P₂ * 1))) := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      field_simp [hlam₂]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2']
    ring
  have hint3_val : (∫ z in A..B, B * σsq / (z * P₁)) =
      (B * σsq / P₁) * (R₁ * Real.log 2) := by
    have hcongr : (∫ z in A..B, B * σsq / (z * P₁)) =
        (B * σsq / P₁) * ∫ z in A..B, z⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      ring
    have hlog : (∫ z in A..B, z⁻¹) = Real.log (B / A) := by
      rcases le_or_gt A B with hAB | hBA
      · exact integral_inv_of_pos hA hB
      · rw [intervalIntegral.integral_symm, integral_inv_of_pos hB hA,
          ← Real.log_inv, inv_div]
    have hBA_eq : B / A = 2 ^ R₁ := by
      dsimp [A, B]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ hA.ne']
    rw [hcongr, hlog, hBA_eq, Real.log_rpow (by norm_num : (0 : ℝ) < 2) R₁]
  change phiIntegral P₁ P₂ σsq R₁ R₂ - phiAsymp P₁ P₂ σsq R₁ R₂ =
    (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
      ∫ z in A..B,
        (Real.exp (-(B * σsq / (z * P₁)) - (σsq / P₂) * z) -
          Real.exp (-((σsq / P₂) * z)) + B * σsq / (z * P₁))
  rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2, hint2_val, hint3_val]
  have hexpA : Real.exp (σsq / P₁ + σsq / P₂) * Real.exp (-((σsq / P₂) * A)) =
      Real.exp (σsq / P₁) * Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [A]; ring
  have hexpB : Real.exp (σsq / P₁ + σsq / P₂) * Real.exp (-((σsq / P₂) * B)) =
      Real.exp (σsq / P₁) * Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [B]; ring
  calc
    phiIntegral P₁ P₂ σsq R₁ R₂ - phiAsymp P₁ P₂ σsq R₁ R₂
      = (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
          (∫ z in A..B, Real.exp (-(B * σsq / (z * P₁)) - (σsq / P₂) * z)) -
        1 * (Real.exp (σsq / P₁) * Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
          Real.exp (σsq / P₁) * Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1))) +
        Real.exp (σsq / P₁ + σsq / P₂) * (σsq ^ 2 / (P₁ * P₂)) * B * R₁ * Real.log 2 := by
          rw [phiIntegral_def, phiAsymp_def]; dsimp [A, B]; ring
    _ = (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
          (∫ z in A..B, Real.exp (-(B * σsq / (z * P₁)) - (σsq / P₂) * z)) -
        ((σsq / P₂) * (σsq / P₂)⁻¹) *
          (Real.exp (σsq / P₁ + σsq / P₂) * Real.exp (-((σsq / P₂) * A)) -
            Real.exp (σsq / P₁ + σsq / P₂) * Real.exp (-((σsq / P₂) * B))) +
        Real.exp (σsq / P₁ + σsq / P₂) * (σsq ^ 2 / (P₁ * P₂)) * B * R₁ * Real.log 2 := by
          rw [mul_inv_cancel₀ hlam₂, hexpA, hexpB]
    _ = (σsq / P₂) * Real.exp (σsq / P₁ + σsq / P₂) *
          ((∫ z in A..B, Real.exp (-(B * σsq / (z * P₁)) - (σsq / P₂) * z)) -
            (σsq / P₂)⁻¹ * (Real.exp (-((σsq / P₂) * A)) - Real.exp (-((σsq / P₂) * B))) +
            (B * σsq / P₁) * (R₁ * Real.log 2)) := by
          ring

/-- High-SNR asymptotic expansion of `phiIntegral P₁ P₂ σsq R₁ R₂` as `P₁, P₂ → ∞`. -/
theorem phiIntegral_isLittleO {σsq R₁ R₂ : ℝ} (hσ : 0 < σsq) (hR₁ : 0 ≤ R₁) :
    (fun p : ℝ × ℝ ↦ phiIntegral p.1 p.2 σsq R₁ R₂ - phiAsymp p.1 p.2 σsq R₁ R₂)
      =o[Filter.atTop ×ˢ Filter.atTop]
    (fun p : ℝ × ℝ ↦ σsq ^ 2 / (p.1 * p.2)) := by
  let A : ℝ := 2 ^ R₂
  let B : ℝ := 2 ^ (R₁ + R₂)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) R₂
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  let C : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (σsq / p.1 + σsq / p.2) * (B - A) *
      (B ^ 2 * σsq / (2 * A ^ 2 * p.1) + B ^ 2 * σsq / (A * p.2))
  have hC_tend : Tendsto C (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    have hexp : Tendsto (fun p : ℝ × ℝ ↦ Real.exp (σsq / p.1 + σsq / p.2))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (Real.exp (0 + 0))) := by
      have h1 : Tendsto (fun p : ℝ × ℝ ↦ σsq / p.1) (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        simpa using tendsto_const_div_fst σsq 1
      have h2 : Tendsto (fun p : ℝ × ℝ ↦ σsq / p.2) (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        simpa using tendsto_const_div_snd σsq 1
      exact Real.continuous_exp.continuousAt.tendsto.comp (h1.add h2)
    have hsum : Tendsto
        (fun p : ℝ × ℝ ↦ B ^ 2 * σsq / (2 * A ^ 2 * p.1) + B ^ 2 * σsq / (A * p.2))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (0 + 0)) :=
      (tendsto_const_div_fst (B ^ 2 * σsq) (2 * A ^ 2)).add
        (tendsto_const_div_snd (B ^ 2 * σsq) A)
    simpa [C] using (hexp.mul tendsto_const_nhds).mul hsum
  refine isLittleO_of_bound_tendsto ?_ hC_tend
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
    with p ⟨hP₁, hP₂⟩
  rw [phiIntegral_sub_phiAsymp_eq hP₁ hP₂]
  let M : ℝ := (B * σsq / (A * p.1)) ^ 2 / 2 + (B * σsq / (A * p.1)) * ((σsq / p.2) * B)
  have hint_le : ‖∫ z in A..B,
      (Real.exp (-(B * σsq / (z * p.1)) - (σsq / p.2) * z) -
        Real.exp (-((σsq / p.2) * z)) + B * σsq / (z * p.1))‖ ≤ M * |B - A| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    rw [uIoc_of_le hAB] at hz
    have hz0 : 0 < z := hA.trans hz.1
    let u : ℝ := B * σsq / (z * p.1)
    let v : ℝ := (σsq / p.2) * z
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have hu_le : u ≤ B * σsq / (A * p.1) := by
      dsimp [u]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hA hP₁)
        (mul_le_mul_of_nonneg_right hz.1.le hP₁.le)
    have hv_le : v ≤ (σsq / p.2) * B :=
      mul_le_mul_of_nonneg_left hz.2 (div_pos hσ hP₂).le
    have hrew : Real.exp (-(B * σsq / (z * p.1)) - (σsq / p.2) * z) -
        Real.exp (-((σsq / p.2) * z)) + B * σsq / (z * p.1) =
        Real.exp (-v) * (Real.exp (-u) - (1 - u)) + u * (1 - Real.exp (-v)) := by
      dsimp [u, v]
      rw [show -u - v = -v + -u by ring, Real.exp_add]
      ring
    rw [hrew, Real.norm_eq_abs]
    have htri : |Real.exp (-v) * (Real.exp (-u) - (1 - u)) + u * (1 - Real.exp (-v))| ≤
        |Real.exp (-v)| * |Real.exp (-u) - (1 - u)| + |u| * |1 - Real.exp (-v)| := by
      simpa [abs_mul] using abs_add_le
        (Real.exp (-v) * (Real.exp (-u) - (1 - u))) (u * (1 - Real.exp (-v)))
    have hexp_v : |Real.exp (-v)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv0)
    have hterm1 : |Real.exp (-v)| * |Real.exp (-u) - (1 - u)| ≤ (B * σsq / (A * p.1)) ^ 2 / 2 := by
      calc
        |Real.exp (-v)| * |Real.exp (-u) - (1 - u)| ≤ 1 * (u ^ 2 / 2) :=
          mul_le_mul hexp_v (abs_exp_neg_sub_one_sub_le hu0) (abs_nonneg _) zero_le_one
        _ = u ^ 2 / 2 := one_mul _
        _ ≤ (B * σsq / (A * p.1)) ^ 2 / 2 := by gcongr
    have hterm2 : |u| * |1 - Real.exp (-v)| ≤ (B * σsq / (A * p.1)) * ((σsq / p.2) * B) := by
      rw [abs_of_nonneg hu0]
      exact mul_le_mul hu_le ((abs_one_sub_exp_neg_le hv0).trans hv_le)
        (abs_nonneg _) (by positivity)
    dsimp [M]
    exact htri.trans (add_le_add hterm1 hterm2)
  have hpre_pos : 0 ≤ (σsq / p.2) * Real.exp (σsq / p.1 + σsq / p.2) :=
    mul_nonneg (div_pos hσ hP₂).le (Real.exp_pos _).le
  have hg_pos : 0 ≤ σsq ^ 2 / (p.1 * p.2) := by positivity
  rw [norm_mul, Real.norm_of_nonneg hpre_pos, Real.norm_of_nonneg hg_pos]
  have hmul_le : (σsq / p.2) * Real.exp (σsq / p.1 + σsq / p.2) *
      ‖∫ z in A..B,
        (Real.exp (-(B * σsq / (z * p.1)) - (σsq / p.2) * z) -
          Real.exp (-((σsq / p.2) * z)) + B * σsq / (z * p.1))‖ ≤
      (σsq / p.2) * Real.exp (σsq / p.1 + σsq / p.2) * (M * |B - A|) :=
    mul_le_mul_of_nonneg_left hint_le hpre_pos
  have halg : (σsq / p.2) * Real.exp (σsq / p.1 + σsq / p.2) * (M * |B - A|) =
      C p * (σsq ^ 2 / (p.1 * p.2)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hAB)]
    dsimp [C, M]
    field_simp
  simpa [A, B] using hmul_le.trans_eq halg

private noncomputable def outageTwoExpr (P₁ P₂ σsq R₁ R₂ : ℝ) : ℝ :=
  (1 - Real.exp (-(σsq / P₁) * (2 ^ R₁ - 1))) *
    (1 - Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1))) +
    Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
    Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1)) -
    phiIntegral P₁ P₂ σsq R₁ R₂

private lemma exp_prod_sub_isLittleO {σsq a₁ a₂ : ℝ} (hσ : 0 < σsq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    (fun p : ℝ × ℝ ↦
      (1 - Real.exp (-(σsq / p.1) * a₁)) * (1 - Real.exp (-(σsq / p.2) * a₂)) -
        ((σsq / p.1) * a₁) * ((σsq / p.2) * a₂))
      =o[Filter.atTop ×ˢ Filter.atTop]
    (fun p : ℝ × ℝ ↦ σsq ^ 2 / (p.1 * p.2)) := by
  let C₂ : ℝ × ℝ → ℝ := fun p ↦ a₁ ^ 2 * a₂ * σsq / (2 * p.1) + a₁ * a₂ ^ 2 * σsq / (2 * p.2)
  have hC₂ : Tendsto C₂ (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    simpa [C₂] using
      (tendsto_const_div_fst (a₁ ^ 2 * a₂ * σsq) 2).add
        (tendsto_const_div_snd (a₁ * a₂ ^ 2 * σsq) 2)
  refine isLittleO_of_bound_tendsto ?_ hC₂
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
    with p ⟨hP₁, hP₂⟩
  let x₁ : ℝ := (σsq / p.1) * a₁
  let x₂ : ℝ := (σsq / p.2) * a₂
  have hx₁ : 0 ≤ x₁ := by positivity
  have hx₂ : 0 ≤ x₂ := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ σsq ^ 2 / (p.1 * p.2))]
  simp only [neg_mul]
  change |(1 - Real.exp (-x₁)) * (1 - Real.exp (-x₂)) - x₁ * x₂| ≤
    C₂ p * (σsq ^ 2 / (p.1 * p.2))
  have hrew : (1 - Real.exp (-x₁)) * (1 - Real.exp (-x₂)) - x₁ * x₂ =
      (1 - Real.exp (-x₁) - x₁) * (1 - Real.exp (-x₂)) + x₁ * (1 - Real.exp (-x₂) - x₂) := by
    ring
  rw [hrew]
  have htri : |(1 - Real.exp (-x₁) - x₁) * (1 - Real.exp (-x₂)) +
      x₁ * (1 - Real.exp (-x₂) - x₂)| ≤
      |1 - Real.exp (-x₁) - x₁| * |1 - Real.exp (-x₂)| + |x₁| * |1 - Real.exp (-x₂) - x₂| := by
    simpa [abs_mul] using abs_add_le
      ((1 - Real.exp (-x₁) - x₁) * (1 - Real.exp (-x₂))) (x₁ * (1 - Real.exp (-x₂) - x₂))
  have hb1 : |1 - Real.exp (-x₁) - x₁| ≤ x₁ ^ 2 / 2 := by
    rw [show 1 - Real.exp (-x₁) - x₁ = -(Real.exp (-x₁) - (1 - x₁)) by ring, abs_neg]
    exact abs_exp_neg_sub_one_sub_le hx₁
  have hb2 : |1 - Real.exp (-x₂) - x₂| ≤ x₂ ^ 2 / 2 := by
    rw [show 1 - Real.exp (-x₂) - x₂ = -(Real.exp (-x₂) - (1 - x₂)) by ring, abs_neg]
    exact abs_exp_neg_sub_one_sub_le hx₂
  have hle : |1 - Real.exp (-x₁) - x₁| * |1 - Real.exp (-x₂)| + |x₁| * |1 - Real.exp (-x₂) - x₂| ≤
      (x₁ ^ 2 / 2) * x₂ + x₁ * (x₂ ^ 2 / 2) := by
    rw [abs_of_nonneg hx₁]
    exact add_le_add
      (mul_le_mul hb1 (abs_one_sub_exp_neg_le hx₂) (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hb2 hx₁)
  refine (htri.trans hle).trans_eq ?_
  dsimp [C₂, x₁, x₂]
  field_simp [hP₁.ne', hP₂.ne']

private lemma exp_diff_mul_isLittleO
    {σsq a₂ b₂ : ℝ} (hσ : 0 < σsq) (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) :
    (fun p : ℝ × ℝ ↦
      (Real.exp (-(σsq / p.2) * a₂) - Real.exp (-(σsq / p.2) * b₂)) * (1 - Real.exp (σsq / p.1)) +
        ((σsq / p.2) * b₂ - (σsq / p.2) * a₂) * (σsq / p.1))
      =o[Filter.atTop ×ˢ Filter.atTop]
    (fun p : ℝ × ℝ ↦ σsq ^ 2 / (p.1 * p.2)) := by
  let C₃ : ℝ × ℝ → ℝ := fun p ↦
    3 * (b₂ ^ 2 + a₂ ^ 2) * σsq / (2 * p.2) + 2 * (b₂ - a₂) * σsq / p.1
  have hC₃ : Tendsto C₃ (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ 2 * (b₂ - a₂) * σsq / p.1)
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
      simpa using tendsto_const_div_fst (2 * (b₂ - a₂) * σsq) 1
    simpa [C₃] using (tendsto_const_div_snd (3 * (b₂ ^ 2 + a₂ ^ 2) * σsq) 2).add h2
  refine isLittleO_of_bound_tendsto ?_ hC₃
  filter_upwards [(eventually_ge_atTop σsq).prod_mk (eventually_gt_atTop (0 : ℝ))]
    with p ⟨hP₁, hP₂⟩
  have hP₁_pos : 0 < p.1 := hσ.trans_le hP₁
  let x₂ : ℝ := (σsq / p.2) * a₂
  let y₂ : ℝ := (σsq / p.2) * b₂
  let z₁ : ℝ := σsq / p.1
  have hx₂ : 0 ≤ x₂ := mul_nonneg (div_nonneg hσ.le hP₂.le) ha₂
  have hy₂ : 0 ≤ y₂ := mul_nonneg (div_nonneg hσ.le hP₂.le) (ha₂.trans hab₂)
  have hz₁0 : 0 ≤ z₁ := div_nonneg hσ.le hP₁_pos.le
  have hz₁1 : z₁ ≤ 1 := (div_le_one hP₁_pos).mpr hP₁
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ σsq ^ 2 / (p.1 * p.2))]
  simp only [neg_mul]
  change |(Real.exp (-x₂) - Real.exp (-y₂)) * (1 - Real.exp z₁) + (y₂ - x₂) * z₁| ≤
    C₃ p * (σsq ^ 2 / (p.1 * p.2))
  have hz₁_err : |1 - Real.exp z₁ + z₁| ≤ 2 * z₁ ^ 2 := by
    rw [show 1 - Real.exp z₁ + z₁ = -(Real.exp z₁ - 1 - z₁) by ring, abs_neg]
    exact abs_exp_sub_one_sub_le hz₁0 hz₁1
  have hz₁_abs : |1 - Real.exp z₁| ≤ 3 * z₁ := by
    have htri : |1 - Real.exp z₁| ≤ |1 - Real.exp z₁ + z₁| + z₁ := by
      calc
        |1 - Real.exp z₁| = |(1 - Real.exp z₁ + z₁) - z₁| := by ring_nf
        _ ≤ |1 - Real.exp z₁ + z₁| + |z₁| := abs_sub _ _
        _ = |1 - Real.exp z₁ + z₁| + z₁ := by rw [abs_of_nonneg hz₁0]
    have hzsq : z₁ ^ 2 ≤ z₁ := by nlinarith
    linarith
  have hxy_err : |Real.exp (-x₂) - Real.exp (-y₂) - (y₂ - x₂)| ≤ (y₂ ^ 2 + x₂ ^ 2) / 2 := by
    have hrew : Real.exp (-x₂) - Real.exp (-y₂) - (y₂ - x₂) =
        (1 - Real.exp (-y₂) - y₂) - (1 - Real.exp (-x₂) - x₂) := by
      ring
    rw [hrew]
    have htri : |(1 - Real.exp (-y₂) - y₂) - (1 - Real.exp (-x₂) - x₂)| ≤
        |1 - Real.exp (-y₂) - y₂| + |1 - Real.exp (-x₂) - x₂| := abs_sub _ _
    have hyb : |1 - Real.exp (-y₂) - y₂| ≤ y₂ ^ 2 / 2 := by
      rw [show 1 - Real.exp (-y₂) - y₂ = -(Real.exp (-y₂) - (1 - y₂)) by ring, abs_neg]
      exact abs_exp_neg_sub_one_sub_le hy₂
    have hxb : |1 - Real.exp (-x₂) - x₂| ≤ x₂ ^ 2 / 2 := by
      rw [show 1 - Real.exp (-x₂) - x₂ = -(Real.exp (-x₂) - (1 - x₂)) by ring, abs_neg]
      exact abs_exp_neg_sub_one_sub_le hx₂
    linarith
  have hrew : (Real.exp (-x₂) - Real.exp (-y₂)) * (1 - Real.exp z₁) + (y₂ - x₂) * z₁ =
      (Real.exp (-x₂) - Real.exp (-y₂) - (y₂ - x₂)) * (1 - Real.exp z₁) +
        (y₂ - x₂) * (1 - Real.exp z₁ + z₁) := by
    ring
  rw [hrew]
  have htri : |(Real.exp (-x₂) - Real.exp (-y₂) - (y₂ - x₂)) * (1 - Real.exp z₁) +
      (y₂ - x₂) * (1 - Real.exp z₁ + z₁)| ≤
      |Real.exp (-x₂) - Real.exp (-y₂) - (y₂ - x₂)| * |1 - Real.exp z₁| +
        |y₂ - x₂| * |1 - Real.exp z₁ + z₁| := by
    simpa [abs_mul] using abs_add_le
      ((Real.exp (-x₂) - Real.exp (-y₂) - (y₂ - x₂)) * (1 - Real.exp z₁))
      ((y₂ - x₂) * (1 - Real.exp z₁ + z₁))
  have hyx0 : 0 ≤ y₂ - x₂ := by
    dsimp [x₂, y₂]; rw [← mul_sub]; exact mul_nonneg (div_pos hσ hP₂).le (sub_nonneg.mpr hab₂)
  have hle : |Real.exp (-x₂) - Real.exp (-y₂) - (y₂ - x₂)| * |1 - Real.exp z₁| +
      |y₂ - x₂| * |1 - Real.exp z₁ + z₁| ≤
      ((y₂ ^ 2 + x₂ ^ 2) / 2) * (3 * z₁) + (y₂ - x₂) * (2 * z₁ ^ 2) := by
    rw [abs_of_nonneg hyx0]
    exact add_le_add
      (mul_le_mul hxy_err hz₁_abs (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hz₁_err hyx0)
  refine (htri.trans hle).trans_eq ?_
  dsimp [C₃, x₂, y₂, z₁]
  field_simp [hP₁_pos.ne', hP₂.ne']

private lemma outageTwoExpr_isLittleO {σsq R₁ R₂ : ℝ} (hσ : 0 < σsq) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    (fun p : ℝ × ℝ ↦ outageTwoExpr p.1 p.2 σsq R₁ R₂ - outageProbTwoAsymp p.1 p.2 σsq R₁ R₂)
      =o[Filter.atTop ×ˢ Filter.atTop]
    (fun p : ℝ × ℝ ↦ σsq ^ 2 / (p.1 * p.2)) := by
  let a₁ : ℝ := 2 ^ R₁ - 1
  let a₂ : ℝ := 2 ^ R₂ - 1
  let b₂ : ℝ := 2 ^ (R₁ + R₂) - 1
  have ha₁ : 0 ≤ a₁ := by
    have h : (1 : ℝ) ≤ 2 ^ R₁ := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR₁
    linarith
  have ha₂ : 0 ≤ a₂ := by
    have h : (1 : ℝ) ≤ 2 ^ R₂ := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR₂
    linarith
  have hab₂ : a₂ ≤ b₂ := by
    have h : (2 : ℝ) ^ R₂ ≤ 2 ^ (R₁ + R₂) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    linarith
  let g : ℝ × ℝ → ℝ := fun p ↦ σsq ^ 2 / (p.1 * p.2)
  have ht1 : (fun p : ℝ × ℝ ↦ -(phiIntegral p.1 p.2 σsq R₁ R₂ - phiAsymp p.1 p.2 σsq R₁ R₂))
      =o[Filter.atTop ×ˢ Filter.atTop] g :=
    (phiIntegral_isLittleO hσ hR₁).neg_left
  have ht2 := exp_prod_sub_isLittleO hσ ha₁ ha₂
  have ht3 := exp_diff_mul_isLittleO hσ ha₂ hab₂
  let C₄ : ℝ × ℝ → ℝ := fun p ↦
    |Real.exp (σsq / p.1 + σsq / p.2) - 1| * |2 ^ (R₁ + R₂) * R₁ * Real.log 2|
  have hC₄ : Tendsto C₄ (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ σsq / p.1) (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
      simpa using tendsto_const_div_fst σsq 1
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ σsq / p.2) (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
      simpa using tendsto_const_div_snd σsq 1
    have hexp : Tendsto (fun p : ℝ × ℝ ↦ |Real.exp (σsq / p.1 + σsq / p.2) - 1|)
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 |Real.exp (0 + 0) - 1|) :=
      continuous_abs.continuousAt.tendsto.comp
        ((Real.continuous_exp.continuousAt.tendsto.comp (h1.add h2)).sub tendsto_const_nhds)
    simpa [C₄] using hexp.mul tendsto_const_nhds
  have ht4 : (fun p : ℝ × ℝ ↦
      (Real.exp (σsq / p.1 + σsq / p.2) - 1) * (2 ^ (R₁ + R₂) * R₁ * Real.log 2 * g p))
      =o[Filter.atTop ×ˢ Filter.atTop] g := by
    refine isLittleO_of_bound_tendsto ?_ hC₄
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
      with p ⟨hP₁, hP₂⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ g p), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ g p)]
    dsimp [C₄]
    ring_nf
    exact le_rfl
  have hsum : (fun p : ℝ × ℝ ↦
      outageTwoExpr p.1 p.2 σsq R₁ R₂ - outageProbTwoAsymp p.1 p.2 σsq R₁ R₂) =
      fun p : ℝ × ℝ ↦
        -(phiIntegral p.1 p.2 σsq R₁ R₂ - phiAsymp p.1 p.2 σsq R₁ R₂) +
        ((1 - Real.exp (-(σsq / p.1) * a₁)) * (1 - Real.exp (-(σsq / p.2) * a₂)) -
          ((σsq / p.1) * a₁) * ((σsq / p.2) * a₂)) +
        ((Real.exp (-(σsq / p.2) * a₂) - Real.exp (-(σsq / p.2) * b₂)) *
          (1 - Real.exp (σsq / p.1)) +
          ((σsq / p.2) * b₂ - (σsq / p.2) * a₂) * (σsq / p.1)) +
        (Real.exp (σsq / p.1 + σsq / p.2) - 1) * (2 ^ (R₁ + R₂) * R₁ * Real.log 2 * g p) := by
    ext p
    dsimp [outageTwoExpr, outageProbTwoAsymp, phiAsymp, g, a₁, a₂, b₂]
    repeat rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hsum]
  exact ((ht1.add ht2).add ht3).add ht4

/-- Intermediate high-SNR asymptotic expansion of the two-round XP-HARQ outage probability. -/
theorem outageProb_two_isLittleO_intermediate
    {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ → ℝ → Fin 2 → Ω → ℝ)
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {σsq R₁ R₂ : ℝ} (hσ : 0 < σsq) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hind : ∀ P₁ P₂, 0 < P₁ → 0 < P₂ → ProbabilityTheory.iIndepFun (γ P₁ P₂) ℙ)
    (hlaw₀ : ∀ P₁ P₂, 0 < P₁ → 0 < P₂ →
      ProbabilityTheory.HasLaw (γ P₁ P₂ 0) (ProbabilityTheory.expMeasure (σsq / P₁)) ℙ)
    (hlaw₁ : ∀ P₁ P₂, 0 < P₁ → 0 < P₂ →
      ProbabilityTheory.HasLaw (γ P₁ P₂ 1) (ProbabilityTheory.expMeasure (σsq / P₂)) ℙ) :
    (fun p : ℝ × ℝ ↦ outageProb ℙ ![R₁, R₂] (γ p.1 p.2) -
      ((1 - Real.exp (-(σsq / p.1) * (2 ^ R₁ - 1))) *
        (1 - Real.exp (-(σsq / p.2) * (2 ^ R₂ - 1))) +
        (Real.exp (-(σsq / p.2) * (2 ^ R₂ - 1)) -
          Real.exp (-(σsq / p.2) * (2 ^ (R₁ + R₂) - 1))) *
          (1 - Real.exp (σsq / p.1)) +
        Real.exp (σsq / p.1 + σsq / p.2) *
          (2 ^ (R₁ + R₂) * σsq ^ 2 / (p.1 * p.2)) * R₁ * Real.log 2))
      =o[Filter.atTop ×ˢ Filter.atTop]
    (fun p : ℝ × ℝ ↦ σsq ^ 2 / (p.1 * p.2)) := by
  refine (phiIntegral_isLittleO (R₂ := R₂) hσ hR₁).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
    with p ⟨hP₁, hP₂⟩
  rw [outageProb_two_eq_phiIntegral (hind p.1 p.2 hP₁ hP₂) hP₁ hP₂ hσ hR₁ hR₂
    (hlaw₀ p.1 p.2 hP₁ hP₂) (hlaw₁ p.1 p.2 hP₁ hP₂), phiAsymp_def]
  ring

/-- High-SNR asymptotic expansion of the two-round XP-HARQ outage probability. -/
theorem outageProb_two_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ → ℝ → Fin 2 → Ω → ℝ)
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {σsq R₁ R₂ : ℝ} (hσ : 0 < σsq) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hind : ∀ P₁ P₂, 0 < P₁ → 0 < P₂ → ProbabilityTheory.iIndepFun (γ P₁ P₂) ℙ)
    (hlaw₀ : ∀ P₁ P₂, 0 < P₁ → 0 < P₂ →
      ProbabilityTheory.HasLaw (γ P₁ P₂ 0) (ProbabilityTheory.expMeasure (σsq / P₁)) ℙ)
    (hlaw₁ : ∀ P₁ P₂, 0 < P₁ → 0 < P₂ →
      ProbabilityTheory.HasLaw (γ P₁ P₂ 1) (ProbabilityTheory.expMeasure (σsq / P₂)) ℙ) :
    (fun p : ℝ × ℝ ↦
      outageProb ℙ ![R₁, R₂] (γ p.1 p.2) - outageProbTwoAsymp p.1 p.2 σsq R₁ R₂)
      =o[Filter.atTop ×ˢ Filter.atTop]
    (fun p : ℝ × ℝ ↦ σsq ^ 2 / (p.1 * p.2)) := by
  refine (outageTwoExpr_isLittleO hσ hR₁ hR₂).congr' ?_ EventuallyEq.rfl
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
    with p ⟨hP₁, hP₂⟩
  rw [outageProb_two_eq_phiIntegral (hind p.1 p.2 hP₁ hP₂) hP₁ hP₂ hσ hR₁ hR₂
    (hlaw₀ p.1 p.2 hP₁ hP₂) (hlaw₁ p.1 p.2 hP₁ hP₂)]
  rfl

/-- Strict positivity of the leading high-SNR coefficient
`2 ^ (R₁ + R₂) * R₁ * log 2 - (2 ^ R₁ - 1)` for `0 < R₁` and `0 ≤ R₂`. -/
theorem two_rpow_mul_log_sub_pos {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 ≤ R₂) :
    0 < 2 ^ (R₁ + R₂) * R₁ * Real.log 2 - (2 ^ R₁ - 1) := by
  have ht : 0 < R₁ * Real.log 2 := mul_pos hR₁ (Real.log_pos (by norm_num))
  have hexp : (2 : ℝ) ^ R₁ = Real.exp (R₁ * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hlt : 1 - R₁ * Real.log 2 < Real.exp (-(R₁ * Real.log 2)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
  have hbase : 0 < 2 ^ R₁ * R₁ * Real.log 2 - (2 ^ R₁ - 1) := by
    have hid : 2 ^ R₁ * R₁ * Real.log 2 - (2 ^ R₁ - 1) =
        Real.exp (R₁ * Real.log 2) * (Real.exp (-(R₁ * Real.log 2)) - (1 - R₁ * Real.log 2)) := by
      rw [hexp, mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    rw [hid]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)
  have hmono : (2 : ℝ) ^ R₁ ≤ 2 ^ (R₁ + R₂) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hmul : 2 ^ R₁ * (R₁ * Real.log 2) ≤ 2 ^ (R₁ + R₂) * (R₁ * Real.log 2) :=
    mul_le_mul_of_nonneg_right hmono ht.le
  linarith

/-- Two-round XP-HARQ achieves diversity order `2` in the high-SNR limit. -/
theorem hasDiversityOrder_outageProb_two
    {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ → Fin 2 → Ω → ℝ)
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 ≤ R₂)
    (hind : ∀ γbar, 0 < γbar → ProbabilityTheory.iIndepFun (γ γbar) ℙ)
    (hlaw : ∀ γbar, 0 < γbar →
      ∀ k : Fin 2, ProbabilityTheory.HasLaw (γ γbar k) (ProbabilityTheory.expMeasure γbar⁻¹) ℙ) :
    HasDiversityOrder (fun γbar ↦ outageProb ℙ ![R₁, R₂] (γ γbar)) 2 := by
  let Pout : ℝ → ℝ := fun γbar ↦ outageProb ℙ ![R₁, R₂] (γ γbar)
  let c₀ : ℝ := 2 ^ (R₁ + R₂) * R₁ * Real.log 2 - (2 ^ R₁ - 1)
  have hc₀ : 0 < c₀ := two_rpow_mul_log_sub_pos hR₁ hR₂
  let σsq : ℝ := 1
  have hσ : 0 < σsq := zero_lt_one
  have hdiag : Tendsto (fun γbar : ℝ ↦ (σsq * γbar, σsq * γbar)) atTop (atTop ×ˢ atTop) :=
    (tendsto_id.const_mul_atTop hσ).prodMk (tendsto_id.const_mul_atTop hσ)
  have hlo : (fun γbar : ℝ ↦ Pout γbar - c₀ * γbar⁻¹ ^ 2)
      =o[atTop] (fun γbar : ℝ ↦ γbar⁻¹ ^ 2) := by
    have hcomp := (outageTwoExpr_isLittleO hσ hR₁.le hR₂).comp_tendsto hdiag
    refine hcomp.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γbar hγ
      have hP : 0 < σsq * γbar := mul_pos hσ hγ
      have hrate : σsq / (σsq * γbar) = γbar⁻¹ := by
        field_simp [hσ.ne', hγ.ne']
      have hpout : Pout γbar = outageTwoExpr (σsq * γbar) (σsq * γbar) σsq R₁ R₂ := by
        dsimp [Pout, outageTwoExpr]
        exact outageProb_two_eq_phiIntegral (hind γbar hγ) hP hP hσ hR₁.le hR₂
          (by simpa [hrate] using hlaw γbar hγ 0) (by simpa [hrate] using hlaw γbar hγ 1)
      have hasymp : outageProbTwoAsymp (σsq * γbar) (σsq * γbar) σsq R₁ R₂ = c₀ * γbar⁻¹ ^ 2 := by
        dsimp [outageProbTwoAsymp, c₀]
        field_simp [hσ.ne', hγ.ne']
      dsimp only [Function.comp_apply]
      rw [hpout, hasymp]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γbar hγ
      dsimp only [Function.comp_apply]
      field_simp [hσ.ne', hγ.ne']
  let q : ℝ → ℝ := fun γbar ↦ Pout γbar / (c₀ * γbar⁻¹ ^ 2)
  have hq : Tendsto q atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.bound (half_pos (mul_pos hε hc₀)))
    refine ⟨max N 1, fun γbar hγ ↦ ?_⟩
    have hγN : N ≤ γbar := (le_max_left N 1).trans hγ
    have hγ1 : 1 ≤ γbar := (le_max_right N 1).trans hγ
    have hγ0 : 0 < γbar := zero_lt_one.trans_le hγ1
    have hden_pos : 0 < c₀ * γbar⁻¹ ^ 2 := by positivity
    have hq_sub : q γbar - 1 = (Pout γbar - c₀ * γbar⁻¹ ^ 2) / (c₀ * γbar⁻¹ ^ 2) := by
      dsimp [q]
      field_simp [hden_pos.ne']
    rw [Real.dist_eq, hq_sub, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
    have hbound : |Pout γbar - c₀ * γbar⁻¹ ^ 2| ≤ (ε * c₀ / 2) * γbar⁻¹ ^ 2 := by
      have h := hN γbar hγN
      simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ γbar⁻¹ ^ 2)] using h
    have hpos_prod : 0 < ε * (c₀ * γbar⁻¹ ^ 2) := mul_pos hε hden_pos
    calc
      |Pout γbar - c₀ * γbar⁻¹ ^ 2| ≤ (ε * c₀ / 2) * γbar⁻¹ ^ 2 := hbound
      _ = (ε * (c₀ * γbar⁻¹ ^ 2)) / 2 := by ring
      _ < ε * (c₀ * γbar⁻¹ ^ 2) := half_lt_self hpos_prod
  have hlog_q : Tendsto (fun γbar : ℝ ↦ Real.log (q γbar)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at h
    exact h
  have hdiv_tend : Tendsto (fun γbar : ℝ ↦ (Real.log (q γbar) + Real.log c₀) / Real.log γbar)
      atTop (𝓝 0) :=
    (hlog_q.add tendsto_const_nhds).div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun γbar : ℝ ↦ 2 - (Real.log (q γbar) + Real.log c₀) / Real.log γbar)
      atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.sub hdiv_tend
  rw [hasDiversityOrder_def]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hq.eventually (Ioi_mem_nhds zero_lt_one)]
    with γbar hγ1 hq0
  have hγ0 : 0 < γbar := zero_lt_one.trans hγ1
  have hlogγ : Real.log γbar ≠ 0 := (Real.log_pos hγ1).ne'
  have hpout_eq : Pout γbar = q γbar * (c₀ * (γbar⁻¹) ^ 2) := by
    dsimp [q]
    field_simp [hc₀.ne', hγ0.ne']
  have hlog_pout : Real.log (Pout γbar) =
      Real.log (q γbar) + Real.log c₀ - 2 * Real.log γbar := by
    rw [hpout_eq, Real.log_mul (mem_Ioi.mp hq0).ne' (by positivity),
      Real.log_mul hc₀.ne' (by positivity), Real.log_pow, Real.log_inv]
    ring
  rw [hlog_pout]
  field_simp [hlogγ]
  ring

/-- The diversity order of two-round XP-HARQ in the high-SNR limit equals `2`. -/
theorem diversityOrder_outageProb_two
    {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ → Fin 2 → Ω → ℝ)
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 ≤ R₂)
    (hind : ∀ γbar, 0 < γbar → ProbabilityTheory.iIndepFun (γ γbar) ℙ)
    (hlaw : ∀ γbar, 0 < γbar →
      ∀ k : Fin 2, ProbabilityTheory.HasLaw (γ γbar k) (ProbabilityTheory.expMeasure γbar⁻¹) ℙ) :
    diversityOrder (fun γbar ↦ outageProb ℙ ![R₁, R₂] (γ γbar)) = 2 :=
  (hasDiversityOrder_outageProb_two γ hR₁ hR₂ hind hlaw).diversityOrder_eq

/-- Canonical Rayleigh-fading instantiation certifying joint satisfiability of the two-round
XP-HARQ diversity-order hypotheses on `canonicalRayleighMeasure 2 (fun _ ↦ 1) 1`. -/
theorem diversityOrder_outageProb_two_canonical {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 ≤ R₂) :
    diversityOrder
      (fun γbar ↦ outageProb (canonicalRayleighMeasure 2 (fun _ ↦ 1) 1) ![R₁, R₂]
        (fun k (ω : Fin 2 → ℝ) ↦ γbar * ω k)) = 2 := by
  let ℙ := canonicalRayleighMeasure 2 (fun _ ↦ 1) 1
  have _ : IsProbabilityMeasure ℙ :=
    isProbabilityMeasure_canonicalRayleighMeasure (fun _ ↦ zero_lt_one) zero_lt_one
  refine diversityOrder_outageProb_two (fun γbar (k : Fin 2) (ω : Fin 2 → ℝ) ↦ γbar * ω k)
    hR₁ hR₂ ?_ ?_
  · intro γbar _
    exact (iIndepFun_canonicalRayleighMeasure (fun _ ↦ zero_lt_one) zero_lt_one).comp
      (fun _ x ↦ γbar * x) (fun _ ↦ by fun_prop)
  · intro γbar hγbar k
    have hbase := hasLaw_canonicalRayleighMeasure (fun _ ↦ zero_lt_one) zero_lt_one k
    rw [div_one] at hbase
    have hmul : ProbabilityTheory.HasLaw (fun x : ℝ ↦ γbar * x)
        ((ProbabilityTheory.expMeasure 1).map (fun x : ℝ ↦ γbar * x))
        (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.hasLaw_map (by fun_prop)
    have hcomp := hmul.comp hbase
    rw [TauCeti.Probability.expMeasure_map_const_mul hγbar, one_div] at hcomp
    exact hcomp

end AsymptoticAnalysis

end

end Papers.arxiv_2209_12785
