module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asterios Tsiourvas, Wei Sun, Georgia
   Perakis, "Causal LLM Routing: End-to-End Regret Minimization from Observational Data",
   arXiv:2505.16037 (v1), https://arxiv.org/abs/2505.16037v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16037.CausalEstimation
public import Papers.arxiv_2505_16037.ClassificationBound
public import Papers.arxiv_2505_16037.HeterogeneousCost
public import Papers.arxiv_2505_16037.SoftmaxRegret

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# End-to-End Causal Routing Integration

Integrates counterfactual utility identification (`CausalEstimation`), classification-based and
softmax-weighted regret minimization (`ClassificationBound`, `SoftmaxRegret`), and interval-based
heterogeneous cost-preference routing (`HeterogeneousCost`) into unified end-to-end theorems and
a concrete three-model confounded observational routing system, formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2505_16037.doublyRobust_deployedGrid_zero_populationRegret`: under conditional
  ignorability, strong overlap, coordinatewise measurability of conditional-mean accuracy and cost,
  and single-nuisance correctness at each treatment arm, deploying `deployedGridScores` over an
  ordered cost grid $\Lambda$ achieves zero true conditional-mean `populationRegret` and recovers
  the true counterfactual expected utility across every $\lambda \in [\Lambda_0, \Lambda_m]$.
- `Papers.arxiv_2505_16037.doublyRobust_softmaxGrad_eventually_zero_populationRegret`: on a
  discrete query space covered by sampled queries with uniquely optimal conditional-mean
  treatments, gradient descent `empiricalSoftmaxGradIter` eventually achieves zero
  `populationRegret` and recovers the true optimal counterfactual expected utility identified via
  `doublyRobustEstimator`.
- `Papers.arxiv_2505_16037.exists_endToEnd_three_model_causal_routing`: joint intended-domain
  instantiation on a three-model (`Fin 3`), two-query (`Bool`) confounded observational probability
  space with historical treatment logging and exogenous outcome noise simultaneously inhabiting
  conditional ignorability, strong overlap and positive propensity support, single-nuisance doubly
  robust counterfactual identification, simplex $\ell_1$-Lipschitz continuity and the cross-entropy
  regret upper bound, softmax surrogate convergence and one-hot optimal concentration, eventual
  zero population regret under softmax gradient descent, and exact zero population and empirical
  regret across a multi-interval cost grid.

## Source correspondence

In `neurips_2024.tex` (`arXiv:2505.16037v1`):
- End-to-end synthesis of Section 2.2 (lines 205–310), Section 2.3 (lines 361–398), and Section 3
  (lines 406–541).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_16037

open Convexity Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

section EndToEndPipeline

variable {Ω X T : Type*}

/-- **End-to-end causal heterogeneous-cost deployment theorem**: suppose potential accuracy and
cost satisfy conditional ignorability with measurable conditional means `a₀, c₀ : X → T → ℝ` so
the conditional mean utility at cost sensitivity `lam` is `costAwareUtility a₀ c₀ lam`. When each
grid router `f_ind i` matches `costAwareUtility a₀ c₀ (Λ i)`, each interval router `f_joint j` is
`twoModelInterpolator`, and `doublyRobustEstimator` has at least one correctly specified nuisance
per arm, the greedy deployed router over `deployedGridScores` achieves zero `populationRegret` and
its expected counterfactual utility is exactly identified by `doublyRobustEstimator` for every
`lam ∈ Set.Icc (Λ 0) (Λ (Fin.last m))`. -/
theorem doublyRobust_deployedGrid_zero_populationRegret [Fintype T] [Nonempty T] [LinearOrder T]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSingletonClass T] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : ℕ} {Λ : Fin (m + 1) → ℝ} (hΛ : StrictMono Λ)
    {a₀ c₀ : X → T → ℝ} (ha₀_meas : ∀ t : T, Measurable (fun x ↦ a₀ x t))
    (hc₀_meas : ∀ t : T, Measurable (fun x ↦ c₀ x t))
    {f_ind : Fin (m + 1) → X → T → ℝ} {f_joint : Fin m → X → ℝ → T → ℝ}
    (h_ind : ∀ i : Fin (m + 1), f_ind i = costAwareUtility a₀ c₀ (Λ i))
    (h_joint : ∀ j : Fin m,
      f_joint j =
        twoModelInterpolator (Λ j.castSucc) (Λ j.succ) (f_ind j.castSucc) (f_ind j.succ))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (Λ 0) (Λ (Fin.last m)))
    {rHat pHat : X → T → ℝ} {X_rv : Ω → X} (hX : Measurable X_rv)
    {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ t : T, Measurable (fun ω ↦ Ypot ω t))
    (hY_int : ∀ t : T, Integrable (fun ω ↦ Ypot ω t) μ)
    (hr₀ : ∀ t : T,
      μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ]
        fun ω ↦ costAwareUtility a₀ c₀ lam (X_rv ω) t)
    (hr_meas : ∀ t : T, Measurable (fun x ↦ rHat x t))
    (hr_int : ∀ t : T, Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : ∀ t : T, Measurable (fun x ↦ pHat x t))
    {δ : ℝ} (hδ : 0 < δ) (hp_lb : ∀ x t, δ ≤ pHat x t)
    (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot)
    (hSpec : ∀ t : T, (truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pHat (X_rv ω) t) ∨
      (μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rHat (X_rv ω) t)) :
    let pol : X → T :=
      fun q ↦ optimalTreatment (fun x' ↦ deployedGridScores Λ f_ind f_joint x' lam) q
    populationRegret μ X_rv (costAwareUtility a₀ c₀ lam) pol = 0 ∧
      ∫ ω, Ypot ω (pol (X_rv ω)) ∂μ =
        ∫ ω, optimalUtility (costAwareUtility a₀ c₀ lam) (X_rv ω) ∂μ ∧
      ∫ ω, doublyRobustEstimator rHat pHat X_rv A Ypot ω (pol (X_rv ω)) ∂μ =
        ∫ ω, optimalUtility (costAwareUtility a₀ c₀ lam) (X_rv ω) ∂μ := by
  intro pol
  have hscore : (fun x' ↦ deployedGridScores Λ f_ind f_joint x' lam) =
      costAwareUtility a₀ c₀ lam := by
    ext x' t
    exact congrFun
      ((deployedGridScores_optimal_everywhere hΛ h_ind h_joint hlam (Fin.elim0 : Fin 0 → X)).1 x') t
  have hpol_eq : pol = optimalTreatment (costAwareUtility a₀ c₀ lam) := by
    ext q
    simp [pol, hscore]
  have hPol_meas : Measurable pol := by
    rw [hpol_eq]
    refine measurable_optimalTreatment fun t ↦ ?_
    simp only [costAwareUtility_apply]
    exact (ha₀_meas t).sub (measurable_const.mul (hc₀_meas t))
  have hreg0 : populationRegret μ X_rv (costAwareUtility a₀ c₀ lam) pol = 0 := by
    rw [hpol_eq]
    exact populationRegret_optimalTreatment μ X_rv (costAwareUtility a₀ c₀ lam)
  have hdr_reg := populationRegret_eq_sub_integral_doublyRobustEstimator hX hA hY_meas hY_int hr₀
    hr_meas hr_int hp_meas hδ hp_lb hIgn hSpec hPol_meas
  have hdr_val : ∫ ω, doublyRobustEstimator rHat pHat X_rv A Ypot ω (pol (X_rv ω)) ∂μ =
      ∫ ω, optimalUtility (costAwareUtility a₀ c₀ lam) (X_rv ω) ∂μ := by
    linarith [hreg0, hdr_reg]
  have hpot_val : ∫ ω, Ypot ω (pol (X_rv ω)) ∂μ =
      ∫ ω, optimalUtility (costAwareUtility a₀ c₀ lam) (X_rv ω) ∂μ := by
    rw [← integral_policyUtility_doublyRobustEstimator_eq hX hA hY_meas hY_int hr_meas hr_int
      hp_meas hδ hp_lb hIgn hSpec hPol_meas]
    exact hdr_val
  exact ⟨hreg0, hpot_val, hdr_val⟩

/-- **End-to-end softmax surrogate optimization to population optimality**: when every query in `X`
appears in the training sample `xs : Fin n → X` (`Function.Surjective xs`) with uniquely optimal
conditional-mean treatment, gradient descent `empiricalSoftmaxGradIter` eventually learns a
policy achieving zero true `populationRegret` whose counterfactual expected value matches the
doubly robust estimator. -/
theorem doublyRobust_softmaxGrad_eventually_zero_populationRegret [Fintype T] [Nonempty T]
    [LinearOrder T] [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    {n : ℕ} {xs : Fin n → X} (hsurj : Function.Surjective xs) {r₀ f₀ rHat pHat : X → T → ℝ}
    {tStar : X → T} (htStar : ∀ q : X, IsUniqueOptimalTreatment r₀ q (tStar q))
    {X_rv : Ω → X} (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A)
    {Ypot : Ω → T → ℝ} (hY_meas : ∀ t : T, Measurable (fun ω ↦ Ypot ω t))
    (hY_int : ∀ t : T, Integrable (fun ω ↦ Ypot ω t) μ)
    (hr₀ : ∀ t : T, μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ r₀ (X_rv ω) t)
    (hr_meas : ∀ t : T, Measurable (fun x ↦ rHat x t))
    (hr_int : ∀ t : T, Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : ∀ t : T, Measurable (fun x ↦ pHat x t))
    {δ : ℝ} (hδ : 0 < δ) (hp_lb : ∀ x t, δ ≤ pHat x t)
    (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot)
    (hSpec : ∀ t : T, (truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pHat (X_rv ω) t) ∨
      (μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rHat (X_rv ω) t)) :
    ∀ᶠ k in atTop,
      let pol_k : X → T := optimalTreatment (empiricalSoftmaxGradIter τ η xs r₀ f₀ k)
      populationRegret μ X_rv r₀ pol_k = 0 ∧
        ∫ ω, doublyRobustEstimator rHat pHat X_rv A Ypot ω (pol_k (X_rv ω)) ∂μ =
          ∫ ω, optimalUtility r₀ (X_rv ω) ∂μ := by
  have hev := eventually_optimalTreatment_empiricalSoftmaxGradIter hτ hη xs r₀ f₀
    (tStar := fun i ↦ tStar (xs i)) (fun i ↦ htStar (xs i))
  filter_upwards [hev] with k hk
  intro pol_k
  have hpol_opt : ∀ q : X, IsOptimalTreatment r₀ q (pol_k q) := by
    intro q
    obtain ⟨i, rfl⟩ := hsurj q
    change IsOptimalTreatment r₀ (xs i)
      (optimalTreatment (empiricalSoftmaxGradIter τ η xs r₀ f₀ k) (xs i))
    rw [hk.1 i]
    exact (htStar (xs i)).isOptimalTreatment
  have hreg0 : populationRegret μ X_rv r₀ pol_k = 0 :=
    populationRegret_eq_zero_of_isOptimalTreatment μ X_rv r₀ hpol_opt
  have hdr := populationRegret_eq_sub_integral_doublyRobustEstimator (f := pol_k) hX hA hY_meas
    hY_int hr₀ hr_meas hr_int hp_meas hδ hp_lb hIgn hSpec Measurable.of_discrete
  exact ⟨hreg0, by linarith⟩

/-! ### Three-model confounded causal routing witness -/

private abbrev ThreeModelSample := Bool × Fin 4 × Bool

private noncomputable def threeModelMeasure : Measure ThreeModelSample :=
  (16 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureThreeModelMeasure :
    IsProbabilityMeasure threeModelMeasure := by
  constructor
  have huniv : (Set.univ : Set ThreeModelSample).encard = 16 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    decide
  rw [threeModelMeasure, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem threeModelMeasure_singleton (ω : ThreeModelSample) :
    threeModelMeasure {ω} = (16 : ℝ≥0∞)⁻¹ := by
  rw [threeModelMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem integral_threeModelMeasure (g : ThreeModelSample → ℝ) :
    ∫ ω, g ω ∂threeModelMeasure =
      (g (false, 0, false) + g (false, 0, true) + g (false, 1, false) + g (false, 1, true) +
        g (false, 2, false) + g (false, 2, true) + g (false, 3, false) + g (false, 3, true) +
        g (true, 0, false) + g (true, 0, true) + g (true, 1, false) + g (true, 1, true) +
        g (true, 2, false) + g (true, 2, true) + g (true, 3, false) + g (true, 3, true)) / 16 := by
  rw [integral_fintype (f := g) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, measureReal_def,
    threeModelMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private abbrev e2eQuery : ThreeModelSample → Bool := Prod.fst

private def e2eAssign (ω : ThreeModelSample) : Fin 3 :=
  if ω.1 then (if ω.2.1 = 0 then 0 else if ω.2.1 = 1 then 1 else 2)
  else (if ω.2.1 = 0 then 2 else if ω.2.1 = 1 then 1 else 0)

private noncomputable def e2eAcc (b : Bool) : Fin 3 → ℝ :=
  if b then ![6, 5, 9 / 2] else ![5, 9 / 2, 3]

private noncomputable def e2eCost (_ : Bool) : Fin 3 → ℝ :=
  ![2, 1, 0]

private noncomputable def e2ePotential (lam : ℝ) (ω : ThreeModelSample) (t : Fin 3) : ℝ :=
  costAwareUtility e2eAcc e2eCost lam ω.1 t + (if ω.2.2 then 1 else -1)

private noncomputable def e2eTrueProp (b : Bool) (t : Fin 3) : ℝ :=
  if b then ![1 / 4, 1 / 4, 1 / 2] t else ![1 / 2, 1 / 4, 1 / 4] t

private theorem e2e_condExp_fiber_bool (φ : ThreeModelSample → ℝ) (cand : Bool → ℝ)
    (hfiber : ∀ b : Bool,
      ∫ ω in e2eQuery ⁻¹' {b}, cand (e2eQuery ω) ∂threeModelMeasure =
        ∫ ω in e2eQuery ⁻¹' {b}, φ ω ∂threeModelMeasure) :
    (fun ω ↦ cand (e2eQuery ω)) =ᵐ[threeModelMeasure]
      threeModelMeasure[φ | covariateSigma e2eQuery] := by
  have hcand_sm :
      StronglyMeasurable[MeasurableSpace.comap e2eQuery inferInstance]
        (fun ω ↦ cand (e2eQuery ω)) :=
    (Measurable.of_discrete.comp (comap_measurable e2eQuery)).stronglyMeasurable
  rw [covariateSigma_def]
  exact TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (X := e2eQuery) measurable_fst Integrable.of_finite Integrable.of_finite
    hcand_sm.aestronglyMeasurable hfiber

private theorem e2e_truePropensity_ae_eq (t : Fin 3) :
    truePropensity threeModelMeasure e2eQuery e2eAssign t =ᵐ[threeModelMeasure]
      fun ω ↦ e2eTrueProp (e2eQuery ω) t := by
  rw [truePropensity_def]
  symm
  refine e2e_condExp_fiber_bool (treatmentIndicator e2eAssign t)
    (fun x ↦ e2eTrueProp x t) fun b ↦ ?_
  have hmb : MeasurableSet (e2eQuery ⁻¹' {b}) := measurable_fst (measurableSet_singleton b)
  rw [← integral_indicator hmb, ← integral_indicator hmb, integral_threeModelMeasure,
    integral_threeModelMeasure]
  fin_cases t <;> cases b <;> simp [e2eQuery, e2eAssign, e2eTrueProp] <;> norm_num

private theorem e2e_condExp_potential_ae_eq (lam : ℝ) (t : Fin 3) :
    threeModelMeasure[fun ω ↦ e2ePotential lam ω t | covariateSigma e2eQuery] =ᵐ[threeModelMeasure]
      fun ω ↦ costAwareUtility e2eAcc e2eCost lam (e2eQuery ω) t := by
  symm
  refine e2e_condExp_fiber_bool (fun ω ↦ e2ePotential lam ω t)
    (fun x ↦ costAwareUtility e2eAcc e2eCost lam x t) fun b ↦ ?_
  have hmb : MeasurableSet (e2eQuery ⁻¹' {b}) := measurable_fst (measurableSet_singleton b)
  rw [← integral_indicator hmb, ← integral_indicator hmb, integral_threeModelMeasure,
    integral_threeModelMeasure]
  fin_cases t <;> cases b <;> simp [e2eQuery, e2ePotential] <;> ring

private theorem e2e_isConditionallyIgnorable (lam : ℝ) :
    IsConditionallyIgnorable threeModelMeasure e2eQuery measurable_fst e2eAssign
      (e2ePotential lam) := by
  rw [isConditionallyIgnorable_iff,
    condIndepFun_iff_condIndep (covariateSigma e2eQuery) (covariateSigma_le measurable_fst)
      e2eAssign (e2ePotential lam) threeModelMeasure]
  let projA : ThreeModelSample → Bool × Fin 4 := fun ω ↦ (ω.1, ω.2.1)
  let projY : ThreeModelSample → Bool × Bool := fun ω ↦ (ω.1, ω.2.2)
  have hprojA_meas : Measurable projA :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hprojY_meas : Measurable projY :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hA_le : MeasurableSpace.comap e2eAssign inferInstance ≤
      MeasurableSpace.comap projA inferInstance := by
    have hfac : e2eAssign =
        (fun p : Bool × Fin 4 ↦
          if p.1 then (if p.2 = 0 then (0 : Fin 3) else if p.2 = 1 then 1 else 2)
          else (if p.2 = 0 then 2 else if p.2 = 1 then 1 else 0)) ∘ projA := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hY_le : MeasurableSpace.comap (e2ePotential lam) inferInstance ≤
      MeasurableSpace.comap projY inferInstance := by
    have hfac : e2ePotential lam =
        (fun (p : Bool × Bool) (t : Fin 3) ↦
          costAwareUtility e2eAcc e2eCost lam p.1 t + (if p.2 then 1 else -1)) ∘ projY := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete).comap_le)
  have hCI : CondIndep (covariateSigma e2eQuery) (MeasurableSpace.comap projA inferInstance)
      (MeasurableSpace.comap projY inferInstance) (covariateSigma_le measurable_fst)
      threeModelMeasure := by
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hprojA_meas.comap_le
      (covariateSigma_le measurable_fst) hprojY_meas.comap_le ?_
    rintro H ⟨B, _, rfl⟩
    classical
    let g : Bool → ℝ := fun x ↦
      ((if (x, false) ∈ B then (1 : ℝ) else 0) + (if (x, true) ∈ B then 1 else 0)) / 2
    have hsup_eq : MeasurableSpace.comap projA inferInstance ⊔ covariateSigma e2eQuery =
        MeasurableSpace.comap projA inferInstance := by
      refine sup_eq_left.mpr ?_
      have hq : e2eQuery = Prod.fst ∘ projA := rfl
      rw [covariateSigma_def, hq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    rw [hsup_eq]
    have hg_mG : (fun ω ↦ g (e2eQuery ω)) =ᵐ[threeModelMeasure]
        threeModelMeasure[(projY ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          covariateSigma e2eQuery] := by
      refine e2e_condExp_fiber_bool _ g fun b ↦ ?_
      have hmb : MeasurableSet (e2eQuery ⁻¹' {b}) :=
        measurable_fst (measurableSet_singleton b)
      rw [← integral_indicator hmb, ← integral_indicator hmb, integral_threeModelMeasure,
        integral_threeModelMeasure]
      cases b <;> simp [e2eQuery, projY, g, Set.indicator_apply] <;> ring
    have hg_mA : (fun ω ↦ g (e2eQuery ω)) =ᵐ[threeModelMeasure]
        threeModelMeasure[(projY ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap projA inferInstance] := by
      have hsm : StronglyMeasurable[MeasurableSpace.comap projA inferInstance]
          (fun ω ↦ g (e2eQuery ω)) := by
        have hq : (fun ω ↦ g (e2eQuery ω)) = (g ∘ Prod.fst) ∘ projA := rfl
        rw [hq]
        exact (Measurable.of_discrete.comp (comap_measurable projA)).stronglyMeasurable
      refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
        hprojA_meas Integrable.of_finite Integrable.of_finite hsm.aestronglyMeasurable ?_
      rintro ⟨b, u⟩
      have hmbu : MeasurableSet (projA ⁻¹' {(b, u)}) :=
        hprojA_meas (measurableSet_singleton (b, u))
      rw [← integral_indicator hmbu, ← integral_indicator hmbu, integral_threeModelMeasure,
        integral_threeModelMeasure]
      fin_cases u <;> cases b <;> simp [e2eQuery, projA, projY, g, Set.indicator_apply]
    exact hg_mA.symm.trans hg_mG
  exact condIndep_of_condIndep_of_le_left (condIndep_of_condIndep_of_le_right hCI hY_le) hA_le

/-- **Unified three-model causal routing instantiation**: there exists a non-degenerate three-model
(`Fin 3`), two-query (`Bool`) confounded observational routing system on a probability space
`(Ω, μ)` with measurable covariate `X_rv : Ω → Bool`, confounded historical treatment assignment
`A : Ω → Fin 3`, noisy potential utilities `Ypot : ℝ → Ω → Fin 3 → ℝ`, nonnegative conditional-mean
accuracy and cost schedules `a, c ≥ 0`, and cost grid `Λ = ![0, 1, 2]` simultaneously satisfying:
1. `IsConditionallyIgnorable`, `HasStrongOverlap` (`δ = 1 / 4`), `HasPositiveSupport`, and
   single-nuisance `doublyRobustEstimator` identification under both misspecified outcome
   regression (`rWrong = 0`) and misspecified propensity (`pWrong = 1 / 3`);
2. Distinct uniquely optimal models across cost regimes (`0` at `lam = 0`, `1` at `lam = 1`, `2` at
   `lam = 2` on `false`) and genuinely query-dependent optimal routing at `lam = 1` (`1` on
   `false`, `2` on `true`);
3. `IsSimplexL1Lipschitz` (`L = 9 / 2`) and the cross-entropy regret bound
   `softmaxSurrogateRegret_le_crossEntropy_bound` with strictly positive initial surrogate regret;
4. Global convergence of `empiricalSoftmaxGradIter` to zero surrogate regret, one-hot optimal
   concentration (`proposition_2_softmax_concentration`), and eventual zero `populationRegret` with
   doubly robust value identification (`doublyRobust_softmaxGrad_eventually_zero_populationRegret`);
5. Zero `populationRegret`, zero `empiricalRegret`, and exact doubly robust counterfactual value
   identification across every `lam ∈ Set.Icc 0 2` via `deployedGridScores` and
   `twoModelInterpolator` (`doublyRobust_deployedGrid_zero_populationRegret`). -/
theorem exists_endToEnd_three_model_causal_routing :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X_rv : Ω → Bool) (hX : Measurable X_rv) (A : Ω → Fin 3)
      (Ypot : ℝ → Ω → Fin 3 → ℝ) (Λ : Fin 3 → ℝ) (a c pTrue rWrong pWrong : Bool → Fin 3 → ℝ)
      (xs : Fin 2 → Bool) (f_ind : Fin 3 → Bool → Fin 3 → ℝ)
      (f_joint : Fin 2 → Bool → ℝ → Fin 3 → ℝ),
      StrictMono Λ ∧
      Function.Surjective xs ∧
      (∀ x t, 0 ≤ a x t ∧ 0 ≤ c x t) ∧
      (∀ lam : ℝ, IsConditionallyIgnorable μ X_rv hX A (Ypot lam)) ∧
      HasStrongOverlap μ X_rv A (1 / 4) ∧
      HasPositiveSupport μ X_rv A ∧
      (∀ x t, (1 / 4 : ℝ) ≤ pTrue x t ∧ (1 / 4 : ℝ) ≤ pWrong x t) ∧
      (∀ t : Fin 3, truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pTrue (X_rv ω) t) ∧
      (∀ (lam : ℝ) (t : Fin 3),
        μ[fun ω ↦ Ypot lam ω t | covariateSigma X_rv] =ᵐ[μ]
          fun ω ↦ costAwareUtility a c lam (X_rv ω) t) ∧
      (∀ lam : ℝ,
        ¬ (μ[fun ω ↦ Ypot lam ω 2 | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rWrong (X_rv ω) 2)) ∧
      ¬ (truePropensity μ X_rv A 0 =ᵐ[μ] fun ω ↦ pWrong (X_rv ω) 0) ∧
      (∀ (lam : ℝ) (t : Fin 3), Integrable (fun ω ↦ Ypot lam ω t) μ) ∧
      (∀ i : Fin 3, f_ind i = costAwareUtility a c (Λ i)) ∧
      (∀ j : Fin 2,
        f_joint j =
          twoModelInterpolator (Λ j.castSucc) (Λ j.succ) (f_ind j.castSucc) (f_ind j.succ)) ∧
      (∀ (lam : ℝ) (t : Fin 3),
        ∫ ω, doublyRobustEstimator rWrong pTrue X_rv A (Ypot lam) ω t ∂μ =
          ∫ ω, Ypot lam ω t ∂μ ∧
        ∫ ω, doublyRobustEstimator (costAwareUtility a c lam) pWrong X_rv A (Ypot lam) ω t ∂μ =
          ∫ ω, Ypot lam ω t ∂μ) ∧
      optimalTreatment (costAwareUtility a c 0) false = 0 ∧
      optimalTreatment (costAwareUtility a c 1) false = 1 ∧
      optimalTreatment (costAwareUtility a c 1) true = 2 ∧
      optimalTreatment (costAwareUtility a c 2) false = 2 ∧
      (∀ i : Fin 2, IsSimplexL1Lipschitz (costAwareUtility a c 1 (xs i)) (9 / 2)) ∧
      0 < softmaxSurrogateRegret 1 xs (costAwareUtility a c 1) (fun _ _ ↦ 0) ∧
      softmaxSurrogateRegret 1 xs (costAwareUtility a c 1) (fun _ _ ↦ 0) ≤
        (9 / 2) * ((2 : ℝ)⁻¹ * ∑ i : Fin 2,
          √(2 * oneHotCrossEntropy
            (optimalTreatment (costAwareUtility a c 1) (xs i))
            (tempSoftmax 1 (fun _ : Fin 3 ↦ (0 : ℝ))))) ∧
      Tendsto
        (fun k ↦ softmaxSurrogateRegret 1 xs (costAwareUtility a c 1)
          (empiricalSoftmaxGradIter 1 1 xs (costAwareUtility a c 1) (fun _ _ ↦ 0) k))
        atTop (nhds 0) ∧
      (∀ (i : Fin 2) (t : Fin 3),
        Tendsto
          (fun k ↦ (tempSoftmax 1
            (empiricalSoftmaxGradIter 1 1 xs (costAwareUtility a c 1) (fun _ _ ↦ 0) k
              (xs i))).weights t)
          atTop
          (nhds ((StdSimplex.single (R := ℝ)
            (optimalTreatment (costAwareUtility a c 1) (xs i))).weights t))) ∧
      (∀ᶠ k in atTop,
        let pol_k : Bool → Fin 3 :=
          optimalTreatment
            (empiricalSoftmaxGradIter 1 1 xs (costAwareUtility a c 1) (fun _ _ ↦ 0) k)
        populationRegret μ X_rv (costAwareUtility a c 1) pol_k = 0 ∧
          ∫ ω, doublyRobustEstimator rWrong pTrue X_rv A (Ypot 1) ω (pol_k (X_rv ω)) ∂μ =
            ∫ ω, optimalUtility (costAwareUtility a c 1) (X_rv ω) ∂μ) ∧
      ∀ lam ∈ Set.Icc (Λ 0) (Λ (Fin.last 2)),
        let pol : Bool → Fin 3 :=
          fun q ↦ optimalTreatment (fun x' ↦ deployedGridScores Λ f_ind f_joint x' lam) q
        empiricalRegret xs (costAwareUtility a c lam) pol = 0 ∧
          populationRegret μ X_rv (costAwareUtility a c lam) pol = 0 ∧
          ∫ ω, Ypot lam ω (pol (X_rv ω)) ∂μ =
            ∫ ω, optimalUtility (costAwareUtility a c lam) (X_rv ω) ∂μ ∧
          ∫ ω, doublyRobustEstimator rWrong pTrue X_rv A (Ypot lam) ω (pol (X_rv ω)) ∂μ =
            ∫ ω, optimalUtility (costAwareUtility a c lam) (X_rv ω) ∂μ := by
  let Λ : Fin 3 → ℝ := ![0, 1, 2]
  let xs : Fin 2 → Bool := ![false, true]
  let rWrong : Bool → Fin 3 → ℝ := fun _ _ ↦ 0
  let pWrong : Bool → Fin 3 → ℝ := fun _ _ ↦ 1 / 3
  let f_ind : Fin 3 → Bool → Fin 3 → ℝ := fun i ↦ costAwareUtility e2eAcc e2eCost (Λ i)
  let f_joint : Fin 2 → Bool → ℝ → Fin 3 → ℝ := fun j ↦
    twoModelInterpolator (Λ j.castSucc) (Λ j.succ) (f_ind j.castSucc) (f_ind j.succ)
  have hΛ : StrictMono Λ := by
    intro i₁ i₂ hlt
    fin_cases i₁ <;> fin_cases i₂ <;> simp [Λ] at hlt ⊢
  have hsurj : Function.Surjective xs := by
    intro b
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hoverlap : HasStrongOverlap threeModelMeasure e2eQuery e2eAssign (1 / 4) := by
    rw [hasStrongOverlap_iff]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    filter_upwards [e2e_truePropensity_ae_eq t] with ω hω
    rw [hω]
    fin_cases t <;> cases hq : e2eQuery ω <;> simp [e2eTrueProp] <;> norm_num
  have hpTrue_lb : ∀ (x : Bool) (t : Fin 3), (1 / 4 : ℝ) ≤ e2eTrueProp x t := by
    intro x t
    fin_cases t <;> cases x <;> norm_num [e2eTrueProp]
  have hpWrong_lb : ∀ (x : Bool) (t : Fin 3), (1 / 4 : ℝ) ≤ pWrong x t := by
    intro _ _
    norm_num [pWrong]
  have hrWrong_mis : ∀ lam : ℝ,
      ¬ (threeModelMeasure[fun ω ↦ e2ePotential lam ω 2 | covariateSigma e2eQuery] =ᵐ[
          threeModelMeasure]
        fun ω ↦ rWrong (e2eQuery ω) 2) := by
    intro lam heq
    have hdiff := (e2e_condExp_potential_ae_eq lam 2).symm.trans heq
    have hnull : threeModelMeasure {(false, 0, false)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hdiff)
      have hω' : ω = (false, 0, false) := Set.mem_singleton_iff.mp hω
      subst hω'
      norm_num [e2eQuery, costAwareUtility_apply, e2eAcc, e2eCost, rWrong]
    rw [threeModelMeasure_singleton] at hnull
    norm_num at hnull
  have hpWrong_mis :
      ¬ (truePropensity threeModelMeasure e2eQuery e2eAssign 0 =ᵐ[threeModelMeasure]
        fun ω ↦ pWrong (e2eQuery ω) 0) := by
    intro heq
    have hdiff := (e2e_truePropensity_ae_eq 0).symm.trans heq
    have hnull : threeModelMeasure {(true, 0, false)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hdiff)
      have hω' : ω = (true, 0, false) := Set.mem_singleton_iff.mp hω
      subst hω'
      norm_num [e2eQuery, e2eTrueProp, pWrong]
    rw [threeModelMeasure_singleton] at hnull
    norm_num at hnull
  have hu₀_f : IsUniqueOptimalTreatment (costAwareUtility e2eAcc e2eCost 0) false 0 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction) <;> norm_num [e2eAcc, e2eCost, costAwareUtility_apply]
  have hu₁_f : IsUniqueOptimalTreatment (costAwareUtility e2eAcc e2eCost 1) false 1 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction) <;> norm_num [e2eAcc, e2eCost, costAwareUtility_apply]
  have hu₁_t : IsUniqueOptimalTreatment (costAwareUtility e2eAcc e2eCost 1) true 2 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction) <;> norm_num [e2eAcc, e2eCost, costAwareUtility_apply]
  have hu₂_f : IsUniqueOptimalTreatment (costAwareUtility e2eAcc e2eCost 2) false 2 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction) <;> norm_num [e2eAcc, e2eCost, costAwareUtility_apply]
  have hop₀_f : optimalTreatment (costAwareUtility e2eAcc e2eCost 0) false = 0 :=
    hu₀_f.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
  have hop₁_f : optimalTreatment (costAwareUtility e2eAcc e2eCost 1) false = 1 :=
    hu₁_f.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
  have hop₁_t : optimalTreatment (costAwareUtility e2eAcc e2eCost 1) true = 2 :=
    hu₁_t.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
  have hop₂_f : optimalTreatment (costAwareUtility e2eAcc e2eCost 2) false = 2 :=
    hu₂_f.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
  have htStar₁ : ∀ q : Bool,
      IsUniqueOptimalTreatment (costAwareUtility e2eAcc e2eCost 1) q
        (optimalTreatment (costAwareUtility e2eAcc e2eCost 1) q) := by
    intro q
    cases q
    · rw [hop₁_f]; exact hu₁_f
    · rw [hop₁_t]; exact hu₁_t
  have hLip : ∀ i : Fin 2,
      IsSimplexL1Lipschitz (costAwareUtility e2eAcc e2eCost 1 (xs i)) (9 / 2) := by
    intro i
    rw [isSimplexL1Lipschitz_iff]
    intro p q
    have hmax : maxAbsUtility (costAwareUtility e2eAcc e2eCost 1 (xs i)) ≤ 9 / 2 := by
      rw [maxAbsUtility_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ ?_
      fin_cases i <;> fin_cases t <;> norm_num [xs, e2eAcc, e2eCost, costAwareUtility_apply]
    exact (isSimplexL1Lipschitz_iff.mp
      (isSimplexL1Lipschitz_maxAbsUtility (costAwareUtility e2eAcc e2eCost 1 (xs i))) p q).trans
        (mul_le_mul_of_nonneg_right hmax (simplexL1Dist_nonneg p q))
  have hSurrPos :
      0 < softmaxSurrogateRegret 1 xs (costAwareUtility e2eAcc e2eCost 1) (fun _ _ ↦ 0) := by
    have hlt_f : simplexUtility (costAwareUtility e2eAcc e2eCost 1 false)
        (tempSoftmax 1 (fun _ : Fin 3 ↦ (0 : ℝ))) <
        optimalUtility (costAwareUtility e2eAcc e2eCost 1) false := by
      rw [simplexUtility_tempSoftmax_lt_optimalUtility_iff]
      exact ⟨0, 1, by norm_num [e2eAcc, e2eCost, costAwareUtility_apply]⟩
    have hle_t : simplexUtility (costAwareUtility e2eAcc e2eCost 1 true)
        (tempSoftmax 1 (fun _ : Fin 3 ↦ (0 : ℝ))) ≤
        optimalUtility (costAwareUtility e2eAcc e2eCost 1) true :=
      simplexUtility_le_optimalUtility (costAwareUtility e2eAcc e2eCost 1) true _
    rw [softmaxSurrogateRegret_eq_stochasticEmpiricalRegret, stochasticEmpiricalRegret_def,
      Fin.sum_univ_two]
    simp only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  refine ⟨ThreeModelSample, inferInstance, inferInstance, threeModelMeasure, inferInstance,
    e2eQuery, measurable_fst, e2eAssign, e2ePotential, Λ, e2eAcc, e2eCost, e2eTrueProp, rWrong,
    pWrong, xs, f_ind, f_joint, hΛ, hsurj, ?_, e2e_isConditionallyIgnorable, hoverlap,
    hoverlap.hasPositiveSupport, (fun x t ↦ ⟨hpTrue_lb x t, hpWrong_lb x t⟩),
    e2e_truePropensity_ae_eq, e2e_condExp_potential_ae_eq, hrWrong_mis, hpWrong_mis,
    (fun _ _ ↦ Integrable.of_finite), (fun _ ↦ rfl), (fun _ ↦ rfl), ?_, hop₀_f, hop₁_f,
    hop₁_t, hop₂_f, hLip, hSurrPos, ?_, ?_, ?_, ?_, ?_⟩
  · intro b t
    cases b <;> fin_cases t <;> norm_num [e2eAcc, e2eCost]
  · intro lam t
    refine ⟨?_, ?_⟩
    · exact integral_doublyRobustEstimator_eq_of_propensity_or_outcome measurable_fst
        Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) Integrable.of_finite
        Measurable.of_discrete Integrable.of_finite Measurable.of_discrete (by norm_num)
        (fun x ↦ hpTrue_lb x t) (e2e_isConditionallyIgnorable lam)
        (Or.inl (e2e_truePropensity_ae_eq t))
    · exact integral_doublyRobustEstimator_eq_of_propensity_or_outcome measurable_fst
        Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) Integrable.of_finite
        Measurable.of_discrete Integrable.of_finite Measurable.of_discrete (by norm_num)
        (fun x ↦ hpWrong_lb x t) (e2e_isConditionallyIgnorable lam)
        (Or.inr (e2e_condExp_potential_ae_eq lam t))
  · exact softmaxSurrogateRegret_le_crossEntropy_bound 1 (fun _ _ ↦ 0) hLip
      fun i ↦ isOptimalTreatment_optimalTreatment (costAwareUtility e2eAcc e2eCost 1) (xs i)
  · exact tendsto_softmaxSurrogateRegret_empiricalSoftmaxGradIter zero_lt_one zero_lt_one
      (by norm_num) xs (costAwareUtility e2eAcc e2eCost 1) (fun _ _ ↦ 0)
  · intro i t
    exact proposition_2_softmax_concentration zero_lt_one zero_lt_one xs
      (costAwareUtility e2eAcc e2eCost 1) (fun _ _ ↦ 0) (fun j ↦ htStar₁ (xs j)) i t
  · exact doublyRobust_softmaxGrad_eventually_zero_populationRegret zero_lt_one zero_lt_one hsurj
      htStar₁ measurable_fst Measurable.of_discrete (fun _ ↦ Measurable.of_discrete)
      (fun _ ↦ Integrable.of_finite) (e2e_condExp_potential_ae_eq 1)
      (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Integrable.of_finite)
      (fun _ ↦ Measurable.of_discrete) (by norm_num) hpTrue_lb (e2e_isConditionallyIgnorable 1)
      fun t ↦ Or.inl (e2e_truePropensity_ae_eq t)
  · intro lam hlam
    refine ⟨(deployedGridScores_optimal_everywhere hΛ (fun _ ↦ rfl) (fun _ ↦ rfl) hlam xs).2.2,
      ?_⟩
    exact doublyRobust_deployedGrid_zero_populationRegret hΛ (fun _ ↦ Measurable.of_discrete)
      (fun _ ↦ Measurable.of_discrete) (fun _ ↦ rfl) (fun _ ↦ rfl) hlam measurable_fst
      Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Integrable.of_finite)
      (e2e_condExp_potential_ae_eq lam) (fun _ ↦ Measurable.of_discrete)
      (fun _ ↦ Integrable.of_finite) (fun _ ↦ Measurable.of_discrete) (by norm_num) hpTrue_lb
      (e2e_isConditionallyIgnorable lam) fun t ↦ Or.inl (e2e_truePropensity_ae_eq t)

end EndToEndPipeline

end Papers.arxiv_2505_16037
