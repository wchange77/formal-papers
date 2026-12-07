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

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2505_16037.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Causal Counterfactual Utility Estimation and Doubly Robust Identification

Potential-outcomes formulation for observational model routing, causal identification assumptions
(no-interference and cross-sample treatment independence, conditional ignorability, and positive
propensity support), conditional expectation factorization under ignorability, the doubly robust
counterfactual utility estimator with its exact conditional bias decomposition and double
robustness theorem, estimator-agnostic policy-value and regret identification, and concrete
finite-probability non-vacuity and simultaneous-misspecification sharpness witnesses, formalized
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_16037.observedUtility`,
  `Papers.arxiv_2505_16037.NoInterference`,
  `Papers.arxiv_2505_16037.unitPotentialOutcome`,
  `Papers.arxiv_2505_16037.CrossSampleTreatmentIndep`,
  `Papers.arxiv_2505_16037.crossSampleTreatmentIndep_of_iIndepFun`: realized observational
  utility, multi-unit no-interference equivalence with unit-level potential outcomes, and
  cross-sample independence of potential outcomes from other units' treatment assignments under
  independent sampling.
- `Papers.arxiv_2505_16037.covariateSigma`,
  `Papers.arxiv_2505_16037.IsConditionallyIgnorable`,
  `Papers.arxiv_2505_16037.treatmentIndicator`,
  `Papers.arxiv_2505_16037.truePropensity`,
  `Papers.arxiv_2505_16037.HasPositiveSupport`,
  `Papers.arxiv_2505_16037.HasStrongOverlap`: covariate $\sigma$-algebra, conditional
  ignorability via `ProbabilityTheory.CondIndepFun`, conditional propensity scores, positive
  support, and uniform strong overlap.
- `Papers.arxiv_2505_16037.condExp_treatmentIndicator_mul_observedUtility_ae_eq`: conditional
  factorization $\mathbb{E}[\mathbf{1}[A = t] Y^{\mathrm{obs}} \mid X] = p(t \mid X)\,
  \mathbb{E}[Y(t) \mid X]$ for discrete multi-valued treatments under conditional ignorability.
- `Papers.arxiv_2505_16037.doublyRobustScore`,
  `Papers.arxiv_2505_16037.doublyRobustEstimator`,
  `Papers.arxiv_2505_16037.integrable_doublyRobustEstimator`,
  `Papers.arxiv_2505_16037.condExp_doublyRobustEstimator_sub_ae_eq`,
  `Papers.arxiv_2505_16037.condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome`,
  `Papers.arxiv_2505_16037.integral_doublyRobustEstimator_eq_of_propensity_or_outcome`: doubly
  robust counterfactual utility estimator, exact multiplicative conditional bias formula, and
  conditional/marginal unbiasedness when either propensity or outcome regression is correctly
  specified.
- `Papers.arxiv_2505_16037.integral_policyUtility_eq_of_condExp_ae_eq`,
  `Papers.arxiv_2505_16037.populationRegret_eq_sub_integral_of_condExp_ae_eq`,
  `Papers.arxiv_2505_16037.populationRegret_eq_sub_integral_doublyRobustEstimator`:
  estimator-agnostic identification of policy expected utility and `populationRegret` for any
  conditionally unbiased counterfactual estimator, specialized to `doublyRobustEstimator`.
- `Papers.arxiv_2505_16037.exists_doublyRobust_identification_under_single_misspecification`,
  `Papers.arxiv_2505_16037.exists_doublyRobust_bias_of_both_misspecified`: intended-domain
  witnesses on a confounded two-treatment routing distribution verifying joint satisfiability of
  all causal assumptions, unbiasedness under single-nuisance misspecification, and strict bias
  when both nuisance functions are misspecified.

## Source correspondence

In `neurips_2024.tex` (`arXiv:2505.16037v1`):
- Section 2.1 & Section 2.3 (lines 189–196, 363–369, Assumption 1): `observedUtility`,
  `observedUtility_costAwareUtility`, `NoInterference`, `unitPotentialOutcome`,
  `noInterference_iff_exists_unitPotential`, `CrossSampleTreatmentIndep`,
  `crossSampleTreatmentIndep_of_iIndepFun`.
- Section 2.3 (lines 371–378, Assumptions 2–3): `covariateSigma`, `IsConditionallyIgnorable`,
  `treatmentIndicator`, `truePropensity`, `HasPositiveSupport`, `HasStrongOverlap`,
  `HasStrongOverlap.hasPositiveSupport`, `condExp_treatmentIndicator_mul_observedUtility_ae_eq`.
- Section 2.3 (lines 380–394, Equation (9)): `doublyRobustScore`, `doublyRobustEstimator`,
  `integrable_doublyRobustEstimator`, `condExp_doublyRobustEstimator_sub_ae_eq`,
  `integral_doublyRobustEstimator_sub_eq`,
  `condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome`,
  `integral_doublyRobustEstimator_eq_of_propensity_or_outcome`.
- Section 2.3 (lines 396–398, Remark 1): `integral_policyUtility_eq_of_condExp_ae_eq`,
  `populationRegret_eq_sub_integral_of_condExp_ae_eq`,
  `populationRegret_sub_eq_integral_sub_of_condExp_ae_eq`,
  `integral_policyUtility_doublyRobustEstimator_eq`,
  `populationRegret_eq_sub_integral_doublyRobustEstimator`.

## Formalization Notes

See `README.md#formalization-notes`. In `integrable_doublyRobustEstimator`,
`condExp_doublyRobustEstimator_sub_ae_eq`, `integral_doublyRobustEstimator_sub_eq`,
`condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome`,
`integral_doublyRobustEstimator_eq_of_propensity_or_outcome`,
`integral_policyUtility_doublyRobustEstimator_eq`, and
`populationRegret_eq_sub_integral_doublyRobustEstimator`, the uniform lower bound
`0 < δ ≤ pHat x t` guards inverse-propensity division and ensures Bochner integrability of
`doublyRobustEstimator`.
-/

public section

namespace Papers.arxiv_2505_16037

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Potential outcomes, consistency, and stable unit treatment value -/

section PotentialOutcomesAndSUTVA

variable {Ω X T : Type*}

/-- Realized observational utility $Y^{\mathrm{obs}}(\omega) := Y(\omega, A(\omega))$ recorded for
the historically assigned treatment `A ω`. -/
@[nolint defsWithUnderscore]
def observedUtility (A : Ω → T) (Ypot : Ω → T → ℝ) (ω : Ω) : ℝ :=
  Ypot ω (A ω)

lemma observedUtility_def (A : Ω → T) (Ypot : Ω → T → ℝ) :
    observedUtility A Ypot = fun ω ↦ Ypot ω (A ω) := by
  rfl

@[simp, grind =]
lemma observedUtility_apply (A : Ω → T) (Ypot : Ω → T → ℝ) (ω : Ω) :
    observedUtility A Ypot ω = Ypot ω (A ω) := by
  rfl

/-- Consistency on the event `A ω = t`: the observed utility equals the potential utility of
`t`. -/
theorem observedUtility_of_eq {A : Ω → T} (Ypot : Ω → T → ℝ) {ω : Ω} {t : T} (h : A ω = t) :
    observedUtility A Ypot ω = Ypot ω t := by
  rw [observedUtility_apply, h]

/-- Decomposing observed cost-aware utility $a(\omega, A(\omega)) - \lambda c(\omega, A(\omega))$
into observed quality minus $\lambda$-weighted observed cost. -/
theorem observedUtility_costAwareUtility (A : Ω → T) (aPot cPot : Ω → T → ℝ) (lam : ℝ) (ω : Ω) :
    observedUtility A (costAwareUtility aPot cPot lam) ω =
      observedUtility A aPot ω - lam * observedUtility A cPot ω := by
  simp

/-- Multi-unit no-interference for an `n`-sample full outcome map
`Yfull : Ω → (Fin n → T) → Fin n → ℝ`: unit `i`'s outcome depends on the joint treatment vector
only through its own assigned coordinate `a i`. -/
@[nolint defsWithUnderscore]
def NoInterference {n : ℕ} (Yfull : Ω → (Fin n → T) → Fin n → ℝ) : Prop :=
  ∀ ω (a₁ a₂ : Fin n → T) (i : Fin n), a₁ i = a₂ i → Yfull ω a₁ i = Yfull ω a₂ i

lemma noInterference_def {n : ℕ} (Yfull : Ω → (Fin n → T) → Fin n → ℝ) :
    NoInterference Yfull =
      ∀ ω (a₁ a₂ : Fin n → T) (i : Fin n), a₁ i = a₂ i → Yfull ω a₁ i = Yfull ω a₂ i := by
  rfl

@[simp, grind =]
lemma noInterference_iff {n : ℕ} {Yfull : Ω → (Fin n → T) → Fin n → ℝ} :
    NoInterference Yfull ↔
      ∀ ω (a₁ a₂ : Fin n → T) (i : Fin n), a₁ i = a₂ i → Yfull ω a₁ i = Yfull ω a₂ i := by
  rfl

/-- Unit-level potential outcome induced by evaluating a multi-unit outcome map `Yfull` at the
constant assignment `fun _ ↦ t`. -/
@[nolint defsWithUnderscore]
def unitPotentialOutcome {n : ℕ} (Yfull : Ω → (Fin n → T) → Fin n → ℝ) (ω : Ω) (i : Fin n)
    (t : T) : ℝ :=
  Yfull ω (fun _ ↦ t) i

lemma unitPotentialOutcome_def {n : ℕ} (Yfull : Ω → (Fin n → T) → Fin n → ℝ) :
    unitPotentialOutcome Yfull = fun ω i t ↦ Yfull ω (fun _ ↦ t) i := by
  rfl

@[simp, grind =]
lemma unitPotentialOutcome_apply {n : ℕ} (Yfull : Ω → (Fin n → T) → Fin n → ℝ) (ω : Ω)
    (i : Fin n) (t : T) :
    unitPotentialOutcome Yfull ω i t = Yfull ω (fun _ ↦ t) i := by
  rfl

/-- Under `NoInterference`, every joint treatment vector `a` induces unit `i`'s outcome solely
through `unitPotentialOutcome Yfull ω i (a i)`. -/
theorem NoInterference.eq_unitPotentialOutcome {n : ℕ} {Yfull : Ω → (Fin n → T) → Fin n → ℝ}
    (h : NoInterference Yfull) (ω : Ω) (a : Fin n → T) (i : Fin n) :
    Yfull ω a i = unitPotentialOutcome Yfull ω i (a i) := by
  rw [unitPotentialOutcome_apply]
  exact (noInterference_iff.mp h) ω a (fun _ ↦ a i) i rfl

/-- `NoInterference` holds if and only if `Yfull` factors through unit-level potential outcome
functions `Ypot : Fin n → Ω → T → ℝ`. -/
theorem noInterference_iff_exists_unitPotential {n : ℕ}
    {Yfull : Ω → (Fin n → T) → Fin n → ℝ} :
    NoInterference Yfull ↔
      ∃ Ypot : Fin n → Ω → T → ℝ, ∀ ω (a : Fin n → T) (i : Fin n), Yfull ω a i = Ypot i ω (a i) :=
  ⟨fun h ↦ ⟨fun i ω t ↦ unitPotentialOutcome Yfull ω i t, h.eq_unitPotentialOutcome⟩,
    fun ⟨Ypot, hY⟩ ↦ noInterference_iff.mpr fun ω a₁ a₂ i ha ↦ by rw [hY, hY, ha]⟩

/-- Under `NoInterference`, unit `i`'s realized outcome under random sample assignments `A` equals
`observedUtility (A i) (fun ω ↦ unitPotentialOutcome Yfull ω i) ω`. -/
theorem NoInterference.eq_observedUtility {n : ℕ} {Yfull : Ω → (Fin n → T) → Fin n → ℝ}
    (h : NoInterference Yfull) (A : Fin n → Ω → T) (ω : Ω) (i : Fin n) :
    Yfull ω (fun j ↦ A j ω) i =
      observedUtility (A i) (fun ω' ↦ unitPotentialOutcome Yfull ω' i) ω := by
  rw [observedUtility_apply]
  exact h.eq_unitPotentialOutcome ω (fun j ↦ A j ω) i

/-- Cross-sample treatment independence: for each sample unit `i`, its potential utility vector
`Ypot i` is statistically independent of the joint vector of treatments assigned to all other
units `j ≠ i`. -/
@[nolint defsWithUnderscore]
def CrossSampleTreatmentIndep [MeasurableSpace Ω] [MeasurableSpace T] (μ : Measure Ω) {n : ℕ}
    (A : Fin n → Ω → T) (Ypot : Fin n → Ω → T → ℝ) : Prop :=
  ∀ i : Fin n, IndepFun (Ypot i) (fun ω (j : {j : Fin n // j ≠ i}) ↦ A j ω) μ

lemma crossSampleTreatmentIndep_def [MeasurableSpace Ω] [MeasurableSpace T] (μ : Measure Ω)
    {n : ℕ} (A : Fin n → Ω → T) (Ypot : Fin n → Ω → T → ℝ) :
    CrossSampleTreatmentIndep μ A Ypot =
      ∀ i : Fin n, IndepFun (Ypot i) (fun ω (j : {j : Fin n // j ≠ i}) ↦ A j ω) μ := by
  rfl

@[simp, grind =]
lemma crossSampleTreatmentIndep_iff [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω}
    {n : ℕ} {A : Fin n → Ω → T} {Ypot : Fin n → Ω → T → ℝ} :
    CrossSampleTreatmentIndep μ A Ypot ↔
      ∀ i : Fin n, IndepFun (Ypot i) (fun ω (j : {j : Fin n // j ≠ i}) ↦ A j ω) μ := by
  rfl

/-- Mutual independence of the `n` observational sample draws `(X_sample i, A i, Ypot i)` implies
`CrossSampleTreatmentIndep μ A Ypot`. -/
theorem crossSampleTreatmentIndep_of_iIndepFun [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] {μ : Measure Ω} {n : ℕ} {X_sample : Fin n → Ω → X}
    {A : Fin n → Ω → T} {Ypot : Fin n → Ω → T → ℝ} (hX : ∀ i, Measurable (X_sample i))
    (hA : ∀ i, Measurable (A i)) (hY : ∀ i t, Measurable (fun ω ↦ Ypot i ω t))
    (hIndep : iIndepFun (fun i ω ↦ (X_sample i ω, A i ω, Ypot i ω)) μ) :
    CrossSampleTreatmentIndep μ A Ypot := by
  rw [crossSampleTreatmentIndep_iff]
  intro i
  have hZ_meas : ∀ k : Fin n, Measurable (fun ω ↦ (X_sample k ω, A k ω, Ypot k ω)) := fun k ↦
    (hX k).prodMk ((hA k).prodMk (measurable_pi_iff.mpr (hY k)))
  let S : Set (Fin n) := {i}
  let Sc : Set (Fin n) := {j : Fin n | j ≠ i}
  let iS : S := ⟨i, Set.mem_singleton i⟩
  have hdisj : Disjoint S Sc := Set.disjoint_left.mpr fun j hj₁ hj₂ ↦ hj₂ hj₁
  have hset := hIndep.indepFun_set S Sc hdisj hZ_meas
  have hφ : Measurable (fun g : S → X × T × (T → ℝ) ↦ (g iS).2.2) :=
    (measurable_snd.comp measurable_snd).comp (measurable_pi_apply iS)
  have hψ : Measurable (fun (h : Sc → X × T × (T → ℝ)) (j : {j : Fin n // j ≠ i}) ↦ (h j).2.1) :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_fst.comp measurable_snd).comp (measurable_pi_apply j)
  exact hset.comp hφ hψ

end PotentialOutcomesAndSUTVA

/-! ### Conditional ignorability, propensity scores, and overlap -/

section IgnorabilityAndOverlap

variable {Ω X T : Type*}

/-- Sub-$\sigma$-algebra on `Ω` generated by the observed query covariate `X_rv : Ω → X`. -/
@[instance_reducible, nolint defsWithUnderscore]
def covariateSigma [mX : MeasurableSpace X] (X_rv : Ω → X) : MeasurableSpace Ω :=
  MeasurableSpace.comap X_rv mX

lemma covariateSigma_def [mX : MeasurableSpace X] (X_rv : Ω → X) :
    covariateSigma X_rv = MeasurableSpace.comap X_rv mX := by
  rfl

/-- Whenever `X_rv` is measurable, `covariateSigma X_rv` is a sub-$\sigma$-algebra of the ambient
measurable space on `Ω`. -/
theorem covariateSigma_le [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {X_rv : Ω → X}
    (hX : Measurable X_rv) : covariateSigma X_rv ≤ mΩ := by
  rw [covariateSigma_def]
  exact hX.comap_le

/-- Conditional ignorability $A \perp \{Y(t') \mid t' \in \mathcal{T}\} \mid X$: the assigned
treatment `A` and the full potential utility profile `Ypot` are conditionally independent given
the observed covariate $\sigma$-algebra `covariateSigma X_rv`. -/
@[nolint defsWithUnderscore]
def IsConditionallyIgnorable [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] (μ : Measure Ω) [IsFiniteMeasure μ] (X_rv : Ω → X) (hX : Measurable X_rv)
    (A : Ω → T) (Ypot : Ω → T → ℝ) : Prop :=
  CondIndepFun (covariateSigma X_rv) (covariateSigma_le hX) A Ypot μ

lemma isConditionallyIgnorable_def [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] (μ : Measure Ω) [IsFiniteMeasure μ] (X_rv : Ω → X) (hX : Measurable X_rv)
    (A : Ω → T) (Ypot : Ω → T → ℝ) :
    IsConditionallyIgnorable μ X_rv hX A Ypot =
      CondIndepFun (covariateSigma X_rv) (covariateSigma_le hX) A Ypot μ := by
  rfl

@[simp, grind =]
lemma isConditionallyIgnorable_iff [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] {μ : Measure Ω} [IsFiniteMeasure μ] {X_rv : Ω → X} {hX : Measurable X_rv}
    {A : Ω → T} {Ypot : Ω → T → ℝ} :
    IsConditionallyIgnorable μ X_rv hX A Ypot ↔
      CondIndepFun (covariateSigma X_rv) (covariateSigma_le hX) A Ypot μ := by
  rfl

/-- Conditional ignorability of the joint potential utility vector implies coordinatewise
conditional independence `A ⟂ᵢ[X_rv] (Ypot · t)` for every treatment `t`. -/
theorem IsConditionallyIgnorable.condIndepFun_apply [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace T] {μ : Measure Ω} [IsFiniteMeasure μ] {X_rv : Ω → X}
    {hX : Measurable X_rv} {A : Ω → T} {Ypot : Ω → T → ℝ}
    (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot) (t : T) :
    CondIndepFun (covariateSigma X_rv) (covariateSigma_le hX) A (fun ω ↦ Ypot ω t) μ :=
  (isConditionallyIgnorable_iff.mp hIgn).comp measurable_id (measurable_pi_apply t)

/-- Real-valued indicator $\mathbf{1}[A(\omega) = t]$ of treatment assignment `t`. -/
@[nolint defsWithUnderscore]
noncomputable def treatmentIndicator (A : Ω → T) (t : T) (ω : Ω) : ℝ :=
  {ω' | A ω' = t}.indicator (fun _ ↦ (1 : ℝ)) ω

lemma treatmentIndicator_def (A : Ω → T) (t : T) :
    treatmentIndicator A t = {ω' | A ω' = t}.indicator (fun _ ↦ (1 : ℝ)) := by
  rfl

@[simp, grind =]
lemma treatmentIndicator_apply (A : Ω → T) (t : T) (ω : Ω) :
    treatmentIndicator A t ω = {ω' | A ω' = t}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  rfl

theorem treatmentIndicator_of_eq {A : Ω → T} {t : T} {ω : Ω} (h : A ω = t) :
    treatmentIndicator A t ω = 1 := by
  simp [h]

theorem treatmentIndicator_of_ne {A : Ω → T} {t : T} {ω : Ω} (h : A ω ≠ t) :
    treatmentIndicator A t ω = 0 := by
  simp [h]

theorem treatmentIndicator_eq_ite [DecidableEq T] (A : Ω → T) (t : T) (ω : Ω) :
    treatmentIndicator A t ω = if A ω = t then 1 else 0 := by
  simp [Set.indicator_apply]

theorem treatmentIndicator_nonneg (A : Ω → T) (t : T) (ω : Ω) :
    0 ≤ treatmentIndicator A t ω := by
  classical
  rw [treatmentIndicator_eq_ite]
  split_ifs <;> norm_num

theorem treatmentIndicator_le_one (A : Ω → T) (t : T) (ω : Ω) :
    treatmentIndicator A t ω ≤ 1 := by
  classical
  rw [treatmentIndicator_eq_ite]
  split_ifs <;> norm_num

/-- Switching identity $\mathbf{1}[A(\omega) = t]\,Y^{\mathrm{obs}}(\omega) =
\mathbf{1}[A(\omega) = t]\,Y(\omega, t)$. -/
theorem treatmentIndicator_mul_observedUtility (A : Ω → T) (Ypot : Ω → T → ℝ) (t : T) (ω : Ω) :
    treatmentIndicator A t ω * observedUtility A Ypot ω =
      treatmentIndicator A t ω * Ypot ω t := by
  by_cases h : A ω = t
  · rw [observedUtility_of_eq Ypot h]
  · rw [treatmentIndicator_of_ne h, zero_mul, zero_mul]

/-- Across a finite treatment pool `T`, `observedUtility` expands as the finite sum of
indicator-weighted potential utilities. -/
theorem observedUtility_eq_sum_treatmentIndicator_mul [Fintype T] (A : Ω → T) (Ypot : Ω → T → ℝ)
    (ω : Ω) :
    observedUtility A Ypot ω = ∑ t : T, treatmentIndicator A t ω * Ypot ω t := by
  classical
  simp_rw [treatmentIndicator_eq_ite, ite_mul, one_mul, zero_mul]
  simp [observedUtility_apply]

/-- True conditional propensity score
$p(t \mid X) := \mathbb{E}[\mathbf{1}[A = t] \mid \sigma(X)]$ under measure `μ`. -/
@[nolint defsWithUnderscore]
noncomputable def truePropensity [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    (X_rv : Ω → X) (A : Ω → T) (t : T) : Ω → ℝ :=
  μ[treatmentIndicator A t | covariateSigma X_rv]

lemma truePropensity_def [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    (X_rv : Ω → X) (A : Ω → T) (t : T) :
    truePropensity μ X_rv A t = μ[treatmentIndicator A t | covariateSigma X_rv] := by
  rfl

theorem stronglyMeasurable_truePropensity [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    (X_rv : Ω → X) (A : Ω → T) (t : T) :
    StronglyMeasurable[covariateSigma X_rv] (truePropensity μ X_rv A t) := by
  rw [truePropensity_def]
  exact stronglyMeasurable_condExp

theorem truePropensity_ae_nonneg [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    (X_rv : Ω → X) (A : Ω → T) (t : T) :
    (0 : Ω → ℝ) ≤ᵐ[μ] truePropensity μ X_rv A t := by
  rw [truePropensity_def]
  exact condExp_nonneg (Eventually.of_forall (treatmentIndicator_nonneg A t))

theorem truePropensity_ae_le_one [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSingletonClass T] {μ : Measure Ω} [IsFiniteMeasure μ] {X_rv : Ω → X}
    (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A) (t : T) :
    truePropensity μ X_rv A t ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  rw [truePropensity_def]
  have hind_int : Integrable (treatmentIndicator A t) μ :=
    (integrable_const (1 : ℝ)).indicator (hA (measurableSet_singleton t))
  refine (condExp_mono hind_int (integrable_const (1 : ℝ))
    (Eventually.of_forall (treatmentIndicator_le_one A t))).trans_eq ?_
  exact EventuallyEq.of_eq (condExp_const (μ := μ) (covariateSigma_le hX) (1 : ℝ))

private theorem condExp_finsetSum_ae_eq {ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : MeasurableSpace Ω) (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, g i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[g i | m] ω := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    have ha_int : Integrable (g a) μ := hg a (Finset.mem_cons_self a s)
    have hs_int : ∀ i ∈ s, Integrable (g i) μ :=
      fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have hcons : (fun ω ↦ ∑ i ∈ s.cons a ha, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω := by
      ext ω; exact Finset.sum_cons ha
    rw [hcons]
    refine (condExp_add ha_int (integrable_finsetSum s hs_int) m).trans ?_
    filter_upwards [ih hs_int] with ω hω
    simp only [Pi.add_apply, Finset.sum_cons, hω]

/-- Across a finite measurable treatment pool `T`, the conditional propensities sum to `1` almost
everywhere. -/
theorem sum_truePropensity_ae_eq_one [Fintype T] [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] [MeasurableSingletonClass T] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X_rv : Ω → X} (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A) :
    (fun ω ↦ ∑ t : T, truePropensity μ X_rv A t ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have hind_int : ∀ t : T, Integrable (treatmentIndicator A t) μ := fun t ↦
    (integrable_const (1 : ℝ)).indicator (hA (measurableSet_singleton t))
  have hsum_one : (fun ω ↦ ∑ t : T, treatmentIndicator A t ω) = fun _ ↦ (1 : ℝ) := by
    classical
    ext ω
    simp only [treatmentIndicator_eq_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [truePropensity_def]
  refine (condExp_finsetSum_ae_eq (covariateSigma X_rv) Finset.univ
    (fun t _ ↦ hind_int t)).symm.trans ?_
  refine EventuallyEq.of_eq ?_
  rw [hsum_one, condExp_const (μ := μ) (covariateSigma_le hX) (1 : ℝ)]

/-- Positive propensity support: for every candidate treatment `t`, the conditional propensity
`truePropensity μ X_rv A t` is strictly positive `μ`-almost everywhere. -/
@[nolint defsWithUnderscore]
def HasPositiveSupport [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) (X_rv : Ω → X)
    (A : Ω → T) : Prop :=
  ∀ t : T, ∀ᵐ ω ∂μ, 0 < truePropensity μ X_rv A t ω

lemma hasPositiveSupport_def [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    (X_rv : Ω → X) (A : Ω → T) :
    HasPositiveSupport μ X_rv A = ∀ t : T, ∀ᵐ ω ∂μ, 0 < truePropensity μ X_rv A t ω := by
  rfl

@[simp, grind =]
lemma hasPositiveSupport_iff [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    {X_rv : Ω → X} {A : Ω → T} :
    HasPositiveSupport μ X_rv A ↔ ∀ t : T, ∀ᵐ ω ∂μ, 0 < truePropensity μ X_rv A t ω := by
  rfl

/-- Uniform strong overlap with margin `δ > 0`: every treatment's conditional propensity is
almost everywhere bounded below by `δ`. -/
@[nolint defsWithUnderscore]
def HasStrongOverlap [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) (X_rv : Ω → X)
    (A : Ω → T) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ t : T, ∀ᵐ ω ∂μ, δ ≤ truePropensity μ X_rv A t ω

lemma hasStrongOverlap_def [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) (X_rv : Ω → X)
    (A : Ω → T) (δ : ℝ) :
    HasStrongOverlap μ X_rv A δ =
      (0 < δ ∧ ∀ t : T, ∀ᵐ ω ∂μ, δ ≤ truePropensity μ X_rv A t ω) := by
  rfl

@[simp, grind =]
lemma hasStrongOverlap_iff [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    {X_rv : Ω → X} {A : Ω → T} {δ : ℝ} :
    HasStrongOverlap μ X_rv A δ ↔ 0 < δ ∧ ∀ t : T, ∀ᵐ ω ∂μ, δ ≤ truePropensity μ X_rv A t ω := by
  rfl

/-- A uniform almost-everywhere lower bound `0 < δ ≤ truePropensity μ X_rv A t` implies
`HasPositiveSupport μ X_rv A`. -/
theorem hasPositiveSupport_of_ae_ge [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    {X_rv : Ω → X} {A : Ω → T} {δ : ℝ} (hδ : 0 < δ)
    (h_lb : ∀ t : T, ∀ᵐ ω ∂μ, δ ≤ truePropensity μ X_rv A t ω) :
    HasPositiveSupport μ X_rv A := by
  rw [hasPositiveSupport_iff]
  exact fun t ↦ (h_lb t).mono fun _ hω ↦ hδ.trans_le hω

/-- Strong overlap implies positive propensity support. -/
theorem HasStrongOverlap.hasPositiveSupport [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {X_rv : Ω → X} {A : Ω → T} {δ : ℝ} (h : HasStrongOverlap μ X_rv A δ) :
    HasPositiveSupport μ X_rv A :=
  hasPositiveSupport_of_ae_ge (hasStrongOverlap_iff.mp h).1 (hasStrongOverlap_iff.mp h).2

end IgnorabilityAndOverlap

/-! ### Conditional expectation factorization under ignorability -/

section ConditionalFactorization

/-- Under conditional ignorability `IsConditionallyIgnorable μ X_rv hX A Ypot`, the conditional
expectation of the indicator-weighted observed utility factors into the product of the conditional
propensity `truePropensity μ X_rv A t` and the conditional potential utility
`μ[fun ω ↦ Ypot ω t | covariateSigma X_rv]`. -/
theorem condExp_treatmentIndicator_mul_observedUtility_ae_eq {Ω X T : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSingletonClass T] {μ : Measure Ω} [IsFiniteMeasure μ] {X_rv : Ω → X}
    (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ s : T, Measurable (fun ω ↦ Ypot ω s)) {t : T}
    (hY_int : Integrable (fun ω ↦ Ypot ω t) μ)
    (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot) :
    μ[fun ω ↦ treatmentIndicator A t ω * observedUtility A Ypot ω | covariateSigma X_rv] =ᵐ[μ]
      fun ω ↦ truePropensity μ X_rv A t ω * μ[fun ω' ↦ Ypot ω' t | covariateSigma X_rv] ω := by
  have hmG : covariateSigma X_rv ≤ mΩ := covariateSigma_le hX
  have hmY : MeasurableSpace.comap Ypot inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hY_meas).comap_le
  let indt : Ω → ℝ := treatmentIndicator A t
  have hindt_int : Integrable indt μ :=
    (integrable_const (1 : ℝ)).indicator (hA (measurableSet_singleton t))
  have hindt_bd : ∀ᵐ ω ∂μ, ‖indt ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [indt, treatmentIndicator_apply, norm_one] using
      norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_eq :
      (fun ω ↦ indt ω * observedUtility A Ypot ω) = indt * fun ω ↦ Ypot ω t := by
    ext ω
    exact treatmentIndicator_mul_observedUtility A Ypot t ω
  have hprod_int : Integrable (indt * fun ω ↦ Ypot ω t) μ :=
    hY_int.bdd_mul hindt_int.aestronglyMeasurable hindt_bd
  have hYt_mY : Measurable[MeasurableSpace.comap Ypot inferInstance] (fun ω ↦ Ypot ω t) :=
    (measurable_pi_apply t).comp (comap_measurable Ypot)
  have hYt_sm : StronglyMeasurable[MeasurableSpace.comap Ypot inferInstance ⊔ covariateSigma X_rv]
      (fun ω ↦ Ypot ω t) :=
    (hYt_mY.mono (le_sup_left : _ ≤ _ ⊔ covariateSigma X_rv) le_rfl).stronglyMeasurable
  have hCI : CondIndep (covariateSigma X_rv) (MeasurableSpace.comap Ypot inferInstance)
      (MeasurableSpace.comap A inferInstance) hmG μ :=
    ((condIndepFun_iff_condIndep (covariateSigma X_rv) hmG A Ypot μ).mp
      (isConditionallyIgnorable_iff.mp hIgn)).symm
  have hproj :
      μ[indt | MeasurableSpace.comap Ypot inferInstance ⊔ covariateSigma X_rv] =ᵐ[μ]
        μ[indt | covariateSigma X_rv] :=
    TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmY hmG hA.comap_le hCI
      ⟨{t}, measurableSet_singleton t, rfl⟩
  have hmid :
      μ[indt * (fun ω ↦ Ypot ω t) |
          MeasurableSpace.comap Ypot inferInstance ⊔ covariateSigma X_rv] =ᵐ[μ]
        μ[indt | covariateSigma X_rv] * fun ω ↦ Ypot ω t :=
    (condExp_mul_of_stronglyMeasurable_right hYt_sm hprod_int hindt_int).trans
      (EventuallyEq.mul hproj EventuallyEq.rfl)
  have heYt_int :
      Integrable (μ[indt | covariateSigma X_rv] * fun ω ↦ Ypot ω t) μ :=
    hY_int.bdd_mul (stronglyMeasurable_condExp.mono hmG).aestronglyMeasurable
      (ae_bdd_norm_condExp_of_ae_bdd_norm (m := covariateSigma X_rv) hindt_bd)
  rw [hprod_eq, truePropensity_def]
  exact (condExp_condExp_of_le le_sup_right (sup_le hmY hmG)).symm.trans
    ((condExp_congr_ae hmid).trans
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp heYt_int hY_int))

end ConditionalFactorization

/-! ### Doubly robust counterfactual utility estimator and double robustness -/

section DoublyRobust

variable {Ω X T : Type*}

/-- Pointwise doubly robust counterfactual utility score
$\frac{(y - \hat{r}(x, t))\mathbf{1}[a = t]}{\hat{p}(x, t)} + \hat{r}(x, t)$ combining direct
outcome regression `rHat` and estimated propensity `pHat` on observation `(x, aObs, yObs)`. -/
@[nolint defsWithUnderscore]
noncomputable def doublyRobustScore (rHat pHat : X → T → ℝ) (x : X) (aObs : T) (yObs : ℝ)
    (t : T) : ℝ :=
  (yObs - rHat x t) * (({t} : Set T).indicator (fun _ ↦ (1 : ℝ)) aObs) / pHat x t + rHat x t

lemma doublyRobustScore_def (rHat pHat : X → T → ℝ) :
    doublyRobustScore rHat pHat = fun x aObs yObs t ↦
      (yObs - rHat x t) * (({t} : Set T).indicator (fun _ ↦ (1 : ℝ)) aObs) / pHat x t +
        rHat x t := by
  rfl

@[simp, grind =]
lemma doublyRobustScore_apply (rHat pHat : X → T → ℝ) (x : X) (aObs : T) (yObs : ℝ) (t : T) :
    doublyRobustScore rHat pHat x aObs yObs t =
      (yObs - rHat x t) * (({t} : Set T).indicator (fun _ ↦ (1 : ℝ)) aObs) / pHat x t +
        rHat x t := by
  rfl

theorem doublyRobustScore_eq_ite [DecidableEq T] (rHat pHat : X → T → ℝ) (x : X) (aObs : T)
    (yObs : ℝ) (t : T) :
    doublyRobustScore rHat pHat x aObs yObs t =
      (yObs - rHat x t) * (if aObs = t then 1 else 0) / pHat x t + rHat x t := by
  simp [Set.indicator_apply]

theorem doublyRobustScore_of_eq (rHat pHat : X → T → ℝ) (x : X) {aObs : T} (yObs : ℝ) {t : T}
    (h : aObs = t) :
    doublyRobustScore rHat pHat x aObs yObs t = (yObs - rHat x t) / pHat x t + rHat x t := by
  simp [h]

theorem doublyRobustScore_of_ne (rHat pHat : X → T → ℝ) (x : X) {aObs : T} (yObs : ℝ) {t : T}
    (h : aObs ≠ t) :
    doublyRobustScore rHat pHat x aObs yObs t = rHat x t := by
  simp [h]

/-- Random-variable doubly robust counterfactual utility estimator evaluated on observational
draw `(X_rv ω, A ω, observedUtility A Ypot ω)`. -/
@[nolint defsWithUnderscore]
noncomputable def doublyRobustEstimator (rHat pHat : X → T → ℝ) (X_rv : Ω → X) (A : Ω → T)
    (Ypot : Ω → T → ℝ) (ω : Ω) (t : T) : ℝ :=
  doublyRobustScore rHat pHat (X_rv ω) (A ω) (observedUtility A Ypot ω) t

lemma doublyRobustEstimator_def (rHat pHat : X → T → ℝ) (X_rv : Ω → X) (A : Ω → T)
    (Ypot : Ω → T → ℝ) :
    doublyRobustEstimator rHat pHat X_rv A Ypot = fun ω t ↦
      doublyRobustScore rHat pHat (X_rv ω) (A ω) (observedUtility A Ypot ω) t := by
  rfl

@[simp, grind =]
lemma doublyRobustEstimator_apply (rHat pHat : X → T → ℝ) (X_rv : Ω → X) (A : Ω → T)
    (Ypot : Ω → T → ℝ) (ω : Ω) (t : T) :
    doublyRobustEstimator rHat pHat X_rv A Ypot ω t =
      doublyRobustScore rHat pHat (X_rv ω) (A ω) (observedUtility A Ypot ω) t := by
  rfl

/-- Expressing `doublyRobustEstimator` directly via `treatmentIndicator A t ω`. -/
theorem doublyRobustEstimator_eq_treatmentIndicator (rHat pHat : X → T → ℝ) (X_rv : Ω → X)
    (A : Ω → T) (Ypot : Ω → T → ℝ) (ω : Ω) (t : T) :
    doublyRobustEstimator rHat pHat X_rv A Ypot ω t =
      (observedUtility A Ypot ω - rHat (X_rv ω) t) * treatmentIndicator A t ω /
        pHat (X_rv ω) t + rHat (X_rv ω) t := by
  by_cases h : A ω = t <;> simp [h]

private theorem integrable_inv_propensity_mul_indicator_mul [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T] {μ : Measure Ω}
    {pHat : X → T → ℝ} {X_rv : Ω → X} (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A)
    {g : Ω → ℝ} {t : T} (hg : Integrable g μ) (hp_meas : Measurable (fun x ↦ pHat x t))
    {δ : ℝ} (hδ : 0 < δ) (hp_lb : ∀ x, δ ≤ pHat x t) :
    Integrable (fun ω ↦ (pHat (X_rv ω) t)⁻¹ * (treatmentIndicator A t ω * g ω)) μ := by
  have hind_meas : Measurable (treatmentIndicator A t) :=
    measurable_const.indicator (hA (measurableSet_singleton t))
  have hp_inv_meas : Measurable (fun ω ↦ (pHat (X_rv ω) t)⁻¹) :=
    measurable_inv.comp (hp_meas.comp hX)
  have hrew : (fun ω ↦ (pHat (X_rv ω) t)⁻¹ * (treatmentIndicator A t ω * g ω)) =
      fun ω ↦ ((pHat (X_rv ω) t)⁻¹ * treatmentIndicator A t ω) * g ω := by
    ext ω; ring
  rw [hrew]
  refine hg.bdd_mul (c := δ⁻¹) (hp_inv_meas.mul hind_meas).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω ↦ ?_
  have hω := hp_lb (X_rv ω)
  have hinv : ‖(pHat (X_rv ω) t)⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (hδ.trans_le hω)]
    exact inv_anti₀ hδ hω
  have hind : ‖treatmentIndicator A t ω‖ ≤ 1 := by
    simpa only [treatmentIndicator_apply, norm_one] using
      norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  simpa only [norm_mul, mul_one] using
    mul_le_mul hinv hind (norm_nonneg _) (inv_nonneg.mpr hδ.le)

/-- Under a uniform lower bound `0 < δ ≤ pHat x t` on the estimated propensity (e.g., propensity
clipping), `doublyRobustEstimator` is Bochner integrable whenever `Ypot · t` and `rHat (X_rv ·) t`
are integrable. -/
theorem integrable_doublyRobustEstimator [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] [MeasurableSingletonClass T] {μ : Measure Ω} {rHat pHat : X → T → ℝ}
    {X_rv : Ω → X} (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    {t : T} (hY_int : Integrable (fun ω ↦ Ypot ω t) μ)
    (hr_int : Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : Measurable (fun x ↦ pHat x t)) {δ : ℝ} (hδ : 0 < δ)
    (hp_lb : ∀ x, δ ≤ pHat x t) :
    Integrable (fun ω ↦ doublyRobustEstimator rHat pHat X_rv A Ypot ω t) μ := by
  have hrew : (fun ω ↦ doublyRobustEstimator rHat pHat X_rv A Ypot ω t) =
      fun ω ↦ (pHat (X_rv ω) t)⁻¹ *
        (treatmentIndicator A t ω * (Ypot ω t - rHat (X_rv ω) t)) + rHat (X_rv ω) t := by
    ext ω
    rw [doublyRobustEstimator_eq_treatmentIndicator]
    have hsw := treatmentIndicator_mul_observedUtility A Ypot t ω
    linear_combination (pHat (X_rv ω) t)⁻¹ * hsw
  rw [hrew]
  exact (integrable_inv_propensity_mul_indicator_mul hX hA (hY_int.sub hr_int) hp_meas hδ
    hp_lb).add hr_int

/-- **Conditional bias decomposition of the doubly robust estimator**: given covariates `X_rv`,
the conditional estimation bias factors into the relative propensity error times the outcome
regression error:
$\mathbb{E}[\hat{Y}_{\mathrm{DR}}(t) - Y(t) \mid X] =
(\frac{p(t \mid X)}{\hat{p}(X, t)} - 1)(\mathbb{E}[Y(t) \mid X] - \hat{r}(X, t))$. -/
theorem condExp_doublyRobustEstimator_sub_ae_eq [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T] {μ : Measure Ω}
    [IsFiniteMeasure μ] {rHat pHat : X → T → ℝ} {X_rv : Ω → X} (hX : Measurable X_rv)
    {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ s : T, Measurable (fun ω ↦ Ypot ω s)) {t : T}
    (hY_int : Integrable (fun ω ↦ Ypot ω t) μ)
    (hr_meas : Measurable (fun x ↦ rHat x t))
    (hr_int : Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : Measurable (fun x ↦ pHat x t)) {δ : ℝ} (hδ : 0 < δ)
    (hp_lb : ∀ x, δ ≤ pHat x t) (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot) :
    μ[fun ω ↦ doublyRobustEstimator rHat pHat X_rv A Ypot ω t - Ypot ω t | covariateSigma X_rv]
      =ᵐ[μ]
    fun ω ↦ (truePropensity μ X_rv A t ω / pHat (X_rv ω) t - 1) *
      (μ[fun ω' ↦ Ypot ω' t | covariateSigma X_rv] ω - rHat (X_rv ω) t) := by
  have hmG : covariateSigma X_rv ≤ mΩ := covariateSigma_le hX
  have hX_mG : Measurable[covariateSigma X_rv] X_rv := by
    rw [covariateSigma_def]
    exact comap_measurable X_rv
  have hp_inv_sm : StronglyMeasurable[covariateSigma X_rv] (fun ω ↦ (pHat (X_rv ω) t)⁻¹) :=
    (measurable_inv.comp (hp_meas.comp hX_mG)).stronglyMeasurable
  have hr_sm : StronglyMeasurable[covariateSigma X_rv] (fun ω ↦ rHat (X_rv ω) t) :=
    (hr_meas.comp hX_mG).stronglyMeasurable
  have hind_int : Integrable (treatmentIndicator A t) μ :=
    (integrable_const (1 : ℝ)).indicator (hA (measurableSet_singleton t))
  have hind_bd : ∀ᵐ ω ∂μ, ‖treatmentIndicator A t ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [treatmentIndicator_apply, norm_one] using
      norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  let obsProd : Ω → ℝ := fun ω ↦ treatmentIndicator A t ω * observedUtility A Ypot ω
  have hobsProd_eq : obsProd = fun ω ↦ treatmentIndicator A t ω * Ypot ω t := by
    ext ω; exact treatmentIndicator_mul_observedUtility A Ypot t ω
  have hobsProd_int : Integrable obsProd μ := by
    rw [hobsProd_eq]
    exact hY_int.bdd_mul hind_int.aestronglyMeasurable hind_bd
  let term₁ : Ω → ℝ := fun ω ↦ (pHat (X_rv ω) t)⁻¹ * obsProd ω
  let term₂ : Ω → ℝ := fun ω ↦ ((pHat (X_rv ω) t)⁻¹ * rHat (X_rv ω) t) * treatmentIndicator A t ω
  let term₃ : Ω → ℝ := fun ω ↦ rHat (X_rv ω) t - Ypot ω t
  have hterm₁_int : Integrable term₁ μ := by
    change Integrable (fun ω ↦ (pHat (X_rv ω) t)⁻¹ * obsProd ω) μ
    simp_rw [hobsProd_eq]
    exact integrable_inv_propensity_mul_indicator_mul hX hA hY_int hp_meas hδ hp_lb
  have hterm₂_int : Integrable term₂ μ := by
    have h2 : term₂ =
        fun ω ↦ (pHat (X_rv ω) t)⁻¹ * (treatmentIndicator A t ω * rHat (X_rv ω) t) := by
      ext ω; simp only [term₂]; ring
    rw [h2]
    exact integrable_inv_propensity_mul_indicator_mul hX hA hr_int hp_meas hδ hp_lb
  have hterm₃_int : Integrable term₃ μ := hr_int.sub hY_int
  have hdecomp :
      (fun ω ↦ doublyRobustEstimator rHat pHat X_rv A Ypot ω t - Ypot ω t) =
        (term₁ - term₂) + term₃ := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, term₁, term₂, term₃, obsProd,
      doublyRobustEstimator_eq_treatmentIndicator]
    ring
  have hc₁ : μ[term₁ | covariateSigma X_rv] =ᵐ[μ]
      fun ω ↦ (pHat (X_rv ω) t)⁻¹ *
        (truePropensity μ X_rv A t ω * μ[fun ω' ↦ Ypot ω' t | covariateSigma X_rv] ω) :=
    (condExp_mul_of_stronglyMeasurable_left hp_inv_sm hterm₁_int hobsProd_int).trans
      (EventuallyEq.mul EventuallyEq.rfl
        (condExp_treatmentIndicator_mul_observedUtility_ae_eq hX hA hY_meas hY_int hIgn))
  have hc₂ : μ[term₂ | covariateSigma X_rv] =ᵐ[μ]
      fun ω ↦ ((pHat (X_rv ω) t)⁻¹ * rHat (X_rv ω) t) * truePropensity μ X_rv A t ω := by
    rw [truePropensity_def]
    exact condExp_mul_of_stronglyMeasurable_left (hp_inv_sm.mul hr_sm) hterm₂_int hind_int
  have hc₃ : μ[term₃ | covariateSigma X_rv] =ᵐ[μ]
      fun ω ↦ rHat (X_rv ω) t - μ[fun ω' ↦ Ypot ω' t | covariateSigma X_rv] ω :=
    (condExp_sub hr_int hY_int (covariateSigma X_rv)).trans
      (EventuallyEq.sub (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmG hr_sm hr_int))
        EventuallyEq.rfl)
  rw [hdecomp]
  refine (condExp_add (hterm₁_int.sub hterm₂_int) hterm₃_int (covariateSigma X_rv)).trans ?_
  refine (EventuallyEq.add ((condExp_sub hterm₁_int hterm₂_int (covariateSigma X_rv)).trans
    (EventuallyEq.sub hc₁ hc₂)) hc₃).trans ?_
  exact Eventually.of_forall fun ω ↦ by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- **Marginal bias product identity** for `doublyRobustEstimator`. -/
theorem integral_doublyRobustEstimator_sub_eq [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T] {μ : Measure Ω}
    [IsFiniteMeasure μ] {rHat pHat : X → T → ℝ} {X_rv : Ω → X} (hX : Measurable X_rv)
    {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ s : T, Measurable (fun ω ↦ Ypot ω s)) {t : T}
    (hY_int : Integrable (fun ω ↦ Ypot ω t) μ)
    (hr_meas : Measurable (fun x ↦ rHat x t))
    (hr_int : Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : Measurable (fun x ↦ pHat x t)) {δ : ℝ} (hδ : 0 < δ)
    (hp_lb : ∀ x, δ ≤ pHat x t) (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot) :
    (∫ ω, doublyRobustEstimator rHat pHat X_rv A Ypot ω t ∂μ) - ∫ ω, Ypot ω t ∂μ =
      ∫ ω, (truePropensity μ X_rv A t ω / pHat (X_rv ω) t - 1) *
        (μ[fun ω' ↦ Ypot ω' t | covariateSigma X_rv] ω - rHat (X_rv ω) t) ∂μ := by
  have hDR_int :=
    integrable_doublyRobustEstimator hX hA hY_int hr_int hp_meas hδ hp_lb
  rw [← integral_sub hDR_int hY_int, ← integral_condExp (covariateSigma_le hX)]
  exact integral_congr_ae
    (condExp_doublyRobustEstimator_sub_ae_eq hX hA hY_meas hY_int hr_meas hr_int hp_meas hδ
      hp_lb hIgn)

/-- **Conditional Double Robustness**: `doublyRobustEstimator` is conditionally unbiased given
`X_rv` whenever **either** the propensity model `pHat` matches `truePropensity` almost everywhere
**or** the outcome regression model `rHat` matches `μ[Ypot · t | covariateSigma X_rv]` almost
everywhere. -/
theorem condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {rHat pHat : X → T → ℝ} {X_rv : Ω → X}
    (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ s : T, Measurable (fun ω ↦ Ypot ω s)) {t : T}
    (hY_int : Integrable (fun ω ↦ Ypot ω t) μ)
    (hr_meas : Measurable (fun x ↦ rHat x t))
    (hr_int : Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : Measurable (fun x ↦ pHat x t)) {δ : ℝ} (hδ : 0 < δ)
    (hp_lb : ∀ x, δ ≤ pHat x t) (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot)
    (hSpec : (truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pHat (X_rv ω) t) ∨
      (μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rHat (X_rv ω) t)) :
    μ[fun ω ↦ doublyRobustEstimator rHat pHat X_rv A Ypot ω t | covariateSigma X_rv] =ᵐ[μ]
      μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] := by
  have hDR_int :=
    integrable_doublyRobustEstimator hX hA hY_int hr_int hp_meas hδ hp_lb
  have hbias :=
    condExp_doublyRobustEstimator_sub_ae_eq hX hA hY_meas hY_int hr_meas hr_int hp_meas hδ hp_lb
      hIgn
  have hsub := (condExp_sub hDR_int hY_int (covariateSigma X_rv)).symm.trans hbias
  rcases hSpec with hp_ok | hr_ok
  · filter_upwards [hsub, hp_ok] with ω hω hpω
    have hp_ne : pHat (X_rv ω) t ≠ 0 := (hδ.trans_le (hp_lb (X_rv ω))).ne'
    simp only [Pi.sub_apply] at hω
    rw [hpω, div_self hp_ne, sub_self, zero_mul] at hω
    exact sub_eq_zero.mp hω
  · filter_upwards [hsub, hr_ok] with ω hω hrω
    simp only [Pi.sub_apply] at hω
    rw [hrω, sub_self, mul_zero] at hω
    exact (sub_eq_zero.mp hω).trans hrω.symm

/-- **Marginal Double Robustness**: `doublyRobustEstimator` recovers the expected counterfactual
utility `∫ ω, Ypot ω t ∂μ` whenever either the propensity model `pHat` or the outcome model `rHat`
is correctly specified. -/
theorem integral_doublyRobustEstimator_eq_of_propensity_or_outcome [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {rHat pHat : X → T → ℝ} {X_rv : Ω → X}
    (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ s : T, Measurable (fun ω ↦ Ypot ω s)) {t : T}
    (hY_int : Integrable (fun ω ↦ Ypot ω t) μ)
    (hr_meas : Measurable (fun x ↦ rHat x t))
    (hr_int : Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : Measurable (fun x ↦ pHat x t)) {δ : ℝ} (hδ : 0 < δ)
    (hp_lb : ∀ x, δ ≤ pHat x t) (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot)
    (hSpec : (truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pHat (X_rv ω) t) ∨
      (μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rHat (X_rv ω) t)) :
    ∫ ω, doublyRobustEstimator rHat pHat X_rv A Ypot ω t ∂μ = ∫ ω, Ypot ω t ∂μ := by
  rw [← integral_condExp (covariateSigma_le hX),
    integral_congr_ae (condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome hX hA hY_meas
      hY_int hr_meas hr_int hp_meas hδ hp_lb hIgn hSpec),
    integral_condExp (covariateSigma_le hX)]

end DoublyRobust

/-! ### Estimator-agnostic policy value and regret identification -/

section EstimatorAgnosticIdentification

variable {Ω X T : Type*}

private theorem policy_eval_eq_sum_indicator [Fintype T] (U : Ω → T → ℝ) (X_rv : Ω → X)
    (f : X → T) (ω : Ω) :
    U ω (f (X_rv ω)) = ∑ t : T, (X_rv ⁻¹' (f ⁻¹' {t})).indicator (fun ω' ↦ U ω' t) ω := by
  classical
  have h (t : T) :
      (X_rv ⁻¹' (f ⁻¹' {t})).indicator (fun ω' ↦ U ω' t) ω =
        if f (X_rv ω) = t then U ω t else 0 := by
    simp [Set.indicator_apply]
  simp_rw [h]
  simp

private theorem integrable_policy_eval [Finite T] [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace T] [MeasurableSingletonClass T] {μ : Measure Ω} {U : Ω → T → ℝ}
    {X_rv : Ω → X} (hX : Measurable X_rv) (hU : ∀ t : T, Integrable (fun ω ↦ U ω t) μ)
    {f : X → T} (hf : Measurable f) :
    Integrable (fun ω ↦ U ω (f (X_rv ω))) μ := by
  cases nonempty_fintype T
  have hrew : (fun ω ↦ U ω (f (X_rv ω))) =
      fun ω ↦ ∑ t : T, (X_rv ⁻¹' (f ⁻¹' {t})).indicator (fun ω' ↦ U ω' t) ω := by
    ext ω; exact policy_eval_eq_sum_indicator U X_rv f ω
  rw [hrew]
  refine integrable_finsetSum Finset.univ fun t _ ↦ ?_
  exact (hU t).indicator (hX (hf (measurableSet_singleton t)))

/-- **Estimator-agnostic policy value identification**: for *any* counterfactual utility estimator
`Yhat : Ω → T → ℝ` that is conditionally unbiased given `X_rv` for each treatment `t : T`, and
any measurable deterministic routing policy `f : X → T`, the expected estimated policy utility
equals the true expected counterfactual policy utility. -/
theorem integral_policyUtility_eq_of_condExp_ae_eq [Finite T] [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X_rv : Ω → X} (hX : Measurable X_rv) {Yhat Ypot : Ω → T → ℝ}
    (hYhat_int : ∀ t : T, Integrable (fun ω ↦ Yhat ω t) μ)
    (hYpot_int : ∀ t : T, Integrable (fun ω ↦ Ypot ω t) μ)
    (hUnbiased : ∀ t : T,
      μ[fun ω ↦ Yhat ω t | covariateSigma X_rv] =ᵐ[μ]
        μ[fun ω ↦ Ypot ω t | covariateSigma X_rv])
    {f : X → T} (hf : Measurable f) :
    ∫ ω, Yhat ω (f (X_rv ω)) ∂μ = ∫ ω, Ypot ω (f (X_rv ω)) ∂μ := by
  cases nonempty_fintype T
  have hmG : covariateSigma X_rv ≤ ‹MeasurableSpace Ω› := covariateSigma_le hX
  have hrew₁ : (fun ω ↦ Yhat ω (f (X_rv ω))) =
      fun ω ↦ ∑ t : T, (X_rv ⁻¹' (f ⁻¹' {t})).indicator (fun ω' ↦ Yhat ω' t) ω := by
    ext ω; exact policy_eval_eq_sum_indicator Yhat X_rv f ω
  have hrew₂ : (fun ω ↦ Ypot ω (f (X_rv ω))) =
      fun ω ↦ ∑ t : T, (X_rv ⁻¹' (f ⁻¹' {t})).indicator (fun ω' ↦ Ypot ω' t) ω := by
    ext ω; exact policy_eval_eq_sum_indicator Ypot X_rv f ω
  rw [hrew₁, hrew₂,
    integral_finsetSum Finset.univ fun t _ ↦
      (hYhat_int t).indicator (hX (hf (measurableSet_singleton t))),
    integral_finsetSum Finset.univ fun t _ ↦
      (hYpot_int t).indicator (hX (hf (measurableSet_singleton t)))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hSt_mG : MeasurableSet[covariateSigma X_rv] (X_rv ⁻¹' (f ⁻¹' {t})) := by
    rw [covariateSigma_def]
    exact ⟨f ⁻¹' {t}, hf (measurableSet_singleton t), rfl⟩
  have hSt : MeasurableSet (X_rv ⁻¹' (f ⁻¹' {t})) := hmG _ hSt_mG
  rw [integral_indicator hSt, integral_indicator hSt,
    ← setIntegral_condExp hmG (hYhat_int t) hSt_mG,
    ← setIntegral_condExp hmG (hYpot_int t) hSt_mG]
  exact setIntegral_congr_ae hSt ((hUnbiased t).mono fun _ hω _ ↦ hω)

private theorem integrable_optimalUtility_of_integrable_coord [Fintype T] [Nonempty T]
    [MeasurableSpace Ω] {μ : Measure Ω} {r₀ : X → T → ℝ} {X_rv : Ω → X}
    (hr₀_int : ∀ t : T, Integrable (fun ω ↦ r₀ (X_rv ω) t) μ) :
    Integrable (fun ω ↦ optimalUtility r₀ (X_rv ω)) μ := by
  have hsup : ∀ (s : Finset T) (hs : s.Nonempty),
      Integrable (fun ω ↦ s.sup' hs (r₀ (X_rv ω))) μ := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa using hr₀_int a
    | cons a s ha hs ih =>
      have hcons : (fun ω ↦ (s.cons a ha).sup' (Finset.cons_nonempty ha) (r₀ (X_rv ω))) =
          (fun ω ↦ r₀ (X_rv ω) a) ⊔ fun ω ↦ s.sup' hs (r₀ (X_rv ω)) := by
        ext ω
        exact Finset.sup'_cons hs (r₀ (X_rv ω))
      rw [hcons]
      exact (hr₀_int a).sup ih
  simpa only [optimalUtility_apply] using hsup Finset.univ Finset.univ_nonempty

/-- **Estimator-agnostic `populationRegret` identification**: when `r₀ : X → T → ℝ` represents the
conditional mean utility $\mathbb{E}[Y(t) \mid X = x]$ and `Yhat` is any conditionally unbiased
counterfactual estimator, `populationRegret μ X_rv r₀ f` equals the optimal conditional value
minus the expected estimated utility `∫ ω, Yhat ω (f (X_rv ω)) ∂μ`. -/
theorem populationRegret_eq_sub_integral_of_condExp_ae_eq [Fintype T] [Nonempty T]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X_rv : Ω → X} (hX : Measurable X_rv)
    {Yhat Ypot : Ω → T → ℝ} {r₀ : X → T → ℝ}
    (hYhat_int : ∀ t : T, Integrable (fun ω ↦ Yhat ω t) μ)
    (hYpot_int : ∀ t : T, Integrable (fun ω ↦ Ypot ω t) μ)
    (hr₀ : ∀ t : T, μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ r₀ (X_rv ω) t)
    (hUnbiased : ∀ t : T,
      μ[fun ω ↦ Yhat ω t | covariateSigma X_rv] =ᵐ[μ]
        μ[fun ω ↦ Ypot ω t | covariateSigma X_rv])
    {f : X → T} (hf : Measurable f) :
    populationRegret μ X_rv r₀ f =
      (∫ ω, optimalUtility r₀ (X_rv ω) ∂μ) - ∫ ω, Yhat ω (f (X_rv ω)) ∂μ := by
  have hr₀_int : ∀ t : T, Integrable (fun ω ↦ r₀ (X_rv ω) t) μ := fun t ↦
    integrable_condExp.congr (hr₀ t)
  have hr₀_cond : ∀ t : T,
      μ[fun ω ↦ r₀ (X_rv ω) t | covariateSigma X_rv] =ᵐ[μ]
        μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] := by
    intro t
    have hmG := covariateSigma_le hX
    refine (condExp_congr_ae (hr₀ t).symm).trans ?_
    exact condExp_condExp_of_le le_rfl hmG
  have hpol_r₀ : ∫ ω, r₀ (X_rv ω) (f (X_rv ω)) ∂μ = ∫ ω, Ypot ω (f (X_rv ω)) ∂μ :=
    integral_policyUtility_eq_of_condExp_ae_eq hX hr₀_int hYpot_int hr₀_cond hf
  have hpol_hat : ∫ ω, Yhat ω (f (X_rv ω)) ∂μ = ∫ ω, Ypot ω (f (X_rv ω)) ∂μ :=
    integral_policyUtility_eq_of_condExp_ae_eq hX hYhat_int hYpot_int hUnbiased hf
  rw [populationRegret_eq_integral_sub (integrable_optimalUtility_of_integrable_coord hr₀_int)
    (integrable_policy_eval hX hr₀_int hf), hpol_r₀, hpol_hat]

/-- Policy regret differences depend solely on observable policy values under `Yhat`, cancelling
the unknown oracle term `∫ ω, optimalUtility r₀ (X_rv ω) ∂μ`. -/
theorem populationRegret_sub_eq_integral_sub_of_condExp_ae_eq [Fintype T] [Nonempty T]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X_rv : Ω → X} (hX : Measurable X_rv)
    {Yhat Ypot : Ω → T → ℝ} {r₀ : X → T → ℝ}
    (hYhat_int : ∀ t : T, Integrable (fun ω ↦ Yhat ω t) μ)
    (hYpot_int : ∀ t : T, Integrable (fun ω ↦ Ypot ω t) μ)
    (hr₀ : ∀ t : T, μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ r₀ (X_rv ω) t)
    (hUnbiased : ∀ t : T,
      μ[fun ω ↦ Yhat ω t | covariateSigma X_rv] =ᵐ[μ]
        μ[fun ω ↦ Ypot ω t | covariateSigma X_rv])
    {f₁ f₂ : X → T} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    populationRegret μ X_rv r₀ f₁ - populationRegret μ X_rv r₀ f₂ =
      (∫ ω, Yhat ω (f₂ (X_rv ω)) ∂μ) - ∫ ω, Yhat ω (f₁ (X_rv ω)) ∂μ := by
  rw [populationRegret_eq_sub_integral_of_condExp_ae_eq hX hYhat_int hYpot_int hr₀ hUnbiased hf₁,
    populationRegret_eq_sub_integral_of_condExp_ae_eq hX hYhat_int hYpot_int hr₀ hUnbiased hf₂]
  ring

/-- Policy expected utility identification specialized to `doublyRobustEstimator` when, for each
treatment arm `t`, either the propensity or the outcome model is correctly specified. -/
theorem integral_policyUtility_doublyRobustEstimator_eq [Finite T] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace T] [MeasurableSingletonClass T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {rHat pHat : X → T → ℝ} {X_rv : Ω → X}
    (hX : Measurable X_rv) {A : Ω → T} (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ t : T, Measurable (fun ω ↦ Ypot ω t))
    (hY_int : ∀ t : T, Integrable (fun ω ↦ Ypot ω t) μ)
    (hr_meas : ∀ t : T, Measurable (fun x ↦ rHat x t))
    (hr_int : ∀ t : T, Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : ∀ t : T, Measurable (fun x ↦ pHat x t))
    {δ : ℝ} (hδ : 0 < δ) (hp_lb : ∀ x t, δ ≤ pHat x t)
    (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot)
    (hSpec : ∀ t : T, (truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pHat (X_rv ω) t) ∨
      (μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rHat (X_rv ω) t))
    {f : X → T} (hf : Measurable f) :
    ∫ ω, doublyRobustEstimator rHat pHat X_rv A Ypot ω (f (X_rv ω)) ∂μ =
      ∫ ω, Ypot ω (f (X_rv ω)) ∂μ :=
  integral_policyUtility_eq_of_condExp_ae_eq hX
    (fun t ↦ integrable_doublyRobustEstimator hX hA (hY_int t) (hr_int t) (hp_meas t) hδ
      fun x ↦ hp_lb x t)
    hY_int
    (fun t ↦ condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome hX hA hY_meas
      (hY_int t) (hr_meas t) (hr_int t) (hp_meas t) hδ (fun x ↦ hp_lb x t) hIgn (hSpec t))
    hf

/-- `populationRegret` identification specialized to `doublyRobustEstimator` when, for each
treatment arm `t`, either the propensity or the outcome model is correctly specified. -/
theorem populationRegret_eq_sub_integral_doublyRobustEstimator [Fintype T] [Nonempty T]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSingletonClass T] {μ : Measure Ω} [IsFiniteMeasure μ]
    {rHat pHat r₀ : X → T → ℝ} {X_rv : Ω → X} (hX : Measurable X_rv) {A : Ω → T}
    (hA : Measurable A) {Ypot : Ω → T → ℝ}
    (hY_meas : ∀ t : T, Measurable (fun ω ↦ Ypot ω t))
    (hY_int : ∀ t : T, Integrable (fun ω ↦ Ypot ω t) μ)
    (hr₀ : ∀ t : T, μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ r₀ (X_rv ω) t)
    (hr_meas : ∀ t : T, Measurable (fun x ↦ rHat x t))
    (hr_int : ∀ t : T, Integrable (fun ω ↦ rHat (X_rv ω) t) μ)
    (hp_meas : ∀ t : T, Measurable (fun x ↦ pHat x t))
    {δ : ℝ} (hδ : 0 < δ) (hp_lb : ∀ x t, δ ≤ pHat x t)
    (hIgn : IsConditionallyIgnorable μ X_rv hX A Ypot)
    (hSpec : ∀ t : T, (truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pHat (X_rv ω) t) ∨
      (μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rHat (X_rv ω) t))
    {f : X → T} (hf : Measurable f) :
    populationRegret μ X_rv r₀ f =
      (∫ ω, optimalUtility r₀ (X_rv ω) ∂μ) -
        ∫ ω, doublyRobustEstimator rHat pHat X_rv A Ypot ω (f (X_rv ω)) ∂μ :=
  populationRegret_eq_sub_integral_of_condExp_ae_eq hX
    (fun t ↦ integrable_doublyRobustEstimator hX hA (hY_int t) (hr_int t) (hp_meas t) hδ
      fun x ↦ hp_lb x t)
    hY_int hr₀
    (fun t ↦ condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome hX hA hY_meas
      (hY_int t) (hr_meas t) (hr_int t) (hp_meas t) hδ (fun x ↦ hp_lb x t) hIgn (hSpec t))
    hf

end EstimatorAgnosticIdentification

/-! ### Non-vacuity and simultaneous-misspecification sharpness witnesses -/

section Witnesses

private abbrev RoutingSample := Bool × Fin 3 × Bool

private noncomputable def routingMeasure : Measure RoutingSample :=
  (12 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureRoutingMeasure :
    IsProbabilityMeasure routingMeasure := by
  constructor
  have huniv : (Set.univ : Set RoutingSample).encard = 12 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    decide
  rw [routingMeasure, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem routingMeasure_singleton (ω : RoutingSample) :
    routingMeasure {ω} = (12 : ℝ≥0∞)⁻¹ := by
  rw [routingMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem integral_routingMeasure (g : RoutingSample → ℝ) :
    ∫ ω, g ω ∂routingMeasure =
      (g (false, 0, false) + g (false, 0, true) + g (false, 1, false) + g (false, 1, true) +
        g (false, 2, false) + g (false, 2, true) + g (true, 0, false) + g (true, 0, true) +
        g (true, 1, false) + g (true, 1, true) + g (true, 2, false) +
          g (true, 2, true)) / 12 := by
  rw [integral_fintype (f := g) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, measureReal_def,
    routingMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private abbrev witnessQuery : RoutingSample → Bool := Prod.fst

private def witnessAssign (ω : RoutingSample) : Fin 2 :=
  if ω.1 then (if ω.2.1 = 0 then 0 else 1) else (if ω.2.1 = 0 then 1 else 0)

private noncomputable def witnessPotential (ω : RoutingSample) (t : Fin 2) : ℝ :=
  (if t = 1 then (if ω.1 then 4 else 1) else (if ω.1 then 2 else 3)) +
    (if ω.2.2 then 1 else -1)

private noncomputable def witnessTrueProp (x : Bool) (t : Fin 2) : ℝ :=
  if t = 1 then (if x then 2 / 3 else 1 / 3) else (if x then 1 / 3 else 2 / 3)

private noncomputable def witnessTrueOutcome (x : Bool) (t : Fin 2) : ℝ :=
  if t = 1 then (if x then 4 else 1) else (if x then 2 else 3)

private theorem witness_condExp_fiber_bool (φ : RoutingSample → ℝ) (cand : Bool → ℝ)
    (hfiber : ∀ b : Bool,
      ∫ ω in witnessQuery ⁻¹' {b}, cand (witnessQuery ω) ∂routingMeasure =
        ∫ ω in witnessQuery ⁻¹' {b}, φ ω ∂routingMeasure) :
    (fun ω ↦ cand (witnessQuery ω)) =ᵐ[routingMeasure]
      routingMeasure[φ | covariateSigma witnessQuery] := by
  have hcand_sm :
      StronglyMeasurable[covariateSigma witnessQuery] (fun ω ↦ cand (witnessQuery ω)) := by
    rw [covariateSigma_def]
    exact (Measurable.of_discrete.comp (comap_measurable witnessQuery)).stronglyMeasurable
  rw [covariateSigma_def]
  exact TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (X := witnessQuery) measurable_fst Integrable.of_finite Integrable.of_finite
    hcand_sm.aestronglyMeasurable hfiber

private theorem witness_truePropensity_ae_eq (t : Fin 2) :
    truePropensity routingMeasure witnessQuery witnessAssign t =ᵐ[routingMeasure]
      fun ω ↦ witnessTrueProp (witnessQuery ω) t := by
  rw [truePropensity_def]
  symm
  refine witness_condExp_fiber_bool (treatmentIndicator witnessAssign t)
    (fun x ↦ witnessTrueProp x t) fun b ↦ ?_
  have hmb : MeasurableSet (witnessQuery ⁻¹' {b}) := measurable_fst (measurableSet_singleton b)
  rw [← integral_indicator hmb, ← integral_indicator hmb, integral_routingMeasure,
    integral_routingMeasure]
  fin_cases t <;> cases b <;> simp [witnessQuery, witnessAssign, witnessTrueProp] <;> norm_num

private theorem witness_condExp_potential_ae_eq (t : Fin 2) :
    routingMeasure[fun ω ↦ witnessPotential ω t | covariateSigma witnessQuery] =ᵐ[routingMeasure]
      fun ω ↦ witnessTrueOutcome (witnessQuery ω) t := by
  symm
  refine witness_condExp_fiber_bool (fun ω ↦ witnessPotential ω t)
    (fun x ↦ witnessTrueOutcome x t) fun b ↦ ?_
  have hmb : MeasurableSet (witnessQuery ⁻¹' {b}) := measurable_fst (measurableSet_singleton b)
  rw [← integral_indicator hmb, ← integral_indicator hmb, integral_routingMeasure,
    integral_routingMeasure]
  fin_cases t <;> cases b <;> simp [witnessQuery, witnessPotential, witnessTrueOutcome] <;>
    norm_num

private theorem witness_isConditionallyIgnorable :
    IsConditionallyIgnorable routingMeasure witnessQuery measurable_fst witnessAssign
      witnessPotential := by
  rw [isConditionallyIgnorable_iff,
    condIndepFun_iff_condIndep (covariateSigma witnessQuery) (covariateSigma_le measurable_fst)
      witnessAssign witnessPotential routingMeasure]
  let projA : RoutingSample → Bool × Fin 3 := fun ω ↦ (ω.1, ω.2.1)
  let projY : RoutingSample → Bool × Bool := fun ω ↦ (ω.1, ω.2.2)
  have hprojA_meas : Measurable projA :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hprojY_meas : Measurable projY :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hA_le : MeasurableSpace.comap witnessAssign inferInstance ≤
      MeasurableSpace.comap projA inferInstance := by
    have hfac : witnessAssign =
        (fun p : Bool × Fin 3 ↦ if p.1 then (if p.2 = 0 then 0 else 1)
          else (if p.2 = 0 then 1 else 0)) ∘ projA := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hY_le : MeasurableSpace.comap witnessPotential inferInstance ≤
      MeasurableSpace.comap projY inferInstance := by
    have hfac : witnessPotential =
        (fun (p : Bool × Bool) (t : Fin 2) ↦
          (if t = 1 then (if p.1 then (4 : ℝ) else 1) else (if p.1 then 2 else 3)) +
            (if p.2 then 1 else -1)) ∘ projY := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete).comap_le
  have hCI : CondIndep (covariateSigma witnessQuery) (MeasurableSpace.comap projA inferInstance)
      (MeasurableSpace.comap projY inferInstance) (covariateSigma_le measurable_fst)
      routingMeasure := by
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hprojA_meas.comap_le
      (covariateSigma_le measurable_fst) hprojY_meas.comap_le ?_
    rintro H ⟨B, _, rfl⟩
    classical
    let g : Bool → ℝ := fun x ↦
      ((if (x, false) ∈ B then (1 : ℝ) else 0) + (if (x, true) ∈ B then 1 else 0)) / 2
    have hsup_eq : MeasurableSpace.comap projA inferInstance ⊔ covariateSigma witnessQuery =
        MeasurableSpace.comap projA inferInstance := by
      refine sup_eq_left.mpr ?_
      have hq : witnessQuery = Prod.fst ∘ projA := rfl
      rw [covariateSigma_def, hq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    rw [hsup_eq]
    have hg_mG : (fun ω ↦ g (witnessQuery ω)) =ᵐ[routingMeasure]
        routingMeasure[(projY ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          covariateSigma witnessQuery] := by
      refine witness_condExp_fiber_bool _ g fun b ↦ ?_
      have hmb : MeasurableSet (witnessQuery ⁻¹' {b}) :=
        measurable_fst (measurableSet_singleton b)
      rw [← integral_indicator hmb, ← integral_indicator hmb, integral_routingMeasure,
        integral_routingMeasure]
      cases b <;> simp [witnessQuery, projY, g, Set.indicator_apply] <;> ring
    have hg_mA : (fun ω ↦ g (witnessQuery ω)) =ᵐ[routingMeasure]
        routingMeasure[(projY ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap projA inferInstance] := by
      have hsm : StronglyMeasurable[MeasurableSpace.comap projA inferInstance]
          (fun ω ↦ g (witnessQuery ω)) := by
        have hq : (fun ω ↦ g (witnessQuery ω)) = (g ∘ Prod.fst) ∘ projA := rfl
        rw [hq]
        exact (Measurable.of_discrete.comp (comap_measurable projA)).stronglyMeasurable
      refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
        hprojA_meas Integrable.of_finite Integrable.of_finite hsm.aestronglyMeasurable ?_
      rintro ⟨b, u⟩
      have hmbu : MeasurableSet (projA ⁻¹' {(b, u)}) :=
        hprojA_meas (measurableSet_singleton (b, u))
      rw [← integral_indicator hmbu, ← integral_indicator hmbu, integral_routingMeasure,
        integral_routingMeasure]
      fin_cases u <;> cases b <;>
        simp [witnessQuery, projA, projY, g, Set.indicator_apply]
    exact hg_mA.symm.trans hg_mG
  exact condIndep_of_condIndep_of_le_left (condIndep_of_condIndep_of_le_right hCI hY_le) hA_le

/-- **Intended-domain non-vacuity witness**: on a confounded two-treatment (`Fin 2`) routing
distribution with exogenous outcome noise, `IsConditionallyIgnorable`, `HasStrongOverlap`, and
`HasPositiveSupport` hold jointly, `pTrue` and `rTrue` match the true propensity and conditional
outcome while `rWrong` and `pWrong` are genuinely misspecified, and `doublyRobustEstimator` is
integrable and exactly identifies `∫ ω, Ypot ω 1 ∂μ` whenever at least one nuisance model is
correctly specified. -/
theorem exists_doublyRobust_identification_under_single_misspecification :
    ∃ (Ω X : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace X)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X_rv : Ω → X) (hX : Measurable X_rv)
      (A : Ω → Fin 2) (Ypot : Ω → Fin 2 → ℝ) (rTrue rWrong pTrue pWrong : X → Fin 2 → ℝ),
      IsConditionallyIgnorable μ X_rv hX A Ypot ∧
      HasStrongOverlap μ X_rv A (1 / 3) ∧
      HasPositiveSupport μ X_rv A ∧
      (∀ x t, (1 / 3 : ℝ) ≤ pTrue x t ∧ (1 / 3 : ℝ) ≤ pWrong x t) ∧
      (∀ t : Fin 2, truePropensity μ X_rv A t =ᵐ[μ] fun ω ↦ pTrue (X_rv ω) t) ∧
      (∀ t : Fin 2,
        μ[fun ω ↦ Ypot ω t | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rTrue (X_rv ω) t) ∧
      ¬ (μ[fun ω ↦ Ypot ω 1 | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rWrong (X_rv ω) 1) ∧
      ¬ (truePropensity μ X_rv A 1 =ᵐ[μ] fun ω ↦ pWrong (X_rv ω) 1) ∧
      (∀ t : Fin 2, Integrable (fun ω ↦ Ypot ω t) μ) ∧
      Integrable (fun ω ↦ doublyRobustEstimator rWrong pTrue X_rv A Ypot ω 1) μ ∧
      Integrable (fun ω ↦ doublyRobustEstimator rTrue pWrong X_rv A Ypot ω 1) μ ∧
      (∫ ω, doublyRobustEstimator rWrong pTrue X_rv A Ypot ω 1 ∂μ = ∫ ω, Ypot ω 1 ∂μ) ∧
      (∫ ω, doublyRobustEstimator rTrue pWrong X_rv A Ypot ω 1 ∂μ = ∫ ω, Ypot ω 1 ∂μ) ∧
      ∫ ω, Ypot ω 1 ∂μ = 5 / 2 := by
  let rWrong : Bool → Fin 2 → ℝ := fun _ _ ↦ 0
  let pWrong : Bool → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hIgn := witness_isConditionallyIgnorable
  have hoverlap : HasStrongOverlap routingMeasure witnessQuery witnessAssign (1 / 3) := by
    rw [hasStrongOverlap_iff]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    filter_upwards [witness_truePropensity_ae_eq t] with ω hω
    rw [hω]
    fin_cases t <;> cases hq : witnessQuery ω <;> simp [witnessTrueProp] <;> norm_num
  have hp_lb : ∀ x : Bool, ∀ t : Fin 2,
      (1 / 3 : ℝ) ≤ witnessTrueProp x t ∧ (1 / 3 : ℝ) ≤ pWrong x t := by
    intro x t
    refine ⟨?_, by norm_num [pWrong]⟩
    fin_cases t <;> cases x <;> norm_num [witnessTrueProp]
  have hrWrong_mis :
      ¬ (routingMeasure[fun ω ↦ witnessPotential ω 1 | covariateSigma witnessQuery]
        =ᵐ[routingMeasure] fun ω ↦ rWrong (witnessQuery ω) 1) := by
    intro heq
    have hdiff := (witness_condExp_potential_ae_eq 1).symm.trans heq
    have hnull : routingMeasure {(false, 0, false)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hdiff)
      have hω' : ω = (false, 0, false) := Set.mem_singleton_iff.mp hω
      subst hω'
      norm_num [witnessQuery, witnessTrueOutcome, rWrong]
    rw [routingMeasure_singleton] at hnull
    norm_num at hnull
  have hpWrong_mis :
      ¬ (truePropensity routingMeasure witnessQuery witnessAssign 1 =ᵐ[routingMeasure]
        fun ω ↦ pWrong (witnessQuery ω) 1) := by
    intro heq
    have hdiff := (witness_truePropensity_ae_eq 1).symm.trans heq
    have hnull : routingMeasure {(true, 0, false)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hdiff)
      have hω' : ω = (true, 0, false) := Set.mem_singleton_iff.mp hω
      subst hω'
      norm_num [witnessQuery, witnessTrueProp, pWrong]
    rw [routingMeasure_singleton] at hnull
    norm_num at hnull
  refine ⟨RoutingSample, Bool, inferInstance, inferInstance, inferInstance, routingMeasure,
    inferInstance, witnessQuery, measurable_fst, witnessAssign, witnessPotential,
    witnessTrueOutcome, rWrong, witnessTrueProp, pWrong, hIgn, hoverlap,
    hoverlap.hasPositiveSupport, hp_lb, witness_truePropensity_ae_eq,
    witness_condExp_potential_ae_eq, hrWrong_mis, hpWrong_mis,
    (fun _ ↦ Integrable.of_finite), Integrable.of_finite, Integrable.of_finite, ?_, ?_, ?_⟩
  · exact integral_doublyRobustEstimator_eq_of_propensity_or_outcome measurable_fst
      Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) Integrable.of_finite
      Measurable.of_discrete Integrable.of_finite Measurable.of_discrete (by norm_num)
      (fun x ↦ (hp_lb x 1).1) hIgn (Or.inl (witness_truePropensity_ae_eq 1))
  · exact integral_doublyRobustEstimator_eq_of_propensity_or_outcome measurable_fst
      Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) Integrable.of_finite
      Measurable.of_discrete Integrable.of_finite Measurable.of_discrete (by norm_num)
      (fun x ↦ (hp_lb x 1).2) hIgn (Or.inr (witness_condExp_potential_ae_eq 1))
  · rw [integral_routingMeasure]
    simp [witnessPotential]
    norm_num

/-- **Simultaneous-misspecification sharpness counterexample**: under the exact same confounded
data-generating process satisfying `IsConditionallyIgnorable` and `HasStrongOverlap`, when *both*
the propensity model (`1 / 2` ignoring selection bias) and the outcome model (`0`) are genuinely
misspecified, `doublyRobustEstimator` and `Ypot` are integrable yet `doublyRobustEstimator` incurs
nonzero bias (`3 ≠ 5 / 2`). -/
theorem exists_doublyRobust_bias_of_both_misspecified :
    ∃ (Ω X : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MeasurableSpace X)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X_rv : Ω → X) (hX : Measurable X_rv)
      (A : Ω → Fin 2) (Ypot : Ω → Fin 2 → ℝ) (rWrong pWrong : X → Fin 2 → ℝ),
      IsConditionallyIgnorable μ X_rv hX A Ypot ∧
      HasStrongOverlap μ X_rv A (1 / 3) ∧
      (∀ x t, (1 / 3 : ℝ) ≤ pWrong x t) ∧
      ¬ (μ[fun ω ↦ Ypot ω 1 | covariateSigma X_rv] =ᵐ[μ] fun ω ↦ rWrong (X_rv ω) 1) ∧
      ¬ (truePropensity μ X_rv A 1 =ᵐ[μ] fun ω ↦ pWrong (X_rv ω) 1) ∧
      Integrable (fun ω ↦ Ypot ω 1) μ ∧
      Integrable (fun ω ↦ doublyRobustEstimator rWrong pWrong X_rv A Ypot ω 1) μ ∧
      ∫ ω, doublyRobustEstimator rWrong pWrong X_rv A Ypot ω 1 ∂μ ≠ ∫ ω, Ypot ω 1 ∂μ := by
  let rWrong : Bool → Fin 2 → ℝ := fun _ _ ↦ 0
  let pWrong : Bool → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hoverlap : HasStrongOverlap routingMeasure witnessQuery witnessAssign (1 / 3) := by
    rw [hasStrongOverlap_iff]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    filter_upwards [witness_truePropensity_ae_eq t] with ω hω
    rw [hω]
    fin_cases t <;> cases hq : witnessQuery ω <;> simp [witnessTrueProp] <;> norm_num
  have hrWrong_mis :
      ¬ (routingMeasure[fun ω ↦ witnessPotential ω 1 | covariateSigma witnessQuery]
        =ᵐ[routingMeasure] fun ω ↦ rWrong (witnessQuery ω) 1) := by
    intro heq
    have hdiff := (witness_condExp_potential_ae_eq 1).symm.trans heq
    have hnull : routingMeasure {(false, 0, false)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hdiff)
      have hω' : ω = (false, 0, false) := Set.mem_singleton_iff.mp hω
      subst hω'
      norm_num [witnessQuery, witnessTrueOutcome, rWrong]
    rw [routingMeasure_singleton] at hnull
    norm_num at hnull
  have hpWrong_mis :
      ¬ (truePropensity routingMeasure witnessQuery witnessAssign 1 =ᵐ[routingMeasure]
        fun ω ↦ pWrong (witnessQuery ω) 1) := by
    intro heq
    have hdiff := (witness_truePropensity_ae_eq 1).symm.trans heq
    have hnull : routingMeasure {(true, 0, false)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hdiff)
      have hω' : ω = (true, 0, false) := Set.mem_singleton_iff.mp hω
      subst hω'
      norm_num [witnessQuery, witnessTrueProp, pWrong]
    rw [routingMeasure_singleton] at hnull
    norm_num at hnull
  refine ⟨RoutingSample, Bool, inferInstance, inferInstance, inferInstance, routingMeasure,
    inferInstance, witnessQuery, measurable_fst, witnessAssign, witnessPotential, rWrong, pWrong,
    witness_isConditionallyIgnorable, hoverlap, fun _ _ ↦ by norm_num [pWrong], hrWrong_mis,
    hpWrong_mis, Integrable.of_finite, Integrable.of_finite, ?_⟩
  rw [integral_routingMeasure, integral_routingMeasure]
  simp [doublyRobustEstimator_apply, doublyRobustScore_apply, observedUtility_apply,
    witnessAssign, witnessPotential, rWrong, pWrong]
  norm_num

end Witnesses

end Papers.arxiv_2505_16037
